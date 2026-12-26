import OMAStatements.S_mo_432889
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Disproof of MathOverflow 432889: No nontrivial imitation BG's exist

If `G` is a finite group, `p` a prime, and `X` a connected finite Hausdorff CW-complex with
`π₁(X, x) ≃* G` and `p`-adically trivial `π_{k+2}(X, x)` (`k : ℕ`), its `|G|`-sheeted universal
cover `Y` is a simply connected finite CW-complex with `p`-divisible higher homotopy groups,
finitely generated `H_*(Y; ℤ)`, and vanishing `H_{n+1}(Y; ℤ_{(p)})` via a simplicial Whitehead
tower on `Sing(Y)`; thus `|G| · χ(X) = χ(Y) = 1`, contradicting `Nontrivial G`.
-/

namespace MO432889
open Finsupp renaming single→a2,lmapDomain→a3,linearCombination→a4,linearCombination_single→a5
open Finsupp renaming induction_linear→a6,mapDomain→a7,mapDomain_single→a8,mapDomain_injective→a9
open Finsupp renaming mem_support_iff→aa,support_single_subset→ac,sum_single→ad,smul_single→ae
open Finsupp renaming smul_single'→af,finsetSum_apply→ag,smul_apply→ah,ext→ai,ext_iff→aj
open Fin renaming ext→al,castSucc→am,last→an,val_succ→ao,val_castSucc→ap,val_zero→aq,val_one→ar
open Fin renaming val_last→as,sum_univ_succ→au,sum_univ_castSucc→av,sum_univ_succAbove→ax
open Fin renaming sum_univ_one→ay,sum_univ_two→az,sum_univ_three→aA,strictMono_succAbove→aB
open Fin renaming succAbove_ne→aC,exists_succAbove_eq→aD,lastCases→aE,cases→aF,cons→aG,snoc→aH
open Fin renaming snoc_last→aI,snoc_castSucc→aJ,succ_ne_zero→aK,le_def→aL,lt_def→aM,zero_le→aN
open Finset renaming univ→aO,mem_univ→aP,mem_filter→aQ,mem_range→aR,sum_congr→aS,sum_eq_zero→aT
open Finset renaming mul_sum→aU,sum_mul→aV,sum_add_distrib→aW,sum_neg_distrib→aX,sum_sub_distrib→aY
open Finset renaming sum_bij→aZ,single_le_sum→b2,add_sum_erase→b3,card_univ→b4,sum_const→b5,range→b6
open Finset renaming sup'_le_iff→b7,le_sup'→b8,univ_nonempty→b9,ne_of_mem_erase→ba,sum_singleton→bb
open Finset renaming sum_comm→be,sum_smul→bf,smul_sum→bg,mem_singleton→bh,mem_image_of_mem→bi
open Finset renaming mem_biUnion→bj
open Subtype renaming ext→bk,val→bl
open Continuous renaming subtype_mk→bm,prodMk→bn
open ContinuousMap renaming ext→bo,const→bp
open Submodule renaming zero_mem→bq,add_mem→bs,sub_mem→bt,smul_mem→bu,sum_mem→bv,subset_span→bx
open Submodule.Quotient renaming mk_surjective→bz,mk→bA,mk_eq_zero→bB,eq→bC
open LinearMap renaming comp_apply→bE,add_apply→bF,sub_apply→bG,id_apply→bH,exact_iff→bI,ker→bJ
open LinearMap renaming range→bK,id→bL
open LinearEquiv renaming ofBijective→bM
open Metric renaming ball→bN,closedBall→bO,sphere→bP,mem_ball→bQ,mem_closedBall→bR,mem_sphere→bS
open Metric renaming isOpen_ball→bT,isClosed_closedBall→bU,ball_subset_closedBall→bV
open Metric renaming sphere_subset_closedBall→bW,closedBall_subset_ball→bY,infDist→c3
open LocalizedModule renaming mk→c4,mk_eq→c5,induction_on→c6,liftOn→c7,liftOn_mk→c8,mk_add_mk→c9
open LocalizedModule renaming mk_smul_mk→cc
open Localization renaming mk→cd,induction_on→cf,mk_eq_mk_iff→cg
open Module renaming Finite→ci,finrank→cj,finrank_prod→ck
open Module.Finite renaming equiv→cn,of_surjective→co,range→cs,of_submodule_quotient→cv
open Topology.RelCWComplex renaming cell→cw,map→cx,union'→cz,continuousOn→cB,mapsTo→cC
open Function renaming Bijective→cE,LeftInverse→cG,RightInverse→cH,comp_apply→cJ,update→cL
open Set renaming mem_iUnion→cM,mem_union→cO,mem_inter_iff→cQ,mem_preimage→cR,mem_image→cS
open Set renaming mem_singleton_iff→cT,sdiff_subset→cW,disjoint_left→cX,empty_union→cY
open Set renaming inter_subset_right→cZ,projIcc→d3,projIcc_of_mem→d4
open Classical renaming choose→d5,choose_spec→d6,byContradiction→d7
open Quotient renaming sound→d8,exact→d9,exists_rep→da,out→db,out_eq'→dc
open Ideal renaming span→de,mem_span_singleton→df,jacobson→dh
open DFunLike renaming congr_fun→di
open PUnit renaming unit→dj
open ULift renaming down_injective→dk,up→dl
open Fintype renaming card→dm,card_congr→dn
open Equiv renaming sum_comp→dp
open Prod renaming ext→dq,fst→dr,snd→ds,smul_mk→dt
open Subsingleton renaming elim→du,intro→dv
open Additive renaming ofMul→dw,toMul→dx
open Nat renaming card→dy,pos_of_ne_zero→dz,strong_induction_on→dA,succ_add→dB
open Real renaming norm_of_nonneg→dC
open QuotientAddGroup renaming mk→dE,eq→dF
open AddSubgroup renaming subset_closure→dG,closure_induction→dH
abbrev UI:=unitInterval
abbrev TS:=TopologicalSpace
abbrev AG:=AddCommGroup
abbrev CR:=CommRing
abbrev Ss:=Subsingleton
abbrev PE:=PartialEquiv
abbrev cV {α} [TS α] {p:α→Prop}:Continuous (Subtype.val:Subtype p→α):=continuous_subtype_val
abbrev cK {α β} [TS α] [TS β] {b:β}:Continuous fun _:α=>b:=continuous_const
abbrev cF {α β} [TS α] [TS β]:Continuous (@Prod.fst α β):=continuous_fst
abbrev cN {α β} [TS α] [TS β]:Continuous (@Prod.snd α β):=continuous_snd
abbrev cA {ι} {π:ι→Type*} [∀i,TS (π i)] (i:ι):Continuous fun f:∀i,π i=>f i:=continuous_apply i
abbrev cP {ι α} {π:ι→Type*} [TS α] [∀i,TS (π i)] {f:α→∀i,π i}:=continuous_pi (f:=f)
abbrev cU {α} [TS α]:Continuous (ULift.up:α→ULift α):=continuous_uliftUp
abbrev cD {α} [TS α]:Continuous (ULift.down:ULift α→α):=continuous_uliftDown
abbrev cI {α} [TS α]:Continuous fun x:α=>x:=continuous_id
open Function Set Filter Topology
universe u v
lemma g1 {p:ℕ} {A:Type*} [AG A] (h:Ss (AdicCompletion (de {(p:ℤ)}) A)) (a:A) :∃b:A,p • b=a:=by
 let I:Ideal ℤ:=de {(p:ℤ)};have ei:=AdicCompletion.eval_surjective I A 1;obtain⟨z,hz⟩:=ei (bA a)
 have qb:z=0:=du z 0;rw[qb,map_zero] at hz
 have gd:a ∈ (I ^ 1 • ⊤ : Submodule ℤ A):=(bB _).mp hz.symm;rw[pow_one] at gd
 refine Submodule.smul_induction_on gd ?_ ?_
 ·intro r hr x _;rw[df] at hr
  rcases hr with⟨c,rfl⟩
  refine⟨c • x,?_⟩
  rw[←natCast_zsmul,←mul_smul]
 ·rintro _ _ ⟨fe,rfl⟩ ⟨fs,rfl⟩;exact⟨fe+fs,smul_add p fe fs⟩
lemma gR {p:ℕ} (hp:p.Prime) :(de {(p:ℤ)}).IsPrime:=by
 rw[Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
 exact Nat.prime_iff_prime_int.mp hp
abbrev dV (p:ℕ) (hp:p.Prime):Submonoid ℤ:=have:=gR hp
 (de {(p:ℤ)}).primeCompl
abbrev e7 (p:ℕ) (hp:p.Prime):Type:=Localization (dV p hp)
lemma fQ {p:ℕ} (hp:p.Prime) {s:ℤ} :s ∈ dV p hp ↔ ¬((p:ℤ) ∣ s):=by
 change s ∉ de {(p:ℤ)} ↔ ¬((p:ℤ) ∣ s);rw[df]
lemma ix {p m:ℕ} (hp:p.Prime) (hc:p.Coprime m) :(m:ℤ) ∈ dV p hp:=by
 rw[fQ hp,Int.natCast_dvd_natCast];intro hd
 exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd)
lemma iy {p m:ℕ} (hp:p.Prime) (hc:p.Coprime m) :IsUnit ((m:e7 p hp)):=by
 have hm:(m:ℤ) ∈ dV p hp:=ix hp hc;have hu:=IsLocalization.map_units (e7 p hp) ⟨(m:ℤ),hm⟩
 simpa using hu
lemma ga {p:ℕ} (hp:p.Prime) :(p:e7 p hp) ∈ dh (⊥ : Ideal (e7 p hp)):=by
 let _:(de {(p:ℤ)}).IsPrime:=gR hp;rw[Ideal.mem_jacobson_bot];intro y
 have ol:¬IsUnit ((p:e7 p hp)*y):=by
  intro hu;have ss:IsUnit (p:e7 p hp):=isUnit_of_mul_isUnit_left hu
  have h1:IsUnit (algebraMap ℤ (e7 p hp) (p:ℤ)):=by simpa using ss
  rw[IsLocalization.algebraMap_isUnit_iff (dV p hp)] at h1
  rcases h1 with⟨c,un,qi⟩
  exact((fQ hp).mp un) qi
 have om:(p:e7 p hp)*y ∈ IsLocalRing.maximalIdeal (e7 p hp):=mem_nonunits_iff.mpr ol;by_contra C3
 have h1:(p:e7 p hp)*y+1 ∈ IsLocalRing.maximalIdeal (e7 p hp):=mem_nonunits_iff.mpr C3
 have gf:(1:e7 p hp) ∈ IsLocalRing.maximalIdeal (e7 p hp):=by
  have uo:=(IsLocalRing.maximalIdeal (e7 p hp)).sub_mem h1 om;rwa[add_sub_cancel_left] at uo
 exact(mem_nonunits_iff.mp gf) isUnit_one
lemma fK {p:ℕ} (hp:p.Prime) {M:Type*} [AG M] [Module (e7 p hp) M] (nh:ci (e7 p hp) M)
  (mM:∀x:M,∃y:M,p • y=x) :
  Ss M:=by
 let J:Ideal (e7 p hp):=de {(p:e7 p hp)}
 have hJ:J ≤ dh ⊥:=by
  rw[Ideal.span_le,Set.singleton_subset_iff];exact ga hp
 have fL:(⊤ : Submodule (e7 p hp) M) ≤ J • ⊤:=by
  intro x _;obtain⟨y,rfl⟩:=mM x
  have C4:((p:e7 p hp)) • y ∈ J • (⊤ : Submodule (e7 p hp) M):=
   Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  rwa[Nat.cast_smul_eq_nsmul] at C4
 have oo:(⊤ : Submodule (e7 p hp) M) = ⊥:=
  Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J ⊤ (Module.Finite.fg_top (R:=e7 p hp)) fL hJ
 refine dv fun a b=> ?_
 have ha:a ∈ (⊥ : Submodule (e7 p hp) M):=oo ▸ Submodule.mem_top
 have hb:b ∈ (⊥ : Submodule (e7 p hp) M):=oo ▸ Submodule.mem_top
 rw[(Submodule.mem_bot (e7 p hp)).mp ha,(Submodule.mem_bot (e7 p hp)).mp hb]
lemma jj (S:Submonoid ℤ) {A:Type*} [AG A] (nh:ci ℤ A) :ci (Localization S) (LocalizedModule S A):=by
 classical
 rcases nh with⟨s,hs⟩
 refine⟨s.image (fun a=>c4 a (1:S)),eq_top_iff.mpr ?_⟩
 intro z _;refine c6 (fun a t=> ?_) z;have ha:a ∈ Submodule.span ℤ (s:Set A):=hs ▸ Submodule.mem_top
 have st:c4 a (1:S) ∈
   Submodule.span (Localization S)
    ((s.image (fun b=>c4 b (1:S)):Finset _):Set _):=by
  refine Submodule.span_induction (fun x hx=> ?_) ?_ (fun x y _ _ hx hy=> ?_) (fun n x _ hx=> ?_) ha
  ·exact bx (Finset.mem_coe.mpr (bi _ hx))
  ·have h0:(c4 (0:A) (1:S))=0:=LocalizedModule.zero_mk 1;rw[h0];exact bq _
  ·have ez:c4 (x+y) (1:S) =
     c4 x (1:S)+c4 y (1:S):=
    by rw[c9];simp only[mul_one,one_smul]
   rw[ez];exact bs _ hx hy
  ·have ez:c4 (n • x) (1:S) =
     (cd n (1:S)) • c4 x (1:S):=by
    rw[cc,mul_one]
   rw[ez];exact bu _ _ hx
 have sv:c4 a t =
   (cd 1 t) • c4 a (1:S):=by
  rw[cc,mul_one,one_smul]
 rw[sv];exact bu _ _ st
lemma eC {p:ℕ} (hp:p.Prime) {A:Type*} [AG A] (h:Ss (LocalizedModule (dV p hp) A)) (a:A) :
  ∃m:ℕ,p.Coprime m ∧ m • a=0:=by
 have ez:(c4 a 1:LocalizedModule (dV p hp) A) =
   c4 0 1:=du _ _
 rw[c5] at ez
 rcases ez with⟨u,hu⟩
 simp only[smul_zero,one_smul] at hu
 refine⟨u.1.natAbs,?_,?_⟩
 ·have m2:¬((p:ℤ) ∣ u.1):=(fQ hp).mp u.2
  refine hp.coprime_iff_not_dvd.mpr fun hd=>m2 ?_
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
 ·rcases Int.natAbs_eq u.1 with h1|h1
  ·have:(u.1.natAbs:ℤ) • a=0:=h1 ▸ hu;simpa using this
  ·have:(u.1.natAbs:ℤ) • a=0:=by
    have h2 : -((u.1.natAbs:ℤ) • a)=0:=by rw[←neg_smul,←h1];exact hu
    exact neg_eq_zero.mp h2
   simpa using this
lemma fX {p:ℕ} (hp:p.Prime) {A:Type*} [AG A] (lA:∀a:A,∃m:ℕ,p.Coprime m ∧ m • a=0) (S:Finset A) :
  Finite (AddSubgroup.closure (S:Set A)) ∧
   p.Coprime (dy (AddSubgroup.closure (S:Set A))):=by
 choose M rt xs using lA
 let N:ℕ:=S.prod M
 have ru:p.Coprime N:=by
  classical
  change p.Coprime (S.prod M)
  refine Finset.induction_on S (Nat.coprime_one_right p) fun a t C5 ih=> ?_
  rw[Finset.prod_insert C5];exact(rt a).mul_right ih
 have kE:0 < N:=dz fun h0=>by
  rw[h0,Nat.coprime_zero_right] at ru;exact hp.ne_one ru
 let G:=AddSubgroup.closure (S:Set A)
 have mN:∀g:G,N • g=0:=by
  rintro⟨g,hg⟩;apply bk;change N • g=0;refine dH (fun s hs=> ?_) (smul_zero N)
   (fun x y _ _ hx hy=>by rw[smul_add,hx,hy,add_zero])
   (fun x _ hx=>by rw[smul_neg,hx,neg_zero]) hg
  rcases Finset.dvd_prod_of_mem M hs with⟨k,hk⟩
  change(S.prod M) • s=0;rw[hk,mul_comm,mul_smul,xs s,smul_zero]
 let φ:(S → Fin N) → G:=fun f=>aO.sum fun s:S=>(f s).1 • (⟨s.1,dG s.2⟩:G)
 have ei:Surjective φ:=by
  have ql:∀g:G,g ∈ Set.range φ:=by
   have h0:(0:G) ∈ Set.range φ:=⟨fun _=>⟨0,kE⟩,aT fun _ _=>zero_smul ℕ _⟩
   have uq:∀x y:G,x ∈ Set.range φ → y ∈ Set.range φ → x+y ∈ Set.range φ:=by
    intro x y hx hy
    rcases hx with⟨f₁,rfl⟩;rcases hy with⟨ki,rfl⟩
    refine⟨fun s=>⟨((f₁ s).1+(ki s).1) % N,Nat.mod_lt _ kE⟩,?_⟩
    change(aO.sum fun s:S=>(((f₁ s).1+(ki s).1) % N) • (⟨s.1,dG s.2⟩:G)) =
     (aO.sum fun s:S=>(f₁ s).1 • (⟨s.1,dG s.2⟩:G)) +
     (aO.sum fun s:S=>(ki s).1 • (⟨s.1,dG s.2⟩:G))
    rw[←aW]
    refine aS rfl fun s _=> ?_
    let gs:G:=⟨s.1,dG s.2⟩;have mM:=Nat.div_add_mod ((f₁ s).1+(ki s).1) N
    change(((f₁ s).1+(ki s).1) % N) • gs=(f₁ s).1 • gs+(ki s).1 • gs;rw[←add_smul]
    conv_rhs=>rw[←mM]
    rw[add_smul,mul_comm N,mul_smul,mN gs,smul_zero,zero_add]
   have sw:∀ (s:A) (hs:s ∈ (S:Set A)),
     (⟨s,dG hs⟩:G) ∈ Set.range φ:=by
    intro s hs
    classical
    refine⟨fun t=>if t.1=s then ⟨1 % N,Nat.mod_lt _ kE⟩ else ⟨0,kE⟩,?_⟩
    have ik:(aO.sum fun t:S=>(if t.1=s then (1 % N) else 0) •
       (⟨t.1,dG t.2⟩:G)) =
      (1 % N) • (⟨s,dG hs⟩:G):=by
     rw[Finset.sum_eq_single ⟨s,Finset.mem_coe.mp hs⟩]
     ·simp
     ·intro b _ hb;have fB:b.1 ≠ s:=fun h=>hb (bk h);simp[fB]
     ·intro h;exact absurd (aP _) h
    have mO:φ (fun t=>if t.1=s then ⟨1 % N,Nat.mod_lt _ kE⟩ else ⟨0,kE⟩) =
      aO.sum fun t:S=>
       (if t.1=s then (1 % N) else 0) • (⟨t.1,dG t.2⟩:G):=by
     refine aS rfl fun t _=> ?_
     by_cases ht:t.1=s <;> simp[ht]
    rw[mO,ik];have h1:=Nat.div_add_mod 1 N;let gs:G:=⟨s,dG hs⟩
    have:(1:ℕ) • gs=(N*(1 / N)+1 % N) • gs:=by rw[h1]
    rw[one_smul,add_smul,mul_comm,mul_smul,mN gs,smul_zero,zero_add] at this;exact this.symm
   rintro⟨g,hg⟩;refine dH (p:=fun x hx=>(⟨x,hx⟩:G) ∈ Set.range φ)
    (fun s hs=>sw s hs) h0 (fun x y hx hy ihx ihy=>uq ⟨x,hx⟩ ⟨y,hy⟩ ihx ihy)
    (fun x hx ihx=> ?_) hg
   let gx:G:=⟨x,hx⟩
   have nS : -gx=(N-1) • gx:=by
    have:(N-1) • gx+gx=0:=by
     rw[←succ_nsmul,Nat.sub_add_cancel kE,mN gx]
    exact(eq_neg_of_add_eq_zero_left this).symm
   change -gx ∈ Set.range φ;rw[nS]
   induction N-1 with
   | zero=>simpa using h0
   | succ k ih=>rw[succ_nsmul];exact uq _ _ ih ihx
  exact ql
 have jG:Finite G:=by
  let _:Finite (Fin N):=Fin.fintype N |>.finite;exact Finite.of_surjective φ ei
 refine⟨jG,hp.coprime_iff_not_dvd.mpr fun qi=> ?_⟩
 let _:Fintype G:=Fintype.ofFinite G;rw[Nat.card_eq_fintype_card] at qi
 suffices key:∀ (k:ℕ) (H:Type _) [AG H] [Fintype H],
   dm H=k → (∀x:H,∃m:ℕ,p.Coprime m ∧ m • x=0) → ¬(p ∣ k) from
  key (dm G) G rfl (fun g=>⟨M g.1,rt g.1,bk (xs g.1)⟩) qi
 intro k
 induction k using dA with
 | h k ih=>
  intro H _ _ hk hH hd
  classical
  have ur:1 < dm H:=by
   rw[hk];rcases hd with⟨c,rfl⟩
   rcases eq_or_ne c 0 with rfl|hc
   ·simp at hk
   ·exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p (dz hc))
  have:Nontrivial H:=Fintype.one_lt_card_iff_nontrivial.mp ur;obtain⟨x,hx⟩:=exists_ne (0:H)
  let K:=AddSubgroup.zmultiples x
  have io:dm H=dm (H ⧸ K)*dm K:=by
   rw[←Fintype.card_prod];symm;exact dn
    {toFun:=fun (qk:(H ⧸ K) × K)=>db qk.1+qk.2.1
     invFun:=fun a=>(dE a,⟨-db (dE a:H ⧸ K)+a,
       (dF (s:=K)).mp (dc _)⟩)
     left_inv:=fun ⟨q,l⟩=>by
      have hq:(dE (db q+l.1):H ⧸ K)=q:=
       ((dF (s:=K)).mpr (by simp[l.2])).trans (dc q)
      refine dq hq (bk ?_)
      change -db _+(db q+l.1)=l.1;rw[hq,neg_add_cancel_left]
     right_inv:=fun a=>add_neg_cancel_left _ _}
  have xS:1 < dm K:=Fintype.one_lt_card_iff_nontrivial.mpr
   ⟨⟨0,K.zero_mem⟩,⟨x,AddSubgroup.mem_zmultiples x⟩,fun h=>hx (congrArg bl h).symm⟩
  have xT:dm (H ⧸ K) < k:=by
   rw[←hk,io];exact lt_mul_of_one_lt_right Fintype.card_pos xS
  rcases hp.dvd_mul.mp (io ▸ hk ▸ hd) with C6|C7
  ·refine ih _ xT (H ⧸ K) rfl (fun q=> ?_) C6;obtain⟨y,rfl⟩:=QuotientAddGroup.mk_surjective q
   obtain⟨m,qn,lg⟩:=hH y;exact⟨m,qn,by change dE (m • y)=0;rw[lg];rfl⟩
  ·obtain⟨m,qn,lg⟩:=hH x
   have us:0 < m:=dz fun h0=>by
    rw[h0,Nat.coprime_zero_right] at qn;exact hp.ne_one qn
   let _:NeZero m:=⟨us.ne'⟩
   let ψ:ZMod m →+ K:=
    {toFun:=fun a=>⟨a.val • x,K.nsmul_mem (AddSubgroup.mem_zmultiples x) _⟩
     map_zero':=by apply bk;simp
     map_add':=fun a b=>by
      apply bk;change(a+b).val • x=a.val • x+b.val • x;rw[ZMod.val_add,←add_smul]
      conv_rhs=>rw[←Nat.div_add_mod (a.val+b.val) m]
      rw[add_smul,mul_comm m,mul_smul,lg,smul_zero,zero_add]}
   have xU:Surjective ψ:=by
    rintro⟨_,n,rfl⟩
    refine⟨(n:ZMod m),bk ?_⟩
    change(n:ZMod m).val • x=n • x;rw[←natCast_zsmul]
    have AY:0 ≤ n % (m:ℤ):=Int.emod_nonneg n (by omega)
    have en:(n % (m:ℤ)).toNat < m:=by
     have:=Int.emod_lt_of_pos n (show(0:ℤ) < m by omega);omega
    have xV:(n:ZMod m).val=(n % (m:ℤ)).toNat:=by
     have he:(((n % (m:ℤ)).toNat:ℕ):ZMod m)=(n:ZMod m):=
      (Int.cast_natCast _).symm.trans (by
       rw[Int.toNat_of_nonneg AY]
       conv_rhs=>rw[←Int.emod_add_mul_ediv n m]
       push_cast;simp)
     rw[←he,ZMod.val_natCast_of_lt en]
    rw[xV,Int.toNat_of_nonneg AY]
    conv_rhs=>rw[←Int.emod_add_mul_ediv n m]
    rw[add_smul,mul_comm (m:ℤ),mul_smul,natCast_zsmul,lg,smul_zero,add_zero]
   have ez:dm (ZMod m ⧸ ψ.ker)=dm K:=dn (QuotientAddGroup.quotientKerEquivOfSurjective ψ xU).toEquiv
   have ut:dm (ZMod m)=dm (ZMod m ⧸ ψ.ker)*dm ψ.ker:=by
    rw[←Fintype.card_prod];symm;exact dn
     {toFun:=fun (qk:(ZMod m ⧸ ψ.ker) × ψ.ker)=>db qk.1+qk.2.1
      invFun:=fun a=>(dE a,⟨-db (dE a:ZMod m ⧸ ψ.ker)+a,
        (dF (s:=ψ.ker)).mp (dc _)⟩)
      left_inv:=fun ⟨q,l⟩=>by
       have hq:(dE (db q+l.1):ZMod m ⧸ ψ.ker)=q:=
        ((dF (s:=ψ.ker)).mpr (by simp[l.2])).trans (dc q)
       refine dq hq (bk ?_)
       change -db _+(db q+l.1)=l.1;rw[hq,neg_add_cancel_left]
      right_inv:=fun a=>add_neg_cancel_left _ _}
   rw[ZMod.card,ez] at ut
   exact hp.not_dvd_one (qn.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_trans C7 ⟨dm ψ.ker,ut⟩))
lemma fv {p:ℕ} (hp:p.Prime) {A:Type*} [AG A] (h:Ss (LocalizedModule (dV p hp) A)) :
  Ss (LocalizedModule (nonZeroDivisors ℤ) A):=by
 refine dv fun x y=> ?_
 suffices h0:∀z:LocalizedModule (nonZeroDivisors ℤ) A,z=0 by rw[h0 x,h0 y]
 intro z;refine c6 (fun a t=> ?_) z;obtain⟨m,rv,lg⟩:=eC hp h a
 have xW:(m:ℤ) ≠ 0:=by
  intro h0;have:m=0:=Int.natCast_eq_zero.mp h0;rw[this,Nat.coprime_zero_right] at rv
  exact hp.ne_one rv
 have gd:(m:ℤ) ∈ nonZeroDivisors ℤ:=mem_nonZeroDivisors_of_ne_zero xW
 rw[←LocalizedModule.zero_mk t,c5]
 refine⟨⟨(m:ℤ),gd⟩,?_⟩
 simp only[smul_zero];change(m:ℤ) • (t.1 • a)=0;rw[smul_comm,natCast_zsmul,lg,smul_zero]
lemma eS {R:Type*} [CR R] {kF kG op oq qo kj kH os ot qp:Type*}
  [AG kF] [AG kG] [AG op] [AG oq] [AG qo]
  [AG kj] [AG kH] [AG os] [AG ot] [AG qp]
  [Module R kF] [Module R kG] [Module R op] [Module R oq] [Module R qo]
  [Module R kj] [Module R kH] [Module R os] [Module R ot] [Module R qp]
  (f₁:kF →ₗ[R] kG) (ki:kG →ₗ[R] op) (ou:op →ₗ[R] oq) (qq:oq →ₗ[R] qo)
  (uu:kj →ₗ[R] kH) (qr:kH →ₗ[R] os) (ov:os →ₗ[R] ot) (uv:ot →ₗ[R] qp)
  (rx:kF →ₗ[R] kj) (lh:kG →ₗ[R] kH) (m3:op →ₗ[R] os)
  (m4:oq →ₗ[R] ot) (ni:qo →ₗ[R] qp)
  (uw:uu.comp rx=lh.comp f₁) (ry:qr.comp lh=m3.comp ki)
  (rz:ov.comp m3=m4.comp ou) (ux:uv.comp m4=ni.comp qq)
  (m5:Exact f₁ ki) (uy:Exact ki ou) (uz:Exact ou qq)
  (kI:Exact uu qr) (uA:Exact qr ov) (uB:Exact ov uv)
  (gk:Surjective rx) (g4:Bijective lh) (uC:Bijective m4) (xX:Injective ni) :
  Bijective m3:=by
 refine⟨?_,?_⟩
 ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro x hx;change x=0
  have h4:m4 (ou x)=0:=by
   rw[←bE,←rz,bE,hx,map_zero]
  have m6:ou x=0:=uC.1 (h4.trans (map_zero m4).symm);obtain⟨h9,sx⟩:=(uy _).mp m6;rw[←sx] at hx ⊢
  have C8:qr (lh h9)=0:=by
   have xY:m3 (ki h9)=0:=hx;rw[←bE,ry,bE,xY]
  obtain⟨fe,ip⟩:=(kI _).mp C8;obtain⟨k0,rfl⟩:=gk fe
  have qs:lh (f₁ k0)=lh h9:=by
   rw[←bE,←uw,bE,ip]
  have:f₁ k0=h9:=g4.1 qs;rw[←this,m5.apply_apply_eq_zero]
 ·intro y;obtain⟨uD,lB⟩:=uC.2 (ov y)
  have h5:ni (qq uD)=0:=by
   rw[←bE,←ux,bE,lB,uB.apply_apply_eq_zero]
  have sy:qq uD=0:=xX (h5.trans (map_zero ni).symm);obtain⟨uE,sz⟩:=(uz _).mp sy;rw[←sz] at lB
  have kc:ov (y-m3 uE)=0:=by
   rw[map_sub,←bE,rz,bE,lB,sub_self]
  obtain⟨fs,qt⟩:=(uA _).mp kc;obtain⟨h9,rfl⟩:=g4.2 fs
  refine⟨uE+ki h9,?_⟩
  rw[map_add,←bE,←ry,bE,qt,add_sub_cancel]
lemma k8 {R:Type*} [CR R] [IsNoetherianRing R] {qu nT qv:Type*} [AG qu] [AG nT] [AG qv]
  [Module R qu] [Module R nT] [Module R qv]
  (f:qu →ₗ[R] nT) (g:nT →ₗ[R] qv) (iO:Exact f g)
  (gk:ci R qu) (C9:ci R qv) :
  ci R nT:=by
 have Ca:ci R (bJ g):=by
  have xZ:bJ g=bK f:=bI.mp iO;rw[xZ];exact cs f
 have AZ:ci R (bK g):=Module.IsNoetherian.finite R (bK g)
 have B2:ci R (nT ⧸ bJ g):=cn g.quotKerEquivRange.symm;exact cv (bJ g)
structure Ch.{w} (R:Type) [CR R] where
 X:ℕ → Type w
 instAdd:∀n,AG (X n)
 instMod:∀n,@Module R (X n) _ (instAdd n).toAddCommMonoid
 d:∀n,@LinearMap R R _ _ (RingHom.id R) (X (n+1)) (X n)
  (instAdd (n+1)).toAddCommMonoid (instAdd n).toAddCommMonoid (instMod (n+1)) (instMod n)
 dd:∀n (x:X (n+2)),d n (d (n+1) x)=0
namespace Ch
section Basic
variable {R:Type} [CR R]
instance instAddX (C:Ch.{v} R) (n:ℕ):AG (C.X n):=C.instAdd n
instance instModX (C:Ch.{v} R) (n:ℕ):Module R (C.X n):=C.instMod n
def cy (C:Ch.{v} R):∀n,Submodule R (C.X n)
 | 0=>⊤
 | n+1=>bJ (C.d n)
def bZ (C:Ch.{v} R) (n:ℕ):Submodule R (C.X n):=bK (C.d n)
def bD (C:Ch.{v} R) (n:ℕ):Submodule R (C.cy n):=(C.bZ n).comap (C.cy n).subtype
def Hl (C:Ch.{v} R) (n:ℕ):Type v:=C.cy n ⧸ C.bD n
instance instAddHomol (C:Ch.{v} R) (n:ℕ):AG (C.Hl n):=
 Submodule.Quotient.addCommGroup _
instance instModHomol (C:Ch.{v} R) (n:ℕ):Module R (C.Hl n):=
 Submodule.Quotient.module _
abbrev mkH (C:Ch.{v} R) {n:ℕ} (z:C.X n) (hz:z ∈ C.cy n):C.Hl n:=bA ⟨z,hz⟩
lemma mZ (C:Ch.{v} R) {n:ℕ} (z:C.X n) (hz:z ∈ C.cy n) :C.mkH z hz=0 ↔ ∃w:C.X (n+1),C.d n w=z:=by
 change bA (⟨z,hz⟩:C.cy n)=0 ↔ _;rw[bB];rfl
lemma mkH_sub (C:Ch.{v} R) {n:ℕ} (ia iG:C.X n) (gk:ia ∈ C.cy n) (g4:iG ∈ C.cy n) :
  C.mkH (ia-iG) (bt (C.cy n) gk g4)=C.mkH ia gk-C.mkH iG g4:=rfl
structure Hom (C D:Ch.{v} R) where
 f:∀n,C.X n →ₗ[R] D.X n
 comm:∀n (x:C.X (n+1)),f n (C.d n x)=D.d n (f (n+1) x)
def Hom.id (C:Ch.{v} R):Hom C C where
 f _:=bL
 comm _ _:=rfl
def Hom.comp {C D E:Ch.{v} R} (g:Hom D E) (f:Hom C D):Hom C E where
 f n:=(g.f n).comp (f.f n)
 comm n x:=by simp[f.comm,g.comm]
lemma Hom.map_cycles {C D:Ch.{v} R} (φ:Hom C D) :∀ {n} {z:C.X n},z ∈ C.cy n → φ.f n z ∈ D.cy n
 | 0,_,_=>trivial
 | n+1,z,hz=>by
  change D.d n (φ.f (n+1) z)=0;rw[←φ.comm n z,hz,map_zero]
def Hom.hM {C D:Ch.{v} R} (φ:Hom C D) (n:ℕ) :C.Hl n →ₗ[R] D.Hl n:=Submodule.mapQ (C.bD n) (D.bD n)
  (LinearMap.codRestrict (D.cy n) ((φ.f n).comp (C.cy n).subtype) (fun z=>φ.map_cycles z.2))
  (by
   rintro⟨z,hz⟩ hw
   rcases hw with⟨w,hw⟩
   exact⟨φ.f (n+1) w,(φ.comm n w).symm.trans (congrArg (φ.f n) hw)⟩)
lemma Hom.hY {C D:Ch.{v} R} (φ:Hom C D) {n:ℕ} (z:C.X n) (hz:z ∈ C.cy n) :
  φ.hM n (C.mkH z hz)=D.mkH (φ.f n z) (φ.map_cycles hz):=rfl
lemma Hom.hO (C:Ch.{v} R) (n:ℕ) :(Hom.id C).hM n=bL:=by
 apply LinearMap.ext;intro c
 rcases bz _ c with⟨⟨_,_⟩,rfl⟩;rfl
lemma Hom.hZ {C D E:Ch.{v} R} (g:Hom D E) (f:Hom C D) (n:ℕ) :
  (g.comp f).hM n=(g.hM n).comp (f.hM n):=by
 apply LinearMap.ext;intro c
 rcases bz _ c with⟨⟨_,_⟩,rfl⟩;rfl
structure Htpy {C D:Ch.{v} R} (φ ψ:Hom C D) where
 h:∀n,C.X n →ₗ[R] D.X (n+1)
 eq_zero:∀x:C.X 0,D.d 0 (h 0 x)=φ.f 0 x-ψ.f 0 x
 eq_succ:∀n (x:C.X (n+1)),D.d (n+1) (h (n+1) x)+h n (C.d n x)=φ.f (n+1) x-ψ.f (n+1) x
lemma Htpy.homolMap_eq {C D:Ch.{v} R} {φ ψ:Hom C D} (H:Htpy φ ψ) (n:ℕ) :φ.hM n=ψ.hM n:=by
 apply LinearMap.ext;intro c
 rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
 change D.mkH (φ.f n z) (φ.map_cycles hz)=D.mkH (ψ.f n z) (ψ.map_cycles hz)
 rw[←sub_eq_zero,←mkH_sub,mZ]
 cases n with
 | zero=>exact⟨H.h 0 z,H.eq_zero z⟩
 | succ m=>
  refine⟨H.h (m+1) z,?_⟩
  have qb:C.d m z=0:=hz;have h1:=H.eq_succ m z;rw[qb,map_zero,add_zero] at h1;exact h1
structure SES (A B Q:Ch.{v} R) where
 i:Hom A B
 p:Hom B Q
 inj:∀n,Injective (i.f n)
 surj:∀n,Surjective (p.f n)
 ex:∀n,Exact (i.f n) (p.f n)
lemma SES.conn_exists {A B Q:Ch.{v} R} (S:SES A B Q) (n:ℕ) (z:Q.cy (n+1)) :
  ∃a:A.cy n,∃b:B.X (n+1),S.p.f (n+1) b=z.1 ∧ S.i.f n a.1=B.d n b:=by
 obtain⟨b,hb⟩:=S.surj (n+1) z.1
 have sA:S.p.f n (B.d n b)=0:=by rw[S.p.comm n b,hb];exact z.2
 obtain⟨a,ha⟩:=(S.ex n _).mp sA
 have jX:a ∈ A.cy n:=by
  cases n with
  | zero=>trivial
  | succ m=>apply S.inj m;rw[map_zero,S.i.comm m a,ha,B.dd m b]
 exact⟨⟨a,jX⟩,b,hb,ha⟩
lemma SES.conn_unique {A B Q:Ch.{v} R} (S:SES A B Q) {n:ℕ}
  {z:Q.X (n+1)} {k0 h9:A.X n} (jH:k0 ∈ A.cy n) (m5:h9 ∈ A.cy n)
  {fe fs:B.X (n+1)} (ip:S.p.f (n+1) fe=z) (kI:S.p.f (n+1) fs=z)
  (nj:S.i.f n k0=B.d n fe) (nk:S.i.f n h9=B.d n fs) :
  A.mkH k0 jH=A.mkH h9 m5:=by
 rw[←sub_eq_zero,←mkH_sub,mZ]
 have ow:S.p.f (n+1) (fe-fs)=0:=by rw[map_sub,ip,kI,sub_self]
 obtain⟨w,hw⟩:=(S.ex (n+1) _).mp ow
 refine⟨w,S.inj n ?_⟩
 rw[S.i.comm n w,hw,map_sub,map_sub,nj,nk]
noncomputable def SES.conn {A B Q:Ch.{v} R} (S:SES A B Q) (n:ℕ) :Q.Hl (n+1) →ₗ[R] A.Hl n:=
 Submodule.liftQ (Q.bD (n+1))
  {toFun:=fun z=>A.mkH (S.conn_exists n z).choose.1 (S.conn_exists n z).choose.2
   map_add':=fun ia iG=>by
    rcases (S.conn_exists n (ia+iG)).choose_spec with⟨b,hb,ha⟩
    rcases (S.conn_exists n ia).choose_spec with⟨fe,ip,jH⟩
    rcases (S.conn_exists n iG).choose_spec with⟨fs,kI,m5⟩
    exact S.conn_unique (S.conn_exists n (ia+iG)).choose.2
     (bs _ (S.conn_exists n ia).choose.2 (S.conn_exists n iG).choose.2) hb
     (by change S.p.f (n+1) (fe+fs)=ia.1+iG.1;rw[map_add,ip,kI]) ha (by rw[map_add,map_add,jH,m5])
   map_smul':=fun r z=>by
    rcases (S.conn_exists n (r • z)).choose_spec with⟨b,hb,ha⟩
    rcases (S.conn_exists n z).choose_spec with⟨fe,ip,jH⟩
    exact S.conn_unique (S.conn_exists n (r • z)).choose.2
     (bu _ r (S.conn_exists n z).choose.2) hb
     (by rw[map_smul,ip];rfl) ha (by rw[map_smul,map_smul,jH])}
  (by
   rintro⟨z,hz⟩ hw
   rcases hw with⟨w,hw⟩
   obtain⟨bw,rfl⟩:=S.surj (n+2) w
   rcases (S.conn_exists n ⟨z,hz⟩).choose_spec with⟨fe,ip,jH⟩
   exact S.conn_unique (S.conn_exists n ⟨z,hz⟩).choose.2 (bq _) ip
    ((S.p.comm (n+1) bw).trans hw) jH (by rw[map_zero,B.dd n bw]))
lemma SES.conn_spec {A B Q:Ch.{v} R} (S:SES A B Q) {n:ℕ} (z:Q.X (n+1)) (hz:z ∈ Q.cy (n+1))
  (a:A.X n) (ha:a ∈ A.cy n) (b:B.X (n+1))
  (hb:S.p.f (n+1) b=z) (sB:S.i.f n a=B.d n b) :
  S.conn n (Q.mkH z hz)=A.mkH a ha:=by
 rcases (S.conn_exists n ⟨z,hz⟩).choose_spec with⟨fe,ip,jH⟩
 exact S.conn_unique (S.conn_exists n ⟨z,hz⟩).choose.2 ha ip hb jH sB
lemma SES.exact_i_p {A B Q:Ch.{v} R} (S:SES A B Q) (n:ℕ) :Exact (S.i.hM n) (S.p.hM n):=by
 rw[bI];apply Submodule.ext;intro c
 rcases bz _ c with⟨⟨b,hb⟩,rfl⟩
 change(S.p.hM n (B.mkH b hb)=0) ↔ (∃x,S.i.hM n x=B.mkH b hb);rw[Hom.hY,mZ];constructor
 ·rintro⟨qw,lP⟩;obtain⟨bw,rfl⟩:=S.surj (n+1) qw
  have ow:S.p.f n (b-B.d n bw)=0:=by
   rw[map_sub,S.p.comm n bw,lP,sub_self]
  obtain⟨a,ha⟩:=(S.ex n _).mp ow
  have jX:a ∈ A.cy n:=by
   cases n with
   | zero=>trivial
   | succ m=>
    apply S.inj m;have Cb:B.d m b=0:=hb;rw[map_zero,S.i.comm m a,ha,map_sub,Cb,B.dd m bw,sub_zero]
  refine⟨A.mkH a jX,?_⟩
  rw[Hom.hY,eq_comm,←sub_eq_zero,←mkH_sub,mZ];exact⟨bw,by rw[ha];abel⟩
 ·rintro⟨ca,sC⟩
  revert sC;rcases bz _ ca with⟨⟨a,ha⟩,rfl⟩
  intro h
  have h0:B.mkH (b-S.i.f n a) (bt (B.cy n) hb (S.i.map_cycles ha))=0:=by
   rw[mkH_sub];change B.mkH b hb-S.i.hM n (A.mkH a ha)=0;rw[h,sub_self]
  rw[mZ] at h0
  rcases h0 with⟨bw,sD⟩
  refine⟨S.p.f (n+1) bw,?_⟩
  rw[←S.p.comm n bw,sD,map_sub,(S.ex n).apply_apply_eq_zero,sub_zero]
lemma SES.exact_p_conn {A B Q:Ch.{v} R} (S:SES A B Q) (n:ℕ) :Exact (S.p.hM (n+1)) (S.conn n):=by
 rw[bI];apply Submodule.ext;intro c
 rcases bz _ c with⟨⟨q,hq⟩,rfl⟩
 change S.conn n (Q.mkH q hq)=0 ↔ ∃cb,S.p.hM (n+1) cb=Q.mkH q hq;constructor
 ·intro h0;obtain⟨b,rfl⟩:=S.surj (n+1) q
  have sA:S.p.f n (B.d n b)=0:=by rw[S.p.comm n b];exact hq
  obtain⟨a,ha⟩:=(S.ex n _).mp sA
  have jX:a ∈ A.cy n:=by
   cases n with
   | zero=>trivial
   | succ m=>apply S.inj m;rw[map_zero,S.i.comm m a,ha,B.dd m b]
  rw[S.conn_spec _ hq a jX b rfl ha,mZ] at h0
  rcases h0 with⟨aw,y1⟩
  have mP:b-S.i.f (n+1) aw ∈ B.cy (n+1):=by
   change B.d n (b-S.i.f (n+1) aw)=0;rw[map_sub,←S.i.comm n aw,y1,←ha,sub_self]
  refine⟨B.mkH (b-S.i.f (n+1) aw) mP,?_⟩
  rw[Hom.hY];congr 1;rw[map_sub,(S.ex (n+1)).apply_apply_eq_zero,sub_zero]
 ·rintro⟨cb,sE⟩;rw[←sE]
  rcases bz _ cb with⟨⟨b,hb⟩,rfl⟩
  exact S.conn_spec (S.p.f (n+1) b) (S.p.map_cycles hb) 0 (bq _) b rfl
   (by rw[map_zero];exact(show B.d n b=0 from hb).symm)
lemma SES.exact_conn_i {A B Q:Ch.{v} R} (S:SES A B Q) (n:ℕ) :Exact (S.conn n) (S.i.hM n):=by
 rw[bI];apply Submodule.ext;intro c
 rcases bz _ c with⟨⟨a,ha⟩,rfl⟩
 change S.i.hM n (A.mkH a ha)=0 ↔ ∃cq,S.conn n cq=A.mkH a ha;rw[Hom.hY,mZ];constructor
 ·rintro⟨b,hb⟩
  have ox:S.p.f (n+1) b ∈ Q.cy (n+1):=by
   change Q.d n (S.p.f (n+1) b)=0;rw[←S.p.comm n b,hb,(S.ex n).apply_apply_eq_zero]
  exact⟨Q.mkH (S.p.f (n+1) b) ox,S.conn_spec _ ox a ha b rfl hb.symm⟩
 ·rintro⟨cq,Cc⟩
  revert Cc;rcases bz _ cq with⟨⟨q,hq⟩,rfl⟩
  intro h;obtain⟨b,rfl⟩:=S.surj (n+1) q
  have sA:S.p.f n (B.d n b)=0:=by rw[S.p.comm n b];exact hq
  obtain⟨oy,oz⟩:=(S.ex n _).mp sA
  have mQ:oy ∈ A.cy n:=by
   cases n with
   | zero=>trivial
   | succ m=>apply S.inj m;rw[map_zero,S.i.comm m oy,oz,B.dd m b]
  rw[S.conn_spec _ hq oy mQ b rfl oz] at h
  have kc:A.mkH (a-oy) (bt (A.cy n) ha mQ)=0:=by
   rw[mkH_sub A a oy ha mQ,h,sub_self]
  rw[mZ] at kc
  rcases kc with⟨aw,y1⟩
  refine⟨b+S.i.f (n+1) aw,?_⟩
  rw[map_add,←oz,←S.i.comm n aw,y1,←S.i.f n |>.map_add,add_sub_cancel]
lemma SES.surj_p_zero {A B Q:Ch.{v} R} (S:SES A B Q) :Surjective (S.p.hM 0):=by
 intro c
 rcases bz _ c with⟨⟨q,_⟩,rfl⟩
 obtain⟨b,rfl⟩:=S.surj 0 q;exact⟨B.mkH b trivial,rfl⟩
lemma SES.conn_natural {kF kj mR kG kH oA:Ch.{v} R} (eO:SES kF kj mR) (fw:SES kG kH oA)
  (α:Hom kF kG) (β:Hom kj kH) (γ:Hom mR oA)
  (hi:∀n,fw.i.f n ∘ α.f n=β.f n ∘ eO.i.f n)
  (hp:∀n,fw.p.f n ∘ β.f n=γ.f n ∘ eO.p.f n) (n:ℕ) :
  (fw.conn n).comp (γ.hM (n+1))=(α.hM n).comp (eO.conn n):=by
 apply LinearMap.ext;intro c
 rcases bz _ c with⟨⟨q,hq⟩,rfl⟩
 obtain⟨b,rfl⟩:=eO.surj (n+1) q
 have sA:eO.p.f n (kj.d n b)=0:=by rw[eO.p.comm n b];exact hq
 obtain⟨a,ha⟩:=(eO.ex n _).mp sA
 have jX:a ∈ kF.cy n:=by
  cases n with
  | zero=>trivial
  | succ m=>apply eO.inj m;rw[map_zero,eO.i.comm m a,ha,kj.dd m b]
 change fw.conn n (γ.hM (n+1) (mR.mkH (eO.p.f (n+1) b) hq)) =
  α.hM n (eO.conn n (mR.mkH (eO.p.f (n+1) b) hq))
 rw[Hom.hY,eO.conn_spec _ hq a jX b rfl ha,Hom.hY]
 refine fw.conn_spec _ (γ.map_cycles hq) (α.f n a) (α.map_cycles jX) (β.f (n+1) b) ?_ ?_
 ·exact congrFun (hp (n+1)) b
 ·rw[←β.comm n b,←ha];exact congrFun (hi n) a
lemma SES.homolMap_bijective_of_two {kF kj mR kG kH oA:Ch.{v} R} (eO:SES kF kj mR) (fw:SES kG kH oA)
  (α:Hom kF kG) (β:Hom kj kH) (γ:Hom mR oA)
  (hi:∀n,(fw.i.f n).comp (α.f n)=(β.f n).comp (eO.i.f n))
  (hp:∀n,(fw.p.f n).comp (β.f n)=(γ.f n).comp (eO.p.f n)) :
  ((∀n,Bijective (α.hM n)) → (∀n,Bijective (β.hM n)) → ∀n,Bijective (γ.hM n)) ∧
  ((∀n,Bijective (α.hM n)) → (∀n,Bijective (γ.hM n)) →
   ∀n,Bijective (β.hM n)):=by
 have qx:∀n,(fw.i.hM n).comp (α.hM n) =
   (β.hM n).comp (eO.i.hM n):=by
  intro n;apply LinearMap.ext;intro c
  rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
  exact congrArg bA (bk (LinearMap.congr_fun (hi n) z))
 have xt:∀n,(fw.p.hM n).comp (β.hM n) =
   (γ.hM n).comp (eO.p.hM n):=by
  intro n;apply LinearMap.ext;intro c
  rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
  exact congrArg bA (bk (LinearMap.congr_fun (hp n) z))
 have xu:∀n,(fw.conn n).comp (γ.hM (n+1)) =
   (α.hM n).comp (eO.conn n):=
  SES.conn_natural eO fw α β γ (fun n=>funext fun x=>LinearMap.congr_fun (hi n) x)
   (fun n=>funext fun x=>LinearMap.congr_fun (hp n) x)
 let nU:∀ (M:Type v) [AG M] [Module R M],M →ₗ[R] PUnit.{v+1}:=
  fun _ _ _=>0
 have exEnd:∀ {M N:Type v} [AG M] [AG N] [Module R M] [Module R N]
   (f:M →ₗ[R] N),Surjective f → Exact f (nU N):=by
  intro M N _ _ _ _ f hf;rw[bI,LinearMap.range_eq_top.mpr hf];ext x;simp[nU]
 refine⟨fun hα hβ n=> ?_,fun hα hγ n=> ?_⟩
 ·cases n with
  | zero=>
   exact eS (eO.i.hM 0) (eO.p.hM 0) (nU _) (0:_ →ₗ[R] PUnit)
    (fw.i.hM 0) (fw.p.hM 0) (nU _) (0:_ →ₗ[R] PUnit)
    (α.hM 0) (β.hM 0) (γ.hM 0) bL bL
    (qx 0) (xt 0) rfl rfl
    (eO.exact_i_p 0) (exEnd _ eO.surj_p_zero)
    (bI.mpr (by ext x;simp))
    (fw.exact_i_p 0) (exEnd _ fw.surj_p_zero)
    (bI.mpr (by ext x;simp))
    (hα 0).2 (hβ 0) bijective_id injective_id
  | succ m=>
   exact eS
    (eO.i.hM (m+1)) (eO.p.hM (m+1)) (eO.conn m) (eO.i.hM m)
    (fw.i.hM (m+1)) (fw.p.hM (m+1)) (fw.conn m) (fw.i.hM m)
    (α.hM (m+1)) (β.hM (m+1)) (γ.hM (m+1))
    (α.hM m) (β.hM m)
    (qx (m+1)) (xt (m+1)) (xu m) (qx m)
    (eO.exact_i_p (m+1)) (eO.exact_p_conn m) (eO.exact_conn_i m)
    (fw.exact_i_p (m+1)) (fw.exact_p_conn m) (fw.exact_conn_i m)
    (hα (m+1)).2 (hβ (m+1)) (hα m) (hβ m).1
 ·cases n with
  | zero=>
   exact eS
    (eO.conn 0) (eO.i.hM 0) (eO.p.hM 0) (nU _)
    (fw.conn 0) (fw.i.hM 0) (fw.p.hM 0) (nU _)
    (γ.hM 1) (α.hM 0) (β.hM 0) (γ.hM 0) bL
    (xu 0) (qx 0) (xt 0) rfl
    (eO.exact_conn_i 0) (eO.exact_i_p 0) (exEnd _ eO.surj_p_zero)
    (fw.exact_conn_i 0) (fw.exact_i_p 0) (exEnd _ fw.surj_p_zero)
    (hγ 1).2 (hα 0) (hγ 0) injective_id
  | succ m=>
   exact eS
    (eO.conn (m+1)) (eO.i.hM (m+1)) (eO.p.hM (m+1)) (eO.conn m)
    (fw.conn (m+1)) (fw.i.hM (m+1)) (fw.p.hM (m+1)) (fw.conn m)
    (γ.hM (m+2)) (α.hM (m+1)) (β.hM (m+1))
    (γ.hM (m+1)) (α.hM m)
    (xu (m+1)) (qx (m+1)) (xt (m+1)) (xu m)
    (eO.exact_conn_i (m+1)) (eO.exact_i_p (m+1)) (eO.exact_p_conn m)
    (fw.exact_conn_i (m+1)) (fw.exact_i_p (m+1)) (fw.exact_p_conn m)
    (hγ (m+2)).2 (hα (m+1)) (hγ (m+1)) (hα m).1
lemma SES.euler_eq {A B Q:Ch.{v} ℚ} (S:SES A B Q) (D:ℕ) (uG:∀n,ci ℚ (A.Hl n)) (sF:∀n,ci ℚ (Q.Hl n))
  (uH:∀n,D < n → Ss (A.Hl n))
  (rA:∀n,D < n → Ss (Q.Hl n)) :
  (∀n,ci ℚ (B.Hl n)) ∧
  (∀n,D < n → Ss (B.Hl n)) ∧
  (b6 (D+1)).sum (fun n=>(-1:ℤ) ^ n*(cj ℚ (B.Hl n):ℤ)) =
   (b6 (D+1)).sum (fun n=>(-1:ℤ) ^ n*(cj ℚ (A.Hl n):ℤ)) +
   (b6 (D+1)).sum (fun n=>(-1:ℤ) ^ n*(cj ℚ (Q.Hl n):ℤ)):=by
 have uI:∀n,ci ℚ (B.Hl n):=fun n=>k8 (S.i.hM n) (S.p.hM n) (S.exact_i_p n) (uG n) (sF n)
 have uJ:∀n,D < n → Ss (B.Hl n):=by
  intro n hn;have:=uH n hn;have:=rA n hn
  refine dv fun x y=> ?_
  suffices h0:∀z:B.Hl n,z=0 by rw[h0 x,h0 y]
  intro z;have Cd:S.p.hM n z=0:=du _ _;obtain⟨a,ha⟩:=(S.exact_i_p n _).mp Cd;rw[←ha]
  rw[du a 0,map_zero]
 refine⟨uI,uJ,?_⟩
 let rkI:ℕ → ℤ:=fun n=>(cj ℚ (bK (S.i.hM n)):ℤ);let rkP:ℕ → ℤ:=fun n=>(cj ℚ (bK (S.p.hM n)):ℤ)
 let rkC:ℕ → ℤ:=fun n=>(cj ℚ (bK (S.conn n)):ℤ)
 have rk_add:∀ {U V:Type v} [AG U] [AG V] [Module ℚ U] [Module ℚ V]
   [ci ℚ U] (f:U →ₗ[ℚ] V),
   (cj ℚ U:ℤ) =(cj ℚ (bK f):ℤ) +
    (cj ℚ (bJ f):ℤ):=by
  intro U V _ _ _ _ _ f;have h1:=Submodule.finrank_quotient_add_finrank (bJ f)
  rw[LinearEquiv.finrank_eq f.quotKerEquivRange] at h1
  exact_mod_cast h1.symm
 have hB:∀n,(cj ℚ (B.Hl n):ℤ)=rkP n+rkI n:=by
  intro n;have:=uI n;rw[rk_add (S.p.hM n),bI.mp (S.exact_i_p n)]
 have hA:∀n,(cj ℚ (A.Hl n):ℤ)=rkI n+rkC n:=by
  intro n;have:=uG n;rw[rk_add (S.i.hM n),bI.mp (S.exact_conn_i n)]
 have Ce:(cj ℚ (Q.Hl 0):ℤ)=rkP 0:=by
  have:=sF 0;change _=(cj ℚ (bK (S.p.hM 0)):ℤ)
  rw[LinearMap.range_eq_top.mpr S.surj_p_zero,finrank_top]
 have Cf:∀n,(cj ℚ (Q.Hl (n+1)):ℤ)=rkC n+rkP (n+1):=by
  intro n;have:=sF (n+1);rw[rk_add (S.conn n),bI.mp (S.exact_p_conn n)]
 have Cg:rkC D=0:=by
  have:=rA (D+1) (Nat.lt_succ_self D)
  have:Ss (bK (S.conn D)):=by
   refine dv fun a b=>bk ?_
   rcases a with⟨_,x,rfl⟩;rcases b with⟨_,y,rfl⟩
   rw[du x y]
  simp[rkC,Module.finrank_zero_of_subsingleton]
 have sG:∀k,(b6 (k+1)).sum (fun n=>(-1:ℤ) ^ n*(rkP n+rkI n)) -
   (b6 (k+1)).sum (fun n=>(-1:ℤ) ^ n*(rkI n+rkC n)) -
   (b6 (k+1)).sum (fun n=>(-1:ℤ) ^ n*(cj ℚ (Q.Hl n):ℤ)) =
   (-1:ℤ) ^ (k+1)*rkC k:=by
  intro k
  induction k with
  | zero=>
   rw[Finset.sum_range_one,Finset.sum_range_one,Finset.sum_range_one,Ce];norm_num;ring
  | succ m ih=>
   rw[Finset.sum_range_succ _ (m+1),Finset.sum_range_succ _ (m+1),
    Finset.sum_range_succ _ (m+1),Cf m]
   have hs:(-1:ℤ) ^ (m+1+1) = -((-1:ℤ) ^ (m+1)):=by rw[pow_succ];ring
   rw[hs];linear_combination ih
 have hD:=sG D;rw[Cg,mul_zero] at hD;simp only[←hB,←hA] at hD;linarith
end Basic
end Ch
structure SS0.{w} where
 obj:ℕ → Type w
 fc:∀ {n:ℕ},Fin (n+2) → obj (n+1) → obj n
 dg:∀ {n:ℕ},Fin (n+1) → obj n → obj (n+1)
 fF:∀ {n:ℕ} (i j:Fin (n+2)),i ≤ j → ∀ (x:obj (n+2)),
  fc i (fc j.succ x)=fc j (fc i.castSucc x)
 face_degen_lt:∀ {n:ℕ} (i j:Fin (n+1)),i ≤ j → ∀ (x:obj (n+1)),
  fc i.castSucc.castSucc (dg j.succ x)=dg j (fc i.castSucc x)
 face_degen_eq:∀ {n:ℕ} (i:Fin (n+1)) (x:obj n),
  fc i.castSucc (dg i x)=x
 face_degen_succ:∀ {n:ℕ} (i:Fin (n+1)) (x:obj n),
  fc i.succ (dg i x)=x
 face_degen_gt:∀ {n:ℕ} (i j:Fin (n+1)),j ≤ i → ∀ (x:obj (n+1)),
  fc i.succ.succ (dg j.castSucc x)=dg j (fc i.succ x)
 dD:∀ {n:ℕ} (i j:Fin (n+1)),i ≤ j → ∀ (x:obj n),
  dg i.castSucc (dg j x)=dg j.succ (dg i x)
private lemma val_sAbove {n:ℕ} (i:Fin (n+1)) (t:Fin n) :
  (i.succAbove t).1=if t.1 < i.1 then t.1 else t.1+1:=by
 by_cases h:t.castSucc < i
 ·rw[Fin.succAbove_of_castSucc_lt i t h,if_pos (show t.1 < i.1 from h),ap]
 ·rw[Fin.succAbove_of_le_castSucc i t (not_lt.mp h),if_neg (show ¬(t.1 < i.1) from h),
   ao]
private lemma val_pAbove {n:ℕ} (i:Fin n) (t:Fin (n+1)) :
  (i.predAbove t).1=if t.1 ≤ i.1 then t.1 else t.1-1:=by
 by_cases h:i.castSucc < t
 ·have y2:¬(t.1 ≤ i.1):=not_le_of_gt (show i.1 < t.1 from h)
  have nl:t ≠ 0:=fun e=>by subst e;exact Nat.not_lt_zero _ (show i.1 < 0 from h)
  rw[Fin.predAbove_of_castSucc_lt i t h,if_neg y2,Fin.val_pred t nl]
 ·have fL:t.1 ≤ i.1:=not_lt.mp h
  rw[Fin.predAbove_of_le_castSucc i t (not_lt.mp h),if_pos fL,Fin.coe_castPred t]
private lemma predAbove_castSucc_succAbove {n:ℕ} (j:Fin (n+1)) (t:Fin (n+1)) :
  j.predAbove (j.castSucc.succAbove t)=t:=by
 have:=j.2;have:=t.2
 ext;simp only[val_pAbove,val_sAbove,ap];split_ifs <;> omega
private lemma sAboveMono {n:ℕ} (i:Fin (n+1)):Monotone i.succAbove:=by
 intro a b fi;have:a.1 ≤ b.1:=fi
 rw[aL,val_sAbove,val_sAbove];split_ifs <;> omega
private lemma pAboveMono {n:ℕ} (i:Fin n):Monotone i.predAbove:=
 (Fin.predAboveOrderHom i).monotone
def SS0.ofContra (obj:ℕ → Type v)
  (map:∀ {m n:ℕ},(θ:Fin (m+1) → Fin (n+1)) → Monotone θ → obj n → obj m)
  (map_id:∀ {n:ℕ} (x:obj n),map id monotone_id x=x)
  (map_comp:∀ {k m n:ℕ} (dX:Fin (k+1) → Fin (m+1)) (gk:Monotone dX)
   (eb:Fin (m+1) → Fin (n+1)) (g4:Monotone eb) (x:obj n),
   map dX gk (map eb g4 x)=map (eb ∘ dX) (g4.comp gk) x):SS0.{v}:=by
 have map_congr:∀ {m n:ℕ} (dX eb:Fin (m+1) → Fin (n+1))
   (gk:Monotone dX) (g4:Monotone eb) (x:obj n),
   (∀t,dX t=eb t) → map dX gk x=map eb g4 x:=by
  intro m n dX eb gk g4 x h;cases funext h;rfl
 refine
  {obj:=obj
   fc:=fun i x=>map i.succAbove (sAboveMono _) x
   dg:=fun i x=>map i.predAbove (pAboveMono _) x
   fF:= ?_
   face_degen_lt:= ?_
   face_degen_eq:=fun i x=> ?_
   face_degen_succ:=fun i x=> ?_
   face_degen_gt:= ?_
   dD:= ?_}
 ·intro _ i j eL x;rw[map_comp,map_comp];refine map_congr _ _ _ _ _ fun t=> ?_
  have:i.1 ≤ j.1:=eL
  ext;simp only[cJ,val_sAbove,ao,ap]
  split_ifs <;> omega
 ·intro _ i j eL x;rw[map_comp,map_comp];refine map_congr _ _ _ _ _ fun t=> ?_
  have:i.1 ≤ j.1:=eL
  ext;simp only[cJ,val_sAbove,val_pAbove,ao,ap]
  split_ifs <;> omega
 ·rw[map_comp];conv_rhs=>rw[←map_id x]
  refine map_congr _ _ _ _ _ fun t=> ?_
  ext;simp only[cJ,val_sAbove,val_pAbove,ap,id_eq]
  split_ifs <;> omega
 ·rw[map_comp];conv_rhs=>rw[←map_id x]
  refine map_congr _ _ _ _ _ fun t=> ?_
  ext;simp only[cJ,val_sAbove,val_pAbove,ao,id_eq]
  split_ifs <;> omega
 ·intro _ i j eL x;rw[map_comp,map_comp];refine map_congr _ _ _ _ _ fun t=> ?_
  have:j.1 ≤ i.1:=eL
  ext;simp only[cJ,val_sAbove,val_pAbove,ao,ap]
  split_ifs <;> omega
 ·intro _ i j eL x;rw[map_comp,map_comp];refine map_congr _ _ _ _ _ fun t=> ?_
  have:i.1 ≤ j.1:=eL
  ext;simp only[cJ,val_pAbove,ao,ap]
  split_ifs <;> omega
namespace SS0
lemma face_face_lt (K:SS0.{v}) {n:ℕ} {a b:Fin (n+3)} (fi:a < b) (x:K.obj (n+2)) :
  K.fc ⟨a.1,by have:=a.2;have:=b.2;have:a.1 < b.1:=fi;omega⟩ (K.fc b x) =
   K.fc ⟨b.1-1,by have:=b.2;omega⟩ (K.fc a x):=by
 have en:a.1 < b.1:=fi;let i:Fin (n+2):=⟨a.1,by have:=b.2;omega⟩
 let j:Fin (n+2):=⟨b.1-1,by have:=b.2;omega⟩;have eL:i ≤ j:=aL.mpr (by change a.1 ≤ b.1-1;omega)
 have hb:j.succ=b:=al (by change b.1-1+1=b.1;omega);have ha:i.castSucc=a:=al rfl
 have h0:=K.fF i j eL x;rw[hb,ha] at h0;exact h0
lemma face_degen_of_lt (K:SS0.{v}) {n:ℕ} (i:Fin (n+3)) (j:Fin (n+2))
  (eL:i.1 < j.1) (x:K.obj (n+1)) :
  K.fc i (K.dg j x) =
   K.dg ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x):=by
 have Ci:=j.2;let i':Fin (n+1):=⟨i.1,by have:=j.2;omega⟩
 let j':Fin (n+1):=⟨j.1-1,by have:=j.2;omega⟩;have en:i' ≤ j':=aL.mpr (by dsimp only[i',j'];omega)
 have hi:i'.castSucc.castSucc=i:=al rfl;have hj:j'.succ=j:=al (by change j.1-1+1=j.1;omega)
 have h0:=K.face_degen_lt i' j' en x;rw[hi,hj] at h0;exact h0
lemma face_degen_of_gt (K:SS0.{v}) {n:ℕ} (i:Fin (n+3)) (j:Fin (n+2))
  (eL:j.1+1 < i.1) (x:K.obj (n+1)) :
  K.fc i (K.dg j x) =
   K.dg ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x):=by
 have l8:=i.2;let i':Fin (n+1):=⟨i.1-2,by have:=i.2;omega⟩
 let j':Fin (n+1):=⟨j.1,by have:=i.2;omega⟩;have en:j' ≤ i':=aL.mpr (by dsimp only[i',j'];omega)
 have hi:i'.succ.succ=i:=al (by change i.1-2+1+1=i.1;omega)
 have kk:i'.succ=⟨i.1-1,by have:=i.2;omega⟩:=al (by dsimp only[i'];change i.1-2+1=i.1-1;omega)
 have hj:j'.castSucc=j:=al rfl;have h0:=K.face_degen_gt i' j' en x;rw[hi,kk,hj] at h0;exact h0
def pt (K:SS0.{v}) (v:K.obj 0):∀n,K.obj n
 | 0=>v
 | n+1=>K.dg 0 (K.pt v n)
lemma fT (K:SS0.{v}) (v:K.obj 0) :∀ {n:ℕ} (i:Fin (n+2)),K.fc i (K.pt v (n+1))=K.pt v n
 | 0,i=>by
  fin_cases i
  ·exact K.face_degen_eq 0 v
  ·exact K.face_degen_succ 0 v
 | n+1,i=>by
  by_cases h0:i.1=0
  ·have:i=(0:Fin (n+2)).castSucc:=al h0;rw[this];exact K.face_degen_eq 0 (K.pt v (n+1))
  ·by_cases h1:i.1=1
   ·have:i=(0:Fin (n+2)).succ:=al h1;rw[this];exact K.face_degen_succ 0 (K.pt v (n+1))
   ·change K.fc i (K.dg 0 (K.pt v (n+1)))=_
    rw[K.face_degen_of_gt i 0 (by change 0+1 < i.1;omega),K.fT v];rfl
lemma degen_pt (K:SS0.{v}) (v:K.obj 0) :∀ {n:ℕ} (i:Fin (n+1)),K.dg i (K.pt v n)=K.pt v (n+1)
 | 0,i=>by
  have:i=0:=Fin.eq_zero i;subst this;rfl
 | n+1,i=>by
  by_cases h0:i.1=0
  ·have:i=0:=al h0;subst this;rfl
  ·let j:Fin (n+1):=⟨i.1-1,by omega⟩
   have hj:j.succ=i:=al (by dsimp only[j];change i.1-1+1=i.1;omega);rw[←hj]
   change K.dg j.succ (K.dg 0 (K.pt v n))=K.dg 0 (K.pt v (n+1))
   have h0:=K.dD (0:Fin (n+1)) j (aN j) (K.pt v n);have Cj:(0:Fin (n+1)).castSucc=(0:Fin (n+2)):=rfl
   rw[Cj,K.degen_pt v] at h0;exact h0.symm
structure SSHom (K L:SS0.{v}) where
 app:∀n,K.obj n → L.obj n
 map_face:∀ {n} (i:Fin (n+2)) (x:K.obj (n+1)),
  app n (K.fc i x)=L.fc i (app (n+1) x)
 map_degen:∀ {n} (i:Fin (n+1)) (x:K.obj n),
  app (n+1) (K.dg i x)=L.dg i (app n x)
def SSHom.id (K:SS0.{v}):SSHom K K where
 app _:=_root_.id
 map_face _ _:=rfl
 map_degen _ _:=rfl
def SSHom.comp {K L M:SS0.{v}} (g:SSHom L M) (f:SSHom K L):SSHom K M where
 app n:=g.app n ∘ f.app n
 map_face i x:=by simp[f.map_face,g.map_face]
 map_degen i x:=by simp[f.map_degen,g.map_degen]
lemma SSHom.map_pt {K L:SS0.{v}} (f:SSHom K L) (v:K.obj 0) :∀n,f.app n (K.pt v n)=L.pt (f.app 0 v) n
 | 0=>rfl
 | n+1=>by simp[pt,f.map_degen,f.map_pt v n]
def Pt:SS0.{v} where
 obj _:=PUnit.{v+1}
 fc _ _:=dj
 dg _ _:=dj
 fF _ _ _ _:=rfl
 face_degen_lt _ _ _ _:=rfl
 face_degen_eq _ _:=rfl
 face_degen_succ _ _:=rfl
 face_degen_gt _ _ _ _:=rfl
 dD _ _ _ _:=rfl
def toPt (K:SS0.{v}):SSHom K Pt.{v} where
 app _ _:=dj
 map_face _ _:=rfl
 map_degen _ _:=rfl
def dQ (q:ℕ):SS0.{v}:=SS0.ofContra
  (fun n=>ULift.{v} {θ:Fin (n+1) → Fin (q+1) // Monotone θ})
  (fun α hα x=>⟨⟨x.down.1 ∘ α,x.down.2.comp hα⟩⟩)
  (fun _=>rfl)
  (fun _ _ _ _ _=>rfl)
lemma fI {m n:ℕ} (θ:Fin (m+1) → Fin (n+1)) (hθ:Monotone θ) :(∃k:Fin (n+1),∀t,θ t ≠ k) ∨
  (Surjective θ ∧ (m=n ∨ ∃j:Fin m,θ j.castSucc=θ j.succ)):=by
 by_cases ei:Surjective θ
 ·right;refine⟨ei,?_⟩
  by_cases y3:m=n
  ·exact Or.inl y3
  ·right;by_contra ud
   push Not at ud
   have k1:StrictMono θ:=Fin.strictMono_iff_lt_succ.mpr fun j=>
    lt_of_le_of_ne (hθ j.castSucc_le_succ) (ud j)
   have h1:=Fintype.card_le_of_injective θ k1.injective;have h2:=Fintype.card_le_of_surjective θ ei
   simp at h1 h2;omega
 ·left;simp only[Surjective,not_forall,not_exists] at ei
  exact ei
lemma ed {m n:ℕ} {θ:Fin (m+1) → Fin (n+2)} (hθ:Monotone θ) {k:Fin (n+2)} (hk:∀t,θ t ≠ k) :
  ∃ (θ':Fin (m+1) → Fin (n+1)),Monotone θ' ∧ ∀t,θ t=k.succAbove (θ' t):=by
 let θ':Fin (m+1) → Fin (n+1):=fun t=>
  if en:(θ t).1 < k.1 then ⟨(θ t).1,by have:=k.2;omega⟩
  else ⟨(θ t).1-1,by
   have:=(θ t).2;have:(θ t).1 ≠ k.1:=fun e=>hk t (al e);omega⟩
 refine⟨θ',fun s t qz=> ?_,fun t=> ?_⟩
 ·have fL:(θ s).1 ≤ (θ t).1:=hθ qz;have:=(θ s).2;have:=(θ t).2;have:=k.2
  have rB:(θ s).1 ≠ k.1:=fun e=>hk s (al e);have y4:(θ t).1 ≠ k.1:=fun e=>hk t (al e)
  dsimp only[θ'];rw[aL];split_ifs <;> dsimp only <;> omega
 ·have xv:=(θ t).2;have hkb:=k.2;have y4:(θ t).1 ≠ k.1:=fun e=>hk t (al e)
  ext;rw[val_sAbove];dsimp only[θ']
  by_cases en:(θ t).1 < k.1
  ·simp only[dif_pos en,if_pos en]
  ·have h2:¬((θ t).1-1 < k.1):=by omega
   simp only[dif_neg en,if_neg h2];omega
lemma gQ {m n:ℕ} {θ:Fin (m+2) → Fin (n+1)} (hθ:Monotone θ)
  {j:Fin (m+1)} (hj:θ j.castSucc=θ j.succ) :
  Monotone (θ ∘ j.castSucc.succAbove) ∧ ∀t,θ t=θ (j.castSucc.succAbove (j.predAbove t)):=by
 refine⟨hθ.comp (sAboveMono j.castSucc),fun t=> ?_⟩
 by_cases ht:t=j.succ
 ·subst ht;congr 1;symm;apply al;have:=j.2;have hp:=val_pAbove j j.succ;rw[ao] at hp ⊢
  rw[val_sAbove,ap];split_ifs at hp ⊢ <;> omega
 ·by_cases B3:t=j.castSucc
  ·subst B3;rw[hj];congr 1;symm;apply al;have:=j.2;have hp:=val_pAbove j j.castSucc;rw[ap] at hp
   rw[val_sAbove,ap,ao];split_ifs at hp ⊢ <;> omega
  ·congr 1;symm;apply al;have:=j.2;have:=t.2;have Ck:t.1 ≠ j.1+1:=fun e=>ht (al e)
   have Cl:t.1 ≠ j.1:=fun e=>B3 (al e);have hp:=val_pAbove j t
   rw[val_sAbove,ap];split_ifs at hp ⊢ <;> omega
lemma dS {n:ℕ} (θ:Fin (n+1) → Fin (n+1)) (hθ:StrictMono θ):θ=_root_.id:=by
 funext t;refine le_antisymm ?_ (hθ.id_le t)
 have h2:∀k:ℕ,(hk:k < n+1) → (θ ⟨n-k,by omega⟩).1 ≤ n-k:=by
  intro k
  induction k with
  | zero=>intro _;have:=(θ ⟨n,by omega⟩).2;omega
  | succ k ih=>
   intro hk
   have en:(θ ⟨n-(k+1),by omega⟩).1 < (θ ⟨n-k,by omega⟩).1:=
    hθ (aM.mpr (by change n-(k+1) < n-k;omega))
   have:=ih (by omega);omega
 have ht:=t.2;have h3:=h2 (n-t.1) (by omega)
 have ez:(⟨n-(n-t.1),by omega⟩:Fin (n+1))=t:=al (by dsimp only;omega)
 rw[ez] at h3;exact aL.mpr (by change(θ t).1 ≤ t.1;omega)
noncomputable def kq {m n:ℕ} (θ:Fin (m+1) → Fin (n+2)) (iO:∃k:Fin (n+2),∀t,θ t ≠ k):Fin (n+2):=by
 classical
 exact(aO.filter fun k:Fin (n+2)=>∀t,θ t ≠ k).min'
  (let ⟨k,hk⟩:=iO;⟨k,aQ.mpr ⟨aP k,hk⟩⟩)
lemma jz {m n:ℕ} (θ:Fin (m+1) → Fin (n+2)) (iO:∃k:Fin (n+2),∀t,θ t ≠ k):∀t,θ t ≠ kq θ iO:=by
 classical
 exact(aQ.mp (Finset.min'_mem (aO.filter fun k:Fin (n+2)=>∀t,θ t ≠ k) _)).2
lemma mJ {m n:ℕ} (θ:Fin (m+1) → Fin (n+2))
  (iO:∃k:Fin (n+2),∀t,θ t ≠ k) (i:Fin (n+2)) (hi:∀t,θ t ≠ i) :
  kq θ iO ≤ i:=by
 classical
 exact Finset.min'_le _ i (aQ.mpr ⟨aP i,hi⟩)
noncomputable def kz {m n:ℕ} (θ:Fin (m+2) → Fin (n+1))
  (jI:∃j:Fin (m+1),θ j.castSucc=θ j.succ):Fin (m+1):=by
 classical
 exact(aO.filter fun j:Fin (m+1)=>θ j.castSucc=θ j.succ).min'
  (let ⟨j,hj⟩:=jI;⟨j,aQ.mpr ⟨aP j,hj⟩⟩)
lemma lW {m n:ℕ} (θ:Fin (m+2) → Fin (n+1)) (jI:∃j:Fin (m+1),θ j.castSucc=θ j.succ) :
  θ (kz θ jI).castSucc=θ (kz θ jI).succ:=by
 classical
 exact(aQ.mp (Finset.min'_mem (aO.filter fun j:Fin (m+1)=>θ j.castSucc=θ j.succ) _)).2
lemma nQ {m n:ℕ} (θ:Fin (m+2) → Fin (n+1)) (jI:∃j:Fin (m+1),θ j.castSucc=θ j.succ) (j:Fin (m+1))
  (hj:θ j.castSucc=θ j.succ):kz θ jI ≤ j:=by
 classical
 exact Finset.min'_le _ j (aQ.mpr ⟨aP j,hj⟩)
noncomputable def pM (K:SS0.{v}):∀ {m n:ℕ} (θ:Fin (m+1) → Fin (n+1)),Monotone θ → K.obj n → K.obj m
 | m,0,_,_,x=>K.pt x m
 | m,n+1,θ,hθ,x=>
  if iO:∃k:Fin (n+2),∀t,θ t ≠ k then
   let k:=kq θ iO;have hk:∀t,θ t ≠ k:=jz θ iO
   let θ':Fin (m+1) → Fin (n+1):=fun t=>
    if en:(θ t).1 < k.1 then ⟨(θ t).1,by have:=k.2;omega⟩
    else ⟨(θ t).1-1,by
     have:=(θ t).2;have:(θ t).1 ≠ k.1:=fun e=>hk t (al e);omega⟩
   have iP:Monotone θ':=by
    intro s t qz;have h1:(θ s).1 ≤ (θ t).1:=hθ qz;have:=(θ s).2;have:=(θ t).2;have:=k.2
    have rB:(θ s).1 ≠ k.1:=fun e=>hk s (al e);have y4:(θ t).1 ≠ k.1:=fun e=>hk t (al e)
    dsimp only[θ'];rw[aL];split_ifs <;> dsimp only <;> omega
   K.pM θ' iP (K.fc k x)
  else
   match m,θ,hθ,iO with
   | 0,gL,_,sH=>
    absurd ⟨if (gL 0).1=0 then (1:Fin (n+2)) else 0,fun t=>by
     have ht:t=0:=Fin.eq_zero t;subst ht;intro he;have hv:=congrArg Fin.val he
     by_cases h0:(gL 0).1=0
     ·rw[if_pos h0] at hv;have Cm:((1:Fin (n+2))).1=1:=rfl;rw[h0,Cm] at hv;omega
     ·rw[if_neg h0] at hv;exact h0 hv⟩ sH
   | m' + 1,dX,gV,sI=>
    if jI:∃j:Fin (m' + 1),dX j.castSucc=dX j.succ then
     let j:=kz dX jI
     K.dg j (K.pM (dX ∘ j.castSucc.succAbove) (gV.comp (sAboveMono j.castSucc)) x)
    else
     have ez:m' = n:=by
      have k1:StrictMono dX:=Fin.strictMono_iff_lt_succ.mpr fun j=>
       lt_of_le_of_ne (gV j.castSucc_le_succ) fun h=>jI ⟨j,h⟩
      have ei:Surjective dX:=fun k=>by
       by_contra hk;exact sI ⟨k,fun t ht=>hk ⟨t,ht⟩⟩
      have h1:=Fintype.card_le_of_injective dX k1.injective
      have h2:=Fintype.card_le_of_surjective dX ei;simp only[Fintype.card_fin] at h1 h2;omega
     cast (by rw[ez]) x
termination_by m n=>m+n
lemma pG (K:SS0.{v}) {m n:ℕ} {dX eb:Fin (m+1) → Fin (n+1)}
  (gk:Monotone dX) (g4:Monotone eb) (ez:∀t,dX t=eb t) (x:K.obj n) :
  K.pM dX gk x=K.pM eb g4 x:=by
 cases funext ez;rfl
lemma pullMono_id (K:SS0.{v}):∀ {n:ℕ} (x:K.obj n),K.pM _root_.id monotone_id x=x
 | 0,x=>by rw[pM];rfl
 | n+1,x=>by
  have ud:¬∃k:Fin (n+2),∀t,(_root_.id:Fin (n+2) → Fin (n+2)) t ≠ k:=by
   rintro⟨k,hk⟩;exact hk k rfl
  have uK:¬∃j:Fin (n+1),
    (_root_.id:Fin (n+2) → Fin (n+2)) j.castSucc=_root_.id j.succ:=by
   rintro⟨j,hj⟩;exact ne_of_lt j.castSucc_lt_succ hj
  rw[pM,dif_neg ud];dsimp only;rw[dif_neg uK];rfl
lemma pullMono_face_right (K:SS0.{v}) :∀ {m n:ℕ} (θ:Fin (m+1) → Fin (n+1)) (hθ:Monotone θ)
   (i:Fin (n+2)) (x:K.obj (n+1)),
   K.pM (i.succAbove ∘ θ) ((sAboveMono i).comp hθ) x =
    K.pM θ hθ (K.fc i x):=by
 intro m n
 induction ik:m+n using dA generalizing m n with
 | h S ih=>
  intro θ hθ i x;let ψ:Fin (m+1) → Fin (n+2):=i.succAbove ∘ θ;have oB:∀t,ψ t ≠ i:=fun t=>aC i (θ t)
  have iO:∃k:Fin (n+2),∀t,ψ t ≠ k:=⟨i,oB⟩;let k:=kq ψ iO;have hk:∀t,ψ t ≠ k:=jz ψ iO
  have y5:k ≤ i:=mJ ψ iO i oB
  let ψ':Fin (m+1) → Fin (n+1):=fun t=>
   if en:(ψ t).1 < k.1 then ⟨(ψ t).1,by have:=k.2;omega⟩
   else ⟨(ψ t).1-1,by
    have:=(ψ t).2;have:(ψ t).1 ≠ k.1:=fun e=>hk t (al e);omega⟩
  have qA:Monotone ψ':=by
   intro s t qz;have h1:(ψ s).1 ≤ (ψ t).1:=((sAboveMono i).comp hθ) qz
   have:=(ψ s).2;have:=(ψ t).2;have:=k.2;have rB:(ψ s).1 ≠ k.1:=fun e=>hk s (al e)
   have y4:(ψ t).1 ≠ k.1:=fun e=>hk t (al e)
   dsimp only[ψ'];rw[aL];split_ifs <;> dsimp only <;> omega
  have mO:K.pM ψ ((sAboveMono i).comp hθ) x=K.pM ψ' qA (K.fc k x):=by
   rw[pM,dif_pos iO]
  rw[mO]
  by_cases y6:k=i
  ·have sJ:K.pM ψ' qA (K.fc k x)=K.pM θ hθ (K.fc k x):=
    K.pG qA hθ (fun t=>by
     have:=(θ t).2;have:=k.2;have hkv:k.1=i.1:=congrArg Fin.val y6
     ext;dsimp only[ψ',ψ,cJ];simp only[val_sAbove]
     split_ifs <;> (try dsimp only at *) <;> omega) (K.fc k x)
   rw[sJ,y6]
  ·have uL:k < i:=lt_of_le_of_ne y5 y6;have uM:k.1 < i.1:=uL
   rcases n with _|n'
   ·have y7:θ 0=0:=Fin.eq_zero (θ 0);have kk:i=1:=al (by have:=i.2;change i.1=1;omega)
    have uO:k=0:=al (by change k.1=0;omega);exact absurd (show ψ 0=k by simp[ψ,kk,uO,y7]) (hk 0)
   ·let k':Fin (n' + 2):=⟨k.1,by have:=i.2;omega⟩;let i':Fin (n' + 2):=⟨i.1-1,by have:=i.2;omega⟩
    have ue:∀t,θ t ≠ k':=fun t ht=>hk t (al (by
     simp only[ψ,cJ,ht,val_sAbove,k']
     rw[if_pos uM]))
    obtain⟨θ'',m7,hf⟩:=ed hθ ue
    have sK:∀t,ψ' t=(i'.succAbove ∘ θ'') t:=by
     intro t;ext;have B4:(θ t).1=(k'.succAbove (θ'' t)).1:=congrArg Fin.val (hf t)
     have:=(θ t).2;have:=(θ'' t).2;have:=k.2;have:=i.2
     have y8:(θ t).1=if (θ'' t).1 < k.1 then (θ'' t).1 else (θ'' t).1+1:=by
      rw[val_sAbove] at B4;exact B4
     have y9:(ψ t).1=if (θ t).1 < i.1 then (θ t).1 else (θ t).1+1:=
      val_sAbove i (θ t)
     have uP:(ψ' t).1=if (ψ t).1 < k.1 then (ψ t).1 else (ψ t).1-1:=by
      dsimp only[ψ'];split_ifs <;> rfl
     have sL:(i'.succAbove (θ'' t)).1 =
       if (θ'' t).1 < i.1-1 then (θ'' t).1 else (θ'' t).1+1:=
      val_sAbove i' (θ'' t)
     change(ψ' t).1=(i'.succAbove (θ'' t)).1;rw[uP,sL]
     split_ifs at y8 y9 ⊢ <;> omega
    rw[K.pG qA ((sAboveMono i').comp m7) sK,
     ih (m+n') (by omega) rfl θ'' m7 i' (K.fc k x),
     K.pG hθ ((sAboveMono k').comp m7) hf,
     ih (m+n') (by omega) rfl θ'' m7 k' (K.fc i x)]
    exact congrArg (K.pM θ'' m7) (K.face_face_lt uL x).symm
lemma pullMono_degen_left (K:SS0.{v}) :∀ {m n:ℕ} (θ:Fin (m+1) → Fin (n+1)) (hθ:Monotone θ)
   (j:Fin (m+1)) (x:K.obj n),
   K.pM (θ ∘ j.predAbove) (hθ.comp (pAboveMono j)) x =
    K.dg j (K.pM θ hθ x):=by
 intro m n
 induction ik:m+n using dA generalizing m n with
 | h S ih=>
  intro θ hθ j x
  rcases n with _|n'
  ·simp only[pM];exact(K.degen_pt x j).symm
  ·
   have sM:Surjective j.predAbove:=fun t=>⟨j.castSucc.succAbove t,predAbove_castSucc_succAbove j t⟩
   by_cases iO:∃k:Fin (n' + 2),∀t,θ t ≠ k
   ·rcases iO with⟨k,hk⟩
    obtain⟨θ',iP,hf⟩:=ed hθ hk;have nV:=K.pG (hθ.comp (pAboveMono j))
     ((sAboveMono k).comp (iP.comp (pAboveMono j))) (fun u=>hf (j.predAbove u)) x
    have oC:=K.pG hθ ((sAboveMono k).comp iP) hf x
    rw[nV,K.pullMono_face_right (θ' ∘ j.predAbove) (iP.comp (pAboveMono j)) k x,
     ih (m+n') (by omega) rfl θ' iP j (K.fc k x),
     oC,K.pullMono_face_right θ' iP k x]
   ·let ψ:Fin (m+2) → Fin (n' + 2):=θ ∘ j.predAbove
    have ya:¬∃k:Fin (n' + 2),∀u,ψ u ≠ k:=by
     rintro⟨k,hk⟩;exact iO ⟨k,fun t=>let ⟨u,hu⟩:=sM t;hu ▸ hk u⟩
    have uQ:ψ j.castSucc=ψ j.succ:=congrArg θ (al (by
     have:=j.2;simp only[val_pAbove,ap,ao];split_ifs <;> omega))
    have jI:∃i:Fin (m+1),ψ i.castSucc=ψ i.succ:=⟨j,uQ⟩;let i:=kz ψ jI
    have sN:ψ i.castSucc=ψ i.succ:=lW ψ jI;have yb:i ≤ j:=nQ ψ jI j uQ
    have mO:K.pM ψ (hθ.comp (pAboveMono j)) x =K.dg i (K.pM (ψ ∘ i.castSucc.succAbove)
       ((hθ.comp (pAboveMono j)).comp (sAboveMono i.castSucc)) x):=by
     rw[pM,dif_neg ya];dsimp only;rw[dif_pos jI]
    rw[mO]
    by_cases eL:i=j
    ·have hc:K.pM (ψ ∘ i.castSucc.succAbove) ((hθ.comp (pAboveMono j)).comp (sAboveMono i.castSucc))
      x =
       K.pM θ hθ x:=
      K.pG _ hθ (fun t=>by
       simp only[ψ,cJ,eL,predAbove_castSucc_succAbove]) x
     rw[hc,eL]
    ·have l8:i.1 < j.1:=aM.mp (lt_of_le_of_ne yb eL)
     rcases m with _|m'
     ·exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) eL
     ·
      let i':Fin (m' + 1):=⟨i.1,by have:=j.2;omega⟩;let j':Fin (m' + 1):=⟨j.1-1,by have:=j.2;omega⟩
      have yc:θ i'.castSucc=θ i'.succ:=by
       have h1:j.predAbove i.castSucc=i'.castSucc:=
        al (by have:=j.2;simp only[val_pAbove,ap,i'];split_ifs <;> omega)
       have h2:j.predAbove i.succ=i'.succ:=
        al (by have:=j.2;simp only[val_pAbove,ao,i'];split_ifs <;> omega)
       simpa only[ψ,cJ,h1,h2] using sN
      obtain⟨fo,hf⟩:=gQ hθ yc;let gL:=θ ∘ i'.castSucc.succAbove
      have qB:∀t,(ψ ∘ i.castSucc.succAbove) t=(gL ∘ j'.predAbove) t:=by
       intro t;simp only[ψ,gL,cJ];rw[hf (j.predAbove (i.castSucc.succAbove t))];congr 2;ext
       have:=j.2;have:=t.2;have iR:=val_sAbove i.castSucc t
       have oD:=val_pAbove j (i.castSucc.succAbove t);have rC:=val_pAbove j' t
       simp only[ap,j'] at iR oD rC;rw[val_pAbove];change _=(j'.predAbove t).1;rw[rC];dsimp only[i']
       split_ifs at iR oD ⊢ <;> omega
      have yd:i' ≤ j':=aL.mpr (by change i.1 ≤ j.1-1;omega);have m8:i'.castSucc=i:=al rfl
      have uR:j'.succ=j:=al (by change j.1-1+1=j.1;omega)
      rw[K.pG _ (fo.comp (pAboveMono j')) qB,
       ih (m' + (n' + 1)) (by omega) rfl gL fo j' x,
       K.pG hθ (fo.comp (pAboveMono i')) hf,
       ih (m' + (n' + 1)) (by omega) rfl gL fo i' x,
       ←m8,←uR,K.dD i' j' yd]
lemma pullMono_face (K:SS0.{v}) {n:ℕ} (i:Fin (n+2)) (x:K.obj (n+1)) :
  K.pM i.succAbove (sAboveMono i) x=K.fc i x:=by
 have h:=K.pullMono_face_right _root_.id monotone_id i x;rw[K.pullMono_id] at h;exact h
lemma pullMono_degen (K:SS0.{v}) {n:ℕ} (j:Fin (n+1)) (x:K.obj n) :
  K.pM j.predAbove (pAboveMono j) x=K.dg j x:=by
 have h:=K.pullMono_degen_left _root_.id monotone_id j x;rw[K.pullMono_id] at h;exact h
lemma pullMono_face_left (K:SS0.{v}) :∀ {m n:ℕ} (θ:Fin (m+2) → Fin (n+1)) (hθ:Monotone θ)
   (i:Fin (m+2)) (x:K.obj n),
   K.fc i (K.pM θ hθ x) =
    K.pM (θ ∘ i.succAbove) (hθ.comp (sAboveMono i)) x:=by
 intro m n
 induction ik:m+n using dA generalizing m n with
 | h S ih=>
  intro θ hθ i x
  rcases n with _|n'
  ·simp only[pM];exact K.fT x i
  ·
   rcases fI θ hθ with⟨r,hr⟩|⟨ei,ez|⟨j,hj⟩⟩
   ·obtain⟨θ',iP,hf⟩:=ed hθ hr
    rw[K.pG hθ ((sAboveMono r).comp iP) hf x,K.pullMono_face_right θ' iP r x,
     ih (m+n') (by omega) rfl θ' iP i (K.fc r x),
     ←K.pullMono_face_right (θ' ∘ i.succAbove) (iP.comp (sAboveMono i)) r x]
    exact K.pG _ _ (fun u=>(hf (i.succAbove u)).symm) x
   ·have y3:m=n':=by omega
    subst y3;have k1:StrictMono θ:=hθ.strictMono_of_injective
      (Finite.injective_iff_surjective.mpr ei)
    have lC:=dS θ k1;subst lC;rw[K.pullMono_id,←K.pullMono_face];rfl
   ·obtain⟨fo,hf⟩:=gQ hθ hj;let gL:=θ ∘ j.castSucc.succAbove
    rw[K.pG hθ (fo.comp (pAboveMono j)) hf,K.pullMono_degen_left]
    by_cases h1:i=j.castSucc
    ·subst h1;rw[K.face_degen_eq]
    ·by_cases h2:i=j.succ
     ·subst h2;rw[K.face_degen_succ];refine K.pG fo _ (fun u=> ?_) x
      dsimp only[gL,cJ];rw[hf (j.succ.succAbove u)];congr 2;apply al;have:=j.2;have:=u.2
      have hs:=val_sAbove j.succ u;have hp:=val_pAbove j (j.succ.succAbove u);simp only[ao] at hs
      change u.1=(j.predAbove (j.succ.succAbove u)).1
      split_ifs at hs hp <;> omega
     ·rcases m with _|m'
      ·have rD:j=0:=Fin.eq_zero j
       subst rD;fin_cases i <;> simp_all
      ·
       by_cases en:i.1 < j.1
       ·let i':Fin (m' + 2):=⟨i.1,by have:=j.2;omega⟩
        let j':Fin (m' + 1):=⟨j.1-1,by have:=j.2;omega⟩
        rw[K.face_degen_of_lt i j en,
         ih (m' + (n' + 1)) (by omega) rfl gL fo i' x,
         ←K.pullMono_degen_left (gL ∘ i'.succAbove) (fo.comp (sAboveMono i')) j']
        refine K.pG _ _ (fun u=> ?_) x;dsimp only[gL,cJ];rw[hf (i.succAbove u)];congr 2;apply al
        have:=i.2;have:=j.2;have:=u.2;have l9:j'.1=j.1-1:=rfl;have ye:i'.1=i.1:=rfl
        have rC:=val_pAbove j' u;have jx:=val_sAbove i' (j'.predAbove u);have iR:=val_sAbove i u
        have oD:=val_pAbove j (i.succAbove u);rw[l9] at rC;rw[ye] at jx;rw[jx,oD]
        split_ifs at rC iR ⊢ <;> omega
       ·have oE:j.1+1 < i.1:=by
         have ha:i.1 ≠ j.1:=fun e=>h1 (al e);have hb:i.1 ≠ j.1+1:=fun e=>h2 (al e);omega
        let i':Fin (m' + 2):=⟨i.1-1,by have:=i.2;omega⟩
        let j':Fin (m' + 1):=⟨j.1,by have:=i.2;omega⟩
        rw[K.face_degen_of_gt i j oE,
         ih (m' + (n' + 1)) (by omega) rfl gL fo i' x,
         ←K.pullMono_degen_left (gL ∘ i'.succAbove) (fo.comp (sAboveMono i')) j']
        refine K.pG _ _ (fun u=> ?_) x;dsimp only[gL,cJ];rw[hf (i.succAbove u)];congr 2;apply al
        have:=i.2;have:=j.2;have:=u.2;have l9:j'.1=j.1:=rfl;have ye:i'.1=i.1-1:=rfl
        have rC:=val_pAbove j' u;have jx:=val_sAbove i' (j'.predAbove u);have iR:=val_sAbove i u
        have oD:=val_pAbove j (i.succAbove u);rw[l9] at rC;rw[ye] at jx;rw[jx,oD]
        split_ifs at rC iR ⊢ <;> omega
lemma pullMono_comp (K:SS0.{v}) :∀ {k m n:ℕ} (dX:Fin (k+1) → Fin (m+1)) (gk:Monotone dX)
   (eb:Fin (m+1) → Fin (n+1)) (g4:Monotone eb) (x:K.obj n),
   K.pM dX gk (K.pM eb g4 x)=K.pM (eb ∘ dX) (g4.comp gk) x:=by
 intro k m
 induction ik:k+m using dA generalizing k m with
 | h S ih=>
  intro n dX gk eb g4 x
  rcases fI dX gk with⟨i,hi⟩|⟨ei,ez|⟨j,hj⟩⟩
  ·rcases m with _|m'
   ·exact absurd ((Fin.eq_zero (dX 0)).trans (Fin.eq_zero i).symm) (hi 0)
   ·
    obtain⟨oF,oG,hf⟩:=ed gk hi
    rw[K.pG gk ((sAboveMono i).comp oG) hf,K.pullMono_face_right oF oG i,
     K.pullMono_face_left eb g4 i x,
     ih (k+m') (by omega) rfl oF oG (eb ∘ i.succAbove) (g4.comp (sAboveMono i)) x]
    exact K.pG _ _ (fun t=>by simp[cJ,hf t]) x
  ·subst ez;have k1:StrictMono dX:=gk.strictMono_of_injective
     (Finite.injective_iff_surjective.mpr ei)
   have lC:=dS dX k1;subst lC;simp only[pullMono_id];rfl
  ·rcases k with _|k'
   ·exact Fin.elim0 j
   ·
    obtain⟨kr,hf⟩:=gQ gk hj
    rw[K.pG gk (kr.comp (pAboveMono j)) hf,K.pullMono_degen_left (dX ∘ j.castSucc.succAbove) kr j,
     ih (k' + m) (by omega) rfl (dX ∘ j.castSucc.succAbove) kr eb g4 x,
     ←K.pullMono_degen_left (eb ∘ (dX ∘ j.castSucc.succAbove)) (g4.comp kr) j]
    exact K.pG _ _ (fun t=>by simp[cJ,hf t]) x
lemma SSHom.map_pullMono {K L:SS0.{v}} (f:SSHom K L) :
  ∀ {m n:ℕ} (θ:Fin (m+1) → Fin (n+1)) (hθ:Monotone θ) (x:K.obj n),
   f.app m (K.pM θ hθ x)=L.pM θ hθ (f.app n x):=by
 intro m n
 induction ik:m+n using dA generalizing m n with
 | h S ih=>
  intro θ hθ x
  rcases n with _|n'
  ·simp only[pM];exact f.map_pt x m
  ·
   rcases fI θ hθ with⟨i,hi⟩|⟨ei,ez|⟨j,hj⟩⟩
   ·obtain⟨θ',iP,hf⟩:=ed hθ hi
    rw[K.pG hθ ((sAboveMono i).comp iP) hf,L.pG hθ ((sAboveMono i).comp iP) hf,
     K.pullMono_face_right θ' iP i,L.pullMono_face_right θ' iP i,
     ih (m+n') (by omega) rfl θ' iP (K.fc i x),f.map_face]
   ·subst ez;have k1:StrictMono θ:=hθ.strictMono_of_injective
      (Finite.injective_iff_surjective.mpr ei)
    have lC:=dS θ k1;subst lC;simp only[pullMono_id]
   ·rcases m with _|m'
    ·exact Fin.elim0 j
    ·
     obtain⟨fo,hf⟩:=gQ hθ hj
     rw[K.pG hθ (fo.comp (pAboveMono j)) hf,L.pG hθ (fo.comp (pAboveMono j)) hf,
      K.pullMono_degen_left (θ ∘ j.castSucc.succAbove) fo j,
      L.pullMono_degen_left (θ ∘ j.castSucc.succAbove) fo j,f.map_degen,
      ih (m' + (n' + 1)) (by omega) rfl (θ ∘ j.castSucc.succAbove) fo x]
noncomputable def yoneda (K:SS0.{v}) {q:ℕ} (y:K.obj q):SSHom (dQ.{v} q) K where
 app _ θ:=K.pM θ.down.1 θ.down.2 y
 map_face i θ:=(K.pullMono_face_left θ.down.1 θ.down.2 i y).symm
 map_degen j θ:=K.pullMono_degen_left θ.down.1 θ.down.2 j y
def IsNonDeg (K:SS0.{v}) {n:ℕ} (x:K.obj n):Prop:=
 match n,x with
 | 0,_=>True
 | m+1,y=>∀ (j:Fin (m+1)) (z:K.obj m),K.dg j z ≠ y
lemma exists_ez (K:SS0.{v}) :∀ {n:ℕ} (x:K.obj n),∃ (r:ℕ) (y:K.obj r) (θ:Fin (n+1) → Fin (r+1))
   (hθ:Monotone θ),Surjective θ ∧ K.IsNonDeg y ∧ K.pM θ hθ y=x:=by
 intro n
 induction n with
 | zero=>
  intro x;exact⟨0,x,_root_.id,monotone_id,surjective_id,trivial,K.pullMono_id x⟩
 | succ m ih=>
  intro x
  by_cases m2:K.IsNonDeg x
  ·exact⟨m+1,x,_root_.id,monotone_id,surjective_id,m2,K.pullMono_id x⟩
  ·simp only[IsNonDeg,not_forall,Classical.not_not] at m2
   rcases m2 with⟨j,z,rfl⟩
   obtain⟨r,y,θ,hθ,ei,yf,rfl⟩:=ih z
   refine⟨r,y,θ ∘ j.predAbove,hθ.comp (pAboveMono _),
    ei.comp fun t=>⟨j.castSucc.succAbove t,predAbove_castSucc_succAbove j t⟩,yf,
    K.pullMono_degen_left θ hθ j y⟩
lemma gS {n r:ℕ} {θ:Fin (n+1) → Fin (r+1)} (hθ:Monotone θ) (ei:Surjective θ) :
  ∃ι:Fin (r+1) → Fin (n+1),Monotone ι ∧ θ ∘ ι=_root_.id:=by
 classical
 let ι:Fin (r+1) → Fin (n+1):=fun u=>(aO.filter fun t=>θ t=u).min'
   (let ⟨t,ht⟩:=ei u;⟨t,aQ.mpr ⟨aP t,ht⟩⟩)
 have rE:∀u,θ (ι u)=u:=fun u=>(aQ.mp (Finset.min'_mem (aO.filter fun t=>θ t=u)
   (let ⟨t,ht⟩:=ei u;⟨t,aQ.mpr ⟨aP t,ht⟩⟩))).2
 refine⟨ι,fun gl gA hu=> ?_,funext rE⟩;by_contra en;push Not at en
 have h1:gA ≤ gl:=by simpa[rE] using hθ (le_of_lt en)
 have ez:gl=gA:=le_antisymm hu h1;subst ez;exact lt_irrefl _ en
lemma kA {n r:ℕ} {θ:Fin (n+1) → Fin (r+1)} (hθ:Monotone θ) (ei:Surjective θ) (t:Fin n) :
  (θ t.succ).1 ≤ (θ t.castSucc).1+1:=by
 by_contra oE;push Not at oE;let u:Fin (r+1):=⟨(θ t.castSucc).1+1,by have:=(θ t.succ).2;omega⟩
 obtain⟨s,hs⟩:=ei u
 by_cases fL:s ≤ t.castSucc
 ·have:=aL.mp (hθ fL);rw[hs] at this;change(θ t.castSucc).1+1 ≤ _ at this;omega
 ·have nW:t.succ ≤ s:=aL.mpr (by
   have:¬(s.1 ≤ t.1):=fL;change t.1+1 ≤ s.1;omega)
  have:=aL.mp (hθ nW);rw[hs] at this;change _ ≤ (θ t.castSucc).1+1 at this;omega
lemma not_isNonDeg_of_not_strictMono (K:SS0.{v}) {r s:ℕ}
  (φ:Fin (r+1) → Fin (s+1)) (hφ:Monotone φ) (li:¬StrictMono φ)
  (y:K.obj s):¬K.IsNonDeg (K.pM φ hφ y):=by
 rcases r with _|r'
 ·exact False.elim (li fun a b fi=>
   absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) (ne_of_lt fi))
 ·
  rw[Fin.strictMono_iff_lt_succ] at li;push Not at li
  rcases li with⟨j,hj⟩
  have yg:φ j.castSucc=φ j.succ:=le_antisymm (hφ j.castSucc_le_succ) hj
  let gB:Fin (r' + 1) → Fin (s+1):=φ ∘ j.castSucc.succAbove
  have jy:Monotone gB:=hφ.comp (sAboveMono _)
  have hf:∀t,φ t=(gB ∘ j.predAbove) t:=fun t=>(gQ hφ yg).2 t
  rw[K.pG hφ (jy.comp (pAboveMono j)) hf,K.pullMono_degen_left gB jy j];intro m2
  exact m2 j (K.pM gB jy y) rfl
lemma unique_ez (K:SS0.{v}) {n nX qC:ℕ} {fz:K.obj nX} {fY:K.obj qC}
  {dX:Fin (n+1) → Fin (nX+1)} {eb:Fin (n+1) → Fin (qC+1)}
  (gV:Monotone dX) (iX:Monotone eb)
  (iY:Surjective dX) (iZ:Surjective eb)
  (oH:K.IsNonDeg fz) (sO:K.IsNonDeg fY)
  (ez:K.pM dX gV fz=K.pM eb iX fY) :
  ∃hr:nX=qC,hr ▸ fz=fY ∧ ∀t,(dX t).1=(eb t).1:=by
 obtain⟨lj,lD,qD⟩:=gS gV iY;obtain⟨nm,lE,qE⟩:=gS iX iZ
 have m9:fz=K.pM (eb ∘ lj) (iX.comp lD) fY:=by
  rw[←K.pullMono_comp lj lD eb iX fY,←ez,K.pullMono_comp lj lD dX gV fz,
   K.pG (gV.comp lD) monotone_id (congrFun qD),K.pullMono_id]
 have oI:fY=K.pM (dX ∘ nm) (gV.comp lE) fz:=by
  rw[←K.pullMono_comp nm lE dX gV fz,ez,K.pullMono_comp nm lE eb iX fY,
   K.pG (iX.comp lE) monotone_id (congrFun qE),K.pullMono_id]
 have lF:StrictMono (eb ∘ lj):=by
  by_contra h;exact K.not_isNonDeg_of_not_strictMono _ _ h fY (m9 ▸ oH)
 have qG:StrictMono (dX ∘ nm):=by
  by_contra h;exact K.not_isNonDeg_of_not_strictMono _ _ h fz (oI ▸ sO)
 have hr:nX=qC:=by
  have c1:=Fintype.card_le_of_injective _ lF.injective
  have c2:=Fintype.card_le_of_injective _ qG.injective;simp at c1 c2;omega
 subst hr
 refine⟨rfl,?_,?_⟩
 ·have lC:=dS (eb ∘ lj) lF;rw[m9,K.pG _ monotone_id (fun t=>congrFun lC t),K.pullMono_id]
 ·have hy:fz=fY:=by
   have lC:=dS (eb ∘ lj) lF;rw[m9,K.pG _ monotone_id (fun t=>congrFun lC t),K.pullMono_id]
  subst hy
  suffices fL:∀ {φ ψ:Fin (n+1) → Fin (nX+1)} (hφ:Monotone φ) (hψ:Monotone ψ),
    Surjective φ → Surjective ψ → K.pM φ hφ fz=K.pM ψ hψ fz →
    ∀t,(φ t).1 ≤ (ψ t).1 by
   intro t;exact le_antisymm (fL gV iX iY iZ ez t) (fL iX gV iZ iY ez.symm t)
  intro φ ψ hφ hψ oJ Cn hp t
  induction ht:t.1 generalizing t with
  | zero=>
   have nl:t=0:=al ht;subst nl;obtain⟨s,hs⟩:=oJ 0
   have:φ 0=0:=le_antisymm (hs ▸ hφ (Nat.zero_le s)) (Nat.zero_le _);simp[this]
  | succ k ih=>
   have:=t.2;let eX:Fin (n+1):=⟨k,by omega⟩;have h0:(φ eX).1 ≤ (ψ eX).1:=ih eX rfl;by_contra oE
   push Not at oE
   have lk:(φ t).1 ≤ (φ eX).1+1:=by
    let t':Fin n:=⟨k,by omega⟩;have h1:t'.castSucc=eX:=al rfl;have h2:t'.succ=t:=al ht.symm
    simpa[h1,h2] using kA hφ oJ t'
   have Co:(ψ t).1 < (φ t).1:=oE;have h0t:(ψ eX).1 ≤ (ψ t).1:=hψ (aL.mpr (by dsimp only[eX];omega))
   have B5:(φ t).1=(φ eX).1+1:=by omega
   have uS:ψ t=ψ eX:=al (by
    have:(ψ eX).1 ≤ (ψ t).1:=hψ (aL.mpr (by dsimp only[eX];omega));omega)
   have B6:(ψ eX).1=(φ eX).1:=by omega
   obtain⟨ma,oK,sP⟩:=gS hφ oJ
   let g5:Fin (nX+1) → Fin (n+1):=fun u=>
    if u < φ eX then min (ma u) eX
    else if u=φ eX then eX
    else if u=φ t then t
    else max (ma u) t
   have yh:eX ≤ t:=aL.mpr (by dsimp only[eX];omega)
   have ll:∀u,u ≤ φ eX → g5 u ≤ eX:=by
    intro u hu;simp only[g5]
    by_cases h1:u < φ eX
    ·rw[if_pos h1];exact min_le_right _ _
    ·rw[if_neg h1,if_pos (le_antisymm hu (not_lt.mp h1))]
   have lm:∀u,φ t ≤ u → t ≤ g5 u:=by
    intro u hu;have h1:¬(u < φ eX):=fun h=>by have:=aM.mp h;have:=aL.mp hu;omega
    have h2:u ≠ φ eX:=fun h=>by subst h;have:=aL.mp hu;omega
    simp only[g5,if_neg h1,if_neg h2]
    by_cases h3:u=φ t
    ·rw[if_pos h3]
    ·rw[if_neg h3];exact le_max_right _ _
   have ks:Monotone g5:=by
    intro gl gA hu
    by_cases ha:gl ≤ φ eX
    ·by_cases hb:gA ≤ φ eX
     ·by_cases uf:gl < φ eX
      ·by_cases sQ:gA < φ eX
       ·simp only[g5,if_pos uf,if_pos sQ];exact min_le_min_right eX (oK hu)
       ·have he:gA=φ eX:=le_antisymm hb (not_lt.mp sQ)
        simp only[g5,if_neg sQ,if_pos he];exact ll gl ha
      ·have nV:gl=φ eX:=le_antisymm ha (not_lt.mp uf);have oC:gA=φ eX:=le_antisymm hb (nV ▸ hu)
       rw[nV,oC]
     ·have lG:φ t ≤ gA:=aL.mpr (by
       have:(φ eX).1 < gA.1:=not_le.mp hb;omega)
      exact le_trans (ll gl ha) (le_trans yh (lm gA lG))
    ·have rF:φ t ≤ gl:=aL.mpr (by
      have:(φ eX).1 < gl.1:=not_le.mp ha;omega)
     have lG:φ t ≤ gA:=le_trans rF hu
     by_cases uf:gl=φ t
     ·rw[uf];have h1:¬(φ t < φ eX):=fun h=>by have:=aM.mp h;omega
      have h2:φ t ≠ φ eX:=fun h=>by have:=congrArg Fin.val h;omega
      simp only[g5,if_neg h1,if_neg h2,↓reduceIte];exact lm gA lG
     ·have sQ:gA ≠ φ t:=fun h=>uf (le_antisymm (h ▸ hu) rF)
      have Cp:¬(gl < φ eX):=fun h=>ha (le_of_lt h);have Cq:gl ≠ φ eX:=fun h=>ha (le_of_eq h)
      have Cr:¬(gA < φ eX):=fun h=>ha (le_trans hu (le_of_lt h))
      have Cs:gA ≠ φ eX:=fun h=>ha (le_trans hu (le_of_eq h))
      simp only[g5,if_neg Cp,if_neg Cq,if_neg uf,if_neg Cr,if_neg Cs,if_neg sQ]
      exact max_le_max_right t (oK hu)
   have oL:∀u,φ (g5 u)=u:=by
    intro u;have xw:φ (ma u)=u:=congrFun sP u;simp only[g5]
    split_ifs with h1 h2 h3
    ·rcases min_cases (ma u) eX with⟨hm,_⟩|⟨hm,fL⟩
     ·rw[hm,xw]
     ·exfalso;exact not_le_of_gt h1 (by simpa[xw] using hφ (le_of_lt fL))
    ·exact h2.symm
    ·exact h3.symm
    ·have yi:φ t < u:=aM.mpr (by
      simp only[aM,Fin.ext_iff] at h1 h2 h3;omega)
     rcases max_cases (ma u) t with⟨hm,_⟩|⟨hm,fL⟩
     ·rw[hm,xw]
     ·exfalso;exact not_le_of_gt yi (by simpa[xw] using hφ (le_of_lt fL))
   have oM:fz=K.pM (ψ ∘ g5) (hψ.comp ks) fz:=by
    rw[←K.pullMono_comp g5 ks ψ hψ fz,←hp,K.pullMono_comp g5 ks φ hφ fz,
     K.pG (hφ.comp ks) monotone_id oL,K.pullMono_id]
   have li:¬StrictMono (ψ ∘ g5):=by
    intro k1;have oN:φ eX < φ t:=aM.mpr (by omega)
    have h1:g5 (φ eX)=eX:=by simp[g5]
    have h2:g5 (φ t)=t:=by
     simp[g5,not_lt_of_gt oN,ne_of_gt oN]
    have:=k1 oN;rw[cJ,cJ,h1,h2,uS] at this;exact lt_irrefl _ this
   exact K.not_isNonDeg_of_not_strictMono _ _ li fz (oM ▸ oH)
noncomputable def ezDeg (K:SS0.{v}) {n:ℕ} (x:K.obj n):ℕ:=(K.exists_ez x).choose
lemma ezDeg_le (K:SS0.{v}) {n:ℕ} (x:K.obj n):K.ezDeg x ≤ n:=by
 rcases (K.exists_ez x).choose_spec with⟨y,θ,hθ,ei,_,_⟩
 have h:=Fintype.card_le_of_surjective θ ei
 simp only[Fintype.card_fin] at h;change(K.exists_ez x).choose ≤ n;omega
lemma ezDeg_eq_iff (K:SS0.{v}) {n r:ℕ} (x:K.obj n) :
  K.ezDeg x=r ↔ ∃ (y:K.obj r) (θ:Fin (n+1) → Fin (r+1)) (hθ:Monotone θ),
   Surjective θ ∧ K.IsNonDeg y ∧ K.pM θ hθ y=x:=by
 constructor
 ·rintro rfl;exact(K.exists_ez x).choose_spec
 ·rintro⟨y,θ,hθ,hs,m2,rfl⟩
  rcases (K.exists_ez (K.pM θ hθ y)).choose_spec with⟨dU,gL,fo,uU,sR,yj⟩
  exact(K.unique_ez fo hθ uU hs sR m2 yj).1
lemma ezDeg_pullMono_le (K:SS0.{v}) {m n:ℕ} (α:Fin (m+1) → Fin (n+1)) (hα:Monotone α) (x:K.obj n) :
  K.ezDeg (K.pM α hα x) ≤ K.ezDeg x:=by
 rcases (K.exists_ez x).choose_spec with⟨y,θ,hθ,hs,m2,hx⟩
 let r:=K.ezDeg x;let ψ:Fin (m+1) → Fin (r+1):=θ ∘ α;have hψ:Monotone ψ:=hθ.comp hα
 let img:Finset (Fin (r+1)):=aO.image ψ;have fB:img.Nonempty:=⟨ψ 0,bi ψ (aP 0)⟩
 have fZ:0 < img.card:=Finset.card_pos.mpr fB;let s:ℕ:=img.card-1
 have sS:img.card=s+1:=by omega
 have yk:s ≤ r:=by
  have:=Finset.card_le_univ img;simp at this;omega
 let e:Fin (s+1) ≃o img:=img.orderIsoOfFin sS;let ι:Fin (s+1) → Fin (r+1):=fun u=>(e u).1
 have hι:Monotone ι:=fun a b fi=>e.monotone fi
 let π:Fin (m+1) → Fin (s+1):=fun t=>e.symm ⟨ψ t,bi ψ (aP t)⟩
 have hπ:Monotone π:=fun a b fi=>e.symm.monotone (hψ fi)
 have yl:Surjective π:=fun u=>by
  rcases Finset.mem_image.mp (e u).2 with⟨t,_,ht⟩
  refine⟨t,?_⟩
  simp only[π];have:(⟨ψ t,bi ψ (aP t)⟩:img)=e u:=bk ht;rw[this,OrderIso.symm_apply_apply]
 have gC:∀t,(ι ∘ π) t=ψ t:=fun t=>by simp[ι,π]
 have uV:K.pM α hα x=K.pM π hπ (K.pM ι hι y):=by
  rw[←hx,K.pullMono_comp α hα θ hθ y,K.pullMono_comp π hπ ι hι y]
  exact K.pG (hθ.comp hα) (hι.comp hπ) (fun t=>(gC t).symm) y
 rw[uV]
 rcases (K.exists_ez (K.pM ι hι y)).choose_spec with⟨z,φ,hφ,oJ,ym,hz⟩
 have ez:K.ezDeg (K.pM π hπ (K.pM ι hι y)) =
   K.ezDeg (K.pM ι hι y):=by
  rw[ezDeg_eq_iff]
  refine⟨z,φ ∘ π,hφ.comp hπ,oJ.comp yl,ym,?_⟩
  exact(K.pullMono_comp π hπ φ hφ z).symm.trans (congrArg (K.pM π hπ) hz)
 rw[ez];exact le_trans (K.ezDeg_le _) yk
lemma ezDeg_face_le (K:SS0.{v}) {n:ℕ} (i:Fin (n+2)) (x:K.obj (n+1)) :
  K.ezDeg (K.fc i x) ≤ K.ezDeg x:=by
 rw[←K.pullMono_face];exact K.ezDeg_pullMono_le _ _ x
lemma ezDeg_degen_le (K:SS0.{v}) {n:ℕ} (j:Fin (n+1)) (x:K.obj n) :K.ezDeg (K.dg j x) ≤ K.ezDeg x:=by
 rw[←K.pullMono_degen];exact K.ezDeg_pullMono_le _ _ x
lemma i6 {q m n:ℕ} (θ:Fin (m+1) → Fin (n+1)) (hθ:Monotone θ) (x:(dQ.{v} q).obj n) :
  (dQ.{v} q).pM θ hθ x=⟨⟨x.down.1 ∘ θ,x.down.2.comp hθ⟩⟩:=by
 let f:SSHom (dQ.{v} n) (dQ.{v} q):=
  {app:=fun _ w=>⟨⟨x.down.1 ∘ w.down.1,x.down.2.comp w.down.2⟩⟩
   map_face:=fun _ _=>rfl
   map_degen:=fun _ _=>rfl}
 have lC:f.app n ⟨⟨_root_.id,monotone_id⟩⟩=x:=rfl
 have h1:=f.map_pullMono θ hθ ⟨⟨_root_.id,monotone_id⟩⟩;rw[lC] at h1
 change f.app m ((dQ.{v} n).pM θ hθ ⟨⟨_root_.id,monotone_id⟩⟩)=_ at h1;rw[←h1]
 suffices uW:∀ {a b:ℕ} (φ:Fin (a+1) → Fin (b+1)) (hφ:Monotone φ),
   (dQ.{v} b).pM φ hφ ⟨⟨_root_.id,monotone_id⟩⟩=⟨⟨φ,hφ⟩⟩ by
  rw[uW θ hθ]
 intro a b
 induction hs:a+b using dA generalizing a b with
 | h S ih=>
  intro φ hφ
  rcases b with _|b'
  ·have sT:∀k,(dQ.{v} 0).pt ⟨⟨_root_.id,monotone_id⟩⟩ k =
     ⟨⟨fun _=>0,monotone_const⟩⟩:=by
    intro k;induction k with
    | zero=>exact congrArg dl (bk (funext fun t=>(Fin.eq_zero _).trans (Fin.eq_zero _).symm))
    | succ k ihk=>change(dQ.{v} 0).dg 0 _=_;rw[ihk];rfl
   have qc:∀ (K:SS0.{v}) (ψ:Fin (a+1) → Fin 1) (hψ:Monotone ψ) (z:K.obj 0),
     K.pM ψ hψ z=K.pt z a:=fun K ψ hψ z=>by simp only[pM]
   replace qc:=qc (dQ.{v} 0) φ hφ ⟨⟨_root_.id,monotone_id⟩⟩
   exact qc.trans ((sT a).trans
    (congrArg dl (bk (funext fun _=>(Fin.eq_zero _).trans (Fin.eq_zero _).symm))))
  ·
   rcases fI φ hφ with⟨i,hi⟩|⟨ei,ez|⟨j,hj⟩⟩
   ·obtain⟨φ',oO,hf⟩:=ed hφ hi
    rw[(dQ.{v} (b' + 1)).pG hφ ((sAboveMono i).comp oO) hf
      ⟨⟨_root_.id,monotone_id⟩⟩,
     (dQ.{v} (b' + 1)).pullMono_face_right φ' oO i ⟨⟨_root_.id,monotone_id⟩⟩]
    let g:SSHom (dQ.{v} b') (dQ.{v} (b' + 1)):=
     {app:=fun _ w=>⟨⟨i.succAbove ∘ w.down.1,(sAboveMono i).comp w.down.2⟩⟩
      map_face:=fun _ _=>rfl
      map_degen:=fun _ _=>rfl}
    change(dQ.{v} (b' + 1)).pM φ' oO (g.app b' ⟨⟨_root_.id,monotone_id⟩⟩)=_
    rw[←g.map_pullMono φ' oO ⟨⟨_root_.id,monotone_id⟩⟩,
     ih (a+b') (by omega) rfl φ' oO]
    exact congrArg dl (bk (funext fun t=>(hf t).symm))
   ·subst ez;have k1:=hφ.strictMono_of_injective
     (Finite.injective_iff_surjective.mpr ei)
    have yn:=dS φ k1;subst yn;exact(dQ.{v} (b' + 1)).pullMono_id _
   ·rcases a with _|a'
    ·exact Fin.elim0 j
    ·
     obtain⟨jy,hf⟩:=gQ hφ hj
     rw[(dQ.{v} (b' + 1)).pG hφ (jy.comp (pAboveMono j)) hf
       ⟨⟨_root_.id,monotone_id⟩⟩,
      (dQ.{v} (b' + 1)).pullMono_degen_left (φ ∘ j.castSucc.succAbove) jy j
       ⟨⟨_root_.id,monotone_id⟩⟩,
      ih (a' + (b' + 1)) (by omega) rfl (φ ∘ j.castSucc.succAbove) jy]
     exact congrArg dl (bk (funext fun t=>(hf t).symm))
lemma jZ (q:ℕ) :(dQ.{v} q).IsNonDeg (⟨⟨_root_.id,monotone_id⟩⟩:(dQ.{v} q).obj q):=by
 cases q with
 | zero=>trivial
 | succ q'=>
  intro j z h
  have h1:(z.down.1 (j.predAbove j.castSucc))=j.castSucc:=
   congrFun (congrArg bl (congrArg ULift.down h)) j.castSucc
  have h2:(z.down.1 (j.predAbove j.succ))=j.succ:=
   congrFun (congrArg bl (congrArg ULift.down h)) j.succ
  have h3:j.predAbove j.castSucc=j.predAbove j.succ:=by ext;simp[Fin.predAbove]
  rw[h3,h2] at h1;exact ne_of_lt j.castSucc_lt_succ h1.symm
lemma fu (q:ℕ) {n:ℕ} (x:(dQ.{v} q).obj n) :
  (dQ.{v} q).ezDeg x ≤ q ∧ ((dQ.{v} q).ezDeg x=q ↔ Surjective x.down.1):=by
 have hx:x=(dQ.{v} q).pM x.down.1 x.down.2 ⟨⟨_root_.id,monotone_id⟩⟩:=
  (i6 x.down.1 x.down.2 (⟨⟨_root_.id,monotone_id⟩⟩:(dQ.{v} q).obj q)).symm
 have fL:(dQ.{v} q).ezDeg x ≤ q:=by
  rw[hx];exact le_trans ((dQ.{v} q).ezDeg_pullMono_le _ _ _) ((dQ.{v} q).ezDeg_le _)
 refine⟨fL,⟨fun ez=> ?_,fun ei=> ?_⟩⟩
 ·rcases ((dQ.{v} q).ezDeg_eq_iff x).mp ez with⟨y,θ,hθ,hs,m2,oP⟩
  rw[i6 θ hθ y] at oP;have gC:y.down.1 ∘ θ=x.down.1:=congrArg bl (congrArg ULift.down oP)
  have uX:StrictMono y.down.1:=by
   by_contra hn
   have hy:y=(dQ.{v} q).pM y.down.1 y.down.2 ⟨⟨_root_.id,monotone_id⟩⟩:=
    (i6 y.down.1 y.down.2 (⟨⟨_root_.id,monotone_id⟩⟩:(dQ.{v} q).obj q)).symm
   exact(dQ.{v} q).not_isNonDeg_of_not_strictMono _ _ hn _ (hy ▸ m2)
  have yo:=dS y.down.1 uX;rw[←gC,yo];exact hs
 ·rw[ezDeg_eq_iff];exact⟨⟨⟨_root_.id,monotone_id⟩⟩,x.down.1,x.down.2,ei,jZ q,hx.symm⟩
structure SubSS (K:SS0.{v}) where
 mem:∀n,Set (K.obj n)
 face_mem:∀ {n} (i:Fin (n+2)) {x:K.obj (n+1)},x ∈ mem (n+1) → K.fc i x ∈ mem n
 degen_mem:∀ {n} (j:Fin (n+1)) {x:K.obj n},x ∈ mem n → K.dg j x ∈ mem (n+1)
def SubSS.toSS (K:SS0.{v}) (S:SubSS K):SS0.{v} where
 obj n:={x:K.obj n // x ∈ S.mem n}
 fc i x:=⟨K.fc i x.1,S.face_mem i x.2⟩
 dg j x:=⟨K.dg j x.1,S.degen_mem j x.2⟩
 fF i j eL x:=bk (K.fF i j eL x.1)
 face_degen_lt i j eL x:=bk (K.face_degen_lt i j eL x.1)
 face_degen_eq i x:=bk (K.face_degen_eq i x.1)
 face_degen_succ i x:=bk (K.face_degen_succ i x.1)
 face_degen_gt i j eL x:=bk (K.face_degen_gt i j eL x.1)
 dD i j eL x:=bk (K.dD i j eL x.1)
def SubSS.incl {K:SS0.{v}} (S:SubSS K):SSHom (S.toSS K) K where
 app _:=bl
 map_face _ _:=rfl
 map_degen _ _:=rfl
def SubSS.preimage {E B:SS0.{v}} (q:SSHom E B) (S:SubSS B):SubSS E where
 mem n:={e|q.app n e ∈ S.mem n}
 face_mem {n} i {e} he:=by
  show q.app n (E.fc i e) ∈ S.mem n;rw[q.map_face];exact S.face_mem i he
 degen_mem {n} j {e} he:=by
  show q.app (n+1) (E.dg j e) ∈ S.mem (n+1);rw[q.map_degen];exact S.degen_mem j he
def SubSS.restrictHom {E B:SS0.{v}} (q:SSHom E B) (S:SubSS B) :
  SSHom ((S.preimage q).toSS E) (S.toSS B) where
 app n e:=⟨q.app n e.1,e.2⟩
 map_face i e:=bk (q.map_face i e.1)
 map_degen j e:=bk (q.map_degen j e.1)
def f6 (K:SS0.{v}) (d:ℕ):SubSS K where
 mem _:={x|K.ezDeg x ≤ d}
 face_mem {_} i {x} hx:=le_trans (K.ezDeg_face_le i x) hx
 degen_mem {_} j {x} hx:=le_trans (K.ezDeg_degen_le j x) hx
def i7 (K:SS0.{v}):SubSS K where
 mem _:=∅
 face_mem {_} _ {_} h:=False.elim h
 degen_mem {_} _ {_} h:=False.elim h
noncomputable def dK (R:Type) [CR R] (K:SS0.{v}) (n:ℕ) :(K.obj (n+1) →₀ R) →ₗ[R] (K.obj n →₀ R):=
 a4 R fun x:K.obj (n+1)=>aO.sum fun i:Fin (n+2)=>((-1:R) ^ i.1) • a2 (K.fc i x) (1:R)
lemma dJ (R:Type) [CR R] (K:SS0.{v}) (n:ℕ) (x:K.obj (n+1)) (r:R) :dK R K n (a2 x r) =
   aO.sum fun i:Fin (n+2)=>
    ((-1:R) ^ i.1*r) • a2 (K.fc i x) (1:R):=by
 simp only[dK,a5,bg]
 refine aS rfl fun i _=> ?_
 rw[smul_smul,mul_comm]
lemma jf (R:Type) [CR R] (K:SS0.{v}) (n:ℕ) (c:K.obj (n+2) →₀ R) :dK R K n (dK R K (n+1) c)=0:=by
 refine a6 c (by simp) (fun a b ha hb=>by simp[ha,hb]) fun x r=> ?_
 rw[dJ,map_sum]
 have lk:∀j:Fin (n+3),dK R K n (((-1:R) ^ j.1*r) • a2 (K.fc j x) (1:R)) =
    aO.sum fun i:Fin (n+2)=>((-1:R) ^ i.1*((-1:R) ^ j.1*r)) •
      a2 (K.fc i (K.fc j x)) (1:R):=fun j=>by
  rw[ae,smul_eq_mul,mul_one,dJ]
 simp only[lk]
 have mS:(aO.sum fun j:Fin (n+3)=>aO.sum fun i:Fin (n+2)=>
    ((-1:R) ^ i.1*((-1:R) ^ j.1*r)) • a2 (K.fc i (K.fc j x)) (1:R)) =
   (aO.sum fun p:{p:Fin (n+2) × Fin (n+2) // p.1 ≤ p.2}=>
    ((-1:R) ^ p.1.1.1*((-1:R) ^ (p.1.2.1+1)*r)) • a2 (K.fc p.1.1 (K.fc p.1.2.succ x)) (1:R)) +
   (aO.sum fun p:{p:Fin (n+2) × Fin (n+2) // p.1 ≤ p.2}=>
    ((-1:R) ^ p.1.2.1*((-1:R) ^ p.1.1.1*r)) •
     a2 (K.fc p.1.2 (K.fc p.1.1.castSucc x)) (1:R)):=by
  rw[Finset.sum_sigma'];let S:=Σ _:Fin (n+3),Fin (n+2);let P:={p:Fin (n+2) × Fin (n+2) // p.1 ≤ p.2}
  let e:P ⊕ P ≃ S:=
   {toFun:=fun s=>match s with
     | Sum.inl p=>⟨p.1.2.succ,p.1.1⟩
     | Sum.inr p=>⟨p.1.1.castSucc,p.1.2⟩
    invFun:=fun s=>
     if h:s.2.1 < s.1.1 then
      Sum.inl ⟨(s.2,⟨s.1.1-1,by have:=s.1.2;omega⟩),
       aL.mpr (by change s.2.1 ≤ s.1.1-1;omega)⟩
     else
      Sum.inr ⟨(⟨s.1.1,by omega⟩,s.2),aL.mpr (by change s.1.1 ≤ s.2.1;omega)⟩
    left_inv:=fun s=>by
     cases s with
     | inl p=>
      have h:p.1.1.1 < p.1.2.1+1:=Nat.lt_succ_of_le p.2;simp only[ao,dif_pos h];congr 1
     | inr p=>
      have h:¬(p.1.2.1 < p.1.1.1):=not_lt_of_ge p.2;simp only[ap,dif_neg h];congr 1
    right_inv:=fun s=>by
     rcases s with⟨j,i⟩
     by_cases h:i.1 < j.1
     ·simp only[dif_pos h]
      refine Sigma.ext (al (by change j.1-1+1=j.1;omega)) ?_
      exact heq_of_eq rfl
     ·simp only[dif_neg h];rfl}
  exact(dp e fun s:S=>((-1:R) ^ s.2.1*((-1:R) ^ s.1.1*r)) •
    a2 (K.fc s.2 (K.fc s.1 x)) (1:R)).symm.trans
   (Fintype.sum_sum_type _)
 rw[mS,←aW]
 refine aT fun p _=> ?_
 rw[K.fF p.1.1 p.1.2 p.2 x,←add_smul]
 have h0:(-1:R) ^ p.1.1.1*((-1:R) ^ (p.1.2.1+1)*r) +
   (-1:R) ^ p.1.2.1*((-1:R) ^ p.1.1.1*r)=0:=by
  rw[pow_succ];ring
 rw[h0,zero_smul]
noncomputable def ch (R:Type) [CR R] (K:SS0.{v}):Ch.{v} R where
 X n:=K.obj n →₀ R
 instAdd _:=Finsupp.instAddCommGroup
 instMod _:=Finsupp.module _ R
 d n:=dK R K n
 dd n:=jf R K n
noncomputable def ea (R:Type) [CR R] {K L:SS0.{v}} (f:SSHom K L) :Ch.Hom (ch R K) (ch R L) where
 f n:=a3 R R (f.app n)
 comm n c:=by
  change a3 R R (f.app n) (dK R K n c) =dK R L n (a3 R R (f.app (n+1)) c)
  refine a6 c (by simp) (fun a b ha hb=>by rw[map_add,map_add,map_add,map_add,ha,hb]) fun x r=> ?_
  have oQ:∀ {k} (g:K.obj k → L.obj k) (y:K.obj k) (s:R),
    a3 R R g (a2 y s)=a2 (g y) s:=
   fun _ _ _=>a8
  rw[oQ,dJ,dJ,map_sum]
  refine aS rfl fun i _=> ?_
  rw[map_smul,oQ,f.map_face]
noncomputable abbrev H (R:Type) [CR R] (K:SS0.{v}) (n:ℕ):Type v:=(ch R K).Hl n
noncomputable abbrev dP (R:Type) [CR R] {K L:SS0.{v}} (f:SSHom K L) (n:ℕ) :H R K n →ₗ[R] H R L n:=
 (ea R f).hM n
lemma iz (R:Type) [CR R] (K:SS0.{v}) (n:ℕ) :dP R (SSHom.id K) n=bL:=by
 have:ea R (SSHom.id K)=Ch.Hom.id (ch R K):=by
  have hf:(ea R (SSHom.id K)).f=(Ch.Hom.id (ch R K)).f:=by
   funext k;apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring;change a3 R R _ (a2 x 1)=a2 x 1
   exact a8
  cases h1:ea R (SSHom.id K);cases h2:Ch.Hom.id (ch R K)
  simp only[h1,h2] at hf;subst hf;rfl
 rw[dP,this,Ch.Hom.hO]
lemma e5 (R:Type) [CR R] {K L M:SS0.{v}} (g:SSHom L M) (f:SSHom K L) (n:ℕ) :
  dP R (g.comp f) n=(dP R g n).comp (dP R f n):=by
 have:ea R (g.comp f)=(ea R g).comp (ea R f):=by
  have hf:(ea R (g.comp f)).f=((ea R g).comp (ea R f)).f:=by
   funext k;apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring
   change a3 R R (g.app k ∘ f.app k) (a2 x 1) =a3 R R (g.app k) (a3 R R (f.app k) (a2 x 1))
   simp only[Finsupp.lmapDomain_apply,a8,cJ]
  cases h1:ea R (g.comp f);cases h2:(ea R g).comp (ea R f)
  simp only[h1,h2] at hf;subst hf;rfl
 rw[dP,this,Ch.Hom.hZ]
noncomputable def gn (S:Submonoid ℤ) (K:SS0.{v}) (n:ℕ) :
  H (Localization S) K n ≃ₗ[Localization S] LocalizedModule S (H ℤ K n):=by
 let R:=Localization S;have kJ:∀a:ℤ,algebraMap ℤ R a=cd a 1:=fun a=>rfl
 have nY:∀ {M:Type v} [AG M] [Module R M] (a:ℤ) (x:M),
   a • x=(algebraMap ℤ R a) • x:=fun a x=>by
  rw[eq_intCast,Int.cast_smul_eq_zsmul]
 let fp:∀k,(K.obj k →₀ ℤ) →ₗ[ℤ] (K.obj k →₀ R):=fun k=>
  {toFun:=Finsupp.mapRange (algebraMap ℤ R) (map_zero _)
   map_add':=fun a b=>by ext y;simp
   map_smul':=fun a d=>by ext y;simp[nY]}
 have j3:∀ {k} (x:K.obj k) (a:ℤ),
   fp k (a2 x a)=a2 x (algebraMap ℤ R a):=
  fun _ _=>Finsupp.mapRange_single (hf:=map_zero _)
 have gD:∀k (c:K.obj (k+1) →₀ ℤ),
   dK R K k (fp (k+1) c)=fp k (dK ℤ K k c):=by
  intro k c
  refine a6 c (by simp) (fun a b ha hb=>by simp[ha,hb]) fun x m=> ?_
  rw[j3,dJ,dJ,map_sum]
  refine aS rfl fun i _=> ?_
  rw[ae,ae,smul_eq_mul,smul_eq_mul,mul_one,mul_one,j3,map_mul,map_pow,map_neg,map_one]
 have clear_denom:∀ {k:ℕ} (c:K.obj k →₀ R),
   ∃ (s:S) (yp:K.obj k →₀ ℤ),(cd 1 s:R) • fp k yp=c:=by
  intro k c
  refine a6 c ⟨1,0,by simp⟩ ?_ ?_
  ·rintro j4 j5 ⟨fA,yq,rfl⟩ ⟨eY,yr,rfl⟩
   refine⟨fA*eY,eY.1 • yq+fA.1 • yr,?_⟩
   have iR:(cd 1 (fA*eY):R)*algebraMap ℤ R eY.1 =
     cd 1 fA:=by
    rw[kJ,Localization.mk_mul,cg,Localization.r_iff_exists]
    exact⟨1,by simp only[OneMemClass.coe_one,Submonoid.coe_mul];ring⟩
   have jx:(cd 1 (fA*eY):R)*algebraMap ℤ R fA.1 =
     cd 1 eY:=by
    rw[kJ,Localization.mk_mul,cg,Localization.r_iff_exists]
    exact⟨1,by simp only[OneMemClass.coe_one,Submonoid.coe_mul];ring⟩
   have rG:∀ (a:ℤ) (d:K.obj k →₀ ℤ),
     fp k (a • d)=(algebraMap ℤ R a) • fp k d:=by
    intro a d;ext y;simp[fp]
   rw[map_add,smul_add,rG,rG,smul_smul,smul_smul,iR,jx]
  ·intro x r
   induction r using cf with|H p=>
   refine⟨p.2,a2 x p.1,?_⟩
   rw[j3,ae,smul_eq_mul,kJ,Localization.mk_mul,one_mul,mul_one]
 have fwdC_ker:∀ {k:ℕ} {c:K.obj k →₀ ℤ},
   fp k c=0 → ∃u:S,u.1 • c=0:=by
  intro k c hc
  classical
  have sT:∀x ∈ c.support,∃u:S,(u:ℤ)*c x=0:=by
   intro x _
   have hx:cd (c x) 1=(cd 0 1:R):=by
    have:=aj.mp hc x;simpa[fp,kJ,Localization.mk_zero] using this
   rw[cg,Localization.r_iff_exists] at hx
   rcases hx with⟨u,hu⟩
   exact⟨u,by simpa using hu⟩
  choose U hU using sT
  refine⟨c.support.attach.prod fun x=>U x.1 x.2,?_⟩
  ext x
  by_cases hx:x ∈ c.support
  ·change(c.support.attach.prod fun y=>U y.1 y.2:S).1*c x=0
   rcases Finset.dvd_prod_of_mem (fun y:{y // y ∈ c.support}=>U y.1 y.2)
    (Finset.mem_attach _ ⟨x,hx⟩) with⟨q,hq⟩
   have kK:((c.support.attach.prod fun y=>U y.1 y.2:S):ℤ) =
     (U x hx:ℤ)*(q:ℤ):=by rw[hq,Submonoid.coe_mul]
   rw[kK,mul_assoc,mul_comm (q:ℤ),←mul_assoc,hU x hx,zero_mul]
  ·have xY:c x=0:=Finsupp.notMem_support_iff.mp hx
   change(c.support.attach.prod fun y=>U y.1 y.2:S).1*c x=0;rw[xY,mul_zero]
 have mT:∀ {k:ℕ} (a:ℤ) (d:K.obj k →₀ ℤ),
   fp k (a • d)=(algebraMap ℤ R a) • fp k d:=by
  intro k a d;ext y;simp[fp]
 have fwd_cyc:∀ {z:K.obj n →₀ ℤ},z ∈ (ch ℤ K).cy n → fp n z ∈ (ch R K).cy n:=by
  intro z hz
  cases n with
  | zero=>trivial
  | succ m=>
   change dK R K m (fp (m+1) z)=0;rw[gD];change fp m (dK ℤ K m z)=0
   rw[show dK ℤ K m z=0 from hz,map_zero]
 let φZ:H ℤ K n →ₗ[ℤ] H R K n:=Submodule.liftQ ((ch ℤ K).bD n)
   {toFun:=fun z=>(ch R K).mkH (fp n z.1) (fwd_cyc z.2)
    map_add':=fun a b=>by
     let a0:K.obj n →₀ ℤ:=a.1;let b0:K.obj n →₀ ℤ:=b.1
     have ez:fp n (a0+b0)=fp n a0+fp n b0:=map_add (fp n) a0 b0
     exact congrArg (bA (p:=(ch R K).bD n)) (bk ez)
    map_smul':=fun a z=>by
     let z0:K.obj n →₀ ℤ:=z.1;have uY:fp n (a • z0)=(algebraMap ℤ R a) • fp n z0:=mT a z0
     have gf:(⟨fp n (a • z0),fwd_cyc (a • z).2⟩:(ch R K).cy n) =
       (algebraMap ℤ R a) • ⟨fp n z0,fwd_cyc z.2⟩:=bk uY
     refine(congrArg (bA (p:=(ch R K).bD n)) gf).trans ?_
     exact(nY a ((ch R K).mkH (fp n z0) (fwd_cyc z.2))).symm}
   (by
    rintro⟨z,hz⟩ ⟨w,hw⟩;have ys:dK ℤ K n w=z:=hw;change(ch R K).mkH (fp n z) (fwd_cyc hz)=0
    exact((ch R K).mZ (fp n z) (fwd_cyc hz)).mpr ⟨fp (n+1) w,(gD n w).trans (congrArg (fp n) ys)⟩)
 have g6:∀s:S,IsUnit (Algebra.lsmul ℤ ℤ (H R K n) (s:ℤ)):=fun s=>by
  have h1:(cd 1 s:R)*algebraMap ℤ R s.1=1:=by
   rw[kJ,Localization.mk_mul,one_mul,mul_one,Localization.mk_self]
  have h2:algebraMap ℤ R s.1*(cd 1 s:R)=1:=by
   rw[mul_comm,h1]
  let yt:Module.End ℤ (H R K n):=
   {toFun:=fun c=>(cd 1 s:R) • c
    map_add':=smul_add _
    map_smul':=fun a c=>smul_comm _ _ _}
  refine⟨⟨Algebra.lsmul ℤ ℤ (H R K n) (s:ℤ),yt,?_,?_⟩,rfl⟩
  ·ext c;change(s:ℤ) • ((cd 1 s:R) • c)=c;rw[nY (s:ℤ),smul_smul,h2,one_smul]
  ·ext c;change(cd 1 s:R) • ((s:ℤ) • c)=c;rw[nY (s:ℤ),smul_smul,h1,one_smul]
 have jJ:∀ (c:H ℤ K n) (t:S),LocalizedModule.lift S φZ g6 (c4 c t) =
    (cd 1 t:R) • φZ c:=fun c t=>by
  refine(LocalizedModule.lift_mk S φZ g6 c t).trans ?_
  have kl:algebraMap ℤ R t.1*(cd 1 t:R)=1:=by
   rw[kJ,Localization.mk_mul,mul_one,one_mul,Localization.mk_self]
  have yu:((g6 t).unit:Module.End ℤ (H R K n)) ((cd 1 t:R) • φZ c)=φZ c:=by
   change(t:ℤ) • ((cd 1 t:R) • φZ c)=φZ c;rw[nY (t:ℤ),smul_smul,kl,one_smul]
  have yv:((↑(g6 t).unit⁻¹ : Module.End ℤ (H R K n)).comp
    (↑(g6 t).unit:Module.End ℤ (H R K n)))=1:=(g6 t).unit.inv_val
  have:=congrArg (↑(g6 t).unit⁻¹ : Module.End ℤ (H R K n)) yu
  have gC:=LinearMap.congr_fun yv ((cd 1 t:R) • φZ c);exact this.symm.trans gC
 let inv:LocalizedModule S (H ℤ K n) →ₗ[R] H R K n:=
  {toFun:=LocalizedModule.lift S φZ g6
   map_add':=map_add _
   map_smul':=fun r x=>by
    induction r using cf with|H p=>
    induction x using c6 with|h c t=>
    simp only[RingHom.id_apply]
    change LocalizedModule.lift S φZ _ (cd p.1 p.2 • c4 c t) =
     cd p.1 p.2 • LocalizedModule.lift S φZ _ (c4 c t)
    have rG:cd p.1 p.2 • c4 c t =
      c4 (p.1 • c) (p.2*t):=cc p.1 c p.2 t
    change LocalizedModule.lift S φZ g6 (cd p.1 p.2 • c4 c t) =
     cd p.1 p.2 • LocalizedModule.lift S φZ g6 (c4 c t)
    rw[rG,jJ,jJ,map_zsmul]
    change(cd 1 (p.2*t):R) • (p.1 • φZ c) =(cd p.1 p.2:R) • ((cd 1 t:R) • φZ c)
    have:p.1 • φZ c=(algebraMap ℤ R p.1) • φZ c:=nY p.1 (φZ c)
    rw[this,smul_smul,smul_smul,kJ,Localization.mk_mul,Localization.mk_mul,one_mul,mul_one,mul_one]}
 have hh:Bijective inv:=by
  refine⟨?_,?_⟩
  ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro x h0
   revert h0
   induction x using c6 with|h c t=>
   rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
   let z:K.obj n →₀ ℤ:=z1;intro h0
   have h1:(cd 1 t:R) • (ch R K).mkH (fp n z) (fwd_cyc hz)=0:=
    (jJ ((ch ℤ K).mkH z hz) t).symm.trans h0
   have h2:(ch R K).mkH (fp n z) (fwd_cyc hz)=0:=by
    have nl:=congrArg ((algebraMap ℤ R t.1) • ·) h1
    have kl:algebraMap ℤ R t.1*cd 1 t=1:=by
     rw[kJ,Localization.mk_mul,mul_one,one_mul,Localization.mk_self]
    rw[smul_smul,kl,one_smul,smul_zero] at nl;exact nl
   rcases ((ch R K).mZ (fp n z) (fwd_cyc hz)).mp h2 with⟨w,hw⟩
   obtain⟨s,gO,rfl⟩:=clear_denom w
   have kl:(algebraMap ℤ R s.1)*cd 1 s=1:=by
    rw[kJ,Localization.mk_mul,mul_one,one_mul,Localization.mk_self]
   have h3:fp n (dK ℤ K n gO-s.1 • z)=0:=by
    rw[map_sub,←gD,mT];have Ct:dK R K n ((cd 1 s:R) • fp (n+1) gO)=fp n z:=hw
    have:=congrArg ((algebraMap ℤ R s.1) • ·) Ct;rw[←map_smul,smul_smul,kl,one_smul] at this
    rw[this,sub_self]
   obtain⟨u,hu⟩:=fwdC_ker h3;rw[smul_sub,sub_eq_zero,←map_smul,smul_smul] at hu
   change c4 ((ch ℤ K).mkH z hz) t=0
   have uZ:((u.1*s.1:ℤ)) • (ch ℤ K).mkH z1 hz=0:=by
    have rG:((u.1*s.1:ℤ)) • (ch ℤ K).mkH z1 hz =
      (ch ℤ K).mkH (((u.1*s.1:ℤ)) • z1) (bu _ _ hz):=rfl
    rw[rG];exact((ch ℤ K).mZ _ _).mpr ⟨u.1 • gO,hu⟩
   rw[←LocalizedModule.zero_mk t,c5]
   refine⟨u*s,?_⟩
   simp only[smul_zero]
   have:((u.1*s.1:ℤ)) • (t.1 • (ch ℤ K).mkH z hz) =
     t.1 • (((u.1*s.1:ℤ)) • (ch ℤ K).mkH z hz):=smul_comm _ _ _
   exact this.trans (by rw[uZ,smul_zero])
  ·intro y
   rcases bz _ y with⟨⟨z,hz⟩,rfl⟩
   obtain⟨s,hP,rfl⟩:=clear_denom z
   have kl:(algebraMap ℤ R s.1)*cd 1 s=1:=by
    rw[kJ,Localization.mk_mul,mul_one,one_mul,Localization.mk_self]
   obtain⟨u,oR⟩:∃u:S,u.1 • hP ∈ (ch ℤ K).cy n:=by
    cases n with
    | zero=>exact⟨1,trivial⟩
    | succ m=>
     have Cu:fp m (dK ℤ K m hP)=0:=by
      rw[←gD];have h1:dK R K m ((cd 1 s:R) • fp (m+1) hP)=0:=hz
      have:=congrArg ((algebraMap ℤ R s.1) • ·) h1
      rw[←map_smul,smul_smul,kl,one_smul,smul_zero] at this;exact this
     obtain⟨u,hu⟩:=fwdC_ker Cu;exact⟨u,by change dK ℤ K m (u.1 • hP)=0;rw[map_smul];exact hu⟩
   refine⟨c4 ((ch ℤ K).mkH (u.1 • hP) oR) (u*s),?_⟩
   change LocalizedModule.lift S φZ g6 (c4 ((ch ℤ K).mkH (u.1 • hP) oR) (u*s))=_;rw[jJ]
   refine congrArg (bA (p:=(ch R K).bD n)) (bk ?_)
   change(cd 1 (u*s):R) • fp n (u.1 • hP) =(cd 1 s:R) • fp n hP;rw[mT,smul_smul];congr 1
   rw[kJ,Localization.mk_mul,cg,Localization.r_iff_exists];exact⟨1,by simp[Submonoid.coe_mul];ring⟩
 exact(bM inv hh).symm
lemma hQ (R:Type) [CR R] {K L:SS0.{v}} (F G:Ch.Hom (ch R K) (ch R L)) (f0 g0:∀n,K.obj n → L.obj n)
  (hF:∀k (x:K.obj k) (r:R),F.f k (a2 x r)=a2 (f0 k x) r)
  (hG:∀k (x:K.obj k) (r:R),G.f k (a2 x r)=a2 (g0 k x) r)
  (hE:∀n:ℕ,Fin (n+1) → K.obj n → L.obj (n+1))
  (nn:∀ {n} (x:K.obj n),L.fc 0 (hE n 0 x)=f0 n x)
  (B7:∀ {n} (x:K.obj n),L.fc (an (n+1)) (hE n (an n) x)=g0 n x)
  (mU:∀ {n} (i:Fin (n+3)) (j:Fin (n+2)),(eL:i.1 < j.1) → ∀x:K.obj (n+1),
   L.fc i (hE (n+1) j x) =
    hE n ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x))
  (mV:∀ {n} (j:Fin n) (x:K.obj n),
   L.fc j.succ.castSucc (hE n j.succ x)=L.fc j.succ.castSucc (hE n j.castSucc x))
  (mW:∀ {n} (i:Fin (n+3)) (j:Fin (n+2)),(eL:j.1+1 < i.1) → ∀x:K.obj (n+1),
   L.fc i (hE (n+1) j x) =
    hE n ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x))
  (n:ℕ):F.hM n=G.hM n:=by
 let D:∀k,(K.obj k →₀ R) →ₗ[R] (L.obj (k+1) →₀ R):=fun k=>a4 R fun x:K.obj k=>
   aO.sum fun j:Fin (k+1)=>((-1:R) ^ j.1) • a2 (hE k j x) (1:R)
 have hD:∀ (m:ℕ) (y:K.obj m) (s:R),D m (a2 y s)=aO.sum fun j:Fin (m+1)=>
    ((-1:R) ^ j.1*s) • a2 (hE m j y) (1:R):=fun m y s=>by
  simp only[D,a5,bg];exact aS rfl fun j _=>by rw[smul_smul,mul_comm]
 have yw:Ch.Htpy F G:=
  {h:=D
   eq_zero:=fun c1=>by
    let c:K.obj 0 →₀ R:=c1;let F0:(K.obj 0 →₀ R) →ₗ[R] (L.obj 0 →₀ R):=F.f 0
    let G0:(K.obj 0 →₀ R) →ₗ[R] (L.obj 0 →₀ R):=G.f 0;change dK R L 0 (D 0 c)=F0 c-G0 c;refine a6 c
     (by rw[map_zero,map_zero,map_zero,map_zero,sub_self])
     (fun a b ha hb=>by rw[map_add,map_add,map_add,map_add,ha,hb];abel) fun x r=> ?_
    change dK R L 0 (D 0 (a2 x r)) =F.f 0 (a2 x r)-G.f 0 (a2 x r)
    rw[hF,hG,hD,ay,aq,pow_zero,one_mul,ae,smul_eq_mul,mul_one,dJ,az,
     nn x,show L.fc 1 (hE 0 0 x)=g0 0 x from B7 x]
    simp only[aq,ar,pow_zero,pow_one,ae,smul_eq_mul,one_mul,neg_one_mul,mul_one,Finsupp.single_neg]
    exact(sub_eq_add_neg (a2 (f0 0 x) r) (a2 (g0 0 x) r)).symm
   eq_succ:=fun k c1=>by
    let c:K.obj (k+1) →₀ R:=c1;let Fk:(K.obj (k+1) →₀ R) →ₗ[R] (L.obj (k+1) →₀ R):=F.f (k+1)
    let Gk:(K.obj (k+1) →₀ R) →ₗ[R] (L.obj (k+1) →₀ R):=G.f (k+1)
    change dK R L (k+1) (D (k+1) c)+D k (dK R K k c)=Fk c-Gk c;refine a6 c
     (by rw[map_zero,map_zero,map_zero,map_zero,map_zero,map_zero,add_zero,sub_self])
     (fun a b ha hb=>by
      have lhs:(dK R L (k+1) (D (k+1) a)+dK R L (k+1) (D (k+1) b)) +
        (D k (dK R K k a)+D k (dK R K k b)) =
        (dK R L (k+1) (D (k+1) a)+D k (dK R K k a)) +
        (dK R L (k+1) (D (k+1) b)+D k (dK R K k b)):=by abel
      rw[map_add,map_add,map_add,map_add,map_add,map_add,lhs,ha,hb];abel)
     fun x r=> ?_
    change dK R L (k+1) (D (k+1) (a2 x r)) +D k (dK R K k (a2 x r)) =
     F.f (k+1) (a2 x r)-G.f (k+1) (a2 x r)
    rw[hF,hG,hD,map_sum,dJ,map_sum]
    let gm:Fin (k+2) → Fin (k+3) → (L.obj (k+1) →₀ R):=fun j i=>((-1:R) ^ i.1*((-1:R) ^ j.1*r)) •
      a2 (L.fc i (hE (k+1) j x)) (1:R)
    let kd:Fin (k+2) → Fin (k+1) → (L.obj (k+1) →₀ R):=fun a b=>((-1:R) ^ b.1*((-1:R) ^ a.1*r)) •
      a2 (hE k b (K.fc a x)) (1:R)
    have h1:(aO.sum fun j:Fin (k+2)=>dK R L (k+1) (((-1:R) ^ j.1*r) •
       a2 (hE (k+1) j x) (1:R))) =
      aO.sum fun j:Fin (k+2)=>
       aO.sum fun i:Fin (k+3)=>gm j i:=
     aS rfl fun j _=>by
      rw[ae,smul_eq_mul,mul_one,dJ]
    have h2:(aO.sum fun a:Fin (k+2)=>D k (((-1:R) ^ a.1*r) • a2 (K.fc a x) (1:R))) =
      aO.sum fun a:Fin (k+2)=>
       aO.sum fun b:Fin (k+1)=>kd a b:=
     aS rfl fun a _=>by
      rw[ae,smul_eq_mul,mul_one,hD]
    rw[h1,h2]
    have qH:∀j:Fin (k+2),(aO.sum fun i:Fin (k+3)=>gm j i) =(gm j j.castSucc+gm j j.succ) +
       ((aO.filter fun i:Fin (k+3)=>i.1 < j.1).sum (gm j) +
       (aO.filter fun i:Fin (k+3)=>j.1+1 < i.1).sum (gm j)):=by
     intro j;rw[←Finset.sum_pair (Fin.ne_of_lt j.castSucc_lt_succ)]
     let s1:Finset (Fin (k+3)):={j.castSucc,j.succ}
     let s2:Finset (Fin (k+3)):=aO.filter fun i=>i.1 < j.1
     let s3:Finset (Fin (k+3)):=aO.filter fun i=>j.1+1 < i.1
     have yx:Disjoint s2 s3:=Finset.disjoint_filter.mpr fun _ _ a b=>by omega
     have yy:Disjoint s1 (s2 ∪ s3):=Finset.disjoint_left.mpr fun i hi B8=>by
      simp only[s1,s2,s3,Finset.mem_insert,bh,Finset.mem_union,aQ,aP,true_and] at hi B8
      rcases hi with rfl|rfl <;>
       simp only[ap,ao] at B8 <;> omega
     rw[←Finset.sum_union yx,←Finset.sum_union yy];congr 1;ext i
     simp only[s1,s2,s3,aP,Finset.mem_union,Finset.mem_insert,bh,aQ,true_and,Fin.ext_iff,ap,ao]
     exact iff_of_true trivial (by have:=i.2;have:=j.2;omega)
    simp only[qH,aW]
    have sG:(aO.sum fun j:Fin (k+2)=>gm j j.castSucc) +(aO.sum fun j:Fin (k+2)=>gm j j.succ) =
      a2 (f0 (k+1) x) r-a2 (g0 (k+1) x) r:=by
     conv_lhs=>arg 1;rw[au]
     conv_lhs=>arg 2;rw[av]
     have yz:(aO.sum fun j:Fin (k+1)=>gm j.succ j.succ.castSucc) +
       (aO.sum fun j:Fin (k+1)=>gm j.castSucc j.castSucc.succ)=0:=by
      rw[←aW]
      refine aT fun j _=> ?_
      have qI:j.castSucc.succ=j.succ.castSucc:=al rfl;simp only[gm,qI,mV j x,←add_smul,ap,ao]
      rw[show(-1:R) ^ (j.1+1)*((-1:R) ^ (j.1+1)*r) +
       (-1:R) ^ (j.1+1)*((-1:R) ^ j.1*r)=0 by rw[pow_succ];ring,zero_smul]
     have qc:gm 0 (0:Fin (k+2)).castSucc=a2 (f0 (k+1) x) r:=by
      simp only[gm,Fin.castSucc_zero,aq,pow_zero,one_mul,nn x,ae,smul_eq_mul,mul_one]
     have Cv:gm (an (k+1)) (an (k+1)).succ =
       -a2 (g0 (k+1) x) r:=by
      have v0:(-1:R) ^ (k+2)*((-1:R) ^ (k+1)*r) = -r:=by
       have ug:(-1:R) ^ (k+1)*(-1:R) ^ (k+1)=1:=by
        rw[←pow_add,show k+1+(k+1)=2*(k+1) by omega,pow_mul];norm_num
       rw[show k+2=(k+1)+1 by omega,pow_succ]
       linear_combination -r*ug
      have Cw:(an (k+1)).succ=an (k+2):=al rfl
      simp only[gm,Cw,as,v0,B7 x,ae,smul_eq_mul,mul_one,Finsupp.single_neg]
     rw[qc,Cv]
     have fi:∀ (u w a b:L.obj (k+1) →₀ R),(u+a)+(b + -w)=(u-w)+(a+b):=
      fun _ _ _ _=>by abel
     rw[fi,yz,add_zero]
    have yA:(aO.sum fun j:Fin (k+2)=>(aO.filter fun i:Fin (k+3)=>i.1 < j.1).sum (gm j)) =
      -(aO.sum fun a:Fin (k+2)=>
       (aO.filter fun b:Fin (k+1)=>a.1 ≤ b.1).sum (kd a)):=by
     rw[←aX];simp only[←aX];rw[Finset.sum_sigma',Finset.sum_sigma']
     refine aZ (fun p hp=>
       ⟨⟨p.2.1,by
        have:=p.1.2;have h0:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
        omega⟩,
       ⟨p.1.1-1,by
        have:=p.1.2;have h0:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
        omega⟩⟩)
      (fun p hp=>by
       have:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
       exact Finset.mem_sigma.mpr ⟨aP _,
        aQ.mpr ⟨aP _,by dsimp only;omega⟩⟩)
      (fun gg mb gE mc ez=>by
       have _:=(aQ.mp (Finset.mem_sigma.mp mb).2).2;have _:=(aQ.mp (Finset.mem_sigma.mp mc).2).2
       have ha:gg.2.1=gE.2.1:=congrArg (fun q=>q.1.1) ez
       have hb:gg.1.1-1=gE.1.1-1:=congrArg (fun q=>q.2.1) ez
       exact Sigma.ext (al (by omega)) (heq_of_eq (al ha)))
      (fun q hq=>by
       have:=(aQ.mp (Finset.mem_sigma.mp hq).2).2
       exact⟨⟨q.2.succ,q.1.castSucc⟩,Finset.mem_sigma.mpr ⟨aP _,aQ.mpr ⟨aP _,
         by simp only[ap,ao];omega⟩⟩,
        Sigma.ext (al rfl) (heq_of_eq (al rfl))⟩)
      (fun p hp=>by
       have eL:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
       have fZ:p.1.1=(p.1.1-1)+1:=by omega
       dsimp only[gm,kd];rw[mU p.2 p.1 eL x,←neg_smul]
       congr 1;conv_lhs=>rw[fZ,pow_succ]
       ring)
    have yB:(aO.sum fun j:Fin (k+2)=>(aO.filter fun i:Fin (k+3)=>j.1+1 < i.1).sum (gm j)) =
      -(aO.sum fun a:Fin (k+2)=>
       (aO.filter fun b:Fin (k+1)=>b.1 < a.1).sum (kd a)):=by
     rw[←aX];simp only[←aX];rw[Finset.sum_sigma',Finset.sum_sigma']
     refine aZ (fun p hp=>
       ⟨⟨p.2.1-1,by have:=p.2.2;omega⟩,
       ⟨p.1.1,by
        have:=p.2.2;have h0:p.1.1+1 < p.2.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
        omega⟩⟩)
      (fun p hp=>by
       have:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
       exact Finset.mem_sigma.mpr ⟨aP _,
        aQ.mpr ⟨aP _,by dsimp only;omega⟩⟩)
      (fun gg mb gE mc ez=>by
       have _:=(aQ.mp (Finset.mem_sigma.mp mb).2).2;have _:=(aQ.mp (Finset.mem_sigma.mp mc).2).2
       have ha:gg.2.1-1=gE.2.1-1:=congrArg (fun q=>q.1.1) ez
       have hb:gg.1.1=gE.1.1:=congrArg (fun q=>q.2.1) ez
       exact Sigma.ext (al hb) (heq_of_eq (al (by omega))))
      (fun q hq=>by
       have:=(aQ.mp (Finset.mem_sigma.mp hq).2).2
       exact⟨⟨q.2.castSucc,q.1.succ⟩,Finset.mem_sigma.mpr ⟨aP _,aQ.mpr ⟨aP _,
         by simp only[ap,ao];omega⟩⟩,
        Sigma.ext (al rfl) (heq_of_eq (al rfl))⟩)
      (fun p hp=>by
       have eL:p.1.1+1 < p.2.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
       have fZ:p.2.1=(p.2.1-1)+1:=by omega
       dsimp only[gm,kd];rw[mW p.2 p.1 eL x,←neg_smul]
       congr 1;conv_lhs=>rw[fZ,pow_succ]
       ring)
    have v1:(aO.sum fun a:Fin (k+2)=>aO.sum fun b:Fin (k+1)=>kd a b) =
      (aO.sum fun a:Fin (k+2)=>(aO.filter fun b:Fin (k+1)=>a.1 ≤ b.1).sum (kd a)) +
      (aO.sum fun a:Fin (k+2)=>
       (aO.filter fun b:Fin (k+1)=>b.1 < a.1).sum (kd a)):=by
     rw[←aW]
     refine aS rfl fun a _=> ?_
     rw[←Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _=>by omega)]
     congr 1;ext b;simp only[aP,Finset.mem_union,aQ,
      true_and];exact iff_of_true trivial (le_or_gt a.1 b.1)
    rw[sG,yA,yB,v1];abel}
 exact yw.homolMap_eq n
def eJ (R:Type) [CR R] (K:SS0.{v}):Prop:=∀n,Bijective (dP R K.toPt n)
lemma go (R:Type) [CR R] :Nonempty (H R Pt.{v} 0 ≃ₗ[R] R) ∧ ∀n,Ss (H R Pt.{v} (n+1)):=by
 have qJ:∀m,dK R Pt.{v} (2*m)=0:=by
  intro m;apply Finsupp.lhom_ext';intro u;apply LinearMap.ext_ring
  have h1:=dJ R Pt.{v} (2*m) dj (1:R)
  cases u;exact h1.trans (by
  have ik:(aO.sum fun i:Fin (2*m+2)=>(-1:R) ^ i.1)=0:=by
   clear h1;induction m with
   | zero=>simp[az]
   | succ k ih=>
    rw[show 2*(k+1)+2=(2*k+2)+1+1 from rfl,av,av];simp only[ap,as]
    rw[ih,zero_add,pow_succ (-1:R) (2*k+2)];ring
  calc
   (aO.sum fun i:Fin (2*m+2)=>((-1:R) ^ i.1*(1:R)) • a2 dj (1:R))
     = (aO.sum fun i:Fin (2*m+2)=>(-1:R) ^ i.1) • a2 dj (1:R):=by
      simp only[mul_one];exact(bf ..).symm
   _ = 0:=by rw[ik,zero_smul])
 have jh:∀ {k} (c:Pt.{v}.obj k →₀ R),
   c=a2 dj (c dj):=fun c=>
  ai fun ⟨⟩=>(Finsupp.single_eq_same).symm
 have oS:∀m (c:Pt.{v}.obj (2*m+2) →₀ R),
   dK R Pt.{v} (2*m+1) c=a2 dj (c dj):=by
  intro m c;have h1:=dJ R Pt.{v} (2*m+1) dj (c dj)
  refine(congrArg (dK R Pt.{v} (2*m+1)) (jh c)).trans (h1.trans ?_)
  have ik:(aO.sum fun i:Fin (2*m+3)=>(-1:R) ^ i.1)=1:=by
   clear h1 c;induction m with
   | zero=>simp[aA]
   | succ k ih=>
    rw[show 2*(k+1)+3=(2*k+3)+1+1 from rfl,av,av];simp only[ap,as]
    rw[ih,pow_succ (-1:R) (2*k+3)];ring
  calc
   (aO.sum fun i:Fin (2*m+3)=>((-1:R) ^ i.1*c dj) • a2 dj (1:R))
     = ((aO.sum fun i:Fin (2*m+3)=>(-1:R) ^ i.1)*c dj) • a2 dj (1:R):=by
      rw[aV,bf]
   _ = a2 dj (c dj):=by rw[ik,one_mul,ae,smul_eq_mul,mul_one]
 refine⟨⟨?_⟩,fun n=> ?_⟩
 ·let toR:H R Pt.{v} 0 →ₗ[R] R:=
   Submodule.liftQ ((ch R Pt.{v}).bD 0)
    {toFun:=fun z=>(Finsupp.lapply (α:=Pt.{v}.obj 0) (M:=R) (R:=R) dj) z.1
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl}
    (by
     rintro⟨z,_⟩ ⟨w,hw⟩
     have qK:dK R Pt.{v} 0 w=0:=by rw[qJ 0];rfl
     have ez:(z:Pt.{v}.obj 0 →₀ R)=0:=hw.symm.trans qK
     exact congrArg (fun f:Pt.{v}.obj 0 →₀ R=>f dj) ez)
  let rH:R →ₗ[R] H R Pt.{v} 0:=
   {toFun:=fun r=>(ch R Pt.{v}).mkH (a2 dj r) trivial
    map_add':=fun a b=>congrArg bA (bk (Finsupp.single_add dj a b))
    map_smul':=fun a b=>congrArg bA (bk (by
     change a2 dj (a*b)=a • a2 dj b
     rw[ae,smul_eq_mul]))}
  refine bM toR ⟨fun j4 j5 hc=> ?_,fun r=>⟨rH r,Finsupp.single_eq_same⟩⟩
  have oT:∀c:H R Pt.{v} 0,rH (toR c)=c:=fun c=>by
   rcases bz _ c with⟨⟨z1,_⟩,rfl⟩
   let z:Pt.{v}.obj 0 →₀ R:=z1;exact congrArg bA (bk (jh z).symm)
  rw[←oT j4,←oT j5,hc]
 ·refine dv fun a b=> ?_
  suffices h0:∀c:H R Pt.{v} (n+1),c=0 by rw[h0 a,h0 b]
  intro c
  rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
  refine((ch R Pt.{v}).mZ z hz).mpr ?_
  rcases Nat.even_or_odd n with⟨m,hm⟩|⟨m,rfl⟩
  ·rw[show m+m=2*m by omega] at hm;subst hm;let z0:Pt.{v}.obj (2*m+1) →₀ R:=z
   refine⟨a2 dj (z0 dj),?_⟩
   change dK R Pt.{v} (2*m+1) (a2 dj (z0 dj))=z0
   rw[oS m,show(a2 dj (z0 dj):Pt.{v}.obj _ →₀ R)
    dj=z0 dj from Finsupp.single_eq_same]
   exact(jh z0).symm
  ·let z0:Pt.{v}.obj (2*m+2) →₀ R:=z;have qb:dK R Pt.{v} (2*m+1) z0=0:=hz;rw[oS m] at qb
   have h0:z0 dj=0:=by
    have:=aj.mp qb dj;rwa[Finsupp.single_eq_same] at this
   have Cx:z0=0:=(jh z0).trans (by rw[h0];exact Finsupp.single_zero _)
   exact⟨0,by change dK R Pt.{v} (2*m+2) 0=z0;rw[map_zero,Cx]⟩
lemma fS (R:Type) [CR R] (K:SS0.{v}) (g7:K.obj 0) (s:∀n,K.obj n → K.obj (n+1))
  (lQ:∀n (x:K.obj n),K.fc 0 (s n x)=x)
  (oU:∀x:K.obj 0,K.fc 1 (s 0 x)=g7)
  (qL:∀n (j:Fin (n+2)) (x:K.obj (n+1)),K.fc j.succ (s (n+1) x)=s n (K.fc j x)) :
  eJ R K:=by
 let g:SSHom Pt.{v} K:=
  {app:=fun n _=>K.pt g7 n
   map_face:=fun i _=>(K.fT g7 i).symm
   map_degen:=fun j _=>(K.degen_pt g7 j).symm}
 have Cy:K.toPt.comp g=SSHom.id Pt.{v}:=rfl
 let S:∀n,(K.obj n →₀ R) →ₗ[R] (K.obj (n+1) →₀ R):=fun n=>a3 R R (s n);intro n
 have v2:(dP R K.toPt n).comp (dP R g n)=bL:=by
  rw[←e5,Cy,iz]
 have ei:Surjective (dP R K.toPt n):=fun y=>⟨dP R g n y,LinearMap.congr_fun v2 y⟩;refine⟨?_,ei⟩
 rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro c hc
 revert hc;rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
 intro uh
 cases n with
 | zero=>
  have v3:(z.sum fun _ r=>r)=0:=by
   rcases ((ch R Pt.{v}).mZ ((ea R K.toPt).f 0 z) trivial).mp uh with
    ⟨w,hw⟩
   have sD:dK R Pt.{v} 0 w=0:=by
    refine a6 w (by rw[map_zero])
     (fun a b ha hb=>by rw[map_add,ha,hb,add_zero])
     fun u r=>by
      cases u
      refine(dJ R Pt.{v} 0 dj r).trans ?_
      rw[az];simp[ae];exact add_neg_cancel (a2 dj r)
   have yC:a3 R R (K.toPt.app 0) z=0:=hw.symm.trans sD
   have kK:∀c:K.obj 0 →₀ R,
     (a3 R R (K.toPt.app 0) c) dj=c.sum fun _ r=>r:=fun c=>by
    refine a6 c (by rw[map_zero,Finsupp.sum_zero_index];rfl)
     (fun a b ha hb=>by
      have yD:(a3 R R (K.toPt.app 0) (a+b)) dj =(a3 R R (K.toPt.app 0) a) dj +
        (a3 R R (K.toPt.app 0) b) dj:=by rw[map_add];rfl
      rw[yD,ha,hb,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)])
     fun x r=>by
      rw[Finsupp.sum_single_index rfl]
      exact(congrArg (fun f:Pt.{v}.obj 0 →₀ R=>f dj)
       (a8 : a3 R R (K.toPt.app 0) (a2 x r) =a2 dj r)).trans Finsupp.single_eq_same
   rw[←kK z,yC];rfl
  refine((ch R K).mZ z hz).mpr ⟨S 0 z,?_⟩
  let z0:K.obj 0 →₀ R:=z;change dK R K 0 (S 0 z0)=z0
  have oV:dK R K 0 (S 0 z0)=z0-a2 g7 (z0.sum fun _ r=>r):=by
   refine a6 z0 (by rw[map_zero,map_zero,Finsupp.sum_zero_index,Finsupp.single_zero,sub_self]) (fun
     a b ha hb=>by
    rw[map_add,map_add,ha,hb,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),
     Finsupp.single_add];abel) fun x r=> ?_
   have Cz:S 0 (a2 x r)=a2 (s 0 x) r:=by
    simp[S]
   rw[Cz,dJ,az,lQ,oU,Finsupp.sum_single_index rfl]
   simp only[aq,ar,pow_zero,pow_one,one_mul,neg_one_mul,ae,smul_eq_mul,mul_one,Finsupp.single_neg]
   exact(sub_eq_add_neg (a2 x r) (a2 g7 r)).symm
  have uY:(z0.sum fun _ r=>r)=0:=v3;rw[oV,uY,Finsupp.single_zero,sub_zero]
 | succ k=>
  refine((ch R K).mZ z hz).mpr ⟨S (k+1) z,?_⟩
  let z0:K.obj (k+1) →₀ R:=z;change dK R K (k+1) (S (k+1) z0)=z0
  have oV:∀c':K.obj (k+1) →₀ R,
    dK R K (k+1) (S (k+1) c')+S k (dK R K k c')=c':=by
   intro c';refine a6 c' (by simp only[map_zero,add_zero])
    (fun a b ha hb=>by
     rw[map_add,map_add,map_add,map_add]
     calc _=(dK R K (k+1) (S (k+1) a)+S k (dK R K k a)) +
       (dK R K (k+1) (S (k+1) b)+S k (dK R K k b)):=by abel
      _=a+b:=by rw[ha,hb]) fun x r=> ?_
   have yE:S (k+1) (a2 x r)=a2 (s (k+1) x) r:=a8;rw[yE];rw[dJ,au,lQ,dJ,map_sum]
   have CA:∀y (t:R),S k (a2 y t)=a2 (s k y) t:=fun _ _=>a8
   simp only[aq,pow_zero,one_mul,ao,qL,ae,smul_eq_mul,mul_one,CA]
   have qN:(aO.sum fun j:Fin (k+2)=>a2 (s k (K.fc j x)) ((-1:R) ^ (j.1+1)*r)) +
     (aO.sum fun j:Fin (k+2)=>
      a2 (s k (K.fc j x)) ((-1:R) ^ j.1*r))=0:=by
    rw[←aW]
    refine aT fun j _=> ?_
    rw[←Finsupp.single_add,pow_succ]
    have:(-1:R) ^ j.1 * -1*r+(-1:R) ^ j.1*r=0:=by ring
    rw[this,Finsupp.single_zero]
   rw[add_assoc,qN,add_zero]
  have h1:=oV z0;have qb:dK R K k z0=0:=hz;rw[qb,map_zero,add_zero] at h1;exact h1
lemma kB (R:Type) [CR R] (q:ℕ):eJ R (dQ.{v} q):=by
 let g7:(dQ.{v} q).obj 0:=⟨⟨fun _=>0,monotone_const⟩⟩
 let s:∀n,(dQ.{v} q).obj n → (dQ.{v} q).obj (n+1):=fun n x=>
  ⟨⟨aG 0 x.down.1,fun a b fi=>by
   revert fi
   refine aF ?_ (fun a'=>aF ?_ (fun b'=> ?_) b) a
   ·intro _;exact Nat.zero_le _
   ·intro fi;exact absurd fi (not_le_of_gt (Fin.succ_pos a'))
   ·intro fi;exact x.down.2 (Fin.succ_le_succ_iff.mp fi)⟩⟩
 refine fS R (dQ.{v} q) g7 s (fun _ _=>rfl) (fun _=> ?_)
  (fun _ j x=> ?_)
 ·exact congrArg dl (bk (funext fun t=>by
   have:t=0:=Fin.eq_zero t;subst this;rfl))
 ·refine congrArg dl (bk (funext fun t=> ?_))
  refine aF rfl (fun t'=> ?_) t;simp[s,dQ,SS0.ofContra,Fin.succ_succAbove_succ]
def IsHorn (K:SS0.{v}) {n:ℕ} (k:Fin (n+2)) (u:{i:Fin (n+2) // i ≠ k} → K.obj n):Prop:=
 match n,k,u with
 | 0,_,_=>True
 | m+1,k',u'=>
  ∀ (a b:Fin (m+3)) (ha:a ≠ k') (hb:b ≠ k') (fi:a < b),
   K.fc ⟨a.1,by have:=b.2;have:a.1 < b.1:=fi;omega⟩ (u' ⟨b,hb⟩) =
    K.fc ⟨b.1-1,by have:=b.2;omega⟩ (u' ⟨a,ha⟩)
def fM {E B:SS0.{v}} (q:SSHom E B):Prop:=∀ (n:ℕ) (k:Fin (n+2)) (u:{i:Fin (n+2) // i ≠ k} → E.obj n)
  (b:B.obj (n+1)),
  E.IsHorn k u →
  (∀ (i:Fin (n+2)) (hi:i ≠ k),q.app n (u ⟨i,hi⟩)=B.fc i b) →
  ∃e:E.obj (n+1),(∀ (i:Fin (n+2)) (hi:i ≠ k),E.fc i e=u ⟨i,hi⟩) ∧ q.app (n+1) e=b
def IsKan (K:SS0.{v}):Prop:=fM K.toPt
lemma IsKan.fill {K:SS0.{v}} (hK:IsKan K) {n:ℕ} (k:Fin (n+2))
  (u:{i:Fin (n+2) // i ≠ k} → K.obj n) (hu:K.IsHorn k u) :
  ∃x:K.obj (n+1),∀ (i:Fin (n+2)) (hi:i ≠ k),K.fc i x=u ⟨i,hi⟩:=by
 obtain⟨x,hx,_⟩:=hK n k u dj hu (fun _ _=>rfl);exact⟨x,hx⟩
def sr {E B A:SS0.{v}} (q:SSHom E B) (f:SSHom A B):SS0.{v} where
 obj n:={p:A.obj n × E.obj n // q.app n p.2=f.app n p.1}
 fc i p:=⟨(A.fc i p.1.1,E.fc i p.1.2),by
  rw[q.map_face,f.map_face,p.2]⟩
 dg j p:=⟨(A.dg j p.1.1,E.dg j p.1.2),by
  rw[q.map_degen,f.map_degen,p.2]⟩
 fF i j eL p:=bk (dq (A.fF i j eL _) (E.fF i j eL _))
 face_degen_lt i j eL p:=bk (dq (A.face_degen_lt i j eL _) (E.face_degen_lt i j eL _))
 face_degen_eq i p:=bk (dq (A.face_degen_eq i _) (E.face_degen_eq i _))
 face_degen_succ i p:=bk (dq (A.face_degen_succ i _) (E.face_degen_succ i _))
 face_degen_gt i j eL p:=bk (dq (A.face_degen_gt i j eL _) (E.face_degen_gt i j eL _))
 dD i j eL p:=bk (dq (A.dD i j eL _) (E.dD i j eL _))
def lu {E B A:SS0.{v}} (q:SSHom E B) (f:SSHom A B):SSHom (sr q f) A where
 app _ p:=p.1.1
 map_face _ _:=rfl
 map_degen _ _:=rfl
lemma i8 {E B A:SS0.{v}} {q:SSHom E B} (hq:fM q) (f:SSHom A B) :fM (lu q f):=by
 intro n k u a hu B9
 have CB:E.IsHorn k (fun i=>(u i).1.2):=by
  cases n with
  | zero=>trivial
  | succ m=>
   intro r s hr hs jY;exact congrArg (fun p=>p.1.2) (hu r s hr hs jY)
 obtain⟨e,he,sU⟩:=hq n k (fun i=>(u i).1.2) (f.app (n+1) a) CB
  (fun i hi=>by rw[(u ⟨i,hi⟩).2,←f.map_face,←B9 i hi];rfl)
 refine⟨⟨(a,e),sU⟩,fun i hi=>bk (dq (B9 i hi).symm (he i hi)),rfl⟩
def fj {E B:SS0.{v}} (q:SSHom E B) (eD:B.obj 0):SubSS E where
 mem n:={e|q.app n e=B.pt eD n}
 face_mem {n} i {e} he:=by
  show q.app n (E.fc i e)=B.pt eD n;rw[q.map_face,he,B.fT]
 degen_mem {n} j {e} he:=by
  show q.app (n+1) (E.dg j e)=B.pt eD (n+1);rw[q.map_degen,he,B.degen_pt]
private lemma dI {R:Type} [CR R] {α β:Type*} (f:α → β) (x:α) (r:R) :
  a3 R R f (a2 x r)=a2 (f x) r:=
 a8
noncomputable def nR (R:Type) [CR R] {K L:SS0.{v}} (g:∀n,K.obj n → L.obj n)
  (hg:∀ {n:ℕ} (i:Fin (n+2)) (x:K.obj (n+1)),
   g n (K.fc i x)=L.fc i (g (n+1) x)) :
  Ch.Hom (ch R K) (ch R L) where
 f n:=a3 R R (g n)
 comm n c:=by
  change a3 R R (g n) (dK R K n c) =dK R L n (a3 R R (g (n+1)) c);refine a6 c (by simp)
   (fun a b ha hb=>by rw[map_add,map_add,map_add,map_add,ha,hb]) fun x r=> ?_
  have oQ:∀ {k} (fn:K.obj k → L.obj k) (y:K.obj k) (s:R),
    a3 R R fn (a2 y s)=a2 (fn y) s:=
   fun _ _ _=>a8
  rw[oQ,dJ,dJ,map_sum]
  refine aS rfl fun i _=> ?_
  rw[map_smul,oQ,hg]
lemma f8 (R:Type) [CR R] {K:SS0.{v}} (S:SubSS K) (hE:∀ (n:ℕ),Fin (n+1) → K.obj n → K.obj (n+1))
  (sV:∀ {n:ℕ} (j:Fin (n+1)) {x:K.obj n},x ∈ S.mem n → hE n j x=K.dg j x)
  (nn:∀ {n:ℕ} (x:K.obj n),K.fc 0 (hE n 0 x)=x)
  (mV:∀ {n:ℕ} (j:Fin n) (x:K.obj n),
   K.fc j.succ.castSucc (hE n j.succ x)=K.fc j.succ.castSucc (hE n j.castSucc x))
  (mU:∀ {n:ℕ} (i:Fin (n+3)) (j:Fin (n+2)) (eL:i.1 < j.1) (x:K.obj (n+1)),
   K.fc i (hE (n+1) j x) =
    hE n ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x))
  (mW:∀ {n:ℕ} (i:Fin (n+3)) (j:Fin (n+2)) (eL:j.1+1 < i.1)
   (x:K.obj (n+1)),
   K.fc i (hE (n+1) j x) =
    hE n ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x))
  (gd:∀ {n:ℕ} (x:K.obj n),
   K.fc (an (n+1)) (hE n (an n) x) ∈ S.mem n) :
  ∀n,Bijective (dP R S.incl n):=by
 let g0:∀n,K.obj n → K.obj n:=fun n x=>K.fc (an (n+1)) (hE n (an n) x)
 have kL:∀ {n:ℕ} (i:Fin (n+2)) (x:K.obj (n+1)),
   K.fc i (g0 (n+1) x)=g0 n (K.fc i x):=by
  intro n i x;dsimp only[g0];have sW:=K.fF i (an (n+1)) (Fin.le_last i)
   (hE (n+1) (an (n+1)) x)
  change K.fc i (K.fc (an (n+1)).succ _)=_;rw[sW]
  by_cases en:i.1 < n+1
  ·rw[mU i.castSucc (an (n+1)) (by simpa using en) x]
   exact congrArg (K.fc (an (n+1))) (by
    have e:(⟨n+1-1,by omega⟩:Fin (n+1))=an n:=
     al (by change n+1-1=n;omega)
    exact congrFun (congrArg (hE n) e) (K.fc i x))
  ·have sN:i=an (n+1):=al (by have:=i.2;change i.1=n+1;omega);subst sN;let j:Fin (n+1):=an n
   have og:j.succ=an (n+1):=al (by simp[j]);have ha:=mV j x;rw[og] at ha;rw[ha]
   have sX:=K.fF (an (n+1)) (an (n+1)) le_rfl
    (hE (n+1) j.castSucc x)
   rw[←sX,show(an (n+1)).succ=an (n+2) from rfl]
   rw[mW (an (n+2)) j.castSucc (by change n+1 < n+2;omega) x]
   exact congrArg (K.fc (an (n+1))) (congrArg (hE n (an n))
    (congrArg (fun t=>K.fc t x) (al (by change n+2-1=n+1;omega))))
 let mX:∀n,K.obj n → (S.toSS K).obj n:=fun n x=>⟨g0 n x,gd x⟩
 have qO:∀ {n:ℕ} (i:Fin (n+2)) (x:K.obj (n+1)),
   mX n (K.fc i x)=(S.toSS K).fc i (mX (n+1) x):=
  fun i x=>bk (kL i x).symm
 let rCh:Ch.Hom (ch R K) (ch R (S.toSS K)):=nR R mX qO
 have qP:∀n (y:(S.toSS K).obj n),mX n y.1=y:=fun n y=>
  bk (by
   change K.fc (an (n+1)) (hE n (an n) y.1)=y.1
   rw[sV (an n) y.2,show an (n+1)=(an n).succ from al rfl,K.face_degen_succ])
 have sY:rCh.comp (ea R S.incl)=Ch.Hom.id (ch R (S.toSS K)):=by
  have hf:(rCh.comp (ea R S.incl)).f=(Ch.Hom.id (ch R (S.toSS K))).f:=by
   funext k;apply Finsupp.lhom_ext';intro y;apply LinearMap.ext_ring
   have h1:(ea R S.incl).f k (a2 y 1)=a2 y.1 1:=a8;have h2:rCh.f k (a2 y.1 1)=a2 (mX k y.1) 1:=a8
   change rCh.f k ((ea R S.incl).f k (a2 y 1))=a2 y 1;rw[h1,h2,qP k y]
  cases h1:rCh.comp (ea R S.incl);cases h2:Ch.Hom.id (ch R (S.toSS K))
  simp only[h1,h2] at hf;subst hf;rfl
 intro n
 have rJ:(rCh.hM n).comp (dP R S.incl n)=bL:=by
  rw[dP,←Ch.Hom.hZ,sY,Ch.Hom.hO]
 have sZ:(dP R S.incl n).comp (rCh.hM n)=bL:=by
  rw[dP,←Ch.Hom.hZ,←Ch.Hom.hO (ch R K) n];symm
  exact hQ R (Ch.Hom.id (ch R K)) ((ea R S.incl).comp rCh)
   (fun _ x=>x) g0 (fun _ _ _=>rfl)
   (fun k x r=>by
    change(ea R S.incl).f k (rCh.f k (a2 x r))=a2 (g0 k x) r
    have h1:rCh.f k (a2 x r)=a2 (mX k x) r:=a8
    have h2:(ea R S.incl).f k (a2 (mX k x) r)=a2 (g0 k x) r:=a8
    rw[h1,h2])
   hE nn (fun _=>rfl) mU mV mW n
 exact⟨fun a b h=>by
   have e1:=LinearMap.congr_fun rJ a;have e2:=LinearMap.congr_fun rJ b;simp only[bE,bH] at e1 e2
   rw[←e1,←e2,h],
  fun b=>⟨rCh.hM n b,LinearMap.congr_fun sZ b⟩⟩
private lemma gp (K:SS0.{v}) (r:ℕ) (j:Fin (r+2)) (x:K.obj (r+1))
  (gW:Fin (r+1) → K.obj r → K.obj (r+1))
  (oW:∀y,K.fc 0 (gW 0 y)=y)
  (kM:∀ (a:Fin r) (y:K.obj r),
   K.fc a.succ.castSucc (gW a.succ y)=K.fc a.succ.castSucc (gW a.castSucc y))
  (qQ:∀ (a:Fin (r+2)) (b:Fin (r+1)),a.1 < b.1 → ∀ (c:Fin (r+2)),(sE:c.1 ≤ b.1) → (jX:a.1 < c.1) →
    K.fc ⟨a.1,by have:=c.2;omega⟩ (gW b (K.fc c x)) =
     K.fc ⟨c.1-1,by have:=c.2;omega⟩ (gW b (K.fc a x)))
  (mY:∀ (a:Fin (r+2)) (c:Fin (r+3)) (b:Fin (r+1)),(fi:a.1 < b.1) → (mP:b.1+1 < c.1) →
    K.fc ⟨a.1,by have:=c.2;omega⟩
     (gW b (K.fc ⟨c.1-1,by have:=c.2;omega⟩ x)) =
    K.fc ⟨c.1-1,by have:=c.2;omega⟩
     (gW ⟨b.1-1,by have:=b.2;omega⟩ (K.fc a x)))
  (qR:∀ (a c:Fin (r+3)) (b:Fin (r+1)),(nZ:b.1+1 < a.1) → (jX:a.1 < c.1) →
    K.fc ⟨a.1,by have:=c.2;omega⟩
     (gW b (K.fc ⟨c.1-1,by have:=c.2;omega⟩ x)) =
    K.fc ⟨c.1-1,by have:=c.2;omega⟩
     (gW b (K.fc ⟨a.1-1,by have:=a.2;omega⟩ x)))
  (w:K.obj (r+2))
  (hw:j.1=0 ∨ (∀ (i:Fin (r+3)),((eL:i.1 < j.1-1) → K.fc i w =
    gW ⟨j.1-2,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x)) ∧
   ((eL:j.1 < i.1) → K.fc i w =
    gW ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x)) ∧
   (j.1=1 → i.1=0 → K.fc i w=x) ∧
   ((Ba:2 ≤ j.1) → (kk:i.1=j.1-1) →
    K.fc ⟨j.1-1,by have:=j.2;omega⟩ (K.fc i w) =
     K.fc ⟨j.1-1,by have:=j.2;omega⟩
      (gW ⟨j.1-2,by have:=j.2;omega⟩
       (K.fc ⟨j.1-1,by have:=j.2;omega⟩ x))))) :
  K.IsHorn j.succ (fun i:{i:Fin (r+3) // i ≠ j.succ}=>
   if _:i.1.1 < j.1 then
    gW ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1.1,by have:=j.2;omega⟩ x)
   else if _:i.1.1=j.1 then
    if j.1=0 then x else K.fc j.castSucc w
   else
    gW ⟨j.1,by have:=i.1.2;have:i.1.1 ≠ j.1+1:=fun e=>i.2 (al e);omega⟩
     (K.fc ⟨i.1.1-1,by have:=i.1.2;omega⟩ x)):=by
 intro a b ha hb fi;have en:a.1 < b.1:=fi;have hna:a.1 ≠ j.1+1:=fun e=>ha (al e)
 have hnb:b.1 ≠ j.1+1:=fun e=>hb (al e);have:=a.2;have:=b.2;have:=j.2
 by_cases n0:a.1 < j.1
 ·simp only[dif_pos n0]
  by_cases n1:b.1 < j.1
  ·simp only[dif_pos n1];exact qQ ⟨a.1,by omega⟩ ⟨j.1-1,by omega⟩ (by change a.1 < j.1-1;omega)
    ⟨b.1,by omega⟩ (by change b.1 ≤ j.1-1;omega) (show a.1 < b.1 from en)
  ·simp only[dif_neg n1]
   by_cases lG:b.1=j.1
   ·have v4:j.1 ≠ 0:=by omega
    simp only[dif_pos lG,if_neg v4]
    rcases hw with rD|ln
    ·omega
    ·rw[K.face_face_lt (aM.mpr (show a.1 < j.1 from n0)) w]
     by_cases yF:a.1 < j.1-1
     ·rw[(ln a).1 yF];have rK:=kM ⟨j.1-2,by omega⟩ (K.fc ⟨a.1,by omega⟩ x)
      have iR:(⟨j.1-2,by omega⟩:Fin r).succ=⟨j.1-1,by omega⟩:=
       al (by change j.1-2+1=j.1-1;omega)
      have jx:(⟨j.1-2,by omega⟩:Fin r).succ.castSucc=⟨j.1-1,by omega⟩:=
       al (by change j.1-2+1=j.1-1;omega)
      rw[jx,iR] at rK;refine rK.symm.trans ?_;congr 1;exact al (by change j.1-1=b.1-1;omega)
     ·have sB:a.1=j.1-1:=by omega
      by_cases yG:j.1=1
      ·rw[(ln a).2.2.1 yG (by omega)]
       have t0:(⟨b.1-1,by have:=b.2;omega⟩:Fin (r+2))=0:=
        al (by change b.1-1=0;omega)
       have v5:(⟨j.1-1,by have:=j.2;omega⟩:Fin (r+1))=0:=
        al (by change j.1-1=0;omega)
       rw[t0,v5,oW];congr 1;exact al (by change j.1-1=a.1;omega)
      ·refine((ln a).2.2.2 (by omega) sB).trans ?_
       have rK:=kM ⟨j.1-2,by omega⟩ (K.fc ⟨j.1-1,by omega⟩ x)
       have iR:(⟨j.1-2,by omega⟩:Fin r).succ=⟨j.1-1,by omega⟩:=
        al (by change j.1-2+1=j.1-1;omega)
       have jx:(⟨j.1-2,by omega⟩:Fin r).succ.castSucc=⟨j.1-1,by omega⟩:=
        al (by change j.1-2+1=j.1-1;omega)
       rw[jx,iR] at rK;refine rK.symm.trans ?_
       have e1:(⟨j.1-1,by have:=j.2;omega⟩:Fin (r+2)) =
        ⟨b.1-1,by have:=b.2;omega⟩:=al (by change j.1-1=b.1-1;omega)
       have e2:(⟨b.1-1,by have:=b.2;omega⟩:Fin (r+2)) =
        ⟨a.1,by have:=j.2;omega⟩:=al (by change b.1-1=a.1;omega)
       rw[e1];exact congrArg (fun t=>K.fc _ (gW _ (K.fc t x))) e2
   ·simp only[dif_neg lG];exact mY ⟨a.1,by omega⟩ b ⟨j.1,by omega⟩ n0 (by dsimp only;omega)
 ·simp only[dif_neg n0]
  by_cases rF:a.1=j.1
  ·have n1:¬(b.1 < j.1):=by omega
   have lG:b.1 ≠ j.1:=by omega
   simp only[dif_pos rF,dif_neg n1,dif_neg lG]
   by_cases rD:j.1=0
   ·simp only[if_pos rD]
    have t0:(⟨a.1,by have:a.1 < b.1:=en;have:=b.2;omega⟩:Fin (r+2))=0:=
     al (by change a.1=0;omega)
    have v5:(⟨j.1,by have:=j.2;omega⟩:Fin (r+1))=0:=
     al (by change j.1=0;omega)
    rw[t0,v5,oW]
   ·simp only[if_neg rD]
    rcases hw with h0|ln
    ·omega
    ·have rK:=kM ⟨j.1-1,by omega⟩ (K.fc ⟨b.1-1,by omega⟩ x)
     have iR:(⟨j.1-1,by omega⟩:Fin r).succ=⟨j.1,by omega⟩:=
      al (by change j.1-1+1=j.1;omega)
     have jx:(⟨j.1-1,by omega⟩:Fin r).succ.castSucc=⟨a.1,by omega⟩:=
      al (by change j.1-1+1=a.1;omega)
     have np:=(ln b).2.1 (by omega);rw[jx,iR] at rK
     refine rK.trans ((congrArg (K.fc _) np.symm).trans ?_)
     have v6:j.castSucc < b:=aM.mpr (by change j.1 < b.1;omega)
     exact(congrArg (fun t=>K.fc t (K.fc b w)) (al rF)).trans (K.face_face_lt v6 w)
  ·have n1:¬(b.1 < j.1):=by omega
   have lG:b.1 ≠ j.1:=by omega
   simp only[dif_neg rF,dif_neg n1,dif_neg lG];exact qR a b ⟨j.1,by omega⟩ (by dsimp only;omega) en
lemma i9 (R:Type) [CR R] (m:ℕ) {E:SS0.{v}} (q:SSHom E (dQ.{v} m)) (hq:fM q)
  (hF:eJ R ((fj q ⟨⟨fun _=>0,monotone_const⟩⟩).toSS E)) :
  eJ R E:=by
 let g7:(dQ.{v} m).obj 0:=⟨⟨fun _=>0,monotone_const⟩⟩
 have t1:∀n,(dQ.{v} m).pt g7 n=⟨⟨fun _=>0,monotone_const⟩⟩:=fun n=>by
  induction n with
  | zero=>rfl
  | succ k ih=>change(dQ.{v} m).dg 0 _=_;rw[ih];rfl
 let hB:∀ {n:ℕ},Fin (n+1) → (dQ.{v} m).obj n → (dQ.{v} m).obj (n+1):=
  fun {n} j b=>⟨⟨fun t=>if h:t.1 ≤ j.1 then 0 else b.down.1 ⟨t.1-1,by have:=t.2;omega⟩,
   fun s t qz=>by
    have:s.1 ≤ t.1:=qz
    by_cases h1:s.1 ≤ j.1 <;> by_cases h2:t.1 ≤ j.1 <;>
     simp only[dif_pos,dif_neg,h1,h2,not_false_eq_true]
    ·exact le_rfl
    ·exact aN _
    ·omega
    ·exact b.down.2 (aL.mpr (by dsimp only;omega))⟩⟩
 have v7:∀ {n:ℕ} (b:(dQ.{v} m).obj n),(dQ.{v} m).fc 0 (hB 0 b)=b:=
  fun {n} b=>congrArg dl (bk (funext fun t=>by
   have hs:((0:Fin (n+2)).succAbove t).1=t.1+1:=rfl
   have hn:¬(((0:Fin (n+2)).succAbove t).1 ≤ 0):=by omega
   change(if h:((0:Fin (n+2)).succAbove t).1 ≤ 0 then 0 else
    b.down.1 ⟨((0:Fin (n+2)).succAbove t).1-1,_⟩)=b.down.1 t
   rw[dif_neg hn];rfl))
 have qS:∀ {n:ℕ} (b:(dQ.{v} m).obj n),
   (dQ.{v} m).fc (an (n+1)) (hB (an n) b)=(dQ.{v} m).pt g7 n:=
  fun {n} b=>by
   rw[t1 n];refine congrArg dl (bk (funext fun t=> ?_))
   have hs:((an (n+1)).succAbove t).1 ≤ n:=by
    rw[val_sAbove,as,if_pos t.2];exact Nat.le_of_lt_succ t.2
   change(if h:((an (n+1)).succAbove t).1 ≤ n then 0 else _)=0
   rw[dif_pos hs]
 have t2:∀ {n:ℕ} (j:Fin n) (b:(dQ.{v} m).obj n),
   (dQ.{v} m).fc j.succ.castSucc (hB j.succ b) =
    (dQ.{v} m).fc j.succ.castSucc (hB j.castSucc b):=
  fun j b=>congrArg dl (bk (funext fun t=>by
   have hs:=val_sAbove j.succ.castSucc t;simp only[ap,ao] at hs
   change(if h:(j.succ.castSucc.succAbove t).1 ≤ j.1+1 then 0 else _) =
    (if h:(j.succ.castSucc.succAbove t).1 ≤ j.1 then 0 else _)
   by_cases ht:t.1 < j.1+1
   ·have h1:(j.succ.castSucc.succAbove t).1 ≤ j.1+1:=by rw[if_pos ht] at hs;omega
    have h2:(j.succ.castSucc.succAbove t).1 ≤ j.1:=by rw[if_pos ht] at hs;omega
    rw[dif_pos h1,dif_pos h2]
   ·have h1:¬((j.succ.castSucc.succAbove t).1 ≤ j.1+1):=by rw[if_neg ht] at hs;omega
    have h2:¬((j.succ.castSucc.succAbove t).1 ≤ j.1):=by rw[if_neg ht] at hs;omega
    rw[dif_neg h1,dif_neg h2]))
 have v8:∀ {r:ℕ} (i:Fin (r+3)) (j:Fin (r+2)) (eL:i.1 < j.1)
   (b:(dQ.{v} m).obj (r+1)),
   (dQ.{v} m).fc i (hB j b) =
    hB ⟨j.1-1,by have:=j.2;omega⟩
     ((dQ.{v} m).fc ⟨i.1,by have:=j.2;omega⟩ b):=
  fun {r} i j eL b=>congrArg dl (bk (funext fun t=>by
   have hs:=val_sAbove i t
   change(if h:(i.succAbove t).1 ≤ j.1 then 0 else b.down.1 ⟨(i.succAbove t).1-1,_⟩) =
    (if h:t.1 ≤ j.1-1 then 0 else
     b.down.1 ((⟨i.1,_⟩:Fin (r+2)).succAbove ⟨t.1-1,_⟩))
   by_cases ht:t.1 ≤ j.1-1
   ·have h1:(i.succAbove t).1 ≤ j.1:=by have:=eL;split_ifs at hs <;> omega
    rw[dif_pos h1,dif_pos ht]
   ·have h1:¬((i.succAbove t).1 ≤ j.1):=by have:=eL;split_ifs at hs <;> omega
    rw[dif_neg h1,dif_neg ht];apply congrArg b.down.1;apply al
    have hv:=val_sAbove (⟨i.1,by have:=j.2;omega⟩:Fin (r+2)) ⟨t.1-1,by have:=t.2;omega⟩
    change(i.succAbove t).1-1=_;rw[hv];dsimp only at hv ⊢;split_ifs at hs hv ⊢ <;> omega))
 have rL:∀ {r:ℕ} (i:Fin (r+3)) (j:Fin (r+2)) (eL:j.1+1 < i.1)
   (b:(dQ.{v} m).obj (r+1)),
   (dQ.{v} m).fc i (hB j b) =
    hB ⟨j.1,by have:=i.2;omega⟩
     ((dQ.{v} m).fc ⟨i.1-1,by have:=i.2;omega⟩ b):=
  fun {r} i j eL b=>congrArg dl (bk (funext fun t=>by
   have hs:=val_sAbove i t
   change(if h:(i.succAbove t).1 ≤ j.1 then 0 else b.down.1 ⟨(i.succAbove t).1-1,_⟩) =
    (if h:t.1 ≤ j.1 then 0 else
     b.down.1 ((⟨i.1-1,_⟩:Fin (r+2)).succAbove ⟨t.1-1,_⟩))
   by_cases ht:t.1 ≤ j.1
   ·have h1:(i.succAbove t).1 ≤ j.1:=by have:=eL;split_ifs at hs <;> omega
    rw[dif_pos h1,dif_pos ht]
   ·have h1:¬((i.succAbove t).1 ≤ j.1):=by have:=eL;split_ifs at hs <;> omega
    rw[dif_neg h1,dif_neg ht];apply congrArg b.down.1;apply al
    have hv:=val_sAbove (⟨i.1-1,by have:=i.2;omega⟩:Fin (r+2)) ⟨t.1-1,by have:=t.2;omega⟩
    change(i.succAbove t).1-1=_;rw[hv];dsimp only at hv ⊢;split_ifs at hs hv ⊢ <;> omega))
 have oX:∀ {n:ℕ} (j:Fin (n+1)),
   hB j ((dQ.{v} m).pt g7 n)=(dQ.{v} m).pt g7 (n+1):=
  fun {n} j=>by
   rw[t1 n,t1 (n+1)]
   exact congrArg dl (bk (funext fun t=>by
    change(if h:t.1 ≤ j.1 then 0 else 0)=0;split_ifs <;> rfl))
 let F:=fj q g7
 let Pkg (r:ℕ) (hp:Fin (r+1) → E.obj r → E.obj (r+1)):={h:Fin (r+2) → E.obj (r+1) → E.obj (r+2) //
   (∀j e,q.app (r+2) (h j e)=hB j (q.app (r+1) e)) ∧
   (∀j e,e ∈ F.mem (r+1) → h j e=E.dg j e) ∧
   (∀e,E.fc 0 (h 0 e)=e) ∧
   (∀ (j:Fin (r+1)) e,E.fc j.succ.castSucc (h j.succ e)=E.fc j.succ.castSucc (h j.castSucc e)) ∧
   (∀ (i:Fin (r+3)) (j:Fin (r+2)),(eL:i.1 < j.1) → ∀e:E.obj (r+1),E.fc i (h j e) =
     hp ⟨j.1-1,by have:=j.2;omega⟩ (E.fc ⟨i.1,by have:=j.2;omega⟩ e)) ∧
   (∀ (i:Fin (r+3)) (j:Fin (r+2)),(eL:j.1+1 < i.1) → ∀e:E.obj (r+1),E.fc i (h j e) =
     hp ⟨j.1,by have:=i.2;omega⟩ (E.fc ⟨i.1-1,by have:=i.2;omega⟩ e))}
 have step0:∃h:Fin 1 → E.obj 0 → E.obj 1,(∀j e,q.app 1 (h j e)=hB j (q.app 0 e)) ∧
   (∀j e,e ∈ F.mem 0 → h j e=E.dg j e) ∧
   (∀e,E.fc 0 (h 0 e)=e):=by
  classical
  have iO:∀e:E.obj 0,∃w:E.obj 1,
    q.app 1 w=hB 0 (q.app 0 e) ∧ (e ∈ F.mem 0 → w=E.dg 0 e) ∧ E.fc 0 w=e:=by
   intro e
   by_cases he:e ∈ F.mem 0
   ·refine⟨E.dg 0 e,?_,fun _=>rfl,E.face_degen_eq 0 e⟩;have sU:q.app 0 e=(dQ.{v} m).pt g7 0:=he
    rw[q.map_degen,sU,oX,(dQ.{v} m).degen_pt]
   ·obtain⟨w,hw,lP⟩:=hq 0 1 (fun _=>e) (hB 0 (q.app 0 e)) trivial
     (fun i hi=>by
      have lo:i=0:=al (by have:=i.2;have:i.1 ≠ 1:=fun e=>hi (al e);change i.1=0;omega)
      subst lo;exact(v7 (q.app 0 e)).symm)
    exact⟨w,lP,fun h=>absurd h he,
     hw 0 (fun c=>absurd (congrArg Fin.val c) (by norm_num))⟩
  choose fn ib using iO
  exact⟨fun _ e=>fn e,
   fun j e=>by rw[Fin.eq_zero j];exact(ib e).1,
   fun j e he=>by rw[Fin.eq_zero j];exact(ib e).2.1 he,
   fun e=>(ib e).2.2⟩
 have stepSucc:∀ (r:ℕ) (hp:Fin (r+1) → E.obj r → E.obj (r+1)),
   (∀j e,q.app (r+1) (hp j e)=hB j (q.app r e)) →
   (∀j e,e ∈ F.mem r → hp j e=E.dg j e) →
   (∀e,E.fc 0 (hp 0 e)=e) →
   (∀ (j:Fin r) e,E.fc j.succ.castSucc (hp j.succ e)=E.fc j.succ.castSucc (hp j.castSucc e)) →
   (∀ (a:Fin (r+2)) (b:Fin (r+1)),a.1 < b.1 → ∀ (c:Fin (r+2)),(sE:c.1 ≤ b.1) → (jX:a.1 < c.1) →
     ∀e:E.obj (r+1),
      E.fc ⟨a.1,by have:=c.2;omega⟩ (hp b (E.fc c e)) =
       E.fc ⟨c.1-1,by have:=c.2;omega⟩ (hp b (E.fc a e))) →
   (∀ (a:Fin (r+2)) (c:Fin (r+3)) (b:Fin (r+1)),(fi:a.1 < b.1) → (mP:b.1+1 < c.1) → ∀e:E.obj (r+1),
     E.fc ⟨a.1,by have:=c.2;omega⟩
      (hp b (E.fc ⟨c.1-1,by have:=c.2;omega⟩ e)) =
     E.fc ⟨c.1-1,by have:=c.2;omega⟩
      (hp ⟨b.1-1,by have:=b.2;omega⟩ (E.fc a e))) →
   (∀ (a c:Fin (r+3)) (b:Fin (r+1)),(nZ:b.1+1 < a.1) → (jX:a.1 < c.1) → ∀e:E.obj (r+1),
     E.fc ⟨a.1,by have:=c.2;omega⟩
      (hp b (E.fc ⟨c.1-1,by have:=c.2;omega⟩ e)) =
     E.fc ⟨c.1-1,by have:=c.2;omega⟩
      (hp b (E.fc ⟨a.1-1,by have:=a.2;omega⟩ e))) →
   Pkg r hp:=by
  classical
  intro r hp yH kN ow md oY oZ p0
  have perE:∀ (e:E.obj (r+1)) (k:ℕ),k ≤ r+1 → ∃f:Fin (r+2) → E.obj (r+2),
     (∀j:Fin (r+2),j.1 ≤ k → q.app (r+2) (f j)=hB j (q.app (r+1) e) ∧
      (e ∈ F.mem (r+1) → f j=E.dg j e) ∧
      (j.1=0 → E.fc 0 (f j)=e) ∧
      (∀ (i:Fin (r+3)) (eL:i.1 < j.1),E.fc i (f j) =
        hp ⟨j.1-1,by have:=j.2;omega⟩ (E.fc ⟨i.1,by have:=j.2;omega⟩ e)) ∧
      (∀ (i:Fin (r+3)) (eL:j.1+1 < i.1),E.fc i (f j) =
        hp ⟨j.1,by have:=i.2;omega⟩ (E.fc ⟨i.1-1,by have:=i.2;omega⟩ e))) ∧
     (∀j:Fin (r+1),j.1+1 ≤ k →
      E.fc j.succ.castSucc (f j.succ)=E.fc j.succ.castSucc (f j.castSucc)):=by
   intro e k
   induction k with
   | zero=>
    intro _
    by_cases he:e ∈ F.mem (r+1)
    ·refine⟨fun j=>E.dg j e,fun j _=> ?_,fun _ h=>by omega⟩
     have sU:q.app (r+1) e=(dQ.{v} m).pt g7 (r+1):=he
     exact⟨by rw[q.map_degen,sU,oX,(dQ.{v} m).degen_pt],fun _=>rfl,
      fun h0=>by have:j=0:=al h0;subst this;exact E.face_degen_eq 0 e,
      fun _ hi=>by omega,
      fun i hi=>by rw[E.face_degen_of_gt i j hi e,kN _ _ (F.face_mem _ he)]⟩
    ·let j0:Fin (r+2):=0;have hu:=gp E r j0 e hp ow md
      (fun a b h1 c h2 h3=>oY a b h1 c h2 h3 e)
      (fun a c b h1 h2=>oZ a c b h1 h2 e)
      (fun a c b h1 h2=>p0 a c b h1 h2 e) (E.dg 0 e) (Or.inl rfl)
     obtain⟨w0,rM,yI⟩:=hq (r+1) j0.succ _ (hB j0 (q.app (r+1) e)) hu
      (fun i hi=>by
       have hni:i.1 ≠ 1:=Fin.val_ne_of_ne hi
       by_cases lo:i.1=0
       ·have:i=0:=al lo;subst this;change q.app (r+1) e=(dQ.{v} m).fc 0 (hB 0 (q.app (r+1)
         e));exact(v7 _).symm
       ·have h1:¬(i.1 < 0):=by omega
        have t3:j0.1=0:=rfl;simp only[t3,dif_neg h1,dif_neg lo,yH,q.map_face]
        exact(rL i 0 (by change 0+1 < i.1;omega) _).symm)
     refine⟨fun _=>w0,fun j hj=> ?_,fun _ h=>by omega⟩
     have:j=0:=al (by change j.1=0;omega);subst this
     refine⟨yI,fun h=>absurd h he,
      fun _=>rM 0 (fun c=>absurd (congrArg Fin.val c) (by norm_num)),
      fun i hi=>by change i.1 < 0 at hi;omega,fun i hi=> ?_⟩
     have fB:i ≠ j0.succ:=fun c=>by rw[c] at hi;simp[j0] at hi
     have h1:¬(i.1 < 0):=by omega
     have h2:i.1 ≠ 0:=by change 0+1 < i.1 at hi;omega
     have t3:j0.1=0:=rfl;have qd:=rM i fB;have v9:¬(i.1 < j0.1):=h1;have va:i.1 ≠ j0.1:=h2
     dsimp only at qd;rw[dif_neg v9,dif_neg va] at qd;exact qd
   | succ k ih=>
    intro hk;obtain⟨f0,kO,me⟩:=ih (by omega)
    by_cases he:e ∈ F.mem (r+1)
    ·refine⟨fun j=>E.dg j e,fun j _=> ?_,fun j _=> ?_⟩
     ·have sU:q.app (r+1) e=(dQ.{v} m).pt g7 (r+1):=he
      exact⟨by rw[q.map_degen,sU,oX,(dQ.{v} m).degen_pt],fun _=>rfl,
       fun h0=>by have:j=0:=al h0;subst this;exact E.face_degen_eq 0 e,
       fun i hi=>by rw[E.face_degen_of_lt i j hi e,kN _ _ (F.face_mem _ he)],
       fun i hi=>by rw[E.face_degen_of_gt i j hi e,kN _ _ (F.face_mem _ he)]⟩
     ·have qI:j.castSucc.succ=j.succ.castSucc:=al rfl
      rw[E.face_degen_eq j.succ e,←qI,E.face_degen_succ j.castSucc e]
    ·let jk:Fin (r+2):=⟨k+1,by omega⟩;let i4:Fin (r+2):=⟨k,by omega⟩;have iM:=kO i4 le_rfl
     have hu:=gp E r jk e hp ow md
      (fun a b h1 c h2 h3=>oY a b h1 c h2 h3 e)
      (fun a c b h1 h2=>oZ a c b h1 h2 e)
      (fun a c b h1 h2=>p0 a c b h1 h2 e) (f0 i4)
      (Or.inr fun i=>
       ⟨fun hi=>iM.2.2.2.1 i (by change i.1 < k;dsimp only[jk] at hi;omega),
       fun hi=>iM.2.2.2.2 i (by change k+1 < i.1;dsimp only[jk] at hi;omega),
       fun o0 lo=>by
        have lH:i=0:=al lo;subst lH
        exact iM.2.2.1 (show i4.1=0 by change k+1=1 at o0;change k=0;omega),
       fun iN lH=>by
        let jm:Fin (r+1):=⟨k-1,by dsimp only[jk] at iN;omega⟩
        have ha:=me jm (by dsimp only[jk] at iN;change k-1+1 ≤ k;omega)
        have yJ:jm.succ=i4:=
         al (by dsimp only[jk] at iN;change k-1+1=k;omega)
        have qn:jm.succ.castSucc=i:=
         al (by dsimp only[jk] at iN lH;change k-1+1=i.1;omega)
        have n0:E.fc i (f0 i4)=E.fc i (f0 jm.castSucc):=by
         rw[←yJ,←qn];exact ha
        rw[n0];have sW:=E.fF ⟨k,by omega⟩ ⟨k,by omega⟩ le_rfl (f0 jm.castSucc)
        have m8:i=(⟨k,by omega⟩:Fin (r+2)).castSucc:=
         al (by dsimp only[jk] at lH;change i.1=k;omega)
        exact(congrArg (fun t=>E.fc ⟨k,by omega⟩ (E.fc t (f0 jm.castSucc))) m8).trans (sW.symm.trans
          (by
        rw[(kO jm.castSucc (by change k-1 ≤ k;omega)).2.2.2.2
         (⟨k,by omega⟩:Fin (r+2)).succ
         (by dsimp only[jk] at iN;change k-1+1 < k+1;omega)]
        congr 1))⟩)
     obtain⟨wk,t4,yK⟩:=hq (r+1) jk.succ _ (hB jk (q.app (r+1) e)) hu
      (fun i hi=>by
       have _:i.1 ≠ k+2:=Fin.val_ne_of_ne hi
       by_cases h1:i.1 < jk.1
       ·rw[dif_pos h1,yH,q.map_face];exact(v8 i jk h1 _).symm
       ·rw[dif_neg h1]
        by_cases h2:i.1=jk.1
        ·have yL:jk.1 ≠ 0:=by change k+1 ≠ 0;omega
         rw[dif_pos h2,if_neg yL,q.map_face,iM.1];let j1:Fin (r+1):=⟨k,by omega⟩
         have kk:i=j1.succ.castSucc:=al h2;rw[kk];exact(t2 j1 _).symm
        ·rw[dif_neg h2,yH,q.map_face]
         exact(rL i jk (by dsimp only[jk] at h1 h2 ⊢;omega) _).symm)
     let f1:Fin (r+2) → E.obj (r+2):=fun j=>if j=jk then wk else f0 j
     refine⟨f1,fun j hj=> ?_,fun j hj=> ?_⟩
     ·by_cases oh:j=jk
      ·subst oh;simp only[f1,↓reduceIte]
       refine⟨yK,fun h=>absurd h he,fun h0=>by dsimp only[jk] at h0;omega,
        fun i hi=> ?_,fun i hi=> ?_⟩
       ·have fB:i ≠ jk.succ:=fun c=>by
         rw[c] at hi;exact absurd hi (by change ¬(k+2 < k+1);omega)
        simpa only[dif_pos hi] using t4 i fB
       ·have fB:i ≠ jk.succ:=fun c=>by rw[c] at hi;exact lt_irrefl _ hi
        have t5:¬(i.1 < jk.1):=by omega
        have yM:i.1 ≠ jk.1:=by omega
        simpa only[dif_neg t5,dif_neg yM] using t4 i fB
      ·simp only[f1,if_neg oh];exact kO j (by have:j.1 ≠ k+1:=fun e=>oh (al e);omega)
     ·by_cases vb:j.1=k
      ·have og:j.succ=jk:=al (by change j.1+1=k+1;omega)
       have yN:j.castSucc ≠ jk:=fun c=>by
        have:=congrArg Fin.val c;change j.1=k+1 at this;omega
       have CC:j.castSucc=i4:=al vb;have t6:f1 j.succ=wk:=if_pos og
       have t7:f1 j.castSucc=f0 i4:=(if_neg yN).trans (congrArg f0 CC)
       have t8:j.succ.castSucc=jk.castSucc:=congrArg am og;rw[t6,t7,t8]
       have ln:=t4 jk.castSucc (fun c=>by
        have:=congrArg Fin.val c;change k+1=k+2 at this;omega)
       have t5:¬(jk.castSucc.1 < jk.1):=lt_irrefl _;have oC:jk.castSucc.1=jk.1:=rfl
       have yO:jk.1 ≠ 0:=by change k+1 ≠ 0;omega
       dsimp only at ln;rw[dif_neg t5,dif_pos oC,if_neg yO] at ln;exact ln
      ·have h1:j.succ ≠ jk:=fun c=>vb (by
        have:=congrArg Fin.val c;change j.1+1=k+1 at this;omega)
       have h2:j.castSucc ≠ jk:=fun c=>by
        have:=congrArg Fin.val c;change j.1=k+1 at this;omega
       simp only[f1,if_neg h1,if_neg h2];exact me j (by omega)
  let fn:=fun e=>(perE e (r+1) le_rfl).choose;have ib:=fun e=>(perE e (r+1) le_rfl).choose_spec
  exact⟨fun j e=>fn e j,fun j e=>((ib e).1 j (Nat.le_of_lt_succ j.2)).1,
   fun j e he=>((ib e).1 j (Nat.le_of_lt_succ j.2)).2.1 he,
   fun e=>((ib e).1 0 (Nat.zero_le _)).2.2.1 rfl,
   fun j e=>(ib e).2 j j.2,
   fun i j eL e=>((ib e).1 j (Nat.le_of_lt_succ j.2)).2.2.2.1 i eL,
   fun i j eL e=>((ib e).1 j (Nat.le_of_lt_succ j.2)).2.2.2.2 i eL⟩
 obtain⟨h0,Bb,rN,qc⟩:=step0;let ke:∀r:ℕ,Σ' hp:Fin (r+1) → E.obj r → E.obj (r+1),Pkg r hp:=Nat.rec
   ⟨h0,stepSucc 0 h0 Bb rN qc (fun j=>Fin.elim0 j)
    (fun _ b hb=>absurd hb (by rw[Fin.eq_zero b];exact Nat.not_lt_zero _))
    (fun _ _ b hb=>absurd hb (by rw[Fin.eq_zero b];exact Nat.not_lt_zero _))
    (fun a c _ nZ jX=>by have:=a.2;have:=c.2;omega)⟩
   fun r br=>
   let hp:=br.snd.val;let kt:=br.snd.property
   ⟨hp,stepSucc (r+1) hp kt.1 kt.2.1 kt.2.2.1 kt.2.2.2.1
    (fun a b fi c sE jX e=>by
     have t9:a.1 < c.1:=jX
     rw[kt.2.2.2.2.1 ⟨a.1,_⟩ b fi,
      kt.2.2.2.2.1 ⟨c.1-1,_⟩ b (by change c.1-1 < b.1;omega)]
     exact congrArg (br.fst ⟨b.1-1,by have:=b.2;omega⟩)
      (E.face_face_lt (show a < c from aM.mpr t9) e))
    (fun a c b fi mP e=>by
     rw[kt.2.2.2.2.1 ⟨a.1,_⟩ b fi,
      kt.2.2.2.2.2 ⟨c.1-1,_⟩ ⟨b.1-1,_⟩ (by dsimp only;omega)]
     have n2:(⟨a.1,by have:=c.2;have:a.1 < b.1:=fi;have:b.1+1 < c.1:=mP;omega⟩:Fin (r+3)) <
       ⟨c.1-1,by have:=c.2;omega⟩:=
      aM.mpr (by have:a.1 < b.1:=fi;have:b.1+1 < c.1:=mP;change a.1 < c.1-1;omega)
     exact congrArg (br.fst ⟨b.1-1,by have:=b.2;omega⟩) (E.face_face_lt n2 e))
    (fun a c b nZ jX e=>by
     rw[kt.2.2.2.2.2 ⟨a.1,_⟩ b (by dsimp only;omega),
      kt.2.2.2.2.2 ⟨c.1-1,_⟩ b (by dsimp only;omega)]
     have n2:(⟨a.1-1,by have:=a.2;omega⟩:Fin (r+3)) <
       ⟨c.1-1,by have:=c.2;omega⟩:=
      aM.mpr (by have:b.1+1 < a.1:=nZ;have:a.1 < c.1:=jX;change a.1-1 < c.1-1;omega)
     exact congrArg (br.fst ⟨b.1,by have:=a.2;omega⟩) (E.face_face_lt n2 e))⟩
 let hE:∀n:ℕ,Fin (n+1) → E.obj n → E.obj (n+1)
  | 0=>h0
  | r+1=>(ke r).snd.1
 have nq:∀r,hE r=(ke r).fst:=fun r=>by cases r <;> rfl
 have hh:∀n,Bijective (dP R F.incl n):=f8 R F hE
   (fun {n} j {x} hx=>by cases n with
    | zero=>exact rN j x hx | succ r=>exact(ke r).snd.2.2.1 j x hx)
   (fun {n} x=>by cases n with
    | zero=>exact qc x | succ r=>exact(ke r).snd.2.2.2.1 x)
   (fun {n} j x=>by cases n with
    | zero=>exact Fin.elim0 j | succ r=>exact(ke r).snd.2.2.2.2.1 j x)
   (fun {n} i j eL x=>by
    rw[nq n];exact(ke n).snd.2.2.2.2.2.1 i j eL x)
   (fun {n} i j eL x=>by
    rw[nq n];exact(ke n).snd.2.2.2.2.2.2 i j eL x)
   (fun {n} x=>by
    show q.app n (E.fc (an (n+1)) (hE n (an n) x))=(dQ.{v} m).pt g7 n;rw[q.map_face]
    have CD:q.app (n+1) (hE n (an n) x)=hB (an n) (q.app n x):=by
     cases n with|zero=>exact Bb _ x|succ r=>exact(ke r).snd.2.1 _ x
    rw[CD,qS])
 intro n
 have gC:dP R (F.toSS E).toPt n=(dP R E.toPt n).comp (dP R F.incl n):=by
  rw[←e5];rfl
 have yP:Bijective (dP R (F.toSS E).toPt n):=hF n;rw[gC] at yP
 exact⟨fun a b fi=>by
   obtain⟨xa,rfl⟩:=(hh n).2 a;obtain⟨xb,rfl⟩:=(hh n).2 b
   exact congrArg (dP R F.incl n) (yP.1 fi),
  fun y=>let ⟨x,hx⟩:=yP.2 y;⟨dP R F.incl n x,hx⟩⟩
def dO (K:SS0.{v}) (S T:SubSS K) (n:ℕ):Type v:={x:K.obj n // x ∈ T.mem n ∧ x ∉ S.mem n}
def i0 (K:SS0.{v}) (S T:SubSS K) (n:ℕ) (x:dO K S T n):(T.toSS K).obj n:=⟨x.1,x.2.1⟩
noncomputable def eF (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ) :
  ((T.toSS K).obj n →₀ R) →ₗ[R] (dO K S T n →₀ R):=by
 classical
 exact a4 R fun x:(T.toSS K).obj n=>
  if hx:x.1 ∉ S.mem n then a2 (⟨x.1,x.2,hx⟩:dO K S T n) (1:R) else 0
lemma e8 (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ)
  (x:(T.toSS K).obj n) (hx:x.1 ∉ S.mem n) (r:R) :
  eF R K S T n (a2 x r) =
   a2 (⟨x.1,x.2,hx⟩:dO K S T n) r:=by
 classical
 simp only[eF,a5,dif_pos hx];exact(ae r (⟨x.1,x.2,hx⟩:dO K S T n) (1:R)).trans
  (by rw[smul_eq_mul,mul_one])
lemma e9 (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ)
  (x:(T.toSS K).obj n) (hx:x.1 ∈ S.mem n) (r:R) :
  eF R K S T n (a2 x r)=0:=by
 classical
 simp only[eF,a5,dif_neg (not_not.mpr hx),smul_zero]
noncomputable def ee (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ) :
  (dO K S T (n+1) →₀ R) →ₗ[R] (dO K S T n →₀ R):=
 (eF R K S T n).comp ((dK R (T.toSS K) n).comp (a3 R R (i0 K S T (n+1))))
lemma eT (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ) (c:(T.toSS K).obj (n+1) →₀ R) :
  eF R K S T n (dK R (T.toSS K) n c) =
   ee R K S T n (eF R K S T (n+1) c):=by
 classical
 refine a6 c (by simp only[map_zero])
  (fun a b ha hb=>by simp only[map_add,ha,hb]) fun x r=> ?_
 by_cases hx:x.1 ∈ S.mem (n+1)
 ·rw[e9 R K S T (n+1) x hx,map_zero,dJ,map_sum]
  refine aT fun i _=> ?_
  rw[ae,smul_eq_mul,mul_one];exact e9 R K S T n _ (S.face_mem i hx) _
 ·have hm:a3 R R (i0 K S T (n+1))
    (a2 (⟨x.1,x.2,hx⟩:dO K S T (n+1)) r)=a2 x r:=
   a8
  rw[e8 R K S T (n+1) x hx];exact congrArg (fun u=>eF R K S T n (dK R (T.toSS K) n u)) hm.symm
lemma iS (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (n:ℕ) (c:dO K S T n →₀ R) :
  eF R K S T n (a3 R R (i0 K S T n) c)=c:=by
 refine a6 c (by rw[map_zero,map_zero])
  (fun a b ha hb=>by rw[map_add,map_add,ha,hb]) fun x r=>by
  rw[dI];exact e8 R K S T n (i0 K S T n x) x.2.2 r
noncomputable def f9 (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K):Ch.{v} R where
 X n:=dO K S T n →₀ R
 instAdd _:=Finsupp.instAddCommGroup
 instMod _:=Finsupp.module _ R
 d n:=ee R K S T n
 dd n c:=by
  have hs:=(iS R K S T (n+2) c).symm
  conv_lhs=>rw[hs]
  rw[←eT,←eT,jf,map_zero]
def iC {K:SS0.{v}} (S T:SubSS K) (lR:∀n,S.mem n ⊆ T.mem n) :SSHom (S.toSS K) (T.toSS K) where
 app n x:=⟨x.1,lR n x.2⟩
 map_face _ _:=rfl
 map_degen _ _:=rfl
noncomputable def iT (R:Type) [CR R] (K:SS0.{v}) (S T:SubSS K) (lR:∀n,S.mem n ⊆ T.mem n) :
  Ch.SES (ch R (S.toSS K)) (ch R (T.toSS K)) (f9 R K S T) where
 i:=ea R (iC S T lR)
 p:={f:=eF R K S T,comm:=eT R K S T}
 inj k a b h:=
  a9 (f:=(iC S T lR).app k) (fun u w e=>bk (congrArg (fun z:(T.toSS K).obj k=>z.1) e)) h
 surj n c:=⟨_,iS R K S T n c⟩
 ex n:=by
  classical
  rw[bI];apply Submodule.ext;intro c1;let c:(T.toSS K).obj n →₀ R:=c1
  change eF R K S T n c=0 ↔ ∃a:(S.toSS K).obj n →₀ R,a3 R R ((iC S T lR).app n) a=c
  have p1:∀ (d:(T.toSS K).obj n →₀ R) (y:dO K S T n),
    (eF R K S T n d:dO K S T n →₀ R) y=d (i0 K S T n y):=fun d y=>by
   refine a6 d (by rw[map_zero];rfl)
    (fun a b ha hb=>by rw[map_add,Finsupp.add_apply,Finsupp.add_apply,ha,hb])
    fun x r=> ?_
   by_cases hx:x.1 ∈ S.mem n
   ·rw[e9 R K S T n x hx,Finsupp.zero_apply,eq_comm]
    exact Finsupp.single_eq_of_ne fun e=>
     y.2.2 (by have:y.1=x.1:=congrArg bl e;rwa[this])
   ·rw[e8 R K S T n x hx]
    by_cases oP:y.1=x.1
    ·rw[show(⟨x.1,x.2,hx⟩:dO K S T n)=y from bk oP.symm,
      show x=i0 K S T n y from bk oP.symm]
     exact Finsupp.single_eq_same.trans Finsupp.single_eq_same.symm
    ·have h1:y ≠ (⟨x.1,x.2,hx⟩:dO K S T n):=
      fun e=>oP (congrArg bl e)
     have h2:i0 K S T n y ≠ x:=fun e=>oP (congrArg bl e)
     exact(Finsupp.single_eq_of_ne h1).trans (Finsupp.single_eq_of_ne h2).symm
  constructor
  ·intro h0
   let a:(S.toSS K).obj n →₀ R:=c.support.sum fun x=>
     if hx:x.1 ∈ S.mem n then a2 (⟨x.1,hx⟩:(S.toSS K).obj n) (c x) else 0
   refine⟨a,?_⟩
   have yD:a3 R R ((iC S T lR).app n) a =
     c.support.sum fun x=>if x.1 ∈ S.mem n then a2 x (c x) else 0:=by
    simp only[a,map_sum]
    refine aS rfl fun x _=> ?_
    by_cases hx:x.1 ∈ S.mem n
    ·rw[dif_pos hx,if_pos hx];exact a8
    ·rw[dif_neg hx,if_neg hx,map_zero]
   rw[yD];apply ai;intro x;rw[ag]
   by_cases yQ:x ∈ c.support
   ·rw[Finset.sum_eq_single x
     (fun b _ hb=>by split_ifs <;> [exact Finsupp.single_eq_of_ne (Ne.symm hb);rfl])
     (fun h=>absurd yQ h)]
    by_cases yR:x.1 ∈ S.mem n
    ·rw[if_pos yR,Finsupp.single_eq_same]
    ·rw[if_neg yR];have h1:=p1 c ⟨x.1,x.2,yR⟩;rw[h0] at h1;exact h1
   ·rw[Finsupp.notMem_support_iff.mp yQ]
    refine aT fun b hb=> ?_
    have fB:b ≠ x:=fun e=>yQ (e ▸ hb)
    by_cases hm:b.1 ∈ S.mem n
    ·rw[if_pos hm];exact Finsupp.single_eq_of_ne (Ne.symm fB)
    ·rw[if_neg hm];rfl
  ·rintro⟨a,ha⟩;rw[←ha];apply ai;intro y;rw[p1,Finsupp.zero_apply]
   revert y
   refine a6 a (fun _=>by rw[map_zero];rfl)
    (fun u w hu hw y=>by rw[map_add,Finsupp.add_apply,hu,hw,add_zero]) fun x r y=> ?_
   rw[dI]
   exact Finsupp.single_eq_of_ne fun e=>y.2.2 (by
    have:y.1=x.1:=congrArg bl e;rw[this];exact x.2)
noncomputable def mK (R:Type) [CR R] {E B:SS0.{v}} (q:SSHom E B) {SE TE:SubSS E} {SB TB:SubSS B}
  (hT:∀n {e},e ∈ TE.mem n → q.app n e ∈ TB.mem n)
  (hS:∀n {e},e ∈ SE.mem n ↔ q.app n e ∈ SB.mem n) :
  Ch.Hom (f9 R E SE TE) (f9 R B SB TB) where
 f n:=a3 R R fun x=>⟨q.app n x.1,hT n x.2.1,fun h=>x.2.2 ((hS n).mpr h)⟩
 comm n c:=by
  classical
  have Bc:∀k (d:(TE.toSS E).obj k →₀ R),a3 R R (fun x:dO E SE TE k=>
      (⟨q.app k x.1,hT k x.2.1,fun h=>x.2.2 ((hS k).mpr h)⟩:dO B SB TB k))
     (eF R E SE TE k d) =
    eF R B SB TB k
     (a3 R R (fun x:(TE.toSS E).obj k=>
      (⟨q.app k x.1,hT k x.2⟩:(TB.toSS B).obj k)) d):=fun k d=>by
   let qTk:(TE.toSS E).obj k → (TB.toSS B).obj k:=fun x=>⟨q.app k x.1,hT k x.2⟩
   let rMk:dO E SE TE k → dO B SB TB k:=fun x=>⟨q.app k x.1,hT k x.2.1,fun h=>x.2.2 ((hS k).mpr h)⟩
   change a3 R R rMk (eF R E SE TE k d) =eF R B SB TB k (a3 R R qTk d)
   refine a6 d (by rw[map_zero,map_zero,map_zero,map_zero])
    (fun a b ha hb=>by rw[map_add,map_add,map_add,map_add,ha,hb]) fun x r=> ?_
   rw[dI]
   by_cases hx:x.1 ∈ SE.mem k
   ·rw[e9 R E SE TE k x hx,map_zero,
     e9 R B SB TB k (qTk x) ((hS k).mp hx)]
   ·have CE:(qTk x).1 ∉ SB.mem k:=fun h=>hx ((hS k).mpr h)
    rw[e8 R E SE TE k x hx,e8 R B SB TB k (qTk x) CE];exact a8
  let qT:SSHom (TE.toSS E) (TB.toSS B):=
   {app:=fun k x=>⟨q.app k x.1,hT k x.2⟩
    map_face:=fun i x=>bk (q.map_face i x.1)
    map_degen:=fun j x=>bk (q.map_degen j x.1)}
  let d:(TE.toSS E).obj (n+1) →₀ R:=a3 R R (i0 E SE TE (n+1)) c
  have hd:eF R E SE TE (n+1) d=c:=iS R E SE TE (n+1) c
  change a3 R R _ (ee R E SE TE n c) =ee R B SB TB n (a3 R R _ c);have Bd:=hd.symm
  conv_lhs=>rw[Bd]
  conv_rhs=>rw[Bd]
  refine(congrArg _ (eT R E SE TE n d).symm).trans ?_
  refine(Bc n (dK R (TE.toSS E) n d)).trans ?_
  refine Eq.trans ?_ (congrArg (ee R B SB TB n) (Bc (n+1) d)).symm
  refine Eq.trans ?_ (eT R B SB TB n _);congr 1;exact(ea R qT).comm n d
noncomputable def e6 (R:Type) [CR R] {E B:SS0.{v}} (q:SSHom E B) (SB TB:SubSS B) :
  Ch.Hom (f9 R E (SB.preimage q) (TB.preimage q)) (f9 R B SB TB):=
 mK R q (fun _ {_} h=>h) (fun _ {_}=>Iff.rfl)
lemma ii (R:Type) [CR R] {E B:SS0.{v}} (q:SSHom E B)
  (SB TB:SubSS B) (lR:∀n,SB.mem n ⊆ TB.mem n) (n:ℕ) :
  ((e6 R q SB TB).f n).comp ((iT R E (SB.preimage q) (TB.preimage q) (fun k _ h=>lR k h)).p.f n) =
  ((iT R B SB TB lR).p.f n).comp ((ea R (SubSS.restrictHom q TB)).f n):=by
 classical
 apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring
 change a3 R R _ (eF R E (SB.preimage q) (TB.preimage q) n (a2 x (1:R))) =
  eF R B SB TB n (a3 R R ((SubSS.restrictHom q TB).app n) (a2 x (1:R)))
 rw[dI]
 by_cases hx:q.app n x.1 ∈ SB.mem n
 ·rw[e9 R E _ _ n x hx,map_zero,e9 R B SB TB n _ hx]
 ·rw[e8 R E _ _ n x hx,e8 R B SB TB n _ hx];exact a8
lemma fh (R:Type) [CR R] {E B:SS0.{v}} (q:SSHom E B) (SB TB:SubSS B) (I:Type v)
  (Ey By:I → SS0.{v}) (qy:∀α,SSHom (Ey α) (By α))
  (Sy Ty:∀α,SubSS (By α))
  (fy:∀α,SSHom (By α) B) (gy:∀α,SSHom (Ey α) E)
  (gD:∀α n x,q.app n ((gy α).app n x)=(fy α).app n ((qy α).app n x))
  (rO:∀α n {b},b ∈ (Ty α).mem n → (fy α).app n b ∈ TB.mem n)
  (qU:∀α n {b},b ∈ (Sy α).mem n ↔ (fy α).app n b ∈ SB.mem n)
  (mf:∀n,Bijective (fun p:Σ α:I,dO (By α) (Sy α) (Ty α) n=>(⟨(fy p.1).app n p.2.1,rO p.1 n p.2.2.1,
    fun h=>p.2.2.2 ((qU p.1 n).mpr h)⟩:dO B SB TB n)))
  (vc:∀n,Bijective (fun p:Σ α:I,dO (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) n=>
   (⟨(gy p.1).app n p.2.1,by
     show q.app n ((gy p.1).app n p.2.1) ∈ TB.mem n;rw[gD];exact rO p.1 n p.2.2.1,
    fun h=>p.2.2.2 ((qU p.1 n).mpr (by rw[←gD];exact h))⟩ :
    dO E (SB.preimage q) (TB.preimage q) n)))
  (hH:∀α n,Bijective ((e6 R (qy α) (Sy α) (Ty α)).hM n)) :
  ∀n,Bijective ((e6 R q SB TB).hM n):=by
 classical
 let ιB:∀α,Ch.Hom (f9 R (By α) (Sy α) (Ty α)) (f9 R B SB TB):=fun α=>mK R (fy α) (rO α) (qU α)
 let ιE:∀α,Ch.Hom (f9 R (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)))
   (f9 R E (SB.preimage q) (TB.preimage q)):=
  fun α=>mK R (gy α)
   (fun n {_} he=>by show q.app n _ ∈ TB.mem n;rw[gD];exact rO α n he)
   (fun n {_}=>by
    show(qy α).app n _ ∈ (Sy α).mem n ↔ q.app n _ ∈ SB.mem n;rw[gD];exact qU α n)
 let ιBf:∀α k,(dO (By α) (Sy α) (Ty α) k →₀ R) →ₗ[R] (dO B SB TB k →₀ R):=fun α k=>(ιB α).f k
 let ιEf:∀α k,(dO (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) k →₀ R) →ₗ[R]
    (dO E (SB.preimage q) (TB.preimage q) k →₀ R):=
  fun α k=>(ιE α).f k
 let qF:∀k,(dO E (SB.preimage q) (TB.preimage q) k →₀ R) →ₗ[R] (dO B SB TB k →₀ R):=
  fun k=>(e6 R q SB TB).f k
 let qyF:∀α k,(dO (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) k →₀ R) →ₗ[R]
    (dO (By α) (Sy α) (Ty α) k →₀ R):=
  fun α k=>(e6 R (qy α) (Sy α) (Ty α)).f k
 let eB:∀n,(Σ α:I,dO (By α) (Sy α) (Ty α) n) ≃ dO B SB TB n:=fun n=>Equiv.ofBijective _ (mf n)
 let eE:∀n,(Σ α:I,dO (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) n) ≃
   dO E (SB.preimage q) (TB.preimage q) n:=
  fun n=>Equiv.ofBijective _ (vc n)
 let g8:∀α k,(dO B SB TB k →₀ R) →ₗ[R] (dO (By α) (Sy α) (Ty α) k →₀ R):=fun α k=>a4 R fun x=>
   if h:((eB k).symm x).1=α then a2 (h ▸ ((eB k).symm x).2) (1:R) else 0
 let gY:∀α k,(dO E (SB.preimage q) (TB.preimage q) k →₀ R) →ₗ[R]
   (dO (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) k →₀ R):=
  fun α k=>a4 R fun x=>
   if h:((eE k).symm x).1=α then a2 (h ▸ ((eE k).symm x).2) (1:R) else 0
 have iq:∀α β k (c:dO (By β) (Sy β) (Ty β) k →₀ R),
   g8 α k (ιBf β k c)=if h:β=α then h ▸ c else 0:=by
  intro α β k c;refine a6 c
   (by simp only[map_zero];split_ifs with h <;> [exact(by cases h;rfl);rfl])
   (fun a b ha hb=>by
    simp only[map_add,ha,hb];split_ifs with h <;> [exact(by cases h;rfl);exact add_zero 0])
   fun x r=> ?_
  have hm:ιBf β k (a2 x r)=a2 (eB k ⟨β,x⟩) r:=dI _ _ _;rw[hm];dsimp only[g8];rw[a5]
  have he:=Equiv.symm_apply_apply (eB k) ⟨β,x⟩
  generalize (eB k).symm (eB k ⟨β,x⟩)=p at he ⊢;subst he
  by_cases h:β=α
  ·cases h;dsimp only;rw[dif_pos rfl,dif_pos rfl]
   exact(ae r x (1:R)).trans (by rw[smul_eq_mul,mul_one])
  ·rw[dif_neg h,dif_neg h,smul_zero]
 have ir:∀α β k (c:dO (Ey β) ((Sy β).preimage (qy β))
    ((Ty β).preimage (qy β)) k →₀ R),
   gY α k (ιEf β k c)=if h:β=α then h ▸ c else 0:=by
  intro α β k c;refine a6 c
   (by simp only[map_zero];split_ifs with h <;> [exact(by cases h;rfl);rfl])
   (fun a b ha hb=>by
    simp only[map_add,ha,hb];split_ifs with h <;> [exact(by cases h;rfl);exact add_zero 0])
   fun x r=> ?_
  have hm:ιEf β k (a2 x r)=a2 (eE k ⟨β,x⟩) r:=dI _ _ _;rw[hm];dsimp only[gY];rw[a5]
  have he:=Equiv.symm_apply_apply (eE k) ⟨β,x⟩
  generalize (eE k).symm (eE k ⟨β,x⟩)=p at he ⊢;subst he
  by_cases h:β=α
  ·cases h;dsimp only;rw[dif_pos rfl,dif_pos rfl]
   exact(ae r x (1:R)).trans (by rw[smul_eq_mul,mul_one])
  ·rw[dif_neg h,dif_neg h,smul_zero]
 have p2:∀k (c:dO B SB TB k →₀ R),(c.support.image fun x=>((eB k).symm x).1).sum
    (fun α=>ιBf α k (g8 α k c))=c:=by
  intro k c;let idx:Finset I:=c.support.image fun x=>((eB k).symm x).1
  change idx.sum (fun α=>ιBf α k (g8 α k c))=c
  conv_rhs=>rw[←ad c]
  rw[Finsupp.sum]
  trans (c.support.sum fun x=>idx.sum fun α=>ιBf α k (g8 α k (a2 x (c x))))
  ·rw[be];refine aS rfl fun α _=>by simp only[←map_sum];congr 2;exact(ad c).symm
  ·refine aS rfl fun x hx=> ?_
   have hβ:((eB k).symm x).1 ∈ idx:=bi _ hx
   rcases h:(eB k).symm x with⟨β,y⟩
   rw[h] at hβ
   have p3:x=eB k ⟨β,y⟩:=by rw[←h,Equiv.apply_symm_apply]
   have xx:a2 x (c x)=ιBf β k (a2 y (c x)):=by
    have hm:ιBf β k (a2 y (c x))=a2 (eB k ⟨β,y⟩) (c x):=a8;rw[hm,←p3]
   rw[xx,Finset.sum_eq_single β]
   ·rw[iq β β k,dif_pos rfl]
   ·intro α _ hα;rw[iq α β k,dif_neg (Ne.symm hα),map_zero]
   ·intro hn;exact absurd hβ hn
 have p4:∀k (c:dO E (SB.preimage q) (TB.preimage q) k →₀ R),
   (c.support.image fun x=>((eE k).symm x).1).sum
    (fun α=>ιEf α k (gY α k c))=c:=by
  intro k c;let idx:Finset I:=c.support.image fun x=>((eE k).symm x).1
  change idx.sum (fun α=>ιEf α k (gY α k c))=c
  conv_rhs=>rw[←ad c]
  rw[Finsupp.sum]
  trans (c.support.sum fun x=>idx.sum fun α=>ιEf α k (gY α k (a2 x (c x))))
  ·rw[be];refine aS rfl fun α _=>by simp only[←map_sum];congr 2;exact(ad c).symm
  ·refine aS rfl fun x hx=> ?_
   have hβ:((eE k).symm x).1 ∈ idx:=bi _ hx
   rcases h:(eE k).symm x with⟨β,y⟩
   rw[h] at hβ
   have p3:x=eE k ⟨β,y⟩:=by rw[←h,Equiv.apply_symm_apply]
   have xx:a2 x (c x)=ιEf β k (a2 y (c x)):=by
    have hm:ιEf β k (a2 y (c x))=a2 (eE k ⟨β,y⟩) (c x):=a8;rw[hm,←p3]
   rw[xx,Finset.sum_eq_single β]
   ·rw[ir β β k,dif_pos rfl]
   ·intro α _ hα;rw[ir α β k,dif_neg (Ne.symm hα),map_zero]
   ·intro hn;exact absurd hβ hn
 have mg:∀α k (c:dO B SB TB (k+1) →₀ R),g8 α k (ee R B SB TB k c) =
    ee R (By α) (Sy α) (Ty α) k (g8 α (k+1) c):=by
  intro α k c;have hs:=(p2 (k+1) c).symm
  conv_lhs=>rw[hs]
  conv_rhs=>rw[hs]
  simp only[map_sum]
  refine aS rfl fun β _=> ?_
  have hc:ee R B SB TB k (ιBf β (k+1) (g8 β (k+1) c))=ιBf β k (ee R (By β) (Sy β) (Ty β) k (g8 β
    (k+1) c)):=((ιB β).comm k _).symm
  rw[hc,iq,iq]
  by_cases h:β=α
  ·subst h;simp
  ·simp[dif_neg h]
 have p5:∀α k (c:dO E (SB.preimage q) (TB.preimage q) (k+1) →₀ R),
   gY α k (ee R E (SB.preimage q) (TB.preimage q) k c) =
    ee R (Ey α) ((Sy α).preimage (qy α)) ((Ty α).preimage (qy α)) k
     (gY α (k+1) c):=by
  intro α k c;have hs:=(p4 (k+1) c).symm
  conv_lhs=>rw[hs]
  conv_rhs=>rw[hs]
  simp only[map_sum]
  refine aS rfl fun β _=> ?_
  have hc:ee R E _ _ k (ιEf β (k+1) (gY β (k+1) c))=ιEf β k (ee R (Ey β) _ _ k (gY β (k+1) c)):=((ιE
    β).comm k _).symm
  rw[hc,ir,ir]
  by_cases h:β=α
  ·subst h;simp
  ·simp[dif_neg h]
 have rP:∀α k (c:dO (Ey α) ((Sy α).preimage (qy α))
    ((Ty α).preimage (qy α)) k →₀ R),
   qF k (ιEf α k c) =
    ιBf α k (qyF α k c):=by
  intro α k c;refine a6 c (by simp only[map_zero])
   (fun a b ha hb=>by simp only[map_add,ha,hb]) fun x r=> ?_
  show qF k (ιEf α k (a2 x r))=ιBf α k (qyF α k (a2 x r));have h1:ιEf α k (a2 x r)=a2 _ r:=a8
  have h2:qyF α k (a2 x r)=a2 _ r:=a8;rw[h1,h2]
  exact a8.trans ((congrArg (fun u=>a2 u r) (bk (gD α k x.1))).trans a8.symm)
 have qV:∀α k (c:dO E (SB.preimage q) (TB.preimage q) k →₀ R),g8 α k (qF k c) =
    qyF α k (gY α k c):=by
  intro α k c;have hs:=(p4 k c).symm
  conv_lhs=>rw[hs]
  conv_rhs=>rw[hs]
  simp only[map_sum,rP]
  refine aS rfl fun β _=> ?_
  rw[iq,ir]
  by_cases h:β=α
  ·subst h;simp
  ·simp[dif_neg h]
 intro n;refine⟨?_,?_⟩
 ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro c hc
  rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
  let z:dO E (SB.preimage q) (TB.preimage q) n →₀ R:=z1
  change(e6 R q SB TB).hM n ((f9 R E _ _).mkH z hz)=0 at hc;rw[Ch.Hom.hY,Ch.mZ] at hc
  rcases hc with⟨wb1,np⟩
  let wb:dO B SB TB (n+1) →₀ R:=wb1;have yS:∀α,∃we:dO (Ey α) ((Sy α).preimage (qy α))
    ((Ty α).preimage (qy α)) (n+1) →₀ R,
    (f9 R (Ey α) _ _).d n we=gY α n z:=by
   intro α
   have lS:gY α n z ∈ (f9 R (Ey α) _ _).cy n:=by
    cases n with
    | zero=>trivial
    | succ m=>
     change ee R (Ey α) _ _ m (gY α (m+1) z)=0;rw[←p5,show ee R E _ _ m z=0 from hz,map_zero]
   have h0:(e6 R (qy α) (Sy α) (Ty α)).hM n
     ((f9 R (Ey α) _ _).mkH (gY α n z) lS)=0:=by
    refine(Ch.Hom.hY (e6 R (qy α) (Sy α) (Ty α)) (gY α n z) lS).trans ?_
    exact((f9 R (By α) _ _).mZ _ _).mpr ⟨g8 α (n+1) wb,by
     change ee R (By α) _ _ n (g8 α (n+1) wb)=_
     rw[←mg];exact(congrArg (g8 α n) np).trans (qV α n z)⟩
   exact((f9 R (Ey α) _ _).mZ _ lS).mp ((hH α n).1 (h0.trans (map_zero _).symm))
  choose we CF using yS
  let idx:Finset I:=z.support.image fun x=>((eE n).symm x).1;exact((f9 R E _ _).mZ z hz).mpr
   ⟨idx.sum fun α=>ιEf α (n+1) (we α),by
    change ee R E _ _ n (idx.sum fun α=>ιEf α (n+1) (we α))=z;rw[map_sum]
    refine(aS rfl fun α _=> ?_).trans (p4 n z)
    exact((ιE α).comm n (we α)).symm.trans (congrArg (ιEf α n) (CF α))⟩
 ·intro cb
  rcases bz _ cb with⟨⟨zb1,xy⟩,rfl⟩
  let zb:dO B SB TB n →₀ R:=zb1
  have nZ:∀α,∃ (ze:dO (Ey α) ((Sy α).preimage (qy α))
     ((Ty α).preimage (qy α)) n →₀ R)
    (wb:dO (By α) (Sy α) (Ty α) (n+1) →₀ R),
    ze ∈ (f9 R (Ey α) _ _).cy n ∧
    (f9 R (By α) _ _).d n wb =
     qyF α n ze-g8 α n zb:=by
   intro α
   have lS:g8 α n zb ∈ (f9 R (By α) _ _).cy n:=by
    cases n with
    | zero=>trivial
    | succ m=>
     change ee R (By α) _ _ m (g8 α (m+1) zb)=0;rw[←mg,show ee R B SB TB m zb=0 from xy,map_zero]
   obtain⟨ce,CG⟩:=(hH α n).2 ((f9 R (By α) _ _).mkH (g8 α n zb) lS)
   rcases bz _ ce with⟨⟨ze1,vd⟩,rfl⟩
   let ze:dO (Ey α) _ _ n →₀ R:=ze1
   have ve:qyF α n ze ∈ (f9 R (By α) _ _).cy n:=(e6 R (qy α) (Sy α) (Ty α)).map_cycles vd
   have gf:(f9 R (By α) _ _).mkH (qyF α n ze-g8 α n zb)
     (by exact bt _ ve lS)=0:=by
    refine(@Ch.mkH_sub R _ (f9 R (By α) _ _) n _ _ ve lS).trans ?_
    exact sub_eq_zero.mpr ((Ch.Hom.hY (e6 R (qy α) (Sy α) (Ty α)) ze1 vd).symm.trans CG)
   rcases ((f9 R (By α) _ _).mZ _ _).mp gf with⟨wb,np⟩
   exact⟨ze,wb,vd,np⟩
  choose ze wb vd np using nZ
  let idx:Finset I:=zb.support.image fun x=>((eB n).symm x).1
  let mh:dO E (SB.preimage q) (TB.preimage q) n →₀ R:=idx.sum fun α=>ιEf α n (ze α)
  have p6:mh ∈ (f9 R E (SB.preimage q) (TB.preimage q)).cy n:=bv _ fun α _=>(ιE α).map_cycles (vd α)
  refine⟨(f9 R E _ _).mkH mh p6,?_⟩
  change(e6 R q SB TB).hM n _=(f9 R B SB TB).mkH zb1 xy
  refine(Ch.Hom.hY (e6 R q SB TB) mh p6).trans ?_
  rw[←sub_eq_zero,←Ch.mkH_sub,Ch.mZ]
  refine⟨idx.sum fun α=>ιBf α (n+1) (wb α),?_⟩
  change ee R B SB TB n (idx.sum fun α=>ιBf α (n+1) (wb α))=qF n mh-zb
  conv_rhs=>arg 2;rw[←p2 n zb]
  simp only[mh,map_sum];rw[←aY]
  refine aS rfl fun α _=> ?_
  have hc:ee R B SB TB n (ιBf α (n+1) (wb α)) =
   ιBf α n (ee R (By α) (Sy α) (Ty α) n (wb α)):=((ιB α).comm n _).symm
  have hw:ee R (By α) (Sy α) (Ty α) n (wb α)=qyF α n (ze α)-g8 α n zb:=np α;rw[hc,hw,map_sub,rP]
lemma dY (R:Type) [CR R] {K L:SS0.{v}} (f:SSHom K L) (g:SSHom L K)
  (p7:∀n x,g.app n (f.app n x)=x) (nh:∀n y,f.app n (g.app n y)=y) (n:ℕ) :
  Bijective (dP R f n):=by
 have h1:g.comp f=SSHom.id K:=by
  have hf:(g.comp f).app=(SSHom.id K).app:=funext fun k=>funext (p7 k)
  cases e1:g.comp f;cases e2:SSHom.id K;simp only[e1,e2] at hf;subst hf;rfl
 have h2:f.comp g=SSHom.id L:=by
  have hf:(f.comp g).app=(SSHom.id L).app:=funext fun k=>funext (nh k)
  cases e1:f.comp g;cases e2:SSHom.id L;simp only[e1,e2] at hf;subst hf;rfl
 have hl:(dP R g n).comp (dP R f n)=bL:=by rw[←e5,h1,iz]
 have hr:(dP R f n).comp (dP R g n)=bL:=by rw[←e5,h2,iz]
 exact⟨fun a b h=>by
   have e1:=LinearMap.congr_fun hl a;have e2:=LinearMap.congr_fun hl b;simp only[bE,bH] at e1 e2
   rw[←e1,←e2,h],
  fun y=>⟨dP R g n y,LinearMap.congr_fun hr y⟩⟩
lemma fU (R:Type) [CR R] {E0 B0:SS0.{v}} (q0:SSHom E0 B0)
  (SB TB:SubSS B0) (lR:∀n,SB.mem n ⊆ TB.mem n)
  (hS:∀n,Bijective (dP R (SubSS.restrictHom q0 SB) n)) :
  (∀n,Bijective (dP R (SubSS.restrictHom q0 TB) n)) ↔
   (∀n,Bijective ((e6 R q0 SB TB).hM n)):=by
 have qx:∀k,((iT R B0 SB TB lR).i.f k).comp
    ((ea R (SubSS.restrictHom q0 SB)).f k) =
   ((ea R (SubSS.restrictHom q0 TB)).f k).comp
    ((iT R E0 (SB.preimage q0) (TB.preimage q0) (fun l _ h=>lR l h)).i.f k):=
  fun k=>by
   apply Finsupp.lhom_ext';intro x;apply LinearMap.ext_ring
   change a3 R R _ (a3 R R _ (a2 x (1:R))) =a3 R R _ (a3 R R _ (a2 x (1:R)));rw[dI,dI,dI,dI];rfl
 have vf:=Ch.SES.homolMap_bijective_of_two
  (iT R E0 (SB.preimage q0) (TB.preimage q0) (fun l _ h=>lR l h))
  (iT R B0 SB TB lR)
  (ea R (SubSS.restrictHom q0 SB))
  (ea R (SubSS.restrictHom q0 TB))
  (e6 R q0 SB TB)
  qx
  (fun k=>(ii R q0 SB TB lR k).symm)
 exact⟨fun hT=>vf.1 hS hT,fun hR=>vf.2 hS hR⟩
theorem eW (R:Type) [CR R] {E B:SS0.{v}} (q:SSHom E B) (hq:fM q)
  (mi:∀eD:B.obj 0,eJ R ((fj q eD).toSS E)) :
  ∀n,Bijective (dP R q n):=by
 let ic:∀K:SS0.{v},SubSS K:=fun _=>
  {mem:=fun _=>Set.univ
   face_mem:=fun {_} _ {_} _=>trivial
   degen_mem:=fun {_} _ {_} _=>trivial}
 have pull_zero:∀ (K:SS0.{v}) (k:ℕ) (θ:Fin (k+1) → Fin 1) (hθ:Monotone θ)
   (z:K.obj 0),K.pM θ hθ z=K.pt z k:=fun _ _ _ _ _=>by simp only[pM]
 have relBot_bij:∀ {E1 B1:SS0.{v}} (q1:SSHom E1 B1) (SB:SubSS B1),
   (∀n,Bijective ((e6 R q1 (i7 B1) SB).hM n)) ↔
    (∀n,Bijective (dP R (SubSS.restrictHom q1 SB) n)):=by
  intro E1 B1 q1 SB
  have oo:∀ (K:SS0.{v}) (n:ℕ),Ss (H R ((i7 K).toSS K) n):=
   fun _ _=>dv fun a b=>by
    rcases bz _ a with⟨⟨_,_⟩,rfl⟩
    rcases bz _ b with⟨⟨_,_⟩,rfl⟩
    congr 1;apply bk;apply ai;intro x;exact False.elim x.2
  let nr:=iT R B1 (i7 B1) SB (fun _ _ h=>False.elim h)
  let ns:=iT R E1 ((i7 B1).preimage q1) (SB.preimage q1)
   (fun _ _ h=>False.elim h)
  have rQ:∀ {A C Q:Ch.{v} R} (S:Ch.SES A C Q),
    (∀k,Ss (A.Hl k)) → ∀k,Bijective (S.p.hM k):=by
   intro A C Q S hA k;refine⟨?_,?_⟩
   ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro x hx;obtain⟨a,rfl⟩:=(S.exact_i_p k x).mp hx
    change S.i.hM k a=0;have _:=hA k;rw[du a 0,map_zero]
   ·cases k with
    | zero=>exact S.surj_p_zero
    | succ m=>intro y;have _:=hA m;exact(S.exact_p_conn m y).mp (du _ 0)
  have Be:=rQ ns (oo E1);have Bf:=rQ nr (oo B1)
  have gD:∀n,((e6 R q1 (i7 B1) SB).hM n).comp (ns.p.hM n) =
    (nr.p.hM n).comp (dP R (SubSS.restrictHom q1 SB) n):=fun n=>by
   apply LinearMap.ext;intro c
   rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
   have ib:=LinearMap.congr_fun
    (ii R q1 (i7 B1) SB (fun _ _ h=>False.elim h) n) z
   simp only[bE,dP] at ib ⊢
   change(e6 R q1 (i7 B1) SB).hM n (ns.p.hM n ((ch R _).mkH z hz)) =
    nr.p.hM n ((ea R (SubSS.restrictHom q1 SB)).hM n ((ch R _).mkH z hz))
   rw[Ch.Hom.hY,Ch.Hom.hY,Ch.Hom.hY,Ch.Hom.hY];exact congrArg bA (bk (by exact ib))
  constructor <;> intro h n
  ·have hc:Bijective ⇑(((e6 R q1 (i7 B1) SB).hM n).comp
     (ns.p.hM n)):=(h n).comp (Be n)
   rw[gD n] at hc;exact(Function.Bijective.of_comp_iff' (Bf n) _).mp hc
  ·have hc:Bijective ⇑((nr.p.hM n).comp
     (dP R (SubSS.restrictHom q1 SB) n)):=(Bf n).comp (h n)
   rw[←gD n] at hc;exact(Function.Bijective.of_comp_iff _ (Be n)).mp hc
 have sk_ind:∀ (d:ℕ) {E1 B1:SS0.{v}} (q1:SSHom E1 B1),
   fM q1 → (∀eD:B1.obj 0,eJ R ((fj q1 eD).toSS E1)) →
   ∀n,Bijective (dP R (SubSS.restrictHom q1 (f6 B1 d)) n):=by
  intro d;induction d with
  | zero=>
   intro E1 B1 q1 _ n3;rw[←relBot_bij q1 (f6 B1 0)]
   have ta:∀n (b:B1.obj n),B1.ezDeg b ≤ 0 ↔ ∃eD:B1.obj 0,B1.pt eD n=b:=by
    intro n b;constructor
    ·intro fL
     rcases (B1.ezDeg_eq_iff b).mp (Nat.eq_zero_of_le_zero fL) with⟨eD,θ,hθ,_,_,rfl⟩
     exact⟨eD,(pull_zero B1 n θ hθ eD).symm⟩
    ·rintro⟨eD,rfl⟩;rw[←pull_zero B1 n (fun _=>0) monotone_const eD]
     exact le_trans (B1.ezDeg_pullMono_le _ _ eD) (B1.ezDeg_le eD)
   have nt:∀n (fe fs:B1.obj 0),B1.pt fe n=B1.pt fs n → fe=fs:=by
    intro n fe fs h
    have oT:∀z:B1.obj 0,
      B1.pM (fun _:Fin 1=>(0:Fin (n+1))) monotone_const (B1.pt z n)=z:=
     fun z=>by
      rw[←pull_zero B1 n (fun _=>0) monotone_const z,B1.pullMono_comp,pull_zero B1 0 _ _ z];rfl
    rw[←oT fe,h,oT fs]
   exact fh R q1 (i7 B1) (f6 B1 0) (B1.obj 0)
    (fun eD=>(fj q1 eD).toSS E1) (fun _=>Pt.{v})
    (fun eD=>((fj q1 eD).toSS E1).toPt)
    (fun _=>i7 Pt.{v}) (fun _=>ic Pt.{v})
    (fun eD=>{app:=fun n _=>B1.pt eD n
              map_face:=fun i _=>(B1.fT eD i).symm
              map_degen:=fun j _=>(B1.degen_pt eD j).symm})
    (fun eD=>(fj q1 eD).incl)
    (fun _ _ x=>x.2)
    (fun eD n {_} _=>(ta n _).mpr ⟨eD,rfl⟩)
    (fun _ _ {_}=>Iff.rfl)
    (fun n=>⟨by
      rintro⟨fe,⟨⟨⟩,_,_⟩⟩ ⟨fs,⟨⟨⟩,_,_⟩⟩ h;have hb:fe=fs:=nt n fe fs (congrArg bl h)
      subst hb;rfl,
     fun y=>by
      obtain⟨eD,p8⟩:=(ta n y.1).mp y.2.1
      exact⟨⟨eD,⟨dj,trivial,not_false⟩⟩,bk p8⟩⟩)
    (fun n=>⟨by
      rintro⟨fe,⟨⟨tb,gk⟩,_,_⟩⟩ ⟨fs,⟨⟨tc,g4⟩,_,_⟩⟩ h;have he:tb=tc:=congrArg bl h;subst he
      have hb:fe=fs:=nt n fe fs (gk.symm.trans g4)
      subst hb;rfl,
     fun y=>by
      obtain⟨eD,p8⟩:=(ta n (q1.app n y.1)).mp y.2.1
      exact⟨⟨eD,⟨⟨y.1,p8.symm⟩,trivial,not_false⟩⟩,rfl⟩⟩)
    (fun eD=>(relBot_bij ((fj q1 eD).toSS E1).toPt (ic Pt.{v})).mpr fun n=>by
     let F0:=(fj q1 eD).toSS E1;have vg:Bijective (dP R (ic F0).incl n):=dY R (ic F0).incl
       {app:=fun _ x=>⟨x,trivial⟩,map_face:=fun _ _=>rfl,
        map_degen:=fun _ _=>rfl} (fun _ _=>rfl) (fun _ _=>rfl) n
     have vh:Bijective (dP R (ic Pt.{v}).incl n):=
      dY R (ic Pt.{v}).incl
       {app:=fun _ x=>⟨x,trivial⟩,map_face:=fun _ _=>rfl,
        map_degen:=fun _ _=>rfl} (fun _ _=>rfl) (fun _ _=>rfl) n
     have hc:(dP R (ic Pt.{v}).incl n).comp
       (dP R (SubSS.restrictHom F0.toPt (ic Pt.{v})) n) =
       (dP R F0.toPt n).comp (dP R (ic F0).incl n):=by
      rw[←e5,←e5];rfl
     have hh:Bijective ⇑((dP R F0.toPt n).comp (dP R (ic F0).incl n)):=(n3 eD n).comp vg
     rw[←hc] at hh
     exact(Function.Bijective.of_comp_iff' vh _).mp hh)
  | succ d ih=>
   intro E1 B1 q1 td n3
   have lR:∀ (K:SS0.{v}) n,(f6 K d).mem n ⊆ (f6 K (d+1)).mem n:=
    fun _ _ _ h=>Nat.le_succ_of_le h
   let I:Type v:={y:B1.obj (d+1) // B1.IsNonDeg y}
   let fy:I → SSHom (dQ.{v} (d+1)) B1:=fun y=>B1.yoneda y.1;let Ey:I → SS0.{v}:=fun y=>sr q1 (fy y)
   let qy:∀y,SSHom (Ey y) (dQ.{v} (d+1)):=fun y=>lu q1 (fy y)
   let gy:∀y,SSHom (Ey y) E1:=fun _=>
    {app:=fun _ p=>p.1.2,map_face:=fun _ _=>rfl,map_degen:=fun _ _=>rfl}
   have nu:∀ (y:I) (gO:(dQ.{v} (d+1)).obj 0),
     eJ R ((fj (qy y) gO).toSS (Ey y)):=by
    intro y gO;let eD:B1.obj 0:=(fy y).app 0 gO
    let vi:SSHom ((fj (qy y) gO).toSS (Ey y)) ((fj q1 eD).toSS E1):=
     {app:=fun n x=>⟨x.1.1.2,by
       show q1.app n x.1.1.2=B1.pt eD n;have h1:x.1.1.1=(dQ.{v} (d+1)).pt gO n:=x.2
       rw[x.1.2,h1,(fy y).map_pt]⟩
      map_face:=fun _ _=>rfl
      map_degen:=fun _ _=>rfl}
    let yT:SSHom ((fj q1 eD).toSS E1) ((fj (qy y) gO).toSS (Ey y)):=
     {app:=fun n e=>⟨⟨((dQ.{v} (d+1)).pt gO n,e.1),by
       rw[(fy y).map_pt];exact e.2⟩,rfl⟩
      map_face:=fun i _=>bk (bk (dq ((dQ.{v} (d+1)).fT gO i).symm rfl))
      map_degen:=fun j _=>bk (bk (dq ((dQ.{v} (d+1)).degen_pt gO j).symm rfl))}
    intro n;have hh:=dY R vi yT
     (fun _ x=>bk (bk (dq (show _=x.1.1.1 from x.2.symm) rfl)))
     (fun _ _=>rfl) n
    have hc:dP R ((fj (qy y) gO).toSS (Ey y)).toPt n =
      (dP R ((fj q1 eD).toSS E1).toPt n).comp (dP R vi n):=by
     rw[←e5];rfl
    rw[hc];exact(n3 eD n).comp hh
   have qW:∀ (y:I) n,
     Bijective (dP R (SubSS.restrictHom (qy y) (f6 (dQ.{v} (d+1)) (d+1))) n):=by
    intro y n;have CH:eJ R (Ey y):=i9 R (d+1) (qy y) (i8 td (fy y)) (nu y _)
    have CI:eJ R (dQ.{v} (d+1)):=kB R (d+1)
    have qY:Bijective (dP R (qy y) n):=by
     have hc:(dP R (dQ.{v} (d+1)).toPt n).comp (dP R (qy y) n) =
       dP R (Ey y).toPt n:=by rw[←e5];rfl
     have he:Bijective ⇑((dP R (dQ.{v} (d+1)).toPt n).comp (dP R (qy y) n)):=by
      rw[hc];exact CH n
     exact(Function.Bijective.of_comp_iff' (CI n) _).mp he
    let S1:=f6 (dQ.{v} (d+1)) (d+1)
    have rR:∀k (x:(dQ.{v} (d+1)).obj k),x ∈ S1.mem k:=
     fun _ x=>(fu (d+1) x).1
    have vh:Bijective (dP R S1.incl n):=dY R S1.incl
      {app:=fun k x=>⟨x,rR k x⟩,map_face:=fun _ _=>rfl,
       map_degen:=fun _ _=>rfl} (fun _ _=>rfl) (fun _ _=>rfl) n
    have vg:Bijective (dP R (S1.preimage (qy y)).incl n):=dY R (S1.preimage (qy y)).incl
      {app:=fun k x=>⟨x,rR k _⟩,map_face:=fun _ _=>rfl,
       map_degen:=fun _ _=>rfl} (fun _ _=>rfl) (fun _ _=>rfl) n
    have hc:(dP R S1.incl n).comp (dP R (SubSS.restrictHom (qy y) S1) n) =
      (dP R (qy y) n).comp (dP R (S1.preimage (qy y)).incl n):=by
     rw[←e5,←e5];rfl
    have lG:Bijective ⇑((dP R (qy y) n).comp (dP R (S1.preimage (qy y)).incl n)):=qY.comp vg
    rw[←hc] at lG;exact(Function.Bijective.of_comp_iff' vh _).mp lG
   have te:∀y:I,∀n,Bijective
     ((e6 R (qy y) (f6 (dQ.{v} (d+1)) d)
      (f6 (dQ.{v} (d+1)) (d+1))).hM n):=fun y=>
    (fU R (qy y) (f6 (dQ.{v} (d+1)) d)
     (f6 (dQ.{v} (d+1)) (d+1)) (lR (dQ.{v} (d+1)))
     (ih (qy y) (i8 td (fy y)) (nu y))).1 (qW y)
   have rO:∀ (y:I) n {b:(dQ.{v} (d+1)).obj n},
     b ∈ (f6 (dQ.{v} (d+1)) (d+1)).mem n →
     (fy y).app n b ∈ (f6 B1 (d+1)).mem n:=fun y _ {b} _=>
    le_trans (B1.ezDeg_pullMono_le b.down.1 b.down.2 y.1) (B1.ezDeg_le y.1)
   have qU:∀ (y:I) n {b:(dQ.{v} (d+1)).obj n},
     b ∈ (f6 (dQ.{v} (d+1)) d).mem n ↔
     (fy y).app n b ∈ (f6 B1 d).mem n:=by
    intro y n b;have vj:=(fu (d+1) b).1;have CJ:B1.ezDeg ((fy y).app n b) ≤ d+1:=rO y n vj
    have CK:(dQ.{v} (d+1)).ezDeg b=d+1 ↔
      B1.ezDeg ((fy y).app n b)=d+1:=by
     rw[(fu (d+1) b).2]
     refine⟨fun hs=>(B1.ezDeg_eq_iff _).mpr ⟨y.1,b.down.1,b.down.2,hs,y.2,rfl⟩,fun ez=> ?_⟩
     by_contra rB;let img:Finset (Fin (d+2)):=aO.image b.down.1
     have fZ:0 < img.card:=Finset.card_pos.mpr ⟨b.down.1 0,bi _ (aP 0)⟩
     have en:img.card < d+2:=by
      refine lt_of_le_of_ne (by simpa using Finset.card_le_univ img) fun hc=>rB fun u=> ?_
      have vk:img=aO:=
       Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp[hc])
      rcases Finset.mem_image.mp (vk ▸ aP u) with⟨t,_,ht⟩
      exact⟨t,ht⟩
     let s:=img.card-1;let eo:Fin (s+1) ≃o img:=img.orderIsoOfFin (by omega)
     let ι:Fin (s+1) → Fin (d+2):=fun u=>(eo u).1;have hι:Monotone ι:=fun _ _ h=>eo.monotone h
     let π:Fin (n+1) → Fin (s+1):=fun t=>eo.symm ⟨b.down.1 t,bi _ (aP t)⟩
     have hπ:Monotone π:=fun _ _ h=>eo.symm.monotone (b.down.2 h)
     have yU:B1.pM b.down.1 b.down.2 y.1 =
       B1.pM π hπ (B1.pM ι hι y.1):=by
      rw[B1.pullMono_comp π hπ ι hι y.1];exact B1.pG _ _ (fun t=>by simp[ι,π]) y.1
     have vl:B1.ezDeg ((fy y).app n b) ≤ s:=by
      change B1.ezDeg (B1.pM b.down.1 b.down.2 y.1) ≤ s
      rw[yU];exact le_trans (B1.ezDeg_pullMono_le _ _ _) (B1.ezDeg_le _)
     omega
    change(dQ.{v} (d+1)).ezDeg b ≤ d ↔ B1.ezDeg ((fy y).app n b) ≤ d;omega
   have mf:∀n,Bijective (fun p:Σ y:I,dO (dQ.{v} (d+1)) (f6 _ d) (f6 _ (d+1)) n=>
     (⟨(fy p.1).app n p.2.1,rO p.1 n p.2.2.1,fun h=>p.2.2.2 ((qU p.1 n).mpr h)⟩ :
      dO B1 (f6 B1 d) (f6 B1 (d+1)) n)):=by
    intro n;refine⟨?_,?_⟩
    ·rintro⟨fz,fe,ip,vm⟩ ⟨fY,fs,kI,vn⟩ h
     have iY:Surjective fe.down.1:=((fu (d+1) fe).2).mp (by
      change(dQ.{v} (d+1)).ezDeg fe ≤ d+1 at ip
      change ¬((dQ.{v} (d+1)).ezDeg fe ≤ d) at vm;omega)
     have iZ:Surjective fs.down.1:=((fu (d+1) fs).2).mp (by
      change(dQ.{v} (d+1)).ezDeg fs ≤ d+1 at kI
      change ¬((dQ.{v} (d+1)).ezDeg fs ≤ d) at vn;omega)
     obtain⟨_,hy,hθ⟩:=B1.unique_ez fe.down.2 fs.down.2 iY iZ fz.2 fY.2 (congrArg bl h)
     have yV:fz=fY:=bk hy;subst yV
     exact Sigma.ext rfl (heq_of_eq (bk (congrArg dl (bk (funext fun t=>al (hθ t))))))
    ·rintro⟨x,CL,CM⟩
     have vl:B1.ezDeg x=d+1:=by
      change B1.ezDeg x ≤ d+1 at CL;change ¬(B1.ezDeg x ≤ d) at CM;omega
     rcases (B1.ezDeg_eq_iff x).mp vl with⟨y,θ,hθ,hs,m2,vo⟩
     let b:(dQ.{v} (d+1)).obj n:=⟨⟨θ,hθ⟩⟩
     have vp:(dQ.{v} (d+1)).ezDeg b=d+1:=
      ((fu (d+1) b).2).mpr hs
     exact⟨⟨⟨y,m2⟩,⟨b,le_of_eq vp,by change ¬(_ ≤ d);omega⟩⟩,bk vo⟩
   have yW:=fh R q1 (f6 B1 d) (f6 B1 (d+1))
    I Ey (fun _=>dQ.{v} (d+1)) qy
    (fun _=>f6 _ d) (fun _=>f6 _ (d+1)) fy gy
    (fun _ _ p=>p.2) rO qU mf
    (fun n=>⟨by
      rintro⟨fz,⟨⟨fe,tb⟩,gk⟩,vq,iY⟩ ⟨fY,⟨⟨fs,tc⟩,g4⟩,vr,iZ⟩ h;have he:tb=tc:=congrArg bl h;subst he
      have vs:(⟨fz,⟨fe,vq,iY⟩⟩ :
        Σ _:I,dO (dQ.{v} (d+1)) (f6 _ d) (f6 _ (d+1)) n) =
        ⟨fY,⟨fs,vr,iZ⟩⟩:=
       (mf n).1 (bk (gk.symm.trans g4))
      have hy:fz=fY:=congrArg Sigma.fst vs;subst hy
      have hb:fe=fs:=congrArg bl (eq_of_heq (Sigma.mk.inj vs).2)
      subst hb;rfl,
     by
      rintro⟨e,ht,hs⟩;obtain⟨⟨y,⟨b,yX,CN⟩⟩,hb⟩:=(mf n).2 ⟨q1.app n e,ht,hs⟩
      exact⟨⟨y,⟨⟨(b,e),(congrArg bl hb).symm⟩,yX,CN⟩⟩,rfl⟩⟩)
    te
   exact(fU R q1 (f6 B1 d) (f6 B1 (d+1)) (lR B1) (ih q1 td n3)).2 yW
 intro n
 have nv:∀ {K:SS0.{v}} (S:SubSS K),
   (∀k ≤ n+1,∀x:K.obj k,x ∈ S.mem k) → Bijective (dP R S.incl n):=by
  intro K S gd;refine⟨?_,?_⟩
  ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro c hc
   rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
   let z:(S.toSS K).obj n →₀ R:=z1;change dP R S.incl n ((ch R (S.toSS K)).mkH z hz)=0 at hc
   rw[dP,Ch.Hom.hY,Ch.mZ] at hc
   rcases hc with⟨w1,hw⟩
   let w:K.obj (n+1) →₀ R:=w1
   let vt:K.obj (n+1) → (S.toSS K).obj (n+1):=fun x=>⟨x,gd (n+1) le_rfl x⟩
   let wS:(S.toSS K).obj (n+1) →₀ R:=a3 R R vt w
   have yY:a3 R R (S.incl.app (n+1)) wS=w:=by
    dsimp only[wS];refine a6 w (by rw[map_zero,map_zero])
     (fun a b ha hb=>by rw[map_add,map_add,ha,hb])
     fun x r=>by rw[dI,dI];rfl
   exact((ch R (S.toSS K)).mZ z1 hz).mpr ⟨wS,
    a9 (f:=S.incl.app n) Subtype.val_injective (by
     exact((ea R S.incl).comm n wS).trans ((congrArg ((ch R K).d n) yY).trans hw))⟩
  ·intro c
   rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
   let z:K.obj n →₀ R:=z1;let zS:(S.toSS K).obj n →₀ R:=a3 R R (fun x=>⟨x,gd n (Nat.le_succ n) x⟩) z
   have vu:(ea R S.incl).f n zS=z1:=by
    dsimp only[zS];let vv:K.obj n → (S.toSS K).obj n:=fun x=>⟨x,gd n (Nat.le_succ n) x⟩
    change a3 R R (S.incl.app n) (a3 R R vv z)=z;refine a6 z (by rw[map_zero,map_zero])
     (fun a b ha hb=>by rw[map_add,map_add,ha,hb])
     fun x r=>by rw[dI,dI];rfl
   have yZ:zS ∈ (ch R (S.toSS K)).cy n:=by
    cases n with
    | zero=>trivial
    | succ m=>
     apply a9 (f:=S.incl.app m) Subtype.val_injective;exact((ea R S.incl).comm m zS).trans
      ((congrArg ((ch R K).d m) vu).trans (hz.trans (map_zero ((ea R S.incl).f m)).symm))
   exact⟨(ch R (S.toSS K)).mkH zS yZ,congrArg bA (bk vu)⟩
 let S:=f6 B (n+1);have vh:Bijective (dP R S.incl n):=nv S fun _ hk x=>le_trans (B.ezDeg_le x) hk
 have vg:Bijective (dP R (S.preimage q).incl n):=
  nv (S.preimage q) fun k hk e=>le_trans (B.ezDeg_le (q.app k e)) hk
 have hc:(dP R q n).comp (dP R (S.preimage q).incl n) =
   (dP R S.incl n).comp (dP R (SubSS.restrictHom q S) n):=by
  rw[←e5,←e5];rfl
 have hh:Bijective ⇑((dP R S.incl n).comp (dP R (SubSS.restrictHom q S) n)):=
  vh.comp (sk_ind (n+1) q hq mi n)
 rw[←hc] at hh;exact(Function.Bijective.of_comp_iff (dP R q n) vg).mp hh
def ju (m:ℕ) (K:SS0.{v}) (v:K.obj 0):Type v:={σ:K.obj (m+1) // ∀i:Fin (m+2),K.fc i σ=K.pt v m}
def gT (m:ℕ) (K:SS0.{v}) (v:K.obj 0):ju m K v:=⟨K.pt v (m+1),fun i=>K.fT v i⟩
def fC {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (σ τ:ju m K v):Prop:=
 ∃ω:K.obj (m+2),K.fc 0 ω=τ.1 ∧ K.fc 1 ω=σ.1 ∧ ∀i:Fin (m+3),2 ≤ i.1 → K.fc i ω=K.pt v (m+1)
lemma i3 {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (σ:ju m K v):fC σ σ:=
 ⟨K.dg 0 σ.1,K.face_degen_eq 0 σ.1,K.face_degen_succ 0 σ.1,fun i hi=>by
  rw[K.face_degen_of_gt i 0 (by change 0+1 < i.1;omega),σ.2,K.degen_pt]⟩
private lemma dW (m:ℕ):((2:Fin (m+3))).1=2:=by
 change 2 % (m+3)=2;exact Nat.mod_eq_of_lt (by omega)
private lemma fV (m:ℕ):((2:Fin (m+4))).1=2:=by
 change 2 % (m+4)=2;exact Nat.mod_eq_of_lt (by omega)
private lemma jg (m:ℕ):((3:Fin (m+4))).1=3:=by
 change 3 % (m+4)=3;exact Nat.mod_eq_of_lt (by omega)
lemma jp {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} {a b c:ju m K v}
  (fi:fC a b) (jX:fC a c):fC b c:=by
 rcases fi with⟨vw,CO,CP,CQ⟩
 rcases jX with⟨vx,CS,CT,CU⟩
 let u:{i:Fin (m+4) // i ≠ 0} → K.obj (m+2):=fun i=>
  if i.1.1=1 then vx else if i.1.1=2 then vw else K.pt v (m+2)
 have hu:K.IsHorn 0 u:=by
  intro r s hr hs jY;have _:r.1 < s.1:=jY;have _:r.1 ≠ 0:=Fin.val_ne_of_ne hr;dsimp only[u]
  by_cases lI:r.1=1
  ·rw[if_pos lI]
   by_cases jx:s.1=2
   ·rw[if_neg (by omega:s.1 ≠ 1),if_pos jx]
    rw[show(⟨r.1,by have:=s.2;omega⟩:Fin (m+3))=1 from al lI,
     show(⟨s.1-1,by have:=s.2;omega⟩:Fin (m+3))=1 from
      al (by change s.1-1=1;omega),CP,CT]
   ·rw[if_neg (by omega:s.1 ≠ 1),if_neg jx,K.fT,CU _ (by dsimp only;omega)]
  ·rw[if_neg lI,if_neg (by omega:s.1 ≠ 1),if_neg (by omega:s.1 ≠ 2),K.fT]
   by_cases lT:r.1=2
   ·rw[if_pos lT,CQ _ (by dsimp only;omega)]
   ·rw[if_neg lT,K.fT]
 obtain⟨W,hW⟩:=hK.fill 0 u hu
 refine⟨K.fc 0 W,?_,?_,fun i hi=> ?_⟩
 ·have kO:=K.fF 0 0 le_rfl W;rw[Fin.castSucc_zero,show(0:Fin (m+3)).succ=1 from rfl] at kO;rw[←kO]
  have h1:=hW 1 (fun e=>by cases congrArg Fin.val e)
  simp only[u,ar,↓reduceIte] at h1;rw[h1,CS]
 ·have n3:=K.fF 0 1 (aN 1) W
  rw[Fin.castSucc_zero,show(1:Fin (m+3)).succ=2 from al (fV m).symm] at n3;rw[←n3]
  have h2:=hW 2 (fun e=>by have:=congrArg Fin.val e;rw[fV,aq] at this;omega)
  simp only[u,fV,show(2:ℕ) ≠ 1 by omega,↓reduceIte] at h2;rw[h2,CO]
 ·have qe:=K.fF 0 i (aN i) W;rw[Fin.castSucc_zero] at qe;rw[←qe];have hw:=hW i.succ (aK i)
  simp only[u,ao,if_neg (show i.1+1 ≠ 1 by omega),
   if_neg (show i.1+1 ≠ 2 by omega)] at hw
  rw[hw,K.fT]
lemma gw {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} {a b:ju m K v} (h:fC a b):fC b a:=jp hK h (i3 a)
lemma lw {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} {a b c:ju m K v}
  (fi:fC a b) (mP:fC b c):fC a c:=
 jp hK (gw hK fi) mP
def ld {K:SS0.{v}} (hK:IsKan K) (m:ℕ) (v:K.obj 0):Setoid (ju m K v) where
 r:=fC
 iseqv:=⟨i3,gw hK,lw hK⟩
def h8 {K:SS0.{v}} (hK:IsKan K) (m:ℕ) (v:K.obj 0):Type v:=Quotient (ld hK m v)
def fk {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (a b c:ju m K v):Prop:=
 ∃ω:K.obj (m+2),K.fc 0 ω=b.1 ∧ K.fc 1 ω=c.1 ∧ K.fc 2 ω=a.1 ∧
  ∀i:Fin (m+3),3 ≤ i.1 → K.fc i ω=K.pt v (m+1)
private lemma eR {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (a:ju m K v)
  (i:Fin (m+3)) :
  K.fc i (K.dg 0 a.1)=if i.1 ≤ 1 then a.1 else K.pt v (m+1):=by
 by_cases h0:i.1=0
 ·rw[if_pos (by omega),show i=(0:Fin (m+2)).castSucc from al h0];exact K.face_degen_eq 0 a.1
 ·by_cases h1:i.1=1
  ·rw[if_pos (by omega),show i=(0:Fin (m+2)).succ from al h1];exact K.face_degen_succ 0 a.1
  ·rw[if_neg (by omega),K.face_degen_of_gt i 0 (by change 0+1 < i.1;omega),a.2,
    K.degen_pt]
private lemma ek {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (a:ju m K v)
  (i:Fin (m+3)) :
  K.fc i (K.dg 1 a.1)=if i.1=1 ∨ i.1=2 then a.1 else K.pt v (m+1):=by
 by_cases h0:i.1=0
 ·rw[if_neg (by omega),K.face_degen_of_lt i 1 (by change i.1 < 1;omega),a.2,K.degen_pt]
 ·by_cases h1:i.1=1
  ·rw[if_pos (Or.inl h1),show i=(1:Fin (m+2)).castSucc from al h1];exact K.face_degen_eq 1 a.1
  ·by_cases h2:i.1=2
   ·rw[if_pos (Or.inr h2),show i=(1:Fin (m+2)).succ from al h2];exact K.face_degen_succ 1 a.1
   ·rw[if_neg (by omega),K.face_degen_of_gt i 1 (by change 1+1 < i.1;omega),a.2,
     K.degen_pt]
private lemma iD {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0}
  (k:Fin (m+4)) (u0 u1 u2 u3:K.obj (m+2))
  (mj:∀r:Fin (m+4),r ≠ k → r.1 ≤ 3 → ∀j:Fin (m+3),3 ≤ j.1 →
   K.fc j (if r.1=0 then u0 else if r.1=1 then u1 else if r.1=2 then u2 else u3) =
    K.pt v (m+1))
  (z2:∀ (r s:Fin (m+4)),r ≠ k → s ≠ k → (jY:r.1 < s.1) → (nw:s.1 ≤ 3) →
   K.fc ⟨r.1,by have:=s.2;omega⟩
    (if s.1=0 then u0 else if s.1=1 then u1 else if s.1=2 then u2 else u3) =
   K.fc ⟨s.1-1,by have:=s.2;omega⟩
    (if r.1=0 then u0 else if r.1=1 then u1 else if r.1=2 then u2 else u3)) :
  ∃W:K.obj (m+3),∀i:Fin (m+4),i ≠ k → K.fc i W =
    if i.1=0 then u0 else if i.1=1 then u1 else if i.1=2 then u2
    else if i.1=3 then u3 else K.pt v (m+2):=by
 let u:{i:Fin (m+4) // i ≠ k} → K.obj (m+2):=fun i=>
  if i.1.1=0 then u0 else if i.1.1=1 then u1 else if i.1.1=2 then u2
  else if i.1.1=3 then u3 else K.pt v (m+2)
 have eq4:∀t:ℕ,t ≤ 3 → (if t=0 then u0 else if t=1 then u1 else if t=2 then u2
   else if t=3 then u3 else K.pt v (m+2)) =
   (if t=0 then u0 else if t=1 then u1 else if t=2 then u2 else u3):=by
  intro t ht;split_ifs <;> first|rfl|omega
 have hu:K.IsHorn k u:=by
  intro r s hr hs jY;have en:r.1 < s.1:=jY;dsimp only[u]
  by_cases nw:s.1 ≤ 3
  ·rw[eq4 s.1 nw,eq4 r.1 (by omega)];exact z2 r s hr hs en nw
  ·rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),K.fT]
   by_cases qf:r.1 ≤ 3
   ·rw[eq4 r.1 qf,mj r hr qf _ (by dsimp only;omega)]
   ·rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),K.fT]
 exact hK.fill k u hu
private lemma gq {m:ℕ} {K:SS0.{v}} {v:K.obj 0} {W:K.obj (m+3)}
  (k:Fin (m+4)) (u0 u1 u2 u3:K.obj (m+2))
  (hW:∀i:Fin (m+4),i ≠ k → K.fc i W =
   if i.1=0 then u0 else if i.1=1 then u1 else if i.1=2 then u2
   else if i.1=3 then u3 else K.pt v (m+2)) :
  (k.1=1 → K.fc 0 (K.fc k W)=K.fc 0 u0 ∧ K.fc 1 (K.fc k W)=K.fc 1 u2 ∧ K.fc 2 (K.fc k W)=K.fc 1 u3 ∧
   ∀i:Fin (m+3),3 ≤ i.1 → K.fc i (K.fc k W)=K.pt v (m+1)) ∧
  (k.1=2 → K.fc 0 (K.fc k W)=K.fc 1 u0 ∧ K.fc 1 (K.fc k W)=K.fc 1 u1 ∧ K.fc 2 (K.fc k W)=K.fc 2 u3 ∧
   ∀i:Fin (m+3),3 ≤ i.1 → K.fc i (K.fc k W)=K.pt v (m+1)):=by
 have rM:k.1 ≠ 0 → K.fc 0 W=u0:=fun h=>by
  simpa using hW 0 (fun e=>h (congrArg Fin.val e).symm)
 have ln:k.1 ≠ 1 → K.fc 1 W=u1:=fun h=>by
  simpa using hW 1 (fun e=>h (congrArg Fin.val e).symm)
 have vy:k.1 ≠ 2 → K.fc (2:Fin (m+4)) W=u2:=fun h=>by
  rw[hW 2 (fun e=>h (by rw[←e,fV])),fV];simp
 have Bg:k.1 ≠ 3 → K.fc (3:Fin (m+4)) W=u3:=fun h=>by
  rw[hW 3 (fun e=>h (by rw[←e,jg])),jg];simp
 have qd:∀i:Fin (m+3),3 ≤ i.1 → k.1 ≤ 2 → K.fc i.succ W=K.pt v (m+2):=
  fun i hi Bh=>by
   have:=hW i.succ (fun e=>by have:=congrArg Fin.val e;rw[ao] at this;omega)
   rw[this,ao,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]
 refine⟨fun o0=> ?_,fun iN=> ?_⟩
 ·have z3:k=(0:Fin (m+3)).succ:=al o0;have o1:k=(1:Fin (m+3)).castSucc:=al o0
  refine⟨?_,?_,?_,fun i hi=> ?_⟩
  ·rw[z3,K.fF 0 0 le_rfl W,Fin.castSucc_zero,rM (by omega)]
  ·rw[o1,←K.fF 1 1 le_rfl W,
    show(1:Fin (m+3)).succ=2 from al (fV m).symm,vy (by omega)]
  ·rw[o1,←K.fF 1 2 (aL.mpr (by rw[dW];norm_num)) W,
    show(2:Fin (m+3)).succ=3 from al (by rw[ao,dW,jg]),
    Bg (by omega)]
  ·rw[o1,←K.fF 1 i (aL.mpr (by change 1 ≤ i.1;omega)) W,
    qd i hi (by omega),K.fT]
 ·have o1:k=(1:Fin (m+3)).succ:=al iN
  have vz:k=(2:Fin (m+3)).castSucc:=
   al (by rw[ap,dW,iN])
  refine⟨?_,?_,?_,fun i hi=> ?_⟩
  ·rw[o1,K.fF 0 1 (Nat.zero_le _) W,Fin.castSucc_zero,rM (by omega)]
  ·rw[o1,K.fF 1 1 le_rfl W,
    show(1:Fin (m+3)).castSucc=1 from rfl,ln (by omega)]
  ·rw[vz,←K.fF 2 2 le_rfl W,
    show(2:Fin (m+3)).succ=3 from al (by rw[ao,dW,jg]),
    Bg (by omega)]
  ·rw[vz,←K.fF 2 i (aL.mpr (by rw[dW];omega)) W,
    qd i hi (by omega),K.fT]
lemma e4 {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} (a b:ju m K v) :∃c:ju m K v,fk a b c:=by
 let u:{i:Fin (m+3) // i ≠ 1} → K.obj (m+1):=fun i=>
  if i.1.1=0 then b.1 else if i.1.1=2 then a.1 else K.pt v (m+1)
 have hu:K.IsHorn 1 u:=fun _ _ _ _ _=>by
  dsimp only[u];split_ifs <;> simp only[a.2,b.2,K.fT]
 obtain⟨ω,hω⟩:=hK.fill 1 u hu
 have h0:K.fc 0 ω=b.1:=by simpa[u] using hω 0 (fun e=>by cases congrArg Fin.val e)
 have h2:K.fc 2 ω=a.1:=by
  have:=hω 2 (fun e=>by have:=congrArg Fin.val e;rw[dW,ar] at this;omega)
  dsimp only[u] at this;rwa[dW,if_neg (by omega)] at this
 have hr:∀i:Fin (m+3),3 ≤ i.1 → K.fc i ω=K.pt v (m+1):=fun i hi=>by
  rw[hω i (fun e=>by rw[e] at hi;change 3 ≤ 1 at hi;omega)]
  dsimp only[u];rw[if_neg (by omega),if_neg (by omega)]
 refine⟨⟨K.fc 1 ω,fun i=> ?_⟩,ω,h0,rfl,h2,hr⟩
 by_cases lo:i.1=0
 ·have:i=0:=al lo;subst this;have kO:=K.fF 0 0 le_rfl ω
  rw[Fin.castSucc_zero,show(0:Fin (m+2)).succ=1 from rfl] at kO;rw[kO,h0,b.2]
 ·rw[show(1:Fin (m+3))=(1:Fin (m+2)).castSucc from rfl,
   ←K.fF 1 i (aL.mpr (by change 1 ≤ i.1;omega)) ω]
  by_cases kk:i.1=1
  ·rw[show i.succ=2 from al (by rw[ao,kk,dW]),h2,a.2]
  ·rw[hr i.succ (by rw[ao];omega),K.fT]
lemma gI {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (a:ju m K v) :fk (gT m K v) a a:=
 ⟨K.dg 0 a.1,K.face_degen_eq 0 a.1,K.face_degen_succ 0 a.1,
  by rw[eR,dW,if_neg (by omega)];rfl,
  fun i hi=>by rw[eR,if_neg (by omega)]⟩
lemma fd {m:ℕ} {K:SS0.{v}} {v:K.obj 0} (a:ju m K v) :fk a (gT m K v) a:=
 ⟨K.dg 1 a.1,by rw[ek,aq,if_neg (by omega)];rfl,
  by rw[ek,ar,if_pos (Or.inl rfl)],
  by rw[ek,dW,if_pos (Or.inr rfl)],
  fun i hi=>by rw[ek,if_neg (by omega)]⟩
lemma fN {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} {a b c c1:ju m K v}
  (h1:fk a b c) (h2:fk a b c1):fC c c1:=by
 rcases h1 with⟨ω,h0,hc,ha,hr⟩
 rcases h2 with⟨ω1,CV,t0,n0,lI⟩
 have iN:((2:Fin (m+4))).1=2:=fV m;obtain⟨W,hW⟩:=iD hK 2 ω1 ω ω (K.dg 0 a.1)
  (fun r fB fL j hj=>by
   have:r.1 ≠ 2:=fun e=>fB (al (e.trans iN.symm))
   rcases (by omega:r.1=0 ∨ r.1=1 ∨ r.1=3) with h|h|h
   ·simp only[h,↓reduceIte];exact lI j hj
   ·simp only[h];exact hr j hj
   ·simp only[h,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte];rw[eR,
     if_neg (by omega)])
  (fun r s tf tg en fL=>by
   have:r.1 ≠ 2:=fun e=>tf (al (e.trans iN.symm));have:s.1 ≠ 2:=fun e=>tg (al (e.trans iN.symm))
   rcases (by omega:(r.1=0 ∧ s.1=1) ∨ (r.1=0 ∧ s.1=3) ∨ (r.1=1 ∧ s.1=3)) with
    ⟨er,es⟩|⟨er,es⟩|⟨er,es⟩
   ·simp only[er,es,show(1:ℕ)≠0 by omega,↓reduceIte];rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,h0,CV]
   ·simp only[er,es,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,show(0:Fin (m+3))=(0:Fin (m+2)).castSucc from
       rfl,K.face_degen_eq 0 a.1,n0]
   ·simp only[er,es,show(1:ℕ)≠0 by omega,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by
     omega,↓reduceIte]
    rw[show(⟨1,_⟩:Fin (m+3))=1 from al rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,show(1:Fin (m+3))=(0:Fin (m+2)).succ from rfl,
       K.face_degen_succ 0 a.1,ha])
 have hf:=(gq 2 ω1 ω ω (K.dg 0 a.1) hW).2 iN
 refine⟨K.fc 2 W,hf.1.trans t0,hf.2.1.trans hc,fun i hi=> ?_⟩
 by_cases vA:i.1=2
 ·rw[show i=2 from al (vA.trans (dW m).symm),hf.2.2.1,eR,
   dW,if_neg (by omega)]
 ·exact hf.2.2.2 i (by omega)
lemma gU {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0}
  {a b b1 c:ju m K v} (hm:fk a b c) (hb:fC b b1):fk a b1 c:=by
 rcases hm with⟨ω,h0,hc,ha,hr⟩
 rcases hb with⟨ωb,qZ,n1,Bi⟩
 obtain⟨W,hW⟩:=iD hK 1 ωb ωb ω (K.dg 1 a.1)
  (fun r fB fL j hj=>by
   have:r.1 ≠ 1:=Fin.val_ne_of_ne fB
   rcases (by omega:r.1=0 ∨ r.1=2 ∨ r.1=3) with h|h|h
   ·simp only[h,↓reduceIte];exact Bi j (by omega)
   ·simp only[h];exact hr j hj
   ·simp only[h,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte];rw[ek,
     if_neg (by omega)])
  (fun r s tf tg en fL=>by
   have:r.1 ≠ 1:=Fin.val_ne_of_ne tf;have:s.1 ≠ 1:=Fin.val_ne_of_ne tg
   rcases (by omega:(r.1=0 ∧ s.1=2) ∨ (r.1=0 ∧ s.1=3) ∨ (r.1=2 ∧ s.1=3)) with
    ⟨er,es⟩|⟨er,es⟩|⟨er,es⟩
   ·simp only[er,es,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨2-1,_⟩:Fin (m+3))=1 from al rfl,h0,n1]
   ·simp only[er,es,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,
     Bi 2 (by rw[dW]),ek,if_neg (by simp)]
   ·simp only[er,es,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by
     omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨2,_⟩:Fin (m+3))=2 from al (dW m).symm,ek,dW,if_pos (Or.inr rfl),ha])
 have hf:=(gq 1 ωb ωb ω (K.dg 1 a.1) hW).1 rfl
 exact⟨K.fc 1 W,hf.1.trans qZ,hf.2.1.trans hc,
  hf.2.2.1.trans (by rw[ek,ar,if_pos (Or.inl rfl)]),hf.2.2.2⟩
lemma g3 {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0}
  {a a1 b c:ju m K v} (hm:fk a b c) (ha:fC a a1):fk a1 b c:=by
 rcases hm with⟨ω,h0,hc,xz,hr⟩
 rcases gw hK ha with⟨ωa,n0,rF,Bj⟩
 obtain⟨W,hW⟩:=iD hK 1 ω ω (K.dg 0 c.1) ωa
  (fun r fB fL j hj=>by
   have:r.1 ≠ 1:=Fin.val_ne_of_ne fB
   rcases (by omega:r.1=0 ∨ r.1=2 ∨ r.1=3) with h|h|h
   ·simp only[h,↓reduceIte];exact hr j hj
   ·simp only[h,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,↓reduceIte];rw[eR,if_neg (by omega)]
   ·simp only[h];exact Bj j (by omega))
  (fun r s tf tg en fL=>by
   have:r.1 ≠ 1:=Fin.val_ne_of_ne tf;have:s.1 ≠ 1:=Fin.val_ne_of_ne tg
   rcases (by omega:(r.1=0 ∧ s.1=2) ∨ (r.1=0 ∧ s.1=3) ∨ (r.1=2 ∧ s.1=3)) with
    ⟨er,es⟩|⟨er,es⟩|⟨er,es⟩
   ·simp only[er,es,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨2-1,_⟩:Fin (m+3))=1 from al rfl,
     show(0:Fin (m+3))=(0:Fin (m+2)).castSucc from rfl,K.face_degen_eq 0 c.1,hc]
   ·simp only[er,es,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,n0,xz]
   ·simp only[er,es,show(2:ℕ)≠0 by omega,show(2:ℕ)≠1 by omega,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by
     omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨2,_⟩:Fin (m+3))=2 from al (dW m).symm,
     Bj 2 (by rw[dW]),eR,
     if_neg (by rw[dW];omega)])
 have hf:=(gq 1 ω ω (K.dg 0 c.1) ωa hW).1 rfl
 exact⟨K.fc 1 W,hf.1.trans h0,hf.2.1.trans (K.face_degen_succ 0 c.1),hf.2.2.1.trans rF,hf.2.2.2⟩
lemma gM {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} {a b c ab bc abc:ju m K v}
  (fi:fk a b ab) (mP:fk b c bc) (z4:fk ab c abc) :
  fk a bc abc:=by
 rcases fi with⟨ωab,z5,z6,z7,z8⟩
 rcases mP with⟨ωbc,z9,zc,zd,zg⟩
 rcases z4 with⟨ωabc,ui,t0,v5,CW⟩
 have iN:((2:Fin (m+4))).1=2:=fV m;obtain⟨W,hW⟩:=iD hK 2 ωbc ωabc ωabc ωab
  (fun r fB fL j hj=>by
   have:r.1 ≠ 2:=fun e=>fB (al (e.trans iN.symm))
   rcases (by omega:r.1=0 ∨ r.1=1 ∨ r.1=3) with h|h|h
   ·simp only[h,↓reduceIte];exact zg j hj
   ·simp only[h];exact CW j hj
   ·simp only[h];exact z8 j hj)
  (fun r s tf tg en fL=>by
   have:r.1 ≠ 2:=fun e=>tf (al (e.trans iN.symm));have:s.1 ≠ 2:=fun e=>tg (al (e.trans iN.symm))
   rcases (by omega:(r.1=0 ∧ s.1=1) ∨ (r.1=0 ∧ s.1=3) ∨ (r.1=1 ∧ s.1=3)) with
    ⟨er,es⟩|⟨er,es⟩|⟨er,es⟩
   ·simp only[er,es,show(1:ℕ)≠0 by omega,↓reduceIte];rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,z9,ui]
   ·simp only[er,es,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by omega,↓reduceIte]
    rw[show(⟨0,_⟩:Fin (m+3))=0 from rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,z5,zd]
   ·simp only[er,es,show(1:ℕ)≠0 by omega,show(3:ℕ)≠0 by omega,show(3:ℕ)≠1 by omega,show(3:ℕ)≠2 by
     omega,↓reduceIte]
    rw[show(⟨1,_⟩:Fin (m+3))=1 from al rfl,
     show(⟨3-1,_⟩:Fin (m+3))=2 from al (dW m).symm,z6,v5])
 have hf:=(gq 2 ωbc ωabc ωabc ωab hW).2 iN
 exact⟨K.fc 2 W,hf.1.trans zc,hf.2.1.trans t0,hf.2.2.1.trans z7,hf.2.2.2⟩
lemma el {m:ℕ} {K:SS0.{v}} (hK:IsKan K) {v:K.obj 0} (a:ju m K v) :
  ∃a1:ju m K v,fk a1 a (gT m K v):=by
 have iN:((2:Fin (m+3))).1=2:=dW m
 let u:{i:Fin (m+3) // i ≠ 2} → K.obj (m+1):=fun i=>
  if i.1.1=0 then a.1 else K.pt v (m+1)
 have hu:K.IsHorn 2 u:=fun _ _ _ _ _=>by
  dsimp only[u];split_ifs <;> simp only[a.2,K.fT]
 obtain⟨ω,hω⟩:=hK.fill 2 u hu
 have h0:K.fc 0 ω=a.1:=by
  simpa[u] using hω 0 (fun e=>by have:=congrArg Fin.val e;rw[iN,aq] at this;omega)
 have h1:K.fc 1 ω=K.pt v (m+1):=by
  simpa[u] using hω 1 (fun e=>by have:=congrArg Fin.val e;rw[iN,ar] at this;omega)
 have hr:∀i:Fin (m+3),3 ≤ i.1 → K.fc i ω=K.pt v (m+1):=fun i hi=>by
  rw[hω i (fun e=>by rw[e,iN] at hi;omega)];dsimp only[u];rw[if_neg (by omega)]
 refine⟨⟨K.fc 2 ω,fun i=> ?_⟩,ω,h0,h1,rfl,hr⟩;have Bl:(2:Fin (m+3))=(1:Fin (m+2)).succ:=al iN
 by_cases lo:i.1=0
 ·rw[show i=0 from al lo,Bl,K.fF 0 1 (Nat.zero_le _) ω,Fin.castSucc_zero,
   h0,a.2]
 ·by_cases kk:i.1=1
  ·rw[show i=1 from al kk,Bl,K.fF 1 1 le_rfl ω,
    show(1:Fin (m+2)).castSucc=1 from rfl,h1,K.fT]
  ·have Bm:(⟨2,by have:=i.2;omega⟩:Fin (m+2)).castSucc=(2:Fin (m+3)):=
    al iN.symm
   rw[←Bm,←K.fF ⟨2,by have:=i.2;omega⟩ i
    (aL.mpr (by dsimp only;omega)) ω,
    hr i.succ (by rw[ao];omega),K.fT]
def ep {K:SS0.{v}} (hK:IsKan K) {m:ℕ} {v:K.obj 0} (a:ju m K v):h8 hK m v:=Quotient.mk (ld hK m v) a
noncomputable instance instGroupSPi {K:SS0.{v}} (hK:IsKan K) (m:ℕ) (v:K.obj 0) :
  Group (h8 hK m v):=by
 let mul:h8 hK m v → h8 hK m v → h8 hK m v:=Quotient.lift₂ (fun a b=>ep hK (e4 hK a b).choose)
   (fun k0 fe h9 fs ha hb=>d8 (fN hK (gU hK (g3 hK (e4 hK k0 fe).choose_spec ha) hb)
    (e4 hK h9 fs).choose_spec))
 have ku:∀ {a b c:ju m K v},fk a b c → mul (ep hK a) (ep hK b)=ep hK c:=
  fun h=>d8 (fN hK (e4 hK _ _).choose_spec h)
 let inv:h8 hK m v → h8 hK m v:=Quotient.lift (fun a=>ep hK (el hK a).choose)
   (fun k0 h9 ha=>by
    have p9:fk (el hK k0).choose h9 (gT m K v):=gU hK (el hK k0).choose_spec ha
    have vB:fk (el hK h9).choose h9 (gT m K v):=(el hK h9).choose_spec
    have hj:=(el hK (el hK h9).choose).choose_spec;have uj:fC _ h9:=fN hK (fd _)
     (gM hK hj vB (gI h9))
    have h1:=gM hK p9 (g3 hK hj uj) (gI _)
    exact d8 (fN hK (fd _) h1))
 exact
  {mul:=mul
   one:=ep hK (gT m K v)
   inv:=inv
   mul_assoc:=fun x y z=>Quotient.inductionOn₃ x y z fun a b c=>(ku (gM hK (e4 hK a b).choose_spec
     (e4 hK b c).choose_spec (e4 hK _ c).choose_spec)).symm
   one_mul:=fun x=>Quotient.inductionOn x fun a=>ku (gI a)
   mul_one:=fun x=>Quotient.inductionOn x fun a=>ku (fd a)
   inv_mul_cancel:=fun x=>Quotient.inductionOn x fun a=>ku (el hK a).choose_spec}
lemma gr {K:SS0.{v}} (hK:IsKan K) {m:ℕ} {v:K.obj 0} (a b c:ju m K v) :
  ep hK a*ep hK b=ep hK c ↔ fk a b c:=
 ⟨fun h=>gM hK (e4 hK a b).choose_spec (fd b) (g3 hK (fd c) (gw hK (d9 h))),
 fun h=>d8 (fN hK (e4 hK a b).choose_spec h)⟩
lemma eK {K:SS0.{v}} (hK:IsKan K) {m:ℕ} {v:K.obj 0} (a:ju m K v) :
  ep hK a=1 ↔ fC a (gT m K v):=Quotient.eq
noncomputable def ok {K L:SS0.{v}} (f:SSHom K L) (hK:IsKan K) (hL:IsKan L)
  (m:ℕ) (v:K.obj 0):h8 hK m v →* h8 hL m (f.app 0 v) where
 toFun:=Quotient.lift
  (fun a=>ep hL ⟨f.app (m+1) a.1,fun i=>by rw[←f.map_face,a.2,f.map_pt]⟩)
  (fun _ _ ⟨ω,h0,h1,hr⟩=>d8
   ⟨f.app (m+2) ω,by rw[←f.map_face,h0],by rw[←f.map_face,h1],
    fun i hi=>by rw[←f.map_face,hr i hi,f.map_pt]⟩)
 map_one':=congrArg (ep hL) (bk (f.map_pt v (m+1)))
 map_mul' x y:=Quotient.inductionOn₂ x y fun a b=>by
  rcases (e4 hK a b).choose_spec with⟨ω,h0,h1,h2,hr⟩
  exact((gr hL _ _ _).mpr
   ⟨f.app (m+2) ω,by rw[←f.map_face,h0],by rw[←f.map_face,h1],
    by rw[←f.map_face,h2],fun i hi=>by rw[←f.map_face,hr i hi,f.map_pt]⟩).symm
def fl (r:ℕ) (K:SS0.{v}) (v:K.obj 0):SubSS K where
 mem n:={x|∀q < r,∀ (α:Fin (q+1) → Fin (n+1)) (hα:Monotone α),
  K.pM α hα x=K.pt v q}
 face_mem {_} i {x} hx q hq α hα:=by
  rw[←K.pullMono_face i x,K.pullMono_comp α hα];exact hx q hq _ _
 degen_mem {_} j {x} hx q hq α hα:=by
  rw[←K.pullMono_degen j x,K.pullMono_comp α hα];exact hx q hq _ _
lemma eu (r:ℕ) (K:SS0.{v}) (v:K.obj 0) (n:ℕ) :K.pt v n ∈ (fl r K v).mem n:=fun q _ α hα=>by
 have hz:∀k (θ:Fin (k+1) → Fin 1) (hθ:Monotone θ),K.pM θ hθ v=K.pt v k:=
  fun _ _ _=>by simp only[pM]
 rw[←hz n (fun _=>0) monotone_const,K.pullMono_comp α hα,hz q]
def k9 (r:ℕ) (K:SS0.{v}) (v:K.obj 0):((fl r K v).toSS K).obj 0:=⟨v,eu r K v 0⟩
lemma gN (r:ℕ) (K:SS0.{v}) (v:K.obj 0) (n:ℕ) :
  ((fl r K v).toSS K).pt (k9 r K v) n=⟨K.pt v n,eu r K v n⟩:=by
 induction n with
 | zero=>rfl
 | succ k ih=>
  apply bk;change K.dg 0 (((fl r K v).toSS K).pt (k9 r K v) k).1=K.dg 0 (K.pt v k);rw[ih]
lemma fG (r:ℕ) (K:SS0.{v}) (v:K.obj 0) {q:ℕ} (hq:q < r) (x:((fl r K v).toSS K).obj q) :
  x=((fl r K v).toSS K).pt (k9 r K v) q:=by
 rw[gN];apply bk;have:=x.2 q hq _root_.id monotone_id;rwa[K.pullMono_id] at this
lemma eh {a b:ℕ} (fi:a < b) (α:Fin (a+1) → Fin (b+1)) :∃i:Fin (b+1),∀t,α t ≠ i:=by
 classical
 have hc:(aO.image α).card < (aO:Finset (Fin (b+1))).card:=by
  have h1:(aO.image α).card ≤ a+1:=by
   simpa using Finset.card_image_le (f:=α) (s:=aO)
  simp only[b4,Fintype.card_fin];omega
 obtain⟨i,_,hi⟩:=Finset.exists_mem_notMem_of_card_lt_card hc
 exact⟨i,fun t ht=>hi (ht ▸ bi α (aP t))⟩
lemma fm (r:ℕ) {K:SS0.{v}} (hK:IsKan K) (v:K.obj 0) :IsKan ((fl r K v).toSS K):=by
 intro n k u _ hu _
 by_cases en:n < r
 ·refine⟨⟨K.pt v (n+1),eu r K v (n+1)⟩,fun i hi=> ?_,rfl⟩;rw[fG r K v en (u ⟨i,hi⟩),gN]
  exact bk (K.fT v i)
 ·have CX:K.IsHorn k (fun i=>(u i).1):=by
   cases n with
   | zero=>trivial
   | succ _=>intro a b ha hb fi;exact congrArg bl (hu a b ha hb fi)
  obtain⟨x,hx⟩:=hK.fill k (fun i=>(u i).1) CX
  have vC:x ∈ (fl r K v).mem (n+1):=by
   intro q hq α hα
   classical
   let img:Finset (Fin (n+2)):=(aO.image α) ∪ {k}
   have io:img.card < (aO:Finset (Fin (n+2))).card:=by
    have h1:(aO.image α).card ≤ q+1:=by
     simpa using Finset.card_image_le (f:=α) (s:=aO)
    have h2:img.card ≤ (aO.image α).card+1:=
     le_trans (Finset.card_union_le _ _) (by simp)
    simp only[b4,Fintype.card_fin];omega
   obtain⟨i,_,xA⟩:=Finset.exists_mem_notMem_of_card_lt_card io
   simp only[img,Finset.mem_union,Finset.mem_image,aP,true_and,bh,not_or,not_exists] at xA
   obtain⟨α1,j6,hf⟩:=ed hα xA.1
   rw[K.pG hα ((sAboveMono i).comp j6) hf,K.pullMono_face_right α1 j6 i,hx i xA.2]
   exact(u ⟨i,xA.2⟩).2 q hq α1 j6
  exact⟨⟨x,vC⟩,fun i hi=>bk (hx i hi),rfl⟩
noncomputable def iU (r:ℕ) {K:SS0.{v}} (hK:IsKan K) (v:K.obj 0) {m:ℕ} (zh:r ≤ m+1) :
  h8 (fm r hK v) m (k9 r K v) ≃* h8 hK m v:=by
 refine MulEquiv.ofBijective (ok (fl r K v).incl (fm r hK v) hK m (k9 r K v)) ⟨?_,?_⟩
 ·intro x y h;refine Quotient.inductionOn₂ x y (fun a b fi=> ?_) h
  rcases d9 fi with⟨ω,h0,h1,nx⟩
  have hω:ω ∈ (fl r K v).mem (m+2):=fun q hq α hα=>by
   obtain⟨i,hi⟩:=eh (show q < m+2 by omega) α;obtain⟨α1,j6,hf⟩:=ed hα hi
   rw[K.pG hα ((sAboveMono i).comp j6) hf,K.pullMono_face_right α1 j6 i]
   by_cases lo:i.1=0
   ·rw[show i=0 from al lo,h0];exact b.1.2 q hq α1 j6
   ·by_cases kk:i.1=1
    ·rw[show i=1 from al kk,h1];exact a.1.2 q hq α1 j6
    ·rw[nx i (by omega)];exact eu r K v (m+1) q hq α1 j6
  exact d8 ⟨⟨ω,hω⟩,bk h0,bk h1,fun i hi=>(bk (nx i hi)).trans (gN r K v (m+1)).symm⟩
 ·intro y;refine Quotient.inductionOn y fun a=> ?_
  have ha:a.1 ∈ (fl r K v).mem (m+1):=fun q hq α hα=>by
   obtain⟨i,hi⟩:=eh (show q < m+1 by omega) α;obtain⟨α1,j6,hf⟩:=ed hα hi
   rw[K.pG hα ((sAboveMono i).comp j6) hf,K.pullMono_face_right α1 j6 i,a.2 i]
   exact eu r K v m q hq α1 j6
  exact⟨ep _ ⟨⟨a.1,ha⟩,fun i=>bk (by rw[gN];exact a.2 i)⟩,rfl⟩
lemma eM (R:Type) [CR R] {K:SS0.{v}} (hK:IsKan K) (v:K.obj 0) (r:ℕ)
  (dN:∀q < r,∀x:K.obj q,x=K.pt v q)
  (kP:match r with
   | 0=>∀x:K.obj 0,∃e:K.obj 1,K.fc 0 e=x ∧ K.fc 1 e=v
   | m+1=>Ss (h8 hK m v)) :
  ∀n,Bijective (dP R (fl (r+1) K v).incl n):=by
 classical
 let S:=fl (r+1) K v
 have vD:∀x:K.obj r,∃ω:K.obj (r+1),
   K.fc 0 ω=x ∧ ∀i:Fin (r+2),1 ≤ i.1 → K.fc i ω=K.pt v r:=by
  intro x
  by_cases hx:x ∈ S.mem r
  ·have CY:x=K.pt v r:=by
    have:=hx r (Nat.lt_succ_self r) _root_.id monotone_id;rwa[K.pullMono_id] at this
   exact⟨K.dg 0 x,K.face_degen_eq 0 x,fun i _=>by rw[CY,K.degen_pt,K.fT]⟩
  ·cases r with
   | zero=>
    obtain⟨e,zi,nV⟩:=kP x
    exact⟨e,zi,fun i hi=>by
     rw[show i=1 from al (by have:=i.2;change i.1=1;omega)];exact nV⟩
   | succ m=>
    have _:Ss (h8 hK m v):=kP;let σ:ju m K v:=⟨x,fun i=>dN m (Nat.lt_succ_self m) (K.fc i x)⟩
    rcases d9 (du (ep hK (gT m K v)) (ep hK σ)) with
     ⟨ω,h0,h1,zj⟩
    exact⟨ω,h0,fun i hi=>by
     by_cases kk:i.1=1
     ·rw[show i=1 from al kk];exact h1
     ·exact zj i (by omega)⟩
 choose ωBase kv using vD
 let jl:Fin (r+1) → K.obj r → K.obj (r+1):=fun j x=>
  if x ∈ S.mem r then K.dg j x else if j.1=0 then ωBase x else K.pt v (r+1)
 have ml:∀j x,x ∈ S.mem r → jl j x=K.dg j x:=fun _ _ hx=>if_pos hx
 have pa:∀x,K.fc 0 (jl 0 x)=x:=fun x=>by
  dsimp only[jl]
  by_cases hx:x ∈ S.mem r
  ·rw[if_pos hx];exact K.face_degen_eq 0 x
  ·rw[if_neg hx,if_pos (@aq (r+1) _)];exact(kv x).1
 have mm:∀ (j:Fin r) x,
   K.fc j.succ.castSucc (jl j.succ x)=K.fc j.succ.castSucc (jl j.castSucc x):=by
  intro j x;dsimp only[jl]
  by_cases hx:x ∈ S.mem r
  ·simp only[if_pos hx];have qI:j.castSucc.succ=j.succ.castSucc:=al rfl
   rw[K.face_degen_eq j.succ x,←qI,K.face_degen_succ j.castSucc x]
  ·simp only[if_neg hx,ao,show j.1+1 ≠ 0 by omega,↓reduceIte,K.fT]
   split_ifs
   ·exact((kv x).2 j.succ.castSucc (by simp)).symm
   ·exact(K.fT v _).symm
 have lp:∀x,K.fc (an (r+1)) (jl (an r) x)=K.pt v r:=by
  intro x;dsimp only[jl]
  by_cases hx:x ∈ S.mem r
  ·rw[if_pos hx,show an (r+1)=(an r).succ from al rfl,K.face_degen_succ]
   have:=hx r (Nat.lt_succ_self r) _root_.id monotone_id;rwa[K.pullMono_id] at this
  ·rw[if_neg hx];split_ifs
   ·exact(kv x).2 (an (r+1)) (by simp)
   ·exact K.fT v _
 have kw:∀ {m:ℕ} (hr:r=m+1) (i:Fin (r+2)) (j:Fin (r+1)),
   (eL:i.1 < j.1) → ∀x:K.obj r,K.fc i (jl j x)=K.pt v r:=by
  intro m hr i j eL x;subst hr;dsimp only[jl]
  split_ifs
  ·rw[K.face_degen_of_lt i j eL x,dN m (Nat.lt_succ_self m) (K.fc _ x),K.degen_pt]
  ·omega
  ·exact K.fT v i
 have kx:∀ {m:ℕ} (hr:r=m+1) (i:Fin (r+2)) (j:Fin (r+1)),
   (eL:j.1+1 < i.1) → ∀x:K.obj r,K.fc i (jl j x)=K.pt v r:=by
  intro m hr i j eL x;subst hr;dsimp only[jl]
  split_ifs
  ·rw[K.face_degen_of_gt i j eL x,dN m (Nat.lt_succ_self m) (K.fc _ x),K.degen_pt]
  ·exact(kv x).2 i (by omega)
  ·exact K.fT v i
 let PkgK (n:ℕ) (hp:Fin (n+1) → K.obj n → K.obj (n+1)):={h:Fin (n+2) → K.obj (n+1) → K.obj (n+2) //
   (∀j x,x ∈ S.mem (n+1) → h j x=K.dg j x) ∧
   (∀x,K.fc 0 (h 0 x)=x) ∧
   (∀ (j:Fin (n+1)) x,K.fc j.succ.castSucc (h j.succ x)=K.fc j.succ.castSucc (h j.castSucc x)) ∧
   (∀ (i:Fin (n+3)) (j:Fin (n+2)),(eL:i.1 < j.1) → ∀x:K.obj (n+1),K.fc i (h j x) =
     hp ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x)) ∧
   (∀ (i:Fin (n+3)) (j:Fin (n+2)),(eL:j.1+1 < i.1) → ∀x:K.obj (n+1),K.fc i (h j x) =
     hp ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x))}
 have liftStep:∀ (n:ℕ) (hp:Fin (n+1) → K.obj n → K.obj (n+1)),(∀j x,x ∈ S.mem n → hp j x=K.dg j x) →
   (∀x,K.fc 0 (hp 0 x)=x) →
   (∀ (j:Fin n) x,K.fc j.succ.castSucc (hp j.succ x)=K.fc j.succ.castSucc (hp j.castSucc x)) →
   (∀ (a:Fin (n+2)) (b:Fin (n+1)),a.1 < b.1 → ∀ (c:Fin (n+2)),(sE:c.1 ≤ b.1) → (jX:a.1 < c.1) →
     ∀x:K.obj (n+1),
      K.fc ⟨a.1,by have:=c.2;omega⟩ (hp b (K.fc c x)) =
       K.fc ⟨c.1-1,by have:=c.2;omega⟩ (hp b (K.fc a x))) →
   (∀ (a:Fin (n+2)) (c:Fin (n+3)) (b:Fin (n+1)),(fi:a.1 < b.1) → (mP:b.1+1 < c.1) → ∀x:K.obj (n+1),
     K.fc ⟨a.1,by have:=c.2;omega⟩
      (hp b (K.fc ⟨c.1-1,by have:=c.2;omega⟩ x)) =
     K.fc ⟨c.1-1,by have:=c.2;omega⟩
      (hp ⟨b.1-1,by have:=b.2;omega⟩ (K.fc a x))) →
   (∀ (a c:Fin (n+3)) (b:Fin (n+1)),(nZ:b.1+1 < a.1) → (jX:a.1 < c.1) → ∀x:K.obj (n+1),
     K.fc ⟨a.1,by have:=c.2;omega⟩
      (hp b (K.fc ⟨c.1-1,by have:=c.2;omega⟩ x)) =
     K.fc ⟨c.1-1,by have:=c.2;omega⟩
      (hp b (K.fc ⟨a.1-1,by have:=a.2;omega⟩ x))) →
   PkgK n hp:=by
  intro n hp kN ow md oY oZ p0
  have perX:∀ (x:K.obj (n+1)) (k:ℕ),k ≤ n+1 → ∃f:Fin (n+2) → K.obj (n+2),
     (∀j:Fin (n+2),j.1 ≤ k → (x ∈ S.mem (n+1) → f j=K.dg j x) ∧ (j.1=0 → K.fc 0 (f j)=x) ∧
      (∀ (i:Fin (n+3)) (eL:i.1 < j.1),K.fc i (f j) =
        hp ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x)) ∧
      (∀ (i:Fin (n+3)) (eL:j.1+1 < i.1),K.fc i (f j) =
        hp ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x))) ∧
     (∀j:Fin (n+1),j.1+1 ≤ k →
      K.fc j.succ.castSucc (f j.succ)=K.fc j.succ.castSucc (f j.castSucc)):=by
   intro x k;induction k with
   | zero=>
    intro _
    by_cases hx:x ∈ S.mem (n+1)
    ·exact⟨fun j=>K.dg j x,fun j _=>
      ⟨fun _=>rfl,
      fun h0=>by rw[show j=0 from al h0];exact K.face_degen_eq 0 x,
      fun _ hi=>by omega,
      fun i hi=>by rw[K.face_degen_of_gt i j hi x,kN _ _ (S.face_mem _ hx)]⟩,
      fun _ h=>by omega⟩
    ·let j0:Fin (n+2):=0
     obtain⟨w0,rM⟩:=hK.fill j0.succ _ (gp K n j0 x hp ow md
      (fun a b h1 c h2 h3=>oY a b h1 c h2 h3 x)
      (fun a c b h1 h2=>oZ a c b h1 h2 x)
      (fun a c b h1 h2=>p0 a c b h1 h2 x) (K.dg 0 x) (Or.inl rfl))
     refine⟨fun _=>w0,fun j hj=> ?_,fun _ h=>by omega⟩
     have:j=0:=al (by change j.1=0;omega);subst this
     refine⟨fun h=>absurd h hx,
      fun _=>rM 0 (fun c=>absurd (congrArg Fin.val c) (by norm_num)),
      fun i hi=>by change i.1 < 0 at hi;omega,fun i hi=> ?_⟩
     have fB:i ≠ j0.succ:=fun c=>by rw[c] at hi;simp[j0] at hi
     have h1:¬(i.1 < 0):=by omega
     have h2:i.1 ≠ 0:=by change 0+1 < i.1 at hi;omega
     have t3:j0.1=0:=rfl;have qd:=rM i fB;have v9:¬(i.1 < j0.1):=h1;have va:i.1 ≠ j0.1:=h2
     dsimp only at qd;rw[dif_neg v9,dif_neg va] at qd;exact qd
   | succ k ih=>
    intro hk;obtain⟨f0,kO,me⟩:=ih (by omega)
    by_cases hx:x ∈ S.mem (n+1)
    ·exact⟨fun j=>K.dg j x,fun j _=>
      ⟨fun _=>rfl,
      fun h0=>by rw[show j=0 from al h0];exact K.face_degen_eq 0 x,
      fun i hi=>by rw[K.face_degen_of_lt i j hi x,kN _ _ (S.face_mem _ hx)],
      fun i hi=>by rw[K.face_degen_of_gt i j hi x,kN _ _ (S.face_mem _ hx)]⟩,
      fun j _=>by
       have qI:j.castSucc.succ=j.succ.castSucc:=al rfl
       rw[K.face_degen_eq j.succ x,←qI,K.face_degen_succ j.castSucc x]⟩
    ·let jk:Fin (n+2):=⟨k+1,by omega⟩;let i4:Fin (n+2):=⟨k,by omega⟩;have iM:=kO i4 le_rfl
     obtain⟨wk,t4⟩:=hK.fill jk.succ _ (gp K n jk x hp ow md
      (fun a b h1 c h2 h3=>oY a b h1 c h2 h3 x)
      (fun a c b h1 h2=>oZ a c b h1 h2 x)
      (fun a c b h1 h2=>p0 a c b h1 h2 x) (f0 i4)
      (Or.inr fun i=>
       ⟨fun hi=>iM.2.2.1 i (by change i.1 < k;dsimp only[jk] at hi;omega),
       fun hi=>iM.2.2.2 i (by change k+1 < i.1;dsimp only[jk] at hi;omega),
       fun o0 lo=>by
        rw[show i=0 from al lo]
        exact iM.2.1 (show i4.1=0 by change k+1=1 at o0;change k=0;omega),
       fun iN lH=>by
        let jm:Fin (n+1):=⟨k-1,by dsimp only[jk] at iN;omega⟩
        have ha:=me jm (by dsimp only[jk] at iN;change k-1+1 ≤ k;omega)
        have yJ:jm.succ=i4:=
         al (by change 2 ≤ k+1 at iN;change k-1+1=k;omega)
        have qn:jm.succ.castSucc=i:=
         al (by change 2 ≤ k+1 at iN;change i.1=k+1-1 at lH;change k-1+1=i.1;omega)
        have n0:K.fc i (f0 i4)=K.fc i (f0 jm.castSucc):=by
         rw[←yJ,←qn];exact ha
        rw[n0];have sW:=K.fF ⟨k,by omega⟩ ⟨k,by omega⟩ le_rfl (f0 jm.castSucc)
        have m8:i=(⟨k,by omega⟩:Fin (n+2)).castSucc:=
         al (by dsimp only[jk] at lH;change i.1=k;omega)
        exact(congrArg (fun t=>K.fc ⟨k,by omega⟩ (K.fc t (f0 jm.castSucc))) m8).trans
         (sW.symm.trans (by
          rw[(kO jm.castSucc (by change k-1 ≤ k;omega)).2.2.2
           (⟨k,by omega⟩:Fin (n+2)).succ
           (by dsimp only[jk] at iN;change k-1+1 < k+1;omega)]
          congr 1))⟩))
     let f1:Fin (n+2) → K.obj (n+2):=fun j=>if j=jk then wk else f0 j
     refine⟨f1,fun j hj=> ?_,fun j hj=> ?_⟩
     ·by_cases oh:j=jk
      ·subst oh;simp only[f1,↓reduceIte]
       refine⟨fun h=>absurd h hx,fun h0=>by dsimp only[jk] at h0;omega,
        fun i hi=> ?_,fun i hi=> ?_⟩
       ·simpa only[dif_pos hi] using t4 i (fun c=>by
         rw[c] at hi;exact absurd hi (by change ¬(k+2 < k+1);omega))
       ·have t5:¬(i.1 < jk.1):=by omega
        have yM:i.1 ≠ jk.1:=by omega
        simpa only[dif_neg t5,dif_neg yM] using
         t4 i (fun c=>by rw[c] at hi;exact lt_irrefl _ hi)
      ·simp only[f1,if_neg oh];exact kO j (by have:j.1 ≠ k+1:=fun e=>oh (al e);omega)
     ·by_cases vb:j.1=k
      ·have og:j.succ=jk:=al (by change j.1+1=k+1;omega)
       have yN:j.castSucc ≠ jk:=fun c=>by
        have:=congrArg Fin.val c;change j.1=k+1 at this;omega
       have t6:f1 j.succ=wk:=if_pos og
       have t7:f1 j.castSucc=f0 i4:=(if_neg yN).trans (congrArg f0 (al vb))
       have t8:j.succ.castSucc=jk.castSucc:=congrArg am og;rw[t6,t7,t8]
       have ln:=t4 jk.castSucc (fun c=>by
        have:=congrArg Fin.val c;change k+1=k+2 at this;omega)
       have t5:¬(jk.castSucc.1 < jk.1):=lt_irrefl _;have oC:jk.castSucc.1=jk.1:=rfl
       have yO:jk.1 ≠ 0:=by change k+1 ≠ 0;omega
       dsimp only at ln;rw[dif_neg t5,dif_pos oC,if_neg yO] at ln;exact ln
      ·simp only[f1,if_neg (fun c:j.succ=jk=>vb (by
        have:=congrArg Fin.val c;change j.1+1=k+1 at this;omega)),
        if_neg (fun c:j.castSucc=jk=>by
        have:=congrArg Fin.val c;change j.1=k+1 at this;omega)]
       exact me j (by omega)
  let fn:=fun x=>(perX x (n+1) le_rfl).choose;have ib:=fun x=>(perX x (n+1) le_rfl).choose_spec
  exact⟨fun j x=>fn x j,fun j x hx=>((ib x).1 j (Nat.le_of_lt_succ j.2)).1 hx,
   fun x=>((ib x).1 0 (Nat.zero_le _)).2.1 rfl,
   fun j x=>(ib x).2 j j.2,
   fun i j eL x=>((ib x).1 j (Nat.le_of_lt_succ j.2)).2.2.1 i eL,
   fun i j eL x=>((ib x).1 j (Nat.le_of_lt_succ j.2)).2.2.2 i eL⟩
 let f4:∀d:ℕ,Σ' hp:Fin (r+d+1) → K.obj (r+d) → K.obj (r+d+1),
   PkgK (r+d) hp:=
  Nat.rec
   ⟨jl,liftStep r jl ml pa mm
    (fun a b fi c sE jX _=>by
     have _:a.1 < c.1:=jX
     rcases Nat.eq_zero_or_pos r with o2|vE
     ·subst o2;exact absurd fi (by rw[Fin.eq_zero b];exact Nat.not_lt_zero _)
     ·obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vE)
      rw[kw hm ⟨a.1,_⟩ b fi,
       kw hm ⟨c.1-1,_⟩ b (by change c.1-1 < b.1;omega)])
    (fun a c b fi mP x=>by
     rcases Nat.eq_zero_or_pos r with o2|vE
     ·subst o2;exact absurd fi (by rw[Fin.eq_zero b];exact Nat.not_lt_zero _)
     ·obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vE)
      rw[kw hm ⟨a.1,_⟩ b fi,
       kx hm ⟨c.1-1,_⟩ ⟨b.1-1,_⟩ (by dsimp only;omega)])
    (fun a c b nZ jX x=>by
     rcases Nat.eq_zero_or_pos r with o2|vE
     ·subst o2;have:=a.2;have:=c.2;omega
     ·obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vE)
      rw[kx hm ⟨a.1,_⟩ b (by dsimp only;omega),
       kx hm ⟨c.1-1,_⟩ b (by dsimp only;omega)])⟩
   fun d bd=>
   let hp:=bd.snd.val;let kt:=bd.snd.property
   ⟨hp,liftStep (r+d+1) hp kt.1 kt.2.1 kt.2.2.1
    (fun a b fi c sE jX x=>by
     have t9:a.1 < c.1:=jX
     rw[kt.2.2.2.1 ⟨a.1,_⟩ b fi,
      kt.2.2.2.1 ⟨c.1-1,_⟩ b (by change c.1-1 < b.1;omega)]
     exact congrArg (bd.fst ⟨b.1-1,by have:=b.2;omega⟩)
      (K.face_face_lt (show a < c from aM.mpr t9) x))
    (fun a c b fi mP x=>by
     rw[kt.2.2.2.1 ⟨a.1,_⟩ b fi,
      kt.2.2.2.2 ⟨c.1-1,_⟩ ⟨b.1-1,_⟩ (by dsimp only;omega)]
     have n2:(⟨a.1,by have:=c.2;have:a.1 < b.1:=fi;have:b.1+1 < c.1:=mP;omega⟩:Fin (r+d+3)) <
       ⟨c.1-1,by have:=c.2;omega⟩:=
      aM.mpr (by have:a.1 < b.1:=fi;have:b.1+1 < c.1:=mP;change a.1 < c.1-1;omega)
     exact congrArg (bd.fst ⟨b.1-1,by have:=b.2;omega⟩) (K.face_face_lt n2 x))
    (fun a c b nZ jX x=>by
     rw[kt.2.2.2.2 ⟨a.1,_⟩ b (by dsimp only;omega),
      kt.2.2.2.2 ⟨c.1-1,_⟩ b (by dsimp only;omega)]
     have n2:(⟨a.1-1,by have:=a.2;omega⟩:Fin (r+d+3)) <
       ⟨c.1-1,by have:=c.2;omega⟩:=
      aM.mpr (by have:b.1+1 < a.1:=nZ;have:a.1 < c.1:=jX;change a.1-1 < c.1-1;omega)
     exact congrArg (bd.fst ⟨b.1,by have:=a.2;omega⟩) (K.face_face_lt n2 x))⟩
 let ny:∀ {a b:ℕ},a=b →
   (Fin (a+1) → K.obj a → K.obj (a+1)) → (Fin (b+1) → K.obj b → K.obj (b+1))
  | _,_,rfl,f=>f
 let hE:∀n:ℕ,Fin (n+1) → K.obj n → K.obj (n+1):=fun n=>
  if _:n < r then fun j x=>K.dg j x
  else if ez:n=r then ny ez.symm jl
  else ny (show r+(n-r-1)+1=n by omega) (f4 (n-r-1)).snd.1
 have jK:∀ {n} (hn:n < r),hE n=fun j x=>K.dg j x:=fun hn=>dif_pos hn
 have mn:hE r=jl:=by simp[hE,ny]
 have lq:∀d,hE (r+d+1)=(f4 d).snd.1:=fun d=>by
  dsimp only[hE];rw[dif_neg (by omega),dif_neg (by omega)]
  have vF:∀ (d1:ℕ) (hd:d1=d) (he:r+d1+1=r+d+1),
    ny he (f4 d1).snd.1=(f4 d).snd.1:=by rintro _ rfl _;rfl
  exact vF (r+d+1-r-1) (by omega) _
 have rS:∀d,hE (r+d)=(f4 d).fst:=fun d=>by
  cases d with|zero=>exact mn|succ d1=>exact lq d1
 have sV:∀ {n} (j:Fin (n+1)) {x:K.obj n},x ∈ S.mem n → hE n j x=K.dg j x:=by
  intro n j x hx
  by_cases h1:n < r
  ·rw[jK h1]
  ·by_cases h2:n=r
   ·subst h2;rw[mn];exact ml j x hx
   ·obtain⟨d,rfl⟩:∃d,n=r+d+1:=⟨n-r-1,by omega⟩;rw[lq d];exact(f4 d).snd.2.1 j x hx
 have nn:∀ {n} (x:K.obj n),K.fc 0 (hE n 0 x)=x:=by
  intro n x
  by_cases h1:n < r
  ·rw[jK h1];exact K.face_degen_eq 0 x
  ·by_cases h2:n=r
   ·subst h2;rw[mn];exact pa x
   ·obtain⟨d,rfl⟩:∃d,n=r+d+1:=⟨n-r-1,by omega⟩;rw[lq d];exact(f4 d).snd.2.2.1 x
 have mV:∀ {n} (j:Fin n) (x:K.obj n),
   K.fc j.succ.castSucc (hE n j.succ x)=K.fc j.succ.castSucc (hE n j.castSucc x):=by
  intro n j x
  by_cases h1:n < r
  ·rw[jK h1];have qI:j.castSucc.succ=j.succ.castSucc:=al rfl
   rw[K.face_degen_eq j.succ x,←qI,K.face_degen_succ j.castSucc x]
  ·by_cases h2:n=r
   ·subst h2;rw[mn];exact mm j x
   ·obtain⟨d,rfl⟩:∃d,n=r+d+1:=⟨n-r-1,by omega⟩;rw[lq d];exact(f4 d).snd.2.2.2.1 j x
 have mU:∀ {n} (i:Fin (n+3)) (j:Fin (n+2)),(eL:i.1 < j.1) → ∀x:K.obj (n+1),
   K.fc i (hE (n+1) j x) =
    hE n ⟨j.1-1,by have:=j.2;omega⟩ (K.fc ⟨i.1,by have:=j.2;omega⟩ x):=by
  intro n i j eL x
  by_cases h1:n+1 < r
  ·rw[jK h1,jK (by omega)];exact K.face_degen_of_lt i j eL x
  ·by_cases h2:n+1=r
   ·have zk:r=n+1:=h2.symm;subst zk;rw[mn,jK (Nat.lt_succ_self n),kw rfl i j eL x]
    dsimp only;rw[dN n (Nat.lt_succ_self n) (K.fc _ x),K.degen_pt]
   ·obtain⟨d,rfl⟩:∃d,n=r+d:=⟨n-r,by omega⟩;rw[lq d,rS d];exact(f4 d).snd.2.2.2.2.1 i j eL x
 have mW:∀ {n} (i:Fin (n+3)) (j:Fin (n+2)),(eL:j.1+1 < i.1) → ∀x:K.obj (n+1),
   K.fc i (hE (n+1) j x) =
    hE n ⟨j.1,by have:=i.2;omega⟩ (K.fc ⟨i.1-1,by have:=i.2;omega⟩ x):=by
  intro n i j eL x
  by_cases h1:n+1 < r
  ·rw[jK h1,jK (by omega)];exact K.face_degen_of_gt i j eL x
  ·by_cases h2:n+1=r
   ·have zk:r=n+1:=h2.symm;subst zk;rw[mn,jK (Nat.lt_succ_self n),kx rfl i j eL x]
    dsimp only;rw[dN n (Nat.lt_succ_self n) (K.fc _ x),K.degen_pt]
   ·obtain⟨d,rfl⟩:∃d,n=r+d:=⟨n-r,by omega⟩;rw[lq d,rS d];exact(f4 d).snd.2.2.2.2.2 i j eL x
 have kL:∀ {n} (i:Fin (n+2)) (x:K.obj (n+1)),
   K.fc i (K.fc (an (n+2)) (hE (n+1) (an (n+1)) x)) =
    K.fc (an (n+1)) (hE n (an n) (K.fc i x)):=by
  intro n i x;have sW:=K.fF i (an (n+1)) (Fin.le_last i)
   (hE (n+1) (an (n+1)) x)
  change K.fc i (K.fc (an (n+1)).succ _)=_;rw[sW]
  by_cases en:i.1 < n+1
  ·rw[mU i.castSucc (an (n+1)) (by simpa using en) x]
   exact congrArg (K.fc (an (n+1))) (by
    have e:(⟨n+1-1,by omega⟩:Fin (n+1))=an n:=
     al (by change n+1-1=n;omega)
    exact congrFun (congrArg (hE n) e) (K.fc i x))
  ·rw[show i=an (n+1) from al (by have:=i.2;change i.1=n+1;omega)];let j:Fin (n+1):=an n
   have ha:=mV j x;rw[show j.succ=an (n+1) from al (by simp[j])] at ha;rw[ha]
   have sX:=K.fF (an (n+1)) (an (n+1)) le_rfl
    (hE (n+1) j.castSucc x)
   rw[←sX,show(an (n+1)).succ=an (n+2) from rfl,mW (an (n+2)) j.castSucc (by simp[j]) x]
   exact congrArg (K.fc (an (n+1))) (congrArg (hE n (an n))
    (congrArg (fun t=>K.fc t x) (al (by change n+2-1=n+1;omega))))
 have gd:∀ {n} (x:K.obj n),
   K.fc (an (n+1)) (hE n (an n) x) ∈ S.mem n:=by
  intro n;induction n with
  | zero=>
   intro x q hq α hα
   by_cases o2:r=0
   ·subst o2;rw[mn,lp x];exact eu 1 K v 0 q hq α hα
   ·rw[dN 0 (dz o2) (K.fc _ _)];exact eu (r+1) K v 0 q hq α hα
  | succ k ih=>
   intro x q hq α hα
   by_cases en:q < r
   ·exact dN q en _
   ·have CZ:q=r:=by change q < r+1 at hq;omega
    subst CZ
    by_cases Bh:k+1 < q
    ·rw[dN (k+1) Bh (K.fc _ _)];exact eu (q+1) K v (k+1) q hq α hα
    ·by_cases z3:q=k+1
     ·subst z3;rw[mn,lp x];exact eu (k+2) K v (k+1) (k+1) hq α hα
     ·obtain⟨i,hi⟩:=eh (show q < k+1 by omega) α;obtain⟨α1,j6,hf⟩:=ed hα hi
      rw[K.pG hα ((sAboveMono i).comp j6) hf,K.pullMono_face_right α1 j6 i,kL i x]
      exact ih (K.fc i x) q hq α1 j6
 exact f8 R S hE sV nn mV mU mW gd
def qh {d:ℕ} {L:SS0.{v}} {v:L.obj 0} (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) (σ:L.obj (d+2)) :
  ju (d+1) L v:=
 ⟨σ,fun i=>dN (d+1) (Nat.lt_succ_self (d+1)) (L.fc i σ)⟩
def jq {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) (σ:L.obj (d+2)) :
  h8 hL (d+1) v:=
 ep hL (qh dN σ)
lemma jv {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0} (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) :
  jq hL dN (L.pt v (d+2))=1:=
 congrArg (ep hL) (bk rfl)
lemma gu {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) {ω:L.obj (d+3)}
  (nz:∀i:Fin (d+4),2 < i.1 → L.fc i ω=L.pt v (d+2)) :
  jq hL dN (L.fc ⟨2,by omega⟩ ω)*jq hL dN (L.fc ⟨0,by omega⟩ ω) =
   jq hL dN (L.fc ⟨1,by omega⟩ ω):=
 (gr hL _ _ _).mpr ⟨ω,congrArg (fun t=>L.fc t ω) (al rfl),congrArg (fun t=>L.fc t ω) (al (ar _)),
  congrArg (fun t=>L.fc t ω) (al (dW (d+1))),
  fun i hi=>nz i (by omega)⟩
lemma lX {L:SS0.{v}} (hL:IsKan L) {m:ℕ} (k:Fin (m+3)) (f:Fin (m+3) → L.obj (m+1))
  (hc:∀ (r s:Fin (m+3)),r ≠ k → s ≠ k → (jY:r.1 < s.1) →
   L.fc ⟨r.1,by have:=s.2;omega⟩ (f s) =
    L.fc ⟨s.1-1,by have:=s.2;omega⟩ (f r)) :
  ∃W:L.obj (m+2),∀i:Fin (m+3),i ≠ k → L.fc i W=f i:=by
 obtain⟨W,hW⟩:=hL.fill k (fun i=>f i.1) (fun r s hr hs jY=>hc r s hr hs jY)
 exact⟨W,fun i hi=>hW i hi⟩
lemma lx {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) (k:Fin (d+4))
  (f:Fin (d+4) → L.obj (d+2)) :
  ∃W:L.obj (d+3),∀i:Fin (d+4),i ≠ k → L.fc i W=f i:=
 lX hL k f fun _ _ _ _ _=>
  (dN (d+1) (by omega) _).trans (dN (d+1) (by omega) _).symm
lemma dR {d:ℕ} {L:SS0.{v}} {v:L.obj 0} (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q)
  (i:Fin (d+4)) (j:Fin (d+3)) (σ:L.obj (d+2)) :
  L.fc i (L.dg j σ)=if i.1=j.1 ∨ i.1=j.1+1 then σ else L.pt v (d+2):=by
 by_cases h1:i.1=j.1
 ·rw[if_pos (Or.inl h1),show i=j.castSucc from al h1,L.face_degen_eq]
 ·by_cases h2:i.1=j.1+1
  ·rw[if_pos (Or.inr h2),show i=j.succ from al h2,L.face_degen_succ]
  ·rw[if_neg (by tauto)]
   by_cases en:i.1 < j.1
   ·rw[L.face_degen_of_lt i j en,dN (d+1) (by omega) (L.fc _ σ),L.degen_pt]
   ·rw[L.face_degen_of_gt i j (by omega),dN (d+1) (by omega) (L.fc _ σ),L.degen_pt]
lemma dT {L:SS0.{v}} {n:ℕ} (a:Fin (n+2)) (b:Fin (n+3)) (x:L.obj (n+2)) :L.fc a (L.fc b x) =
   if h:a.1 < b.1 then
    L.fc ⟨b.1-1,by have:=b.2;omega⟩ (L.fc ⟨a.1,by have:=a.2;omega⟩ x)
   else
    L.fc ⟨b.1,by have:=a.2;omega⟩ (L.fc ⟨a.1+1,by have:=a.2;omega⟩ x):=by
 by_cases h:a.1 < b.1
 ·rw[dif_pos h];exact(congrArg (fun t=>L.fc t (L.fc b x)) (al rfl)).trans
   ((L.face_face_lt (show a.castSucc < b from aM.mpr h) x).trans
    (congrArg (fun t=>L.fc _ (L.fc t x)) (al rfl)))
 ·rw[dif_neg h];exact(congrArg (fun t=>L.fc a (L.fc t x)) (al rfl)).trans
   (L.fF ⟨b.1,by have:=a.2;omega⟩ a
    (aL.mpr (by change b.1 ≤ a.1;omega)) x).symm
lemma iF {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) {ω:L.obj (d+3)}
  (h0:L.fc ⟨0,by omega⟩ ω=L.pt v (d+2))
  (nz:∀i:Fin (d+4),3 < i.1 → L.fc i ω=L.pt v (d+2)) :
  jq hL dN (L.fc ⟨1,by omega⟩ ω)*jq hL dN (L.fc ⟨3,by omega⟩ ω) =
   jq hL dN (L.fc ⟨2,by omega⟩ ω):=by
 let pt2:=L.pt v (d+2);let a:=L.fc ⟨1,by omega⟩ ω;let b:=L.fc ⟨2,by omega⟩ ω
 let c:=L.fc ⟨3,by omega⟩ ω;obtain⟨u3,D0⟩:=lx hL dN ⟨2,by omega⟩
  (fun i=>if i.1=0 then c else if i.1=1 then b else pt2)
 have nA:∀i:Fin (d+4),i.1 ≠ 2 →
   L.fc i u3=if i.1=0 then c else if i.1=1 then b else pt2:=
  fun i hi=>D0 i (fun e=>hi (congrArg Fin.val e))
 have vG:jq hL dN (L.fc ⟨2,by omega⟩ u3)*jq hL dN c=jq hL dN b:=by
  have hm:=gu hL dN (ω:=u3) fun i hi=>by
   rw[nA i (by omega),if_neg (by omega),if_neg (by omega)]
  rw[nA ⟨0,by omega⟩ (by norm_num),nA ⟨1,by omega⟩ (by norm_num)] at hm;simpa using hm
 let d2:Fin (d+3):=⟨2,by omega⟩;have rT:d2.1=2:=rfl
 let d0:Fin (d+3):=⟨0,by omega⟩;have nn:d0.1=0:=rfl
 let g:Fin (d+5) → L.obj (d+3):=fun i=>
  if i.1=0 then L.dg d2 c
  else if i.1=1 then ω
  else if i.1=3 then u3
  else if i.1=4 then L.dg d0 c
  else L.pt v (d+3)
 have qg:∀j:Fin (d+4),L.fc j ω =
   if j.1=1 then a else if j.1=2 then b else if j.1=3 then c else pt2:=fun j=>by
  by_cases h1:j.1=1
  ·rw[if_pos h1];exact congrArg (fun t=>L.fc t ω) (al h1)
  ·by_cases h2:j.1=2
   ·rw[if_neg h1,if_pos h2];exact congrArg (fun t=>L.fc t ω) (al h2)
   ·by_cases h3:j.1=3
    ·rw[if_neg h1,if_neg h2,if_pos h3];exact congrArg (fun t=>L.fc t ω) (al h3)
    ·rw[if_neg h1,if_neg h2,if_neg h3]
     by_cases hz:j.1=0
     ·exact(congrArg (fun t=>L.fc t ω) (al hz)).trans h0
     ·exact nz j (by omega)
 have p7:∀ (i:Fin (d+4)) (j:Fin (d+5)),j.1 ≠ 2 → i.1 ≠ 2 ∨ j.1 ≠ 3 → L.fc i (g j) =
    if j.1=0 then (if i.1=2 ∨ i.1=3 then c else pt2)
    else if j.1=1 then (if i.1=1 then a else if i.1=2 then b else if i.1=3 then c else pt2)
    else if j.1=3 then (if i.1=0 then c else if i.1=1 then b else pt2)
    else if j.1=4 then (if i.1=0 ∨ i.1=1 then c else pt2)
    else pt2:=fun i j _ eL=>by
  dsimp only[g]
  by_cases h0:j.1=0
  ·rw[if_pos h0,if_pos h0,dR dN,rT]
  ·rw[if_neg h0,if_neg h0]
   by_cases h1:j.1=1
   ·rw[if_pos h1,if_pos h1,qg]
   ·rw[if_neg h1,if_neg h1]
    by_cases h3:j.1=3
    ·rw[if_pos h3,if_pos h3,nA i (eL.resolve_right (not_not.mpr h3))]
    ·rw[if_neg h3,if_neg h3]
     by_cases h4:j.1=4
     ·rw[if_pos h4,if_pos h4,dR dN,nn]
     ·rw[if_neg h4,if_neg h4,L.fT]
 obtain⟨W,hW⟩:=lX hL ⟨2,by omega⟩ g (fun r s hr hs jY=>by
  have lT:r.1 ≠ 2:=fun e=>hr (al e);have jx:s.1 ≠ 2:=fun e=>hs (al e);have th:r.1 < s.1:=jY
  rw[p7 _ s jx (Or.inl lT),p7 _ r lT (by change s.1-1 ≠ 2 ∨ r.1 ≠ 3;omega)];dsimp only
  rcases (by omega:r.1=0 ∨ r.1=1 ∨ r.1=3 ∨ r.1=4 ∨ 5 ≤ r.1) with
   r1|r1|r1|r1|r1 <;>
  rcases (by omega:s.1=1 ∨ s.1=3 ∨ s.1=4 ∨ 5 ≤ s.1) with
   oi|oi|oi|oi <;>
  (try omega) <;>
  (repeat (first|rw[if_pos (by omega)]|rw[if_neg (by omega)])))
 let ω':=L.fc ⟨2,by omega⟩ W
 have iI:∀i:Fin (d+4),2 < i.1 → L.fc i ω' = pt2:=fun i hi=>by
  dsimp only[ω'];rw[dT,dif_neg (show ¬i.1 < 2 by omega),
   hW ⟨i.1+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g]
  by_cases h4:i.1+1=4
  ·rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos h4,
    dR dN,if_neg (by dsimp only;omega)]
  ·rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg h4,L.fT]
 have ti:=gu hL dN iI
 have kO:L.fc ⟨0,by omega⟩ ω' = pt2:=by
  dsimp only[ω'];rw[dT,dif_pos (by norm_num),
   hW ⟨0,by omega⟩ (fun e=>by cases congrArg Fin.val e)]
  simp[g,dR dN,rT,pt2]
 have n3:L.fc ⟨1,by omega⟩ ω' = a:=by
  dsimp only[ω'];rw[dT,dif_pos (by norm_num),
   hW ⟨1,by omega⟩ (fun e=>by cases congrArg Fin.val e)];simp[g,a]
 have vH:L.fc ⟨2,by omega⟩ ω' = L.fc ⟨2,by omega⟩ u3:=by
  dsimp only[ω'];rw[dT,dif_neg (by norm_num),
   hW ⟨3,by omega⟩ (fun e=>by cases congrArg Fin.val e)];simp[g]
 rw[kO,n3,vH,jv hL dN,mul_one] at ti;rwa[ti] at vG
lemma lY {d k:ℕ} (iN:2 ≤ k) (zl:k ≤ d+2) {L:SS0.{v}} (hL:IsKan L)
  {v:L.obj 0} (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) {ω:L.obj (d+3)}
  (nz:∀i:Fin (d+4),k+1 < i.1 → L.fc i ω=L.pt v (d+2)) :
  ∃uk2 ukm1 ω':L.obj (d+3),
   (L.fc ⟨k+1,by omega⟩ uk2=L.fc ⟨k+1,by omega⟩ ω ∧
    ∀i:Fin (d+4),i.1 ≠ k-1 → i.1 ≠ k+1 → L.fc i uk2=L.pt v (d+2)) ∧
   (L.fc ⟨k,by omega⟩ ukm1=L.fc ⟨k-1,by omega⟩ ω ∧
    L.fc ⟨k+1,by omega⟩ ukm1=L.fc ⟨k-1,by omega⟩ uk2 ∧
    ∀i:Fin (d+4),i.1 ≠ k-1 → i.1 ≠ k → i.1 ≠ k+1 → L.fc i ukm1=L.pt v (d+2)) ∧
   ((∀i:Fin (d+4),i.1 < k-1 → L.fc i ω' = L.fc i ω) ∧
    L.fc ⟨k-1,by omega⟩ ω' = L.fc ⟨k-1,by omega⟩ ukm1 ∧
    L.fc ⟨k,by omega⟩ ω' = L.fc ⟨k,by omega⟩ ω ∧
    ∀i:Fin (d+4),k < i.1 → L.fc i ω' = L.pt v (d+2)):=by
 let pt2:=L.pt v (d+2);obtain⟨uk2,vI⟩:=lx hL dN ⟨k-1,by omega⟩
  (fun i=>if i.1=k+1 then L.fc ⟨k+1,by omega⟩ ω else pt2)
 have nB:L.fc ⟨k+1,by omega⟩ uk2=L.fc ⟨k+1,by omega⟩ ω:=by
  rw[vI ⟨k+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  exact if_pos rfl
 have gZ:∀i:Fin (d+4),i.1 ≠ k-1 → i.1 ≠ k+1 → L.fc i uk2=pt2:=
  fun i h1 h2=>(vI i (fun e=>h1 (congrArg Fin.val e))).trans (if_neg h2)
 let y:=L.fc ⟨k-1,by omega⟩ uk2;obtain⟨ukm1,pb⟩:=lx hL dN ⟨k-1,by omega⟩
  (fun i=>if i.1=k then L.fc ⟨k-1,by omega⟩ ω else if i.1=k+1 then y else pt2)
 have nC:L.fc ⟨k,by omega⟩ ukm1=L.fc ⟨k-1,by omega⟩ ω:=by
  rw[pb ⟨k,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)];exact if_pos rfl
 have mo:L.fc ⟨k+1,by omega⟩ ukm1=y:=by
  rw[pb ⟨k+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega),
   if_neg (by change k+1 ≠ k;omega),if_pos rfl]
 have i5:∀i:Fin (d+4),i.1 ≠ k-1 → i.1 ≠ k → i.1 ≠ k+1 → L.fc i ukm1=pt2:=
  fun i h1 h2 h3=>(pb i (fun e=>h1 (congrArg Fin.val e))).trans ((if_neg h2).trans (if_neg h3))
 let g:Fin (d+5) → L.obj (d+3):=fun i=>
  if hi:i.1 < k-1 then L.dg ⟨k-1,by omega⟩ (L.fc ⟨i.1,by omega⟩ ω)
  else if i.1=k-1 then ukm1
  else if i.1=k+1 then ω
  else if i.1=k+2 then uk2
  else L.pt v (d+3)
 obtain⟨W,hW⟩:=lX hL ⟨k,by omega⟩ g (fun r s hr hs jY=>by
  have D1:r.1 ≠ k:=fun e=>hr (al e);have D2:s.1 ≠ k:=fun e=>hs (al e);have th:r.1 < s.1:=jY
  let ri:Fin (d+4):=⟨r.1,by have:=s.2;omega⟩;let si:Fin (d+4):=⟨s.1-1,by have:=s.2;omega⟩
  change L.fc ri (g s)=L.fc si (g r);have Bn:ri.1=r.1:=rfl;have xx:si.1=s.1-1:=rfl
  by_cases lI:r.1 < k-1
  ·rw[show g r=_ from dif_pos lI,dR dN]
   by_cases iR:s.1 < k-1
   ·rw[show g s=_ from dif_pos iR,dR dN,
     if_neg (by dsimp only;omega),if_neg (by dsimp only;omega)]
   ·by_cases jx:s.1=k-1
    ·rw[show g s=ukm1 by dsimp only[g];rw[dif_neg iR,if_pos jx],
      if_neg (by dsimp only;omega),i5 ri (by omega) (by omega) (by omega)]
    ·by_cases nw:s.1=k+1
     ·rw[show g s=ω by dsimp only[g];rw[dif_neg iR,if_neg jx,if_pos nw],
       if_pos (Or.inr (by dsimp only;omega))]
     ·by_cases rU:s.1=k+2
      ·rw[show g s=uk2 by
        dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_pos rU],
        if_neg (by dsimp only;omega),gZ ri (by omega) (by omega)]
      ·rw[show g s=L.pt v (d+3) by
        dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_neg rU],
        L.fT,if_neg (by dsimp only;omega)]
  ·by_cases lT:r.1=k-1
   ·rw[show g r=ukm1 by dsimp only[g];rw[dif_neg lI,if_pos lT]]
    have iR:¬s.1 < k-1:=by omega
    have jx:s.1 ≠ k-1:=by omega
    by_cases nw:s.1=k+1
    ·rw[show g s=ω by dsimp only[g];rw[dif_neg iR,if_neg jx,if_pos nw],
      show si=⟨k,by omega⟩ from al (show s.1-1=k by omega),nC]
     exact congrArg (fun t=>L.fc t ω) (al lT)
    ·by_cases rU:s.1=k+2
     ·rw[show g s=uk2 by
       dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_pos rU],
       show si=⟨k+1,by omega⟩ from al (show s.1-1=k+1 by omega),mo]
      exact congrArg (fun t=>L.fc t uk2) (al lT)
     ·rw[show g s=L.pt v (d+3) by
       dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_neg rU],
       L.fT,i5 si (by omega) (by omega) (by omega)]
   ·by_cases qf:r.1=k+1
    ·rw[show g r=ω by dsimp only[g];rw[dif_neg lI,if_neg lT,if_pos qf]]
     have iR:¬s.1 < k-1:=by omega
     have jx:s.1 ≠ k-1:=by omega
     have nw:s.1 ≠ k+1:=by omega
     by_cases rU:s.1=k+2
     ·rw[show g s=uk2 by
       dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_pos rU],
       show ri=⟨k+1,by omega⟩ from al qf,nB]
      exact congrArg (fun t=>L.fc t ω) (al (by change k+1=s.1-1;omega))
     ·rw[show g s=L.pt v (d+3) by
       dsimp only[g];rw[dif_neg iR,if_neg jx,if_neg nw,if_neg rU],
       L.fT,nz si (by omega)]
    ·by_cases Bo:r.1=k+2
     ·rw[show g r=uk2 by
        dsimp only[g];rw[dif_neg lI,if_neg lT,if_neg qf,if_pos Bo],
       show g s=L.pt v (d+3) by
        dsimp only[g];rw[dif_neg (by omega),if_neg (by omega),if_neg (by omega),
         if_neg (by omega)],
       L.fT,gZ si (by omega) (by omega)]
     ·rw[show g r=L.pt v (d+3) by
        dsimp only[g];rw[dif_neg lI,if_neg lT,if_neg qf,if_neg Bo],
       show g s=L.pt v (d+3) by
        dsimp only[g];rw[dif_neg (by omega),if_neg (by omega),if_neg (by omega),
         if_neg (by omega)],
       L.fT,L.fT])
 refine⟨uk2,ukm1,L.fc ⟨k,by omega⟩ W,⟨nB,gZ⟩,
  ⟨nC,mo,i5⟩,?_,?_,?_,?_⟩
 ·intro i hi
  rw[dT,dif_pos (show i.1 < k by omega),
   hW ⟨i.1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g];rw[dif_pos (show i.1 < k-1 from hi),dR dN,if_pos (Or.inl rfl)]
 ·rw[dT,dif_pos (show k-1 < k by omega),
   hW ⟨k-1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g];rw[dif_neg (lt_irrefl _),if_pos rfl]
 ·rw[dT,dif_neg (lt_irrefl k),
   hW ⟨k+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g];rw[dif_neg (by omega),if_neg (by omega),if_pos rfl]
 ·intro i hi
  rw[dT,dif_neg (show ¬i.1 < k by omega),
   hW ⟨i.1+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g];rw[dif_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases h4:i.1+1=k+2
  ·rw[if_pos h4];exact gZ ⟨k,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)
  ·rw[if_neg h4,L.fT]
lemma ly {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) (a b:L.obj (d+2)) :
  jq hL dN a*jq hL dN b=jq hL dN b*jq hL dN a:=by
 let d0:Fin (d+3):=⟨0,by omega⟩;have nn:d0.1=0:=rfl
 let d2:Fin (d+3):=⟨2,by omega⟩;have rT:d2.1=2:=rfl
 let g:Fin (d+5) → L.obj (d+3):=fun i=>
  if i.1=0 ∨ i.1=1 then L.dg d0 a
  else if i.1=3 ∨ i.1=4 then L.dg d2 b
  else L.pt v (d+3)
 obtain⟨W,hW⟩:=lX hL ⟨2,by omega⟩ g (fun r s hr hs jY=>by
  have lT:r.1 ≠ 2:=fun e=>hr (al e);have jx:s.1 ≠ 2:=fun e=>hs (al e);have th:r.1 < s.1:=jY
  dsimp only[g]
  split_ifs <;> simp only[dR dN,L.fT,nn,rT] <;>
   (try split_ifs) <;> (first|rfl|(exfalso;omega)))
 let ω:=L.fc ⟨2,by omega⟩ W
 have kO:L.fc ⟨0,by omega⟩ ω=a:=by
  dsimp only[ω];rw[dT,dif_pos (by norm_num),
   hW ⟨0,by omega⟩ (fun e=>by cases congrArg Fin.val e)]
  simp[g,dR dN,nn]
 have n3:L.fc ⟨1,by omega⟩ ω=a:=by
  dsimp only[ω];rw[dT,dif_pos (by norm_num),
   hW ⟨1,by omega⟩ (fun e=>by cases congrArg Fin.val e)]
  simp[g,dR dN,nn]
 have vH:L.fc ⟨2,by omega⟩ ω=b:=by
  dsimp only[ω];rw[dT,dif_neg (by norm_num),
   hW ⟨3,by omega⟩ (fun e=>by cases congrArg Fin.val e)]
  simp[g,dR dN,rT]
 have D3:L.fc ⟨3,by omega⟩ ω=b:=by
  dsimp only[ω];rw[dT,dif_neg (by norm_num),
   hW ⟨4,by omega⟩ (fun e=>by cases congrArg Fin.val e)]
  simp[g,dR dN,rT]
 have nz:∀i:Fin (d+4),3 < i.1 → L.fc i ω=L.pt v (d+2):=fun i hi=>by
  dsimp only[ω];rw[dT,dif_neg (show ¬i.1 < 2 by omega),
   hW ⟨i.1+1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
  dsimp only[g];rw[if_neg (by omega),if_neg (by omega),L.fT]
 obtain⟨uk2,ukm1,ω',⟨tj,gZ⟩,⟨r2,r3,i5⟩,
  tk,tl,tm,iI⟩:=lY (k:=2) le_rfl (by omega) hL dN nz
 have lI:=iF hL dN (ω:=uk2)
  (gZ ⟨0,by omega⟩ (by norm_num) (by norm_num))
  (fun i hi=>gZ i (by omega) (by omega))
 rw[tj,D3,gZ ⟨2,by omega⟩ (by norm_num) (by norm_num),jv hL dN] at lI;have lT:=iF hL dN (ω:=ukm1)
  (i5 ⟨0,by omega⟩ (by norm_num) (by norm_num) (by norm_num))
  (fun i hi=>i5 i (by omega) (by omega) (by omega))
 rw[r2,n3,r3] at lT;have qf:=gu hL dN (ω:=ω') iI;rw[tk ⟨0,by omega⟩ (by norm_num),kO,tl,tm,vH] at qf
 calc jq hL dN a*jq hL dN b
   = (jq hL dN (L.fc ⟨1,by omega⟩ ukm1) *
     jq hL dN (L.fc ⟨1,by omega⟩ uk2))*jq hL dN b:=by rw[lT]
  _=jq hL dN (L.fc ⟨1,by omega⟩ ukm1):=by rw[mul_assoc,lI,mul_one]
  _=jq hL dN b*jq hL dN a:=qf.symm
noncomputable instance instCommGroupSPi {K:SS0.{v}} (hK:IsKan K) (d:ℕ) (v:K.obj 0) :
  CommGroup (h8 hK (d+1) v):=
 {instGroupSPi hK (d+1) v with
  mul_comm:=fun x y=>by
   let e:=iU (d+2) hK v (m:=d+1) le_rfl;obtain⟨x',rfl⟩:=e.surjective x
   obtain⟨y',rfl⟩:=e.surjective y
   rcases da x' with⟨a,ha⟩
   rcases da y' with⟨b,hb⟩
   have ex:x' = ep (fm (d+2) hK v) a:=ha.symm;have ey:y' = ep (fm (d+2) hK v) b:=hb.symm
   rw[←map_mul e,←map_mul e,ex,ey]
   exact congrArg e (ly (fm (d+2) hK v) (fun q hq=>fG (d+2) K v hq) a.1 b.1)}
lemma lf {d k:ℕ} (iN:2 ≤ k) (zl:k ≤ d+2) {L:SS0.{v}} (hL:IsKan L)
  {v:L.obj 0} (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) {ω:L.obj (d+3)}
  (ho:∀i:Fin (d+4),i.1 ≠ k-1 → i.1 ≠ k → i.1 ≠ k+1 → L.fc i ω=L.pt v (d+2)) :
  jq hL dN (L.fc ⟨k-1,by omega⟩ ω)*jq hL dN (L.fc ⟨k+1,by omega⟩ ω) =
   jq hL dN (L.fc ⟨k,by omega⟩ ω):=by
 induction k generalizing ω with
 | zero=>omega
 | succ m ih=>
  by_cases rV:m=1
  ·subst rV;exact iF hL dN (ho ⟨0,by omega⟩ (by norm_num) (by norm_num) (by norm_num))
    (fun i hi=>ho i (by omega) (by omega) (by omega))
  ·have ti:2 ≤ m:=by omega
   let pt2:=L.pt v (d+2);let a:=L.fc ⟨m,by omega⟩ ω;let b:=L.fc ⟨m+1,by omega⟩ ω
   let c:=L.fc ⟨m+2,by omega⟩ ω;obtain⟨u1,xB⟩:=lx hL dN ⟨m+1,by omega⟩
    (fun i=>if i.1=m-1 then c else if i.1=m then b else pt2)
   have nD:∀i:Fin (d+4),i.1 ≠ m+1 →
     L.fc i u1=if i.1=m-1 then c else if i.1=m then b else pt2:=
    fun i hi=>xB i (fun e=>hi (congrArg Fin.val e))
   have rW:=ih ti (by omega) (ω:=u1) fun i h1 h2 h3=>by
    rw[nD i h3,if_neg h1,if_neg h2]
   rw[nD ⟨m-1,by omega⟩ (by dsimp only;omega),if_pos rfl,
    nD ⟨m,by omega⟩ (by dsimp only;omega),
    if_neg (show m ≠ m-1 by omega),if_pos rfl] at rW
   let dm1:Fin (d+3):=⟨m+1,by omega⟩;have zm:dm1.1=m+1:=rfl
   let dm0:Fin (d+3):=⟨m-1,by omega⟩;have zn:dm0.1=m-1:=rfl
   let g:Fin (d+5) → L.obj (d+3):=fun i=>
    if i.1=m-1 then L.dg dm1 c
    else if i.1=m then ω
    else if i.1=m+2 then u1
    else if i.1=m+3 then L.dg dm0 c
    else L.pt v (d+3)
   have qg:∀j:Fin (d+4),L.fc j ω =
     if j.1=m then a else if j.1=m+1 then b
     else if j.1=m+2 then c else pt2:=fun j=>by
    by_cases h1:j.1=m
    ·rw[if_pos h1];exact congrArg (fun t=>L.fc t ω) (al h1)
    ·by_cases h2:j.1=m+1
     ·rw[if_neg h1,if_pos h2];exact congrArg (fun t=>L.fc t ω) (al h2)
     ·by_cases h3:j.1=m+2
      ·rw[if_neg h1,if_neg h2,if_pos h3];exact congrArg (fun t=>L.fc t ω) (al h3)
      ·rw[if_neg h1,if_neg h2,if_neg h3];exact ho j h1 h2 h3
   have p7:∀ (i:Fin (d+4)) (j:Fin (d+5)),j.1 ≠ m+1 → i.1 ≠ m+1 ∨ j.1 ≠ m+2 → L.fc i (g j) =
      if j.1=m-1 then (if i.1=m+1 ∨ i.1=m+2 then c else pt2)
      else if j.1=m then
       (if i.1=m then a else if i.1=m+1 then b else if i.1=m+2 then c else pt2)
      else if j.1=m+2 then (if i.1=m-1 then c else if i.1=m then b else pt2)
      else if j.1=m+3 then (if i.1=m-1 ∨ i.1=m then c else pt2)
      else pt2:=fun i j _ eL=>by
    dsimp only[g]
    by_cases h1:j.1=m-1
    ·rw[if_pos h1,if_pos h1,dR dN,zm]
    ·rw[if_neg h1,if_neg h1]
     by_cases h2:j.1=m
     ·rw[if_pos h2,if_pos h2,qg]
     ·rw[if_neg h2,if_neg h2]
      by_cases h3:j.1=m+2
      ·rw[if_pos h3,if_pos h3,nD i (eL.resolve_right (not_not.mpr h3))]
      ·rw[if_neg h3,if_neg h3]
       by_cases h4:j.1=m+3
       ·rw[if_pos h4,if_pos h4,dR dN,zn,
         show m-1+1=m by omega]
       ·rw[if_neg h4,if_neg h4,L.fT]
   obtain⟨W,hW⟩:=lX hL ⟨m+1,by omega⟩ g (fun r s hr hs jY=>by
    have zh:r.1 ≠ m+1:=fun e=>hr (al e);have rG:s.1 ≠ m+1:=fun e=>hs (al e);have th:r.1 < s.1:=jY
    rw[p7 _ s rG (Or.inl zh),
     p7 _ r zh (by change s.1-1 ≠ m+1 ∨ r.1 ≠ m+2;omega)]
    dsimp only
    rcases (by omega:r.1=m-1 ∨ r.1=m ∨ r.1=m+2 ∨ r.1=m+3 ∨
      (r.1 ≠ m-1 ∧ r.1 ≠ m ∧ r.1 ≠ m+2 ∧ r.1 ≠ m+3)) with
     r1|r1|r1|r1|r1 <;>
    rcases (by omega:s.1=m-1 ∨ s.1=m ∨ s.1=m+2 ∨ s.1=m+3 ∨
      (s.1 ≠ m-1 ∧ s.1 ≠ m ∧ s.1 ≠ m+2 ∧ s.1 ≠ m+3)) with
     oi|oi|oi|oi|oi <;>
    (try omega) <;>
    (repeat (first|rw[if_pos (by omega)]|rw[if_neg (by omega)])))
   let ω':=L.fc ⟨m+1,by omega⟩ W
   have tn:∀i:Fin (d+4),i.1 ≠ m-1 → i.1 ≠ m → i.1 ≠ m+1 →
     L.fc i ω' = pt2:=fun i h1 h2 h3=>by
    dsimp only[ω'];rw[dT]
    by_cases en:i.1 < m+1
    ·rw[dif_pos (show i.1 < m+1 from en),hW ⟨i.1,by omega⟩ (fun e=>by
      have:=congrArg Fin.val e;dsimp only at this;omega)]
     dsimp only[g];rw[if_neg h1,if_neg h2,if_neg (by omega),
      if_neg (by omega),L.fT]
    ·rw[dif_neg (show ¬i.1 < m+1 from en),hW ⟨i.1+1,by omega⟩ (fun e=>by
      have:=congrArg Fin.val e;dsimp only at this;omega)]
     dsimp only[g];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)]
     by_cases h4:i.1+1=m+3
     ·rw[if_pos h4,dR dN,if_neg (by dsimp only;omega)]
     ·rw[if_neg h4,L.fT]
   have vJ:=ih ti (by omega) (ω:=ω') tn
   have vK:L.fc ⟨m-1,by omega⟩ ω' = pt2:=by
    dsimp only[ω'];rw[dT,dif_pos (by dsimp only;omega),
     hW ⟨m-1,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
    dsimp only[g];rw[if_pos rfl,dR dN,if_neg (by dsimp only;omega)]
   have zo:L.fc ⟨m,by omega⟩ ω' = a:=by
    dsimp only[ω'];rw[dT,dif_pos (by dsimp only;omega),
     hW ⟨m,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
    dsimp only[g];rw[if_neg (by omega),if_pos rfl]
    exact congrArg (fun t=>L.fc t ω) (al (by dsimp only;omega))
   have tp:L.fc ⟨m+1,by omega⟩ ω' = L.fc ⟨m+1,by omega⟩ u1:=by
    dsimp only[ω'];rw[dT,dif_neg (lt_irrefl _),
     hW ⟨m+2,by omega⟩ (fun e=>by have:=congrArg Fin.val e;dsimp only at this;omega)]
    dsimp only[g];rw[if_neg (by omega),if_neg (by omega),if_pos rfl]
   rw[vK,zo,tp,jv hL dN,one_mul] at vJ;change jq hL dN a*jq hL dN c=jq hL dN b;rw[mul_comm,←vJ,rW]
lemma jA {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) (ω:L.obj (d+3)) :
  (aO.sum fun j:Fin (d+4)=>
   (-1:ℤ) ^ j.1 • dw (jq hL dN (L.fc j ω)))=0:=by
 let ab:L.obj (d+2) → Additive (h8 hL (d+1) v):=fun σ=>dw (jq hL dN σ)
 have gJ:ab (L.pt v (d+2))=0:=congrArg dw (jv hL dN)
 suffices sw:∀ (t:ℕ),1 ≤ t → t ≤ d+2 → ∀ω0:L.obj (d+3),
   (∀i:Fin (d+4),t+1 < i.1 → L.fc i ω0=L.pt v (d+2)) →
   (aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • ab (L.fc j ω0))=0 from
  sw (d+2) (by omega) le_rfl ω (fun _ hi=>by omega)
 intro t;induction t with
 | zero=>intro h;omega
 | succ s ih=>
  intro _ zq ω0 nz
  by_cases lQ:s=0
  ·subst lQ;let j0:Fin (d+4):=⟨0,by omega⟩;let j1:Fin (d+4):=⟨1,by omega⟩
   let j2:Fin (d+4):=⟨2,by omega⟩
   have gf:(aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • ab (L.fc j ω0)) =
     ({j0,j1,j2}:Finset (Fin (d+4))).sum
      (fun j=>(-1:ℤ) ^ j.1 • ab (L.fc j ω0)):=by
    refine(Finset.sum_subset (Finset.subset_univ _) fun j _ hj=> ?_).symm
    simp only[Finset.mem_insert,bh,Fin.ext_iff] at hj;change ¬(j.1=0 ∨ j.1=1 ∨ j.1=2) at hj
    rw[nz j (by omega),gJ,smul_zero]
   rw[gf,Finset.sum_insert (by simp[j0,j1,j2,Fin.ext_iff]),
    Finset.sum_insert (by simp[j1,j2,Fin.ext_iff]),bb]
   have hm:ab (L.fc j2 ω0)+ab (L.fc j0 ω0)=ab (L.fc j1 ω0):=congrArg dw (gu hL dN nz)
   have e0:(-1:ℤ) ^ j0.1=1:=by norm_num [j0]
   have e1:(-1:ℤ) ^ j1.1 = -1:=by norm_num [j1]
   have e2:(-1:ℤ) ^ j2.1=1:=by norm_num [j2]
   rw[e0,e1,e2,one_smul,neg_one_smul,one_smul,←hm];abel
  ·have iN:2 ≤ s+1:=by omega
   obtain⟨uk2,ukm1,ω',⟨tq,gZ⟩,⟨r4,r5,i5⟩,
    r6,tr,ts,iI⟩:=lY iN zq hL dN nz
   have h1:ab (L.fc ⟨s,by omega⟩ uk2)+ab (L.fc ⟨s+2,by omega⟩ ω0)=0:=by
    have:=congrArg dw (lf iN zq hL dN (ω:=uk2) (fun i a _ c=>gZ i a c))
    rwa[tq,gZ ⟨s+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega),
     jv hL dN] at this
   have h2:ab (L.fc ⟨s,by omega⟩ ukm1)+ab (L.fc ⟨s,by omega⟩ uk2) =
     ab (L.fc ⟨s,by omega⟩ ω0):=by
    have:=congrArg dw (lf iN zq hL dN (ω:=ukm1) i5);rwa[r4,r5] at this
   have hz:ab (L.fc ⟨s,by omega⟩ ukm1) =
     ab (L.fc ⟨s,by omega⟩ ω0)+ab (L.fc ⟨s+2,by omega⟩ ω0):=by
    have:=congrArg (· + ab (L.fc ⟨s+2,by omega⟩ ω0)) h2;rwa[add_assoc,h1,add_zero] at this
   have D4:=ih (by omega) (by omega) ω' iI;rw[←D4,←sub_eq_zero,←aY];let ja:Fin (d+4):=⟨s,by omega⟩
   let jb:Fin (d+4):=⟨s+2,by omega⟩
   have gf:(aO.sum fun j:Fin (d+4)=>((-1:ℤ) ^ j.1 • ab (L.fc j ω0)-(-1:ℤ) ^ j.1 • ab (L.fc j ω'))) =
     ({ja,jb}:Finset (Fin (d+4))).sum fun j=>
      ((-1:ℤ) ^ j.1 • ab (L.fc j ω0)-(-1:ℤ) ^ j.1 • ab (L.fc j ω')):=by
    refine(Finset.sum_subset (Finset.subset_univ _) fun j _ hj=> ?_).symm
    simp only[Finset.mem_insert,bh,Fin.ext_iff] at hj;change ¬(j.1=s ∨ j.1=s+2) at hj
    by_cases en:j.1 < s
    ·rw[r6 j en,sub_self]
    ·by_cases ez:j.1=s+1
     ·rw[show j=⟨s+1,by omega⟩ from al ez,ts,sub_self]
     ·rw[nz j (by omega),iI j (by omega),sub_self]
   rw[gf,Finset.sum_pair (fun e=>by
    have:=congrArg Fin.val e;change s=s+2 at this;omega)]
   have vL:L.fc jb ω' = L.pt v (d+2):=iI jb (by change s+1 < s+2;omega)
   have zr:(-1:ℤ) ^ jb.1=(-1:ℤ) ^ ja.1:=by
    change(-1:ℤ) ^ (s+2)=(-1:ℤ) ^ s;rw[pow_add];norm_num
   have vM:L.fc ja ω' = L.fc ⟨s,by omega⟩ ukm1:=
    (congrArg (fun t=>L.fc t ω') (al (show s=s+1-1 by omega))).trans tr
   rw[vL,gJ,smul_zero,sub_zero,vM,hz,zr,smul_add];abel
private lemma jB (m:ℕ) :
  (aO.sum fun i:Fin (m+1)=>(-1:ℤ) ^ i.1)=if Even m then 1 else 0:=by
 induction m with
 | zero=>simp
 | succ k ih=>
  rw[av,as];simp only[ap];rw[ih]
  rcases Nat.even_or_odd k with⟨r,hr⟩|⟨r,hr⟩
  ·have hk:Even k:=⟨r,hr⟩
   have xC:¬Even (k+1):=by rw[Nat.even_add_one];exact not_not.mpr hk
   rw[if_pos hk,if_neg xC,show k+1=2*r+1 by omega,pow_add,pow_mul];norm_num
  ·have xC:¬Even k:=Nat.not_even_iff_odd.mpr ⟨r,hr⟩
   have o0:Even (k+1):=by rw[Nat.even_add_one];exact xC
   rw[if_neg xC,if_pos o0,zero_add,show k+1=2*(r+1) by omega,pow_mul];norm_num
noncomputable def l6 {d:ℕ} {L:SS0.{v}} (hL:IsKan L) {v:L.obj 0}
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q) :
  Additive (h8 hL (d+1) v) ≃+ H ℤ L (d+2):=by
 classical
 let pt1:=L.pt v (d+1);let pt2:=L.pt v (d+2);let pt3:=L.pt v (d+3)
 let ab:L.obj (d+2) → Additive (h8 hL (d+1) v):=fun σ=>dw (jq hL dN σ)
 have gJ:ab pt2=0:=congrArg dw (jv hL dN)
 let gB:(L.obj (d+2) →₀ ℤ) →ₗ[ℤ] Additive (h8 hL (d+1) v):=a4 ℤ ab
 have mr:∀w:L.obj (d+3) →₀ ℤ,gB (dK ℤ L (d+2) w)=0:=fun w=>by
  refine a6 w (by rw[map_zero,map_zero])
   (fun a b ha hb=>by rw[map_add,map_add,ha,hb,add_zero]) fun ω r=> ?_
  rw[dJ,map_sum]
  have h1:(aO.sum fun j:Fin (d+4)=>gB (((-1:ℤ) ^ j.1*r) • a2 (L.fc j ω) 1)) =
    r • (aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • ab (L.fc j ω)):=by
   rw[bg];refine aS rfl fun j _=> ?_
   simp only[gB,map_smul,a5,one_smul,mul_comm ((-1:ℤ) ^ j.1) r]
   exact mul_smul r ((-1:ℤ) ^ j.1) (ab (L.fc j ω))
  rw[h1,jA hL dN ω,smul_zero]
 let φ:H ℤ L (d+2) →+ Additive (h8 hL (d+1) v):=(((ch ℤ L).bD (d+2)).liftQ
   (gB.comp ((ch ℤ L).cy (d+2)).subtype) (by
    rintro⟨z,_⟩ ⟨w,hw⟩;change gB z=0
    exact(congrArg gB hw.symm).trans (mr w))).toAddMonoidHom
 have kQ:∀σ:L.obj (d+2),dK ℤ L (d+1) (a2 σ (1:ℤ)) =
    (aO.sum fun i:Fin (d+3)=>(-1:ℤ) ^ i.1) • a2 pt1 1:=
  fun σ=>by
   rw[dJ,bf];refine aS rfl fun i _=> ?_
   rw[mul_one,dN (d+1) (by omega) (L.fc i σ)]
 have o3:∀σ:L.obj (d+2),
   a2 σ (1:ℤ)-a2 pt2 1 ∈ (ch ℤ L).cy (d+2):=fun σ=>by
  show dK ℤ L (d+1) (a2 σ 1-a2 pt2 1)=0;rw[map_sub,kQ σ,kQ pt2,sub_self]
 let f7:L.obj (d+2) → H ℤ L (d+2):=fun σ=>(ch ℤ L).mkH (a2 σ 1-a2 pt2 1) (o3 σ)
 have k2:f7 pt2=0:=(((ch ℤ L).mZ _ (o3 pt2)).mpr
   ⟨0,by
    show dK ℤ L (d+2) 0=a2 pt2 1-a2 pt2 1
    rw[map_zero,sub_self]⟩)
 have kR:∀ω:L.obj (d+3),
   (aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω))=0:=fun ω=>by
  have kS:(aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • (a2 (L.fc j ω) (1:ℤ)-a2 pt2 1)) ∈
    (ch ℤ L).cy (d+2):=
   bv _ fun j _=>bu _ _ (o3 (L.fc j ω))
  have st:(aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω)) =
    (ch ℤ L).mkH _ kS:=by
   let qm:=((ch ℤ L).bD (d+2)).mkQ
   let g:Fin (d+4) → (ch ℤ L).cy (d+2):=fun j=>(-1:ℤ) ^ j.1 • ⟨a2 (L.fc j ω) 1-a2 pt2 1,
     o3 (L.fc j ω)⟩
   change(aO.sum fun j:Fin (d+4)=>qm (g j))=qm ⟨_,kS⟩;rw[←map_sum qm]
   exact congrArg qm (bk (AddSubmonoidClass.coe_finsetSum g aO))
  rw[st];refine((ch ℤ L).mZ _ kS).mpr ?_
  refine⟨a2 ω (1:ℤ)-a2 pt3 1,?_⟩
  show dK ℤ L (d+2) (a2 ω 1-a2 pt3 1)=_;rw[map_sub,dJ,dJ,←aY]
  refine aS rfl fun j _=> ?_
  rw[mul_one,show L.fc j pt3=pt2 from L.fT v j,←smul_sub];rfl
 have n4:∀a b:ju (d+1) L v,fC a b → f7 a.1=f7 b.1:=by
  rintro a b ⟨ω,h0,h1,hr⟩;have ha:=kR ω;let j0:Fin (d+4):=⟨0,by omega⟩
  let j1:Fin (d+4):=⟨1,by omega⟩
  have gf:(aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω)) =
    ({j0,j1}:Finset (Fin (d+4))).sum fun j=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω):=by
   refine(Finset.sum_subset (Finset.subset_univ _) fun j _ hj=> ?_).symm
   simp only[Finset.mem_insert,bh,Fin.ext_iff] at hj;change ¬(j.1=0 ∨ j.1=1) at hj
   rw[hr j (by omega),k2,smul_zero]
  rw[gf,Finset.sum_pair (fun e=>by cases congrArg Fin.val e)] at ha
  have e0:L.fc j0 ω=b.1:=h0
  have e1:L.fc j1 ω=a.1:=
   (congrArg (fun t=>L.fc t ω) (al (by
    show(1:ℕ)=(1:Fin (d+4)).1
    change 1=1 % (d+4);exact(Nat.mod_eq_of_lt (by omega)).symm))).trans h1
  change(-1:ℤ) ^ 0 • f7 (L.fc j0 ω)+(-1:ℤ) ^ 1 • f7 (L.fc j1 ω)=0 at ha
  rw[e0,e1,pow_zero,pow_one,one_smul,neg_one_smul] at ha
  exact(eq_of_sub_eq_zero (by rwa[sub_eq_add_neg])).symm
 let ψFun:h8 hL (d+1) v → H ℤ L (d+2):=Quotient.lift (fun a=>f7 a.1) n4
 have r7:∀x y,ψFun (x*y)=ψFun x+ψFun y:=fun x y=>
  Quotient.inductionOn₂ x y fun a b=>by
   let c:=(e4 hL a b).choose
   rcases (e4 hL a b).choose_spec with⟨ω,h0,h1,h2,hr⟩
   have kl:ep hL a*ep hL b=ep hL c:=(gr hL a b c).mpr ⟨ω,h0,h1,h2,hr⟩
   change ψFun (ep hL a*ep hL b)=f7 a.1+f7 b.1;rw[kl];change f7 c.1=f7 a.1+f7 b.1;have ha:=kR ω
   let j0:Fin (d+4):=⟨0,by omega⟩;let j1:Fin (d+4):=⟨1,by omega⟩;let j2:Fin (d+4):=⟨2,by omega⟩
   have gf:(aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω)) =
     ({j0,j1,j2}:Finset (Fin (d+4))).sum fun j=>(-1:ℤ) ^ j.1 • f7 (L.fc j ω):=by
    refine(Finset.sum_subset (Finset.subset_univ _) fun j _ hj=> ?_).symm
    simp only[Finset.mem_insert,bh,Fin.ext_iff] at hj;change ¬(j.1=0 ∨ j.1=1 ∨ j.1=2) at hj
    rw[hr j (by omega),k2,smul_zero]
   rw[gf,Finset.sum_insert (by simp[j0,j1,j2,Fin.ext_iff]),
    Finset.sum_insert (by simp[j1,j2,Fin.ext_iff]),bb] at ha
   have e0:L.fc j0 ω=b.1:=h0
   have e1:L.fc j1 ω=c.1:=(congrArg (fun t=>L.fc t ω) (al (ar _).symm)).trans h1
   have e2:L.fc j2 ω=a.1:=(congrArg (fun t=>L.fc t ω) (al (dW (d+1)).symm)).trans h2
   change(-1:ℤ) ^ 0 • f7 (L.fc j0 ω) +
    ((-1:ℤ) ^ 1 • f7 (L.fc j1 ω)+(-1:ℤ) ^ 2 • f7 (L.fc j2 ω))=0 at ha
   rw[e0,e1,e2] at ha;norm_num at ha
   exact eq_of_sub_eq_zero (by
    have:f7 c.1-(f7 a.1+f7 b.1) = -(f7 b.1+(-f7 c.1+f7 a.1)):=by abel
    rw[this,ha,neg_zero])
 let n5:Additive (h8 hL (d+1) v) →+ H ℤ L (d+2):=
  {toFun:=fun u=>ψFun (dx u)
   map_zero':=k2
   map_add':=fun u w=>r7 (dx u) (dx w)}
 refine
  {toFun:=n5
   invFun:=φ
   map_add':=n5.map_add
   left_inv:=fun x=>by
    rcases da (dx x) with⟨a,ha⟩
    have hx:x=dw (ep hL a):=ha.symm;rw[hx]
    have lk:φ (n5 (dw (ep hL a))) =
      gB (a2 a.1 1-a2 pt2 1):=rfl
    rw[lk];simp only[gB,map_sub,a5,one_smul,gJ,sub_zero]
    exact congrArg (fun s=>dw (ep hL s)) (bk rfl)
   right_inv:=fun c=>by
    rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
    let z:L.obj (d+2) →₀ ℤ:=z1
    have vN:n5 (gB z)=z.support.sum fun σ=>z σ • f7 σ:=by
     have D5:gB z=z.support.sum fun σ=>z σ • ab σ:=by
      conv_lhs=>rw[←ad z]
      rw[Finsupp.sum,map_sum]
      exact aS rfl fun σ _=>by
       simp only[gB,a5]
     rw[D5,map_sum];exact aS rfl fun σ _=>map_zsmul n5 (z σ) (ab σ)
    have pc:n5 (φ (bA ⟨z1,hz⟩))=n5 (gB z):=rfl;rw[pc,vN];change _=(ch ℤ L).mkH z1 hz
    let M:ℤ:=z.support.sum fun σ=>z σ
    let z':L.obj (d+2) →₀ ℤ:=z.support.sum fun σ=>z σ • (a2 σ (1:ℤ)-a2 pt2 1)
    have jL:z' ∈ (ch ℤ L).cy (d+2):=bv _ fun σ _=>bu _ _ (o3 σ)
    have zs:(z.support.sum fun σ=>z σ • f7 σ)=(ch ℤ L).mkH z' jL:=by
     let qm:=((ch ℤ L).bD (d+2)).mkQ
     let g:L.obj (d+2) → (ch ℤ L).cy (d+2):=fun σ=>z σ • ⟨a2 σ 1-a2 pt2 1,o3 σ⟩
     change(z.support.sum fun σ=>qm (g σ))=qm ⟨z',jL⟩;rw[←map_sum qm]
     exact congrArg qm (bk (AddSubmonoidClass.coe_finsetSum g z.support))
    rw[zs,eq_comm,←sub_eq_zero]
    have r8:(ch ℤ L).mkH z hz-(ch ℤ L).mkH z' jL =
      (ch ℤ L).mkH (z-z') (bt _ hz jL):=
     (ch ℤ L).mkH_sub z z' hz jL
    rw[r8]
    refine((ch ℤ L).mZ _ _).mpr ?_
    have kc:z-z' = M • a2 pt2 (1:ℤ):=by
     have vO:z=z.support.sum fun σ=>z σ • a2 σ (1:ℤ):=by
      conv_lhs=>rw[←ad z]
      exact aS rfl fun σ _=>by
       rw[ae,smul_eq_mul,mul_one]
     conv_lhs=>arg 1;rw[vO]
     simp only[z',M,smul_sub,aY,bf];abel
    change ∃w:L.obj (d+3) →₀ ℤ,dK ℤ L (d+2) w=z-z';rw[kc]
    rcases Nat.even_or_odd d with⟨r,hr⟩|⟨r,hr⟩
    ·have D6:dK ℤ L (d+1) z =
       (M*(aO.sum fun i:Fin (d+3)=>(-1:ℤ) ^ i.1)) •
        a2 pt1 1:=by
      conv_lhs=>rw[←ad z]
      rw[Finsupp.sum,map_sum,aV,bf]
      refine aS rfl fun σ _=> ?_
      have hs:a2 σ (z σ)=z σ • a2 σ (1:ℤ):=by
       rw[ae,smul_eq_mul,mul_one]
      rw[hs,map_smul,kQ σ,mul_smul]
     have r9:dK ℤ L (d+1) z=0:=hz;rw[D6,jB (d+2),if_pos ⟨r+1,by omega⟩,mul_one] at r9
     have xs:M=0:=by
      simpa[ae] using aj.mp r9 pt1
     exact⟨0,by rw[map_zero,xs,zero_smul]⟩
    ·refine⟨a2 pt3 M,?_⟩
     rw[dJ]
     have h1:(aO.sum fun j:Fin (d+4)=>((-1:ℤ) ^ j.1*M) • a2 (L.fc j pt3) (1:ℤ)) =
       ((aO.sum fun j:Fin (d+4)=>(-1:ℤ) ^ j.1)*M) •
        a2 pt2 1:=by
      rw[aV,bf];exact aS rfl fun j _=>by rw[L.fT]
     rw[h1,jB (d+3),if_pos ⟨r+2,by omega⟩,one_mul]}
abbrev et (m n:ℕ):Type:={γ:Fin (m+1) → Fin (n+1) // StrictMono γ}
lemma gv {m n:ℕ} (h:n < m) (γ:et m n):False:=by
 have:=Fintype.card_le_of_injective γ.1 γ.2.injective;simp only[Fintype.card_fin] at this;omega
lemma gz {m:ℕ} (γ:et m m):γ.1=_root_.id:=dS γ.1 γ.2
def f3 {A:Type v} [AG A] {m a b:ℕ} (θ:Fin (a+1) → Fin (b+1)) (u:et m b → A):et m a → A:=
 fun γ=>if h:StrictMono (θ ∘ γ.1) then u ⟨θ ∘ γ.1,h⟩ else 0
lemma gh {A:Type v} [AG A] {m a b:ℕ} (θ:Fin (a+1) → Fin (b+1)) (u:et m b → A) (γ:et m a)
  (h:StrictMono (θ ∘ γ.1)):f3 θ u γ=u ⟨θ ∘ γ.1,h⟩:=dif_pos h
lemma mL {A:Type v} [AG A] {m a b:ℕ} (θ:Fin (a+1) → Fin (b+1)) (u:et m b → A) (γ:et m a)
  (h:¬StrictMono (θ ∘ γ.1)):f3 θ u γ=0:=dif_neg h
lemma lZ {A:Type v} [AG A] {m a b c:ℕ}
  (dX:Fin (a+1) → Fin (b+1)) (eb:Fin (b+1) → Fin (c+1)) (g4:Monotone eb)
  (u:et m c → A):f3 dX (f3 eb u)=f3 (eb ∘ dX) u:=
 funext fun γ=>by
  dsimp only[f3]
  by_cases h:StrictMono ((eb ∘ dX) ∘ γ.1)
  ·have h':StrictMono (dX ∘ γ.1):=fun x y oP=>by
    by_contra nW;exact not_le_of_gt (h oP) (g4 (le_of_not_gt nW))
   rw[dif_pos h',dif_pos (show StrictMono (eb ∘ (dX ∘ γ.1)) from h),dif_pos h];rfl
  ·by_cases h':StrictMono (dX ∘ γ.1)
   ·rw[dif_pos h',dif_neg (show ¬StrictMono (eb ∘ (dX ∘ γ.1)) from h),dif_neg h]
   ·rw[dif_neg h',dif_neg h]
def lz (A:Type v) [AG A] (m:ℕ):SS0.{v}:=SS0.ofContra (fun n=>et m n → A) (fun θ _=>f3 θ)
  (fun _=>funext fun γ=>dif_pos γ.2)
  (fun dX _ eb g4 u=>lZ dX eb g4 u)
instance instAddCommGroupPEM (A:Type v) [AG A] (m n:ℕ) :
  AG ((lz A m).obj n):=
 Pi.addCommGroup
lemma l7 (R:Type) [CR R] (A:Type v) [AG A] {m:ℕ} (hm:1 ≤ m) :eJ R (lz A m):=by
 let s:∀n,(lz A m).obj n → (lz A m).obj (n+1):=fun n u γ=>
  if h0:(γ.1 0).1=0 then 0
  else u ⟨fun t=>⟨(γ.1 t).1-1,by have:=(γ.1 t).2;omega⟩,fun a b fi=>by
   have en:(γ.1 a).1 < (γ.1 b).1:=γ.2 fi
   have fZ:0 < (γ.1 a).1:=lt_of_lt_of_le (dz h0) (aL.mp (γ.2.monotone (aN a)))
   exact aM.mpr (by dsimp only;omega)⟩
 refine fS R (lz A m) (0:et m 0 → A) s
  (fun n u=>funext fun γ=> ?_)
  (fun _=>funext fun γ=>False.elim (gv (by omega) γ))
  (fun n j u=>funext fun γ=> ?_)
 ·change f3 (0:Fin (n+2)).succAbove (s n u) γ=u γ;rw[gh _ (s n u) γ ((aB 0).comp γ.2)];dsimp only[s]
  have fB:(((0:Fin (n+2)).succAbove ∘ γ.1) 0).1 ≠ 0:=by
   change(γ.1 0).1+1 ≠ 0;omega
  rw[dif_neg fB];rfl
 ·change f3 j.succ.succAbove (s (n+1) u) γ=s n (f3 j.succAbove u) γ
  rw[gh _ (s (n+1) u) γ ((aB j.succ).comp γ.2)]
  have hz:(((j.succ.succAbove ∘ γ.1) 0)).1=0 ↔ (γ.1 0).1=0:=by
   change(j.succ.succAbove (γ.1 0)).1=0 ↔ _
   rw[val_sAbove];split_ifs with en
   ·rfl
   ·rw[ao] at en
    exact⟨False.elim,fun h=>absurd (h ▸ not_lt.mp en) (Nat.not_succ_le_zero _)⟩
  by_cases h0:(γ.1 0).1=0
  ·dsimp only[s];rw[dif_pos (hz.mpr h0),dif_pos h0]
  ·dsimp only[s];rw[dif_neg (mt hz.mp h0),dif_neg h0]
   let γ':et m n:=⟨fun t=>⟨(γ.1 t).1-1,by have:=(γ.1 t).2;omega⟩,fun a b fi=>by
    have en:(γ.1 a).1 < (γ.1 b).1:=γ.2 fi
    have fZ:0 < (γ.1 a).1:=lt_of_lt_of_le (dz h0) (aL.mp (γ.2.monotone (aN a)))
    exact aM.mpr (by dsimp only;omega)⟩
   show u _=f3 j.succAbove u γ'
   change u _=if h:StrictMono (j.succAbove ∘ γ'.1) then u ⟨_,h⟩ else 0
   rw[dif_pos ((aB j).comp γ'.2)];congr 1;apply bk;funext t;apply al
   have fZ:0 < (γ.1 t).1:=lt_of_lt_of_le (dz h0) (aL.mp (γ.2.monotone (aN t)))
   change(j.succ.succAbove (γ.1 t)).1-1=(j.succAbove ⟨(γ.1 t).1-1,_⟩).1
   rw[val_sAbove,val_sAbove];have og:j.succ.1=j.1+1:=rfl
   have rV:(⟨(γ.1 t).1-1,by have:=(γ.1 t).2;omega⟩:Fin (n+1)).1 =
    (γ.1 t).1-1:=rfl
   rw[og,rV];split_ifs <;> omega
def dL {A:Type v} [AG A] {m n:ℕ} (u:et m n → A) (β:et (m+1) n):A:=aO.sum fun j:Fin (m+2)=>
  (-1:ℤ) ^ j.1 • u ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩
lemma fP {A:Type v} [AG A] {m iJ la:ℕ} (θ:Fin (iJ+1) → Fin (la+1)) (hθ:Monotone θ) (u:et m la → A)
  (β:et (m+1) iJ) :
  dL (f3 θ u) β =
   if h:StrictMono (θ ∘ β.1) then dL u ⟨θ ∘ β.1,h⟩ else 0:=by
 by_cases h:StrictMono (θ ∘ β.1)
 ·rw[dif_pos h];dsimp only[dL];refine aS rfl fun j _=> ?_
  rw[gh θ u ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩ (h.comp (aB j))];rfl
 ·rw[dif_neg h];have hn:¬StrictMono (θ ∘ β.1):=h;rw[Fin.strictMono_iff_lt_succ] at hn;push Not at hn
  rcases hn with⟨r,hr⟩
  have ez:θ (β.1 r.castSucc)=θ (β.1 r.succ):=le_antisymm (hθ (β.2 r.castSucc_lt_succ).le) hr
  dsimp only[dL]
  have gf:(aO.sum fun j:Fin (m+2)=>(-1:ℤ) ^ j.1 • f3 θ u
      ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩) =
    ({r.castSucc,r.succ}:Finset (Fin (m+2))).sum fun j=>
     (-1:ℤ) ^ j.1 • f3 θ u
      ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩:=by
   refine(Finset.sum_subset (Finset.subset_univ _) fun j _ hj=> ?_).symm
   simp only[Finset.mem_insert,bh] at hj;have yG:j ≠ r.castSucc:=fun e=>hj (Or.inl e)
   have Ba:j ≠ r.succ:=fun e=>hj (Or.inr e)
   have rB:¬StrictMono (θ ∘ (β.1 ∘ j.succAbove)):=fun qz=>by
    obtain⟨a,ha⟩:=aD yG.symm;obtain⟨b,hb⟩:=aD Ba.symm
    have fi:a < b:=by
     by_contra nW
     exact not_le_of_gt r.castSucc_lt_succ (ha ▸ hb ▸ (aB j).monotone (le_of_not_gt nW))
    exact ne_of_lt (qz fi) (by
     show θ (β.1 (j.succAbove a))=θ (β.1 (j.succAbove b));rw[ha,hb,ez])
   rw[mL θ u ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩ rB,smul_zero]
  rw[gf,Finset.sum_pair (ne_of_lt r.castSucc_lt_succ)]
  have ib:(θ ∘ β.1) ∘ r.castSucc.succAbove=(θ ∘ β.1) ∘ r.succ.succAbove:=by
   funext t
   by_cases h1:t.1 < r.1
   ·have c1:r.castSucc.succAbove t=t.castSucc:=
     Fin.succAbove_of_castSucc_lt _ _ (aM.mpr h1)
    have c2:r.succ.succAbove t=t.castSucc:=
     Fin.succAbove_of_castSucc_lt _ _ (aM.mpr (by change t.1 < r.1+1;omega))
    simp only[cJ,c1,c2]
   ·by_cases h2:t.1=r.1
    ·have c1:r.castSucc.succAbove t=r.succ:=
      (Fin.succAbove_of_le_castSucc _ _ (aL.mpr (by change r.1 ≤ t.1;omega))).trans
       (al (by change t.1+1=r.1+1;omega))
     have c2:r.succ.succAbove t=r.castSucc:=(Fin.succAbove_of_castSucc_lt _ _
       (aM.mpr (by change t.1 < r.1+1;omega))).trans (al h2)
     simp only[cJ,c1,c2,ez.symm]
    ·have c1:r.castSucc.succAbove t=t.succ:=
      Fin.succAbove_of_le_castSucc _ _ (aL.mpr (by change r.1 ≤ t.1;omega))
     have c2:r.succ.succAbove t=t.succ:=
      Fin.succAbove_of_le_castSucc _ _ (aL.mpr (by change r.1+1 ≤ t.1;omega))
     simp only[cJ,c1,c2]
  have kK:f3 θ u
     ⟨β.1 ∘ r.castSucc.succAbove,β.2.comp (aB r.castSucc)⟩ =
    f3 θ u
     ⟨β.1 ∘ r.succ.succAbove,β.2.comp (aB r.succ)⟩:=by
   change(if h1:StrictMono ((θ ∘ β.1) ∘ r.castSucc.succAbove) then
     u ⟨(θ ∘ β.1) ∘ r.castSucc.succAbove,h1⟩ else 0) =
    (if h2:StrictMono ((θ ∘ β.1) ∘ r.succ.succAbove) then
     u ⟨(θ ∘ β.1) ∘ r.succ.succAbove,h2⟩ else 0)
   simp only[ib]
  rw[kK,ap,ao,pow_succ,mul_neg,mul_one,←add_smul,add_neg_cancel,zero_smul]
lemma jC {A:Type v} [AG A] {m n:ℕ} (u:et m n → A) (α:et (m+2) n):dL (dL u) α=0:=by
 dsimp only[dL];simp only[bg,smul_smul]
 let gm:Fin (m+3) → Fin (m+2) → A:=fun i j=>((-1:ℤ) ^ i.1*(-1:ℤ) ^ j.1) •
   u ⟨α.1 ∘ i.succAbove ∘ j.succAbove,α.2.comp ((aB i).comp (aB j))⟩
 change(aO.sum fun i=>aO.sum fun j=>gm i j)=0
 have kt:∀i:Fin (m+3),(aO.sum fun j:Fin (m+2)=>gm i j) =
   ((aO.filter fun j:Fin (m+2)=>j.1 < i.1).sum (gm i)) +
   ((aO.filter fun j:Fin (m+2)=>i.1 ≤ j.1).sum (gm i)):=fun i=>by
  rw[←Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _=>by omega)]
  congr 1;ext j;simp only[aP,Finset.mem_union,aQ,true_and]
  exact iff_of_true trivial (lt_or_ge j.1 i.1)
 simp only[kt,aW,Finset.sum_sigma']
 suffices ez :
   ((aO:Finset (Fin (m+3))).sigma
    fun i=>aO.filter fun j:Fin (m+2)=>j.1 < i.1).sum (fun p=>gm p.1 p.2) =
   -((aO:Finset (Fin (m+3))).sigma fun i=>aO.filter fun j:Fin (m+2)=>i.1 ≤ j.1).sum
     (fun p=>gm p.1 p.2) by
  rw[ez,neg_add_cancel]
 rw[←aX];refine aZ
  (fun p hp=>
   have en:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
   ⟨p.2.castSucc,⟨p.1.1-1,by have:=p.1.2;omega⟩⟩)
  (fun p hp=>by
   have en:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
   exact Finset.mem_sigma.mpr ⟨aP _,
    aQ.mpr ⟨aP _,by change p.2.1 ≤ p.1.1-1;omega⟩⟩)
  (fun gg mb gE mc h=>by
   have h1:gg.2.1 < gg.1.1:=(aQ.mp (Finset.mem_sigma.mp mb).2).2
   have h2:gE.2.1 < gE.1.1:=(aQ.mp (Finset.mem_sigma.mp mc).2).2
   have e1:gg.2.1=gE.2.1:=(congrArg (fun x=>x.1.1) h:gg.2.castSucc.1=gE.2.castSucc.1)
   have e2:gg.1.1-1=gE.1.1-1:=congrArg (fun x=>x.2.1) h
   exact Sigma.ext (al (by omega)) (heq_of_eq (al e1)))
  (fun q hq=>by
   have fL:q.1.1 ≤ q.2.1:=(aQ.mp (Finset.mem_sigma.mp hq).2).2
   exact⟨⟨q.2.succ,⟨q.1.1,by have:=q.2.2;omega⟩⟩,
    Finset.mem_sigma.mpr ⟨aP _,
     aQ.mpr ⟨aP _,by change q.1.1 < q.2.1+1;omega⟩⟩,
    Sigma.ext (al rfl) (heq_of_eq (al rfl))⟩)
  (fun p hp=>by
   have en:p.2.1 < p.1.1:=(aQ.mp (Finset.mem_sigma.mp hp).2).2
   let b:Fin (m+2):=⟨p.1.1-1,by have:=p.1.2;omega⟩
   have hb:b.succ=p.1:=al (by change p.1.1-1+1=p.1.1;omega)
   have fL:p.2 ≤ b:=aL.mpr (by change p.2.1 ≤ p.1.1-1;omega)
   have ib:p.1.succAbove ∘ p.2.succAbove=p.2.castSucc.succAbove ∘ b.succAbove:=by
    funext t;apply al;simp only[cJ,val_sAbove,ap];have vj:p.2.1 ≤ b.1:=aL.mp fL
    have n1:b.1+1=p.1.1:=congrArg Fin.val hb
    split_ifs <;> omega
   dsimp only[gm]
   have D7:(-1:ℤ) ^ p.1.1*(-1:ℤ) ^ p.2.1 =
     -((-1:ℤ) ^ p.2.1*(-1:ℤ) ^ (p.1.1-1)):=by
    conv_lhs=>rw[show p.1.1=(p.1.1-1)+1 by omega,pow_succ]
    ring
   have hu:u ⟨α.1 ∘ p.1.succAbove ∘ p.2.succAbove,α.2.comp ((aB p.1).comp (aB p.2))⟩ =
     u ⟨α.1 ∘ p.2.castSucc.succAbove ∘ b.succAbove,α.2.comp ((aB p.2.castSucc).comp
       (aB b))⟩:=
    congrArg u (bk (congrArg (α.1 ∘ ·) ib))
   rw[hu,D7,neg_smul];rfl)
def rr (A:Type v) [AG A] (m:ℕ):SubSS (lz A m) where
 mem n:={u:et m n → A|∀β:et (m+1) n,dL u β=0}
 face_mem {_} i {u} hu β:=by
  have:=fP i.succAbove (sAboveMono i) u β;change dL (f3 i.succAbove u) β=0
  rw[this];split_ifs with h <;> [exact hu ⟨_,h⟩;rfl]
 degen_mem {_} j {u} hu β:=by
  have:=fP j.predAbove (pAboveMono j) u β;change dL (f3 j.predAbove u) β=0
  rw[this];split_ifs with h <;> [exact hu ⟨_,h⟩;rfl]
def EM (A:Type v) [AG A] (m:ℕ):SS0.{v}:=(rr A m).toSS (lz A m)
def ew (A:Type v) [AG A] (m n:ℕ):(EM A m).obj n:=⟨(0:et m n → A),fun _=>by simp[dL]⟩
lemma kC (A:Type v) [AG A] (m n:ℕ) :(EM A m).pt (ew A m 0) n=ew A m n:=by
 induction n with
 | zero=>rfl
 | succ k ih=>
  change(EM A m).dg 0 ((EM A m).pt (ew A m 0) k)=ew A m (k+1);rw[ih];apply bk;funext _
  change(if h:StrictMono _ then (0:A) else 0)=0;split_ifs <;> rfl
lemma iV (A:Type v) [AG A] {m:ℕ} (hm:1 ≤ m) (x:(EM A m).obj 0) :x=ew A m 0:=
 bk (funext fun γ=>False.elim (gv (by omega) γ))
def fR (A:Type v) [AG A] (m:ℕ):SSHom (lz A m) (EM A (m+1)) where
 app _ u:=⟨dL u,jC u⟩
 map_face i u:=bk (funext fun β=>by
  change dL ((lz A m).fc i u) β =
   if h:StrictMono (i.succAbove ∘ β.1) then dL u ⟨_,h⟩ else 0
  exact fP i.succAbove (sAboveMono i) u β)
 map_degen j u:=bk (funext fun β=>by
  change dL ((lz A m).dg j u) β =
   if h:StrictMono (j.predAbove ∘ β.1) then dL u ⟨_,h⟩ else 0
  exact fP j.predAbove (pAboveMono j) u β)
private lemma gi {k n:ℕ} {γ:Fin (k+1) → Fin (n+1)}
  (h0:0 < (γ 0).1) (hγ:StrictMono γ):StrictMono (aG (0:Fin (n+1)) γ):=by
 intro a b;refine aF ?_ (fun a'=> ?_) a
 ·refine aF (fun h=>absurd h (lt_irrefl 0)) (fun b' _=> ?_) b;simp only[Fin.cons_zero,Fin.cons_succ]
  exact aM.mpr (lt_of_lt_of_le h0 (aL.mp (hγ.monotone (aN b'))))
 ·refine aF (fun h=>absurd h (Nat.not_lt_zero _)) (fun b' h=> ?_) b
  simp only[Fin.cons_succ];exact hγ (Fin.succ_lt_succ_iff.mp h)
lemma m0 (A:Type v) [AG A] {m:ℕ} (n:ℕ) :Surjective ((fR A m).app n):=fun c=>by
 let u:et m n → A:=fun γ=>
  if h0:(γ.1 0).1=0 then 0
  else c.1 ⟨aG 0 γ.1,gi (dz h0) γ.2⟩
 refine⟨u,bk (funext fun β=> ?_)⟩
 change dL u β=c.1 β
 by_cases h0:(β.1 0).1=0
 ·dsimp only[dL];rw[au]
  have mj:(aO.sum fun j:Fin (m+1)=>(-1:ℤ) ^ j.succ.1 •
     u ⟨β.1 ∘ j.succ.succAbove,β.2.comp (aB j.succ)⟩)=0:=
   aT fun j _=>by
    dsimp only[u];have qb:((β.1 ∘ j.succ.succAbove) 0).1=0:=h0;rw[dif_pos qb,smul_zero]
  rw[mj,add_zero,aq,pow_zero,one_smul];dsimp only[u]
  have h1:0 < (β.1 (Fin.succ 0)).1:=by
   have:=aM.mp (β.2 (Fin.succ_pos (0:Fin (m+1))));omega
  rw[dif_neg (show((β.1 ∘ (0:Fin (m+2)).succAbove) 0).1 ≠ 0 from ne_of_gt h1)]
  refine congrArg c.1 (bk (funext fun t=> ?_))
  exact aF (al h0).symm (fun _=>rfl) t
 ·have hα:StrictMono (aG (0:Fin (n+1)) β.1):=
   gi (dz h0) β.2
  have hc:=c.2 ⟨aG 0 β.1,hα⟩;dsimp only[dL] at hc ⊢;rw[au,aq,pow_zero,one_smul] at hc
  have tt:c.1 ⟨aG 0 β.1 ∘ (0:Fin (m+3)).succAbove,_⟩=c.1 β:=rfl
  have nx:(aO.sum fun j:Fin (m+2)=>(-1:ℤ) ^ j.succ.1 •
     c.1 ⟨aG 0 β.1 ∘ j.succ.succAbove,hα.comp (aB j.succ)⟩) =
    -(aO.sum fun j:Fin (m+2)=>
     (-1:ℤ) ^ j.1 • u ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩):=by
   rw[←aX];refine aS rfl fun j _=> ?_
   have rD:0 < (β.1 (j.succAbove 0)).1:=lt_of_lt_of_le (dz h0) (aL.mp (β.2.monotone (aN _)))
   have vP:u ⟨β.1 ∘ j.succAbove,β.2.comp (aB j)⟩ =c.1 ⟨aG 0 (β.1 ∘ j.succAbove),
      gi rD (β.2.comp (aB j))⟩:=dif_neg (ne_of_gt rD)
   rw[vP,ao,pow_succ,mul_neg,mul_one,neg_smul,neg_inj]
   refine congrArg ((-1:ℤ) ^ j.1 • c.1 ·) (bk (funext fun t=> ?_))
   refine aF rfl (fun t'=> ?_) t;simp only[cJ,Fin.succ_succAbove_succ,Fin.cons_succ]
  rw[tt,nx] at hc;exact(eq_of_sub_eq_zero (by rwa[sub_eq_add_neg])).symm
lemma iW {E B:SS0.{v}} (q:SSHom E B) (iE:∀n,AG (E.obj n)) (iB:∀n,AG (B.obj n))
  (vQ:∀ {n} (i:Fin (n+2)) (x y:E.obj (n+1)),
   @Add.add _ (iE n).toAdd (E.fc i x) (E.fc i y) =E.fc i (@Add.add _ (iE (n+1)).toAdd x y))
  (Bp:∀ {n} (j:Fin (n+1)) (x y:E.obj n),
   @Add.add _ (iE (n+1)).toAdd (E.dg j x) (E.dg j y) =E.dg j (@Add.add _ (iE n).toAdd x y))
  (ra:∀ {n} (x y:E.obj n),
   @Add.add _ (iB n).toAdd (q.app n x) (q.app n y) =q.app n (@Add.add _ (iE n).toAdd x y))
  (ei:∀n,Surjective (q.app n)) :
  fM q:=by
 have ji:∀n,q.app n (iE n).zero=(iB n).zero:=fun n=>by
  let:=iE n;let:=iB n;exact add_left_cancel (a:=q.app n 0)
   ((ra 0 0).trans ((congrArg (q.app n) (add_zero 0)).trans (add_zero (q.app n 0)).symm))
 have ms:∀ {n} (j:Fin (n+1)),E.dg j (iE n).zero=(iE (n+1)).zero:=by
  intro n j;let:=iE n;let:=iE (n+1);exact add_left_cancel (a:=E.dg j 0)
   ((Bp j 0 0).trans ((congrArg (E.dg j) (add_zero 0)).trans (add_zero _).symm))
 have mu:∀ {n} (i:Fin (n+2)),E.fc i (iE (n+1)).zero=(iE n).zero:=by
  intro n i;let:=iE n;let:=iE (n+1);exact add_left_cancel (a:=E.fc i 0)
   ((vQ i 0 0).trans ((congrArg (E.fc i) (add_zero 0)).trans (add_zero _).symm))
 let jM:∀ {n} (i:Fin (n+2)),@AddMonoidHom (E.obj (n+1)) (E.obj n)
   (iE (n+1)).toAddZero (iE n).toAddZero:=fun {n} i=>
  {toFun:=E.fc i,map_zero':=mu i,map_add':=fun x y=>(vQ i x y).symm}
 let kT:∀ {n} (j:Fin (n+1)),@AddMonoidHom (E.obj n) (E.obj (n+1))
   (iE n).toAddZero (iE (n+1)).toAddZero:=fun {n} j=>
  {toFun:=E.dg j,map_zero':=ms j,map_add':=fun x y=>(Bp j x y).symm}
 let zt:∀n,@AddMonoidHom (E.obj n) (B.obj n)
   (iE n).toAddZero (iB n).toAddZero:=fun n=>
  {toFun:=q.app n,map_zero':=ji n,map_add':=fun x y=>(ra x y).symm}
 have pd:∀ {n} (j:Fin (n+1)),B.dg j (iB n).zero=(iB (n+1)).zero:=by
  intro n j;rw[←ji n,←q.map_degen,ms,ji]
 have pe:∀ {n} (i:Fin (n+2)),B.fc i (iB (n+1)).zero=(iB n).zero:=by
  intro n i;rw[←ji (n+1),←q.map_face,mu,ji]
 have jN:∀ {n} (j:Fin (n+1)) {w:E.obj (n+1)} {δ:E.obj n},
   q.app (n+1) w=(iB (n+1)).zero → q.app n δ=(iB n).zero →
   q.app (n+1) (@Add.add _ (iE (n+1)).toAdd w (E.dg j δ))=(iB (n+1)).zero:=by
  intro n j w δ lP pf;let:=iB (n+1);rw[←ra,lP,q.map_degen,pf,pd];exact zero_add (iB (n+1)).zero
 have jO:∀ {n} (i:Fin (n+2)) {w:E.obj (n+1)},
   q.app (n+1) w=(iB (n+1)).zero → q.app n (E.fc i w)=(iB n).zero:=by
  intro n i w lP;rw[q.map_face,lP,pe]
 intro n k u b hu D8;let:AG (E.obj (n+1)):=iE (n+1);let:AG (E.obj n):=iE n
 let:AG (B.obj (n+1)):=iB (n+1);let:AG (B.obj n):=iB n;obtain⟨gO,rX⟩:=ei (n+1) b
 let u':{i:Fin (n+2) // i ≠ k} → E.obj n:=fun i=>u i-E.fc i.1 gO
 have vR:E.IsHorn k u':=by
  cases n with
  | zero=>trivial
  | succ m=>
   let:AG (E.obj m):=iE m;intro r s hr hs jY
   have pg:∀ {a} (idx:Fin (a+2)) (x y:E.obj (a+1)),
     let:=iE (a+1);let:=iE a
     E.fc idx (x-y)=E.fc idx x-E.fc idx y:=fun {a} idx x y=>by
    let:=iE (a+1);let:=iE a
    exact eq_sub_of_add_eq ((vQ idx (x-y) y).trans (congrArg (E.fc idx) (sub_add_cancel x y)))
   rw[pg,pg,hu r s hr hs jY];exact congrArg (_ - ·) (E.face_face_lt jY gO)
 have vS:∀ (i:Fin (n+2)) (hi:i ≠ k),q.app n (u' ⟨i,hi⟩)=0:=fun i hi=>by
  change zt n (u ⟨i,hi⟩-E.fc i gO)=0;rw[map_sub];change q.app n (u ⟨i,hi⟩)-q.app n (E.fc i gO)=0
  rw[D8 i hi,q.map_face,rX,sub_self]
 have pass1:∀ (t:ℕ) (ht:t ≤ k.1),∃w:E.obj (n+1),q.app (n+1) w=0 ∧ ∀ (i:Fin (n+2)) (hi:i.1 < t),
    E.fc i w=u' ⟨i,fun e=>by have:=congrArg Fin.val e;omega⟩:=by
  intro t;induction t with
  | zero=>exact fun _=>⟨0,ji (n+1),fun _ hi=>by omega⟩
  | succ r ih=>
   intro D1;obtain⟨w,lP,qg⟩:=ih (by omega);let jr:Fin (n+1):=⟨r,by have:=k.2;omega⟩
   have fB:jr.castSucc ≠ k:=fun e=>by
    have:=congrArg Fin.val e;change r=k.1 at this;omega
   let δ:E.obj n:=u' ⟨jr.castSucc,fB⟩-E.fc jr.castSucc w
   have pf:q.app n δ=0:=by
    have tu:q.app n δ=q.app n (u' ⟨jr.castSucc,fB⟩)-q.app n (E.fc jr.castSucc w):=
     eq_sub_of_add_eq ((ra _ _).trans (congrArg (q.app n) (sub_add_cancel _ _)))
    exact tu.trans (by
     rw[vS jr.castSucc fB,jO jr.castSucc lP]
     exact sub_self (iB n).zero)
   refine⟨w+E.dg jr δ,jN jr lP pf,fun i hi=> ?_⟩
   rw[show E.fc i (w+E.dg jr δ)=E.fc i w+E.fc i (E.dg jr δ) from(vQ i w (E.dg jr δ)).symm]
   by_cases D9:i.1=r
   ·have lH:i=jr.castSucc:=al D9;subst lH;rw[E.face_degen_eq];dsimp only[δ];abel
   ·have l8:i.1 < r:=by omega
    rw[qg i l8]
    cases n with
    | zero=>have:=k.2;omega
    | succ m=>
     let:AG (E.obj m):=iE m;rw[E.face_degen_of_lt i jr l8]
     have h0:E.fc ⟨i.1,by omega⟩ δ=0:=by
      change jM _ (u' _-E.fc jr.castSucc w)=0;rw[map_sub]
      change E.fc _ (u' _)-E.fc _ (E.fc jr.castSucc w)=0;have mv:i < jr.castSucc:=aM.mpr l8
      rw[vR i jr.castSucc (fun e=>by rw[e] at l8;omega) fB mv,
       E.face_face_lt mv w,qg i l8,sub_self]
     rw[h0,show E.dg _ (0:E.obj m)=0 from map_zero (kT _),add_zero]
 obtain⟨zu,tv,tw⟩:=pass1 k.1 le_rfl
 have pass2:∀ (s:ℕ) (hs:s ≤ n+1-k.1),∃w:E.obj (n+1),q.app (n+1) w=0 ∧
   (∀ (i:Fin (n+2)) (hi:i.1 < k.1),
    E.fc i w=u' ⟨i,fun e=>by have:=congrArg Fin.val e;omega⟩) ∧
   (∀ (i:Fin (n+2)) (hi:n+1-s < i.1),
    E.fc i w=u' ⟨i,fun e=>by have:=congrArg Fin.val e;omega⟩):=by
  intro s;induction s with
  | zero=>exact fun _=>⟨zu,tv,tw,fun i hi=>by have:=i.2;omega⟩
  | succ s' ih=>
   intro D2;obtain⟨w,lP,xD,xE⟩:=ih (by omega);let jr:Fin (n+1):=⟨n-s',by omega⟩
   have Da:jr.succ.1=n+1-s':=by change n-s' + 1=n+1-s';omega
   have fB:jr.succ ≠ k:=fun e=>by have:=congrArg Fin.val e;omega
   let δ:E.obj n:=u' ⟨jr.succ,fB⟩-E.fc jr.succ w
   have pf:q.app n δ=0:=by
    have tu:q.app n δ=q.app n (u' ⟨jr.succ,fB⟩)-q.app n (E.fc jr.succ w):=
     eq_sub_of_add_eq ((ra _ _).trans (congrArg (q.app n) (sub_add_cancel _ _)))
    exact tu.trans (by
     rw[vS jr.succ fB,jO jr.succ lP]
     exact sub_self (iB n).zero)
   refine⟨w+E.dg jr δ,jN jr lP pf,fun i hi=> ?_,fun i hi=> ?_⟩
   ·rw[show E.fc i (w+E.dg jr δ)=E.fc i w+E.fc i (E.dg jr δ) from
     (jM i).map_add _ _,xD i hi]
    have l8:i.1 < jr.1:=by change i.1 < n-s';omega
    cases n with
    | zero=>change i.1 < 0-s' at l8;omega
    | succ m=>
     let:AG (E.obj m):=iE m;rw[E.face_degen_of_lt i jr l8]
     have h0:E.fc ⟨i.1,by omega⟩ δ=0:=by
      change jM _ (u' _-E.fc jr.succ w)=0;rw[map_sub];change E.fc _ (u' _)-E.fc _ (E.fc jr.succ w)=0
      have mv:i < jr.succ:=aM.mpr (by omega)
      rw[vR i jr.succ (fun e=>by rw[e] at hi;omega) fB mv,
       E.face_face_lt mv w,xD i hi,sub_self]
     rw[h0,show E.dg _ (0:E.obj m)=0 from map_zero (kT _),add_zero]
   ·rw[show E.fc i (w+E.dg jr δ)=E.fc i w+E.fc i (E.dg jr δ) from(vQ i w (E.dg jr δ)).symm]
    by_cases lH:i.1=jr.succ.1
    ·have:i=jr.succ:=al lH;subst this;rw[E.face_degen_succ];dsimp only[δ];abel
    ·have vT:jr.1+1 < i.1:=by change n-s' + 1 < i.1;omega
     have rY:n+1-s' < i.1:=by omega
     rw[xE i rY]
     cases n with
     | zero=>have:=i.2;omega
     | succ m=>
      let:AG (E.obj m):=iE m;rw[E.face_degen_of_gt i jr vT]
      have h0:E.fc ⟨i.1-1,by have:=i.2;omega⟩ δ=0:=by
       change jM _ (u' _-E.fc jr.succ w)=0;rw[map_sub]
       change E.fc _ (u' _)-E.fc _ (E.fc jr.succ w)=0;have mv:jr.succ < i:=aM.mpr vT
       rw[←vR jr.succ i fB (fun e=>by rw[e] at hi;omega) mv,
        ←E.face_face_lt mv w,xE i rY,sub_self]
      rw[h0,show E.dg _ (0:E.obj m)=0 from map_zero (kT _),add_zero]
 obtain⟨ph,tx,xD,xE⟩:=pass2 (n+1-k.1) le_rfl
 refine⟨gO+ph,fun i hi=> ?_,
  (ra gO ph).symm.trans (by rw[rX,tx];exact add_zero b)⟩
 rw[show E.fc i (gO+ph)=E.fc i gO+E.fc i ph from(jM i).map_add gO ph]
 have ty:i.1 ≠ k.1:=fun e=>hi (al e)
 by_cases en:i.1 < k.1
 ·rw[xD i en];dsimp only[u'];abel
 ·rw[xE i (by have:=k.2;omega)];dsimp only[u'];abel
lemma iL (A:Type v) [AG A] (m:ℕ):fM (fR A m):=by
 have pj:∀ {n} (x y:et (m+1) n → A) (β:et (m+2) n),
   dL (x+y) β=dL x β+dL y β:=fun x y β=>by
  simp only[dL,Pi.add_apply,smul_add,aW]
 have pk:∀ {n} (x:et (m+1) n → A) (β:et (m+2) n),
   dL (-x) β = -dL x β:=fun x β=>by
  simp only[dL,Pi.neg_apply,smul_neg,aX]
 let zv:∀n,AddSubgroup (et (m+1) n → A):=fun n=>
  {carrier:=(rr A (m+1)).mem n
   zero_mem':=fun _=>by simp[dL]
   add_mem':=fun {x y} hx hy β=>by
    show dL (x+y) β=0;rw[pj,hx β,hy β,add_zero]
   neg_mem':=fun {x} hx β=>by
    show dL (-x) β=0;rw[pk,hx β,neg_zero]}
 let iB:∀n,AG ((EM A (m+1)).obj n):=fun n=>(zv n).toAddCommGroup
 exact iW (fR A m) (fun _=>Pi.addCommGroup) iB
  (fun _ x y=>funext fun _=>by
   change(if h:StrictMono _ then x _ else 0)+(if h:StrictMono _ then y _ else 0) =
    if h:StrictMono _ then x _+y _ else 0
   split_ifs <;> simp)
  (fun _ x y=>funext fun _=>by
   change(if h:StrictMono _ then x _ else 0)+(if h:StrictMono _ then y _ else 0) =
    if h:StrictMono _ then x _+y _ else 0
   split_ifs <;> simp)
  (fun {n} x y=>bk (funext fun β=>by
   let x0:et m n → A:=x;let y0:et m n → A:=y;show dL x0 β+dL y0 β=dL (x0+y0) β
   simp only[dL,Pi.add_apply,smul_add,aW]))
  (m0 A)
lemma kh {E B:SS0.{v}} {q:SSHom E B} (hq:fM q) (hB:IsKan B) :IsKan E:=fun n k u _ hu _=>by
 have Db:B.IsHorn k (fun i=>q.app n (u i)):=by
  cases n with
  | zero=>trivial
  | succ _=>intro r s hr hs jY;rw[←q.map_face,←q.map_face,hu r s hr hs jY]
 obtain⟨b,hb,_⟩:=hB n k (fun i=>q.app n (u i)) dj Db (fun _ _=>rfl)
 obtain⟨e,he,_⟩:=hq n k u b hu (fun i hi=>(hb i hi).symm);exact⟨e,he,rfl⟩
lemma jw {p:ℕ} (hp:p.Prime) {A:Type v} [AG A] (lA:∀a:A,∃m:ℕ,p.Coprime m ∧ m • a=0) :
  eJ (e7 p hp) (EM A 1):=by
 classical
 let R:=e7 p hp;let K:=EM A 1;have Dc:∀x:K.obj 0,x=ew A 1 0:=iV A le_rfl
 let j7:∀ {k:ℕ} {a b:Fin (k+1)},a < b → et 1 k:=fun {_} {a b} fi=>
  ⟨fun t=>if t.1=0 then a else b,fun r s jY=>by
   fin_cases r <;> fin_cases s <;> simp at jY ⊢;exact fi⟩
 let c0:∀ {k:ℕ},K.obj k → Fin (k+1) → A:=fun c t=>
  if ht:t.1=0 then 0
  else c.1 (j7 (Fin.pos_iff_ne_zero.mpr fun e=>ht (congrArg Fin.val e)))
 have pl:∀ {k:ℕ} (c:K.obj k) (γ:et 1 k),
   c.1 γ=c0 c (γ.1 1)-c0 c (γ.1 0):=fun {k} c γ=>by
  have en:γ.1 0 < γ.1 1:=γ.2 (by norm_num)
  by_cases h0:(γ.1 0).1=0
  ·have h1:(γ.1 1).1 ≠ 0:=by have:=aM.mp en;omega
   dsimp only[c0];rw[dif_pos h0,dif_neg h1,sub_zero]
   refine congrArg c.1 (bk (funext fun t=> ?_))
   fin_cases t
   ·exact al h0
   ·rfl
  ·have vU:(0:Fin (k+1)) < γ.1 0:=
    Fin.pos_iff_ne_zero.mpr fun e=>h0 (congrArg Fin.val e)
   have h1:(γ.1 1).1 ≠ 0:=by have:=aM.mp en;omega
   let β:et 2 k:=⟨fun t=>if t.1=0 then 0 else if t.1=1 then γ.1 0 else γ.1 1,
    fun r s jY=>by
     fin_cases r <;> fin_cases s <;> simp at jY ⊢
     exacts [vU,lt_trans vU en,en]⟩
   have pm:=c.2 β;dsimp only[dL] at pm;rw[aA] at pm
   have e0:c.1 ⟨β.1 ∘ (0:Fin 3).succAbove,β.2.comp (aB 0)⟩ =
     c.1 γ:=
    congrArg c.1 (bk (funext fun t=>by fin_cases t <;> rfl))
   have e1:c.1 ⟨β.1 ∘ (1:Fin 3).succAbove,β.2.comp (aB 1)⟩ =
     c0 c (γ.1 1):=by
    dsimp only[c0];rw[dif_neg h1]
    exact congrArg c.1 (bk (funext fun t=>by fin_cases t <;> rfl))
   have e2:c.1 ⟨β.1 ∘ (2:Fin 3).succAbove,β.2.comp (aB 2)⟩ =
     c0 c (γ.1 0):=by
    dsimp only[c0];rw[dif_neg h0]
    exact congrArg c.1 (bk (funext fun t=>by fin_cases t <;> rfl))
   rw[e0,e1,e2] at pm
   simp only[aq,ar,Fin.val_two,pow_zero,pow_one,even_two,
    Even.neg_pow,one_pow,one_smul,neg_one_smul] at pm
   exact eq_of_sub_eq_zero (by
    have:c.1 γ-(c0 c (γ.1 1)-c0 c (γ.1 0)) =
     c.1 γ + -c0 c (γ.1 1)+c0 c (γ.1 0):=by abel
    rw[this,pm])
 let gF:∀ {k:ℕ},A → K.obj k → K.obj (k+1):=fun {k} g c=>
  let val:Fin (k+2) → A:=aG 0 (fun t=>g+c0 c t)
  ⟨fun γ=>val (γ.1 1)-val (γ.1 0),fun β=>by
   dsimp only[dL];rw[aA]
   simp only[aq,ar,Fin.val_two,pow_zero,pow_one,even_two,
    Even.neg_pow,one_pow,one_smul,neg_one_smul,cJ]
   change(val (β.1 2)-val (β.1 1)) + -(val (β.1 2)-val (β.1 0)) +(val (β.1 1)-val (β.1 0))=0
   abel⟩
 have pn:∀ {k:ℕ} (g:A) (c:K.obj k),K.fc 0 (gF g c)=c:=fun g c=>by
  apply bk;funext γ
  change(if h:StrictMono ((0:Fin _).succAbove ∘ γ.1) then (gF g c).1 ⟨_,h⟩ else 0) =
   c.1 γ
  rw[dif_pos ((aB 0).comp γ.2),pl c γ];change(g+c0 c (γ.1 1))-(g+c0 c (γ.1 0))=_;abel
 have po:∀ {m:ℕ} (g:A) (c:K.obj (m+1)),
   K.fc 1 (gF g c)=gF (g+c0 c 1) (K.fc 0 c):=fun {m} g c=>by
  apply bk;funext γ
  change(if h:StrictMono ((1:Fin (m+3)).succAbove ∘ γ.1) then
    (gF g c).1 ⟨_,h⟩ else 0)=(gF (g+c0 c 1) (K.fc 0 c)).1 γ
  rw[dif_pos ((aB 1).comp γ.2)]
  have kK:∀t:Fin (m+2),
    aG (α:=fun _=>A) 0 (fun s:Fin (m+2)=>g+c0 c s) ((1:Fin (m+3)).succAbove t) =
    aG (α:=fun _=>A) 0
     (fun s:Fin (m+1)=>(g+c0 c 1)+c0 (K.fc 0 c) s) t:=fun t=>by
   by_cases nl:t=0
   ·subst nl;rfl
   ·obtain⟨s,rfl⟩:=Fin.eq_succ_of_ne_zero nl
    have iR:(1:Fin (m+3)).succAbove s.succ=s.succ.succ:=by
     rw[show(1:Fin (m+3))=(0:Fin (m+2)).succ from rfl,Fin.succ_succAbove_succ];rfl
    rw[iR,Fin.cons_succ,Fin.cons_succ]
    by_cases lQ:s.1=0
    ·cases (al lQ:s=0)
     have qc:c0 (K.fc 0 c) 0=0:=dif_pos rfl;rw[qc,add_zero];rfl
    ·have o4:(0:Fin (m+1)) < s:=
      Fin.pos_iff_ne_zero.mpr fun e=>lQ (congrArg Fin.val e)
     have h2:c0 (K.fc 0 c) s=(K.fc 0 c).1 (j7 o4):=dif_neg lQ
     have nE:(1:Fin (m+2)) < s.succ:=
      aM.mpr (by change 1 < s.1+1;omega)
     have kO:(K.fc 0 c).1 (j7 o4)=c.1 (j7 nE):=by
      change(if h:StrictMono ((0:Fin (m+2)).succAbove ∘ _) then c.1 ⟨_,h⟩ else 0)=_
      rw[dif_pos ((aB 0).comp (j7 o4).2)]
      exact congrArg c.1 (bk (funext fun u=>by fin_cases u <;> rfl))
     have oD:(j7 nE).1 1=s.succ:=rfl;have ow:(j7 nE).1 0=1:=rfl;rw[h2,kO,pl c (j7 nE),oD,ow];abel
  exact congrArg₂ (· - ·) (kK (γ.1 1)) (kK (γ.1 0))
 have o5:∀ {m:ℕ} (j:Fin (m+1)) (g:A) (c:K.obj (m+1)),
   K.fc j.succ.succ (gF g c)=gF g (K.fc j.succ c):=fun {m} j g c=>by
  apply bk;funext γ
  change(if h:StrictMono (j.succ.succ.succAbove ∘ γ.1) then (gF g c).1 ⟨_,h⟩ else 0) =
   (gF g (K.fc j.succ c)).1 γ
  rw[dif_pos ((aB j.succ.succ).comp γ.2)]
  have kK:∀t:Fin (m+2),
    aG (α:=fun _=>A) 0 (fun s:Fin (m+2)=>g+c0 c s) (j.succ.succ.succAbove t) =
    aG (α:=fun _=>A) 0
     (fun s:Fin (m+1)=>g+c0 (K.fc j.succ c) s) t:=fun t=>by
   by_cases nl:t=0
   ·subst nl;rfl
   ·obtain⟨s,rfl⟩:=Fin.eq_succ_of_ne_zero nl
    rw[Fin.succ_succAbove_succ,Fin.cons_succ,Fin.cons_succ];congr 1
    by_cases lQ:s.1=0
    ·cases (al lQ:s=0)
     have h1:c0 c (j.succ.succAbove 0)=0:=dif_pos rfl;have h2:c0 (K.fc j.succ c) 0=0:=dif_pos rfl
     rw[h1,h2]
    ·have og:(j.succ.succAbove s).1 ≠ 0:=by
      rw[val_sAbove];split_ifs <;> omega
     have h1:c0 c (j.succ.succAbove s) =
       c.1 (j7 (Fin.pos_iff_ne_zero.mpr fun e=>og (congrArg Fin.val e))):=
      dif_neg og
     have o4:(0:Fin (m+1)) < s:=Fin.pos_iff_ne_zero.mpr fun e=>lQ (congrArg Fin.val e)
     have h2:c0 (K.fc j.succ c) s=(K.fc j.succ c).1 (j7 o4):=dif_neg lQ;rw[h1,h2]
     change _=if h:StrictMono (j.succ.succAbove ∘ _) then c.1 ⟨_,h⟩ else 0
     rw[dif_pos ((aB j.succ).comp (j7 o4).2)]
     exact congrArg c.1 (bk (funext fun u=>by fin_cases u <;> rfl))
  exact congrArg₂ (· - ·) (kK (γ.1 1)) (kK (γ.1 0))
 intro n;refine⟨?_,?_⟩
 ·rw[←LinearMap.ker_eq_bot,eq_bot_iff];intro cl rb
  rcases bz _ cl with⟨⟨z1,hz⟩,rfl⟩
  let z:K.obj n →₀ R:=z1
  cases n with
  | zero=>
   have vV:z=a2 (ew A 1 0) (z (ew A 1 0)):=
    ai fun x=>by rw[Dc x,Finsupp.single_eq_same]
   change dP R K.toPt 0 ((ch R K).mkH z1 hz)=0 at rb;rw[dP,Ch.Hom.hY,Ch.mZ] at rb
   rcases rb with⟨w1,hw⟩
   have sD:dK R Pt.{v} 0 w1=0:=by
    let w:Pt.{v}.obj 1 →₀ R:=w1;show dK R Pt.{v} 0 w=0;refine a6 w (map_zero _)
     (fun a b ha hb=>by rw[map_add,ha,hb,add_zero]) fun u r=>by
     rw[dJ,az];have tz:Pt.{v}.fc 0 u=dj:=rfl;have zw:Pt.{v}.fc 1 u=dj:=rfl;rw[tz,zw]
     simp only[aq,ar,pow_zero,pow_one,one_mul,neg_one_mul,neg_smul];exact add_neg_cancel _
   let r0:R:=z (ew A 1 0)
   have hm:a3 R R (K.toPt.app 0) z =
     a2 (K.toPt.app 0 (ew A 1 0)) r0:=by
    have Dd:z=a2 (ew A 1 0) r0:=vV
    exact(congrArg (a3 R R (K.toPt.app 0)) Dd).trans (dI (K.toPt.app 0) (ew A 1 0) r0)
   have h0:z (ew A 1 0)=0:=by
    have:a2 dj (z (ew A 1 0))=0:=hm.symm.trans (hw.symm.trans sD);simpa using aj.mp this dj
   exact((ch R K).mZ z1 hz).mpr
    ⟨0,by change dK R K 0 0=z;rw[map_zero,vV,h0,Finsupp.single_zero]⟩
  | succ m=>
   let S:Finset A:=z.support.biUnion fun c=>(aO:Finset (et 1 (m+1))).image c.1
   let G:AddSubgroup A:=AddSubgroup.closure (S:Set A);have jG:=fX hp lA S;have:Finite G:=jG.1
   let:Fintype G:=Fintype.ofFinite G;have io:dy G=dm G:=Nat.card_eq_fintype_card
   obtain⟨uN,De⟩:=iy hp (io ▸ jG.2);let km:R:=↑uN⁻¹
   have vW:(dm G:R)*km=1:=by
    change(dm G:R)*↑uN⁻¹ = 1;rw[←De];exact uN.mul_inv
   let avg:∀ {k:ℕ},(K.obj k →₀ R) →ₗ[R] (K.obj (k+1) →₀ R):=fun {_}=>
    a4 R fun c=>(aO:Finset G).sum fun g=>a2 (gF g.1 c) km
   have n6:∀ {k:ℕ} (c:K.obj k) (r:R),
     avg (a2 c r) =
      (aO:Finset G).sum fun g=>a2 (gF g.1 c) (r*km):=
    fun c r=>by
     simp only[avg,a5,bg,ae,smul_eq_mul]
   have zx:∀c ∈ z.support,dK R K (m+1) (avg (a2 c (z c))) +
      avg (dK R K m (a2 c (z c)))=a2 c (z c):=by
    intro c hc
    have Df:c0 c 1 ∈ G:=by
     dsimp only[c0];split_ifs
     ·exact G.zero_mem
     ·exact dG (bj.mpr
       ⟨c,hc,bi c.1 (aP _)⟩)
    rw[n6,map_sum]
    have mO:((aO:Finset G).sum fun g=>dK R K (m+1) (a2 (gF g.1 c) (z c*km))) =
      (aO:Finset (Fin (m+3))).sum fun i=>(aO:Finset G).sum fun g=>
        ((-1:R) ^ i.1) • a2 (K.fc i (gF g.1 c)) (z c*km):=by
     rw[be];refine aS rfl fun g _=> ?_
     rw[dJ];refine aS rfl fun i _=> ?_
     simp only[ae,smul_eq_mul,mul_one]
    rw[mO,au,au]
    have nl:((aO:Finset G).sum fun g:G=>((-1:R) ^ (0:Fin (m+3)).1) •
       a2 (K.fc 0 (gF g.1 c)) (z c*km)) =
      a2 c (z c):=by
     simp only[aq,pow_zero,one_smul,pn,b5,b4]
     rw[show dm G • a2 c (z c*km) =
       a2 c ((dm G:R)*(z c*km)) by
      rw[←Nat.cast_smul_eq_nsmul R,ae,smul_eq_mul]]
     refine congrArg (a2 c) ?_
     have hr:(dm G:R)*(z c*km)=z c*((dm G:R)*km):=
      by ring
     rw[hr,vW,mul_one]
    have zy:((aO:Finset G).sum fun g:G=>((-1:R) ^ ((0:Fin (m+2)).succ).1) •
       a2 (K.fc ((0:Fin (m+2)).succ) (gF g.1 c)) (z c*km)) =
      -avg (a2 (K.fc 0 c) (z c)):=by
     rw[n6,←aX];have Dg:(0:Fin (m+2)).succ=1:=rfl;simp only[Dg,ar,pow_one,neg_one_smul,po]
     exact Fintype.sum_equiv (Equiv.addRight (⟨c0 c 1,Df⟩:G)) _ _ fun _=>rfl
    have Dh:((aO:Finset (Fin (m+1))).sum fun j=>(aO:Finset G).sum fun g:G=>
       ((-1:R) ^ j.succ.succ.1) • a2 (K.fc j.succ.succ (gF g.1 c)) (z c*km)) =
      -(aO:Finset (Fin (m+1))).sum fun j=>
       avg (((-1:R) ^ j.succ.1*z c) • a2 (K.fc j.succ c) 1):=by
     rw[←aX];refine aS rfl fun j _=> ?_
     rw[map_smul,n6,bg,←aX]
     refine aS rfl fun g _=> ?_
     simp only[o5,ao,pow_succ,ae,smul_eq_mul,one_mul,←Finsupp.single_neg];congr 1;ring
    have sL:avg (dK R K m (a2 c (z c))) =avg (a2 (K.fc 0 c) (z c)) +
       (aO:Finset (Fin (m+1))).sum fun j=>
        avg (((-1:R) ^ j.succ.1*z c) • a2 (K.fc j.succ c) 1):=by
     rw[dJ,au,map_add,map_sum,aq,pow_zero,one_mul,ae,smul_eq_mul,mul_one]
    rw[nl,zy,Dh,sL];abel
   refine((ch R K).mZ _ _).mpr ?_
   refine⟨avg z,?_⟩
   change dK R K (m+1) (avg z)=z
   have vX:dK R K (m+1) (avg z)+avg (dK R K m z)=z:=by
    have Bq:z=z.support.sum fun c=>a2 c (z c):=(ad z).symm
    calc
     dK R K (m+1) (avg z)+avg (dK R K m z)
       = dK R K (m+1) (avg (z.support.sum fun c=>a2 c (z c))) +
         avg (dK R K m (z.support.sum fun c=>a2 c (z c))):=by
        rw[←Bq]
     _ = z.support.sum fun c=>(dK R K (m+1) (avg (a2 c (z c))) +
         avg (dK R K m (a2 c (z c)))):=by
        simp only[map_sum,←aW]
     _ = z.support.sum fun c=>a2 c (z c):=aS rfl zx
     _ = z:=Bq.symm
   have r9:dK R K m z=0:=hz;rw[r9,map_zero,add_zero] at vX;exact vX
 ·intro cp
  cases n with
  | zero=>
   rcases bz _ cp with⟨⟨zp1,_⟩,rfl⟩
   let zp:Pt.{v}.obj 0 →₀ R:=zp1;have vY:zp=a2 dj (zp dj):=ai fun ⟨⟩=>Finsupp.single_eq_same.symm
   let r0:R:=zp dj
   refine⟨(ch R K).mkH (a2 (ew A 1 0) r0) trivial,?_⟩
   refine((ea R K.toPt).hY (a2 (ew A 1 0) r0) trivial).trans ?_
   refine congrArg bA (bk ?_)
   show a3 R R (K.toPt.app 0) (a2 (ew A 1 0) r0)=zp
   exact(dI (K.toPt.app 0) (ew A 1 0) r0).trans vY.symm
  | succ m=>
   have:=(go R).2 m;exact⟨0,du _ _⟩
lemma jD {p:ℕ} (hp:p.Prime) {A:Type v} [AG A] (lA:∀a:A,∃k:ℕ,p.Coprime k ∧ k • a=0) :
  ∀m:ℕ,1 ≤ m → eJ (e7 p hp) (EM A m):=by
 intro m;induction m with
 | zero=>intro h;omega
 | succ k ih=>
  intro _
  by_cases uO:k=0
  ·subst uO;exact jw hp lA
  ·have o0:1 ≤ k:=by omega
   have mi:∀eD:(EM A (k+1)).obj 0,
     eJ (e7 p hp) ((fj (fR A k) eD).toSS (lz A k)):=fun eD=>by
    rw[iV A (by omega) eD];let F:=(fj (fR A k) (ew A (k+1) 0)).toSS (lz A k)
    let f:SSHom (EM A k) F:=
     {app:=fun n x=>⟨x.1,by
       show(fR A k).app n x.1=(EM A (k+1)).pt (ew A (k+1) 0) n
       rw[kC];exact bk (funext x.2)⟩
      map_face:=fun _ _=>rfl
      map_degen:=fun _ _=>rfl}
    let g:SSHom F (EM A k):=
     {app:=fun n y=>⟨y.1,fun β=>by
       have hy:(fR A k).app n y.1=ew A (k+1) n:=y.2.trans (kC A (k+1) n)
       exact congrFun (congrArg bl hy) β⟩
      map_face:=fun _ _=>rfl
      map_degen:=fun _ _=>rfl}
    intro n;have hh:=dY (e7 p hp) f g (fun _ _=>rfl) (fun _ _=>rfl) n
    have gC:∀x,dP (e7 p hp) F.toPt n (dP (e7 p hp) f n x) =
      dP (e7 p hp) (EM A k).toPt n x:=fun x=>
     (LinearMap.congr_fun (e5 (e7 p hp) F.toPt f n) x).symm
    exact(Function.Bijective.of_comp_iff (dP (e7 p hp) F.toPt n) hh).mp
     (by simpa[Function.comp_def,gC] using ih o0 n)
   have hq:=eW (e7 p hp) (fR A k)
    (iL A k) mi
   have zz:=l7 (e7 p hp) A o0;intro n;have gC:(dP (e7 p hp) (EM A (k+1)).toPt n).comp
     (dP (e7 p hp) (fR A k) n)=dP (e7 p hp) (lz A k).toPt n:=
    (e5 (e7 p hp) (EM A (k+1)).toPt (fR A k) n).symm
   have hc:Bijective ⇑((dP (e7 p hp) (EM A (k+1)).toPt n).comp
     (dP (e7 p hp) (fR A k) n)):=by rw[gC];exact zz n
   exact(Function.Bijective.of_comp_iff _ (hq n)).mp hc
lemma kD {p d:ℕ} (hp:p.Prime) {L:SS0.{v}} (hL:IsKan L) (v:L.obj 0)
  (dN:∀q < d+2,∀x:L.obj q,x=L.pt v q)
  (lA:∀a:Additive (h8 hL (d+1) v),∃m:ℕ,p.Coprime m ∧ m • a=0) :
  ∃ (L':SS0.{v}) (mG:IsKan L') (v':L'.obj 0),
   (∀y:L'.obj 0,y=v') ∧
   (∀k ≤ d+1,Ss (h8 mG k v')) ∧
   (∀k,d+2 ≤ k → Nonempty (h8 mG k v' ≃* h8 hL k v)) ∧
   (∀n,Nonempty (H (e7 p hp) L' n ≃ₗ[e7 p hp] H (e7 p hp) L n)):=by
 let A:Type v:=Additive (h8 hL (d+1) v);let ab:L.obj (d+2) → A:=fun σ=>dw (jq hL dN σ)
 have gJ:ab (L.pt v (d+2))=0:=congrArg dw (jv hL dN)
 let mw:SSHom L (EM A (d+2)):=
  {app:=fun n x=>⟨fun γ=>ab (L.pM γ.1 γ.2.monotone x),fun β=>by
    dsimp only[dL]
    have ez:∀j:Fin (d+4),L.pM (β.1 ∘ j.succAbove) (β.2.comp (aB j)).monotone x =
       L.fc j (L.pM β.1 β.2.monotone x):=
     fun j=>(L.pullMono_face_left β.1 β.2.monotone j x).symm
    simp only[ez];exact jA hL dN _⟩
   map_face:=fun i x=>bk (funext fun γ=>by
    change ab (L.pM γ.1 γ.2.monotone (L.fc i x)) =
     if h:StrictMono (i.succAbove ∘ γ.1) then ab (L.pM _ _ x) else 0
    rw[dif_pos ((aB i).comp γ.2)]
    exact congrArg ab (L.pullMono_face_right γ.1 γ.2.monotone i x).symm)
   map_degen:=fun j x=>bk (funext fun γ=>by
    change ab (L.pM γ.1 γ.2.monotone (L.dg j x)) =
     if h:StrictMono (j.predAbove ∘ γ.1) then ab (L.pM _ _ x) else 0
    rw[←L.pullMono_degen j x,L.pullMono_comp]
    by_cases h:StrictMono (j.predAbove ∘ γ.1)
    ·rw[dif_pos h]
    ·rw[dif_neg h]
     have m2:=L.not_isNonDeg_of_not_strictMono _ ((pAboveMono j).comp γ.2.monotone) h x
     simp only[IsNonDeg,not_forall,Classical.not_not] at m2
     rcases m2 with⟨r,y,hy⟩
     rw[←hy,dN (d+1) (by omega) y,L.degen_pt,gJ])}
 let L':=sr (fR A (d+1)) mw;let pr:SSHom L' L:=lu (fR A (d+1)) mw;have mH:fM pr:=i8 (iL A (d+1)) mw
 have mG:IsKan L':=kh mH hL
 have jP:∀ {a b:ℕ} (θ:Fin (a+1) → Fin (b+1)) (hθ:Monotone θ),
   L.pM θ hθ (L.pt v b)=L.pt v a:=fun {a b} θ hθ=>by
  have cMono:∀r,Monotone (fun _:Fin (r+1)=>(0:Fin 1)):=fun _ _ _ _=>le_rfl
  have hb:∀r,L.pt v r=L.pM (fun _=>(0:Fin 1)) (cMono r) v:=fun r=>by
   induction r with
   | zero=>
    exact(L.pullMono_id v).symm.trans (L.pG monotone_id (cMono 0) (fun t=>Fin.eq_zero t) v)
   | succ r' ih=>
    change L.dg 0 (L.pt v r')=_;rw[ih,←L.pullMono_degen 0,L.pullMono_comp];rfl
  rw[hb b,hb a,L.pullMono_comp];rfl
 have jQ:∀n,mw.app n (L.pt v n)=ew A (d+2) n:=fun n=>
  bk (funext fun γ=>by
   change ab (L.pM γ.1 γ.2.monotone (L.pt v n))=0
   rw[jP,gJ])
 have is:∀n,(fR A (d+1)).app n 0=ew A (d+2) n:=fun n=>
  bk (funext fun _=>by
   change dL (0:et (d+1) n → A) _=0;simp[dL])
 let v':L'.obj 0:=⟨(v,0),(is 0).trans (jQ 0).symm⟩
 have kW:∀n,L'.pt v' n=⟨(L.pt v n,0),(is n).trans (jQ n).symm⟩:=
  fun n=>by
   induction n with
   | zero=>rfl
   | succ k ih=>
    change L'.dg 0 (L'.pt v' k)=_;rw[ih];refine bk (dq rfl (funext ?_))
    intro _;change(if h:StrictMono _ then (0:A) else 0)=0;split_ifs <;> rfl
 have pp:∀y:L'.obj 0,y=v':=fun y=>
  bk (dq (dN 0 (by omega) y.1.1)
   (funext fun γ=>False.elim (gv (by omega) γ)))
 have vZ:∀n,Bijective (dP (e7 p hp) pr n):=by
  refine eW (e7 p hp) pr mH fun dM=> ?_
  rw[dN 0 (by omega) dM];let F:=(fj pr v).toSS L'
  let f:SSHom (EM A (d+1)) F:=
   {app:=fun n c=>⟨⟨(L.pt v n,c.1),
     (bk (funext fun β=>c.2 β)).trans (jQ n).symm⟩,rfl⟩
    map_face:=fun i _=>bk (bk (dq (L.fT v i).symm rfl))
    map_degen:=fun j _=>bk (bk (dq (L.degen_pt v j).symm rfl))}
  let g:SSHom F (EM A (d+1)):=
   {app:=fun n y=>⟨y.1.1.2,fun β=>by
     have Di:y.1.1.1=L.pt v n:=y.2;have xF:=y.1.2;rw[Di,jQ n] at xF
     exact congrFun (congrArg bl xF) β⟩
    map_face:=fun _ _=>rfl
    map_degen:=fun _ _=>rfl}
  intro n;have hh:=dY (e7 p hp) f g
   (fun _ _=>rfl)
   (fun _ y=>bk (bk (dq y.2.symm rfl))) n
  have gC:∀z,dP (e7 p hp) F.toPt n (dP (e7 p hp) f n z) =
    dP (e7 p hp) (EM A (d+1)).toPt n z:=fun z=>
   (LinearMap.congr_fun (e5 (e7 p hp) F.toPt f n) z).symm
  exact(Function.Bijective.of_comp_iff (dP (e7 p hp) F.toPt n) hh).mp
   (by simpa[Function.comp_def,gC] using jD hp lA (d+1) (by omega) n)
 have js:∀ {k:ℕ},d+1 < k+1 → ∀u:(lz A (d+1)).obj (k+1),
   (∀i:Fin (k+2),(lz A (d+1)).fc i u=0) → u=0:=fun en u tz=>by
  funext γ;obtain⟨i,hi⟩:=eh en γ.1;obtain⟨η,_,hη⟩:=ed γ.2.monotone hi
  have o6:StrictMono η:=fun a b fi=>
   (aB i).lt_iff_lt.mp (by rw[←hη a,←hη b];exact γ.2 fi)
  have qe:=congrFun (tz i) ⟨η,o6⟩
  change(if h:StrictMono (i.succAbove ∘ η) then u ⟨_,h⟩ else 0)=0 at qe
  rw[dif_pos ((aB i).comp o6)] at qe;exact(congrArg u (bk (funext hη))).trans qe
 have lr:∀ {m:ℕ},d+2 < m+1 → ∀x:L.obj (m+1),
   (∀i:Fin (m+2),L.fc i x=L.pt v m) →
    mw.app (m+1) x=ew A (d+2) (m+1):=fun en x m6=>by
  apply bk;funext γ;obtain⟨i,hi⟩:=eh en γ.1;obtain⟨η,lJ,hη⟩:=ed γ.2.monotone hi
  change ab (L.pM γ.1 γ.2.monotone x)=0
  rw[L.pG γ.2.monotone ((sAboveMono i).comp lJ) hη,L.pullMono_face_right η lJ i x,m6 i,jP,gJ]
 have tA:∀ {k:ℕ} (i:Fin (k+2)),
   (lz A (d+1)).fc i (0:et (d+1) (k+1) → A)=0:=fun _=>funext fun _=>by
  change(if h:StrictMono _ then (0:A) else 0)=0;split_ifs <;> rfl
 have kP:∀k ≤ d+1,Ss (h8 mG k v'):=fun k hk=>by
  refine dv fun q1 q2=> ?_
  suffices h1:∀q:h8 mG k v',q=1 by rw[h1 q1,h1 q2]
  intro q;rcases da q with⟨s,rfl⟩
  change ep mG s=1;rw[eK]
  have tz:∀i:Fin (k+2),(lz A (d+1)).fc i s.1.1.2=0:=fun i=>by
   have h1:=congrArg (fun z:L'.obj k=>z.1.2) (s.2 i)
   have h2:=congrArg (fun z:L'.obj k=>z.1.2) (kW k);exact h1.trans h2
  by_cases en:k < d
  ·have hs:s=gT k L' v':=bk (by
    refine Eq.trans ?_ (kW (k+1)).symm
    exact bk (dq (dN (k+1) (by omega) s.1.1.1)
     (funext fun γ=>False.elim (gv (by omega) γ))))
   rw[hs];exact i3 (gT k L' v')
  ·by_cases ez:k=d
   ·subst k;let a:A:=s.1.1.2 ⟨_root_.id,strictMono_id⟩
    rcases da (dx a) with⟨σs,hσ⟩
    have w2:ab σs.1=a:=by
     have jY:qh dN σs.1=σs:=bk rfl;change dw (ep hL (qh dN σs.1))=a;rw[jY];exact hσ
    let w:(lz A (d+1)).obj (d+2):=fun γ=>
     if γ.1=(0:Fin (d+3)).succAbove then a else 0
    have tB:(fR A (d+1)).app (d+2) w=mw.app (d+2) σs.1:=by
     apply bk;funext β;have hβ:β.1=_root_.id:=gz β;change dL w β=ab (L.pM β.1 β.2.monotone σs.1)
     rw[L.pG β.2.monotone monotone_id (congrFun hβ),L.pullMono_id,w2];dsimp only[dL,w];rw[au]
     have mj:(aO.sum fun j:Fin (d+2)=>(-1:ℤ) ^ j.succ.1 •
        (if β.1 ∘ j.succ.succAbove=(0:Fin (d+3)).succAbove then a else 0))=0:=
      aT fun j _=>by
       rw[if_neg (fun e=>by
        have:=congrArg Fin.val (congrFun e 0);rw[hβ] at this;change(j.succ.succAbove 0).1=1 at this
        rw[Fin.succ_succAbove_zero] at this;cases this),smul_zero]
     rw[mj,add_zero,aq,pow_zero,one_smul,if_pos (by rw[hβ];rfl)]
    let ωd:L'.obj (d+2):=⟨(σs.1,w),tB⟩
    refine gw mG ⟨ωd,?_,?_,fun i hi=> ?_⟩
    ·refine bk (dq
      ((dN (d+1) (by omega) _).trans (dN (d+1) (by omega) _).symm)
      (funext fun γ=> ?_))
     have hγ:=gz γ;change f3 (0:Fin (d+3)).succAbove w γ=s.1.1.2 γ;rw[gh _ w γ ((aB 0).comp γ.2)]
     dsimp only[w];rw[if_pos (by rw[hγ];rfl)];exact congrArg s.1.1.2 (bk hγ.symm)
    ·refine Eq.trans ?_ (kW (d+1)).symm
     refine bk (dq (dN (d+1) (by omega) _) (funext fun γ=> ?_))
     have hγ:=gz γ;change f3 (1:Fin (d+3)).succAbove w γ=0;rw[gh _ w γ ((aB 1).comp γ.2)]
     dsimp only[w];rw[if_neg (fun e=>by
      have:=congrArg Fin.val (congrFun e 0);rw[hγ] at this;cases this)]
    ·refine Eq.trans ?_ (kW (d+1)).symm
     refine bk (dq (dN (d+1) (by omega) _) (funext fun γ=> ?_))
     have hγ:=gz γ;change f3 i.succAbove w γ=0;rw[gh _ w γ ((aB i).comp γ.2)]
     dsimp only[w];rw[if_neg (fun e=>by
      have xG:=congrArg Fin.val (congrFun e 0);rw[hγ] at xG;change(i.succAbove 0).1=1 at xG
      rw[val_sAbove,aq,if_pos (show(0:ℕ) < i.1 by omega)] at xG
      cases xG)]
   ·have zl:k=d+1:=by omega
    subst zl;have xH:s.1.1.2=0:=js (Nat.lt_succ_self (d+1)) s.1.1.2 tz
    have w3:ab s.1.1.1=0:=by
     have:=congrFun (congrArg bl s.1.2) ⟨_root_.id,strictMono_id⟩;rw[xH] at this
     change dL (0:et (d+1) (d+2) → A) _ =ab (L.pM _root_.id monotone_id s.1.1.1) at this
     rw[L.pullMono_id] at this;simp only[dL,Pi.zero_apply,smul_zero,Finset.sum_const_zero] at this
     exact this.symm
    rcases (eK hL (qh dN s.1.1.1)).mp (dw.injective w3) with
     ⟨ω,pq,ps,pu⟩
    have qg:mw.app (d+3) ω=ew A (d+2) (d+3):=by
     apply bk;funext β;obtain⟨i,hi⟩:=eh (Nat.lt_succ_self (d+2)) β.1
     obtain⟨η,lJ,hη⟩:=ed β.2.monotone hi
     have o6:StrictMono η:=fun a b fi=>
      (aB i).lt_iff_lt.mp (by rw[←hη a,←hη b];exact β.2 fi)
     have w4:η=_root_.id:=gz ⟨η,o6⟩;change ab (L.pM β.1 β.2.monotone ω)=0
     rw[L.pG β.2.monotone ((sAboveMono i).comp lJ) hη,L.pullMono_face_right η lJ i ω,
      L.pG lJ monotone_id (congrFun w4),L.pullMono_id]
     by_cases lo:i.1=0
     ·rw[show i=0 from al lo,pq];exact gJ
     ·by_cases kk:i.1=1
      ·have tC:i=1:=al (kk.trans (by
        show 1=(1:Fin (d+4)).1;change 1=1 % (d+4)
        exact(Nat.mod_eq_of_lt (by omega)).symm))
       rw[tC,ps];exact w3
      ·rw[pu i (by omega),gJ]
    let ω':L'.obj (d+3):=⟨(ω,0),(is (d+3)).trans qg.symm⟩
    exact⟨ω',(bk (dq pq (tA 0))).trans (kW (d+2)).symm,bk (dq ps ((tA 1).trans xH.symm)),
     fun i hi=>(bk (dq (pu i hi) (tA i))).trans (kW (d+2)).symm⟩
 have nz:∀k,d+2 ≤ k → Nonempty (h8 mG k v' ≃* h8 hL k v):=fun k hk=>by
  let φ:h8 mG k v' →* h8 hL k v:=ok pr mG hL k v'
  refine⟨MulEquiv.ofBijective φ ⟨?_,?_⟩⟩
  ·intro q1 q2 hq
   have h1:φ (q1*q2⁻¹)=1:=by rw[map_mul,map_inv,hq,mul_inv_cancel]
   suffices q1*q2⁻¹ = 1 from eq_of_mul_inv_eq_one this
   rcases da (q1*q2⁻¹) with⟨s,hs⟩
   have ug:ep mG s=q1*q2⁻¹:=hs;rw[←ug] at h1 ⊢
   have tz:∀i:Fin (k+2),(lz A (d+1)).fc i s.1.1.2=0:=fun i=>by
    have h1:=congrArg (fun z:L'.obj k=>z.1.2) (s.2 i)
    have h2:=congrArg (fun z:L'.obj k=>z.1.2) (kW k);exact h1.trans h2
   have xH:s.1.1.2=0:=js (by omega) s.1.1.2 tz
   have m6:∀i:Fin (k+2),L.fc i s.1.1.1=L.pt v k:=fun i=>
    (congrArg (fun z:L'.obj k=>z.1.1) (s.2 i)).trans (congrArg (fun z:L'.obj k=>z.1.1) (kW k))
   rcases (eK hL ⟨s.1.1.1,m6⟩).mp h1 with⟨ω,pq,ps,pu⟩
   have qg:mw.app (k+2) ω=ew A (d+2) (k+2):=by
    apply bk;funext β;obtain⟨i,hi⟩:=eh (by omega) β.1;obtain⟨η,lJ,hη⟩:=ed β.2.monotone hi
    change ab (L.pM β.1 β.2.monotone ω)=0
    rw[L.pG β.2.monotone ((sAboveMono i).comp lJ) hη,L.pullMono_face_right η lJ i ω]
    have o6:StrictMono η:=fun a b fi=>
     (aB i).lt_iff_lt.mp (by rw[←hη a,←hη b];exact β.2 fi)
    by_cases lo:i.1=0
    ·rw[show i=0 from al lo,pq];change ab (L.pM _ _ (L.pt v _))=0;rw[jP,gJ]
    ·by_cases kk:i.1=1
     ·have tC:i=1:=al (kk.trans (by
       show 1=(1:Fin (k+3)).1;change 1=1 % (k+3)
       exact(Nat.mod_eq_of_lt (by omega)).symm))
      rw[tC,ps];exact congrFun (congrArg bl (lr (by omega) s.1.1.1 m6)) ⟨η,o6⟩
     ·rw[pu i (by omega),jP,gJ]
   let ωk:L'.obj (k+2):=⟨(ω,0),(is (k+2)).trans qg.symm⟩
   exact(eK mG s).mpr ⟨ωk,(bk (dq pq (tA 0))).trans (kW (k+1)).symm,
    bk (dq ps ((tA 1).trans xH.symm)),
    fun i hi=>(bk (dq (pu i hi) (tA i))).trans (kW (k+1)).symm⟩
  ·intro q;rcases da q with⟨a,ha⟩
   rw[←show ep hL a=q from ha];have Dj:=lr (by omega) a.1 a.2
   let s:ju k L' v':=⟨⟨(a.1,0),(is (k+1)).trans Dj.symm⟩,fun i=>
    (bk (dq (a.2 i) (tA i))).trans (kW k).symm⟩
   exact⟨ep mG s,congrArg (ep hL) (bk rfl)⟩
 exact⟨L',mG,v',pp,kP,nz,fun n=>⟨bM (dP (e7 p hp) pr n) (vZ n)⟩⟩
lemma jE (R:Type) [CR R] {K:SS0.{v}} (hK:IsKan K) (v:K.obj 0)
  (h0:∀x:K.obj 0,∃e:K.obj 1,K.fc 0 e=x ∧ K.fc 1 e=v) :
  ∀r:ℕ,(∀m:ℕ,m+1 < r → Ss (h8 hK m v)) → ∃ (L:SS0.{v}) (hL:IsKan L) (w:L.obj 0),
    (∀q < r,∀x:L.obj q,x=L.pt w q) ∧
    (∀k:ℕ,r ≤ k+1 → Nonempty (h8 hL k w ≃* h8 hK k v)) ∧
    (∀n:ℕ,Nonempty (H R L n ≃ₗ[R] H R K n)):=by
 intro r;induction r with
 | zero=>
  exact fun _=>⟨K,hK,v,fun _ h _=>by omega,
   fun _ _=>⟨MulEquiv.refl _⟩,fun _=>⟨LinearEquiv.refl R _⟩⟩
 | succ s ih=>
  intro kP
  cases s with
  | zero=>
   have hh:=eM R hK v 0 (fun _ h _=>by omega) h0
   exact⟨(fl 1 K v).toSS K,fm 1 hK v,k9 1 K v,fun q hq=>fG 1 K v hq,fun _ hk=>⟨iU 1 hK v hk⟩,
    fun n=>⟨bM (dP R (fl 1 K v).incl n) (hh n)⟩⟩
  | succ m=>
   obtain⟨L,hL,w,dN,pv,hH⟩:=ih fun j hj=>kP j (by omega);obtain⟨e0⟩:=pv m le_rfl
   have:=kP m (Nat.lt_succ_self (m+1));have:Ss (h8 hL m w):=e0.injective.subsingleton
   have hh:=eM R hL w (m+1) dN inferInstance
   exact⟨(fl (m+2) L w).toSS L,fm (m+2) hL w,k9 (m+2) L w,fun q hq=>fG (m+2) L w hq,
    fun k hk=>let ⟨e⟩:=pv k (by omega)
     ⟨(iU (m+2) hL w hk).trans e⟩,
    fun n=>let ⟨e⟩:=hH n;⟨(bM (dP R (fl (m+2) L w).incl n) (hh n)).trans e⟩⟩
lemma gc {k3 k4:Type} [CR k3] [CR k4] (e:k3 ≃+* k4) (K:SS0.{v}) (n:ℕ) (h:Ss (H k3 K n)) :
  Ss (H k4 K n):=by
 classical
 let mp:∀ {α:Type v},(α →₀ k3) →+ (α →₀ k4):=fun {_}=>
  {toFun:=Finsupp.mapRange e e.map_zero
   map_zero':=Finsupp.mapRange_zero
   map_add':=fun a b=>Finsupp.mapRange_add e.map_add a b}
 let mq:∀ {α:Type v},(α →₀ k4) →+ (α →₀ k3):=fun {_}=>
  {toFun:=Finsupp.mapRange e.symm e.symm.map_zero
   map_zero':=Finsupp.mapRange_zero
   map_add':=fun a b=>Finsupp.mapRange_add e.symm.map_add a b}
 have w5:∀k (c:K.obj (k+1) →₀ k4),mq (dK k4 K k c)=dK k3 K k (mq c):=by
  intro k c
  refine a6 c (by simp) (fun a b ha hb=>by simp[ha,hb]) fun x r=> ?_
  rw[show mq (a2 x r)=a2 x (e.symm r) from
    Finsupp.mapRange_single (f:=e.symm) (hf:=e.symm.map_zero),
   dJ,dJ,map_sum]
  refine aS rfl fun i _=> ?_
  simp only[ae,smul_eq_mul,mul_one]
  exact(Finsupp.mapRange_single (f:=e.symm) (hf:=e.symm.map_zero)).trans
   (by rw[map_mul,map_pow,map_neg,map_one])
 have w6:∀k (c:K.obj (k+1) →₀ k3),mp (dK k3 K k c)=dK k4 K k (mp c):=by
  intro k c
  refine a6 c (by simp) (fun a b ha hb=>by simp[ha,hb]) fun x r=> ?_
  rw[show mp (a2 x r)=a2 x (e r) from
    Finsupp.mapRange_single (f:=e) (hf:=e.map_zero),
   dJ,dJ,map_sum]
  refine aS rfl fun i _=> ?_
  simp only[ae,smul_eq_mul,mul_one];exact(Finsupp.mapRange_single (f:=e) (hf:=e.map_zero)).trans
   (by rw[map_mul,map_pow,map_neg,map_one])
 refine dv fun c1 c2=> ?_
 suffices h0:∀c:H k4 K n,c=0 by rw[h0 c1,h0 c2]
 intro c;rcases bz _ c with⟨⟨z1,hz⟩,rfl⟩
 let z:K.obj n →₀ k4:=z1
 have Br:mq z ∈ (ch k3 K).cy n:=by
  cases n with
  | zero=>trivial
  | succ m=>
   show dK k3 K m (mq z)=0;rw[←w5 m z,show dK k4 K m z=0 from hz,map_zero]
 have lg:(ch k3 K).mkH (mq z) Br=0:=du _ _
 rcases ((ch k3 K).mZ (mq z) Br).mp lg with⟨w1,hw⟩
 exact((ch k4 K).mZ z1 hz).mpr ⟨mp w1,by
  change dK k4 K n (mp w1)=z;rw[←w6 n w1,show dK k3 K n w1=mq z from hw]
  exact ai fun x=>e.apply_symm_apply (z x)⟩
noncomputable def jF (S:Submonoid ℤ) {M N:Type*} [AG M] [AG N] (e:M ≃+ N) :
  LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N:=by
 have w7:∀ (t:S) (x:M),e (t • x)=t • e x:=fun t x=>map_zsmul e t.1 x
 have xI:∀ (t:S) (y:N),e.symm (t • y)=t • e.symm y:=fun t y=>map_zsmul e.symm t.1 y
 have wdf:∀p p':M × S,p ≈ p' →
   c4 (e p.1) p.2=c4 (e p'.1) p'.2:=by
  rintro⟨zA,fA⟩ ⟨zB,eY⟩ ⟨u,hu⟩;exact c5.mpr ⟨u,by rw[←w7,←w7,←w7,←w7,hu]⟩
 have wdg:∀p p':N × S,p ≈ p' →
   c4 (e.symm p.1) p.2=c4 (e.symm p'.1) p'.2:=by
  rintro⟨iJ,fA⟩ ⟨la,eY⟩ ⟨u,hu⟩;exact c5.mpr ⟨u,by rw[←xI,←xI,←xI,←xI,hu]⟩
 let pw:LocalizedModule S M → LocalizedModule S N:=fun x=>c7 x (fun p=>c4 (e p.1) p.2) wdf
 let tD:LocalizedModule S N → LocalizedModule S M:=fun y=>c7 y (fun p=>c4 (e.symm p.1) p.2) wdg
 refine
  {toFun:=pw
   invFun:=tD
   map_add':=fun x y=>by
    induction x using c6 with|h zA fA=>
    induction y using c6 with|h zB eY=>
    simp only[pw,c9,c8,map_add,w7]
   map_smul':=fun r x=>by
    induction r using cf with|H rs=>
    induction x using c6 with|h m s=>
    simp only[pw,RingHom.id_apply,cc,c8,map_zsmul]
   left_inv:=fun x=>by
    induction x using c6 with|h m s=>
    simp only[pw,tD,c8,AddEquiv.symm_apply_apply]
   right_inv:=fun y=>by
    induction y using c6 with|h n s=>
    simp only[pw,tD,c8,AddEquiv.apply_symm_apply]}
noncomputable def m1:Localization (nonZeroDivisors ℤ) ≃+* ℚ:=
 (IsLocalization.algEquiv (nonZeroDivisors ℤ) (Localization (nonZeroDivisors ℤ)) ℚ).toRingEquiv
theorem fO {p:ℕ} (hp:p.Prime) {K:SS0.{v}} (hK:IsKan K) (g7:K.obj 0)
  (h0:∀x:K.obj 0,∃e:K.obj 1,K.fc 0 e=x ∧ K.fc 1 e=g7)
  (h1:Ss (h8 hK 0 g7))
  (mM:∀d:ℕ,∀a:Additive (h8 hK (d+1) g7),∃b,p • b=a)
  (nh:∀n:ℕ,ci ℤ (H ℤ K n)) :
  Nonempty (H ℚ K 0 ≃ₗ[ℚ] ℚ) ∧ ∀n:ℕ,Ss (H ℚ K (n+1)):=by
 have tE:∀D:ℕ,∃ (L:SS0.{v}) (hL:IsKan L) (v:L.obj 0),
   (∀q < D+2,∀x:L.obj q,x=L.pt v q) ∧
   (∀k,D+1 ≤ k → Nonempty (h8 hL k v ≃* h8 hK k g7)) ∧
   (∀n,Nonempty (H (e7 p hp) L n ≃ₗ[e7 p hp] H (e7 p hp) K n)):=by
  intro D;induction D with
  | zero=>
   obtain⟨L,hL,w,dN,pv,hH⟩:=
    jE (e7 p hp) hK g7 h0 2 fun m hm=>by
     have lg:m=0:=by omega
     subst lg;exact h1
   exact⟨L,hL,w,dN,fun k hk=>pv k (by omega),hH⟩
  | succ d ih=>
   obtain⟨L,hL,v,dN,pv,hH⟩:=ih;let A:Type v:=Additive (h8 hL (d+1) v);obtain⟨ePi⟩:=pv (d+1) le_rfl
   have w8:∀a:A,∃b:A,p • b=a:=fun a=>by
    obtain⟨b0,qZ⟩:=mM d (dw (ePi (dx a)))
    refine⟨dw (ePi.symm (dx b0)),?_⟩
    apply dx.injective;apply ePi.injective;change ePi ((ePi.symm (dx b0)) ^ p)=ePi (dx a)
    rw[map_pow,ePi.apply_symm_apply];exact qZ
   have rc:∀x:LocalizedModule (dV p hp) A,∃y,p • y=x:=fun x=>by
    induction x using c6 with|h a s=>
    obtain⟨b,hb⟩:=w8 a
    refine⟨c4 b s,?_⟩
    have rB:∀k:ℕ,k • c4 b s=c4 (k • b) s:=fun k=>by
     induction k with
     | zero=>simp
     | succ j ihj=>
      rw[succ_nsmul,succ_nsmul,ihj,c9]
      exact c5.mpr ⟨1,by
       simp only[one_smul];rw[←smul_add,mul_smul]⟩
    rw[rB p,hb]
   obtain⟨eH⟩:=hH (d+2);let zC:LocalizedModule (dV p hp) A ≃ₗ[e7 p hp]
     LocalizedModule (dV p hp) (H ℤ K (d+2)):=
    (jF (dV p hp) (l6 hL dN)).trans
     (((gn (dV p hp) L (d+2)).symm.trans eH).trans (gn (dV p hp) K (d+2)))
   have:ci (e7 p hp) (LocalizedModule (dV p hp) (H ℤ K (d+2))):=jj (dV p hp) (nh (d+2))
   have:ci (e7 p hp) (LocalizedModule (dV p hp) A):=cn zC.symm
   have gf:Ss (LocalizedModule (dV p hp) A):=fK hp inferInstance rc
   have lA:∀a:A,∃m:ℕ,p.Coprime m ∧ m • a=0:=eC hp gf;obtain⟨L',mG,v',zD,tF,zE,xJ⟩:=kD hp hL v dN lA
   obtain⟨L'',zF,v'',tG,w9,zG⟩:=jE (e7 p hp) mG v'
     (fun x=>⟨L'.dg 0 v',(L'.face_degen_eq 0 v').trans (zD x).symm,L'.face_degen_succ 0 v'⟩)
     (d+3) (fun m hm=>tF m (by omega))
   exact⟨L'',zF,v'',tG,fun k hk=>
     let ⟨e1⟩:=w9 k (by omega);let ⟨e2⟩:=zE k hk;let ⟨e3⟩:=pv k (by omega)
     ⟨(e1.trans e2).trans e3⟩,
    fun n=>
     let ⟨e1⟩:=zG n;let ⟨e2⟩:=xJ n;let ⟨e3⟩:=hH n
     ⟨(e1.trans e2).trans e3⟩⟩
 refine⟨?_,fun n=> ?_⟩
 ·have wa:=eM ℚ hK g7 0 (fun _ h _=>by omega) h0 0;let kn:=(fl 1 K g7).toSS K;let k5:=k9 1 K g7
  have zH:∀x:kn.obj 0,x=k5:=fG 1 K g7 Nat.zero_lt_one
  have zI:∀w:kn.obj 1 →₀ ℚ,dK ℚ kn 0 w=0:=fun w=>
   a6 w (map_zero _) (fun a b ha hb=>by rw[map_add,ha,hb,add_zero])
    fun e r=>by
     rw[dJ,az,zH (kn.fc 0 e),zH (kn.fc 1 e)]
     simp only[aq,ar,pow_zero,pow_one,one_mul,neg_one_mul,ae,smul_eq_mul,mul_one,Finsupp.single_neg]
     exact add_neg_cancel _
  let ev:H ℚ kn 0 →ₗ[ℚ] ℚ:=((ch ℚ kn).bD 0).liftQ
    ((Finsupp.lapply (α:=kn.obj 0) (M:=ℚ) (R:=ℚ) k5).comp ((ch ℚ kn).cy 0).subtype)
    (by rintro⟨z,_⟩ ⟨w,hw⟩;have Dl:(z:kn.obj 0 →₀ ℚ)=0:=hw.symm.trans (zI w)
        exact(congrArg (Finsupp.lapply (α:=kn.obj 0) (M:=ℚ) (R:=ℚ) k5) Dl).trans rfl)
  have Dm:Bijective ev:=
   ⟨fun c1 c2 he=>by
    rcases bz _ c1 with⟨⟨a1,_⟩,rfl⟩
    rcases bz _ c2 with⟨⟨b1,_⟩,rfl⟩
    congr 1;apply bk;exact ai fun x=>by rw[zH x];exact he,
   fun r=>⟨(ch ℚ kn).mkH (a2 k5 r) trivial,Finsupp.single_eq_same⟩⟩
  exact⟨(bM (dP ℚ (fl 1 K g7).incl 0) wa).symm.trans (bM ev Dm)⟩
 ·obtain⟨L,_,v,dN,_,hH⟩:=tE (n+1);obtain⟨eH⟩:=hH (n+1)
  have Bs:Ss (H (e7 p hp) L (n+1)):=by
   let R:=e7 p hp
   let wc:∀k,(Pt.{v}.obj k →₀ R) →ₗ[R] R:=fun k=>
    Finsupp.lapply (α:=Pt.{v}.obj k) (M:=R) (R:=R) dj
   have wd:∀k ≤ n+2,∀c:L.obj k →₀ R,
     c=a2 (L.pt v k) (wc k (a3 R R (L.toPt.app k) c)):=
    fun k hk c=>
     a6 c (by rw[map_zero,map_zero,Finsupp.single_zero])
      (fun a b ha hb=>by
       rw[map_add,map_add,Finsupp.single_add];exact congrArg₂ (· + ·) ha hb)
      fun x r=>by
       rw[dI,dN k (by omega) x];exact congrArg (a2 (L.pt v k))
        (Finsupp.single_eq_same (a:=(dj:Pt.{v}.obj k)) (b:=r)).symm
   have tH:Function.Injective (dP R L.toPt (n+1)):=fun c1 c2 he=>by
    have h0:dP R L.toPt (n+1) (c1-c2)=0:=by rw[map_sub,he,sub_self]
    rcases bz _ (c1-c2) with⟨⟨z1,hz⟩,lS⟩
    rw[←lS,dP,Ch.Hom.hY] at h0;replace h0:=((ch R Pt.{v}).mZ _ _).mp h0
    rcases h0 with⟨wp1,Dn⟩
    let wp:Pt.{v}.obj (n+2) →₀ R:=wp1;let w:L.obj (n+2) →₀ R:=a2 (L.pt v (n+2)) (wc (n+2) wp)
    have yY:(ea R L.toPt).f (n+2) w=wp:=by
     show a3 R R (L.toPt.app (n+2)) w=wp
     exact(dI _ _ _).trans (ai fun ⟨⟩=>
      Finsupp.single_eq_same (a:=(dj:Pt.{v}.obj (n+2))) (b:=_))
    have sD:dK R L (n+1) w=z1:=by
     have h1:=wd (n+1) (by omega) (dK R L (n+1) w);have h2:=wd (n+1) (by omega) z1
     have gD:a3 R R (L.toPt.app (n+1)) (dK R L (n+1) w) =
       a3 R R (L.toPt.app (n+1)) z1:=
      ((ea R L.toPt).comm (n+1) w).trans ((congrArg _ yY).trans Dn)
     rw[h1,h2,gD]
    exact eq_of_sub_eq_zero (lS ▸ ((ch R L).mZ z1 hz).mpr ⟨w,sD⟩)
   have:=(go R).2 n;exact tH.subsingleton
  have:Ss (H (e7 p hp) K (n+1)):=eH.symm.injective.subsingleton
  have:Ss (LocalizedModule (dV p hp) (H ℤ K (n+1))):=
   (gn (dV p hp) K (n+1)).symm.injective.subsingleton
  have:Ss (LocalizedModule (nonZeroDivisors ℤ) (H ℤ K (n+1))):=fv hp inferInstance
  have:Ss (H (Localization (nonZeroDivisors ℤ)) K (n+1)):=
   (gn (nonZeroDivisors ℤ) K (n+1)).injective.subsingleton
  exact gc m1 K (n+1) inferInstance
end SS0
section Singular
open SS0
open Topology (CWComplex RelCWComplex)
def Ch.prod {R:Type} [CR R] (ff fg:Ch.{v} R):Ch.{v} R where
 X n:=ff.X n × fg.X n
 instAdd n:=let _:=ff.instAdd n;let _:=fg.instAdd n;inferInstance
 instMod n:=
  let _:=ff.instAdd n;let _:=fg.instAdd n;let _:=ff.instMod n;let _:=fg.instMod n;inferInstance
 d n:=
  let _:=ff.instAdd (n+1);let _:=fg.instAdd (n+1);let _:=ff.instAdd n;let _:=fg.instAdd n
  let _:=ff.instMod (n+1);let _:=fg.instMod (n+1);let _:=ff.instMod n;let _:=fg.instMod n
  (ff.d n).prodMap (fg.d n)
 dd n x:=dq (ff.dd n x.1) (fg.dd n x.2)
noncomputable def Ch.prodHomolEquiv {R:Type} [CR R] (ff fg:Ch.{v} R) (n:ℕ) :
  (Ch.prod ff fg).Hl n ≃ₗ[R] ff.Hl n × fg.Hl n:=by
 let P:=Ch.prod ff fg
 let h1:Ch.Hom P ff:=
  {f:=fun k=>
    let _:=ff.instAdd k;let _:=fg.instAdd k;let _:=ff.instMod k;let _:=fg.instMod k
    LinearMap.fst R (ff.X k) (fg.X k)
   comm:=fun _ _=>rfl}
 let h2:Ch.Hom P fg:=
  {f:=fun k=>
    let _:=ff.instAdd k;let _:=fg.instAdd k;let _:=ff.instMod k;let _:=fg.instMod k
    LinearMap.snd R (ff.X k) (fg.X k)
   comm:=fun _ _=>rfl}
 let i1:Ch.Hom ff P:=
  {f:=fun k=>
    let _:=ff.instAdd k;let _:=fg.instAdd k;let _:=ff.instMod k;let _:=fg.instMod k
    LinearMap.inl R (ff.X k) (fg.X k)
   comm:=fun k _=>
    let _:=fg.instAdd k;let _:=fg.instAdd (k+1);let _:=fg.instMod k;let _:=fg.instMod (k+1)
    dq rfl (map_zero (fg.d k)).symm}
 let i2:Ch.Hom fg P:=
  {f:=fun k=>
    let _:=ff.instAdd k;let _:=fg.instAdd k;let _:=ff.instMod k;let _:=fg.instMod k
    LinearMap.inr R (ff.X k) (fg.X k)
   comm:=fun k _=>
    let _:=ff.instAdd k;let _:=ff.instAdd (k+1);let _:=ff.instMod k;let _:=ff.instMod (k+1)
    dq (map_zero (ff.d k)).symm rfl}
 refine
  {toLinearMap:=(h1.hM n).prod (h2.hM n)
   invFun:=(i1.hM n).coprod (i2.hM n)
   right_inv:=fun ⟨j4,j5⟩=>by
    rcases bz _ j4 with⟨⟨ia,j8⟩,rfl⟩
    rcases bz _ j5 with⟨⟨iG,kX⟩,rfl⟩
    change(h1.hM n (i1.hM n (ff.mkH ia j8)+i2.hM n (fg.mkH iG kX)),
     h2.hM n (i1.hM n (ff.mkH ia j8)+i2.hM n (fg.mkH iG kX))) =
     (ff.mkH ia j8,fg.mkH iG kX)
    simp only[map_add,Ch.Hom.hY];have rZ:ff.mkH 0 (ff.cy n).zero_mem=0:=Submodule.Quotient.mk_zero _
    have wf:fg.mkH 0 (fg.cy n).zero_mem=0:=Submodule.Quotient.mk_zero _
    exact dq ((congrArg _ rZ).trans (add_zero _)) ((congrArg (· + _) wf).trans (zero_add _))
   left_inv:=fun c=>by
    rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
    have rZ:z.1 ∈ ff.cy n:=by
     cases n with|zero=>trivial|succ _=>exact congrArg dr hz
    have wf:z.2 ∈ fg.cy n:=by
     cases n with|zero=>trivial|succ _=>exact congrArg ds hz
    change i1.hM n (ff.mkH z.1 rZ)+i2.hM n (fg.mkH z.2 wf)=P.mkH z hz;rw[Ch.Hom.hY,Ch.Hom.hY]
    let _:=P.instAdd n;change bA (⟨(z.1,0),_⟩+⟨(0,z.2),_⟩:P.cy n)=P.mkH z hz;congr 1;apply bk
    let _:=ff.instAdd n;let _:=fg.instAdd n
    exact dq (add_zero z.1) (zero_add z.2)}
abbrev GSimp (n:ℕ):Type:={t:Fin (n+1) → ℝ // (∀i,0 ≤ t i) ∧ (aO.sum fun i=>t i)=1}
lemma gSimp_le_one {n:ℕ} (t:GSimp n) (i:Fin (n+1)):t.1 i ≤ 1:=
 (b2 (f:=t.1) (fun j _=>t.2.1 j) (aP i)).trans_eq t.2.2
lemma gSimp_dist_le_one {n:ℕ} (s t:GSimp n):dist s t ≤ 1:=by
 change ‖s.1-t.1‖ ≤ 1;rw[pi_norm_le_iff_of_nonneg zero_le_one];intro i
 rw[Pi.sub_apply,Real.norm_eq_abs,abs_le]
 have:=s.2.1 i;have:=gSimp_le_one s i;have:=t.2.1 i;have:=gSimp_le_one t i
 constructor <;> linarith
lemma compactSpace_gSimp (n:ℕ):CompactSpace (GSimp n):=by
 refine isCompact_iff_compactSpace.mp
  ((isCompact_closedBall (0:Fin (n+1) → ℝ) 1).of_isClosed_subset ?_ ?_)
 ·show IsClosed {t:Fin (n+1) → ℝ|(∀i,0 ≤ t i) ∧ aO.sum t=1}
  have ez:{t:Fin (n+1) → ℝ|(∀i,0 ≤ t i) ∧ aO.sum t=1} =
    (⋂ i:Fin (n+1),{t|0 ≤ t i}) ∩ {t|aO.sum t=1}:=by ext t;simp
  rw[ez];exact(isClosed_iInter fun i:Fin (n+1)=>
    isClosed_le (cK:Continuous fun _:Fin (n+1) → ℝ=>(0:ℝ)) (cA i)).inter
   (isClosed_eq (continuous_finsetSum aO
    fun (i:Fin (n+1)) _=>(cA i:Continuous fun t:Fin (n+1) → ℝ=>t i))
    (cK:Continuous fun _:Fin (n+1) → ℝ=>(1:ℝ)))
 ·intro t ht;rw[bR,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one];intro i
  rw[Real.norm_eq_abs,abs_of_nonneg (ht.1 i),←ht.2];exact b2 (fun j _=>ht.1 j) (aP i)
noncomputable def gVert {n:ℕ} (i:Fin (n+1)):GSimp n:=
 ⟨fun j=>if j=i then 1 else 0,fun j=>by dsimp only;split_ifs <;> norm_num,by simp⟩
lemma gSimp_zero_eq (t:GSimp 0):t=gVert 0:=by
 apply bk;funext i;fin_cases i;have h:=t.2.2;rw[ay] at h;exact h
lemma connectedSpace_gSimp (n:ℕ):ConnectedSpace (GSimp n):=by
 have Do:PathConnectedSpace (GSimp n):=
  {nonempty:=⟨gVert 0⟩
   joined:=fun a b=>
    ⟨{toFun:=fun s=>
        ⟨fun i=>(1-(s:ℝ))*a.1 i+(s:ℝ)*b.1 i,
         fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (a.2.1 i))
          (mul_nonneg s.2.1 (b.2.1 i)),
         by simp_rw[aW,←aU,a.2.2,b.2.2];ring⟩
      continuous_toFun:=bm (cP fun i=>((cK.sub cV).mul cK).add (cV.mul cK)) _
      source':=by apply bk;funext i;simp
      target':=by apply bk;funext i;simp}⟩}
 exact Do.connectedSpace
noncomputable def gMap {m n:ℕ} (α:Fin (m+1) → Fin (n+1)):C(GSimp m,GSimp n) where
 toFun t:=⟨fun j=>(aO.filter fun i=>α i=j).sum t.1,fun j=>Finset.sum_nonneg fun i _=>t.2.1 i,
  by
   exact(Finset.sum_fiberwise_of_maps_to (fun i _=>aP (α i)) t.1).trans t.2.2⟩
 continuous_toFun:=bm (cP fun j=>continuous_finsetSum _ fun i _=>(cA i).comp cV) _
lemma gMap_id (n:ℕ):gMap (id:Fin (n+1) → Fin (n+1))=ContinuousMap.id (GSimp n):=by
 ext t j;change(aO.filter fun i=>i=j).sum t.1=t.1 j
 rw[show(aO.filter fun i=>i=j)={j} by ext i;simp,bb]
lemma gMap_comp {k m n:ℕ} (α:Fin (k+1) → Fin (m+1)) (β:Fin (m+1) → Fin (n+1)) :
  (gMap β).comp (gMap α)=gMap (β ∘ α):=by
 ext t r;change(aO.filter fun j=>β j=r).sum
   (fun j=>(aO.filter fun i=>α i=j).sum t.1) =
  (aO.filter fun i=>β (α i)=r).sum t.1
 rw[←Finset.sum_biUnion]
 ·congr 1;ext i;simp
 ·intro ie _ ig _ fB s iY iZ i hi;have h1:=(aQ.mp (iY hi)).2;have h2:=(aQ.mp (iZ hi)).2
  exact absurd (h1.symm.trans h2) fB
lemma gMap_succAbove_self {n:ℕ} (i:Fin (n+2)) (t:GSimp n) :(gMap i.succAbove t).1 i=0:=by
 change(aO.filter fun a=>i.succAbove a=i).sum t.1=0;exact aT fun a ha=>absurd (aQ.mp ha).2 (aC i a)
lemma gMap_succAbove_apply {n:ℕ} (i:Fin (n+2)) (t:GSimp n) (a:Fin (n+1)) :
  (gMap i.succAbove t).1 (i.succAbove a)=t.1 a:=by
 change(aO.filter fun b=>i.succAbove b=i.succAbove a).sum t.1=t.1 a
 have hf:(aO.filter fun b=>i.succAbove b=i.succAbove a)={a}:=by
  ext b;simp[(aB i).injective.eq_iff]
 rw[hf,bb]
noncomputable def singAux (X:Type v) [TS X]:SS0.{v}:=SS0.ofContra
  (fun n=>C(GSimp n,X))
  (fun α _ σ=>σ.comp (gMap α))
  (fun σ=>by ext t;change σ (gMap id t)=σ t;rw[gMap_id];rfl)
  (fun α _ β _ σ=>bo fun t=>congrArg σ (di (gMap_comp α β) t))
noncomputable abbrev Sing (X:Type v) [TS X]:SS0.{v} where
 obj n:=C(GSimp n,X)
 fc i σ:=σ.comp (gMap i.succAbove)
 dg i σ:=σ.comp (gMap i.predAbove)
 fF:=(singAux X).fF
 face_degen_lt:=(singAux X).face_degen_lt
 face_degen_eq:=(singAux X).face_degen_eq
 face_degen_succ:=(singAux X).face_degen_succ
 face_degen_gt:=(singAux X).face_degen_gt
 dD:=(singAux X).dD
noncomputable def singMap {X Y:Type v} [TS X] [TS Y] (f:C(X,Y)):SSHom (Sing X) (Sing Y) where
 app n:=fun σ:C(GSimp n,X)=>f.comp σ
 map_face _ _:=rfl
 map_degen _ _:=rfl
lemma sMap_bdry (R:Type) [CR R] {X Y:Type v} [TS X] [TS Y]
  (f:C(X,Y)) (n:ℕ) (x:C(GSimp (n+1),X) →₀ R) :
  a3 R R ((singMap f).app n) (dK R (Sing X) n x) =
   dK R (Sing Y) n (a3 R R ((singMap f).app (n+1)) x):=
 (ea R (singMap f)).comm n x
def singConst {X:Type v} [TS X] (x:X) (n:ℕ):(Sing X).obj n:=bp (GSimp n) x
lemma sing_pt {X:Type v} [TS X] (x:X) :∀n:ℕ,(Sing X).pt (singConst x 0) n=singConst x n
 | 0=>rfl
 | n+1=>by
  change((Sing X).pt (singConst x 0) n).comp (gMap (0:Fin (n+1)).predAbove)=_;rw[sing_pt x n];rfl
lemma paste_fin {ι A B:Type*} [TS A] [TS B] [Finite ι]
  {F:ι → Set A} (zJ:∀i,IsClosed (F i)) (eP:∀a,∃i,a ∈ F i)
  (g:ι → C(A,B)) (rd:∀i j a,a ∈ F i → a ∈ F j → g i a=g j a) :
  ∃f:C(A,B),∀i a,a ∈ F i → f a=g i a:=by
 let fn:A → B:=fun a=>g (d5 (eP a)) a
 have ib:∀i a,a ∈ F i → fn a=g i a:=fun i a ha=>rd _ i a (d6 (eP a)) ha
 refine⟨⟨fn,continuous_iff_isClosed.mpr fun S hS=> ?_⟩,ib⟩
 have ez:fn ⁻¹' S = ⋃ i,F i ∩ g i ⁻¹' S:=by
  ext a;simp only[cR,cM,cQ]
  exact⟨fun ha=>let ⟨i,hi⟩:=eP a;⟨i,hi,ib i a hi ▸ ha⟩,fun ⟨i,hi,Dp⟩=>(ib i a hi).symm ▸ Dp⟩
 rw[ez];exact isClosed_iUnion_of_finite fun i=>(zJ i).inter (hS.preimage (g i).continuous)
lemma cont_finset_inf {ι A:Type*} [TS A] {s:Finset ι} (hs:s.Nonempty)
  {f:ι → A → ℝ} (hf:∀i ∈ s,Continuous (f i)) :
  Continuous fun a=>s.inf' hs (fun i=>f i a):=by
 classical
 induction hs using Finset.Nonempty.cons_induction with
 | singleton i=>simpa using hf i (Finset.mem_singleton_self i)
 | cons i t hi ht ih=>
  simp_rw[Finset.inf'_cons ht]
  exact(hf i (Finset.mem_cons_self i t)).min (ih fun j hj=>hf j (Finset.mem_cons_of_mem hj))
lemma isKan_sing (X:Type v) [TS X]:IsKan (Sing X):=by
 intro n k u _ hu _;let μ:GSimp (n+1) → ℝ:=fun t=>aO.inf' b9 (fun j:Fin (n+1)=>t.1 (k.succAbove j))
 have wg:Continuous μ:=cont_finset_inf _ fun j _=>(cA (k.succAbove j)).comp cV
 have wh:∀t,0 ≤ μ t:=fun t=>(Finset.le_inf'_iff _ _).mpr fun j _=>t.2.1 (k.succAbove j)
 have s0:∀t (j:Fin (n+1)),μ t ≤ t.1 (k.succAbove j):=fun t j=>Finset.inf'_le _ (aP j)
 let ret:C(GSimp (n+1),GSimp (n+1)):=
  {toFun:=fun t=>
    ⟨fun i=>if i=k then t.1 k+(n+1:ℝ)*μ t else t.1 i-μ t,
    fun i=>by
     dsimp only;by_cases ty:i=k
     ·rw[if_pos ty];exact add_nonneg (t.2.1 k) (mul_nonneg (by positivity) (wh t))
     ·rw[if_neg ty];obtain⟨j,rfl⟩:=aD ty
      linarith [s0 t j],
    by
     rw[ax _ k,if_pos rfl]
     have hs:(aO.sum fun j:Fin (n+1)=>
       if k.succAbove j=k then t.1 k+(n+1:ℝ)*μ t
       else t.1 (k.succAbove j)-μ t) =
       (aO.sum fun j:Fin (n+1)=>t.1 (k.succAbove j)) -
        (n+1:ℝ)*μ t:=by
      simp_rw[if_neg (aC k _),aY,b5,b4,Fintype.card_fin,nsmul_eq_mul];push_cast;ring
     rw[hs]
     have ht:=t.2.2;rw[ax _ k] at ht;linarith⟩
   continuous_toFun:=bm (cP fun i=>by
    by_cases ty:i=k
    ·simp_rw[if_pos ty];exact((cA k).comp cV).add (cK.mul wg)
    ·simp_rw[if_neg ty]
     exact((cA i).comp cV).sub wg) _}
 let F:Fin (n+1) → Set (GSimp (n+1)):=fun j=>{t|(ret t).1 (k.succAbove j)=0}
 have zJ:∀j,IsClosed (F j):=fun j=>isClosed_eq (((cA _).comp cV).comp ret.continuous)
   cK
 have eP:∀t,∃j,t ∈ F j:=fun t=>by
  obtain⟨j,_,hj⟩:=Finset.exists_mem_eq_inf' b9 (fun j:Fin (n+1)=>t.1 (k.succAbove j))
  exact⟨j,by show(if k.succAbove j=k then _ else _)=0;rw[if_neg (aC k j)];linarith⟩
 let proj:Fin (n+1) → C(GSimp (n+1),GSimp n):=fun j=>
  let ij:=k.succAbove j
  {toFun:=fun t=>
    ⟨fun a=>(ret t).1 (ij.succAbove a)+if a=0 then (ret t).1 ij else 0,
    fun a=>by
     dsimp only;split_ifs <;> linarith [(ret t).2.1 (ij.succAbove a),(ret t).2.1 ij],
    by
     simp_rw[aW,Finset.sum_ite_eq',aP,if_true]
     have h:=(ret t).2.2;rw[ax _ ij] at h;linarith⟩
   continuous_toFun:=bm (cP fun a=>
    (((cA _).comp cV).comp ret.continuous).add (by
     by_cases ha:a=0
     ·simp_rw[if_pos ha];exact((cA _).comp cV).comp ret.continuous
     ·simp_rw[if_neg ha];exact cK)) _}
 let g:Fin (n+1) → C(GSimp (n+1),X):=fun j=>(u ⟨k.succAbove j,aC k j⟩).comp (proj j)
 have s4:∀ {ie ig:Fin (n+1)},ie < ig → ∀t,t ∈ F ie → t ∈ F ig →
   g ie t=g ig t:=by
  intro ie ig en t h1 h2
  cases n with
  | zero=>exact absurd en (by fin_cases ie;fin_cases ig;simp)
  | succ m=>
   let a:=k.succAbove ie;let b:=k.succAbove ig;have ha:a ≠ k:=aC k ie;have hb:b ≠ k:=aC k ig
   have fi:a < b:=aB k en;have zK:a.1 < b.1:=fi;let a':Fin (m+2):=⟨a.1,by have:=b.2;omega⟩
   let b':Fin (m+2):=⟨b.1-1,by have:=b.2;omega⟩
   have wi:b.succAbove a' = a:=al (by rw[val_sAbove];dsimp only[a'];rw[if_pos zK])
   have zL:a.succAbove b' = b:=al (by
    rw[val_sAbove];dsimp only[b'];rw[if_neg (by omega)];omega)
   have gD:∀c:Fin (m+1),b.succAbove (a'.succAbove c)=a.succAbove (b'.succAbove c):=
    fun c=>al (by
     have:=c.2;have:=b.2
     simp only[val_sAbove,a',b'];split_ifs <;> omega)
   have zM:(ret t).1 a=0:=h1;have xv:(ret t).1 b=0:=h2
   let w:GSimp m:=⟨fun c=>(ret t).1 (b.succAbove (a'.succAbove c)),fun c=>(ret t).2.1 _,
    by
     have hs:=(ret t).2.2;rw[ax _ b,ax _ a',wi,zM,xv] at hs
     linarith⟩
   have vy:gMap a'.succAbove w=proj ig t:=by
    apply bk;funext d
    have rT:(proj ig t).1 d=(ret t).1 (b.succAbove d):=by
     change(ret t).1 (b.succAbove d)+(if d=0 then (ret t).1 b else 0)=_
     rw[xv,ite_self,add_zero]
    rw[rT]
    by_cases Bt:d=a'
    ·rw[Bt,gMap_succAbove_self,wi,zM]
    ·obtain⟨c,rfl⟩:=aD Bt;exact gMap_succAbove_apply a' w c
   have ln:gMap b'.succAbove w=proj ie t:=by
    apply bk;funext d
    have yy:(proj ie t).1 d=(ret t).1 (a.succAbove d):=by
     change(ret t).1 (a.succAbove d)+(if d=0 then (ret t).1 a else 0)=_
     rw[zM,ite_self,add_zero]
    rw[yy]
    by_cases Bu:d=b'
    ·rw[Bu,gMap_succAbove_self,zL,xv]
    ·obtain⟨c,rfl⟩:=aD Bu;rw[gMap_succAbove_apply];exact congrArg (ret t).1 (gD c)
   have px:=congrArg (fun σ:C(GSimp m,X)=>σ w) (hu a b ha hb fi)
   change(u ⟨b,hb⟩:C(GSimp (m+1),X)) (gMap a'.succAbove w) =
    (u ⟨a,ha⟩:C(GSimp (m+1),X)) (gMap b'.succAbove w) at px
   rw[vy,ln] at px;exact px.symm
 obtain⟨e,he⟩:=paste_fin zJ eP g fun ie ig t h1 h2=>by
  rcases lt_trichotomy ie ig with h|rfl|h
  ·exact s4 h t h1 h2
  ·rfl
  ·exact(s4 h t h2 h1).symm
 refine⟨e,fun i hi=> ?_,rfl⟩;obtain⟨j,rfl⟩:=aD hi;apply bo;intro s
 let t:=gMap (k.succAbove j).succAbove s;have zN:μ t=0:=le_antisymm
  ((s0 t j).trans_eq (gMap_succAbove_self (k.succAbove j) s)) (wh t)
 have Bv:ret t=t:=by
  apply bk;funext r
  change(if r=k then t.1 k+(n+1:ℝ)*μ t else t.1 r-μ t)=t.1 r
  rw[zN];split_ifs with hr <;> [subst hr;skip] <;> ring
 have Dq:t ∈ F j:=by
  change(ret t).1 (k.succAbove j)=0;rw[Bv];exact gMap_succAbove_self _ s
 have Dr:proj j t=s:=by
  apply bk;funext a
  change(ret t).1 ((k.succAbove j).succAbove a) +
   (if a=0 then (ret t).1 (k.succAbove j) else 0)=s.1 a
  rw[Bv,gMap_succAbove_apply,gMap_succAbove_self,ite_self,add_zero]
 change e t=(u ⟨k.succAbove j,hi⟩:C(GSimp n,X)) s
 rw[he j t Dq];change(u ⟨k.succAbove j,_⟩:C(GSimp n,X)) (proj j t)=_;rw[Dr]
lemma sing_htpy_hMap_eq (R:Type) [CR R] {X Y:Type v} [TS X] [TS Y] {f g:C(X,Y)}
  (F:C(UI × X,Y)) (h0:∀x,F (0,x)=f x) (h1:∀x,F (1,x)=g x) (n:ℕ) :
  dP R (singMap f) n=dP R (singMap g) n:=by
 let pS:∀ {k:ℕ},Fin (k+1) → C(GSimp (k+1),UI):=fun {k} j=>
  {toFun:=fun t=>
    ⟨(aO.filter fun a:Fin (k+2)=>a.1 ≤ j.1).sum t.1,
    Finset.sum_nonneg fun a _=>t.2.1 a,
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=t.1) (Finset.subset_univ _)
     fun a _ _=>t.2.1 a).trans_eq t.2.2⟩
   continuous_toFun:=bm (continuous_finsetSum _ fun a _=>(cA a).comp cV) _}
 let hE:∀k:ℕ,Fin (k+1) → (Sing X).obj k → (Sing Y).obj (k+1):=fun k j σ=>
  F.comp ((pS j).prodMk ((σ:C(GSimp k,X)).comp (gMap j.predAbove)))
 have it:∀ {k:ℕ} (j:Fin (k+1)) (i:Fin (k+2)) (s:GSimp k),
   ((pS j (gMap i.succAbove s):UI):ℝ) =
    (aO.filter fun b:Fin (k+1)=>(i.succAbove b).1 ≤ j.1).sum s.1:=by
  intro k j i s;change(aO.filter fun a:Fin (k+2)=>a.1 ≤ j.1).sum (gMap i.succAbove s).1=_
  rw[Finset.sum_filter,ax (fun a=>if a.1 ≤ j.1 then (gMap i.succAbove s).1 a else 0) i]
  simp_rw[gMap_succAbove_self,ite_self,zero_add,gMap_succAbove_apply,Finset.sum_filter]
 have py:∀ {k:ℕ} (j:Fin (k+1)) (b:Fin (k+1)),
   j.predAbove (j.castSucc.succAbove b)=b:=fun j b=>al (by
  have:=j.2;have:=b.2
  rw[val_pAbove,val_sAbove,ap];split_ifs <;> omega)
 have nF:∀ {k:ℕ} (j:Fin (k+1)) (b:Fin (k+1)),
   j.predAbove (j.succ.succAbove b)=b:=fun j b=>al (by
  have:=j.2;have:=b.2
  rw[val_pAbove,val_sAbove,ao];split_ifs <;> omega)
 have s5:∀ {a b c:ℕ} (α:Fin (a+1) → Fin (b+1)) (β:Fin (b+1) → Fin (c+1))
   (s:GSimp a),gMap β (gMap α s)=gMap (β ∘ α) s:=
  fun α β s=>di (gMap_comp α β) s
 refine hQ R (ea R (singMap f)) (ea R (singMap g))
  (singMap f).app (singMap g).app
  (fun k σ r=>dI _ _ _) (fun k σ r=>dI _ _ _) hE
  ?_ ?_ ?_ ?_ ?_ n
 ·intro k (σ:C(GSimp k,X));apply bo;intro s
  change F (pS 0 (gMap (0:Fin (k+2)).succAbove s),
   σ (gMap (0:Fin (k+1)).predAbove (gMap (0:Fin (k+2)).succAbove s)))=f (σ s)
  rw[s5]
  have rf:pS 0 (gMap (0:Fin (k+2)).succAbove s)=0:=bk (by
   rw[it];exact aT fun b hb=>by
    have:=(aQ.mp hb).2;change b.1+1 ≤ 0 at this;omega)
  have ib:(0:Fin (k+1)).predAbove ∘ (0:Fin (k+2)).succAbove=id:=funext (py 0)
  rw[rf,ib,gMap_id];exact h0 (σ s)
 ·intro k (σ:C(GSimp k,X));apply bo;intro s
  change F (pS (an k) (gMap (an (k+1)).succAbove s),
   σ (gMap (an k).predAbove (gMap (an (k+1)).succAbove s)))=g (σ s)
  rw[s5]
  have rf:pS (an k) (gMap (an (k+1)).succAbove s)=1:=bk (by
   rw[it]
   exact(aS (by ext b;simp only[aQ,aP,true_and,
    Fin.succAbove_last,ap,as,iff_true];exact Nat.lt_succ_iff.mp b.2)
    fun _ _=>rfl).trans s.2.2)
  have ib:(an k).predAbove ∘ (an (k+1)).succAbove=id:=funext (nF (an k))
  rw[rf,ib,gMap_id];exact h1 (σ s)
 ·intro k i j eL (σ:C(GSimp (k+1),X));apply bo;intro s;let j':Fin (k+1):=⟨j.1-1,by have:=j.2;omega⟩
  let i':Fin (k+2):=⟨i.1,by have:=j.2;omega⟩
  change F (pS j (gMap i.succAbove s),σ (gMap j.predAbove (gMap i.succAbove s))) =
   F (pS j' s,σ (gMap i'.succAbove (gMap j'.predAbove s)))
  rw[s5,s5]
  have rf:pS j (gMap i.succAbove s)=pS j' s:=bk (by
   rw[it];change _=(aO.filter fun b:Fin (k+2)=>b.1 ≤ j'.1).sum s.1
   congr 1;ext b;simp only[aQ,aP,true_and,val_sAbove,j']
   split_ifs <;> omega)
  have ib:j.predAbove ∘ i.succAbove=i'.succAbove ∘ j'.predAbove:=funext fun b=>
   al (by
    have:=j.2;have:=b.2;simp only[cJ,val_pAbove,val_sAbove,i',j']
    split_ifs <;> omega)
  rw[rf,ib]
 ·intro k j (σ:C(GSimp k,X));apply bo;intro s
  change F (pS j.succ (gMap j.succ.castSucc.succAbove s),
    σ (gMap j.succ.predAbove (gMap j.succ.castSucc.succAbove s))) =
   F (pS j.castSucc (gMap j.succ.castSucc.succAbove s),
    σ (gMap j.castSucc.predAbove (gMap j.succ.castSucc.succAbove s)))
  rw[s5,s5]
  have rf:pS j.succ (gMap j.succ.castSucc.succAbove s) =
    pS j.castSucc (gMap j.succ.castSucc.succAbove s):=bk (by
   rw[it,it];congr 1;ext b;simp only[aQ,aP,true_and,val_sAbove,ao,ap]
   split_ifs <;> omega)
  have n3:j.succ.predAbove ∘ j.succ.castSucc.succAbove=id:=funext (py j.succ)
  have vH:j.castSucc.predAbove ∘ j.succ.castSucc.succAbove=id:=funext (nF j.castSucc);rw[rf,n3,vH]
 ·intro k i j eL (σ:C(GSimp (k+1),X));apply bo;intro s;let j':Fin (k+1):=⟨j.1,by have:=i.2;omega⟩
  let i':Fin (k+2):=⟨i.1-1,by have:=i.2;omega⟩
  change F (pS j (gMap i.succAbove s),σ (gMap j.predAbove (gMap i.succAbove s))) =
   F (pS j' s,σ (gMap i'.succAbove (gMap j'.predAbove s)))
  rw[s5,s5]
  have rf:pS j (gMap i.succAbove s)=pS j' s:=bk (by
   rw[it];change _=(aO.filter fun b:Fin (k+2)=>b.1 ≤ j'.1).sum s.1
   congr 1;ext b;simp only[aQ,aP,true_and,val_sAbove,j']
   split_ifs <;> omega)
  have ib:j.predAbove ∘ i.succAbove=i'.succAbove ∘ j'.predAbove:=funext fun b=>
   al (by
    have:=i.2;have:=b.2;simp only[cJ,val_pAbove,val_sAbove,i',j']
    split_ifs <;> omega)
  rw[rf,ib]
def HEquiv (X Y:Type v) [TS X] [TS Y]:Prop:=∃ (f:C(X,Y)) (g:C(Y,X)) (F:C(UI × X,X)) (G:C(UI × Y,Y)),
  (∀x,F (0,x)=g (f x)) ∧ (∀x,F (1,x)=x) ∧
  (∀y,G (0,y)=f (g y)) ∧ (∀y,G (1,y)=y)
lemma HEquiv.symm {X Y:Type v} [TS X] [TS Y] (h:HEquiv X Y) :HEquiv Y X:=by
 rcases h with⟨f,g,F,G,tI,zO,zP,zQ⟩;exact⟨g,f,G,F,zP,zQ,tI,zO⟩
lemma j9 {X Y:Type v} [TS X] [TS Y] (e:X ≃ₜ Y):HEquiv X Y:=
 ⟨⟨e,e.continuous⟩,⟨e.symm,e.symm.continuous⟩,
 ⟨ds,cN⟩,⟨ds,cN⟩,
 fun x=>(e.symm_apply_apply x).symm,fun _=>rfl,
 fun y=>(e.apply_symm_apply y).symm,fun _=>rfl⟩
lemma sing_hequiv_equiv (R:Type) [CR R] {X Y:Type v} [TS X] [TS Y] (h:HEquiv X Y) (n:ℕ) :
  Nonempty (H R (Sing X) n ≃ₗ[R] H R (Sing Y) n):=by
 rcases h with⟨f,g,F,G,tI,zO,zP,zQ⟩
 have p7:∀c,dP R (singMap g) n (dP R (singMap f) n c)=c:=fun c=>by
  have h1:=di
   (sing_htpy_hMap_eq R (f:=g.comp f) (g:=ContinuousMap.id X) F tI zO n) c
  have gC:singMap (g.comp f)=(singMap g).comp (singMap f):=rfl
  have lC:singMap (ContinuousMap.id X)=SSHom.id (Sing X):=rfl
  rw[gC,e5 R (singMap g) (singMap f),lC,iz R (Sing X) n] at h1;exact h1
 have nh:∀c,dP R (singMap f) n (dP R (singMap g) n c)=c:=fun c=>by
  have h1:=di
   (sing_htpy_hMap_eq R (f:=f.comp g) (g:=ContinuousMap.id Y) G zP zQ n) c
  have gC:singMap (f.comp g)=(singMap f).comp (singMap g):=rfl
  have lC:singMap (ContinuousMap.id Y)=SSHom.id (Sing Y):=rfl
  rw[gC,e5 R (singMap f) (singMap g),lC,iz R (Sing Y) n] at h1;exact h1
 exact⟨bM (dP R (singMap f) n)
  ⟨Function.LeftInverse.injective p7,Function.RightInverse.surjective nh⟩⟩
def HasHomolEuler (X:Type v) [TS X] (e:ℤ):Prop:=(∀k,ci ℤ (H ℤ (Sing X) k)) ∧
 (∀k,ci ℚ (H ℚ (Sing X) k)) ∧
 ∃D:ℕ,(∀k,D < k → Ss (H ℚ (Sing X) k)) ∧ (b6 (D+1)).sum
   (fun k=>(-1:ℤ) ^ k*(cj ℚ (H ℚ (Sing X) k):ℤ))=e
lemma euler_sum_extend {M:ℕ → Type v} [∀k,AG (M k)] [∀k,Module ℚ (M k)]
  {D D':ℕ} (fL:D ≤ D') (pz:∀k,D < k → Ss (M k)) :
  (b6 (D' + 1)).sum (fun k=>(-1:ℤ) ^ k*(cj ℚ (M k):ℤ)) =
   (b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k*(cj ℚ (M k):ℤ)):=
 (Finset.sum_subset (Finset.range_mono (by omega)) fun k o0 iN=>by
  have:=pz k (by simp only[aR] at o0 iN;omega)
  simp[Module.finrank_zero_of_subsingleton]).symm
lemma ec {X Y:Type v} [TS X] [TS Y]
  {e:ℤ} (h:HEquiv X Y) (hX:HasHomolEuler X e):HasHomolEuler Y e:=by
 rcases hX with⟨hz,hq,D,pz,ik⟩
 refine⟨fun k=>by
   obtain⟨eZ⟩:=sing_hequiv_equiv ℤ h k
   exact @cn ℤ _ _ _ _ _ _ _ (hz k) eZ,
  fun k=>by
   obtain⟨eQ⟩:=sing_hequiv_equiv ℚ h k;have:=hq k;exact cn eQ,
  D,fun k hk=>by
   obtain⟨eQ⟩:=sing_hequiv_equiv ℚ h k;have:=pz k hk
   exact eQ.symm.injective.subsingleton,?_⟩
 rw[←ik];refine aS rfl fun k _=> ?_
 obtain⟨eQ⟩:=sing_hequiv_equiv ℚ h k;rw[eQ.finrank_eq]
lemma dZ {X Y:Type v} [TS X] [TS Y] {e:ℤ} (h:X ≃ₜ Y) (hX:HasHomolEuler X e):HasHomolEuler Y e:=
 ec (j9 h) hX
lemma jn {X:Type v} [TS X] (he:IsEmpty X) :HasHomolEuler X 0:=by
 have gf:∀ (R:Type) [CR R] (k:ℕ),Ss (H R (Sing X) k):=by
  intro R _ k;have Ds:IsEmpty (C(GSimp k,X)):=⟨fun σ=>he.false (σ (gVert 0))⟩
  exact dv fun a b=>by
   rcases bz _ a with⟨⟨za,_⟩,rfl⟩
   rcases bz _ b with⟨⟨zb,_⟩,rfl⟩
   congr 1;apply bk;exact ai fun σ=>Ds.elim σ
 have wj:∀ (R:Type) [CR R] (k:ℕ),ci R (H R (Sing X) k):=fun R _ k=>
  have:=gf R k
  co (0:R →ₗ[R] H R (Sing X) k) fun y=>⟨0,du _ y⟩
 refine⟨wj ℤ,wj ℚ,0,fun k _=>gf ℚ k,?_⟩
 have:=gf ℚ 0;simp[Module.finrank_zero_of_subsingleton]
lemma jo:HasHomolEuler PUnit.{v+1} 1:=by
 have ez:∀ (R:Type) [CR R] (k:ℕ),
   Nonempty (H R Pt.{v} k ≃ₗ[R] H R (Sing PUnit.{v+1}) k):=fun R _ k=>by
  let f:SSHom (Sing PUnit.{v+1}) Pt.{v}:=(Sing PUnit.{v+1}).toPt
  let g:SSHom Pt.{v} (Sing PUnit.{v+1}):=
   {app:=fun n _=>singConst dj n,map_face:=fun _ _=>rfl,
    map_degen:=fun _ _=>rfl}
  have nh:f.comp g=SSHom.id _:=rfl
  have p7:g.comp f=SSHom.id _:=by
   cases h:g.comp f;congr;funext n σ;exact bo fun _=>rfl
  refine⟨bM (dP R g k) ⟨Function.LeftInverse.injective fun c=>di
    (show(dP R f k).comp (dP R g k)=bL by
     rw[←e5 R f g,nh,iz]) c,
   Function.RightInverse.surjective fun c=>di
    (show(dP R g k).comp (dP R f k)=bL by
     rw[←e5 R g f,p7,iz]) c⟩⟩
 have Bw:=go.{v} ℤ;have xK:=go.{v} ℚ
 refine⟨fun k=> ?_,fun k=> ?_,0,fun k hk=> ?_,?_⟩
 ·obtain⟨e⟩:=ez ℤ k
  cases k with
  | zero=>
   obtain⟨e0⟩:=Bw.1;exact co (e0.symm.trans e).toLinearMap (e0.symm.trans e).surjective
  | succ m=>
   have:=Bw.2 m;have:=e.symm.injective.subsingleton
   exact .of_surjective (0:ℤ →ₗ[ℤ] _) fun y=>⟨0,du _ y⟩
 ·obtain⟨e⟩:=ez ℚ k
  cases k with
  | zero=>obtain⟨e0⟩:=xK.1;exact cn (e0.symm.trans e)
  | succ m=>
   have:=xK.2 m;have:=e.symm.injective.subsingleton
   exact .of_surjective (0:ℚ →ₗ[ℚ] _) fun y=>⟨0,du _ y⟩
 ·obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩
  obtain⟨e⟩:=ez ℚ (m+1);have:=xK.2 m;exact e.symm.injective.subsingleton
 ·obtain⟨e⟩:=ez ℚ 0;obtain⟨e0⟩:=xK.1;simp[(e.symm.trans e0).finrank_eq]
lemma ej {X:Type v} [TS X] (dM:X) (F:C(UI × X,X)) (h0:∀x,F (0,x)=dM) (h1:∀x,F (1,x)=x) :
  HasHomolEuler X 1:=
 ec
  ⟨bp PUnit.{v+1} dM,bp X dj,
  bp (UI × PUnit.{v+1}) dj,F,
  fun _=>rfl,fun _=>rfl,h0,h1⟩
  jo
lemma fH {X:Type v} [TS X] {A B:Set X}
  (hA:IsOpen A) (hB:IsOpen B) (s6:Disjoint A B) (eP:A ∪ B=Set.univ)
  {eA eB:ℤ} (Dt:HasHomolEuler A eA) (zR:HasHomolEuler B eB) :
  HasHomolEuler X (eA+eB):=by
 have mS:∀ {n:ℕ} (σ:C(GSimp n,X)),
   (∀t,σ t ∈ A) ∨ (∀t,σ t ∈ B):=fun {n} σ=>by
  have pA:=connectedSpace_gSimp n
  have gf:(Set.univ:Set (GSimp n)) ⊆ σ ⁻¹' A ∪ σ ⁻¹' B:=fun t _=>by
   change σ t ∈ A ∪ B;rw[eP];trivial
  rcases isPreconnected_univ.subset_or_subset (hA.preimage σ.continuous)
   (hB.preimage σ.continuous) (s6.preimage σ) gf with h|h
  ·exact Or.inl fun t=>h (Set.mem_univ t)
  ·exact Or.inr fun t=>h (Set.mem_univ t)
 have ez:∀ (R:Type) [CR R] (k:ℕ),
   Nonempty (((ch R (Sing A)).Hl k × (ch R (Sing B)).Hl k) ≃ₗ[R] H R (Sing X) k):=
  fun R _ k=>by
  classical
  let iA:C(A,X):=⟨bl,cV⟩;let iB:C(B,X):=⟨bl,cV⟩;let P:=Ch.prod (ch R (Sing A)) (ch R (Sing B))
  let mA:∀n,(C(GSimp n,A) →₀ R) →ₗ[R] (C(GSimp n,X) →₀ R):=fun n=>a3 R R ((singMap iA).app n)
  let mB:∀n,(C(GSimp n,B) →₀ R) →ₗ[R] (C(GSimp n,X) →₀ R):=fun n=>a3 R R ((singMap iB).app n)
  let φf:∀n,(C(GSimp n,A) →₀ R) × (C(GSimp n,B) →₀ R) →ₗ[R] (C(GSimp n,X) →₀ R):=
   fun n=>(mA n).coprod (mB n)
  have nG:∀n (x:(C(GSimp (n+1),A) →₀ R) × (C(GSimp (n+1),B) →₀ R)),
    φf n (dK R (Sing A) n x.1,dK R (Sing B) n x.2)=dK R (Sing X) n (φf (n+1) x):=
   fun n x=>by
    show mA n (dK R (Sing A) n x.1)+mB n (dK R (Sing B) n x.2) =
     dK R (Sing X) n (mA (n+1) x.1+mB (n+1) x.2)
    rw[LinearMap.map_add,sMap_bdry R iA n x.1,sMap_bdry R iB n x.2]
  let φ:Ch.Hom P (ch R (Sing X)):={f:=φf,comm:=nG}
  let nH:∀n,C(GSimp n,X) → (C(GSimp n,A) →₀ R) × (C(GSimp n,B) →₀ R):=fun n σ=>
   if h:∀t,σ t ∈ A then
    (a2 ⟨fun t=>⟨σ t,h t⟩,bm σ.continuous h⟩ 1,0)
   else
    have Bx:∀t,σ t ∈ B:=(mS σ).resolve_left h
    (0,a2 ⟨fun t=>⟨σ t,Bx t⟩,bm σ.continuous Bx⟩ 1)
  let ψf:∀n,(C(GSimp n,X) →₀ R) →ₗ[R] (C(GSimp n,A) →₀ R) × (C(GSimp n,B) →₀ R):=fun n=>a4 R (nH n)
  have s7:∀n x,ψf n (φf n x)=x:=fun n ⟨a,b⟩=>by
   have h1:∀σ:C(GSimp n,A),∀r:R,
     ψf n (φf n (a2 σ r,0))=(a2 σ r,0):=fun σ r=>by
    show ψf n (mA n (a2 σ r)+mB n 0)=_;rw[map_zero,add_zero,dI,a5];dsimp only[nH]
    rw[dif_pos (show ∀t,((singMap iA).app n σ) t ∈ A from fun t=>(σ t).2)]
    rw[dt,af,mul_one,smul_zero];rfl
   have h2:∀σ:C(GSimp n,B),∀r:R,
     ψf n (φf n (0,a2 σ r))=(0,a2 σ r):=fun σ r=>by
    show ψf n (mA n 0+mB n (a2 σ r))=_;rw[map_zero,zero_add,dI,a5]
    have Du:¬∀t,((singMap iB).app n σ) t ∈ A:=fun h=>cX.mp s6 (h (gVert 0)) (σ (gVert 0)).2
    dsimp only[nH];rw[dif_neg Du];rw[dt,smul_zero,af,mul_one];rfl
   have ha:ψf n (φf n (a,0))=(a,0):=
    a6 a (by show ψf n (φf n 0)=0;rw[map_zero,map_zero])
     (fun u v hu hv=>by
      rw[show(u+v,(0:C(GSimp n,B) →₀ R))=(u,0)+(v,0) by simp,
       map_add,map_add,hu,hv]) h1
   have hb:ψf n (φf n (0,b))=(0,b):=
    a6 b (by show ψf n (φf n 0)=0;rw[map_zero,map_zero])
     (fun u v hu hv=>by
      rw[show((0:C(GSimp n,A) →₀ R),u+v)=(0,u)+(0,v) by simp,
       map_add,map_add,hu,hv]) h2
   rw[show(a,b)=(a,0)+(0,b) by simp,map_add,map_add,ha,hb]
  have nI:∀n x,φf n (ψf n x)=x:=fun n x=>
   a6 x (by simp)
    (fun u v hu hv=>by rw[map_add,map_add,hu,hv]) fun (σ:C(GSimp n,X)) r=>by
     dsimp only[ψf];rw[a5,map_smul]
     dsimp only[nH];split_ifs with h
     ·show r • (mA n (a2 _ 1)+mB n 0)=_;rw[map_zero,add_zero,dI,af,mul_one];rfl
     ·show r • (mA n 0+mB n (a2 _ 1))=_;rw[map_zero,zero_add,dI,af,mul_one];rfl
  have hh:∀n,Bijective (φf n):=fun n=>
   ⟨Function.LeftInverse.injective (s7 n),Function.RightInverse.surjective (nI n)⟩
  let ψ:Ch.Hom (ch R (Sing X)) P:=
   {f:=ψf
    comm:=fun n x=>(hh n).1 (by
     show φf n (ψf n (dK R (Sing X) n x)) =
      φf n (dK R (Sing A) n (ψf (n+1) x).1,dK R (Sing B) n (ψf (n+1) x).2)
     rw[nI n,nG n (ψf (n+1) x),nI (n+1) x])}
  have nV:P.Hl k ≃ₗ[R] H R (Sing X) k:=bM (φ.hM k)
   ⟨Function.LeftInverse.injective (g:=ψ.hM k) fun c=>by
    rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
    refine(bC _).mpr ?_
    convert bq (P.bD k)
    exact bk (sub_eq_zero.mpr (s7 k z)),
   Function.RightInverse.surjective (g:=ψ.hM k) fun c=>by
    rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
    refine(bC _).mpr ?_
    convert bq ((ch R (Sing X)).bD k)
    exact bk (sub_eq_zero.mpr (nI k z))⟩
  exact⟨(Ch.prodHomolEquiv (ch R (Sing A)) (ch R (Sing B)) k).symm.trans nV⟩
 rcases Dt with⟨Dv,ra,DA,Bz,Dw⟩
 rcases zR with⟨mI,BA,DB,BB,Dx⟩
 refine⟨fun k=>by
   obtain⟨e⟩:=ez ℤ k;exact(Module.Finite.equiv_iff e).mp
    ⟨by rw[←Submodule.prod_top];exact Submodule.FG.prod (Dv k).1 (mI k).1⟩,
  fun k=>by
   obtain⟨e⟩:=ez ℚ k;have:=ra k;have:=BA k;exact cn e,
  max DA DB,fun k hk=>by
   obtain⟨e⟩:=ez ℚ k;have:=Bz k (lt_of_le_of_lt (le_max_left _ _) hk)
   have:=BB k (lt_of_le_of_lt (le_max_right _ _) hk)
   exact e.symm.injective.subsingleton,?_⟩
 have nh:∀k,(cj ℚ (H ℚ (Sing X) k):ℤ) =
   (cj ℚ (H ℚ (Sing A) k):ℤ)+(cj ℚ (H ℚ (Sing B) k):ℤ):=
  fun k=>by
   obtain⟨e⟩:=ez ℚ k;have:=ra k;have:=BA k;rw[←e.finrank_eq,ck];push_cast;rfl
 simp_rw[nh,mul_add,aW]
 rw[euler_sum_extend (le_max_left DA DB) Bz,euler_sum_extend (le_max_right DA DB) BB,Dw,Dx]
lemma cont_quot_slice {Z A B Y:Type*} [TS Z] [TS A] [TS B] [TS Y] [CompactSpace A] [T2Space B]
  {q:A → B} (hq:Continuous q) (ei:Surjective q)
  {f:Z × B → Y} (hf:Continuous fun p:Z × A=>f (p.1,q p.2)) :
  Continuous f:=by
 rw[continuous_iff_continuousAt];rintro⟨hP,eD⟩
 refine Filter.tendsto_def.mpr fun W hW=> ?_
 rcases mem_nhds_iff.mp hW with⟨zT,pB,o7,zU⟩
 have hN:IsOpen ((fun p:Z × A=>f (p.1,q p.2)) ⁻¹' zT):=o7.preimage hf
 have hK:IsCompact (q ⁻¹' {eD}):=(isClosed_singleton.preimage hq).isCompact
 obtain⟨U,V,s8,jR,wl,Dy,Dz⟩:=generalized_tube_lemma isCompact_singleton hK hN
  (by rintro⟨z,a⟩ ⟨hz,ha⟩;simp only[cT] at hz;simp only[cR,cT] at ha ⊢;rwa[hz,ha])
 let V':Set B:=(q '' Vᶜ)ᶜ;have zV:IsOpen V':=(hq.isClosedMap _ jR.isClosed_compl).isOpen_compl
 have zW:eD ∈ V':=by
  rintro⟨a,wm,fi⟩;exact wm (Dy (by simpa using fi))
 have zX:U ×ˢ V' ∈ nhds (hP,eD):=prod_mem_nhds (s8.mem_nhds (wl rfl)) (zV.mem_nhds zW)
 refine Filter.mem_of_superset zX fun p hp=> ?_
 rcases p with⟨z,b⟩;rcases hp with⟨hz,hb⟩
 obtain⟨a,rfl⟩:=ei b;have wm:a ∈ V:=d7 fun ha=>hb ⟨a,ha,rfl⟩
 exact pB (Dz (show(z,a) ∈ U ×ˢ V from⟨hz,wm⟩))
lemma sing_h0 {Y:Type v} [TS Y] [PathConnectedSpace Y] (dU:Y) (σ:(Sing Y).obj 0) :
  ∃e:(Sing Y).obj 1,(Sing Y).fc 0 e=σ ∧ (Sing Y).fc 1 e=singConst dU 0:=by
 let γ:=PathConnectedSpace.somePath dU ((σ:C(GSimp 0,Y)) (gVert 0))
 refine⟨⟨fun t=>γ ⟨t.1 1,t.2.1 1,gSimp_le_one t 1⟩,γ.continuous.comp (bm ((cA 1).comp cV) _)⟩,?_,?_⟩
 ·apply bo;intro s
  have iR:(gMap (0:Fin 2).succAbove s).1 1=1:=by
   have h:=gMap_succAbove_apply (0:Fin 2) s 0;have lQ:=s.2.2;rw[ay] at lQ;exact h.trans lQ
  have sT:(⟨(gMap (0:Fin 2).succAbove s).1 1,(gMap (0:Fin 2).succAbove s).2.1 1,
    gSimp_le_one (gMap (0:Fin 2).succAbove s) 1⟩:UI)=1:=bk iR
  change γ ⟨(gMap (0:Fin 2).succAbove s).1 1,(gMap (0:Fin 2).succAbove s).2.1 1,
   gSimp_le_one (gMap (0:Fin 2).succAbove s) 1⟩=(σ:C(GSimp 0,Y)) s
  rw[sT,γ.target,gSimp_zero_eq s]
 ·apply bo;intro s
  have sT:(⟨(gMap (1:Fin 2).succAbove s).1 1,(gMap (1:Fin 2).succAbove s).2.1 1,
    gSimp_le_one (gMap (1:Fin 2).succAbove s) 1⟩:UI)=0:=
   bk (gMap_succAbove_self (1:Fin 2) s)
  change γ ⟨(gMap (1:Fin 2).succAbove s).1 1,(gMap (1:Fin 2).succAbove s).2.1 1,
   gSimp_le_one (gMap (1:Fin 2).succAbove s) 1⟩=dU
  rw[sT,γ.source]
lemma sing_h1 {Y:Type v} [TS Y] (dU:Y) (h1:∀γ:Path dU dU,γ.Homotopic (Path.refl dU)) :
  Ss (h8 (isKan_sing Y) 0 (singConst dU 0)):=by
 refine dv fun j4 j5=> ?_
 suffices h:∀a:ju 0 (Sing Y) (singConst dU 0),ep (isKan_sing Y) a=1 by
  rcases da j4 with⟨k0,rfl⟩
  rcases da j5 with⟨h9,rfl⟩
  exact(h k0).trans (h h9).symm
 intro a;rw[eK]
 let seg:C(UI,GSimp 1):=
  {toFun:=fun u=>⟨![1-(u:ℝ),(u:ℝ)],
    fun i=>by fin_cases i <;> [exact sub_nonneg.mpr u.2.2;exact u.2.1],
    by rw[az];simp⟩
   continuous_toFun:=bm (cP fun i=>by
    fin_cases i
    ·exact cK.sub cV
    ·exact cV) _}
 let a1:C(GSimp 1,Y):=a.1
 have xz:a1 (seg 0)=dU:=by
  have h:=congrArg (fun σ:C(GSimp 0,Y)=>σ (gVert 0)) (a.2 1)
  change a1 (gMap (1:Fin 2).succAbove (gVert 0))=dU at h
  convert h using 2;apply bk;funext i;fin_cases i
  ·simp[seg];exact(gMap_succAbove_apply (1:Fin 2) (gVert 0) 0).symm
  ·simp[seg];exact(gMap_succAbove_self (1:Fin 2) (gVert 0)).symm
 have n0:a1 (seg 1)=dU:=by
  have h:=congrArg (fun σ:C(GSimp 0,Y)=>σ (gVert 0)) (a.2 0)
  change a1 (gMap (0:Fin 2).succAbove (gVert 0))=dU at h
  convert h using 2;apply bk;funext i;fin_cases i
  ·simp[seg];exact(gMap_succAbove_self (0:Fin 2) (gVert 0)).symm
  ·simp[seg];exact(gMap_succAbove_apply (0:Fin 2) (gVert 0) 0).symm
 let γ:Path dU dU:=⟨a1.comp seg,xz,n0⟩;let F:=Classical.choice (h1 γ)
 let q:UI × UI → GSimp 2:=fun p=>⟨![(1-(p.1:ℝ))*(1-(p.2:ℝ)),(p.1:ℝ),(1-(p.1:ℝ))*(p.2:ℝ)],
  fun i=>by
   fin_cases i
   ·exact mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr p.2.2.2)
   ·exact p.1.2.1
   ·exact mul_nonneg (sub_nonneg.mpr p.1.2.2) p.2.2.1,
  by rw[aA];simp;ring⟩
 have ox:Continuous q:=bm (cP fun i=>by
  fin_cases i
  ·exact(cK.sub (cV.comp cF)).mul
    (cK.sub (cV.comp cN))
  ·exact cV.comp cF
  ·exact(cK.sub (cV.comp cF)).mul
    (cV.comp cN)) _
 have tu:Surjective q:=fun t=>by
  have ik:t.1 0+t.1 1+t.1 2=1:=by
   have h:=t.2.2;rw[aA] at h;linarith
  by_cases zy:t.1 1=1
  ·refine⟨(1,0),bk (funext fun i=> ?_)⟩
   have:=t.2.1 0;have:=t.2.1 2
   fin_cases i <;> simp[q] <;> linarith
  ·have fZ:0 < 1-t.1 1:=
    lt_of_le_of_ne (by linarith [gSimp_le_one t 1]) (sub_ne_zero.mpr (Ne.symm zy)).symm
   refine⟨(⟨t.1 1,t.2.1 1,gSimp_le_one t 1⟩,⟨t.1 2 / (1-t.1 1),div_nonneg (t.2.1 2) fZ.le,
     (div_le_one fZ).mpr (by linarith [t.2.1 0])⟩),bk (funext fun i=> ?_)⟩
   fin_cases i
   ·show(1-t.1 1)*(1-t.1 2 / (1-t.1 1))=t.1 0;rw[mul_sub,mul_one,mul_div_cancel₀ _ fZ.ne'];linarith
   ·rfl
   ·show(1-t.1 1)*(t.1 2 / (1-t.1 1))=t.1 2;exact mul_div_cancel₀ _ fZ.ne'
 have wn:∀gg gE,q gg=q gE → F gg=F gE:=fun gg gE he=>by
  have hs:gg.1=gE.1:=bk (congrFun (congrArg bl he) 1)
  by_cases iR:gg.1=1
  ·have v9:F gg=dU:=by rw[show gg=(1,gg.2) from dq iR rfl];exact F.apply_one _
   have va:F gE=dU:=by
    rw[show gE=(1,gE.2) from dq (hs.symm.trans iR) rfl];exact F.apply_one _
   exact v9.trans va.symm
  ·have fB:(1:ℝ)-(gg.1:ℝ) ≠ 0:=
    sub_ne_zero.mpr fun h=>iR (bk h.symm)
   have BC:(1-(gg.1:ℝ))*(gg.2:ℝ)=(1-(gE.1:ℝ))*(gE.2:ℝ):=congrFun (congrArg bl he) 2;rw[←hs] at BC
   have hu:gg.2=gE.2:=bk (mul_left_cancel₀ fB BC);rw[dq hs hu]
 let ωf:GSimp 2 → Y:=fun t=>F (d5 (tu t));have rg:∀p,ωf (q p)=F p:=fun p=>wn _ p (d6 (tu (q p)))
 have zY:Continuous ωf:=by
  have hc:Continuous fun x:PUnit.{1} × GSimp 2=>ωf x.2:=
   cont_quot_slice ox tu (by simp_rw[rg];exact F.continuous.comp cN)
  exact hc.comp ((cK:Continuous fun _=>dj).prodMk cI)
 refine⟨⟨ωf,zY⟩,?_,?_,fun i hi=> ?_⟩
 ·apply bo;intro s;change ωf (gMap (0:Fin 3).succAbove s)=dU
  have ik:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
  have DC:gMap (0:Fin 3).succAbove s=q (⟨s.1 0,s.2.1 0,gSimp_le_one s 0⟩,1):=by
   apply bk;funext j;fin_cases j
   ·exact gMap_succAbove_self 0 s |>.trans (by simp[q])
   ·exact(gMap_succAbove_apply (0:Fin 3) s 0).trans (by simp[q])
   ·exact(gMap_succAbove_apply (0:Fin 3) s 1).trans (by simp[q];linarith)
  rw[DC,rg];exact(F.prop' _ 1 (Or.inr rfl)).trans n0
 ·apply bo;intro s;change ωf (gMap (1:Fin 3).succAbove s)=a1 s
  have ik:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
  let u:UI:=⟨s.1 1,s.2.1 1,gSimp_le_one s 1⟩
  have td:gMap (1:Fin 3).succAbove s=q (0,u):=by
   apply bk;funext j;fin_cases j
   ·exact(gMap_succAbove_apply (1:Fin 3) s 0).trans (by simp[q,u];linarith)
   ·exact(gMap_succAbove_self (1:Fin 3) s).trans (by simp[q])
   ·exact(gMap_succAbove_apply (1:Fin 3) s 1).trans (by simp[q,u])
  rw[td,rg];refine(F.apply_zero u).trans (congrArg a.1 (bk (funext fun j=> ?_)))
  fin_cases j
  ·simp[seg,u];linarith
  ·simp[seg,u]
 ·have vA:i=2:=al (show i.1=2 by have en:i.1 < 3:=i.2;omega);subst vA;rw[sing_pt];apply bo;intro s
  change ωf (gMap (2:Fin 3).succAbove s)=dU
  have ik:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
  have zZ:gMap (2:Fin 3).succAbove s=q (⟨s.1 1,s.2.1 1,gSimp_le_one s 1⟩,0):=by
   apply bk;funext j;fin_cases j
   ·exact(gMap_succAbove_apply (2:Fin 3) s 0).trans (by simp[q];linarith)
   ·exact(gMap_succAbove_apply (2:Fin 3) s 1).trans (by simp[q])
   ·exact(gMap_succAbove_self (2:Fin 3) s).trans (by simp[q])
  rw[zZ,rg];exact(F.prop' _ 0 (Or.inl rfl)).trans xz
noncomputable def peelQ (d:ℕ) :∀k:ℕ,C(GSimp d × (Fin k → UI),GSimp (k+d))
 | 0=>
  ⟨fun p=>⟨fun i=>p.1.1 (finCongr (Nat.zero_add (d+1)) i),fun i=>p.1.2.1 _,
    (dp (finCongr (Nat.zero_add (d+1))) p.1.1).trans p.1.2.2⟩,
  bm (cP fun i=>(cA (finCongr (Nat.zero_add (d+1)) i)).comp
    (cV.comp (cF:Continuous (dr:GSimp d × (Fin 0 → UI) → GSimp d)))) _⟩
 | k+1=>
  {toFun:=fun p=>
    let r:ℝ:=(p.2 (an k):ℝ);let prev:=peelQ d k (p.1,p.2 ∘ am)
    ⟨fun i:Fin ((k+1)+d+1)=>
     if h:i.1 < k+d+1 then (1-r)*prev.1 ⟨i.1,h⟩ else r,
    fun i=>by
     dsimp only;split_ifs with h
     ·exact mul_nonneg (sub_nonneg.mpr (p.2 (an k)).2.2) (prev.2.1 _)
     ·exact(p.2 (an k)).2.1,
    by
     have mx:(aO.sum fun i:Fin ((k+1)+d+1)=>
       if h:i.1 < k+d+1 then (1-r)*prev.1 ⟨i.1,h⟩ else r) =
       (aO.sum fun j:Fin (k+d+1)=>(1-r)*prev.1 j)+r:=by
      have he:(k+1)+d=(k+d)+1:=dB k d
      let fn:Fin ((k+1)+d+1) → ℝ:=fun i=>
       if h:i.1 < k+d+1 then (1-r)*prev.1 ⟨i.1,h⟩ else r
      let e:Fin ((k+1)+d+1) ≃ Fin ((k+d+1)+1):=finCongr (by omega);rw[←dp e.symm fn,av];congr 1
      ·refine aS rfl fun j _=> ?_
       change fn ⟨j.1,by omega⟩=_;dsimp only[fn];rw[dif_pos j.2]
      ·change fn ⟨k+d+1,by omega⟩=r;dsimp only[fn];rw[dif_neg (by omega)]
     rw[mx,←aU,prev.2.2];ring⟩
   continuous_toFun:=by
    have iM:Continuous fun p:GSimp d × (Fin (k+1) → UI)=>
      peelQ d k (p.1,p.2 ∘ am):=
     (peelQ d k).continuous.comp (cF.prodMk (cP fun j=>(cA j.castSucc).comp cN))
    have hr:Continuous fun p:GSimp d × (Fin (k+1) → UI)=>
      ((p.2 (an k):UI):ℝ):=
     cV.comp ((cA (an k)).comp cN)
    refine bm (cP fun i=> ?_) _
    by_cases h:i.1 < k+d+1
    ·simp_rw[dif_pos h]
     have qx:Continuous fun p:GSimp d × (Fin (k+1) → UI)=>
       (peelQ d k (p.1,p.2 ∘ am)).1 ⟨i.1,h⟩:=
      ((cA (⟨i.1,h⟩:Fin (k+d+1))).comp cV).comp iM
     exact(cK.sub hr).mul qx
    ·simp_rw[dif_neg h];exact hr}
lemma peelQ_zero_val {d:ℕ} (τ:GSimp d) (v:Fin 0 → UI) (i:Fin (0+d+1)) :
  (peelQ d 0 (τ,v)).1 i=τ.1 ⟨i.1,by have:=i.2;omega⟩:=by
 unfold peelQ;rfl
lemma peelQ_succ_last {d k:ℕ} (τ:GSimp d) (v:Fin (k+1) → UI) :
  (peelQ d (k+1) (τ,v)).1 ⟨k+d+1,by omega⟩=(v (an k):ℝ):=by
 unfold peelQ;exact dif_neg (lt_irrefl (k+d+1))
lemma peelQ_succ_lt {d k:ℕ} (τ:GSimp d) (v:Fin (k+1) → UI) {i:Fin ((k+1)+d+1)} (hi:i.1 < k+d+1) :
  (peelQ d (k+1) (τ,v)).1 i =
   (1-(v (an k):ℝ))*(peelQ d k (τ,v ∘ am)).1 ⟨i.1,hi⟩:=by
 conv_lhs=>unfold peelQ
 exact dif_pos hi
lemma peelQ_surj (d:ℕ):∀k:ℕ,Surjective (peelQ d k)
 | 0=>fun t=>
  ⟨(⟨fun i=>t.1 ⟨i.1,by have:=i.2;omega⟩,fun i=>t.2.1 _,
    (aZ
     (fun (i:Fin (d+1)) _=>(⟨i.1,by have:=i.2;omega⟩:Fin (0+d+1)))
     (fun _ _=>aP _)
     (fun a _ b _ h=>by
      apply al;have hv:=congrArg Fin.val h;dsimp only at hv;exact hv)
     (fun j _=>⟨⟨j.1,by have:=j.2;omega⟩,aP _,rfl⟩)
     (fun _ _=>rfl)).trans t.2.2⟩,fun i=>Fin.elim0 i),
  bk (funext fun i=>peelQ_zero_val _ _ i)⟩
 | k+1=>fun t=>by
  let il:Fin ((k+1)+d+1):=⟨k+d+1,by omega⟩;let r:=t.1 il
  have o2:0 ≤ r:=t.2.1 il;have lI:r ≤ 1:=gSimp_le_one t il
  have ik:(aO.sum fun j:Fin (k+d+1)=>t.1 ⟨j.1,by omega⟩)+r=1:=by
   let e:Fin ((k+1)+d+1) ≃ Fin ((k+d+1)+1):=finCongr (by omega)
   have h:=t.2.2;rw[←dp e.symm t.1,av] at h;exact h
  by_cases h1:r=1
  ·refine⟨(gVert 0,fun _=>1),bk (funext fun i=> ?_)⟩
   by_cases hi:i.1 < k+d+1
   ·rw[peelQ_succ_lt _ _ hi,show((1:UI):ℝ)=1 from rfl,sub_self,zero_mul]
    have:=b2 (f:=fun a:Fin (k+d+1)=>t.1 ⟨a.1,by omega⟩)
     (fun a _=>t.2.1 _) (aP ⟨i.1,hi⟩)
    linarith [t.2.1 i]
   ·have lH:i=il:=al (by have:=i.2;dsimp only[il];omega);rw[lH,peelQ_succ_last];exact h1.symm
  ·have fZ:0 < 1-r:=lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm h1)).symm
   let t':GSimp (k+d):=
    ⟨fun j=>t.1 ⟨j.1,by omega⟩ / (1-r),fun j=>div_nonneg (t.2.1 _) fZ.le,by
     simp_rw[div_eq_mul_inv,←aV]
     rw[show(aO.sum fun j:Fin (k+d+1)=>t.1 ⟨j.1,by omega⟩) =
      1-r by linarith]
     exact mul_inv_cancel₀ fZ.ne'⟩
   obtain⟨⟨τ,v⟩,DD⟩:=peelQ_surj d k t';let rI:UI:=⟨r,o2,lI⟩
   let v':Fin (k+1) → UI:=fun j=>
    if h:j.1 < k then v ⟨j.1,h⟩ else rI
   have DE:v' ∘ am=v:=funext fun j=>dif_pos j.2;have BD:v' (an k)=rI:=dif_neg (lt_irrefl k)
   refine⟨(τ,v'),bk (funext fun i=> ?_)⟩
   by_cases hi:i.1 < k+d+1
   ·rw[peelQ_succ_lt _ _ hi,BD,DE,DD];exact mul_div_cancel₀ _ fZ.ne'
   ·have lH:i=il:=al (by have:=i.2;dsimp only[il];omega);rw[lH,peelQ_succ_last,BD]
lemma peelQ_fiber (d:ℕ):∀ (k:ℕ) (gg gE:GSimp d × (Fin k → UI)),
  peelQ d k gg=peelQ d k gE → gg=gE ∨ (gg.2 ∈ Cube.boundary (Fin k) ∧ gE.2 ∈ Cube.boundary (Fin k))
 | 0,⟨pC,k5⟩,⟨pD,o8⟩,h=>Or.inl (dq (bk (funext fun i=>by
   have hi:=congrFun (congrArg bl h) ⟨i.1,by have:=i.2;omega⟩
   rwa[peelQ_zero_val,peelQ_zero_val] at hi))
   (funext fun i=>Fin.elim0 i))
 | k+1,⟨pC,k5⟩,⟨pD,o8⟩,h=>by
  have mx:k5 (an k)=o8 (an k):=bk (by
   have hi:=congrFun (congrArg bl h) ⟨k+d+1,by omega⟩
   rwa[peelQ_succ_last,peelQ_succ_last] at hi)
  by_cases h1:k5 (an k)=1
  ·exact Or.inr ⟨⟨an k,Or.inr h1⟩,⟨an k,Or.inr (mx.symm.trans h1)⟩⟩
  ·have fB:(1:ℝ)-(k5 (an k):ℝ) ≠ 0:=
    sub_ne_zero.mpr fun e=>h1 (bk e.symm)
   have iM:peelQ d k (pC,k5 ∘ am)=peelQ d k (pD,o8 ∘ am):=
    bk (funext fun j=>by
     have hj:=congrFun (congrArg bl h) ⟨j.1,by have:=j.2;omega⟩
     rw[peelQ_succ_lt _ _ j.2,peelQ_succ_lt _ _ j.2,←mx] at hj
     exact mul_left_cancel₀ fB hj)
   rcases peelQ_fiber d k _ _ iM with he|⟨⟨ie,wo⟩,⟨ig,wq⟩⟩
   ·have nV:pC=pD:=congrArg dr he;have oC:k5 ∘ am=o8 ∘ am:=congrArg ds he
    refine Or.inl (dq nV (funext fun j=> ?_))
    cases j using aE with
    | last=>exact mx
    | cast a=>exact congrFun oC a
   ·exact Or.inr ⟨⟨ie.castSucc,wo⟩,⟨ig.castSucc,wq⟩⟩
lemma peelQ_zero_right (d:ℕ):∀ (k:ℕ) (p:GSimp d × (Fin k → UI))
  (i:Fin (k+d+1)),d < i.1 → (peelQ d k p).1 i=0 → p.2 ∈ Cube.boundary (Fin k)
 | 0,_,i,hi,_=>absurd hi (by have:=i.2;omega)
 | k+1,⟨τ,v⟩,i,hi,hz=>by
  by_cases en:i.1 < k+d+1
  ·rw[peelQ_succ_lt _ _ en] at hz
   rcases mul_eq_zero.mp hz with hr|hp
   ·exact⟨an k,Or.inr (bk (show(v (an k):ℝ)=1 by linarith))⟩
   ·obtain⟨a,ha⟩:=peelQ_zero_right d k (τ,v ∘ am) ⟨i.1,en⟩ hi hp;exact⟨a.castSucc,ha⟩
  ·have lH:i=⟨k+d+1,by omega⟩:=
    al (show i.1=k+d+1 by have:i.1 < (k+1)+d+1:=i.2;omega)
   rw[lH,peelQ_succ_last] at hz;exact⟨an k,Or.inl (bk hz)⟩
lemma peelQ_zero_left (d:ℕ):∀ (k:ℕ) (p:GSimp d × (Fin k → UI)) (i:Fin (d+1)),
  (peelQ d k p).1 ⟨i.1,by have:=i.2;omega⟩=0 →
   p.1.1 i=0 ∨ p.2 ∈ Cube.boundary (Fin k)
 | 0,⟨τ,v⟩,i,hz=>Or.inl (by rwa[peelQ_zero_val] at hz)
 | k+1,⟨τ,v⟩,i,hz=>by
  rw[peelQ_succ_lt _ _ (show i.1 < k+d+1 by have:=i.2;omega)] at hz
  rcases mul_eq_zero.mp hz with hr|hp
  ·exact Or.inr ⟨an k,Or.inr (bk (show(v (an k):ℝ)=1 by linarith))⟩
  ·rcases peelQ_zero_left d k (τ,v ∘ am) i hp with h|⟨a,ha⟩
   ·exact Or.inl h
   ·exact Or.inr ⟨a.castSucc,ha⟩
lemma peelQ_face_left {d:ℕ} (a:Fin (d+2)) :∀ (k:ℕ) (s:GSimp d) (v:Fin k → UI),
   gMap (⟨a.1,by have:=a.2;omega⟩:Fin (k+(d+1)+1)).succAbove (peelQ d k (s,v)) =
    peelQ (d+1) k (gMap a.succAbove s,v)
 | 0,s,v=>bk (funext fun i=>by
  rw[peelQ_zero_val];let a0:Fin (0+(d+1)+1):=⟨a.1,by have:=a.2;omega⟩
  by_cases BE:i=a0
  ·subst BE;exact(gMap_succAbove_self a0 _).trans (gMap_succAbove_self a s).symm
  ·obtain⟨b,rfl⟩:=aD BE;rw[gMap_succAbove_apply,peelQ_zero_val]
   have he:(⟨(a0.succAbove b).1,by have:=(a0.succAbove b).2;omega⟩:Fin (d+2)) =
     a.succAbove ⟨b.1,by have:=b.2;omega⟩:=al (by simp[val_sAbove,a0])
   rw[he,gMap_succAbove_apply])
 | k+1,s,v=>by
  have ih:=peelQ_face_left a k s (v ∘ am);let ak:Fin (k+(d+1)+1):=⟨a.1,by have:=a.2;omega⟩
  let ak1:Fin ((k+1)+(d+1)+1):=⟨a.1,by have:=a.2;omega⟩;apply bk;funext i
  by_cases en:i.1 < k+(d+1)+1
  ·rw[peelQ_succ_lt _ _ en,←ih];let j:Fin (k+(d+1)+1):=⟨i.1,en⟩
   change(gMap ak1.succAbove _).1 i=(1-_)*(gMap ak.succAbove _).1 j
   by_cases uj:j=ak
   ·have kk:i=ak1:=al (show i.1=a.1 from congrArg Fin.val uj)
    rw[uj,kk,gMap_succAbove_self,gMap_succAbove_self,mul_zero]
   ·obtain⟨b,v6⟩:=aD uj
    have sQ:b.1 < k+d+1:=by have:=b.2;omega
    have kk:i=ak1.succAbove ⟨b.1,by omega⟩:=al (by
     have hv:(ak.succAbove b).1=i.1:=congrArg Fin.val v6
     rw[←hv];simp only[val_sAbove,ak,ak1])
    rw[←v6,kk,gMap_succAbove_apply,gMap_succAbove_apply,peelQ_succ_lt _ _ sQ];rfl
  ·have kk:i=⟨k+(d+1)+1,by omega⟩:=
    al (show i.1=k+(d+1)+1 by have:i.1 < (k+1)+(d+1)+1:=i.2;omega)
   have hl:(⟨k+(d+1)+1,by omega⟩:Fin ((k+1)+(d+1)+1)) =
     ak1.succAbove ⟨k+d+1,by omega⟩:=
    al (by rw[val_sAbove];dsimp only[ak1];have:=a.2;split_ifs <;> omega)
   rw[kk,peelQ_succ_last,hl,gMap_succAbove_apply,peelQ_succ_last]
lemma sing_spi_pDiv {p:ℕ} {Y:Type v} [TS Y] (dU:Y) (d:ℕ)
  (mM:∀a:Additive (HomotopyGroup.Pi (d+2) Y dU),∃b,p • b=a) :
  ∀a:Additive (h8 (isKan_sing Y) (d+1) (singConst dU 0)),∃b,p • b=a:=by
 let r:=d+1
 have h1c:CompactSpace (GSimp 1 × (Fin r → UI)):=
  let _:=compactSpace_gSimp 1;inferInstance
 have Bm:CompactSpace (GSimp 2 × (Fin r → UI)):=
  let _:=compactSpace_gSimp 2;inferInstance
 let gK:C(GSimp 1,UI):=⟨fun τ=>⟨τ.1 1,τ.2.1 1,gSimp_le_one τ 1⟩,bm ((cA 1).comp cV) _⟩
 let kY:C(GSimp 1 × (Fin r → UI),Fin (r+1) → UI):=⟨fun p=>aG (gK p.1) p.2,
  cP fun j=>by
   cases j using aF with
   | zero=>exact gK.continuous.comp cF
   | succ a=>exact(cA a).comp cN⟩
 have gG:∀ {p:GSimp 1 × (Fin r → UI)},
   (p.1.1 0=0 ∨ p.1.1 1=0 ∨ p.2 ∈ Cube.boundary (Fin r)) →
    kY p ∈ Cube.boundary (Fin (r+1)):=by
  rintro⟨τ,v⟩ (h0|h1|⟨a,ha⟩)
  ·have hs:τ.1 0+τ.1 1=1:=by have h:=τ.2.2;rw[az] at h;exact h
   exact⟨0,Or.inr (bk (show τ.1 1=1 by linarith))⟩
  ·exact⟨0,Or.inl (bk h1)⟩
  ·exact⟨a.succ,ha⟩
 let s9:∀ (G:C(GSimp 2 × (Fin r → UI),Y)),(∀τ v,v ∈ Cube.boundary (Fin r) → G (τ,v)=dU) →
   {ω:C(GSimp (r+2),Y) // ∀p,ω (peelQ 2 r p)=G p}:=fun G sa=>by
  let fn:GSimp (r+2) → Y:=fun t=>G (d5 (peelQ_surj 2 r t))
  have ib:∀p,fn (peelQ 2 r p)=G p:=fun p=>by
   rcases peelQ_fiber 2 r _ p (d6 (peelQ_surj 2 r (peelQ 2 r p))) with
    he|⟨n1,lG⟩
   ·exact congrArg G he
   ·exact(sa _ _ n1).trans (sa _ _ lG).symm
  have xL:Continuous fun x:PUnit.{1} × GSimp (r+2)=>fn x.2:=
   cont_quot_slice (peelQ 2 r).continuous (peelQ_surj 2 r) (by
    have he:(fun x:PUnit.{1} × (GSimp 2 × (Fin r → UI))=>fn (peelQ 2 r x.2)) =
      fun x=>G x.2:=funext fun x=>ib x.2
    rw[he];exact G.continuous.comp cN)
  exact⟨⟨fn,xL.comp ((cK:Continuous fun _=>dj).prodMk cI)⟩,ib⟩
 let kZ:GenLoop (Fin (r+1)) Y dU → ju r (Sing Y) (singConst dU 0):=fun f=>by
  let G:C(GSimp 1 × (Fin r → UI),Y):=f.1.comp kY
  let fn:GSimp (r+1) → Y:=fun t=>G (d5 (peelQ_surj 1 r t))
  have ib:∀p,fn (peelQ 1 r p)=G p:=fun p=>by
   rcases peelQ_fiber 1 r _ p (d6 (peelQ_surj 1 r (peelQ 1 r p))) with
    he|⟨n1,lG⟩
   ·exact congrArg G he
   ·exact(f.2 _ (gG (Or.inr (Or.inr n1)))).trans
     (f.2 _ (gG (Or.inr (Or.inr lG)))).symm
  have xL:Continuous fun x:PUnit.{1} × GSimp (r+1)=>fn x.2:=
   cont_quot_slice (peelQ 1 r).continuous (peelQ_surj 1 r) (by
    have he:(fun x:PUnit.{1} × (GSimp 1 × (Fin r → UI))=>fn (peelQ 1 r x.2)) =
      fun x=>G x.2:=funext fun x=>ib x.2
    rw[he];exact G.continuous.comp cN)
  refine⟨⟨fn,xL.comp ((cK:Continuous fun _=>dj).prodMk cI)⟩,fun i=> ?_⟩
  rw[sing_pt];apply bo;intro s;obtain⟨p,hp⟩:=peelQ_surj 1 r (gMap i.succAbove s)
  change fn (gMap i.succAbove s)=dU;rw[←hp,ib]
  have uh:(peelQ 1 r p).1 i=0:=hp.symm ▸ gMap_succAbove_self i s
  by_cases kk:i.1 ≤ 1
  ·rcases peelQ_zero_left 1 r p ⟨i.1,by omega⟩ uh with hz|hb
   ·by_cases lo:i.1=0
    ·have he:(⟨i.1,by omega⟩:Fin 2)=0:=al lo;exact f.2 _ (gG (Or.inl (he ▸ hz)))
    ·have he:(⟨i.1,by omega⟩:Fin 2)=1:=al (show i.1=1 by omega)
     exact f.2 _ (gG (Or.inr (Or.inl (he ▸ hz))))
   ·exact f.2 _ (gG (Or.inr (Or.inr hb)))
  ·exact f.2 _ (gG (Or.inr (Or.inr
    (peelQ_zero_right 1 r p i (show 1 < i.1 by omega) uh))))
 have h6:∀ (f:GenLoop (Fin (r+1)) Y dU) (p:GSimp 1 × (Fin r → UI)),
   ((kZ f).1:C(GSimp (r+1),Y)) (peelQ 1 r p)=f (kY p):=fun f p=>by
  rcases peelQ_fiber 1 r _ p (d6 (peelQ_surj 1 r (peelQ 1 r p))) with
   he|⟨n1,lG⟩
  ·exact congrArg (f ∘ kY) he
  ·exact(f.2 _ (gG (Or.inr (Or.inr n1)))).trans
    (f.2 _ (gG (Or.inr (Or.inr lG)))).symm
 have my:∀ (ω:C(GSimp (r+2),Y)),(∀p:GSimp 2 × (Fin r → UI),p.2 ∈ Cube.boundary (Fin r) →
    ω (peelQ 2 r p)=dU) →
   ∀ (i:Fin (r+3)),3 ≤ i.1 →
    (Sing Y).fc i ω=(Sing Y).pt (singConst dU 0) (r+1):=by
  intro ω A0 i hi;rw[sing_pt];apply bo;intro s;obtain⟨p,hp⟩:=peelQ_surj 2 r (gMap i.succAbove s)
  change ω (gMap i.succAbove s)=dU;rw[←hp]
  exact A0 p (peelQ_zero_right 2 r p i (by omega) (hp.symm ▸ gMap_succAbove_self i s))
 have n7:∀a:ju r (Sing Y) (singConst dU 0),
   ∃f:GenLoop (Fin (r+1)) Y dU,kZ f=a:=fun a=>by
  let a1:C(GSimp (r+1),Y):=a.1
  let emb:C(Fin (r+1) → UI,GSimp (r+1)):=
   {toFun:=fun u=>
     peelQ 1 r (⟨![1-(u 0:ℝ),(u 0:ℝ)],
      fun i=>by fin_cases i <;> [exact sub_nonneg.mpr (u 0).2.2;exact(u 0).2.1],
      by rw[az];simp⟩,u ∘ Fin.succ)
    continuous_toFun:=(peelQ 1 r).continuous.comp
     ((bm (cP fun i=>by
       fin_cases i
       ·exact cK.sub (cV.comp (cA 0))
       ·exact cV.comp (cA 0)) _).prodMk
      (cP fun j=>cA j.succ))}
  have rh:∀t:GSimp (r+1),(∃i,t.1 i=0) → a1 t=dU:=by
   rintro t ⟨i,hi⟩
   let s:GSimp r:=⟨t.1 ∘ i.succAbove,fun j=>t.2.1 _,by
    have h:=t.2.2;rw[ax _ i,hi,zero_add] at h;exact h⟩
   have DF:gMap i.succAbove s=t:=bk (funext fun j=>by
    by_cases l9:j=i
    ·rw[l9,gMap_succAbove_self,hi]
    ·obtain⟨b,rfl⟩:=aD l9;exact gMap_succAbove_apply i s b)
   have hf:(Sing Y).fc i a1=(Sing Y).pt (singConst dU 0) r:=a.2 i;rw[sing_pt] at hf
   rw[←DF];exact congrArg (fun σ:C(GSimp r,Y)=>σ s) hf
  have rj:∀ (k:ℕ) (τ:GSimp 1) (v:Fin k → UI),(τ.1 0=0 ∨ τ.1 1=0 ∨ v ∈ Cube.boundary (Fin k)) →
     ∃i,(peelQ 1 k (τ,v)).1 i=0:=by
   intro k;induction k with
   | zero=>
    rintro τ v (h0|h1|⟨j,_⟩)
    ·exact⟨0,(peelQ_zero_val τ v 0).trans h0⟩
    ·exact⟨1,(peelQ_zero_val τ v 1).trans h1⟩
    ·exact Fin.elim0 j
   | succ k ih=>
    rintro τ v (h0|h1|⟨j,hj⟩)
    ·obtain⟨i,hi⟩:=ih τ (v ∘ am) (Or.inl h0)
     exact⟨⟨i.1,by have:=i.2;omega⟩,
      (peelQ_succ_lt _ _ i.2).trans (by rw[hi,mul_zero])⟩
    ·obtain⟨i,hi⟩:=ih τ (v ∘ am) (Or.inr (Or.inl h1))
     exact⟨⟨i.1,by have:=i.2;omega⟩,
      (peelQ_succ_lt _ _ i.2).trans (by rw[hi,mul_zero])⟩
    ·cases j using aE with
     | last=>
      rcases hj with h0|h1
      ·exact⟨⟨k+1+1,by omega⟩,
        (peelQ_succ_last _ _).trans (congrArg bl h0)⟩
      ·exact⟨⟨0,by omega⟩,(peelQ_succ_lt _ _ (show 0 < k+1+1 by omega)).trans
        (by rw[congrArg bl h1];simp)⟩
     | cast b=>
      obtain⟨i,hi⟩:=ih τ (v ∘ am) (Or.inr (Or.inr ⟨b,hj⟩))
      exact⟨⟨i.1,by have:=i.2;omega⟩,
       (peelQ_succ_lt _ _ i.2).trans (by rw[hi,mul_zero])⟩
  let f:GenLoop (Fin (r+1)) Y dU:=
   ⟨a1.comp emb,fun u ⟨j,hj⟩=>rh _ (rj r _ (u ∘ Fin.succ) (by
    cases j using aF with
    | zero=>
     rcases hj with h0|h1
     ·exact Or.inr (Or.inl (by simp[h0]))
     ·exact Or.inl (by simp[h1])
    | succ b=>exact Or.inr (Or.inr ⟨b,hj⟩)))⟩
  refine⟨f,bk (bo fun t=> ?_)⟩
  obtain⟨⟨τ,v⟩,rfl⟩:=peelQ_surj 1 r t;rw[h6];change a1 (emb (kY (τ,v)))=a1 (peelQ 1 r (τ,v))
  have hs:τ.1 0+τ.1 1=1:=by have h:=τ.2.2;rw[az] at h;exact h
  have hτ:(⟨![1-(gK τ:ℝ),(gK τ:ℝ)],
    fun i=>by fin_cases i <;> [exact sub_nonneg.mpr (gK τ).2.2;exact(gK τ).2.1],
    by rw[az];simp⟩:GSimp 1)=τ:=bk (funext fun i=>by
   fin_cases i
   ·simp[gK];linarith
   ·simp[gK])
  exact congrArg a1 (congrArg (peelQ 1 r) (dq hτ (funext fun _=>rfl)))
 have o9:∀ {f g:GenLoop (Fin (r+1)) Y dU},GenLoop.Homotopic f g →
   fC (kZ f) (kZ g):=fun {f g} nh=>by
  let F:=Classical.choice nh
  let q2:C(UI × UI,GSimp 2):=
   {toFun:=fun su=>
     ⟨![(1-(su.1:ℝ))*(1-(su.2:ℝ)),(su.1:ℝ)*(1-(su.2:ℝ)),(su.2:ℝ)],
     fun i=>by
      fin_cases i
      ·exact mul_nonneg (sub_nonneg.mpr su.1.2.2) (sub_nonneg.mpr su.2.2.2)
      ·exact mul_nonneg su.1.2.1 (sub_nonneg.mpr su.2.2.2)
      ·exact su.2.2.1,
     by rw[aA];simp;ring⟩
    continuous_toFun:=bm (cP fun i=>by
     fin_cases i
     ·exact(cK.sub (cV.comp cF)).mul
       (cK.sub (cV.comp cN))
     ·exact(cV.comp cF).mul
       (cK.sub (cV.comp cN))
     ·exact cV.comp cN) _}
  have pE:Surjective q2:=fun τ=>by
   have hs:τ.1 0+τ.1 1+τ.1 2=1:=by
    have h:=τ.2.2;rw[aA] at h;linarith
   by_cases h2:τ.1 2=1
   ·refine⟨(0,1),bk (funext fun i=> ?_)⟩
    have:=τ.2.1 0;have:=τ.2.1 1;fin_cases i <;> simp[q2] <;> linarith
   ·have hp:0 < 1-τ.1 2:=
     lt_of_le_of_ne (by linarith [gSimp_le_one τ 2]) (sub_ne_zero.mpr (Ne.symm h2)).symm
    refine⟨(⟨τ.1 1 / (1-τ.1 2),div_nonneg (τ.2.1 1) hp.le,
      (div_le_one hp).mpr (by linarith [τ.2.1 0])⟩,
     ⟨τ.1 2,τ.2.1 2,gSimp_le_one τ 2⟩),bk (funext fun i=> ?_)⟩
    fin_cases i
    ·show(1-τ.1 1 / (1-τ.1 2))*(1-τ.1 2)=τ.1 0;rw[sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'];linarith
    ·show τ.1 1 / (1-τ.1 2)*(1-τ.1 2)=τ.1 1;exact div_mul_cancel₀ _ hp.ne'
    ·rfl
  let Gfn:GSimp 2 × (Fin r → UI) → Y:=fun p=>
   let su:=d5 (pE p.1);F (su.1,aG su.2 p.2)
  have pF:∀su v,Gfn (q2 su,v)=F (su.1,aG su.2 v):=fun su v=>by
   let su':=d5 (pE (q2 su));have he:q2 su' = q2 su:=d6 (pE (q2 su))
   have hu:su'.2=su.2:=bk (congrFun (congrArg bl he) 2)
   by_cases xB:su.2=1
   ·have hb:aG (1:UI) v ∈ Cube.boundary (Fin (r+1)):=⟨0,Or.inr rfl⟩
    change F (su'.1,aG su'.2 v)=F (su.1,aG su.2 v)
    rw[hu,xB];exact(F.prop' su'.1 _ hb).trans (F.prop' su.1 _ hb).symm
   ·have fB:(1:ℝ)-(su.2:ℝ) ≠ 0:=sub_ne_zero.mpr fun e=>xB (bk e.symm)
    have h1:(su'.1:ℝ)*(1-(su'.2:ℝ))=(su.1:ℝ)*(1-(su.2:ℝ)):=congrFun (congrArg bl he) 1;rw[hu] at h1
    have hs:su'.1=su.1:=bk (mul_right_cancel₀ fB h1);change F (su'.1,aG su'.2 v)=_;rw[hs,hu]
  have DG:Continuous Gfn:=by
   have hc:Continuous fun p:(Fin r → UI) × GSimp 2=>Gfn (p.2,p.1):=
    cont_quot_slice q2.continuous pE (by
     have he:(fun p:(Fin r → UI) × (UI × UI)=>
       Gfn (q2 p.2,p.1))=fun p=>F (p.2.1,aG p.2.2 p.1):=
      funext fun p=>pF p.2 p.1
     rw[he]
     refine F.continuous.comp ((cF.comp cN).prodMk (cP fun j=> ?_))
     cases j using aF with
     | zero=>exact cN.comp cN
     | succ b=>exact(cA b).comp cF)
   exact hc.comp (cN.prodMk cF)
  have sa:∀τ v,v ∈ Cube.boundary (Fin r) → Gfn (τ,v)=dU:=by
   rintro τ v ⟨b,hb⟩;obtain⟨su,rfl⟩:=pE τ;rw[pF]
   have qK:aG su.2 v ∈ Cube.boundary (Fin (r+1)):=⟨b.succ,hb⟩
   exact(F.prop' _ _ qK).trans (f.prop _ qK)
  obtain⟨ω,hω⟩:=s9 ⟨Gfn,DG⟩ sa
  refine⟨ω,?_,?_,fun i hi=> ?_⟩
  ·apply bo;intro t;obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
   have hs:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
   change ω (gMap (⟨(0:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=_
   rw[peelQ_face_left (0:Fin 3) r s v,hω,h6]
   have hq:gMap (0:Fin 3).succAbove s=q2 (1,gK s):=bk (funext fun j=>by
    fin_cases j
    ·exact(gMap_succAbove_self 0 s).trans (by simp[q2])
    ·exact(gMap_succAbove_apply (0:Fin 3) s 0).trans (by simp[q2,gK];linarith)
    ·exact(gMap_succAbove_apply (0:Fin 3) s 1).trans (by simp[q2,gK]))
   rw[hq];exact(pF _ v).trans (F.apply_one _)
  ·apply bo;intro t;obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
   have hs:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
   change ω (gMap (⟨(1:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=_
   rw[peelQ_face_left (1:Fin 3) r s v,hω,h6]
   have hq:gMap (1:Fin 3).succAbove s=q2 (0,gK s):=bk (funext fun j=>by
    fin_cases j
    ·exact(gMap_succAbove_apply (1:Fin 3) s 0).trans (by simp[q2,gK];linarith)
    ·exact(gMap_succAbove_self 1 s).trans (by simp[q2])
    ·exact(gMap_succAbove_apply (1:Fin 3) s 1).trans (by simp[q2,gK]))
   rw[hq];exact(pF _ v).trans (F.apply_zero _)
  ·by_cases vA:i.1=2
   ·have lH:i=⟨2,by omega⟩:=al vA;rw[lH,sing_pt];apply bo;intro t
    obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
    have hs:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
    change ω (gMap (⟨(2:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=dU
    rw[peelQ_face_left (2:Fin 3) r s v,hω]
    have hq:gMap (2:Fin 3).succAbove s=q2 (gK s,0):=bk (funext fun j=>by
     fin_cases j
     ·exact(gMap_succAbove_apply (2:Fin 3) s 0).trans (by simp[q2,gK];linarith)
     ·exact(gMap_succAbove_apply (2:Fin 3) s 1).trans (by simp[q2,gK])
     ·exact(gMap_succAbove_self 2 s).trans (by simp[q2]))
    rw[hq];change Gfn (q2 (gK s,0),v)=dU;rw[pF]
    have qK:aG (0:UI) v ∈ Cube.boundary (Fin (r+1)):=⟨0,Or.inl rfl⟩
    exact(F.prop' _ _ qK).trans (f.prop _ qK)
   ·exact my ω (fun p hp=>(hω p).trans (sa p.1 p.2 hp)) i (by omega)
 have oa:∀ (f g:GenLoop (Fin (r+1)) Y dU),
   fk (kZ f) (kZ g) (kZ (GenLoop.transAt 0 f g)):=fun f g=>by
  let Fb:Bool → Set (GSimp 2 × (Fin r → UI)):=fun b=>
   if b then {p|p.1.1 2 ≤ p.1.1 0} else {p|p.1.1 0 ≤ p.1.1 2}
  have A1:∀b,IsClosed (Fb b):=fun b=>by
   cases b <;> exact isClosed_le
    (((cA _).comp cV).comp cF)
    (((cA _).comp cV).comp cF)
  have sb:∀p,∃b,p ∈ Fb b:=fun p=>
   if h:p.1.1 2 ≤ p.1.1 0 then ⟨true,h⟩ else ⟨false,le_of_not_ge h⟩
  let uT:C(GSimp 2,UI):=⟨fun τ=>d3 0 1 zero_le_one (1-τ.1 0+τ.1 2),
   continuous_projIcc.comp ((cK.sub ((cA 0).comp cV)).add ((cA 2).comp cV))⟩
  let uF:C(GSimp 2,UI):=⟨fun τ=>d3 0 1 zero_le_one (τ.1 2-τ.1 0),
   continuous_projIcc.comp (((cA 2).comp cV).sub ((cA 0).comp cV))⟩
  let gb:Bool → C(GSimp 2 × (Fin r → UI),Y):=fun b=>
   if b then
    f.1.comp ⟨fun p=>aG (uT p.1) p.2,cP fun j=>by
     cases j using aF with
     | zero=>exact uT.continuous.comp cF
     | succ a=>exact(cA a).comp cN⟩
   else
    g.1.comp ⟨fun p=>aG (uF p.1) p.2,cP fun j=>by
     cases j using aF with
     | zero=>exact uF.continuous.comp cF
     | succ a=>exact(cA a).comp cN⟩
  obtain⟨G,hG⟩:=paste_fin (F:=Fb) A1 sb gb fun fe fs p h1 h2=>by
   have vU:d3 0 1 zero_le_one (0:ℝ)=0:=d4 zero_le_one ⟨le_rfl,zero_le_one⟩
   have BF:d3 0 1 zero_le_one (1:ℝ)=1:=d4 zero_le_one ⟨zero_le_one,le_rfl⟩
   cases fe <;> cases fs
   ·rfl
   ·have he:p.1.1 0=p.1.1 2:=le_antisymm h1 h2;change g (aG (uF p.1) p.2)=f (aG (uT p.1) p.2)
    have tI:uF p.1=0:=by
     change d3 0 1 zero_le_one (p.1.1 2-p.1.1 0)=0;rw[he,sub_self,vU]
    have A2:uT p.1=1:=by
     change d3 0 1 zero_le_one (1-p.1.1 0+p.1.1 2)=1;rw[he,sub_add_cancel,BF]
    rw[tI,A2];exact(g.prop _ ⟨0,Or.inl rfl⟩).trans (f.prop _ ⟨0,Or.inr rfl⟩).symm
   ·have he:p.1.1 0=p.1.1 2:=le_antisymm h2 h1;change f (aG (uT p.1) p.2)=g (aG (uF p.1) p.2)
    have A2:uT p.1=1:=by
     change d3 0 1 zero_le_one (1-p.1.1 0+p.1.1 2)=1;rw[he,sub_add_cancel,BF]
    have tI:uF p.1=0:=by
     change d3 0 1 zero_le_one (p.1.1 2-p.1.1 0)=0;rw[he,sub_self,vU]
    rw[A2,tI];exact(f.prop _ ⟨0,Or.inr rfl⟩).trans (g.prop _ ⟨0,Or.inl rfl⟩).symm
   ·rfl
  have sa:∀τ v,v ∈ Cube.boundary (Fin r) → G (τ,v)=dU:=by
   rintro τ v ⟨b,hb⟩;obtain⟨c,hc⟩:=sb (τ,v);rw[hG c _ hc]
   cases c <;> [exact g.prop _ ⟨b.succ,hb⟩;exact f.prop _ ⟨b.succ,hb⟩]
  obtain⟨ω,hω⟩:=s9 G sa
  refine⟨ω,?_,?_,?_,fun i hi=>my ω (fun p hp=>(hω p).trans (sa p.1 p.2 hp)) i hi⟩
  ·apply bo;intro t;obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
   change ω (gMap (⟨(0:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=_
   rw[peelQ_face_left (0:Fin 3) r s v,hω,h6];let τ:=gMap (0:Fin 3).succAbove s
   have h0:τ.1 0=0:=gMap_succAbove_self 0 s;have h2:τ.1 2=s.1 1:=gMap_succAbove_apply (0:Fin 3) s 1
   rw[hG false (τ,v) (show τ.1 0 ≤ τ.1 2 by rw[h0,h2];exact s.2.1 1)]
   change g (aG (uF τ) v)=g (aG (gK s) v);congr 2;change d3 0 1 zero_le_one (τ.1 2-τ.1 0)=gK s
   rw[h0,h2,sub_zero];exact d4 zero_le_one ⟨s.2.1 1,gSimp_le_one s 1⟩
  ·apply bo;intro t;obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
   have hs:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
   change ω (gMap (⟨(1:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=_
   rw[peelQ_face_left (1:Fin 3) r s v,hω,h6];let τ:=gMap (1:Fin 3).succAbove s
   have h0:τ.1 0=s.1 0:=gMap_succAbove_apply (1:Fin 3) s 0
   have h2:τ.1 2=s.1 1:=gMap_succAbove_apply (1:Fin 3) s 1
   have wr:∀w:UI,
     cL (aG (α:=fun _=>UI) (gK s) v) 0 w =
      aG (α:=fun _=>UI) w v:=fun w=>funext fun j=>by
    dsimp only[cL]
    cases j using aF with
    | zero=>exact dif_pos rfl
    | succ b=>exact dif_neg (aK b)
   change G (τ,v)=(if s.1 1 ≤ 1 / 2
    then f (cL (aG (gK s) v) 0 (d3 0 1 zero_le_one (2*s.1 1)))
    else g (cL (aG (gK s) v) 0
     (d3 0 1 zero_le_one (2*s.1 1-1))))
   by_cases fL:s.1 1 ≤ 1 / 2
   ·rw[if_pos fL,wr,hG true (τ,v) (show τ.1 2 ≤ τ.1 0 by linarith)];change f (aG (uT τ) v)=_;congr 2
    show d3 0 1 zero_le_one (1-τ.1 0+τ.1 2)=_;congr 1;linarith
   ·rw[if_neg fL,wr,hG false (τ,v) (show τ.1 0 ≤ τ.1 2 by linarith)]
    change g (aG (uF τ) v)=_;congr 2;show d3 0 1 zero_le_one (τ.1 2-τ.1 0)=_;congr 1;linarith
  ·apply bo;intro t;obtain⟨⟨s,v⟩,rfl⟩:=peelQ_surj 1 r t
   have hs:s.1 0+s.1 1=1:=by have h:=s.2.2;rw[az] at h;exact h
   change ω (gMap (⟨(2:Fin 3).1,by omega⟩:Fin (r+3)).succAbove (peelQ 1 r (s,v)))=_
   rw[peelQ_face_left (2:Fin 3) r s v,hω,h6];let τ:=gMap (2:Fin 3).succAbove s
   have h0:τ.1 0=s.1 0:=gMap_succAbove_apply (2:Fin 3) s 0;have h2:τ.1 2=0:=gMap_succAbove_self 2 s
   rw[hG true (τ,v) (show τ.1 2 ≤ τ.1 0 by rw[h0,h2];exact s.2.1 0)]
   change f (aG (uT τ) v)=f (aG (gK s) v);congr 2;change d3 0 1 zero_le_one (1-τ.1 0+τ.1 2)=gK s
   rw[h0,h2,show 1-s.1 0+0=s.1 1 by linarith];exact d4 zero_le_one ⟨s.2.1 1,gSimp_le_one s 1⟩
 let Φ:HomotopyGroup.Pi (d+2) Y dU → h8 (isKan_sing Y) r (singConst dU 0):=
  Quotient.lift (fun f=>ep (isKan_sing Y) (kZ f)) (fun _ _ h=>d8 (o9 h))
 have A3:Φ 1=1:=by
  change ep (isKan_sing Y) (kZ GenLoop.const)=1;rw[eK]
  have he:((kZ GenLoop.const).1:C(GSimp (r+1),Y))=singConst dU (r+1):=by
   apply bo;intro t;obtain⟨p,rfl⟩:=peelQ_surj 1 r t;exact h6 GenLoop.const p
  have kt:kZ GenLoop.const=gT r (Sing Y) (singConst dU 0):=bk (he.trans (sing_pt dU (r+1)).symm)
  rw[kt];exact i3 _
 have tJ:∀x y:HomotopyGroup.Pi (d+2) Y dU,Φ (x*y)=Φ y*Φ x:=fun x y=>by
  rcases da x with⟨fx,rfl⟩
  rcases da y with⟨fy,rfl⟩
  have hm:(· * · : HomotopyGroup.Pi (d+2) Y dU → _ → _) ⟦fx⟧ ⟦fy⟧ =
    ⟦GenLoop.transAt (0:Fin (d+2)) fy fx⟧:=
   HomotopyGroup.mul_spec (i:=(0:Fin (d+2)))
  change Φ ((· * · : HomotopyGroup.Pi (d+2) Y dU → _ → _) ⟦fx⟧ ⟦fy⟧)=_
  rw[hm];exact((gr (isKan_sing Y) _ _ _).mpr (oa fy fx)).symm
 have tK:∀ (x:HomotopyGroup.Pi (d+2) Y dU) (n:ℕ),Φ (x ^ n)=Φ x ^ n:=by
  intro x n;induction n with
  | zero=>rw[pow_zero,pow_zero,A3]
  | succ n ih=>rw[pow_succ,tJ,ih,pow_succ']
 intro a
 rcases da (dx a) with⟨σ,hσ⟩
 obtain⟨f,rfl⟩:=n7 σ;obtain⟨b,hb⟩:=mM (dw (⟦f⟧ : HomotopyGroup.Pi (d+2) Y dU))
 refine⟨dw (Φ (dx b)),?_⟩
 have DH:dx b ^ p=(⟦f⟧ : HomotopyGroup.Pi (d+2) Y dU):=hb;show dw (Φ (dx b) ^ p)=a
 rw[←tK,DH];exact dx.injective hσ
lemma fsuppR_ext {R:Type} [CR R] {α:Type*} {M:Type*} [AG M] [Module R M]
  {f g:(α →₀ R) →ₗ[R] M} (h:∀a,f (a2 a 1)=g (a2 a 1))
  (c:α →₀ R):f c=g c:=
 a6 c (by rw[map_zero,map_zero])
  (fun x y hx hy=>by rw[map_add,map_add,hx,hy]) fun a r=>by
   rw[show a2 a r=r • a2 a 1 by simp,map_smul,map_smul,h a]
lemma fsuppZ_ext {α:Type*} {M:Type*} [AG M] {f g:(α →₀ ℤ) →ₗ[ℤ] M}
  (h:∀a,f (a2 a 1)=g (a2 a 1)) (c:α →₀ ℤ):f c=g c:=
 fsuppR_ext h c
abbrev AffS (m k:ℕ):Type:=Fin (k+1) → GSimp m
noncomputable def affEv {m k:ℕ} (v:AffS m k):C(GSimp k,GSimp m) where
 toFun s:=⟨fun j=>aO.sum fun a:Fin (k+1)=>s.1 a*(v a).1 j,
  fun j=>Finset.sum_nonneg fun a _=>mul_nonneg (s.2.1 a) ((v a).2.1 j),
  by
   rw[be]
   simp_rw[←aU,(v _).2.2,mul_one];exact s.2.2⟩
 continuous_toFun:=bm (cP fun j=>continuous_finsetSum _ fun a _=>((cA a).comp cV).mul cK) _
noncomputable def affId (m:ℕ):AffS m m:=gVert
lemma affEv_id (m:ℕ):affEv (affId m)=ContinuousMap.id (GSimp m):=by
 ext s j;change(aO.sum fun a=>s.1 a*(if j=a then 1 else 0))=s.1 j;simp
lemma affEv_comp_gMap {m k l:ℕ} (v:AffS m l) (α:Fin (k+1) → Fin (l+1)) :
  (affEv v).comp (gMap α)=affEv (v ∘ α):=by
 ext s j
 change(aO.sum fun b=>(aO.filter fun a=>α a=b).sum s.1*(v b).1 j) =aO.sum fun a=>s.1 a*(v (α a)).1 j
 simp_rw[aV]
 have h1:(aO.sum fun b:Fin (l+1)=>(aO.filter fun a=>α a=b).sum fun a=>s.1 a*(v b).1 j) =
   aO.sum fun b:Fin (l+1)=>
   (aO.filter fun a=>α a=b).sum fun a=>s.1 a*(v (α a)).1 j:=
  aS rfl fun b _=>aS rfl fun a ha=>by
   rw[(aQ.mp ha).2]
 exact h1.trans (Finset.sum_fiberwise_of_maps_to (fun a _=>aP (α a)) (fun a=>s.1 a*(v (α a)).1 j))
lemma affEv_affine {m n k:ℕ} (u:AffS n m) (v:AffS m k) :
  (affEv u).comp (affEv v)=affEv (affEv u ∘ v):=by
 ext s j
 change(aO.sum fun b:Fin (m+1)=>(aO.sum fun a:Fin (k+1)=>s.1 a*(v a).1 b)*(u b).1 j) =
  aO.sum fun a:Fin (k+1)=>s.1 a*(aO.sum fun b:Fin (m+1)=>(v a).1 b*(u b).1 j)
 simp_rw[aV,aU,mul_assoc];exact be
lemma gMap_affine {m n k:ℕ} (α:Fin (m+1) → Fin (n+1)) (v:AffS m k) :
  (gMap α).comp (affEv v)=affEv (gMap α ∘ v):=by
 ext s j;change(aO.filter fun b=>α b=j).sum
   (fun b=>aO.sum fun a=>s.1 a*(v a).1 b) =
  aO.sum fun a=>s.1 a*(aO.filter fun b=>α b=j).sum (v a).1
 simp_rw[aU];exact be
lemma affEv_comp_id {m n:ℕ} (u:AffS n m):affEv u ∘ affId m=u:=by
 funext a;apply bk;funext j
 change(aO.sum fun b=>(if b=a then (1:ℝ) else 0)*(u b).1 j)=(u a).1 j;simp
def affFace {m k:ℕ} (i:Fin (k+2)) (v:AffS m (k+1)):AffS m k:=v ∘ i.succAbove
noncomputable def affUnif (k:ℕ):GSimp k:=⟨fun _=>1 / (k+1:ℝ),fun _=>by positivity,by
  rw[b5,b4,Fintype.card_fin,nsmul_eq_mul]
  push_cast;exact mul_one_div_cancel (by positivity)⟩
noncomputable def affBary {m k:ℕ} (v:AffS m k):GSimp m:=affEv v (affUnif k)
def affCone {m k:ℕ} (b:GSimp m) (w:AffS m k):AffS m (k+1):=aG b w
noncomputable def aConeL {m:ℕ} (b:GSimp m) (k:ℕ) :(AffS m k →₀ ℤ) →ₗ[ℤ] (AffS m (k+1) →₀ ℤ):=
 a3 ℤ ℤ (affCone b)
noncomputable def aBdry {m:ℕ} (k:ℕ):(AffS m (k+1) →₀ ℤ) →ₗ[ℤ] (AffS m k →₀ ℤ):=a4 ℤ fun v=>
  aO.sum fun i:Fin (k+2)=>((-1:ℤ) ^ i.1) • a2 (affFace i v) (1:ℤ)
noncomputable def aAug {m:ℕ}:(AffS m 0 →₀ ℤ) →ₗ[ℤ] ℤ:=a4 ℤ fun _=>(1:ℤ)
lemma aBdry_aBdry {m:ℕ} (k:ℕ) (c:AffS m (k+2) →₀ ℤ) :aBdry k (aBdry (k+1) c)=0:=by
 let K0:SS0.{0}:=SS0.ofContra (fun n=>AffS m n) (fun α _ v=>v ∘ α)
  (fun _=>rfl) (fun _ _ _ _ _=>rfl)
 let K:SS0.{0}:=
  {obj:=fun n=>AffS m n,fc:=fun i v=>v ∘ i.succAbove,
   dg:=fun i v=>v ∘ i.predAbove,fF:=K0.fF,
   face_degen_lt:=K0.face_degen_lt,face_degen_eq:=K0.face_degen_eq,
   face_degen_succ:=K0.face_degen_succ,face_degen_gt:=K0.face_degen_gt,
   dD:=K0.dD}
 exact jf ℤ K k c
lemma aBdry_cone_zero {m:ℕ} (b:GSimp m) (c:AffS m 0 →₀ ℤ) :
  aBdry 0 (aConeL b 0 c)=c-aAug c • a2 (fun _=>b) 1:=by
 refine fsuppZ_ext (f:=(aBdry 0).comp (aConeL b 0))
  (g:=bL-aAug.smulRight (a2 (fun _=>b) 1)) (fun w=> ?_) c
 simp only[bE,bG,bH,LinearMap.smulRight_apply,aConeL,dI,aBdry,a5,one_smul,aAug]
 have kO:affFace 0 (affCone b w)=w:=funext fun a=>by fin_cases a;rfl
 have n3:affFace 1 (affCone b w)=fun _=>b:=funext fun a=>by fin_cases a;rfl
 rw[show(aO.sum fun i:Fin 2=>((-1:ℤ) ^ i.1) • a2 (affFace i (affCone b w)) (1:ℤ)) =
  a2 (affFace 0 (affCone b w)) 1-a2 (affFace 1 (affCone b w)) 1 by
   rw[az];simp[sub_eq_add_neg],kO,n3]
lemma aAug_aBdry {m:ℕ} (c:AffS m 1 →₀ ℤ):aAug (aBdry 0 c)=0:=by
 refine fsuppZ_ext (f:=aAug.comp (aBdry 0)) (g:=0) (fun v=> ?_) c;simp[aBdry,aAug,az]
lemma aBdry_cone_succ {m:ℕ} (b:GSimp m) (k:ℕ) (c:AffS m (k+1) →₀ ℤ) :
  aBdry (k+1) (aConeL b (k+1) c)=c-aConeL b k (aBdry k c):=by
 refine fsuppZ_ext (f:=(aBdry (k+1)).comp (aConeL b (k+1)))
  (g:=bL-(aConeL b k).comp (aBdry k)) (fun w=> ?_) c
 simp only[bE,bG,bH,aConeL,dI,aBdry,a5,one_smul,map_sum,map_zsmul];rw[au,aq,pow_zero,one_smul]
 have kO:affFace 0 (affCone b w)=w:=funext fun _=>rfl
 have DJ:∀j:Fin (k+2),affFace j.succ (affCone b w)=affCone b (affFace j w):=
  fun j=>funext fun a=>by
   cases a using aF with
   | zero=>rfl
   | succ i=>
    change aG (α:=fun _=>GSimp m) b w (j.succ.succAbove i.succ)=w (j.succAbove i)
    have DK:j.succ.succAbove i.succ=(j.succAbove i).succ:=al (by
     simp only[val_sAbove,ao];split_ifs <;> omega)
    rw[DK,Fin.cons_succ]
 rw[kO,sub_eq_add_neg,←aX];congr 1
 refine aS rfl fun j _=> ?_
 rw[ao,pow_succ,mul_neg_one,neg_smul,DJ]
noncomputable def sdA {m:ℕ}:∀k:ℕ,(AffS m k →₀ ℤ) →ₗ[ℤ] (AffS m k →₀ ℤ)
 | 0=>bL
 | k+1=>
  a4 ℤ fun v=>aConeL (affBary v) k (sdA k (aBdry k (a2 v 1)))
lemma sdA_succ_single {m k:ℕ} (v:AffS m (k+1)) :sdA (k+1) (a2 v 1) =
   aConeL (affBary v) k (sdA k (aBdry k (a2 v 1))):=by
 conv_lhs=>unfold sdA
 rw[a5,one_smul]
lemma aBdry_sdA {m:ℕ}:∀ (k:ℕ) (c:AffS m (k+1) →₀ ℤ),aBdry k (sdA (k+1) c)=sdA k (aBdry k c)
 | 0,c=>by
  refine fsuppZ_ext (f:=(aBdry 0).comp (sdA 1)) (g:=(sdA 0).comp (aBdry 0)) (fun v=> ?_) c
  rw[bE,bE,sdA_succ_single,aBdry_cone_zero];change aBdry 0 _-aAug (aBdry 0 _) • _=aBdry 0 _
  rw[aAug_aBdry,zero_smul,sub_zero]
 | k+1,c=>by
  refine fsuppZ_ext (f:=(aBdry (k+1)).comp (sdA (k+2)))
   (g:=(sdA (k+1)).comp (aBdry (k+1))) (fun v=> ?_) c
  rw[bE,bE,sdA_succ_single,aBdry_cone_succ,aBdry_sdA k,aBdry_aBdry,map_zero,map_zero,sub_zero]
noncomputable def jc {m:ℕ}:∀k:ℕ,(AffS m k →₀ ℤ) →ₗ[ℤ] (AffS m (k+1) →₀ ℤ)
 | 0=>0
 | k+1=>
  a4 ℤ fun v=>aConeL (affBary v) (k+1) (sdA (k+1) (a2 v 1)-a2 v 1 -jc k (aBdry k (a2 v 1)))
lemma fJ {m k:ℕ} (v:AffS m (k+1)) :jc (k+1) (a2 v 1) = aConeL (affBary v) (k+1)
    (sdA (k+1) (a2 v 1)-a2 v 1 -
     jc k (aBdry k (a2 v 1))):=by
 conv_lhs=>unfold jc
 rw[a5,one_smul]
lemma aBdry_htpA {m:ℕ}:∀ (k:ℕ) (c:AffS m (k+1) →₀ ℤ),
  aBdry (k+1) (jc (k+1) c)+jc k (aBdry k c)=sdA (k+1) c-c
 | 0,c=>by
  refine fsuppZ_ext (f:=(aBdry 1).comp (jc 1)+(jc 0).comp (aBdry 0))
   (g:=sdA 1-bL) (fun v=> ?_) c
  rw[bF,bE,bE,bG,bH,fJ];change aBdry 1 (aConeL _ 1 (_-_-0))+0=_
  rw[add_zero,sub_zero,aBdry_cone_succ,map_sub,aBdry_sdA 0];simp[sdA]
 | k+1,c=>by
  refine fsuppZ_ext
   (f:=(aBdry (k+2)).comp (jc (k+2))+(jc (k+1)).comp (aBdry (k+1)))
   (g:=sdA (k+2)-bL) (fun v=> ?_) c
  simp only[bF,bE,bG,bH,fJ]
  rw[aBdry_cone_succ,map_sub (aBdry (k+1)),map_sub (aBdry (k+1)),aBdry_sdA (k+1)]
  have ih:=aBdry_htpA k (aBdry (k+1) (a2 v 1));rw[aBdry_aBdry,map_zero,add_zero] at ih
  rw[ih,sub_self,map_zero,sub_zero,sub_add_cancel]
noncomputable def aMapL {m n k:ℕ} (f:GSimp m → GSimp n) :(AffS m k →₀ ℤ) →ₗ[ℤ] (AffS n k →₀ ℤ):=
 a3 ℤ ℤ (fun v=>f ∘ v)
lemma aMapL_aBdry {m n:ℕ} (f:GSimp m → GSimp n) (k:ℕ) (c:AffS m (k+1) →₀ ℤ) :
  aMapL f (aBdry k c)=aBdry k (aMapL f c):=by
 refine fsuppZ_ext (f:=(aMapL f).comp (aBdry k)) (g:=(aBdry k).comp (aMapL f)) (fun v=> ?_) c
 simp only[bE,aMapL,dI,aBdry,a5,one_smul,map_sum,map_zsmul];rfl
lemma aMapL_cone {m n:ℕ} (f:GSimp m → GSimp n) (b:GSimp m) (k:ℕ) (c:AffS m k →₀ ℤ) :
  aMapL f (aConeL b k c)=aConeL (f b) k (aMapL f c):=by
 refine fsuppZ_ext (f:=(aMapL f).comp (aConeL b k)) (g:=(aConeL (f b) k).comp (aMapL f))
  (fun w=> ?_) c
 simp only[bE,aMapL,aConeL,dI]
 congr 1;funext a;cases a using aF <;> rfl
lemma aMapL_sdA {m n:ℕ} (f:GSimp m → GSimp n)
  (hf:∀ {k:ℕ} (v:AffS m k),f (affBary v)=affBary (f ∘ v)) :
  ∀ (k:ℕ) (c:AffS m k →₀ ℤ),aMapL f (sdA k c)=sdA k (aMapL f c)
 | 0,_=>rfl
 | k+1,c=>by
  refine fsuppZ_ext (f:=(aMapL f).comp (sdA (k+1))) (g:=(sdA (k+1)).comp (aMapL f)) (fun v=> ?_) c
  have rk:aMapL f (a2 v 1)=a2 (f ∘ v) 1:=dI _ _ _
  rw[bE,bE,rk,sdA_succ_single,sdA_succ_single,aMapL_cone,hf v,aMapL_sdA f hf k,aMapL_aBdry,rk]
lemma aMapL_htpA {m n:ℕ} (f:GSimp m → GSimp n)
  (hf:∀ {k:ℕ} (v:AffS m k),f (affBary v)=affBary (f ∘ v)) :
  ∀ (k:ℕ) (c:AffS m k →₀ ℤ),aMapL f (jc k c)=jc k (aMapL f c)
 | 0,_=>map_zero _
 | k+1,c=>by
  refine fsuppZ_ext (f:=(aMapL f).comp (jc (k+1))) (g:=(jc (k+1)).comp (aMapL f)) (fun v=> ?_) c
  have rk:aMapL f (a2 v 1)=a2 (f ∘ v) 1:=dI _ _ _
  rw[bE,bE,rk,fJ,fJ,aMapL_cone,hf v,map_sub (aMapL f),map_sub (aMapL f),aMapL_sdA f hf (k+1),
   aMapL_htpA f hf k,aMapL_aBdry,rk]
def InHull {m k:ℕ} (v:AffS m k) (p:GSimp m):Prop:=∃s:GSimp k,affEv v s=p
lemma inHull_vert {m k:ℕ} (v:AffS m k) (a:Fin (k+1)):InHull v (v a):=⟨gVert a,bk (funext fun j=>by
  change(aO.sum fun b=>(if b=a then (1:ℝ) else 0)*(v b).1 j)=(v a).1 j
  simp)⟩
lemma inHull_trans {m k l:ℕ} {v:AffS m k} {w:AffS m l} (hw:∀b,InHull v (w b))
  {p:GSimp m} (hp:InHull w p):InHull v p:=by
 rcases hp with⟨s,rfl⟩
 choose f hf using hw
 refine⟨affEv f s,?_⟩
 rw[←ContinuousMap.comp_apply (affEv v) (affEv f),affEv_affine];congr 2;funext b;exact hf b
lemma mem_mapD_supp {α β R:Type*} [AddCommMonoid R] {f:α → β} {c:α →₀ R} {b:β}
  (hb:a7 f c b ≠ 0):∃a ∈ c.support,f a=b:=by
 classical
 by_contra h;push Not at h;apply hb;rw[a7,Finsupp.sum_apply]
 exact aT fun a ha=>Finsupp.single_eq_of_ne (h a ha).symm
lemma sdA_inHull {m:ℕ}:∀ (k:ℕ) (v:AffS m k) (u:AffS m k),
  u ∈ (sdA k (a2 v 1)).support → ∀a,InHull v (u a)
 | 0,v,u,hu,a=>by
  unfold sdA at hu;have:u=v:=bh.mp (ac hu);rw[this];exact inHull_vert v a
 | k+1,v,u,hu,a=>by
  have fB:=aa.mp hu;unfold sdA at fB;simp only[a5,one_smul,aBdry,map_sum,map_zsmul,ag,ah] at fB
  obtain⟨i,_,hi⟩:=Finset.exists_ne_zero_of_sum_ne_zero fB
  obtain⟨w,hw,rfl⟩:=mem_mapD_supp (right_ne_zero_of_smul hi)
  cases a using aF with
  | zero=>exact⟨affUnif (k+1),rfl⟩
  | succ b=>
   exact inHull_trans (fun c=>inHull_vert v (i.succAbove c)) (sdA_inHull k _ w hw b)
noncomputable def affMesh {m k:ℕ} (v:AffS m k):ℝ:=(aO (α:=Fin (k+1) × Fin (k+1))).sup' b9
  (fun p=>dist (v p.1) (v p.2))
lemma affMesh_nonneg {m k:ℕ} (v:AffS m k):0 ≤ affMesh v:=
 dist_nonneg.trans (b8 (fun p:Fin (k+1) × Fin (k+1)=>dist (v p.1) (v p.2)) (aP (0,0)))
lemma dist_le_of_inHull {m k:ℕ} {v:AffS m k} {p q:GSimp m} (hp:InHull v p) {C:ℝ}
  (hC:0 ≤ C) (hv:∀a,dist (v a) q ≤ C):dist p q ≤ C:=by
 rcases hp with⟨s,rfl⟩
 change ‖(affEv v s).1-q.1‖ ≤ C;rw[pi_norm_le_iff_of_nonneg hC];intro j
 have ez:(affEv v s).1 j-q.1 j =
   aO.sum fun a:Fin (k+1)=>s.1 a*((v a).1 j-q.1 j):=by
  simp_rw[mul_sub,aY,←aV,s.2.2,one_mul];rfl
 rw[Pi.sub_apply,ez,Real.norm_eq_abs]
 refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
 calc
  aO.sum (fun a:Fin (k+1)=> |s.1 a*((v a).1 j-q.1 j)|)
    ≤ aO.sum (fun a:Fin (k+1)=>s.1 a*C):=
     Finset.sum_le_sum fun a _=>by
      rw[abs_mul,abs_of_nonneg (s.2.1 a)]
      exact mul_le_mul_of_nonneg_left
       ((norm_le_pi_norm ((v a).1-q.1) j).trans (hv a)) (s.2.1 a)
  _ = C:=by rw[←aV,s.2.2,one_mul]
lemma dist_affBary_le {m k:ℕ} (v:AffS m (k+1)) {p:GSimp m} (hp:InHull v p) :
  dist (affBary v) p ≤ ((k+1:ℝ) / (k+2:ℝ))*affMesh v:=by
 have lg:=affMesh_nonneg v;rw[dist_comm]
 refine dist_le_of_inHull hp (by positivity) fun b=> ?_
 rw[dist_comm];change ‖(affBary v).1-(v b).1‖ ≤ _
 rw[pi_norm_le_iff_of_nonneg (by positivity)];intro j
 have fZ:(0:ℝ) < (k+2:ℝ):=by positivity
 have ez:(affBary v).1 j-(v b).1 j =
   (1 / (k+2:ℝ))*aO.sum fun a:Fin (k+2)=>((v a).1 j-(v b).1 j):=by
  change(aO.sum fun a:Fin (k+2)=>(1 / ((k+1:ℕ)+1:ℝ))*(v a).1 j) -(v b).1 j=_;push_cast
  simp_rw[aY,←aU,b5,b4,Fintype.card_fin,nsmul_eq_mul,mul_sub];push_cast;field_simp;ring
 rw[Pi.sub_apply,ez,Real.norm_eq_abs,abs_mul,abs_of_pos (one_div_pos.mpr fZ),
  ←b3 _ _ (aP b),sub_self,zero_add]
 have ik : |(aO.erase b).sum (fun a=>(v a).1 j-(v b).1 j)| ≤
   (k+1:ℝ)*affMesh v:=by
  refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
   (aO.erase b).sum (fun a=> |(v a).1 j-(v b).1 j|)
     ≤ (aO.erase b).sum (fun _=>affMesh v):=
      Finset.sum_le_sum fun a _=>(norm_le_pi_norm ((v a).1-(v b).1) j).trans
       (b8 (fun q:Fin (k+2) × Fin (k+2)=>dist (v q.1) (v q.2)) (aP (a,b)))
   _ = (k+1:ℝ)*affMesh v:=by
      rw[b5,Finset.card_erase_of_mem (aP b),b4,
       Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul];push_cast;rfl
 calc (1 / (k+2:ℝ)) * |(aO.erase b).sum (fun a=>(v a).1 j-(v b).1 j)|
   ≤ (1 / (k+2:ℝ))*((k+1:ℝ)*affMesh v):=
    mul_le_mul_of_nonneg_left ik (by positivity)
  _=((k+1:ℝ) / (k+2:ℝ))*affMesh v:=by ring
lemma sdA_mesh_le {m:ℕ}:∀ (k:ℕ) (v u:AffS m k),u ∈ (sdA k (a2 v 1)).support →
   affMesh u ≤ ((k:ℝ) / (k+1:ℝ))*affMesh v
 | 0,v,u,hu=>by
  simp only[Nat.cast_zero,zero_div,zero_mul,affMesh,b7];rintro⟨a,b⟩ _;fin_cases a;fin_cases b;simp
 | k+1,v,u,hu=>by
  have lg:=affMesh_nonneg v;have fB:=aa.mp hu;unfold sdA at fB
  simp only[a5,one_smul,aBdry,map_sum,map_zsmul,ag,ah] at fB
  obtain⟨i,_,hi⟩:=Finset.exists_ne_zero_of_sum_ne_zero fB
  obtain⟨w,hw,rfl⟩:=mem_mapD_supp (right_ne_zero_of_smul hi)
  have BG:∀b,InHull v (w b):=fun b=>
   inHull_trans (fun c=>inHull_vert v (i.succAbove c)) (sdA_inHull k _ w hw b)
  have xM:affMesh (affFace i v) ≤ affMesh v:=(b7 _ _).mpr fun p _=>
   b8 (fun q:Fin (k+2) × Fin (k+2)=>dist (v q.1) (v q.2)) (aP (i.succAbove p.1,i.succAbove p.2))
  have ws:(k:ℝ) / (k+1:ℝ) ≤ (k+1:ℝ) / (k+2:ℝ):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
  have DL:affMesh w ≤ ((k+1:ℝ) / (k+2:ℝ))*affMesh v:=
   (sdA_mesh_le k _ w hw).trans (mul_le_mul ws xM (affMesh_nonneg _) (by positivity))
  push_cast;rw[show(k:ℝ)+1+1=(k:ℝ)+2 by ring];refine(b7 _ _).mpr ?_;rintro⟨a,b⟩ _
  cases a using aF with
  | zero=>
   cases b using aF with
   | zero=>simp;positivity
   | succ b'=>exact dist_affBary_le v (BG b')
  | succ a'=>
   cases b using aF with
   | zero=>rw[dist_comm];exact dist_affBary_le v (BG a')
   | succ b'=>
    exact(b8 (fun q:Fin (k+1) × Fin (k+1)=>dist (w q.1) (w q.2)) (aP (a',b'))).trans DL
lemma sdA_iter_mesh_le {m k:ℕ}:∀ (N:ℕ) (v u:AffS m k),u ∈ ((sdA k)^[N] (a2 v 1)).support →
   affMesh u ≤ ((k:ℝ) / (k+1:ℝ)) ^ N*affMesh v
 | 0,v,u,hu=>by
  have:u=v:=bh.mp (ac hu);rw[this,pow_zero,one_mul]
 | N+1,v,u,hu=>by
  rw[Function.iterate_succ_apply'] at hu;let c:=(sdA k)^[N] (a2 v 1)
  have DM:sdA k c=c.sum fun w z=>z • sdA k (a2 w 1):=by
   conv_lhs=>rw[←ad c]
   rw[map_finsuppSum];refine Finsupp.sum_congr fun w _=> ?_
   rw[show a2 w (c w)=c w • a2 w 1 by simp,map_smul]
  rw[DM] at hu
  rcases bj.mp (Finsupp.support_sum hu) with⟨w,hw,DN⟩
  calc affMesh u
    ≤ ((k:ℝ) / (k+1:ℝ))*affMesh w:=sdA_mesh_le k w u (Finsupp.support_smul DN)
   _ ≤ ((k:ℝ) / (k+1:ℝ))*(((k:ℝ) / (k+1:ℝ)) ^ N*affMesh v):=
     mul_le_mul_of_nonneg_left (sdA_iter_mesh_le N v w hw) (by positivity)
   _=((k:ℝ) / (k+1:ℝ)) ^ (N+1)*affMesh v:=by rw[pow_succ'];ring
noncomputable def singPush (R:Type) [CR R] {X:Type v} [TS X]
  {m k:ℕ} (σ:C(GSimp m,X)):(AffS m k →₀ ℤ) →ₗ[ℤ] (C(GSimp k,X) →₀ R):=
 a4 ℤ fun u=>a2 (σ.comp (affEv u)) (1:R)
lemma singPush_aMapL (R:Type) [CR R] {X:Type v} [TS X]
  {m n k:ℕ} (σ:C(GSimp n,X)) (f:C(GSimp m,GSimp n))
  (hf:∀u:AffS m k,f.comp (affEv u)=affEv (f ∘ u)) (c:AffS m k →₀ ℤ) :
  singPush R σ (aMapL f c)=singPush R (σ.comp f) c:=by
 refine fsuppZ_ext (f:=(singPush R σ).comp (aMapL f)) (g:=singPush R (σ.comp f)) (fun u=> ?_) c
 simp only[bE,aMapL,dI,singPush,a5,one_smul];congr 1;rw[←hf u];rfl
lemma bdry_singPush (R:Type) [CR R] {X:Type v} [TS X]
  {m k:ℕ} (σ:C(GSimp m,X)) (c:AffS m (k+1) →₀ ℤ) :
  dK R (Sing X) k (singPush R σ c)=singPush R σ (aBdry k c):=by
 refine fsuppZ_ext (f:=(dK R (Sing X) k).restrictScalars ℤ |>.comp (singPush R σ))
  (g:=(singPush R σ).comp (aBdry k)) (fun u=> ?_) c
 have qK:∀ (K:SS0.{v}) (x:K.obj (k+1)),dK R K k (a2 x 1) =
   aO.sum fun i:Fin (k+2)=>((-1:R) ^ i.1) • a2 (K.fc i x) 1:=
  fun K x=>by simpa only[mul_one] using dJ R K k x 1
 simp only[bE,LinearMap.restrictScalars_apply,singPush,a5,one_smul,qK,aBdry,map_sum,map_zsmul]
 refine aS rfl fun i _=> ?_
 have wt:(σ.comp (affEv u)).comp (gMap i.succAbove)=σ.comp (affEv (affFace i u)):=by
  rw[ContinuousMap.comp_assoc,affEv_comp_gMap];rfl
 rw[wt,←Int.cast_smul_eq_zsmul R];push_cast;rfl
noncomputable def singSdF (R:Type) [CR R] (X:Type v) [TS X] (m:ℕ) :
  (C(GSimp m,X) →₀ R) →ₗ[R] (C(GSimp m,X) →₀ R):=
 a4 R fun σ=>singPush R σ (sdA m (a2 (affId m) 1))
noncomputable def singSd (R:Type) [CR R] (X:Type v) [TS X] :
  Ch.Hom (ch R (Sing X)) (ch R (Sing X)) where
 f:=singSdF R X
 comm m x:=by
  refine fsuppR_ext (f:=(singSdF R X m).comp (dK R (Sing X) m))
   (g:=(dK R (Sing X) m).comp (singSdF R X (m+1))) (fun σ=> ?_) x
  simp only[bE,singSdF,a5,one_smul]
  rw[bdry_singPush,aBdry_sdA,dJ,map_sum,aBdry,a5,one_smul,map_sum,map_sum]
  refine aS rfl fun i _=> ?_
  rw[map_smul,a5,one_smul,mul_one,map_zsmul,map_zsmul,←Int.cast_smul_eq_zsmul R];push_cast;congr 1
  have qe:affFace i (affId (m+1))=gMap i.succAbove ∘ affId m:=by
   funext a;apply bk;funext j
   change(if j=i.succAbove a then (1:ℝ) else 0) =
    (aO.filter fun b=>i.succAbove b=j).sum (gVert a).1
   by_cases l9:j=i
   ·rw[if_neg (l9 ▸ (aC i a).symm),l9];exact(gMap_succAbove_self i (gVert a)).symm
   ·obtain⟨b,rfl⟩:=aD l9
    change(if i.succAbove b=i.succAbove a then (1:ℝ) else 0) =
     (gMap i.succAbove (gVert a)).1 (i.succAbove b)
    rw[gMap_succAbove_apply];simp only[gVert,(aB i).injective.eq_iff]
  rw[qe,show a2 ((gMap i.succAbove:GSimp m → GSimp (m+1)) ∘ affId m) (1:ℤ) =
   aMapL (gMap i.succAbove) (a2 (affId m) 1) from(dI _ _ _).symm,
   ←aMapL_sdA (gMap i.succAbove) (fun v=>di (gMap_affine _ v) _) m,
   singPush_aMapL R σ (gMap i.succAbove) (fun u=>gMap_affine _ u)]
noncomputable def singT (R:Type) [CR R] (X:Type v) [TS X] (m:ℕ) :
  (C(GSimp m,X) →₀ R) →ₗ[R] (C(GSimp (m+1),X) →₀ R):=
 a4 R fun σ=>singPush R σ (jc m (a2 (affId m) 1))
lemma singT_zero (R:Type) [CR R] (X:Type v) [TS X] (x:C(GSimp 0,X) →₀ R) :
  dK R (Sing X) 0 (singT R X 0 x)=singSdF R X 0 x-x:=by
 refine fsuppR_ext (f:=(dK R (Sing X) 0).comp (singT R X 0))
  (g:=singSdF R X 0-bL) (fun σ=> ?_) x
 simp only[bE,bG,singT,jc,LinearMap.zero_apply,map_zero,a5,one_smul,singSdF,sdA,bH,singPush]
 have lC:σ.comp (affEv (affId 0))=σ:=by rw[affEv_id];rfl
 rw[lC,sub_self]
lemma singT_succ (R:Type) [CR R] (X:Type v) [TS X] (m:ℕ) (x:C(GSimp (m+1),X) →₀ R) :
  dK R (Sing X) (m+1) (singT R X (m+1) x)+singT R X m (dK R (Sing X) m x) =
   singSdF R X (m+1) x-x:=by
 refine fsuppR_ext
  (f:=(dK R (Sing X) (m+1)).comp (singT R X (m+1)) +(singT R X m).comp (dK R (Sing X) m))
  (g:=singSdF R X (m+1)-bL) (fun σ=> ?_) x
 rw[bF,bE,bE,bG,bH]
 have yX:singT R X m (dK R (Sing X) m (a2 σ 1)) =
   singPush R σ (jc m (aBdry m (a2 (affId (m+1)) 1))):=by
  rw[dJ,map_sum,aBdry,a5,one_smul,map_sum,map_sum]
  refine aS rfl fun i _=> ?_
  rw[map_smul,singT,a5,one_smul,mul_one,map_zsmul,map_zsmul,
   ←Int.cast_smul_eq_zsmul R];push_cast;congr 1
  have qe:affFace i (affId (m+1))=gMap i.succAbove ∘ affId m:=by
   funext a;apply bk;funext j
   by_cases l9:j=i
   ·change(if j=i.succAbove a then (1:ℝ) else 0)=(gMap i.succAbove (gVert a)).1 j
    rw[if_neg (l9 ▸ (aC i a).symm),l9,gMap_succAbove_self]
   ·obtain⟨b,rfl⟩:=aD l9
    change(if i.succAbove b=i.succAbove a then (1:ℝ) else 0) =
     (gMap i.succAbove (gVert a)).1 (i.succAbove b)
    rw[gMap_succAbove_apply];simp only[gVert,(aB i).injective.eq_iff]
  rw[qe,show a2 ((gMap i.succAbove:GSimp m → GSimp (m+1)) ∘ affId m) (1:ℤ) =
   aMapL (gMap i.succAbove) (a2 (affId m) 1) from(dI _ _ _).symm,
   ←aMapL_htpA (gMap i.succAbove) (fun v=>di (gMap_affine _ v) _) m,
   singPush_aMapL R σ (gMap i.succAbove) (fun u=>gMap_affine _ u)]
 rw[yX];simp only[singT,singSdF,a5,one_smul];rw[bdry_singPush,←map_add,aBdry_htpA,map_sub];congr 1
 simp only[singPush,a5,one_smul];rw[affEv_id];rfl
noncomputable def sdIterF (R:Type) [CR R] (X:Type v) [TS X] :
  ℕ → ∀m,(C(GSimp m,X) →₀ R) →ₗ[R] (C(GSimp m,X) →₀ R)
 | 0,_=>bL
 | N+1,m=>(singSdF R X m).comp (sdIterF R X N m)
lemma sdIterF_comm (R:Type) [CR R] (X:Type v) [TS X] :∀N m (x:C(GSimp (m+1),X) →₀ R),
   sdIterF R X N m (dK R (Sing X) m x)=dK R (Sing X) m (sdIterF R X N (m+1) x)
 | 0,_,_=>rfl
 | N+1,m,x=>by
  simp only[sdIterF,bE,sdIterF_comm R X N m x];exact(singSd R X).comm m (sdIterF R X N (m+1) x)
noncomputable def sdIter (R:Type) [CR R] (X:Type v) [TS X] (N:ℕ) :
  Ch.Hom (ch R (Sing X)) (ch R (Sing X)) where
 f:=sdIterF R X N
 comm:=sdIterF_comm R X N
noncomputable def fq (R:Type) [CR R] (X:Type v) [TS X] :
  ℕ → ∀m,(C(GSimp m,X) →₀ R) →ₗ[R] (C(GSimp (m+1),X) →₀ R)
 | 0,_=>0
 | N+1,m=>(singT R X m).comp (sdIterF R X N m)+fq R X N m
lemma sdIter_htpy (R:Type) [CR R] (X:Type v) [TS X] :
  ∀N:ℕ,(∀x,dK R (Sing X) 0 (fq R X N 0 x)=sdIterF R X N 0 x-x) ∧
   (∀m x,dK R (Sing X) (m+1) (fq R X N (m+1) x) +
    fq R X N m (dK R (Sing X) m x)=sdIterF R X N (m+1) x-x)
 | 0=>⟨fun _=>by simp[fq,sdIterF],fun _ _=>by simp[fq,sdIterF]⟩
 | N+1=>by
  obtain⟨ih0,ihs⟩:=sdIter_htpy R X N
  refine⟨fun x=> ?_,fun m x=> ?_⟩
  ·rw[fq,bF,bE,map_add,singT_zero,ih0];simp only[sdIterF,bE];abel
  ·simp only[fq,sdIterF,bF,bE,map_add];have h1:=singT_succ R X m (sdIterF R X N (m+1) x)
   rw[←sdIterF_comm R X N m x] at h1;have h2:=ihs m x
   calc _=(dK R (Sing X) (m+1) (singT R X (m+1) (sdIterF R X N (m+1) x)) +
      singT R X m (sdIterF R X N m (dK R (Sing X) m x))) +
      (dK R (Sing X) (m+1) (fq R X N (m+1) x) +
       fq R X N m (dK R (Sing X) m x)):=by abel
    _=_:=by rw[h1,h2];abel
lemma sdIter_single (R:Type) [CR R] {X:Type v} [TS X] {m:ℕ} (σ:C(GSimp m,X)) (r:R) :
  ∀N:ℕ,sdIterF R X N m (a2 σ r) =r • singPush R σ ((sdA m)^[N] (a2 (affId m) 1))
 | 0=>by
  simp only[sdIterF,bH,Function.iterate_zero_apply,singPush,a5,one_smul];rw[affEv_id,af,mul_one];rfl
 | N+1=>by
  simp only[sdIterF,bE,sdIter_single R σ r N,map_smul,Function.iterate_succ_apply'];congr 1
  generalize (sdA m)^[N] (a2 (affId m) 1)=c
  refine fsuppZ_ext (f:=(singSdF R X m).restrictScalars ℤ |>.comp (singPush R σ))
   (g:=(singPush R σ).comp (sdA m)) (fun u=> ?_) c
  simp only[bE,LinearMap.restrictScalars_apply,singSdF]
  rw[singPush,a5,one_smul,a5,one_smul,←singPush_aMapL R σ (affEv u) (fun w=>affEv_affine u w),
   aMapL_sdA (affEv u) (fun v=>di (affEv_affine u v) _) m]
  change _=singPush R σ (sdA m (a2 u 1));congr 2;exact(dI _ _ _).trans (by rw[affEv_comp_id])
def IsSmall {X:Type v} [TS X] (U V:Set X) {m:ℕ} (σ:C(GSimp m,X)):Prop:=(∀t,σ t ∈ U) ∨ (∀t,σ t ∈ V)
def smallSub (R:Type) [CR R] {X:Type v} [TS X] (U V:Set X) (m:ℕ):Submodule R (C(GSimp m,X) →₀ R):=
 {carrier:={c|∀σ,c σ ≠ 0 → IsSmall U V σ}
  zero_mem':=fun _ h=>absurd rfl h
  add_mem':=fun {a b} ha hb σ hσ=>by
   by_cases h:a σ=0
   ·exact hb σ fun qZ=>hσ (by simp[h,qZ])
   ·exact ha σ h
  smul_mem':=fun _ _ ha σ hσ=>ha σ (right_ne_zero_of_mul hσ)}
lemma isSmall_comp {X:Type v} [TS X] {U V:Set X} {m k:ℕ}
  {σ:C(GSimp m,X)} (hσ:IsSmall U V σ) (f:C(GSimp k,GSimp m)) :
  IsSmall U V (σ.comp f):=
 hσ.imp (fun h t=>h (f t)) (fun h t=>h (f t))
lemma singPush_small (R:Type) [CR R] {X:Type v} [TS X]
  {U V:Set X} {m k:ℕ} {σ:C(GSimp m,X)} (hσ:IsSmall U V σ) (c:AffS m k →₀ ℤ) :
  singPush R σ c ∈ smallSub R U V k:=by
 classical
 change(c.sum fun u z=>z • a2 (σ.comp (affEv u)) (1:R)) ∈ smallSub R U V k
 refine bv (smallSub R U V k) fun u _ τ hτ=> ?_
 have h1:τ ∈ (a2 (σ.comp (affEv u)) (1:R)).support:=aa.mpr (right_ne_zero_of_smul hτ)
 rw[bh.mp (ac h1)];exact isSmall_comp hσ (affEv u)
lemma bdry_small (R:Type) [CR R] {X:Type v} [TS X] {U V:Set X} {m:ℕ} {c:C(GSimp (m+1),X) →₀ R}
  (hc:c ∈ smallSub R U V (m+1)):dK R (Sing X) m c ∈ smallSub R U V m:=by
 classical
 rw[←ad c,map_finsuppSum]
 refine bv (smallSub R U V m) fun σ hσ=> ?_
 dsimp only;rw[dJ]
 refine bv (smallSub R U V m) fun i _=>bu _ _ fun τ hτ=> ?_
 rw[bh.mp (ac (aa.mpr hτ))];exact isSmall_comp (hc σ (aa.mp hσ)) (gMap i.succAbove)
noncomputable def smallCh (R:Type) [CR R] {X:Type v} [TS X] (U V:Set X):Ch.{v} R where
 X m:=smallSub R U V m
 instAdd _:=inferInstance
 instMod _:=inferInstance
 d m:=
  {toFun:=fun x=>⟨dK R (Sing X) m x.1,bdry_small R x.2⟩
   map_add':=fun x y=>bk (map_add _ x.1 y.1)
   map_smul':=fun r x=>bk (map_smul _ r x.1)}
 dd m x:=bk (jf R (Sing X) m x.1)
noncomputable def smallIncl (R:Type) [CR R] {X:Type v} [TS X]
  (U V:Set X):Ch.Hom (smallCh R U V) (ch R (Sing X)) where
 f m:=(smallSub R U V m).subtype
 comm _ _:=rfl
lemma smallIncl_homolMap_bijective (R:Type) [CR R] {X:Type v} [TS X]
  {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (eP:U ∪ V=Set.univ) (n:ℕ) :
  Bijective ((smallIncl R U V).hM n):=by
 have tL:∀m {c},c ∈ smallSub R U V m → singSdF R X m c ∈ smallSub R U V m:=by
  intro m c hc;rw[←ad c,map_finsuppSum]
  refine bv _ fun σ hσ=>by
   dsimp only[singSdF];rw[a5];exact bu _ _ (singPush_small R (hc σ (aa.mp hσ)) _)
 have wu:∀m {c},c ∈ smallSub R U V m → singT R X m c ∈ smallSub R U V (m+1):=by
  intro m c hc;rw[←ad c,map_finsuppSum]
  refine bv _ fun σ hσ=>by
   dsimp only[singT];rw[a5];exact bu _ _ (singPush_small R (hc σ (aa.mp hσ)) _)
 have nJ:∀N m {c},c ∈ smallSub R U V m → sdIterF R X N m c ∈ smallSub R U V m:=by
  intro N;induction N with
  | zero=>intro m c hc;exact hc
  | succ N ih=>intro m c hc;exact tL m (ih m hc)
 have tM:∀N m {c},c ∈ smallSub R U V m → fq R X N m c ∈ smallSub R U V (m+1):=by
  intro N;induction N with
  | zero=>intro m c _;exact bq _
  | succ N ih=>intro m c hc;exact bs _ (wu m (nJ N m hc)) (ih m hc)
 have n8:∀ (m:ℕ) (σ:C(GSimp m,X)),
   ∃N,∀r:R,sdIterF R X N m (a2 σ r) ∈ smallSub R U V m:=by
  intro m σ;have:=compactSpace_gSimp m
  obtain⟨δ,hδ,A4⟩:=lebesgue_number_lemma_of_metric (s:=(Set.univ:Set (GSimp m)))
   isCompact_univ (c:=fun b:Bool=>if b then σ ⁻¹' U else σ ⁻¹' V)
   (fun b=>by cases b <;> [exact hV.preimage σ.continuous;exact hU.preimage σ.continuous])
   (fun t _=>by
    have ht:σ t ∈ U ∪ V:=eP.symm ▸ Set.mem_univ _
    rcases ht with h|h
    ·exact cM.mpr ⟨true,h⟩
    ·exact cM.mpr ⟨false,h⟩)
  obtain⟨N,hN⟩:=exists_pow_lt_of_lt_one hδ
   (show(m:ℝ) / (m+1:ℝ) < 1 from(div_lt_one (by positivity)).mpr (by linarith))
  refine⟨N,fun r=> ?_⟩
  rw[sdIter_single]
  refine bu _ _ ?_
  classical
  let c:=(sdA m)^[N] (a2 (affId m) 1)
  change(c.sum fun u z=>z • a2 (σ.comp (affEv u)) (1:R)) ∈ smallSub R U V m
  refine bv (smallSub R U V m) fun u hu τ hτ=> ?_
  rw[bh.mp (ac (aa.mpr (right_ne_zero_of_smul hτ)))]
  have DO:affMesh u < δ:=by
   have h1:=sdA_iter_mesh_le N (affId m) u hu
   have lC:affMesh (affId m) ≤ 1:=(b7 _ _).mpr fun p _=>gSimp_dist_le_one _ _
   exact(h1.trans (mul_le_of_le_one_right (by positivity) lC)).trans_lt hN
  obtain⟨b,hb⟩:=A4 (affEv u (gVert 0)) (Set.mem_univ _)
  have ls:∀s:GSimp m,affEv u s ∈ bN (affEv u (gVert 0)) δ:=fun s=>by
   rw[bQ];refine(dist_le_of_inHull ⟨s,rfl⟩ (affMesh_nonneg u) fun a=> ?_).trans_lt DO;rw[dist_comm]
   exact dist_le_of_inHull ⟨gVert 0,rfl⟩ (affMesh_nonneg u) fun a'=>
    b8 (fun q:Fin (m+1) × Fin (m+1)=>dist (u q.1) (u q.2)) (aP (a',a))
  cases b
  ·exact Or.inr fun s=>hb (ls s)
  ·exact Or.inl fun s=>hb (ls s)
 have iO:∀ (m:ℕ) (c:C(GSimp m,X) →₀ R),∃N,sdIterF R X N m c ∈ smallSub R U V m:=by
  classical
  intro m c
  choose nf DP using n8 m
  let N:=c.support.sup nf
  refine⟨N,?_⟩
  rw[←ad c,map_finsuppSum]
  refine bv _ fun σ hσ=> ?_
  have fL:nf σ ≤ N:=Finset.le_sup hσ
  have wv:∀k d,sdIterF R X (k+d) m =
    (sdIterF R X k m).comp (sdIterF R X d m):=by
   intro k d;induction k with
   | zero=>apply LinearMap.ext;intro y;simp[sdIterF]
   | succ k ih=>
    apply LinearMap.ext;intro y;simp only[dB,sdIterF,bE]
    exact congrArg (singSdF R X m) (LinearMap.congr_fun ih y)
  rw[show N=(N-nf σ)+nf σ by omega,wv];exact nJ (N-nf σ) m (DP σ (c σ))
 have tN:∀N:ℕ,Ch.Htpy (sdIter R X N) (Ch.Hom.id (ch R (Sing X))):=fun N=>
  ⟨fq R X N,(sdIter_htpy R X N).1,(sdIter_htpy R X N).2⟩
 refine⟨fun j4 j5 he=> ?_,fun c=> ?_⟩
 ·have h0:(smallIncl R U V).hM n (j4-j5)=0:=by rw[map_sub,he,sub_self]
  rcases bz _ (j4-j5) with⟨⟨z,hz⟩,lS⟩
  rw[←lS,Ch.Hom.hY,(ch R (Sing X)).mZ] at h0
  rcases h0 with⟨w,hw⟩
  obtain⟨N,DQ⟩:=iO (n+1) w
  have DR:dK R (Sing X) n (sdIterF R X N (n+1) w)=sdIterF R X N n z.1:=
   (sdIterF_comm R X N n w).symm.trans (congrArg _ hw)
  have uh:dK R (Sing X) n (fq R X N n z.1)=sdIterF R X N n z.1-z.1:=by
   cases n with
   | zero=>exact(sdIter_htpy R X N).1 z.1
   | succ m=>
    have h:=(sdIter_htpy R X N).2 m z.1;have DS:dK R (Sing X) m z.1=0:=congrArg bl hz
    rwa[DS,map_zero,add_zero] at h
  let u:(smallCh R U V).X (n+1):=⟨sdIterF R X N (n+1) w-fq R X N n z.1,bt _ DQ (tM N n z.2)⟩
  have DT:(smallCh R U V).d n u=z:=
   bk (by
    show dK R (Sing X) n (sdIterF R X N (n+1) w-fq R X N n z.1)=z.1
    rw[map_sub,DR,uh];abel)
  exact eq_of_sub_eq_zero (lS ▸ ((smallCh R U V).mZ z hz).mpr ⟨u,DT⟩)
 ·rcases bz _ c with⟨⟨z,hz⟩,rfl⟩
  obtain⟨N,BH⟩:=iO n z
  have lS:(⟨sdIterF R X N n z,BH⟩:(smallCh R U V).X n) ∈ (smallCh R U V).cy n:=by
   cases n with
   | zero=>trivial
   | succ m=>
    apply bk;show dK R (Sing X) m (sdIterF R X N (m+1) z)=0
    rw[←sdIterF_comm R X N m z,show dK R (Sing X) m z=0 from hz,map_zero]
  refine⟨(smallCh R U V).mkH ⟨sdIterF R X N n z,BH⟩ lS,?_⟩
  exact di ((tN N).homolMap_eq n) ((ch R (Sing X)).mkH z hz)
noncomputable def mvSES (R:Type) [CR R] {X:Type v} [TS X] (U V:Set X) :
  Ch.SES (ch R (Sing ↥(U ∩ V))) (Ch.prod (ch R (Sing ↥U)) (ch R (Sing ↥V)))
   (smallCh R U V):=by
 let jU:C(↥(U ∩ V),↥U):=⟨fun x=>⟨x.1,x.2.1⟩,bm cV fun x=>x.2.1⟩
 let jV:C(↥(U ∩ V),↥V):=⟨fun x=>⟨x.1,x.2.2⟩,bm cV fun x=>x.2.2⟩
 let kU:C(↥U,X):=⟨bl,cV⟩;let kV:C(↥V,X):=⟨bl,cV⟩
 have A5:∀m,Injective ((singMap jU).app m):=fun m a b h=>bo fun t=>
   bk (congrArg (fun σ:C(GSimp m,↥U)=>(σ t).1) h)
 have A6:∀m,Injective ((singMap kU).app m):=fun m a b h=>bo fun t=>bk (di h t)
 have A7:∀m,Injective ((singMap kV).app m):=fun m a b h=>bo fun t=>bk (di h t)
 let mJU:∀m,(C(GSimp m,↥(U ∩ V)) →₀ R) →ₗ[R] (C(GSimp m,↥U) →₀ R):=
  fun m=>a3 R R ((singMap jU).app m)
 let mJV:∀m,(C(GSimp m,↥(U ∩ V)) →₀ R) →ₗ[R] (C(GSimp m,↥V) →₀ R):=
  fun m=>a3 R R ((singMap jV).app m)
 let mKU:∀m,(C(GSimp m,↥U) →₀ R) →ₗ[R] (C(GSimp m,X) →₀ R):=fun m=>a3 R R ((singMap kU).app m)
 let mKV:∀m,(C(GSimp m,↥V) →₀ R) →ₗ[R] (C(GSimp m,X) →₀ R):=fun m=>a3 R R ((singMap kV).app m)
 let iH:Ch.Hom (ch R (Sing ↥(U ∩ V))) (Ch.prod (ch R (Sing ↥U)) (ch R (Sing ↥V))):=
  {f:=fun m=>(mJU m).prod (-mJV m)
   comm:=fun m x=>dq ((ea R (singMap jU)).comm m x)
    (by
     show -(mJV m (dK R (Sing ↥(U ∩ V)) m x))=dK R (Sing ↥V) m (-(mJV (m+1) x))
     rw[map_neg,sMap_bdry R jV m x])}
 have tO:∀m (p:(C(GSimp m,↥U) →₀ R) × (C(GSimp m,↥V) →₀ R)),
   mKU m p.1+mKV m p.2 ∈ smallSub R U V m:=by
  intro m ⟨a,b⟩
  classical
  refine bs _ (fun σ hσ=> ?_) (fun σ hσ=> ?_)
  ·rcases mem_mapD_supp hσ with⟨τ,_,rfl⟩
   exact Or.inl fun t=>(τ t).2
  ·rcases mem_mapD_supp hσ with⟨τ,_,rfl⟩
   exact Or.inr fun t=>(τ t).2
 let pH:Ch.Hom (Ch.prod (ch R (Sing ↥U)) (ch R (Sing ↥V))) (smallCh R U V):=
  {f:=fun m=>
    {toFun:=fun (p:(C(GSimp m,↥U) →₀ R) × (C(GSimp m,↥V) →₀ R))=>
      ⟨mKU m p.1+mKV m p.2,tO m p⟩
     map_add':=fun (p q:(C(GSimp m,↥U) →₀ R) × (C(GSimp m,↥V) →₀ R))=>
      bk (by
       show mKU m (p.1+q.1)+mKV m (p.2+q.2) =(mKU m p.1+mKV m p.2)+(mKU m q.1+mKV m q.2)
       rw[map_add,map_add];abel)
     map_smul':=fun r (p:(C(GSimp m,↥U) →₀ R) × (C(GSimp m,↥V) →₀ R))=>
      bk (by
       show mKU m (r • p.1)+mKV m (r • p.2)=r • (mKU m p.1+mKV m p.2)
       rw[map_smul,map_smul,smul_add])}
   comm:=fun m p=>bk (by
    show mKU m (dK R (Sing ↥U) m p.1)+mKV m (dK R (Sing ↥V) m p.2) =
     dK R (Sing X) m (mKU (m+1) p.1+mKV (m+1) p.2)
    rw[map_add,sMap_bdry R kU m p.1,sMap_bdry R kV m p.2])}
 refine⟨iH,pH,fun m a b h=> ?_,fun m q=> ?_,fun m=> ?_⟩
 ·exact a9 (A5 m) (congrArg dr h)
 ·classical
  rcases q with⟨c,hc⟩
  let lU:C(GSimp m,X) → (C(GSimp m,↥U) →₀ R):=fun σ=>
   if h:∀t,σ t ∈ U then
    a2 ⟨fun t=>⟨σ t,h t⟩,bm σ.continuous h⟩ (c σ)
   else 0
  let lV:C(GSimp m,X) → (C(GSimp m,↥V) →₀ R):=fun σ=>
   if h:∀t,σ t ∈ U then 0
   else if hv:∀t,σ t ∈ V then
    a2 ⟨fun t=>⟨σ t,hv t⟩,bm σ.continuous hv⟩ (c σ)
   else 0
  refine⟨(c.support.sum lU,c.support.sum lV),bk ?_⟩
  show mKU m (c.support.sum lU)+mKV m (c.support.sum lV)=c;rw[map_sum,map_sum,←aW]
  conv_rhs=>rw[←ad c]
  refine aS rfl fun σ hσ=> ?_
  by_cases hu:∀t,σ t ∈ U
  ·simp only[dif_pos hu,map_zero,add_zero];exact dI _ _ _
  ·have hv:∀t,σ t ∈ V:=(hc σ (aa.mp hσ)).resolve_left hu
   simp only[dif_neg hu,dif_pos hv,map_zero,zero_add];exact dI _ _ _
 ·rintro (⟨a,b⟩:(C(GSimp m,↥U) →₀ R) × (C(GSimp m,↥V) →₀ R))
  change pH.f m (a,b)=0 ↔ ∃w:C(GSimp m,↥(U ∩ V)) →₀ R,iH.f m w=(a,b);constructor
  ·intro h;have fi:mKU m a = -mKV m b:=eq_neg_of_add_eq_zero_left (congrArg bl h)
   classical
   have wm:∀τ ∈ a.support,∀t,(τ t).1 ∈ V:=fun τ hτ=>by
    have h1:mKU m a (kU.comp τ) ≠ 0:=by
     change a7 ((singMap kU).app m) a ((singMap kU).app m τ) ≠ 0
     rw[Finsupp.mapDomain_apply (A6 m)];exact aa.mp hτ
    rw[fi,Finsupp.neg_apply,neg_ne_zero] at h1
    rcases mem_mapD_supp h1 with⟨ρ,_,hρ⟩
    exact fun t=>by
     have:(ρ t).1=(τ t).1:=di hρ t;rw[←this];exact(ρ t).2
   let w:C(GSimp m,↥(U ∩ V)) →₀ R:=a.support.sum fun τ=>
    if hv:∀t,(τ t).1 ∈ V then
     a2 ⟨fun t=>⟨(τ t).1,(τ t).2,hv t⟩,bm (kU.comp τ).continuous fun t=>⟨(τ t).2,hv t⟩⟩ (a τ)
    else 0
   have xN:mJU m w=a:=by
    dsimp only[w];rw[map_sum]
    conv_rhs=>rw[←ad a]
    refine aS rfl fun τ hτ=> ?_
    rw[dif_pos (wm τ hτ)];exact dI _ _ _
   have np : -mJV m w=b:=
    a9 (A7 m) (by
     show mKV m (-mJV m w)=mKV m b;rw[map_neg,neg_eq_iff_eq_neg,←fi,←xN]
     exact fsuppR_ext (f:=(mKV m).comp (mJV m)) (g:=(mKU m).comp (mJU m))
      (fun ρ=>by simp only[bE,mKV,mJV,mKU,mJU,dI];rfl) w)
   exact⟨w,dq xN np⟩
  ·rintro⟨w,hw⟩;have ha:mJU m w=a:=congrArg dr hw;have hb : -mJV m w=b:=congrArg ds hw
   apply bk;show mKU m a+mKV m b=0;rw[←ha,←hb,map_neg,add_neg_eq_zero]
   exact fsuppR_ext (f:=(mKU m).comp (mJU m)) (g:=(mKV m).comp (mJV m))
    (fun ρ=>by simp only[bE,mKU,mJU,mKV,mJV,dI];rfl) w
lemma iu {X:Type v} [TS X] {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (eP:U ∪ V=Set.univ) {eU eV eI:ℤ}
  (uk:HasHomolEuler U eU) (ww:HasHomolEuler V eV)
  (wx:HasHomolEuler ↥(U ∩ V) eI) :
  HasHomolEuler X (eU+eV-eI):=by
 rcases uk with⟨wl,BI,DU,BJ,DW⟩
 rcases ww with⟨DX,BK,DV,xO,DY⟩
 rcases wx with⟨DZ,BL,DI,A8,E2⟩
 have wy:∀ (R:Type) [CR R] [IsNoetherianRing R],(∀k,ci R (H R (Sing U) k)) →
   (∀k,ci R (H R (Sing V) k)) →
   (∀k,ci R (H R (Sing ↥(U ∩ V)) k)) →
   ∀k,ci R ((smallCh R U V).Hl k):=by
  intro R _ _ h1 h2 h3 k;let S:=mvSES R U V
  have hB:ci R ((Ch.prod (ch R (Sing U)) (ch R (Sing V))).Hl k):=by
   have:=h1 k;have:=h2 k;exact cn (Ch.prodHomolEquiv (ch R (Sing U)) (ch R (Sing V)) k).symm
  cases k with
  | zero=>
   have ei:Surjective (S.p.hM 0):=fun c=>by
    rcases bz _ c with⟨⟨q,hq⟩,rfl⟩
    obtain⟨b,rfl⟩:=S.surj 0 q
    exact⟨(Ch.prod (ch R (Sing U)) (ch R (Sing V))).mkH b trivial,Ch.Hom.hY S.p b trivial⟩
   exact co (S.p.hM 0) ei
  | succ m=>
   have:=h3 m;have A9:ci R (bK (S.conn m)):=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
   have iO:Exact (S.p.hM (m+1)) (S.conn m).rangeRestrict:=fun y=>
    (Subtype.ext_iff.trans (S.exact_p_conn m y))
   exact k8 _ _ iO hB A9
 have:IsNoetherianRing ℤ:=⟨fun I=>by
  by_cases iO:∃n:ℕ,0 < n ∧ (n:ℤ) ∈ I
  ·have Aa:∀n:ℕ,0 < n → (n:ℤ) ∈ I →
     ∃d:ℕ,0 < d ∧ (d:ℤ) ∈ I ∧ ∀m:ℕ,0 < m → m < d → (m:ℤ) ∉ I:=by
    intro n;induction n using dA with
    | h k ih=>
     intro uO E3
     by_cases h:∃m:ℕ,0 < m ∧ m < k ∧ (m:ℤ) ∈ I
     ·rcases h with⟨m,lg,st,Ac⟩;exact ih m st lg Ac
     ·exact⟨k,uO,E3,fun m lg st Ac=>h ⟨m,lg,st,Ac⟩⟩
   rcases iO with⟨Ad,E4,E5⟩
   obtain⟨d,nn,BM,wz⟩:=Aa Ad E4 E5
   refine⟨{(d:ℤ)},le_antisymm
    (Submodule.span_le.mpr fun x hx=>by
     rw[Finset.coe_singleton,cT] at hx;exact hx ▸ BM)
    fun z hz=> ?_⟩
   have hrI:z % (d:ℤ) ∈ I:=by
    have:=I.sub_mem hz (I.smul_mem (z / (d:ℤ)) BM)
    rwa[smul_eq_mul,show z-z / (d:ℤ)*(d:ℤ)=z % (d:ℤ) by
     linarith [Int.mul_ediv_add_emod z (d:ℤ),mul_comm (d:ℤ) (z / (d:ℤ))]] at this
   have o2:0 ≤ z % (d:ℤ):=Int.emod_nonneg z (by omega)
   have wA:z % (d:ℤ) < (d:ℤ):=Int.emod_lt_of_pos z (by omega)
   have E6:z % (d:ℤ)=0:=by
    by_contra fB;exact wz (z % (d:ℤ)).toNat (by omega) (by omega) (by rwa[Int.toNat_of_nonneg o2])
   obtain⟨q,hq⟩:=Int.dvd_of_emod_eq_zero E6;rw[hq,mul_comm,←smul_eq_mul];exact bu _ q
    (bx (by rw[Finset.coe_singleton];exact Set.mem_singleton _))
  ·refine⟨∅,le_antisymm (by simp) fun z hz=> ?_⟩
   have h0:z=0:=by
    by_contra fB
    exact iO ⟨z.natAbs,Int.natAbs_pos.mpr fB,by
     rcases Int.natAbs_eq z with h|h
     ·rwa[←h]
     ·simpa[←neg_eq_iff_eq_neg.mpr h] using I.neg_mem hz⟩
   rw[h0];exact bq _⟩
 have uY:=wy ℤ wl DX DZ;have ug:=wy ℚ BI BK BL
 have Ae:∀ (R:Type) [CR R] (k:ℕ),
   (smallCh R U V).Hl k ≃ₗ[R] H R (Sing X) k:=fun R _ k=>
  bM ((smallIncl R U V).hM k) (smallIncl_homolMap_bijective R hU hV eP k)
 let D:=max DU (max DV DI)+1
 have BN:∀k,D < k → Ss ((smallCh ℚ U V).Hl k):=by
  intro k hk;obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩;let S:=mvSES ℚ U V
  have:=BJ (m+1) (by omega);have:=xO (m+1) (by omega)
  have hB:Ss ((Ch.prod (ch ℚ (Sing U)) (ch ℚ (Sing V))).Hl (m+1)):=
   (Ch.prodHomolEquiv (ch ℚ (Sing U)) (ch ℚ (Sing V)) (m+1)).injective.subsingleton
  have hI:Ss (H ℚ (Sing ↥(U ∩ V)) m):=A8 m (by omega)
  refine dv fun x y=>eq_of_sub_eq_zero ?_
  obtain⟨b,hb⟩:=(S.exact_p_conn m (x-y)).mp (du _ _);rw[←hb,du b 0,map_zero]
 refine⟨fun k=>by
   have:=uY k
   exact co ((smallIncl ℤ U V).hM k) (smallIncl_homolMap_bijective ℤ hU hV eP k).2,
  fun k=>by have:=ug k;exact cn (Ae ℚ k),
  D,fun k hk=>by have:=BN k hk;exact(Ae ℚ k).symm.injective.subsingleton,?_⟩
 have E7:=((mvSES ℚ U V).euler_eq D BL ug
  (fun k hk=>A8 k (by omega)) BN).2.2
 have p2:(b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k *
   (cj ℚ ((Ch.prod (ch ℚ (Sing U)) (ch ℚ (Sing V))).Hl k):ℤ))=eU+eV:=by
  have mH:∀k,(cj ℚ ((Ch.prod (ch ℚ (Sing U)) (ch ℚ (Sing V))).Hl k):ℤ) =
    (cj ℚ (H ℚ (Sing U) k):ℤ)+(cj ℚ (H ℚ (Sing V) k):ℤ):=
   fun k=>by
    have:=BI k;have:=BK k;rw[(Ch.prodHomolEquiv (ch ℚ (Sing U)) (ch ℚ (Sing V)) k).finrank_eq,ck]
    push_cast;rfl
  simp_rw[mH,mul_add,aW]
  rw[euler_sum_extend (show DU ≤ D by omega) BJ,
   euler_sum_extend (show DV ≤ D by omega) xO,DW,DY]
 have BO:(b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k *
   (cj ℚ (H ℚ (Sing ↥(U ∩ V)) k):ℤ))=eI:=by
  rw[euler_sum_extend (show DI ≤ D by omega) A8,E2]
 have BP:(b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k *(cj ℚ ((smallCh ℚ U V).Hl k):ℤ)) =
   (b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k *
    (cj ℚ (H ℚ (Sing X) k):ℤ)):=
  aS rfl fun k _=>by rw[(Ae ℚ k).finrank_eq]
 linarith
lemma gH :∀n:ℕ,HasHomolEuler (ULift.{v} (bP (0:Fin (n+1) → ℝ) 1)) (1+(-1:ℤ) ^ n)
 | 0=>by
  let W:=ULift.{v} (bP (0:Fin 1 → ℝ) 1)
  let wB:W:=⟨⟨fun _=>1,by
   rw[bS,dist_zero_right]
   exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _=>by simp)
    (by simpa only[Real.norm_eq_abs,abs_one] using
     norm_le_pi_norm (fun _:Fin 1=>(1:ℝ)) 0)⟩⟩
  let wC:W:=⟨⟨fun _=> -1,by
   rw[bS,dist_zero_right]
   exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _=>by simp)
    (by simpa only[Real.norm_eq_abs,abs_neg,abs_one] using
     norm_le_pi_norm (fun _:Fin 1=>(-1:ℝ)) 0)⟩⟩
  let A:Set W:={w|0 < w.down.1 0};let B:Set W:={w|w.down.1 0 < 0}
  have ui:Continuous fun w:W=>w.down.1 0:=(cA 0).comp (cV.comp cD)
  have pI:∀w:W,w.down.1 0=1 ∨ w.down.1 0 = -1:=fun w=>by
   have hw : ‖w.down.1‖ = 1:=by
    simpa only[bS,dist_zero_right] using w.down.2
   have h1 : |w.down.1 0| = 1:=le_antisymm
    (by simpa only[Real.norm_eq_abs] using (norm_le_pi_norm w.down.1 0).trans_eq hw)
    (calc (1:ℝ) = ‖w.down.1‖:=hw.symm
     _ ≤ |w.down.1 0|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      fun i=>by fin_cases i;simp)
   exact eq_or_eq_neg_of_abs_eq h1
  have hA:HasHomolEuler A 1:=
   ej ⟨wB,by show(0:ℝ) < 1;norm_num⟩
    (bp _ ⟨wB,by show(0:ℝ) < 1;norm_num⟩) (fun _=>rfl)
    (fun x=>by
     apply bk;apply dk;apply bk;funext i;fin_cases i
     rcases pI x.1 with h|h
     ·exact h.symm
     ·exact absurd x.2 (by change ¬ 0 < x.1.down.1 0;linarith))
  have hB:HasHomolEuler B 1:=
   ej ⟨wC,by show(-1:ℝ) < 0;norm_num⟩
    (bp _ ⟨wC,by show(-1:ℝ) < 0;norm_num⟩) (fun _=>rfl)
    (fun x=>by
     apply bk;apply dk;apply bk;funext i;fin_cases i
     rcases pI x.1 with h|h
     ·exact absurd x.2 (by change ¬x.1.down.1 0 < 0;linarith)
     ·exact h.symm)
  simpa using fH (isOpen_lt cK ui)
   (isOpen_lt ui cK)
   (cX.mpr fun w (h1:0 < w.down.1 0) (h2:w.down.1 0 < 0)=>lt_asymm h1 h2)
   (Set.ext fun w=>by
    simp only[cO,Set.mem_univ,iff_true];change 0 < w.down.1 0 ∨ w.down.1 0 < 0
    rcases pI w with h|h <;> [left;right] <;> linarith) hA hB
 | m+1=>by
  let last:=an (m+1);let W:=ULift.{v} (bP (0:Fin (m+2) → ℝ) 1)
  have rb:Continuous fun w:W=>w.down.1 last:=(cA last).comp (cV.comp cD)
  let U:Set W:={w|w.down.1 last < 1};let V:Set W:={w | -1 < w.down.1 last}
  let pS:Fin (m+2) → ℝ:=fun i=>if i=last then -1 else 0
  have wD : ‖pS‖ = 1:=le_antisymm
   ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i=>by
    dsimp only[pS];split_ifs <;> norm_num)
   (by simpa[pS] using norm_le_pi_norm pS last)
  let zf:UI × U → Fin (m+2) → ℝ:=fun p=>(1-(p.1:ℝ)) • pS+(p.1:ℝ) • p.2.1.down.1
  have lS:Continuous zf:=((cK.sub (cV.comp cF)).smul
    cK).add
   ((cV.comp cF).smul (cV.comp (cD.comp (cV.comp cN))))
  have tP:∀p,zf p ≠ 0:=by
   rintro⟨s,⟨⟨x,hx⟩,pJ⟩⟩ h0
   have sc : ‖x‖ = 1:=by simpa using hx
   have BQ:x last < 1:=pJ
   have hl : -(1-(s:ℝ))+(s:ℝ)*x last=0:=by
    simpa[zf,pS] using congrFun h0 last
   have lQ:(0:ℝ) < (s:ℝ):=by
    by_contra h;have:(s:ℝ)=0:=le_antisymm (not_lt.mp h) s.2.1;rw[this] at hl;norm_num at hl
   have E8:∀i,i ≠ last → x i=0:=fun i hi=>by
    have:=congrFun h0 i;simp only[zf,pS,if_neg hi,Pi.add_apply,Pi.smul_apply,
     smul_eq_mul,mul_zero,zero_add,Pi.zero_apply] at this
    exact(mul_eq_zero.mp this).resolve_left lQ.ne'
   have Af : |x last| = 1:=le_antisymm
    (by simpa using (norm_le_pi_norm x last).trans_eq sc)
    (sc ▸ (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i=>by
     by_cases hi:i=last
     ·subst hi;simp
     ·rw[E8 i hi];simp)
   rcases eq_or_eq_neg_of_abs_eq Af with h1|h1
   ·linarith
   ·rw[h1] at hl;linarith
  have wl:∀p,(‖zf p‖⁻¹ • zf p) last < 1:=by
   rintro⟨s,⟨⟨x,hx⟩,pJ⟩⟩
   have sc : ‖x‖ = 1:=by simpa using hx
   have BQ:x last < 1:=pJ;have fZ:0 < ‖zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩)‖:=norm_pos_iff.mpr (tP _)
   have pc : ‖zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩)‖⁻¹ * zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩) last < 1:=by
    rw[inv_mul_lt_iff₀ fZ,mul_one];by_contra nW;replace nW:=not_lt.mp nW
    have E9:zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩) last = -(1-(s:ℝ))+(s:ℝ)*x last:=by
     simp[zf,pS]
    have tQ:0 < -(1-(s:ℝ))+(s:ℝ)*x last:=E9 ▸ lt_of_lt_of_le fZ nW
    have sd:(0:ℝ) < (s:ℝ):=by
     by_contra h;have:(s:ℝ)=0:=le_antisymm (not_lt.mp h) s.2.1;rw[this] at tQ;linarith
    have se:0 < x last:=by
     by_contra h;have:(s:ℝ)*x last ≤ 0:=mul_nonpos_of_nonneg_of_nonpos s.2.1 (not_lt.mp h)
     linarith [s.2.2]
    have fL : ‖x‖ ≤ x last:=(pi_norm_le_iff_of_nonneg se.le).mpr fun i=>by
     by_cases hi:i=last
     ·subst hi;rw[Real.norm_eq_abs,abs_of_pos se]
     ·have Ag : |zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩) i| ≤ zf (s,⟨⟨⟨x,hx⟩⟩,pJ⟩) last:=
       (norm_le_pi_norm (zf _) i).trans nW
      simp only[zf,pS,if_neg hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_add] at Ag
      rw[abs_mul,abs_of_pos sd] at Ag
      exact le_of_mul_le_mul_left (show(s:ℝ) * |x i| ≤ (s:ℝ)*x last by
       simp only[if_true] at Ag;have:(s:ℝ) ≤ 1:=s.2.2;linarith) sd
    have Ah:1 ≤ x last:=sc ▸ fL;exact not_lt_of_ge Ah BQ
   exact pc
  have Ai:∀p,‖zf p‖⁻¹ • zf p ∈ bP (0:Fin (m+2) → ℝ) 1:=fun p=>by
   rw[bS,dist_zero_right,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (tP p))]
  have uk:HasHomolEuler U 1:=
   ej ⟨⟨⟨pS,by simpa using wD⟩⟩,by show pS last < 1;simp[pS]⟩
    ⟨fun p=>⟨⟨⟨‖zf p‖⁻¹ • zf p,Ai p⟩⟩,wl p⟩,
    bm (cU.comp (bm ((lS.norm.inv₀ fun p=>norm_ne_zero_iff.mpr (tP p)).smul lS) _)) _⟩
    (fun x=>bk (dk (bk (by
     show ‖zf (0,x)‖⁻¹ • zf (0,x)=pS
     have h0:zf (0,x)=pS:=by simp[zf]
     rw[h0,wD,inv_one,one_smul]))))
    (fun x=>bk (dk (bk (by
     have sc : ‖x.1.down.1‖ = 1:=by
      simpa only[bS,dist_zero_right] using x.1.down.2
     show ‖zf (1,x)‖⁻¹ • zf (1,x)=x.1.down.1
     have h1:zf (1,x)=x.1.down.1:=by simp[zf]
     rw[h1,sc,inv_one,one_smul]))))
  have nS:∀w:W,-w.down.1 ∈ bP (0:Fin (m+2) → ℝ) 1:=fun w=>by
   simpa only[bS,dist_zero_right,norm_neg] using w.down.2
  let eUV:U ≃ₜ V:=
   {toFun:=fun x=>⟨⟨⟨-x.1.down.1,nS x.1⟩⟩,by
     change -x.1.down.1 last > -1;have:x.1.down.1 last < 1:=x.2;linarith⟩
    invFun:=fun y=>⟨⟨⟨-y.1.down.1,nS y.1⟩⟩,by
     change -y.1.down.1 last < 1;have : -1 < y.1.down.1 last:=y.2;linarith⟩
    left_inv:=fun x=>bk (dk (bk (neg_neg _)))
    right_inv:=fun y=>bk (dk (bk (neg_neg _)))
    continuous_toFun:=bm (cU.comp (bm (cV.comp (cD.comp cV)).neg
     fun x=>nS x.1)) fun x=>by
      change -x.1.down.1 last > -1;have:x.1.down.1 last < 1:=x.2;linarith
    continuous_invFun:=bm (cU.comp (bm (cV.comp (cD.comp cV)).neg
     fun y=>nS y.1)) fun y=>by
      change -y.1.down.1 last < 1;have : -1 < y.1.down.1 last:=y.2;linarith}
  have ww:HasHomolEuler V 1:=dZ eUV uk
  have n9:∀x:↥(U ∩ V),‖x.1.down.1 ∘ am‖ = 1:=fun x=>by
   have sc : ‖x.1.down.1‖ = 1:=by
    simpa only[bS,dist_zero_right] using x.1.down.2
   have en : |x.1.down.1 last| < 1:=abs_lt.mpr ⟨x.2.2,x.2.1⟩
   refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j=>
    (norm_le_pi_norm x.1.down.1 j.castSucc).trans_eq sc) ?_
   by_contra h;replace h:=not_le.mp h
   have : ‖x.1.down.1‖ ≤ max ‖x.1.down.1 ∘ am‖ |x.1.down.1 last|:=
    (pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg _))).mpr fun i=>by
     cases i using aE with
     | last=>exact le_max_right _ _
     | cast j=>exact(norm_le_pi_norm (x.1.down.1 ∘ am) j).trans (le_max_left _ _)
   linarith [max_lt h en]
  have sf:∀ (y:Fin (m+1) → ℝ) (t:ℝ),‖y‖ = 1 → |t| < 1 →
    ‖(aH y t:Fin (m+2) → ℝ)‖ = 1:=fun y t hy ht=>
   le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i=>by
    cases i using aE with
    | last=>simpa using ht.le
    | cast j=>simpa using (norm_le_pi_norm y j).trans_eq hy)
   (by
    rw[←hy];refine(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j=> ?_
    simpa using norm_le_pi_norm (aH y t:Fin (m+2) → ℝ) j.castSucc)
  have Aj:HEquiv ↥(U ∩ V) (ULift.{v} (bP (0:Fin (m+1) → ℝ) 1)):=by
   let f:C(↥(U ∩ V),ULift.{v} (bP (0:Fin (m+1) → ℝ) 1)):=
    ⟨fun x=>⟨⟨x.1.down.1 ∘ am,
     by simpa only[bS,dist_zero_right] using n9 x⟩⟩,
    cU.comp (bm (cP fun j=>(cA j.castSucc).comp (cV.comp (cD.comp cV)))
     fun x=>by simpa only[bS,dist_zero_right] using n9 x)⟩
   have ul:∀y:ULift.{v} (bP (0:Fin (m+1) → ℝ) 1),
     aH (α:=fun _=>ℝ) y.down.1 0 ∈ bP (0:Fin (m+2) → ℝ) 1:=
    fun y=>by
     rw[bS,dist_zero_right];exact sf y.down.1 0
      (by simpa only[bS,dist_zero_right] using y.down.2) (by norm_num)
   have wE:∀y:ULift.{v} (bP (0:Fin (m+1) → ℝ) 1),
     (⟨⟨aH (α:=fun _=>ℝ) y.down.1 0,ul y⟩⟩:W) ∈ U ∩ V:=fun y=>
    ⟨by show aH (α:=fun _=>ℝ) y.down.1 0 (an (m+1)) < 1;simp,
    by show -1 < aH (α:=fun _=>ℝ) y.down.1 0 (an (m+1));simp⟩
   let g:C(ULift.{v} (bP (0:Fin (m+1) → ℝ) 1),↥(U ∩ V)):=
    ⟨fun y=>⟨⟨⟨aH (α:=fun _=>ℝ) y.down.1 0,ul y⟩⟩,wE y⟩,
    bm (cU.comp (bm
     (cP fun i=>by
      cases i using aE with
      | last=>simp only[aI];exact cK
      | cast j=>
       simp only[aJ]
       exact(cA j).comp (cV.comp cD)) ul)) wE⟩
   let F:C(UI × ↥(U ∩ V),↥(U ∩ V)):=⟨fun p=>
     have en : |(p.1:ℝ)*p.2.1.down.1 last| < 1:=by
      rw[abs_mul,abs_of_nonneg p.1.2.1]
      exact(mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans_lt (abs_lt.mpr ⟨p.2.2.2,p.2.2.1⟩)
     ⟨⟨⟨aH (α:=fun _=>ℝ) (p.2.1.down.1 ∘ am) ((p.1:ℝ)*p.2.1.down.1 last),
      by rw[bS,dist_zero_right];exact sf _ _ (n9 p.2) en⟩⟩,
      by show aH (α:=fun _=>ℝ) _ _ (an (m+1)) < 1;rw[aI];exact(abs_lt.mp en).2,
      by show -1 < aH (α:=fun _=>ℝ) _ _ (an (m+1));rw[aI];exact(abs_lt.mp en).1⟩,
    bm (cU.comp (bm
     (cP fun i=>by
      cases i using aE with
      | last=>
       simp only[aI];exact(cV.comp cF).mul (rb.comp (cV.comp cN))
      | cast j=>
       simp only[aJ]
       exact(cA j.castSucc).comp (cV.comp (cD.comp (cV.comp cN)))) _)) _⟩
   refine⟨f,g,F,⟨ds,cN⟩,fun x=> ?_,fun x=> ?_,fun y=> ?_,fun _=>rfl⟩
   ·apply bk;apply dk;apply bk;funext i
    cases i using aE <;> simp[f,g,F]
   ·apply bk;apply dk;apply bk;funext i
    cases i using aE <;> simp[F,last]
   ·apply dk;apply bk;funext j;simp[f,g]
  have wx:HasHomolEuler ↥(U ∩ V) (1+(-1:ℤ) ^ m):=ec Aj.symm (gH m);have rk:=iu (isOpen_lt rb cK)
   (isOpen_lt cK rb)
   (Set.ext fun w=>by
    simp only[cO,Set.mem_univ,iff_true];change w.down.1 last < 1 ∨ -1 < w.down.1 last
    by_cases h:w.down.1 last < 1
    ·exact Or.inl h
    ·exact Or.inr (by linarith))
   uk ww wx
  convert rk using 1;rw[pow_succ];ring
lemma iQ (m:ℕ) :HasHomolEuler (ULift.{v} {x:Fin (m+1) → ℝ|(1 / 2:ℝ) < ‖x‖ ∧ ‖x‖ < 1})
   (1+(-1:ℤ) ^ m):=by
 let A:=ULift.{v} {x:Fin (m+1) → ℝ|(1 / 2:ℝ) < ‖x‖ ∧ ‖x‖ < 1}
 let S:=ULift.{v} (bP (0:Fin (m+1) → ℝ) 1);have sC:Continuous fun a:A=>a.down.1:=cV.comp cD
 have fB:∀a:A,‖a.down.1‖ ≠ 0:=fun a=>ne_of_gt (by linarith [a.down.2.1])
 have xM:∀a:A,‖a.down.1‖⁻¹ • a.down.1 ∈ bP (0:Fin (m+1) → ℝ) 1:=fun a=>by
  rw[bS,dist_zero_right,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (fB a)]
 let f:C(A,S):=⟨fun a=>⟨⟨‖a.down.1‖⁻¹ • a.down.1,xM a⟩⟩,cU.comp (bm ((sC.norm.inv₀ fB).smul sC) xM)⟩
 have ul:∀y:S,(1 / 2:ℝ) < ‖(3 / 4:ℝ) • y.down.1‖ ∧ ‖(3 / 4:ℝ) • y.down.1‖ < 1:=
  fun y=>by
   have hy : ‖y.down.1‖ = 1:=by
    simpa only[bS,dist_zero_right] using y.down.2
   have BR : ‖(3 / 4:ℝ) • y.down.1‖ = 3 / 4:=by
    rw[norm_smul,dC (by norm_num),hy,mul_one]
   exact⟨by rw[BR];norm_num,by rw[BR];norm_num⟩
 let g:C(S,A):=⟨fun y=>⟨⟨(3 / 4:ℝ) • y.down.1,ul y⟩⟩,
  have hc:Continuous fun y:S=>(3 / 4:ℝ) • y.down.1:=(cK:Continuous fun _:S=>(3 / 4:ℝ)).smul
    (cV.comp cD)
  cU.comp (hc.subtype_mk ul)⟩
 let F:C(UI × A,A):=⟨fun p=>
   let r:ℝ:=(1-(p.1:ℝ))*(3 / 4)+(p.1:ℝ) * ‖p.2.down.1‖
   have hr:1 / 2 < r ∧ r < 1:=by
    have h1:(1 / 2:ℝ) < ‖p.2.down.1‖:=p.2.down.2.1;have h2 : ‖p.2.down.1‖ < 1:=p.2.down.2.2
    have lQ:(0:ℝ) ≤ (p.1:ℝ):=p.1.2.1;have iR:(p.1:ℝ) ≤ 1:=p.1.2.2
    have lI:1 / 2 < r:=by dsimp only[r];nlinarith
    have lT:r < 1:=by dsimp only[r];nlinarith
    exact⟨lI,lT⟩
   ⟨⟨(r * ‖p.2.down.1‖⁻¹) • p.2.down.1,by
    have fZ:0 < r:=by linarith [hr.1]
    have hn:0 < ‖p.2.down.1‖:=by linarith [hr.1,show(1 / 2:ℝ) < ‖p.2.down.1‖ from p.2.down.2.1]
    show(1 / 2:ℝ) < ‖(r * ‖p.2.down.1‖⁻¹) • p.2.down.1‖ ∧ ‖(r * ‖p.2.down.1‖⁻¹) • p.2.down.1‖ < 1
    rw[norm_smul,dC (by positivity),mul_assoc,inv_mul_cancel₀ hn.ne',
     mul_one];exact hr⟩⟩,
  cU.comp (bm (((((cK.sub (cV.comp cF)).mul cK).add ((cV.comp cF).mul (sC.comp cN).norm)).mul
    ((sC.comp cN).norm.inv₀ fun p=>fB p.2)).smul
    (sC.comp cN)) _)⟩
 refine ec (HEquiv.symm ⟨f,g,F,⟨ds,cN⟩,fun a=> ?_,fun a=> ?_,fun y=> ?_,fun _=>rfl⟩) (gH m)
 ·apply dk;apply bk
  show(((1-(0:ℝ))*(3 / 4)+(0:ℝ) * ‖a.down.1‖) * ‖a.down.1‖⁻¹) • a.down.1 =
   (3 / 4:ℝ) • (‖a.down.1‖⁻¹ • a.down.1)
  rw[smul_smul];congr 1;ring
 ·apply dk;apply bk;show(((1-(1:ℝ))*(3 / 4)+(1:ℝ) * ‖a.down.1‖) * ‖a.down.1‖⁻¹) • a.down.1=a.down.1
  rw[sub_self,zero_mul,zero_add,one_mul,mul_inv_cancel₀ (fB a),one_smul]
 ·apply dk;apply bk
  have hy : ‖y.down.1‖ = 1:=by
   simpa only[bS,dist_zero_right] using y.down.2
  show y.down.1 = ‖(3 / 4:ℝ) • y.down.1‖⁻¹ • ((3 / 4:ℝ) • y.down.1)
  rw[norm_smul,dC (by norm_num),hy,mul_one,smul_smul];norm_num
noncomputable def cwEuler {X:Type v} [TS X] (C:Set X) [CWComplex C] (D:ℕ):ℤ:=
 (b6 (D+1)).sum fun k=>(-1:ℤ) ^ k*(dy (cw C k):ℤ)
theorem k6 {X:Type v} [TS X] [T2Space X] (C:Set X) [CWComplex C]
  (jG:CWComplex.Finite C) (D:ℕ) (hD:∀k,D < k → IsEmpty (cw C k)) :
  HasHomolEuler ↥C (cwEuler C D):=by
 suffices wF:∀ (N:ℕ) (C:Set X) [CWComplex C],CWComplex.Finite C → (∀k,D < k → IsEmpty (cw C k)) →
   (b6 (D+1)).sum (fun k=>dy (cw C k))=N →
   HasHomolEuler ↥C (cwEuler C D) from
  wF _ C jG hD rfl
 intro N;induction N with
 | zero=>
  intro C _ jG hD hN
  have wG:∀k,IsEmpty (cw C k):=fun k=>by
   by_cases hk:k ≤ D
   ·have:=jG.finite_cell k
    have h0:dy (cw C k)=0:=
     (Finset.sum_eq_zero_iff.mp hN) k (aR.mpr (by omega))
    exact Nat.card_eq_zero.mp h0 |>.resolve_right (not_infinite_iff_finite.mpr inferInstance)
   ·exact hD k (by omega)
  have Ea:IsEmpty ↥C:=⟨fun ⟨x,hx⟩=>by
   rw[←cz (C:=C) (D:=(∅ : Set X)),cY] at hx
   rcases cM.mp hx with⟨k,hk⟩
   rcases cM.mp hk with⟨j,_⟩
   exact(wG k).false j⟩
  have zi:cwEuler C D=0:=aT fun k _=>by
   have:=wG k;simp[Nat.card_of_isEmpty]
  rw[zi];exact jn Ea
 | succ N ih=>
  intro C _ jG hD hN
  classical
  let neS:=(b6 (D+1)).filter fun k=>Nonempty (cw C k)
  have wH:neS.Nonempty:=by
   by_contra he;rw[Finset.not_nonempty_iff_eq_empty] at he
   have h0:(b6 (D+1)).sum (fun k=>dy (cw C k))=0:=
    aT fun k hk=>by
     have:¬Nonempty (cw C k):=fun h=>by
      have:k ∈ neS:=aQ.mpr ⟨hk,h⟩;simp[he] at this
     have:=not_nonempty_iff.mp this;exact Nat.card_of_isEmpty
   omega
  obtain⟨n,pK⟩:∃n,neS.max' wH=n:=⟨_,rfl⟩;have pL:=aQ.mp (pK ▸ Finset.max'_mem neS wH)
  have hnD:n ≤ D:=by have:=aR.mp pL.1;omega
  obtain⟨ft⟩:=pL.2
  have tR:∀k,n < k → IsEmpty (cw C k):=fun k hk=>by
   by_cases hkD:k ≤ D
   ·refine not_nonempty_iff.mp fun fB=> ?_
    have:=pK ▸ Finset.le_max' neS k (aQ.mpr
     ⟨aR.mpr (by omega),fB⟩)
    omega
   ·exact hD k (by omega)
  let fW:ℕ → Type v:=fun k=>{j:cw C k // (⟨k,j⟩:Σ r,cw C r) ≠ ⟨n,ft⟩}
  let ob:∀k,fW k → PE (Fin k → ℝ) X:=fun k j=>
   cx (C:=C) k j.1
  let eN:Set X:=cx (C:=C) n ft '' bN 0 1;let C':Set X:=C \ eN
  have pN:∀k (j:fW k),Set.MapsTo (ob k j) (bP 0 1)
    (⋃ (l < k) (i:fW l),ob l i '' bO 0 1):=by
   intro k j z hz;have ue:k ≤ n:=d7 fun h=>(tR k (by omega)).false j.1
   obtain⟨I,hI⟩:=cC (C:=C) (D:=(∅ : Set X)) k j.1;have vu:=(hI hz).resolve_left id
   simp only[cM] at vu ⊢
   rcases vu with⟨l,pO,i,_,gd⟩
   exact⟨l,pO,⟨i,fun e=>by have:=congrArg Sigma.fst e;dsimp only at this;omega⟩,
    gd⟩
  have mz:∀k (j:fW k),Disjoint (ob k j '' bO 0 1) eN:=by
   intro k;induction k using dA with
   | h k ihk=>
    intro j;refine cX.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ho
    have tS : ‖z‖ ≤ 1:=by simpa using hz
    rcases lt_or_eq_of_le tS with en|ez
    ·exact cX.mp
      (RelCWComplex.pairwiseDisjoint' (C:=C) (x:=⟨k,j.1⟩) trivial
       (y:=⟨n,ft⟩) trivial j.2)
      ⟨z,by simpa using en,rfl⟩ ho
    ·have hm:=pN k j (by simpa using ez);simp only[cM] at hm
     rcases hm with⟨l,pO,i,hi⟩
     exact cX.mp (ihk l pO i) hi ho
  have nK:(⋃ (k:ℕ) (j:fW k),ob k j '' bO 0 1)=C':=by
   ext x;simp only[cM,C',Set.mem_sdiff];constructor
   ·rintro⟨k,j,hx⟩;refine⟨?_,cX.mp (mz k j) hx⟩;rw[←cz (C:=C) (D:=(∅ : Set X)),cY]
    exact cM.mpr ⟨k,cM.mpr ⟨j.1,hx⟩⟩
   ·rintro⟨Ak,Eb⟩;rw[←cz (C:=C) (D:=(∅ : Set X)),cY] at Ak;simp only[cM] at Ak
    rcases Ak with⟨k,j,hx⟩
    by_cases he:(⟨k,j⟩:Σ r,cw C r)=⟨n,ft⟩
    ·have ue:k=n:=congrArg Sigma.fst he;subst ue
     have l9:j=ft:=eq_of_heq (Sigma.mk.inj he).2;subst l9
     rcases hx with⟨z,hz,rfl⟩
     have tS : ‖z‖ ≤ 1:=by simpa using hz
     have rZ : ‖z‖ = 1:=le_antisymm tS (not_lt.mp fun en=>
      Eb ⟨z,by simpa using en,rfl⟩)
     obtain⟨I,hI⟩:=cC (C:=C) (D:=(∅ : Set X)) k j;have hm:=(hI (by simpa using rZ)).resolve_left id
     simp only[cM] at hm
     rcases hm with⟨l,pO,i,_,hi⟩
     exact⟨l,⟨i,fun e=>by have:=congrArg Sigma.fst e;dsimp only at this;omega⟩,hi⟩
    ·exact⟨k,⟨j,he⟩,hx⟩
  have sg:∀k,Finite (fW k):=fun k=>by have:=jG.finite_cell k;infer_instance
  have wI:∀ᶠ k in Filter.atTop,IsEmpty (fW k):=
   Filter.eventually_atTop.mpr ⟨D+1,fun k hk=>⟨fun j=>(hD k (by omega)).false j.1⟩⟩
  let cw':CWComplex C':=CWComplex.mkFinite C' fW ob wI sg
   (fun k j=>RelCWComplex.source_eq (C:=C) k j.1)
   (fun k j=>cB (C:=C) k j.1)
   (fun k j=>RelCWComplex.continuousOn_symm (C:=C) k j.1)
   (fun a _ b _ fi=>RelCWComplex.pairwiseDisjoint' (C:=C) trivial trivial
    fun (e:(⟨a.1,a.2.1⟩:Σ r,cw C r)=⟨b.1,b.2.1⟩)=>
    fi (by
     rcases a with⟨ka,ja,uj⟩;rcases b with⟨kb,jb,v6⟩
     have hk:ka=kb:=congrArg Sigma.fst e;subst hk
     have hj:ja=jb:=eq_of_heq (Sigma.mk.inj e).2;subst hj;rfl))
   pN nK
  have tT : @CWComplex.Finite X _ C' _ (@CWComplex.instRelCWComplex X _ C' cw'):=
   {eventually_isEmpty_cell:=wI,finite_cell:=sg}
  have mC:∀k,k ≠ n → dy (fW k)=dy (cw C k):=
   fun k ue=>Nat.card_congr (Equiv.subtypeUnivEquiv fun j e=>ue (congrArg Sigma.fst e))
  have rl:dy (cw C n)=dy (fW n)+1:=by
   have:=jG.finite_cell n
   let e:{j:cw C n // j ≠ ft} ≃ fW n:=
    {toFun:=fun j=>⟨j.1,fun h=>j.2 (eq_of_heq (Sigma.mk.inj h).2)⟩
     invFun:=fun j=>⟨j.1,fun h=>j.2 (congrArg (Sigma.mk n) h)⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
   have h1:dy (fW n)=dy {j:cw C n // j ≠ ft}:=
    (Nat.card_congr e).symm
   rw[h1];let _:=Fintype.ofFinite (cw C n);let _:=Fintype.ofFinite {j:cw C n // j ≠ ft}
   simp only[Nat.card_eq_fintype_card];rw[←dn (Equiv.optionSubtypeNe ft),Fintype.card_option]
  have wJ:(b6 (D+1)).sum (fun k=>dy (fW k))=N:=by
   have gd:n ∈ b6 (D+1):=aR.mpr (by omega);have h1:=(b3 _ (fun k=>dy (cw C k)) gd).symm
   have h2:=(b3 _ (fun k=>dy (fW k)) gd).symm
   have h3:((b6 (D+1)).erase n).sum (fun k=>dy (fW k)) =
     ((b6 (D+1)).erase n).sum (fun k=>dy (cw C k)):=
    aS rfl fun k hk=>mC k (ba hk)
   omega
  have oc:cwEuler C D = @cwEuler X _ C' cw' D+(-1:ℤ) ^ n:=by
   have gd:n ∈ b6 (D+1):=aR.mpr (by omega);change(b6 (D+1)).sum
     (fun k=>(-1:ℤ) ^ k*(dy (cw C k):ℤ)) =
    (b6 (D+1)).sum (fun k=>(-1:ℤ) ^ k*(dy (fW k):ℤ))+(-1:ℤ) ^ n
   rw[←b3 _ _ gd,←b3 (b6 (D+1)) (fun k=>(-1:ℤ) ^ k*(dy (fW k):ℤ)) gd]
   have h3:((b6 (D+1)).erase n).sum
      (fun k=>(-1:ℤ) ^ k*(dy (fW k):ℤ)) =
     ((b6 (D+1)).erase n).sum
      (fun k=>(-1:ℤ) ^ k*(dy (cw C k):ℤ)):=
    aS rfl fun k hk=>by rw[mC k (ba hk)]
   change(-1:ℤ) ^ n*(dy (cw C n):ℤ)+_ =((-1:ℤ) ^ n*(dy (fW n):ℤ)+_)+(-1:ℤ) ^ n
   rw[h3,rl];push_cast;ring
  have ihC':HasHomolEuler ↥C' (@cwEuler X _ C' cw' D):=
   @ih C' cw' tT (fun k hk=>⟨fun j=>(hD k hk).false j.1⟩) wJ
  have pP:IsClosed C':=by
   have ez:C' = ⋃ (k:Fin (D+1)) (j:fW k.1),ob k.1 j '' bO 0 1:=by
    rw[←nK];ext x;simp only[cM]
    exact⟨fun ⟨k,j,hx⟩=>
     have hk:k < D+1:=d7 fun h=>(hD k (by omega)).false j.1
     ⟨⟨k,hk⟩,j,hx⟩,fun ⟨k,j,hx⟩=>⟨k.1,j,hx⟩⟩
   rw[ez];exact isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun j=>
    ((isCompact_closedBall (0:Fin k.1 → ℝ) 1).image_of_continuousOn
     (cB (C:=C) k.1 j.1)).isClosed
  have lK:eN ⊆ C:=fun x hx=>by
   rw[←cz (C:=C) (D:=(∅ : Set X)),cY];exact cM.mpr ⟨n,cM.mpr ⟨ft,Set.image_mono bV hx⟩⟩
  rw[oc]
  cases n with
  | zero=>
   let dM:X:=cx (C:=C) 0 ft 0
   have pQ:eN={dM}:=by
    ext x;simp only[eN,cS,bQ,dist_zero_right,cT]
    refine⟨fun ⟨z,_,hz⟩=> ?_,
     fun hx=>⟨(0:Fin 0 → ℝ),by
      rw[norm_zero];exact zero_lt_one,hx.symm⟩⟩
    rw[du z 0] at hz;exact hz.symm
   let A:Set ↥C:={x|x.1 ∈ C'};let B:Set ↥C:={x|x.1 ∈ eN}
   have Ec:IsOpen A:=by
    rw[←isClosed_compl_iff]
    have Ed:Aᶜ = bl ⁻¹' {dM}:=Set.ext fun x=>by
     rw[cR,cT,←cT,←pQ];exact⟨fun h=>d7 fun hb=>h ⟨x.2,hb⟩,fun hb ha=>ha.2 hb⟩
    rw[Ed];exact isClosed_singleton.preimage cV
   have Ee:IsOpen B:=by
    have:B=bl ⁻¹' C'ᶜ:=Set.ext fun x=>⟨fun hb hc=>hc.2 hb,fun h=>d7 fun hb=>h ⟨x.2,hb⟩⟩
    rw[this];exact pP.isOpen_compl.preimage cV
   let eA:↥C' ≃ₜ A:=
    {toFun:=fun x=>⟨⟨x.1,x.2.1⟩,x.2⟩
     invFun:=fun x=>⟨x.1.1,x.2⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl
     continuous_toFun:=bm (bm cV fun x=>x.2.1) fun x=>x.2
     continuous_invFun:=bm (cV.comp cV) fun x=>x.2}
   have pR:dM ∈ eN:=by rw[pQ];rfl
   have pT:(⟨dM,lK pR⟩:↥C) ∈ B:=pR;have zR:HasHomolEuler B 1:=ej ⟨_,pT⟩
    (bp _ ⟨_,pT⟩) (fun _=>rfl) fun y=>by
     apply bk;apply bk;have:y.1.1 ∈ ({dM}:Set X):=pQ ▸ y.2;exact this.symm
   simpa using fH Ec Ee
    (cX.mpr fun _ h1 h2=>h1.2 h2)
    (Set.ext fun x=>by
     simp only[cO,Set.mem_univ,iff_true]
     exact if h:x.1 ∈ eN then Or.inr h else Or.inl ⟨x.2,h⟩)
    (dZ eA ihC') zR
  | succ m=>
   let φ:=cx (C:=C) (m+1) ft;have h7:φ.source=bN 0 1:=RelCWComplex.source_eq (C:=C) (m+1) ft
   have jd:ContinuousOn φ (bO 0 1):=
    cB (C:=C) (m+1) ft
   have nL:ContinuousOn φ.symm φ.target:=
    RelCWComplex.continuousOn_symm (C:=C) (m+1) ft
   have l0:φ.target=eN:=by rw[←φ.image_source_eq_target,h7]
   let K:Set X:=φ '' bO 0 (1 / 2);have sh:K ⊆ eN:=Set.image_mono (bY (by norm_num))
   have Al:IsClosed K:=((isCompact_closedBall (0:Fin (m+1) → ℝ) (1 / 2)).image_of_continuousOn
    (jd.mono (Metric.closedBall_subset_closedBall (by norm_num)))).isClosed
   let U:Set ↥C:={x|x.1 ∈ eN};let V:Set ↥C:={x|x.1 ∉ K}
   have s8:IsOpen U:=by
    have:U=bl ⁻¹' C'ᶜ:=Set.ext fun x=>⟨fun hu hc=>hc.2 hu,fun h=>d7 fun hu=>h ⟨x.2,hu⟩⟩
    rw[this];exact pP.isOpen_compl.preimage cV
   have jR:IsOpen V:=Al.isOpen_compl.preimage cV
   have eP:U ∪ V=Set.univ:=Set.ext fun x=>by
    simp only[cO,Set.mem_univ,iff_true,U,V];exact(em (x.1 ∈ K)).imp_left fun h=>sh h
   let eU:ULift.{v} (bN (0:Fin (m+1) → ℝ) 1) ≃ₜ U:=
    {toFun:=fun z=>⟨⟨φ z.down.1,lK ⟨z.down.1,z.down.2,rfl⟩⟩,
      ⟨z.down.1,z.down.2,rfl⟩⟩
     invFun:=fun x=>⟨⟨φ.symm x.1.1,by
      rw[←h7];exact φ.mapsTo_symm (l0.symm ▸ x.2)⟩⟩
     left_inv:=fun z=>dk (bk (φ.left_inv (h7.symm ▸ z.down.2)))
     right_inv:=fun x=>bk (bk (φ.right_inv (l0.symm ▸ x.2)))
     continuous_toFun:=bm (bm (jd.comp_continuous (cV.comp cD) fun z=>bV z.down.2)
       fun z=>lK ⟨z.down.1,z.down.2,rfl⟩) fun z=>⟨z.down.1,z.down.2,rfl⟩
     continuous_invFun:=cU.comp (bm (nL.comp_continuous (cV.comp cV) fun x=>l0.symm ▸ x.2)
       fun x=>h7 ▸ φ.mapsTo_symm (l0.symm ▸ x.2))}
   have tU:HasHomolEuler (ULift.{v} (bN (0:Fin (m+1) → ℝ) 1)) 1:=
    ej ⟨⟨0,by simp⟩⟩
     ⟨fun p=>⟨⟨(p.1:ℝ) • p.2.down.1,by
      have hz : ‖p.2.down.1‖ < 1:=by
       simpa only[bQ,dist_zero_right] using p.2.down.2
      simp only[bQ,dist_zero_right,norm_smul,dC p.1.2.1]
      exact(mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt hz⟩⟩,
     cU.comp (bm ((cV.comp cF).smul (cV.comp (cD.comp cN))) fun p=>by
      change(p.1:ℝ) • p.2.down.1 ∈ bN 0 1
      have hz : ‖p.2.down.1‖ < 1:=by simpa only[bQ,dist_zero_right] using p.2.down.2
      simp only[bQ,dist_zero_right,norm_smul,dC p.1.2.1]
      exact(mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt hz)⟩
     (fun _=>dk (bk (zero_smul _ _)))
     (fun _=>dk (bk (one_smul _ _)))
   have uk:HasHomolEuler U 1:=dZ eU tU
   let Ann:=ULift.{v} {z:Fin (m+1) → ℝ|(1 / 2:ℝ) < ‖z‖ ∧ ‖z‖ < 1}
   let eI:Ann ≃ₜ ↥(U ∩ V):=
    {toFun:=fun z=>
      have hb:z.down.1 ∈ bN (0:Fin (m+1) → ℝ) 1:=by simpa using z.down.2.2
      ⟨⟨φ z.down.1,lK ⟨z.down.1,hb,rfl⟩⟩,⟨z.down.1,hb,rfl⟩,by
       rintro⟨w,hw,oj⟩
       have np:w ∈ bN (0:Fin (m+1) → ℝ) 1:=
        bY (by norm_num) hw
       have he:w=z.down.1:=by
        have:=congrArg φ.symm oj;rwa[φ.left_inv (h7.symm ▸ np),φ.left_inv (h7.symm ▸ hb)] at this
       have vy : ‖w‖ ≤ 1 / 2:=by
        simpa only[bR,dist_zero_right] using hw
       rw[he] at vy;linarith [z.down.2.1]⟩
     invFun:=fun x=>
      have ht:x.1.1 ∈ φ.target:=l0.symm ▸ x.2.1;have hb:φ.symm x.1.1 ∈ bN 0 1:=h7 ▸ φ.mapsTo_symm ht
      ⟨⟨φ.symm x.1.1,not_le.mp fun fL=>
        x.2.2 ⟨φ.symm x.1.1,by simpa using fL,φ.right_inv ht⟩,
       by simpa using hb⟩⟩
     left_inv:=fun z=>dk (bk
      (φ.left_inv (h7.symm ▸ (show z.down.1 ∈ bN 0 1 by simpa using z.down.2.2))))
     right_inv:=fun x=>bk (bk (φ.right_inv (l0.symm ▸ x.2.1)))
     continuous_toFun:=bm (bm
      (jd.comp_continuous (cV.comp cD) fun z=>by simpa using z.down.2.2.le)
      fun z=>lK ⟨z.down.1,by simpa using z.down.2.2,rfl⟩) fun z=>
       ⟨⟨z.down.1,by simpa using z.down.2.2,rfl⟩,fun ⟨w,hw,oj⟩=>by
        have he:w=z.down.1:=by
         change φ w=φ z.down.1 at oj;have:=congrArg φ.symm oj
         rwa[φ.left_inv (h7.symm ▸ bY (by norm_num) hw),
          φ.left_inv (h7.symm ▸ show z.down.1 ∈ bN 0 1 by simpa using z.down.2.2)] at this
        have vy : ‖w‖ ≤ 1 / 2:=by simpa only[bR,dist_zero_right] using hw
        rw[he] at vy;linarith [z.down.2.1]⟩
     continuous_invFun:=cU.comp (bm
      (nL.comp_continuous (cV.comp cV) fun x=>l0.symm ▸ x.2.1) fun x=>
       ⟨not_le.mp fun fL=>x.2.2 ⟨φ.symm x.1.1,by simpa using fL,φ.right_inv (l0.symm ▸ x.2.1)⟩,
        by have hb:φ.symm x.1.1 ∈ bN 0 1:=h7 ▸ φ.mapsTo_symm (l0.symm ▸ x.2.1);simpa using hb⟩)}
   have wx:HasHomolEuler ↥(U ∩ V) (1+(-1:ℤ) ^ m):=dZ eI (iQ m)
   have ky:φ '' bP 0 1 ⊆ C':=by
    rintro _ ⟨z,hz,rfl⟩
    refine⟨?_,?_⟩
    ·rw[←cz (C:=C) (D:=(∅ : Set X)),cY];exact cM.mpr ⟨m+1,cM.mpr ⟨ft,⟨z,bW hz,rfl⟩⟩⟩
    ·obtain⟨I,hI⟩:=cC (C:=C) (D:=(∅ : Set X)) (m+1) ft
     have hm:=(hI hz).resolve_left id;simp only[cM] at hm
     rcases hm with⟨l,hlm,i,_,hi⟩
     exact cX.mp
      (mz l ⟨i,fun e=>by have:=congrArg Sigma.fst e;dsimp only at this;omega⟩) hi
   let lL:Set (Fin (m+1) → ℝ):={z|(1 / 2:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
   have wK:CompactSpace ↥lL:=isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0:Fin (m+1) → ℝ) 1).of_isClosed_subset
     ((isClosed_le cK continuous_norm).inter (isClosed_le continuous_norm cK))
     fun z hz=>by simpa using hz.2)
   let rad:UI × ↥lL → Fin (m+1) → ℝ:=fun p=>((1-(p.1:ℝ))+(p.1:ℝ) * ‖p.2.1‖⁻¹) • p.2.1
   have lM:Continuous rad:=(((cK.sub (cV.comp cF)).add
     ((cV.comp cF).mul ((cV.comp cN).norm.inv₀ fun p=>
       ne_of_gt (lt_of_lt_of_le (by norm_num:(0:ℝ) < 1 / 2) p.2.2.1)))).smul
     (cV.comp cN))
   have k7:∀p:UI × ↥lL,
     ‖rad p‖ = (1-(p.1:ℝ)) * ‖p.2.1‖ + (p.1:ℝ):=fun p=>by
    have fZ:0 < ‖p.2.1‖:=by have:(1 / 2:ℝ) ≤ ‖p.2.1‖:=p.2.2.1;linarith
    have ui:0 ≤ (1-(p.1:ℝ))+(p.1:ℝ) * ‖p.2.1‖⁻¹:=
     add_nonneg (sub_nonneg.mpr p.1.2.2) (mul_nonneg p.1.2.1 (inv_nonneg.mpr fZ.le))
    rw[norm_smul,dC ui,add_mul,mul_assoc,inv_mul_cancel₀ fZ.ne',mul_one]
   have mD:∀p,rad p ∈ bO 0 1:=fun p=>by
    rw[bR,dist_zero_right,k7];have BS:=mul_le_of_le_one_right (sub_nonneg.mpr p.1.2.2) p.2.2.2
    linarith
   let gX:C(UI × ↥lL,X):=⟨fun p=>φ (rad p),jd.comp_continuous lM mD⟩
   let qX:C(UI × ↥lL,UI × X):=⟨fun p=>(p.1,φ p.2.1),cF.prodMk
     (jd.comp_continuous (cV.comp cN) fun p=>by
      simpa using p.2.2.2)⟩
   let Hfn:UI × V → V:=fun p=>
    if h:p.2.1.1 ∈ eN then
     have ht:p.2.1.1 ∈ φ.target:=l0.symm ▸ h
     have oE:(1 / 2:ℝ) < ‖φ.symm p.2.1.1‖:=not_le.mp fun fL=>
      p.2.2 ⟨φ.symm p.2.1.1,by simpa using fL,φ.right_inv ht⟩
     have en : ‖φ.symm p.2.1.1‖ < 1:=by
      have:φ.symm p.2.1.1 ∈ bN 0 1:=h7 ▸ φ.mapsTo_symm ht;simpa using this
     let za:↥lL:=⟨φ.symm p.2.1.1,oE.le,en.le⟩
     have Am:(1 / 2:ℝ) < ‖rad (p.1,za)‖:=by
      rw[k7];change(1 / 2:ℝ) < (1-(p.1:ℝ)) * ‖φ.symm p.2.1.1‖ + (p.1:ℝ);nlinarith [p.1.2.1,p.1.2.2]
     have BT:rad (p.1,za) ∈ bO 0 1:=mD (p.1,za)
     have xP:φ (rad (p.1,za)) ∈ C:=by
      rcases lt_or_eq_of_le (show ‖rad (p.1,za)‖ ≤ 1 by simpa using BT) with h1|h1
      ·exact lK ⟨_,by simpa using h1,rfl⟩
      ·exact(ky ⟨_,by simpa using h1,rfl⟩).1
     ⟨⟨φ (rad (p.1,za)),xP⟩,by
      rintro⟨w,hw,BU⟩;have np:w ∈ bN 0 1:=bY (by norm_num) hw
      rcases lt_or_eq_of_le (show ‖rad (p.1,za)‖ ≤ 1 by simpa using BT) with wA|An
      ·have he:w=rad (p.1,za):=by
        have:=congrArg φ.symm BU
        rwa[φ.left_inv (h7.symm ▸ np),
         φ.left_inv (h7.symm ▸ (show rad (p.1,za) ∈ bN 0 1 by
          simpa using wA))] at this
       have : ‖w‖ ≤ 1 / 2:=by simpa using hw
       linarith [he ▸ Am]
      ·exact(ky ⟨rad (p.1,za),by simpa using An,BU.symm⟩).2 ⟨w,np,rfl⟩⟩
    else p.2
   have wL:∀ (s:UI) (z:↥lL) (v:V),φ z.1=v.1.1 →
     (Hfn (s,v)).1.1=gX (s,z):=fun s z v l5=>by
    rcases lt_or_eq_of_le z.2.2 with en|ez
    ·have hb:z.1 ∈ bN 0 1:=by simpa using en
     have ho:v.1.1 ∈ eN:=⟨z.1,hb,l5⟩;have Ao:φ.symm v.1.1=z.1:=l5 ▸ φ.left_inv (h7.symm ▸ hb)
     dsimp only[Hfn];rw[dif_pos ho]
     have yS:(⟨φ.symm v.1.1,(not_le.mp fun fL=>
       v.2 ⟨φ.symm v.1.1,by simpa using fL,φ.right_inv (l0.symm ▸ ho)⟩).le,
      (show ‖φ.symm v.1.1‖ < 1 by
       have:φ.symm v.1.1 ∈ bN 0 1:=h7 ▸ φ.mapsTo_symm (l0.symm ▸ ho)
       simpa using this).le⟩:↥lL)=z:=bk Ao
     exact congrArg (fun u=>φ (rad (s,u))) yS
    ·have ud:v.1.1 ∉ eN:=(ky ⟨z.1,by simpa using ez,l5⟩).2;dsimp only[Hfn];rw[dif_neg ud]
     change v.1.1=φ (((1-(s:ℝ))+(s:ℝ) * ‖z.1‖⁻¹) • z.1)
     rw[ez,inv_one,mul_one,sub_add_cancel,one_smul,l5]
   have BV:Continuous Hfn:=by
    rw[continuous_iff_isClosed];intro S hS
    rcases isClosed_induced_iff.mp hS with⟨eO,wM,rfl⟩
    rcases isClosed_induced_iff.mp wM with⟨l1,mE,rfl⟩
    let wN:Set (UI × V):={p|p.2.1.1 ∈ C' ∧ p.2.1.1 ∈ l1}
    let emb:UI × V → UI × X:=fun p=>(p.1,p.2.1.1);let wO:Set (UI × V):=emb ⁻¹' (qX '' (gX ⁻¹' l1))
    have wP:IsClosed wN:=(pP.preimage (cV.comp
      (cV.comp cN))).inter
     (mE.preimage (cV.comp (cV.comp cN)))
    have wQ:IsClosed wO:=(qX.continuous.isClosedMap _ (mE.preimage gX.continuous)).preimage
      (cF.prodMk (cV.comp (cV.comp cN)))
    convert wP.union wQ using 1;ext ⟨s,v⟩
    simp only[cR,cO,wN,wO,cS,emb,qX,ContinuousMap.coe_mk,Prod.mk.injEq];constructor
    ·intro gd
     by_cases ho:v.1.1 ∈ eN
     ·right;have ht:v.1.1 ∈ φ.target:=l0.symm ▸ ho
      have oE:(1 / 2:ℝ) < ‖φ.symm v.1.1‖:=not_le.mp fun fL=>
       v.2 ⟨φ.symm v.1.1,by simpa using fL,φ.right_inv ht⟩
      have en : ‖φ.symm v.1.1‖ < 1:=by
       have:φ.symm v.1.1 ∈ bN 0 1:=h7 ▸ φ.mapsTo_symm ht;simpa using this
      let z:↥lL:=⟨φ.symm v.1.1,oE.le,en.le⟩;refine⟨(s,z),?_,rfl,φ.right_inv ht⟩
      rwa[←wL s z v (φ.right_inv ht)]
     ·left;have h1:(Hfn (s,v)).1.1=v.1.1:=by dsimp only[Hfn];rw[dif_neg ho]
      exact⟨⟨v.1.2,ho⟩,h1 ▸ gd⟩
    ·rintro (⟨Ef,Eg⟩|⟨⟨s',z⟩,Eh,oi,l5⟩)
     ·dsimp only[Hfn];rwa[dif_neg Ef.2]
     ·subst oi;change(Hfn (s',v)).1.1 ∈ l1;rwa[wL s' z v l5]
   have tV:∀v:V,(Hfn (1,v)).1.1 ∈ C':=fun v=>by
    by_cases ho:v.1.1 ∈ eN
    ·dsimp only[Hfn];rw[dif_pos ho];refine ky ⟨_,?_,rfl⟩;rw[bS,dist_zero_right,k7];simp
    ·dsimp only[Hfn];rw[dif_neg ho];exact⟨v.1.2,ho⟩
   let inc:C(↥C',V):=⟨fun y=>⟨⟨y.1,y.2.1⟩,fun hk=>y.2.2 (sh hk)⟩,
    bm (bm cV fun y=>y.2.1) fun y hk=>y.2.2 (sh hk)⟩
   let Ap:C(V,↥C'):=⟨fun v=>⟨(Hfn (1,v)).1.1,tV v⟩,bm (cV.comp (cV.comp (BV.comp (bn cK cI)))) tV⟩
   let wR:C(UI,UI):=⟨unitInterval.symm,unitInterval.continuous_symm⟩
   have ww:HasHomolEuler V (@cwEuler X _ C' cw' D):=ec ⟨inc,Ap,⟨ds,cN⟩,⟨fun p=>Hfn (wR p.1,p.2),
     BV.comp ((wR.continuous.comp cF).prodMk cN)⟩,
     fun y=>bk (by
      show y.1=(Hfn (1,inc y)).1.1;dsimp only[Hfn]
      rw[dif_neg (show(inc y).1.1 ∉ eN from y.2.2)];rfl),
     fun _=>rfl,
     fun v=>bk (bk (by
      show(Hfn (unitInterval.symm 0,v)).1.1=(Hfn (1,v)).1.1
      rw[unitInterval.symm_zero])),
     fun v=>by
      show Hfn (unitInterval.symm 1,v)=v;rw[unitInterval.symm_one]
      by_cases ho:v.1.1 ∈ eN
      ·apply bk;apply bk;dsimp only[Hfn];rw[dif_pos ho]
       change φ (((1-(0:ℝ))+(0:ℝ)*_) • φ.symm v.1.1)=v.1.1;simp[φ.right_inv (l0.symm ▸ ho)]
      ·dsimp only[Hfn];rw[dif_neg ho]⟩ ihC'
   have rk:=iu s8 jR eP uk ww wx
   convert rk using 1;rw[pow_succ];ring
def IsContrPt {X:Type v} [TS X] (V:Set X) (x:X):Prop:=∃ (hx:x ∈ V) (H:C(UI × ↥V,↥V)),
  (∀v,H (0,v)=⟨x,hx⟩) ∧ (∀v,H (1,v)=v)
lemma cw_locallyContractible {X:Type v} [TS X] [T2Space X]
  [CWComplex (Set.univ:Set X)] (jG:CWComplex.Finite (Set.univ:Set X))
  (x:X) (U:Set X) (s8:IsOpen U) (pJ:x ∈ U) :
  ∃V:Set X,IsOpen V ∧ V ⊆ U ∧ IsContrPt V x:=by
 rcases Filter.eventually_atTop.mp jG.eventually_isEmpty_cell with⟨D,hD⟩
 let cell:=cw (Set.univ:Set X)
 let f5:∀k,cell k → PE (Fin k → ℝ) X:=fun k i=>
  cx (C:=(Set.univ:Set X)) (D:=(∅ : Set X)) k i
 have xL:∀k,Finite (cell k):=jG.finite_cell
 let sk:ℕ → Set X:=fun k=>⋃ (l:Fin k) (j:cell l.1),f5 l.1 j '' bO 0 1
 have pU:∀k,IsClosed (sk k):=fun k=>
  isClosed_iUnion_of_finite fun l=>isClosed_iUnion_of_finite fun j=>
   ((isCompact_closedBall (0:Fin l.1 → ℝ) 1).image_of_continuousOn
    (cB (C:=(Set.univ:Set X)) l.1 j)).isClosed
 have iK:∀k (j:cell k),f5 k j '' bP 0 1 ⊆ sk k:=by
  rintro k j _ ⟨z,hz,rfl⟩;obtain⟨I,hI⟩:=cC (C:=(Set.univ:Set X)) (D:=(∅ : Set X)) k j
  have hm:=(hI hz).resolve_left id;simp only[cM] at hm
  rcases hm with⟨l,pO,i,_,hi⟩
  exact cM.mpr ⟨⟨l,pO⟩,cM.mpr ⟨i,hi⟩⟩
 have iv:∀k m (hk:k ≤ m) (j:cell m),
   Disjoint (sk k) (f5 m j '' bN 0 1):=by
  intro k;induction k using dA with
  | h k ih=>
   intro m hkm j;refine cX.mpr ?_
   intro y hy ho;simp only[sk,cM] at hy
   rcases hy with⟨⟨l,pO⟩,i,z,hz,rfl⟩
   have tS : ‖z‖ ≤ 1:=by simpa using hz
   rcases lt_or_eq_of_le tS with en|ez
   ·exact cX.mp
     (RelCWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X)) (x:=⟨l,i⟩) trivial
      (y:=⟨m,j⟩) trivial fun e=>by
       have:=congrArg Sigma.fst e;dsimp only at this;omega)
     ⟨z,by simpa using en,rfl⟩ ho
   ·exact cX.mp (ih l pO m (by omega) j)
     (iK l i ⟨z,by simpa using ez,rfl⟩) ho
 have g9:∀k,sk (k+1)=sk k ∪ ⋃ j:cell k,f5 k j '' bO 0 1:=
  fun k=>by
   ext y;simp only[sk,cM,cO];constructor
   ·rintro⟨⟨lv,hlv⟩,j,hj⟩
    by_cases en:lv < k
    ·exact Or.inl ⟨⟨lv,en⟩,j,hj⟩
    ·have he:lv=k:=by omega
     subst he;exact Or.inr ⟨j,hj⟩
   ·rintro (⟨⟨l,pO⟩,j,hj⟩|⟨j,hj⟩)
    ·exact⟨⟨l,by omega⟩,j,hj⟩
    ·exact⟨⟨k,by omega⟩,j,hj⟩
 have nM:sk (D+1)=Set.univ:=Set.ext fun y=>by
  simp only[Set.mem_univ,iff_true]
  have hy:y ∈ ⋃ (k:ℕ) (j:cell k),f5 k j '' bO 0 1:=
   ((cY _).symm.trans (cz (C:=(Set.univ:Set X)) (D:=(∅ : Set X)))).symm ▸ trivial
  simp only[cM] at hy
  rcases hy with⟨k,j,hj⟩
  have hk:k < D+1:=d7 fun h=>(hD k (by omega)).false j;exact cM.mpr ⟨⟨k,hk⟩,cM.mpr ⟨j,hj⟩⟩
 have pV:∃ (fr:ℕ) (ft:cell fr),fr ≤ D ∧ x ∈ f5 fr ft '' bN 0 1:=by
  have wT:∀k,x ∈ sk k → ∃fr ≤ k-1,∃ft:cell fr,
    x ∈ f5 fr ft '' bN 0 1:=by
   intro k;induction k using dA with
   | h k ih=>
    intro hx;simp only[sk,cM] at hx
    rcases hx with⟨⟨l,pO⟩,j,z,hz,wU⟩
    rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 by simpa using hz) with en|ez
    ·exact⟨l,by omega,j,z,by simpa using en,wU⟩
    ·obtain⟨fr,sj,ft,pW⟩:=ih l pO (iK l j ⟨z,by simpa using ez,wU⟩);exact⟨fr,by omega,ft,pW⟩
  obtain⟨fr,sj,ft,pW⟩:=wT (D+1) (nM.symm ▸ trivial);exact⟨fr,ft,sj,pW⟩
 obtain⟨fr,ft,Aq,hP,pX,na⟩:=pV
 have lk:∀d:ℕ,∃V:Set X,V ⊆ sk (fr+1+d) ∧ V ⊆ U ∧ IsClosed (sk (fr+1+d) \ V) ∧
   IsContrPt V x:=by
  intro d;induction d with
  | zero=>
   let φ:=f5 fr ft
   have h7:φ.source=bN 0 1:=
    RelCWComplex.source_eq (C:=(Set.univ:Set X)) fr ft
   have jd:ContinuousOn φ (bO 0 1):=
    cB (C:=(Set.univ:Set X)) fr ft
   have nL:ContinuousOn φ.symm φ.target:=
    RelCWComplex.continuousOn_symm (C:=(Set.univ:Set X)) fr ft
   have wV:bN 0 1 ∩ φ ⁻¹' U ∈ nhds hP:=Filter.inter_mem (bT.mem_nhds pX)
     ((jd.continuousAt (Filter.mem_of_superset (bT.mem_nhds pX) bV)).preimage_mem_nhds
      (s8.mem_nhds (na.symm ▸ pJ)))
   rcases Metric.mem_nhds_iff.mp wV with⟨ε,hε,hB⟩
   let B:=bN hP ε;let V:Set X:=φ '' B
   have od:V ⊆ sk (fr+1):=by
    rintro _ ⟨z,hz,rfl⟩;rw[g9];right;exact cM.mpr ⟨ft,⟨z,bV (hB hz).1,rfl⟩⟩
   have sl:V ⊆ U:=by rintro _ ⟨z,hz,rfl⟩;exact(hB hz).2
   have kc:sk (fr+1) \ V=sk fr ∪
     (⋃ j:{j:cell fr // j ≠ ft},f5 fr j.1 '' bO 0 1) ∪
     φ '' (bO 0 1 \ B):=by
    ext y;constructor
    ·rintro⟨nb,Ar⟩;rw[g9] at nb
     rcases nb with h|h
     ·exact Or.inl (Or.inl h)
     ·rcases cM.mp h with⟨j,z,hz,rfl⟩
      by_cases l9:j=ft
      ·subst l9;exact Or.inr ⟨z,⟨hz,fun mI=>Ar ⟨z,mI,rfl⟩⟩,rfl⟩
      ·exact Or.inl (Or.inr (cM.mpr ⟨⟨j,l9⟩,⟨z,hz,rfl⟩⟩))
    ·have nc:∀y ∈ sk fr,y ∉ V:=fun y hy ⟨z,hz,As⟩=>
      cX.mp (iv fr fr le_rfl ft) hy ⟨z,(hB hz).1,As⟩
     rintro ((h|h)|⟨z,⟨hz,At⟩,rfl⟩)
     ·exact⟨by rw[g9];exact Or.inl h,nc y h⟩
     ·rcases cM.mp h with⟨⟨j,l9⟩,z,hz,rfl⟩
      refine⟨by rw[g9];exact Or.inr (cM.mpr ⟨j,z,hz,rfl⟩),?_⟩
      rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 by simpa using hz) with en|ez
      ·rintro⟨w,hw,oj⟩;exact cX.mp
        (RelCWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X)) (x:=⟨fr,j⟩) trivial
         (y:=⟨fr,ft⟩) trivial fun e=>l9 (eq_of_heq (Sigma.mk.inj e).2))
        ⟨z,by simpa using en,rfl⟩ ⟨w,(hB hw).1,oj⟩
      ·exact nc _ (iK fr j ⟨z,by simpa using ez,rfl⟩)
     ·refine⟨by rw[g9];exact Or.inr (cM.mpr ⟨ft,z,hz,rfl⟩),?_⟩
      rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 by simpa using hz) with en|ez
      ·rintro⟨w,hw,oj⟩
       have xy:z ∈ bN 0 1:=by simpa using en
       have:=congrArg φ.symm oj
       rw[φ.left_inv (h7.symm ▸ (hB hw).1),φ.left_inv (h7.symm ▸ xy)] at this;exact At (this ▸ hw)
      ·exact nc _ (iK fr ft ⟨z,by simpa using ez,rfl⟩)
   have rb:IsClosed (sk (fr+1) \ V):=by
    rw[kc]
    refine((pU fr).union (isClosed_iUnion_of_finite fun j:{j:cell fr // j ≠ ft}=>
     ((isCompact_closedBall (0:Fin fr → ℝ) 1).image_of_continuousOn
      (cB (C:=(Set.univ:Set X)) fr j.1)).isClosed)).union ?_
    exact(((isCompact_closedBall (0:Fin fr → ℝ) 1).diff
     bT).image_of_continuousOn (jd.mono cW)).isClosed
   have Au:x ∈ V:=⟨hP,Metric.mem_ball_self hε,na⟩
   have wW:∀v:↥V,v.1 ∈ φ.target:=by
    rintro⟨_,z,hz,rfl⟩;exact φ.map_source (h7.symm ▸ (hB hz).1)
   have Av:∀v:↥V,φ.symm v.1 ∈ B:=by
    rintro⟨_,z,hz,rfl⟩;rwa[φ.left_inv (h7.symm ▸ (hB hz).1)]
   have wX:∀ (s:UI) (v:↥V),
     (1-(s:ℝ)) • hP+(s:ℝ) • φ.symm v.1 ∈ B:=fun s v=>by
    rw[bQ,dist_eq_norm,
     show(1-(s:ℝ)) • hP+(s:ℝ) • φ.symm v.1-hP=(s:ℝ) • (φ.symm v.1-hP) by
      rw[sub_smul,one_smul,smul_sub];abel,
     norm_smul,dC s.2.1]
    have hv:dist (φ.symm v.1) hP < ε:=Av v;rw[dist_eq_norm] at hv
    exact(mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt hv
   let H:C(UI × ↥V,↥V):=⟨fun p=>⟨φ ((1-(p.1:ℝ)) • hP+(p.1:ℝ) • φ.symm p.2.1),⟨_,wX p.1 p.2,rfl⟩⟩,
    bm (jd.comp_continuous (((cK.sub (cV.comp cF)).smul cK).add
      ((cV.comp cF).smul (nL.comp_continuous (cV.comp cN) fun p=>wW p.2)))
     fun p=>bV (hB (wX p.1 p.2)).1) _⟩
   exact⟨V,od,sl,rb,Au,H,
    fun v=>bk (by
     change φ ((1-(0:ℝ)) • hP+(0:ℝ) • _)=x
     rw[sub_zero,one_smul,zero_smul,add_zero];exact na),
    fun v=>bk (by
     change φ ((1-(1:ℝ)) • hP+(1:ℝ) • φ.symm v.1)=v.1
     simp[φ.right_inv (wW v)])⟩
  | succ d ih=>
   obtain⟨V,od,sl,pY,Au,H,xQ,tV⟩:=ih;let k:=fr+1+d
   have h7:∀j:cell k,(f5 k j).source=bN 0 1:=
    fun j=>RelCWComplex.source_eq (C:=(Set.univ:Set X)) k j
   have jd:∀j:cell k,ContinuousOn (f5 k j) (bO 0 1):=
    fun j=>cB (C:=(Set.univ:Set X)) k j
   let Dk:Set (Fin k → ℝ):=bO 0 1;let Bk:Set (Fin k → ℝ):=bN 0 1;let Sk:Set (Fin k → ℝ):=bP 0 1
   let Bad:cell k → Set (Fin k → ℝ):=fun j=>{z ∈ Dk|f5 k j z ∉ U}
   have rm:∀j,IsClosed (Bad j):=fun j=>by
    have ez:Bad j=bl '' {z:↥Dk|f5 k j z.1 ∉ U}:=Set.ext fun z=>
     ⟨fun h=>⟨⟨z,h.1⟩,h.2,rfl⟩,fun ⟨⟨_,hw⟩,h2,he⟩=>he ▸ ⟨hw,h2⟩⟩
    rw[ez];have:CompactSpace ↥Dk:=isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact cV.isClosedMap _ (s8.isClosed_compl.preimage (jd j |>.comp_continuous cV Subtype.prop))
   classical
   let ρ:cell k → (Fin k → ℝ) → ℝ:=fun j w=>
    if (Bad j).Nonempty then min (1 / 2) ((1 / 2)*c3 w (Bad j)) else 1 / 2
   have Aw:∀j,Continuous (ρ j):=fun j=>by
    dsimp only[ρ];split_ifs
    ·exact cK.min (cK.mul (Metric.continuous_infDist_pt (Bad j)))
    ·exact cK
   have Ax:∀j w,ρ j w ≤ 1 / 2:=fun j w=>by
    dsimp only[ρ];split_ifs <;> [exact min_le_left _ _;exact le_rfl]
   have rn:∀j w,w ∈ Sk → f5 k j w ∈ V → 0 < ρ j w:=fun j w hw xR=>by
    dsimp only[ρ];split_ifs with fB
    ·refine lt_min (by norm_num) (mul_pos (by norm_num) ?_)
     exact((rm j).notMem_iff_infDist_pos fB).mp fun hb=>hb.2 (sl xR)
    ·norm_num
   have wY:∀j z,z ∈ Dk → (0:ℝ) < ‖z‖ → f5 k j (‖z‖⁻¹ • z) ∈ V →
     1-ρ j (‖z‖⁻¹ • z) < ‖z‖ → f5 k j z ∈ U:=fun j z lb vY xR en=>by
    by_contra Ei;have mI:z ∈ Bad j:=⟨lb,Ei⟩;have fB:(Bad j).Nonempty:=⟨z,mI⟩;let w:=‖z‖⁻¹ • z
    have Ej:ρ j w ≤ (1 / 2)*c3 w (Bad j):=by
     dsimp only[ρ];rw[if_pos fB];exact min_le_right _ _
    have wZ:dist w z=1 - ‖z‖:=by
     have rZ : ‖z‖ ≤ 1:=by simpa[Dk] using lb
     rw[dist_eq_norm,show w-z=(1 - ‖z‖) • w by
      dsimp only[w];rw[sub_smul,one_smul,smul_smul,mul_inv_cancel₀ vY.ne',one_smul],
      norm_smul,dC (by linarith),norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos vY,inv_mul_cancel₀ vY.ne',mul_one]
    have fL:=Metric.infDist_le_dist_of_mem (x:=w) mI;rw[wZ] at fL
    have nn:0 ≤ c3 w (Bad j):=Metric.infDist_nonneg;linarith
   let Col:cell k → Set (Fin k → ℝ):=fun j=>
    {z ∈ Dk|(1 / 2:ℝ) < ‖z‖ ∧ f5 k j (‖z‖⁻¹ • z) ∈ V ∧ 1-ρ j (‖z‖⁻¹ • z) < ‖z‖}
   have l2:∀j w,w ∈ Sk → (w ∈ Col j ↔ f5 k j w ∈ V):=fun j w hw=>by
    have Ay : ‖w‖ = 1:=by simpa only[Sk,bS,dist_zero_right] using hw
    have ln : ‖w‖⁻¹ • w=w:=by rw[Ay,inv_one,one_smul]
    exact⟨fun h=>ln ▸ h.2.2.1,fun h=>⟨bW hw,
     by rw[Ay];norm_num,by rwa[ln],
     by rw[Ay,inv_one,one_smul];linarith [rn j w hw h]⟩⟩
   have lN:∀j,IsClosed (Dk \ Col j):=fun j=>by
    have ez:Dk \ Col j={z ∈ Dk | ‖z‖ ≤ 1 / 2} ∪
      {z ∈ Dk|(1 / 2:ℝ) ≤ ‖z‖ ∧
       (f5 k j (‖z‖⁻¹ • z) ∈ sk k \ V ∨ ‖z‖ ≤ 1-ρ j (‖z‖⁻¹ • z))}:=by
     ext z;constructor
     ·rintro⟨lb,tS⟩
      by_cases fL : ‖z‖ ≤ 1 / 2
      ·exact Or.inl ⟨lb,fL⟩
      ·replace fL:=not_le.mp fL
       right;refine⟨lb,fL.le,?_⟩
       by_cases hV:f5 k j (‖z‖⁻¹ • z) ∈ V
       ·exact Or.inr (not_lt.mp fun hr=>tS ⟨lb,fL,hV,hr⟩)
       ·refine Or.inl ⟨iK k j ⟨‖z‖⁻¹ • z,?_,rfl⟩,hV⟩
        rw[bS,dist_zero_right,norm_smul,norm_inv,norm_norm,
         inv_mul_cancel₀ (show ‖z‖ ≠ 0 by linarith)]
     ·rintro (⟨lb,fL⟩|⟨lb,_,h1|h2⟩)
      ·exact⟨lb,fun hc=>not_lt_of_ge fL hc.2.1⟩
      ·exact⟨lb,fun hc=>h1.2 hc.2.2.1⟩
      ·exact⟨lb,fun hc=>not_lt_of_ge h2 hc.2.2.2⟩
    rw[ez]
    refine(bU.inter (isClosed_le continuous_norm cK)).union ?_
    let Ab:Set (Fin k → ℝ):={z ∈ Dk|(1 / 2:ℝ) ≤ ‖z‖}
    have tW:IsClosed Ab:=bU.inter (isClosed_le cK continuous_norm)
    have tX:CompactSpace ↥Ab:=isCompact_iff_compactSpace.mp
     ((isCompact_closedBall 0 1).of_isClosed_subset tW fun _ h=>h.1)
    let pr:C(↥Ab,Fin k → ℝ):=⟨fun z=>‖z.1‖⁻¹ • z.1,
     ((cV.norm.inv₀ fun z=>ne_of_gt (by linarith [z.2.2])).smul
      cV)⟩
    have yE:IsClosed {z:↥Ab|f5 k j (pr z) ∈ sk k \ V}:=
     pY.preimage ((jd j).comp_continuous pr.continuous fun z=>by
      simp[bR,dist_zero_right,pr,norm_smul,
       inv_mul_cancel₀ (show ‖z.1‖ ≠ 0 by linarith [z.2.2])])
    have Ek:IsClosed {z:↥Ab | ‖z.1‖ ≤ 1-ρ j (pr z)}:=
     isClosed_le cV.norm (cK.sub ((Aw j).comp pr.continuous))
    have Az:{z ∈ Dk|(1 / 2:ℝ) ≤ ‖z‖ ∧
      (f5 k j (‖z‖⁻¹ • z) ∈ sk k \ V ∨ ‖z‖ ≤ 1-ρ j (‖z‖⁻¹ • z))} =
      bl '' ({z:↥Ab|f5 k j (pr z) ∈ sk k \ V} ∪
       {z:↥Ab | ‖z.1‖ ≤ 1-ρ j (pr z)}):=Set.ext fun z=>
     ⟨fun ⟨lb,fL,h⟩=>⟨⟨z,lb,fL⟩,h,rfl⟩,
     fun ⟨⟨_,El,fL⟩,h,he⟩=>he ▸ ⟨El,fL,h⟩⟩
    rw[Az];exact cV.isClosedMap _ (yE.union Ek)
   let V':Set X:=V ∪ ⋃ j:cell k,f5 k j '' (Col j ∩ Bk)
   have x1:V' ⊆ sk (k+1):=by
    rw[g9];rintro y (hy|hy)
    ·exact Or.inl (od hy)
    ·right;rcases cM.mp hy with⟨j,z,⟨nN,_⟩,rfl⟩
     exact cM.mpr ⟨j,z,nN.1,rfl⟩
   have AA:V' ⊆ U:=by
    rintro y (hy|hy)
    ·exact sl hy
    ·rcases cM.mp hy with⟨j,z,⟨⟨lb,oE,xR,hr⟩,_⟩,rfl⟩
     exact wY j z lb (by linarith) xR hr
   have ro:sk (k+1) \ V' =
     (sk k \ V) ∪ ⋃ j:cell k,f5 k j '' (Dk \ Col j):=by
    ext y;constructor
    ·rintro⟨nb,x2⟩;rw[g9] at nb
     rcases nb with h|h
     ·exact Or.inl ⟨h,fun hV=>x2 (Or.inl hV)⟩
     ·right;rcases cM.mp h with⟨j,z,lb,rfl⟩
      refine cM.mpr ⟨j,z,⟨lb,fun nN=>x2 ?_⟩,rfl⟩
      rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 by simpa[Dk] using lb) with en|ez
      ·exact Or.inr (cM.mpr ⟨j,z,⟨nN,by simpa[Bk] using en⟩,rfl⟩)
      ·exact Or.inl ((l2 j z (by simpa[Sk] using ez)).mp nN)
    ·have sm:∀y ∈ sk k \ V,y ∉ V':=by
      rintro y ⟨nb,AB⟩ (hV|h)
      ·exact AB hV
      ·rcases cM.mp h with⟨j,z,⟨_,mI⟩,As⟩
       exact cX.mp (iv k k le_rfl j) nb ⟨z,mI,As⟩
     rintro (h|h)
     ·exact⟨by rw[g9];exact Or.inl h.1,sm y h⟩
     ·rcases cM.mp h with⟨j,z,⟨lb,x3⟩,rfl⟩
      refine⟨by rw[g9];exact Or.inr (cM.mpr ⟨j,z,lb,rfl⟩),?_⟩
      rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 by simpa[Dk] using lb) with en|ez
      ·have mI:z ∈ Bk:=by simpa[Bk] using en
       rintro (hV|hc)
       ·exact cX.mp (iv k k le_rfl j) (od hV) ⟨z,mI,rfl⟩
       ·rcases cM.mp hc with⟨j',w,⟨Em,um⟩,oj⟩
        by_cases oh:j' = j
        ·subst oh;have:=congrArg (f5 k j').symm oj
         rw[(f5 k j').left_inv ((h7 j').symm ▸ um),(f5 k j').left_inv ((h7 j').symm ▸ mI)] at this
         exact x3 (this ▸ Em)
        ·exact cX.mp
          (RelCWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X)) (x:=⟨k,j'⟩) trivial
           (y:=⟨k,j⟩) trivial fun e=>oh (eq_of_heq (Sigma.mk.inj e).2))
          ⟨w,um,oj⟩ ⟨z,mI,rfl⟩
      ·have BW:z ∈ Sk:=by simpa[Sk] using ez
       exact sm _ ⟨iK k j ⟨z,BW,rfl⟩,mt (l2 j z BW).mpr x3⟩
   have x4:IsClosed (sk (k+1) \ V'):=by
    rw[ro]
    exact pY.union (isClosed_iUnion_of_finite fun j=>
     (((isCompact_closedBall 0 1).of_isClosed_subset (lN j)
      cW).image_of_continuousOn ((jd j).mono cW)).isClosed)
   let Ab:Set (Fin k → ℝ):={z ∈ Dk|(1 / 2:ℝ) ≤ ‖z‖}
   have tX:CompactSpace ↥Ab:=isCompact_iff_compactSpace.mp
    ((isCompact_closedBall 0 1).of_isClosed_subset (bU.inter (isClosed_le cK continuous_norm))
     fun _ h=>h.1)
   let rad:UI × ↥Ab → Fin k → ℝ:=fun p=>((1-(p.1:ℝ))+(p.1:ℝ) * ‖p.2.1‖⁻¹) • p.2.1
   have lM:Continuous rad:=(((cK.sub (cV.comp cF)).add
     ((cV.comp cF).mul ((cV.comp cN).norm.inv₀ fun p=>
       ne_of_gt (lt_of_lt_of_le (by norm_num:(0:ℝ) < 1 / 2) p.2.2.2)))).smul
     (cV.comp cN))
   have nd:∀p:UI × ↥Ab,
     ‖rad p‖ = (1-(p.1:ℝ)) * ‖p.2.1‖ + (p.1:ℝ):=fun p=>by
    have hp:0 < ‖p.2.1‖:=by linarith [p.2.2.2]
    rw[norm_smul,dC (add_nonneg (sub_nonneg.mpr p.1.2.2)
     (mul_nonneg p.1.2.1 (inv_nonneg.mpr hp.le))),add_mul,mul_assoc,
     inv_mul_cancel₀ hp.ne',mul_one]
   have lO:∀p,rad p ∈ Dk:=fun p=>by
    have hz : ‖p.2.1‖ ≤ 1:=by
     simpa only[Dk,bR,dist_zero_right] using p.2.2.1
    rw[bR,dist_zero_right,nd];have BS:=mul_le_of_le_one_right (sub_nonneg.mpr p.1.2.2) hz;linarith
   have rp:∀ (s:UI) (j:cell k) (z:Fin k → ℝ) (hz:z ∈ Col j),
     f5 k j (rad (s,⟨z,hz.1,hz.2.1.le⟩)) ∈ V':=fun s j z hz=>by
    let za:↥Ab:=⟨z,hz.1,hz.2.1.le⟩
    have fZ:0 < ‖z‖:=by linarith [hz.2.1]
    have BX:0 < ‖rad (s,za)‖:=by
     rw[nd]
     by_cases hs:(s:ℝ)=0
     ·rw[hs,sub_zero,one_mul,add_zero];exact fZ
     ·exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) fZ.le)
       (lt_of_le_of_ne s.2.1 (Ne.symm hs))
    have x5 : ‖rad (s,za)‖⁻¹ • rad (s,za) = ‖z‖⁻¹ • z:=by
     have hc:0 < (1-(s:ℝ))+(s:ℝ) * ‖z‖⁻¹:=by
      by_cases hs:(s:ℝ)=0
      ·rw[hs];norm_num
      ·exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2)
        (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) (inv_pos.mpr fZ))
     dsimp only[rad,za];rw[norm_smul,dC hc.le,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
    have nW : ‖z‖ ≤ ‖rad (s,za)‖:=by
     have rZ : ‖z‖ ≤ 1:=by
      simpa only[Dk,bR,dist_zero_right] using hz.1
     rw[nd];change ‖z‖ ≤ (1-(s:ℝ)) * ‖z‖ + (s:ℝ);have BS:=mul_le_of_le_one_right s.2.1 rZ;linarith
    have xP:rad (s,za) ∈ Col j:=⟨lO (s,za),lt_of_lt_of_le hz.2.1 nW,x5.symm ▸ hz.2.2.1,
     lt_of_lt_of_le (x5.symm ▸ hz.2.2.2) nW⟩
    rcases lt_or_eq_of_le (show ‖rad (s,za)‖ ≤ 1 by simpa[Dk] using lO (s,za)) with
     en|ez
    ·exact Or.inr (cM.mpr ⟨j,_,⟨xP,by simpa[Bk] using en⟩,rfl⟩)
    ·exact Or.inl ((l2 j _ (by simpa[Sk] using ez)).mp xP)
   let Rfn:UI × ↥V' → ↥V':=fun p=>
    if hV:p.2.1 ∈ V then p.2
    else
     have iO:∃j:cell k,∃z,(z ∈ Col j ∧ z ∈ Bk) ∧ f5 k j z=p.2.1:=by
      simpa only[cM,cS,cQ] using p.2.2.resolve_left hV
     let j:=d5 iO;let z:=d5 (d6 iO);have hz:=d6 (d6 iO)
     ⟨f5 k j (rad (p.1,⟨z,hz.1.1.1,hz.1.1.2.1.le⟩)),rp p.1 j z hz.1.1⟩
   have nO:∀ (s:UI) (j:cell k) (z:↥Ab) (v:↥V'),
     f5 k j z.1=v.1 → (Rfn (s,v)).1=f5 k j (rad (s,z)):=fun s j z v l5=>by
    rcases lt_or_eq_of_le (show ‖z.1‖ ≤ 1 by simpa[Dk] using z.2.1) with en|ez
    ·have mI:z.1 ∈ Bk:=by simpa[Bk] using en
     have BY:v.1 ∉ V:=fun hv=>cX.mp (iv k k le_rfl j) (od hv) ⟨z.1,mI,l5⟩
     dsimp only[Rfn];rw[dif_neg BY]
     have iO:∃j':cell k,∃w,(w ∈ Col j' ∧ w ∈ Bk) ∧ f5 k j' w=v.1:=by
      simpa only[cM,cS,cQ] using v.2.resolve_left BY
     let j':=d5 iO;let w:=d5 (d6 iO);have hw:=d6 (d6 iO);have oh:j' = j:=d7 fun fB=>cX.mp
       (RelCWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X)) (x:=⟨k,j'⟩) trivial
        (y:=⟨k,j⟩) trivial fun e=>fB (eq_of_heq (Sigma.mk.inj e).2))
       ⟨w,hw.1.2,hw.2⟩ ⟨z.1,mI,l5⟩
     subst oh
     have oj:w=z.1:=by
      have:=congrArg (f5 k j').symm (hw.2.trans l5.symm)
      rwa[(f5 k j').left_inv ((h7 j').symm ▸ hw.1.2),(f5 k j').left_inv ((h7 j').symm ▸ mI)] at this
     have xN:(⟨w,hw.1.1.1,hw.1.1.2.1.le⟩:↥Ab)=z:=bk oj
     exact congrArg (fun u=>f5 k j' (rad (s,u))) xN
    ·have tY:v.1 ∈ sk k:=iK k j ⟨z.1,by simpa[Sk] using ez,l5⟩
     have xO:v.1 ∈ V:=v.2.resolve_right fun hc=>by
      rcases cM.mp hc with⟨j',w,⟨_,um⟩,AC⟩
      exact cX.mp (iv k k le_rfl j') tY ⟨w,um,AC⟩
     dsimp only[Rfn];rw[dif_pos xO];change v.1=f5 k j (((1-(s:ℝ))+(s:ℝ) * ‖z.1‖⁻¹) • z.1)
     rw[ez,inv_one,mul_one,sub_add_cancel,one_smul,l5]
   have BZ:Continuous Rfn:=by
    rw[continuous_iff_isClosed];intro S hS
    rcases isClosed_induced_iff.mp hS with⟨l1,mE,rfl⟩
    let x6:Set (UI × ↥V'):={p|p.2.1 ∈ sk k ∧ p.2.1 ∈ l1}
    let emb:UI × ↥V' → UI × X:=fun p=>(p.1,p.2.1)
    let Pj:cell k → Set (UI × ↥V'):=fun j=>
     let qj:C(UI × ↥Ab,UI × X):=⟨fun p=>(p.1,f5 k j p.2.1),cF.prodMk
       ((jd j).comp_continuous (cV.comp cN) fun p=>p.2.2.1)⟩
     let gj:C(UI × ↥Ab,X):=⟨fun p=>f5 k j (rad p),(jd j).comp_continuous lM lO⟩
     emb ⁻¹' (qj '' (gj ⁻¹' l1))
    have x7:IsClosed x6:=((pU k).preimage (cV.comp cN)).inter
      (mE.preimage (cV.comp cN))
    have En:∀j,IsClosed (Pj j):=fun j=>
     ((Continuous.isClosedMap (by
      exact cF.prodMk ((jd j).comp_continuous (cV.comp cN) fun p=>p.2.2.1))) _
      (mE.preimage ((jd j).comp_continuous lM lO))).preimage
      (cF.prodMk (cV.comp cN))
    convert x7.union (isClosed_iUnion_of_finite En) using 1
    ext ⟨s,v⟩;simp only[cR,cO,cM,x6,Pj,cS,emb,ContinuousMap.coe_mk,Prod.mk.injEq];constructor
    ·intro hm
     by_cases hv:v.1 ∈ V
     ·left;refine⟨od hv,?_⟩
      have:(Rfn (s,v)).1=v.1:=by dsimp only[Rfn];rw[dif_pos hv]
      rwa[←this]
     ·right
      rcases cM.mp (v.2.resolve_left hv) with⟨j,z,⟨nN,_⟩,l5⟩
      let za:↥Ab:=⟨z,nN.1,nN.2.1.le⟩;exact⟨j,(s,za),by rwa[←nO s j za v l5],rfl,l5⟩
    ·rintro (⟨tY,Eg⟩|⟨j,⟨s',za⟩,Eh,oi,l5⟩)
     ·have hv:v.1 ∈ V:=v.2.resolve_right fun hc=>by
       rcases cM.mp hc with⟨j',w,⟨_,um⟩,AC⟩
       exact cX.mp (iv k k le_rfl j') tY ⟨w,um,AC⟩
      change(Rfn (s,v)).1 ∈ l1;dsimp only[Rfn];rwa[dif_pos hv]
     ·subst oi;change(Rfn (s',v)).1 ∈ l1;rwa[nO s' j za v l5]
   have x8:∀v:↥V',(Rfn (1,v)).1 ∈ V:=fun v=>by
    by_cases hv:v.1 ∈ V
    ·dsimp only[Rfn];rwa[dif_pos hv]
    ·rcases cM.mp (v.2.resolve_left hv) with⟨j,z,⟨nN,_⟩,l5⟩
     let za:↥Ab:=⟨z,nN.1,nN.2.1.le⟩;rw[nO 1 j za v l5]
     change f5 k j (((1-(1:ℝ))+(1:ℝ) * ‖z‖⁻¹) • z) ∈ V;simpa using nN.2.2.1
   let Fb:Bool → Set (UI × ↥V'):=fun b=>
    if b then {p|(p.1:ℝ) ≤ 1 / 2} else {p|(1 / 2:ℝ) ≤ (p.1:ℝ)}
   let gb:Bool → C(UI × ↥V',↥V'):=fun b=>
    if b then
     ⟨fun p=>⟨(H (d3 0 1 zero_le_one (2*(p.1:ℝ)),⟨(Rfn (1,p.2)).1,x8 p.2⟩)).1,Or.inl (H _).2⟩,
     bm (cV.comp (H.continuous.comp ((continuous_projIcc.comp (cK.mul (cV.comp cF))).prodMk
       (bm (cV.comp (BZ.comp (bn cK cN))) _)))) _⟩
    else
     ⟨fun p=>Rfn (d3 0 1 zero_le_one (2-2*(p.1:ℝ)),p.2),
     BZ.comp ((continuous_projIcc.comp (cK.sub (cK.mul (cV.comp cF)))).prodMk cN)⟩
   obtain⟨H',xJ⟩:=paste_fin (F:=Fb)
    (fun b=>by
     cases b
     ·exact isClosed_le cK (cV.comp cF)
     ·exact isClosed_le (cV.comp cF) cK)
    (fun p=>if h:(p.1:ℝ) ≤ 1 / 2 then ⟨true,h⟩ else ⟨false,le_of_not_ge h⟩)
    gb fun fe fs p h1 h2=>by
     have oD:d3 0 1 zero_le_one (1:ℝ)=1:=d4 zero_le_one ⟨zero_le_one,le_rfl⟩
     cases fe <;> cases fs
     ·rfl
     ·have hs:(p.1:ℝ)=1 / 2:=le_antisymm h2 h1;apply bk
      change(Rfn (d3 0 1 zero_le_one (2-2*(p.1:ℝ)),p.2)).1 =
       (H (d3 0 1 zero_le_one (2*(p.1:ℝ)),⟨(Rfn (1,p.2)).1,x8 p.2⟩)).1
      rw[hs,show(2:ℝ)-2*(1 / 2)=1 by norm_num,
       show(2:ℝ)*(1 / 2)=1 by norm_num,oD]
      exact(congrArg bl (tV ⟨(Rfn (1,p.2)).1,x8 p.2⟩)).symm
     ·have hs:(p.1:ℝ)=1 / 2:=le_antisymm h1 h2;apply bk
      change(H (d3 0 1 zero_le_one (2*(p.1:ℝ)),⟨(Rfn (1,p.2)).1,x8 p.2⟩)).1 =
       (Rfn (d3 0 1 zero_le_one (2-2*(p.1:ℝ)),p.2)).1
      rw[hs,show(2:ℝ)-2*(1 / 2)=1 by norm_num,
       show(2:ℝ)*(1 / 2)=1 by norm_num,oD]
      exact congrArg bl (tV ⟨(Rfn (1,p.2)).1,x8 p.2⟩)
     ·rfl
   have AD:x ∈ V':=Or.inl Au
   refine⟨V',by simpa[k,Nat.add_assoc] using x1,AA,
    by simpa[k,Nat.add_assoc] using x4,AD,H',fun v=> ?_,fun v=> ?_⟩
   ·rw[xJ true (0,v) (show(0:ℝ) ≤ 1 / 2 by norm_num)];apply bk
    change(H (d3 0 1 zero_le_one (2*(0:ℝ)),_)).1=x
    have h0:d3 0 1 zero_le_one (2*(0:ℝ))=0:=by norm_num
    rw[h0,xQ]
   ·rw[xJ false (1,v) (show(1 / 2:ℝ) ≤ 1 by norm_num)]
    have h0:d3 0 1 zero_le_one (2-2*(1:ℝ))=0:=by norm_num
    change Rfn (d3 0 1 zero_le_one (2-2*(1:ℝ)),v)=v;rw[h0]
    by_cases hv:v.1 ∈ V
    ·dsimp only[Rfn];rw[dif_pos hv]
    ·apply bk
     rcases cM.mp (v.2.resolve_left hv) with⟨j,z,⟨nN,_⟩,l5⟩
     rw[nO 0 j ⟨z,nN.1,nN.2.1.le⟩ v l5];change f5 k j (((1-(0:ℝ))+(0:ℝ)*_) • z)=v.1;simp[l5]
 obtain⟨V,_,sl,pY,Eo⟩:=lk (D-fr);rw[show fr+1+(D-fr)=D+1 by omega,nM,←Set.compl_eq_univ_sdiff] at pY
 exact⟨V,isClosed_compl_iff.mp pY,sl,Eo⟩
noncomputable def cPath {X:Type v} [TS X] {V:Set X} {x:X} (hV:IsContrPt V x) (u:↥V):Path x u.1 where
 toFun s:=(hV.choose_spec.choose (s,u)).1
 continuous_toFun:=cV.comp (hV.choose_spec.choose.continuous.comp (cI.prodMk cK))
 source':=congrArg bl (hV.choose_spec.choose_spec.1 u)
 target':=congrArg bl (hV.choose_spec.choose_spec.2 u)
abbrev pMk {X:Type v} [TS X] {a b:X} (γ:Path a b) :Path.Homotopic.Quotient a b:=Quotient.mk'' γ
lemma cPath_trans {X:Type v} [TS X] {V:Set X} {x:X}
  (hV:IsContrPt V x) (gl gA:↥V) (δ:Path gl.1 gA.1) (hδ:∀t,δ t ∈ V) :
  (pMk (cPath hV gl)).trans (pMk δ)=pMk (cPath hV gA):=by
 let H:=hV.choose_spec.choose;have xQ:=hV.choose_spec.choose_spec.1
 have tV:=hV.choose_spec.choose_spec.2
 let K:C(UI × UI,X):=⟨fun p=>(H (p.1,⟨δ p.2,hδ p.2⟩)).1,
  cV.comp (H.continuous.comp (cF.prodMk (bm (δ.continuous.comp cN) _)))⟩
 let pr:=d3 (0:ℝ) 1 zero_le_one
 have mH:∀ {t:ℝ} (h0:0 ≤ t) (h1:t ≤ 1),pr t=⟨t,h0,h1⟩:=
  fun h0 h1=>d4 zero_le_one ⟨h0,h1⟩
 let F:Fin 3 → Set (UI × UI):=fun i=>
  match i with
  | 0=>{p | 2*(p.2:ℝ) ≤ 1-(p.1:ℝ)}
  | 1=>{p | 1-(p.1:ℝ) ≤ 2*(p.2:ℝ) ∧ 2*(p.2:ℝ) ≤ 2-(p.1:ℝ)}
  | 2=>{p | 2-(p.1:ℝ) ≤ 2*(p.2:ℝ)}
 have cr:Continuous fun p:UI × UI=>(p.1:ℝ):=cV.comp cF
 have ct:Continuous fun p:UI × UI=>(p.2:ℝ):=cV.comp cN
 let g:Fin 3 → C(UI × UI,X):=fun i=>
  match i with
  | 0=>K.comp ⟨fun p=>(pr (2*(p.2:ℝ)),0),
    (continuous_projIcc.comp (cK.mul ct)).prodMk cK⟩
  | 1=>K.comp ⟨fun p=>(pr (1-(p.1:ℝ)),pr (2*(p.2:ℝ)-(1-(p.1:ℝ)))),
    (continuous_projIcc.comp (cK.sub cr)).prodMk
     (continuous_projIcc.comp ((cK.mul ct).sub (cK.sub cr)))⟩
  | 2=>K.comp ⟨fun p=>(pr (2*(p.2:ℝ)-1),1),
    (continuous_projIcc.comp ((cK.mul ct).sub cK)).prodMk cK⟩
 obtain⟨G,hG⟩:=paste_fin (F:=F)
  (fun i=>by
   fin_cases i
   ·exact isClosed_le (cK.mul ct) (cK.sub cr)
   ·exact(isClosed_le (cK.sub cr) (cK.mul ct)).inter
     (isClosed_le (cK.mul ct) (cK.sub cr))
   ·exact isClosed_le (cK.sub cr) (cK.mul ct))
  (fun p=>
   if h1:2*(p.2:ℝ) ≤ 1-(p.1:ℝ) then ⟨0,h1⟩
   else if h2:2*(p.2:ℝ) ≤ 2-(p.1:ℝ) then ⟨1,le_of_not_ge h1,h2⟩
   else ⟨2,le_of_not_ge h2⟩)
  g fun i j p hi hj=>by
   have o2:=p.1.2.1;have lI:=p.1.2.2
   fin_cases i <;> fin_cases j
   ·rfl
   ·change K (pr (2*(p.2:ℝ)),0)=K (pr (1-(p.1:ℝ)),pr _)
    have he:2*(p.2:ℝ)=1-(p.1:ℝ):=le_antisymm hi hj.1;rw[he,sub_self,mH le_rfl zero_le_one];rfl
   ·have nV:(p.1:ℝ)=1:=by linarith [show 2-(p.1:ℝ) ≤ 1-(p.1:ℝ) from hj.trans hi]
    have:(2:ℝ) ≤ 1:=by linarith [show 2-(p.1:ℝ) ≤ 1-(p.1:ℝ) from hj.trans hi]
    linarith
   ·change K (pr (1-(p.1:ℝ)),pr _)=K (pr (2*(p.2:ℝ)),0)
    have he:2*(p.2:ℝ)=1-(p.1:ℝ):=le_antisymm hj hi.1;rw[he,sub_self,mH le_rfl zero_le_one];rfl
   ·rfl
   ·change K (pr (1-(p.1:ℝ)),pr _)=K (pr (2*(p.2:ℝ)-1),1)
    have he:2*(p.2:ℝ)=2-(p.1:ℝ):=le_antisymm hi.2 hj
    rw[he,show 2-(p.1:ℝ)-(1-(p.1:ℝ))=1 by ring,
     show 2-(p.1:ℝ)-1=1-(p.1:ℝ) by ring,mH zero_le_one le_rfl];rfl
   ·linarith [show 2-(p.1:ℝ) ≤ 1-(p.1:ℝ) from hi.trans hj]
   ·change K (pr (2*(p.2:ℝ)-1),1)=K (pr (1-(p.1:ℝ)),pr _)
    have he:2*(p.2:ℝ)=2-(p.1:ℝ):=le_antisymm hj.2 hi
    rw[he,show 2-(p.1:ℝ)-(1-(p.1:ℝ))=1 by ring,
     show 2-(p.1:ℝ)-1=1-(p.1:ℝ) by ring,mH zero_le_one le_rfl];rfl
   ·rfl
 have tN:((cPath hV gl).trans δ).Homotopic ((Path.refl x).trans (cPath hV gA)):=⟨
  {toContinuousMap:=G
   map_zero_left:=fun t=>by
    change G (0,t)=((cPath hV gl).trans δ) t
    rw[Path.trans_apply];split_ifs with fL
    ·rw[hG 0 (0,t) (show 2*(t:ℝ) ≤ 1-0 by linarith)]
     change(H (pr (2*(t:ℝ)),⟨δ 0,_⟩)).1=(H (⟨2*(t:ℝ),_⟩,gl)).1
     exact congrArg bl (congrArg H (dq
      (mH (by linarith [t.2.1]) (by linarith)) (bk δ.source)))
    ·rw[hG 1 (0,t) (show 1-(0:ℝ) ≤ 2*(t:ℝ) ∧ 2*(t:ℝ) ≤ 2-0 by
      exact⟨by linarith,by linarith [t.2.2]⟩)]
     change(H (pr (1-0),⟨δ (pr (2*(t:ℝ)-(1-0))),_⟩)).1=δ ⟨2*(t:ℝ)-1,_⟩
     have h1:pr (1-0)=1:=by rw[sub_zero];exact mH zero_le_one le_rfl
     rw[h1,tV];change δ (pr (2*(t:ℝ)-(1-0)))=_
     congr 1;rw[sub_zero];exact mH (by linarith) (by linarith [t.2.2])
   map_one_left:=fun t=>by
    change G (1,t)=((Path.refl x).trans (cPath hV gA)) t
    rw[Path.trans_apply];split_ifs with fL
    ·rw[hG 1 (1,t) (show 1-(1:ℝ) ≤ 2*(t:ℝ) ∧ 2*(t:ℝ) ≤ 2-1 by
      exact⟨by linarith [t.2.1],by linarith⟩)]
     change(H (pr (1-1),_)).1=x
     have h0:pr (1-1)=0:=by rw[sub_self];exact mH le_rfl zero_le_one
     rw[h0,xQ]
    ·rw[hG 2 (1,t) (show 2-(1:ℝ) ≤ 2*(t:ℝ) by linarith)]
     change(H (pr (2*(t:ℝ)-1),⟨δ 1,_⟩)).1=(H (⟨2*(t:ℝ)-1,_⟩,gA)).1
     exact congrArg bl (congrArg H (dq
      (mH (by linarith) (by linarith [t.2.2])) (bk δ.target)))
   prop':=fun r t ht=>by
    rcases ht with rfl|rfl
    ·change G (r,0)=((cPath hV gl).trans δ) 0
     rw[hG 0 (r,0) (show 2*(0:ℝ) ≤ 1-(r:ℝ) by linarith [r.2.2])]
     change(H (pr (2*0),_)).1=((cPath hV gl).trans δ) 0
     have h0:pr (2*0)=0:=by rw[mul_zero];exact mH le_rfl zero_le_one
     rw[h0,xQ,Path.source]
    ·change G (r,1)=((cPath hV gl).trans δ) 1
     rw[hG 2 (r,1) (show 2-(r:ℝ) ≤ 2*1 by linarith [r.2.1])]
     change(H (pr (2*1-1),⟨δ 1,_⟩)).1=((cPath hV gl).trans δ) 1
     have h1:pr (2*1-1)=1:=by
      rw[show(2:ℝ)*1-1=1 by norm_num];exact mH zero_le_one le_rfl
     rw[h1,tV];change δ 1=_;rw[δ.target,Path.target]}⟩
 exact(d8 tN).trans (d8 ⟨Path.Homotopy.reflTrans (cPath hV gA)⟩)
noncomputable def cSh {X:Type v} [TS X] {V:Set X} {x:X}
  (hV:IsContrPt V x) (u:↥V):Path.Homotopic.Quotient x u.1:=
 (pMk (cPath hV ⟨x,hV.choose⟩)).symm.trans (pMk (cPath hV u))
lemma pathQuot_trans_refl {X:Type v} [TS X] {a b:X}
  (p:Path.Homotopic.Quotient a b):p.trans (pMk (Path.refl b))=p:=
 Path.Homotopic.Quotient.trans_refl p
lemma pathQuot_refl_trans {X:Type v} [TS X] {a b:X}
  (p:Path.Homotopic.Quotient a b):(pMk (Path.refl a)).trans p=p:=
 Path.Homotopic.Quotient.refl_trans p
lemma cSh_self {X:Type v} [TS X] {V:Set X} {x:X} (hV:IsContrPt V x) :
  cSh hV ⟨x,hV.choose⟩=pMk (Path.refl x):=
 Path.Homotopic.Quotient.symm_trans (pMk (cPath hV ⟨x,hV.choose⟩))
lemma cSh_trans {X:Type v} [TS X] {V:Set X} {x:X} (hV:IsContrPt V x)
  (gl gA:↥V) (δ:Path gl.1 gA.1) (hδ:∀t,δ t ∈ V) :
  (cSh hV gl).trans (pMk δ)=cSh hV gA:=
 (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _ (cPath_trans hV gl gA δ hδ))
lemma pathQuot_trans_symm {X:Type v} [TS X] {a b c:X}
  (p:Path.Homotopic.Quotient a b) (q:Path.Homotopic.Quotient b c) :
  (p.trans q).trans q.symm=p:=
 (Path.Homotopic.Quotient.trans_assoc p q q.symm).trans
  ((congrArg _ (Path.Homotopic.Quotient.trans_symm q)).trans (Path.Homotopic.Quotient.trans_refl p))
lemma pathQuot_trans_symm' {X:Type v} [TS X] {a b c:X}
  (p:Path.Homotopic.Quotient a b) (q:Path.Homotopic.Quotient c b) :
  (p.trans q.symm).trans q=p:=
 (Path.Homotopic.Quotient.trans_assoc p q.symm q).trans
  ((congrArg _ (Path.Homotopic.Quotient.symm_trans q)).trans (Path.Homotopic.Quotient.trans_refl p))
lemma pathConnected_of_locContr {X:Type v} [TS X] [ConnectedSpace X] (dM:X)
  (je:∀ (x:X) (U:Set X),IsOpen U → x ∈ U → ∃V,IsOpen V ∧ V ⊆ U ∧ IsContrPt V x) :
  PathConnectedSpace X:=by
 let S:Set X:={x|Joined dM x}
 have AE:IsOpen S:=isOpen_iff_forall_mem_open.mpr fun x hx=>by
  obtain⟨V,jR,_,hV⟩:=je x Set.univ isOpen_univ trivial
  exact⟨V,fun y hy=>hx.trans ⟨cPath hV ⟨y,hy⟩⟩,jR,hV.choose⟩
 have AF:IsOpen Sᶜ:=isOpen_iff_forall_mem_open.mpr fun x hx=>by
  obtain⟨V,jR,_,hV⟩:=je x Set.univ isOpen_univ trivial
  exact⟨V,fun y hy oP=>hx (oP.trans ⟨(cPath hV ⟨y,hy⟩).symm⟩),jR,hV.choose⟩
 have gd:∀a:X,Joined dM a:=fun a=>by
  have Ep:S=Set.univ:=IsClopen.eq_univ ⟨isOpen_compl_iff.mp AF,AE⟩ ⟨dM,Joined.refl dM⟩
  have ha:a ∈ S:=Ep.symm ▸ Set.mem_univ a;exact ha
 exact{nonempty:=⟨dM⟩,joined:=fun a b=>(gd a).symm.trans (gd b)}
def UCov {X:Type v} [TS X] (dM:X):Type v:=Σ x:X,Path.Homotopic.Quotient dM x
def uSheet {X:Type v} [TS X] {dM x:X} {V:Set X}
  (hV:IsContrPt V x) (c:Path.Homotopic.Quotient dM x):Set (UCov dM):=
 {y|∃h:y.1 ∈ V,y.2=c.trans (cSh hV ⟨y.1,h⟩)}
instance instTopUCov {X:Type v} [TS X] (dM:X):TS (UCov dM):=
 TopologicalSpace.generateFrom
  {S|∃ (V:Set X) (_:IsOpen V) (x:X) (hV:IsContrPt V x)
   (c:Path.Homotopic.Quotient dM x),S=uSheet hV c}
lemma uSheet_self {X:Type v} [TS X] {dM x:X} {V:Set X}
  (hV:IsContrPt V x) (c:Path.Homotopic.Quotient dM x) :
  (⟨x,c⟩:UCov dM) ∈ uSheet hV c:=
 ⟨hV.choose,by rw[cSh_self,pathQuot_trans_refl]⟩
lemma uSheet_sub {X:Type v} [TS X] {dM x:X} {V W:Set X}
  (hV:IsContrPt V x) (c:Path.Homotopic.Quotient dM x) {y:UCov dM}
  (hy:y ∈ uSheet hV c) (rq:W ⊆ V) (hW:IsContrPt W y.1) :
  uSheet hW y.2 ⊆ uSheet hV c:=by
 rintro z ⟨AH,wf⟩
 rcases hy with⟨Ar,xF⟩
 refine⟨rq AH,?_⟩
 rw[wf,xF,Path.Homotopic.Quotient.trans_assoc];congr 1
 let δ:Path y.1 z.1:=(cPath hW ⟨y.1,hW.choose⟩).symm.trans (cPath hW ⟨z.1,AH⟩)
 have hδ:∀t,δ t ∈ V:=fun t=>by
  rw[Path.trans_apply];split_ifs
  ·exact rq (hW.choose_spec.choose _).2
  ·exact rq (hW.choose_spec.choose _).2
 exact cSh_trans hV ⟨y.1,Ar⟩ ⟨z.1,rq AH⟩ δ hδ
lemma uSheet_disj {X:Type v} [TS X] {dM x:X} {V:Set X}
  (hV:IsContrPt V x) {j4 j5:Path.Homotopic.Quotient dM x} (fB:j4 ≠ j5) :
  Disjoint (uSheet hV j4) (uSheet hV j5):=
 cX.mpr fun y ⟨h1,nV⟩ ⟨_,oC⟩=>fB (by
  have h:=nV.symm.trans oC
  simpa[pathQuot_trans_symm] using congrArg (fun q=>q.trans (cSh hV ⟨y.1,h1⟩).symm) h)
lemma ucov_isOpen_iff {X:Type v} [TS X] (dM:X)
  (je:∀ (x:X) (U:Set X),IsOpen U → x ∈ U → ∃V,IsOpen V ∧ V ⊆ U ∧ IsContrPt V x)
  (S:Set (UCov dM)) :
  IsOpen S ↔
   ∀y ∈ S,∃ (V:Set X),IsOpen V ∧ ∃hV:IsContrPt V y.1,uSheet hV y.2 ⊆ S:=by
 constructor
 ·intro hS;induction hS with
  | basic S Er=>
   rcases Er with⟨V,jR,x,hV,c,rfl⟩
   intro y hy;obtain⟨W,x9,rq,hW⟩:=je y.1 V jR hy.1;exact⟨W,x9,hW,uSheet_sub hV c hy rq hW⟩
  | univ=>
   intro y _;obtain⟨V,jR,_,hV⟩:=je y.1 Set.univ isOpen_univ trivial;exact⟨V,jR,hV,Set.subset_univ _⟩
  | inter eO fw _ _ xc xd=>
   intro y ⟨h1,h2⟩;obtain⟨AI,tZ,pZ,iY⟩:=xc y h1;obtain⟨AJ,u4,q3,iZ⟩:=xd y h2
   obtain⟨W,x9,rq,hW⟩:=je y.1 (AI ∩ AJ) (tZ.inter u4) ⟨pZ.choose,q3.choose⟩
   exact⟨W,x9,hW,Set.subset_inter
    ((uSheet_sub pZ y.2 (uSheet_self pZ y.2) (rq.trans Set.inter_subset_left) hW).trans iY)
    ((uSheet_sub q3 y.2 (uSheet_self q3 y.2) (rq.trans cZ) hW).trans iZ)⟩
  | sUnion 𝒜 _ ih=>
   intro y ⟨T,hT,Es⟩;obtain⟨V,jR,hV,hs⟩:=ih T hT y Es
   exact⟨V,jR,hV,hs.trans (Set.subset_sUnion_of_mem hT)⟩
 ·intro h;have ez:S = ⋃ (y:↥S),uSheet (d5 (d6 (h y.1 y.2)).2)
    y.1.2:=Set.ext fun z=>by
   simp only[cM,Subtype.exists]
   exact⟨fun hz=>⟨z,hz,uSheet_self _ z.2⟩,fun ⟨y,hy,hz⟩=>(d6 (d6 (h y hy)).2) hz⟩
  rw[ez];refine isOpen_iUnion fun y=>TopologicalSpace.isOpen_generateFrom_of_mem ?_
  exact⟨_,(d6 (h y.1 y.2)).1,y.1.1,_,y.1.2,rfl⟩
lemma ucov_props {X:Type v} [TS X] [T2Space X] [ConnectedSpace X] (dM:X)
  (je:∀ (x:X) (U:Set X),IsOpen U → x ∈ U → ∃V,IsOpen V ∧ V ⊆ U ∧ IsContrPt V x) :
  let dU:UCov dM:=⟨dM,pMk (Path.refl dM)⟩;let q:UCov dM → X:=Sigma.fst
  T2Space (UCov dM) ∧ IsCoveringMap q ∧ PathConnectedSpace (UCov dM) ∧
   (∀α:Path dU dU,α.Homotopic (Path.refl dU)) ∧
   (∀x:X,Nonempty (FundamentalGroup X dM ≃ {y:UCov dM // q y=x})) ∧
   (∀k:ℕ,Nonempty
    (HomotopyGroup.Pi (k+2) (UCov dM) dU ≃* HomotopyGroup.Pi (k+2) X dM)):=by
 let dU:UCov dM:=⟨dM,pMk (Path.refl dM)⟩;let q:UCov dM → X:=Sigma.fst
 have jS:∀ {V:Set X} (jR:IsOpen V) {x:X} (hV:IsContrPt V x)
   (c:Path.Homotopic.Quotient dM x),IsOpen (uSheet hV c):=fun {V} jR {x} hV c=>
  TopologicalSpace.isOpen_generateFrom_of_mem
   (show ∃ (V':Set X) (_:IsOpen V') (x':X) (Et:IsContrPt V' x')
    (c':Path.Homotopic.Quotient dM x'),uSheet hV c=uSheet Et c' from
    ⟨V,jR,x,hV,c,rfl⟩)
 have ox:Continuous q:=continuous_def.mpr fun U s8=>
  (ucov_isOpen_iff dM je _).mpr fun y hy=>by
   obtain⟨V,jR,sl,hV⟩:=je y.1 U s8 hy;exact⟨V,jR,hV,fun z hz=>sl hz.1⟩
 have Eu:T2Space (UCov dM):=⟨fun fz fY fB=>by
  by_cases h1:fz.1=fY.1
  ·rcases fz with⟨x,j4⟩;rcases fY with⟨Ev,j5⟩
   dsimp only at h1;subst h1;have hc:j4 ≠ j5:=fun e=>fB (e ▸ rfl)
   obtain⟨V,jR,_,hV⟩:=je x Set.univ isOpen_univ trivial
   exact⟨uSheet hV j4,uSheet hV j5,jS jR hV j4,jS jR hV j5,
    uSheet_self hV j4,uSheet_self hV j5,uSheet_disj hV hc⟩
  ·obtain⟨AK,AL,xe,xf,m9,oI,hd⟩:=t2_separation h1
   exact⟨q ⁻¹' AK,q ⁻¹' AL,xe.preimage ox,xf.preimage ox,m9,oI,hd.preimage q⟩⟩
 have eP:IsCoveringMap q:=fun x=>by
  obtain⟨V,jR,_,hV⟩:=je x Set.univ isOpen_univ trivial;let F:=q ⁻¹' ({x}:Set X)
  have xg:DiscreteTopology ↥F:=discreteTopology_iff_isOpen_singleton.mpr fun ⟨y,hy⟩=>
   isOpen_induced_iff.mpr (by
    have vo:y.1=x:=hy;let c:Path.Homotopic.Quotient dM x:=vo ▸ y.2
    have oM:y=⟨x,c⟩:=by rcases y with⟨_,_⟩;dsimp only at vo;subst vo;rfl
    refine⟨uSheet hV c,jS jR hV c,Set.ext fun ⟨z,hz⟩=> ?_⟩
    have wU:z.1=x:=hz
    rcases z with⟨z',d⟩;dsimp only at wU;subst wU
    simp only[cR,cT,oM]
    refine⟨fun ⟨_,hd⟩=> ?_,fun he=> ?_⟩
    ·rw[cSh_self,pathQuot_trans_refl] at hd;exact bk (hd ▸ rfl)
    ·have Ew:d=c:=eq_of_heq (Sigma.mk.inj (congrArg bl he)).2
     exact Ew ▸ uSheet_self hV c)
  let toF:↥(q ⁻¹' V) → ↥V × ↥F:=fun y=>(⟨y.1.1,y.2⟩,⟨⟨x,y.1.2.trans (cSh hV ⟨y.1.1,y.2⟩).symm⟩,rfl⟩)
  let q4:↥V × ↥F → ↥(q ⁻¹' V):=fun p=>
   have Ex:p.2.1.1=x:=p.2.2
   ⟨⟨p.1.1,(Ex ▸ p.2.1.2:Path.Homotopic.Quotient dM x).trans (cSh hV p.1)⟩,p.1.2⟩
  have Ez:cG q4 toF:=fun y=>
   bk (Sigma.ext rfl (heq_of_eq (pathQuot_trans_symm' y.1.2 (cSh hV ⟨y.1.1,y.2⟩))))
  have Bn:cH q4 toF:=fun ⟨v,⟨f,hf⟩⟩=>by
   have m6:f.1=x:=hf;rcases f with⟨x',c⟩;dsimp only at m6;subst m6
   exact dq rfl (bk (Sigma.ext rfl (heq_of_eq (pathQuot_trans_symm c (cSh hV v)))))
  have xh:Continuous toF:=bn
   (bm (ox.comp cV) _)
   (continuous_def.mpr fun S _=>isOpen_induced_iff.mpr (by
    refine⟨⋃ f:↥S,
     let m6:f.1.1.1=x:=f.1.2
     uSheet hV (m6 ▸ f.1.1.2),
     isOpen_iUnion fun _=>jS jR hV _,Set.ext fun y=> ?_⟩
    simp only[cR,cM,Subtype.exists];constructor
    ·rintro⟨f,EA,qU,⟨_,EB⟩⟩
     have m6:f.1=x:=EA;rcases f with⟨x',c⟩;dsimp only at m6;subst m6
     convert qU using 1;apply bk
     change(⟨x',y.1.2.trans (cSh hV ⟨y.1.1,y.2⟩).symm⟩:UCov dM)=⟨x',c⟩
     have AM:y.1.2=c.trans (cSh hV ⟨y.1.1,y.2⟩):=EB;rw[AM,pathQuot_trans_symm]
    ·intro EC
     exact⟨(toF y).2.1,rfl,EC,y.2,(pathQuot_trans_symm' y.1.2 (cSh hV ⟨y.1.1,y.2⟩)).symm⟩))
  have u5:Continuous q4:=by
   have AN:∀c:Path.Homotopic.Quotient dM x,@Continuous ↥V (UCov dM) _ (instTopUCov dM)
      (fun v:↥V=>(⟨v.1,c.trans (cSh hV v)⟩:UCov dM)):=fun c=>
    continuous_def.mpr fun S AE=>isOpen_iff_forall_mem_open.mpr fun v hv=>by
     obtain⟨W,x9,hW,ED⟩:=(ucov_isOpen_iff dM je S).mp AE _ hv
     obtain⟨W',AO,q5,u6⟩:=je v.1 (V ∩ W) (jR.inter x9) ⟨v.2,hW.choose⟩
     refine⟨(bl:↥V → X) ⁻¹' W',fun u hu=>ED ?_,AO.preimage cV,u6.choose⟩
     have vR:(⟨u.1,c.trans (cSh hV u)⟩:UCov dM) ∈
       uSheet u6 (c.trans (cSh hV v)):=by
      refine⟨hu,?_⟩
      rw[Path.Homotopic.Quotient.trans_assoc]
      let δ:Path v.1 u.1:=(cPath u6 ⟨v.1,u6.choose⟩).symm.trans (cPath u6 ⟨u.1,hu⟩)
      exact congrArg (c.trans ·) (cSh_trans hV v u δ fun t=>by
       rw[Path.trans_apply];split_ifs <;> exact(q5 (u6.choose_spec.choose _).2).1).symm
     exact uSheet_sub hW _ (uSheet_self hW _) (q5.trans cZ) u6 vR
   rw[continuous_iff_continuousAt];rintro⟨v,⟨f,hf⟩⟩
   have m6:f.1=x:=hf;rcases f with⟨x',c⟩;dsimp only at m6;subst m6
   have xi:IsOpen ((Set.univ:Set ↥V) ×ˢ ({⟨⟨x',c⟩,rfl⟩}:Set ↥F)):=
    isOpen_univ.prod (isOpen_discrete _)
   have AP:ContinuousOn q4 ((Set.univ:Set ↥V) ×ˢ ({⟨⟨x',c⟩,rfl⟩}:Set ↥F)):=
    (bm ((AN c).comp cF)
     fun p=>p.1.2).continuousOn.congr fun ⟨u,f⟩ ⟨_,hf⟩=>by
      simp only[cT] at hf;cases hf;rfl
   exact AP.continuousAt (xi.mem_nhds ⟨trivial,rfl⟩)
  exact⟨xg,V,hV.choose,jR,jR.preimage ox,⟨⟨toF,q4,Ez,Bn⟩,xh,u5⟩,fun _=>rfl⟩
 have sn:∀ {x:X} (γ:Path dM x),
   ∃Γ : @Path (UCov dM) (instTopUCov dM) dU (⟨x,pMk γ⟩:UCov dM),
    ∀t,q (Γ.toFun t)=γ t:=fun {x} γ=>by
  let ko:∀s:UI,Path dM (γ s):=fun s=>
   {toFun:=fun u=>γ ⟨(s:ℝ)*(u:ℝ),mul_nonneg s.2.1 u.2.1,
     mul_le_one₀ s.2.2 u.2.1 u.2.2⟩
    continuous_toFun:=γ.continuous.comp (bm (cK.mul cV) _)
    source':=(congrArg γ (bk (mul_zero _))).trans γ.source
    target':=congrArg γ (bk (mul_one _))}
  let seg:∀fA eY:UI,Path (γ fA) (γ eY):=fun fA eY=>
   {toFun:=fun u=>γ ⟨(1-(u:ℝ))*(fA:ℝ)+(u:ℝ)*(eY:ℝ),
     add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) fA.2.1) (mul_nonneg u.2.1 eY.2.1),
     by nlinarith [u.2.1,u.2.2,fA.2.2,eY.2.2]⟩
    continuous_toFun:=γ.continuous.comp (bm (((cK.sub cV).mul cK).add (cV.mul cK)) _)
    source':=by simp
    target':=by simp}
  have oe:∀fA eY:UI,
    (pMk (ko fA)).trans (pMk (seg fA eY))=pMk (ko eY):=
   fun fA eY=>by
    let mid:UI → ℝ:=fun r=>(1-(r:ℝ))*(fA:ℝ)+(r:ℝ)*((eY:ℝ) / 2)
    let Fb:Bool → Set (UI × UI):=fun b=>
     if b then {p|(p.2:ℝ) ≤ 1 / 2} else {p|(1 / 2:ℝ) ≤ (p.2:ℝ)}
    let pr:=d3 (0:ℝ) 1 zero_le_one
    have cm:Continuous fun p:UI × UI=>mid p.1:=((cK.sub (cV.comp cF)).mul
      cK).add ((cV.comp cF).mul cK)
    have cu:Continuous fun p:UI × UI=>(p.2:ℝ):=cV.comp cN
    let gb:Bool → C(UI × UI,X):=fun b=>
     if b then
      γ.toContinuousMap.comp ⟨fun p=>pr (2*(p.2:ℝ)*mid p.1),
       continuous_projIcc.comp ((cK.mul cu).mul cm)⟩
     else
      γ.toContinuousMap.comp
       ⟨fun p=>pr ((2-2*(p.2:ℝ))*mid p.1+(2*(p.2:ℝ)-1)*(eY:ℝ)),
       continuous_projIcc.comp (((cK.sub (cK.mul cu)).mul cm).add (((cK.mul cu).sub cK).mul cK))⟩
    obtain⟨G,hG⟩:=paste_fin (F:=Fb)
     (fun b=>by
      cases b
      ·exact isClosed_le cK cu
      ·exact isClosed_le cu cK)
     (fun p=>if h:(p.2:ℝ) ≤ 1 / 2 then ⟨true,h⟩ else ⟨false,le_of_not_ge h⟩)
     gb fun fe fs p h1 h2=>by
      cases fe <;> cases fs
      ·rfl
      ·have hu:(p.2:ℝ)=1 / 2:=le_antisymm h2 h1;change γ (pr _)=γ (pr _);congr 2;rw[hu];ring
      ·have hu:(p.2:ℝ)=1 / 2:=le_antisymm h1 h2;change γ (pr _)=γ (pr _);congr 2;rw[hu];ring
      ·rfl
    exact d8 ⟨{
      toContinuousMap:=G
      map_zero_left:=fun u=>by
       change G (0,u)=((ko fA).trans (seg fA eY)) u
       rw[Path.trans_apply];split_ifs with fL
       ·rw[hG true (0,u) fL];change γ (pr _)=γ ⟨(fA:ℝ)*(2*(u:ℝ)),_⟩
        have lg:mid 0=(fA:ℝ):=by simp[mid]
        rw[lg,show 2*(u:ℝ)*(fA:ℝ)=(fA:ℝ)*(2*(u:ℝ)) by ring];congr 1;exact d4 zero_le_one
         ⟨by nlinarith [fA.2.1,u.2.1],by nlinarith [fA.2.2,u.2.1]⟩
       ·rw[hG false (0,u) (le_of_not_ge fL)];change γ (pr _)=γ ⟨(1-(2*(u:ℝ)-1))*(fA:ℝ)+_,_⟩
        have lg:mid 0=(fA:ℝ):=by simp[mid]
        rw[lg,show(2-2*(u:ℝ))=1-(2*(u:ℝ)-1) by ring];congr 1;exact d4 zero_le_one
         ⟨by nlinarith [fA.2.1,eY.2.1,u.2.2],by nlinarith [fA.2.2,eY.2.2,u.2.2]⟩
      map_one_left:=fun u=>by
       have rV:mid 1=(eY:ℝ) / 2:=by simp[mid]
       have gd:(eY:ℝ)*(u:ℝ) ∈ Set.Icc (0:ℝ) 1:=
        ⟨mul_nonneg eY.2.1 u.2.1,mul_le_one₀ eY.2.2 u.2.1 u.2.2⟩
       by_cases fL:(u:ℝ) ≤ 1 / 2
       ·change G (1,u)=ko eY u;rw[hG true (1,u) fL];change γ (pr _)=γ ⟨(eY:ℝ)*(u:ℝ),_⟩
        rw[rV,show 2*(u:ℝ)*((eY:ℝ) / 2)=(eY:ℝ)*(u:ℝ) by ring];congr 1;exact d4 zero_le_one gd
       ·change G (1,u)=ko eY u;rw[hG false (1,u) (le_of_not_ge fL)]
        change γ (pr _)=γ ⟨(eY:ℝ)*(u:ℝ),_⟩
        rw[rV,show(2-2*(u:ℝ))*((eY:ℝ) / 2)+(2*(u:ℝ)-1)*(eY:ℝ) =
         (eY:ℝ)*(u:ℝ) by ring]
        congr 1;exact d4 zero_le_one gd
      prop':=fun r u hu=>by
       rcases hu with rfl|rfl
       ·change G (r,0)=((ko fA).trans (seg fA eY)) 0
        rw[hG true (r,0) (by show(0:ℝ) ≤ 1 / 2;norm_num),Path.source];change γ (pr (2*0*mid r))=dM
        have h0:pr (2*0*mid r)=0:=by
         simp[pr]
        rw[h0,γ.source]
       ·change G (r,1)=((ko fA).trans (seg fA eY)) 1
        rw[hG false (r,1) (by show(1 / 2:ℝ) ≤ 1;norm_num),Path.target]
        change γ (pr ((2-2*1)*mid r+(2*1-1)*(eY:ℝ)))=γ eY
        congr 1;rw[show(2-2*(1:ℝ))*mid r+(2*1-1)*(eY:ℝ)=(eY:ℝ) by
         ring]
        exact d4 zero_le_one eY.2}⟩
  let Γf:UI → UCov dM:=fun s=>⟨γ s,⟦ko s⟧⟩
  have AQ:Continuous Γf:=by
   rw[continuous_iff_continuousAt];intro kp
   refine Filter.tendsto_def.mpr fun S hS=> ?_
   rcases mem_nhds_iff.mp hS with⟨l1,q6,u7,u8⟩
   obtain⟨V,jR,hV,EE⟩:=(ucov_isOpen_iff dM je l1).mp u7 _ u8
   rcases Metric.mem_nhds_iff.mp (γ.continuous.continuousAt (jR.mem_nhds hV.choose)) with
    ⟨δ,hδ,ls⟩
   refine Filter.mem_of_superset (Metric.ball_mem_nhds kp hδ) fun s hs=>q6 (EE ?_)
   have xj:∀u:UI,seg kp s u ∈ V:=fun u=>ls (by
    change |(1-(u:ℝ))*(kp:ℝ)+(u:ℝ)*(s:ℝ)-(kp:ℝ)| < δ
    rw[show(1-(u:ℝ))*(kp:ℝ)+(u:ℝ)*(s:ℝ)-(kp:ℝ) =
     (u:ℝ)*((s:ℝ)-(kp:ℝ)) by ring,abs_mul,abs_of_nonneg u.2.1]
    have en : |(s:ℝ)-(kp:ℝ)| < δ:=hs
    exact(mul_le_of_le_one_left (abs_nonneg _) u.2.2).trans_lt en)
   refine⟨ls hs,?_⟩
   change pMk (ko s)=(pMk (ko kp)).trans (cSh hV ⟨γ s,_⟩)
   rw[←oe kp s,←cSh_trans hV ⟨γ kp,hV.choose⟩ ⟨γ s,ls hs⟩ (seg kp s) xj,
    cSh_self,pathQuot_refl_trans]
  refine⟨
      {toFun:=Γf,continuous_toFun:=AQ,
       source':=by
        have h0:∀ (a:X) (p:Path dM a) (ha:a=dM),
          (∀u,p u=dM) → (⟨a,pMk p⟩:UCov dM)=dU:=by
         intro a p ha hp;subst ha
         exact Sigma.ext rfl (heq_of_eq (congrArg pMk (Path.ext (funext hp))))
        exact h0 (γ 0) (ko 0) γ.source fun u=>(congrArg γ (bk (zero_mul _))).trans γ.source,
       target':=by
        have h1:∀ (a:X) (p:Path dM a) (ha:a=x),
          (∀u,p u=γ u) → (⟨a,pMk p⟩:UCov dM)=⟨x,pMk γ⟩:=by
         intro a p ha hp;subst ha
         exact Sigma.ext rfl (heq_of_eq (congrArg pMk (Path.ext (funext hp))))
        exact h1 (γ 1) (ko 1) γ.target fun u=>congrArg γ (bk (one_mul _))},fun _=>rfl⟩
 have EF:PathConnectedSpace X:=pathConnected_of_locContr dM je
 have xk:PathConnectedSpace (UCov dM):=
  {nonempty:=⟨dU⟩
   joined:=fun a b=>by
    have hj:∀y:UCov dM,Joined dU y:=fun ⟨x,c⟩=>by
     rcases da c with⟨γ,rfl⟩
     obtain⟨Γ,_⟩:=sn γ;exact⟨Γ⟩
    exact(hj a).symm.trans (hj b)}
 have AR:∀α:Path dU dU,α.Homotopic (Path.refl dU):=fun α=>by
  let γ:Path dM dM:=α.map ox;obtain⟨Γ,hΓ⟩:=sn γ
  have ez:(α:UI → UCov dM)=Γ.toFun:=
   eP.eq_of_comp_eq α.continuous Γ.continuous (funext fun t=>(hΓ t).symm) 0
    (α.source.trans Γ.source.symm)
  have h1:(⟨dM,⟦Path.refl dM⟧⟩:UCov dM)=⟨dM,⟦γ⟧⟩:=
   α.target.symm.trans ((congrFun ez 1).trans Γ.target)
  have hγ:γ.Homotopic (Path.refl dM):=d9 (eq_of_heq (Sigma.mk.inj h1).2).symm
  exact(eP.homotopicRel_iff_comp (f₀:=α.toContinuousMap)
   (f₁:=(Path.refl dU).toContinuousMap) (S:={0,1}) ⟨0,Or.inl rfl,α.source⟩).mpr hγ
 have mi:∀x:X,Nonempty (FundamentalGroup X dM ≃ {y:UCov dM // q y=x}):=fun x=>by
  let β:=PathConnectedSpace.somePath dM x
  exact⟨
     {toFun:=fun g=>⟨⟨x,(FundamentalGroup.toPath g).trans (pMk β)⟩,rfl⟩
      invFun:=fun y=>FundamentalGroup.fromPath ((y.2 ▸ y.1.2:Path.Homotopic.Quotient dM x).trans
        (pMk β).symm)
      left_inv:=fun g=>pathQuot_trans_symm (FundamentalGroup.toPath g) (pMk β)
      right_inv:=fun ⟨⟨x',c⟩,EG⟩=>by
       have EH:x' = x:=EG;subst EH
       exact bk (Sigma.ext rfl (heq_of_eq (pathQuot_trans_symm' c (pMk β))))}⟩
 have pv:∀k:ℕ,Nonempty
   (HomotopyGroup.Pi (k+2) (UCov dM) dU ≃* HomotopyGroup.Pi (k+2) X dM):=fun k=>by
  let qM:C(UCov dM,X):=⟨q,ox⟩
  let mp:GenLoop (Fin (k+2)) (UCov dM) dU → GenLoop (Fin (k+2)) X dM:=fun f=>
   ⟨qM.comp f.1,fun u hu=>congrArg q (f.prop u hu)⟩
  let Ψ:HomotopyGroup.Pi (k+2) (UCov dM) dU →* HomotopyGroup.Pi (k+2) X dM:=
   {toFun:=Quotient.lift (fun f=>⟦mp f⟧) fun _ _ ⟨F⟩=>
     d8 ⟨F.compContinuousMap qM⟩
    map_one':=rfl
    map_mul':=fun a b=>by
     rcases da a with⟨fa,rfl⟩
     rcases da b with⟨fb,rfl⟩
     have rV:(· * · : HomotopyGroup.Pi (k+2) (UCov dM) dU → _ → _) ⟦fa⟧ ⟦fb⟧ =
       ⟦GenLoop.transAt 0 fb fa⟧:=HomotopyGroup.mul_spec (i:=(0:Fin (k+2)))
     have ti:(· * · : HomotopyGroup.Pi (k+2) X dM → _ → _) ⟦mp fa⟧ ⟦mp fb⟧ =
       ⟦GenLoop.transAt 0 (mp fb) (mp fa)⟧:=
      HomotopyGroup.mul_spec (i:=(0:Fin (k+2)))
     change Quotient.lift _ _
       ((· * · : HomotopyGroup.Pi (k+2) (UCov dM) dU → _ → _) ⟦fa⟧ ⟦fb⟧) =
      (· * · : HomotopyGroup.Pi (k+2) X dM → _ → _) ⟦mp fa⟧ ⟦mp fb⟧
     rw[rV,ti];refine congrArg Quotient.mk'' (bk (bo fun u=> ?_))
     change q (if _ then _ else _)=if _ then _ else _;split_ifs <;> rfl}
  have tH:Injective Ψ:=fun a b h=>by
   rcases da a with⟨fa,rfl⟩
   rcases da b with⟨fb,rfl⟩
   have qZ:(0:Fin (k+2) → UI) ∈ Cube.boundary (Fin (k+2)):=⟨0,Or.inl rfl⟩
   exact d8 ((eP.homotopicRel_iff_comp (f₀:=fa.1) (f₁:=fb.1)
    ⟨0,qZ,(fa.prop 0 qZ).trans (fb.prop 0 qZ).symm⟩).mpr (d9 h))
  have ei:Surjective Ψ:=fun c=>by
   rcases da c with⟨g,rfl⟩
   let H:C(UI × (Fin (k+1) → UI),X):=
    g.1.comp ⟨fun p=>aG p.1 p.2,cP fun j=>by
     cases j using aF with
     | zero=>exact cF
     | succ a=>exact(cA a).comp cN⟩
   let H':=eP.liftHomotopy H (bp _ dU)
    (fun v=>g.prop (aG 0 v) ⟨0,Or.inl rfl⟩)
   have l3:∀s v,q (H' (s,v))=g (aG s v):=fun s v=>
    congrFun (eP.liftHomotopy_lifts H (bp _ dU) _) (s,v)
   have so:∀s (v:Fin (k+1) → UI),
     v ∈ Cube.boundary (Fin (k+1)) → H' (s,v)=dU:=by
    rintro s v ⟨a,ha⟩
    refine(eP.const_of_comp (H'.continuous.comp (cI.prodMk cK))
     (fun xl xm=> ?_) s 0).trans (eP.liftHomotopy_zero _ _ _ v)
    change q (H' (xl,v))=q (H' (xm,v))
    have nZ:∀t:UI,aG t v ∈ Cube.boundary (Fin (k+2)):=fun _=>⟨a.succ,ha⟩;rw[l3,l3]
    exact(g.prop _ (nZ xl)).trans (g.prop _ (nZ xm)).symm
   have tR:∀v:Fin (k+1) → UI,H' (1,v)=dU:=fun v=>
    (eP.const_of_comp (H'.continuous.comp (cK.prodMk cI))
     (fun k5 o8=>by
      change q (H' (1,k5))=q (H' (1,o8));rw[l3,l3]
      exact(g.prop _ ⟨0,Or.inr rfl⟩).trans (g.prop _ ⟨0,Or.inr rfl⟩).symm)
     v 0).trans (so 1 0 ⟨0,Or.inl rfl⟩)
   let f:GenLoop (Fin (k+2)) (UCov dM) dU:=⟨H'.comp ⟨fun u=>(u 0,u ∘ Fin.succ),
     (cA 0).prodMk (cP fun a=>cA a.succ)⟩,
    fun u ⟨j,hj⟩=>by
     cases j using aF with
     | zero=>
      rcases hj with h0|h1
      ·change H' (u 0,u ∘ Fin.succ)=dU;rw[h0];exact eP.liftHomotopy_zero _ _ _ _
      ·change H' (u 0,u ∘ Fin.succ)=dU;rw[h1];exact tR _
     | succ a=>exact so (u 0) (u ∘ Fin.succ) ⟨a,hj⟩⟩
   refine⟨⟦f⟧,congrArg Quotient.mk'' (bk (bo fun u=> ?_))⟩
   change q (H' (u 0,u ∘ Fin.succ))=g u
   rw[l3];congr 1;funext j;cases j using aF <;> rfl
  exact⟨MulEquiv.ofBijective Ψ ⟨tH,ei⟩⟩
 exact⟨Eu,eP,xk,AR,mi,pv⟩
lemma lift_finite_cw {X Y:Type v} [TS X] [TS Y]
  [CWComplex (Set.univ:Set X)] (kg:CWComplex.Finite (Set.univ:Set X))
  {q:Y → X} (eP:IsCoveringMap q) (m:ℕ)
  (io:∀x:X,Finite {y:Y // q y=x} ∧ dy {y:Y // q y=x}=m)
  (D:ℕ) (hD:∀k,D < k → IsEmpty (cw (Set.univ:Set X) k)) :
  ∃cwY:CWComplex (Set.univ:Set Y),
   @CWComplex.Finite Y _ Set.univ _ (@CWComplex.instRelCWComplex Y _ Set.univ cwY) ∧
   (∀k,D < k → IsEmpty (@cw Y _ Set.univ ∅ (@CWComplex.instRelCWComplex Y _ Set.univ cwY) k)) ∧
   @cwEuler Y _ Set.univ cwY D=(m:ℤ)*cwEuler (Set.univ:Set X) D:=by
 classical
 let iw:=cw (Set.univ:Set X)
 let f2:∀n,iw n → PE (Fin n → ℝ) X:=fun n i=>
  cx (C:=(Set.univ:Set X)) (D:=(∅ : Set X)) n i
 let jt:ℕ → Type v:=fun n=>Σ i:iw n,{y:Y // q y=f2 n i 0}
 let sp:∀n (i:iw n),C(UI × ↥(bO (0:Fin n → ℝ) 1),X):=fun n i=>⟨fun p=>f2 n i ((p.1:ℝ) • p.2.1),
   (cB (C:=(Set.univ:Set X)) n i).comp_continuous
    ((cV.comp cF).smul (cV.comp cN))
    fun p=>by
     have hz : ‖p.2.1‖ ≤ 1:=by
      simpa only[bR,dist_zero_right] using p.2.2
     rw[bR,dist_zero_right,norm_smul,dC p.1.2.1]
     exact(mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans hz⟩
 let jT:∀ (n:ℕ) (j:jt n),C(↥(bO (0:Fin n → ℝ) 1),Y):=fun n ⟨i,y,hy⟩=>
   let H':=eP.liftHomotopy (sp n i) (bp _ y)
    (fun z=>by change f2 n i ((0:ℝ) • z.1)=q y;rw[zero_smul,hy])
   H'.comp ⟨fun z=>(1,z),cK.prodMk cI⟩
 have jW:∀n (j:jt n) (z:↥(bO (0:Fin n → ℝ) 1)),
   q (jT n j z)=f2 n j.1 z.1:=fun n ⟨i,y,hy⟩ z=>
  (congrFun (eP.liftHomotopy_lifts (sp n i) (bp _ y)
   (fun z=>by change f2 n i ((0:ℝ) • z.1)=q y;rw[zero_smul,hy])) (1,z)).trans
   (by show f2 n i ((1:ℝ) • z.1)=f2 n i z.1;rw[one_smul])
 have l4:∀n (i:iw n) (z:↥(bO (0:Fin n → ℝ) 1)) (w:Y),
   q w=f2 n i z.1 → ∃y:{y:Y // q y=f2 n i 0},jT n ⟨i,y⟩ z=w:=by
  intro n i z w hw
  have gf:∀s:UI,(s:ℝ) • z.1 ∈ bO (0:Fin n → ℝ) 1:=
   fun s=>by
    have hz : ‖z.1‖ ≤ 1:=by
     simpa only[bR,dist_zero_right] using z.2
    rw[bR,dist_zero_right,norm_smul,dC s.2.1]
    exact(mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans hz
  let γ:C(UI,X):=⟨fun s=>f2 n i ((1-(s:ℝ)) • z.1),
   (cB (C:=(Set.univ:Set X)) n i).comp_continuous
    ((cK.sub cV).smul cK)
    fun s=>gf (unitInterval.symm s)⟩
  let Γ:=eP.liftPath γ w (by change f2 n i ((1-(0:ℝ)) • z.1)=q w;simp[hw])
  have xn:∀s,q (Γ s)=γ s:=fun s=>congrFun (eP.liftPath_lifts γ w _) s
  let y:{y:Y // q y=f2 n i 0}:=
   ⟨Γ 1,(xn 1).trans (by change f2 n i ((1-(1:ℝ)) • z.1)=_;simp)⟩
  refine⟨y,?_⟩
  let γ':C(UI,X):=⟨fun s=>f2 n i ((s:ℝ) • z.1),
   (cB (C:=(Set.univ:Set X)) n i).comp_continuous (cV.smul cK) gf⟩
  let Γ':=eP.liftPath γ' y.1 (by change f2 n i ((0:ℝ) • z.1)=q y.1;simp[y.2])
  have ez:(fun s=>Γ (unitInterval.symm s))=Γ':=
   eP.eq_of_comp_eq (Γ.continuous.comp unitInterval.continuous_symm) Γ'.continuous
    (funext fun s=>(xn (unitInterval.symm s)).trans
     ((show f2 n i ((1-(1-(s:ℝ))) • z.1)=f2 n i ((s:ℝ) • z.1) by
       rw[sub_sub_cancel]).trans
      (congrFun (eP.liftPath_lifts γ' y.1 _) s).symm))
    0 (by rw[unitInterval.symm_zero];exact(eP.liftPath_zero γ' y.1 _).symm)
  exact(congrFun ez 1).symm.trans
   (by rw[unitInterval.symm_one];exact eP.liftPath_zero γ w _)
 have mF:∀n (i:iw n) (fz fY:{y:Y // q y=f2 n i 0})
   (z:↥(bO (0:Fin n → ℝ) 1)),
   jT n ⟨i,fz⟩ z=jT n ⟨i,fY⟩ z → fz=fY:=by
  intro n i fz fY z he
  have gf:∀s:UI,(s:ℝ) • z.1 ∈ bO (0:Fin n → ℝ) 1:=
   fun s=>by
    have hz : ‖z.1‖ ≤ 1:=by
     simpa only[bR,dist_zero_right] using z.2
    rw[bR,dist_zero_right,norm_smul,dC s.2.1]
    exact(mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans hz
  let γ':C(UI,X):=⟨fun s=>f2 n i ((s:ℝ) • z.1),
   (cB (C:=(Set.univ:Set X)) n i).comp_continuous (cV.smul cK) gf⟩
  let q7:=eP.liftPath γ' fz.1 (by change f2 n i ((0:ℝ) • z.1)=_;simp[fz.2])
  let q8:=eP.liftPath γ' fY.1 (by change f2 n i ((0:ℝ) • z.1)=_;simp[fY.2]);have h1:q7 1=q8 1:=he
  have ib:(q7:UI → Y)=q8:=eP.eq_of_comp_eq q7.continuous q8.continuous
    ((eP.liftPath_lifts γ' fz.1 _).trans (eP.liftPath_lifts γ' fY.1 _).symm) 1 h1
  apply bk
  exact(eP.liftPath_zero γ' fz.1 _).symm.trans ((congrFun ib 0).trans (eP.liftPath_zero γ' fY.1 _))
 let ng:∀n,jt n → PE (Fin n → ℝ) Y:=fun n j=>
  let fn:(Fin n → ℝ) → Y:=fun z=>
   if hz:z ∈ bO 0 1 then jT n j ⟨z,hz⟩ else j.2.1
  have q9:∀ {z} (hz:z ∈ bN (0:Fin n → ℝ) 1),q (fn z)=f2 n j.1 z:=
   fun {z} hz=>by
    dsimp only[fn];rw[dif_pos (bV hz)];exact jW n j ⟨z,bV hz⟩
  have u9:(f2 n j.1).source=bN 0 1:=
   RelCWComplex.source_eq (C:=(Set.univ:Set X)) n j.1
  {toFun:=fn
   invFun:=fun w=>(f2 n j.1).symm (q w)
   source:=bN 0 1
   target:=fn '' bN 0 1
   map_source':=fun z hz=>⟨z,hz,rfl⟩
   map_target':=by
    rintro _ ⟨z,hz,rfl⟩;rw[q9 hz,(f2 n j.1).left_inv (u9.symm ▸ hz)];exact hz
   left_inv':=fun z hz=>by rw[q9 hz,(f2 n j.1).left_inv (u9.symm ▸ hz)]
   right_inv':=by
    rintro _ ⟨z,hz,rfl⟩;rw[q9 hz,(f2 n j.1).left_inv (u9.symm ▸ hz)]}
 have gP:∀n (j:jt n) {z} (hz:z ∈ bO 0 1),
   ng n j z=jT n j ⟨z,hz⟩:=fun n j {z} hz=>dif_pos hz
 have xo:∀ᶠ k in Filter.atTop,IsEmpty (jt k):=
  Filter.eventually_atTop.mpr ⟨D+1,fun k hk=>⟨fun j=>(hD k (by omega)).false j.1⟩⟩
 have nP:∀k,Finite (jt k):=fun k=>by
  have:=kg.finite_cell k;have:∀i:iw k,Finite {y:Y // q y=f2 k i 0}:=fun i=>(io _).1
  infer_instance
 let cwY:CWComplex (Set.univ:Set Y):=CWComplex.mkFinite Set.univ jt ng xo nP
  (fun _ _=>rfl)
  (fun n j=>continuousOn_iff_continuous_domRestrict.mpr
   ((jT n j).continuous.congr fun z=>(gP n j z.2).symm))
  (fun n j=>
   (RelCWComplex.continuousOn_symm (C:=(Set.univ:Set X)) n j.1).comp eP.continuous.continuousOn
    (by
     rintro _ ⟨z,hz,rfl⟩;have AS:=bV hz;change q (ng n j z) ∈ (f2 n j.1).target;rw[gP n j AS,jW]
     exact(f2 n j.1).map_source
      ((RelCWComplex.source_eq (C:=(Set.univ:Set X)) n j.1).symm ▸ hz)))
  (fun ⟨iJ,ie⟩ _ ⟨la,ig⟩ _ fB=>cX.mpr fun _ ⟨ia,j8,nj⟩ ⟨iG,kX,nk⟩=>
   fB (by
    have td:q (ng iJ ie ia)=f2 iJ ie.1 ia:=by
     rw[gP iJ ie (bV j8),jW]
    have zZ:q (ng la ig iG)=f2 la ig.1 iG:=by
     rw[gP la ig (bV kX),jW]
    have ua:f2 iJ ie.1 ia=f2 la ig.1 iG:=td.symm.trans ((nj.trans nk.symm) ▸ zZ)
    have ub:(⟨iJ,ie.1⟩:Σ n,iw n)=⟨la,ig.1⟩:=d7 fun h=>cX.mp
       (RelCWComplex.pairwiseDisjoint' (C:=(Set.univ:Set X)) trivial trivial h)
       ⟨ia,j8,rfl⟩ ⟨iG,kX,ua.symm⟩
    rcases ie with⟨lc,fz⟩;rcases ig with⟨AT,fY⟩
    dsimp only at ub ua;have hn:iJ=la:=congrArg Sigma.fst ub;subst hn
    have hi:lc=AT:=eq_of_heq (Sigma.mk.inj ub).2;subst hi
    have hz:ia=iG:=by
     have hs:=RelCWComplex.source_eq (C:=(Set.univ:Set X)) iJ lc;have:=congrArg (f2 iJ lc).symm ua
     rwa[(f2 iJ lc).left_inv (hs.symm ▸ j8),(f2 iJ lc).left_inv (hs.symm ▸ kX)] at this
    subst hz
    have hl:jT iJ ⟨lc,fz⟩ ⟨ia,bV j8⟩ =
      jT iJ ⟨lc,fY⟩ ⟨ia,bV j8⟩:=by
     rw[←gP iJ ⟨lc,fz⟩ (bV j8),←gP iJ ⟨lc,fY⟩ (bV j8),nj,nk]
    rw[mF iJ lc fz fY _ hl]))
  (fun n j z hz=>by
   have AS:=bW hz;obtain⟨I,hI⟩:=cC (C:=(Set.univ:Set X)) (D:=(∅ : Set X)) n j.1
   have hm:=(hI hz).resolve_left id;simp only[cM] at hm ⊢
   rcases hm with⟨l,EI,i,_,w,hw,oj⟩
   have lP:q (ng n j z)=f2 l i w:=by rw[gP n j AS,jW,oj]
   obtain⟨y,hy⟩:=l4 l i ⟨w,hw⟩ (ng n j z) lP
   exact⟨l,EI,⟨i,y⟩,w,hw,(gP l ⟨i,y⟩ hw).trans hy⟩)
  (Set.ext fun w=>by
   simp only[cM,Set.mem_univ,iff_true]
   have lP:q w ∈ ⋃ (n:ℕ) (i:iw n),f2 n i '' bO 0 1:=
    ((cY _).symm.trans (cz (C:=(Set.univ:Set X)) (D:=(∅ : Set X)))).symm ▸ trivial
   simp only[cM] at lP
   rcases lP with⟨n,i,z,hz,ys⟩
   obtain⟨y,hy⟩:=l4 n i ⟨z,hz⟩ w ys.symm
   exact⟨n,⟨i,y⟩,z,hz,(gP n ⟨i,y⟩ hz).trans hy⟩)
 refine⟨cwY,{eventually_isEmpty_cell:=xo,finite_cell:=nP},
  fun k hk=>⟨fun j=>(hD k hk).false j.1⟩,?_⟩
 dsimp only[cwEuler];rw[aU]
 refine aS rfl fun k _=> ?_
 have uc : @cw Y _ Set.univ ∅
   (@CWComplex.instRelCWComplex Y _ Set.univ cwY) k=jt k:=rfl
 rw[uc];have:=kg.finite_cell k;have mi:∀i:iw k,Finite {y:Y // q y=f2 k i 0}:=fun i=>(io _).1
 have EJ:dy (jt k)=dy (iw k)*m:=by
  have EK:∀i:iw k,Nonempty ({y:Y // q y=f2 k i 0} ≃ Fin m):=fun i=>
   let _:=(io (f2 k i 0)).1
   ⟨Finite.equivFinOfCardEq (io (f2 k i 0)).2⟩
  let ef:∀i:iw k,{y:Y // q y=f2 k i 0} ≃ Fin m:=
   fun i=>Classical.choice (EK i)
  let eqY:jt k ≃ iw k × Fin m:=
   {toFun:=fun ⟨i,y⟩=>(i,ef i y)
    invFun:=fun ⟨i,r⟩=>⟨i,(ef i).symm r⟩
    left_inv:=fun p=>Sigma.ext rfl (heq_of_eq ((ef p.1).symm_apply_apply p.2))
    right_inv:=fun p=>dq rfl ((ef p.1).apply_symm_apply p.2)}
  rw[Nat.card_congr eqY,Nat.card_prod,Nat.card_fin]
 rw[EJ];push_cast;ring
theorem no_imitation_bg.{u'} (G:Type u') [Group G] (sq:Finite G) (xp:Nontrivial G)
  (p:ℕ) (hp:p.Prime) (X:Type v) [TS X] [T2Space X]
  [CWComplex (Set.univ:Set X)] (pA:ConnectedSpace X)
  (kg:RelCWComplex.Finite (Set.univ:Set X)) (dM:X)
  (eG:FundamentalGroup X dM ≃* G)
  (qa:∀k:ℕ,Ss (AdicCompletion (de {(p:ℤ)}) (Additive (HomotopyGroup.Pi (k+2) X dM)))) :
  False:=by
 have je:=cw_locallyContractible kg;let dU:UCov dM:=⟨dM,pMk (Path.refl dM)⟩
 obtain⟨AU,eP,xk,AR,mi,pv⟩:=ucov_props dM je
 rcases Filter.eventually_atTop.mp kg.eventually_isEmpty_cell with⟨D,hD⟩
 have io:∀x:X,
   Finite {y:UCov dM // y.1=x} ∧ dy {y:UCov dM // y.1=x}=dy G:=
  fun x=>by
   obtain⟨ef⟩:=mi x;let eg:G ≃ {y:UCov dM // y.1=x}:=eG.toEquiv.symm.trans ef
   exact⟨Finite.of_equiv G eg,(Nat.card_congr eg).symm⟩
 obtain⟨cwY,nP,EL,C0⟩:=
  lift_finite_cw kg eP (dy G) io D (fun k hk=>hD k (by omega))
 have C1:HasHomolEuler (UCov dM) (@cwEuler (UCov dM) _ Set.univ cwY D):=
  dZ (Homeomorph.Set.univ (UCov dM)) (@k6 (UCov dM) _ AU Set.univ cwY nP D EL)
 have xq:∀d:ℕ,∀a:Additive (HomotopyGroup.Pi (d+2) (UCov dM) dU),∃b,p • b=a:=
  fun d a=>by
   obtain⟨em⟩:=pv d
   let emA:Additive (HomotopyGroup.Pi (d+2) (UCov dM) dU) ≃+
     Additive (HomotopyGroup.Pi (d+2) X dM):=MulEquiv.toAdditive em
   obtain⟨bX,EN⟩:=g1 (qa d) (emA a);exact⟨emA.symm bX,by rw[←map_nsmul,EN,emA.symm_apply_apply]⟩
 obtain⟨⟨e0⟩,pz⟩:=fO hp (isKan_sing (UCov dM))
  (singConst dU 0) (sing_h0 dU) (sing_h1 dU AR)
  (fun d=>sing_spi_pDiv dU d (xq d)) C1.1
 rcases C1.2.2 with⟨D',_,ik⟩
 have C2:(b6 (D' + 1)).sum
   (fun k=>(-1:ℤ) ^ k*(cj ℚ (H ℚ (Sing (UCov dM)) k):ℤ))=1:=by
  rw[euler_sum_extend (D:=0) (Nat.zero_le D') fun k hk=>by
   obtain⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩;exact pz m]
  simp[e0.finrank_eq,Module.finrank_self]
 have kl:(dy G:ℤ)*cwEuler (Set.univ:Set X) D=1:=by linarith
 have AV:dy G=1:=by
  have hu:IsUnit (dy G:ℤ):=⟨⟨(dy G:ℤ),cwEuler (Set.univ:Set X) D,kl,
    (mul_comm (cwEuler (Set.univ:Set X) D) (dy G:ℤ)).trans kl⟩,rfl⟩
  exact Int.isUnit_iff_natAbs_eq.mp hu
 have ur:1 < dy G:=Finite.one_lt_card;omega
end Singular
end MO432889
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432889.main) := by
 rintro⟨G,hG,sq,xp,p,hp,X,xr,AW,AX,pA,kg,dM,⟨eG⟩,qa⟩
 exact @MO432889.no_imitation_bg G hG sq xp p hp X xr AW AX pA kg dM eG qa
