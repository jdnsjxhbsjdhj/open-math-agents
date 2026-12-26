import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
import Mathlib
/-
# An edge-exposure bound near graphs of odd girth at least seven
Credit: @damred for the induced-subgraph two-shore recursion in the merged
parent, @ashnewmanjones for the induced-edge count, @bigdegenenergy
for the zero-loss finite rounding. The local energy identities and the
admissible shore policies below are adapted from the parent, with a new
simultaneous treatment of the edges absent from its odd-girth model.
-/
namespace Annulus128
noncomputable section
open scoped Classical
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.OddSeven (policies oddGraphFacts)
def mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0
def energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
  ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm
theorem sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
  rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
theorem symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
    energy G f g=energy G g f:=by
  unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
  by_cases e:G.Adj x y
  · simp[e,e.symm,mul_comm]
  · have ne:¬G.Adj y x:=fun h=>e h.symm
    simp[e,ne]
theorem linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
    energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
  unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
  by_cases e:G.Adj x y
  · simp[e];ring
  · simp[e]
theorem quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
  energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g:=by
  have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
    calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
         _=_:=by rw[linR,symmetric G h f,symmetric G h g]
  rw[linR,left f,left g,symmetric G g f];ring
theorem monoR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(hf:∀x,0≤ f x)(hg:∀x,g x≤ h x):
  energy G f g≤ energy G f h:=by
  unfold energy;apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
  split_ifs;exact mul_le_mul_of_nonneg_left (hg y) (hf x);rfl
theorem count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
    energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
  have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
    calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
          apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
         _ = _ := by rw[sum_guard,←sum_filter];simp
  unfold energy
  calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
          apply sum_congr rfl;intro x _
          by_cases h:x∈S
          · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
          · simp [mark,h]
       _ = _ :=by rw[sum_guard,Nat.cast_sum]
theorem internal {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
    energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
  rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
theorem no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
    (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
  rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
    apply sum_eq_zero;intro x hx
    apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
  rw[hh];simp
theorem maxbound {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
    (hd:∀x∈C,G.degree x≤ A.card) (hBC:Disjoint B C):
    energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ):=by
  have eq:(fun (_:V)=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
  have z:=monoR G (mark C) (fun x=>mark B x+1*mark C x) (fun _=>1)
    (fun x=>by simp[mark];split_ifs <;> norm_num) (fun x=>by
      by_cases xb:x∈B
      · have xc:x∉C:=fun h=>Finset.disjoint_left.mp hBC xb h;simp[mark,xb,xc]
      · simp[mark,xb];split_ifs <;> norm_num)
  rw[linR,one_mul,eq,count G C univ]at z
  have bd:(∑x∈C,#((univ:Finset V).filter (G.Adj x)))≤ C.card*A.card:=by
    calc _ ≤ ∑_x∈C,A.card:=by
          apply sum_le_sum;intro x hx;rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree];exact hd x hx
         _ = _ :=by simp
  rw[symmetric G (mark B)];exact z.trans (by exact_mod_cast (mul_comm C.card A.card ▸ bd))
def rootedPentagon {V:Type} (G:SimpleGraph V)(a:V):Prop:=
  ∃b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
theorem genuine {V:Type} (G:SimpleGraph V)(tri:G.CliqueFree 3){a b c d e:V}
    (ab:G.Adj a b)(bc:G.Adj b c)(cd:G.Adj c d)(de:G.Adj d e)(ea:G.Adj e a):rootedPentagon G a:=by
  classical
  have tr {u v w:V} (uv:G.Adj u v)(uw:G.Adj u w)(vw:G.Adj v w):False:=
    tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
  have ac:a≠c:=by rintro rfl;exact tr cd ea.symm de
  have ad:a≠d:=by rintro rfl;exact tr ab cd.symm bc
  have bd:b≠d:=by rintro rfl;exact tr ab ea.symm de
  have be:b≠e:=by rintro rfl;exact tr bc de.symm cd
  have ce:c≠e:=by rintro rfl;exact tr ab ea.symm bc
  refine ⟨b,c,d,e,?_,ab,bc,cd,de,ea⟩
  simp [ab.ne,bc.ne,cd.ne,de.ne,ea.symm.ne,ac,ad,bd,be,ce]
def two {V:Type} (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y}

def extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0
theorem sum_extend {V:Type} [Fintype V] [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ): (∑x:V,extend C f x)=∑x:↥C,f x:=by
  calc _ = ∑x:V,if x∈C then extend C f x else 0:=by
          apply sum_congr rfl;intro x _;by_cases hx:x∈C <;> simp[extend,hx]
       _ = ∑x∈C,extend C f x:=sum_guard C _
       _ = ∑x:↥C,f x:=by rw[←sum_coe_sort C (extend C f)];simp[extend]
theorem energy_extend {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f g:(↥C)→ℚ):
    energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g:=by
  have inner (x:↥C):
    (∑y:V,if G.Adj x.val y then f x*extend C g y else 0)=
    ∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0:=by
    let h:(↥C)→ℚ:=fun y=>if (G.induce (C:Set V)).Adj x y then f x*g y else 0
    rw[←sum_extend C h]
    apply sum_congr rfl;intro y _
    by_cases yc:y∈C <;> by_cases adj:G.Adj x.val y <;> simp[extend,h,yc,adj]
  unfold energy
  let row:(↥C)→ℚ:=fun x=>∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0
  change _ = ∑x:↥C, row x
  rw[←sum_extend C row]
  apply sum_congr rfl;intro x _
  by_cases xc:x∈C
  · rw[show extend C f x=f ⟨x,xc⟩ by simp[extend,xc],show extend C row x=row ⟨x,xc⟩ by simp[extend,xc]]
    exact inner ⟨x,xc⟩
  · simp[extend,xc]
theorem all_budget {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ)(a:ℚ)(nf:∀v,0≤ f v)(deg:∀v,(G.degree v:ℚ)≤ a):
    energy G f (fun _=>1)≤ a*∑x:V,f x:=by
  have row (x:V):(∑y:V,if G.Adj x y then f x*(1:ℚ) else 0)=f x*(G.degree x:ℚ):=by
    simp only[mul_one];rw[←sum_filter,sum_const,nsmul_eq_mul,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree,mul_comm]
  unfold energy;rw[mul_sum]
  apply sum_le_sum;intro x _;rw[row,mul_comm (f x)];exact mul_le_mul_of_nonneg_right (deg x) (nf x)
theorem away {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(f:V→ℚ)
    (support:∀x,x∉C→ f x=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y):energy G (mark A) f=0:=by
  unfold energy;apply sum_eq_zero;intro x _;apply sum_eq_zero;intro y _
  by_cases a:x∈A
  · by_cases c:y∈C
    · simp[ac x a y c]
    · simp[support y c]
  · simp[mark,a]
theorem scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G f (fun x=>s*g x)=s*energy G f g:=by
  unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
  by_cases adj:G.Adj x y
  · simp[adj];ring
  · simp[adj]
theorem mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
  energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
  have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
    calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
         _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
  rw[linR,scaleR,left f,left g,symmetric G g f];ring

def halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
  ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L
theorem mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
  obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
theorem add_shore {V:Type} [DecidableEq V] (S C:Finset V)(disj:Disjoint S C)(f:V→ℚ)
    (floor:∀x,0≤ f x)(cap:∀x,f x≤ mark C x):
    ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1:=by
  intro x;have flo:=floor x;have top:=cap x
  by_cases xs:x∈S
  · have xc:x∉C:=fun h=>Finset.disjoint_left.mp disj xs h
    simp[mark,xc] at top;have hx:f x=0:=le_antisymm top flo;simp[mark,xs,hx]
  · by_cases xc:x∈C <;> simp[mark,xc] at top <;> simp[mark,xs,flo] <;> linarith
theorem nzmark {V:Type} [DecidableEq V] (S:Finset V)(x:V):0≤ mark S x:=by by_cases h:x∈S <;> simp[mark,h]
theorem shore_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(disj:Disjoint A C)(f:V→ℚ)
    (lo:∀x,0≤ f x)(hi:∀x,f x≤ mark C x)(n:ℚ)(mass:(A.card:ℚ)+(∑x:V,f x)=n/2):
    halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2):=by
  refine ⟨fun x=>mark A x+f x,add_shore A C disj f lo hi,?_,?_⟩
  · rwa[sum_add_distrib,sum_mark]
  · have q:=quadratic G (mark A) f 1
    simp only[one_mul,one_pow,mul_one]at q;linarith
theorem least_plan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj]{n l₁ l₂ l₃ u k:ℚ}
    (p₁:halfPlan G n l₁)(p₂:halfPlan G n l₂)(p₃:halfPlan G n l₃)
    (k₀:0≤ k)(k₁:0≤1-k)(bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u):halfPlan G n u:=by
  by_cases h:l₁≤ u
  · exact mono_plan p₁ h
  by_cases h₂:l₂≤ u
  · exact mono_plan p₂ h₂
  by_cases h₃:l₃≤ u
  · exact mono_plan p₃ h₃
  have t:min l₁ ((l₂+l₃)/2)>u:=lt_min (by linarith) (by linarith)
  have x:=mul_le_mul_of_nonneg_left (min_le_left l₁ ((l₂+l₃)/2)) k₀
  have y:=mul_le_mul_of_nonneg_left (min_le_right l₁ ((l₂+l₃)/2)) k₁
  exfalso;linarith only[t,x,y,bd]
theorem small_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(d:Disjoint A C)
    (Ia:energy G (mark A) (mark A)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
    (z:V→ℚ)(nz:∀x,0≤ z x)(cap:∀x,z x≤ mark C x)(mass:(∑x:V,z x)=(C.card:ℚ)/2)
    (n k:ℚ)(k0:0≤ k)(k1:k≤1)(ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2):
    halfPlan G n (k^2*(energy G z z/2)):=by
  let v:V→ℚ:=fun x=>k*z x
  have v0 (x:V):0≤ v x:=mul_nonneg k0 (nz x)
  have v1 (x:V):v x≤ mark C x:=(show k*z x≤ z x by simpa only[one_mul] using mul_le_mul_of_nonneg_right k1 (nz x)).trans (cap x)
  have av:=away G A C v (by
    intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
  have pp:=shore_plan G A C d v v0 v1 n (by dsimp[v];rw[←mul_sum,mass];linarith)
  have vv:energy G v v=k^2*energy G z z:=by
    dsimp[v];rw[scaleR,symmetric G (fun x=>k*z x) z,scaleR];ring
  rw[Ia,av,vv]at pp;apply mono_plan pp;ring_nf;rfl
theorem large_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V)
    (Is:energy G (mark S) (mark S)=0)(n:ℚ)(npos:0<n)(big:n/2≤ S.card):halfPlan G n 0:=by
  let k:ℚ:=(n/2)/(S.card:ℚ)
  have sc:0<(S.card:ℚ):=by linarith
  have k0:0≤ k:=div_nonneg (by linarith) sc.le
  have k1:k≤1:=(div_le_one sc).2 big
  refine ⟨fun x=>k*mark S x,fun x=>by by_cases hx:x∈S <;> simp[mark,hx,k0,k1],?_,?_⟩
  · rw[←mul_sum,sum_mark];exact div_mul_cancel₀ _ sc.ne'
  · rw[scaleR,symmetric G (fun x=>k*mark S x) (mark S),scaleR,Is];ring_nf;rfl
theorem complementary {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f:(↥C)→ℚ)
    (box:∀x,0≤ f x ∧ f x≤1)(mass:(∑x:↥C,f x)=(C.card:ℚ)/2):
    ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
       (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
       energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f:=by
  let z:=extend C f
  let w:=extend C (fun x=>1-f x)
  have nz(x:V):0≤ z x:=by dsimp[z,extend];split <;> rename_i h;exact (box _).1;rfl
  have nw(x:V):0≤ w x:=by dsimp[w,extend];split <;> rename_i h;linarith [(box ⟨x,h⟩).2];rfl
  have total(x:V): z x+w x=mark C x:=by by_cases h:x∈C <;> simp[z,w,extend,mark,h]
  have mz:(∑x:V,z x)=(C.card:ℚ)/2:=by dsimp[z];rwa[sum_extend]
  have mw:(∑x:V,w x)=(C.card:ℚ)/2:=by
    dsimp[w];rw[sum_extend C (fun y=>1-f y),sum_sub_distrib,mass];simp;ring
  have eg:energy G z z=energy (G.induce (C:Set V)) f f:=energy_extend G C f f
  by_cases ch:energy G z z≤ energy G w w
  · exact ⟨z,w,nz,nw,total,mz,mw,ch,eg.le⟩
  · have c₂:energy G w w≤ energy G z z:=by linarith
    exact ⟨w,z,nw,nz,fun x=>by rw[add_comm];exact total x,mw,mz,c₂,c₂.trans eg.le⟩

def noShort  {V:Type}(G:SimpleGraph V):Prop:=
 (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
 (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a)
theorem totalEnergy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
  have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
  rw[wu,count]
  have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
    simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
    rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
  exact_mod_cast z

theorem qpos {V : Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (p:V→ℚ)(h:∀x,0≤p x):
    0 ≤ energy G p p := by
  unfold energy;apply sum_nonneg;intro x _; apply sum_nonneg;intro y _;split_ifs
  · exact mul_nonneg (h x) (h y)
  · rfl

theorem purePlan {V : Type} [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj]
   (sh:noShort H) : halfPlan H (Fintype.card V) ((Fintype.card V:ℚ)^2/88) := by
  classical
  let J : SimpleGraph (V×Bool) := H.comap Prod.fst
  have jsh : noShort J := ⟨fun v x y=>sh.1 v.1 x.1 y.1,fun v x y a b=>sh.2 v.1 x.1 y.1 a.1 b.1⟩
  have tri : J.CliqueFree 3 := by
    intro S h
    obtain ⟨a,b,c,ab,ac,bc,_⟩:= SimpleGraph.is3Clique_iff.mp h
    exact jsh.1 a b c ab ac bc
  have no5 (v:V×Bool) : ¬rootedPentagon J v := by
    rintro ⟨b,c,d,e,_,ab,bc,cd,de,ea⟩
    exact jsh.2 v b c d e ab bc cd de ea
  obtain ⟨T,sz,bd⟩ := (oddGraphFacts J J tri no5).1
  let q := mark T
  let p : V→ℚ := fun x=>(q (x,false)+q (x,true))/2
  have qb (x) : 0≤q x ∧ q x≤1 := by dsimp[q,mark];split <;> norm_num
  have pb (x) : 0≤p x ∧ p x≤1 := by dsimp[p];constructor <;> linarith [(qb (x,false)).1,(qb (x,true)).1,(qb (x,false)).2,(qb (x,true)).2]
  have tsz : T.card=Fintype.card V := by simpa [Fintype.card_prod] using sz
  have mass : (∑x:V,p x)=(Fintype.card V:ℚ)/2 := by
    have z := sum_mark T
    rw[Fintype.sum_prod_type] at z
    simp_rw [Fintype.sum_bool] at z
    dsimp[p];simp only[div_eq_mul_inv,←Finset.sum_mul];rw[←tsz];change _=(T.card:ℚ)*(2:ℚ)⁻¹
    rw[←z];congr 1;apply sum_congr rfl;intro x _;dsimp[q];ring
  have sums (x y:V) :
     (if H.Adj x y then p x*p y else 0)*4 =
     ∑i:Bool,∑j:Bool,if J.Adj (x,i) (y,j) then q (x,i)*q (y,j) else 0 := by
    simp only[Fintype.sum_bool,J,SimpleGraph.comap_adj];by_cases h:H.Adj x y <;> simp[h,p] <;> ring
  have eq : energy H p p*4=energy J q q := by
    unfold energy
    simp only [Fintype.sum_prod_type]
    rw[sum_mul];apply sum_congr rfl;intro x _
    rw [sum_mul, sum_comm (s:= (univ:Finset Bool)) (t:=(univ:Finset V))]
    apply sum_congr rfl;intro y _;exact sums x y
  have dbl := internal J T
  change energy J q q = _ at dbl
  have rt : (44+20*Real.sqrt 5)⁻¹ ≤ 1/88 := by
    have sq:(Real.sqrt 5)^2=5:=Real.sq_sqrt (by norm_num)
    have rt:=Real.sqrt_nonneg 5
    have ge:44≤20*Real.sqrt 5:=by
      by_contra! h
      have r:=mul_pos (sub_pos.mpr h) (show 0<44+20*Real.sqrt 5 by positivity)
      nlinarith only[sq,r]
    rw[inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have bd' := bd.trans (mul_le_mul_of_nonneg_right rt (sq_nonneg _))
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at bd'
  refine ⟨p,pb,mass,?_⟩
  have costs : (energy H p p:ℝ)*4 = 2*((J.induce (T:Set (V×Bool))).edgeSet.ncard:ℝ) := by exact_mod_cast eq.trans dbl
  apply (Rat.cast_le (K:=ℝ)).1
  push_cast
  nlinarith only[costs,bd']

end
end Annulus128

namespace Annulus128
def fee (k:ℚ):ℚ := max (1-2*k) (2*k+2*k^2*(1-2*k))
theorem annulusBox0_0 (a k:ℚ)(h₀:(1/8)≤a)(h₁:a≤(5/16))(h₂:0≤k)(h₃:k≤(1/4)): 0≤(88/50-(1-2*k))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(1/8)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-0
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/4)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤311296*X1^2*X3^3+560640*X1^2*X2*X3^2+406848*X1^2*X2^2*X3+117504*X1^2*X2^3+622592*X0*X1*X3^3+698880*X0*X1*X2*X3^2+300096*X0*X1*X2^2*X3+91008*X0*X1*X2^3+311296*X0^2*X3^3+455040*X0^2*X2*X3^2+285648*X0^2*X2^2*X3+88704*X0^2*X2^3:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox0_1 (a k:ℚ)(h₀:(5/16)≤a)(h₁:a≤(1/2))(h₂:0≤k)(h₃:k≤(1/4)): 0≤(88/50-(1-2*k))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(5/16)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(1/2)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-0
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/4)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤311296*X1^2*X3^3+455040*X1^2*X2*X3^2+285648*X1^2*X2^2*X3+88704*X1^2*X2^3+622592*X0*X1*X3^3+1121280*X0*X1*X2*X3^2+842496*X0*X1*X2^2*X3+263808*X0*X1*X2^3+311296*X0^2*X3^3+983040*X0^2*X2*X3^2+949248*X0^2*X2^2*X3+290304*X0^2*X2^3:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox0_2 (a k:ℚ)(h₀:(1/8)≤a)(h₁:a≤(5/16))(h₂:(1/4)≤k)(h₃:k≤(1/2)): 0≤(88/50-(1-2*k))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(1/8)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(1/4)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/2)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤117504*X1^2*X3^3+298176*X1^2*X2*X3^2+343296*X1^2*X2^2*X3+122624*X1^2*X2^3+91008*X0*X1*X3^3+245952*X0*X1*X2*X3^2+590592*X0*X1*X2^2*X3+302848*X0*X1*X2^3+88704*X0^2*X3^3+246576*X0^2*X2*X3^2+376896*X0^2*X2^2*X3+165824*X0^2*X2^3:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox0_3 (a k:ℚ)(h₀:(5/16)≤a)(h₁:a≤(1/2))(h₂:(1/4)≤k)(h₃:k≤(1/2)): 0≤(88/50-(1-2*k))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(5/16)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(1/2)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(1/4)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/2)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤88704*X1^2*X3^3+246576*X1^2*X2*X3^2+376896*X1^2*X2^2*X3+165824*X1^2*X2^3+263808*X0*X1*X3^3+740352*X0*X1*X2*X3^2+916992*X0*X1*X2^2*X3+360448*X0*X1*X2^3+290304*X0^2*X3^3+792576*X0^2*X2*X3^2+669696*X0^2*X2^2*X3+180224*X0^2*X2^3:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem feeestimate0(a k:ℚ)(al:1/8≤a)(ah:a≤1/2)(kl:0≤k)(kh:k≤1/2):0≤(88/50-(1-2*k))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k):=by
  by_cases h_k_1 : k≤(1/4)
  · by_cases h_a_2 : a≤(5/16)
    · apply annulusBox0_0 <;> linarith
    · apply annulusBox0_1 <;> linarith
  · by_cases h_a_2 : a≤(5/16)
    · apply annulusBox0_2 <;> linarith
    · apply annulusBox0_3 <;> linarith
theorem annulusBox1_0 (a k:ℚ)(h₀:(1/8)≤a)(h₁:a≤(5/16))(h₂:0≤k)(h₃:k≤(1/4)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(1/8)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-0
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/4)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤11534336*X1^2*X3^5+41869312*X1^2*X2*X3^4+58512384*X1^2*X2^2*X3^3+39434240*X1^2*X2^3*X3^2+12880896*X1^2*X2^4*X3+1649664*X1^2*X2^5+23068672*X0*X1*X3^5+76980224*X0*X1*X2*X3^4+95290368*X0*X1*X2^2*X3^3+53370880*X0*X1*X2^3*X3^2+12936192*X0*X1*X2^4*X3+995328*X0*X1*X2^5+11534336*X0^2*X3^5+40179712*X0^2*X2*X3^4+53193984*X0^2*X2^2*X3^3+33405440*X0^2*X2^3*X3^2+10020096*X0^2*X2^4*X3+1188864*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_1 (a k:ℚ)(h₀:(5/16)≤a)(h₁:a≤(1/2))(h₂:0≤k)(h₃:k≤(1/4)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(5/16)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(1/2)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-0
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/4)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤11534336*X1^2*X3^5+40179712*X1^2*X2*X3^4+53193984*X1^2*X2^2*X3^3+33405440*X1^2*X2^3*X3^2+10020096*X1^2*X2^4*X3+1188864*X1^2*X2^5+23068672*X0*X1*X3^5+83738624*X0*X1*X2*X3^4+117485568*X0*X1*X2^2*X3^3+80250880*X0*X1*X2^3*X3^2+27144192*X0*X1*X2^4*X3+3760128*X0*X1*X2^5+11534336*X0^2*X3^5+48627712*X0^2*X2*X3^4+80707584*X0^2*X2^2*X3^3+66314240*X0^2*X2^3*X3^2+27088896*X0^2*X2^4*X3+4414464*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_2 (a k:ℚ)(h₀:(1/8)≤a)(h₁:a≤(7/32))(h₂:(1/4)≤k)(h₃:k≤(3/8)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(1/8)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(7/32)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(1/4)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(3/8)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤211156992*X1^2*X3^5+759300096*X1^2*X2*X3^4+1066663936*X1^2*X2^2*X3^3+739786752*X1^2*X2^3*X3^2+259973120*X1^2*X2^4*X3+38809600*X1^2*X2^5+274857984*X0*X1*X3^5+823099392*X0*X1*X2*X3^4+870121472*X0*X1*X2^2*X3^3+381640704*X0*X1*X2^3*X3^2+68976640*X0*X1*X2^4*X3+9420800*X0*X1*X2^5+122683392*X0^2*X3^5+346730496*X0^2*X2*X3^4+329691136*X0^2*X2^2*X3^3+115325952*X0^2*X2^3*X3^2+14059520*X0^2*X2^4*X3+4480000*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_3 (a k:ℚ)(h₀:(7/32)≤a)(h₁:a≤(5/16))(h₂:(1/4)≤k)(h₃:k≤(5/16)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(7/32)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(1/4)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(5/16)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤3925868544*X1^2*X3^5+15362359296*X1^2*X2*X3^4+23547576320*X1^2*X2^2*X3^3+17646465024*X1^2*X2^3*X3^2+6468247552*X1^2*X2^4*X3+932970496*X1^2*X2^5+6908018688*X0*X1*X3^5+26291208192*X0*X1*X2*X3^4+38901514240*X0*X1*X2^2*X3^3+27869134848*X0*X1*X2^3*X3^2+9654370304*X0*X1*X2^4*X3+1303764992*X0*X1*X2^5+4869586944*X0^2*X3^5+20174340096*X0^2*X2*X3^4+33336197120*X0^2*X2^2*X3^3+27581005824*X0^2*X2^3*X3^2+11500797952*X0^2*X2^4*X3+1951338496*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_4 (a k:ℚ)(h₀:(7/32)≤a)(h₁:a≤(5/16))(h₂:(5/16)≤k)(h₃:k≤(3/8)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(7/32)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(5/16)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(3/8)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤932970496*X1^2*X3^5+2861457408*X1^2*X2*X3^4+3219304448*X1^2*X2^2*X3^3+1730912256*X1^2*X2^3*X3^2+583352320*X1^2*X2^4*X3+143360000*X1^2*X2^5+1303764992*X0*X1*X3^5+3383279616*X0*X1*X2*X3^4+2784772096*X0*X1*X2^2*X3^3+909606912*X0*X1*X2^3*X3^2+476119040*X0*X1*X2^4*X3+271974400*X0*X1*X2^5+1951338496*X0^2*X3^5+8012587008*X0^2*X2*X3^4+13628162048*X0^2*X2^2*X3^3+12237766656*X0^2*X2^3*X3^2+5883166720*X0^2*X2^4*X3+1212416000*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_5 (a k:ℚ)(h₀:(1/8)≤a)(h₁:a≤(7/32))(h₂:(3/8)≤k)(h₃:k≤(1/2)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(1/8)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(7/32)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(3/8)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/2)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤38809600*X1^2*X3^5+128122880*X1^2*X2*X3^4+212385792*X1^2*X2^2*X3^3+237469696*X1^2*X2^3*X3^2+155713536*X1^2*X2^4*X3+41418752*X1^2*X2^5+9420800*X0*X1*X3^5+25231360*X0*X1*X2*X3^4+206659584*X0*X1*X2^2*X3^3+517947392*X0*X1*X2^3*X3^2+468713472*X0*X1*X2^4*X3+141819904*X0*X1*X2^5+4480000*X0^2*X3^5+30740480*X0^2*X2*X3^4+182049792*X0^2*X2^2*X3^3+383236096*X0^2*X2^3*X3^2+320372736*X0^2*X2^4*X3+93028352*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_6 (a k:ℚ)(h₀:(7/32)≤a)(h₁:a≤(5/16))(h₂:(3/8)≤k)(h₃:k≤(1/2)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(7/32)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(5/16)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(3/8)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/2)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤4480000*X1^2*X3^5+30740480*X1^2*X2*X3^4+182049792*X1^2*X2^2*X3^3+383236096*X1^2*X2^3*X3^2+320372736*X1^2*X2^4*X3+93028352*X1^2*X2^5+8499200*X0*X1*X3^5+97730560*X0*X1*X2*X3^4+521539584*X0*X1*X2^2*X3^3+1014996992*X0*X1*X2^3*X3^2+812777472*X0*X1*X2^4*X3+230293504*X0*X1*X2^5+37888000*X0^2*X3^5+200622080*X0^2*X2*X3^4+527265792*X0^2*X2^2*X3^3+734519296*X0^2*X2^3*X3^2+499777536*X0^2*X2^4*X3+129892352*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem annulusBox1_7 (a k:ℚ)(h₀:(5/16)≤a)(h₁:a≤(1/2))(h₂:(1/4)≤k)(h₃:k≤(1/2)): 0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k) := by
  let X0:ℚ:=a-(5/16)
  have hX0:0≤X0:=by dsimp[X0];linarith
  let X1:ℚ:=(1/2)-a
  have hX1:0≤X1:=by dsimp[X1];linarith
  let X2:ℚ:=k-(1/4)
  have hX2:0≤X2:=by dsimp[X2];linarith
  let X3:ℚ:=(1/2)-k
  have hX3:0≤X3:=by dsimp[X3];linarith
  have cert:0≤1188864*X1^2*X3^5+1868544*X1^2*X2*X3^4+799232*X1^2*X2^2*X3^3+1865472*X1^2*X2^3*X3^2+2735104*X1^2*X2^4*X3+1014784*X1^2*X2^5+3760128*X0*X1*X3^5+10457088*X0*X1*X2*X3^4+13502464*X0*X1*X2^2*X3^3+13369344*X0*X1*X2^3*X3^2+9003008*X0*X1*X2^4*X3+2490368*X0*X1*X2^5+4414464*X0^2*X3^5+17055744*X0^2*X2*X3^4+26181632*X0^2*X2^2*X3^3+20201472*X0^2*X2^3*X3^2+7880704*X0^2*X2^4*X3+1245184*X0^2*X2^5:=by positivity
  dsimp[X0,X1,X2,X3] at cert
  linear_combination (1/225:ℚ)*cert
theorem feeestimate1(a k:ℚ)(al:1/8≤a)(ah:a≤1/2)(kl:0≤k)(kh:k≤1/2):0≤(88/50-(2*k+2*k^2*(1-2*k)))*(1-k)^2-k^2*(1-2*a)^2-88*a*k*(1/2-a)*(1-2*k)*(1-k):=by
  by_cases h_k_1 : k≤(1/4)
  · by_cases h_a_2 : a≤(5/16)
    · apply annulusBox1_0 <;> linarith
    · apply annulusBox1_1 <;> linarith
  · by_cases h_a_2 : a≤(5/16)
    · by_cases h_k_3 : k≤(3/8)
      · by_cases h_a_4 : a≤(7/32)
        · apply annulusBox1_2 <;> linarith
        · by_cases h_k_5 : k≤(5/16)
          · apply annulusBox1_3 <;> linarith
          · apply annulusBox1_4 <;> linarith
      · by_cases h_a_4 : a≤(7/32)
        · apply annulusBox1_5 <;> linarith
        · apply annulusBox1_6 <;> linarith
    · apply annulusBox1_7 <;> linarith
theorem scalarBound {n a t k:ℚ}(hn:0<n)(hal:n/8≤a)(hah:a≤n/2)(k0:0≤k)(kh:k≤1/2)
  (eq:t*(1-k)=k*(n/2-a)):
  4*t^2/88 + a*t*(1-2*k)+fee k*n^2/88 ≤ n^2/50 := by
  let x:=a/n
  have xl:1/8≤x:=(le_div_iff₀ hn).2 (by linarith)
  have xh:x≤1/2:=(div_le_iff₀ hn).2 (by linarith)
  have cert:0≤(88/50-fee k)*(1-k)^2-k^2*(1-2*x)^2-88*x*k*(1/2-x)*(1-2*k)*(1-k):=by
    rcases le_total (1-2*k) (2*k+2*k^2*(1-2*k)) with h|h
    · simpa only[fee,max_eq_right h] using feeestimate1 x k xl xh k0 kh
    · simpa only[fee,max_eq_left h] using feeestimate0 x k xl xh k0 kh
  have q:0<(1-k)^2:=sq_pos_of_pos (by linarith)
  have z:=mul_nonneg cert (sq_nonneg n)
  have px:x*n=a:=div_mul_cancel₀ _ hn.ne'
  apply le_of_mul_le_mul_right (a:=(1-k)^2) _ q
  calc (4*t^2/88+a*t*(1-2*k)+fee k*n^2/88)*(1-k)^2
      = 4*(t*(1-k))^2/88+a*(t*(1-k))*(1-2*k)*(1-k)+fee k*n^2/88*(1-k)^2 := by ring
    _ = 4*(k*(n/2-a))^2/88+a*(k*(n/2-a))*(1-2*k)*(1-k)+fee k*n^2/88*(1-k)^2 := by rw[eq]
    _ ≤ _ :=by
      rw[←px]
      nlinarith only[z]
end Annulus128

namespace Annulus128
noncomputable section
open scoped Classical
open Finset SimpleGraph
def av (k a b c:ℚ) := 2*k*a+(1-2*k)*((b+c)/2)
theorem avNonneg {k a b c:ℚ}(hk:0≤k)(hs:0≤1-2*k)(ha:0≤a)(hb:0≤b)(hc:0≤c) : 0≤av k a b c :=
  add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hs (by linarith))
theorem avSum {V:Type} [Fintype V] (k:ℚ)(a b c:V→ℚ):
    av k (∑x,a x) (∑x,b x) (∑x,c x) =∑x,av k (a x) (b x) (c x) := by
  have e (x y z:ℚ):av k x y z=(2*k)*x+((1-2*k)/2)*y+((1-2*k)/2)*z:=by unfold av;ring
  simp only[e,Finset.mul_sum,Finset.sum_add_distrib]
theorem avDegree {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℚ)(a b c:V→ℚ):
    av k (energy G a a) (energy G b b) (energy G c c) =
      ∑x:V, ∑y:V, if G.Adj x y then av k (a x*a y) (b x*b y) (c x*c y) else 0 := by
  unfold energy;rw[avSum];apply sum_congr rfl;intro x _;rw[avSum];apply sum_congr rfl;intro y _
  by_cases e:G.Adj x y <;> simp [e,av]
theorem editAv {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
 (k θ:ℚ)(a b c:V→ℚ)(hk:0≤k)(hs:0≤1-2*k)(nA:∀x,0≤a x)(nB:∀x,0≤b x)(nC:∀x,0≤c x)
 (exposure:∀x y,av k (a x*a y) (b x*b y) (c x*c y)≤θ) :
 av k (energy G a a/2) (energy G b b/2) (energy G c c/2) ≤
   av k (energy H a a/2) (energy H b b/2) (energy H c c/2)+θ*((G.edgeSet\H.edgeSet).ncard:ℚ) := by
 classical
 let F:=G\H
 let hxy(x y:V):=av k (a x*a y) (b x*b y) (c x*c y)
 have d(x y:V):(if G.Adj x y then hxy x y else 0)≤(if H.Adj x y then hxy x y else 0)+
      (if F.Adj x y then θ else 0):=by
   have z:0≤hxy x y:=avNonneg hk hs (mul_nonneg (nA x) (nA y)) (mul_nonneg (nB x) (nB y)) (mul_nonneg (nC x) (nC y))
   have ge:=exposure x y
   by_cases g:G.Adj x y <;> by_cases h:H.Adj x y <;> simp [F,SimpleGraph.sdiff_adj,g,h,hxy] at * <;> linarith
 have cnt:(∑x:V,∑y:V,if F.Adj x y then θ else 0) = θ*(2*F.edgeSet.ncard:ℚ):=by
   rw[← totalEnergy F];unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
   by_cases f:F.Adj x y <;> simp[f]
 have sm:av k (energy G a a) (energy G b b) (energy G c c)≤
    av k (energy H a a) (energy H b b) (energy H c c)+θ*(2*F.edgeSet.ncard:ℚ):=by
   rw[avDegree,avDegree,←cnt,←sum_add_distrib];apply sum_le_sum;intro x _
   rw[←sum_add_distrib];apply sum_le_sum;intro y _;exact d x y
 have ed:F.edgeSet=G.edgeSet\H.edgeSet:=SimpleGraph.edgeSet_sdiff G H
 rw[ed] at sm;dsimp[av] at *;linarith
theorem transfer {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
  {n L:ℚ} (p:halfPlan H n L):halfPlan G n (L+(G.edgeSet\H.edgeSet).ncard):=by
  obtain ⟨f,box,mass,cost⟩:=p
  have moved:=editAv G H 0 1 f f f (by norm_num) (by norm_num) (fun x=>(box x).1) (fun x=>(box x).1) (fun x=>(box x).1)
    (by intro x y;have h:=mul_le_mul (box x).2 (box y).2 (box y).1 (by norm_num:0≤(1:ℚ));dsimp[av];linarith)
  refine ⟨f,box,mass,?_⟩;dsimp[av] at moved;linarith
theorem uniform {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (a:ℚ)(deg:∀x,(H.degree x:ℚ)≤a):
    halfPlan G (Fintype.card V) (a*Fintype.card V/8+((G.edgeSet\H.edgeSet).ncard:ℚ)/4) :=by
  let f:V→ℚ:=fun _=>1/2
  have hb (x:V):0≤f x:=by norm_num[f]
  have z:=editAv G H 0 (1/4) f f f (by norm_num) (by norm_num) hb hb hb (by intro x y;norm_num[av,f])
  let g:V→ℚ:=fun _=>1
  have h:=all_budget H g a (fun x=>by norm_num[g]) deg
  have ee:energy H f f = (1/4) * energy H g g:=by
    have eq:f=(fun x=>(1/2:ℚ)*g x):=by funext x;norm_num[f,g]
    rw[eq,scaleR,symmetric H (fun x=>(1/2:ℚ)*g x) g,scaleR];ring
  have sum:(∑x:V,g x)=(Fintype.card V:ℚ):=by simp[g]
  rw[sum]at h; change energy H g g≤_ at h
  refine ⟨f,fun x=>by norm_num[f],by simp [f];ring,?_⟩
  rw[ee]at z;dsimp[av] at z;linarith
end
end Annulus128

namespace Annulus128
noncomputable section
open scoped Classical
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.OddSeven (policies)
theorem robustThree {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
 (A B C:Finset V)(dAB:Disjoint A B)(dA:Disjoint A C)(dB:Disjoint B C)
 (Ia:energy H (mark A) (mark A)=0)(Ib:energy H (mark B) (mark B)=0)(ac:∀x∈A,∀y∈C,¬H.Adj x y)
 (z w:V→ℚ)(nz:∀x,0≤z x)(nw:∀x,0≤w x)(tot:∀x,z x+w x=mark C x)
 (mz:(∑x:V,z x)=(C.card:ℚ)/2)(mw:(∑x:V,w x)=(C.card:ℚ)/2)
 (n k bound:ℚ)(k0:0≤k)(s0:0≤1-2*k)
 (ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2)
 (mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2)
 (degree:energy H (mark B) (mark C)+energy H (mark C) (mark C)≤bound*(C.card:ℚ))
 (cheap:energy H z z≤energy H w w):
 halfPlan G n (4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ)
       +fee k*((G.edgeSet\H.edgeSet).ncard:ℚ)) := by
 let s:=1-2*k
 have s1:s≤1:=by dsimp[s];linarith
 let v:V→ℚ:=fun x=>z x+s*w x
 let P:V→ℚ:=fun x=>mark A x+v x
 let Q(f:V→ℚ)(x:V):ℚ:=mark B x+2*k*f x
 have v0 (x:V):0≤v x:=add_nonneg (nz x) (mul_nonneg s0 (nw x))
 have v1 (x:V):v x≤ mark C x:=by dsimp[v];nlinarith only[tot x,mul_le_mul_of_nonneg_right s1 (nw x)]
 have Pb:∀x,0≤P x ∧ P x≤1:=add_shore A C dA v v0 v1
 have Pm:(∑x:V,P x)=n/2:=by dsimp[P,v];rw[sum_add_distrib,sum_mark,sum_add_distrib,←mul_sum,mz,mw];dsimp[s];nlinarith only[ma]
 have Qb (f g:V→ℚ)(nf:∀x,0≤f x)(ng:∀x,0≤g x)(eq:∀x,f x+g x=mark C x):∀x,0≤Q f x ∧ Q f x≤1:=by
   apply add_shore B C dB (fun x=>2*k*f x) (fun x=>mul_nonneg (by linarith) (nf x))
   intro x;have bd:=mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) (nf x)
   linarith only[eq x,ng x,bd]
 have Qm (f:V→ℚ)(mf:(∑x:V,f x)=(C.card:ℚ)/2):(∑x:V,Q f x)=n/2:=by
   dsimp[Q];rw[sum_add_distrib,sum_mark,←mul_sum,mf];linarith only[mb]
 have Qz:=Qb z w nz nw tot
 have Qw:=Qb w z nw nz (fun x=>by rw[add_comm];exact tot x)
 have av0:=away H A C v (by
   intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
 have cp:energy H P P/2=energy H v v/2:=by
   have h:=quadratic H (mark A) v 1
   simp only[one_mul,one_pow,mul_one,Ia,av0,zero_add,mul_zero] at h
   change energy H (fun x=>mark A x+v x) (fun x=>mark A x+v x)/2=_
   rw[h]
 have cq (f:V→ℚ):
     energy H (Q f) (Q f)/2=2*k*energy H (mark B) f+(2*k)^2*(energy H f f/2):=by
   have h:=quadratic H (mark B) f (2*k)
   change energy H (fun x=>mark B x+2*k*f x) (fun x=>mark B x+2*k*f x)/2=_
   rw[h,Ib];ring
 have total:(fun x=>z x+1*w x)=mark C:=by funext x;simpa only[one_mul] using tot x
 have q:=linR H (mark B) z w 1
 have r:=quadratic H z w 1
 rw[total] at q r
 have vg:=quadratic H z w s
 change energy H v v=_ at vg
 have cost:av k (energy H P P/2) (energy H (Q z) (Q z)/2) (energy H (Q w) (Q w)/2)≤
      4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ):=by
   have h:=policies (e:=energy H z z/2) (f:=energy H w w/2)
      (r:=energy H (mark C) (mark C)/2) (q:=energy H (mark B) (mark C))
      (a:=bound) (c:=C.card) k0 s0 (by linarith) (by linarith)
   simp only[one_mul,one_pow,mul_one] at q r
   rw[q,r] at h;rw[cp,cq,cq,vg];dsimp[av,s]
   ring_nf at h ⊢;exact h
 have vuniv(x:V):mark C x≤1:=by by_cases h:x∈C <;> simp [mark,h]
 have pbound(x y:V):P x*P y≤1:=(mul_le_mul (Pb x).2 (Pb y).2 (Pb y).1 (by norm_num:0≤(1:ℚ))).trans_eq (one_mul _)
 have exposed(x y:V):av k (P x*P y) (Q z x*Q z y) (Q w x*Q w y)≤fee k:=by
   have R₀:1-2*k≤fee k:=le_max_left _ _
   have R₁:2*k+2*k^2*(1-2*k)≤fee k:=le_max_right _ _
   have ze (x:V)(xb:x∈B):P x=0:=by
     have xa:x∉A:=fun h=>Finset.disjoint_left.mp dAB h xb
     have xc:x∉C:=fun h=>Finset.disjoint_left.mp dB xb h
     have t:=v1 x;simp[mark,xc] at t
     have vv:v x=0:=le_antisymm t (v0 x);simp[P,mark,xa,vv]
   have b1:=mul_le_mul (Qz x).2 (Qz y).2 (Qz y).1 (by norm_num:0≤(1:ℚ))
   have b2:=mul_le_mul (Qw x).2 (Qw y).2 (Qw y).1 (by norm_num:0≤(1:ℚ))
   by_cases bb:x∈B ∨ y∈B
   · have zz:P x*P y=0:=by rcases bb with h|h;rw[ze x h,zero_mul];rw[ze y h,mul_zero]
     rw[zz];dsimp[av]
     exact le_trans (by nlinarith only[mul_le_mul_of_nonneg_left (show (Q z x*Q z y+Q w x*Q w y)/2≤1 by linarith only[b1,b2]) s0]: _≤1-2*k) R₀
   · push Not at bb
     have zy:z y≤1:=by linarith only[tot y,nw y,vuniv y]
     have wy:w y≤1:=by linarith only[tot y,nz y,vuniv y]
     have zw:z x*z y+w x*w y≤1:=by
       linarith only[mul_le_mul_of_nonneg_left zy (nz x),mul_le_mul_of_nonneg_left wy (nw x),tot x,vuniv x]
     have hq:Q z x*Q z y+Q w x*Q w y=(2*k)^2*(z x*z y+w x*w y):=by
       simp [Q,mark,bb.1,bb.2];ring
     dsimp[av];rw[hq];apply le_trans _ R₁
     have hzw:=mul_le_mul_of_nonneg_left zw (sq_nonneg (2*k))
     nlinarith only[mul_le_mul_of_nonneg_left (pbound x y) (show 0≤2*k by linarith),mul_le_mul_of_nonneg_left hzw s0]
 have move:=editAv G H k (fee k) P (Q z) (Q w) k0 s0 (fun x=>(Pb x).1) (fun x=>(Qz x).1) (fun x=>(Qw x).1) exposed
 apply least_plan G (k:=2*k) (l₁:=energy G P P/2) (l₂:=energy G (Q z) (Q z)/2) (l₃:=energy G (Q w) (Q w)/2)
   ⟨P,Pb,Pm,le_rfl⟩ ⟨Q z,Qz,Qm z mz,le_rfl⟩ ⟨Q w,Qw,Qm w mw,le_rfl⟩ (by linarith) s0
 exact move.trans (add_le_add cost le_rfl)
end
end Annulus128

namespace Annulus128
noncomputable section
open scoped Classical
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)
theorem robustGlue {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
 (A B C:Finset V)(dAB:Disjoint A B)(dA:Disjoint A C)(dB:Disjoint B C)
 (Ia:energy H (mark A) (mark A)=0)(Ib:energy H (mark B) (mark B)=0)
 (ac:∀x∈A,∀y∈C,¬H.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
 (dg:∀x,H.degree x≤A.card)(nn:0<Fintype.card V)
 (rec:halfPlan (H.induce (C:Set V)) C.card ((C.card:ℚ)^2/88))
 (err:88*((G.edgeSet\H.edgeSet).ncard:ℚ)≤(Fintype.card V:ℚ)^2):
 halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50) := by
 let n:ℚ:=Fintype.card V
 have n0:0<n:=by dsimp[n];exact_mod_cast nn
 have e0:0≤((G.edgeSet\H.edgeSet).ncard:ℚ):=by positivity
 have rate:((G.edgeSet\H.edgeSet).ncard:ℚ)≤n^2/88:=by dsimp[n];linarith
 by_cases low:(A.card:ℚ)≤n/8
 · apply mono_plan (uniform G H A.card (fun x=>by exact_mod_cast dg x))
   change (A.card:ℚ)*n/8+_/4≤n^2/50
   nlinarith only[mul_le_mul_of_nonneg_right low n0.le,rate,sq_nonneg n]
 by_cases ba:n/2≤A.card
 · apply mono_plan (transfer G H (large_plan H A Ia n n0 ba))
   change 0+_≤n^2/50;nlinarith only[rate,sq_nonneg n]
 by_cases bb:n/2≤B.card
 · apply mono_plan (transfer G H (large_plan H B Ib n n0 bb))
   change 0+_≤n^2/50;nlinarith only[rate,sq_nonneg n]
 obtain ⟨f,box,mf,cf⟩:=rec
 obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary H C f box mf
 let e:=energy H z z/2
 have eb:e≤(C.card:ℚ)^2/88:=(div_le_div_of_nonneg_right cmp (by norm_num)).trans cf
 let u:=n/2-(A.card:ℚ)
 let t:=n/2-(B.card:ℚ)
 have hu:0<u:=sub_pos.mpr (lt_of_not_ge ba)
 have ht:0<t:=sub_pos.mpr (lt_of_not_ge bb)
 have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
 have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
 have cp:(0:ℚ)<C.card:=by linarith
 by_cases a:u≤t
 · let k:=2*u/(C.card:ℚ)
   have k0:0≤k:=div_nonneg (by positivity) cp.le
   have k1:k≤1:=(div_le_one cp).2 (by linarith)
   have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
   have p:=small_plan H A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
      (by dsimp[u] at kc;linarith)
   apply mono_plan (transfer G H p)
   have face:k^2*e≤(2*u)^2/88:=calc
      _≤ k^2*((C.card:ℚ)^2/88):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
      _=(k*(C.card:ℚ))^2/88:=by ring
      _=_:=by rw[kc]
   have shr:2*u≤3*n/4:=by dsimp[u];linarith
   have hs:=pow_le_pow_left₀ (show 0≤2*u by positivity) shr 2
   change k^2*e+_≤n^2/50
   nlinarith only[face,hs,rate,sq_nonneg n]
 · let k:=t/(C.card:ℚ)
   have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
   have k0:0≤k:=div_nonneg ht.le cp.le
   have kh:k≤1/2:=(div_le_iff₀ cp).2 (by linarith)
   have s0:0≤1-2*k:=by linarith
   have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t] at cs kp;nlinarith only[cs,kp]
   have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t] at kp;linarith
   have fixed:=robustThree G H A B C dAB dA dB Ia Ib ac z w nz nw total mz mw n k (A.card:ℚ) k0 s0 ma mb (maxbound H A B C (fun x _=>dg x) dB) cheap
   apply mono_plan fixed
   have face:4*k^2*e≤4*t^2/88:=calc
     _≤4*k^2*((C.card:ℚ)^2/88):=mul_le_mul_of_nonneg_left eb (by positivity)
     _=4*(k*(C.card:ℚ))^2/88:=by ring
     _=_:=by rw[kp]
   have eqt:t*(1-k)=k*(n/2-(A.card:ℚ)):=by
     change t*(1-k)=k*u
     rw[cs] at kp;nlinarith only[kp]
   have scalar:=scalarBound n0 (le_of_not_ge low) (le_of_not_ge ba) k0 kh eqt
   have f0:0≤fee k:=s0.trans (le_max_left _ _)
   have er:=mul_le_mul_of_nonneg_left rate f0
   change 4*k^2*e+(1-2*k)*k*(A.card:ℚ)*C.card+fee k*_≤n^2/50
   have ident:(1-2*k)*k*(A.card:ℚ)*C.card=(A.card:ℚ)*t*(1-2*k):=by rw[←kp];ring
   rw[ident];nlinarith only[face,er,scalar]

/-- Every graph at one-sided edit distance at most n²/88 from a triangle- and
pentagon-free graph has an actual sparse half. The edited graph itself may
contain triangles; no regularity or even-order hypothesis is used. -/
theorem oddEdit {V:Type} [Fintype V] (G H:SimpleGraph V) (tri:H.CliqueFree 3)
 (no5:∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v)
 (err:88*(G.edgeSet\H.edgeSet).ncard≤Fintype.card V^2):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
 classical
 have sh:noShort H:=⟨fun v x y vx vy xy=>tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩),
   fun a b c d e ab bc cd de ea=>no5 a (genuine H tri ab bc cd de ea)⟩
 have er:88*((G.edgeSet\H.edgeSet).ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by exact_mod_cast err
 have solve:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50):=by
   by_cases edge:∃x y,H.Adj x y
   swap
   · have ed (x:V): (H.degree x:ℚ)=0:=by
       have zero(y:V):¬H.Adj x y:=fun h=>edge ⟨x,y,h⟩
       have b:H.neighborFinset x=∅:=by ext y;simp [zero]
       rw[←H.card_neighborFinset_eq_degree,b];simp
     apply mono_plan (uniform G H 0 (fun x=>(ed x).le))
     nlinarith only[er,sq_nonneg (Fintype.card V:ℚ)]
   obtain ⟨x,y,xy⟩:=edge
   obtain ⟨v,_,hd⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>H.degree u) ⟨x,mem_univ x⟩
   have maxd(w:V):H.degree w≤H.degree v:=hd w (mem_univ w)
   let A:=H.neighborFinset v
   let B:Finset V:=(two H v).toFinset
   let C:Finset V:=(A∪B)ᶜ
   have Ba:A.card=H.degree v:=H.card_neighborFinset_eq_degree _
   have Ia:∀x∈A,∀y∈A,¬H.Adj x y:=fun x hx y hy => sh.1 v x y ((H.mem_neighborFinset v x).mp hx) ((H.mem_neighborFinset v y).mp hy)
   have Ib:∀x∈B,∀y∈B,¬H.Adj x y:=by
     intro i hi j hj ij
     obtain ⟨a,va,ai⟩:i∈two H v:=by simpa only[B,Set.mem_toFinset] using hi
     obtain ⟨b,vb,bj⟩:j∈two H v:=by simpa only[B,Set.mem_toFinset] using hj
     exact sh.2 v a i j b va ai ij bj.symm vb.symm
   have Dab:Disjoint A B:=by
     apply Finset.disjoint_left.mpr
     intro i hi hB
     obtain ⟨j,vj,ji⟩:i∈two H v:=by simpa only[B,Set.mem_toFinset] using hB
     exact sh.1 v j i vj ((H.mem_neighborFinset v i).mp hi) ji
   have Dac:Disjoint A C:=by
     apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hi)
   have Dbc:Disjoint B C:=by
     apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hi)
   have size:A.card+B.card+C.card=Fintype.card V:=by
     rw[←card_union_of_disjoint Dab];exact Finset.card_add_card_compl _
   have ac:∀i∈A,∀j∈C,¬H.Adj i j:=by
     intro i hi j hj e
     have mem:j∈two H v:=⟨i,(H.mem_neighborFinset v i).mp hi,e⟩
     exact (Finset.disjoint_left.mp Dbc (by simpa only[B,Set.mem_toFinset] using mem)) hj
   have child:noShort (H.induce (C:Set V)):=⟨fun a b c=>sh.1 a.val b.val c.val,fun a b c d e=>sh.2 a.val b.val c.val d.val e.val⟩
   have pp:=purePlan (H.induce (C:Set V)) child
   have cv:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
   rw[cv] at pp
   exact robustGlue G H A B C Dab Dac Dbc (no_edges H A A Ia) (no_edges H B B Ib) ac size
     (fun w=>Ba.symm ▸ maxd w) (Fintype.card_pos_iff.mpr ⟨x⟩) pp er
 obtain ⟨p,box,mass,cost⟩:=solve
 obtain ⟨S,sz,le⟩:=round_to G p ((Fintype.card V:ℚ)^2/50) (by positivity) box mass.ge (show energy G p p≤2*((Fintype.card V:ℚ)^2/50) by linarith)
 exact ⟨S,sz,by exact_mod_cast (show (50:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩
end
end Annulus128

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.H1 :=by
 intro V _ G _ _ _ _ _ _ _ near
 obtain ⟨H,tri,no5,err⟩:=near
 obtain ⟨S,sz,hs⟩:=Annulus128.oddEdit G H tri no5 (by omega)
 exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,hs⟩
