import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2
import Mathlib
-- Credit: animeinc, lozeio, Sean McLellan (Oceanswave); H2: W878 / sess-20261210-0059-a615 (PR259847).
-- Lossless source assembly by sess-20261211-2304-n2xr. Original attribution and immutable pins: transformation manifest.
private def Jr (n:Nat):List Nat->Nat
 | k::v::xs=>
   let l:=if k=0 then Nat.log2 v else k
   Jr ((n<<<l)+(if k=0 then v%(1<<<l) else (n>>> (v-l))%(1<<<l))) xs
 | _=>n
namespace OMA.aA
open Finset Matrix SimpleGraph
def H1:Prop:=
  ∀n:ℕ, (hn:32≤ n)->n≤34-> ∀R:Fin n->Fin n->Bool,
      (∀x, (univ.filter (fun z=>R x z=true)).card=3)->
      (∀z, (univ.filter (fun x=>R x z=true)).card=3)->
      (∀x y a b,x≠y->R x a=true->R y a=true->R x b=true->R y b=true->a=b)->
      (let yH:=fun x y=>x≠y∧ ∃z,R x z=true∧R y z=true
       ∀x y a b,x≠y->yH x a->yH y a->yH x b->yH y b->a=b)->
      (∀ (x:Fin n) (j:Fin 3),R x ⟨j.val,by omega⟩=true↔
        x.val=0∨x.val=2*j.val+1∨x.val=2*j.val+2)->False
def H2:Prop:=
  let b:Fin 3->Vector (Fin 35) 35:= ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
    #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
    #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]
  let c:Fin 3->Vector (Fin 35) 35:= ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
    #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
    #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]
  ∀R:Fin 35->Fin 35->Bool,
      (∀x, (univ.filter (fun z=>R x z=true)).card=3)->
      (∀z, (univ.filter (fun x=>R x z=true)).card=3)->
      (∀x y a b,x≠y->R x a=true->R y a=true->R x b=true->R y b=true->a=b)->
      (let yH:=fun x y=>x≠y∧ ∃z,R x z=true∧R y z=true
       ∀x y a b,x≠y->yH x a->yH y a->yH x b->yH y b->a=b)->
      (∀ (x:Fin 35) (j:Fin 3),R x ⟨j.val,by omega⟩=true↔
        x.val=0∨x.val=2*j.val+1∨x.val=2*j.val+2)->
      ∃t:Fin 3,∃flip:Bool,∃p l:Equiv.Perm (Fin 35),∀x y,
        y=x∨y= (b t).get x∨y= (c t).get x->
          (if flip then R (p y) (l x) else R (p x) (l y))=true
theorem eM {V:Type*} [Fintype V] [DecidableEq V]
    (Bh:Fintype.card V=31) (A:Matrix V V (ZMod 5))
    (zeroDiag: ∀x,A x x=0) (rowSum: ∀x,∑y,A x y=1)
    (square:A^2=Matrix.of (fun _ _:V=> (1:ZMod 5))):False:=by
  let J:Matrix V V (ZMod 5):=Matrix.of (fun _ _=>1)
  have mulJ:A*J=J:=by
    ext x y
    simpa [J,Matrix.mul_apply] using rowSum x
  have step (n:ℕ) (h:A^n=J):A^ (n+1)=J:=by
    rw [pow_succ',h,mulJ]
  have fifth:A^5=J:=step 4 (step 3 (step 2 square))
  let:Fact (Nat.Prime 5):= ⟨by decide⟩
  have tr:=ZMod.trace_pow_card A
  rw [fifth] at tr
  have bad: (31:ZMod 5)=0:=by
    simpa [Matrix.trace,Matrix.diag,J,zeroDiag,Bh] using tr
  exact (by decide: (31:ZMod 5)≠0) bad
theorem dH {V:Type*} [Fintype V] [Nonempty V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (deg: ∀v,G.degree v=6)
    (unique: ∀ {x y a b},x≠y->G.Adj x a->G.Adj y a->G.Adj x b->G.Adj y b->a=b):
    32≤ Fintype.card V:=by
  classical
  by_contra! small
  have cover (x:V):
      (G.neighborFinset x).biUnion (fun a=> (G.neighborFinset a).erase x)=univ.erase x∧
        Fintype.card V=31:=by
    let U:= (G.neighborFinset x).biUnion (fun a=> (G.neighborFinset a).erase x)
    change U=univ.erase x∧Fintype.card V=31
    have disj: (↑(G.neighborFinset x):Set V).PairwiseDisjoint
        (fun a=> (G.neighborFinset a).erase x):=by
      intro a ha b hb ne
      apply Finset.disjoint_left.mpr
      intro y hy hz
      rcases mem_erase.mp hy with ⟨diff,ya⟩
      have yb:= (mem_erase.mp hz).2
      exact ne (unique diff.symm ((G.mem_neighborFinset _ _).mp ha)
        ((G.mem_neighborFinset _ _).mp ya).symm ((G.mem_neighborFinset _ _).mp hb)
        ((G.mem_neighborFinset _ _).mp yb).symm)
    have size:U.card=30:=by
      dsimp [U]
      rw [card_biUnion disj]
      calc
        _= ∑_a∈G.neighborFinset x,5:=by
          apply sum_congr rfl
          intro a ha
          rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm),
            card_neighborFinset_eq_degree,deg]
        _=_:=by simp [deg]
    have sub:U⊆univ.erase x:=by
      intro y hy
      obtain ⟨a,_,hm⟩:=mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩
    have upper:=Finset.card_le_card sub
    have total: (univ.erase x).card=Fintype.card V-1:=by simp
    exact ⟨eq_of_subset_of_card_le sub (show (univ.erase x).card≤ U.card by omega),by omega⟩
  let A:=G.adjMatrix (ZMod 5)
  apply eM (cover (Classical.choice inferInstance)).2 A
  · intro x
    simp [A]
  · intro x
    have row:=G.adjMatrix_dotProduct (α:=ZMod 5) x (fun _=>1)
    simpa [dotProduct,A,deg,show (6:ZMod 5)=1 from by decide] using row
  · ext x y
    by_cases eq:x=y
    · subst y
      simp [A,pow_two,G.adjMatrix_mul_self_apply_self,deg,show (6:ZMod 5)=1 from by decide]
    · have hy:y∈ (G.neighborFinset x).biUnion (fun a=> (G.neighborFinset a).erase x):=by
        rw [(cover x).1]
        simp [Ne.symm eq]
      obtain ⟨a,hxa,hya⟩:=mem_biUnion.mp hy
      have hx:= (G.mem_neighborFinset _ _).mp hxa
      have hay:= (G.mem_neighborFinset _ _).mp (mem_erase.mp hya).2
      have only: (G.neighborFinset x).filter (fun b=>G.Adj b y)= {a}:=by
        ext b
        simp only [mem_filter,G.mem_neighborFinset,mem_singleton]
        exact ⟨fun h=>unique eq h.1 h.2.symm hx hay.symm,fun h=>h▸ ⟨hx,hay⟩⟩
      simp only [A,pow_two,adjMatrix_mul_apply,adjMatrix_apply,Matrix.of_apply]
      rw [<-Finset.sum_filter]
      simp [only]
theorem dT {V:Type*} (G:SimpleGraph V) {n:ℕ} [NeZero n]
    (hn:2≤ n) (p q:Fin n->V) (hp:Function.Injective p) (hq:Function.Injective q)
    (apart: ∀i j,p i≠q j)
    (left: ∀i,G.Adj (p i) (q i)) (right: ∀i,G.Adj (q i) (p (i+1))):
    cycleGraph (2*n)⊑G:=by
  let half (i:Fin (2*n)):Fin n:= ⟨i.val/2,by omega⟩
  let f (i:Fin (2*n)):=if i.val%2=0 then p (half i) else q (half i)
  have inj:Function.Injective f:=by
    intro i j he
    dsimp only [f] at he
    split_ifs at he with h₁ h₂ h₃
    · have h:=congrArg Fin.val (hp he)
      dsimp [half] at h
      exact Fin.ext (by omega)
    · exact (apart _ _ he).elim
    · exact (apart _ _ he.symm).elim
    · have h:=congrArg Fin.val (hq he)
      dsimp [half] at h
      exact Fin.ext (by omega)
  have addOne {m:ℕ} [NeZero m] (hm:1< m) (i:Fin m):
      (i+1:Fin m).val= (i.val+1)%m:=by
    rw [Fin.val_add]
    have o: (1:Fin m).val=1:=Nat.mod_eq_of_lt hm
    rw [o]
  have link (i:Fin (2*n)):G.Adj (f i) (f (i+1)):=by
    by_cases last:i.val+1=2*n
    · have wrap: (i+1:Fin (2*n)).val=0:=by
        rw [addOne (by omega),last,Nat.mod_self]
      have ix:half i+1=half (i+1):=by
        apply Fin.ext
        rw [addOne hn]
        simp only [half,wrap]
        rw [show i.val/2+1=n by omega,Nat.mod_self]
      simpa [f,wrap,show i.val%2≠0 by omega,ix] using right (half i)
    · have nxt: (i+1:Fin (2*n)).val=i.val+1:=by
        rw [addOne (by omega),Nat.mod_eq_of_lt (by omega)]
      by_cases even:i.val%2=0
      · have ix:half (i+1)=half i:=Fin.ext (by dsimp [half];omega)
        simpa [f,even,nxt,show (i.val+1)%2≠0 by omega,ix] using left (half i)
      · have ix:half i+1=half (i+1):=by
          apply Fin.ext
          rw [addOne hn]
          simp only [half,nxt]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa [f,even,nxt,show (i.val+1)%2=0 by omega,ix] using right (half i)
  have turn (i j:Fin (2*n)) (h: (cycleGraph (2*n)).Adj i j):
      i=j+1∨j=i+1:=by
    have toOne (t:Fin (2*n)) (h:t.val=1):t=1:=
      Fin.ext (h.trans (Nat.mod_eq_of_lt (by omega:1<2*n)).symm)
    rcases cycleGraph_adj'.mp h with h | h
    · exact Or.inl ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
    · exact Or.inr ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
  refine ⟨⟨⟨f, ?_⟩,inj⟩⟩
  intro i j h
  rcases turn i j h with e | e
  · rw [e]
    exact (link j).symm
  · rw [e]
    exact link i
theorem dU {V:Type*} (G:SimpleGraph V) (p q:Fin 4->V)
    (points:Function.Injective p) (apart: ∀i j,p i≠q j)
    (left: ∀i,G.Adj (p i) (q i)) (right: ∀i,G.Adj (q i) (p (i+1)))
    (cap: ∀l, (∀i,G.Adj (p i) l)->False)
    (no4: ¬cycleGraph 4⊑G) (no6: ¬cycleGraph 6⊑G) (no8: ¬cycleGraph 8⊑G):
    False:=by
  have shift (i:Fin 4):
      i+0=i∧ (i+1)+1=i+2∧ (i+2)+1=i+3∧ (i+3)+1=i∧
        (i+1)+2=i+3:=by revert i;decide
  have opp (i:Fin 4):q i≠q (i+2):=by
    intro equal
    apply cap (q i)
    intro j
    have choices: ∀i j:Fin 4,j=i∨j=i+1∨j=i+2∨j=i+3:=by decide
    rcases choices i j with e | e | e | e<;> rw [e]
    · exact left i
    · exact (right i).symm
    · rw [equal];exact left _
    · rw [equal,<- (shift i).2.2.1];exact (right _).symm
  have succNe (i:Fin 4):q i≠q (i+1):=by
    intro same
    let a:=p i
    let b:=p (i+2)
    let c:=p (i+3)
    let u:=q i
    let v:=q (i+2)
    let w:=q (i+3)
    have au:G.Adj a u:=left i
    have bu:G.Adj b u:=by
      change G.Adj (p (i+2)) (q i)
      rw [same,<- (shift i).2.1]
      exact (right _).symm
    have bv:G.Adj b v:=left _
    have cv:G.Adj c v:=by
      change G.Adj (p (i+3)) _
      rw [<- (shift i).2.2.1]
      exact (right _).symm
    have cw:G.Adj c w:=left _
    have aw:G.Adj a w:=by
      have h:= (right (i+3)).symm
      simpa only [(shift i).2.2.2.1] using h
    have ab:a≠b:=fun e=> (by decide: ∀i:Fin 4,i≠i+2) i (points e)
    have ac:a≠c:=fun e=> (by decide: ∀i:Fin 4,i≠i+3) i (points e)
    have bc:b≠c:=fun e=> (by decide: ∀i:Fin 4,i+2≠i+3) i (points e)
    have uv:u≠v:=opp i
    have uw:u≠w:=by
      have h:=opp (i+1)
      simpa only [<-same, (shift i).2.2.2.2] using h
    by_cases vw:v=w
    · apply no4
      apply dT G (n:=2) (by decide) ![a,b] ![u,v]
      · intro j k;fin_cases j<;> fin_cases k<;> (simp_all;all_goals grind)
      · intro j k;fin_cases j<;> fin_cases k<;> (simp_all;all_goals grind)
      · intro j k;fin_cases j<;> fin_cases k<;> first | exact apart _ _
      · intro j;fin_cases j<;> first | exact au | exact bv
      · intro j;fin_cases j
        · exact bu.symm
        · exact vw▸aw.symm
    · apply no6
      apply dT G (n:=3) (by decide) ![a,b,c] ![u,v,w]
      · intro j k;fin_cases j<;> fin_cases k<;> simp_all<;> grind
      · intro j k;fin_cases j<;> fin_cases k<;> simp_all<;> grind
      · intro j k;fin_cases j<;> fin_cases k<;> first | exact apart _ _
      · intro j;fin_cases j<;> first | exact au | exact bv | exact cw
      · intro j;fin_cases j<;> first | exact bu.symm | exact cv.symm | exact aw.symm
  apply no8
  apply dT G (n:=4) (by decide) p q points _ apart left right
  intro i j h
  have test: ∀i j:Fin 4,i=j∨j=i+1∨j=i+2∨i=j+1:=by decide
  rcases test i j with e | e | e | e
  · exact e
  · exact (succNe i (e▸h)).elim
  · exact (opp i (e▸h)).elim
  · exact (succNe j (e▸h.symm)).elim
theorem aZ {V P L:Type*} [Fintype V] [Fintype P] [Fintype L] [Nonempty P]
    (G:SimpleGraph V) (degreeThree: ∀z, (G.neighborSet z).ncard=3) (p:P↪V) (l:L↪V) (apart: ∀x z,p x≠l z)
    (R:P->L->Bool) (edge: ∀x z,R x z=true->G.Adj (p x) (l z))
    (rows: ∀x, (univ.filter (fun z=>R x z=true)).card=3)
    (cols: ∀z, (univ.filter (fun x=>R x z=true)).card=3)
    (no4: ¬cycleGraph 4⊑G) (no6: ¬cycleGraph 6⊑G) (no8: ¬cycleGraph 8⊑G):
    let yH:=fun x y=>x≠y∧ ∃z,R x z=true∧R y z=true
    (∀x y a b,x≠y->R x a=true->R y a=true->R x b=true->R y b=true->a=b)∧
    (∀x y a b,x≠y->yH x a->yH y a->yH x b->yH y b->a=b)∧
    32≤ Fintype.card P:=by
  classical
  let H:SimpleGraph P:= {
    Adj:=fun x y=>x≠y∧ ∃z,R x z=true∧R y z=true
    symm:= ⟨fun _ _ ⟨h,z,hx,hy⟩=> ⟨h.symm,z,hy,hx⟩⟩
    loopless:= ⟨fun x h=>h.1 rfl⟩}
  have pair (x y:P) (a b:L) (ne:x≠y)
      (xa:R x a=true) (ya:R y a=true) (xb:R x b=true) (yb:R y b=true):a=b:=by
    by_contra ab
    apply no4
    apply dT G (n:=2) (by decide) (p∘ ![x,y]) (l∘ ![a,b])
    · apply p.injective.comp
      intro i j eq;fin_cases i<;> fin_cases j<;> first | rfl | (simp at eq;grind)
    · apply l.injective.comp
      intro i j eq;fin_cases i<;> fin_cases j<;> first | rfl | (simp at eq;grind)
    · exact fun i j=>apart _ _
    · intro i;fin_cases i<;> first | exact edge _ _ xa | exact edge _ _ yb
    · intro i;fin_cases i<;> first | exact (edge _ _ ya).symm | exact (edge _ _ xb).symm
  have square {x y a b:P} (ne:x≠y) (xa:H.Adj x a) (ya:H.Adj y a)
      (xb:H.Adj x b) (yb:H.Adj y b):a=b:=by
    by_contra ab
    obtain ⟨xna,i,xi,ai⟩:=xa
    obtain ⟨yna,j,yj,aj⟩:=ya
    obtain ⟨xnb,k,xk,bk⟩:=xb
    obtain ⟨ynb,m,ym,bm⟩:=yb
    let pp:Fin 4->P:= ![x,a,y,b]
    let ll:Fin 4->L:= ![i,j,m,k]
    have pinj:Function.Injective pp:=by
      intro v w eq;fin_cases v<;> fin_cases w<;> first | rfl | (simp [pp] at eq;grind)
    apply dU G (p∘pp) (l∘ll) (p.injective.comp pinj)
      (fun _ _=>apart _ _) _ _ _ no4 no6 no8
    · intro v;fin_cases v<;> first | exact edge _ _ xi | exact edge _ _ aj | exact edge _ _ ym | exact edge _ _ bk
    · intro v;fin_cases v<;> first | exact (edge _ _ ai).symm | exact (edge _ _ yj).symm | exact (edge _ _ bm).symm | exact (edge _ _ xk).symm
    · intro z hz
      let f (i:Fin 4):G.neighborSet z:= ⟨p (pp i), (hz i).symm⟩
      have inj:Function.Injective f:=fun i j eq=>
        pinj (p.injective (congrArg Subtype.val eq))
      have bad:=Nat.card_le_card_of_injective f inj
      change Nat.card (Fin 4)≤ (G.neighborSet z).ncard at bad
      rw [Nat.card_fin,degreeThree] at bad
      omega
  have deg (x:P):H.degree x=6:=by
    let ls:=univ.filter (fun z=>R x z=true)
    let pts:=fun z=> (univ.filter (fun a=>R a z=true)).erase x
    have covers:H.neighborFinset x=ls.biUnion pts:=by
      ext y
      simp only [mem_neighborFinset,mem_biUnion,ls,pts,mem_filter,mem_univ,true_and,mem_erase]
      change (x≠y∧ ∃z,R x z=true∧R y z=true)↔_
      grind
    have disj: (ls:Set L).PairwiseDisjoint pts:=by
      intro a ha b hb ab
      apply Finset.disjoint_left.mpr
      intro y ya yb
      have ya':=mem_erase.mp ya
      have yb':=mem_erase.mp yb
      exact ab (pair x y a b (Ne.symm ya'.1) (mem_filter.mp ha).2
        (mem_filter.mp ya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp yb'.2).2)
    rw [<-card_neighborFinset_eq_degree,covers,card_biUnion disj]
    calc
      _= ∑_z∈ls,2:=by
        apply sum_congr rfl
        intro z hz
        dsimp only [pts]
        rw [card_erase_of_mem (show x∈univ.filter (fun a=>R a z=true) from
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩),cols z]
      _=6:=by simp [ls,rows]
  exact ⟨pair,fun _ _ _ _=>square,dH H deg square⟩
theorem bT {V:Type} [Fintype V] (G:SimpleGraph V)
    (s:V->Bool) (proper: ∀ {x y},G.Adj x y->s x≠s y)
    (three: ∀z, (G.neighborSet z).ncard=3):
    ∃n,Fintype.card V=2*n∧ ∃e: (Fin n⊕Fin n)≃V,∃R:Fin n->Fin n->Bool,
      (∀x z,R x z=true↔G.Adj (e (.inl x)) (e (.inr z)))∧
      (∀x, (univ.filter (fun z=>R x z=true)).card=3)∧
      (∀z, (univ.filter (fun x=>R x z=true)).card=3):=by
  classical
  let P:= {v:V//s v=false}
  let L:= {v:V// ¬s v=false}
  let partition: (P⊕L)≃V:=Equiv.sumCompl (fun v=>s v=false)
  have count {W:Type} [Fintype W] (f:W↪V) (v:V)
      (covers: ∀y,G.Adj v y->y∈Set.range f):
      (univ.filter (fun t=>G.Adj v (f t))).card=3:=by
    have e: (univ.filter (fun t=>G.Adj v (f t))).map f=G.neighborFinset v:=by
      ext y
      simp only [mem_map,mem_filter,mem_univ,true_and,mem_neighborFinset]
      constructor
      · rintro ⟨t,h,rfl⟩
        exact h
      · intro h
        obtain ⟨t,ht⟩:=covers y h
        exact ⟨t,ht.symm▸h,ht⟩
    rw [<-card_map (f:=f),e,card_neighborFinset_eq_degree,
      <-G.card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard,three]
  have fromP (x:P) (y:V) (h:G.Adj x.val y): ¬s y=false:=by
    have ne:=proper h
    rw [x.property] at ne
    exact Ne.symm ne
  have fromL (z:L) (y:V) (h:G.Adj z.val y):s y=false:=by
    have ne:=proper h
    have hz:=z.property
    cases eq:s y<;> cases e:s z.val<;> simp_all
  have row (x:P): (univ.filter (fun z:L=>G.Adj x.val z.val)).card=3:=
    count (.subtype _) _ fun y h=> ⟨⟨y,fromP x y h⟩,rfl⟩
  have col (z:L): (univ.filter (fun x:P=>G.Adj x.val z.val)).card=3:=by
    have h:=count (Function.Embedding.subtype (fun y=>s y=false)) z.val
      (fun y h=> ⟨⟨y,fromL z y h⟩,rfl⟩)
    simpa only [Function.Embedding.subtype_apply,G.adj_comm z.val] using h
  have wW:=Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:= (univ:Finset P)) (t:= (univ:Finset L)) (fun (x:P) (z:L)=>G.Adj x.val z.val)
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow,row,col,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at wW
  have eq:Fintype.card L=Fintype.card P:=by omega
  let n:=Fintype.card P
  let a:Fin n≃P:= (Fintype.equivFin P).symm
  let b:Fin n≃L:= (Fintype.equivFinOfCardEq eq).symm
  let e:= (a.sumCongr b).trans partition
  let R (x z:Fin n):=decide (G.Adj (a x).val (b z).val)
  have order:=Fintype.card_congr partition
  rw [Fintype.card_sum,eq] at order
  refine ⟨n,by dsimp [n];omega,e,R, ?_, ?_, ?_⟩
  · intro x z
    exact decide_eq_true_iff
  · intro x
    simp only [R,decide_eq_true_eq]
    exact count (b.toEmbedding.trans (.subtype _)) _ fun y h=>by
      let z:L:= ⟨y,fromP (a x) y h⟩
      exact ⟨b.symm z,congrArg Subtype.val (b.apply_symm_apply z)⟩
  · intro z
    simp only [R,decide_eq_true_eq]
    have h:=count (a.toEmbedding.trans (.subtype (fun v=>s v=false))) (b z).val
      (fun y h=>by
        let x:P:= ⟨y,fromL (b z) y h⟩
        exact ⟨a.symm x,congrArg Subtype.val (a.apply_symm_apply x)⟩)
    convert h using 1
    congr 1
    ext i
    exact (by simp only [mem_filter,mem_univ,true_and];exact G.adj_comm _ _)
theorem bA {n:ℕ} (hn:7≤ n) (R:Fin n->Fin n->Bool)
    (rows: ∀x, (univ.filter (fun z=>R x z=true)).card=3)
    (cols: ∀z, (univ.filter (fun x=>R x z=true)).card=3)
    (pair: ∀x y a b,x≠y->R x a=true->R y a=true->R x b=true->R y b=true->a=b):
    ∃σ τ:Equiv.Perm (Fin n),∀ (x:Fin n) (j:Fin 3),
      R (σ x) (τ ⟨j.val,by omega⟩)=true↔
        x.val=0∨x.val=2*j.val+1∨x.val=2*j.val+2:=by
  classical
  let r:Fin n:= ⟨0,by omega⟩
  let lines:=univ.filter (fun j=>R r j=true)
  let line:Fin 3≃ ↑lines:=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rows r)).symm
  have rootOn (j:Fin 3):R r (line j).val=true:= (mem_filter.mp (line j).property).2
  let others (j:Fin 3):= (univ.filter (fun x=>R x (line j).val=true)).erase r
  have two (j:Fin 3): (others j).card=2:=by
    dsimp [others]
    rw [card_erase_of_mem (show r∈univ.filter (fun x=>R x (line j).val=true) from mem_filter.mpr ⟨mem_univ _,rootOn j⟩),cols]
  let w (j:Fin 3):Fin 2≃ ↑(others j):=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact two j)).symm
  have off (j:Fin 3) (k:Fin 2): (w j k).val≠r:= (mem_erase.mp (w j k).property).1
  have onLine (j:Fin 3) (k:Fin 2):R (w j k).val (line j).val=true:=
    (mem_filter.mp (mem_erase.mp (w j k).property).2).2
  let point:Option (Fin 3×Fin 2)->Fin n
    | none=>r
    | some (j,k)=> (w j k).val
  have pinj:Function.Injective point:=by
    rintro (_ | ⟨j,k⟩) (_ | ⟨j',k'⟩) eq
    · rfl
    · exact (off _ _ eq.symm).elim
    · exact (off _ _ eq).elim
    · change (w j k).val= (w j' k').val at eq
      have same:=pair r (w j k).val (line j).val (line j').val (Ne.symm (off j k))
        (rootOn j) (onLine j k) (rootOn j') (eq▸onLine j' k')
      obtain rfl:j=j':=line.injective (Subtype.ext same)
      obtain rfl:k=k':= (w j).injective (Subtype.ext eq)
      rfl
  let label:Option (Fin 3×Fin 2)->Fin n
    | none=> ⟨0,by omega⟩
    | some (j,k)=> ⟨2*j.val+1+k.val,by omega⟩
  have linj:Function.Injective label:=by
    rintro (_ | ⟨j,k⟩) (_ | ⟨j',k'⟩) eq
    · rfl
    · have h:=congrArg Fin.val eq
      dsimp [label] at h
      omega
    · have h:=congrArg Fin.val eq
      dsimp [label] at h
      omega
    · have h:=congrArg Fin.val eq
      dsimp [label] at h
      obtain rfl:j=j':=Fin.ext (by omega)
      obtain rfl:k=k':=Fin.ext (by omega)
      rfl
  obtain ⟨σ,hs⟩:=Equiv.Perm.exists_extending_pair label point linj pinj
  let first (j:Fin 3):Fin n:= ⟨j.val,by omega⟩
  obtain ⟨τ,ht⟩:=Equiv.Perm.exists_extending_pair first (fun j=> (line j).val)
    (fun _ _ h=>Fin.ext (congrArg (fun t:Fin n=>t.val) h)) (Subtype.val_injective.comp line.injective)
  refine ⟨σ,τ,?_⟩
  intro x j
  rw [show τ ⟨j.val,by omega⟩= (line j).val from ht j]
  constructor
  · intro inc
    by_cases xr:σ x=r
    · exact Or.inl (congrArg Fin.val (σ.injective (xr.trans (hs none).symm)))
    · have mem:σ x∈others j:=mem_erase.mpr ⟨xr,mem_filter.mpr ⟨mem_univ _,inc⟩⟩
      let v:others j:= ⟨σ x,mem⟩
      let k:= (w j).symm v
      have e: (w j k).val=σ x:=congrArg Subtype.val ((w j).apply_symm_apply v)
      have xe:=congrArg Fin.val (σ.injective ((hs (some (j,k))).trans e))
      change 2*j.val+1+k.val=x.val at xe
      have hk:=k.isLt
      omega
  · rintro (h | h | h)
    · have e:x=label none:=Fin.ext h
      rw [e,hs none]
      exact rootOn j
    · have e:x=label (some (j,0)):=Fin.ext (by simpa [label] using h)
      rw [e,hs (some (j,0))]
      exact onLine j 0
    · have e:x=label (some (j,1)):=Fin.ext (by simpa [label,Nat.add_assoc] using h)
      rw [e,hs (some (j,1))]
      exact onLine j 1
theorem eN {V:Type} (G:SimpleGraph V) (e: (Fin 35⊕Fin 35)≃V)
    (R:Fin 35->Fin 35->Bool) (edge: ∀i j,R i j=true->G.Adj (e (.inl i)) (e (.inr j)))
    (pattern:List (Fin 70×Fin 70)) (b c:Fin 3->Vector (Fin 35) 35)
    (model: ∃t:Fin 3,∃flip:Bool,∃p l:Equiv.Perm (Fin 35),∀x y,
      y=x∨y= (b t).get x∨y= (c t).get x->
        (if flip then R (p y) (l x) else R (p x) (l y))=true)
    (labels:Fin 3->Vector (Fin 70) 70)
    (inj: ∀t,Function.Injective (labels t).get)
    (verified: ∀t,pattern.all (fun ab=>
      match finSumFinEquiv.symm ((labels t).get ab.1),finSumFinEquiv.symm ((labels t).get ab.2) with
      | (Sum.inl x:Fin 35⊕Fin 35),Sum.inr y
      | Sum.inr y,Sum.inl x=>decide (y=x∨y= (b t).get x∨y= (c t).get x)
      | _,_=>false)=true):
    ∃f:Fin 70↪V,∀ab∈pattern,G.Adj (f ab.1) (f ab.2):=by
  obtain ⟨t,flip,p,l,hit⟩:=model
  let loc:Fin 70↪ (Fin 35⊕Fin 35):= (⟨(labels t).get,inj t⟩:Fin 70↪Fin 70).trans
    (@finSumFinEquiv 35 35).symm.toEmbedding
  let direction:Equiv.Perm (Fin 35⊕Fin 35):=
    if flip then Equiv.sumComm _ _ else Equiv.refl _
  let place:= (direction.trans (p.sumCongr l)).trans e
  have cross (x y:Fin 35) (h:y=x∨y= (b t).get x∨y= (c t).get x):
      G.Adj (place (.inl x)) (place (.inr y)):=by
    have yes:=hit x y h
    cases flip
    · exact edge _ _ yes
    · exact (edge _ _ yes).symm
  refine ⟨loc.trans place.toEmbedding, ?_⟩
  intro ab hab
  change G.Adj (place (loc ab.1)) (place (loc ab.2))
  have ok:=List.all_eq_true.mp (verified t) ab hab
  change (match loc ab.1,loc ab.2 with
    | Sum.inl x,Sum.inr y | Sum.inr y,Sum.inl x=>decide (y=x∨y= (b t).get x∨y= (c t).get x)
    | _,_=>false)=true at ok
  cases ha:loc ab.1<;> cases hb:loc ab.2<;> simp only [ha,hb] at ok
  · contradiction
  · exact cross _ _ (of_decide_eq_true ok)
  · exact (cross _ _ (of_decide_eq_true ok)).symm
  · contradiction
theorem main:H1->H2->OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1:=by
  classical
  intro small large V _ _ G s proper cubic no4 no6 no8 order
  obtain ⟨n,hn,e,R,edge,rows,cols⟩:=bT G s proper cubic
  have positive:0< Fintype.card V:=Fintype.card_pos
  let:Nonempty (Fin n):= ⟨⟨0,by omega⟩⟩
  let points (E: (Fin n⊕Fin n)≃V):=
    (Function.Embedding.inl:Fin n↪Fin n⊕Fin n).trans E.toEmbedding
  let lines (E: (Fin n⊕Fin n)≃V):=
    (Function.Embedding.inr:Fin n↪Fin n⊕Fin n).trans E.toEmbedding
  have apart (E: (Fin n⊕Fin n)≃V) (x j:Fin n):points E x≠lines E j:=
    by
      intro h
      have bad: (Sum.inl x:Fin n⊕Fin n)=Sum.inr j:=E.injective h
      cases bad
  obtain ⟨pair,_,lower⟩:=aZ G cubic (points e) (lines e)
    (apart e) R (fun x j h=> (edge x j).mp h) rows cols no4 no6 no8
  have n32:32≤ n:=by simpa using lower
  obtain ⟨σ,τ,frame⟩:=bA (by omega:7≤ n) R rows cols pair
  let B (x j:Fin n):=R (σ x) (τ j)
  let E:= (σ.sumCongr τ).trans e
  have mapped (x j:Fin n) (h:B x j=true):G.Adj (E (.inl x)) (E (.inr j)):=
    (edge _ _).mp h
  have count (ρ:Equiv.Perm (Fin n)) (b:Fin n->Bool):
      (univ.filter (fun x=>b (ρ x)=true)).card= (univ.filter (fun x=>b x=true)).card:=by
    have eq: (univ.filter (fun x=>b (ρ x)=true)).map ρ.toEmbedding=
        univ.filter (fun x=>b x=true):=by
      ext y
      simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x,h,rfl⟩
        exact h
      · intro h
        exact ⟨ρ.symm y,by simpa using h,ρ.apply_symm_apply y⟩
    simpa using congrArg Finset.card eq
  have rowB (x:Fin n): (univ.filter (fun j=>B x j=true)).card=3:=
    (count τ (R (σ x))).trans (rows _)
  have colB (j:Fin n): (univ.filter (fun x=>B x j=true)).card=3:=
    (count σ (fun v=>R v (τ j))).trans (cols _)
  obtain ⟨linearB,squareB,_⟩:=aZ G cubic (points E) (lines E)
    (apart E) B mapped rowB colB no4 no6 no8
  by_cases low:n≤34
  · exact (small n n32 low B rowB colB linearB squareB frame).elim
  have eq:n=35:=by omega
  subst n
  let labels:Fin 3->Vector (Fin 70) 70:= ![#v[0,35,38,40,1,2,3,4,5,6,36,45,37,48,51,52,39,57,58,60,62,41,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,50,42,43,61,44,59,64,54,46,68,47,65,69,63,49,67,31,56,55,32,33,34,66,53],
    #v[0,36,35,41,1,2,3,4,5,6,42,45,47,37,38,52,39,57,40,61,62,65,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,58,64,43,54,44,55,51,69,50,46,59,67,48,63,60,49,31,32,33,56,68,34,53,66],
    #v[0,36,35,41,1,2,3,4,5,6,43,45,37,48,38,52,39,56,58,40,62,64,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,50,42,63,69,66,44,51,55,46,60,59,47,68,57,49,54,31,32,33,34,61,65,53,67]]
  exact eN G E B mapped _ _ _ (large B rowB colB linearB squareB frame)
    labels (by decide) (by decide)
end OMA.aA

namespace aB
open Finset Matrix
private abbrev yH {n:ℕ} (R:Fin n->Fin n->Bool) (x y:Fin n):Prop:=
  x≠y∧ ∃z:Fin n,R x z=true∧R y z=true
private abbrev exc {n:ℕ} (R:Fin n->Fin n->Bool) (x y:Fin n):Prop:=
  x≠y∧ ¬yH R x y∧ ∀w:Fin n, ¬ (yH R x w∧yH R w y)
private structure sA (n:ℕ) (R:Fin n->Fin n->Bool):Prop where
  rows: ∀x:Fin n, (univ.filter (fun z=>R x z=true)).card=3
  cols: ∀z:Fin n, (univ.filter (fun x=>R x z=true)).card=3
  pair: ∀x y a b:Fin n,x≠y->R x a=true->R y a=true->
    R x b=true->R y b=true->a=b
  sq: ∀x y a b:Fin n,x≠y->yH R x a->yH R y a->
    yH R x b->yH R y b->a=b
private lemma kN {n:ℕ} {R:Fin n->Fin n->Bool} {x y:Fin n}
    (h:yH R x y):yH R y x:=
  ⟨h.1.symm,let ⟨z,hx,hy⟩:=h.2; ⟨z,hy,hx⟩⟩
private lemma sB {n:ℕ} {R:Fin n->Fin n->Bool} {x y:Fin n}
    (h:exc R x y):exc R y x:=
  ⟨h.1.symm,fun hxy=>h.2.1 (kN hxy),
    fun w hw=>h.2.2 w ⟨kN hw.2,kN hw.1⟩⟩
private lemma dV {n:ℕ} (ρ:Equiv.Perm (Fin n)) (b:Fin n->Bool):
    (univ.filter (fun x=>b (ρ x)=true)).card=
      (univ.filter (fun x=>b x=true)).card:=by
  have eq: (univ.filter (fun x=>b (ρ x)=true)).map ρ.toEmbedding=
      univ.filter (fun x=>b x=true):=by
    ext y
    simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      exact ⟨ρ.symm y,by simpa using hy,ρ.apply_symm_apply y⟩
  simpa using congrArg Finset.card eq
private lemma sA.perm {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    (σ τ:Equiv.Perm (Fin n)):sA n (fun x z=>R (σ x) (τ z)) where
  rows x:= (dV τ (R (σ x))).trans (h.rows (σ x))
  cols z:= (dV σ (fun v=>R v (τ z))).trans (h.cols (τ z))
  pair x y a b hxy h1 h2 h3 h4:=
    τ.injective (h.pair (σ x) (σ y) (τ a) (τ b) (fun e=>hxy (σ.injective e)) h1 h2 h3 h4)
  sq x y a b hxy h1 h2 h3 h4:=by
    have lift: ∀u v,yH (fun p q=>R (σ p) (τ q)) u v->yH R (σ u) (σ v):=by
      rintro u v ⟨hne,z,hu,hv⟩
      exact ⟨fun e=>hne (σ.injective e),τ z,hu,hv⟩
    exact σ.injective (h.sq (σ x) (σ y) (σ a) (σ b)
      (fun e=>hxy (σ.injective e)) (lift _ _ h1) (lift _ _ h2) (lift _ _ h3) (lift _ _ h4))
private lemma sA.no_4cycle {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y a b:Fin n} (hxy:x≠y) (hab:a≠b)
    (hxa:R x a=true) (hya:R y a=true) (hxb:R x b=true) (hyb:R y b=true):
    False:=
  hab (h.pair x y a b hxy hxa hya hxb hyb)
private lemma sA.exists_third_point {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y a:Fin n} (hxy:x≠y) (hxa:R x a=true) (hya:R y a=true):
    ∃u:Fin n,u≠x∧u≠y∧R u a=true:=by
  let s:= ((univ.filter (fun p=>R p a=true)).erase x).erase y
  have hx:x∈univ.filter (fun p=>R p a=true):=mem_filter.mpr ⟨mem_univ _,hxa⟩
  have hy:y∈ (univ.filter (fun p=>R p a=true)).erase x:=
    mem_erase.mpr ⟨hxy.symm,mem_filter.mpr ⟨mem_univ _,hya⟩⟩
  have Bh:s.card=1:=by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,h.cols a]
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0< s.card by omega)
  have hu1:=mem_erase.mp hu
  have hu2:=mem_erase.mp hu1.2
  exact ⟨u,hu2.1,hu1.1, (mem_filter.mp hu2.2).2⟩
private lemma sA.no_6cycle {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y w a b c:Fin n}
    (hxy:x≠y) (hxw:x≠w) (hyw:y≠w)
    (hab:a≠b)
    (hxa:R x a=true) (hya:R y a=true)
    (hyb:R y b=true) (hwb:R w b=true)
    (hwc:R w c=true) (hxc:R x c=true):False:=by
  obtain ⟨u,hux,huy,hua⟩:=h.exists_third_point hxy hxa hya
  have huw:u≠w:=by
    intro e
    subst e
    exact hab (h.pair u y a b hyw.symm hua hya hwb hyb)
  exact huw (h.sq x y u w hxy
    ⟨hux.symm,a,hxa,hua⟩ ⟨huy.symm,a,hya,hua⟩
    ⟨hxw,c,hxc,hwc⟩ ⟨hyw,b,hyb,hwb⟩)
private lemma sA.no_8cycle {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y u v a b c d:Fin n}
    (hxy:x≠y) (hxu:x≠u) (hyu:y≠u) (hxv:x≠v) (hyv:y≠v) (huv:u≠v)
    (hxa:R x a=true) (hua:R u a=true)
    (hub:R u b=true) (hyb:R y b=true)
    (hyc:R y c=true) (hvc:R v c=true)
    (hvd:R v d=true) (hxd:R x d=true):False:=
  huv (h.sq x y u v hxy
    ⟨hxu,a,hxa,hua⟩ ⟨hyu,b,hyb,hub⟩
    ⟨hxv,d,hxd,hvd⟩ ⟨hyv,c,hyc,hvc⟩)
private lemma sA.not_four_lines {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {p a b c d:Fin n}
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    (ha:R p a=true) (hb:R p b=true) (hc:R p c=true) (hd:R p d=true):
    False:=by
  let s:Finset (Fin n):= {a,b,c,d}
  have hsub:s⊆univ.filter (fun z=>R p z=true):=by
    intro z hz
    simp only [s,mem_insert,mem_singleton] at hz
    simp only [mem_filter,mem_univ,true_and]
    rcases hz with rfl | rfl | rfl | rfl<;> assumption
  have Bh:s.card=4:=by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab,hac,had]),
      Finset.card_insert_of_notMem (by simp [hbc,hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
  have hle:=Finset.card_le_card hsub
  rw [Bh,h.rows p] at hle
  omega
private lemma sA.transpose {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R):
    sA n (fun z x=>R x z) where
  rows:=h.cols
  cols:=h.rows
  pair a b x y hab h1 h2 h3 h4:=by
    by_contra hxy
    exact h.no_4cycle hxy hab h1 h3 h2 h4
  sq a b l1 l2 hab h1 h2 h3 h4:=by
    by_contra hl12
    rcases h1 with ⟨hal1,p1,hp1a,Aq⟩
    rcases h2 with ⟨hbl1,p2,hp2b,Az⟩
    rcases h3 with ⟨hal2,p4,hp4a,Bc⟩
    rcases h4 with ⟨hbl2,p3,hp3b,Ar⟩
    have not4: ∀p,R p a=true->R p b=true->R p l1=true->R p l2=true->False:=
      fun p=>h.not_four_lines hab hal1 hal2 hbl1 hbl2 hl12
    by_cases h12:p1=p2
    · subst h12
      by_cases h34:p3=p4
      · subst h34
        by_cases h13:p1=p3
        · subst h13
          exact not4 p1 hp1a hp2b Aq Ar
        · exact h.no_4cycle h13 hab hp1a hp4a hp2b hp3b
      · have h13:p1≠p3:=fun e=>by subst e;exact not4 p1 hp1a hp2b Aq Ar
        have h14:p1≠p4:=fun e=>by subst e;exact not4 p1 hp1a hp2b Aq Bc
        exact h.no_6cycle h13 h14 h34 hbl2 hp2b hp3b Ar Bc hp4a hp1a
    · by_cases h34:p3=p4
      · subst h34
        have h31:p3≠p1:=fun e=>by subst e;exact not4 p3 hp4a hp3b Aq Ar
        have h32:p3≠p2:=fun e=>by subst e;exact not4 p3 hp4a hp3b Az Ar
        exact h.no_6cycle h31 h32 h12 hal1 hp4a hp1a Aq Az hp2b hp3b
      · by_cases h13:p1=p3
        · subst h13
          exact not4 p1 hp1a hp3b Aq Ar
        · by_cases h24:p2=p4
          · subst h24
            exact not4 p2 hp4a hp2b Az Bc
          · by_cases h14:p1=p4
            · subst h14
              have h23:p2≠p3:=fun e=>by
                subst e;exact h.no_4cycle h12 hl12 Aq Az Bc Ar
              exact h.no_6cycle h12 h13 h23 hbl1.symm Aq Az hp2b hp3b Ar Bc
            · by_cases h23:p2=p3
              · subst h23
                exact h.no_6cycle (Ne.symm h12) h24 h14 hal1.symm
                  Az Aq hp1a hp4a Bc Ar
              · exact h.no_8cycle h13 h12 (Ne.symm h23) h14 h34 h24
                  Aq Az hp2b hp3b Ar Bc hp4a hp1a
private lemma kO:Nat.Prime 5:=by decide
private lemma hB: ((6:ℕ):ZMod 5)=1-0:=by decide
private lemma hC: ((1:ℕ):ZMod 5)=1-0:=by decide
private lemma fR: ((0:ℕ):ZMod 5)=1-1:=by decide
private lemma dW: ((6:ℕ):ZMod 5)=1:=by decide
private lemma kP:
    (((33:ℕ):ZMod 5)-2* ((33-31:ℕ):ZMod 5))* ((33:ℕ):ZMod 5)≠0:=by decide
private lemma kQ:
    (((34:ℕ):ZMod 5)-2* ((34-31:ℕ):ZMod 5))* ((34:ℕ):ZMod 5)≠0:=by decide
private lemma kR {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R) (x:Fin n):
    (univ.filter (fun y=>yH R x y)).card=6:=by
  let ls:=univ.filter (fun z=>R x z=true)
  let pts:Fin n->Finset (Fin n):=fun z=> (univ.filter (fun a=>R a z=true)).erase x
  have covers:univ.filter (fun y=>yH R x y)=ls.biUnion pts:=by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,ls,pts,mem_erase]
    constructor
    · rintro ⟨hne,z,hxz,hyz⟩
      exact ⟨z,hxz,hne.symm,hyz⟩
    · rintro ⟨z,hxz,hne,hyz⟩
      exact ⟨hne.symm,z,hxz,hyz⟩
  have disj: (ls:Set (Fin n)).PairwiseDisjoint pts:=by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya':=mem_erase.mp hya
    have hyb':=mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers,Finset.card_biUnion disj]
  calc
    ∑z∈ls, (pts z).card= ∑_z∈ls,2:=by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hmem:x∈univ.filter (fun a=>R a z=true):=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hmem,h.cols z]
    _=6:=by
      rw [Finset.sum_const,smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]
private lemma dI {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y:Fin n} (hxy:yH R x y):
    ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card=1:=by
  rcases hxy with ⟨hne,z,hxz,hyz⟩
  obtain ⟨u,hux,huy,huz⟩:=h.exists_third_point hne hxz hyz
  have hxu:yH R x u:= ⟨hux.symm,z,hxz,huz⟩
  have huy':yH R u y:= ⟨huy,z,huz,hyz⟩
  have heq: (univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)= {u}:=by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨hxw,hwy⟩
      exact h.sq x y w u hne hxw (kN hwy) hxu (kN huy')
    · rintro rfl
      exact ⟨hxu,huy'⟩
  rw [heq,Finset.card_singleton]
private lemma bO {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {x y:Fin n} (hne:x≠y):
    ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card≤1:=by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter,mem_univ,true_and] at ha hb
  exact h.sq x y a b hne ha.1 (kN ha.2) hb.1 (kN hb.2)
private lemma sC {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R) (x:Fin n):
    (univ.filter (fun y=>exc R x y)).card=n-31:=by
  let N:Fin n->Finset (Fin n):=fun v=>univ.filter (fun y=>yH R v y)
  let B1:Finset (Fin n):=insert x (N x)
  have hxN:x∉N x:=fun hx=> (mem_filter.mp hx).2.1 rfl
  have hB1:B1.card=7:=by
    dsimp [B1]
    rw [Finset.card_insert_of_notMem hxN,kR h x]
  let T:Fin n->Finset (Fin n):=fun a=>N a\B1
  have Gg: ∀a∈N x, (T a).card=4:=by
    intro a ha
    have hxa:yH R x a:= (mem_filter.mp ha).2
    rcases hxa with ⟨hne,z,hxz,haz⟩
    obtain ⟨u,hux,hua,huz⟩:=h.exists_third_point hne hxz haz
    have hxu:yH R x u:= ⟨hux.symm,z,hxz,huz⟩
    have hau:yH R a u:= ⟨hua.symm,z,haz,huz⟩
    have Ie:N a∩B1= {x,u}:=by
      ext w
      simp only [mem_inter,N,B1,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨haw,rfl | hxw⟩
        · exact Or.inl rfl
        · exact Or.inr (h.sq x a w u hne hxw haw hxu hau)
      · rintro (rfl | rfl)
        · exact ⟨kN ⟨hne,z,hxz,haz⟩,Or.inl rfl⟩
        · exact ⟨hau,Or.inr hxu⟩
    have If:T a=N a\ (N a∩B1):=by
      ext w
      simp only [T,mem_sdiff,mem_inter]
      tauto
    have hsub:N a∩B1⊆N a:=Finset.inter_subset_left
    have h2: (N a∩B1).card=2:=by
      rw [Ie,Finset.card_insert_of_notMem (by simp [hux.symm]),Finset.card_singleton]
    rw [If,Finset.card_sdiff_of_subset hsub,kR h a,h2]
  have Gh: (N x:Set (Fin n)).PairwiseDisjoint T:=by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya':=mem_sdiff.mp hya
    have hyb':=mem_sdiff.mp hyb
    have hxy:x≠y:=by
      intro e
      exact hya'.2 (by simp [B1,e])
    exact hab (h.sq x y a b hxy (mem_filter.mp ha).2
      (kN (mem_filter.mp hya'.1).2)
      (mem_filter.mp hb).2
      (kN (mem_filter.mp hyb'.1).2))
  let S2:Finset (Fin n):= (N x).biUnion T
  have hS2:S2.card=24:=by
    dsimp [S2]
    rw [Finset.card_biUnion Gh]
    calc
      ∑a∈N x, (T a).card= ∑_a∈N x,4:=Finset.sum_congr rfl Gg
      _=24:=by
        rw [Finset.sum_const,smul_eq_mul]
        dsimp only [N]
        rw [kR h x]
  have Gi:Disjoint B1 S2:=by
    apply Finset.disjoint_left.mpr
    intro y hy1 hy2
    obtain ⟨a,_,hya⟩:=mem_biUnion.mp hy2
    exact (mem_sdiff.mp hya).2 hy1
  have hU: (B1∪S2).card=31:=by
    rw [Finset.card_union_of_disjoint Gi,hB1,hS2]
  have Dt:univ.filter (fun y=>exc R x y)=univ\ (B1∪S2):=by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_union,B1,S2,T,N,
      mem_insert,mem_biUnion]
    constructor
    · rintro ⟨hxy,hnl,hnw⟩
      rintro ((rfl | hly) | ⟨a,hxa,hay,_⟩)
      · exact hxy rfl
      · exact hnl hly
      · exact hnw a ⟨hxa,hay⟩
    · intro hnot
      refine ⟨fun e=>hnot (Or.inl (Or.inl e.symm)),
        fun hly=>hnot (Or.inl (Or.inr hly)),fun w ⟨hxw,hwy⟩=> ?_⟩
      by_cases hy1:y=x∨yH R x y
      · exact hnot (Or.inl hy1)
      · exact hnot (Or.inr ⟨w,hxw,hwy,hy1⟩)
  rw [Dt,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,hU]
private lemma bP {n:ℕ} (hn33:n=33∨n=34)
    {R:Fin n->Fin n->Bool} (h:sA n R):
    ∃x₀ x₁ z₀ p:Fin n,x₀≠x₁∧R x₀ z₀=true∧R x₁ z₀=true∧
      exc R x₀ p∧exc R x₁ p:=by
  let A:Matrix (Fin n) (Fin n) (ZMod 5):=
    Matrix.of (fun x y=>if yH R x y then 1 else 0)
  let F:Matrix (Fin n) (Fin n) (ZMod 5):=
    Matrix.of (fun x y=>if exc R x y then 1 else 0)
  let J:Matrix (Fin n) (Fin n) (ZMod 5):=Matrix.of (fun _ _=>1)
  have hAsq:A^2=J-F:=by
    ext x y
    rw [pow_two,Matrix.mul_apply,Matrix.sub_apply]
    simp only [A,F,J,Matrix.of_apply]
    have hsum: (∑w:Fin n, (if yH R x w then (1:ZMod 5) else 0)*
        (if yH R w y then 1 else 0))=
        (((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card:ZMod 5):=by
      rw [Finset.card_filter,Finset.sum_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1:yH R x w
      · by_cases h2:yH R w y
        · rw [if_pos h1,if_pos h2,if_pos h1,if_pos h2];simp
        · rw [if_pos h1,if_neg h2,if_pos h1,if_neg h2];simp
      · rw [if_neg h1,if_neg h1];simp
    rw [hsum]
    by_cases hxy:x=y
    · subst hxy
      have Dt: (univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w x)=
          univ.filter (fun w=>yH R x w):=by
        ext w
        simp only [mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
        exact kN
      have hnot: ¬exc R x x:=fun he=>he.1 rfl
      rw [Dt,kR h x,if_neg hnot]
      exact hB
    · by_cases hl:yH R x y
      · have hnot: ¬exc R x y:=fun he=>he.2.1 hl
        rw [dI h hl,if_neg hnot]
        exact hC
      · by_cases hw: ∃w,yH R x w∧yH R w y
        · have hnot: ¬exc R x y:=fun he=>let ⟨w,hw'⟩:=hw;he.2.2 w hw'
          have hpos:1≤ ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card:=by
            obtain ⟨w,hxw,hwy⟩:=hw
            exact Finset.card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxw⟩,hwy⟩⟩
          have hle:=bO h hxy
          have h1: ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card=1:=by
            omega
          rw [h1,if_neg hnot]
          exact hC
        · have hw': ∀w, ¬ (yH R x w∧yH R w y):=fun w h'=>hw ⟨w,h'⟩
          have he:exc R x y:= ⟨hxy,hl,hw'⟩
          have Ea: (univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)= ∅ :=by
            ext w
            simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
            exact hw' w
          rw [Ea,Finset.card_empty,if_pos he]
          exact fR
  have hAJ:A*J=J:=by
    ext x y
    simp only [Matrix.mul_apply,A,J,Matrix.of_apply,mul_one]
    have hsum: (∑w:Fin n,if yH R x w then (1:ZMod 5) else 0)=
        ((univ.filter (fun w=>yH R x w)).card:ZMod 5):=by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs<;> simp
    rw [hsum,kR h x]
    exact dW
  let k:ZMod 5:= ((n-31:ℕ):ZMod 5)
  have hFJ:F*J=k•J:=by
    ext x y
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,F,J,Matrix.of_apply,mul_one]
    have hsum: (∑w:Fin n,if exc R x w then (1:ZMod 5) else 0)=
        ((univ.filter (fun w=>exc R x w)).card:ZMod 5):=by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs<;> simp
    rw [hsum,sC h x]
  have hJF:J*F=k•J:=by
    ext x y
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,F,J,Matrix.of_apply,
      one_mul,mul_one]
    have hsum: (∑w:Fin n,if exc R w y then (1:ZMod 5) else 0)=
        ((univ.filter (fun w=>exc R y w)).card:ZMod 5):=by
      rw [Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases he:exc R w y
      · rw [if_pos he,if_pos (sB he)];simp
      · have hne: ¬exc R y w:=fun h'=>he (sB h')
        rw [if_neg he,if_neg hne];simp
    rw [hsum,sC h y]
  have hJJ:J*J= (n:ZMod 5)•J:=by
    ext x y
    simp [Matrix.mul_apply,J,nsmul_eq_mul]
  let c:ZMod 5:= (n:ZMod 5)-2*k
  have hA4:A^4=c•J+F*F:=by
    have h4:A^4=A^2*A^2:=by
      rw [show (4:ℕ)=2+2 by rfl,pow_add]
    rw [h4,hAsq]
    have hexp: (J-F)* (J-F)=J*J-J*F-F*J+F*F:=by
      rw [sub_mul,mul_sub,mul_sub]
      abel
    rw [hexp,hJJ,hJF,hFJ]
    ext x y
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,c,J,
      Matrix.of_apply]
    ring
  have hA5:A^5=c•J+A* (F*F):=by
    have h5:A^5=A*A^4:=pow_succ' A 4
    rw [h5,hA4,Matrix.mul_add,Matrix.mul_smul,hAJ]
  let:Fact (Nat.Prime 5):= ⟨kO⟩
  have htr:=ZMod.trace_pow_card A
  have htrA:Matrix.trace A=0:=by
    simp only [Matrix.trace,Matrix.diag,A,Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h=>h.1 rfl)]
  rw [htrA,zero_pow (by omega:5≠0),hA5] at htr
  have Gj:Matrix.trace (c•J+A* (F*F))=
      c* (n:ZMod 5)+Matrix.trace (A* (F*F)):=by
    rw [Matrix.trace_add,Matrix.trace_smul]
    have htrJ:Matrix.trace J= (n:ZMod 5):=by
      simp [Matrix.trace,Matrix.diag,J]
    rw [htrJ,smul_eq_mul]
  rw [Gj] at htr
  have Ir:c* (n:ZMod 5)≠0:=by
    dsimp [c,k]
    rcases hn33 with rfl | rfl
    · exact kP
    · exact kQ
  have Ig:Matrix.trace (A* (F*F))≠0:=by
    intro hz
    rw [hz,add_zero] at htr
    exact Ir htr
  have Eb: ∃x y p:Fin n,A x y* (F y p*F p x)≠0:=by
    by_contra hall
    apply Ig
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro p _
    by_contra hne
    exact hall ⟨x,y,p,hne⟩
  obtain ⟨x,y,p,hne0⟩:=Eb
  have hAxy:yH R x y:=by
    by_contra hnl
    apply hne0
    simp [A,Matrix.of_apply,hnl]
  have hFyp:exc R y p:=by
    by_contra hne
    apply hne0
    simp [F,Matrix.of_apply,hne]
  have hFpx:exc R p x:=by
    by_contra hne
    apply hne0
    simp [F,Matrix.of_apply,hne]
  rcases hAxy with ⟨Ih,z,hxz,hyz⟩
  exact ⟨x,y,z,p,Ih,hxz,hyz,sB hFpx,hFyp⟩
private def sD (p l:ℕ):Bool:=
  (p==20&& (l==26||l==24||l==25))||
  ((p==16||p==17)&&l==24)||
  ((p==18||p==19)&&l==25)||
  (decide (16≤ p∧p<20)&& (l==16+2* (p-16)||l==17+2* (p-16)))||
  (decide (p<16)&&l==16+p/2)||
  ((p==21||p==22)&&l==26)||
  (p==21&& (l==27||l==28))||
  (p==22&& (l==29||l==30))||
  (decide (23≤ p∧p<31)&&l==27+ (p-23)/2)||
  (decide (l<16)&&p==23+l/2)
private lemma fS {p l:ℕ} (h:sD p l=true):
    (p=20∧ (l=26∨l=24∨l=25))∨
    ((p=16∨p=17)∧l=24)∨
    ((p=18∨p=19)∧l=25)∨
    ((16≤ p∧p<20)∧ (l=16+2* (p-16)∨l=17+2* (p-16)))∨
    (p<16∧l=16+p/2)∨
    ((p=21∨p=22)∧l=26)∨
    (p=21∧ (l=27∨l=28))∨
    (p=22∧ (l=29∨l=30))∨
    ((23≤ p∧p<31)∧l=27+ (p-23)/2)∨
    (l<16∧p=23+l/2):=by
  unfold sD at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,or_assoc] at h
  exact h
private lemma fT {p l:ℕ} (h:sD p l=true):p<31∧l<31:=by
  have hc:=fS h
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc<;> omega
private def vY (n:ℕ) (R:Fin n->Fin n->Bool):Prop:=
  ∀p l:Fin n,sD p.val l.val=true->R p l=true
private def ptIdx (v:Fin 31):Option (Fin 3×Fin 2⊕Fin 3×Fin 2×Fin 2×Fin 2):=
  if h1:v.val<16 then
    some (Sum.inr (⟨v.val/8,by omega⟩, ⟨(v.val/4)%2,by omega⟩,
      ⟨(v.val/2)%2,by omega⟩, ⟨v.val%2,by omega⟩))
  else if h2:v.val<20 then
    let d:=v.val-16
    some (Sum.inl (⟨d/2,by omega⟩, ⟨d%2,by omega⟩))
  else if h3:v.val=20 then none
  else if h4:v.val<23 then
    some (Sum.inl (⟨2,by omega⟩, ⟨v.val-21,by omega⟩))
  else
    let d:=v.val-23
    some (Sum.inr (⟨2,by omega⟩, ⟨d/4,by omega⟩, ⟨(d/2)%2,by omega⟩, ⟨d%2,by omega⟩))
private lemma eO:Function.Injective ptIdx:=by
  intro a b eq
  revert a b eq
  decide
private def lnIdx (v:Fin 31):Option (Fin 3×Fin 2⊕Fin 3×Fin 2×Fin 2×Fin 2):=
  if h1:v.val<16 then
    some (Sum.inr (⟨1+v.val/8,by omega⟩, ⟨(v.val/4)%2,by omega⟩,
      ⟨(v.val/2)%2,by omega⟩, ⟨v.val%2,by omega⟩))
  else if h2:v.val<24 then
    let d:=v.val-16
    some (Sum.inr (⟨0,by omega⟩, ⟨d/4,by omega⟩, ⟨(d/2)%2,by omega⟩, ⟨d%2,by omega⟩))
  else if h3:v.val<26 then
    some (Sum.inl (⟨0,by omega⟩, ⟨v.val-24,by omega⟩))
  else if h4:v.val=26 then none
  else
    let d:=v.val-27
    some (Sum.inl (⟨1+d/2,by omega⟩, ⟨d%2,by omega⟩))
private lemma eP:Function.Injective lnIdx:=by
  intro a b eq
  revert a b eq
  decide
private lemma mR {n:ℕ} {P:Fin n->Bool} {r:Fin n}
    (Bh: (univ.filter (fun x=>P x=true)).card=3) (hr:P r=true):
    ∃a b:Fin n,a≠b∧a≠r∧b≠r∧P a=true∧P b=true:=by
  let s:= (univ.filter (fun x=>P x=true)).erase r
  have hs:s.card=2:=by
    dsimp [s]
    have hmem:r∈univ.filter (fun x=>P x=true):=mem_filter.mpr ⟨mem_univ _,hr⟩
    rw [Finset.card_erase_of_mem hmem,Bh]
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0< s.card by omega)
  have hs': (s.erase a).card=1:=by
    rw [Finset.card_erase_of_mem ha,hs]
  obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0< (s.erase a).card by omega)
  have hb':=mem_erase.mp hb
  have ha':=mem_erase.mp ha
  have hb2:=mem_erase.mp hb'.2
  exact ⟨a,b,hb'.1.symm,ha'.1,hb2.1, (mem_filter.mp ha'.2).2, (mem_filter.mp hb2.2).2⟩
private lemma bH {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    (r:Fin n) (L0:Fin 3->Fin n)
    (Da:Function.Injective L0)
    (As: ∀i,R r (L0 i)=true)
    (P1:Fin 3->Fin 2->Fin n)
    (Ax: ∀i j,P1 i j≠r)
    (Bj: ∀i,P1 i 0≠P1 i 1)
    (Am: ∀i j,R (P1 i j) (L0 i)=true)
    (L1:Fin 3->Fin 2->Fin 2->Fin n)
    (Bd: ∀i j k,L1 i j k≠L0 i)
    (Au: ∀i j,L1 i j 0≠L1 i j 1)
    (Ak: ∀i j k,R (P1 i j) (L1 i j k)=true)
    (P2:Fin 3->Fin 2->Fin 2->Fin 2->Fin n)
    (Bk: ∀i j k m,P2 i j k m≠P1 i j)
    (Ay: ∀i j k,P2 i j k 0≠P2 i j k 1)
    (An: ∀i j k m,R (P2 i j k m) (L1 i j k)=true):
    let f:Option (Fin 3×Fin 2⊕Fin 3×Fin 2×Fin 2×Fin 2)->Fin n
      | none=>r
      | some (Sum.inl (i,j))=>P1 i j
      | some (Sum.inr (i,j,k,m))=>P2 i j k m
    Function.Injective f:=by
  intro f
  have Db: ∀i1 j1 i2 j2,P1 i1 j1=P1 i2 j2->i1=i2∧j1=j2:=by
    intro i1 j1 i2 j2 eq
    have hi:i1=i2:=by
      apply Da
      exact h.pair r (P1 i1 j1) (L0 i1) (L0 i2) (Ax i1 j1).symm
        (As i1) (Am i1 j1) (As i2) (eq.symm▸Am i2 j2)
    subst hi
    refine ⟨rfl, ?_⟩
    fin_cases j1<;> fin_cases j2
    · rfl
    · exact (Bj i1 eq).elim
    · exact (Bj i1 eq.symm).elim
    · rfl
  have Cl: ∀i j k m,P2 i j k m≠r:=by
    intro i j k m eq
    exact Bd i j k (h.pair (P1 i j) r (L1 i j k) (L0 i) (Ax i j)
      (Ak i j k) (eq▸An i j k m) (Am i j) (As i))
  have Cv: ∀i j k m i' j',P2 i j k m≠P1 i' j':=by
    intro i j k m i' j' eq
    by_cases Du:i=i'∧j=j'
    · rcases Du with ⟨rfl,rfl⟩
      exact Bk i j k m eq
    · have hne1:P1 i j≠P1 i' j':=fun e=>Du (Db i j i' j' e)
      by_cases hi:i=i'
      · subst hi
        exact Bd i j k (h.pair (P1 i j) (P1 i j') (L1 i j k) (L0 i) hne1
          (Ak i j k) (eq▸An i j k m) (Am i j) (Am i j'))
      · exact h.no_6cycle (Ax i j).symm (Ax i' j').symm hne1
          (Bd i j k).symm (As i) (Am i j) (Ak i j k)
          (eq▸An i j k m) (Am i' j') (As i')
  have Gk: ∀i1 j1 k1 m1 i2 j2 k2 m2,
      P2 i1 j1 k1 m1=P2 i2 j2 k2 m2->i1=i2∧j1=j2∧k1=k2∧m1=m2:=by
    intro i1 j1 k1 m1 i2 j2 k2 m2 eq
    have hp1:P1 i1 j1=P1 i2 j2:=
      h.sq r (P2 i1 j1 k1 m1) (P1 i1 j1) (P1 i2 j2) (Cl i1 j1 k1 m1).symm
        ⟨(Ax i1 j1).symm,L0 i1,As i1,Am i1 j1⟩
        ⟨Bk i1 j1 k1 m1,L1 i1 j1 k1,An i1 j1 k1 m1,Ak i1 j1 k1⟩
        ⟨(Ax i2 j2).symm,L0 i2,As i2,Am i2 j2⟩
        ⟨eq.symm▸Bk i2 j2 k2 m2,L1 i2 j2 k2,eq.symm▸An i2 j2 k2 m2,Ak i2 j2 k2⟩
    obtain ⟨rfl,rfl⟩:=Db i1 j1 i2 j2 hp1
    have hk:k1=k2:=by
      have hl:L1 i1 j1 k1=L1 i1 j1 k2:=
        h.pair (P1 i1 j1) (P2 i1 j1 k1 m1) (L1 i1 j1 k1) (L1 i1 j1 k2)
          (Bk i1 j1 k1 m1).symm (Ak i1 j1 k1) (An i1 j1 k1 m1)
          (Ak i1 j1 k2) (eq.symm▸An i1 j1 k2 m2)
      fin_cases k1<;> fin_cases k2
      · rfl
      · exact (Au i1 j1 hl).elim
      · exact (Au i1 j1 hl.symm).elim
      · rfl
    subst hk
    refine ⟨rfl,rfl,rfl, ?_⟩
    fin_cases m1<;> fin_cases m2
    · rfl
    · exact (Ay i1 j1 k1 eq).elim
    · exact (Ay i1 j1 k1 eq.symm).elim
    · rfl
  intro a b eq
  match a,b,eq with
  | none,none,_=>rfl
  | none,some (Sum.inl (i2,j2)),eq=>exact (Ax i2 j2 eq.symm).elim
  | none,some (Sum.inr (i2,j2,k2,m2)),eq=>exact (Cl i2 j2 k2 m2 eq.symm).elim
  | some (Sum.inl (i1,j1)),none,eq=>exact (Ax i1 j1 eq).elim
  | some (Sum.inl (i1,j1)),some (Sum.inl (i2,j2)),eq=>
    obtain ⟨rfl,rfl⟩:=Db i1 j1 i2 j2 eq;rfl
  | some (Sum.inl (i1,j1)),some (Sum.inr (i2,j2,k2,m2)),eq=>
    exact (Cv i2 j2 k2 m2 i1 j1 eq.symm).elim
  | some (Sum.inr (i1,j1,k1,m1)),none,eq=>exact (Cl i1 j1 k1 m1 eq).elim
  | some (Sum.inr (i1,j1,k1,m1)),some (Sum.inl (i2,j2)),eq=>
    exact (Cv i1 j1 k1 m1 i2 j2 eq).elim
  | some (Sum.inr (i1,j1,k1,m1)),some (Sum.inr (i2,j2,k2,m2)),eq=>
    obtain ⟨rfl,rfl,rfl,rfl⟩:=Gk i1 j1 k1 m1 i2 j2 k2 m2 eq;rfl
private lemma bU {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R)
    (x₀ x₁ z₀:Fin n) (hx01:x₀≠x₁) (hx0z:R x₀ z₀=true) (hx1z:R x₁ z₀=true)
    (pstar:Option (Fin n))
    (Fa: ∀p,pstar=some p->exc R x₀ p∧exc R x₁ p):
    ∃σ τ:Equiv.Perm (Fin n),
      let R':=fun x z=>R (σ x) (τ z)
      sA n R'∧vY n R'∧
      (∀p,pstar=some p-> ∀l:Fin n,l.val<8->R' ⟨31,by omega⟩ l=false):=by
  classical
  obtain ⟨l24,l25,Dc,Dd,De,Df,Dg⟩:=
    mR (h.rows x₀) hx0z
  let L0 (i:Fin 3):Fin n:=match i.val with | 0=>l24 | 1=>l25 | _=>z₀
  have Da:Function.Injective L0:=by
    intro a b e
    fin_cases a<;> fin_cases b<;> dsimp [L0] at e
    · rfl
    · exact (Dc e).elim
    · exact (Dd e).elim
    · exact (Dc e.symm).elim
    · rfl
    · exact (De e).elim
    · exact (Dd e.symm).elim
    · exact (De e.symm).elim
    · rfl
  have As: ∀i,R x₀ (L0 i)=true:=by
    intro i;fin_cases i
    · exact Df
    · exact Dg
    · exact hx0z
  obtain ⟨p16,p17,Gl,Gm,Gn,h16_24,h17_24⟩:=
    mR (h.cols l24) Df
  obtain ⟨p18,p19,Go,Gp,Gq,h18_25,h19_25⟩:=
    mR (h.cols l25) Dg
  obtain ⟨p22,Dh,Di,h22_26⟩:=h.exists_third_point hx01 hx0z hx1z
  let P1 (i:Fin 3) (j:Fin 2):Fin n:=
    match i.val,j.val with
    | 0,0=>p16 | 0,_=>p17
    | 1,0=>p18 | 1,_=>p19
    | _,0=>x₁ | _,_=>p22
  have Dj: ∀i j,P1 i j≠x₀:=by
    intro i j;fin_cases i<;> fin_cases j
    · exact Gm
    · exact Gn
    · exact Gp
    · exact Gq
    · exact hx01.symm
    · exact Dh
  have Bj: ∀i,P1 i 0≠P1 i 1:=by
    intro i;fin_cases i
    · exact Gl
    · exact Go
    · exact Di.symm
  have Am: ∀i j,R (P1 i j) (L0 i)=true:=by
    intro i j;fin_cases i<;> fin_cases j
    · exact h16_24
    · exact h17_24
    · exact h18_25
    · exact h19_25
    · exact hx1z
    · exact h22_26
  have Ec: ∀i j,∃a b:Fin n,a≠b∧a≠L0 i∧b≠L0 i∧
      R (P1 i j) a=true∧R (P1 i j) b=true:=
    fun i j=>mR (h.rows (P1 i j)) (Am i j)
  let L1a (i:Fin 3) (j:Fin 2):Fin n:=Classical.choose (Ec i j)
  let L1b (i:Fin 3) (j:Fin 2):Fin n:=Classical.choose (Classical.choose_spec (Ec i j))
  have Bm (i:Fin 3) (j:Fin 2):
      L1a i j≠L1b i j∧L1a i j≠L0 i∧L1b i j≠L0 i∧
      R (P1 i j) (L1a i j)=true∧R (P1 i j) (L1b i j)=true:=
    Classical.choose_spec (Classical.choose_spec (Ec i j))
  let L1 (i:Fin 3) (j:Fin 2) (k:Fin 2):Fin n:=match k.val with | 0=>L1a i j | _=>L1b i j
  have Bd: ∀i j k,L1 i j k≠L0 i:=by
    intro i j k;fin_cases k
    · exact (Bm i j).2.1
    · exact (Bm i j).2.2.1
  have Au: ∀i j,L1 i j 0≠L1 i j 1:=fun i j=> (Bm i j).1
  have Ak: ∀i j k,R (P1 i j) (L1 i j k)=true:=by
    intro i j k;fin_cases k
    · exact (Bm i j).2.2.2.1
    · exact (Bm i j).2.2.2.2
  have Ed: ∀i j k,∃a b:Fin n,a≠b∧a≠P1 i j∧b≠P1 i j∧
      R a (L1 i j k)=true∧R b (L1 i j k)=true:=
    fun i j k=>mR (h.cols (L1 i j k)) (Ak i j k)
  let P2a (i:Fin 3) (j k:Fin 2):Fin n:=Classical.choose (Ed i j k)
  let P2b (i:Fin 3) (j k:Fin 2):Fin n:=
    Classical.choose (Classical.choose_spec (Ed i j k))
  have Bn (i:Fin 3) (j k:Fin 2):
      P2a i j k≠P2b i j k∧P2a i j k≠P1 i j∧P2b i j k≠P1 i j∧
      R (P2a i j k) (L1 i j k)=true∧R (P2b i j k) (L1 i j k)=true:=
    Classical.choose_spec (Classical.choose_spec (Ed i j k))
  let P2 (i:Fin 3) (j k m:Fin 2):Fin n:=match m.val with | 0=>P2a i j k | _=>P2b i j k
  have Bk: ∀i j k m,P2 i j k m≠P1 i j:=by
    intro i j k m;fin_cases m
    · exact (Bn i j k).2.1
    · exact (Bn i j k).2.2.1
  have Ay: ∀i j k,P2 i j k 0≠P2 i j k 1:=fun i j k=> (Bn i j k).1
  have An: ∀i j k m,R (P2 i j k m) (L1 i j k)=true:=by
    intro i j k m;fin_cases m
    · exact (Bn i j k).2.2.2.1
    · exact (Bn i j k).2.2.2.2
  have Fb: ∀j k m,∃a b:Fin n,a≠b∧a≠L1 2 j k∧b≠L1 2 j k∧
      R (P2 2 j k m) a=true∧R (P2 2 j k m) b=true:=
    fun j k m=>mR (h.rows (P2 2 j k m)) (An 2 j k m)
  let Ba (j k m:Fin 2):Fin n:=Classical.choose (Fb j k m)
  let Bb (j k m:Fin 2):Fin n:=Classical.choose (Classical.choose_spec (Fb j k m))
  have By (j k m:Fin 2):
      Ba j k m≠Bb j k m∧Ba j k m≠L1 2 j k∧Bb j k m≠L1 2 j k∧
      R (P2 2 j k m) (Ba j k m)=true∧R (P2 2 j k m) (Bb j k m)=true:=
    Classical.choose_spec (Classical.choose_spec (Fb j k m))
  let Bleaf (j k m t:Fin 2):Fin n:=match t.val with | 0=>Ba j k m | _=>Bb j k m
  have Ht: ∀j k m t,Bleaf j k m t≠L1 2 j k:=by
    intro j k m t;fin_cases t
    · exact (By j k m).2.1
    · exact (By j k m).2.2.1
  have Dv: ∀j k m,Bleaf j k m 0≠Bleaf j k m 1:=fun j k m=> (By j k m).1
  have Dk: ∀j k m t,R (P2 2 j k m) (Bleaf j k m t)=true:=by
    intro j k m t;fin_cases t
    · exact (By j k m).2.2.2.1
    · exact (By j k m).2.2.2.2
  let ptF:Option (Fin 3×Fin 2⊕Fin 3×Fin 2×Fin 2×Fin 2)->Fin n
    | none=>x₀
    | some (Sum.inl (i,j))=>P1 i j
    | some (Sum.inr (i,j,k,m))=>P2 i j k m
  have Fc:Function.Injective ptF:=
    bH h x₀ L0 Da As P1 Dj Bj Am
      L1 Bd Au Ak P2 Bk Ay An
  let pt31:Fin 31->Fin n:=ptF∘ptIdx
  have Cd:Function.Injective pt31:=Fc.comp eO
  let Q0 (i:Fin 3):Fin n:=match i.val with | 0=>x₀ | 1=>x₁ | _=>p22
  have Gr:Function.Injective Q0:=by
    intro a b e
    fin_cases a<;> fin_cases b<;> dsimp [Q0] at e
    · rfl
    · exact (hx01 e).elim
    · exact (Dh e.symm).elim
    · exact (hx01 e.symm).elim
    · rfl
    · exact (Di e.symm).elim
    · exact (Dh e).elim
    · exact (Di e).elim
    · rfl
  have Gs: ∀i,R (Q0 i) z₀=true:=by
    intro i;fin_cases i
    · exact hx0z
    · exact hx1z
    · exact h22_26
  let LL1 (i:Fin 3) (j:Fin 2):Fin n:=
    match i.val with
    | 0=>match j.val with | 0=>l24 | _=>l25
    | 1=>L1 2 0 j
    | _=>L1 2 1 j
  have Gt: ∀i j,LL1 i j≠z₀:=by
    intro i j;fin_cases i<;> fin_cases j
    · exact Dd
    · exact De
    · exact Bd 2 0 0
    · exact Bd 2 0 1
    · exact Bd 2 1 0
    · exact Bd 2 1 1
  have Ee: ∀i,LL1 i 0≠LL1 i 1:=by
    intro i;fin_cases i
    · exact Dc
    · exact Au 2 0
    · exact Au 2 1
  have Fd: ∀i j,R (Q0 i) (LL1 i j)=true:=by
    intro i j;fin_cases i<;> fin_cases j
    · exact Df
    · exact Dg
    · exact Ak 2 0 0
    · exact Ak 2 0 1
    · exact Ak 2 1 0
    · exact Ak 2 1 1
  let QQ1 (i:Fin 3) (j k:Fin 2):Fin n:=
    match i.val with
    | 0=>P1 ⟨j.val,by omega⟩ k
    | 1=>P2 2 0 j k
    | _=>P2 2 1 j k
  have Gu: ∀i j k,QQ1 i j k≠Q0 i:=by
    intro i j k;fin_cases i
    · exact Dj ⟨j.val,by omega⟩ k
    · exact Bk 2 0 j k
    · exact Bk 2 1 j k
  have Ef: ∀i j,QQ1 i j 0≠QQ1 i j 1:=by
    intro i j;fin_cases i
    · exact Bj ⟨j.val,by omega⟩
    · exact Ay 2 0 j
    · exact Ay 2 1 j
  have Fe: ∀i j k,R (QQ1 i j k) (LL1 i j)=true:=by
    intro i j k;fin_cases i
    · fin_cases j
      · exact Am 0 k
      · exact Am 1 k
    · exact An 2 0 j k
    · exact An 2 1 j k
  let LL2 (i:Fin 3) (j k m:Fin 2):Fin n:=
    match i.val with
    | 0=>L1 ⟨j.val,by omega⟩ k m
    | 1=>Bleaf 0 j k m
    | _=>Bleaf 1 j k m
  have Gv: ∀i j k m,LL2 i j k m≠LL1 i j:=by
    intro i j k m;fin_cases i
    · fin_cases j
      · exact Bd 0 k m
      · exact Bd 1 k m
    · exact Ht 0 j k m
    · exact Ht 1 j k m
  have Eg: ∀i j k,LL2 i j k 0≠LL2 i j k 1:=by
    intro i j k;fin_cases i
    · exact Au ⟨j.val,by omega⟩ k
    · exact Dv 0 j k
    · exact Dv 1 j k
  have Ff: ∀i j k m,R (QQ1 i j k) (LL2 i j k m)=true:=by
    intro i j k m;fin_cases i
    · exact Ak ⟨j.val,by omega⟩ k m
    · exact Dk 0 j k m
    · exact Dk 1 j k m
  let lnF:Option (Fin 3×Fin 2⊕Fin 3×Fin 2×Fin 2×Fin 2)->Fin n
    | none=>z₀
    | some (Sum.inl (i,j))=>LL1 i j
    | some (Sum.inr (i,j,k,m))=>LL2 i j k m
  have Fg:Function.Injective lnF:=
    bH h.transpose z₀ Q0 Gr Gs LL1 Gt Ee Fd
      QQ1 Gu Ef Fe LL2 Gv Eg Ff
  let ln31:Fin 31->Fin n:=lnF∘lnIdx
  have Ex:Function.Injective ln31:=Fg.comp eP
  have Fh: ∀v (hv:v<16),pt31 ⟨v,by omega⟩=
      P2 ⟨v/8,by omega⟩ ⟨(v/4)%2,by omega⟩ ⟨(v/2)%2,by omega⟩ ⟨v%2,by omega⟩:=by
    intro v hv;simp [pt31,ptF,ptIdx,hv]
  have Cw: ∀v (h1:16≤ v) (h2:v<20),pt31 ⟨v,by omega⟩=
      P1 ⟨(v-16)/2,by omega⟩ ⟨(v-16)%2,by omega⟩:=by
    intro v h1 h2;simp [pt31,ptF,ptIdx,show ¬ (v<16) by omega,h2]
  have Ce: ∀v (h1:23≤ v) (h2:v<31),pt31 ⟨v,by omega⟩=
      P2 2 ⟨(v-23)/4,by omega⟩ ⟨((v-23)/2)%2,by omega⟩ ⟨(v-23)%2,by omega⟩:=by
    intro v h1 h2
    simp [pt31,ptF,ptIdx,show ¬ (v<16) by omega,show ¬ (v<20) by omega,
      show v≠20 by omega,show ¬ (v<23) by omega]
  have Dw: ∀v (hv:v<16),ln31 ⟨v,by omega⟩=
      Bleaf ⟨v/8,by omega⟩ ⟨(v/4)%2,by omega⟩ ⟨(v/2)%2,by omega⟩ ⟨v%2,by omega⟩:=by
    intro v hv
    simp only [ln31,Function.comp_apply,lnIdx,hv, ↓reduceDIte,lnF,LL2]
    by_cases h8:v<8
    · have hq0:v/8=0:=by omega
      have hq1:1+v/8=1:=by omega
      have hf0: (⟨v/8,by omega⟩:Fin 2)=0:=Fin.ext hq0
      rw [hq1,hf0];rfl
    · have hq1:v/8=1:=by omega
      have hq2:1+v/8=2:=by omega
      have hf1: (⟨v/8,by omega⟩:Fin 2)=1:=Fin.ext hq1
      rw [hq2,hf1];rfl
  have Cf: ∀v (h1:16≤ v) (h2:v<24),ln31 ⟨v,by omega⟩=
      L1 ⟨(v-16)/4,by omega⟩ ⟨((v-16)/2)%2,by omega⟩ ⟨(v-16)%2,by omega⟩:=by
    intro v h1 h2
    simp [ln31,lnF,lnIdx,LL2,show ¬ (v<16) by omega,h2]
  have Cx: ∀v (h1:27≤ v) (h2:v<31),ln31 ⟨v,by omega⟩=
      L1 2 ⟨(v-27)/2,by omega⟩ ⟨(v-27)%2,by omega⟩:=by
    intro v h1 h2
    simp only [ln31,Function.comp_apply,lnIdx,show ¬ (v<16) by omega,
      show ¬ (v<24) by omega,show ¬ (v<26) by omega,show v≠26 by omega,
      ↓reduceDIte,lnF,LL1]
    by_cases h29:v<29
    · have hq0: (v-27)/2=0:=by omega
      have hq1:1+ (v-27)/2=1:=by omega
      have hf0: (⟨(v-27)/2,by omega⟩:Fin 2)=0:=Fin.ext hq0
      rw [hq1,hf0];rfl
    · have hq1: (v-27)/2=1:=by omega
      have hq2:1+ (v-27)/2=2:=by omega
      have hf1: (⟨(v-27)/2,by omega⟩:Fin 2)=1:=Fin.ext hq1
      rw [hq2,hf1];rfl
  let embed31 (i:Fin 31):Fin n:= ⟨i.val,by omega⟩
  have Bz:Function.Injective embed31:=fun a b e=>
    Fin.ext (congrArg (Fin.val:Fin n->ℕ) e)
  obtain ⟨τ,hτ⟩:=Equiv.Perm.exists_extending_pair embed31 ln31 Bz Ex
  have hσ_ex: ∃σ:Equiv.Perm (Fin n),
      (∀i:Fin 31,σ (embed31 i)=pt31 i)∧
      (∀p,pstar=some p->σ ⟨31,by omega⟩=p):=by
    cases hp:pstar with
    | none=>
      obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair embed31 pt31 Bz Cd
      exact ⟨σ,hσ,fun _ he=>by cases he⟩
    | some p=>
      have Dl:=Fa p hp
      have Cj: ∀i:Fin 31,pt31 i≠p:=by
        intro i eq
        have Fi:pt31 i=x₀∨yH R x₀ (pt31 i)∨
            ∃w,yH R x₀ w∧yH R w (pt31 i):=by
          dsimp only [pt31,Function.comp_apply]
          cases hidx:ptIdx i with
          | none=>exact Or.inl rfl
          | some s=>
            cases s with
            | inl ab=>
              rcases ab with ⟨a,b⟩
              exact Or.inr (Or.inl ⟨(Dj a b).symm,L0 a,As a,Am a b⟩)
            | inr abcd=>
              rcases abcd with ⟨a,b,c,d⟩
              exact Or.inr (Or.inr ⟨P1 a b,
                ⟨(Dj a b).symm,L0 a,As a,Am a b⟩,
                ⟨(Bk a b c d).symm,L1 a b c,Ak a b c,An a b c d⟩⟩)
        rw [eq] at Fi
        rcases Fi with h0 | h1 | ⟨w,hw1,hw2⟩
        · exact Dl.1.1 h0.symm
        · exact Dl.1.2.1 h1
        · exact Dl.1.2.2 w ⟨hw1,hw2⟩
      let embed32 (i:Fin 32):Fin n:= ⟨i.val,by omega⟩
      have Dm:Function.Injective embed32:=fun a b e=>
        Fin.ext (congrArg (Fin.val:Fin n->ℕ) e)
      let pt32 (i:Fin 32):Fin n:=
        if hi:i.val<31 then pt31 ⟨i.val,hi⟩ else p
      have Ey:Function.Injective pt32:=by
        intro a b e
        dsimp [pt32] at e
        split_ifs at e with ha hb hb
        · exact Fin.ext (congrArg (Fin.val:Fin 31->ℕ) (Cd e))
        · exact (Cj ⟨a.val,ha⟩ e).elim
        · exact (Cj ⟨b.val,hb⟩ e.symm).elim
        · exact Fin.ext (by omega)
      obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair embed32 pt32 Dm Ey
      refine ⟨σ,fun i=> ?_,fun q hq=> ?_⟩
      · have h1:=hσ ⟨i.val,by omega⟩
        simpa [embed32,embed31,pt32,i.isLt] using h1
      · cases hq
        have h1:=hσ ⟨31,by omega⟩
        simpa [embed32,pt32] using h1
  obtain ⟨σ,hσ,hσ31⟩:=hσ_ex
  refine ⟨σ,τ,h.perm σ τ, ?_, ?_⟩
  ·
    intro x z hte
    obtain ⟨hx31,hz31⟩:=fT hte
    have hσx:σ x=pt31 ⟨x.val,hx31⟩:=by
      have hxe:embed31 ⟨x.val,hx31⟩=x:=Fin.ext rfl
      exact (congrArg σ hxe.symm).trans (hσ ⟨x.val,hx31⟩)
    have hτz:τ z=ln31 ⟨z.val,hz31⟩:=by
      have hze:embed31 ⟨z.val,hz31⟩=z:=Fin.ext rfl
      exact (congrArg τ hze.symm).trans (hτ ⟨z.val,hz31⟩)
    change R (σ x) (τ z)=true
    rw [hσx,hτz]
    rcases fS hte with
      ⟨hx,hz | hz | hz⟩ | ⟨hx | hx,hz⟩ | ⟨hx | hx,hz⟩ |
      ⟨⟨hx1,hx2⟩,hz | hz⟩ | ⟨hx,hz⟩ | ⟨hx | hx,hz⟩ | ⟨hx,hz | hz⟩ | ⟨hx,hz | hz⟩ |
      ⟨⟨hx1,hx2⟩,hz⟩ | ⟨hz,hx⟩
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨20,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨26,by omega⟩ from Fin.ext hz];exact hx0z
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨20,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨24,by omega⟩ from Fin.ext hz];exact Df
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨20,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨25,by omega⟩ from Fin.ext hz];exact Dg
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨16,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨24,by omega⟩ from Fin.ext hz,
          show pt31 ⟨16,by omega⟩=p16 by simp [pt31,ptF,ptIdx,P1]];exact h16_24
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨17,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨24,by omega⟩ from Fin.ext hz,
          show pt31 ⟨17,by omega⟩=p17 by simp [pt31,ptF,ptIdx,P1]];exact h17_24
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨18,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨25,by omega⟩ from Fin.ext hz,
          show pt31 ⟨18,by omega⟩=p18 by simp [pt31,ptF,ptIdx,P1]];exact h18_25
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨19,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨25,by omega⟩ from Fin.ext hz,
          show pt31 ⟨19,by omega⟩=p19 by simp [pt31,ptF,ptIdx,P1]];exact h19_25
    · rw [Cw x.val hx1 hx2,Cf z.val (by omega) (by omega),
          show (⟨(z.val-16)/4,by omega⟩:Fin 3)= ⟨(x.val-16)/2,by omega⟩ from
            Fin.ext (show (z.val-16)/4= (x.val-16)/2 by omega),
          show (⟨((z.val-16)/2)%2,by omega⟩:Fin 2)= ⟨(x.val-16)%2,by omega⟩ from
            Fin.ext (show ((z.val-16)/2)%2= (x.val-16)%2 by omega)]
      exact Ak _ _ _
    · rw [Cw x.val hx1 hx2,Cf z.val (by omega) (by omega),
          show (⟨(z.val-16)/4,by omega⟩:Fin 3)= ⟨(x.val-16)/2,by omega⟩ from
            Fin.ext (show (z.val-16)/4= (x.val-16)/2 by omega),
          show (⟨((z.val-16)/2)%2,by omega⟩:Fin 2)= ⟨(x.val-16)%2,by omega⟩ from
            Fin.ext (show ((z.val-16)/2)%2= (x.val-16)%2 by omega)]
      exact Ak _ _ _
    · rw [Fh x.val hx,Cf z.val (by omega) (by omega),
          show (⟨(z.val-16)/4,by omega⟩:Fin 3)= ⟨x.val/8,by omega⟩ from
            Fin.ext (show (z.val-16)/4=x.val/8 by omega),
          show (⟨((z.val-16)/2)%2,by omega⟩:Fin 2)= ⟨(x.val/4)%2,by omega⟩ from
            Fin.ext (show ((z.val-16)/2)%2= (x.val/4)%2 by omega),
          show (⟨(z.val-16)%2,by omega⟩:Fin 2)= ⟨(x.val/2)%2,by omega⟩ from
            Fin.ext (show (z.val-16)%2= (x.val/2)%2 by omega)]
      exact An _ _ _ _
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨21,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨26,by omega⟩ from Fin.ext hz];exact hx1z
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨22,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨26,by omega⟩ from Fin.ext hz];exact h22_26
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨21,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨27,by omega⟩ from Fin.ext hz,
          show ln31 ⟨27,by omega⟩=L1 2 0 0 by simp [ln31,lnF,lnIdx,LL1]];exact Ak 2 0 0
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨21,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨28,by omega⟩ from Fin.ext hz,
          show ln31 ⟨28,by omega⟩=L1 2 0 1 by simp [ln31,lnF,lnIdx,LL1]];exact Ak 2 0 1
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨22,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨29,by omega⟩ from Fin.ext hz,
          show ln31 ⟨29,by omega⟩=L1 2 1 0 by simp [ln31,lnF,lnIdx,LL1]];exact Ak 2 1 0
    · rw [show (⟨x.val,hx31⟩:Fin 31)= ⟨22,by omega⟩ from Fin.ext hx,
          show (⟨z.val,hz31⟩:Fin 31)= ⟨30,by omega⟩ from Fin.ext hz,
          show ln31 ⟨30,by omega⟩=L1 2 1 1 by simp [ln31,lnF,lnIdx,LL1]];exact Ak 2 1 1
    · rw [Ce x.val hx1 hx2,Cx z.val (by omega) (by omega),
          show (⟨(z.val-27)/2,by omega⟩:Fin 2)= ⟨(x.val-23)/4,by omega⟩ from
            Fin.ext (show (z.val-27)/2= (x.val-23)/4 by omega),
          show (⟨(z.val-27)%2,by omega⟩:Fin 2)= ⟨((x.val-23)/2)%2,by omega⟩ from
            Fin.ext (show (z.val-27)%2= ((x.val-23)/2)%2 by omega)]
      exact An 2 _ _ _
    · rw [Ce x.val (by omega) (by omega),Dw z.val hz,
          show (⟨(x.val-23)/4,by omega⟩:Fin 2)= ⟨z.val/8,by omega⟩ from
            Fin.ext (show (x.val-23)/4=z.val/8 by omega),
          show (⟨((x.val-23)/2)%2,by omega⟩:Fin 2)= ⟨(z.val/4)%2,by omega⟩ from
            Fin.ext (show ((x.val-23)/2)%2= (z.val/4)%2 by omega),
          show (⟨(x.val-23)%2,by omega⟩:Fin 2)= ⟨(z.val/2)%2,by omega⟩ from
            Fin.ext (show (x.val-23)%2= (z.val/2)%2 by omega)]
      exact Dk _ _ _ _
  ·
    intro p hp l hl8
    have hsp:σ ⟨31,by omega⟩=p:=hσ31 p hp
    have Fj:exc R x₁ p:= (Fa p hp).2
    change R (σ ⟨31,by omega⟩) (τ l)=false
    cases hinc:R (σ ⟨31,by omega⟩) (τ l)
    · rfl
    · exfalso
      rw [hsp] at hinc
      have hl31:l.val<31:=by omega
      have hτl:τ l=ln31 ⟨l.val,hl31⟩:=by
        have hle:embed31 ⟨l.val,hl31⟩=l:=Fin.ext rfl
        exact (congrArg τ hle.symm).trans (hτ ⟨l.val,hl31⟩)
      rw [hτl] at hinc
      let w:Fin n:=pt31 ⟨23+l.val/2,by omega⟩
      let par:Fin n:=ln31 ⟨27+l.val/4,by omega⟩
      have Fk:x₁≠w:=by
        have h21:pt31 ⟨21,by omega⟩=x₁:=rfl
        rw [<-h21]
        intro e
        have hfe:=congrArg Fin.val (Cd e)
        dsimp at hfe
        omega
      have Hu:w=P2 2 0 ⟨l.val/4,by omega⟩ ⟨(l.val/2)%2,by omega⟩:=by
        dsimp [w]
        rw [Ce (23+l.val/2) (by omega) (by omega),
            show (⟨(23+l.val/2-23)/4,by omega⟩:Fin 2)=0 from
              Fin.ext (show (23+l.val/2-23)/4=0 by omega),
            show (⟨((23+l.val/2-23)/2)%2,by omega⟩:Fin 2)= ⟨l.val/4,by omega⟩ from
              Fin.ext (show ((23+l.val/2-23)/2)%2=l.val/4 by omega),
            show (⟨(23+l.val/2-23)%2,by omega⟩:Fin 2)= ⟨(l.val/2)%2,by omega⟩ from
              Fin.ext (show (23+l.val/2-23)%2= (l.val/2)%2 by omega)]
      have Et:par=L1 2 0 ⟨l.val/4,by omega⟩:=by
        dsimp [par]
        rw [Cx (27+l.val/4) (by omega) (by omega),
            show (⟨(27+l.val/4-27)/2,by omega⟩:Fin 2)=0 from
              Fin.ext (show (27+l.val/4-27)/2=0 by omega),
            show (⟨(27+l.val/4-27)%2,by omega⟩:Fin 2)= ⟨l.val/4,by omega⟩ from
              Fin.ext (show (27+l.val/4-27)%2=l.val/4 by omega)]
      have Is:ln31 ⟨l.val,hl31⟩=Bleaf 0 ⟨l.val/4,by omega⟩
          ⟨(l.val/2)%2,by omega⟩ ⟨l.val%2,by omega⟩:=by
        rw [Dw l.val (by omega),
            show (⟨l.val/8,by omega⟩:Fin 2)=0 from
              Fin.ext (show l.val/8=0 by omega),
            show (⟨(l.val/4)%2,by omega⟩:Fin 2)= ⟨l.val/4,by omega⟩ from
              Fin.ext (show (l.val/4)%2=l.val/4 by omega)]
      have Cy:R w par=true:=by rw [Hu,Et];exact An 2 0 _ _
      have Cm:R x₁ par=true:=by rw [Et];exact Ak 2 0 _
      have Gw:R w (ln31 ⟨l.val,hl31⟩)=true:=by rw [Hu,Is];exact Dk 0 _ _ _
      have Gx:w≠p:=by
        intro e
        exact Fj.2.1 ⟨Fj.1,par,Cm,e▸Cy⟩
      exact Fj.2.2 w
        ⟨⟨Fk,par,Cm,Cy⟩,
         ⟨Gx,ln31 ⟨l.val,hl31⟩,Gw,hinc⟩⟩
private def kS (l:ℕ):ℕ×ℕ×ℕ:=
  if l<24 then (16+ (l-16)/2,2* (l-16),2* (l-16)+1)
  else if l=24 then (20,16,17)
  else if l=25 then (20,18,19)
  else if l=26 then (20,21,22)
  else if l=27 then (21,23,24)
  else if l=28 then (21,25,26)
  else if l=29 then (22,27,28)
  else (22,29,30)
private lemma dX (l:Fin 31) (hl:16≤ l.val):
    let t:=kS l.val
    t.1<31∧t.2.1<31∧t.2.2<31∧
    t.1≠t.2.1∧t.1≠t.2.2∧t.2.1≠t.2.2∧
    sD t.1 l.val=true∧sD t.2.1 l.val=true∧sD t.2.2 l.val=true:=by
  revert l hl
  decide
private def kT (p:ℕ):ℕ×ℕ×ℕ:=
  if p<20 then (24+ (p-16)/2,16+2* (p-16),17+2* (p-16))
  else if p=20 then (24,25,26)
  else if p=21 then (26,27,28)
  else if p=22 then (26,29,30)
  else (27+ (p-23)/2,2* (p-23),2* (p-23)+1)
private lemma dY (p:Fin 31) (hp:16≤ p.val):
    let t:=kT p.val
    t.1<31∧t.2.1<31∧t.2.2<31∧
    t.1≠t.2.1∧t.1≠t.2.2∧t.2.1≠t.2.2∧
    sD p.val t.1=true∧sD p.val t.2.1=true∧sD p.val t.2.2=true:=by
  revert p hp
  decide
private lemma cS {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    {p l:Fin n} (hl1:16≤ l.val) (hl2:l.val<31) (hinc:R p l=true):
    sD p.val l.val=true:=by
  have hsp:=dX ⟨l.val,hl2⟩ hl1
  dsimp only at hsp
  let a':Fin n:= ⟨(kS l.val).1,lt_of_lt_of_le hsp.1 (by omega)⟩
  let b':Fin n:= ⟨(kS l.val).2.1,lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c':Fin n:= ⟨(kS l.val).2.2,lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab':a'≠b':=fun e=>hsp.2.2.2.1 (congrArg Fin.val e)
  have hac':a'≠c':=fun e=>hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc':b'≠c':=fun e=>hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s:Finset (Fin n):= {a',b',c'}
  have hsub:s⊆univ.filter (fun x=>R x l=true):=by
    intro x hx
    simp only [s,mem_insert,mem_singleton] at hx
    simp only [mem_filter,mem_univ,true_and]
    rcases hx with rfl | rfl | rfl
    · exact ht a' l hsp.2.2.2.2.2.2.1
    · exact ht b' l hsp.2.2.2.2.2.2.2.1
    · exact ht c' l hsp.2.2.2.2.2.2.2.2
  have Bh:s.card=3:=by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab',hac']),
      Finset.card_insert_of_notMem (by simp [hbc']),Finset.card_singleton]
  have heq:s=univ.filter (fun x=>R x l=true):=
    Finset.eq_of_subset_of_card_le hsub (by rw [Bh,h.cols l])
  have hp:p∈s:=by rw [heq];exact mem_filter.mpr ⟨mem_univ _,hinc⟩
  simp only [s,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2
private lemma bV {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    {p l:Fin n} (hp1:16≤ p.val) (hp2:p.val<31) (hinc:R p l=true):
    sD p.val l.val=true:=by
  have hsp:=dY ⟨p.val,hp2⟩ hp1
  dsimp only at hsp
  let a':Fin n:= ⟨(kT p.val).1,lt_of_lt_of_le hsp.1 (by omega)⟩
  let b':Fin n:= ⟨(kT p.val).2.1,lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c':Fin n:= ⟨(kT p.val).2.2,lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab':a'≠b':=fun e=>hsp.2.2.2.1 (congrArg Fin.val e)
  have hac':a'≠c':=fun e=>hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc':b'≠c':=fun e=>hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s:Finset (Fin n):= {a',b',c'}
  have hsub:s⊆univ.filter (fun z=>R p z=true):=by
    intro z hz
    simp only [s,mem_insert,mem_singleton] at hz
    simp only [mem_filter,mem_univ,true_and]
    rcases hz with rfl | rfl | rfl
    · exact ht p a' hsp.2.2.2.2.2.2.1
    · exact ht p b' hsp.2.2.2.2.2.2.2.1
    · exact ht p c' hsp.2.2.2.2.2.2.2.2
  have Bh:s.card=3:=by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab',hac']),
      Finset.card_insert_of_notMem (by simp [hbc']),Finset.card_singleton]
  have heq:s=univ.filter (fun z=>R p z=true):=
    Finset.eq_of_subset_of_card_le hsub (by rw [Bh,h.rows p])
  have hl:l∈s:=by rw [heq];exact mem_filter.mpr ⟨mem_univ _,hinc⟩
  simp only [s,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2
private lemma iW {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    {p l1 l2:Fin n} (hp:p.val<16∨31≤ p.val)
    (hl1:l1.val<16) (hl2:l2.val<16) (Du:l1.val/8=l2.val/8)
    (h1:R p l1=true) (h2:R p l2=true):l1=l2:=by
  by_contra hne
  let q1:Fin n:= ⟨23+l1.val/2,by omega⟩
  let q2:Fin n:= ⟨23+l2.val/2,by omega⟩
  let m1:Fin n:= ⟨27+l1.val/4,by omega⟩
  let m2:Fin n:= ⟨27+l2.val/4,by omega⟩
  let r0:Fin n:= ⟨21+l1.val/8,by omega⟩
  have Fl:R q1 l1=true:=ht q1 l1 (by unfold sD;simp [q1,hl1])
  have Fm:R q2 l2=true:=ht q2 l2 (by unfold sD;simp [q2,hl2])
  have Hv:R q1 m1=true:=ht q1 m1 (by
    unfold sD
    have h1':23≤ q1.val∧q1.val<31:=by dsimp [q1];omega
    have h2':m1.val=27+ (q1.val-23)/2:=by dsimp [q1,m1];omega
    simp [h1',h2'])
  have Hw:R q2 m2=true:=ht q2 m2 (by
    unfold sD
    have h1':23≤ q2.val∧q2.val<31:=by dsimp [q2];omega
    have h2':m2.val=27+ (q2.val-23)/2:=by dsimp [q2,m2];omega
    simp [h1',h2'])
  have It:R r0 m1=true:=ht r0 m1 (by
    unfold sD
    have hr: (r0.val=21∧ (m1.val=27∨m1.val=28))∨
        (r0.val=22∧ (m1.val=29∨m1.val=30)):=by dsimp [r0,m1];omega
    rcases hr with ⟨h1',h2' | h2'⟩ | ⟨h1',h2' | h2'⟩<;> simp [h1',h2'])
  have Iu:R r0 m2=true:=ht r0 m2 (by
    unfold sD
    have hr: (r0.val=21∧ (m2.val=27∨m2.val=28))∨
        (r0.val=22∧ (m2.val=29∨m2.val=30)):=by dsimp [r0,m2];omega
    rcases hr with ⟨h1',h2' | h2'⟩ | ⟨h1',h2' | h2'⟩<;> simp [h1',h2'])
  have hpq1:p≠q1:=fun e=>by have:=congrArg Fin.val e;dsimp [q1] at this;omega
  have hpq2:p≠q2:=fun e=>by have:=congrArg Fin.val e;dsimp [q2] at this;omega
  have hpr0:p≠r0:=fun e=>by have:=congrArg Fin.val e;dsimp [r0] at this;omega
  have Iv:q1≠r0:=fun e=>by have:=congrArg Fin.val e;dsimp [q1,r0] at this;omega
  have Iw:q2≠r0:=fun e=>by have:=congrArg Fin.val e;dsimp [q2,r0] at this;omega
  by_cases hq:q1=q2
  · exact h.no_4cycle hpq1 hne h1 Fl h2 (hq.symm▸Fm)
  · by_cases hm:m1=m2
    · have Ix:l1≠m1:=fun e=>by have:=congrArg Fin.val e;dsimp [m1] at this;omega
      exact h.no_6cycle hpq1 hpq2 hq Ix h1 Fl Hv (hm.symm▸Hw) Fm h2
    · exact h.no_8cycle hpr0 hpq1 Iv.symm hpq2 Iw.symm hq
        h1 Fl Hv It Iu Hw Fm h2
private def sE (x:ℕ):ℕ:=
  if x<16∨31≤ x then x
  else if x=20 then 26
  else if x≤19 then x+11
  else if x≤22 then x+3
  else x-7
private def sF (z:ℕ):ℕ:=
  if z<16∨31≤ z then z
  else if z=26 then 20
  else if z≤23 then z+7
  else if z≤25 then z-3
  else z-11
private def mS (n:ℕ) (hn:32≤ n):Equiv.Perm (Fin n) where
  toFun x:= ⟨sE x.val,by dsimp [sE];split_ifs<;> omega⟩
  invFun z:= ⟨sF z.val,by dsimp [sF];split_ifs<;> omega⟩
  left_inv x:=by
    apply Fin.ext
    dsimp [sE,sF]
    split_ifs<;> omega
  right_inv z:=by
    apply Fin.ext
    dsimp [sE,sF]
    split_ifs<;> omega
private lemma fU {n:ℕ} (hn:32≤ n) (x:Fin n) (hx:x.val<16∨31≤ x.val):
    mS n hn x=x:=by
  apply Fin.ext
  change sE x.val=x.val
  unfold sE
  exact if_pos hx
private lemma bW {n:ℕ} (hn:32≤ n) (z:Fin n) (hz:z.val<16∨31≤ z.val):
    (mS n hn).symm z=z:=by
  apply Fin.ext
  change sF z.val=z.val
  unfold sF
  exact if_pos hz
private lemma hD (x z:Fin 31):
    sD (sF z.val) (sE x.val)=sD x.val z.val:=by
  revert x z
  decide
private lemma sA.dual_tree {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R):
    let d:=mS n hn
    let R':=fun x z=>R (d.symm z) (d x)
    sA n R'∧vY n R':=by
  let d:=mS n hn
  refine ⟨(h.transpose).perm d d.symm, ?_⟩
  intro x z hte
  obtain ⟨hx31,hz31⟩:=fT hte
  apply ht (d.symm z) (d x)
  exact (hD ⟨x.val,hx31⟩ ⟨z.val,hz31⟩).trans hte
private lemma iX {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    {l p1 p2:Fin n} (hl:l.val<16∨31≤ l.val)
    (hp1:p1.val<16) (hp2:p2.val<16) (Du:p1.val/8=p2.val/8)
    (h1:R p1 l=true) (h2:R p2 l=true):p1=p2:=by
  obtain ⟨hdv,hdt⟩:=h.dual_tree hn ht
  have hdl:=fU hn l hl
  have hdp1:=bW hn p1 (Or.inl hp1)
  have hdp2:=bW hn p2 (Or.inl hp2)
  exact iW hn hdv hdt hl hp1 hp2 Du
    (by rw [hdp1,hdl];exact h1) (by rw [hdp2,hdl];exact h2)
private def vZ (i:ℕ):ℕ:=if i<16 then i else i+15
private def wA (n mat u:ℕ):ℕ:= (mat>>> (n*u))% (2^n)
private def wB (n mat u v:ℕ):ℕ:=mat||| (1<<< (n*u+v))
private def wC (a b:ℕ):ℕ:=a&&& (a^^^b)
private def mT:ℕ:=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000
private def ctz34 (bits:ℕ):ℕ:=
  let p:=bits- (bits&&& (bits-1))
  (mT>>> (6* (p%37)))%64
private def yI (b:ℕ):ℕ:=
  if b=0 then 0 else
    let b1:=b&&& (b-1)
    if b1=0 then 1 else
      let b2:=b1&&& (b1-1)
      if b2=0 then 2 else 3
private def sG (n mat:ℕ):ℕ->ℕ->ℕ
  | 0,_=>0
  | fuel+1,bits=>
    if bits=0 then 0
    else
      let u:=ctz34 bits
      let rest:=sG n mat fuel (bits&&& (bits-1))
      if u< n then
        if bits.testBit u then wA n mat u|||rest
        else rest
      else rest
private def sH (n mat1 mat2 v:ℕ):ℕ:=
  let s1:=wA n mat1 v
  let v0:=1<<<v
  let s2:=wC (sG n mat2 n s1) v0
  let s3:=wC (sG n mat1 n s2) s1
  let s4:=wC (sG n mat2 n s3) (s2|||v0)
  let s5:=wC (sG n mat1 n s4) (s1|||s3)
  let s6:=wC (sG n mat2 n s5) (s2|||s4|||v0)
  let s7:=sG n mat1 n s6
  s1|||s3|||s5|||s7
private def pL (n mat2 bad:ℕ):ℕ->ℕ
  | 0=>0
  | i+1=>
    let rest:=pL n mat2 bad i
    let u:=vZ i
    if bad.testBit u then rest
    else if yI (wA n mat2 u)<3 then rest||| (1<<<u)
    else rest
private def hE (n mat1 mat2 forb1 v:ℕ):Bool:=
  if v< n then
    if v<16∨31≤ v then
      let rv:=wA n mat1 v
      let dv:=yI rv
      let bad:=rv|||wA n forb1 v|||sH n mat1 mat2 v
      let cand:=pL n mat2 bad (n-15)
      let m0:=if (cand&&&255)=0 then 0 else 1
      let m1:=if (cand&&&65280)=0 then 0 else 1
      let mE:=yI (cand>>>31)
      decide (dv+m0+m1+mE<3)
    else false
  else false
private def kU (n adjL forbL f0 base:ℕ):ℕ->Bool
  | 0=>true
  | j+1=>
    let u:=base+j
    (wA n adjL u== (1<<< (23+u/2)))&&
    (wA n forbL u==f0)&&
    kU n adjL forbL f0 base j
private def kV (n adjP forbP f0 base:ℕ):ℕ->Bool
  | 0=>true
  | j+1=>
    let u:=base+j
    (wA n adjP u== (1<<< (16+u/2)))&&
    (wA n forbP u==f0)&&
    kV n adjP forbP f0 base j
private def sI (n adjP adjL forbP forbL p l sym:ℕ):Bool:=
  if sym=0 then true
  else if sym≤4 then
    if l<16 then
      let sz:=1<<<sym
      let base:= (l>>>sym)<<<sym
      kU n adjL forbL (wA n forbL l) base sz
    else false
  else if sym≤8 then
    let s:=sym-4
    if p<16 then
      let sz:=1<<<s
      let base:= (p>>>s)<<<s
      kV n adjP forbP (wA n forbP p) base sz
    else false
  else false
private def mU (n p base:ℕ):ℕ->ℕ->ℕ->ℕ×ℕ
  | 0,fP,fL=> (fP,fL)
  | j+1,fP,fL=>
    let u:=base+j
    mU n p base j (wB n fP p u) (wB n fL u p)
private def mV (n l base:ℕ):ℕ->ℕ->ℕ->ℕ×ℕ
  | 0,fP,fL=> (fP,fL)
  | j+1,fP,fL=>
    let u:=base+j
    mV n l base j (wB n fP u l) (wB n fL l u)
private def fV (n forbP forbL p l sym:ℕ):ℕ×ℕ:=
  if sym=0 then (wB n forbP p l,wB n forbL l p)
  else if sym≤4 then
    let sz:=1<<<sym
    let base:= (l>>>sym)<<<sym
    mU n p base sz forbP forbL
  else
    let s:=sym-4
    let sz:=1<<<s
    let base:= (p>>>s)<<<s
    mV n l base sz forbP forbL
private def wD:List (ℕ×ℕ)->Option (ℕ×List (ℕ×ℕ))
  | []=>none
  | (0,_)::rest=>wD rest
  | (1,val)::rest=>some (val%3287,rest)
  | (k+2,val)::rest=>some (val%3287, (k+1,val/3287)::rest)
private def wE (n:ℕ):ℕ->ℕ->ℕ->ℕ->ℕ->List (ℕ×ℕ)->Option (List (ℕ×ℕ))
  | 0,_,_,_,_,_=>none
  | fuel+1,adjP,adjL,forbP,forbL,tr=>
    match wD tr with
    | none=>none
    | some (tok,tr1)=>
      if tok<19 then
        if hE n adjP adjL forbP (vZ tok) then some tr1 else none
      else if tok<38 then
        if hE n adjL adjP forbL (vZ (tok-19)) then some tr1 else none
      else
        let x:=tok-38
        let l:=vZ (x%19)
        let y:=x/19
        let p:=vZ (y%19)
        let sym:=y/19
        if p< n then
          if l< n then
            if sym≤8 then
              if sI n adjP adjL forbP forbL p l sym then
                match wE n fuel (wB n adjP p l) (wB n adjL l p) forbP forbL tr1 with
                | none=>none
                | some tr2=>
                  let fl:=fV n forbP forbL p l sym
                  wE n fuel adjP adjL fl.1 fl.2 tr2
              else none
            else none
          else none
        else none
private def pM (n adjP adjL forbP forbL:ℕ) (tr:List (ℕ×ℕ)):Bool:=
  match wE n 50 adjP adjL forbP forbL tr with
  | some []=>true
  | _=>false
private def hF:List (ℕ×ℕ):=
  [(20,26), (20,24), (20,25), (16,24), (17,24), (18,25), (19,25),
   (16,16), (16,17), (17,18), (17,19), (18,20), (18,21), (19,22), (19,23),
   (0,16), (1,16), (2,17), (3,17), (4,18), (5,18), (6,19), (7,19),
   (8,20), (9,20), (10,21), (11,21), (12,22), (13,22), (14,23), (15,23),
   (21,26), (22,26), (21,27), (21,28), (22,29), (22,30),
   (23,27), (24,27), (25,28), (26,28), (27,29), (28,29), (29,30), (30,30),
   (23,0), (23,1), (24,2), (24,3), (25,4), (25,5), (26,6), (26,7),
   (27,8), (27,9), (28,10), (28,11), (29,12), (29,13), (30,14), (30,15)]
private lemma dJ (x z:Fin 31):
    (x.val,z.val)∈hF↔sD x.val z.val=true:=by
  revert x z
  decide
private def kW (n:ℕ):List (ℕ×ℕ)->ℕ->ℕ->ℕ×ℕ
  | [],aP,aL=> (aP,aL)
  | (p,l)::rest,aP,aL=>kW n rest (wB n aP p l) (wB n aL l p)
private lemma pN (i j:ℕ): ((1:ℕ)<<<i).testBit j= (i==j):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero,beq_iff_eq]
  omega
private lemma mW (n mat u:ℕ):wA n mat u<2^n:=
  Nat.mod_lt _ (Nat.two_pow_pos n)
private lemma eQ (n mat u v:ℕ) (hv:v< n):
    (wA n mat u).testBit v=mat.testBit (n*u+v):=by
  rw [wA,Nat.testBit_mod_two_pow,decide_eq_true hv,Bool.true_and,Nat.testBit_shiftRight]
private lemma wF {n u1 v1 u2 v2:ℕ} (hv1:v1< n) (hv2:v2< n)
    (h:n*u1+v1=n*u2+v2):u1=u2∧v1=v2:=by
  have hpos:0< n:=by omega
  have hmod:=congrArg (fun x=>x%n) h
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hv1,Nat.mod_eq_of_lt hv2] at hmod
  have hdiv:=congrArg (fun x=>x/n) h
  simp only [Nat.mul_add_div hpos,Nat.div_eq_of_lt hv1,Nat.div_eq_of_lt hv2,Nat.add_zero] at hdiv
  exact ⟨hdiv,hmod⟩
private lemma eR {n mat u v x y:ℕ} (hv:v< n) (hy:y< n):
    (wA n (wB n mat u v) x).testBit y=
      ((wA n mat x).testBit y||decide (x=u∧y=v)):=by
  rw [eQ n _ x y hy,wB,Nat.testBit_or,pN,eQ n _ x y hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1,h2⟩:=wF hv hy h
    exact ⟨h1.symm,h2.symm⟩
  · rintro ⟨rfl,rfl⟩
    rfl
private lemma bX {a b i:ℕ} (h: (wC a b).testBit i=true):
    a.testBit i=true:=by
  rw [wC,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1
private lemma bY {b n:ℕ} (hb:b≠0) (hlt:b<2^n):
    ∃k< n,b.testBit k=true∧
      ∀j:ℕ, (b&&& (b-1)).testBit j=if j=k then false else b.testBit j:=by
  classical
  have hex: ∃i,b.testBit i=true:=by
    by_contra hall
    apply hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hi:b.testBit i
    · rfl
    · exact (hall ⟨i,hi⟩).elim
  let k:=Nat.find hex
  have hk:b.testBit k=true:=Nat.find_spec hex
  have Cn:k< n:=by
    by_contra hge
    have h1:b<2^k:=lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2:b.testBit k=false:=Nat.testBit_lt_two_pow h1
    rw [hk] at h2
    cases h2
  have Fn:b%2^k=0:=by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    by_cases hj:j< k
    · have Eh:b.testBit j=false:=by
        cases hbj:b.testBit j
        · rfl
        · exact (Nat.find_min hex hj hbj).elim
      simp [hj,Eh]
    · simp [hj]
  set q:=b/2^k with Bv
  have hbq:b=2^k*q:=by
    have:=Nat.div_add_mod b (2^k)
    rw [<-Bv,Fn] at this
    omega
  have Dx:q%2=1:=by
    have h1:=hk
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,<-Bv] at h1
    exact h1
  have Ei:0<2^k:=Nat.two_pow_pos k
  have Fo:b-1=2^k* (q-1)+ (2^k-1):=by
    have hq1:1≤ q:=by
      rw [<-Nat.div_add_mod q 2,Dx]
      exact Nat.le_add_left 1 _
    have h1:2^k*q=2^k* (q-1)+2^k:=by
      rw [<-Nat.mul_add_one,Nat.sub_add_cancel hq1]
    omega
  have Bo: (b-1)/2^k=q-1:=by
    rw [Fo,Nat.mul_add_div Ei,Nat.div_eq_of_lt (by omega:2^k-1<2^k),
      Nat.add_zero]
  refine ⟨k,Cn,hk,fun j=> ?_⟩
  rw [Nat.testBit_and]
  by_cases hjlt:j< k
  · have hbj:b.testBit j=false:=by
      cases h1:b.testBit j
      · rfl
      · exact (Nat.find_min hex hjlt h1).elim
    simp [hbj,show j≠k by omega]
  · by_cases hjeq:j=k
    · subst hjeq
      have Fp: (b-1).testBit k=false:=by
        rw [Nat.testBit_eq_decide_div_mod_eq,Bo]
        simp [show (q-1)%2≠1 by omega]
      rw [Fp,Bool.and_false,if_pos rfl]
    · have hgt:k< j:=by omega
      let d:=j-k-1
      have Fq: (b-1)/2^j= (q-1)/2^ (d+1):=by
        rw [show j=k+ (d+1) by omega,Nat.pow_add,<-Nat.div_div_eq_div_mul,Bo]
      have Fr:b/2^j=q/2^ (d+1):=by
        rw [show j=k+ (d+1) by omega,Nat.pow_add,<-Nat.div_div_eq_div_mul,<-Bv]
      have Ej: (q-1)/2=q/2:=by
        have Fs:q-1=2* (q/2):=by
          conv_lhs=>rw [<-Nat.div_add_mod q 2,Dx]
          exact Nat.add_sub_cancel (2* (q/2)) 1
        rw [Fs,Nat.mul_comm,Nat.mul_div_cancel _ (by decide:0<2)]
      have Dn: (q-1)/2^ (d+1)=q/2^ (d+1):=by
        rw [show d+1=1+d by omega,Nat.pow_add,Nat.pow_one,
          <-Nat.div_div_eq_div_mul,<-Nat.div_div_eq_div_mul,Ej]
      have Ft: (b-1).testBit j=b.testBit j:=by
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
          Fq,Fr,Dn]
      simp [Ft,hjeq]
private lemma bI {b n:ℕ} (hb:b≠0) (hlt:b<2^n):
    ((univ:Finset (Fin n)).filter (fun i=> (b&&& (b-1)).testBit i.val=true)).card+1=
      ((univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true)).card:=by
  obtain ⟨k,Cn,hk,Fu⟩:=bY hb hlt
  let kf:Fin n:= ⟨k,Cn⟩
  have heq: (univ:Finset (Fin n)).filter (fun i=> (b&&& (b-1)).testBit i.val=true)=
      ((univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true)).erase kf:=by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_erase,Fu i.val]
    by_cases hi:i=kf
    · subst hi;simp [kf]
    · have hne:i.val≠k:=fun e=>hi (Fin.ext e)
      simp [hi,hne]
  have hmem:kf∈ (univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true):=
    mem_filter.mpr ⟨mem_univ _,hk⟩
  rw [heq,Finset.card_erase_of_mem hmem]
  have hpos:0< ((univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true)).card:=
    Finset.card_pos.mpr ⟨kf,hmem⟩
  omega
private lemma fW (n:ℕ):
    ((univ:Finset (Fin n)).filter (fun i=> (0:ℕ).testBit i.val=true)).card=0:=by
  simp
private lemma hG {b n:ℕ} (hlt:b<2^n):
    yI b=min 3 ((univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true)).card:=by
  let c:= ((univ:Finset (Fin n)).filter (fun i=>b.testBit i.val=true)).card
  change yI b=min 3 c
  unfold yI
  by_cases h0:b=0
  · subst h0;simp [c,fW]
  · simp only [h0, ↓reduceIte]
    have hlt1:b&&& (b-1)<2^n:=lt_of_le_of_lt Nat.and_le_left hlt
    have hc1:=bI h0 hlt
    by_cases h1:b&&& (b-1)=0
    · simp only [h1, ↓reduceIte]
      rw [h1,fW] at hc1
      change 1=min 3 c;omega
    · simp only [h1, ↓reduceIte]
      have hc2:=bI h1 hlt1
      by_cases h2: (b&&& (b-1))&&& ((b&&& (b-1))-1)=0
      · simp only [h2, ↓reduceIte]
        rw [h2,fW] at hc2
        change 2=min 3 c;omega
      · simp only [h2, ↓reduceIte]
        have hlt2: (b&&& (b-1))&&& ((b&&& (b-1))-1)<2^n:=
          lt_of_le_of_lt Nat.and_le_left hlt1
        have hc3:=bI h2 hlt2
        change 3=min 3 c;omega
private lemma fX (n mat fuel bits v:ℕ)
    (hv: (sG n mat fuel bits).testBit v=true):
    ∃u< n,bits.testBit u=true∧ (wA n mat u).testBit v=true:=by
  induction fuel generalizing bits with
  | zero=>simp [sG] at hv
  | succ fuel ih=>
    unfold sG at hv
    by_cases hb:bits=0
    · simp [hb] at hv
    · simp only [hb, ↓reduceIte] at hv
      by_cases hu:ctz34 bits< n
      · simp only [hu, ↓reduceIte] at hv
        by_cases hbit:bits.testBit (ctz34 bits)=true
        · rw [if_pos hbit,Nat.testBit_or,Bool.or_eq_true] at hv
          rcases hv with hrow | Fv
          · exact ⟨ctz34 bits,hu,hbit,hrow⟩
          · obtain ⟨w,Bp,Ap,Be⟩:=ih _ Fv
            rw [Nat.testBit_and,Bool.and_eq_true] at Ap
            exact ⟨w,Bp,Ap.1,Be⟩
        · rw [if_neg hbit] at hv
          obtain ⟨w,Bp,Ap,Be⟩:=ih _ hv
          rw [Nat.testBit_and,Bool.and_eq_true] at Ap
          exact ⟨w,Bp,Ap.1,Be⟩
      · simp only [hu, ↓reduceIte] at hv
        obtain ⟨w,Bp,Ap,Be⟩:=ih _ hv
        rw [Nat.testBit_and,Bool.and_eq_true] at Ap
        exact ⟨w,Bp,Ap.1,Be⟩
private lemma sJ {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {A:Fin n->Fin n->Bool} (hsub: ∀x z,A x z=true->R x z=true)
    {p p1 l1 l:Fin n} (hR:R p l=true) (hno:A p l=false)
    (e1:A p l1=true) (e2:A p1 l1=true) (e3:A p1 l=true):False:=by
  have hl:l1≠l:=fun e=>by subst e;rw [hno] at e1;cases e1
  have hp:p≠p1:=fun e=>by subst e;rw [hno] at e3;cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)
private lemma sK {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {A:Fin n->Fin n->Bool} (hsub: ∀x z,A x z=true->R x z=true)
    {p p1 p2 l1 l2 l:Fin n} (hR:R p l=true) (hno:A p l=false)
    (e1:A p l1=true) (e2:A p1 l1=true) (e3:A p1 l2=true)
    (e4:A p2 l2=true) (e5:A p2 l=true):False:=by
  have hp2:p≠p2:=fun e=>by subst e;rw [hno] at e5;cases e5
  by_cases hp1:p=p1
  · subst hp1;exact sJ h hsub hR hno e3 e4 e5
  · by_cases hl2:l2=l
    · subst hl2;exact sJ h hsub hR hno e1 e2 e3
    · by_cases hp12:p1=p2
      · subst hp12;exact sJ h hsub hR hno e1 e2 e5
      · by_cases hl12:l1=l2
        · subst hl12;exact sJ h hsub hR hno e1 e4 e5
        · exact h.no_6cycle hp1 hp2 hp12 hl12
            (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4) (hsub _ _ e5) hR
private lemma sL {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {A:Fin n->Fin n->Bool} (hsub: ∀x z,A x z=true->R x z=true)
    {p p1 p2 p3 l1 l2 l3 l:Fin n} (hR:R p l=true) (hno:A p l=false)
    (e1:A p l1=true) (e2:A p1 l1=true) (e3:A p1 l2=true) (e4:A p2 l2=true)
    (e5:A p2 l3=true) (e6:A p3 l3=true) (e7:A p3 l=true):False:=by
  by_cases hp1:p=p1
  · subst hp1;exact sK h hsub hR hno e3 e4 e5 e6 e7
  · by_cases hp2:p=p2
    · subst hp2;exact sJ h hsub hR hno e5 e6 e7
    · by_cases hp3:p=p3
      · subst hp3;rw [hno] at e7;cases e7
      · by_cases hp12:p1=p2
        · subst hp12;exact sK h hsub hR hno e1 e2 e5 e6 e7
        · by_cases hp13:p1=p3
          · subst hp13;exact sJ h hsub hR hno e1 e2 e7
          · by_cases hp23:p2=p3
            · subst hp23;exact sK h hsub hR hno e1 e2 e3 e4 e7
            · exact h.no_8cycle hp2 hp1 (Ne.symm hp12) hp3 hp23 hp13
                (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4)
                (hsub _ _ e5) (hsub _ _ e6) (hsub _ _ e7) hR
private lemma fY {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R)
    {mat1 mat2:ℕ}
    (hsub: ∀x z:Fin n, (wA n mat1 x.val).testBit z.val=true->R x z=true)
    (hsym: ∀x z:Fin n, (wA n mat1 x.val).testBit z.val= (wA n mat2 z.val).testBit x.val)
    {p l:Fin n} (hR:R p l=true) (hno: (wA n mat1 p.val).testBit l.val=false)
    (hdf: (sH n mat1 mat2 p.val).testBit l.val=true):False:=by
  let A:Fin n->Fin n->Bool:=fun x z=> (wA n mat1 x.val).testBit z.val
  have hA1: ∀x z:Fin n, (wA n mat1 x.val).testBit z.val=true->A x z=true:=
    fun _ _ hx=>hx
  have hA2: ∀z x:Fin n, (wA n mat2 z.val).testBit x.val=true->A x z=true:=
    fun z x hx=> (hsym x z).trans hx
  unfold sH at hdf
  simp only [Nat.testBit_or,Bool.or_eq_true] at hdf
  rcases hdf with ((h1 | h3) | h5) | h7
  · rw [hno] at h1;cases h1
  · have h3':=bX h3
    obtain ⟨p1,hp1,h2,e3⟩:=fX n mat1 n _ l.val h3'
    have h2':=bX h2
    obtain ⟨l1,hl1,e1,e2⟩:=fX n mat2 n _ p1 h2'
    exact sJ h hsub hR hno
      (hA1 p ⟨l1,hl1⟩ e1) (hA2 ⟨l1,hl1⟩ ⟨p1,hp1⟩ e2) (hA1 ⟨p1,hp1⟩ l e3)
  · have h5':=bX h5
    obtain ⟨p2,hp2,h4,e5⟩:=fX n mat1 n _ l.val h5'
    have h4':=bX h4
    obtain ⟨l2,hl2,h3,e4⟩:=fX n mat2 n _ p2 h4'
    have h3':=bX h3
    obtain ⟨p1,hp1,h2,e3⟩:=fX n mat1 n _ l2 h3'
    have h2':=bX h2
    obtain ⟨l1,hl1,e1,e2⟩:=fX n mat2 n _ p1 h2'
    exact sK h hsub hR hno
      (hA1 p ⟨l1,hl1⟩ e1) (hA2 ⟨l1,hl1⟩ ⟨p1,hp1⟩ e2) (hA1 ⟨p1,hp1⟩ ⟨l2,hl2⟩ e3)
      (hA2 ⟨l2,hl2⟩ ⟨p2,hp2⟩ e4) (hA1 ⟨p2,hp2⟩ l e5)
  · obtain ⟨p3,hp3,h6,e7⟩:=fX n mat1 n _ l.val h7
    have h6':=bX h6
    obtain ⟨l3,hl3,h5,e6⟩:=fX n mat2 n _ p3 h6'
    have h5':=bX h5
    obtain ⟨p2,hp2,h4,e5⟩:=fX n mat1 n _ l3 h5'
    have h4':=bX h4
    obtain ⟨l2,hl2,h3,e4⟩:=fX n mat2 n _ p2 h4'
    have h3':=bX h3
    obtain ⟨p1,hp1,h2,e3⟩:=fX n mat1 n _ l2 h3'
    have h2':=bX h2
    obtain ⟨l1,hl1,e1,e2⟩:=fX n mat2 n _ p1 h2'
    exact sL h hsub hR hno
      (hA1 p ⟨l1,hl1⟩ e1) (hA2 ⟨l1,hl1⟩ ⟨p1,hp1⟩ e2) (hA1 ⟨p1,hp1⟩ ⟨l2,hl2⟩ e3)
      (hA2 ⟨l2,hl2⟩ ⟨p2,hp2⟩ e4) (hA1 ⟨p2,hp2⟩ ⟨l3,hl3⟩ e5)
      (hA2 ⟨l3,hl3⟩ ⟨p3,hp3⟩ e6) (hA1 ⟨p3,hp3⟩ l e7)
private lemma dK (n mat2 bad k i:ℕ) (hik:i< k)
    (hbad:bad.testBit (vZ i)=false)
    (hdeg:yI (wA n mat2 (vZ i))<3):
    (pL n mat2 bad k).testBit (vZ i)=true:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    unfold pL
    dsimp only
    by_cases heq:i=k
    · subst heq
      simp only [hbad,Bool.false_eq_true, ↓reduceIte,hdeg,Nat.testBit_or,pN,
        beq_self_eq_true,Bool.or_true]
    · have hrec:=ih (by omega)
      split_ifs
      · exact hrec
      · rw [Nat.testBit_or,hrec];rfl
      · exact hrec
private lemma iY (n mat2 bad k:ℕ) (hk:k≤ n-15) (hn:32≤ n):
    pL n mat2 bad k<2^n:=by
  induction k with
  | zero=>exact Nat.two_pow_pos n
  | succ k ih=>
    unfold pL
    dsimp only
    have hrec:=ih (by omega)
    split_ifs
    · exact hrec
    · have hu:vZ k< n:=by unfold vZ;split_ifs<;> omega
      have hbit: (1:ℕ)<<<vZ k<2^n:=by
        rw [Nat.shiftLeft_eq,one_mul]
        exact Nat.pow_lt_pow_right (by omega) hu
      exact Nat.or_lt_two_pow hrec hbit
    · exact hrec
private lemma bZ {n:ℕ} (hn1:32≤ n) (hn2:n≤34)
    {R:Fin n->Fin n->Bool} (h:sA n R)
    {mat1 mat2 forb1:ℕ}
    (Iy: ∀ (p l:Fin n),16≤ l.val->l.val<31->R p l=true->
      (wA n mat1 p.val).testBit l.val=true)
    (Hx: ∀ (p l1 l2:Fin n), (p.val<16∨31≤ p.val)->
      l1.val<16->l2.val<16->l1.val/8=l2.val/8->
      R p l1=true->R p l2=true->l1=l2)
    (hsub: ∀x z:Fin n, (wA n mat1 x.val).testBit z.val=true->R x z=true)
    (hsym: ∀x z:Fin n, (wA n mat1 x.val).testBit z.val= (wA n mat2 z.val).testBit x.val)
    (Iz: ∀x z:Fin n, (wA n forb1 x.val).testBit z.val=true->R x z=false)
    {v:ℕ} (Bs:hE n mat1 mat2 forb1 v=true):False:=by
  unfold hE at Bs
  by_cases hvn:v< n
  · simp only [hvn, ↓reduceIte] at Bs
    by_cases Do:v<16∨31≤ v
    · simp only [Do, ↓reduceIte,decide_eq_true_eq] at Bs
      let p:Fin n:= ⟨v,hvn⟩
      let rv:=wA n mat1 v
      let bad:=rv|||wA n forb1 v|||sH n mat1 mat2 v
      let cand:=pL n mat2 bad (n-15)
      let S:=univ.filter (fun l:Fin n=>R p l=true)
      let S_old:=S.filter (fun l=>rv.testBit l.val=true)
      let S_new:=S.filter (fun l=>rv.testBit l.val=false)
      have hS:S.card=3:=h.rows p
      have Jm:S_old.card+S_new.card=3:=by
        have Hy:=Finset.card_filter_add_card_filter_not (s:=S) (fun l:Fin n=>rv.testBit l.val=true)
        have hnot:S.filter (fun l=> ¬rv.testBit l.val=true)=S_new:=by
          ext l;simp [S_new]
        rw [hnot,hS] at Hy
        exact Hy
      have Fw:S_old=univ.filter (fun l:Fin n=>rv.testBit l.val=true):=by
        ext l
        simp only [S_old,S,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        exact hsub p l
      have Iq:S_old.card≤3:=by omega
      have hdp:yI rv=S_old.card:=by
        rw [hG (mW n mat1 v),<-Fw]
        omega
      have Cz: ∀l∈S_new,l.val<16∨31≤ l.val:=by
        intro l hl
        have hl':=mem_filter.mp hl
        have hRl:R p l=true:= (mem_filter.mp hl'.1).2
        by_contra hmid
        have h16:16≤ l.val:=by omega
        have h31:l.val<31:=by omega
        have hbit:=Iy p l h16 h31 hRl
        rw [hl'.2] at hbit
        cases hbit
      have Bw: ∀l∈S_new,cand.testBit l.val=true:=by
        intro l hl
        have hl':=mem_filter.mp hl
        have hRl:R p l=true:= (mem_filter.mp hl'.1).2
        have hno:rv.testBit l.val=false:=hl'.2
        have hact:=Cz l hl
        have Gy: (wA n forb1 v).testBit l.val=false:=by
          cases hf: (wA n forb1 v).testBit l.val
          · rfl
          · have:=Iz p l hf;rw [hRl] at this;cases this
        have Ja: (sH n mat1 mat2 v).testBit l.val=false:=by
          cases hd: (sH n mat1 mat2 v).testBit l.val
          · rfl
          · exact (fY h hsub hsym hRl hno hd).elim
        have Fx:bad.testBit l.val=false:=by
          simp [bad,Nat.testBit_or,hno,Gy,Ja]
        have Fy:yI (wA n mat2 l.val)<3:=by
          rw [hG (mW n mat2 l.val)]
          let T:=univ.filter (fun x:Fin n=> (wA n mat2 l.val).testBit x.val=true)
          have Jb:T⊆ (univ.filter (fun x:Fin n=>R x l=true)).erase p:=by
            intro x hx
            have hxb: (wA n mat1 x.val).testBit l.val=true:=
              (hsym x l).trans (mem_filter.mp hx).2
            have hxp:x≠p:=by
              intro e;subst e;rw [hno] at hxb;cases hxb
            exact mem_erase.mpr ⟨hxp,mem_filter.mpr ⟨mem_univ _,hsub x l hxb⟩⟩
          have Jn:T.card≤2:=by
            have hle:=Finset.card_le_card Jb
            have hmem:p∈univ.filter (fun x:Fin n=>R x l=true):=
              mem_filter.mpr ⟨mem_univ _,hRl⟩
            rw [Finset.card_erase_of_mem hmem,h.cols l] at hle
            exact hle
          change min 3 T.card<3
          omega
        rcases hact with hl16 | hl31
        · have Bl:vZ l.val=l.val:=by simp [vZ,hl16]
          rw [<-Bl]
          exact dK n mat2 bad (n-15) l.val (by omega)
            (by simpa [Bl] using Fx) (by simpa [Bl] using Fy)
        · have Bl:vZ (l.val-15)=l.val:=by
            unfold vZ;simp [show ¬ (l.val-15<16) by omega];omega
          rw [<-Bl]
          exact dK n mat2 bad (n-15) (l.val-15) (by omega)
            (by simpa [Bl] using Fx) (by simpa [Bl] using Fy)
      let S0:=S_new.filter (fun l=>l.val<8)
      let S1:=S_new.filter (fun l=>8≤ l.val∧l.val<16)
      let SE:=S_new.filter (fun l=>31≤ l.val)
      have Ez:S_new⊆S0∪ (S1∪SE):=by
        intro l hl
        rcases Cz l hl with hl16 | hl31
        · by_cases hl8:l.val<8
          · exact mem_union_left _ (mem_filter.mpr ⟨hl,hl8⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,by omega,hl16⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl,hl31⟩))
      have Jc:S_new.card≤ S0.card+S1.card+SE.card:=by
        calc S_new.card≤ (S0∪ (S1∪SE)).card:=Finset.card_le_card Ez
          _≤ S0.card+ (S1∪SE).card:=Finset.card_union_le _ _
          _≤ S0.card+ (S1.card+SE.card):=Nat.add_le_add_left (Finset.card_union_le _ _) _
          _=S0.card+S1.card+SE.card:=by omega
      have hS0:S0.card≤ if (cand&&&255)=0 then 0 else 1:=by
        have hle1:S0.card≤1:=Finset.card_le_one.mpr fun a ha b hb=>by
          have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb
          exact Hx p a b Do (by omega) (by omega) (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne:S0.Nonempty
        · obtain ⟨l,hl⟩:=hne
          have hl':=mem_filter.mp hl
          have hc:=Bw l hl'.1
          have h255: (255:ℕ).testBit l.val=true:=by
            have: (255:ℕ)=2^8-1:=by decide
            rw [this,Nat.testBit_two_pow_sub_one,decide_eq_true hl'.2]
          have hnz: (cand&&&255)≠0:=by
            intro hz
            have hb:=congrArg (fun x=>x.testBit l.val) hz
            rw [Nat.testBit_and,hc,h255,Nat.zero_testBit] at hb
            cases hb
          simp [hnz,hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
          exact Nat.zero_le _
      have hS1:S1.card≤ if (cand&&&65280)=0 then 0 else 1:=by
        have hle1:S1.card≤1:=Finset.card_le_one.mpr fun a ha b hb=>by
          have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb
          exact Hx p a b Do ha'.2.2 hb'.2.2 (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne:S1.Nonempty
        · obtain ⟨l,hl⟩:=hne
          have hl':=mem_filter.mp hl
          have hc:=Bw l hl'.1
          have h65280: (65280:ℕ).testBit l.val=true:=by
            have h1: (65280:ℕ)= (2^8-1)<<<8:=by decide
            rw [h1,Nat.testBit_shiftLeft,decide_eq_true (by omega:l.val≥8),Bool.true_and,
              Nat.testBit_two_pow_sub_one,decide_eq_true (by omega:l.val-8<8)]
          have hnz: (cand&&&65280)≠0:=by
            intro hz
            have hb:=congrArg (fun x=>x.testBit l.val) hz
            rw [Nat.testBit_and,hc,h65280,Nat.zero_testBit] at hb
            cases hb
          simp [hnz,hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
          exact Nat.zero_le _
      have hSE:SE.card≤ yI (cand>>>31):=by
        have Jd:cand<2^34:=
          lt_of_lt_of_le (iY n mat2 bad (n-15) le_rfl hn1)
            (Nat.pow_le_pow_right (by omega) hn2)
        have Gz:cand>>>31<2^3:=by
          rw [Nat.shiftRight_eq_div_pow]
          have:2^34=2^3*2^31:=by decide
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]
          omega
        rw [hG Gz]
        let f:Fin n->Fin 3:=fun l=> ⟨min (l.val-31) 2,by omega⟩
        have hinj:Set.InjOn f (SE:Set (Fin n)):=by
          intro a ha b hb eq
          have ha':= (mem_filter.mp ha).2
          have hb':= (mem_filter.mp hb).2
          have hv:=congrArg Fin.val eq
          dsimp [f] at hv
          exact Fin.ext (by omega)
        let T3:= (univ:Finset (Fin 3)).filter (fun j=> (cand>>>31).testBit j.val=true)
        have Je:SE.image f⊆T3:=by
          intro j hj
          obtain ⟨l,hl,rfl⟩:=mem_image.mp hj
          have hl':=mem_filter.mp hl
          have hbit:=Bw l hl'.1
          have hfl: (f l).val=l.val-31:=by dsimp [f];omega
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [Nat.testBit_shiftRight,hfl,show 31+ (l.val-31)=l.val by omega]
          exact hbit
        have Jo:SE.card≤ T3.card:=by
          rw [<-Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card Je
        have Jp:T3.card≤3:=
          (Finset.card_le_univ T3).trans (by simp)
        change SE.card≤ min 3 T3.card
        omega
      change yI rv+ (if (cand&&&255)=0 then 0 else 1)+
        (if (cand&&&65280)=0 then 0 else 1)+yI (cand>>>31)<3 at Bs
      omega
    · simp [Do] at Bs
  · simp [hvn] at Bs
private lemma dL (a b:Fin 16):a.val^^^ (a.val^^^b.val)=b.val:=by
  revert a b;decide
private lemma fZ (s:Fin 4) (a b:Fin 16):
    a.val/ (2^ (s.val+1))=b.val/ (2^ (s.val+1))->
    a.val^^^b.val<2^ (s.val+1):=by
  revert s a b;decide
private lemma dZ {d x l:ℕ} (hd:0< d) (hdiv:x/d=l/d):
    (l/d)*d≤ x∧x- (l/d)*d< d:=by
  have h1:=Nat.div_add_mod x d
  have h2:=Nat.mod_lt x hd
  rw [hdiv,Nat.mul_comm] at h1
  omega
private def bxLP (s base m x:ℕ):ℕ:=
  if 23≤ x∧x<31∧2≤ s∧ (x-23)/ (2^ (s-1))=base/ (2^s) then
    23+ ((x-23)^^^ (m/2))
  else if 21≤ x∧x<23∧s=4 then
    21+ ((x-21)^^^ (m/8))
  else x
private def bxLL (s base m z:ℕ):ℕ:=
  if z<16∧z/ (2^s)=base/ (2^s) then
    z^^^m
  else if 27≤ z∧z<31∧3≤ s∧ (z-27)/ (2^ (s-2))=base/ (2^s) then
    27+ ((z-27)^^^ (m/4))
  else z
private lemma pO (s:Fin 4) (k:Fin 16):
    let sv:=s.val+1
    let base:= (k.val/2^sv)*2^sv
    let m:=k.val%2^sv
    (∀x:Fin 31,bxLP sv base m x.val<31∧bxLP sv base m (bxLP sv base m x.val)=x.val)∧
    (∀z:Fin 31,bxLL sv base m z.val<31∧bxLL sv base m (bxLL sv base m z.val)=z.val)∧
    (∀x:Fin 16,bxLP sv base m x.val=x.val)∧
    (∀z:Fin 16,
      (z.val/2^sv=base/2^sv->bxLL sv base m z.val=z.val^^^m∧
        bxLL sv base m z.val<16∧bxLL sv base m z.val/2^sv=base/2^sv)∧
      (z.val/2^sv≠base/2^sv->bxLL sv base m z.val=z.val)):=by
  revert s k
  decide+kernel
private lemma iZ (s:Fin 4) (k:Fin 16):
    let sv:=s.val+1
    let base:= (k.val/2^sv)*2^sv
    let m:=k.val%2^sv
    ∀e∈hF,sD (bxLP sv base m e.1) (bxLL sv base m e.2)=true:=by
  revert s k
  decide+kernel
private def bxPP (s base m x:ℕ):ℕ:=
  if x<16∧x/ (2^s)=base/ (2^s) then
    x^^^m
  else if 16≤ x∧x<20∧3≤ s∧ (x-16)/ (2^ (s-2))=base/ (2^s) then
    16+ ((x-16)^^^ (m/4))
  else x
private def bxPL (s base m z:ℕ):ℕ:=
  if 16≤ z∧z<24∧2≤ s∧ (z-16)/ (2^ (s-1))=base/ (2^s) then
    16+ ((z-16)^^^ (m/2))
  else if 24≤ z∧z<26∧s=4 then
    24+ ((z-24)^^^ (m/8))
  else z
private lemma pP (s:Fin 4) (k:Fin 16):
    let sv:=s.val+1
    let base:= (k.val/2^sv)*2^sv
    let m:=k.val%2^sv
    (∀x:Fin 31,bxPP sv base m x.val<31∧bxPP sv base m (bxPP sv base m x.val)=x.val)∧
    (∀z:Fin 31,bxPL sv base m z.val<31∧bxPL sv base m (bxPL sv base m z.val)=z.val)∧
    (∀z:Fin 16,bxPL sv base m z.val=z.val)∧
    (∀x:Fin 16,
      (x.val/2^sv=base/2^sv->bxPP sv base m x.val=x.val^^^m∧
        bxPP sv base m x.val<16∧bxPP sv base m x.val/2^sv=base/2^sv)∧
      (x.val/2^sv≠base/2^sv->bxPP sv base m x.val=x.val)):=by
  revert s k
  decide+kernel
private lemma jA (s:Fin 4) (k:Fin 16):
    let sv:=s.val+1
    let base:= (k.val/2^sv)*2^sv
    let m:=k.val%2^sv
    ∀e∈hF,sD (bxPP sv base m e.1) (bxPL sv base m e.2)=true:=by
  revert s k
  decide+kernel
private structure sM (n:ℕ) (R:Fin n->Fin n->Bool)
    (adjP adjL forbP forbL:ℕ):Prop where
  adj_sub: ∀x z:Fin n, (wA n adjP x.val).testBit z.val=true->R x z=true
  adj_sym: ∀x z:Fin n,
    (wA n adjP x.val).testBit z.val= (wA n adjL z.val).testBit x.val
  tree_sub: ∀x z:Fin n,sD x.val z.val=true->
    (wA n adjP x.val).testBit z.val=true
  forb_disj: ∀x z:Fin n, (wA n forbP x.val).testBit z.val=true->R x z=false
  forb_sym: ∀x z:Fin n,
    (wA n forbP x.val).testBit z.val= (wA n forbL z.val).testBit x.val
  forb_act: ∀x z:Fin n, (wA n forbP x.val).testBit z.val=true->
    (x.val<16∨31≤ x.val)∧ (z.val<16∨31≤ z.val)
private lemma eA {n:ℕ} {R:Fin n->Fin n->Bool}
    {adjP adjL forbP forbL p l:ℕ} (hp:p< n) (hl:l< n)
    (hinv:sM n R adjP adjL forbP forbL) (hR:R ⟨p,hp⟩ ⟨l,hl⟩=true):
    sM n R (wB n adjP p l) (wB n adjL l p) forbP forbL where
  adj_sub x z hb:=by
    rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx,hz⟩
    · exact hinv.adj_sub x z h1
    · have hxx:x= ⟨p,hp⟩:=Fin.ext hx
      have hzz:z= ⟨l,hl⟩:=Fin.ext hz
      subst hxx;subst hzz;exact hR
  adj_sym x z:=by
    rw [eR hl z.isLt,eR hp x.isLt,hinv.adj_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  tree_sub x z ht:=by
    rw [eR hl z.isLt,hinv.tree_sub x z ht]
    rfl
  forb_disj:=hinv.forb_disj
  forb_sym:=hinv.forb_sym
  forb_act:=hinv.forb_act
private lemma eB {n:ℕ} {R:Fin n->Fin n->Bool}
    {adjP adjL forbP forbL p l:ℕ} (hp:p< n) (hl:l< n)
    (Co:p<16∨31≤ p) (Cp:l<16∨31≤ l)
    (hinv:sM n R adjP adjL forbP forbL) (hR:R ⟨p,hp⟩ ⟨l,hl⟩=false):
    sM n R adjP adjL (wB n forbP p l) (wB n forbL l p) where
  adj_sub:=hinv.adj_sub
  adj_sym:=hinv.adj_sym
  tree_sub:=hinv.tree_sub
  forb_disj x z hb:=by
    rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx,hz⟩
    · exact hinv.forb_disj x z h1
    · have hxx:x= ⟨p,hp⟩:=Fin.ext hx
      have hzz:z= ⟨l,hl⟩:=Fin.ext hz
      subst hxx;subst hzz;exact hR
  forb_sym x z:=by
    rw [eR hl z.isLt,eR hp x.isLt,hinv.forb_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  forb_act x z hb:=by
    rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx,hz⟩
    · exact hinv.forb_act x z h1
    · rw [hx,hz];exact ⟨Co,Cp⟩
private lemma eC {n adjL forbL f0 base sz:ℕ}
    (h:kU n adjL forbL f0 base sz=true):
    ∀j< sz,wA n adjL (base+j)= (1<<< (23+ (base+j)/2))∧
      wA n forbL (base+j)=f0:=by
  induction sz with
  | zero=>intro j hj;omega
  | succ sz ih=>
    unfold kU at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro j hj
    by_cases heq:j=sz
    · subst heq;exact h.1
    · exact ih h.2 j (by omega)
private lemma eD {n adjP forbP f0 base sz:ℕ}
    (h:kV n adjP forbP f0 base sz=true):
    ∀j< sz,wA n adjP (base+j)= (1<<< (16+ (base+j)/2))∧
      wA n forbP (base+j)=f0:=by
  induction sz with
  | zero=>intro j hj;omega
  | succ sz ih=>
    unfold kV at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro j hj
    by_cases heq:j=sz
    · subst heq;exact h.1
    · exact ih h.2 j (by omega)
private lemma hH {n:ℕ} (hn1:32≤ n) (hn2:n≤34)
    (fuel:ℕ) {adjP adjL forbP forbL:ℕ} {tr rest:List (ℕ×ℕ)}
    (hok:wE n fuel adjP adjL forbP forbL tr=some rest):
    ∀R:Fin n->Fin n->Bool,sA n R->vY n R->
      sM n R adjP adjL forbP forbL->False:=by
  induction fuel generalizing adjP adjL forbP forbL tr rest with
  | zero=>simp [wE] at hok
  | succ fuel ih=>
    intro R hR ht hinv
    unfold wE at hok
    cases hrd:wD tr with
    | none=>simp [hrd] at hok
    | some pair=>
      rcases pair with ⟨tok,tr1⟩
      simp only [hrd] at hok
      by_cases ht19:tok<19
      · simp only [ht19, ↓reduceIte] at hok
        split at hok
        · rename_i Bs
          exact bZ hn1 hn2 hR
            (fun p l hl1 hl2 hinc=>hinv.tree_sub p l (cS hn1 hR ht hl1 hl2 hinc))
            (fun p l1 l2 hp hl1 hl2 hs h1 h2=>iW hn1 hR ht hp hl1 hl2 hs h1 h2)
            hinv.adj_sub hinv.adj_sym hinv.forb_disj Bs
        · cases hok
      · simp only [ht19, ↓reduceIte] at hok
        by_cases ht38:tok<38
        · simp only [ht38, ↓reduceIte] at hok
          split at hok
          · rename_i Bs
            exact bZ hn1 hn2 hR.transpose
              (fun l p hp1 hp2 hinc=>
                (hinv.adj_sym p l).symm.trans (hinv.tree_sub p l (bV hn1 hR ht hp1 hp2 hinc)))
              (fun l p1 p2 hl hp1 hp2 hs h1 h2=>iX hn1 hR ht hl hp1 hp2 hs h1 h2)
              (fun z x hb=>hinv.adj_sub x z ((hinv.adj_sym x z).trans hb))
              (fun z x=> (hinv.adj_sym x z).symm)
              (fun z x hb=>hinv.forb_disj x z ((hinv.forb_sym x z).trans hb))
              Bs
          · cases hok
        · simp only [ht38, ↓reduceIte] at hok
          set x:=tok-38
          set l:=vZ (x%19)
          set y:=x/19
          set p:=vZ (y%19)
          set sym:=y/19
          have Co:p<16∨31≤ p:=by dsimp [p,vZ];split_ifs<;> omega
          have Cp:l<16∨31≤ l:=by dsimp [l,vZ];split_ifs<;> omega
          have Bt:p< n:=by by_contra h;simp [h] at hok
          simp only [Bt, ↓reduceIte] at hok
          have Bu:l< n:=by by_contra h;simp [h] at hok
          simp only [Bu, ↓reduceIte] at hok
          have Eu:sym≤8:=by by_contra h;simp [h] at hok
          simp only [Eu, ↓reduceIte] at hok
          have At:sI n adjP adjL forbP forbL p l sym=true:=by
            by_contra h;simp [h] at hok
          simp only [At, ↓reduceIte] at hok
          cases hyes:wE n fuel (wB n adjP p l) (wB n adjL l p) forbP forbL tr1 with
          | none=>simp [hyes] at hok
          | some tr2=>
            simp only [hyes] at hok
            have Ek: ∀R':Fin n->Fin n->Bool,sA n R'->vY n R'->
                sM n R' adjP adjL forbP forbL->R' ⟨p,Bt⟩ ⟨l,Bu⟩=false:=by
              intro R' hR' ht' Dy
              cases hpl:R' ⟨p,Bt⟩ ⟨l,Bu⟩
              · rfl
              · exact (ih hyes R' hR' ht' (eA Bt Bu Dy hpl)).elim
            have Ha:sM n R adjP adjL
                (fV n forbP forbL p l sym).1
                (fV n forbP forbL p l sym).2:=by
              unfold fV
              by_cases hs0:sym=0
              · simp only [hs0, ↓reduceIte]
                exact eB Bt Bu Co Cp hinv (Ek R hR ht hinv)
              · simp only [hs0, ↓reduceIte]
                by_cases hs4:sym≤4
                · simp only [hs4, ↓reduceIte]
                  unfold sI at At
                  simp only [hs0,hs4, ↓reduceIte] at At
                  have hl16:l<16:=by
                    by_contra hge;simp [hge] at At
                  simp only [hl16, ↓reduceIte] at At
                  have hblk:=eC At
                  set sz:=1<<<sym
                  set base:= (l>>>sym)<<<sym
                  have Av:sz=2^sym:=by dsimp [sz];rw [Nat.shiftLeft_eq,one_mul]
                  have Ai:base= (l/2^sym)*2^sym:=by
                    dsimp [base];rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
                  have Ao:base/2^sym=l/2^sym:=by
                    rw [Ai,Nat.mul_div_cancel _ (Nat.two_pow_pos sym)]
                  have Bf:base+sz≤16:=by
                    rw [Av,Ai]
                    rcases show sym=1∨sym=2∨sym=3∨sym=4 by omega with
                      hs | hs | hs | hs<;> rw [hs]<;> omega
                  have Cq: ∀ (j:ℕ) (hj:j< sz),
                      R ⟨p,Bt⟩ ⟨base+j,lt_of_lt_of_le (Nat.add_lt_add_left hj base) (Bf.trans (by omega))⟩=false:=by
                    intro j hj
                    have hu16:base+j<16:=lt_of_lt_of_le (Nat.add_lt_add_left hj base) Bf
                    have Cg:l/2^sym= (base+j)/2^sym:=by
                      have hj0:j/2^sym=0:=Nat.div_eq_of_lt (Av▸hj)
                      rw [Ai,Nat.mul_comm (l/2^sym),
                        Nat.mul_add_div (Nat.two_pow_pos sym),hj0,Nat.add_zero]
                    let sf:Fin 4:= ⟨sym-1,by omega⟩
                    have hsv:sf.val+1=sym:=by dsimp [sf];omega
                    let m:=l^^^ (base+j)
                    have Dz:m<2^sym:=by
                      have:=fZ sf ⟨l,hl16⟩ ⟨base+j,hu16⟩
                        (by simpa [hsv] using Cg)
                      simpa [hsv,m] using this
                    have El:base+m<16:=by rw [Av] at Bf;omega
                    let kf:Fin 16:= ⟨base+m,El⟩
                    have Em:kf.val/2^sym=l/2^sym:=by
                      dsimp [kf]
                      rw [Ai,Nat.mul_comm (l/2^sym),
                        Nat.mul_add_div (Nat.two_pow_pos sym),
                        Nat.div_eq_of_lt Dz,Nat.add_zero]
                    have Dp: (kf.val/2^ (sf.val+1))*2^ (sf.val+1)=base:=by
                      rw [hsv,Em,Ai]
                    have hk_m:kf.val%2^ (sf.val+1)=m:=by
                      rw [hsv];dsimp [kf]
                      rw [Ai,Nat.mul_comm (l/2^sym),Nat.mul_add_mod,
                        Nat.mod_eq_of_lt Dz]
                    have Al:=pO sf kf
                    have Bx:=iZ sf kf
                    dsimp only at Al Bx
                    rw [Dp,hk_m,hsv] at Al Bx
                    let gPf:Fin n->Fin n:=fun a=>
                      if ha:a.val<31 then
                        ⟨bxLP sym base m a.val,by have h1:bxLP sym base m a.val<31:= (Al.1 ⟨a.val,ha⟩).1;omega⟩
                      else a
                    let gLf:Fin n->Fin n:=fun b=>
                      if hb:b.val<31 then
                        ⟨bxLL sym base m b.val,by have h1:bxLL sym base m b.val<31:= (Al.2.1 ⟨b.val,hb⟩).1;omega⟩
                      else b
                    have Ca: ∀a:Fin n,gPf (gPf a)=a:=by
                      intro a;apply Fin.ext;dsimp [gPf]
                      by_cases ha:a.val<31
                      · have hlt:= (Al.1 ⟨a.val,ha⟩).1
                        simp only [ha, ↓reduceDIte,hlt]
                        exact (Al.1 ⟨a.val,ha⟩).2
                      · simp [ha]
                    have Cb: ∀b:Fin n,gLf (gLf b)=b:=by
                      intro b;apply Fin.ext;dsimp [gLf]
                      by_cases hb:b.val<31
                      · have hlt:= (Al.2.1 ⟨b.val,hb⟩).1
                        simp only [hb, ↓reduceDIte,hlt]
                        exact (Al.2.1 ⟨b.val,hb⟩).2
                      · simp [hb]
                    let gP:Equiv.Perm (Fin n):= ⟨gPf,gPf,Ca,Ca⟩
                    let gL:Equiv.Perm (Fin n):= ⟨gLf,gLf,Cb,Cb⟩
                    let R':=fun a b=>R (gP a) (gL b)
                    have hR':sA n R':=hR.perm gP gL
                    have Dq: ∀a:Fin n, (a.val<16∨31≤ a.val)->gP a=a:=by
                      intro a ha;apply Fin.ext;dsimp [gP,gPf]
                      rcases ha with ha16 | ha31
                      · simp only [show a.val<31 by omega, ↓reduceDIte]
                        exact Al.2.2.1 ⟨a.val,ha16⟩
                      · simp [show ¬ (a.val<31) by omega]
                    have ht':vY n R':=by
                      intro a b htab
                      obtain ⟨ha31,hb31⟩:=fT htab
                      have hmem:= (dJ ⟨a.val,ha31⟩ ⟨b.val,hb31⟩).mpr htab
                      apply ht (gP a) (gL b)
                      dsimp [gP,gL,gPf,gLf]
                      simp only [ha31,hb31, ↓reduceDIte]
                      exact Bx (a.val,b.val) hmem
                    have Dy:sM n R' adjP adjL forbP forbL:=by
                      refine ⟨?_,hinv.adj_sym,hinv.tree_sub, ?_,hinv.forb_sym,hinv.forb_act⟩
                      · intro a b hab
                        by_cases Cr:16≤ b.val∧b.val<31
                        · exact ht' a b (cS hn1 hR ht Cr.1 Cr.2 (hinv.adj_sub a b hab))
                        · by_cases Cs:16≤ a.val∧a.val<31
                          · exact ht' a b (bV hn1 hR ht Cs.1 Cs.2 (hinv.adj_sub a b hab))
                          · by_cases Bq:b.val<16∧b.val/2^sym=l/2^sym
                            · have ⟨hlo,hhi⟩:=dZ (Nat.two_pow_pos sym) Bq.2
                              have hbj:b.val-base< sz:=by rw [Av,Ai];exact hhi
                              have hbe:base+ (b.val-base)=b.val:=by rw [Ai];omega
                              have hrow:= (hblk (b.val-base) hbj).1
                              rw [hbe] at hrow
                              have hbit: (wA n adjL b.val).testBit a.val=true:=
                                (hinv.adj_sym a b).symm.trans hab
                              rw [hrow,pN,beq_iff_eq] at hbit
                              exact ht' a b (by unfold sD;simp [Bq.1,hbit.symm])
                            · have hga:gP a=a:=Dq a (by omega)
                              have hgb:gL b=b:=by
                                apply Fin.ext;dsimp [gL,gLf]
                                by_cases hb31:b.val<31
                                · simp only [hb31, ↓reduceDIte]
                                  have hb16:b.val<16:=by omega
                                  have Ct:b.val/2^sym≠base/2^sym:=by
                                    rw [Ao];exact fun hd=>Bq ⟨hb16,hd⟩
                                  exact (Al.2.2.2 ⟨b.val,hb16⟩).2 Ct
                                · simp [hb31]
                              dsimp [R'];rw [hga,hgb];exact hinv.adj_sub a b hab
                      · intro a b hab
                        have Cc:=hinv.forb_act a b hab
                        have hga:gP a=a:=Dq a Cc.1
                        dsimp [R'];rw [hga]
                        by_cases Bq:b.val<16∧b.val/2^sym=l/2^sym
                        · have Hb:b.val/2^sym=base/2^sym:=Bq.2.trans Ao.symm
                          have h1:= (Al.2.2.2 ⟨b.val,Bq.1⟩).1 Hb
                          have Hc: (gL b).val=bxLL sym base m b.val:=by
                            dsimp [gL,gLf];simp [show b.val<31 by omega]
                          have ⟨hlo1,hhi1⟩:=dZ (Nat.two_pow_pos sym) Bq.2
                          have Hd: (gL b).val/2^sym=l/2^sym:=by
                            rw [Hc,h1.2.2,Ao]
                          have ⟨hlo2,hhi2⟩:=dZ (Nat.two_pow_pos sym) Hd
                          have hf1:= (hblk (b.val-base) (by rw [Av,Ai];exact hhi1)).2
                          have hf2:= (hblk ((gL b).val-base) (by rw [Av,Ai];exact hhi2)).2
                          rw [show base+ (b.val-base)=b.val by rw [Ai];omega] at hf1
                          rw [show base+ ((gL b).val-base)= (gL b).val by rw [Ai];omega] at hf2
                          have hflb: (wA n forbL b.val).testBit a.val=true:=
                            (hinv.forb_sym a b).symm.trans hab
                          rw [hf1,<-hf2] at hflb
                          exact hinv.forb_disj a (gL b) ((hinv.forb_sym a (gL b)).trans hflb)
                        · have hgb:gL b=b:=by
                            apply Fin.ext;dsimp [gL,gLf]
                            by_cases hb31:b.val<31
                            · simp only [hb31, ↓reduceDIte]
                              have hb16:b.val<16:=by rcases Cc.2 with h' | h'<;> omega
                              have Ct:b.val/2^sym≠base/2^sym:=by
                                rw [Ao];exact fun hd=>Bq ⟨hb16,hd⟩
                              exact (Al.2.2.2 ⟨b.val,hb16⟩).2 Ct
                            · simp [hb31]
                          rw [hgb];exact hinv.forb_disj a b hab
                    have hres:=Ek R' hR' ht' Dy
                    have He:gP ⟨p,Bt⟩= ⟨p,Bt⟩:=Dq _ Co
                    have Hf:gL ⟨l,Bu⟩= ⟨base+j,by omega⟩:=by
                      apply Fin.ext;dsimp [gL,gLf]
                      simp only [show l<31 by omega, ↓reduceDIte]
                      have h1:= ((Al.2.2.2 ⟨l,hl16⟩).1 Ao.symm).1
                      rw [h1]
                      exact dL ⟨l,hl16⟩ ⟨base+j,hu16⟩
                    dsimp [R'] at hres
                    rw [He,Hf] at hres
                    exact hres
                  have Fz: ∀k≤ sz,∀fP fL,
                      sM n R adjP adjL fP fL->
                      sM n R adjP adjL (mU n p base k fP fL).1
                        (mU n p base k fP fL).2:=by
                    intro k hk
                    induction k with
                    | zero=>intro fP fL hi;exact hi
                    | succ k ihk=>
                      intro fP fL hi
                      unfold mU
                      exact ihk (by omega) _ _
                        (eB Bt (by omega) Co (Or.inl (by omega))
                          hi (Cq k (by omega)))
                  exact Fz sz le_rfl forbP forbL hinv
                ·
                  simp only [hs4, ↓reduceIte]
                  unfold sI at At
                  simp only [hs0,hs4,Eu, ↓reduceIte] at At
                  set s:=sym-4
                  have hp16:p<16:=by
                    by_contra hge;simp [hge] at At
                  simp only [hp16, ↓reduceIte] at At
                  have hblk:=eD At
                  set sz:=1<<<s
                  set base:= (p>>>s)<<<s
                  have Av:sz=2^s:=by dsimp [sz];rw [Nat.shiftLeft_eq,one_mul]
                  have Ai:base= (p/2^s)*2^s:=by
                    dsimp [base];rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
                  have Ao:base/2^s=p/2^s:=by
                    rw [Ai,Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
                  have Bf:base+sz≤16:=by
                    rw [Av,Ai]
                    rcases show s=1∨s=2∨s=3∨s=4 by omega with
                      hs | hs | hs | hs<;> rw [hs]<;> omega
                  have Cq: ∀ (j:ℕ) (hj:j< sz),
                      R ⟨base+j,lt_of_lt_of_le (Nat.add_lt_add_left hj base) (Bf.trans (by omega))⟩ ⟨l,Bu⟩=false:=by
                    intro j hj
                    have hu16:base+j<16:=lt_of_lt_of_le (Nat.add_lt_add_left hj base) Bf
                    have Cg:p/2^s= (base+j)/2^s:=by
                      have hj0:j/2^s=0:=Nat.div_eq_of_lt (Av▸hj)
                      rw [Ai,Nat.mul_comm (p/2^s),
                        Nat.mul_add_div (Nat.two_pow_pos s),hj0,Nat.add_zero]
                    let sf:Fin 4:= ⟨s-1,by omega⟩
                    have hsv:sf.val+1=s:=by dsimp [sf];omega
                    let m:=p^^^ (base+j)
                    have Dz:m<2^s:=by
                      have:=fZ sf ⟨p,hp16⟩ ⟨base+j,hu16⟩
                        (by simpa [hsv] using Cg)
                      simpa [hsv,m] using this
                    have El:base+m<16:=by rw [Av] at Bf;omega
                    let kf:Fin 16:= ⟨base+m,El⟩
                    have Em:kf.val/2^s=p/2^s:=by
                      dsimp [kf]
                      rw [Ai,Nat.mul_comm (p/2^s),
                        Nat.mul_add_div (Nat.two_pow_pos s),
                        Nat.div_eq_of_lt Dz,Nat.add_zero]
                    have Dp: (kf.val/2^ (sf.val+1))*2^ (sf.val+1)=base:=by
                      rw [hsv,Em,Ai]
                    have hk_m:kf.val%2^ (sf.val+1)=m:=by
                      rw [hsv];dsimp [kf]
                      rw [Ai,Nat.mul_comm (p/2^s),Nat.mul_add_mod,
                        Nat.mod_eq_of_lt Dz]
                    have Al:=pP sf kf
                    have Bx:=jA sf kf
                    dsimp only at Al Bx
                    rw [Dp,hk_m,hsv] at Al Bx
                    let gPf:Fin n->Fin n:=fun a=>
                      if ha:a.val<31 then
                        ⟨bxPP s base m a.val,by have h1:bxPP s base m a.val<31:= (Al.1 ⟨a.val,ha⟩).1;omega⟩
                      else a
                    let gLf:Fin n->Fin n:=fun b=>
                      if hb:b.val<31 then
                        ⟨bxPL s base m b.val,by have h1:bxPL s base m b.val<31:= (Al.2.1 ⟨b.val,hb⟩).1;omega⟩
                      else b
                    have Ca: ∀a:Fin n,gPf (gPf a)=a:=by
                      intro a;apply Fin.ext;dsimp [gPf]
                      by_cases ha:a.val<31
                      · have hlt:= (Al.1 ⟨a.val,ha⟩).1
                        simp only [ha, ↓reduceDIte,hlt]
                        exact (Al.1 ⟨a.val,ha⟩).2
                      · simp [ha]
                    have Cb: ∀b:Fin n,gLf (gLf b)=b:=by
                      intro b;apply Fin.ext;dsimp [gLf]
                      by_cases hb:b.val<31
                      · have hlt:= (Al.2.1 ⟨b.val,hb⟩).1
                        simp only [hb, ↓reduceDIte,hlt]
                        exact (Al.2.1 ⟨b.val,hb⟩).2
                      · simp [hb]
                    let gP:Equiv.Perm (Fin n):= ⟨gPf,gPf,Ca,Ca⟩
                    let gL:Equiv.Perm (Fin n):= ⟨gLf,gLf,Cb,Cb⟩
                    let R':=fun a b=>R (gP a) (gL b)
                    have hR':sA n R':=hR.perm gP gL
                    have Dr: ∀b:Fin n, (b.val<16∨31≤ b.val)->gL b=b:=by
                      intro b hb;apply Fin.ext;dsimp [gL,gLf]
                      rcases hb with hb16 | hb31
                      · simp only [show b.val<31 by omega, ↓reduceDIte]
                        exact Al.2.2.1 ⟨b.val,hb16⟩
                      · simp [show ¬ (b.val<31) by omega]
                    have ht':vY n R':=by
                      intro a b htab
                      obtain ⟨ha31,hb31⟩:=fT htab
                      have hmem:= (dJ ⟨a.val,ha31⟩ ⟨b.val,hb31⟩).mpr htab
                      apply ht (gP a) (gL b)
                      dsimp [gP,gL,gPf,gLf]
                      simp only [ha31,hb31, ↓reduceDIte]
                      exact Bx (a.val,b.val) hmem
                    have Dy:sM n R' adjP adjL forbP forbL:=by
                      refine ⟨?_,hinv.adj_sym,hinv.tree_sub, ?_,hinv.forb_sym,hinv.forb_act⟩
                      · intro a b hab
                        by_cases Cr:16≤ b.val∧b.val<31
                        · exact ht' a b (cS hn1 hR ht Cr.1 Cr.2 (hinv.adj_sub a b hab))
                        · by_cases Cs:16≤ a.val∧a.val<31
                          · exact ht' a b (bV hn1 hR ht Cs.1 Cs.2 (hinv.adj_sub a b hab))
                          · by_cases Br:a.val<16∧a.val/2^s=p/2^s
                            · have ⟨hlo,hhi⟩:=dZ (Nat.two_pow_pos s) Br.2
                              have haj:a.val-base< sz:=by rw [Av,Ai];exact hhi
                              have hae:base+ (a.val-base)=a.val:=by rw [Ai];omega
                              have hrow:= (hblk (a.val-base) haj).1
                              rw [hae] at hrow
                              have hbit:=hab
                              rw [hrow,pN,beq_iff_eq] at hbit
                              exact ht' a b (by unfold sD;simp [Br.1,hbit.symm])
                            · have hgb:gL b=b:=Dr b (by omega)
                              have hga:gP a=a:=by
                                apply Fin.ext;dsimp [gP,gPf]
                                by_cases ha31:a.val<31
                                · simp only [ha31, ↓reduceDIte]
                                  have ha16:a.val<16:=by omega
                                  have Ct:a.val/2^s≠base/2^s:=by
                                    rw [Ao];exact fun hd=>Br ⟨ha16,hd⟩
                                  exact (Al.2.2.2 ⟨a.val,ha16⟩).2 Ct
                                · simp [ha31]
                              dsimp [R'];rw [hga,hgb];exact hinv.adj_sub a b hab
                      · intro a b hab
                        have Cc:=hinv.forb_act a b hab
                        have hgb:gL b=b:=Dr b Cc.2
                        dsimp [R'];rw [hgb]
                        by_cases Br:a.val<16∧a.val/2^s=p/2^s
                        · have Hg:a.val/2^s=base/2^s:=Br.2.trans Ao.symm
                          have h1:= (Al.2.2.2 ⟨a.val,Br.1⟩).1 Hg
                          have Hh: (gP a).val=bxPP s base m a.val:=by
                            dsimp [gP,gPf];simp [show a.val<31 by omega]
                          have ⟨hlo1,hhi1⟩:=dZ (Nat.two_pow_pos s) Br.2
                          have Hi: (gP a).val/2^s=p/2^s:=by
                            rw [Hh,h1.2.2,Ao]
                          have ⟨hlo2,hhi2⟩:=dZ (Nat.two_pow_pos s) Hi
                          have hf1:= (hblk (a.val-base) (by rw [Av,Ai];exact hhi1)).2
                          have hf2:= (hblk ((gP a).val-base) (by rw [Av,Ai];exact hhi2)).2
                          rw [show base+ (a.val-base)=a.val by rw [Ai];omega] at hf1
                          rw [show base+ ((gP a).val-base)= (gP a).val by rw [Ai];omega] at hf2
                          have hfpb: (wA n forbP a.val).testBit b.val=true:=hab
                          rw [hf1,<-hf2] at hfpb
                          exact hinv.forb_disj (gP a) b hfpb
                        · have hga:gP a=a:=by
                            apply Fin.ext;dsimp [gP,gPf]
                            by_cases ha31:a.val<31
                            · simp only [ha31, ↓reduceDIte]
                              have ha16:a.val<16:=by rcases Cc.1 with h' | h'<;> omega
                              have Ct:a.val/2^s≠base/2^s:=by
                                rw [Ao];exact fun hd=>Br ⟨ha16,hd⟩
                              exact (Al.2.2.2 ⟨a.val,ha16⟩).2 Ct
                            · simp [ha31]
                          rw [hga];exact hinv.forb_disj a b hab
                    have hres:=Ek R' hR' ht' Dy
                    have Hj:gL ⟨l,Bu⟩= ⟨l,Bu⟩:=Dr _ Cp
                    have Hk:gP ⟨p,Bt⟩= ⟨base+j,by omega⟩:=by
                      apply Fin.ext;dsimp [gP,gPf]
                      simp only [show p<31 by omega, ↓reduceDIte]
                      have h1:= ((Al.2.2.2 ⟨p,hp16⟩).1 Ao.symm).1
                      rw [h1]
                      exact dL ⟨p,hp16⟩ ⟨base+j,hu16⟩
                    dsimp [R'] at hres
                    rw [Hk,Hj] at hres
                    exact hres
                  have Fz: ∀k≤ sz,∀fP fL,
                      sM n R adjP adjL fP fL->
                      sM n R adjP adjL (mV n l base k fP fL).1
                        (mV n l base k fP fL).2:=by
                    intro k hk
                    induction k with
                    | zero=>intro fP fL hi;exact hi
                    | succ k ihk=>
                      intro fP fL hi
                      unfold mV
                      exact ihk (by omega) _ _
                        (eB (by omega) Bu (Or.inl (by omega)) Cp
                          hi (Cq k (by omega)))
                  exact Fz sz le_rfl forbP forbL hinv
            exact ih hok R hR ht Ha
private lemma eS {n:ℕ} (hn1:32≤ n) (hn2:n≤34)
    {adjP adjL forbP forbL:ℕ} {tr:List (ℕ×ℕ)}
    (hchk:pM n adjP adjL forbP forbL tr=true)
    (R:Fin n->Fin n->Bool) (hR:sA n R) (ht:vY n R)
    (hinv:sM n R adjP adjL forbP forbL):False:=by
  unfold pM at hchk
  cases hrun:wE n 50 adjP adjL forbP forbL tr with
  | none=>simp [hrun] at hchk
  | some rest=>
    cases rest with
    | nil=>exact hH hn1 hn2 50 hrun R hR ht hinv
    | cons _ _=>simp [hrun] at hchk
private lemma eT {n:ℕ} (es:List (ℕ×ℕ)) {aP aL:ℕ}
    {R:Fin n->Fin n->Bool}
    (hes: ∀e∈es,∃ (hp:e.1< n) (hl:e.2< n),R ⟨e.1,hp⟩ ⟨e.2,hl⟩=true)
    (hsub: ∀x z:Fin n, (wA n aP x.val).testBit z.val=true->R x z=true)
    (hsym: ∀x z:Fin n, (wA n aP x.val).testBit z.val= (wA n aL z.val).testBit x.val):
    (∀x z:Fin n, (wA n (kW n es aP aL).1 x.val).testBit z.val=true->R x z=true)∧
    (∀x z:Fin n, (wA n (kW n es aP aL).1 x.val).testBit z.val=
      (wA n (kW n es aP aL).2 z.val).testBit x.val)∧
    (∀x z:Fin n, (wA n aP x.val).testBit z.val=true->
      (wA n (kW n es aP aL).1 x.val).testBit z.val=true)∧
    (∀e∈es,e.1< n->e.2< n->
      (wA n (kW n es aP aL).1 e.1).testBit e.2=true):=by
  induction es generalizing aP aL with
  | nil=>
    exact ⟨hsub,hsym,fun _ _ h=>h,fun _ h=>by cases h⟩
  | cons e rest ih=>
    rcases e with ⟨p,l⟩
    obtain ⟨hp,hl,hRpl⟩:=hes (p,l) (by simp)
    have Jf: ∀x z:Fin n, (wA n (wB n aP p l) x.val).testBit z.val=true->R x z=true:=by
      intro x z hb
      rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx,hz⟩
      · exact hsub x z h1
      · have hxx:x= ⟨p,hp⟩:=Fin.ext hx
        have hzz:z= ⟨l,hl⟩:=Fin.ext hz
        subst hxx;subst hzz;exact hRpl
    have Jg: ∀x z:Fin n, (wA n (wB n aP p l) x.val).testBit z.val=
        (wA n (wB n aL l p) z.val).testBit x.val:=by
      intro x z
      rw [eR hl z.isLt,eR hp x.isLt,hsym x z]
      congr 1;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];tauto
    obtain ⟨h1,h2,h3,h4⟩:=ih (fun e' he'=>hes e' (by simp [he'])) Jf Jg
    refine ⟨h1,h2,fun x z hb=>h3 x z (by rw [eR hl z.isLt,hb];rfl), ?_⟩
    intro e' he' hp' hl'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h3 ⟨p,hp'⟩ ⟨l,hl'⟩ (by rw [eR hl' hl'];simp)
    · exact h4 e' hmem hp' hl'
private lemma eE {n:ℕ} (es:List (ℕ×ℕ)) {fP fL:ℕ}
    {R:Fin n->Fin n->Bool}
    (hes: ∀e∈es,∃ (hp:e.1< n) (hl:e.2< n),
      (e.1<16∨31≤ e.1)∧ (e.2<16∨31≤ e.2)∧R ⟨e.1,hp⟩ ⟨e.2,hl⟩=false)
    (Hz: ∀x z:Fin n, (wA n fP x.val).testBit z.val=true->R x z=false)
    (hsym: ∀x z:Fin n, (wA n fP x.val).testBit z.val= (wA n fL z.val).testBit x.val)
    (hact: ∀x z:Fin n, (wA n fP x.val).testBit z.val=true->
      (x.val<16∨31≤ x.val)∧ (z.val<16∨31≤ z.val)):
    (∀x z:Fin n, (wA n (kW n es fP fL).1 x.val).testBit z.val=true->R x z=false)∧
    (∀x z:Fin n, (wA n (kW n es fP fL).1 x.val).testBit z.val=
      (wA n (kW n es fP fL).2 z.val).testBit x.val)∧
    (∀x z:Fin n, (wA n (kW n es fP fL).1 x.val).testBit z.val=true->
      (x.val<16∨31≤ x.val)∧ (z.val<16∨31≤ z.val)):=by
  induction es generalizing fP fL with
  | nil=>exact ⟨Hz,hsym,hact⟩
  | cons e rest ih=>
    rcases e with ⟨p,l⟩
    obtain ⟨hp,hl,hpa,hla,hRpl⟩:=hes (p,l) (by simp)
    refine ih (fun e' he'=>hes e' (by simp [he'])) ?_ ?_ ?_
    · intro x z hb
      rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx,hz⟩
      · exact Hz x z h1
      · have hxx:x= ⟨p,hp⟩:=Fin.ext hx
        have hzz:z= ⟨l,hl⟩:=Fin.ext hz
        subst hxx;subst hzz;exact hRpl
    · intro x z
      rw [eR hl z.isLt,eR hp x.isLt,hsym x z]
      congr 1;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];tauto
    · intro x z hb
      rw [eR hl z.isLt,Bool.or_eq_true,decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx,hz⟩
      · exact hact x z h1
      · rw [hx,hz];exact ⟨hpa,hla⟩
private lemma mX {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (ht:vY n R)
    (extraEdges extraForbs:List (ℕ×ℕ))
    (he: ∀e∈extraEdges,∃ (hp:e.1< n) (hl:e.2< n),R ⟨e.1,hp⟩ ⟨e.2,hl⟩=true)
    (hf: ∀e∈extraForbs,∃ (hp:e.1< n) (hl:e.2< n),
      (e.1<16∨31≤ e.1)∧ (e.2<16∨31≤ e.2)∧R ⟨e.1,hp⟩ ⟨e.2,hl⟩=false):
    let a:=kW n (hF++extraEdges) 0 0
    let f:=kW n extraForbs 0 0
    sM n R a.1 a.2 f.1 f.2:=by
  have Ii: ∀e∈hF++extraEdges,
      ∃ (hp:e.1< n) (hl:e.2< n),R ⟨e.1,hp⟩ ⟨e.2,hl⟩=true:=by
    intro e hmem
    rcases List.mem_append.mp hmem with hm | hm
    · have hb:e.1<31∧e.2<31∧sD e.1 e.2=true:=by
        have: ∀x∈hF,x.1<31∧x.2<31∧sD x.1 x.2=true:=by decide
        exact this e hm
      exact ⟨by omega,by omega,ht ⟨e.1,by omega⟩ ⟨e.2,by omega⟩ hb.2.2⟩
    · exact he e hm
  have Aw: ∀x z:Fin n, (wA n 0 x.val).testBit z.val=false:=by
    intro x z;rw [eQ n 0 x.val z.val z.isLt,Nat.zero_testBit]
  obtain ⟨ha1,ha2,_,ha4⟩:=eT (hF++extraEdges) Ii
    (fun x z hb=>by rw [Aw] at hb;cases hb)
    (fun x z=>by rw [Aw,Aw])
  obtain ⟨hf1,hf2,hf3⟩:=eE extraForbs hf
    (fun x z hb=>by rw [Aw] at hb;cases hb)
    (fun x z=>by rw [Aw,Aw])
    (fun x z hb=>by rw [Aw] at hb;cases hb)
  refine ⟨ha1,ha2, ?_,hf1,hf2,hf3⟩
  intro x z hte
  obtain ⟨hx31,hz31⟩:=fT hte
  have hmem: (x.val,z.val)∈hF:= (dJ ⟨x.val,hx31⟩ ⟨z.val,hz31⟩).mpr hte
  exact ha4 (x.val,z.val) (List.mem_append_left _ hmem) x.isLt z.isLt
private def pQ (n:ℕ) (extraEdges extraForbs:List (ℕ×ℕ)) (tr:List (ℕ×ℕ)):Bool:=
  let a:=kW n (hF++extraEdges) 0 0
  let f:=kW n extraForbs 0 0
  pM n a.1 a.2 f.1 f.2 tr
private lemma eU {n:ℕ} (hn1:32≤ n) (hn2:n≤34)
    {extraEdges extraForbs:List (ℕ×ℕ)} {tr:List (ℕ×ℕ)}
    (hchk:pQ n extraEdges extraForbs tr=true)
    (R:Fin n->Fin n->Bool) (hR:sA n R) (ht:vY n R)
    (he: ∀e∈extraEdges,∃ (hp:e.1< n) (hl:e.2< n),R ⟨e.1,hp⟩ ⟨e.2,hl⟩=true)
    (hf: ∀e∈extraForbs,∃ (hp:e.1< n) (hl:e.2< n),
      (e.1<16∨31≤ e.1)∧ (e.2<16∨31≤ e.2)∧R ⟨e.1,hp⟩ ⟨e.2,hl⟩=false):False:=by
  unfold pQ at hchk
  exact eS hn1 hn2 hchk R hR ht (mX hn1 ht extraEdges extraForbs he hf)
private def sN:List (ℕ×ℕ):=
  [(31,0), (31,1), (31,2), (31,3), (31,4), (31,5), (31,6), (31,7)]
private def mY:List (ℕ×ℕ):=
  [
    (5,101290019551094895), (5,28205188048877273), (5,75644321487096535), (5,15760385807969377),
    (5,2576148477064795), (5,497446135624695), (5,89197645734173907), (5,934053020645258),
    (5,584666543717862), (4,1242999439289)
  ]
private def mZ:List (ℕ×ℕ):=
  [
    (5,125703275151574869), (5,29489550401731265), (5,237905670930120805), (5,70391230126804472),
    (5,954189211429512), (5,43201425645296083), (5,1401807248464509), (5,852540433441),
    (5,85450145326378002), (5,220900377432333685), (5,29489550401731265), (5,237905670930120805),
    (5,284839652694331471), (5,66772218817927686), (5,3152148273374218), (5,16691820991747),
    (5,23813817670481073), (5,238839759293135679), (5,1168553969283377), (5,25915995698733458),
    (5,238372111400676392), (5,34557217807881773), (5,350665163403222), (5,229616544220514473),
    (5,3574516000204725), (5,12607386248801858), (5,1984591186335076), (5,116770281654599),
    (1,35)
  ]
private def jB:List (ℕ×ℕ):=
  [
    (5,301518124972536021), (5,65043419591737402), (5,3977656750971125), (5,2456256319429694),
    (5,9702470085432922), (5,583778522055596), (5,20664938850758429), (5,234356930531194),
    (5,15881133934657990), (5,3969146844825054), (5,36082400620053691), (5,228683130894128191),
    (5,20667847802054624), (5,233575385708286), (5,237411877929135), (5,11333823143669282),
    (5,35144935475782754), (5,1051355331304570), (5,11326186692201174), (5,20731807408217563),
    (5,12141264701574042), (5,233576218920405), (5,45761017428699385), (5,35604844468773003),
    (5,770440235664916), (5,584311350027842), (5,7004972439388060), (5,583991768257993),
    (5,15881135025191201), (5,4086165455013865), (5,219811743330972084), (5,584419216499231),
    (5,3102073651881067), (5,602246122817072), (5,24761223055048967), (5,2101538712082585),
    (5,4086556032055717), (5,2518545034929766), (5,822752558977342), (5,2108698940475612),
    (5,44483334040879917), (5,1051248821539084), (5,220404897679685372), (5,583707601943988),
    (5,15943251331849487), (5,116947549406853), (5,45998605552380112), (5,1051251069015451),
    (5,18163828744165381), (5,17399568003066516), (5,7009501175810694), (5,2993400801421586),
    (5,2103813183448698), (5,38480939306721800), (5,116948100354333), (5,3691108282647650),
    (5,20781315501554450), (5,2518547833100992), (5,52184107621321782), (5,2102213434111864),
    (5,2685068592861726), (5,3268920817892015), (5,6304829263257434), (5,3922268741040818),
    (5,29892833179843730), (5,2695190125829678), (5,78807774967480120), (5,300344788107191),
    (5,2686134098163226), (5,24047284288691510), (5,4099305712215799), (5,229500555559637328),
    (5,33858620299335091), (5,233576164865520), (5,116947613739977), (5,52180276768695445),
    (5,49965479444935713), (5,3269805915912141), (5,6323303091931931), (5,15889514385467656),
    (5,2456252866669582), (5,15342031340191), (5,2456256185001658), (5,1635456877913865),
    (5,219577564424374529), (5,15878150944666528), (5,350309721168017), (5,823534855669883),
    (5,17276902804186328), (5,238723021412587571), (5,2759790275816329), (5,220278894858638646),
    (5,21485413832648881), (5,700726103773628), (5,44592714408386044), (5,3853287695744966),
    (5,46830555572666064), (5,3736712190633133), (5,3040742456900793), (5,15882519993468511),
    (5,817318361090740), (5,18574728157503646), (5,1518008939336203), (5,33391473211370432),
    (5,584311263606017), (5,2572990131206623), (5,39584855548373833), (5,37005924365866535),
    (5,3040744088726938), (5,37356141223459950), (5,1052813089850492), (5,18561229750585858),
    (5,8529212279067882), (5,1050645159854166), (5,17865653452793216), (5,1527706487351348),
    (5,700654945489252), (5,584169199134153), (5,15881310887844664), (5,2410119584118258),
    (5,45876800753679863), (5,4158154024709529), (5,3268654354051734), (5,1518186584837035),
    (5,2451635500827996), (5,2526427892517316), (5,44943201775880118), (5,7251276061969459),
    (5,1528240882045781), (5,3852874244905381), (5,3922268741040736), (5,237788471499016899),
    (5,701580086812062), (5,25686684322119449), (5,2101290071421321), (5,10689845043968886),
    (5,35784076736), (5,237338628912272300), (5,238441692682241839), (5,12146663536951451),
    (5,2919354236232120), (5,246201850774939059), (5,11156888598970855), (5,1173454241005802),
    (5,3269663957396603), (5,238615107137227152), (5,1239544086635110), (5,238371801131968611),
    (5,1762489224819831), (5,77044732932915269), (5,47286735113459948), (5,594577207773302),
    (5,2685281611830528), (5,30254275485105037), (5,47277818558400177), (5,7237820841140437),
    (5,30234902095433991), (5,117835441151123), (5,247367984710181251), (5,3854618750743839),
    (5,29312233186717354), (5,26733631352952341), (5,355377321890), (5,34787487480909379),
    (5,1751658746347289), (5,49496837303143485), (5,220978983892960617), (5,1284369030790913),
    (5,3385758976651726), (5,45293369591476101), (5,57900434983271705), (5,220161967644734415),
    (5,50429257015395202), (5,220409727330834060), (5,354040232764922), (5,24638769350656419),
    (5,3502266032098740), (5,2801661142619953), (5,941759303018255), (5,59301358639187300),
    (5,47295326865547232), (5,1058387797719327), (5,4786749231118520), (5,2654597912604150),
    (5,284250726757965671), (5,934194752430110), (5,15176429564443591), (5,28920070330791775),
    (5,54398297659242066), (5,365545222590155), (5,3736746268360494), (5,1189682298273713),
    (5,113596129169859900), (5,3269273411814497), (5,2293420578100210), (5,2293314237566226),
    (5,219695242413083848), (5,1658950934590578), (5,95906164917521487), (5,3508427602515349),
    (5,2467688697045377), (5,2218415416712101), (5,467932240690968), (5,267123539468956253),
    (5,24524471953237291), (5,1517866840305002), (5,46004008108845646), (5,117374311345851),
    (5,35912854068449413), (5,35148593413759348), (5,24758526500094726), (5,2988002765825578),
    (5,2109212948269666), (5,20731914068925328), (5,24524451412754260), (5,583849657731714),
    (5,44827126862559563), (5,81025388343867572), (5,46110553644487750), (5,1071885177140487),
    (5,1751548746250769), (5,45994166419939027), (5,220044537539582730), (5,3853122957084787),
    (5,4099307748975684), (5,228916905642181787), (5,3623951367147632), (5,229850743504509291),
    (5,1051248767595988), (5,230097870939799544), (5,237321085225005962), (5,3619227983463527),
    (5,29077093543569973), (5,247944198552955959), (5,1293173413771178), (5,45877751623722062),
    (5,1292924373279225), (5,221095289197577252), (5,701260368838797), (5,27443294039989051),
    (5,584667949239299), (5,45059936132001746), (5,2451812941729734), (5,2451815523589486),
    (5,29068995430287345), (5,17043398445949428), (5,2451815523881789), (5,595608199903490),
    (5,46123652946889212), (5,2452061538627717), (5,45186440988076231), (5,35022449337249982),
    (5,117942022401651), (5,45994450531639396), (5,24748705404345855), (5,117196266447987),
    (5,33630161992212793), (5,4085881256392217), (5,237555370619607516), (5,1518295975168231),
    (5,247717974769123685), (5,1528698642494967), (5,35732410723151110), (5,3969060755800505),
    (5,1635169528807745), (5,33621422283138376), (5,1239616382865708), (5,24047284375034419),
    (5,237391083107897023), (5,2218772075115656), (5,238722501517610859), (5,220050823466956889),
    (5,1518790386988757), (5,247841782125615854), (5,228683805822698677), (5,584170591793515),
    (5,3046142221719665), (5,17281452685538009), (5,2101716369327725), (5,15656155454458234),
    (5,116912121844749), (5,17281450330228289), (5,45882474926434562), (5,583849668993096),
    (5,17281450536027386), (5,220044572836948100), (5,3619227994267896), (5,2569261640549399),
    (5,45187043602940520), (5,1634920758168922), (5,24992882253886389), (5,116912013755052),
    (5,76587987676284160), (5,36317961604382551), (5,15654450536820524), (5,15881133259172889),
    (5,1239761107323326), (5,24983432628323346), (5,3035414054897557), (5,4086911160837373),
    (5,220875457639134183), (5,233505228308955), (5,2456252705291396), (5,2456252175176802),
    (5,588964154339741), (5,117054707881404), (5,588430872713796), (5,33621422283082478),
    (5,417148432621247), (5,228800419817857371), (5,2690466893968460), (5,1176457434230732),
    (5,461735576065), (5,701580119245425), (5,1518295969472233), (5,26265699544166753),
    (5,44379666243351032), (5,28555391058153195), (5,2461652534563729), (5,1167734667329198),
    (5,34553915585951207), (5,17287343983829516), (5,4035913421925803), (5,28133825832011354),
    (5,1239757196952917), (5,17405360279296350), (5,1751193422977385), (5,220758296995676950),
    (5,2452594459766586), (5,17044394425205424), (5,610063066512789), (5,4036197533613379),
    (5,2101858597099524), (5,770335551646992), (5,68173345370416569), (5,15342031340186),
    (5,3970858613409628), (5,3387718517517344), (5,17044342262264100), (5,2868855587857216),
    (5,4086023603503184), (5,220745745355311201), (5,33633745298704084), (5,59324103326951094),
    (5,21380967445908506), (5,19782011281732), (5,2568619925161768), (5,2684997824267780),
    (5,65024962550776613), (5,44598717046245428), (5,933946381592263), (5,17043860181469578),
    (5,65023471905579571), (5,17750481494567907), (5,49502981132506840), (5,2218330505356912),
    (5,818206231708753), (5,22540391361316999), (5,11562799552407644), (5,12493101371815983),
    (5,934905345497685), (5,1057891835180561), (5,20456279738516), (5,237323073640557589),
    (5,934194752420247), (5,584311263566567), (5,46824269644892450), (5,47300440929896461),
    (5,3107471856077400), (5,954615356237520), (5,267977878460066828), (5,1293312551892445),
    (5,76578987442382523), (5,1050645030379170), (5,1518754565857985), (5,65955569571438397),
    (5,2485979182818), (5,3970858613409305), (5,24527829658980028), (5,1051071198659442),
    (5,266414407826080335), (5,25925546826660466), (5,221095951040863708), (5,233789280143292),
    (5,37833740165419541), (5,116735081671506), (5,36538396781319500), (5,81482879069454151),
    (5,1751335478824216), (5,2101680789563990), (5,32920056853065875), (5,11171043364269807),
    (5,719656109456013), (5,3691003048071084), (5,24589476217318570), (5,25565541793304812),
    (5,77047432371971884), (5,247244559975424935), (5,1518683679135558), (5,583885344631554),
    (5,2290579662329942), (5,238372320076231128), (5,229925231676700978), (5,2345523178336820),
    (5,12491823009709844), (5,37822016517429178), (5,1544218212219423), (5,4155566682146963),
    (5,20148277549404972), (5,2404687384206682), (5,2471736387457293), (5,3736672521646808),
    (5,3736033367556099), (5,3269522085237138), (5,1985763512970160), (2,52609)
  ]
private def jC:List (ℕ×ℕ):=
  [
    (5,268177796343714290), (5,3410619052959026), (5,170783591528727454), (5,230317041985102989),
    (5,1709748734531888), (5,230317041985115085), (5,1709748734531888), (5,4203077456596950),
    (5,4320486622149925)
  ]
private def nA:List (ℕ×ℕ):=
  [
    (5,90164469802910348), (5,15413829548740383), (5,61119476830304480), (5,34437464983050886),
    (5,53933703141618811), (5,1518544631725251), (5,2114859548334040), (5,239313098834019847),
    (5,2802904196081310), (5,706940916582241), (5,17047914402033433), (5,53931465610633608),
    (5,14131078491884139), (5,1051817240667586), (5,116912056607602), (5,3279005901931781),
    (5,8757498947364560), (5,12154408476460917), (5,2685033111708538), (5,583991756822374),
    (5,7946022270866560), (5,4203703981142087), (5,248177631688299228), (5,3927702415720568),
    (5,1520636918681147), (5,4085916791596683), (5,246193525155135585), (5,7951583141400854),
    (5,117196266424984), (5,2814589231459697), (5,1518189492395638), (5,7354408691271176),
    (5,116876726643169), (5,229149748675559523), (5,7475688813318830), (5,230083625325254498),
    (5,466973385463885), (5,117907160737894), (5,3455366659833528), (5,42609082144272443),
    (5,29427508552269914), (5,4094051833779940), (5,1167734830213424), (5,116876585867467),
    (5,1659070359685685), (5,16114566464079613), (5,15409117025534976), (5,1050787270156732),
    (5,3043158216393802), (5,24994121989443117), (5,13892244727455890), (5,44830303001302846),
    (5,3048767283822243), (5,24982085166127307), (5,770404381706606), (5,1634423605946803),
    (5,42621831785407200), (5,42856585172736309), (5,42958898544846082), (5,1051535202603838),
    (5,30359610855378452), (5,1985514857261523), (5,247360491145572809), (5,2993649654363739),
    (5,467933278788285), (5,228449342587101455), (5,818206286236973), (5,246426993934111907),
    (5,37780319979384802), (5,2685956647226499), (5,33153525502416058), (5,2114382126720800),
    (5,75644500075355331), (5,2111663725013345), (5,267698364075092394), (5,17394099178145439),
    (5,56187845224705362), (5,35557323589801827), (5,467116414236630), (5,34101499855363962),
    (5,4095046538593992), (5,1518008939398660), (5,1293031325126262), (5,1518189513827164),
    (5,116876683106794), (5,3970105883930213), (5,49976240303262608), (5,2114208047881365),
    (5,2127073370008259), (5,221334070421187837), (5,33853919155597649), (5,3512545297381027),
    (5,1709750230827168), (5,2685352823410185), (5,16347822061767859), (5,246894160274601106),
    (5,34511792717102835), (5,3269060264238895), (5,3045393457237344), (5,228917167843507759),
    (5,3978664808656656), (5,2752190055023287), (5,584595677883272), (5,2754889645097587),
    (5,15993840022026735), (5,230317113692565070), (5,2876879691143847), (5,43431571194828304),
    (5,700585732695370), (5,117551578026255), (5,117054112487399), (5,2335398155416263),
    (1,16)
  ]
private def hI:List (ℕ×ℕ):=
  [
    (5,130093709474549364), (5,238108059058331942), (5,52180541886353311), (5,246659872600002781),
    (5,33503305604220366), (5,1641419910894338), (5,38989786882399643), (5,3972876861028044),
    (5,934196957136046), (5,23239450834622784), (5,1167841307453989), (5,1756932304018611),
    (5,38056586445868611), (5,3852732125228052), (5,1751690672428810), (5,34553772730066256),
    (5,584737524497514), (5,24397721632423660), (5,1527668661863405), (5,1654227614825096),
    (5,37822446887895242), (5,33410007480235777), (5,37939852068880757), (5,1751548908393866),
    (5,47744401322624616), (5,49976985979434224), (5,247360636194230167), (5,15992611370777763),
    (5,65488175312798359), (5,1634817475356445), (5,3853087955705772), (5,7237639771239708),
    (5,934727753510980), (5,3107507363089225), (5,228916693290127233), (5,11556740733824647),
    (5,33620004875604000), (5,1641384408023773), (5,38873052482106982), (5,11698227845885432),
    (5,23937972295426707), (5,28833858964338976), (5,2345841756385328), (5,228449590968368846),
    (5,37945141928915765), (5,828328802849388), (5,700655096829307), (5,30122587978563447),
    (5,1709571191378374), (5,228465217273215282), (5,1292850330639122), (5,246662925936330587),
    (5,81014167087333463), (5,1761244026193016), (5,38080199859248334), (5,3853463624259622),
    (5,5488682808869136), (5,136657733703497), (5,34437038330707510), (5,117764452580680),
    (5,56616357800950306), (5,35796048350318386), (5,8292729059130436), (5,11680506270361768),
    (5,3268797231027177), (5,2918431013652638), (5,246265266755104729), (5,16011185200039443),
    (5,37896983269758016), (5,1761208512113781), (5,38756316677246481), (5,1646143268131607),
    (5,818350211279673), (5,33269585213726474), (5,27906589197446756), (5,934230406841538),
    (5,10623363131412264), (5,21607404450219105), (5,1752187954303556), (5,7121330673480954),
    (5,1528059315469554), (5,2684926796367814), (5,1058031951014288), (5,2218418161048367),
    (5,38756320573718699), (5,1762522519197345), (5,1527711349163019), (5,221223245988932623),
    (5,1634814324421839), (5,131259610456407), (5,1761941544390133), (5,2806846474457331),
    (5,823393333605519), (5,2802619766442454), (5,56616357800950314), (5,58851498684780568),
    (5,247360636194230167), (5,2685033068188497), (5,238139099949022490), (5,417147153766894),
    (5,823355724047839), (5,1761244015390746), (5,23464111643496395), (5,1646107754167417),
    (5,21718854443412788), (5,1057892125514728), (5,30593182135634823), (5,1634995125409972),
    (5,10572896933267398), (5,3863813549925937), (5,1634391398701618), (5,2218024460659310),
    (5,1293241621180359), (5,3502551785402779), (5,300276233412930), (5,33269694326404753),
    (5,65563035285029711), (5,1658928294053400), (5,78796248725630121), (5,3863784431895367),
    (5,1752188176609951), (5,118404204763144), (5,247593681679605089), (5,6206988182093506),
    (5,23230143864767251), (5,300591656109099), (5,14363195406201382), (5,603595335123433),
    (5,34437038330957398), (5,584702010533324), (5,3035982040616580), (5,1985124099559074),
    (3,183733463)
  ]
private def hJ:List (ℕ×ℕ):=
  [
    (5,283995107298707792), (5,28951089944297777), (5,66772436446196953), (5,47311318867780748),
    (5,1051497642281833), (5,68172888539139905), (5,30585604956445268), (5,247828303814274694),
    (5,38055915623654084), (5,228927111645628096), (5,467826716134751), (5,1997449615625126),
    (5,1634601327042418), (5,1207831264218), (5,238255847941168495), (5,2226370414982370),
    (5,1202205055872339), (5,115887175113995811), (5,29651445642392470), (5,246894144586655886),
    (5,38989790825994332), (5,229861270873246896), (5,468110914283231), (5,1997733640877390),
    (5,1634601413477378), (5,68173807094228058), (5,4044369844515506), (5,1401167910706316),
    (5,117977583438961), (2,115046)
  ]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sO:
    pQ 32 [(31,31)] [] mY=true:=by decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sP:
    pQ 33 [(31,31), (31,32), (32,32)] ((32,31)::sN) mZ=true:=by
  decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem nB:
    pQ 34 [(31,32), (31,33), (32,33), (33,31)]
      ([(31,31), (32,31), (32,32), (33,32), (33,33)]++sN)
      jB=true:=by decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem nC:
    pQ 34 [(31,32), (31,33), (32,31), (33,31)]
      ([(31,31), (32,32), (32,33), (33,32), (33,33)]++sN)
      jC=true:=by decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sQ:
    pQ 34 [(31,31), (31,32), (32,32), (32,33), (33,33)]
      [(31,33), (32,31), (33,31), (33,32)]
      nA=true:=by decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem kX:
    pQ 34 [(31,31), (31,32), (31,33), (32,33), (33,33)]
      [(32,31), (32,32), (33,31), (33,32)]
      hI=true:=by decide+kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem kY:
    pQ 34 [(31,31), (31,32), (31,33), (32,32), (33,33)]
      [(32,31), (32,33), (33,31), (33,32)]
      hJ=true:=by decide+kernel
private lemma hK {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    (p:Fin n) (hp:31≤ p.val):
    1≤ (univ.filter (fun l:Fin n=>31≤ l.val∧R p l=true)).card:=by
  let S:=univ.filter (fun l:Fin n=>R p l=true)
  let S0:=S.filter (fun l=>l.val<8)
  let S1:=S.filter (fun l=>8≤ l.val∧l.val<16)
  let SE:=univ.filter (fun l:Fin n=>31≤ l.val∧R p l=true)
  have hsub:S⊆S0∪ (S1∪SE):=by
    intro l hl
    have hRl:R p l=true:= (mem_filter.mp hl).2
    by_cases hl16:l.val<16
    · by_cases hl8:l.val<8
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,hl8⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,by omega,hl16⟩))
    · by_cases hl31:l.val<31
      · have ⟨hp31,_⟩:=fT (cS hn h ht (by omega) hl31 hRl)
        omega
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,hRl⟩))
  have hS0:S0.card≤1:=Finset.card_le_one.mpr fun a ha b hb=>by
    have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb
    exact iW hn h ht (Or.inr hp) (by omega) (by omega) (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hS1:S1.card≤1:=Finset.card_le_one.mpr fun a ha b hb=>by
    have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb
    exact iW hn h ht (Or.inr hp) ha'.2.2 hb'.2.2 (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hle:3≤ S0.card+S1.card+SE.card:=by
    calc 3=S.card:= (h.rows p).symm
      _≤ (S0∪ (S1∪SE)).card:=Finset.card_le_card hsub
      _≤ S0.card+ (S1∪SE).card:=Finset.card_union_le _ _
      _≤ S0.card+ (S1.card+SE.card):=Nat.add_le_add_left (Finset.card_union_le _ _) _
      _=S0.card+S1.card+SE.card:=by omega
  change 1≤ SE.card
  omega
private lemma bD {n:ℕ} (hn:32≤ n)
    {R:Fin n->Fin n->Bool} (h:sA n R) (ht:vY n R)
    (Ck: ∀l:Fin n,l.val<8->R ⟨31,by omega⟩ l=false):
    2≤ (univ.filter (fun l:Fin n=>31≤ l.val∧R ⟨31,by omega⟩ l=true)).card:=by
  let p:Fin n:= ⟨31,by omega⟩
  let S:=univ.filter (fun l:Fin n=>R p l=true)
  let S1:=S.filter (fun l=>8≤ l.val∧l.val<16)
  let SE:=univ.filter (fun l:Fin n=>31≤ l.val∧R p l=true)
  have hsub:S⊆S1∪SE:=by
    intro l hl
    have hRl:R p l=true:= (mem_filter.mp hl).2
    by_cases hl8:l.val<8
    · have hf:=Ck l hl8;rw [hRl] at hf;cases hf
    · by_cases hl16:l.val<16
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,by omega,hl16⟩)
      · by_cases hl31:l.val<31
        · have ⟨hp31,_⟩:=fT (cS hn h ht (by omega) hl31 hRl)
          dsimp [p] at hp31;omega
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,hRl⟩)
  have hS1:S1.card≤1:=Finset.card_le_one.mpr fun a ha b hb=>by
    have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb
    exact iW hn h ht (Or.inr le_rfl) ha'.2.2 hb'.2.2 (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hle:3≤ S1.card+SE.card:=by
    calc 3=S.card:= (h.rows p).symm
      _≤ (S1∪SE).card:=Finset.card_le_card hsub
      _≤ S1.card+SE.card:=Finset.card_union_le _ _
  change 2≤ SE.card
  omega
private lemma pR {R:Fin 32->Fin 32->Bool} (h:sA 32 R):False:=by
  have hex: ∃z₀:Fin 32,R ⟨0,by omega⟩ z₀=true:=by
    obtain ⟨z₀,hz₀⟩:=Finset.card_pos.mp (by rw [h.rows ⟨0,by omega⟩];omega)
    exact ⟨z₀, (mem_filter.mp hz₀).2⟩
  obtain ⟨z₀,hz₀⟩:=hex
  obtain ⟨x₁,_,_,Ij,_,hx1z,_⟩:=mR (h.cols z₀) hz₀
  obtain ⟨σ,τ,hR',ht',_⟩:=
    bU (by omega:32≤32) h ⟨0,by omega⟩ x₁ z₀ Ij.symm hz₀ hx1z none
      (fun _ he=>by cases he)
  let R':=fun x z=>R (σ x) (τ z)
  have hdeg:=hK (by omega:32≤32) hR' ht' ⟨31,by omega⟩ le_rfl
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg)
  have hl':=mem_filter.mp hl
  have hl31:l= ⟨31,by omega⟩:=Fin.ext (show l.val=31 by omega)
  have h31:R' ⟨31,by omega⟩ ⟨31,by omega⟩=true:=hl31▸hl'.2.2
  exact eU (by omega) (by omega) sO R' hR' ht'
    (fun e he=>by
      simp only [List.mem_singleton] at he;subst he
      exact ⟨by omega,by omega,h31⟩)
    (fun _ hf=>by cases hf)
private lemma pS {R:Fin 33->Fin 33->Bool} (h:sA 33 R):False:=by
  obtain ⟨x₀,x₁,z₀,pstar,hx01,hx0z,hx1z,hex0,hex1⟩:=
    bP (Or.inl rfl) h
  obtain ⟨σ,τ,hR',ht',En⟩:=
    bU (by omega:32≤33) h x₀ x₁ z₀ hx01 hx0z hx1z (some pstar)
      (fun p hp=>by cases hp;exact ⟨hex0,hex1⟩)
  let R':=fun x z=>R (σ x) (τ z)
  have Ck: ∀l:Fin 33,l.val<8->R' ⟨31,by omega⟩ l=false:=En pstar rfl
  have Ik:=bD (by omega:32≤33) hR' ht' Ck
  have Ev: (⟨31,by omega⟩:Fin 33)≠ ⟨32,by omega⟩:=
    fun e=>by have:=congrArg Fin.val e;dsimp at this;omega
  have h31_both:R' ⟨31,by omega⟩ ⟨31,by omega⟩=true∧
      R' ⟨31,by omega⟩ ⟨32,by omega⟩=true:=by
    let S:=univ.filter (fun l:Fin 33=>31≤ l.val∧R' ⟨31,by omega⟩ l=true)
    have hsub:S⊆ ({⟨31,by omega⟩, ⟨32,by omega⟩}:Finset (Fin 33)):=by
      intro l hl
      have hl':= (mem_filter.mp hl).2.1
      simp only [mem_insert,mem_singleton]
      by_cases h1:l.val=31
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (show l.val=32 by omega))
    have h2: ({⟨31,by omega⟩, ⟨32,by omega⟩}:Finset (Fin 33)).card=2:=by
      rw [Finset.card_insert_of_notMem (by simp),Finset.card_singleton]
    have hS2:2≤ S.card:=Ik
    have heq:S= {⟨31,by omega⟩, ⟨32,by omega⟩}:=
      Finset.eq_of_subset_of_card_le hsub (by rw [h2];exact hS2)
    have hm1: (⟨31,by omega⟩:Fin 33)∈S:=by rw [heq];simp
    have hm2: (⟨32,by omega⟩:Fin 33)∈S:=by rw [heq];simp
    exact ⟨(mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2⟩
  have Il:=hK (by omega:32≤33) hR' ht' ⟨32,by omega⟩ (show 31≤32 by omega)
  obtain ⟨l32,hl32⟩:=Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one Il)
  have Ia:=mem_filter.mp hl32
  have Eo:l32= ⟨31,by omega⟩∨l32= ⟨32,by omega⟩:=by
    by_cases h1:l32.val=31
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext (show l32.val=32 by omega))
  let ρ:Equiv.Perm (Fin 33):=
    if l32= ⟨32,by omega⟩ then Equiv.refl _
    else Equiv.swap ⟨31,by omega⟩ ⟨32,by omega⟩
  let R'':=fun x z=>R' x (ρ z)
  have hR'':sA 33 R'':=hR'.perm (Equiv.refl _) ρ
  have hρ_lt: ∀z:Fin 33,z.val<31->ρ z=z:=by
    intro z hz
    dsimp [ρ]
    split_ifs
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (fun e=>by have:=congrArg Fin.val e;dsimp at this;omega)
        (fun e=>by have:=congrArg Fin.val e;dsimp at this;omega)
  have ht'':vY 33 R'':=by
    intro x z hte
    obtain ⟨_,hz31⟩:=fT hte
    dsimp [R'']
    rw [hρ_lt z hz31]
    exact ht' x z hte
  have Aj: ∀l:Fin 33,l.val<8->R'' ⟨31,by omega⟩ l=false:=by
    intro l hl8;dsimp [R''];rw [hρ_lt l (by omega)];exact Ck l hl8
  have h31_31:R'' ⟨31,by omega⟩ ⟨31,by omega⟩=true:=by
    dsimp [R'',ρ];split_ifs
    · exact h31_both.1
    · rw [Equiv.swap_apply_left];exact h31_both.2
  have h31_32:R'' ⟨31,by omega⟩ ⟨32,by omega⟩=true:=by
    dsimp [R'',ρ];split_ifs
    · exact h31_both.2
    · rw [Equiv.swap_apply_right];exact h31_both.1
  have h32_32:R'' ⟨32,by omega⟩ ⟨32,by omega⟩=true:=by
    dsimp [R'',ρ]
    split_ifs with Ib
    · have hr:=Ia.2.2;rw [Ib] at hr;exact hr
    · rw [Equiv.swap_apply_right]
      rcases Eo with h1 | h2
      · have hr:=Ia.2.2;rw [h1] at hr;exact hr
      · exact (Ib h2).elim
  have h32_31:R'' ⟨32,by omega⟩ ⟨31,by omega⟩=false:=by
    cases h1:R'' ⟨32,by omega⟩ ⟨31,by omega⟩
    · rfl
    · exact (hR''.no_4cycle Ev Ev h31_31 h1 h31_32 h32_32).elim
  exact eU (by omega) (by omega) sP R'' hR'' ht''
    (fun e he=>by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by omega,by omega,h31_31⟩
      · exact ⟨by omega,by omega,h31_32⟩
      · exact ⟨by omega,by omega,h32_32⟩)
    (fun e hf=>by
      simp only [sN,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega,by omega,Or.inr (by omega),Or.inr le_rfl,h32_31⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨0,by omega⟩ (show 0<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨1,by omega⟩ (show 1<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨2,by omega⟩ (show 2<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨3,by omega⟩ (show 3<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨4,by omega⟩ (show 4<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨5,by omega⟩ (show 5<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨6,by omega⟩ (show 6<8 by omega)⟩
      · exact ⟨by omega,by omega,Or.inr le_rfl,Or.inl (by omega),Aj ⟨7,by omega⟩ (show 7<8 by omega)⟩)
private def bit3 (m:Fin 512) (p l:Fin 3):Bool:=
  m.val.testBit (3*p.val+l.val)
private def nD:List (Fin 3×Fin 3×Fin 3):=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
private def nE (t:Fin 3×Fin 3×Fin 3) (i:Fin 3):Fin 3:=
  match i.val with
  | 0=>t.1
  | 1=>t.2.1
  | _=>t.2.2
private def ok3x3 (m:Fin 512):Bool:=
  let r0:= (if bit3 m 0 0 then 1 else 0)+ (if bit3 m 0 1 then 1 else 0)+ (if bit3 m 0 2 then 1 else 0)
  let r1:= (if bit3 m 1 0 then 1 else 0)+ (if bit3 m 1 1 then 1 else 0)+ (if bit3 m 1 2 then 1 else 0)
  let r2:= (if bit3 m 2 0 then 1 else 0)+ (if bit3 m 2 1 then 1 else 0)+ (if bit3 m 2 2 then 1 else 0)
  let c0:= (if bit3 m 0 0 then 1 else 0)+ (if bit3 m 1 0 then 1 else 0)+ (if bit3 m 2 0 then 1 else 0)
  let c1:= (if bit3 m 0 1 then 1 else 0)+ (if bit3 m 1 1 then 1 else 0)+ (if bit3 m 2 1 then 1 else 0)
  let c2:= (if bit3 m 0 2 then 1 else 0)+ (if bit3 m 1 2 then 1 else 0)+ (if bit3 m 2 2 then 1 else 0)
  let no4:= (List.finRange 3).all fun p1=> (List.finRange 3).all fun p2=>
    (List.finRange 3).all fun l1=> (List.finRange 3).all fun l2=>
      !(p1 !=p2&&l1 !=l2&&bit3 m p1 l1&&bit3 m p2 l1&&bit3 m p1 l2&&bit3 m p2 l2)
  let no6:=nD.all fun ps=>nD.all fun ls=>
    let p0:=nE ps 0;let p1:=nE ps 1;let p2:=nE ps 2
    let l0:=nE ls 0;let l1:=nE ls 1;let l2:=nE ls 2
    !(bit3 m p0 l0&&bit3 m p1 l0&&bit3 m p1 l1&&bit3 m p2 l1&&bit3 m p2 l2&&bit3 m p0 l2)
  decide (2≤ r0)&&decide (1≤ r1)&&decide (1≤ r2)&&
    decide (1≤ c0)&&decide (1≤ c1)&&decide (1≤ c2)&&no4&&no6
private def pT (m:Fin 512) (tgt:Fin 512) (fix0 tr:Bool):Bool:=
  let pList:=if fix0 then [(0,1,2), (0,2,1)] else nD
  pList.any fun ps=>nD.any fun ls=>
    (List.finRange 3).all fun p=> (List.finRange 3).all fun l=>
      let val:=if tr then bit3 m (nE ls l) (nE ps p)
        else bit3 m (nE ps p) (nE ls l)
      val==bit3 tgt p l
private def eV (m:Fin 512):Bool:=
  pT m ⟨102,by decide⟩ true false||
  pT m ⟨78,by decide⟩ true false||
  pT m ⟨307,by decide⟩ false false||
  pT m ⟨295,by decide⟩ false false||
  pT m ⟨279,by decide⟩ false false||
  pT m ⟨279,by decide⟩ false true
set_option maxHeartbeats 1600000 in
private theorem eW:
    ∀m:Fin 512,ok3x3 m=true->eV m=true:=by
  decide+kernel
private def pack3 (a b c:Bool):ℕ:=
  (if a then 1 else 0)+ (if b then 2 else 0)+ (if c then 4 else 0)
private lemma sR (a b c:Bool):pack3 a b c<8:=by
  cases a<;> cases b<;> cases c<;> decide
private lemma hL (a b c:Bool) (j:Fin 3):
    (pack3 a b c).testBit j.val=match j.val with | 0=>a | 1=>b | _=>c:=by
  revert a b c j
  decide
private lemma bJ {a b k:ℕ} (ha:a<8):
    (a+8*b).testBit k=if k<3 then a.testBit k else b.testBit (k-3):=by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hmod: (a+8*b)/2^k%2=a/2^k%2:=by
      interval_cases k<;> omega
    rw [hmod]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv: (a+8*b)/2^k=b/2^ (k-3):=by
      have hk3:k=3+ (k-3):=by omega
      have h8: (a+8*b)/2^3=b:=by omega
      conv_lhs=>rw [hk3,Nat.pow_add,<-Nat.div_div_eq_div_mul,h8]
    rw [hdiv]
private noncomputable def jE (t:Fin 3×Fin 3×Fin 3) (ht:t∈nD):Equiv.Perm (Fin 3):=
  let f:=nE t
  have hbij:Function.Bijective f:=by
    have hall: ∀x∈nD,Function.Injective (nE x):=by decide
    exact Finite.injective_iff_bijective.mp (hall t ht)
  Equiv.ofBijective f hbij
private def pU (ρ:Equiv.Perm (Fin 3)):Equiv.Perm (Fin 34) where
  toFun x:=if hx:31≤ x.val then ⟨31+ (ρ ⟨x.val-31,by omega⟩).val,by omega⟩ else x
  invFun x:=if hx:31≤ x.val then ⟨31+ (ρ.symm ⟨x.val-31,by omega⟩).val,by omega⟩ else x
  left_inv x:=by
    apply Fin.ext
    by_cases hx:31≤ x.val
    · have h1:31≤31+ (ρ ⟨x.val-31,by omega⟩).val:=by omega
      simp only [hx, ↓reduceDIte,h1]
      have h2: (⟨31+ (ρ ⟨x.val-31,by omega⟩).val-31,by omega⟩:Fin 3)=
          ρ ⟨x.val-31,by omega⟩:=
        Fin.ext (show 31+ (ρ ⟨x.val-31,by omega⟩).val-31= (ρ ⟨x.val-31,by omega⟩).val by omega)
      rw [h2,ρ.symm_apply_apply]
      dsimp;omega
    · simp [hx]
  right_inv x:=by
    apply Fin.ext
    by_cases hx:31≤ x.val
    · have h1:31≤31+ (ρ.symm ⟨x.val-31,by omega⟩).val:=by omega
      simp only [hx, ↓reduceDIte,h1]
      have h2: (⟨31+ (ρ.symm ⟨x.val-31,by omega⟩).val-31,by omega⟩:Fin 3)=
          ρ.symm ⟨x.val-31,by omega⟩:=
        Fin.ext (show 31+ (ρ.symm ⟨x.val-31,by omega⟩).val-31= (ρ.symm ⟨x.val-31,by omega⟩).val by omega)
      rw [h2,ρ.apply_symm_apply]
      dsimp;omega
    · simp [hx]
private lemma jF (ρ:Equiv.Perm (Fin 3)) (x:Fin 34) (hx:x.val<31):
    pU ρ x=x:=by
  apply Fin.ext
  dsimp [pU]
  simp [show ¬ (31≤ x.val) by omega]
private lemma jG (ρ:Equiv.Perm (Fin 3)) (i:Fin 3):
    pU ρ ⟨31+i.val,by omega⟩= ⟨31+ (ρ i).val,by omega⟩:=by
  apply Fin.ext
  dsimp [pU]
  have h31:31≤31+i.val:=by omega
  simp only [h31, ↓reduceDIte]
  have hi: (⟨31+i.val-31,by omega⟩:Fin 3)=i:=
    Fin.ext (show 31+i.val-31=i.val by omega)
  rw [hi]
private lemma dM {R:Fin 34->Fin 34->Bool} (ht:vY 34 R)
    (σ τ:Equiv.Perm (Fin 3)):
    vY 34 (fun x z=>R (pU σ x) (pU τ z)):=by
  intro x z hte
  obtain ⟨hx31,hz31⟩:=fT hte
  change R (pU σ x) (pU τ z)=true
  rw [jF σ x hx31,jF τ z hz31]
  exact ht x z hte
private lemma dN {m tgt:Fin 512} {fix0 tr:Bool}
    (h:pT m tgt fix0 tr=true):
    ∃ (σ τ:Equiv.Perm (Fin 3)),
      (fix0=true->σ 0=0)∧
      ∀p l:Fin 3, (if tr then bit3 m (τ l) (σ p) else bit3 m (σ p) (τ l))=bit3 tgt p l:=by
  unfold pT at h
  rw [List.any_eq_true] at h
  obtain ⟨ps,Bi,hls⟩:=h
  rw [List.any_eq_true] at hls
  obtain ⟨ls,Hl,hall⟩:=hls
  have Im:ps∈nD:=by
    cases fix0
    · rw [if_neg Bool.false_ne_true] at Bi;exact Bi
    · rw [if_pos rfl] at Bi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at Bi
      rcases Bi with rfl | rfl<;> decide
  refine ⟨jE ps Im,jE ls Hl, ?_, ?_⟩
  · intro hfix
    subst hfix
    rw [if_pos rfl] at Bi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at Bi
    rcases Bi with rfl | rfl<;> rfl
  · intro p l
    have hp:=List.all_eq_true.mp hall p (List.mem_finRange p)
    have hl:=List.all_eq_true.mp hp l (List.mem_finRange l)
    simpa [jE,beq_iff_eq] using hl
private lemma gA {R:Fin 34->Fin 34->Bool} (hR:sA 34 R) (ht:vY 34 R)
    (tgt:Fin 512) (hm: ∀p l:Fin 3,R ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 tgt p l)
    (extraEdges extraForbs:List (ℕ×ℕ)) (tr:List (ℕ×ℕ))
    (hchk:pQ 34 extraEdges extraForbs tr=true)
    (Hm: ∀e∈extraEdges,31≤ e.1∧e.1<34∧31≤ e.2∧e.2<34∧
      tgt.val.testBit (3* (e.1-31)+ (e.2-31))=true)
    (Hn: ∀e∈extraForbs,
      (31≤ e.1∧e.1<34∧31≤ e.2∧e.2<34∧
        tgt.val.testBit (3* (e.1-31)+ (e.2-31))=false)∨
      (e.1=31∧e.2<8∧ ∀h2:e.2<34,R ⟨31,by decide⟩ ⟨e.2,h2⟩=false)):False:=by
  exact eU (by omega) (by omega) hchk R hR ht
    (fun e he=>by
      obtain ⟨h1,h2,h3,h4,h5⟩:=Hm e he
      refine ⟨h2,h4, ?_⟩
      have hR':=hm ⟨e.1-31,by omega⟩ ⟨e.2-31,by omega⟩
      change R ⟨31+ (e.1-31),by omega⟩ ⟨31+ (e.2-31),by omega⟩=
        tgt.val.testBit (3* (e.1-31)+ (e.2-31)) at hR'
      have he1: (⟨31+ (e.1-31),by omega⟩:Fin 34)= ⟨e.1,h2⟩:=
        Fin.ext (show 31+ (e.1-31)=e.1 by omega)
      have he2: (⟨31+ (e.2-31),by omega⟩:Fin 34)= ⟨e.2,h4⟩:=
        Fin.ext (show 31+ (e.2-31)=e.2 by omega)
      rw [he1,he2] at hR'
      exact hR'.trans h5)
    (fun e hf=>by
      rcases Hn e hf with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3⟩
      · refine ⟨h2,h4,Or.inr h1,Or.inr h3, ?_⟩
        have hR':=hm ⟨e.1-31,by omega⟩ ⟨e.2-31,by omega⟩
        change R ⟨31+ (e.1-31),by omega⟩ ⟨31+ (e.2-31),by omega⟩=
          tgt.val.testBit (3* (e.1-31)+ (e.2-31)) at hR'
        have he1: (⟨31+ (e.1-31),by omega⟩:Fin 34)= ⟨e.1,h2⟩:=
          Fin.ext (show 31+ (e.1-31)=e.1 by omega)
        have he2: (⟨31+ (e.2-31),by omega⟩:Fin 34)= ⟨e.2,h4⟩:=
          Fin.ext (show 31+ (e.2-31)=e.2 by omega)
        rw [he1,he2] at hR'
        exact hR'.trans h5
      · refine ⟨by omega,by omega,Or.inr (by omega),Or.inl (by omega), ?_⟩
        have he1: (⟨e.1,by omega⟩:Fin 34)= ⟨31,by decide⟩:=Fin.ext h1
        rw [he1]
        exact h3 (by omega))
private lemma pV {R:Fin 34->Fin 34->Bool} (h:sA 34 R):False:=by
  obtain ⟨x₀,x₁,z₀,pstar,hx01,hx0z,hx1z,hex0,hex1⟩:=
    bP (Or.inr rfl) h
  obtain ⟨σ,τ,hR',ht',En⟩:=
    bU (by omega:32≤34) h x₀ x₁ z₀ hx01 hx0z hx1z (some pstar)
      (fun p hp=>by cases hp;exact ⟨hex0,hex1⟩)
  let R':=fun x z=>R (σ x) (τ z)
  have Ck: ∀l:Fin 34,l.val<8->R' ⟨31,by omega⟩ l=false:=En pstar rfl
  let M (p l:Fin 3):Bool:=R' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩
  let r0p:=pack3 (M 0 0) (M 0 1) (M 0 2)
  let r1p:=pack3 (M 1 0) (M 1 1) (M 1 2)
  let r2p:=pack3 (M 2 0) (M 2 1) (M 2 2)
  let codeNat:ℕ:=r0p+8* (r1p+8*r2p)
  have Ga:codeNat<512:=by
    have h0:=sR (M 0 0) (M 0 1) (M 0 2)
    have h1:=sR (M 1 0) (M 1 1) (M 1 2)
    have h2:=sR (M 2 0) (M 2 1) (M 2 2)
    dsimp [codeNat,r0p,r1p,r2p]
    omega
  let m:Fin 512:= ⟨codeNat,Ga⟩
  have Cu: ∀p l:Fin 3,bit3 m p l=M p l:=by
    intro p l
    rcases p with ⟨pv,hpv⟩
    rcases l with ⟨lv,hlv⟩
    dsimp only [bit3,m,codeNat,r0p,r1p,r2p]
    rw [bJ (sR _ _ _)]
    interval_cases pv
    · simp only [Nat.mul_zero,Nat.zero_add,hlv, ↓reduceIte]
      have:=hL (M 0 0) (M 0 1) (M 0 2) ⟨lv,hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv<;> rfl
    · simp only [show ¬ (3*1+lv<3) by omega, ↓reduceIte,
        show 3*1+lv-3=lv by omega]
      rw [bJ (sR _ _ _)]
      simp only [hlv, ↓reduceIte]
      have:=hL (M 1 0) (M 1 1) (M 1 2) ⟨lv,hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv<;> rfl
    · simp only [show ¬ (3*2+lv<3) by omega, ↓reduceIte,
        show 3*2+lv-3=3+lv by omega]
      rw [bJ (sR _ _ _)]
      simp only [show ¬ (3+lv<3) by omega, ↓reduceIte,
        show 3+lv-3=lv by omega]
      have:=hL (M 2 0) (M 2 1) (M 2 2) ⟨lv,hlv⟩
      dsimp only at this
      rw [this]
      interval_cases lv<;> rfl
  have Ch: ∀p:Fin 3,
      ((if M p 0 then 1 else 0)+ (if M p 1 then 1 else 0)+ (if M p 2 then 1 else 0))=
      (univ.filter (fun l:Fin 34=>31≤ l.val∧R' ⟨31+p.val,by omega⟩ l=true)).card:=by
    intro p
    let S:=univ.filter (fun l:Fin 34=>31≤ l.val∧R' ⟨31+p.val,by omega⟩ l=true)
    let f:Fin 3->Fin 34:=fun l=> ⟨31+l.val,by omega⟩
    have Ep:Function.Injective f:=
      fun a b e=>Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp [f] at this;omega)
    have Gb:S= ((univ:Finset (Fin 3)).filter (fun l=>M p l=true)).image f:=by
      ext l
      simp only [S,mem_filter,mem_univ,true_and,mem_image,f,M]
      constructor
      · rintro ⟨hl31,hRl⟩
        refine ⟨⟨l.val-31,by omega⟩, ?_,Fin.ext (show 31+ (l.val-31)=l.val by omega)⟩
        have hle: (⟨31+ (l.val-31),by omega⟩:Fin 34)=l:=
          Fin.ext (show 31+ (l.val-31)=l.val by omega)
        change R' ⟨31+p.val,by omega⟩ ⟨31+ (l.val-31),by omega⟩=true
        rw [hle]
        exact hRl
      · rintro ⟨j,hj,rfl⟩
        exact ⟨show 31≤31+j.val by omega,hj⟩
    change _=S.card
    rw [Gb,Finset.card_image_of_injective _ Ep]
    have h3: ((univ:Finset (Fin 3)).filter (fun l=>M p l=true)).card=
        (if M p 0 then 1 else 0)+ (if M p 1 then 1 else 0)+ (if M p 2 then 1 else 0):=by
      rw [Finset.card_filter,Fin.sum_univ_three]
    rw [h3]
  have Ci: ∀l:Fin 3,
      ((if M 0 l then 1 else 0)+ (if M 1 l then 1 else 0)+ (if M 2 l then 1 else 0))=
      (univ.filter (fun p:Fin 34=>31≤ p.val∧R' p ⟨31+l.val,by omega⟩=true)).card:=by
    intro l
    let S:=univ.filter (fun p:Fin 34=>31≤ p.val∧R' p ⟨31+l.val,by omega⟩=true)
    let f:Fin 3->Fin 34:=fun p=> ⟨31+p.val,by omega⟩
    have Ep:Function.Injective f:=
      fun a b e=>Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp [f] at this;omega)
    have Gb:S= ((univ:Finset (Fin 3)).filter (fun p=>M p l=true)).image f:=by
      ext p
      simp only [S,mem_filter,mem_univ,true_and,mem_image,f,M]
      constructor
      · rintro ⟨hp31,hRp⟩
        refine ⟨⟨p.val-31,by omega⟩, ?_,Fin.ext (show 31+ (p.val-31)=p.val by omega)⟩
        have hpe: (⟨31+ (p.val-31),by omega⟩:Fin 34)=p:=
          Fin.ext (show 31+ (p.val-31)=p.val by omega)
        change R' ⟨31+ (p.val-31),by omega⟩ ⟨31+l.val,by omega⟩=true
        rw [hpe]
        exact hRp
      · rintro ⟨j,hj,rfl⟩
        exact ⟨show 31≤31+j.val by omega,hj⟩
    change _=S.card
    rw [Gb,Finset.card_image_of_injective _ Ep]
    have h3: ((univ:Finset (Fin 3)).filter (fun p=>M p l=true)).card=
        (if M 0 l then 1 else 0)+ (if M 1 l then 1 else 0)+ (if M 2 l then 1 else 0):=by
      rw [Finset.card_filter,Fin.sum_univ_three]
    rw [h3]
  have hr0:2≤ (if M 0 0 then 1 else 0)+ (if M 0 1 then 1 else 0)+ (if M 0 2 then 1 else 0):=by
    rw [Ch 0]
    exact bD (by omega:32≤34) hR' ht' Ck
  have hr1:1≤ (if M 1 0 then 1 else 0)+ (if M 1 1 then 1 else 0)+ (if M 1 2 then 1 else 0):=by
    rw [Ch 1]
    exact hK (by omega:32≤34) hR' ht' ⟨32,by omega⟩ (show 31≤32 by omega)
  have hr2:1≤ (if M 2 0 then 1 else 0)+ (if M 2 1 then 1 else 0)+ (if M 2 2 then 1 else 0):=by
    rw [Ch 2]
    exact hK (by omega:32≤34) hR' ht' ⟨33,by omega⟩ (show 31≤33 by omega)
  have Ds: ∀l:Fin 3,
      1≤ (univ.filter (fun p:Fin 34=>31≤ p.val∧R' p ⟨31+l.val,by omega⟩=true)).card:=by
    intro l
    obtain ⟨hdv,hdt⟩:=hR'.dual_tree (by omega:32≤34) ht'
    have hdeg:=hK (by omega:32≤34) hdv hdt ⟨31+l.val,by omega⟩
      (show 31≤31+l.val by omega)
    change 1≤ (univ.filter (fun p:Fin 34=>31≤ p.val∧
        R' ((mS 34 (by omega)).symm p) (mS 34 (by omega) ⟨31+l.val,by omega⟩)=true)).card at hdeg
    have hdl:=fU (by omega:32≤34) ⟨31+l.val,by omega⟩
      (Or.inr (show 31≤31+l.val by omega))
    have heq:univ.filter (fun p:Fin 34=>31≤ p.val∧
        R' ((mS 34 (by omega)).symm p) (mS 34 (by omega) ⟨31+l.val,by omega⟩)=true)=
        univ.filter (fun p:Fin 34=>31≤ p.val∧R' p ⟨31+l.val,by omega⟩=true):=by
      ext p
      simp only [mem_filter,mem_univ,true_and]
      constructor<;> rintro ⟨hp,hinc⟩
      · have hdp:=bW (by omega:32≤34) p (Or.inr hp)
        rw [hdp,hdl] at hinc;exact ⟨hp,hinc⟩
      · have hdp:=bW (by omega:32≤34) p (Or.inr hp)
        rw [hdp,hdl];exact ⟨hp,hinc⟩
    rw [heq] at hdeg
    exact hdeg
  have hc0:1≤ (if M 0 0 then 1 else 0)+ (if M 1 0 then 1 else 0)+ (if M 2 0 then 1 else 0):=by
    rw [Ci 0];exact Ds 0
  have hc1:1≤ (if M 0 1 then 1 else 0)+ (if M 1 1 then 1 else 0)+ (if M 2 1 then 1 else 0):=by
    rw [Ci 1];exact Ds 1
  have hc2:1≤ (if M 0 2 then 1 else 0)+ (if M 1 2 then 1 else 0)+ (if M 2 2 then 1 else 0):=by
    rw [Ci 2];exact Ds 2
  have hok:ok3x3 m=true:=by
    unfold ok3x3
    simp only [Cu,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨hr0,hr1⟩,hr2⟩,hc0⟩,hc1⟩,hc2⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true];intro p1 _
      rw [List.all_eq_true];intro p2 _
      rw [List.all_eq_true];intro l1 _
      rw [List.all_eq_true];intro l2 _
      cases h1: (p1 !=p2&&l1 !=l2&&M p1 l1&&M p2 l1&&M p1 l2&&M p2 l2)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true,bne_iff_ne] at h1
        rcases h1 with ⟨⟨⟨⟨⟨hp12,hl12⟩,h1'⟩,h2'⟩,h3'⟩,h4'⟩
        have hp': (⟨31+p1.val,by omega⟩:Fin 34)≠ ⟨31+p2.val,by omega⟩:=
          fun e=>hp12 (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega))
        have hl': (⟨31+l1.val,by omega⟩:Fin 34)≠ ⟨31+l2.val,by omega⟩:=
          fun e=>hl12 (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega))
        exact hR'.no_4cycle hp' hl' h1' h2' h3' h4'
    · rw [List.all_eq_true];intro ps hps
      rw [List.all_eq_true];intro ls hls
      cases h1: (M (nE ps 0) (nE ls 0)&&M (nE ps 1) (nE ls 0)&&
          M (nE ps 1) (nE ls 1)&&M (nE ps 2) (nE ls 1)&&
          M (nE ps 2) (nE ls 2)&&M (nE ps 0) (nE ls 2))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true] at h1
        rcases h1 with ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩
        let σp:=jE ps hps
        let τl:=jE ls hls
        have Ho: (⟨31+ (σp 0).val,by omega⟩:Fin 34)≠ ⟨31+ (σp 1).val,by omega⟩:=
          fun e=> (by decide: (0:Fin 3)≠1) (σp.injective (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega)))
        have Hp: (⟨31+ (σp 0).val,by omega⟩:Fin 34)≠ ⟨31+ (σp 2).val,by omega⟩:=
          fun e=> (by decide: (0:Fin 3)≠2) (σp.injective (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega)))
        have Hq: (⟨31+ (σp 1).val,by omega⟩:Fin 34)≠ ⟨31+ (σp 2).val,by omega⟩:=
          fun e=> (by decide: (1:Fin 3)≠2) (σp.injective (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega)))
        have Hr: (⟨31+ (τl 0).val,by omega⟩:Fin 34)≠ ⟨31+ (τl 1).val,by omega⟩:=
          fun e=> (by decide: (0:Fin 3)≠1) (τl.injective (Fin.ext (by have:=congrArg (Fin.val:Fin 34->ℕ) e;dsimp at this;omega)))
        exact hR'.no_6cycle Ho Hp Hq Hr e1 e2 e3 e4 e5 e6
  have hcls:=eW m hok
  unfold eV at hcls
  simp only [Bool.or_eq_true] at hcls
  rcases hcls with ((((hC1 | hC2) | hC3) | hC4) | hC5) | hC6
  ·
    obtain ⟨σ3,τ3,hσ0,Bg⟩:=dN hC1
    let R'':=fun x z=>R' (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hR'.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM ht' σ3 τ3
    have Aj: ∀l:Fin 34,l.val<8->R'' ⟨31,by decide⟩ l=false:=by
      intro l hl8
      change R' (pU σ3 ⟨31,by decide⟩) (pU τ3 l)=false
      have h31:pU σ3 ⟨31,by decide⟩= ⟨31,by decide⟩:=by
        apply Fin.ext
        have h0:=congrArg (Fin.val:Fin 34->ℕ) (jG σ3 0)
        dsimp only at h0
        rw [hσ0 rfl] at h0
        exact h0
      rw [h31,jF τ3 l (by omega)]
      exact Ck l hl8
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨102,by decide⟩ p l:=by
      intro p l;dsimp [R''];rw [jG σ3 p,jG τ3 l]
      have h1:=Bg p l;rw [if_neg Bool.false_ne_true,Cu] at h1;exact h1
    exact gA hR'' ht'' ⟨102,by decide⟩ hm''
      [(31,32), (31,33), (32,33), (33,31)]
      ([(31,31), (32,31), (32,32), (33,32), (33,33)]++sN)
      jB nB
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [sN,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨0,by decide⟩ (show 0<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨1,by decide⟩ (show 1<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨2,by decide⟩ (show 2<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨3,by decide⟩ (show 3<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨4,by decide⟩ (show 4<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨5,by decide⟩ (show 5<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨6,by decide⟩ (show 6<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨7,by decide⟩ (show 7<8 by omega)⟩)
  ·
    obtain ⟨σ3,τ3,hσ0,Bg⟩:=dN hC2
    let R'':=fun x z=>R' (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hR'.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM ht' σ3 τ3
    have Aj: ∀l:Fin 34,l.val<8->R'' ⟨31,by decide⟩ l=false:=by
      intro l hl8
      change R' (pU σ3 ⟨31,by decide⟩) (pU τ3 l)=false
      have h31:pU σ3 ⟨31,by decide⟩= ⟨31,by decide⟩:=by
        apply Fin.ext
        have h0:=congrArg (Fin.val:Fin 34->ℕ) (jG σ3 0)
        dsimp only at h0
        rw [hσ0 rfl] at h0
        exact h0
      rw [h31,jF τ3 l (by omega)]
      exact Ck l hl8
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨78,by decide⟩ p l:=by
      intro p l;dsimp [R''];rw [jG σ3 p,jG τ3 l]
      have h1:=Bg p l;rw [if_neg Bool.false_ne_true,Cu] at h1;exact h1
    exact gA hR'' ht'' ⟨78,by decide⟩ hm''
      [(31,32), (31,33), (32,31), (33,31)]
      ([(31,31), (32,32), (32,33), (33,32), (33,33)]++sN)
      jC nC
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [sN,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨0,by decide⟩ (show 0<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨1,by decide⟩ (show 1<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨2,by decide⟩ (show 2<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨3,by decide⟩ (show 3<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨4,by decide⟩ (show 4<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨5,by decide⟩ (show 5<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨6,by decide⟩ (show 6<8 by omega)⟩
          · exact Or.inr ⟨rfl,by decide,fun _=>Aj ⟨7,by decide⟩ (show 7<8 by omega)⟩)
  ·
    obtain ⟨σ3,τ3,_,Bg⟩:=dN hC3
    let R'':=fun x z=>R' (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hR'.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM ht' σ3 τ3
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨307,by decide⟩ p l:=by
      intro p l;dsimp [R''];rw [jG σ3 p,jG τ3 l]
      have h1:=Bg p l;rw [if_neg Bool.false_ne_true,Cu] at h1;exact h1
    exact gA hR'' ht'' ⟨307,by decide⟩ hm''
      [(31,31), (31,32), (32,32), (32,33), (33,33)]
      [(31,33), (32,31), (33,31), (33,32)]
      nA sQ
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl<;> exact Or.inl (by decide))
  ·
    obtain ⟨σ3,τ3,_,Bg⟩:=dN hC4
    let R'':=fun x z=>R' (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hR'.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM ht' σ3 τ3
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨295,by decide⟩ p l:=by
      intro p l;dsimp [R''];rw [jG σ3 p,jG τ3 l]
      have h1:=Bg p l;rw [if_neg Bool.false_ne_true,Cu] at h1;exact h1
    exact gA hR'' ht'' ⟨295,by decide⟩ hm''
      [(31,31), (31,32), (31,33), (32,33), (33,33)]
      [(32,31), (32,32), (33,31), (33,32)]
      hI kX
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl<;> exact Or.inl (by decide))
  ·
    obtain ⟨σ3,τ3,_,Bg⟩:=dN hC5
    let R'':=fun x z=>R' (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hR'.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM ht' σ3 τ3
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨279,by decide⟩ p l:=by
      intro p l;dsimp [R''];rw [jG σ3 p,jG τ3 l]
      have h1:=Bg p l;rw [if_neg Bool.false_ne_true,Cu] at h1;exact h1
    exact gA hR'' ht'' ⟨279,by decide⟩ hm''
      [(31,31), (31,32), (31,33), (32,32), (33,33)]
      [(32,31), (32,33), (33,31), (33,32)]
      hJ kY
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl<;> exact Or.inl (by decide))
  ·
    obtain ⟨σ3,τ3,_,Bg⟩:=dN hC6
    obtain ⟨hdv,hdt⟩:=hR'.dual_tree (by omega:32≤34) ht'
    let Rd:Fin 34->Fin 34->Bool:=fun x z=>
      R' ((mS 34 (by omega)).symm z) (mS 34 (by omega) x)
    let R'':=fun x z=>Rd (pU σ3 x) (pU τ3 z)
    have hR'':sA 34 R'':=hdv.perm (pU σ3) (pU τ3)
    have ht'':vY 34 R'':=dM hdt σ3 τ3
    have hm'': ∀p l:Fin 3,R'' ⟨31+p.val,by omega⟩ ⟨31+l.val,by omega⟩=bit3 ⟨279,by decide⟩ p l:=by
      intro p l
      dsimp [R'',Rd]
      rw [jG σ3 p,jG τ3 l]
      have hd1:=fU (by omega:32≤34) ⟨31+ (σ3 p).val,by omega⟩
        (Or.inr (show 31≤31+ (σ3 p).val by omega))
      have hd2:=bW (by omega:32≤34) ⟨31+ (τ3 l).val,by omega⟩
        (Or.inr (show 31≤31+ (τ3 l).val by omega))
      rw [hd1,hd2]
      have h1:=Bg p l
      rw [if_pos rfl,Cu] at h1
      exact h1
    exact gA hR'' ht'' ⟨279,by decide⟩ hm''
      [(31,31), (31,32), (31,33), (32,32), (33,33)]
      [(32,31), (32,33), (33,31), (33,32)]
      hJ kY
      (by intro e he;simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl<;> decide)
      (by intro e hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl<;> exact Or.inl (by decide))
end aB
theorem Js:
    OMA.aA.H1:=by
  intro n hlo hhi R Jh Ji Jj hsq _
  have Er:aB.sA n R:= ⟨Jh,Ji,Jj,hsq⟩
  have In:n=32∨n=33∨n=34:=by omega
  rcases In with rfl | rfl | rfl
  · exact aB.pR Er
  · exact aB.pS Er
  · exact aB.pV Er

namespace aC
open Finset Matrix
abbrev yH:= @aB.yH
private abbrev exc:= @aB.exc
abbrev sA:= @aB.sA
private abbrev kN:= @aB.kN
private abbrev sB:= @aB.sB
private abbrev dV:= @aB.dV
abbrev sA.perm {n R} (h:sA n R):= @aB.sA.perm n R h
abbrev sA.no_4cycle {n R} (h:sA n R):= @aB.sA.no_4cycle n R h
private abbrev sA.exists_third_point {n R} (h:sA n R):= @aB.sA.exists_third_point n R h
abbrev sA.no_6cycle {n R} (h:sA n R):= @aB.sA.no_6cycle n R h
abbrev sA.no_8cycle {n R} (h:sA n R):= @aB.sA.no_8cycle n R h
private abbrev sA.not_four_lines {n R} (h:sA n R):= @aB.sA.not_four_lines n R h
abbrev sA.transpose {n R} (h:sA n R):= @aB.sA.transpose n R h
def sS (b c:Fin 3->Vector (Fin 35) 35) (R:Fin 35->Fin 35->Bool):Prop:=
  ∃t:Fin 3,∃flip:Bool,∃p l:Equiv.Perm (Fin 35),∀x y:Fin 35,
    y=x∨y= (b t).get x∨y= (c t).get x->
      (if flip then R (p y) (l x) else R (p x) (l y))=true
theorem cA {b c:Fin 3->Vector (Fin 35) 35} {R:Fin 35->Fin 35->Bool}
    (σ τ:Equiv.Perm (Fin 35)) (hs:sS b c (fun x z=>R (σ x) (τ z))):
    sS b c R:=by
  obtain ⟨t,flip,p,l,h⟩:=hs
  exact ⟨t,flip,p.trans σ,l.trans τ,fun x y hxy=>h x y hxy⟩
theorem bK {b c:Fin 3->Vector (Fin 35) 35} {R:Fin 35->Fin 35->Bool}
    (hs:sS b c (fun x z=>R z x)):sS b c R:=by
  obtain ⟨t,flip,p,l,h⟩:=hs
  cases flip with
  | false=>exact ⟨t,true,l,p,fun x y hxy=>h x y hxy⟩
  | true=>exact ⟨t,false,l,p,fun x y hxy=>h x y hxy⟩
end aC
namespace aO.aG
open Finset aC
private abbrev jH:= @aB.kN
private abbrev jI:= @aB.kR
def yJ {n:ℕ} (R:Fin n->Fin n->Bool) (x y:Fin n):Finset (Fin n):=
  univ.filter (fun z=>yH R y z∧z≠x∧ ¬yH R x z)
theorem kZ {n:ℕ} {R:Fin n->Fin n->Bool}
    (h:sA n R) {x y:Fin n} (hxy:yH R x y):
    (yJ R x y).card=4:=by
  obtain ⟨hne,a,hxa,hya⟩:=hxy
  let s:= ((univ.filter (fun p=>R p a=true)).erase x).erase y
  have hx:x∈univ.filter (fun p=>R p a=true):=
    mem_filter.mpr ⟨mem_univ _,hxa⟩
  have hy:y∈ (univ.filter (fun p=>R p a=true)).erase x:=
    mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨mem_univ _,hya⟩⟩
  have hs:s.card=1:=by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx,h.cols a]
  obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< s.card by omega)
  have hw1:=mem_erase.mp hw
  have hw2:=mem_erase.mp hw1.2
  have hwa:= (mem_filter.mp hw2.2).2
  have hxw:yH R x w:= ⟨hw2.1.symm,a,hxa,hwa⟩
  have hyw:yH R y w:= ⟨hw1.1.symm,a,hya,hwa⟩
  have hyx:yH R y x:= ⟨hne.symm,a,hya,hxa⟩
  let L:=univ.filter (fun z=>yH R y z)
  have hxL:x∈L:=mem_filter.mpr ⟨mem_univ _,hyx⟩
  have hwL:w∈L.erase x:=
    mem_erase.mpr ⟨hw2.1,mem_filter.mpr ⟨mem_univ _,hyw⟩⟩
  have eq:yJ R x y= (L.erase x).erase w:=by
    ext z
    simp only [yJ,L,mem_filter,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨hyz,hzx,hn⟩
      refine ⟨?_,hzx,hyz⟩
      intro e
      subst z
      exact hn hxw
    · rintro ⟨hzw,hzx,hyz⟩
      refine ⟨hyz,hzx, ?_⟩
      intro hxz
      exact hzw (h.sq x y z w hne hxz hyz hxw hyw)
  rw [eq,Finset.card_erase_of_mem hwL,Finset.card_erase_of_mem hxL]
  change (univ.filter (fun z=>yH R y z)).card-1-1=4
  rw [jI h y]
def nF {n:ℕ} (U:Fin n->Fin n->Bool) (x:Fin n)
    (K:Finset (Fin n)) (y:Fin n):Finset (Fin n):=
  univ.filter (fun z=> (z=y∨yH U y z)∧z≠x∧z∉K)
theorem jJ {n:ℕ} {R U:Fin n->Fin n->Bool}
    (h:sA n R) (inc: ∀p l,R p l=true->U p l=true)
    (x:Fin n) (K T:Finset (Fin n)) (sub:T⊆K)
    (known: ∀y∈K,yH R x y):
    4*T.card≤ (T.biUnion (nF U x K)).card:=by
  have disj: (T:Set (Fin n)).PairwiseDisjoint (yJ R x):=by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    have hza':= (mem_filter.mp hza).2
    have hzb':= (mem_filter.mp hzb).2
    have hax:=jH (known a (sub ha))
    have hbx:=jH (known b (sub hb))
    exact hza'.2.1 (h.sq a b x z hab hax hbx hza'.1 hzb'.1).symm
  have card: (T.biUnion (yJ R x)).card=4*T.card:=by
    rw [Finset.card_biUnion disj]
    calc
      ∑y∈T, (yJ R x y).card= ∑_y∈T,4:=by
        apply Finset.sum_congr rfl
        intro y hy
        exact kZ h (known y (sub hy))
      _=4*T.card:=by
        rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have incl:T.biUnion (yJ R x)⊆T.biUnion (nF U x K):=by
    intro z hz
    obtain ⟨y,hy,hzy⟩:=mem_biUnion.mp hz
    have hz':= (mem_filter.mp hzy).2
    obtain ⟨hne,l,hyl,hzl⟩:=hz'.1
    have hU:yH U y z:= ⟨hne,l,inc y l hyl,inc z l hzl⟩
    have hnot:z∉K:=fun hk=>hz'.2.2 (known z hk)
    exact mem_biUnion.mpr ⟨y,hy,
      mem_filter.mpr ⟨mem_univ _,Or.inr hU,hz'.2.1,hnot⟩⟩
  rw [<-card]
  exact Finset.card_le_card incl
def sT {n:ℕ} (U:Fin n->Fin n->Bool) (x:Fin n):Finset (Fin n):=
  univ.filter (fun z=>z=x∨yH U x z∨
    ∃y:Fin n,yH U x y∧yH U y z)
theorem hM {n:ℕ} {R U:Fin n->Fin n->Bool}
    (h:sA n R) (inc: ∀p l,R p l=true->U p l=true)
    (x:Fin n):31≤ (sT U x).card:=by
  let K:=univ.filter (fun y=>yH R x y)
  have known: ∀y∈K,yH R x y:=fun y hy=> (mem_filter.mp hy).2
  have kc:K.card=6:=jI h x
  have xx:x∉K:=by
    intro hx
    exact (known x hx).1 rfl
  have nc: (insert x K).card=7:=by
    rw [card_insert_of_notMem xx,kc]
  let F:=K.biUnion (nF U x K)
  have fc:24≤ F.card:=by
    have hf:=jJ h inc x K K (Subset.refl K) known
    rw [kc] at hf
    exact hf
  have mono: ∀ {a b:Fin n},yH R a b->yH U a b:=by
    rintro a b ⟨hne,z,ha,hb⟩
    exact ⟨hne,z,inc a z ha,inc b z hb⟩
  have disj:Disjoint (insert x K) F:=by
    apply disjoint_left.mpr
    intro z hn hf
    obtain ⟨y,hy,hz⟩:=mem_biUnion.mp hf
    have hz':= (mem_filter.mp hz).2
    rcases mem_insert.mp hn with hx | hk
    · exact hz'.2.1 hx
    · exact hz'.2.2 hk
  have sub:insert x K∪F⊆sT U x:=by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with hn | hf
    · rcases mem_insert.mp hn with hx | hk
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mono (known z hk)))
    · obtain ⟨y,hy,hzy⟩:=mem_biUnion.mp hf
      rcases (mem_filter.mp hzy).2.1 with he | Jk
      · subst z
        exact Or.inr (Or.inl (mono (known y hy)))
      · exact Or.inr (Or.inr ⟨y,mono (known y hy),Jk⟩)
  have card:=card_le_card sub
  rw [card_union_of_disjoint disj,nc] at card
  omega
end aO.aG
namespace aO.aG
open Finset aC
theorem eF {n:ℕ} {R:Fin n->Fin n->Bool}
    (h:sA n R) (x:Fin n): (sT R x).card=31:=by
  let K:=univ.filter (fun y=>yH R x y)
  have kc:K.card=6:=jI h x
  have cover:sT R x⊆insert x K∪K.biUnion (yJ R x):=by
    intro z hz
    by_cases hx:z=x
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inl hx)))
    by_cases hk:yH R x z
    · exact mem_union.mpr (Or.inl (mem_insert.mpr
        (Or.inr (mem_filter.mpr ⟨mem_univ _,hk⟩))))
    rcases (mem_filter.mp hz).2 with he | hl | ⟨y,hxy,hyz⟩
    · exact (hx he).elim
    · exact (hk hl).elim
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩,
          mem_filter.mpr ⟨mem_univ _,hyz,hx,hk⟩⟩))
  have total: (K.biUnion (yJ R x)).card≤24:=by
    calc
      _≤ ∑y∈K, (yJ R x y).card:=Finset.card_biUnion_le
      _= ∑_y∈K,4:=by
        apply Finset.sum_congr rfl
        intro y hy
        exact kZ h (mem_filter.mp hy).2
      _=24:=by rw [Finset.sum_const,smul_eq_mul,kc]
  have first:=Finset.card_insert_le x K
  have top:= (card_le_card cover).trans (Finset.card_union_le _ _)
  have yW:=hM (U:=R) h (fun _ _ he=>he) x
  omega
abbrev sU:=Fin 35
abbrev sV:=sU->sU->Bool
def wG (R:sV) (x:sU):Finset sU:=
  (sT R x)ᶜ
theorem outside_card {R:sV} (h:sA 35 R) (x:sU):
    (wG R x).card=4:=by
  rw [wG,Finset.card_compl,Fintype.card_fin,eF h]
end aO.aG
namespace aO.aJ
open Finset aC aO.aG
structure Five (R:sV) (S:Finset sU):Prop where
  size:S.card=5
  far: ∀x∈S,∀y∈S,x≠y->y∈wG R x
def wH (R:sV) (a:sU):Finset sU:=
  univ.filter (fun x=>yH R a x)
def yK (R:sV) (x:sU):Finset sU:=
  univ.filter (fun z=>R x z=true)
def jK (R:sV) (S:Finset sU):Finset sU:=
  (S.biUnion (yK R))ᶜ
variable {R:sV} {S:Finset sU}
theorem nG (h:sA 35 R) (a:sU):
    (wH R a).card=6:=jI h a
theorem gB (h:sA 35 R) (hs:Five R S)
    {a:sU} (ha:a∈S):wG R a=S.erase a:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact hs.far a ha x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  · rw [outside_card h,card_erase_of_mem ha,hs.size]
theorem eG (hs:Five R S) {a x:sU}
    (ha:a∈S) (hx:x∈wH R a):x∉S:=by
  intro hxS
  have hax:yH R a x:= (mem_filter.mp hx).2
  exact (mem_compl.mp (hs.far a ha x hxS hax.1))
    (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl hax)⟩)
theorem eX (hs:Five R S):
    (S:Set sU).PairwiseDisjoint (wH R):=by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have hax:yH R a x:= (mem_filter.mp hxa).2
  have hxb':yH R x b:=jH (mem_filter.mp hxb).2
  exact (mem_compl.mp (hs.far a ha b hb hab))
    (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨x,hax,hxb'⟩)⟩)
theorem eY (h:sA 35 R) (hs:Five R S):
    S.biUnion (wH R)=Sᶜ:=by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,hxa⟩:=mem_biUnion.mp hx
    exact mem_compl.mpr (eG hs ha hxa)
  · rw [Finset.card_compl,Fintype.card_fin,hs.size,card_biUnion (eX hs)]
    have total: (∑a∈S, (wH R a).card)=30:=by
      calc
        _= ∑_a∈S,6:=by
          apply Finset.sum_congr rfl
          intro a _
          exact nG h a
        _=30:=by rw [Finset.sum_const,smul_eq_mul,hs.size]
    rw [total]
theorem bL (h:sA 35 R) (hs:Five R S)
    {a b x:sU} (ha:a∈S) (hb:b∈S) (hab:a≠b)
    (hx:x∈wH R a):
    ∃!y,y∈wH R b∧yH R x y:=by
  have nx:=eG hs ha hx
  have nb:b≠x:=fun eq=>nx (eq▸hb)
  have notB:x∉wH R b:=
    fun hxb=>Finset.disjoint_left.mp (eX hs ha hb hab) hx hxb
  have notFar:x∉wG R b:=by
    rw [gB h hs hb]
    exact fun hmem=>nx (mem_erase.mp hmem).2
  have reached:x∈sT R b:=by
    by_contra missing
    exact notFar (mem_compl.mpr missing)
  rcases (mem_filter.mp reached).2 with he | hl | ⟨y,hby,hyx⟩
  · exact (nb he.symm).elim
  · exact (notB (mem_filter.mpr ⟨mem_univ _,hl⟩)).elim
  · have hxy:=jH hyx
    refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _,hby⟩,hxy⟩, ?_⟩
    intro z hz
    exact h.sq b x z y nb (mem_filter.mp hz.1).2 hz.2 hby hxy
theorem bB (hs:Five R S):
    (S:Set sU).PairwiseDisjoint (yK R):=by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  have link:yH R a b:= ⟨hab,z, (mem_filter.mp hza).2, (mem_filter.mp hzb).2⟩
  exact eG hs ha (mem_filter.mpr ⟨mem_univ _,link⟩) hb
theorem dO (h:sA 35 R) (hs:Five R S):
    (jK R S).card=20:=by
  have stars: (S.biUnion (yK R)).card=15:=by
    rw [card_biUnion (bB hs)]
    calc
      _= ∑_a∈S,3:=by
        apply Finset.sum_congr rfl
        intro a _
        exact h.rows a
      _=15:=by rw [Finset.sum_const,smul_eq_mul,hs.size]
  rw [jK,card_compl,Fintype.card_fin,stars]
theorem bE {a z:sU} (ha:a∈S)
    (hz:z∈jK R S) (haz:R a z=true):False:=
  (mem_compl.mp hz) (mem_biUnion.mpr
    ⟨a,ha,mem_filter.mpr ⟨mem_univ _,haz⟩⟩)
theorem aW (h:sA 35 R)
    {a x y z:sU} (ha:a∈S) (hz:z∈jK R S)
    (hx:x∈wH R a) (hy:y∈wH R a)
    (hxz:R x z=true) (hyz:R y z=true):x=y:=by
  by_contra hxy
  obtain ⟨hax,l,hal,hxl⟩:= (mem_filter.mp hx).2
  obtain ⟨hay,m,ham,hym⟩:= (mem_filter.mp hy).2
  exact h.no_6cycle hxy hax.symm hay.symm (a:=z) (b:=m) (c:=l)
    (by
      intro eq
      subst m
      exact bE ha hz ham)
    hxz hyz hym ham hal hxl
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG
variable {R:sV} {S:Finset sU}
def wI (R:sV) (S:Finset sU) (x:sU):Finset sU:=
  yK R x∩jK R S
def hits (R:sV) (S:Finset sU) (a:sU):Finset sU:=
  (wH R a).biUnion (wI R S)
def sW (R:sV) (S:Finset sU) (a b:sU):Finset sU:=
  jK R S\ (hits R S a∪hits R S b)
theorem lA {x z:sU}:
    z∈wI R S x↔R x z=true∧z∈jK R S:=by
  simp only [wI,yK,mem_inter,mem_filter,mem_univ,true_and]
theorem sX (R:sV) (S:Finset sU) (a:sU):
    hits R S a⊆jK R S:=by
  intro z hz
  obtain ⟨x,_,hx⟩:=mem_biUnion.mp hz
  exact (lA.mp hx).2
theorem bM (hs:Five R S) {a b x z:sU}
    (ha:a∈S) (hb:b∈S) (hx:x∈wH R a)
    (hbz:R b z=true) (hxz:R x z=true):a=b:=by
  by_contra hab
  have hbx:b≠x:=fun e=>eG hs ha hx (e▸hb)
  have hxb:x∈wH R b:=
    mem_filter.mpr ⟨mem_univ _,hbx,z,hbz,hxz⟩
  exact Finset.disjoint_left.mp (eX hs ha hb hab) hx hxb
theorem jL (h:sA 35 R) (hs:Five R S) {a x:sU}
    (ha:a∈S) (hx:x∈wH R a): (wI R S x).card=2:=by
  obtain ⟨hax,l,hal,hxl⟩:= (mem_filter.mp hx).2
  have hl:l∈yK R x:=mem_filter.mpr ⟨mem_univ _,hxl⟩
  have eq:wI R S x= (yK R x).erase l:=by
    ext z
    rw [lA,mem_erase]
    constructor
    · rintro ⟨hxz,hz⟩
      refine ⟨?_,mem_filter.mpr ⟨mem_univ _,hxz⟩⟩
      intro he
      subst z
      exact bE ha hz hal
    · rintro ⟨hne,hz⟩
      have hxz:= (mem_filter.mp hz).2
      refine ⟨hxz,mem_compl.mpr ?_⟩
      intro Hs
      obtain ⟨b,hb,hbz⟩:=mem_biUnion.mp Hs
      have hbz':= (mem_filter.mp hbz).2
      have hab:=bM hs ha hb hx hbz' hxz
      subst b
      exact hne (h.pair a x z l hax hbz' hxz hal hxl)
  rw [eq,card_erase_of_mem hl]
  have row: (yK R x).card=3:=h.rows x
  rw [row]
theorem eH (h:sA 35 R) {a:sU} (ha:a∈S):
    (wH R a:Set sU).PairwiseDisjoint (wI R S):=by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro z hxz hyz
  exact hxy (aW h ha (lA.mp hxz).2 hx hy
    (lA.mp hxz).1 (lA.mp hyz).1)
theorem pW (h:sA 35 R) (hs:Five R S) {a:sU} (ha:a∈S):
    (hits R S a).card=12:=by
  rw [hits,card_biUnion (eH h ha)]
  calc
    _= ∑_x∈wH R a,2:=by
      apply Finset.sum_congr rfl
      intro x hx
      exact jL h hs ha hx
    _=12:=by rw [Finset.sum_const,smul_eq_mul,nG h a]
theorem dP (hs:Five R S) {a b x y z:sU}
    (ha:a∈S) (hb:b∈S) (hab:a≠b)
    (hx:x∈wH R a) (hy:y∈wH R b)
    (hxz:R x z=true) (hyz:R y z=true):z∈jK R S:=by
  apply mem_compl.mpr
  intro hz
  obtain ⟨c,hc,hcz⟩:=mem_biUnion.mp hz
  have hcz':= (mem_filter.mp hcz).2
  have hac:=bM hs ha hc hx hcz' hxz
  have hbc:=bM hs hb hc hy hcz' hyz
  exact hab (hac.trans hbc.symm)
theorem bC (h:sA 35 R) (hs:Five R S)
    {a b x:sU} (ha:a∈S) (hb:b∈S) (hab:a≠b)
    (hx:x∈wH R a):
    (wI R S x∩hits R S b).card=1:=by
  obtain ⟨y, ⟨hy,hxy,z,hxz,hyz⟩,Gc⟩:=bL h hs ha hb hab hx
  have ht:=dP hs ha hb hab hx hy hxz hyz
  apply Finset.card_eq_one.mpr
  refine ⟨z, ?_⟩
  ext w
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hxw,hw⟩
    obtain ⟨u,hu,huw⟩:=mem_biUnion.mp hw
    have hxu:x≠u:=by
      intro he
      subst u
      exact Finset.disjoint_left.mp (eX hs ha hb hab) hx hu
    have hxw':= (lA.mp hxw).1
    have huw':= (lA.mp huw).1
    have huy:=Gc u ⟨hu,hxu,w,hxw',huw'⟩
    subst u
    exact h.pair x y w z hxy hxw' huw' hxz hyz
  · rintro rfl
    exact ⟨lA.mpr ⟨hxz,ht⟩,mem_biUnion.mpr
      ⟨y,hy,lA.mpr ⟨hyz,ht⟩⟩⟩
theorem eZ (h:sA 35 R) (hs:Five R S)
    {a b:sU} (ha:a∈S) (hb:b∈S) (hab:a≠b):
    (hits R S a∩hits R S b).card=6:=by
  let f:=fun x=>wI R S x∩hits R S b
  have eq:hits R S a∩hits R S b= (wH R a).biUnion f:=by
    ext z
    constructor
    · intro hz
      obtain ⟨hza,hzb⟩:=mem_inter.mp hz
      obtain ⟨x,hx,hxz⟩:=mem_biUnion.mp hza
      exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hxz,hzb⟩⟩
    · intro hz
      obtain ⟨x,hx,hxz⟩:=mem_biUnion.mp hz
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx, (mem_inter.mp hxz).1⟩, (mem_inter.mp hxz).2⟩
  have dj: (wH R a:Set sU).PairwiseDisjoint f:=by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (eH h ha hx hy hxy)
      (mem_inter.mp hz).1 (mem_inter.mp hz').1
  rw [eq,card_biUnion dj]
  calc
    _= ∑_x∈wH R a,1:=by
      apply Finset.sum_congr rfl
      intro x hx
      exact bC h hs ha hb hab hx
    _=6:=by rw [Finset.sum_const,smul_eq_mul,nG h a]
theorem hN (h:sA 35 R) (hs:Five R S)
    {a b:sU} (ha:a∈S) (hb:b∈S) (hab:a≠b):
    (sW R S a b).card=2:=by
  have sub:hits R S a∪hits R S b⊆jK R S:=
    Finset.union_subset (sX R S a) (sX R S b)
  have count:=Finset.card_union_add_card_inter (hits R S a) (hits R S b)
  rw [pW h hs ha,pW h hs hb,eZ h hs ha hb hab] at count
  rw [sW,card_sdiff_of_subset sub,dO h hs]
  omega
def yL (R:sV) (S:Finset sU) (z:sU):Finset sU:=
  S.filter (fun a=>z∈hits R S a)
def label (R:sV) (S:Finset sU) (z:sU):Finset sU:=
  S\yL R S z
def fiber (R:sV) (S Q:Finset sU):Finset sU:=
  (jK R S).filter (fun z=>label R S z=Q)
theorem nH (R:sV) (S:Finset sU) (z:sU):
    yL R S z⊆S:=Finset.filter_subset _ _
theorem dQ {a x z:sU} (ha:a∈S) (hx:x∈wH R a)
    (hxz:z∈wI R S x):a∈yL R S z:=
  mem_filter.mpr ⟨ha,mem_biUnion.mpr ⟨x,hx,hxz⟩⟩
theorem gC (h:sA 35 R) (hs:Five R S) {x z:sU}
    (hz:z∈jK R S) (hxz:R x z=true):
    ∃a∈S,x∈wH R a:=by
  have nx:x∉S:=fun hx=>bE hx hz hxz
  have hu:x∈S.biUnion (wH R):=by
    rw [eY h hs]
    exact mem_compl.mpr nx
  exact mem_biUnion.mp hu
theorem lB (h:sA 35 R) (hs:Five R S) {z:sU}
    (hz:z∈jK R S): (yL R S z).card=3:=by
  have Es: ∀a∈yL R S z,∃x,x∈wH R a∧R x z=true:=by
    intro a ha
    obtain ⟨x,hx,hxz⟩:=mem_biUnion.mp (mem_filter.mp ha).2
    exact ⟨x,hx, (lA.mp hxz).1⟩
  choose pt hpt using Es
  apply Eq.trans _ (h.cols z)
  apply Finset.card_bij pt
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (hpt a ha).2⟩
  · intro a ha b hb he
    by_contra hab
    have x:pt a ha∈wH R b:=he.symm▸ (hpt b hb).1
    exact Finset.disjoint_left.mp
      (eX hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab) (hpt a ha).1 x
  · intro x hx
    have hxz:= (mem_filter.mp hx).2
    obtain ⟨a,ha,hxa⟩:=gC h hs hz hxz
    have hac:=dQ ha hxa (lA.mpr ⟨hxz,hz⟩)
    exact ⟨a,hac,aW h ha hz (hpt a hac).1 hxa (hpt a hac).2 hxz⟩
theorem nI (h:sA 35 R) (hs:Five R S) {z:sU}
    (hz:z∈jK R S): (label R S z).card=2:=by
  rw [label,card_sdiff_of_subset (nH R S z),hs.size,lB h hs hz]
theorem nJ (h:sA 35 R) (hs:Five R S)
    {Q:Finset sU} (hq:Q⊆S) (Ew:Q.card=2):
    (fiber R S Q).card=2:=by
  obtain ⟨a,b,hab,rfl⟩:=Finset.card_eq_two.mp Ew
  have ha:a∈S:=hq (by simp)
  have hb:b∈S:=hq (by simp)
  have eq:fiber R S {a,b}=sW R S a b:=by
    ext z
    rw [fiber,mem_filter,sW,mem_sdiff,mem_union]
    constructor
    · rintro ⟨hz,he⟩
      have hna:= (mem_sdiff.mp (show a∈label R S z by rw [he];simp)).2
      have hnb:= (mem_sdiff.mp (show b∈label R S z by rw [he];simp)).2
      refine ⟨hz, ?_⟩
      rintro (hza | hzb)
      · exact hna (mem_filter.mpr ⟨ha,hza⟩)
      · exact hnb (mem_filter.mpr ⟨hb,hzb⟩)
    · rintro ⟨hz,hn⟩
      refine ⟨hz,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨ha,fun hm=>hn (Or.inl (mem_filter.mp hm).2)⟩
        · have hx':=mem_singleton.mp hx
          subst x
          exact mem_sdiff.mpr ⟨hb,fun hm=>hn (Or.inr (mem_filter.mp hm).2)⟩
      · exact le_of_eq (by rw [nI h hs hz,Finset.card_pair hab])
  rw [eq,hN h hs ha hb hab]
theorem hO (h:sA 35 R) (hs:Five R S)
    {a x z w:sU} (ha:a∈S) (hx:x∈wH R a)
    (hz:z∈wI R S x) (hw:w∈wI R S x) (hne:z≠w):
    label R S w= (yL R S z).erase a:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨hba,hbc⟩:=mem_erase.mp hb
    have hbs:= (mem_filter.mp hbc).1
    apply mem_sdiff.mpr
    refine ⟨hbs, ?_⟩
    intro hb'
    obtain ⟨l,hl⟩:=card_eq_one.mp (bC h hs ha hbs hba.symm hx)
    have hzl:z∈wI R S x∩hits R S b:=
      mem_inter.mpr ⟨hz, (mem_filter.mp hbc).2⟩
    have hwl:w∈wI R S x∩hits R S b:=
      mem_inter.mpr ⟨hw, (mem_filter.mp hb').2⟩
    rw [hl,mem_singleton] at hzl hwl
    exact hne (hzl.trans hwl.symm)
  · apply le_of_eq
    rw [nI h hs (lA.mp hw).2,card_erase_of_mem (dQ ha hx hz),
      lB h hs (lA.mp hz).2]
theorem cT (h:sA 35 R) (hs:Five R S)
    {z w:sU} (hz:z∈jK R S) (hw:w∈jK R S)
    (Gd:yH (fun l p=>R p l) z w):
    Disjoint (label R S z) (label R S w):=by
  obtain ⟨hne,x,hxz,hxw⟩:=Gd
  obtain ⟨a,ha,hx⟩:=gC h hs hz hxz
  rw [hO h hs ha hx (lA.mpr ⟨hxz,hz⟩)
    (lA.mpr ⟨hxw,hw⟩) hne]
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  exact (mem_sdiff.mp hb).2 (mem_erase.mp hb').2
theorem lC (h:sA 35 R) (hs:Five R S) {z:sU}
    (hz:z∈jK R S) {Q:Finset sU} (hq:Q⊆S)
    (Ew:Q.card=2) (hd:Disjoint (label R S z) Q):
    ∃!w,w∈fiber R S Q∧yH (fun l p=>R p l) z w:=by
  have sub:Q⊆yL R S z:=by
    intro b hb
    by_contra miss
    exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨hq hb,miss⟩) hb
  have one: (yL R S z\Q).card=1:=by
    rw [card_sdiff_of_subset sub,lB h hs hz,Ew]
  obtain ⟨a,ha⟩:=card_eq_one.mp one
  have hm:a∈yL R S z\Q:=by rw [ha,mem_singleton]
  obtain ⟨hac,han⟩:=mem_sdiff.mp hm
  have hsa:= (mem_filter.mp hac).1
  have eq:Q= (yL R S z).erase a:=by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact mem_erase.mpr ⟨fun he=>han (he▸hb),sub hb⟩
    · exact le_of_eq (by rw [card_erase_of_mem hac,lB h hs hz,Ew])
  obtain ⟨x,hx,hxz⟩:=mem_biUnion.mp (mem_filter.mp hac).2
  have one': ((wI R S x).erase z).card=1:=by
    rw [card_erase_of_mem hxz,jL h hs hsa hx]
  obtain ⟨w,hw⟩:=card_eq_one.mp one'
  have hmw:w∈ (wI R S x).erase z:=by rw [hw,mem_singleton]
  obtain ⟨hwz,hxw⟩:=mem_erase.mp hmw
  have hwq:= (hO h hs hsa hx hxz hxw hwz.symm).trans eq.symm
  refine ⟨w, ⟨mem_filter.mpr ⟨(lA.mp hxw).2,hwq⟩,hwz.symm,
    x, (lA.mp hxz).1, (lA.mp hxw).1⟩, ?_⟩
  rintro u ⟨hu,hzu,y,hyz,hyu⟩
  obtain ⟨hut,huq⟩:=mem_filter.mp hu
  obtain ⟨b,hb,hy⟩:=gC h hs hz hyz
  have hbc:=dQ hb hy (lA.mpr ⟨hyz,hz⟩)
  have hbq:b∉Q:=by
    rw [<-huq]
    intro hmem
    exact (mem_sdiff.mp hmem).2 (dQ hb hy (lA.mpr ⟨hyu,hut⟩))
  have hba:b∈yL R S z\Q:=mem_sdiff.mpr ⟨hbc,hbq⟩
  rw [ha,mem_singleton] at hba
  subst b
  have hyx:=aW h hsa hz hy hx hyz (lA.mp hxz).1
  subst y
  have umem:u∈ (wI R S x).erase z:=
    mem_erase.mpr ⟨hzu.symm,lA.mpr ⟨hyu,hut⟩⟩
  rwa [hw,mem_singleton] at umem
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG
abbrev Sheet:=ZMod 2
abbrev nK:=Finset sU
abbrev nM:=nK->Sheet->sU
abbrev nN:=nK->nK->Sheet
def wJ (S P:nK):Prop:=P⊆S∧P.card=2
def sY (S P Q:nK):Prop:=
  wJ S P∧wJ S Q∧Disjoint P Q
def sZ (R:sV) (S:nK) (l:nM):Prop:=
  ∀P,wJ S P->Function.Injective (l P)∧
    ∀z,z∈fiber R S P↔ ∃i,z=l P i
def tA (R:sV) (S:nK) (l:nM) (v:nN):Prop:=
  ∀P Q,sY S P Q-> ∀i j,
    yH (fun z x=>R x z) (l P i) (l Q j)↔j=i+v P Q
variable {R:sV} {S P Q:nK} {l:nM} {v:nN}
theorem lD: ∀i:Sheet,i=0∨i=1:=by decide
theorem hQ (ha:sY S P Q):sY S Q P:=
  ⟨ha.2.1,ha.1,ha.2.2.symm⟩
theorem fA (h:sA 35 R) (hs:Five R S):
    ∃l,sZ R S l:=by
  classical
  let valid (P:nK) (f:Sheet->sU):Prop:=
    wJ S P->Function.Injective f∧ ∀z,z∈fiber R S P↔ ∃i,z=f i
  have one (P:nK): ∃f,valid P f:=by
    by_cases hp:wJ S P
    · obtain ⟨a,b,hab,he⟩:=card_eq_two.mp (nJ h hs hp.1 hp.2)
      refine ⟨fun i=>if i=0 then a else b,fun _=> ⟨?_, ?_⟩⟩
      · intro i j heq
        rcases lD i with rfl | rfl<;> rcases lD j with rfl | rfl
        · rfl
        · exact (hab (by simpa using heq)).elim
        · exact (hab.symm (by simpa using heq)).elim
        · rfl
      · intro z
        rw [he,mem_insert,mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0,by simp⟩
          · exact ⟨1,by simp⟩
        · rintro ⟨i,rfl⟩
          rcases lD i with rfl | rfl<;> simp
    · exact ⟨fun _=>0,fun bad=> (hp bad).elim⟩
  choose l hl using one
  exact ⟨l,hl⟩
theorem lE (hl:sZ R S l) (hp:wJ S P) (i:Sheet):
    l P i∈fiber R S P:= ((hl P hp).2 _).mpr ⟨i,rfl⟩
theorem hV (hl:sZ R S l) (hp:wJ S P) (i:Sheet):
    label R S (l P i)=P:= (mem_filter.mp (lE hl hp i)).2
theorem cB (hl:sZ R S l) (hp:wJ S P) (i:Sheet):
    l P i∈jK R S:= (mem_filter.mp (lE hl hp i)).1
theorem hX {z w:sU}
    (hw:yH (fun z x=>R x z) z w):yH (fun z x=>R x z) w z:=by
  obtain ⟨hne,x,hxz,hxw⟩:=hw
  exact ⟨hne.symm,x,hxw,hxz⟩
theorem gD (h:sA 35 R) (hs:Five R S) (hl:sZ R S l)
    (ha:sY S P Q) (i:Sheet):
    ∃!j,yH (fun z x=>R x z) (l P i) (l Q j):=by
  have hd:Disjoint (label R S (l P i)) Q:=by
    rw [hV hl ha.1 i]
    exact ha.2.2
  obtain ⟨w, ⟨hw,Gd⟩,Gc⟩:=lC h hs
    (cB hl ha.1 i) ha.2.1.1 ha.2.1.2 hd
  obtain ⟨j,rfl⟩:= ((hl Q ha.2.1).2 w).mp hw
  refine ⟨j,Gd, ?_⟩
  intro k hk
  exact (hl Q ha.2.1).1 (Gc _ ⟨lE hl ha.2.1 k,hk⟩)
theorem aX (f:Sheet->Sheet) (hf:Function.Injective f)
    (i:Sheet):f i=i+f 0:=by
  rcases lD i with rfl | rfl
  · rw [zero_add]
  · have hn:f 0≠f 1:=hf.ne (by decide)
    have aux: ∀a b:Sheet,a≠b->b=1+a:=by decide
    exact aux _ _ hn
theorem fB (h:sA 35 R) (hs:Five R S)
    (hl:sZ R S l): ∃v,tA R S l v:=by
  classical
  let valid (P Q:nK) (b:Sheet):Prop:=
    sY S P Q-> ∀i j,yH (fun z x=>R x z) (l P i) (l Q j)↔j=i+b
  have one (P Q:nK): ∃b,valid P Q b:=by
    by_cases ha:sY S P Q
    · have nb (i:Sheet):=gD h hs hl ha i
      have ex (i:Sheet):= (nb i).exists
      choose f hf using ex
      have inj:Function.Injective f:=by
        intro i j hij
        have hed:yH (fun z x=>R x z) (l Q (f j)) (l P i):=by
          rw [<-hij]
          exact hX (hf i)
        exact (gD h hs hl (hQ ha) (f j)).unique
          hed (hX (hf j))
      refine ⟨f 0,fun _ i j=> ?_⟩
      rw [<-aX f inj i]
      exact ⟨fun edge=> (nb i).unique edge (hf i),fun e=>e.symm▸hf i⟩
    · exact ⟨0,fun bad=> (ha bad).elim⟩
  choose v hv using one
  exact ⟨v,hv⟩
theorem jM (hv:tA R S l v) (ha:sY S P Q):
    v P Q=v Q P:=by
  have edge:= (hv P Q ha 0 (v P Q)).mpr (zero_add _).symm
  have back:= (hv Q P (hQ ha) (v P Q) 0).mp (hX edge)
  have aux: ∀a b:Sheet,0=a+b->a=b:=by decide
  exact aux _ _ back
theorem jN (h:sA 35 R) (hv:tA R S l v)
    (ha:sY S P Q) (i:Sheet):
    ∃!x,R x (l P i)=true∧R x (l Q (i+v P Q))=true:=by
  obtain ⟨hne,x,hx,hx'⟩:= (hv P Q ha i (i+v P Q)).mpr rfl
  refine ⟨x, ⟨hx,hx'⟩, ?_⟩
  intro y hy
  by_contra hyx
  exact hne (h.pair y x _ _ hyx hy.1 hx hy.2 hx')
end aO.aJ
namespace aO.aD
abbrev Rank3:=Fin 3
abbrev Color:=Fin 5
def act (reflection:Bool) (r x:Rank3):Rank3:=
  if reflection then r+r-x else x+r
theorem yM (f:Rank3->Rank3) (hf:Function.Injective f):
    ∃ (s:Bool) (r:Rank3),∀x,f x=act s r x:=by
  have all: ∀a b c:Rank3,a≠b->a≠c->b≠c->
      ∃ (s:Bool) (r:Rank3),a=act s r 0∧b=act s r 1∧c=act s r 2:=by
    decide+kernel
  obtain ⟨s,r,h0,h1,h2⟩:=all (f 0) (f 1) (f 2)
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
  refine ⟨s,r, ?_⟩
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
theorem hY: ∀ (b:Rank3) (s t:Bool) (a c:Rank3),
    (∀x:Rank3,act t c (b-x)≠b-act s a x)↔
    (s=t∧a+c≠if s then b else 0):=by
  decide+kernel
def bias:Color->Color->Rank3:=
  ![![0,0,0,1,2], ![0,0,0,2,1], ![0,0,0,0,0], ![1,2,0,0,0], ![2,1,0,0,0]]
def pX (i j:Color) (x:Rank3):Rank3:=bias i j-x
abbrev gE (s:Bool) (a b c d e:Rank3):Prop:=
  a+b≠0∧a+c≠0∧a+d≠ (if s then 1 else 0)∧
  a+e≠ (if s then 2 else 0)∧b+c≠0∧
  b+d≠ (if s then 2 else 0)∧b+e≠ (if s then 1 else 0)∧
  c+d≠0∧c+e≠0∧d+e≠0
def lF (reflection:Bool):List (List Rank3):=
  if reflection then
    [[0,1,1,0,1], [0,2,2,2,0], [2,0,2,0,2], [2,2,0,1,1], [1,0,1,1,0], [1,1,0,2,2]]
  else
    [[0,2,2,2,2], [0,1,1,1,1], [1,0,1,1,1], [1,1,0,1,1], [1,1,1,0,1], [1,1,1,1,0],
     [1,1,1,1,1], [2,0,2,2,2], [2,2,0,2,2], [2,2,2,0,2], [2,2,2,2,0], [2,2,2,2,2]]
set_option maxHeartbeats 1000000 in
theorem gF: ∀a b c d e:Rank3,
    gE false a b c d e↔ [a,b,c,d,e]∈lF false:=by
  decide+kernel
set_option maxHeartbeats 1000000 in
theorem eI: ∀a b c d e:Rank3,
    gE true a b c d e↔ [a,b,c,d,e]∈lF true:=by
  decide+kernel
theorem tB (f:Color->Rank3->Rank3) (hf: ∀i,Function.Injective (f i))
    (noSquare: ∀i j,i≠j-> ∀x,f j (pX i j x)≠pX i j (f i x)):
    ∃ (s:Bool) (r:Color->Rank3), (∀i x,f i x=act s (r i) x)∧
      [r 0,r 1,r 2,r 3,r 4]∈lF s:=by
  choose sign r hr using fun i=>yM (f i) (hf i)
  have pairwise (i j:Color) (hne:i≠j):
      sign i=sign j∧r i+r j≠if sign i then bias i j else 0:=by
    apply (hY (bias i j) (sign i) (sign j) (r i) (r j)).mp
    intro x
    have ns:=noSquare i j hne x
    unfold pX at ns
    rw [hr,hr] at ns
    exact ns
  have same (i:Color):sign i=sign 0:=by
    by_cases hi:i=0
    · exact congrArg sign hi
    · exact (pairwise i 0 hi).1
  refine ⟨sign 0,r, ?_, ?_⟩
  · intro i x
    exact (hr i x).trans (by rw [same i])
  · have diff (i j:Color) (hne:i≠j):
        r i+r j≠if sign 0 then bias i j else 0:=by
      have localDiff:= (pairwise i j hne).2
      rw [same i] at localDiff
      exact localDiff
    have zero (i j:Color) (hne:i≠j) (hz:bias i j=0):
        r i+r j≠0:=by
      simpa only [hz,ite_self] using diff i j hne
    have good:gE (sign 0) (r 0) (r 1) (r 2) (r 3) (r 4):=
      ⟨zero 0 1 (by decide) rfl,zero 0 2 (by decide) rfl,
        diff 0 3 (by decide),diff 0 4 (by decide),
        zero 1 2 (by decide) rfl,diff 1 3 (by decide),diff 1 4 (by decide),
        zero 2 3 (by decide) rfl,zero 2 4 (by decide) rfl,zero 3 4 (by decide) rfl⟩
    cases h:sign 0
    · rw [h] at good
      exact (gF _ _ _ _ _).mp good
    · rw [h] at good
      exact (eI _ _ _ _ _).mp good
end aO.aD
namespace aO.aJ
open Finset aC aO.aG aO.aD
abbrev Chart:=Color↪sU
def pY:Color->Rank3->Finset Color:=
  ![![{1,2}, {1,3}, {1,4}],
    ![{0,2}, {0,4}, {0,3}],
    ![{0,1}, {0,3}, {0,4}],
    ![{0,1}, {0,4}, {0,2}],
    ![{0,1}, {0,2}, {0,3}]]
def nO:Color->Rank3->Finset Color:=
  ![![{3,4}, {2,4}, {2,3}],
    ![{3,4}, {2,3}, {2,4}],
    ![{3,4}, {1,4}, {1,3}],
    ![{2,4}, {1,2}, {1,4}],
    ![{2,3}, {1,3}, {1,2}]]
theorem nP: ∀a r, (pY a r).card=2:=by decide+kernel
theorem lG: ∀a r, (nO a r).card=2:=by decide+kernel
theorem hZ: ∀a r x,x∈pY a r->x∉nO a r:=by
  decide+kernel
theorem gG: ∀a r x,x∉pY a r->x∉nO a r->x=a:=by
  decide+kernel
theorem pZ: ∀a r s,pY a r=pY a s->r=s:=by
  decide+kernel
theorem fC: ∀a r s,pY a r≠nO a s:=by
  decide+kernel
theorem cU: ∀a b,a≠b-> ∀r,
    pY a r=pY b (pX a b r)∨
    pY a r=nO b (pX a b r)∨
    nO a r=pY b (pX a b r)∨
    nO a r=nO b (pX a b r):=by
  decide+kernel
def qA (c:Chart) (a:Color) (r:Rank3):= (pY a r).map c
def nQ (c:Chart) (a:Color) (r:Rank3):= (nO a r).map c
variable {R:sV} {S:nK} {l:nM} {v:nN}
    {c:Chart} {a:Color} {r:Rank3}
theorem jO (hs:Five R S): ∃c:Chart,univ.map c=S:=by
  have hc:Fintype.card Color=Fintype.card (↥S):=by
    rw [Fintype.card_fin,Fintype.card_coe,hs.size]
  let e:=Fintype.equivOfCardEq hc
  let c:Chart:= ⟨fun i=> (e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
  refine ⟨c,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    exact (e i).property
  · rw [card_map,card_univ,Fintype.card_fin,hs.size]
theorem qB (hc:univ.map c=S) (i:Color):c i∈S:=by
  rw [<-hc]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
theorem qC (hc:univ.map c=S) (P:Finset Color):
    P.map c⊆S:=by
  intro x hx
  obtain ⟨a,_,rfl⟩:=mem_map.mp hx
  exact qB hc a
theorem qD {P Q:Finset Color} (he:P.map c=Q.map c):P=Q:=by
  ext a
  have eq:c a∈P.map c↔c a∈Q.map c:=by rw [he]
  simpa using eq
theorem gH (hc:univ.map c=S) (a:Color) (r:Rank3):
    sY S (qA c a r) (nQ c a r):=by
  refine ⟨⟨qC hc _, ?_⟩, ⟨qC hc _, ?_⟩, ?_⟩
  · rw [qA,card_map,nP]
  · rw [nQ,card_map,lG]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
    obtain ⟨j,hj,he⟩:=mem_map.mp hy
    have eq:=c.injective he
    subst j
    exact hZ a r i hi hj
theorem lH (h:sA 35 R) {u x:sU} (hx:x∈wH R u):
    ∃!y,y∈wH R u∧yH R x y:=by
  obtain ⟨hux,z,huz,hxz⟩:= (mem_filter.mp hx).2
  let pts:=univ.filter (fun y=>R y z=true)
  have hu:u∈pts:=mem_filter.mpr ⟨mem_univ _,huz⟩
  have hxe:x∈pts.erase u:=
    mem_erase.mpr ⟨hux.symm,mem_filter.mpr ⟨mem_univ _,hxz⟩⟩
  have ht:pts.card=3:=h.cols z
  have he: ((pts.erase u).erase x).card=1:=by
    rw [card_erase_of_mem hxe,card_erase_of_mem hu,ht]
  obtain ⟨y,hy⟩:=card_pos.mp (show 0< ((pts.erase u).erase x).card by omega)
  obtain ⟨hyx,hye⟩:=mem_erase.mp hy
  obtain ⟨hyu,hyt⟩:=mem_erase.mp hye
  have hyz:= (mem_filter.mp hyt).2
  have huy:yH R u y:= ⟨hyu.symm,z,huz,hyz⟩
  have hxy:yH R x y:= ⟨hyx.symm,z,hxz,hyz⟩
  refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _,huy⟩,hxy⟩, ?_⟩
  intro w hw
  exact h.sq u x w y hux (mem_filter.mp hw.1).2 hw.2 huy hxy
abbrev wK:=Color->Rank3->Sheet->sU
def lI (R:sV) (c:Chart) (l:nM)
    (v:nN) (p:wK):Prop:=
  ∀a r i,R (p a r i) (l (qA c a r) i)=true∧
    R (p a r i) (l (nQ c a r) (i+v (qA c a r) (nQ c a r)))=true
variable {p:wK}
theorem cV (h:sA 35 R) (hc:univ.map c=S)
    (hv:tA R S l v): ∃p,lI R c l v p:=by
  have ex (a:Color) (r:Rank3) (i:Sheet):=
    (jN h hv (gH hc a r) i).exists
  choose p hp using ex
  exact ⟨p,hp⟩
theorem fD (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l)
    {x:sU} {i j:Sheet}
    (hx:R x (l (qA c a r) i)=true)
    (hy:R x (l (nQ c a r) j)=true):
    x∈wH R (c a):=by
  have adj:=gH hc a r
  have hlt:=cB hl adj.1 i
  have hrt:=cB hl adj.2.1 j
  obtain ⟨u,hu,hxu⟩:=gC h hs hlt hx
  have hlc:=dQ hu hxu (lA.mpr ⟨hx,hlt⟩)
  have hrc:=dQ hu hxu (lA.mpr ⟨hy,hrt⟩)
  have nL:u∉qA c a r:=by
    rw [<-hV hl adj.1 i]
    exact fun hm=> (mem_sdiff.mp hm).2 hlc
  have nR:u∉nQ c a r:=by
    rw [<-hV hl adj.2.1 j]
    exact fun hm=> (mem_sdiff.mp hm).2 hrc
  rw [<-hc] at hu
  obtain ⟨b,_,rfl⟩:=mem_map.mp hu
  have he:=gG a r b
    (fun hb=>nL (mem_map.mpr ⟨b,hb,rfl⟩))
    (fun hb=>nR (mem_map.mpr ⟨b,hb,rfl⟩))
  subst b
  exact hxu
theorem eJ (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l)
    (hp:lI R c l v p) (a:Color) (r:Rank3) (i:Sheet):
    p a r i∈wH R (c a):=
  fD h hs hc hl (hp a r i).1 (hp a r i).2
theorem iA (hc:univ.map c=S) (hl:sZ R S l)
    (a:Color) (r s:Rank3) (i j:Sheet):
    l (qA c a r) i≠l (nQ c a s) j:=by
  intro he
  have eq:=hV hl (gH hc a r).1 i
  rw [he,hV hl (gH hc a s).2.1 j] at eq
  exact fC a r s (qD eq.symm)
theorem bQ (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l)
    (hp:lI R c l v p) (a:Color):
    Function.Injective (fun u:Rank3×Sheet=>p a u.1 u.2):=by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  change p a r i=p a s j at he
  let z:=l (qA c a r) i
  let k:=i+v (qA c a r) (nQ c a r)
  let w:=l (nQ c a r) k
  let t:=l (qA c a s) j
  have hz:z∈wI R S (p a r i):=
    lA.mpr ⟨(hp a r i).1,cB hl (gH hc a r).1 i⟩
  have hw:w∈wI R S (p a r i):=
    lA.mpr ⟨(hp a r i).2,cB hl (gH hc a r).2.1 k⟩
  have ht:t∈wI R S (p a r i):=by
    rw [he]
    exact lA.mpr ⟨(hp a s j).1,cB hl (gH hc a s).1 j⟩
  have exactTwo: ({z,w}:Finset sU)=wI R S (p a r i):=by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz
      · exact hw
    · have hpt:=eJ h hs hc hl hp a r i
      have ne:z≠w:=iA hc hl a r r i k
      rw [jL h hs (qB hc a) hpt,Finset.card_pair ne]
  rw [<-exactTwo,mem_insert,mem_singleton] at ht
  have eq:t=z:=ht.resolve_right (iA hc hl a s r j k)
  have hte:l (qA c a s) j=l (qA c a r) i:=eq
  have labelEq:=hV hl (gH hc a s).1 j
  rw [hte,hV hl (gH hc a r).1 i] at labelEq
  have hrs:=pZ a r s (qD labelEq)
  subst s
  have hji:= (hl _ (gH hc a r).1).1 hte
  subst j
  rfl
theorem eK (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l)
    (hp:lI R c l v p) (a:Color):
    univ.image (fun u:Rank3×Sheet=>p a u.1 u.2)=wH R (c a):=by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u,_,rfl⟩:=mem_image.mp hx
    exact eJ h hs hc hl hp _ _ _
  · rw [nG h,card_image_of_injective _ (bQ h hs hc hl hp a),
      card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card]
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
def wL (c:Chart) (v:nN):Prop:=
  ∀a r,v (qA c a r) (nQ c a r)=0
def Mated (R:sV) (p:wK) (f:Color->Rank3->Rank3):Prop:=
  ∀a r,yH R (p a r 0) (p a (f a r) 1)
variable {R:sV} {S:nK} {l:nM} {v:nN}
    {c:Chart} {p:wK} {f:Color->Rank3->Rank3}
theorem fE (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    {a b:Color} (hab:a≠b) (r s:Rank3) (i j:Sheet):
    p a r i≠p b s j:=by
  intro he
  have hx:=eJ h hs hc hl hp a r i
  rw [he] at hx
  exact Finset.disjoint_left.mp (eX hs (qB hc a)
    (qB hc b) (c.injective.ne hab)) hx (eJ h hs hc hl hp b s j)
theorem fF (hp:lI R c l v p) (hv:wL c v)
    (a:Color) (r:Rank3) (i:Sheet):
    R (p a r i) (l (qA c a r) i)=true∧
    R (p a r i) (l (nQ c a r) i)=true:=by
  have edges:=hp a r i
  rw [hv a r,add_zero] at edges
  exact edges
theorem gI (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v) {a b:Color} (hab:a≠b) (r:Rank3) (i:Sheet):
    yH R (p a r i) (p b (pX a b r) i):=by
  refine ⟨fE h hs hc hl hp hab _ _ _ _, ?_⟩
  obtain ⟨xa,xb⟩:=fF hp hv a r i
  obtain ⟨ya,yb⟩:=fF hp hv b (pX a b r) i
  unfold qA at xa ya
  unfold nQ at xb yb
  rcases cU a b hab r with e | e | e | e
  · rw [e] at xa
    exact ⟨_,xa,ya⟩
  · rw [e] at xa
    exact ⟨_,xa,yb⟩
  · rw [e] at xb
    exact ⟨_,xb,ya⟩
  · rw [e] at xb
    exact ⟨_,xb,yb⟩
set_option maxHeartbeats 1000000 in
theorem lJ: ∀ (a:Color) (r s:Rank3),r≠s->
    ∃b d,a≠b∧b≠d∧a≠d∧
    pX d a (pX b d (pX a b r))=s:=by
  decide+kernel
theorem tC {x y:sU} (e:yH R x y):yH R y x:=by
  obtain ⟨hne,l,hx,hy⟩:=e
  exact ⟨hne.symm,l,hy,hx⟩
theorem bR (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v) (a:Color) (r s:Rank3) (i:Sheet):
    ¬yH R (p a r i) (p a s i):=by
  intro he
  have hrs:r≠s:=by
    intro eq
    subst s
    exact he.1 rfl
  obtain ⟨b,d,hab,hbd,had,eq⟩:=lJ a r s hrs
  have e1:=gI h hs hc hl hp hv hab r i
  have e2:=gI h hs hc hl hp hv hbd (pX a b r) i
  have e3:=gI h hs hc hl hp hv had.symm (pX b d (pX a b r)) i
  rw [eq] at e3
  exact fE h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (fE h hs hc hl hp had _ _ _ _) e1 (tC e2) he e3)
theorem jP (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v): ∃f,Mated R p f:=by
  have ex (a:Color) (r:Rank3): ∃s,yH R (p a r 0) (p a s 1):=by
    obtain ⟨y, ⟨hy,he⟩,_⟩:=
      lH h (eJ h hs hc hl hp a r 0)
    rw [<-eK h hs hc hl hp a] at hy
    obtain ⟨⟨s,i⟩,_,eq⟩:=mem_image.mp hy
    change p a s i=y at eq
    subst y
    rcases lD i with rfl | rfl
    · exact (bR h hs hc hl hp hv a r s 0 he).elim
    · exact ⟨s,he⟩
  choose f hf using ex
  exact ⟨f,hf⟩
theorem gJ (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hf:Mated R p f) (a:Color):Function.Injective (f a):=by
  intro r s eq
  have mate:=lH h (eJ h hs hc hl hp a (f a s) 1)
  have hr:=hf a r
  rw [eq] at hr
  have same:p a r 0=p a s 0:=
    mate.unique ⟨eJ h hs hc hl hp a r 0,tC hr⟩
      ⟨eJ h hs hc hl hp a s 0,tC (hf a s)⟩
  have pairEq: ((r,0):Rank3×Sheet)= (s,0):=
    bQ h hs hc hl hp a same
  exact congrArg Prod.fst pairEq
theorem cC (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v) (hf:Mated R p f) (a b:Color) (hab:a≠b) (r:Rank3):
    f b (pX a b r)≠pX a b (f a r):=by
  intro he
  have front:=gI h hs hc hl hp hv hab r 0
  have back:=gI h hs hc hl hp hv hab (f a r) 1
  rw [<-he] at back
  have nb:=hf b (pX a b r)
  have na:=hf a r
  exact fE h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (fE h hs hc hl hp hab _ _ _ _)
      front (tC nb) na (tC back))
theorem gK (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v):
    ∃ (sign:Bool) (r:Color->Rank3),
      [r 0,r 1,r 2,r 3,r 4]∈lF sign∧
      ∀a x,yH R (p a x 0) (p a (act sign (r a) x) 1):=by
  obtain ⟨f,hf⟩:=jP h hs hc hl hp hv
  obtain ⟨sign,r,shape,Jl⟩:=
    aO.aD.tB f (gJ h hs hc hl hp hf)
      (cC h hs hc hl hp hv hf)
  refine ⟨sign,r,Jl, ?_⟩
  intro a x
  rw [<-shape a x]
  exact hf a x
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
abbrev tD:=Color->Rank3->Sheet
def qE (c:Chart) (v:nN):tD:=
  fun a r=>v (qA c a r) (nQ c a r)
def wM (w:tD) (a b:Color) (r:Rank3):Sheet:=
  let s:=pX a b r
  if pY a r=pY b s then 0
  else if pY a r=nO b s then w b s
  else if nO a r=pY b s then w a r
  else w a r+w b s
def route (w:tD) (a b d:Color) (r:Rank3):Sheet:=
  wM w a b r+wM w b d (pX a b r)+
  wM w d a (pX b d (pX a b r))
def wN (a b d:Color) (r s:Rank3):Prop:=
  a≠b∧b≠d∧a≠d∧pX d a (pX b d (pX a b r))=s
def qF (R:sV) (p:wK) (a:Color) (r s:Rank3):Prop:=
  ∃i j,yH R (p a r i) (p a s j)
def tE (w:tD) (a:Color) (r s:Rank3):Prop:=
  ∀b d u t,wN a b d r s->wN a u t r s->
    route w a b d r=route w a u t r
variable {R:sV} {S:nK} {l:nM} {v:nN}
    {c:Chart} {p:wK} {a b d:Color} {r s:Rank3}
theorem qG: ∀i j:Sheet,i+j+j=i:=by decide
theorem jQ (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hab:a≠b) (r:Rank3) (i:Sheet):
    yH R (p a r i) (p b (pX a b r) (i+wM (qE c v) a b r)):=by
  refine ⟨fE h hs hc hl hp hab _ _ _ _, ?_⟩
  let s:=pX a b r
  let j:=i+wM (qE c v) a b r
  change∃z,R (p a r i) z=true∧R (p b s j) z=true
  have hj:j=i+ (if pY a r=pY b s then 0
      else if pY a r=nO b s then qE c v b s
      else if nO a r=pY b s then qE c v a r
      else qE c v a r+qE c v b s):=rfl
  have x:=hp a r i
  have y:=hp b s j
  change R (p a r i) (l (qA c a r) i)=true∧
    R (p a r i) (l (nQ c a r) (i+qE c v a r))=true at x
  change R (p b s j) (l (qA c b s) j)=true∧
    R (p b s j) (l (nQ c b s) (j+qE c v b s))=true at y
  obtain ⟨xa,xb⟩:=x
  obtain ⟨ya,yb⟩:=y
  unfold qA at xa ya
  unfold nQ at xb yb
  by_cases e1:pY a r=pY b s
  · have eq:i=j:=by
      rw [hj,if_pos e1,add_zero]
    rw [e1] at xa
    exact ⟨_,xa,by rw [eq];exact ya⟩
  by_cases e2:pY a r=nO b s
  · have eq:i=j+qE c v b s:=by
      rw [hj,if_neg e1,if_pos e2,qG]
    rw [e2] at xa
    exact ⟨_,xa,by rw [eq];exact yb⟩
  by_cases e3:nO a r=pY b s
  · have eq:i+qE c v a r=j:=by
      rw [hj,if_neg e1,if_neg e2,if_pos e3]
    rw [e3] at xb
    exact ⟨_,xb,by rw [eq];exact ya⟩
  have e4:nO a r=nO b s:=
    (((cU a b hab r).resolve_left e1).resolve_left e2).resolve_left e3
  have eq:i+qE c v a r=j+qE c v b s:=by
    rw [hj,if_neg e1,if_neg e2,if_neg e3,<-add_assoc,qG]
  rw [e4] at xb
  exact ⟨_,xb,by rw [eq];exact yb⟩
theorem gM (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (land:wN a b d r s) (i:Sheet):
    ¬yH R (p a r i) (p a s (i+route (qE c v) a b d r)):=by
  intro he
  obtain ⟨hab,hbd,had,Io⟩:=land
  let w:=qE c v
  let x:=pX a b r
  let y:=pX b d x
  let j:=i+wM w a b r
  let k:=j+wM w b d x
  have e1:=jQ h hs hc hl hp hab r i
  have e2:=jQ h hs hc hl hp hbd x j
  have e3:=jQ h hs hc hl hp had.symm y k
  have stop:pX d a y=s:=Io
  have shift:k+wM w d a y=i+route w a b d r:=by
    dsimp only [k,j,route,y,x]
    simp only [add_assoc]
  change yH R (p d y k) (p a (pX d a y) (k+wM w d a y)) at e3
  rw [stop,shift] at e3
  exact fE h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (fE h hs hc hl hp had _ _ _ _) e1 (tC e2) he e3)
theorem iB (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hm:qF R p a r s):tE (qE c v) a r s:=by
  obtain ⟨i,j,he⟩:=hm
  have miss (b d:Color) (ht:wN a b d r s):
      j≠i+route (qE c v) a b d r:=by
    intro eq
    apply gM h hs hc hl hp ht i
    rw [<-eq]
    exact he
  have aux: ∀i j x y:Sheet,j≠i+x->j≠i+y->x=y:=by decide
  intro b d u t one two
  exact aux i j _ _ (miss b d one) (miss u t two)
def nS (w:tD) (a:Color) (r:Rank3):Prop:=
  ∀s,r≠s-> ¬tE w a r s
theorem lK (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (Aa:nS (qE c v) a r) (i:Sheet):
    yH R (p a r i) (p a r (i+1)):=by
  obtain ⟨y, ⟨hy,he⟩,_⟩:=lH h (eJ h hs hc hl hp a r i)
  rw [<-eK h hs hc hl hp a] at hy
  obtain ⟨⟨s,j⟩,_,eq⟩:=mem_image.mp hy
  change p a s j=y at eq
  subst y
  have hrs:r=s:=by
    by_contra ne
    exact Aa s ne (iB h hs hc hl hp ⟨i,j,he⟩)
  subst s
  have ne:i≠j:=by
    intro eq
    subst j
    exact he.1 rfl
  have aux: ∀i j:Sheet,i≠j->j=i+1:=by decide
  rw [<-aux i j ne]
  exact he
theorem cW (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hab:a≠b) (x:nS (qE c v) a r)
    (y:nS (qE c v) b (pX a b r)):False:=by
  have front:=jQ h hs hc hl hp hab r 0
  have back:=jQ h hs hc hl hp hab r 1
  rw [zero_add] at front
  rw [add_comm (1:Sheet)] at back
  have mate1:=lK h hs hc hl hp x 0
  rw [zero_add] at mate1
  have mate2:=lK h hs hc hl hp y (wM (qE c v) a b r)
  exact fE h hs hc hl hp hab.symm _ _ _ _
    (h.sq _ _ _ _ (fE h hs hc hl hp hab _ _ _ _)
      front (tC mate2) mate1 (tC back))
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
def tF (w:tD):Prop:=
  w 0 0=0∧w 0 1=0∧w 0 2=0∧
  w 1 0=0∧w 1 1=0∧w 1 2=0∧
  w 2 0=0∧w 3 0=0∧w 4 0=0
def qH (w:tD) (P:Finset Color):Sheet:=
  if P= {3,4} then w 2 0 else
  if P= {2,4} then w 3 0 else
  if P= {2,3} then w 4 0 else
  if P= {1,2} then w 0 0+w 2 0 else
  if P= {1,3} then w 0 1+w 3 0 else
  if P= {1,4} then w 0 2+w 4 0 else
  if P= {0,2} then w 1 0+w 2 0 else
  if P= {0,4} then w 1 1+w 4 0 else
  if P= {0,3} then w 1 2+w 3 0 else
  0
def qI (w:tD):tD:=
  fun a r=>w a r+qH w (pY a r)+qH w (nO a r)
theorem gN (w:tD):tF (qI w):=by
  have one: ∀x y:Sheet,x+ (x+y)+y=0:=by decide
  have two: ∀x:Sheet,x+0+x=0:=by decide
  exact ⟨one (w 0 0) (w 2 0),one (w 0 1) (w 3 0),one (w 0 2) (w 4 0),
    one (w 1 0) (w 2 0),one (w 1 1) (w 4 0),one (w 1 2) (w 3 0),
    two (w 2 0),two (w 3 0),two (w 4 0)⟩
def pull (c:Chart) (P:nK):Finset Color:=
  univ.filter (fun a=>c a∈P)
theorem tG (c:Chart) (P:Finset Color):pull c (P.map c)=P:=by
  ext i
  simp [pull]
variable {R:sV} {S:nK} {l:nM} {v:nN}
theorem cD (c:Chart) (hl:sZ R S l) (hv:tA R S l v):
    ∃l' v',sZ R S l'∧tA R S l' v'∧tF (qE c v'):=by
  let t:=fun P:nK=>qH (qE c v) (pull c P)
  let l':nM:=fun P i=>l P (i+t P)
  let v':nN:=fun P Q=>v P Q+t P+t Q
  refine ⟨l',v', ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨hinj,Ip⟩:=hl P hP
    refine ⟨fun _ _ he=>add_right_cancel (hinj he), ?_⟩
    intro z
    rw [Ip]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+t P,by simp only [l',qG]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i+t P,rfl⟩
  · have aux: ∀i j x y z:Sheet,j+y=i+x+z↔j=i+ (z+x+y):=by
      decide
    intro P Q ha i j
    exact (hv P Q ha (i+t P) (j+t Q)).trans (aux i j _ _ _)
  · have eq:qE c v'=qI (qE c v):=by
      funext a r
      simp only [qE,v',t,qA,nQ,tG,qI]
    rw [eq]
    exact gN _
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
abbrev tH (a b c d:Sheet):Prop:=a=b∧a=c∧a=d
abbrev open0 (w:tD):Prop:=
  tH (route w 0 1 4 0) (route w 0 2 3 0) (route w 0 3 2 0) (route w 0 4 1 0)∨
  tH (route w 0 1 3 0) (route w 0 2 4 0) (route w 0 3 1 0) (route w 0 4 2 0)
local instance decOpen0 (w:tD):Decidable (open0 w):=by
  unfold open0 tH
  infer_instance
theorem tI (w:tD) (hn: ¬open0 w):nS w 0 0:=by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 4 3 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 4 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 1 3 2 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 3 3 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 3 4 2 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev open3 (w:tD):Prop:=
  tH (route w 1 0 3 0) (route w 1 2 4 0) (route w 1 3 0 0) (route w 1 4 2 0)∨
  tH (route w 1 0 4 0) (route w 1 2 3 0) (route w 1 3 2 0) (route w 1 4 0 0)
local instance decOpen3 (w:tD):Decidable (open3 w):=by
  unfold open3 tH
  infer_instance
theorem tJ (w:tD) (hn: ¬open3 w):nS w 1 0:=by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 3 2 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 3 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 4 2 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 2 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 3 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 4 0 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev open7 (w:tD):Prop:=
  tH (route w 2 0 4 1) (route w 2 1 3 1) (route w 2 3 1 1) (route w 2 4 0 1)∨
  tH (route w 2 0 1 1) (route w 2 1 0 1) (route w 2 3 4 1) (route w 2 4 3 1)
local instance decOpen7 (w:tD):Decidable (open7 w):=by
  unfold open7 tH
  infer_instance
theorem tK (w:tD) (hn: ¬open7 w):nS w 2 1:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 3 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 4 0 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 3 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 4 3 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev yN (w:tD):Prop:=
  tH (route w 3 0 4 2) (route w 3 1 2 2) (route w 3 2 1 2) (route w 3 4 0 2)∨
  tH (route w 3 0 1 2) (route w 3 1 0 2) (route w 3 2 4 2) (route w 3 4 2 2)
local instance decOpen11 (w:tD):Decidable (yN w):=by
  unfold yN tH
  infer_instance
theorem qJ (w:tD) (hn: ¬yN w):nS w 3 2:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 2 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 4 0 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 2 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 4 2 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
abbrev open8 (w:tD):Prop:=
  tH (route w 2 0 3 2) (route w 2 1 4 2) (route w 2 3 0 2) (route w 2 4 1 2)∨
  tH (route w 2 0 1 2) (route w 2 1 0 2) (route w 2 3 4 2) (route w 2 4 3 2)
local instance decOpen8 (w:tD):Decidable (open8 w):=by
  unfold open8 tH
  infer_instance
theorem tL (w:tD) (hn: ¬open8 w):nS w 2 2:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 3 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 3 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 4 3 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
abbrev yO (w:tD):Prop:=
  tH (route w 3 0 2 1) (route w 3 1 4 1) (route w 3 2 0 1) (route w 3 4 1 1)∨
  tH (route w 3 0 1 1) (route w 3 1 0 1) (route w 3 2 4 1) (route w 3 4 2 1)
local instance decOpen10 (w:tD):Decidable (yO w):=by
  unfold yO tH
  infer_instance
theorem qK (w:tD) (hn: ¬yO w):nS w 3 1:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 2 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 2 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 4 2 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev open1 (w:tD):Prop:=
  tH (route w 0 1 4 1) (route w 0 2 3 1) (route w 0 3 2 1) (route w 0 4 1 1)∨
  tH (route w 0 1 2 1) (route w 0 2 1 1) (route w 0 3 4 1) (route w 0 4 3 1)
local instance decOpen1 (w:tD):Decidable (open1 w):=by
  unfold open1 tH
  infer_instance
theorem tM (w:tD) (hn: ¬open1 w):nS w 0 1:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 4 3 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 4 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 1 2 2 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 2 3 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 1 2 4 3 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev open9 (w:tD):Prop:=
  tH (route w 3 0 2 0) (route w 3 1 4 0) (route w 3 2 0 0) (route w 3 4 1 0)∨
  tH (route w 3 0 4 0) (route w 3 1 2 0) (route w 3 2 1 0) (route w 3 4 0 0)
local instance decOpen9 (w:tD):Decidable (open9 w):=by
  unfold open9 tH
  infer_instance
theorem tN (w:tD) (hn: ¬open9 w):nS w 3 0:=by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 2 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 1 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 2 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 4 0 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev yP (w:tD):Prop:=
  tH (route w 4 0 3 1) (route w 4 1 2 1) (route w 4 2 1 1) (route w 4 3 0 1)∨
  tH (route w 4 0 1 1) (route w 4 1 0 1) (route w 4 2 3 1) (route w 4 3 2 1)
local instance decOpen13 (w:tD):Decidable (yP w):=by
  unfold yP tH
  infer_instance
theorem qL (w:tD) (hn: ¬yP w):nS w 4 1:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 2 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 2 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 3 0 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 2 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 3 2 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev yQ (w:tD):Prop:=
  tH (route w 4 0 2 2) (route w 4 1 3 2) (route w 4 2 0 2) (route w 4 3 1 2)∨
  tH (route w 4 0 1 2) (route w 4 1 0 2) (route w 4 2 3 2) (route w 4 3 2 2)
local instance decOpen14 (w:tD):Decidable (yQ w):=by
  unfold yQ tH
  infer_instance
theorem qM (w:tD) (hn: ¬yQ w):nS w 4 2:=by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 2 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 2 3 1 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 2 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 1 3 2 (by unfold wN;decide) (by unfold wN;decide)⟩
  · exact ne rfl
abbrev open6 (w:tD):Prop:=
  tH (route w 2 0 4 0) (route w 2 1 3 0) (route w 2 3 1 0) (route w 2 4 0 0)∨
  tH (route w 2 0 3 0) (route w 2 1 4 0) (route w 2 3 0 0) (route w 2 4 1 0)
local instance decOpen6 (w:tD):Decidable (open6 w):=by
  unfold open6 tH
  infer_instance
theorem tO (w:tD) (hn: ¬open6 w):nS w 2 0:=by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 3 1 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 4 4 0 (by unfold wN;decide) (by unfold wN;decide)⟩
  · apply hn
    right
    exact ⟨hc 0 3 1 4 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 3 0 (by unfold wN;decide) (by unfold wN;decide),
      hc 0 3 4 1 (by unfold wN;decide) (by unfold wN;decide)⟩
abbrev tests (w:tD):Prop:=
  (open0 w∨open3 w)∧
  (open7 w∨yN w)∧
  (open8 w∨yO w)∧
  (open1 w∨open9 w)∧
  (open8 w∨yP w)∧
  (open7 w∨yQ w)∧
  (open6 w∨open9 w)
local instance decTests (w:tD):Decidable (tests w):=by
  unfold tests
  infer_instance
def qN (a b c d e f:Sheet):tD:=
  ![![0,0,0], ![0,0,0], ![0,a,b], ![0,c,d], ![0,e,f]]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem tP: ∀a b c d e f:Sheet,tests (qN a b c d e f)->
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0:=by
  decide+kernel
theorem iC (w:tD) (hz:tF w) (ht:tests w):
    ∀a r,w a r=0:=by
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z9,z12⟩:=hz
  have eq:w=qN (w 2 1) (w 2 2) (w 3 1) (w 3 2) (w 4 1) (w 4 2):=by
    funext a r
    fin_cases a<;> fin_cases r
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · rfl
    · rfl
    · exact z9
    · rfl
    · rfl
    · exact z12
    · rfl
    · rfl
  rw [eq] at ht
  obtain ⟨z7,z8,z10,z11,z13,z14⟩:=tP _ _ _ _ _ _ ht
  intro a r
  fin_cases a<;> fin_cases r
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14
variable {R:sV} {S:nK} {l:nM} {v:nN}
    {c:Chart} {p:wK}
theorem lL (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p):
    tests (qE c v):=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=0) (b:=1) (r:=0) h hs hc hl hp (by decide)
      (tI _ he.1) (tJ _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=2) (b:=3) (r:=1) h hs hc hl hp (by decide)
      (tK _ he.1) (qJ _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=2) (b:=3) (r:=2) h hs hc hl hp (by decide)
      (tL _ he.1) (qK _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=0) (b:=3) (r:=1) h hs hc hl hp (by decide)
      (tM _ he.1) (tN _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=2) (b:=4) (r:=2) h hs hc hl hp (by decide)
      (tL _ he.1) (qL _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=2) (b:=4) (r:=1) h hs hc hl hp (by decide)
      (tK _ he.1) (qM _ he.2)
  · by_contra hn
    have he:=not_or.mp hn
    exact cW (a:=2) (b:=3) (r:=0) h hs hc hl hp (by decide)
      (tO _ he.1) (tN _ he.2)
theorem lM (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S):
    ∃l v p,sZ R S l∧lI R c l v p∧wL c v:=by
  obtain ⟨l,hl⟩:=fA h hs
  obtain ⟨v,hv⟩:=fB h hs hl
  obtain ⟨m,u,hm,hu,hz⟩:=cD c hl hv
  obtain ⟨p,hp⟩:=cV h hc hu
  exact ⟨m,u,p,hm,hp,iC _ hz (lL h hs hc hm hp)⟩
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
abbrev qO:=Color⊕ (Color×Rank3×Sheet)
abbrev tQ:= (Fin 10×Sheet)⊕ (Color×Rank3)
abbrev wO:=Color->Rank3->sU
abbrev wP:=Color->Rank3->Rank3
def tR:Fin 10->Finset Color:=
  ![{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}]
theorem iD: ∀k, (tR k).card=2:=by decide+kernel
theorem jR: ∀k m,tR k=tR m->k=m:=by decide+kernel
def lN (c:Chart) (p:wK):qO->sU
  | .inl a=>c a
  | .inr (a,r,i)=>p a r i
def nV (c:Chart) (l:nM) (z:wO):tQ->sU
  | .inl (k,i)=>l ((tR k).map c) i
  | .inr (a,r)=>z a r
def Stars (R:sV) (c:Chart) (p:wK) (f:wP) (z:wO):Prop:=
  ∀a r,R (c a) (z a r)=true∧R (p a r 0) (z a r)=true∧
    R (p a (f a r) 1) (z a r)=true
variable {R:sV} {S:nK} {l:nM} {v:nN}
    {c:Chart} {p:wK} {f:wP} {z:wO}
theorem fG (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p):
    Function.Injective (lN c p):=by
  have diff (a b:Color) (r:Rank3) (i:Sheet):c a≠p b r i:=by
    intro eq
    exact eG hs (qB hc b) (eJ h hs hc hl hp b r i)
      (eq▸qB hc a)
  rintro (a | ⟨a,r,i⟩) (b | ⟨b,s,j⟩) eq
  · exact congrArg Sum.inl (c.injective eq)
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · have ab:a=b:=by
      by_contra ne
      exact fE h hs hc hl hp ne r s i j eq
    subst b
    have e: (r,i)= (s,j):=bQ h hs hc hl hp a
      (a₁:= (r,i)) (a₂:= (s,j)) eq
    cases e
    rfl
theorem jS (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hf:Mated R p f): ∃z,Stars R c p f z:=by
  have ex (a:Color) (r:Rank3): ∃w,R (c a) w=true∧
      R (p a r 0) w=true∧R (p a (f a r) 1) w=true:=by
    obtain ⟨hx,u,hcu,hxu⟩:= (mem_filter.mp (eJ h hs hc hl hp a r 0)).2
    obtain ⟨hy,t,hct,hyt⟩:= (mem_filter.mp (eJ h hs hc hl hp a (f a r) 1)).2
    obtain ⟨ne,w,hxw,hyw⟩:=hf a r
    have eq:w=t:=by
      by_contra neq
      exact h.no_6cycle ne hx.symm hy.symm neq hxw hyw hyt hct hcu hxu
    exact ⟨w,eq.symm▸hct,hxw,hyw⟩
  choose z hz using ex
  exact ⟨z,hz⟩
theorem tS (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v) (hz:Stars R c p f z)
    {a b:Color} {r s:Rank3} (he:z a r=z b s): (a,r)= (b,s):=by
  have ab:a=b:=by
    by_contra ne
    have e1:z a r∈yK R (c a):=mem_filter.mpr ⟨mem_univ _, (hz a r).1⟩
    have e2:z b s∈yK R (c b):=mem_filter.mpr ⟨mem_univ _, (hz b s).1⟩
    rw [he] at e1
    exact Finset.disjoint_left.mp (bB hs (qB hc a)
      (qB hc b) (c.injective.ne ne)) e1 e2
  subst b
  have rs:r=s:=by
    by_contra ne
    have neq:p a r 0≠p a s 0:=by
      intro eq
      have pair: (r, (0:Sheet))= (s, (0:Sheet)):=
        bQ h hs hc hl hp a (a₁:= (r,0)) (a₂:= (s,0)) eq
      exact ne (congrArg Prod.fst pair)
    apply bR h hs hc hl hp hv a r s 0
    exact ⟨neq,z a r, (hz a r).2.1,by rw [he];exact (hz a s).2.1⟩
  rw [rs]
theorem gO (h:sA 35 R) (hs:Five R S)
    (hc:univ.map c=S) (hl:sZ R S l) (hp:lI R c l v p)
    (hv:wL c v) (hz:Stars R c p f z):
    Function.Injective (nV c l z):=by
  have ok (k:Fin 10):wJ S ((tR k).map c):=
    ⟨qC hc _,by rw [card_map,iD]⟩
  have diff (k:Fin 10) (i:Sheet) (a:Color) (r:Rank3):
      l ((tR k).map c) i≠z a r:=by
    intro eq
    exact bE (qB hc a) (cB hl (ok k) i)
      (by rw [eq];exact (hz a r).1)
  rintro (⟨k,i⟩ | ⟨a,r⟩) (⟨m,j⟩ | ⟨b,s⟩) eq
  · change l ((tR k).map c) i=l ((tR m).map c) j at eq
    have lab:=hV hl (ok k) i
    rw [eq,hV hl (ok m) j] at lab
    have km:=jR m k (qD lab)
    subst m
    have ij:= (hl _ (ok k)).1 eq
    rw [ij]
  · exact (diff _ _ _ _ eq).elim
  · exact (diff _ _ _ _ eq.symm).elim
  · exact congrArg Sum.inr (tS (a:=a) (b:=b) (r:=r) (s:=s) h hs hc hl hp hv hz eq)
def wQ (f:wP):qO->tQ->Bool
  | .inl _, .inl _=>false
  | .inl a, .inr (b,_)=>decide (a=b)
  | .inr (a,r,i), .inl (k,j)=>
    decide (i=j∧ (tR k=pY a r∨tR k=nO a r))
  | .inr (a,r,i), .inr (b,s)=>
    decide (a=b∧ ((r=s∧i=0)∨ (r=f b s∧i=1)))
theorem nX (hp:lI R c l v p) (hv:wL c v)
    (hz:Stars R c p f z) (x:qO) (y:tQ)
    (he:wQ f x y=true):R (lN c p x) (nV c l z y)=true:=by
  rcases x with a | ⟨a,r,i⟩<;> rcases y with ⟨k,j⟩ | ⟨b,s⟩
  · exact Bool.false_ne_true he|>.elim
  · have eq:a=b:=of_decide_eq_true he
    subst b
    exact (hz a s).1
  · have eq:i=j∧ (tR k=pY a r∨tR k=nO a r):=
      of_decide_eq_true he
    change R (p a r i) (l ((tR k).map c) j)=true
    rcases eq with ⟨rfl,e | e⟩
    · rw [e]
      exact (fF hp hv a r i).1
    · rw [e]
      exact (fF hp hv a r i).2
  · have eq:a=b∧ ((r=s∧i=0)∨ (r=f b s∧i=1)):=of_decide_eq_true he
    rcases eq with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (hz a r).2.1
    · exact (hz a s).2.2
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
def nY:Fin 3->Vector sU 35:=
  ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
    #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
    #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]
def nZ:Fin 3->Vector sU 35:=
  ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
    #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
    #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]
abbrev qP (f:wP) (t:Fin 3)
    (P:Vector qO 35) (L:Vector tQ 35):Prop:=
  (∀x y,P.get x=P.get y->x=y)∧
  (∀x y,L.get x=L.get y->x=y)∧
  ∀x,wQ f (P.get x) (L.get x)=true∧
    wQ f (P.get x) (L.get ((nY t).get x))=true∧
    wQ f (P.get x) (L.get ((nZ t).get x))=true
def wR (f:wP):Prop:=
  ∃t P L,qP f t P L
def oA (sign:Bool) (u:Color->Rank3):wP:=
  fun a x=>act sign (u a) x
private abbrev tT (a:Color):qO:= .inl a
private abbrev yR (a:Color) (r:Rank3) (i:Sheet):qO:= .inr (a,r,i)
private abbrev wS (k:Fin 10) (i:Sheet):tQ:= .inl (k,i)
private abbrev yS (a:Color) (r:Rank3):tQ:= .inr (a,r)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cX:wR (oA true ![0,1,1,0,1]):=by
  refine ⟨2,
    #v[yR 0 0 0,yR 1 0 0,yR 2 0 0,tT 0,yR 0 0 1,yR 4 2 0,yR 3 1 0,
       yR 3 2 0,yR 4 1 0,tT 1,yR 1 2 1,yR 4 0 0,yR 3 0 0,tT 2,
       yR 2 2 1,yR 0 2 0,yR 0 1 1,yR 0 1 0,yR 0 2 1,yR 3 1 1,yR 4 2 1,
       yR 1 0 1,yR 2 0 1,yR 2 1 0,yR 1 2 0,tT 4,yR 4 0 1,yR 1 1 0,
       yR 2 2 0,tT 3,yR 3 2 1,yR 1 1 1,yR 3 0 1,yR 2 1 1,yR 4 1 1],
    #v[yS 0 0,wS 9 0,wS 0 0,yS 0 2,wS 4 1,yS 4 2,wS 4 0,
       yS 3 2,wS 1 0,yS 1 2,yS 1 0,wS 7 0,yS 3 0,yS 2 0,
       wS 5 1,wS 6 0,wS 8 1,yS 0 1,wS 6 1,wS 3 1,wS 2 1,
       wS 9 1,yS 2 2,wS 2 0,wS 8 0,yS 4 0,wS 7 1,wS 3 0,
       wS 5 0,yS 3 1,wS 1 1,yS 1 1,wS 0 1,yS 2 1,yS 4 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cY:wR (oA true ![0,2,2,2,0]):=by
  refine ⟨2,
    #v[yR 0 0 0,yR 1 0 0,yR 2 0 0,tT 0,yR 0 0 1,yR 3 1 0,yR 4 2 0,
       yR 4 1 0,yR 3 2 0,tT 1,yR 1 1 1,yR 3 0 0,yR 4 0 0,tT 2,
       yR 2 1 1,yR 0 1 0,yR 0 2 1,yR 0 2 0,yR 0 1 1,yR 4 2 1,yR 3 1 1,
       yR 1 0 1,yR 2 0 1,yR 2 2 0,yR 1 1 0,tT 3,yR 3 0 1,yR 1 2 0,
       yR 2 1 0,tT 4,yR 4 1 1,yR 1 2 1,yR 4 0 1,yR 2 2 1,yR 3 2 1],
    #v[yS 0 0,wS 9 0,wS 0 0,yS 0 1,wS 4 1,yS 3 1,wS 4 0,
       yS 4 1,wS 1 0,yS 1 1,yS 1 0,wS 8 0,yS 4 0,yS 2 0,
       wS 6 1,wS 5 0,wS 7 1,yS 0 2,wS 5 1,wS 2 1,wS 3 1,
       wS 9 1,yS 2 1,wS 3 0,wS 7 0,yS 3 0,wS 8 1,wS 2 0,
       wS 6 0,yS 4 2,wS 1 1,yS 1 2,wS 0 1,yS 2 2,yS 3 2], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cZ:wR (oA true ![2,0,2,0,2]):=by
  refine ⟨2,
    #v[yR 0 2 0,yR 1 1 0,yR 4 0 0,tT 0,yR 0 2 1,yR 2 1 0,yR 3 2 0,
       yR 3 1 0,yR 2 2 0,tT 1,yR 1 2 1,yR 2 0 0,yR 3 0 0,tT 4,
       yR 4 1 1,yR 0 0 0,yR 0 1 1,yR 0 1 0,yR 0 0 1,yR 3 2 1,yR 2 1 1,
       yR 1 1 1,yR 4 0 1,yR 4 2 0,yR 1 2 0,tT 2,yR 2 0 1,yR 1 0 0,
       yR 4 1 0,tT 3,yR 3 1 1,yR 1 0 1,yR 3 0 1,yR 4 2 1,yR 2 2 1],
    #v[yS 0 2,wS 7 0,wS 0 0,yS 0 0,wS 6 1,yS 2 1,wS 6 0,
       yS 3 1,wS 3 0,yS 1 2,yS 1 1,wS 9 0,yS 3 0,yS 4 0,
       wS 5 1,wS 4 0,wS 8 1,yS 0 1,wS 4 1,wS 1 1,wS 2 1,
       wS 7 1,yS 4 1,wS 2 0,wS 8 0,yS 2 0,wS 9 1,wS 1 0,
       wS 5 0,yS 3 2,wS 3 1,yS 1 0,wS 0 1,yS 4 2,yS 2 2], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dA:wR (oA true ![2,2,0,1,1]):=by
  refine ⟨2,
    #v[yR 0 2 0,yR 1 1 0,yR 4 0 0,tT 0,yR 0 2 1,yR 3 2 0,yR 2 1 0,
       yR 2 2 0,yR 3 1 0,tT 1,yR 1 0 1,yR 3 0 0,yR 2 0 0,tT 4,
       yR 4 2 1,yR 0 1 0,yR 0 0 1,yR 0 0 0,yR 0 1 1,yR 2 1 1,yR 3 2 1,
       yR 1 1 1,yR 4 0 1,yR 4 1 0,yR 1 0 0,tT 3,yR 3 0 1,yR 1 2 0,
       yR 4 2 0,tT 2,yR 2 2 1,yR 1 2 1,yR 2 0 1,yR 4 1 1,yR 3 1 1],
    #v[yS 0 2,wS 7 0,wS 0 0,yS 0 1,wS 6 1,yS 3 2,wS 6 0,
       yS 2 2,wS 3 0,yS 1 0,yS 1 1,wS 8 0,yS 2 0,yS 4 0,
       wS 4 1,wS 5 0,wS 9 1,yS 0 0,wS 5 1,wS 2 1,wS 1 1,
       wS 7 1,yS 4 2,wS 1 0,wS 9 0,yS 3 0,wS 8 1,wS 2 0,
       wS 4 0,yS 2 1,wS 3 1,yS 1 2,wS 0 1,yS 4 1,yS 3 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dB:wR (oA true ![1,0,1,1,0]):=by
  refine ⟨2,
    #v[yR 0 1 0,yR 1 2 0,yR 3 0 0,tT 0,yR 0 1 1,yR 2 2 0,yR 4 1 0,
       yR 4 2 0,yR 2 1 0,tT 1,yR 1 1 1,yR 2 0 0,yR 4 0 0,tT 3,
       yR 3 2 1,yR 0 0 0,yR 0 2 1,yR 0 2 0,yR 0 0 1,yR 4 1 1,yR 2 2 1,
       yR 1 2 1,yR 3 0 1,yR 3 1 0,yR 1 1 0,tT 2,yR 2 0 1,yR 1 0 0,
       yR 3 2 0,tT 4,yR 4 2 1,yR 1 0 1,yR 4 0 1,yR 3 1 1,yR 2 1 1],
    #v[yS 0 1,wS 8 0,wS 0 0,yS 0 0,wS 5 1,yS 2 2,wS 5 0,
       yS 4 2,wS 2 0,yS 1 1,yS 1 2,wS 9 0,yS 4 0,yS 3 0,
       wS 6 1,wS 4 0,wS 7 1,yS 0 2,wS 4 1,wS 1 1,wS 3 1,
       wS 8 1,yS 3 2,wS 3 0,wS 7 0,yS 2 0,wS 9 1,wS 1 0,
       wS 6 0,yS 4 1,wS 2 1,yS 1 0,wS 0 1,yS 3 1,yS 2 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dC:wR (oA true ![1,1,0,2,2]):=by
  refine ⟨2,
    #v[yR 0 1 0,yR 1 2 0,yR 3 0 0,tT 0,yR 0 1 1,yR 4 1 0,yR 2 2 0,
       yR 2 1 0,yR 4 2 0,tT 1,yR 1 0 1,yR 4 0 0,yR 2 0 0,tT 3,
       yR 3 1 1,yR 0 2 0,yR 0 0 1,yR 0 0 0,yR 0 2 1,yR 2 2 1,yR 4 1 1,
       yR 1 2 1,yR 3 0 1,yR 3 2 0,yR 1 0 0,tT 4,yR 4 0 1,yR 1 1 0,
       yR 3 1 0,tT 2,yR 2 1 1,yR 1 1 1,yR 2 0 1,yR 3 2 1,yR 4 2 1],
    #v[yS 0 1,wS 8 0,wS 0 0,yS 0 2,wS 5 1,yS 4 1,wS 5 0,
       yS 2 1,wS 2 0,yS 1 0,yS 1 2,wS 7 0,yS 2 0,yS 3 0,
       wS 4 1,wS 6 0,wS 9 1,yS 0 0,wS 6 1,wS 3 1,wS 1 1,
       wS 8 1,yS 3 1,wS 1 0,wS 9 0,yS 4 0,wS 7 1,wS 3 0,
       wS 4 0,yS 2 2,wS 2 1,yS 1 1,wS 0 1,yS 3 2,yS 4 2], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cE:wR (oA false ![0,2,2,2,2]):=by
  refine ⟨1,
    #v[yR 1 1 1,yR 2 2 1,yR 3 1 1,tT 1,yR 1 2 0,yR 4 0 1,yR 0 2 1,
       yR 0 1 1,yR 4 1 1,tT 2,yR 2 0 0,yR 4 2 1,yR 0 0 1,tT 3,
       yR 3 2 0,yR 1 2 1,yR 1 0 0,yR 1 0 1,yR 1 1 0,yR 4 2 0,yR 2 1 0,
       yR 0 1 0,yR 3 0 0,yR 3 0 1,yR 2 0 1,yR 4 1 0,tT 4,yR 2 1 1,
       yR 3 2 1,tT 0,yR 0 2 0,yR 2 2 0,yR 0 0 0,yR 3 1 0,yR 4 0 0],
    #v[yS 1 2,wS 3 1,yS 3 2,yS 1 0,wS 2 0,wS 0 1,wS 7 1,
       wS 5 1,wS 1 1,yS 2 2,yS 2 0,yS 4 0,wS 4 1,yS 3 1,
       wS 6 0,wS 2 1,wS 9 0,yS 1 1,wS 7 0,yS 4 2,yS 2 1,
       wS 5 0,wS 8 0,wS 8 1,wS 9 1,wS 1 0,yS 4 1,wS 6 1,
       yS 3 0,yS 0 1,yS 0 2,wS 3 0,yS 0 0,wS 4 0,wS 0 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cF:wR (oA false ![0,1,1,1,1]):=by
  refine ⟨1,
    #v[yR 1 1 0,yR 2 2 0,yR 3 1 0,tT 1,yR 1 2 1,yR 4 0 0,yR 0 2 0,
       yR 0 1 0,yR 4 1 0,tT 2,yR 2 0 1,yR 4 2 0,yR 0 0 0,tT 3,
       yR 3 2 1,yR 1 2 0,yR 1 0 1,yR 1 0 0,yR 1 1 1,yR 4 2 1,yR 2 1 1,
       yR 0 1 1,yR 3 0 1,yR 3 0 0,yR 2 0 0,yR 4 1 1,tT 4,yR 2 1 0,
       yR 3 2 0,tT 0,yR 0 2 1,yR 2 2 1,yR 0 0 1,yR 3 1 1,yR 4 0 1],
    #v[yS 1 1,wS 3 0,yS 3 1,yS 1 2,wS 2 1,wS 0 0,wS 7 0,
       wS 5 0,wS 1 0,yS 2 1,yS 2 2,yS 4 2,wS 4 0,yS 3 0,
       wS 6 1,wS 2 0,wS 9 1,yS 1 0,wS 7 1,yS 4 1,yS 2 0,
       wS 5 1,wS 8 1,wS 8 0,wS 9 0,wS 1 1,yS 4 0,wS 6 0,
       yS 3 2,yS 0 1,yS 0 2,wS 3 1,yS 0 0,wS 4 1,wS 0 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cG:wR (oA false ![1,0,1,1,1]):=by
  refine ⟨1,
    #v[yR 0 2 1,yR 2 1 1,yR 3 2 1,tT 0,yR 0 1 0,yR 4 0 1,yR 1 1 1,
       yR 1 2 1,yR 4 2 1,tT 2,yR 2 0 0,yR 4 1 1,yR 1 0 1,tT 3,
       yR 3 1 0,yR 0 1 1,yR 0 0 0,yR 0 0 1,yR 0 2 0,yR 4 1 0,yR 2 2 0,
       yR 1 2 0,yR 3 0 0,yR 3 0 1,yR 2 0 1,yR 4 2 0,tT 4,yR 2 2 1,
       yR 3 1 1,tT 1,yR 1 1 0,yR 2 1 0,yR 1 0 0,yR 3 2 0,yR 4 0 0],
    #v[yS 0 1,wS 6 1,yS 3 1,yS 0 0,wS 5 0,wS 0 1,wS 7 1,
       wS 2 1,wS 4 1,yS 2 1,yS 2 0,yS 4 0,wS 1 1,yS 3 2,
       wS 3 0,wS 5 1,wS 9 0,yS 0 2,wS 7 0,yS 4 1,yS 2 2,
       wS 2 0,wS 8 0,wS 8 1,wS 9 1,wS 4 0,yS 4 2,wS 3 1,
       yS 3 0,yS 1 2,yS 1 1,wS 6 0,yS 1 0,wS 1 0,wS 0 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cH:wR (oA false ![1,1,0,1,1]):=by
  refine ⟨1,
    #v[yR 0 1 0,yR 1 2 0,yR 3 0 0,tT 0,yR 0 2 1,yR 4 1 0,yR 2 2 0,
       yR 2 1 0,yR 4 2 0,tT 1,yR 1 0 1,yR 4 0 0,yR 2 0 0,tT 3,
       yR 3 1 1,yR 0 2 0,yR 0 0 1,yR 0 0 0,yR 0 1 1,yR 4 0 1,yR 1 1 1,
       yR 2 1 1,yR 3 2 1,yR 3 2 0,yR 1 0 0,yR 4 2 1,tT 4,yR 1 1 0,
       yR 3 1 0,tT 2,yR 2 2 1,yR 1 2 1,yR 2 0 1,yR 3 0 1,yR 4 1 1],
    #v[yS 0 1,wS 8 0,yS 3 0,yS 0 2,wS 7 1,wS 1 0,wS 5 0,
       wS 2 0,wS 4 0,yS 1 1,yS 1 2,yS 4 0,wS 0 0,yS 3 2,
       wS 3 1,wS 7 0,wS 9 1,yS 0 0,wS 5 1,yS 4 2,yS 1 0,
       wS 2 1,wS 6 1,wS 6 0,wS 9 0,wS 4 1,yS 4 1,wS 3 0,
       yS 3 1,yS 2 1,yS 2 2,wS 8 1,yS 2 0,wS 0 1,wS 1 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cI:wR (oA false ![1,1,1,0,1]):=by
  refine ⟨1,
    #v[yR 0 0 1,yR 1 0 1,yR 2 0 1,tT 0,yR 0 2 0,yR 4 2 1,yR 3 1 1,
       yR 3 2 1,yR 4 1 1,tT 1,yR 1 2 0,yR 4 0 1,yR 3 0 1,tT 2,
       yR 2 2 0,yR 0 2 1,yR 0 1 0,yR 0 1 1,yR 0 0 0,yR 4 0 0,yR 1 1 0,
       yR 3 2 0,yR 2 1 0,yR 2 1 1,yR 1 2 1,yR 4 1 0,tT 4,yR 1 1 1,
       yR 2 2 1,tT 3,yR 3 1 0,yR 1 0 0,yR 3 0 0,yR 2 0 0,yR 4 2 0],
    #v[yS 0 2,wS 9 1,yS 2 2,yS 0 1,wS 7 0,wS 2 1,wS 4 1,
       wS 1 1,wS 5 1,yS 1 0,yS 1 2,yS 4 2,wS 0 1,yS 2 0,
       wS 3 0,wS 7 1,wS 8 0,yS 0 0,wS 4 0,yS 4 0,yS 1 1,
       wS 1 0,wS 6 0,wS 6 1,wS 8 1,wS 5 0,yS 4 1,wS 3 1,
       yS 2 1,yS 3 2,yS 3 1,wS 9 0,yS 3 0,wS 0 0,wS 2 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cJ:wR (oA false ![1,1,1,1,0]):=by
  refine ⟨1,
    #v[yR 0 0 0,yR 1 0 0,yR 2 0 0,tT 0,yR 0 1 1,yR 3 1 0,yR 4 2 0,
       yR 4 1 0,yR 3 2 0,tT 1,yR 1 1 1,yR 3 0 0,yR 4 0 0,tT 2,
       yR 2 1 1,yR 0 1 0,yR 0 2 1,yR 0 2 0,yR 0 0 1,yR 3 0 1,yR 1 2 1,
       yR 4 1 1,yR 2 2 1,yR 2 2 0,yR 1 1 0,yR 3 2 1,tT 3,yR 1 2 0,
       yR 2 1 0,tT 4,yR 4 2 1,yR 1 0 1,yR 4 0 1,yR 2 0 1,yR 3 1 1],
    #v[yS 0 0,wS 9 0,yS 2 0,yS 0 1,wS 8 1,wS 3 0,wS 4 0,
       wS 1 0,wS 6 0,yS 1 2,yS 1 0,yS 3 0,wS 0 0,yS 2 2,
       wS 2 1,wS 8 0,wS 7 1,yS 0 2,wS 4 1,yS 3 2,yS 1 1,
       wS 1 1,wS 5 1,wS 5 0,wS 7 0,wS 6 1,yS 3 1,wS 2 0,
       yS 2 1,yS 4 1,yS 4 2,wS 9 1,yS 4 0,wS 0 1,wS 3 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cK:wR (oA false ![1,1,1,1,1]):=by
  refine ⟨0,
    #v[yR 0 0 0,yR 1 0 0,yR 2 0 0,tT 0,yR 0 1 1,yR 3 1 0,yR 4 2 0,
       yR 4 1 0,yR 3 2 0,tT 1,yR 1 1 1,yR 3 0 0,yR 4 0 0,tT 2,
       yR 2 1 1,yR 0 1 0,yR 0 2 1,yR 0 2 0,yR 0 0 1,yR 2 2 1,yR 4 1 1,
       yR 3 0 1,yR 1 2 1,yR 2 2 0,yR 1 1 0,yR 3 2 1,tT 3,yR 1 2 0,
       yR 2 1 0,yR 4 0 1,tT 4,yR 1 0 1,yR 4 2 1,yR 3 1 1,yR 2 0 1],
    #v[wS 9 0,wS 1 0,wS 0 0,yS 0 0,wS 5 1,wS 4 0,yS 4 2,
       yS 4 1,wS 6 0,yS 1 2,yS 1 0,wS 8 0,wS 7 0,yS 2 0,
       wS 6 1,wS 5 0,yS 0 1,yS 0 2,wS 4 1,wS 3 1,wS 1 1,
       wS 0 1,wS 8 1,wS 3 0,yS 1 1,yS 3 1,yS 3 2,wS 2 0,
       yS 2 1,wS 7 1,yS 4 0,wS 9 1,wS 2 1,yS 3 0,yS 2 2], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cL:wR (oA false ![2,0,2,2,2]):=by
  refine ⟨1,
    #v[yR 0 2 0,yR 2 1 0,yR 3 2 0,tT 0,yR 0 1 1,yR 4 0 0,yR 1 1 0,
       yR 1 2 0,yR 4 2 0,tT 2,yR 2 0 1,yR 4 1 0,yR 1 0 0,tT 3,
       yR 3 1 1,yR 0 1 0,yR 0 0 1,yR 0 0 0,yR 0 2 1,yR 4 1 1,yR 2 2 1,
       yR 1 2 1,yR 3 0 1,yR 3 0 0,yR 2 0 0,yR 4 2 1,tT 4,yR 2 2 0,
       yR 3 1 0,tT 1,yR 1 1 1,yR 2 1 1,yR 1 0 1,yR 3 2 1,yR 4 0 1],
    #v[yS 0 2,wS 6 0,yS 3 2,yS 0 1,wS 5 1,wS 0 0,wS 7 0,
       wS 2 0,wS 4 0,yS 2 2,yS 2 1,yS 4 1,wS 1 0,yS 3 0,
       wS 3 1,wS 5 0,wS 9 1,yS 0 0,wS 7 1,yS 4 2,yS 2 0,
       wS 2 1,wS 8 1,wS 8 0,wS 9 0,wS 4 1,yS 4 0,wS 3 0,
       yS 3 1,yS 1 2,yS 1 1,wS 6 1,yS 1 0,wS 1 1,wS 0 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cM:wR (oA false ![2,2,0,2,2]):=by
  refine ⟨1,
    #v[yR 0 1 1,yR 1 2 1,yR 3 0 1,tT 0,yR 0 2 0,yR 4 1 1,yR 2 2 1,
       yR 2 1 1,yR 4 2 1,tT 1,yR 1 0 0,yR 4 0 1,yR 2 0 1,tT 3,
       yR 3 1 0,yR 0 2 1,yR 0 0 0,yR 0 0 1,yR 0 1 0,yR 4 0 0,yR 1 1 0,
       yR 2 1 0,yR 3 2 0,yR 3 2 1,yR 1 0 1,yR 4 2 0,tT 4,yR 1 1 1,
       yR 3 1 1,tT 2,yR 2 2 0,yR 1 2 0,yR 2 0 0,yR 3 0 0,yR 4 1 0],
    #v[yS 0 2,wS 8 1,yS 3 1,yS 0 0,wS 7 0,wS 1 1,wS 5 1,
       wS 2 1,wS 4 1,yS 1 2,yS 1 0,yS 4 1,wS 0 1,yS 3 0,
       wS 3 0,wS 7 1,wS 9 0,yS 0 1,wS 5 0,yS 4 0,yS 1 1,
       wS 2 0,wS 6 0,wS 6 1,wS 9 1,wS 4 0,yS 4 2,wS 3 1,
       yS 3 2,yS 2 1,yS 2 2,wS 8 0,yS 2 0,wS 0 0,wS 1 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cN:wR (oA false ![2,2,2,0,2]):=by
  refine ⟨1,
    #v[yR 0 0 0,yR 1 0 0,yR 2 0 0,tT 0,yR 0 2 1,yR 4 2 0,yR 3 1 0,
       yR 3 2 0,yR 4 1 0,tT 1,yR 1 2 1,yR 4 0 0,yR 3 0 0,tT 2,
       yR 2 2 1,yR 0 2 0,yR 0 1 1,yR 0 1 0,yR 0 0 1,yR 4 0 1,yR 1 1 1,
       yR 3 2 1,yR 2 1 1,yR 2 1 0,yR 1 2 0,yR 4 1 1,tT 4,yR 1 1 0,
       yR 2 2 0,tT 3,yR 3 1 1,yR 1 0 1,yR 3 0 1,yR 2 0 1,yR 4 2 1],
    #v[yS 0 0,wS 9 0,yS 2 0,yS 0 2,wS 7 1,wS 2 0,wS 4 0,
       wS 1 0,wS 5 0,yS 1 1,yS 1 0,yS 4 0,wS 0 0,yS 2 1,
       wS 3 1,wS 7 0,wS 8 1,yS 0 1,wS 4 1,yS 4 1,yS 1 2,
       wS 1 1,wS 6 1,wS 6 0,wS 8 0,wS 5 1,yS 4 2,wS 3 0,
       yS 2 2,yS 3 2,yS 3 1,wS 9 1,yS 3 0,wS 0 1,wS 2 1], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cO:wR (oA false ![2,2,2,2,0]):=by
  refine ⟨1,
    #v[yR 0 0 1,yR 1 0 1,yR 2 0 1,tT 0,yR 0 1 0,yR 3 1 1,yR 4 2 1,
       yR 4 1 1,yR 3 2 1,tT 1,yR 1 1 0,yR 3 0 1,yR 4 0 1,tT 2,
       yR 2 1 0,yR 0 1 1,yR 0 2 0,yR 0 2 1,yR 0 0 0,yR 3 0 0,yR 1 2 0,
       yR 4 1 0,yR 2 2 0,yR 2 2 1,yR 1 1 1,yR 3 2 0,tT 3,yR 1 2 1,
       yR 2 1 1,tT 4,yR 4 2 0,yR 1 0 0,yR 4 0 0,yR 2 0 0,yR 3 1 0],
    #v[yS 0 1,wS 9 1,yS 2 1,yS 0 2,wS 8 0,wS 3 1,wS 4 1,
       wS 1 1,wS 6 1,yS 1 0,yS 1 1,yS 3 1,wS 0 1,yS 2 0,
       wS 2 0,wS 8 1,wS 7 0,yS 0 0,wS 4 0,yS 3 0,yS 1 2,
       wS 1 0,wS 5 0,wS 5 1,wS 7 1,wS 6 0,yS 3 2,wS 2 1,
       yS 2 2,yS 4 1,yS 4 2,wS 9 0,yS 4 0,wS 0 0,wS 3 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cP:wR (oA false ![2,2,2,2,2]):=by
  refine ⟨0,
    #v[yR 0 0 1,yR 1 0 1,yR 2 0 1,tT 0,yR 0 1 0,yR 3 1 1,yR 4 2 1,
       yR 4 1 1,yR 3 2 1,tT 1,yR 1 1 0,yR 3 0 1,yR 4 0 1,tT 2,
       yR 2 1 0,yR 0 1 1,yR 0 2 0,yR 0 2 1,yR 0 0 0,yR 2 2 0,yR 4 1 0,
       yR 3 0 0,yR 1 2 0,yR 2 2 1,yR 1 1 1,yR 3 2 0,tT 3,yR 1 2 1,
       yR 2 1 1,yR 4 0 0,tT 4,yR 1 0 0,yR 4 2 0,yR 3 1 0,yR 2 0 0],
    #v[wS 9 1,wS 1 1,wS 0 1,yS 0 1,wS 5 0,wS 4 1,yS 4 0,
       yS 4 2,wS 6 1,yS 1 0,yS 1 1,wS 8 1,wS 7 1,yS 2 1,
       wS 6 0,wS 5 1,yS 0 2,yS 0 0,wS 4 0,wS 3 0,wS 1 0,
       wS 0 0,wS 8 0,wS 3 1,yS 1 2,yS 3 2,yS 3 0,wS 2 1,
       yS 2 2,wS 7 0,yS 4 1,wS 9 0,wS 2 0,yS 3 1,yS 2 0], ?_⟩
  unfold qP
  decide+kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem oB (sign:Bool) (a b c d e:Rank3)
    (h: [a,b,c,d,e]∈lF sign):
    wR (oA sign ![a,b,c,d,e]):=by
  cases sign
  · simp only [lF,Bool.false_eq_true,if_false,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · cases eq
      exact cE
    · cases eq
      exact cF
    · cases eq
      exact cG
    · cases eq
      exact cH
    · cases eq
      exact cI
    · cases eq
      exact cJ
    · cases eq
      exact cK
    · cases eq
      exact cL
    · cases eq
      exact cM
    · cases eq
      exact cN
    · cases eq
      exact cO
    · cases eq
      exact cP
  · simp only [lF,if_true,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with eq | eq | eq | eq | eq | eq
    · cases eq
      exact cX
    · cases eq
      exact cY
    · cases eq
      exact cZ
    · cases eq
      exact dA
    · cases eq
      exact dB
    · cases eq
      exact dC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem qQ (sign:Bool) (u:Color->Rank3)
    (h: [u 0,u 1,u 2,u 3,u 4]∈lF sign):
    wR (oA sign u):=by
  have eq: ![u 0,u 1,u 2,u 3,u 4]=u:=by
    funext a
    fin_cases a<;> rfl
  have test:=oB sign _ _ _ _ _ h
  rw [eq] at test
  exact test
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dR {R:sV} {c:Chart} {p:wK} {l:nM}
    {z:wO} {f:wP} {v:nN} (hp:lI R c l v p)
    (hv:wL c v) (hz:Stars R c p f z)
    (pi:Function.Injective (lN c p)) (li:Function.Injective (nV c l z))
    (ht:wR f):sS nY nZ R:=by
  obtain ⟨t,P,L,ip,il,edges⟩:=ht
  let u:sU->sU:=fun x=>lN c p (P.get x)
  let w:sU->sU:=fun y=>nV c l z (L.get y)
  have iu:Function.Injective u:=fun x y he=>ip x y (pi he)
  have iw:Function.Injective w:=fun x y he=>il x y (li he)
  refine ⟨t,false,Equiv.ofBijective u (Finite.injective_iff_bijective.mp iu),
    Equiv.ofBijective w (Finite.injective_iff_bijective.mp iw), ?_⟩
  intro x y xy
  change R (lN c p (P.get x)) (nV c l z (L.get y))=true
  apply nX hp hv hz
  rcases xy with rfl | rfl | rfl
  · exact (edges _).1
  · exact (edges _).2.1
  · exact (edges _).2.2
end aO.aJ
namespace aO.aJ
open Finset aC aO.aG aO.aD
theorem iE {R:sV} {S:nK}
    (h:sA 35 R) (hs:Five R S):sS nY nZ R:=by
  obtain ⟨c,hc⟩:=jO hs
  obtain ⟨l,v,p,hl,hp,hv⟩:=lM h hs hc
  obtain ⟨sign,u,hu,hm⟩:=gK h hs hc hl hp hv
  have hf:Mated R p (oA sign u):=hm
  obtain ⟨z,hz⟩:=jS h hs hc hl hp hf
  exact dR hp hv hz (fG h hs hc hl hp)
    (gO h hs hc hl hp hv hz) (qQ sign u hu)
theorem bS {R:sV} (h:sA 35 R)
    (hs: (∃S,Five R S)∨ (∃T,Five (fun z x=>R x z) T)):
    sS nY nZ R:=by
  rcases hs with ⟨S,hf⟩ | ⟨T,hf⟩
  · exact iE h hf
  · exact bK (iE h.transpose hf)
end aO.aJ
namespace aO.aS
abbrev Site:=Fin 7×Fin 5
def Step (a b:Site):Prop:=
  (a.1=b.1∧ (a.2.val+1=b.2.val∨b.2.val+1=a.2.val))∨
  (a.2=b.2∧ (a.2=0∨a.2=4)∧
    (a.1.val+1=b.1.val∨b.1.val+1=a.1.val))
instance (a b:Site):Decidable (Step a b):=by unfold Step;infer_instance
variable {α:Type*}
def wT (adj:α->α->Prop):Prop:=
  ∀ (v:ℕ->α) (k:ℕ),0< k->k≤9->
    (∀i,i< k->adj (v i) (v (i+1)))->
    (∀i,i+1< k->v i≠v (i+2))->v 0≠v k
def tV (adj:α->α->Prop) (F:Site->α):Prop:=
  (∀a b,Step a b->adj (F a) (F b))∧
  ∀a b c,Step a b->Step b c->a≠c->F a≠F c
theorem qR {adj:α->α->Prop} {F:Site->α}
    (g:wT adj) (h:tV adj F) (v:ℕ->Site) (k:ℕ)
    (pos:0< k) (short:k≤9) (walk: ∀i,i< k->Step (v i) (v (i+1)))
    (nb: ∀i,i+1< k->v i≠v (i+2)):F (v 0)≠F (v k):=by
  apply g (fun i=>F (v i)) k pos short
  · exact fun i hi=>h.1 _ _ (walk i hi)
  · exact fun i hi=>h.2 _ _ _ (walk i (by omega)) (walk (i+1) hi) (nb i hi)
end aO.aS
namespace aO.aQ
open Matrix Finset
abbrev yT (n:ℕ):=Matrix (Fin n) (Fin n) ℤ
def ones (n:ℕ):yT n:=Matrix.of (fun _ _=>1)
def qS {n:ℕ} (R:Fin n->Fin n->Bool):yT n:=
  Matrix.of fun x l=>if R x l=true then 1 else 0
def gQ {n:ℕ} (B:yT n):yT n:=
  B*B.transpose-3
def iF {n:ℕ} (B:yT n):yT n:=
  B.transpose*B-3
def lO {n:ℕ} (B:yT n):yT n:=
  ones n+5- (gQ B)^2
def oC {n:ℕ} (B:yT n):yT n:=
  ones n+5- (iF B)^2
theorem bN {n:ℕ} (B:yT n):
    gQ B*B=B*iF B:=by
  unfold gQ iF
  noncomm_ring
theorem dD {n:ℕ} (B:yT n) (h:ones n*B=B*ones n):
    lO B*B=B*oC B:=by
  have ab:=bN B
  have ab2: (gQ B)^2*B=B* (iF B)^2:=by
    calc
      _=gQ B* (gQ B*B):=by rw [pow_two,mul_assoc]
      _=gQ B* (B*iF B):=by rw [ab]
      _= (gQ B*B)*iF B:= (mul_assoc _ _ _).symm
      _=B* (iF B)^2:=by rw [ab,mul_assoc,pow_two]
  unfold lO oC
  rw [sub_mul,mul_sub,add_mul,mul_add,ab2,h]
  noncomm_ring
theorem gR {n d:ℕ} (R:Fin n->Fin n->Bool)
    (rows: ∀x, (univ.filter (fun l=>R x l=true)).card=d)
    (cols: ∀l, (univ.filter (fun x=>R x l=true)).card=d):
    ones n*qS R=qS R*ones n:=by
  classical
  ext x l
  simp only [Matrix.mul_apply,ones,qS,Matrix.of_apply,one_mul,mul_one]
  have sum_indicator (p:Fin n->Bool):
      (∑i,if p i=true then (1:ℤ) else 0)=
      ((univ.filter fun i=>p i=true).card:ℤ):=by
    simp only [Finset.sum_boole]
  rw [sum_indicator,sum_indicator,rows,cols]
theorem bF {n:ℕ} (R:Fin n->Fin n->Bool)
    (rows: ∀x, (univ.filter (fun l=>R x l=true)).card=3)
    (cols: ∀l, (univ.filter (fun x=>R x l=true)).card=3):
    lO (qS R)*qS R=qS R*oC (qS R):=
  dD _ (gR R rows cols)
end aO.aQ
namespace aO.aK
open Matrix Finset aC aO.aQ
abbrev wU {n:ℕ} (R:Fin n->Fin n->Bool) (x y:Fin n):Prop:=
  x≠y∧ ¬yH R x y∧ ∀w, ¬ (yH R x w∧yH R w y)
def jT {n:ℕ} (R:Fin n->Fin n->Bool):yT n:=
  Matrix.of fun x y=>if yH R x y then 1 else 0
def iG {n:ℕ} (R:Fin n->Fin n->Bool):yT n:=
  Matrix.of fun x y=>if wU R x y then 1 else 0
private abbrev kN:= @aB.kN
private abbrev exists_third_point:= @aB.sA.exists_third_point
private abbrev kR:= @aB.kR
private abbrev dI:= @aB.dI
private abbrev bO:= @aB.bO
private lemma tX {n:ℕ} (k:ℕ) (x y:Fin n):
    (k:yT n) x y=if x=y then (k:ℤ) else 0:=by
  change Matrix.diagonal (fun _:Fin n=> (k:ℤ)) x y=_
  simp [Matrix.diagonal_apply]
theorem dS {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R):
    gQ (qS R)=jT R:=by
  classical
  ext x y
  have scalar:=tX 3 x y
  change (3:yT n) x y=_ at scalar
  simp only [gQ,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    qS,jT,Matrix.of_apply,scalar]
  have count: (∑z:Fin n, (if R x z=true then (1:ℤ) else 0)*
      (if R y z=true then 1 else 0))=
      ((univ.filter fun z=>R x z=true∧R y z=true).card:ℤ):=by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hx:R x z=true<;> by_cases hy:R y z=true<;> simp [hx,hy]
  rw [count]
  by_cases hxy:x=y
  · subst y
    simp [h.rows x,yH,aB.yH]
  · rw [if_neg hxy]
    by_cases hl:yH R x y
    · obtain ⟨z,hx,hy⟩:=hl.2
      have eq: (univ.filter fun a=>R x a=true∧R y a=true)= {z}:=by
        ext a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · rintro ⟨hxa,hya⟩
          exact h.pair x y a z hxy hxa hya hx hy
        · rintro rfl
          exact ⟨hx,hy⟩
      simp [eq,hl]
    · have eq: (univ.filter fun a=>R x a=true∧R y a=true)= ∅ :=by
        ext a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        rintro ⟨hx,hy⟩
        exact hl ⟨hxy,a,hx,hy⟩
      simp [eq,hl]
theorem gS {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R):
    lO (qS R)=iG R:=by
  classical
  unfold lO
  rw [dS h]
  have sq:jT R^2=ones n+5-iG R:=by
    ext x y
    have scalar:=tX 5 x y
    change (5:yT n) x y=_ at scalar
    rw [pow_two,Matrix.mul_apply,Matrix.sub_apply,Matrix.add_apply]
    simp only [jT,iG,ones,Matrix.of_apply,scalar]
    have hsum: (∑w:Fin n, (if yH R x w then (1:ℤ) else 0)*
        (if yH R w y then 1 else 0))=
        (((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card:ℤ):=by
      rw [Finset.card_filter,Finset.sum_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1:yH R x w
      · by_cases h2:yH R w y
        · rw [if_pos h1,if_pos h2,if_pos h1,if_pos h2];simp
        · rw [if_pos h1,if_neg h2,if_pos h1,if_neg h2];simp
      · rw [if_neg h1,if_neg h1];simp
    rw [hsum]
    by_cases hxy:x=y
    · subst hxy
      have Dt: (univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w x)=
          univ.filter (fun w=>yH R x w):=by
        ext w
        simp only [mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
        exact kN
      have hnot: ¬wU R x x:=fun he=>he.1 rfl
      rw [Dt,kR h x,if_neg hnot]
      norm_num
    · by_cases hl:yH R x y
      · have hnot: ¬wU R x y:=fun he=>he.2.1 hl
        rw [dI h hl,if_neg hnot]
        simp [hxy]
      · by_cases hw: ∃w,yH R x w∧yH R w y
        · have hnot: ¬wU R x y:=fun he=>let ⟨w,hw'⟩:=hw;he.2.2 w hw'
          have hpos:1≤ ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card:=by
            obtain ⟨w,hxw,hwy⟩:=hw
            exact Finset.card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxw⟩,hwy⟩⟩
          have hle:=bO h hxy
          have h1: ((univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)).card=1:=by
            exact Nat.le_antisymm hle hpos
          rw [h1,if_neg hnot]
          simp [hxy]
        · have hw': ∀w, ¬ (yH R x w∧yH R w y):=fun w h'=>hw ⟨w,h'⟩
          have he:wU R x y:= ⟨hxy,hl,hw'⟩
          have Ea: (univ.filter (fun w=>yH R x w)).filter (fun w=>yH R w y)= ∅ :=by
            ext w
            simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
            exact hw' w
          rw [Ea,Finset.card_empty,if_pos he]
          simp [hxy]
  rw [sq]
  abel
theorem cQ {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R):
    iG R*qS R=qS R*iG (fun l x=>R x l):=by
  have dual:lO (qS (fun l x=>R x l))=oC (qS R):=rfl
  rw [<-gS h,<-gS h.transpose,dual]
  exact bF R h.rows h.cols
end aO.aK
namespace aO.aK
open Finset Matrix aC aO.aQ
def oD {n:ℕ} (R:Fin n->Fin n->Bool) (x z:Fin n):ℕ:=
  (univ.filter fun u=>wU R x u∧R u z=true).card
def qT {n:ℕ} (R:Fin n->Fin n->Bool) (x z:Fin n):ℕ:=
  (univ.filter fun l=>R x l=true∧wU (fun l u=>R u l) l z).card
private lemma wV {n:ℕ} (P Q:Fin n->Prop) [DecidablePred P] [DecidablePred Q]:
    (∑i, (if P i then (1:ℤ) else 0)* (if Q i then 1 else 0))=
      ((univ.filter (fun i=>P i∧Q i)).card:ℤ):=by
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp:P i<;> by_cases hq:Q i<;> simp [hp,hq]
theorem jU {n:ℕ} {R:Fin n->Fin n->Bool} (h:sA n R) (x z:Fin n):
    oD R x z=qT R x z:=by
  have eq:=congrArg (fun M:yT n=>M x z) (cQ h)
  simp only [Matrix.mul_apply,iG,qS,Matrix.of_apply] at eq
  rw [wV,wV] at eq
  exact_mod_cast eq
theorem bG {n:ℕ} {R:Fin n->Fin n->Bool}
    (h:sA n R) {x z u:Fin n} (hu:wU R x u) (hz:R u z=true):
    ∃l,R x l=true∧wU (fun l v=>R v l) l z:=by
  have hp:0< oD R x z:=
    card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ u,hu,hz⟩⟩
  rw [jU h] at hp
  rcases card_pos.mp hp with ⟨l,hl⟩
  exact ⟨l, (mem_filter.mp hl).2⟩
theorem aV {n:ℕ} {R:Fin n->Fin n->Bool}
    (h:sA n R) {x z u v:Fin n} (huv:u≠v)
    (hu:wU R x u) (hv:wU R x v) (huz:R u z=true) (hvz:R v z=true):
    ∃l,R x l=true∧wU (fun l w=>R w l) l z∧2≤ oD R x z:=by
  obtain ⟨l,hx,hl⟩:=bG h hu huz
  refine ⟨l,hx,hl, ?_⟩
  let s:=univ.filter fun w=>wU R x w∧R w z=true
  have sub: ({u,v}:Finset (Fin n))⊆s:=by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact mem_filter.mpr ⟨mem_univ _,hu,huz⟩
    · have hwv:=Finset.mem_singleton.mp h'
      subst w
      exact mem_filter.mpr ⟨mem_univ _,hv,hvz⟩
  simpa [Finset.card_insert_of_notMem,huv,s,oD] using Finset.card_le_card sub
end aO.aK
namespace aO.aK.aE
open aC aO.aQ Finset Matrix
abbrev V:=Fin 35
abbrev Inc:=V->V->Bool
theorem jV {R:Inc} (h:sA 35 R) (x:V):
    (univ.filter fun u=>wU R x u).card=4:=by
  have rows (y:V): (∑z,jT R y z)=6:=by
    simp only [jT,Matrix.of_apply,Finset.sum_boole,kR h]
    norm_num
  have twice: (∑z, (jT R^2) x z)=36:=by
    simp only [pow_two,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [<-Finset.mul_sum,rows,<-Finset.sum_mul]
    norm_num [rows]
  have diag: (∑z:V, (5:yT 35) x z)=5:=by
    have entry (z:V): (5:yT 35) x z=if x=z then 5 else 0:=
      tX 5 x z
    simp [entry]
  have mass: (∑z,iG R x z)=4:=by
    rw [<-gS h]
    simp only [lO,dS h,Matrix.sub_apply,Matrix.add_apply,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,twice,diag]
    norm_num [ones]
  simp only [iG,Matrix.of_apply,Finset.sum_boole] at mass
  exact_mod_cast mass
private theorem jW {R:Inc} {x a y b u:V}
    (xa:R x a=true) (ya:R y a=true)
    (yb:R y b=true) (ub:R u b=true): ¬wU R x u:=by
  intro hd
  by_cases e:x=y
  · subst y
    exact hd.2.1 ⟨hd.1,b,yb,ub⟩
  by_cases f:y=u
  · subst y
    exact hd.2.1 ⟨hd.1,a,xa,ya⟩
  exact hd.2.2 y ⟨⟨e,a,xa,ya⟩, ⟨f,b,yb,ub⟩⟩
end aO.aK.aE
namespace aO.aK.aM
open Finset aC
variable {n:ℕ} {R:Fin n->Fin n->Bool}
def P (R:Fin n->Fin n->Bool) (x z:Fin n):Finset (Fin n):=
  univ.filter fun u=>wU R x u∧R u z=true
def L (R:Fin n->Fin n->Bool) (x z:Fin n):Finset (Fin n):=
  univ.filter fun w=>R x w=true∧wU (fun l u=>R u l) w z
theorem wW (h:sA n R) (x z:Fin n):
    (P R x z).card= (L R x z).card:=jU h x z
end aO.aK.aM
namespace aO.aN
open Finset aC
abbrev Label:=Fin 35
abbrev Rel:=Label->Label->Bool
def relabel (R:Rel) (p l:Equiv.Perm Label):Rel:=
  fun x z=>R (p x) (l z)
end aO.aN
namespace aO.aK.aH
open aC Finset aO.aN aO.aK.aE
theorem gT {n:ℕ} (R:Fin n->Fin n->Bool) (p l:Equiv.Perm (Fin n)) (x y:Fin n):
    yH (fun a b=>R (p a) (l b)) x y↔yH R (p x) (p y):=by
  constructor
  · rintro ⟨ne,z,hx,hy⟩
    exact ⟨fun h=>ne (p.injective h),l z,hx,hy⟩
  · rintro ⟨ne,z,hx,hy⟩
    refine ⟨fun h=>ne (congrArg p h),l.symm z, ?_, ?_⟩
    · simpa using hx
    · simpa using hy
theorem fH {n:ℕ} (R:Fin n->Fin n->Bool) (p l:Equiv.Perm (Fin n)) (x y:Fin n):
    wU (fun a b=>R (p a) (l b)) x y↔wU R (p x) (p y):=by
  constructor
  · rintro ⟨hne,hn,hnw⟩
    refine ⟨fun h=>hne (p.injective h),fun h=>hn ((gT _ _ _ _ _).mpr h), ?_⟩
    intro w hw
    apply hnw (p.symm w)
    exact ⟨(gT _ _ _ _ _).mpr (by simpa using hw.1),
      (gT _ _ _ _ _).mpr (by simpa using hw.2)⟩
  · rintro ⟨hne,hn,hnw⟩
    exact ⟨fun h=>hne (congrArg p h),fun h=>hn ((gT _ _ _ _ _).mp h),
      fun w hw=>hnw (p w) ⟨(gT _ _ _ _ _).mp hw.1, (gT _ _ _ _ _).mp hw.2⟩⟩
private theorem fI (p:Equiv.Perm V) {P Q:V->Prop}
    [DecidablePred P] [DecidablePred Q] (f: ∀u,P u↔Q (p u)):
    (univ.filter P).map p.toEmbedding=univ.filter Q:=by
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hu
    exact mem_filter.mpr ⟨mem_univ _, (f v).mp (mem_filter.mp hv).2⟩
  · intro hu
    refine mem_map.mpr ⟨p.symm u,mem_filter.mpr ⟨mem_univ _, (f _).mpr ?_⟩,
      p.apply_symm_apply u⟩
    rw [p.apply_symm_apply]
    exact (mem_filter.mp hu).2
theorem dE (R:Inc) (p q:Equiv.Perm V) (x z:V):
    oD (relabel R p q) x z=oD R (p x) (q z):=by
  have eq:=fI p
    (P:=fun u=>wU (relabel R p q) x u∧relabel R p q u z=true)
    (Q:=fun u=>wU R (p x) u∧R u (q z)=true)
    (fun u=>and_congr (fH R p q x u) Iff.rfl)
  have he:=congrArg Finset.card eq
  rw [Finset.card_map] at he
  exact he
end aO.aK.aH
namespace aO.aF
open aC aO.aK aO.aK.aE
abbrev Node:=Bool×Fin 35
def side (R:Inc):Bool->Inc
  | false=>R
  | true=>fun x l=>R l x
def Adj (R:Inc) (p q:Node):Prop:=
  p.1≠q.1∧side R p.1 p.2 q.2=true
def Far (R:Inc) (p q:Node):Prop:=
  p.1=q.1∧wU (side R p.1) p.2 q.2
variable {R:Inc} {p q:Node}
theorem oE (h:sA 35 R) (s:Bool):sA 35 (side R s):=by
  cases s
  · exact h
  · exact h.transpose
theorem qU (R:Inc) (s:Bool):
    side R (!s)=fun x l=>side R s l x:=by
  cases s<;> rfl
theorem tY (e:Adj R p q):Adj R q p:=by
  obtain ⟨s,i⟩:=p
  obtain ⟨t,j⟩:=q
  cases s<;> cases t<;> simp_all [Adj,side]
theorem tZ (e:Far R p q):Far R q p:=by
  obtain ⟨eq,ne,no,no2⟩:=e
  have rev {u v:V} (ha:yH (side R p.1) u v):yH (side R p.1) v u:=by
    obtain ⟨hne,l,a,b⟩:=ha
    exact ⟨hne.symm,l,b,a⟩
  unfold Far
  rw [<-eq]
  exact ⟨rfl,ne.symm,fun a=>no (rev a),fun u h=>no2 u ⟨rev h.2,rev h.1⟩⟩
end aO.aF
namespace aO.aF
open aC aO.aK aO.aK.aE
variable {R:Inc} {x a y b z:Node}
lemma qV (p:Adj R x a) (q:Adj R a y):x.1=y.1:=by
  have e: ∀i j k:Bool,i≠j->j≠k->i=k:=by decide
  exact e _ _ _ p.1 q.1
lemma uA (p:Adj R x a) (q:Adj R a y) (ne:x≠y):
    yH (side R x.1) x.2 y.2:=by
  have col:=qV p q
  exact ⟨fun e=>ne (Prod.ext col e),a.2,p.2,by rw [col];exact (tY q).2⟩
lemma uB (h:sA 35 R) (p:Adj R x a) (q:Adj R a y)
    (r:Adj R y b) (s:Adj R b z) (xy:x≠y) (ab:a≠b) (yz:y≠z):
    x.2≠z.2∧ ¬yH (side R x.1) x.2 z.2:=by
  have hR:=oE h x.1
  have cxy:=qV p q
  have cyz:=qV r s
  have nz:a.2≠b.2:=fun e=>ab (Prod.ext (qV q r) e)
  have hx:=uA p q xy
  have hy:=uA r s yz
  rw [<-cxy] at hy
  have ya:side R x.1 y.2 a.2=true:=by rw [cxy];exact (tY q).2
  have yb:side R x.1 y.2 b.2=true:=by rw [cxy];exact r.2
  have zb:side R x.1 z.2 b.2=true:=by rw [cxy,cyz];exact (tY s).2
  have ne:x.2≠z.2:=by
    intro e
    rw [<-e] at zb
    exact nz (hR.pair _ _ _ _ hx.1 p.2 ya zb yb)
  refine ⟨ne,?_⟩
  rintro ⟨_,l,xl,zl⟩
  obtain ⟨w,wx,wz,wl⟩:=exists_third_point hR ne xl zl
  have yw:y.2=w:=hR.sq _ _ _ _ ne hx ⟨hy.1.symm,b.2,zb,yb⟩
    ⟨wx.symm,l,xl,wl⟩ ⟨wz.symm,l,zl,wl⟩
  rw [<-yw] at wl
  exact nz ((hR.pair _ _ _ _ hx.1 p.2 ya xl wl).trans
    (hR.pair _ _ _ _ hy.1 yb zb wl zl).symm)
lemma qW (h:sA 35 R) {u v w:Node} (p:Adj R x a) (q:Adj R a y)
    (r:Adj R y b) (s:Adj R b z) (t:Adj R z u) (f:Adj R u v)
    (g:Adj R v w) (k:Adj R w x)
    (xy:x≠y) (ab:a≠b) (yz:y≠z) (bu:b≠u)
    (zv:z≠v) (_uw:u≠w) (vx:v≠x):False:=by
  have xz:= (uB h p q r s xy ab yz).1
  have yv:= (uB h r s t f yz bu zv).1
  have e:=uA p q xy
  have a1:=uA (tY s) (tY r) yz.symm
  have a2:=uA (tY k) (tY g) vx.symm
  have a3:=uA t f zv
  have col:= (qV p q).trans (qV r s)
  rw [<-col] at a1 a3
  exact yv ((oE h x.1).sq _ _ _ _ xz e a1 a2 a3)
theorem girth (h:sA 35 R):aS.wT (Adj R):=by
  intro v k pos le edge nb eq
  have step (i:ℕ) (hi:i+1< k): (v i).1= (v (i+2)).1:=
    qV (edge i (by omega)) (edge (i+1) hi)
  have odd (i:ℕ) (hi:i< k) (last:i+1=k) (c: (v 0).1= (v i).1):False:=
    (edge i hi).1 (c.symm.trans (congrArg Prod.fst (eq.trans (congrArg v last.symm))))
  interval_cases k
  · exact odd 0 (by decide) rfl rfl
  · exact nb 0 (by decide) eq
  · exact odd 2 (by decide) rfl (step 0 (by decide))
  · exact (uB h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).1 (congrArg Prod.snd eq)
  · exact odd 4 (by decide) rfl ((step 0 (by decide)).trans (step 2 (by decide)))
  · have q:= (uB h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).2
    have p:=uA (tY (edge 5 (by decide))) (tY (edge 4 (by decide))) (nb 4 (by decide)).symm
    rw [<-eq] at p
    exact q p
  · exact odd 6 (by decide) rfl (((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide)))
  · have last:=edge 7 (by decide)
    change Adj R (v 7) (v 8) at last
    rw [<-eq] at last
    have ending:=nb 6 (by decide)
    change v 6≠v 8 at ending
    rw [<-eq] at ending
    exact qW h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (edge 4 (by decide)) (edge 5 (by decide)) (edge 6 (by decide)) last (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))
      (nb 3 (by decide)) (nb 4 (by decide)) (nb 5 (by decide)) ending
  · exact odd 8 (by decide) rfl ((((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide))).trans (step 6 (by decide)))
end aO.aF
namespace aO.aS
open Finset
variable {α:Type*}
lemma cR (N:Finset α) (card:N.card≤3)
    {a b c d:α} (ha:a∈N) (hb:b∈N) (hc:c∈N) (hd:d∈N)
    (ab:a≠b) (cd:c≠d):a=c∨a=d∨b=c∨b=d:=by
  classical
  by_contra! q
  obtain ⟨ac,ad,bc,bd⟩:=q
  have sub: ({a,b,c,d}:Finset α)⊆N:=by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl<;> assumption
  have four: ({a,b,c,d}:Finset α).card=4:=by
    rw [card_insert_of_notMem (by simp [ab,ac,ad]),
      card_insert_of_notMem (by simp [bc,bd]),
      card_insert_of_notMem (by simp [cd]),card_singleton]
  have:=card_le_card sub
  omega
def fit (left right:Bool) (p q:Fin 5):Prop:=
  (left=true∧p=1∧q=3)∨
  ((left=true∨right=true)∧p=2∧q=2)∨
  (right=true∧p=3∧q=1)
def uC (N:α->Finset α) (P:Fin 5->α):Prop:=
  ∀i j k:Fin 5,i.val+1=j.val->j.val+1=k.val->
    P i∈N (P j)∧P k∈N (P j)∧P i≠P k
lemma aY (N:α->Finset α) (degree: ∀x, (N x).card≤3)
    {P Q:Fin 5->α} (hp:uC N P) (hq:uC N Q)
    {a b c d e f:Fin 5}
    (ab:a.val+1=b.val) (bc:b.val+1=c.val)
    (de:d.val+1=e.val) (ef:e.val+1=f.val)
    (mid:P b=Q e):
    P a=Q d∨P a=Q f∨P c=Q d∨P c=Q f:=by
  obtain ⟨pa,pc,ne⟩:=hp a b c ab bc
  obtain ⟨qd,qf,ne'⟩:=hq d e f de ef
  rw [mid] at pa pc
  exact cR _ (degree _) pa pc qd qf ne ne'
theorem iH (N:α->Finset α) (degree: ∀x, (N x).card≤3)
    {P Q:Fin 5->α} (hp:uC N P) (hq:uC N Q)
    (Ge: ∀i j,P i=Q j->i.val+j.val=4)
    (sep:P 0≠Q 4) (sep':P 4≠Q 0):
    ∃left right:Bool,∀i j,P i=Q j↔fit left right i j:=by
  classical
  have avoid (i j:Fin 5) (bad:i.val+j.val≠4):P i≠Q j:=
    fun e=>bad (Ge i j e)
  have mid:P 2=Q 2↔P 1=Q 3∨P 3=Q 1:=by
    constructor
    · intro h
      have z:=aY N degree hp hq
        (a:=1) (c:=3) (d:=1) (f:=3) rfl rfl rfl rfl h
      exact Or.imp_right (fun u=>u.resolve_right (avoid 3 3 (by decide)))
        (z.resolve_left (avoid 1 1 (by decide)))
    · rintro (h|h)
      · have z:=aY N degree hp hq
          (a:=0) (c:=2) (d:=2) (f:=4) rfl rfl rfl rfl h
        exact (((z.resolve_left (avoid 0 2 (by decide))).resolve_left sep).resolve_right
          (avoid 2 4 (by decide)))
      · have z:=aY N degree hp hq
          (a:=2) (c:=4) (d:=0) (f:=2) rfl rfl rfl rfl h
        exact (z.resolve_left (avoid 2 0 (by decide))).resolve_right
          (not_or.mpr ⟨sep',avoid 4 2 (by decide)⟩)
  refine ⟨decide (P 1=Q 3),decide (P 3=Q 1),?_⟩
  intro i j
  simp only [fit,decide_eq_true_eq]
  constructor
  · intro e
    have h:=Ge i j e
    have cases: (i=0∧j=4)∨ (i=1∧j=3)∨ (i=2∧j=2)∨
        (i=3∧j=1)∨ (i=4∧j=0):=by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (sep e).elim
    · exact Or.inl ⟨e,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨mid.mp e,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨e,rfl,rfl⟩)
    · exact (sep' e).elim
  · rintro (⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact e
    · exact mid.mpr e
    · exact e
end aO.aS
namespace aO.aS
open Finset
def color (a:Site):=decide ((a.1.val+a.2.val)%2=1)
def yU (l r:Bool) (a:Site):ℕ:=
  if a.1.val<6 then (5*a.1.val+a.2.val)/2
  else match a.2.val with
    | 0=>15
    | 1=>if l then 1 else 15
    | 2=>if l||r then 1 else 17
    | 3=>if r then 0 else if l then 15 else 16
    | _=>16
def tag (l r:Bool) (a:Site):Bool×Fin 35:=
  (color a,Fin.ofNat 35 (yU l r a))
def uD (l r:Bool) (a b:Site):Prop:=
  a=b∨ (a.1=6∧b.1=0∧fit l r a.2 b.2)∨
    (a.1=0∧b.1=6∧fit l r b.2 a.2)
instance (l r:Bool) (a b:Site):Decidable (uD l r a b):=by
  unfold uD fit
  infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem yV (l r:Bool) (i j:Fin 7) (p q:Fin 5):
    tag l r (i,p)=tag l r (j,q)↔uD l r (i,p) (j,q):=by
  revert l r i j p q
  decide+kernel
lemma gU {ι β:Type*} (f g:ι->β) (S:Finset ι)
    (h: ∀i∈S,∀j∈S,f i=f j↔g i=g j):
    ∃p:Equiv.Perm β,∀i∈S,p (f i)=g i:=by
  classical
  induction S using Finset.induction_on with
  | empty=>exact ⟨Equiv.refl _,by simp⟩
  | @insert x s _ ih=>
    obtain ⟨p,hp⟩:=ih (fun i hi j hj=>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    refine ⟨p.trans (Equiv.swap (p (f x)) (g x)),?_⟩
    intro i hi
    change Equiv.swap _ _ (p (f i))=g i
    by_cases e:f i=f x
    · have k:= (h i hi x (mem_insert_self _ _)).mp e
      rw [e,k,Equiv.swap_apply_left]
    · have ne:i≠x:=fun q=>e (congrArg f q)
      have fi:=hp i ((mem_insert.mp hi).resolve_left ne)
      have ng:g i≠g x:=fun u=>e ((h i hi x (mem_insert_self _ _)).mpr u)
      rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne e) (by rw [fi];exact ng),fi]
theorem jX {l r:Bool} {F:Site->Bool×Fin 35}
    (c: ∀i, (F i).1=color i)
    (eq: ∀a b,F a=F b↔uD l r a b):
    ∃p:Bool->Equiv.Perm (Fin 35),∀i,
      (color i,p (color i) (tag l r i).2)=F i:=by
  have side (s:Bool): ∃p:Equiv.Perm (Fin 35),
      ∀i∈univ.filter (fun i=>color i=s),p (tag l r i).2= (F i).2:=by
    apply gU (fun a=> (tag l r a).2) (fun a=> (F a).2)
    intro i hi j hj
    have col:= (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have tagcol: (tag l r i).1= (tag l r j).1:=col
    have fc: (F i).1= (F j).1:=by rw [c,c,col]
    have te:tag l r i=tag l r j↔uD l r i j:=yV l r i.1 j.1 i.2 j.2
    exact ⟨fun h=>congrArg Prod.snd ((eq i j).mpr (te.mp (Prod.ext tagcol h))),
      fun h=>congrArg Prod.snd (te.mpr ((eq i j).mp (Prod.ext fc h)))⟩
  choose p hp using side
  exact ⟨p,fun i=>Prod.ext (c i).symm (hp _ i (mem_filter.mpr ⟨mem_univ _,rfl⟩))⟩
end aO.aS
namespace aO.aS
def apart (a b:Site):Prop:=
  (a.1.val< b.1.val∧
    (a.1.val+6≠b.1.val∨a.2.val+b.2.val≠4))∨
    (a.1=b.1∧a.2.val< b.2.val)
instance (a b:Site):Decidable (apart a b):=by unfold apart;infer_instance
def yW (a b:Site):=decide (a.2.val+b.2.val≤4)
def wX (a b:Site):ℕ:=if yW a b then a.2.val else 4-a.2.val
def wY (a b:Site):ℕ:=
  if a.1=b.1 then b.2.val-a.2.val
  else wX a b+ (b.1.val-a.1.val)+
    (if yW a b then b.2.val else 4-b.2.val)
def route (a b:Site) (t:ℕ):Site:=
  let bit:=yW a b
  let p:=wX a b
  let span:=b.1.val-a.1.val
  if a.1=b.1 then (a.1,Fin.ofNat 5 (a.2.val+t))
  else if t≤ p then (a.1,Fin.ofNat 5 (if bit then a.2.val-t else a.2.val+t))
  else if t≤ p+span then
    (Fin.ofNat 7 (a.1.val+ (t-p)),if bit then 0 else 4)
  else (b.1,Fin.ofNat 5 (if bit then t-(p+span) else 4-(t-(p+span))))
def oF (a b:Site):Bool:=
  if apart a b then
    let k:=wY a b
    let v:=route a b
    decide (0< k∧k≤9∧v 0=a∧v k=b)&&
      (List.range k).all (fun t=>decide (Step (v t) (v (t+1))))&&
      (List.range (k-1)).all (fun t=>decide (v t≠v (t+2)))
  else true
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem jY (i j:Fin 7) (p q:Fin 5):
    oF (i,p) (j,q)=true:=by
  revert i j p q
  decide+kernel
theorem gV {α:Type*} {adj:α->α->Prop} {F:Site->α}
    (g:wT adj) (h:tV adj F) {a b:Site} (hab:apart a b):
    F a≠F b:=by
  have ok:oF a b=true:=jY a.1 b.1 a.2 b.2
  simp only [oF,if_pos hab,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨pos,short,first,last⟩,walk⟩,nb⟩:=ok
  have e:=qR g h (route a b) (wY a b) pos short walk
    (fun i hi=>nb i (by omega))
  rwa [first,last] at e
theorem oG {α:Type*} {adj:α->α->Prop} {F:Site->α}
    (g:wT adj) (h:tV adj F) (p q:Fin 5) (e:F (6,p)=F (0,q)):
    p.val+q.val=4:=by
  by_contra bad
  exact gV g h (a:=(0,q)) (b:=(6,p))
    (Or.inl ⟨show (0:ℕ)<6 by decide,Or.inr (show q.val+p.val≠4 by omega)⟩) e.symm
theorem qX {α:Type*} {adj:α->α->Prop} {F:Site->α}
    (g:wT adj) (h:tV adj F) {a b:Site}
    (ha:a.1.val<6) (hb:b.1.val<6) (e:F a=F b):a=b:=by
  by_contra ne
  have sep:apart a b∨apart b a:=by
    unfold apart
    have dis:a.1≠b.1∨a.2≠b.2:=by
      by_contra! eq
      exact ne (Prod.ext eq.1 eq.2)
    omega
  exact sep.elim (fun s=>gV g h s e) (fun s=>gV g h s e.symm)
end aO.aS
namespace aO.aF
open aC Finset aO.aK aO.aK.aE
open aO.aK.aH aO.aN
structure oH {α:Type*} (adj farRel:α->α->Prop)
    (F:Fin 7->Fin 5->α):Prop where
  edge: ∀i p j q,aS.Step (i,p) (j,q)->adj (F i p) (F j q)
  distinct: ∀i p j q k r,aS.Step (i,p) (j,q)->aS.Step (j,q) (k,r)->
    ((i,p):aS.Site)≠ (k,r)->F i p≠F k r
  far: ∀i j:Fin 7, (i.val+2=j.val∨j.val+2=i.val)->farRel (F i 0) (F j 4)
theorem oH.immersed {α:Type*} {A D:α->α->Prop}
    {F:Fin 7->Fin 5->α} (pr:oH A D F):
    aS.tV A (fun p=>F p.1 p.2):=
  ⟨fun i j=>pr.edge i.1 i.2 j.1 j.2,
   fun i j k=>pr.distinct i.1 i.2 j.1 j.2 k.1 k.2⟩
def wZ (R:Inc):Prop:= ∀s x z,oD (side R s) x z≤1
def yX (R:Inc):Prop:=
  ¬ ∃S:Finset V,S.card=5∧ ∀i∈S,∀j∈S,i≠j->wU R i j
variable {R:Inc} {x y z a b:Node}
private theorem opp {s t:Bool} (ne:s≠t):t= !s:=by
  cases s<;> cases t<;> simp_all
private theorem same (xa:Adj R x a) (ya:Adj R y a):x.1=y.1:=
  (opp xa.1.symm).trans (opp ya.1.symm).symm
private theorem xA (xa:Adj R x a) (ya:Adj R y a)
    (yb:Adj R y b) (zb:Adj R z b): ¬Far R x z:=by
  have ex:=same xa ya
  have ez:=same zb yb
  intro d
  refine jW (R:=side R x.1) (x:=x.2) (a:=a.2)
    (y:=y.2) (b:=b.2) (u:=z.2) xa.2 ?_ ?_ ?_ d.2
  · rw [ex]
    exact ya.2
  · rw [ex]
    exact yb.2
  · rw [ex,<-ez]
    exact zb.2
private theorem qY (h:sA 35 R) (d:Far R x z) (za:Adj R z a):
    ∃l,Adj R x l∧Far R l a:=by
  have e:side R x.1 z.2 a.2=true:=by
    rw [d.1]
    exact za.2
  obtain ⟨i,hi,far⟩:=bG (oE h x.1) d.2 e
  refine ⟨(!x.1,i), ⟨by simp,hi⟩, ?_, ?_⟩
  · change (!x.1)=a.1
    rw [d.1]
    exact (opp za.1).symm
  · change wU (side R (!x.1)) i a.2
    rw [qU]
    exact far
theorem lP (h:sA 35 R) (perfect:wZ R)
    (d:Far R x y) (e:Far R x z) (ya:Adj R y a) (za:Adj R z a):y=z:=by
  refine Prod.ext (d.1.symm.trans e.1) ?_
  by_contra ne
  have ey:side R x.1 y.2 a.2=true:=by rw [d.1];exact ya.2
  have ez:side R x.1 z.2 a.2=true:=by rw [e.1];exact za.2
  obtain ⟨_,_,_,low⟩:=aV
    (oE h x.1) ne d.2 e.2 ey ez
  have high:=perfect x.1 x.2 a.2
  omega
structure yY (R:Inc) where
  x:Node
  z:Node
  a:Node
  y:Node
  b:Node
  w:Node
  za:Adj R z a
  ya:Adj R y a
  yb:Adj R y b
  wb:Adj R w b
  zy:z≠y
  ab:a≠b
  yw:y≠w
  zw:z≠w
  left:Far R x z
  right:Far R x w
structure Shift (s t:yY R):Prop where
  edge:Adj R s.x t.x
  z:t.z=s.a
  a:t.a=s.y
  y:t.y=s.b
  b:t.b=s.w
theorem jZ (h:sA 35 R) (perfect:wZ R) (s:yY R):
    ∃t,Shift s t:=by
  obtain ⟨l,xl,la⟩:=qY h s.left s.za
  obtain ⟨c,wc,cl⟩:=qY h (tZ s.right) xl
  have lc:=tZ cl
  have bc:s.b≠c:=by
    intro eq
    have lb:Far R l s.b:=eq.symm▸lc
    exact s.ab (lP h perfect la lb (tY s.ya) (tY s.yb))
  have ac:s.a≠c:=by
    intro eq
    have wa:Adj R s.w s.a:=eq.symm▸wc
    exact s.zw (lP h perfect s.left s.right s.za wa)
  exact ⟨⟨l,s.a,s.y,s.b,s.w,c,tY s.ya,tY s.yb,tY s.wb,tY wc,
    s.ab,s.yw,bc,ac,la,lc⟩,xl,rfl,rfl,rfl,rfl⟩
private theorem dF (eq:x.1=y.1) (l:yH (side R x.1) x.2 y.2):
    x≠y∧ ∃a,Adj R x a∧Adj R y a:=by
  obtain ⟨ne,i,ha,hb⟩:=l
  refine ⟨fun he=>ne (congrArg Prod.snd he), (!x.1,i), ⟨by simp,ha⟩, ?_, ?_⟩
  · change y.1≠ !x.1
    rw [eq]
    simp
  · change side R y.1 y.2 i=true
    rw [<-eq]
    exact hb
private theorem qZ (eq:x.1=z.1) (ne:x≠z) (nf: ¬Far R x z)
    (not_two: ∀a,Adj R x a->Adj R z a->False):
    ∃a y b,Adj R x a∧Adj R y a∧Adj R y b∧Adj R z b∧
      x≠y∧a≠b∧y≠z:=by
  have via: ∃m,yH (side R x.1) x.2 m∧yH (side R x.1) m z.2:=by
    by_contra none
    apply nf
    refine ⟨eq,fun e=>ne (Prod.ext eq e), ?_,fun m hm=>none ⟨m,hm⟩⟩
    intro link
    obtain ⟨_,a,xa,za⟩:=dF eq link
    exact not_two a xa za
  obtain ⟨m,first,yJ⟩:=via
  obtain ⟨xy,a,xa,ya⟩:=dF (x:=x) (y:= (x.1,m)) rfl first
  obtain ⟨yz,b,yb,zb⟩:=dF (x:= (x.1,m)) (y:=z) eq yJ
  exact ⟨a,(x.1,m),b,xa,ya,yb,zb,xy,fun he=>not_two b (he▸xa) zb,yz⟩
private theorem lQ (h:sA 35 R) (noFive:yX R):
    ∃i j:V,wU R 0 i∧wU R 0 j∧i≠j∧ ¬wU R i j:=by
  by_contra none
  let D:=univ.filter (fun i=>wU R 0 i)
  have zero: (0:V)∉D:=fun e=> (mem_filter.mp e).2.1 rfl
  apply noFive
  refine ⟨insert 0 D, ?_, ?_⟩
  · rw [card_insert_of_notMem zero,show D.card=4 from jV h 0]
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | inD
  · exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne.symm)).2
  have di:= (mem_filter.mp inD).2
  rcases mem_insert.mp hj with rfl | jD
  · exact (tZ (R:=R) (p:= (false,0)) (q:= (false,i)) ⟨rfl,di⟩).2
  by_contra nf
  exact none ⟨i,j,di,(mem_filter.mp jD).2,ne,nf⟩
theorem iI (h:sA 35 R) (perfect:wZ R) (noFive:yX R):
    ∃s:yY R,s.x.1=false:=by
  obtain ⟨i,j,di,dj,ne,miss⟩:=lQ h noFive
  let root:Node:= (false,0)
  let u:Node:= (false,i)
  let v:Node:= (false,j)
  have du:Far R root u:= ⟨rfl,di⟩
  have dv:Far R root v:= ⟨rfl,dj⟩
  have diff:u≠v:=fun he=>ne (congrArg Prod.snd he)
  obtain ⟨a,y,b,ua,ya,yb,vb,uy,ab,yv⟩:=
    qZ (R:=R) (x:=u) (z:=v) rfl diff (fun e=>miss e.2)
      (fun _ ha hb=>diff (lP h perfect du dv ha hb))
  exact ⟨⟨root,u,a,y,b,v,ua,ya,yb,vb,uy,ab,yv,diff,du,dv⟩,rfl⟩
structure Rung (s:yY R) where
  l:Node
  u:Node
  r:Node
  xl:Adj R s.x l
  ul:Adj R u l
  ur:Adj R u r
  yr:Adj R s.y r
  xu:s.x≠u
  lr:l≠r
  uy:u≠s.y
theorem lR (h:sA 35 R) (perfect:wZ R) (s:yY R):
    Nonempty (Rung s):=by
  have eq:=s.left.1.trans (same s.za s.ya)
  have diff:s.x≠s.y:=fun he=>
    xA (he.symm▸s.ya:Adj R s.x s.a) s.ya s.ya s.za s.left
  have near: ¬Far R s.x s.y:=fun d=>
    s.zy (lP h perfect s.left d s.za s.ya)
  obtain ⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩:=qZ eq diff near
    (fun _ ha hb=>xA ha hb s.ya s.za s.left)
  exact ⟨⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩⟩
def draw {s:yY R} (d:Rung s):Fin 5->Node:=
  ![s.x,d.l,d.u,d.r,s.y]
variable {s t u:yY R}
private theorem uE (d:Rung s) {p q:Fin 5} (e:p.val+1=q.val):
    Adj R (draw d p) (draw d q):=by
  have cases: (p=0∧q=1)∨ (p=1∧q=2)∨
      (p=2∧q=3)∨ (p=3∧q=4):=by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d.xl
  · exact tY d.ul
  · exact d.ur
  · exact tY d.yr
private theorem lS (d:Rung s) {p q:Fin 5} (e:p.val+2=q.val):
    draw d p≠draw d q:=by
  have cases: (p=0∧q=2)∨ (p=1∧q=3)∨ (p=2∧q=4):=by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d.xu
  · exact d.lr
  · exact d.uy
private theorem oI (d:Rung s) (e:Rung t) (f:Shift s t)
    {p:Fin 5} (ep:p=0∨p=4):
    Adj R (draw d p) (draw e p):=by
  rcases ep with rfl | rfl
  · exact f.edge
  · change Adj R s.y t.y
    rw [f.y]
    exact s.yb
private theorem iJ (h:sA 35 R) (perfect:wZ R)
    (d:Rung s) (e:Rung u) (f:Shift s t) (g:Shift t u)
    {p:Fin 5} (ep:p=0∨p=4):draw d p≠draw e p:=by
  rcases ep with rfl | rfl
  · change s.x≠u.x
    intro sameX
    have left:Far R s.x t.a:=by rw [sameX,<-g.z];exact u.left
    have right:Far R s.x t.b:=by rw [f.b];exact s.right
    exact t.ab (lP h perfect left right (tY t.ya) (tY t.yb))
  · change s.y≠u.y
    rw [<-f.a,g.y]
    exact t.ab
private theorem lT (d:Rung s) {l v:Node} (lv:Far R l v)
    (yv:Adj R s.y v):d.l≠l:=by
  intro eq
  have far:Far R d.l v:=eq.symm▸lv
  exact xA (tY d.ul) (tY d.ur)
    (tY d.yr) (tY yv) far
private theorem oJ (d:Rung s) {l v:Node} (xv:Far R s.x v)
    (vl:Adj R v l):d.r≠l:=by
  intro eq
  exact xA d.xl d.ul d.ur (eq.symm▸vl:Adj R v d.r) xv
private theorem rA (d:Rung s) (e:Rung t) (f:Shift s t∨Shift t s)
    {p q:Fin 5} (vert:p.val+1=q.val∨q.val+1=p.val)
    (ep:q=0∨q=4):draw d p≠draw e q:=by
  rcases ep with rfl | rfl
  · have one:p=1:=by omega
    subst p
    change d.l≠t.x
    rcases f with f | f
    · exact lT d t.left (by rw [f.z];exact s.ya)
    · exact lT d t.right (by rw [<-f.b];exact s.yb)
  · have three:p=3:=by omega
    subst p
    change d.r≠t.y
    rcases f with f | f
    · exact oJ d s.right (by rw [f.y];exact s.wb)
    · exact oJ d s.left (by rw [<-f.a];exact s.za)
theorem lU (f:Shift s t) (g:Shift t u):
    Far R s.x u.y∧Far R u.x s.y:=by
  constructor
  · rw [g.y,f.b]
    exact s.right
  · rw [<-f.a,<-g.z]
    exact u.left
private theorem oK {i j:Fin 7} {p q:Fin 5} (e:aS.Step (i,p) (j,q)):
    (i=j∧ (p.val+1=q.val∨q.val+1=p.val))∨
    (p=q∧ (p=0∨p=4)∧ (i.val+1=j.val∨j.val+1=i.val)):=e
theorem xB (h:sA 35 R) (perfect:wZ R)
    (S:Fin 7->yY R) (D: ∀i,Rung (S i))
    (step: ∀i j:Fin 7,i.val+1=j.val->Shift (S i) (S j)):
    oH (Adj R) (Far R) (fun i=>draw (D i)):=by
  have rail (i j:Fin 7) (e:i.val+1=j.val∨j.val+1=i.val):
      Shift (S i) (S j)∨Shift (S j) (S i):=
    e.imp (step i j) (step j i)
  have marks (i j:Fin 7) (e:i.val+2=j.val):
      Far R (S i).x (S j).y∧Far R (S j).x (S i).y:=by
    let m:Fin 7:= ⟨i.val+1,by omega⟩
    exact lU (step i m rfl) (step m j e)
  constructor
  · intro i p j q edge
    rcases oK edge with ⟨rfl,v⟩ | ⟨rfl,ep,r⟩
    · rcases v with v | v
      · exact uE (D i) v
      · exact tY (uE (D i) v)
    · rcases rail i j r with f | f
      · exact oI (D i) (D j) f ep
      · exact tY (oI (D j) (D i) f ep)
  · intro i p j q k r first yJ ne
    rcases oK first with ⟨rfl,v⟩ | ⟨rfl,ep,Gf⟩
    · rcases oK yJ with ⟨rfl,w⟩ | ⟨rfl,eq,Gf⟩
      · have diff:p≠r:=fun he=>ne (congrArg (fun n=> (i,n)) he)
        have jump:p.val+2=r.val∨r.val+2=p.val:=by omega
        rcases jump with a | a
        · exact lS (D i) a
        · exact (lS (D i) a).symm
      · exact rA (D i) (D k) (rail i k Gf) v eq
    · rcases oK yJ with ⟨rfl,v⟩ | ⟨rfl,_,Jq⟩
      · exact (rA (D j) (D i) (rail i j Gf).symm v.symm ep).symm
      · have diff:i≠k:=fun he=>ne (congrArg (fun n=> (n,p)) he)
        have jump: (i.val+1=j.val∧j.val+1=k.val)∨
            (k.val+1=j.val∧j.val+1=i.val):=by omega
        rcases jump with ⟨a,b⟩ | ⟨a,b⟩
        · exact iJ h perfect (D i) (D k) (step i j a) (step j k b) ep
        · exact (iJ h perfect (D k) (D i) (step k j a) (step j i b) ep).symm
  · intro i j e
    rcases e with e | e
    · exact (marks i j e).1
    · exact (marks j i e).2
theorem seven (h:sA 35 R) (perfect:wZ R) (noFive:yX R):
    ∃F:Fin 7->Fin 5->Node,oH (Adj R) (Far R) F∧ (F 0 0).1=false:=by
  obtain ⟨seed,color⟩:=iI h perfect noFive
  let advance (v:yY R):=Classical.choose (jZ h perfect v)
  let chain (n:ℕ):=Nat.rec (motive:=fun _=>yY R) seed
    (fun _ v=>advance v) n
  let S (i:Fin 7):=chain i.val
  let D (i:Fin 7):=Classical.choice (lR h perfect (S i))
  have step (i j:Fin 7) (e:i.val+1=j.val):Shift (S i) (S j):=by
    change Shift (chain i.val) (chain j.val)
    rw [<-e]
    exact Classical.choose_spec (jZ h perfect (chain i.val))
  exact ⟨fun i=>draw (D i),xB h perfect S D step,color⟩
end aO.aF
namespace aO.aF
open aC Finset aO.aK aO.aK.aE aO.aS
variable {R:Inc} {F:Fin 7->Fin 5->Node}
def neighbors (R:Inc) (x:Node):Finset Node:=
  (univ.filter (fun y=>side R x.1 x.2 y=true)).map
    ⟨fun y=> (!x.1,y),fun _ _ e=>congrArg Prod.snd e⟩
lemma degree (h:sA 35 R) (x:Node): (neighbors R x).card≤3:=by
  rw [neighbors,card_map]
  exact ((oE h x.1).rows x.2).le
lemma iK {x y:Node} (e:Adj R x y):y∈neighbors R x:=by
  have opp: ∀s t:Bool,s≠t-> (!s)=t:=by decide
  exact mem_map.mpr ⟨y.2,mem_filter.mpr ⟨mem_univ _,e.2⟩,Prod.ext (opp _ _ e.1) rfl⟩
lemma inner (pr:oH (Adj R) (Far R) F) (u:Fin 7):
    uC (neighbors R) (F u):=by
  intro i j k a b
  have p:Step (u,j) (u,i):=Or.inl ⟨rfl,Or.inr a⟩
  have q:Step (u,j) (u,k):=Or.inl ⟨rfl,Or.inl b⟩
  exact ⟨iK (pr.edge _ _ _ _ p),iK (pr.edge _ _ _ _ q),
    pr.distinct u i u j u k (Or.inl ⟨rfl,Or.inl a⟩) q
      (fun e=> (show i≠k by omega) (congrArg Prod.snd e))⟩
lemma rails (pr:oH (Adj R) (Far R) F) (p:Fin 5) (hp:p=0∨p=4):
    ¬Far R (F 2 p) (F 6 p):=by
  have leg (i j:Fin 7) (e:i.val+1=j.val):Adj R (F i p) (F j p):=
    pr.edge _ _ _ _ (Or.inr ⟨rfl,hp,Or.inl e⟩)
  exact xA (leg 2 3 rfl) (tY (leg 3 4 rfl))
    (leg 4 5 rfl) (tY (leg 5 6 rfl))
theorem shape (h:sA 35 R) (pr:oH (Adj R) (Far R) F):
    ∃l r:Bool,∀a b:Site,F a.1 a.2=F b.1 b.2↔uD l r a b:=by
  have sep:F 6 0≠F 0 4:=by
    intro e
    apply rails pr 0 (Or.inl rfl)
    rw [e]
    exact pr.far 2 0 (Or.inr rfl)
  have sep':F 6 4≠F 0 0:=by
    intro e
    apply rails pr 4 (Or.inr rfl)
    rw [e]
    exact tZ (pr.far 0 2 (Or.inl rfl))
  obtain ⟨l,r,k⟩:=iH _ (degree h) (inner pr 6) (inner pr 0)
    (oG (girth h) pr.immersed) sep sep'
  refine ⟨l,r,?_⟩
  rintro ⟨i,p⟩ ⟨j,q⟩
  change F i p=F j q↔ (i,p)= (j,q)∨ (i=6∧j=0∧fit l r p q)∨
    (i=0∧j=6∧fit l r q p)
  constructor
  · intro e
    by_cases eq: (i,p)= (j,q)
    · exact Or.inl eq
    right
    by_cases first:i=6∧j=0
    · obtain ⟨rfl,rfl⟩:=first
      exact Or.inl ⟨rfl,rfl,(k _ _).mp e⟩
    by_cases last:i=0∧j=6
    · obtain ⟨rfl,rfl⟩:=last
      exact Or.inr ⟨rfl,rfl,(k _ _).mp e.symm⟩
    have ne:i≠j∨p≠q:=by
      by_contra! bad
      exact eq (Prod.ext bad.1 bad.2)
    have sep2:apart (i,p) (j,q)∨apart (j,q) (i,p):=by
      change ((i.val< j.val∧ (i.val+6≠j.val∨p.val+q.val≠4))∨
        (i=j∧p.val< q.val))∨ ((j.val< i.val∧
        (j.val+6≠i.val∨q.val+p.val≠4))∨ (j=i∧q.val< p.val))
      omega
    exact (sep2.elim (fun a=>gV (girth h) pr.immersed a e)
      (fun a=>gV (girth h) pr.immersed a e.symm)).elim
  · rintro (e|⟨rfl,rfl,e⟩|⟨rfl,rfl,e⟩)
    · exact congrArg (fun a:Site=>F a.1 a.2) e
    · exact (k _ _).mpr e
    · exact ((k _ _).mpr e).symm
lemma fJ (pr:oH (Adj R) (Far R) F) (root: (F 0 0).1=false)
    (a:Site): (F a.1 a.2).1=color a:=by
  have next (i j:Fin 7) (p q:Fin 5) (e:Step (i,p) (j,q))
      (u: (F i p).1=color (i,p)): (F j q).1=color (j,q):=by
    have t:= (pr.edge i p j q e).1
    rw [u] at t
    have v:color (i,p)≠color (j,q):=by
      simp only [Step] at e
      by_cases t1: (i.val+p.val)%2=1
      · have t2: (j.val+q.val)%2≠1:=by omega
        simp [color,t1,t2]
      · have t2: (j.val+q.val)%2=1:=by omega
        simp [color,t1,t2]
    have bit: ∀x y z:Bool,x≠y->x≠z->y=z:=by decide
    exact bit _ _ _ t v
  have low (i:Fin 7): (F i 0).1=color (i,0):=by
    induction i using Fin.induction with
    | zero=>exact root
    | succ i ih=>exact next i.castSucc i.succ 0 0 (Or.inr ⟨rfl,Or.inl rfl,Or.inl rfl⟩) ih
  rcases a with ⟨i,p⟩
  change (F i p).1=color (i,p)
  induction p using Fin.induction with
  | zero=>exact low i
  | succ p ih=>exact next i i p.castSucc p.succ (Or.inl ⟨rfl,Or.inl rfl⟩) ih
end aO.aF
namespace aO.aF
open aC aO.aK aO.aK.aE
open aO.aK.aH aO.aN
abbrev Perms:=Bool->Equiv.Perm V
def xC (R:Inc) (p:Perms):=relabel R (p false) (p true)
def lV (p:Perms) (x:Node):Node:= (x.1,p x.1 x.2)
theorem kA (R:Inc) (p:Perms) (s:Bool):
    side (xC R p) s=relabel (side R s) (p s) (p (!s)):=by
  cases s<;> rfl
theorem fK (R:Inc) (p:Perms) (s:Bool) (x y:V):
    wU (side (xC R p) s) x y↔wU (side R s) (p s x) (p s y):=by
  rw [kA]
  exact fH _ _ _ _ _
theorem gW {R:Inc} (p:Perms)
    (h: ∀s (x z:V), (aM.P (side R s) x z).card≤1)
    (s:Bool) (x z:V): (aM.P (side (xC R p) s) x z).card≤1:=by
  change oD (side (xC R p) s) x z≤1
  rw [kA,dE]
  exact h _ _ _
theorem lW {R:Inc} {p:Perms} {x y:Node}
    (e:Adj R (lV p x) (lV p y)):Adj (xC R p) x y:=by
  have flip: ∀i j:Bool,i≠j-> (!i)=j:=by decide
  refine ⟨e.1,?_⟩
  rw [kA]
  change side R x.1 (p x.1 x.2) (p (!x.1) y.2)=true
  rw [flip _ _ (show x.1≠y.1 from e.1)]
  exact e.2
theorem lX {R:Inc} {p:Perms} {x y:Node}
    (e:Far R (lV p x) (lV p y)):Far (xC R p) x y:=by
  refine ⟨e.1,(fK _ _ _ _ _).mpr ?_⟩
  have e':=e.2
  change wU (side R x.1) (p x.1 x.2) (p y.1 y.2) at e'
  rw [<- (show x.1=y.1 from e.1)] at e'
  exact e'
end aO.aF
namespace aO.aF
open aC aO.aK aO.aK.aE
open aO.aK.aH aO.aN aO.aS
def Start (R:Inc) (a b:Bool):Prop:=
  (∀i j,Step i j->Adj R (tag a b i) (tag a b j))∧
  (∀i j:Site,i.1.val+2=j.1.val->
    (i.2=0∧j.2=4∨i.2=4∧j.2=0)->Far R (tag a b i) (tag a b j))
theorem dG {R:Inc} {F:Fin 7->Fin 5->Node}
    (h:sA 35 R) (perfect:wZ R)
    (pr:oH (Adj R) (Far R) F) (root: (F 0 0).1=false):
    ∃ (R':Inc) (a b:Bool),sA 35 R'∧wZ R'∧Start R' a b:=by
  obtain ⟨a,b,eq⟩:=shape h pr
  obtain ⟨p,hp⟩:=jX (F:=fun i=>F i.1 i.2) (fJ pr root) eq
  have spec (i:Site):lV p (tag a b i)=F i.1 i.2:=hp i
  refine ⟨xC R p,a,b,h.perm _ _,gW p perfect,?_,?_⟩
  · intro i j e
    apply lW
    rw [spec,spec]
    exact pr.edge _ _ _ _ e
  · intro i j e pos
    apply lX
    rw [spec,spec]
    rcases pos with ⟨u,v⟩|⟨u,v⟩<;> rw [u,v]
    · exact pr.far _ _ (Or.inl e)
    · exact tZ (pr.far _ _ (Or.inr e))
end aO.aF
namespace aO.aS.aR
open Finset aC aO.aK.aE
abbrev wA:= @aB.wA
abbrev wB:= @aB.wB
abbrev wC:= @aB.wC
abbrev mT:= @aB.mT
abbrev ctz34:= @aB.ctz34
abbrev yI:= @aB.yI
abbrev sG:= @aB.sG
abbrev sH:= @aB.sH
abbrev pN:= @aB.pN
abbrev mW:= @aB.mW
abbrev eQ:= @aB.eQ
abbrev wF:= @aB.wF
abbrev eR:= @aB.eR
abbrev bX:= @aB.bX
abbrev bY:= @aB.bY
abbrev bI:= @aB.bI
abbrev fW:= @aB.fW
abbrev hG:= @aB.hG
abbrev fX:= @aB.fX
abbrev sJ:= @aB.sJ
abbrev sK:= @aB.sK
abbrev sL:= @aB.sL
abbrev fY:= @aB.fY
def mask (x:V):= (1:ℕ)<<<x.val
def bits (b:ℕ):Finset V:=univ.filter (fun i=>b.testBit i.val=true)
@[simp] theorem mem_bits {x:V} {b:ℕ}:
    x∈bits b↔b.testBit x.val=true:=by simp [bits]
@[simp] theorem mem_mask {x y:V}:y∈bits (mask x)↔y=x:=by
  rw [mem_bits,mask,pN,beq_iff_eq,Fin.val_inj]
  exact eq_comm
theorem hit {x:V} {a b:ℕ} (p:x∈bits a) (q:x∈bits b):
    a&&&b≠0:=by
  have bit: (a&&&b).testBit x.val=true:=by
    rw [Nat.testBit_and,mem_bits.mp p,mem_bits.mp q]
    rfl
  intro h
  simp [h] at bit
theorem xD {x:V} {a b:ℕ} (p:x∈bits a) (q:x∈bits b):
    x∈bits (a&&&b):=by
  rw [mem_bits,Nat.testBit_and,mem_bits.mp p,mem_bits.mp q]
  rfl
theorem yZ {x:V} {a b:ℕ}:
    x∈bits (a|||b)↔x∈bits a∨x∈bits b:=by
  simp only [mem_bits,Nat.testBit_or,Bool.or_eq_true]
theorem uF {x:V} {a b:ℕ}:
    x∈bits (wC a b)↔x∈bits a∧x∉bits b:=by
  simp only [mem_bits,wC,aB.wC,Nat.testBit_and,Nat.testBit_xor]
  cases a.testBit x.val<;> cases b.testBit x.val<;> decide
theorem lY {a b:ℕ} (h:wC a b=0):
    bits a⊆bits b:=by
  intro x hx
  by_contra hy
  have m:=uF.mpr ⟨hx,hy⟩
  simp [h] at m
def cap:ℕ->ℕ->ℕ
  | 0,_=>0
  | n+1,b=>if b=0 then 0 else 1+cap n (b&&& (b-1))
theorem zA (n:ℕ) {b:ℕ} (h:b<2^35):
    cap n b=min n (bits b).card:=by
  induction n generalizing b with
  | zero=>simp [cap]
  | succ n ih=>
    rw [cap]
    by_cases hb:b=0
    · subst b
      simp [bits]
    · rw [if_neg hb,ih (lt_of_le_of_lt Nat.and_le_left h)]
      have eq:=bI hb h
      change (bits (b&&& (b-1))).card+1= (bits b).card at eq
      omega
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
structure Table where
  pt:ℕ:=0
  ln:ℕ:=0
def Table.get (a:Table) (s:Bool):ℕ:=if s then a.ln else a.pt
def Table.row (a:Table) (s:Bool) (x:V):=wA 35 (a.get s) x.val
def Table.put (a:Table) (s:Bool) (x y:V):Table:=
  if s then ⟨a.pt,wB 35 a.ln x.val y.val⟩
  else ⟨wB 35 a.pt x.val y.val,a.ln⟩
theorem Table.put_iff (a:Table) (s:Bool) (x y:V) (t:Bool) (i j:V):
    j∈bits ((a.put s x y).row t i)↔
    j∈bits (a.row t i)∨t=s∧i=x∧j=y:=by
  by_cases e:t=s
  · subst t
    have eq: (a.put s x y).get s=wB 35 (a.get s) x.val y.val:=by
      cases s<;> rfl
    simp only [Table.row,eq,mem_bits,eR y.isLt j.isLt,
      Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,true_and]
  · have eq: (a.put s x y).get t=a.get t:=by
      cases s<;> cases t<;> first | rfl | exact (e rfl).elim
    simp only [Table.row,eq,e,false_and,or_false]
def Table.addI (a:Table) (s:Bool) (x y:V):Table:=
  (a.put s x y).put (!s) y x
def Table.addD (a:Table) (s:Bool) (x y:V):Table:=
  (a.put s x y).put s y x
def oL (a:Table) (P:Bool->V->V->Prop):=
  ∀s x y,y∈bits (a.row s x)->P s x y
theorem oL.put {a:Table} {P:Bool->V->V->Prop} (h:oL a P)
    {s:Bool} {x y:V} (hxy:P s x y):oL (a.put s x y) P:=by
  intro t i j hbit
  rcases (Table.put_iff _ _ _ _ _ _ _).mp hbit with old | ⟨rfl,rfl,rfl⟩
  · exact h _ _ _ old
  · exact hxy
def SymmI (a:Table):= ∀s x y,
  y∈bits (a.row s x)↔x∈bits (a.row (!s) y)
theorem SymmI.add {a:Table} (h:SymmI a) (s:Bool) (x y:V):
    SymmI (a.addI s x y):=by
  intro t i j
  simp only [Table.addI,Table.put_iff]
  rw [h t i j]
  cases t<;> cases s<;> simp [and_comm]
structure Data where
  g:Table:= {}
  ban:Table:= {}
  req:Table:= {}
  cut:Table:= {}
def zB (R:Inc):= ∀s (x z:V), (aM.P (side R s) x z).card≤1
structure Ok (R:Inc) (q:Data):Prop where
  valid:sA 35 R
  binary:zB R
  edges:oL q.g (fun s x y=>side R s x y=true)
  banned:oL q.ban (fun s x y=>side R s x y≠true)
  far:oL q.req (fun s x y=>wU (side R s) x y)
  near:oL q.cut (fun s x y=> ¬wU (side R s) x y)
  symm:SymmI q.g
variable {R:Inc} {q:Data} {s:Bool} {x y:V}
theorem lZ (e:wU (side R s) x y):wU (side R s) y x:=
  (tZ (R:=R) (p:= (s,x)) (q:= (s,y)) ⟨rfl,e⟩).2
theorem Ok.addI (h:Ok R q) (e:side R s x y=true):
    Ok R {q with g:=q.g.addI s x y}:=by
  have rev:side R (!s) y x=true:=by rw [qU];exact e
  exact {h with edges:= (h.edges.put e).put rev,symm:=h.symm.add s x y}
theorem Ok.addBan (h:Ok R q) (e:side R s x y≠true):
    Ok R {q with ban:=q.ban.addI s x y}:=by
  have rev:side R (!s) y x≠true:=by rw [qU];exact e
  exact {h with banned:= (h.banned.put e).put rev}
theorem Ok.addD (h:Ok R q) (e:wU (side R s) x y):
    Ok R {q with req:=q.req.addD s x y}:=
  {h with far:= (h.far.put e).put (lZ e)}
theorem Ok.addCut (h:Ok R q) (e: ¬wU (side R s) x y):
    Ok R {q with cut:=q.cut.addD s x y}:=
  {h with near:= (h.near.put e).put (fun d=>e (lZ d))}
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
variable {R:Inc} {q:Data} {s:Bool} {x y:V}
def xE (f:V->Bool):List V->ℕ
  | []=>0
  | x::xs=>if f x then mask x|||xE f xs else xE f xs
theorem mA {f:V->Bool} {xs:List V}:
    x∈bits (xE f xs)↔x∈xs∧f x=true:=by
  induction xs with
  | nil=>simp [xE]
  | cons y ys ih=>
    rw [xE]
    split
    · rw [yZ,mem_mask,ih,List.mem_cons]
      grind
    · rw [ih,List.mem_cons]
      grind
def neighbors (R:Inc) (s:Bool) (x:V):Finset V:=
  univ.filter (fun y=>side R s x y=true)
def wG (R:Inc) (s:Bool) (x:V):Finset V:=
  univ.filter (fun y=>wU (side R s) x y)
theorem Ok.neighbors_card (h:Ok R q) (s:Bool) (x:V):
    (neighbors R s x).card=3:= (oE h.valid s).rows x
theorem Ok.outside_card (h:Ok R q) (s:Bool) (x:V):
    (wG R s x).card=4:=jV (oE h.valid s) x
theorem Ok.subG (h:Ok R q) (s:Bool) (x:V):
    bits (q.g.row s x)⊆neighbors R s x:=
  fun y hy=>mem_filter.mpr ⟨mem_univ _,h.edges s x y hy⟩
theorem Ok.subA (h:Ok R q) (s:Bool) (x:V):
    bits (q.req.row s x)⊆wG R s x:=
  fun y hy=>mem_filter.mpr ⟨mem_univ _,h.far s x y hy⟩
def Table.full (t:Table) (s:Bool) (x:V):Bool:=
  decide (yI (t.row s x)=3)
def Table.room (t:Table) (s:Bool):ℕ:=
  xE (fun x=> !(t.full s x)) (List.finRange 35)
theorem Ok.space (h:Ok R q) (e:side R s x y=true)
    (miss:y∉bits (q.g.row s x)):q.g.full s x=false:=by
  have strict:bits (q.g.row s x)⊂neighbors R s x:=
    ⟨h.subG s x,fun bad=>miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt:=card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt:q.g.row s x<2^35:=mW _ _ _
  rw [Table.full,yI,hG hlt]
  change decide (min 3 (bits (q.g.row s x)).card=3)=false
  exact decide_eq_false (by omega)
def Data.upper (q:Data) (s:Bool) (x:V):ℕ:=
  let old:=q.g.row s x
  if q.g.full s x then old else
    (old|||wC (q.g.room (!s))
      (q.ban.row s x|||sH 35 (q.g.get s) (q.g.get (!s)) x.val))%2^35
theorem uG (q:Data) (s:Bool) (x:V):q.upper s x<2^35:=by
  unfold Data.upper
  dsimp only
  split
  · exact mW _ _ _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem uH {a:ℕ}:x∈bits (a%2^35)↔x∈bits a:=by
  rw [mem_bits,Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,mem_bits]
theorem Ok.subU (h:Ok R q) (s:Bool) (x:V):
    neighbors R s x⊆bits (q.upper s x):=by
  intro y hy
  have edge:= (mem_filter.mp hy).2
  by_cases old:y∈bits (q.g.row s x)
  · unfold Data.upper
    dsimp only
    split
    · exact old
    · exact uH.mpr (yZ.mpr (Or.inl old))
  have rev:side R (!s) y x=true:=by rw [qU];exact edge
  have miss:x∉bits (q.g.row (!s) y):=mt (h.symm s x y).mpr old
  have room:y∈bits (q.g.room (!s)):=by
    apply mA.mpr
    exact ⟨List.mem_finRange _,by rw [h.space rev miss];rfl⟩
  have absent:y∉bits (sH 35 (q.g.get s) (q.g.get (!s)) x.val):=by
    intro hr
    have sub: ∀i j:V, (wA 35 (q.g.get s) i.val).testBit j.val=true->
        side R s i j=true:=fun i j v=>h.edges s i j (mem_bits.mpr v)
    have sym: ∀i j:V, (wA 35 (q.g.get s) i.val).testBit j.val=
        (wA 35 (q.g.get (!s)) j.val).testBit i.val:=by
      intro i j
      exact Bool.eq_iff_iff.mpr (mem_bits.symm.trans ((h.symm s i j).trans mem_bits))
    have no: (wA 35 (q.g.get s) x.val).testBit y.val=false:=by
      apply Bool.eq_false_iff.mpr
      exact fun eq=>old (mem_bits.mpr eq)
    exact fY (oE h.valid s) sub sym edge no (mem_bits.mp hr)
  simp only [Data.upper,h.space edge old,Bool.false_eq_true, ↓reduceIte]
  apply uH.mpr
  apply yZ.mpr
  right
  refine uF.mpr ⟨room,?_⟩
  intro z
  exact (yZ.mp z).elim (fun hz=>h.banned s x y hz edge) absent
def Table.two (g:Table) (s:Bool) (x:V):ℕ:=
  sG 35 (g.get (!s)) 35 (g.row s x)
theorem Ok.two (h:Ok R q) (b:y∈bits (q.g.two s x)):
    x=y∨yH (side R s) x y:=by
  by_cases eq:x=y
  · exact Or.inl eq
  obtain ⟨k,hk,hx,hy⟩:=fX 35 (q.g.get (!s)) 35 (q.g.row s x)
    y.val (mem_bits.mp b)
  let l:V:= ⟨k,hk⟩
  have rev:side R (!s) l y=true:=h.edges (!s) l y (mem_bits.mpr hy)
  rw [qU] at rev
  exact Or.inr ⟨eq,l,h.edges s x l (mem_bits.mpr hx),rev⟩
def Data.possible (q:Data) (s:Bool) (x:V):ℕ:=
  let same:=q.g.two s x
  let four:=sG 35 (q.g.get (!s)) 35 (sG 35 (q.g.get s) 35 same)
  wC (2^35-1) (mask x|||same|||four|||q.cut.row s x)
theorem mB (q:Data) (s:Bool) (x:V):q.possible s x<2^35:=by
  unfold Data.possible wC aB.wC
  exact lt_of_le_of_lt Nat.and_le_left (by omega)
theorem Ok.subP (h:Ok R q) (s:Bool) (x:V):
    wG R s x⊆bits (q.possible s x):=by
  intro y hy
  have hd:= (mem_filter.mp hy).2
  have noTwo:y∉bits (q.g.two s x):=fun b=> (h.two b).elim hd.1 hd.2.1
  have room:y∈bits (2^35-1):=by
    rw [mem_bits]
    exact (by decide+kernel: ∀y:V, (2^35-1:ℕ).testBit y.val=true) y
  refine uF.mpr ⟨room, ?_⟩
  intro bad
  rcases yZ.mp bad with bad | xF
  · rcases yZ.mp bad with bad | four
    · exact (yZ.mp bad).elim (fun b=>hd.1 (mem_mask.mp b).symm) noTwo
    · obtain ⟨l,hl,mid,last⟩:=fX 35 (q.g.get (!s)) 35
        (sG 35 (q.g.get s) 35 (q.g.two s x)) y.val (mem_bits.mp four)
      obtain ⟨k,hk,early,next⟩:=fX 35 (q.g.get s) 35 (q.g.two s x) l mid
      let m:V:= ⟨k,hk⟩
      let z:V:= ⟨l,hl⟩
      have left:=h.two (s:=s) (x:=x) (y:=m) (mem_bits.mpr early)
      have rev:side R (!s) z y=true:=h.edges (!s) z y (mem_bits.mpr last)
      rw [qU] at rev
      by_cases eq:m=y
      · exact noTwo (eq▸ (mem_bits.mpr early:m∈bits (q.g.two s x)))
      have right:yH (side R s) m y:= ⟨eq,z,h.edges s m z (mem_bits.mpr next),rev⟩
      exact left.elim (fun e=>hd.2.1 (e.symm▸right)) (fun a=>hd.2.2 m ⟨a,right⟩)
  · exact h.near s x y xF hd
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
variable {R:Inc} {q:Data} {s:Bool} {x y z b:V}
def Data.low (q:Data) (s:Bool) (x z:V):ℕ:=
  q.req.row s x&&&q.g.row (!s) z
def Data.high (q:Data) (s:Bool) (x z:V):ℕ:=
  q.upper s x&&&q.possible (!s) z
theorem Ok.low (h:Ok R q) (s:Bool) (x z:V):
    bits (q.low s x z)⊆aM.P (side R s) x z:=by
  intro y hy
  rw [Data.low,mem_bits,Nat.testBit_and,Bool.and_eq_true] at hy
  have rev:=h.edges (!s) z y (mem_bits.mpr hy.2)
  change side R (!s) z y=true at rev
  rw [qU] at rev
  exact mem_filter.mpr ⟨mem_univ _,h.far s x y (mem_bits.mpr hy.1),rev⟩
theorem Ok.high (h:Ok R q) (s:Bool) (x z:V):
    aM.L (side R s) x z⊆bits (q.high s x z):=by
  intro b hb
  obtain ⟨edge,far⟩:= (mem_filter.mp hb).2
  have d:wU (side R (!s)) b z:=by rw [qU];exact far
  exact xD (h.subU s x (mem_filter.mpr ⟨mem_univ _,edge⟩))
    (h.subP (!s) z (mem_filter.mpr ⟨mem_univ _,lZ d⟩))
theorem iL {a:ℕ} (lt:a<2^35) (ne:a≠0): (bits a).Nonempty:=by
  have eq:=bI ne lt
  apply card_pos.mp
  change (bits (a&&& (a-1))).card+1= (bits a).card at eq
  omega
theorem zC (q:Data) (s:Bool) (x z:V):q.low s x z<2^35:=
  lt_of_le_of_lt Nat.and_le_left (mW _ _ _)
theorem Ok.noExtra (h:Ok R q)
    (xF:q.high s x z=0∨wC (q.low s x z) (mask y)≠0):
    ¬ (wU (side R s) x y∧side R s y z=true):=by
  intro both
  have mem:y∈aM.P (side R s) x z:=mem_filter.mpr ⟨mem_univ _,both⟩
  rcases xF with none | another
  · have sub:=h.high s x z
    rw [none] at sub
    have p:=card_pos.mpr (show (aM.P (side R s) x z).Nonempty from ⟨y,mem⟩)
    rw [aM.wW (oE h.valid s)] at p
    obtain ⟨l,hl⟩:=card_pos.mp p
    have zero:=sub hl
    simp [bits] at zero
  · have lt:wC (q.low s x z) (mask y)<2^35:=
      lt_of_le_of_lt Nat.and_le_left (zC _ _ _ _)
    obtain ⟨u,hu⟩:=iL lt another
    obtain ⟨low,miss⟩:=uF.mp hu
    exact miss (mem_mask.mpr (card_le_one.mp (h.binary s x z) u (h.low s x z low) y mem))
theorem Ok.forceWitness (h:Ok R q)
    (lower:q.low s x z≠0) (single:wC (q.high s x z) (mask b)=0):
    side R s x b=true∧wU (side R (!s)) z b:=by
  obtain ⟨u,hu⟩:=iL (zC _ _ _ _) lower
  have pos:=card_pos.mpr (show (aM.P (side R s) x z).Nonempty from
    ⟨u,h.low s x z hu⟩)
  rw [aM.wW (oE h.valid s)] at pos
  obtain ⟨w,hw⟩:=card_pos.mp pos
  have eq:w=b:=mem_mask.mp (lY single (h.high s x z hw))
  subst w
  obtain ⟨edge,d⟩:= (mem_filter.mp hw).2
  have far:wU (side R (!s)) b z:=by rw [qU];exact d
  exact ⟨edge,lZ far⟩
def Data.followUpper (q:Data) (s:Bool) (row:ℕ):List V->ℕ
  | []=>0
  | x::xs=>
    let rest:=q.followUpper s row xs
    if row.testBit x.val then q.upper (!s) x|||rest else rest
theorem oM {l:List V} {r:ℕ} (inl:z∈l) (first:z∈bits r)
    (yJ:y∈bits (q.upper (!s) z)):y∈bits (q.followUpper s r l):=by
  induction l with
  | nil=>simp at inl
  | cons u us ih=>
    rw [List.mem_cons] at inl
    rw [Data.followUpper]
    rcases inl with eq | tail
    · subst u
      rw [if_pos (mem_bits.mp first)]
      exact yZ.mpr (Or.inl yJ)
    · split
      · exact yZ.mpr (Or.inr (ih tail))
      · exact ih tail
def Data.ball (q:Data) (s:Bool) (x:V):ℕ:=
  mask x|||q.followUpper s (q.upper s x) (List.finRange 35)
theorem Ok.inBall (h:Ok R q) (a:yH (side R s) x y):y∈bits (q.ball s x):=by
  obtain ⟨_,l,first,yJ⟩:=a
  have rev:side R (!s) l y=true:=by rw [qU];exact yJ
  have u:=h.subU s x (show l∈neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v:=h.subU (!s) l (show y∈neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact yZ.mpr (Or.inr (oM (List.mem_finRange _) u v))
def Data.missing (q:Data) (s:Bool) (x y:V):Bool:=
  q.ball s x&&&q.ball s y==0
theorem Ok.missing (h:Ok R q) (test:q.missing s x y=true):
    wU (side R s) x y:=by
  rw [Data.missing,beq_iff_eq] at test
  have center (u:V):u∈bits (q.ball s u):=yZ.mpr (Or.inl (mem_mask.mpr rfl))
  refine ⟨?_,fun e=>hit (h.inBall e) (center y) test,?_⟩
  · intro eq
    subst y
    exact hit (center x) (center x) test
  · rintro m ⟨a,ne,l,ml,yl⟩
    have rev:yH (side R s) y m:= ⟨ne.symm,l,yl,ml⟩
    exact hit (h.inBall a) (h.inBall rev) test
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
variable {R:Inc} {q:Data} {s:Bool} {x y z:V}
theorem Ok.fill (h:Ok R q) (size:cap 5 (q.possible s x)≤4)
    (inset:y∈bits (q.possible s x)):wU (side R s) x y:=by
  rw [zA _ (mB _ _ _)] at size
  have eq:wG R s x=bits (q.possible s x):=
    eq_of_subset_of_card_le (h.subP s x) (by rw [h.outside_card s x];omega)
  rw [<-eq] at inset
  exact (mem_filter.mp inset).2
theorem Table.row_lt (a:Table) (s:Bool) (x:V):
    a.row s x<2^35:=mW _ _ _
theorem Ok.saturate (h:Ok R q) (size:4≤ cap 4 (q.req.row s x))
    (miss:y∉bits (q.req.row s x)): ¬wU (side R s) x y:=by
  rw [zA _ (Table.row_lt _ _ _)] at size
  have eq:bits (q.req.row s x)=wG R s x:=
    eq_of_subset_of_card_le (h.subA s x) (by rw [h.outside_card s x];omega)
  rw [eq] at miss
  exact fun e=>miss (mem_filter.mpr ⟨mem_univ _,e⟩)
structure Hint where
  op:ℕ
  s:Bool
  x:V
  y:V
  z:V
def Hint.decode (v:ℕ):Hint:=
  ⟨v/85750, (v/42875)%2==1,
    Fin.ofNat 35 (v/1225),Fin.ofNat 35 (v/35),Fin.ofNat 35 v⟩
def xF (q:Data) (s:Bool) (x y z:V):Bool:=
  (q.high s x z==0)|| (wC (q.low s x z) (mask y)!=0)
theorem iM (h:Ok R q) (test:xF q s x y z=true):
    ¬ (wU (side R s) x y∧side R s y z=true):=by
  apply h.noExtra
  simpa [xF] using test
def Hint.apply (q:Data):Hint->Data
  | ⟨0,s,x,y,_⟩=>
    if q.missing s x y then {q with req:=q.req.addD s x y} else q
  | ⟨1,s,x,y,_⟩=>
    if cap 5 (q.possible s x)≤4∧ (q.possible s x).testBit y.val=true
    then {q with req:=q.req.addD s x y} else q
  | ⟨2,s,x,y,_⟩=>
    if 4≤ cap 4 (q.req.row s x)∧ (q.req.row s x).testBit y.val≠true
    then {q with cut:=q.cut.addD s x y} else q
  | ⟨3,s,x,y,z⟩=>
    if (q.g.row s y).testBit z.val=true∧xF q s x y z=true
    then {q with cut:=q.cut.addD s x y} else q
  | ⟨4,s,x,y,z⟩=>
    if (q.req.row s x).testBit y.val=true∧xF q s x y z=true
    then {q with ban:=q.ban.addI s y z} else q
  | ⟨5,s,x,y,z⟩=>
    if q.low s x z≠0∧wC (q.high s x z) (mask y)=0 then
      {q with g:=q.g.addI s x y,req:=q.req.addD (!s) z y}
    else q
  | _=>q
theorem Ok.apply (h:Ok R q) (a:Hint):Ok R (a.apply q):=by
  unfold Hint.apply
  split
  · split
    · rename_i test
      exact h.addD (h.missing test)
    · exact h
  · split
    · rename_i test
      exact h.addD (h.fill test.1 (mem_bits.mpr test.2))
    · exact h
  · split
    · rename_i test
      exact h.addCut (h.saturate test.1 (fun b=>test.2 (mem_bits.mp b)))
    · exact h
  · split
    · rename_i test
      exact h.addCut (fun d=>iM h test.2 ⟨d,h.edges _ _ _ (mem_bits.mpr test.1)⟩)
    · exact h
  · split
    · rename_i test
      exact h.addBan (fun e=>iM h test.2 ⟨h.far _ _ _ (mem_bits.mpr test.1),e⟩)
    · exact h
  · split
    · rename_i test
      have fg:=h.forceWitness test.1 test.2
      exact (h.addI fg.1).addD fg.2
    · exact h
  · exact h
def zD (q:Data) (s:Bool) (x z:V):ℕ->Bool
  | 0=>decide (3< cap 4 (q.g.row s x))
  | 1=>decide (cap 3 (q.upper s x)<3)
  | 2=>decide (4< cap 5 (q.req.row s x))
  | 3=>decide (cap 4 (q.possible s x)<4)
  | 4=>wC (q.req.row s x) (q.possible s x)!=0
  | 5=>decide (1< cap 2 (q.low s x z))
  | 6=> (q.low s x z !=0)&& (q.high s x z==0)
  | _=>false
def Hint.dead (q:Data) (a:Hint):Bool:=zD q a.s a.x a.z a.op
theorem Ok.no_dead (h:Ok R q) (a:Hint) (bad:a.dead q=true):False:=by
  obtain ⟨op,s,x,y,z⟩:=a
  change zD q s x z op=true at bad
  unfold zD at bad
  split at bad
  · have c:= (card_le_card (h.subG s x)).trans_eq (h.neighbors_card s x)
    rw [decide_eq_true_eq,zA _ (Table.row_lt _ _ _)] at bad
    omega
  · have c:= (h.neighbors_card s x).symm.le.trans (card_le_card (h.subU s x))
    rw [decide_eq_true_eq,zA _ (uG _ _ _)] at bad
    omega
  · have c:= (card_le_card (h.subA s x)).trans_eq (h.outside_card s x)
    rw [decide_eq_true_eq,zA _ (Table.row_lt _ _ _)] at bad
    omega
  · have c:= (h.outside_card s x).symm.le.trans (card_le_card (h.subP s x))
    rw [decide_eq_true_eq,zA _ (mB _ _ _)] at bad
    omega
  · have lt:wC (q.req.row s x) (q.possible s x)<2^35:=
      lt_of_le_of_lt Nat.and_le_left (Table.row_lt _ _ _)
    obtain ⟨y,hy⟩:=iL lt (by simpa using bad)
    obtain ⟨m,n⟩:=uF.mp hy
    exact n (h.subP s x (h.subA s x m))
  · have c:= (card_le_card (h.low s x z)).trans (h.binary s x z)
    rw [decide_eq_true_eq,zA _ (zC _ _ _ _)] at bad
    omega
  · simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at bad
    obtain ⟨y,hy⟩:=iL (zC q s x z) bad.1
    exact h.noExtra (y:=y) (Or.inl bad.2) (mem_filter.mp (h.low s x z hy)).2
  · contradiction
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
theorem rB (s:Bool) (x:V): ({}:Table).row s x=0:=by
  cases s<;> simp [Table.row,Table.get,wA,aB.wA]
theorem uI (P:Bool->V->V->Prop):oL {} P:=by
  intro s x y e
  simp [rB] at e
theorem xG {R:Inc} (h:sA 35 R) (b:zB R):Ok R {}:=by
  refine ⟨h,b,uI _,uI _,uI _,uI _,?_⟩
  change SymmI {}
  intro s x y
  simp [rB]
theorem uJ {R:Inc} {q:Data} (h:Ok R q) (s:Bool) (x y f:V)
    (fy:f≤ y) (e:side R s x y=true)
    (emptyB:q.ban= {}) (emptyC:q.cut= {})
    (unusedG: ∀u v:V,v∈bits (q.g.row (!s) u)->u< f)
    (unusedD: ∀u v:V,v∈bits (q.req.row (!s) u)->u< f∧v< f):
    ∃R',Ok R' {q with g:=q.g.addI s x f}:=by
  let p:Perms:=fun t=>if t=s then Equiv.refl V else Equiv.swap f y
  have fixed (u:V):p s u=u:=by simp [p]
  have swap (u:V) (lt:u< f):p (!s) u=u:=by
    have ne: (!s)≠s:=by cases s<;> decide
    simp only [p,if_neg ne]
    exact Equiv.swap_apply_of_ne_of_ne lt.ne (lt.trans_le fy).ne
  have dirs (t:Bool):t=s∨t= !s:=by
    cases t<;> cases s<;> decide
  have old:Ok (xC R p) q:=by
    refine ⟨h.valid.perm _ _,gW p h.binary,?_,?_,?_,?_,h.symm⟩
    · intro t u v hit
      have inc:side R t u v=true:=h.edges _ _ _ hit
      rw [kA]
      change side R t (p t u) (p (!t) v)=true
      rcases dirs t with st|et
      · subst t
        rw [fixed,swap v (unusedG v u ((h.symm _ _ _).mp hit))]
        exact inc
      · subst t
        rw [Bool.not_not,swap u (unusedG u v hit),fixed]
        exact inc
    · rw [emptyB]
      exact uI _
    · intro t u v hit
      have far:=h.far _ _ _ hit
      apply (fK R p t u v).mpr
      rcases dirs t with st|et
      · subst t
        rw [fixed,fixed]
        exact far
      · subst t
        obtain ⟨a,b⟩:=unusedD u v hit
        rw [swap _ a,swap _ b]
        exact far
    · rw [emptyC]
      exact uI _
  refine ⟨xC R p,old.addI ?_⟩
  have ne: (!s)≠s:=by cases s<;> decide
  rw [kA]
  change side R s (p s x) (p (!s) f)=true
  have fresh:p (!s) f=y:=by simp [p,ne]
  rw [fixed,fresh]
  exact e
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF Finset
def xH (g a:Table):Data:= {g:=g,req:=a}
def Table.below (g:Table) (s:Bool) (f:V):Bool:=
  g.get s>>> (35*f.val)==0
def rC (g a:Table) (s:Bool) (f:V):Bool:=
  g.below (!s) f&&a.below (!s) f&&
    (List.finRange 35).all (fun i=>a.row (!s) i>>>f.val==0)
theorem oN {m k v:ℕ} (test:m>>>k=0) (hit:m.testBit v=true):
    v< k:=by
  by_contra bad
  have eq: (m>>>k).testBit (v-k)=true:=by
    rw [Nat.testBit_shiftRight,show k+ (v-k)=v by omega]
    exact hit
  simp [test] at eq
theorem Table.below_bound {g:Table} {s:Bool} {f u v:V}
    (test:g.below s f=true) (hit:v∈bits (g.row s u)):u< f:=by
  rw [Table.below,beq_iff_eq] at test
  rw [mem_bits,Table.row,eQ _ _ _ _ v.isLt] at hit
  have less:=oN test hit
  change u.val< f.val
  omega
inductive Goal where
  | query (g a:Table) (q:Data)
  | choices (g a:Table) (s:Bool) (x:V) (left:ℕ)
def Goal.has:Goal->Prop
  | .query g a q=> ∃R,Ok R (xH g a)∧Ok R q
  | .choices g a s x left=>
    ∃y∈bits left,∃R,Ok R (xH (g.addI s x y) a)
def oO (g:Table) (q:Data) (s:Bool) (x:V):ℕ:=
  wC (q.upper s x) (g.row s x)
def mC (m:ℕ):Option V->ℕ
  | none=>m
  | some f=> (m%2^f.val)|||mask f
def ready (g a:Table) (s:Bool) (x:V) (fresh:Option V):Bool:=
  (!g.full s x)&&match fresh with
    | none=>true
    | some f=>rC g a s f
theorem oP {g a:Table} {q:Data} {s:Bool} {x:V} {f:Option V}
    (h: (Goal.query g a q).has) (ok:ready g a s x f=true):
    (Goal.choices g a s x (mC (oO g q s x) f)).has:=by
  obtain ⟨R,base,hq⟩:=h
  unfold ready at ok
  rw [Bool.and_eq_true] at ok
  have short: (bits (g.row s x)).card<3:=by
    have lt:g.row s x<2^35:=mW _ _ _
    by_contra! big
    have full:g.full s x=true:=by
      rw [Table.full,yI,hG lt]
      change decide (min 3 (bits (g.row s x)).card=3)=true
      exact decide_eq_true (by omega)
    have no:=ok.1
    simp [full] at no
  have existsEdge: ∃y∈neighbors R s x,y∉bits (g.row s x):=by
    by_contra! allEdges
    have sub:neighbors R s x⊆bits (g.row s x):=fun y hy=>allEdges y hy
    have le:=card_le_card sub
    rw [hq.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩:=existsEdge
  have edge:= (mem_filter.mp inc).2
  have cand:y∈bits (oO g q s x):=uF.mpr ⟨hq.subU _ _ inc,miss⟩
  cases f with
  | none=>exact ⟨y,cand,R,base.addI edge⟩
  | some f=>
    by_cases lt:y< f
    · have m:y∈bits (oO g q s x%2^f.val):=by
        rw [mem_bits,Nat.testBit_mod_two_pow,decide_eq_true (show y.val< f.val from lt),
          Bool.true_and]
        exact mem_bits.mp cand
      exact ⟨y,yZ.mpr (Or.inl m),R,base.addI edge⟩
    · have test:rC g a s f=true:=ok.2
      rw [rC,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at test
      refine ⟨f,yZ.mpr (Or.inr (mem_mask.mpr rfl)),?_⟩
      exact uJ base s x y f (le_of_not_gt lt) edge rfl rfl
        (fun _ _ hit=>Table.below_bound test.1.1 hit)
        (fun u v hit=> ⟨Table.below_bound test.1.2 hit,
          oN (beq_iff_eq.mp (test.2 u (List.mem_finRange u))) (mem_bits.mp hit)⟩)
inductive zE where
  | done
  | close (why:ℕ)
  | derive (why:ℕ) (tail:zE)
  | fork (s:Bool) (x:V) (f:Option V) (children:zE)
  | takeChoice (y:V) (zM rest:zE)
def zE.check:zE->Goal->Bool
  | .done, .choices _ _ _ _ left=>left==0
  | .close why, .query _ _ q=> (Hint.decode why).dead q
  | .derive why tail, .query g a q=>tail.check (.query g a ((Hint.decode why).apply q))
  | .fork s x f children, .query g a q=>
    ready g a s x f&&children.check (.choices g a s x (mC (oO g q s x) f))
  | .takeChoice y zM rest, .choices g a s x left=>
    let new:=g.addI s x y
    zM.check (.query new a (xH new a))&&
      rest.check (.choices g a s x (wC left (mask y)))
  | _,_=>false
theorem zE.reject (p:zE) {goal:Goal} (good:p.check goal=true)
    (has:goal.has):False:=by
  induction p generalizing goal with
  | done=>
    cases goal with
    | query=>simp [zE.check] at good
    | choices g a s x left=>
      obtain ⟨y,hit,_⟩:=has
      have eq:left=0:=by simpa [zE.check] using good
      simp [eq] at hit
  | close why=>
    cases goal with
    | choices=>simp [zE.check] at good
    | query g a q=>
      obtain ⟨R,_,hq⟩:=has
      exact hq.no_dead (Hint.decode why) good
  | derive why tail ih=>
    cases goal with
    | choices=>simp [zE.check] at good
    | query g a q=>
      obtain ⟨R,hg,hq⟩:=has
      exact ih (goal:= .query g a ((Hint.decode why).apply q)) good ⟨R,hg,hq.apply _⟩
  | fork s x f children ih=>
    cases goal with
    | choices=>simp [zE.check] at good
    | query g a q=>
      rw [zE.check,Bool.and_eq_true] at good
      exact ih good.2 (oP has good.1)
  | takeChoice y zM rest leftIH rightIH=>
    cases goal with
    | query=>simp [zE.check] at good
    | choices g a s x left=>
      obtain ⟨u,hit,R,branchOK⟩:=has
      simp only [zE.check,Bool.and_eq_true] at good
      by_cases eq:u=y
      · subst u
        exact leftIH good.1 ⟨R,branchOK,branchOK⟩
      · exact rightIH good.2 ⟨u,uF.mpr ⟨hit,fun h=>eq (mem_mask.mp h)⟩,R,branchOK⟩
def xI (p:zE) (q:Data):Bool:=p.check (.query q.g q.req q)
theorem iN {p:zE} {g a:Table} {R:Inc}
    (good:xI p (xH g a)=true) (h:Ok R (xH g a)):False:=
  p.reject (goal:= .query g a (xH g a)) good ⟨R,h,h⟩
end aO.aS.aR
namespace aO.aS.aR
def zF:ℕ->ℕ->zE
  | 0,_=> .done
  | d+1,n=>
    if n=0 then .done else
    match n%4 with
    | 0=> .close ((n>>>2)-1)
    | 1=> .derive ((n>>>2)%524288) (zF d (n>>>21))
    | 2=>
      let v:= (n>>>2)%128
      let f:= (n>>>9)%64
      .fork (decide (35≤ v)) (Fin.ofNat 35 v)
        (if h:f<35 then some ⟨f,h⟩ else none) (zF d (n>>>15))
    | _=>
      let width:= (n>>>8)%262144
      .takeChoice (Fin.ofNat 35 ((n>>>2)%64))
        (zF d ((n>>>26)% (1<<<width)))
        (zF d (n>>> (26+width)))
end aO.aS.aR
namespace aO.aS.aR
open aC aO.aK aO.aK.aE aO.aF
def uK:List (Site×Site):=
  [((0,0),(0,1)),((0,1),(0,2)),((0,2),(0,3)),((0,3),(0,4)),
   ((0,0),(1,0)),((0,4),(1,4)),((1,0),(1,1)),((1,1),(1,2)),
   ((1,2),(1,3)),((1,3),(1,4)),((1,0),(2,0)),((1,4),(2,4)),
   ((2,0),(2,1)),((2,1),(2,2)),((2,2),(2,3)),((2,3),(2,4)),
   ((2,0),(3,0)),((2,4),(3,4)),((3,0),(3,1)),((3,1),(3,2)),
   ((3,2),(3,3)),((3,3),(3,4)),((3,0),(4,0)),((3,4),(4,4)),
   ((4,0),(4,1)),((4,1),(4,2)),((4,2),(4,3)),((4,3),(4,4)),
   ((4,0),(5,0)),((4,4),(5,4)),((5,0),(5,1)),((5,1),(5,2)),
   ((5,2),(5,3)),((5,3),(5,4)),((5,0),(6,0)),((5,4),(6,4)),
   ((6,0),(6,1)),((6,1),(6,2)),((6,2),(6,3)),((6,3),(6,4))]
def rD:List (Site×Site):=
  [((0,0),(2,4)),((0,4),(2,0)),((1,0),(3,4)),((1,4),(3,0)),
   ((2,0),(4,4)),((2,4),(4,0)),((3,0),(5,4)),((3,4),(5,0)),
   ((4,0),(6,4)),((4,4),(6,0))]
def zG (w:Site×Site):Prop:=
  w.1.1.val+2=w.2.1.val∧
    (w.1.2=0∧w.2.2=4∨w.1.2=4∧w.2.2=0)
instance (w:Site×Site):Decidable (zG w):=by unfold zG;infer_instance
lemma uL: ∀w∈uK,Step w.1 w.2:=by decide+kernel
lemma oQ: ∀w∈rD,zG w:=by decide+kernel
def place (dist:Bool) (a b:Bool) (q:Data) (w:Site×Site):Data:=
  let x:=tag a b w.1
  let y:=tag a b w.2
  if dist then {q with req:=q.req.addD x.1 x.2 y.2}
  else {q with g:=q.g.addI x.1 x.2 y.2}
def seed (a b:Bool):Data:=
  rD.foldl (place true a b) (uK.foldl (place false a b) {})
theorem Ok.fold {R:Inc} {q:Data} {α:Type} (f:Data->α->Data)
    {l:List α} (h:Ok R q)
    (step: ∀w∈l,∀t,Ok R t->Ok R (f t w)):Ok R (l.foldl f q):=by
  induction l generalizing q with
  | nil=>exact h
  | cons x xs ih=>
    exact ih (step x (by simp) q h) (fun w hw=>step w (List.mem_cons_of_mem _ hw))
theorem xJ {R:Inc} (h:sA 35 R) (binary:zB R) (a b:Bool)
    (edges: ∀i j,Step i j->Adj R (tag a b i) (tag a b j))
    (cross: ∀i j:Site,i.1.val+2=j.1.val->
      (i.2=0∧j.2=4∨i.2=4∧j.2=0)->Far R (tag a b i) (tag a b j)):
    Ok R (seed a b):=by
  have first:Ok R (uK.foldl (place false a b) {}):=by
    apply Ok.fold _ (xG h binary)
    intro w hw q hq
    exact hq.addI (edges _ _ (uL w hw)).2
  apply Ok.fold (place true a b) (l:=rD) first
  intro w hw q hq
  obtain ⟨dist,ends⟩:=oQ w hw
  exact hq.addD (cross _ _ dist ends).2
end aO.aS.aR
namespace aO.aS.aR
open aO.aK.aE
def xK:zE:=zF 44 0x1a3e80e6e7cf373d61af6afde4d15ab8800fcd6d37800a76765bc006831b0da003e57d76d00244b6b328014b57551c00ba31b036006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uM:xI xK (seed true false)=true:=by
  decide+kernel
theorem uN {R:Inc} (h:Ok R (seed true false)):False:=
  iN (p:=xK) (g:= (seed true false).g)
    (a:= (seed true false).req) uM h
end aO.aS.aR
namespace aO.aS.aR
open aO.aK.aE
def xL:zE:=zF 44 0x1a3e80e64eaf327461d48afb89915126800fcd6d38800a76765c4006831b0d6003e57d76b00244b6b328014b57552400ba31b03a006757d7090038cb6b03801ef575484010c29a83e009053d305004d4969008029347444c015e21a02200b954d45d0061c9e9ad803374b494c01b023a2a2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uO:xI xL (seed false true)=true:=by
  decide+kernel
theorem uP {R:Inc} (h:Ok R (seed false true)):False:=
  iN (p:=xL) (g:= (seed false true).g)
    (a:= (seed false true).req) uO h
end aO.aS.aR
namespace aO.aS.aR
open aO.aK.aE
def xM:zE:=zF 91 (Jr 0 [0,0xf5893056ae22a24d000fe1f516500675d000a9ef45683700f3b30a1d41e8f414079df43cdd198f3cac3714767caaff4459e53cf77347a253b271fd84d72bf8cc4768922df01159e68a8d945426a00e6b1bc46008e9dea77e805209bccd0ea0f47a0a031e795e894ec26b960ea622df01151b2801cec6e91803647370f401c6bdc2f20103e0,929,976,0,0x60e0790076cf703c808087f,86,2082,0,0x2fac57833e2916ddc8007eefde8b8d6660eb3267aa773d180580d8ebf793400937374f4008abdc0f20065df,302,344,0,0x1efbc8013e7b7de4018c39b87600d05ddf6101718ded8b80bb56b683405ef33b2060301dede5701860eeea680c597371bc064137b6de032adada6d019a8cecb680cfd6361ac06932faed60353d6d66901af0aeab480da163607406e52fae36037cd6d60901c38aea8380e45535084073727a63e03a5d2d20501d808e88080ee943404c07891f9e2203ced4d45d01ec89e9ad80f8d4b494c07db23a2a2])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uQ:xI xM (seed true true)=true:=by
  decide+kernel
theorem uR {R:Inc} (h:Ok R (seed true true)):False:=
  iN (p:=xM) (g:= (seed true true).g)
    (a:= (seed true true).req) uQ h
end aO.aS.aR
namespace aO.aS.aR
open aO.aK.aE
def xN:zE:=zF 142 (Jr 0 [0,0xf457805e21a00153bf3be80597ba00153be8ad80009da001541ea79200f502079f5000fe0f64860104dd059b08007f0f53bf402c4cdf06b74596b25f79e3242cf2c97ba47b25e2185d6eead1f6018823a0991a0b882cd840a1e200c0900595a,55,383,0,0x18e74597326005e31fccf2ec,234,383,0,0xbc27600d99d,203,896,0,0x51619e592f746c,329,896,0,0x286acf2ec,234,383,0,0x1784e401b339c0c201da20e03d5a9526d4a8bd6ec5d981acbc7a60e11b05d6,73,354,0,0x618dfdf,228,251,0,0x35e7,50,967,0,0xa9517cfdfb6a3a1d421cf446b6532e3a798d97b68cab2e767cdb0b88580620bfe4745e9c20b361050648176140a1e203e59006e,56,1434,0,0x152a4f9fbf6d474ba8435e88d6ca639,57,467,0,0x4b,234,467,0,0x2ef1f80d2d7,50,2325,144,975,0,0x3c8ba,201,996,249,975,54,467,164,996,63,975,0,0x53f021f8d,346,4374,0,0x992f10c2e94,340,4374,214,383,297,4374,0,0xb,329,896,51,4374,216,383,2534,4374,0,0xbc08e089fdfdf6d045509,76,8898,0,0xb26600fff407cb2001fbdfecf700aaa3292b95b612d6f7f41ed4b855e1bf3bcf445f7615ebaf059d3ccacb81c65474a2f4e107b0c814a5401655778ac00f3bbc47d38b6c2516f80f917d6b7bfba35c90030,132,446,0,0x79fb,48,467,0,0xea0ff45e9c205295006415dd2b00774d,979,980,0,0xbc0da01fedf,977,1021,0,0x7efb6803e3,983,2042,0,0x7efb6803e3677db4080f01ba3a0cd35ede73066ecb7a51a00155480054f,76,13268,181,8826,0,0x28d0022badf9fd74a82b2729de3244cf7927ba46b2714586672ea36b5ff23a3a00d1a0fe82832407cb20325100595a,53,383,0,0x62074a83327329e31fecf7b5,234,383,142,8826,104,896,0,0x51659ef24f746a,329,896,0,0x286ccf7b5,234,383,98,8826,0,0x1d6a5d5b52e8f5bb276859b2f1e58388ac177c,71,354,0,0x618dfdf,228,251,0,0x35e7,50,967,0,0x152e8f9b196d4743a708,54,7851,0,0x99a65ec932866d865d4ecad2,51,7363,0,0x13c9,71,7363,0,0x3275,57,7851,52,467,0,0x6f9b196d474ba708,54,7851,0,0x266997b24ca178,234,467,0,0x2ef1e80d2d7,50,2325,144,975,0,0xf2c,225,996,231,975,52,467,184,996,53,8826,0,0x2810fc7f7dc40892a,102,4415,0,0x6ef011919050648007f0f000344d4fd65e3cb18f2,52,2343,0,0xfff900251c,170,174,0,0x21c26200711d,167,478,0,0x52,51,3426,117,478,92,174,0,0x10e13100388e7030804248380fd52705a9380f917345e9c203251012d9fdf,123,146,0,0x3487b78f550031a8016f5b9375920b3c6cd90904f96177c8b9b0cce57dc4c8bd38459e4a0a0c901a09ddd,291,314,0,0x3bc7f7db403f2a7ba3a066458,413,6571,0,0x9938a2c3316,340,6571,214,383,298,6571,0,0x5,329,896,52,6571,215,383,2701,6571,0,0xa3,89,6093,0,0x265e3cb17bf,52,2948,0,0x3fdb,68,6093,128,174,0,0x87097,61,6571,133,478,0,0x2,55,2821,118,478,91,174,0,0x87097,478,6571,0,0x4c845f,57,6257,0,0x56,229,6571,180,314,93,6571,0,0x17df4906752f6f37833d25,77,6653,55,13360,0,0x307a77e8029048143c4003f7bfd058010686523335e4415a2ee8341770d0f3d1185be098ec5ca7615dba667598314c9f7c459e4a0cfd101fb8802cab6f14801e77788fa5168bba2dde9f2c88d791074b93202c4,131,446,0,0xf35d4cc18a64fbe3a70491679280fdc401905b74a401dd3,979,980,0,0x2fc0de01fedf,977,2001,0,0x7efb7803e3,982,2042,0,0x7f7dbc01f1afbede04079ede710208eaee8e810b407746c3c4ebbea2ca00d0ea001523baea1e429c,75,109,0,0x13a879776,89,20018,89,1492,0,0x17d28d000af04002a7f8bac121bc9b0b82d1c78c810224006a53d15b0001a44002a077c6c008dbdbc5600511ddd29002daf711f3843e7645c8f20dbd9001541de770040aef11f3843e767615e3d8ed5d782ccb81c4007f0775dc0163a9bae6c6f8ce37c575082bd1805953b8ca5135fbc9a2dbb900fc5c,733,946,0,0x39b8e600bc14dc,184,987,0,0x1f98aee38b1e3738f1b5d3834ca53779e26b281b97dc4c8b6ee408f66,89,4744,1931,2231,0,0x37b6e201fd55db,182,2272,0,0x31d6476d3445c839ed7660143c200153bea2ca00ceba00153dd456b005be37ee0181b38c08d35b1f2327f11d5a60beeda7240038a4adc5254e291a5c57f2e2195bf702f467a76cae3ab4a5d50d6c035f74a4c3a5221d15a8d055b68220b3dbcd9e98acf021671d5,52,1188,0,0x31d2eda4974b8f2fe7317f0d8bf793746b5a3b8a91db3c8bccf40f73202f0900e71ff53ca807ff903dcc8007ea6f98afdbdba52219e98ae971e460cc20243bdbc46aac58d561940d2020277c1eac5a011c62001523c0ea01571f,70,109,0,0x2fba805c97b79fc02f939bc4a0197dd,1505,1589,0,0xbba4a017c9ede7f00c36e6e9280cbd77,61,39109,0,0x43bac2034a98,423,3396,0,0x5,77,1807,0,0xbc,308,1807,0,0xa9,230,1807,0,0x5b,58,1807,0,0x2f5fb7a,869,3396,1150,1589,230,3396,0,0x2fbace06b6dcdc4d03608dedb881b2d7370740dab2,65,42642,0,0x5d,135,7092,64,477,0,0xffac4440294af35db6bc983a2b919e49cf44845fe7522f4e116f808159a40aaa,54,19061,0,0x171d004e9ede73002c6b6f8da9ed03cefa1bdf5cecf956b466aff445eee68f5ea26081a2ff3a9d2e3c8b7c0407cb20170b9be4a00d39e,67,804,0,0x2,134,804,0,0x3960f448476605,73,846,0,0x1e7d,97,846,0,0x723dbce6006356de,291,846,0,0x616e6f128069c,69,2127,0,0x79bac201c2,71,2236,0,0x7bc4c989b30295670c81e7d40a52b5e4c1aafecf749d669a33d121180d8ebfcea45be022cb5102d6,77,1845,0,0x1bdbfbee600691ede610039ab7f673c00302c95c6762ddb5d5fdeedd8cc6e061801baf059d29228468c405e12007e29ba3600d41ddd7d006f2dee9a80ac5,73,6479,2712,2783,0,0x17dd6702c22d,136,12767,124,2892,0,0xb8,797,2892,79,804,1131,2892,0,0x27,75,999,320,2892,0,0x169,142,2892,0,0x5,217,5675,2588,2783,0,0xbeeb38161167751c1654b9b89a0b349cdc1d059f6dedb682d244,68,2920,0,0x2ffb3a4eeef6c976c45be022a47d001a56,66,11781,0,0x3,63,27999,0,0x2f,66,11849,0,0x2,66,19009,0,0xbefa4800db6,74,41604,171,245,0,0x177db4011eb,75,41890,170,286,0,0x76f3680104,248,572,0,0x3b79b4008233bcda01289ddd6f00996e6e30804f453746c02f237b69a01835cdc1d00c6c06e108dab76fda53e02d1e4002a77d58b4023464002a7ba77b2001c77001330499581b38b5f1b654aaba8df17f08ee4ca770fbb387dd5c3eccb818f5bf7b38009de7948ed44c75424ba8dd57fdbae9488745723a2b51a0afad044067a62b3c9399e042cdebd79e26b281b993ef8ed5a574b8f3a35ad7e0febeeb55f7132392ed1c8188b31a40f61a0083500e71ff53ca00811103d868007e9ef9ab0011ba2b519e042e8d6b4631f,51,15278,0,0x7ef5abf54823d2404ef8,72,26430,48,15278,65,26539,49,16867,0,0x1402f937bc4e0197dd,1505,1589,0,0xbba4e017c9ede7d00c36dee9380cbd,69,59304,0,0x877584069539e993c008f4a03e59000fe1e310f885fe68ed1242346354cc9e8c2ec128e5fd50afba3d17a708150e406902007ebdbcda004993,63,25214,0,0x7fc622c10cdb9d15b8f3be960363a2cb51001fd5df6d001d8f7afdd40294a80fdc6de173d1249d3348cfb594685120e0c501f2c801a4aef36802010384d401e1c1c076b0f60d87af7b6efb0bc8d841908e3c642564a0408901251fdf,186,209,0,0xd95ede3758c336c6193d6e8dd6e18cfb6a63da23dde49edbbec3a91619d3b0bc8d8542ac20c85ff6ea3b5ed1c78c8150e40811203e5901c75ddd,414,440,0,0x6355ddd71011fce6e0e80927,72,19072,0,0xdd62210143c37cfd9be7eaeb36c651ecba79b5e6b70e9e6b7457233c93995382c3a9145e9c,52,10474,0,0x120d4016567791c00e939b83a007edddd6d004489fcc964d41e88a91f40aaa2002a01b84206501a,422,6490,0,0xb,77,4901,0,0xba,330,4901,0,0x5c,208,4901,0,0xa1,60,4901,0,0xb60022,868,6490,1151,1589,270,6490,0,0x46,124,6490,0,0x169,159,6490,0,0x2fd,153,6490,0,0x2e4334b,223,6490,0,0x2ecaf4491,78,6490,0,0x4e,101,6490,0,0x5,562,6490,0,0xac7b21,161,6050,0,0xba,249,6490,304,440,329,6490,0,0xdb,213,6490,0,0x6,272,6490,0,0x5dd650660ee6e26833306f6dcc19acb7b6360ce0,74,55961,0,0x2,73,13280,0,0x19b8f1a5239d291accbcb65474bb17290162680126efd756c1516c80054e,94,40909,63,3315,0,0x5c5894113a4d1b3dc802bc6a9883d1859824d6bfa7e45e9c202df10034cede6d62dc3746bb32802d167928020d401a977ee1106cfa57591dbdf6b19a9fae9490746bb32a55994016e8d6b,52,44028,0,0x5be20083500498edd,122,466,0,0x1ded6de29007fae,68,4273,846,958,0,0x1ddd2900748b6e94807e467751c0428b1ba060249da,859,2369,0,0x49,952,2369,384,958,84,2369,0,0x6,80,2369,0,0x177594096ab9b86204bf98,953,4888,0,0x2,957,4888,358,958,1053,4888,932,2369,384,958,220,4888,0,0x5e04bf97dd4904d06e6e26826ac6f6c6c136ab7b6de09bf,80,52677,0,0x1f4109db715938268b77a4571720034a,65,52808,0,0x17,64,70470,0,0x17,67,23555,0,0x5,66,5455,0,0x9df47001b6c,75,25190,167,245,0,0x5f7dbc011eb,77,25476,168,531,0,0x76f3780104,247,572,0,0x3dbcde004117de6f00944eeeb6,64,24877,0,0x5ee8e,69,24877,70,32291,0,0x1f1b613dbcd9382ae971e45717202f09001f98,148,152,0,0x2fbace0060dcdc7100358dedb0801d573707400ff2,70,38502,0,0x2ea2b5802aa9c656ce972c654e0afde4d17a7080bc2400a86,64,194,0,0x3,127,194,0,0x5f719c00ebb7b6da00801cdc1d004529ee1080a916f6c6c055d03b63e501a1ada6b28122cecb5940ba6361a4a071afaed250431ada2d2826acec969415e5b595ca0c3b1b02e506c17d70d283b2b,66,47943,0,0x5,72,26402,0,0x762343807c23661506fd6800a91,65,17144,67,62826,0,0xb7880c0082c3c2f6004ba0e07b002aefefbfaba013e093dd782ccb81c611f3a05295007f9ede,143,167,0,0x6a587c5fc80f6c76cf8b367c55b3e26ce3bd7b27c309401d782cf687e65c0e314f058406e8de2b40b01a009db5c26e0108e0,197,382,0,0x78dccb81c,50,361,0,0x2222d701b80577,70,18350,0,0x7b886181747dafcf1115bd0806277ae3a37f47dbfa10ecacf467e83ea2f9edb1ce089f76fefb0dc91ef846cb81c61f8930d7b5d29108e42f460baa06901007912de77004a2c6f9a8080b7,67,1975,561,660,0,0x11a80a9f7775d405642fbc4e02cd5d,2782,2827,0,0x3bba4e02bc57dd2702cd2e6e14816926f6c8c0b5db5b42e05b919d90d02e1ae6e2b817366f6d340bafa9b6de05f3,79,25962,5934,6050,0,0x1ada6f02f10a6d3782f976,68,60152,0,0x5eb5d980cda1a7d5ad3eac7b26fafb9b992bd2ebc0664fbe325841840ba8a98840313a0088a9bade005f9c,306,340,0,0x26f005a4e,65,6839,0,0x2fb80600cfdbdb23006d0d6d0e803916764d401dd31b06a00f8dbdb4762b31715983a2b75f1a86c6b687a309b048097f42a8e380,51,14117,0,0x33cdada6d00a389,66,62432,0,0x17ebaa900313a001529b6de0025da,75,109,0,0x9bc008233b23a004b58d803002ac06c10836666,67,62841,70,7902,0,0x1ffda1c03d86e29d3714e92e08f9d55fa8ade87a58b,50,2963,0,0x32683b2b3,48,58205,0,0x702b8edab276ad2b01b1d1ee608b3c9401a47b79d400e6afbe4e008e9e,483,528,0,0x7b789c00fb2fbc4e011cdddd8100938e6e40804c57774a4027739b84a0145dbdb2300a80d6d0b8056967643402c937b6ae016edada4d00bc8a6d37806516,69,41929,1463,1575,0,0x6765bc0306a9b2de032858d8210199496cb3843736,66,4336,0,0x7fbd9cc0b28e6c812b6408da30e4d1829640d23204ed8f9b6c7c7271786b8bc31ddccace3cf671c33d93c16a73eb537c5a989ad4aa96a50eeee5875e0b3a8c459e2b2f69dc65c0e32ba2de8242ca06e64fbe31c36d87c7ac23e746f15a305d517a708b734459e4a0ce2d03480814a5403727f7df58227ddbfbe81a406f5efbb7f659c248f64f0,68,8825,0,0xd679a052950125dede,270,293,0,0xef20ef40e82b9d1b3e6ed9f366cf8d338491ec9f2c2523,98,9139,0,0xda,75,9139,0,0x46e01ce9f,197,382,48,9139,0,0xda,49,9139,0,0x2f9b8088e7775d4045bafbe4e02491e,2253,2298,0,0xf6f13808e05f789c0923,71,73514,0,0x18dd0302568e6e14812dd6f6c8c098335b42e04cbd9d90d026b0e6e2b813816f6d3409d531d4a34007ffb4fb31ed396ec5bb79ba0bb65259c248ebc165f736b3c2c197edccb81c76d01b09ae501784802a09fb4a5800dac8020d4003f8,64,35926,0,0x183d58c2024a44002a6,66,25324,0,0x25c05a0036df,138,177,0,0xbe5a00631eff8e11df1a195d16ea84268971baac7997038cb2c1462c7a07b0d00349ff6bbc813e4903dcc8007ed6f96801547b8ea9621e4723b5ed03dcc800aad6f16801ec4b78bc01dda,65,25815,0,0x183d58c202481,108,981,0,0x3,62,981,102,177,0,0x2f97,298,981,0,0x75,61,981,0,0x3,63,981,0,0x71,82,981,0,0x7003d896f16803bb5b85b404094,65,33041,354,2003,0,0x307036801b5,552,2044,0,0xe4,422,2044,319,1022,274,2085,0,0x722dc0da040ddfdf81020c0f6f40810897774a4085939b8460436dbdb1702208d6d068112d77753408ab39b8eec5cf2e2e78749773cc9ed7ddfccf159746b5a2a47d0489dbdb,187,209,0,0x7e19d91d02642c6c018134a0360841450b5f37250573a22b3cd000fdefef4a92e4d1e6e7abf793456ae20034b1bc06003adddd8100228e6e408013d7774a400b339b84a0063dbdb2300370d6d0b801e1676434010537b6ae008cdada4d004b8c6c10802854b699c15b4b3b2de0ae498d86f05776a6c2486f715f5dcc37cd2dace61bf0d7d71b0dfd8b6b0f870153f5824d918a,68,33269,0,0x5,72,75425,0,0xecdf8700f946f15,57,19883,55,69152,0,0xc,64,59249,169,19883,0,0x17d86762e5330629847d080fdc,67,19883,110,167,0,0x352c3e2b1b078edb68f7db47bcda3dc66f693da791d8b94c24ff7b1dab3062989df2c29c846cc2a0445,79,19883,184,382,0,0x3026ecc18a,50,361,68,19883,56,1315,0,0x3b88150176e22fcfa5152ca8066d7ae3ab807a1c03a2ecf99467f9bea2fdeee88e123176ff0b0f045f021ecc18a61f89b0ea45d15a88edc146330a08f49007913,91,19883,617,660,89,22710,0,0xa02cd5d,2782,2827,0,0x3bba4a02bc57dd2502cd2e6e15,230,28760,0,0x3db6d02f98d,72,78079,5934,6050,0,0x1ada6d02f10aed3682f976,65,88712,0,0x3debaa280f3e9a90c4d48617b4e6afdffd9351eec5bc65474b26c81853e08ae7440336a0088abbada005f9c,306,340,0,0x136802d27,66,72764,99,28760,0,0x5,120,28760,0,0xcb180eb8c071d2926f9253635c63cf179810e2bf0844769a,52,45854,0,0xcf36b69bc028e,70,90046,0,0x77ec43c00336a00152bb6da0025da,75,109,0,0x26d00208cec8d,66,28760,0,0x1ec0f836666,69,13952,74,73827,0,0xfb44807b99717a0e2041710203aabed152caf4fde,49,2963,0,0xd336ecf997456a33c085ef96eeda4976af5b040d11e4ce8bd38,81,27185,0,0xa008e9e,483,528,0,0x1ede25003ecbef12,122,27185,0,0x7009dce6e13,230,28760,0,0x1ed36806516,75,78185,1457,1575,0,0x33b2da018355d96d01942c6c0f80cca4f659421b9,78,77100,0,0x2fb3c02eff5b2006d900168c4b34613990392c818363e8031f2e9c67ace33d577997b37ca99bdc4f69dc5ae98ad74396b94ab5c3c5ae0cbbcc8dd8b94eace867b223d93c198314cb33,50,87602,0,0x1a0a2b1c3fd87d0ac23e846cc2a3198517a708b757459e4a0f475047a480fdc,49,26462,0,0x6462edfe1411e9379c5ddbfb0cdc397b4ee,69,8825,0,0x3509a80fdc,49,26462,255,293,0,0x1de41de354054c4369001b47feda3e466e1cbda795d8b94c2522,78,9139,0,0x6b,75,9139,0,0x46e01ce9f,194,382,52,9139,0,0x6b,49,9139,94,28760,0,0xa02491e,2253,2298,0,0x3dbc4a023817de250248ee,66,11560,58,28760,0,0x3,241,28760,0,0xefd00a413520f1ec9c2ebc077993b3b50e59b872ec5ca5fc0033d67998314cb60176aafb075310041a802a0a7b5d8001784806f94003f8,64,52635,0,0xc1ea2d000d8920015,71,78675,0,0x11,50,26757,129,177,48,28760,0,0x6d4cf0266cb33175433344c1dd5640cc18a657202303a503dcc801a4ffb4ac00959281ec3,77,26716,0,0xae610df151c78c81ec3,65,26716,0,0x5,51,28760,91,981,0,0x2ef,108,981,0,0x3,59,981,105,177,48,28760,263,981,0,0x6c,61,981,0,0x3,63,981,0,0x68,82,981,0,0xe007b11,55,28760,0,0x1c04094,65,80406,354,2003,0,0x307037801b5,552,2044,0,0xe4,422,2044,319,1022,274,2085,0,0x1c8b7037,122,28760,0,0x3,213,28760,0,0x6684e334174977bcdd157f168cf644,49,57404,0,0xc89dbdb,187,209,0,0x3f0cec8d,66,28760,0,0x1ec0f828a16be64ba0a98845426a001fbdfde9726162bcc9d57dc4c8a893,163,28760,0,0x7002cce6e13,241,28760,0,0x5f0050a9ed3282b696765b415c931b0da0aeed5d8470dee2bebb886f9a5b59c437e1afae3a1bfb16d6090e02aaea908703e43541d11592,67,108968,0,0x6fd459601a404002a6f6c8c0029b5b41a001f19d9030014ae6e2b800ce6f6d34007ba5b6ee00591a,269,314,0,0x1ada770024096d3b802c,76,17329,0,0x1fd15b873be979df4301b1d7fa208b2d44083420049a7be5600401e,180,214,0,0x45600759e,67,64418,0,0x2de6100486eee8b8026c737034014abbbaae00af9ce2053c86f26c34ab4548fa041a1001a95dc47006d6ded9b803946b68dc01deb3b24600f998d81d0081ededb8804386b69340230a,65,93275,0,0xc,68,13460,70,1952,0,0x17012800db7,67,30862,73,177,0,0xbe4a00631ef5d56805209000a9ff7542368b23af059d780eebc067bba2b3372597038cb60161e1c3ab4a51daf68e38040313a0092a9bee600649e,232,360,0,0x1d42048e38040aaa20189d004e94de730061efef9c803387379840283bde9935007ffa03f71000fdff694c0041a10041a8007eff53bf402904e32f975e0b3a84119c2b2cb81c60ea623dba902aa8801a4fef98800fb,51,10100,202,277,0,0x17800fb5f7dc401492bbe5600c51e,680,725,0,0x3dbc5600aed5de2b00c24f6f3f8063b73785c05c2bbbaae02eb9cdc4d017aeeee8680c0073700c0614b7b64603149ada1d018f6cec9b80ca46360dc0666b7b6da033d9ada4701a3e9ec10814a467eb1460cff3467e82001fc,65,45667,0,0xc1f920406376a30891c53eee29f6755903d2c59daabec06c746097a00692fc04e004fdffc9021b555d1844881ec3,161,298,0,0x675f7c9c0134c,65,48008,575,643,0,0x173860c028a,649,1327,0,0xb820c014939c10601fa9ede3701026df03e808957,64,65026,2028,2134,0,0x7efbe8083c6f7df4088a3bd40a20037cb8bff5c5ff8e8fa75f9f5bd32b5813a8f4b1361205b3918def8dc8de2b46cc2a303a5159e6802a0cee8b812a77b79fc09683bbafe04be5cdc2502644ded918134b6b683409ba33b20604e75cdc610278cdedab813ef6b69dc0a0c33b2ee051058d821028d496cb3829516361bc14bd2faede0a68d7d71b05398b6b04829f557541c150f2dac920a91d4d41f054e07ea02a4d654,67,29294,0,0x17eac5e011e9,231,10931,0,0x3,50,10931,260,314,0,0x35b4ee004813,49,10931,63,117172,0,0xd28dc745c17a2e03040d1803fc8bc6640aaa20049a7be5200401e,180,214,0,0x114801d67bea7960ad39,201,10931,0,0x1c3243c3861cde22b8b902aa8800d4a6e24,162,10931,0,0xb0081ededb9,65,10931,64,56356,68,4023,73,1952,0,0xb809c006d,69,5527,76,177,0,0xbe4e00631ef621e803ffd000a9ff7a0b3664e3b1729d8b78ec5bb66bc03db64598314cbf6e61bc9ba8dd51da248e3c640336a0092abbee200649e,232,360,0,0xe9c14476892041a100cda80274aef38,118,10931,0,0x37f40294a814824003f7fdaec601554405e12001fbfd4a34007ee38b839d8b94c21f074e0bb3724,50,124374,0,0xf2444083420073bfbe62004418,268,298,0,0x17801105f7dcc015e2dbe5200cf9e,722,767,0,0xf6f14802e55b78a403333dbcfe01a3dcde17017b2eeeab80c027371340615bbba1a03151cdc03018faded9180ca66b686c0667b3b26e033e18d83701a42dedb680d4a6b692406b9a7b03e053e,106,11015,63,14530,68,7554,0,0x832b88191d563cf4fde76d133040d118bf0801a4bf012,56,7554,0,0x343e8c6ed40f73,162,298,0,0x675f7c940134c,65,30263,575,643,56,8881,633,1327,174,11015,2081,2134,121,11015,0,0x56715abb8ad59d1f92bf3c77a8ccb02751e9fb8c242d7c09bb37e6,54,11015,0,0xd8f45426,164,11015,0,0x3,323,11015,0,0xbe051a93d9650534ac6c37829ce5f5dbc14fbafae3a0a8816d60905492aea8382a725b591c154da9a8420ab113d305055da86980a78954b484d3c5f23a2229e39d5d55d4f220a6a2da79394f4d4d3cb125a4a2])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uS:xI xN (seed false false)=true:=by
  decide+kernel
theorem uT {R:Inc} (h:Ok R (seed false false)):False:=
  iN (p:=xN) (g:= (seed false false).g)
    (a:= (seed false false).req) uS h
end aO.aS.aR
namespace aO.aS
open aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR
theorem kB {R:Inc} (h:sA 35 R)
    (binary: ∀ (s:Bool) (x z:Fin 35), (aM.P (side R s) x z).card≤1)
    (a b:Bool)
    (edges: ∀i j,Step i j->Adj R (tag a b i) (tag a b j))
    (cross: ∀ (i j:Site),i.1.val+2=j.1.val->
      (i.2=0∧j.2=4∨i.2=4∧j.2=0)->Far R (tag a b i) (tag a b j)):
    False:=by
  have q:=xJ h binary a b edges cross
  cases a<;> cases b
  · exact uT q
  · exact uP q
  · exact uN q
  · exact uR q
end aO.aS
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def Avoid (R:Inc):Prop:= ∀s,yX (side R s)
theorem mD {R:Inc} (h:sA 35 R) (perfect:wZ R):
    ∃S:Finset V,S.card=5∧ ∀i∈S,∀j∈S,i≠j->wU R i j:=by
  by_contra n
  obtain ⟨F,pr,col⟩:=seven h perfect n
  obtain ⟨T,a,b,hT,bin,edges,cross⟩:=dG h perfect pr col
  exact aS.kB hT bin a b edges cross
theorem Avoid.pair {R:Inc} (n:Avoid R) (h:sA 35 R):
    ∃s x z,2≤ oD (side R s) x z:=by
  by_contra! small
  exact n false (mD h fun s x z=>Nat.le_of_lt_succ (small s x z))
theorem Avoid.flip {R:Inc} (n:Avoid R) (s:Bool):Avoid (side R s):=by
  intro t
  cases s<;> cases t
  · exact n false
  · exact n true
  · exact n true
  · exact n false
theorem Avoid.move {R:Inc} (n:Avoid R) (p:Perms):Avoid (xC R p):=by
  intro s bad
  obtain ⟨S,count,d⟩:=bad
  apply n s
  refine ⟨S.map (p s).toEmbedding,by rw [card_map,count],?_⟩
  intro u hu v hv ne
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hu
  obtain ⟨y,hy,rfl⟩:=mem_map.mp hv
  exact (fK R p s x y).mp
    (d _ hx _ hy (fun e=>ne (congrArg (p s) e)))
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def leaf (short:Bool) (u:Fin 12):Fin 35:=
  if short&&u==0 then 4 else Fin.ofNat 35 (10+u.val)
structure Trees (short:Bool) (R:Inc):Prop where
  one: ∀ (s:Bool) (i:Fin 3),side R s 0 (Fin.ofNat 35 (1+i.val))=true
  two: ∀ (s:Bool) (i:Fin 6),
    side R (!s) (Fin.ofNat 35 (1+i.val/2)) (Fin.ofNat 35 (4+i.val))=true
  three: ∀ (s:Bool) (i:Fin 12),
    side R s (Fin.ofNat 35 (4+i.val/2)) (leaf short i)=true
  remote: ∀ (s:Bool) (i:Fin 3), (short=false∨i≠0)->
    wU (side R s) 0 (Fin.ofNat 35 (1+i.val))
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def up (j:Fin 6):Fin 3:= ⟨j.val/2,by omega⟩
def down (k:Fin 12):Fin 6:= ⟨k.val/2,by omega⟩
def bit6 (j:Fin 6):Fin 2:= ⟨j.val%2,by omega⟩
def bit12 (k:Fin 12):Fin 2:= ⟨k.val%2,by omega⟩
theorem xO {n:ℕ} (S:Finset V) (hn:S.card=n+1)
    (z:V) (keep:Prop) (hz:keep->z∈S):
    ∃a:Fin (n+1)->V,Function.Injective a∧ (∀i,a i∈S)∧ (keep->a 0=z):=by
  classical
  have hc:Fintype.card (Fin (n+1))=Fintype.card (↥S):=by
    rw [Fintype.card_fin,Fintype.card_coe,hn]
  let e:=Fintype.equivOfCardEq hc
  by_cases hk:keep
  · let j:=e.symm ⟨z,hz hk⟩
    let f:= (Equiv.swap 0 j).trans e
    refine ⟨fun i=> (f i).val,fun i k he=>f.injective (Subtype.ext he),
      fun i=> (f i).property,fun _=> ?_⟩
    change (e (Equiv.swap 0 j 0)).val=z
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz hk⟩)
  · exact ⟨fun i=> (e i).val,fun i k he=>e.injective (Subtype.ext he),
      fun i=> (e i).property,fun bad=> (hk bad).elim⟩
variable {R:Inc} {x z:V}
theorem children (h:sA 35 R) (x y z:V) (xy:R x y=true)
    (keep:Prop) (hz:keep->R x z=true∧z≠y):
    ∃a:Fin 2->V,Function.Injective a∧
      (∀i,R x (a i)=true∧a i≠y)∧ (keep->a 0=z):=by
  let S:=univ.filter fun j=>R x j=true
  have hy:y∈S:=mem_filter.mpr ⟨mem_univ _,xy⟩
  have cnt: (S.erase y).card=1+1:=by
    rw [card_erase_of_mem hy,show S.card=3 from h.rows x]
  obtain ⟨a,inj,inside,base⟩:=xO (S.erase y) cnt z keep
    (fun Ic=>mem_erase.mpr ⟨(hz Ic).2,mem_filter.mpr ⟨mem_univ _, (hz Ic).1⟩⟩)
  refine ⟨a,inj, ?_,base⟩
  intro i
  have e:=mem_erase.mp (inside i)
  exact ⟨(mem_filter.mp e.2).2,e.1⟩
structure uU (R:Inc) (x:V) where
  a:Fin 3->V
  b:Fin 6->V
  c:Fin 12->V
  first: ∀i,R x (a i)=true
  yJ: ∀j,R (b j) (a (up j))=true
  third: ∀k,R (b (down k)) (c k)=true
  ai:Function.Injective a
  bi:Function.Injective b
  ci:Function.Injective c
  root: ∀j,b j≠x
  diff: ∀i k,a i≠c k
def zH (R:Inc) (x u v w:V):Prop:=
  R x u=true∧R v u=true∧v≠x∧R v w=true∧w≠u
def oR (t:uU R x) (u v w:V) (keep:Prop):Prop:=
  keep->t.a 0=u∧t.b 0=v∧t.c 0=w
theorem grow (h:sA 35 R) (x u v w:V) (keep:Prop)
    (data:keep->zH R x u v w):
    ∃t:uU R x,oR t u v w keep:=by
  obtain ⟨a,ai,ha,a0⟩:=xO (n:=2)
    (univ.filter fun j=>R x j=true) (h.rows x) u keep
    (fun hk=>mem_filter.mpr ⟨mem_univ _, (data hk).1⟩)
  have ea (i:Fin 3):= (mem_filter.mp (ha i)).2
  have two (i:Fin 3):=children h.transpose (a i) x v (ea i) (keep∧i=0) (by
    rintro ⟨hk,rfl⟩
    rw [a0 hk]
    exact ⟨(data hk).2.1, (data hk).2.2.1⟩)
  choose f fi hf f0 using two
  let b (j:Fin 6):=f (up j) (bit6 j)
  have eb (j:Fin 6):R (b j) (a (up j))=true:= (hf _ _).1
  have bx (j:Fin 6):b j≠x:= (hf _ _).2
  have b0 (hk:keep):b 0=v:=f0 0 ⟨hk,rfl⟩
  have bi:Function.Injective b:=by
    intro j k eq
    have h1:=eb k
    rw [<-eq] at h1
    have uv:=ai (h.pair _ _ _ _ (bx j) (eb j) (ea _) h1 (ea _))
    change f (up j) (bit6 j)=f (up k) (bit6 k) at eq
    rw [uv] at eq
    have bad:=fi _ eq
    have aux: ∀j k,up j=up k->bit6 j=bit6 k->j=k:=by decide
    exact aux j k uv bad
  have three (j:Fin 6):=children h (b j) (a (up j)) w (eb j) (keep∧j=0) (by
    rintro ⟨hk,rfl⟩
    change R (b 0) w=true∧w≠a 0
    rw [a0 hk,b0 hk]
    exact (data hk).2.2.2)
  choose g gi hg g0 using three
  let c (k:Fin 12):=g (down k) (bit12 k)
  have ec (k:Fin 12):R (b (down k)) (c k)=true:= (hg _ _).1
  have diff (i:Fin 3) (k:Fin 12):a i≠c k:=by
    intro eq
    have ex:=ea i
    rw [eq] at ex
    exact (hg (down k) (bit12 k)).2
      (h.pair _ _ _ _ (bx _) (ec k) ex (eb _) (ea _))
  have ci:Function.Injective c:=by
    intro k l eq
    have t:=ec l
    rw [<-eq] at t
    have uv:down k=down l:=by
      by_contra ne
      exact h.no_6cycle (bi.ne ne) (bx _) (bx _) (diff _ k).symm
        (ec k) t (eb _) (ea _) (ea _) (eb _)
    change g (down k) (bit12 k)=g (down l) (bit12 l) at eq
    rw [uv] at eq
    have bad:=gi _ eq
    have aux: ∀j k,down j=down k->bit12 j=bit12 k->j=k:=by decide
    exact aux k l uv bad
  exact ⟨⟨a,b,c,ea,eb,ec,ai,bi,ci,bx,diff⟩,
    fun hk=> ⟨a0 hk,b0 hk,g0 0 ⟨hk,rfl⟩⟩⟩
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def dual (R:Inc):Inc:=fun l x=>R x l
variable {R:Inc} {x z:V}
theorem kC {x y:V} (h:wU R x y):wU R y x:=by
  have e:Far R (false,x) (false,y):= ⟨rfl,h⟩
  exact (tZ e).2
theorem oS (h:sA 35 R) (x z:V):
    oD (dual R) z x=oD R x z:=by
  rw [jU h]
  unfold oD qT
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun e=> ⟨e.2,kC e.1⟩,fun e=> ⟨kC e.2,e.1⟩⟩
theorem gX (e:2≤ oD R x z) {y:V} (hy:R y z=true):
    x≠y∧ ¬yH R x y:=by
  obtain ⟨u,hu⟩:=card_pos.mp (show 0< oD R x z by omega)
  obtain ⟨du,uz⟩:= (mem_filter.mp hu).2
  constructor
  · intro eq
    subst y
    exact du.2.1 ⟨du.1,z,hy,uz⟩
  · intro link
    by_cases same:y=u
    · subst y
      exact du.2.1 link
    · exact du.2.2 y ⟨link,same,z,hy,uz⟩
theorem oT (h:sA 35 R) (e:3≤ oD R x z)
    {y:V} (hy:R y z=true):wU R x y:=by
  have eq: (univ.filter fun u=>wU R x u∧R u z=true)=
      univ.filter fun u=>R u z=true:=by
    apply eq_of_subset_of_card_le
    · exact fun _ hu=>mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩
    · rw [h.cols]
      exact e
  exact (mem_filter.mp (show y∈univ.filter (fun u=>wU R x u∧R u z=true)
    by rw [eq];exact mem_filter.mpr ⟨mem_univ _,hy⟩)).2.1
theorem kD (h:sA 35 R) (e:2≤ oD R x z)
    {d y:V} (hd:R d z=true) (nd: ¬wU R x d)
    (hy:R y z=true) (ne:y≠d):wU R x y:=by
  have eq: (univ.filter fun u=>wU R x u∧R u z=true)=
      (univ.filter fun u=>R u z=true).erase d:=by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨du,uz⟩:= (mem_filter.mp hu).2
      exact mem_erase.mpr ⟨fun he=>nd (he▸du),mem_filter.mpr ⟨mem_univ _,uz⟩⟩
    · have dm:d∈univ.filter (fun u=>R u z=true):=mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [card_erase_of_mem dm,h.cols]
      exact e
  have mem:y∈ (univ.filter (fun u=>R u z=true)).erase d:=mem_erase.mpr
    ⟨ne,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  rw [<-eq] at mem
  exact (mem_filter.mp mem).2.1
structure zI (R:Inc) (x z a b c d:V):Prop where
  left:zH R x a b c
  right:zH (dual R) z d c b
  missX: ¬wU R x d
  missZ: ¬wU (dual R) z a
theorem zJ (h:sA 35 R) (e:2≤ oD R x z)
    (lt:oD R x z<3): ∃a b c d,zI R x z a b c d:=by
  have ex: ∃d,R d z=true∧ ¬wU R x d:=by
    by_contra! bad
    have sub: (univ.filter fun u=>R u z=true)⊆
        univ.filter fun u=>wU R x u∧R u z=true:=by
      intro u hu
      have uz:= (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _,bad u uz,uz⟩
    have le:=card_le_card sub
    rw [h.cols] at le
    exact (not_le.mpr lt) le
  obtain ⟨d,dz,nd⟩:=ex
  obtain ⟨xd,no⟩:=gX e dz
  obtain ⟨b, ⟨xb,a,xa,ba⟩,bd,c,bc,dc⟩:
      ∃b,yH R x b∧yH R b d:=by
    by_contra bad
    exact nd ⟨xd,no,fun _ pair=>bad ⟨_,pair⟩⟩
  have ca:c≠a:=by
    intro eq
    exact no ⟨xd,a,xa,eq▸dc⟩
  have cz:c≠z:=by
    intro eq
    exact (gX e (y:=b) (eq▸bc)).2 ⟨xb,a,xa,ba⟩
  refine ⟨a,b,c,d,⟨xa,ba,xb.symm,bc,ca⟩,⟨dz,dc,cz,bc,bd⟩,nd,?_⟩
  intro far
  exact far.2.2 c ⟨⟨cz.symm,d,dz,dc⟩,ca,b,bc,ba⟩
structure Pair (R:Inc) (x z:V) (short:Bool)
    (t:uU R x) (u:uU (dual R) z):Prop where
  remoteX: ∀i,short=false∨i≠0->wU R x (u.a i)
  remoteZ: ∀i,short=false∨i≠0->wU (dual R) z (t.a i)
  overlapX:short=true->t.b 0=u.c 0
  overlapZ:short=true->u.b 0=t.c 0
theorem mF (h:sA 35 R) (x z:V) (e:2≤ oD R x z):
    ∃ (short:Bool) (t:uU R x) (u:uU (dual R) z),Pair R x z short t u:=by
  have ed:2≤ oD (dual R) z x:=by rw [oS h];exact e
  by_cases big:3≤ oD R x z
  · obtain ⟨t,_⟩:=grow h x 0 0 0 False (fun bad=>bad.elim)
    obtain ⟨u,_⟩:=grow (R:=dual R) h.transpose z 0 0 0 False (fun bad=>bad.elim)
    have big':3≤ oD (dual R) z x:=by rw [oS h];exact big
    exact ⟨false,t,u,fun i _=>oT h big (u.first i),
      fun i _=>oT h.transpose big' (t.first i),by simp,by simp⟩
  obtain ⟨a,b,c,d,p⟩:=zJ h e (lt_of_not_ge big)
  obtain ⟨t,ta⟩:=grow h x a b c True (fun _=>p.left)
  obtain ⟨u,ud⟩:=grow (R:=dual R) h.transpose z d c b True (fun _=>p.right)
  obtain ⟨t0,t1,t2⟩:=ta trivial
  obtain ⟨u0,u1,u2⟩:=ud trivial
  refine ⟨true,t,u,?_,?_,fun _=>t1.trans u2.symm,fun _=>u1.trans t2.symm⟩
  · intro i hi
    apply kD h e p.right.1 p.missX (u.first i)
    rw [<-u0]
    exact u.ai.ne (hi.resolve_left (by decide))
  · intro i hi
    apply kD (R:=dual R) h.transpose ed p.left.1 p.missZ (t.first i)
    rw [<-t0]
    exact t.ai.ne (hi.resolve_left (by decide))
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
variable {R:Inc} {x z:V} {short:Bool}
  {t:uU R x} {u:uU (dual R) z}
theorem mG (t:uU R x) (j:Fin 6):yH R x (t.b j):=
  ⟨(t.root j).symm,t.a (up j),t.first _,t.yJ _⟩
theorem oU (u:uU (dual R) z) (k:Fin 12):
    yH R (u.a (up (down k))) (u.c k):=
  ⟨u.diff _ _,u.b (down k),u.yJ _,u.third _⟩
theorem uV (h:sA 35 R) (e:2≤ oD R x z)
    (rem: ∀i,short=false∨i≠0->wU R x (u.a i))
    (ov:short=true->t.b 0=u.c 0) (j:Fin 6) (k:Fin 12):
    t.b j=u.c k↔short=true∧j=0∧k=0:=by
  constructor
  · intro eq
    have link:=oU u k
    rw [<-eq] at link
    have bad: ¬ (short=false∨up (down k)≠0):=by
      intro alt
      have rev:yH R (t.b j) (u.a (up (down k))):=by
        obtain ⟨ne,l,p,q⟩:=link
        exact ⟨ne.symm,l,q,p⟩
      exact (rem _ alt).2.2 _ ⟨mG t j,rev⟩
    have hs:short=true:=by
      cases short
      · exact (bad (Or.inl rfl)).elim
      · rfl
    have hu:up (down k)=0:=by by_contra ne;exact bad (Or.inr ne)
    rw [hu] at link
    have near:x≠u.a 0:= (gX e (u.first 0)).1
    have first:yH R (u.a 0) (t.b 0):=by
      rw [ov hs]
      exact oU u 0
    have bj:=h.sq x (u.a 0) (t.b j) (t.b 0) near (mG t j) link
      (mG t 0) first
    exact ⟨hs,t.bi bj,u.ci (eq.symm.trans (bj.trans (ov hs)))⟩
  · rintro ⟨hs,rfl,rfl⟩
    exact ov hs
abbrev Code:=Unit⊕Fin 3⊕Fin 6⊕Fin 12
def label (short:Bool):Code->V
  | .inl _=>0
  | .inr (.inl i)=>Fin.ofNat 35 (1+i.val)
  | .inr (.inr (.inl j))=>Fin.ofNat 35 (4+j.val)
  | .inr (.inr (.inr k))=>leaf short k
def value (t:uU R x) (u:uU (dual R) z):Code->V
  | .inl _=>x
  | .inr (.inl i)=>u.a i
  | .inr (.inr (.inl j))=>t.b j
  | .inr (.inr (.inr k))=>u.c k
def same (short:Bool):Code->Code->Bool
  | .inl _, .inl _=>true
  | .inr (.inl i), .inr (.inl j)=>decide (i=j)
  | .inr (.inr (.inl i)), .inr (.inr (.inl j))=>decide (i=j)
  | .inr (.inr (.inr i)), .inr (.inr (.inr j))=>decide (i=j)
  | .inr (.inr (.inl j)), .inr (.inr (.inr k))=>decide (short=true∧j=0∧k=0)
  | .inr (.inr (.inr k)), .inr (.inr (.inl j))=>decide (short=true∧j=0∧k=0)
  | _,_=>false
set_option maxHeartbeats 1000000 in
theorem kE: ∀short a b,label short a=label short b↔same short a b=true:=by
  decide+kernel
theorem kF (h:sA 35 R) (e:2≤ oD R x z)
    (rem: ∀i,short=false∨i≠0->wU R x (u.a i))
    (ov:short=true->t.b 0=u.c 0) (a b:Code):
    value t u a=value t u b↔same short a b=true:=by
  have xa (i):x≠u.a i:= (gX e (u.first i)).1
  have xc (k):x≠u.c k:=by
    intro eq
    have l:=oU u k
    rw [<-eq] at l
    obtain ⟨ne,q,p,qx⟩:=l
    exact (gX e (u.first (up (down k)))).2 ⟨ne.symm,q,qx,p⟩
  have ab (i j):u.a i≠t.b j:=by
    intro eq
    have l:=mG t j
    rw [<-eq] at l
    exact (gX e (u.first i)).2 l
  have truth (P:Prop) [Decidable P]:P↔decide P=true:= ⟨fun h=>decide_eq_true h,of_decide_eq_true⟩
  have no {i j:V} (ne:i≠j):i=j↔false=true:=
    ⟨fun he=> (ne he).elim,fun he=> (Bool.false_ne_true he).elim⟩
  rcases a with _ | i | j | k<;> rcases b with _ | r | s | w
  · exact iff_of_true rfl rfl
  · exact no (xa r)
  · exact no (t.root s).symm
  · exact no (xc w)
  · exact no (xa i).symm
  · exact u.ai.eq_iff.trans (truth _)
  · exact no (ab i s)
  · exact no (u.diff i w)
  · exact no (t.root j)
  · exact no (ab r j).symm
  · exact t.bi.eq_iff.trans (truth _)
  · exact (uV h e rem ov j w).trans (truth _)
  · exact no (xc k).symm
  · exact no (u.diff r k).symm
  · exact eq_comm.trans ((uV h e rem ov s k).trans (truth _))
  · exact u.ci.eq_iff.trans (truth _)
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
theorem iO {α:Type} [Fintype α] (f g:α->V)
    (agreement: ∀a b,f a=f b↔g a=g b):
    ∃p:Equiv.Perm V,∀a,p (f a)=g a:=by
  classical
  have aux (S:Finset α): ∃p:Equiv.Perm V,∀a∈S,p (f a)=g a:=by
    induction S using Finset.induction_on with
    | empty=>exact ⟨Equiv.refl _,by simp⟩
    | @insert a S _ ih=>
      obtain ⟨p,hp⟩:=ih
      by_cases seen: ∃b∈S,f a=f b
      · obtain ⟨b,hb,eq⟩:=seen
        refine ⟨p, ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · rw [eq,hp b hb, (agreement _ _).mp eq]
        · exact hp i h
      · refine ⟨p.trans (Equiv.swap (p (f a)) (g a)), ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact Equiv.swap_apply_left _ _
        · have left:p (f i)≠p (f a):=
            fun he=>seen ⟨i,h,(p.injective he).symm⟩
          have right:p (f i)≠g a:=by
            rw [hp i h]
            exact fun he=>seen ⟨i,h,(agreement _ _).mpr he.symm⟩
          exact (Equiv.swap_apply_of_ne_of_ne left right).trans (hp i h)
  obtain ⟨p,hp⟩:=aux univ
  exact ⟨p,fun a=>hp a (mem_univ _)⟩
variable {R:Inc} {x z:V} {short:Bool}
  {t:uU R x} {u:uU (dual R) z}
structure Names (short:Bool) (t:uU R x) (u:uU (dual R) z)
    (p:Equiv.Perm V):Prop where
  root:p 0=x
  one: ∀i:Fin 3,p (Fin.ofNat 35 (1+i.val))=u.a i
  two: ∀j:Fin 6,p (Fin.ofNat 35 (4+j.val))=t.b j
  three: ∀k:Fin 12,p (leaf short k)=u.c k
theorem rE (h:sA 35 R) (e:2≤ oD R x z)
    (rem: ∀i,short=false∨i≠0->wU R x (u.a i))
    (ov:short=true->t.b 0=u.c 0): ∃p,Names short t u p:=by
  obtain ⟨p,hp⟩:=iO (label short) (value t u)
    (fun a b=> (kE short a b).trans (kF h e rem ov a b).symm)
  exact ⟨p,hp (.inl ()),fun i=>hp (.inr (.inl i)),
    fun j=>hp (.inr (.inr (.inl j))),fun k=>hp (.inr (.inr (.inr k)))⟩
theorem gY {p q:Equiv.Perm V} (hp:Names short t u p)
    (hq:Names (R:=dual R) short u t q):
    (∀i:Fin 3,R (p 0) (q (Fin.ofNat 35 (1+i.val)))=true)∧
    (∀j:Fin 6,R (p (Fin.ofNat 35 (4+j.val))) (q (Fin.ofNat 35 (1+j.val/2)))=true)∧
    (∀k:Fin 12,R (p (Fin.ofNat 35 (4+k.val/2))) (q (leaf short k))=true):=by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hp.root,hq.one i]
    exact t.first i
  · intro j
    change R (p (Fin.ofNat 35 (4+j.val))) (q (Fin.ofNat 35 (1+(up j).val)))=true
    rw [hp.two j,hq.one (up j)]
    exact t.yJ j
  · intro k
    change R (p (Fin.ofNat 35 (4+(down k).val))) (q (leaf short k))=true
    rw [hp.two (down k),hq.three k]
    exact t.third k
theorem fM (h:sA 35 R) (x z:V) (e:2≤ oD R x z):
    ∃ (p:Perms) (short:Bool),Trees short (xC R p):=by
  obtain ⟨short,t,u,pair⟩:=mF h x z e
  obtain ⟨p,hp⟩:=rE h e pair.remoteX pair.overlapX
  have ed:2≤ oD (dual R) z x:=by rw [oS h];exact e
  obtain ⟨q,hq⟩:=rE (R:=dual R) (t:=u) (u:=t) h.transpose ed
    pair.remoteZ pair.overlapZ
  let pp:Perms:=fun s=>if s then q else p
  have f:=gY hp hq
  have g:=gY (R:=dual R) (t:=u) (u:=t) hq hp
  refine ⟨pp,short,?_,?_,?_,?_⟩
  · intro s i
    cases s
    · exact f.1 i
    · exact g.1 i
  · intro s j
    cases s
    · exact f.2.1 j
    · exact g.2.1 j
  · intro s k
    cases s
    · exact f.2.2 k
    · exact g.2.2 k
  · intro s i hi
    rw [fK]
    cases s
    · change wU R (p 0) (p (Fin.ofNat 35 (1+i.val)))
      rw [hp.root,hp.one i]
      exact pair.remoteX i hi
    · change wU (dual R) (q 0) (q (Fin.ofNat 35 (1+i.val)))
      rw [hq.root,hq.one i]
      exact pair.remoteZ i hi
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
abbrev P6:=Equiv.Perm (Fin 6)
abbrev P12:=Equiv.Perm (Fin 12)
def uW (i:Fin 3):Fin 6:= ⟨2*i.val,by omega⟩
theorem xP: ∀i,up (uW i)=i:=by decide
def rF (p:P6) (i:Fin 3):Fin 3:=up (p (uW i))
abbrev uX (p:P6):= ∀i j:Fin 6,
  i.val/2=j.val/2↔ (p i).val/2= (p j).val/2
theorem kG {p:P6} (hp:uX p) (j:Fin 6):
    rF p (up j)=up (p j):=by
  apply Fin.ext
  apply (hp (uW (up j)) j).mp
  exact congrArg Fin.val (xP (up j))
theorem mH (p:P6)
    (hp: ∀i j:Fin 6,i.val/2=j.val/2-> (p i).val/2= (p j).val/2):
    uX p:=by
  have lift (j:Fin 6):rF p (up j)=up (p j):=
    Fin.ext (hp (uW (up j)) j (congrArg Fin.val (xP (up j))))
  have sur:Function.Surjective (rF p):=by
    intro i
    refine ⟨up (p.symm (uW i)), ?_⟩
    rw [lift,p.apply_symm_apply,xP]
  have inj:= (Finite.surjective_iff_bijective.mp sur).1
  intro i j
  refine ⟨hp i j, ?_⟩
  intro eq
  have e:up (p i)=up (p j):=Fin.ext eq
  rw [<-lift,<-lift] at e
  exact congrArg Fin.val (inj e)
theorem iP {p:P6} (hp:uX p):Function.Injective (rF p):=by
  intro i j eq
  have uv:up (uW i)=up (uW j):=
    Fin.ext ((hp _ _).mpr (congrArg Fin.val eq))
  rwa [xP,xP] at uv
theorem iQ {p:P6} (hp:p 0=0):rF p 0=0:=by
  change up (p 0)=0
  rw [hp]
  rfl
def move (a:Fin 3->Fin 3) (p:P6) (q:P12):Code->Code
  | .inl _=> .inl ()
  | .inr (.inl i)=> .inr (.inl (a i))
  | .inr (.inr (.inl j))=> .inr (.inr (.inl (p j)))
  | .inr (.inr (.inr k))=> .inr (.inr (.inr (q k)))
theorem rG {short:Bool} {a:Fin 3->Fin 3} {p:P6} {q:P12}
    (ha:Function.Injective a) (hp:short=true->p 0=0)
    (hq:short=true->q 0=0) (x y:Code):
    same short (move a p q x) (move a p q y)=same short x y:=by
  have ov (j:Fin 6) (k:Fin 12):
      (short=true∧p j=0∧q k=0)↔ (short=true∧j=0∧k=0):=by
    constructor
    · rintro ⟨hs,x,y⟩
      exact ⟨hs,p.injective (x.trans (hp hs).symm),q.injective (y.trans (hq hs).symm)⟩
    · rintro ⟨hs,rfl,rfl⟩
      exact ⟨hs,hp hs,hq hs⟩
  rcases x with _ | i | j | k<;> rcases y with _ | r | s | w<;>
    simp [move,same,ha.eq_iff,ov]
def Spare (short:Bool) (x:V):=22≤ x.val∨short=true∧x=10
theorem oV: ∀short i, ¬Spare short (label short i):=by
  unfold Spare
  decide+kernel
theorem kH {short:Bool} (m:Code->Code)
    (hm: ∀i j,same short (m i) (m j)=same short i j):
    ∃r:Equiv.Perm V, (∀i,r (label short i)=label short (m i))∧
      ∀x,Spare short x->r x=x:=by
  classical
  let U:= {x:V//Spare short x}
  let f:Code⊕U->V:=Sum.elim (label short) Subtype.val
  let g:Code⊕U->V:=Sum.elim (fun i=>label short (m i)) Subtype.val
  have dis (i:Code) (x:U):label short i≠x.val:=by
    intro eq
    exact oV short i (eq.symm▸x.property)
  have eq: ∀i j,f i=f j↔g i=g j:=by
    rintro (i | x) (j | y)
    · change label short i=label short j↔label short (m i)=label short (m j)
      rw [kE,kE,hm]
    · exact iff_of_false (dis i y) (dis (m i) y)
    · exact iff_of_false (dis j x).symm (dis (m j) x).symm
    · exact Iff.rfl
  obtain ⟨r,hr⟩:=iO f g eq
  exact ⟨r,fun i=>hr (.inl i),fun x hx=>hr (.inr ⟨x,hx⟩)⟩
theorem iR {short:Bool} {R:Inc} (t:Trees short R)
    (p:Bool->Equiv.Perm (Fin 6)) (q:Bool->Equiv.Perm (Fin 12))
    (hp: ∀s (i j:Fin 6),i.val/2=j.val/2↔ (p s i).val/2= (p s j).val/2)
    (hp0:short=true-> ∀s,p s 0=0)
    (hq: ∀s (i:Fin 12), (q s i).val/2= (p s ⟨i.val/2,by omega⟩).val)
    (hq0:short=true-> ∀s,q s 0=0):
    ∃r:Perms,Trees short (xC R r)∧
      (∀s i,r (!s) (leaf short i)=leaf short (q s i))∧
      (∀s x, (22≤ x.val∨short=true∧x=10)->r s x=x):=by
  have all (s:Bool):=kH (short:=short)
    (move (rF (p (!s))) (p s) (q (!s)))
    (rG (iP (hp (!s))) (fun e=>hp0 e s) (fun e=>hq0 e (!s)))
  choose r maps fixed using all
  have zero (s:Bool):r s 0=0:=maps s (.inl ())
  have one (s:Bool) (i:Fin 3):
      r (!s) (Fin.ofNat 35 (1+i.val))=Fin.ofNat 35 (1+(rF (p s) i).val):=by
    have e:=maps (!s) (.inr (.inl i))
    rw [Bool.not_not] at e
    exact e
  have two (s:Bool) (j:Fin 6):
      r s (Fin.ofNat 35 (4+j.val))=Fin.ofNat 35 (4+(p s j).val):=
    maps s (.inr (.inr (.inl j)))
  have three (s:Bool) (i:Fin 12):
      r (!s) (leaf short i)=leaf short (q s i):=by
    have e:=maps (!s) (.inr (.inr (.inr i)))
    rw [Bool.not_not] at e
    exact e
  refine ⟨r,?_,three,fixed⟩
  constructor
  · intro s i
    rw [kA]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val)))=true
    rw [zero,one]
    exact t.one _ _
  · intro s j
    rw [kA,Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(up j).val)))
      (r s (Fin.ofNat 35 (4+j.val)))=true
    rw [one,two,kG (hp s)]
    exact t.two s (p s j)
  · intro s k
    rw [kA]
    change side R s (r s (Fin.ofNat 35 (4+(down k).val))) (r (!s) (leaf short k))=true
    have eq:p s (down k)=down (q s k):=Fin.ext (hq s k).symm
    rw [two,three,eq]
    exact t.three s (q s k)
  · intro s i hi
    rw [fK,zero]
    have e:=one (!s) i
    rw [Bool.not_not] at e
    rw [e]
    apply t.remote
    rcases hi with long | ni
    · exact Or.inl long
    · cases hs:short
      · exact Or.inl rfl
      · right
        intro bad
        exact ni (iP (hp (!s)) (bad.trans (iQ (hp0 hs (!s))).symm))
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def zK (i:Fin 12):V:=Fin.ofNat 35 (4+i.val/2)
def arm (i:Fin 12):V:=Fin.ofNat 35 (1+i.val/4)
def zL (b:Bool) (i:Fin 12):=b=false∨2≤ i.val
instance (b:Bool) (i:Fin 12):Decidable (zL b i):=by unfold zL;infer_instance
def zM (b:Bool) (i:Fin 12):=b=false∨i≠0
instance (b:Bool) (i:Fin 12):Decidable (zM b i):=by unfold zM;infer_instance
theorem uY (b:Bool):Function.Injective (leaf b):=by
  intro i j
  revert b i j
  decide
theorem oW (i:Fin 12): (0:V)≠zK i:=by revert i;decide
theorem zN (b:Bool) (i:Fin 12):arm i≠leaf b i:=by revert b i;decide
theorem rH (b:Bool) (i:Fin 12) (a:zL b i) (j:Fin 12):
    leaf b i≠zK j:=by revert b i j;decide
variable {b:Bool} {R:Inc} {s:Bool} {i j:Fin 12} {x:V}
theorem Trees.up (t:Trees b R) (s:Bool) (i:Fin 12):side R s 0 (arm i)=true:=
  t.one s ⟨i.val/4,by omega⟩
theorem Trees.back (t:Trees b R) (s:Bool) (i:Fin 12):
    side R s (zK i) (arm i)=true:=by
  have e:=t.two s ⟨i.val/2,by omega⟩
  rw [qU] at e
  change side R s (zK i) (Fin.ofNat 35 (1+ (i.val/2)/2))=true at e
  rw [Nat.div_div_eq_div_mul] at e
  exact e
theorem Trees.last (t:Trees b R) (s:Bool) (i:Fin 12):
    side R s (zK i) (leaf b i)=true:=t.three s i
theorem Trees.twoLink (t:Trees b R) (s:Bool) (i:Fin 12):
    yH (side R s) 0 (zK i):=
  ⟨oW i,arm i,t.up s i,t.back s i⟩
def Down (b:Bool) (R:Inc) (s:Bool) (i:Fin 12) (x:V):Prop:=
  zK i≠x∧side R s x (leaf b i)=true
instance (b:Bool) (R:Inc) (s:Bool) (i:Fin 12) (x:V):
    Decidable (Down b R s i x):=by unfold Down;infer_instance
theorem Down.link (t:Trees b R) (u:Down b R s i x):
    yH (side R s) x (zK i):= ⟨u.1.symm,leaf b i,u.2,t.last s i⟩
theorem Down.excludes (h:sA 35 R) (t:Trees b R) (u:Down b R s i x):
    (0:V)≠x∧ ¬yH (side R s) 0 x:=by
  have rev (x y:V) (e:side R s x y=true):Adj R (s,x) (!s,y):=
    ⟨show s≠ !s by cases s<;> decide,e⟩
  exact uB h (rev _ _ (t.up s i)) (tY (rev _ _ (t.back s i)))
    (rev _ _ (t.last s i)) (tY (rev _ _ u.2))
    (fun e=>oW i (congrArg Prod.snd e))
    (fun e=>zN b i (congrArg Prod.snd e))
    (fun e=>u.1 (congrArg Prod.snd e))
theorem Down.unique (h:sA 35 R) (t:Trees b R)
    (u:Down b R s i x) (v:Down b R s j x):i=j:=by
  have e:= (oE h s).sq 0 x _ _ (u.excludes h t).1 (t.twoLink s i)
    (u.link t) (t.twoLink s j) (v.link t)
  have f:=t.last s j
  rw [<-e] at f
  exact uY b ((oE h s).pair _ _ _ _ u.1 (t.last s i) u.2 f v.2)
theorem Down.noParent (h:sA 35 R) (t:Trees b R)
    (u:Down b R s i x) (j:Fin 12):x≠zK j:=by
  intro e
  exact (u.excludes h t).2 (e.symm▸t.twoLink s j)
theorem Down.noRemote (t:Trees b R) (u:Down b R s i x):
    ¬wU (side R s) 0 x:=fun d=>d.2.2 (zK i)
      ⟨t.twoLink s i,u.1,leaf b i,t.last s i,u.2⟩
theorem uZ (h:sA 35 R) (t:Trees b R) (s:Bool) (i:Fin 12):
    (univ.filter (Down b R s i)).card=2:=by
  let S:=univ.filter fun y=>side R s y (leaf b i)=true
  have eq:univ.filter (Down b R s i)=S.erase (zK i):=by
    ext x
    simp only [S,Down,mem_filter,mem_univ,true_and,mem_erase]
    exact and_congr ne_comm Iff.rfl
  have mem:zK i∈S:=mem_filter.mpr ⟨mem_univ _,t.last s i⟩
  have sz:S.card=3:= (oE h s).cols (leaf b i)
  exact (congrArg Finset.card eq).trans ((card_erase_of_mem mem).trans
    (congrArg (fun n:ℕ=>n-1) sz))
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
def fresh (b:Bool) (x:V):Prop:=22≤ x.val∨b=true∧x=10
instance (b:Bool) (x:V):Decidable (fresh b x):=by unfold fresh;infer_instance
def Meet (b:Bool) (R:Inc) (s:Bool) (i j:Fin 12):Prop:=
  zL b i∧zL b j∧side R s (leaf b j) (leaf b i)=true
instance (b:Bool) (R:Inc) (s:Bool) (i j:Fin 12):Decidable (Meet b R s i j):=
  by unfold Meet;infer_instance
variable {b:Bool} {R:Inc} {s:Bool} {i j k:Fin 12} {x:V}
theorem Meet.rev (u:Meet b R s i j):Meet b R (!s) j i:=by
  refine ⟨u.2.1,u.1,?_⟩
  rw [qU]
  exact u.2.2
theorem Meet.down (u:Meet b R s i j):Down b R s i (leaf b j):=
  ⟨(rH b j u.2.1 i).symm,u.2.2⟩
theorem Meet.right_unique (h:sA 35 R) (t:Trees b R)
    (u:Meet b R s i j) (v:Meet b R s i k):j=k:=
  u.rev.down.unique h t v.rev.down
theorem xQ (t:Trees true R) (s:Bool) {x:V} (pos:x=1∨x=11):
    Down true R s 0 x:=by
  rcases pos with rfl|rfl
  · refine ⟨by decide,?_⟩
    have p:=t.two (!s) 0
    rw [Bool.not_not] at p
    exact p
  · refine ⟨by decide,?_⟩
    have p:=t.three (!s) 1
    rw [qU] at p
    exact p
theorem Down.noncentral (h:sA 35 R) (t:Trees b R)
    (u:Down b R s i x) (hi:zM b i):
    ¬ (b=true∧ (x=1∨x=11)):=by
  rintro ⟨rfl,e⟩
  exact (hi.resolve_left (by decide)) (u.unique h t (xQ t s e))
theorem zO (b:Bool) (x:V):
    x=0∨ (∃i:Fin 12,x=zK i)∨
    (∃i:Fin 3, (b=false∨i≠0)∧x=Fin.ofNat 35 (1+i.val))∨
    (b=true∧ (x=1∨x=11))∨fresh b x∨
    (∃j:Fin 12,zL b j∧x=leaf b j):=by
  revert b x
  decide+kernel
theorem Down.cases (h:sA 35 R) (t:Trees b R) (u:Down b R s i x)
    (hi:zM b i):fresh b x∨ ∃j,Meet b R s i j∧x=leaf b j:=by
  rcases zO b x with e | ⟨j,e⟩ | ⟨j,a,e⟩ | e | f | ⟨j,a,e⟩
  · exact ((u.excludes h t).1 e.symm).elim
  · exact (u.noParent h t j e).elim
  · exact (u.noRemote t (e.symm▸t.remote s j a)).elim
  · exact (u.noncentral h t hi e).elim
  · exact Or.inl f
  · subst x
    have br:zM b j:= (show∀c k,zL c k->zM c k by decide) b j a
    have ne:zK j≠leaf b i:=
      (show∀c k l,zM c k->zK l≠leaf c k by decide) b i j hi
    have rev:Down b R (!s) j (leaf b i):=by
      refine ⟨ne,?_⟩
      rw [qU]
      exact u.2
    have ac:zL b i:=by
      have f: ∀c k,zM c k-> ¬(c=true∧ (leaf c k=1∨leaf c k=11))->
          zL c k:=by decide
      exact f b i hi (rev.noncentral h t br)
    exact Or.inr ⟨j,⟨ac,a,u.2⟩,rfl⟩
theorem Meet.siblings (h:sA 35 R) (t:Trees b R)
    (u:Meet b R s i j) {l:Fin 12} (v:Meet b R s k l)
    (same:zK i=zK k) (common:arm j=arm l):i=k:=by
  by_contra ne
  have jl:j≠l:=by
    intro e
    subst l
    exact ne (u.down.unique h t v.down)
  have a:=u.down.link t
  have d:=v.down.link t
  rw [<-same] at d
  have zJ (p:Fin 12):side R s (leaf b p) (zK p)=true:=by
    have e:=t.last (!s) p
    rwa [qU] at e
  have both (p:Fin 12):side R s (arm p) (zK p)=true:=by
    have e:=t.back (!s) p
    rwa [qU] at e
  have link (p:Fin 12):yH (side R s) (leaf b p) (arm p):=
    ⟨(zN b p).symm,zK p,zJ p,both p⟩
  have yJ:=link l
  rw [<-common] at yJ
  have clash:= (oE h s).sq _ _ _ _ ((uY b).ne jl) a d (link j) yJ
  exact (show∀p q,zK p≠arm q by decide) i j clash
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
variable {b:Bool} {R:Inc}
theorem zP (h:sA 35 R) (t:Trees b R)
    (A:Bool->Fin 12->Finset V)
    (sp: ∀s i x,x∈A s i->fresh b x)
    (dis: ∀s i j x,x∈A s i->x∈A s j->i=j)
    (cap: ∀s i, (A s i).card≤ (univ.filter fun x=>Down b R s i x∧fresh b x).card):
    ∃r:Perms, (∀s x, ¬fresh b x->r s x=x)∧
      ∀s i x,x∈A s i->Down b R s i (r s x):=by
  classical
  let B (s:Bool) (i:Fin 12):=univ.filter fun x=>Down b R s i x∧fresh b x
  have embed (s:Bool) (i:Fin 12):Nonempty (↥(A s i)↪ ↥(B s i)):=by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_coe]
    exact cap s i
  let f (s:Bool) (i:Fin 12):=Classical.choice (embed s i)
  have props (s:Bool) (i:Fin 12) (x: ↥(A s i)):
      Down b R s i (f s i x).val∧fresh b (f s i x).val:=
    (mem_filter.mp (f s i x).property).2
  have atSide (s:Bool): ∃p:Equiv.Perm V,
      (∀x, ¬fresh b x->p x=x)∧ ∀i x,x∈A s i->Down b R s i (p x):=by
    let U:= {x:V// ¬fresh b x}
    let W:=Σ i, ↥(A s i)
    let src:U⊕W->V:=Sum.elim Subtype.val (fun w=>w.2.val)
    let dst:U⊕W->V:=Sum.elim Subtype.val (fun w=> (f s w.1 w.2).val)
    have first (x:U) (i:Fin 12) (y: ↥(A s i)):x.val≠y.val:=by
      intro eq
      exact x.property (eq.symm▸sp s i y.val y.property)
    have last (x:U) (i:Fin 12) (y: ↥(A s i)):x.val≠ (f s i y).val:=by
      intro eq
      exact x.property (eq.symm▸ (props s i y).2)
    have agreement: ∀a c,src a=src c↔dst a=dst c:=by
      rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩)
      · exact Iff.rfl
      · exact iff_of_false (first x j y) (last x j y)
      · exact iff_of_false (first y i x).symm (last y i x).symm
      · change x.val=y.val↔ (f s i x).val= (f s j y).val
        constructor
        · intro eq
          have ij:=dis s i j _ x.property (eq.symm▸y.property)
          subst j
          have ex:x=y:=Subtype.ext eq
          rw [ex]
        · intro eq
          have yi:= (props s j y).1
          rw [<-eq] at yi
          have ij:= (props s i x).1.unique h t yi
          subst j
          exact congrArg Subtype.val ((f s i).injective (Subtype.ext eq))
    obtain ⟨p,hp⟩:=iO src dst agreement
    refine ⟨p,fun x hx=>hp (.inl ⟨x,hx⟩),?_⟩
    intro i x hx
    have eq:p x= (f s i ⟨x,hx⟩).val:=hp (.inr ⟨i,⟨x,hx⟩⟩)
    rw [eq]
    exact (props s i ⟨x,hx⟩).1
  choose r fixed mapped using atSide
  exact ⟨r,fixed,mapped⟩
theorem Trees.fix (t:Trees b R) (r:Perms)
    (fix: ∀s x, ¬fresh b x->r s x=x):Trees b (xC R r):=by
  have root (s):=fix s 0 ((show∀c, ¬fresh c 0 by decide) b)
  have first (s) (i:Fin 3):=fix s (Fin.ofNat 35 (1+i.val))
    ((show∀c,∀j:Fin 3, ¬fresh c (Fin.ofNat 35 (1+j.val)) by decide) b i)
  have yJ (s) (j:Fin 6):=fix s (Fin.ofNat 35 (4+j.val))
    ((show∀c,∀i:Fin 6, ¬fresh c (Fin.ofNat 35 (4+i.val)) by decide) b j)
  have last (s) (k:Fin 12):=fix s (leaf b k)
    ((show∀c i, ¬fresh c (leaf c i) by decide) b k)
  constructor
  · intro s i
    rw [kA]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val)))=true
    rw [root,first]
    exact t.one s i
  · intro s j
    rw [kA,Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(aO.aT.up j).val))) (r s (Fin.ofNat 35 (4+j.val)))=true
    rw [first,yJ]
    exact t.two s j
  · intro s i
    rw [kA]
    change side R s (r s (Fin.ofNat 35 (4+(down i).val))) (r (!s) (leaf b i))=true
    rw [yJ,last]
    exact t.three s i
  · intro s i hi
    rw [fK,root,first]
    exact t.remote s i hi
theorem vA {s:Bool} {i j:Fin 12} (r:Perms)
    (fix: ∀s x, ¬fresh b x->r s x=x):
    Meet b (xC R r) s i j↔Meet b R s i j:=by
  have old: ∀c i, ¬fresh c (leaf c i):=by decide
  unfold Meet
  rw [kA]
  change (zL b i∧zL b j∧side R s (r s (leaf b j)) (r (!s) (leaf b i))=true)↔_
  rw [fix _ _ (old b j),fix _ _ (old b i)]
theorem vB {s:Bool} {i:Fin 12} {x:V} (r:Perms)
    (fix: ∀s x, ¬fresh b x->r s x=x):
    Down b (xC R r) s i x↔Down b R s i (r s x):=by
  have first: ∀c i, ¬fresh c (zK i):=by decide
  have last: ∀c i, ¬fresh c (leaf c i):=by decide
  unfold Down
  rw [kA]
  change (zK i≠x∧side R s (r s x) (r (!s) (leaf b i))=true)↔_
  rw [fix _ _ (last b i)]
  have eq:zK i=r s x↔zK i=x:=by
    calc
      _↔r s (zK i)=r s x:=by rw [fix _ _ (first b i)]
      _↔_:= (r s).injective.eq_iff
  exact and_congr (not_congr eq.symm) Iff.rfl
end aO.aT
namespace aO.aT
abbrev I:=Fin 6
abbrev Mat:=I->I->Bool
def degree (f:I->Bool):ℕ:= (Finset.univ.filter fun j=>f j=true).card
def mask (v:ℕ) (i j:I):Bool:=v.testBit (6*i.val+j.val)
def kind (k:Fin 174):ℕ:=if k.val<9 then 12 else if k.val<44 then 11 else 10
def xR (fixed:Bool) (p:Equiv.Perm I):Prop:=
  (∀i j,i.val/2=j.val/2-> (p i).val/2= (p j).val/2)∧
  (fixed=true->p 0=0∧p 1=1)
structure Laws (n:ℕ) (M:Mat):Prop where
  kind:n=12∨n=11∨n=10
  row: ∀i,degree (M i)≤2
  col: ∀j,degree (fun i=>M i j)≤2
  rs: ∀i j k,j≠k->j.val/2=k.val/2->M i j=true->M i k=false
  cs: ∀i k j,i≠k->i.val/2=k.val/2->M i j=true->M k j=false
  full:n≠10-> ∀i,degree (M i)= (if n=11∧i=0 then 1 else 2)
  deficit:n=11->degree (fun i=>M i 0)≤1
  path:n=10-> (∀j,M 0 j=false)∧ (∀i,M i 0=false)∧M 1 1=false∧
    8≤ ∑i,degree (M i)
def seed (k:Fin 174):ℕ:=
  ((#[
    0xa14891285,0x918891285,0xa12911285,0x898911285,0x894a11285,0xa12a05485,
    0x898a05485,0x858a06485,0x85890a485,0xa14a12181,0x918a12181,0xa12a06501,
    0x898a06501,0x89890a501,0xa14a12142,0x918a12142,0xa12a05502,0x898a05502,
    0x858a06502,0xa14889502,0x918889502,0x898909502,0xa14891284,0x918891284,
    0xa12911284,0x898911284,0x912a11284,0x894a11284,0xa12a05484,0x898a05484,
    0xa11a06484,0x858a06484,0xa12909484,0x898909484,0x85890a484,0xa12885604,
    0x898885604,0xa12846604,0x898846604,0x891a06604,0x852a06604,0x91284a604,
    0x89484a604,0x85290a604,0xa12a06500,0x898a06500,0x89890a500,0xa12606100,
    0x898606100,0xa1250a100,0x89850a100,0xa12912100,0x898912100,0xa12a12100,
    0xa14a12100,0x898a12100,0x918a12100,0xa06602500,0x90a602500,0x606a02500,
    0xa06a02500,0x50aa02500,0x90aa02500,0xa12284500,0x898284500,0xa12884500,
    0x898884500,0xa12206500,0x80a606500,0xa12806500,0x898806500,0x894888500,
    0x606606000,0xa06606000,0x50a606000,0x90a606000,0x912606000,0xa12606000,
    0xa14606000,0x898606000,0x918606000,0xa14a14000,0x918a14000,0xa12502100,
    0x898502100,0x606602100,0xa06602100,0x50a602100,0x90a602100,0x912602100,
    0xa12602100,0x894602100,0xa14602100,0x898602100,0x918602100,0xa12284100,
    0xa12484100,0x898484100,0xa12604100,0x898604100,0xa12206100,0xa12406100,
    0x898406100,0x488606100,0x888606100,0x40a606100,0x80a606100,0x890606100,
    0xa10606100,0x812606100,0x818606100,0x50a488100,0x90a488100,0x912488100,
    0xa12488100,0x894488100,0xa14488100,0x898488100,0x918488100,0xa12508100,
    0x50a40a100,0x90a40a100,0x91240a100,0xa1240a100,0x89440a100,0xa1440a100,
    0x89840a100,0x91840a100,0x89050a100,0xa1050a100,0x81250a100,0x81850a100,
    0x912890100,0xa12890100,0x894890100,0xa14890100,0x898890100,0x918890100,
    0xa12180500,0x898180500,0x606280500,0xa06280500,0x50a280500,0x90a280500,
    0x912280500,0xa12280500,0x894280500,0x898280500,0xa12102500,0x898102500,
    0xa06202500,0x90a202500,0x912202500,0xa12202500,0x894202500,0x898202500,
    0xa02502500,0x888502500,0x902602500,0xa02602500,0x884602500,0x806602500,
    0x888602500,0x80a602500,0xa02a02500,0x484a02500,0x806a02500,0x890284500,
    0x812284500,0x888484500,0x80a484500,0x40a884500,0x812206500,0x488806500]:Array ℕ)[k.val]!)
end aO.aT
namespace aO.aT
theorem oX (f:I->Bool):
    degree f= ∑i,if f i=true then (1:ℕ) else 0:=by
  simp [degree]
theorem mI (f:I->Bool) (p:Equiv.Perm I):
    degree (fun i=>f (p i))=degree f:=by
  rw [oX,oX]
  exact Equiv.sum_comp p (fun i=>if f i=true then (1:ℕ) else 0)
theorem xR.trans {b:Bool} {p q:Equiv.Perm I}
    (hp:xR b p) (hq:xR b q):xR b (p.trans q):=by
  refine ⟨fun i j h=>hq.1 _ _ (hp.1 i j h),fun e=> ?_⟩
  simp only [Equiv.trans_apply, (hp.2 e).1, (hp.2 e).2, (hq.2 e).1, (hq.2 e).2,
    and_self]
theorem xR.weaken {b b':Bool} {p:Equiv.Perm I}
    (hp:xR b p) (h:b'=true->b=true):xR b' p:=
  ⟨hp.1,hp.2∘h⟩
def kI (M:Mat) (p q:Equiv.Perm I):Mat:=fun i j=>M (p i) (q j)
theorem Laws.relabel {n:ℕ} {M:Mat} (h:Laws n M) {p q:Equiv.Perm I}
    (hp:xR (n !=12) p) (hq:xR (n !=12) q):
    Laws n (kI M p q):=by
  unfold kI
  refine ⟨h.kind,fun i=> ?_,fun j=> ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mI]
    exact h.row _
  · rw [mI (fun k=>M k (q j))]
    exact h.col _
  · exact fun i j k ne he=>h.rs _ _ _ (q.injective.ne ne) (hq.1 _ _ he)
  · exact fun i k j ne he=>h.cs _ _ _ (p.injective.ne ne) (hp.1 _ _ he)
  · intro ne i
    rw [mI,h.full ne]
    by_cases e:n=11
    · have Id:= (hp.2 (by simp [e])).1
      have he:p i=0↔i=0:=by
        exact ⟨fun e'=>p.injective (e'.trans Id.symm),fun e'=>by rw [e',Id]⟩
      simp only [he]
    · simp [e]
  · intro e
    rw [(hq.2 (by simp [e])).1,mI (fun k=>M k 0)]
    exact h.deficit e
  · intro e
    obtain ⟨a,b,c,d⟩:=h.path e
    obtain ⟨p0,p1⟩:=hp.2 (by simp [e])
    obtain ⟨q0,q1⟩:=hq.2 (by simp [e])
    refine ⟨fun j=>by rw [p0,a],fun i=>by rw [q0,b],by rw [p1,q1,c], ?_⟩
    simp only [mI]
    rw [Equiv.sum_comp p (fun i=>degree (M i))]
    exact d
namespace aU
def zQ (v:ℕ) (k:Fin 48) (i:I):I:=
  Fin.ofNat 6 ((v>>> (18*k.val+3*i.val))%8)
def fwd:Fin 48->I->I:=zQ
  0x539484e505a9486a54c195a0654c895a225053b084ec05ab086ac4c1b1a06c4c8b1a22c0654c895306c4c8b139414ec0539484ec21306568895a06c688b1a9416ac05a9486ac21a4e505a9414ec05ab0195306c4c195a06c6814e521a9484ec21ab0895322c4c895a22c688
def rev:Fin 48->I->I:=zQ
  (Jr 0 [0,0xd39414ec05a9416ac0654c1b13065681b1a2139484ec21a9486ac2254c8b13225688b1a4c195306c68195a06c9414ec0539416ac05a4c895322c68895a22c9484ec2139486ac21a,140,570,0,0x11,139,570,0,0x28])
set_option maxHeartbeats 0 in
theorem vC: ∀k:Fin 48,∀i:I,rev k (fwd k i)=i∧fwd k (rev k i)=i:=by
  decide+kernel
def perm (k:Fin 48):Equiv.Perm I where
  toFun:=fwd k
  invFun:=rev k
  left_inv i:= (vC k i).1
  right_inv i:= (vC k i).2
set_option maxHeartbeats 0 in
private theorem vD: ∀k:Fin 48,
    (∀i j:I,i.val/2=j.val/2-> (fwd k i).val/2= (fwd k j).val/2)∧
    (k.val<8->fwd k 0=0∧fwd k 1=1):=by
  decide+kernel
theorem rI {k:Fin 48} {b:Bool} (hk:b=true->k.val<8):
    xR b (perm k):= ⟨(vD k).1, (vD k).2∘hk⟩
def enc (f:I->Bool):ℕ:=
  (f 0).toNat+2* (f 1).toNat+4* (f 2).toNat+
    8* (f 3).toNat+16* (f 4).toNat+32* (f 5).toNat
def zR (w:ℕ):ℕ:=
  if w=0 then 0 else if w&&& (w-1)=0 then 1 else 2
def xS:List ℕ:= [1,2,4,8,16,32]
def xT:List ℕ:= [5,6,9,10,17,18,20,24,33,34,36,40]
def lower:List ℕ:= [0,2,4,6,8,10,16,18,20,24,32,34,36,40]
def xU:List ℕ:= [0,4,8,16,20,24,32,36,40]
set_option maxHeartbeats 0 in
private theorem oY: ∀a b c d e f:Bool,
    let r:I->Bool:= ![a,b,c,d,e,f]
    (∀j:I, (enc r).testBit j.val=r j)∧
    (degree r≤2->
     (∀j k:I,j≠k->j.val/2=k.val/2->r j=true->r k=false)->
     zR (enc r)=degree r∧
     (degree r=1->enc r∈xS)∧
     (degree r=2->enc r∈xT)∧
     (r 0=false->enc r∈lower)∧
     (r 0=false->r 1=false->enc r∈xU)):=by
  decide+kernel
private theorem vec (f:I->Bool):
    (![f 0,f 1,f 2,f 3,f 4,f 5]:I->Bool)=f:=by
  funext i
  fin_cases i<;> rfl
theorem decode (f:I->Bool) (j:I): (enc f).testBit j.val=f j:=by
  have h:= (oY (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)).1
  rw [vec] at h
  exact h j
theorem xV {M:Mat} {n:ℕ} (h:Laws n M) (i:I):
    zR (enc (M i))=degree (M i)∧
    (degree (M i)=1->enc (M i)∈xS)∧
    (degree (M i)=2->enc (M i)∈xT)∧
    (M i 0=false->enc (M i)∈lower)∧
    (M i 0=false->M i 1=false->enc (M i)∈xU):=by
  have a:= (oY (M i 0) (M i 1) (M i 2) (M i 3) (M i 4) (M i 5)).2
  rw [vec] at a
  exact a (h.row i) (h.rs i)
def rank (x y:ℕ):=64*x+y
def xW (M:Mat):Prop:=
  enc (M 2)≤ enc (M 3)∧enc (M 4)≤ enc (M 5)∧
    rank (enc (M 2)) (enc (M 3))≤ rank (enc (M 4)) (enc (M 5))
theorem rJ (M:Mat):
    ∃p:Equiv.Perm I,xR true p∧xW (fun i=>M (p i)):=by
  classical
  let S:=Finset.univ.filter (xR true)
  let key (p:Equiv.Perm I):=
    4096*rank (enc (M (p 2))) (enc (M (p 3)))+rank (enc (M (p 4))) (enc (M (p 5)))
  have mem: ∀p,xR true p->p∈S:=
    fun p hp=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  have ne:S.Nonempty:= ⟨Equiv.refl I,mem _ ⟨fun _ _ h=>h,fun _=> ⟨rfl,rfl⟩⟩⟩
  obtain ⟨p,hp,hm⟩:=Finset.exists_min_image S key ne
  have ha:= (Finset.mem_filter.mp hp).2
  have h₁:=hm _ (mem _ ((rI (k:=2) (fun _=>by decide)).trans ha))
  have h₂:=hm _ (mem _ ((rI (k:=1) (fun _=>by decide)).trans ha))
  have h₃:=hm _ (mem _ ((rI (k:=4) (fun _=>by decide)).trans ha))
  let a:=enc (M (p 2))
  let b:=enc (M (p 3))
  let c:=enc (M (p 4))
  let d:=enc (M (p 5))
  change 4096*rank a b+rank c d≤4096*rank b a+rank c d at h₁
  change 4096*rank a b+rank c d≤4096*rank a b+rank d c at h₂
  change 4096*rank a b+rank c d≤4096*rank c d+rank a b at h₃
  refine ⟨p,ha,?_⟩
  change a≤ b∧c≤ d∧rank a b≤ rank c d
  unfold rank at*
  omega
end aU
end aO.aT
namespace aO.aT.aU
abbrev Tile:=ℕ×ℕ
def rK (n:ℕ):List ℕ:=
  if n=10 then [0] else if n=11 then xS else xT
def oZ (n:ℕ):List ℕ:=if n=10 then xU else xT
def vE (n:ℕ):List ℕ:=if n=10 then lower else xT
def clear (v:ℕ):Bool:=
  !(v.testBit 0||v.testBit 1||v.testBit 2||v.testBit 3||v.testBit 4||v.testBit 5)
def pairs (xs ys:List ℕ) (sorted:Bool):List Tile:=
  xs.flatMap fun a=>
    (ys.filter fun b=> (!sorted||decide (a≤ b))&&clear (a&&&b)).map (a, ·)
def first (n:ℕ):List Tile:=pairs (rK n) (oZ n) false
def rest (n:ℕ):List Tile:=pairs (vE n) (vE n) true
def used (a:Tile):ℕ:=a.1|||a.2
def val (a:Tile):ℕ:=zR a.1+zR a.2
def iS (n:ℕ) (a b c:Tile):Bool:=
  decide (rank b.1 b.2≤ rank c.1 c.2)&&
  clear (used a&&&used b&&&used c)&&
  (n !=11|| !(((used a&&&used b)||| (used a&&&used c)||| (used b&&&used c)).testBit 0))&&
  (n !=10||decide (8≤ val a+val b+val c))
def pA (n:ℕ) (a:Tile):List (Tile×Tile):=
  let r:=rest n
  r.flatMap fun b=> (r.filter (iS n a b)).map (b, ·)
def mat (a b c:Tile) (i j:I):Bool:=
  (![a.1,a.2,b.1,b.2,c.1,c.2] i).testBit j.val
def zS (x:ℕ) (q:Fin 48):ℕ:=enc (fun j=>x.testBit (fwd q j).val)
def move (a:Tile) (q:Fin 48):Tile:= (zS a.1 q,zS a.2 q)
def pages (n:ℕ):List (Tile×ℕ):=
  if n=12 then [
    ((5,10),0xc8a01810c0808e060470402180010c040000981403000018000080000200000),
    ((5,18),0x40c341cb520852103328838c341a0820652002000039f7c180000c00005)]
  else if n=11 then [
    ((1,6),0x2184811c280001400009),
    ((1,20),0x6841430000180000b),
    ((2,5),0x2187011c3c0001e0000e),
    ((2,20),0x838a84144420628102130000a8414480002800013000090410400002200010),
    ((4,9),0x82189c018520822900013),
    ((4,10),0x238d010c6008e320471b0218b010c5c000360001a0000c8000600002e00016),
    ((4,17),0x8208ac5104a0822300010),
    ((4,18),0x1145107e086370021a0001080008208233000180000f8000780003a0001c),
    ((4,24),0x15c510a00005400029860934200940005000027000130000940004800023)]
  else [
    ((0,0),0x10d44384a01c34800029071d38000a21834e0c1a4860940306901404e0a0a50505402829614048080a804052c2009c1014a08024840120182a00c14c060a70305342889a0c14f0602402013838c9a08050040278201301009a08049040240105380829a04150020a601053c2089a0404a02025810120000a00004f000270619340009a0004c000258001280009200048),
    ((0,4),0x10cd80866b006508032f011ce20009c043338013fc219d800070000378002e0000d808e69080740001a8000d2000fa00033021c3810e140871204384021c4010e1a08e9d0475c822a8411df608abd0457f863ba4315d80011200088000438002180010a00084020988106040826404180020c1810608082fa0417b020bf8105e8082fc0417c0203c0000c800106000310004100020400100044790003f8001f8000fa0007c0003d8001e8000f200078020bbc41588082e804172020bb0105c4082ea04173020378101c230ec4000770003b0001d4000e800073000390001c4000e00006f020978105b0082600416b020b70105b4080d20406a020338101a0082ca04166000180001b80005e0006d000360001ac000d4000690003400019c000cc00065020b2000190082c404163020b0010584000c60006200030800180082be0005f020ae010568082bc04159020ae81056c080ae040580202a810158082a6041540002f000174000b80005b0002d000164000b0000570002b000154000a800053),
    ((0,20),0x174000c420a5b0803f82099041502100bf041348031d40014e000670c142840304010e61008300094820aa4305860832b1043d8004e041d1c206850449d88398c0093220a5f1056d882a6c41e0a20ab31057a8a11a401cf6004b31023300023c209c600a76105448014c410d6e186e70439a8829d400a7a38485042a0881a9c40e7200c970065880224c019e6008ad1056a882ac4415e630ae318760081a3400a86206cb047a58c2b80000b60005e0002c08221c104c02087f000648801d841906202731015608322c101a00008d0006500022c2022a082cd0c18b8a252c212aa20342000ad00022461906000d4103a9081d54618fe000da00043000564105ac20951104988c248441a5230d151473280026c514c228ad70414f8a3c045156e28af9147548a3b300010a004f40004184148410df218725145a000055c51e7630755086708a2b44715ce38ec2000aa00054800102005040003f00054410e000014f1459a8e2c9451e5638f171865f882324104dc2027d0005a8001a8404f6100e41003c0801dc00266082bb0c175820cd8000fa0013e0003d8205144056a2033f18172080d30000f00014c0003b080d2c40266282bb141a28e0ba80029628336000a40809d4001ec2007308091820bf43064c20344101a0080d18406842013f08085080cbc3062210d1e100968424684066c20334100990804c0000e8001471017b000510000e400143180918a0bf000282383260009f0004f0406740013a0009c080ca8402523030a0009b8e0c400026800132000980004bc6123c0012d1848d0004a80025200e9500757802a4401de200aab10569882abc415e220aab00569843b7c5159e105081018f861c30406382011a1008c080c984064820122100908c2b7c1159c203161008a8c1c200024e3870c00092000488002400011e0008e00046800230001160008a)]
def hit (n:ℕ) (a:Tile) (q:Fin 48):Bool:=
  decide ((n≠12->q.val<8)∧move a q∈ (pages n).map Prod.fst)
def xX (n:ℕ):Bool:=
  (first n).all fun a=> (List.finRange 48).any (hit n a)
def rep (w:ℕ):Fin 174:=Fin.ofNat 174 (w%256)
def px (w:ℕ):Fin 48:=Fin.ofNat 48 ((w>>>8)%64)
def py (w:ℕ):Fin 48:=Fin.ofNat 48 ((w>>>14)%64)
def xY (n:ℕ) (M:Mat) (w:ℕ):Bool:=
  decide (kind (rep w)=n∧ (n≠12-> (px w).val<8∧ (py w).val<8)∧
    ∀i j, (if w.testBit 20 then M (fwd (px w) j) (fwd (py w) i)
      else M (fwd (px w) i) (fwd (py w) j))=mask (seed (rep w)) i j)
def check (n:ℕ) (a:Tile):List (Tile×Tile)->ℕ->Bool
  | [],_=>true
  | (b,c)::ts,w=>xY n (mat a b c) w&&check n a ts (w>>>21)
def xZ (n:ℕ):Bool:= (pages n).all fun x=>check n x.1 (pA n x.1) x.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem vF:xX 12&&xX 11&&xX 10:=by decide+kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all12:xZ 12:=by decide+kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all11:xZ 11:=by decide+kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all10:xZ 10:=by decide+kernel
end aO.aT.aU
namespace aO.aT
theorem yA (f:I->ℕ):
    ∑i,f i= (f 0+f 1)+ (f 2+f 3)+ (f 4+f 5):=by
  simp [I,Fin.sum_univ_succ,add_assoc]
namespace aU
def ab (M:Mat):Tile:= (enc (M 0),enc (M 1))
def cd (M:Mat):Tile:= (enc (M 2),enc (M 3))
def ef (M:Mat):Tile:= (enc (M 4),enc (M 5))
private theorem yB (M:Mat):mat (ab M) (cd M) (ef M)=M:=by
  funext i j
  fin_cases i<;> exact decode _ _
private theorem rL {w:ℕ} (h: ∀i:I,w.testBit i.val=false):clear w=true:=by
  have a:w.testBit 0=false:=h 0
  have b:w.testBit 1=false:=h 1
  have c:w.testBit 2=false:=h 2
  have d:w.testBit 3=false:=h 3
  have e:w.testBit 4=false:=h 4
  have f:w.testBit 5=false:=h 5
  simp [clear,a,b,c,d,e,f]
private theorem yC {M:Mat} {n:ℕ} (h:Laws n M) {i j:I}
    (ne:i≠j) (eq:i.val/2=j.val/2)
    {xs ys:List ℕ} {s:Bool} (hi:enc (M i)∈xs) (hj:enc (M j)∈ys)
    (ord:s=true->enc (M i)≤ enc (M j)):
    (enc (M i),enc (M j))∈pairs xs ys s:=by
  apply List.mem_flatMap.mpr
  refine ⟨_,hi,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hj, ?_⟩,rfl⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,rL ?_⟩
  · cases s with
    | false=>rfl
    | true=>exact decide_eq_true (ord rfl)
  · intro k
    rw [Nat.testBit_and,decode,decode]
    cases he:M i k with
    | false=>rfl
    | true=>rw [h.cs _ _ _ ne eq he];rfl
private theorem yD {M:Mat} {n:ℕ} (h:Laws n M):ab M∈first n:=by
  refine yC h (i:=0) (j:=1) (by decide) (by decide) ?_ ?_ (by simp)
  · by_cases e:n=10
    · have z:M 0=fun _=>false:=funext (h.path e).1
      simp [rK,e,z,enc]
    · simp only [rK,if_neg e]
      by_cases u:n=11
      · rw [if_pos u]
        exact (xV h 0).2.1 (by simp [h.full e,u])
      · rw [if_neg u]
        exact (xV h 0).2.2.1 (by simp [h.full e,u])
  · by_cases e:n=10
    · rw [oZ,if_pos e]
      exact (xV h 1).2.2.2.2 ((h.path e).2.1 1) (h.path e).2.2.1
    · rw [oZ,if_neg e]
      exact (xV h 1).2.2.1 (by simp [h.full e])
private theorem later {M:Mat} {n:ℕ} (h:Laws n M) {i:I}
    (e0:i≠0):enc (M i)∈vE n:=by
  by_cases e:n=10
  · rw [vE,if_pos e]
    exact (xV h i).2.2.2.1 ((h.path e).2.1 i)
  · rw [vE,if_neg e]
    exact (xV h i).2.2.1 (by simp [h.full e,e0])
private theorem vG: ∀a b c d e f:Bool,
    let count:= ((if a then 1 else 0)+ (if b then 1 else 0))+
      ((if c then 1 else 0)+ (if d then 1 else 0))+
      ((if e then 1 else 0)+ (if f then 1 else 0))
    let x:=a||b
    let y:=c||d
    let z:=e||f
    (count≤2-> (x&&y&&z)=false)∧
    (count≤1-> ((x&&y)|| (x&&z)|| (y&&z))=false):=by
  decide+kernel
private theorem fits {M:Mat} {n:ℕ} (h:Laws n M) (ord:xW M):
    iS n (ab M) (cd M) (ef M)=true:=by
  have small (j:I):=vG (M 0 j) (M 1 j) (M 2 j) (M 3 j) (M 4 j) (M 5 j)
  unfold iS
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true ord.2.2,rL ?_⟩, ?_⟩, ?_⟩
  · intro j
    simp only [used,ab,cd,ef,Nat.testBit_and,Nat.testBit_or,decode]
    apply (small j).1
    simpa only [oX,yA] using h.col j
  · by_cases e:n=11
    · have z: ((used (ab M)&&&used (cd M))||| (used (ab M)&&&used (ef M))|||
         (used (cd M)&&&used (ef M))).testBit (0:I).val=false:=by
        simp only [used,ab,cd,ef,Nat.testBit_and,Nat.testBit_or,decode]
        apply (small 0).2
        simpa only [oX,yA] using h.deficit e
      rw [Bool.or_eq_true]
      right
      have neg {x:Bool} (hx:x=false): (!x)=true:=by simp [hx]
      exact neg z
    · simp [e]
  · by_cases e:n=10
    · rw [Bool.or_eq_true]
      right
      apply decide_eq_true
      have wt (i:I):= (xV h i).1
      simp only [val,ab,cd,ef,wt]
      simpa only [yA] using (h.path e).2.2.2
    · simp [e]
theorem rM {M:Mat} {n:ℕ} (h:Laws n M) (ord:xW M):
    (cd M,ef M)∈pA n (ab M):=by
  have b:cd M∈rest n:=
    yC h (i:=2) (j:=3) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _=>ord.1)
  have c:ef M∈rest n:=
    yC h (i:=4) (j:=5) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _=>ord.2.1)
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨c,fits h ord⟩,rfl⟩⟩
theorem xH {M:Mat} {n:ℕ} (h:Laws n M):
    ∃q:Equiv.Perm I,xR (n !=12) q∧
      ab (fun i j=>M i (q j))∈ (pages n).map Prod.fst:=by
  have ok:xX n=true:=by
    have c:=vF
    simp only [Bool.and_eq_true] at c
    rcases h.kind with e | e | e
    · rw [e];exact c.1.1
    · rw [e];exact c.1.2
    · rw [e];exact c.2
  obtain ⟨q,_,hq⟩:=List.any_eq_true.mp (List.all_eq_true.mp ok _ (yD h))
  unfold hit at hq
  have hh:=of_decide_eq_true hq
  have w:n≠12->q.val<8:=hh.1
  refine ⟨perm q,rI (fun e=>w (by simpa using e)), ?_⟩
  have m:move (ab M) q∈ (pages n).map Prod.fst:=hh.2
  simp only [move,ab,zS,decode] at m
  exact m
private theorem yE {n:ℕ} {a b c:Tile} {ts:List (Tile×Tile)}
    (mem: (b,c)∈ts) {w:ℕ} (ok:check n a ts w=true):
    ∃v,xY n (mat a b c) v=true:=by
  induction ts generalizing w with
  | nil=>simp at mem
  | cons t ts ih=>
    obtain ⟨d,e⟩:=t
    simp only [check,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,ok.1⟩
    · exact ih mem ok.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem zT {M:Mat} {n:ℕ} (h:Laws n M) (ord:xW M)
    (m:ab M∈ (pages n).map Prod.fst): ∃w,xY n M w=true:=by
  have ok:xZ n=true:=by
    rcases h.kind with e | e | e
    · rw [e];exact all12
    · rw [e];exact all11
    · rw [e];exact all10
  obtain ⟨⟨a,w⟩,ha,he⟩:=List.mem_map.mp m
  change a=ab M at he
  subst a
  have checked:check n (ab M) (pA n (ab M)) w=true:=
    List.all_eq_true.mp ok (ab M,w) ha
  obtain ⟨v,hv⟩:=yE (a:=ab M) (w:=w) (rM h ord) checked
  rw [yB] at hv
  exact ⟨v,hv⟩
end aU
open aU
set_option maxHeartbeats 0 in
theorem tB {n:ℕ} {M:Mat} (h:Laws n M):
    ∃ (k:Fin 174) (p q:Equiv.Perm I) (t:Bool),
    kind k=n∧xR (n !=12) p∧xR (n !=12) q∧
      ∀i j, (if t then M (p j) (q i) else M (p i) (q j))=mask (seed k) i j:=by
  obtain ⟨v,hv,ha⟩:=xH h
  obtain ⟨u,hu,ord⟩:=rJ (fun i j=>M i (v j))
  have hu':xR (n !=12) u:=hu.weaken (fun _=>rfl)
  have hb:ab (kI M u v)∈ (pages n).map Prod.fst:=by
    unfold ab kI
    rw [(hu.2 rfl).1, (hu.2 rfl).2]
    exact ha
  obtain ⟨w,hw⟩:=zT (h.relabel hu' hv) ord hb
  unfold xY at hw
  obtain ⟨hk,hpq,eq⟩:=of_decide_eq_true hw
  have hp:xR (n !=12) (perm (px w)):=
    rI (fun e=> (hpq (by simpa using e)).1)
  have hq:xR (n !=12) (perm (py w)):=
    rI (fun e=> (hpq (by simpa using e)).2)
  exact ⟨rep w, (perm (px w)).trans u, (perm (py w)).trans v,
    w.testBit 20,hk,hp.trans hu',hq.trans hv,eq⟩
end aO.aT
namespace aO.aT
open aU
private theorem fN (M:Mat):
    (∑j,degree (fun i=>M i j))= ∑i,degree (M i):=by
  simp only [oX]
  exact Finset.sum_comm
set_option maxHeartbeats 0 in
private theorem vH: ∀i:I,fwd (Fin.ofNat 48 (8*i.val)) 0=i:=by
  decide+kernel
set_option maxHeartbeats 0 in
private theorem pB (d:I->ℕ) (small: ∀i,d i≤2) (bound:11≤ ∑i,d i):
    ((∑i,d i)=12∨ (∑i,d i)=11)∧
    ∃p:Equiv.Perm I,xR false p∧
      ∀i,d (p i)= (if (∑j,d j)=11∧i=0 then 1 else 2):=by
  obtain ⟨x,_,hx⟩:=Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  let p:=perm (Fin.ofNat 48 (8*x.val))
  have hp:xR false p:=rI (by simp)
  let a:I->ℕ:=fun i=>d (p i)
  have least (i:I):a 0≤ a i:=by
    have e:p 0=x:=vH x
    change d (p 0)≤ d (p i)
    rw [e]
    exact hx _ (Finset.mem_univ _)
  have top (i:I):a i≤2:=small _
  have eq: ∑i,d i= (a 0+a 1)+ (a 2+a 3)+ (a 4+a 5):=
    (Equiv.sum_comp p d).symm.trans (yA a)
  have h0:=top 0
  have h1:=top 1
  have h2:=top 2
  have h3:=top 3
  have h4:=top 4
  have h5:=top 5
  have l1:=least 1
  have l2:=least 2
  have l3:=least 3
  have l4:=least 4
  have l5:=least 5
  refine ⟨by omega,p,hp,?_⟩
  intro i
  change a i=_
  by_cases e:i=0
  · by_cases eleven: (∑j,d j)=11
    · rw [if_pos (And.intro eleven e),e]
      omega
    · rw [if_neg (fun h=>eleven h.1),e]
      omega
  · rw [if_neg (fun h=>e h.2)]
    have rest:a 1=2∧a 2=2∧a 3=2∧a 4=2∧a 5=2:=by omega
    fin_cases i
    · exact (e rfl).elim
    · exact rest.1
    · exact rest.2.1
    · exact rest.2.2.1
    · exact rest.2.2.2.1
    · exact rest.2.2.2.2
set_option maxHeartbeats 0 in
theorem eL (b:Bool) {M:Mat}
    (row: ∀i,degree (M i)≤2)
    (col: ∀j,degree (fun i=>M i j)≤2)
    (rs: ∀i j k,j≠k->j.val/2=k.val/2->M i j=true->M i k=false)
    (cs: ∀i k j,i≠k->i.val/2=k.val/2->M i j=true->M k j=false)
    (path:b=true-> (∀j,M 0 j=false)∧ (∀i,M i 0=false)∧M 1 1=false)
    (total: (if b then 8 else 11)≤ ∑i,degree (M i)):
    ∃ (k:Fin 174) (p q:Equiv.Perm I) (t:Bool),
    b=decide (kind k=10)∧xR b p∧xR b q∧
      ∀i j, (if t then M (p j) (q i) else M (p i) (q j))=mask (seed k) i j:=by
  cases b with
  | true=>
    obtain ⟨z₁,z₂,z₃⟩:=path rfl
    have h:Laws 10 M:=
      ⟨by decide,row,col,rs,cs,by simp,by simp,fun _=> ⟨z₁,z₂,z₃,total⟩⟩
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩:=tB h
    exact ⟨k,p,q,t,by simp [hk],hp,hq,eq⟩
  | false=>
    let n:= ∑i,degree (M i)
    obtain ⟨hn,u,hu,hu'⟩:=pB _ row total
    have ht:11≤ ∑j,degree (fun i=>M i j):=by
      rw [fN];exact total
    obtain ⟨_,v,hv,hv'⟩:=pB (fun j=>degree (fun i=>M i j)) col ht
    rw [fN] at hv'
    have ne:n≠10:=by unfold n;omega
    have h:Laws n (kI M u v):=by
      unfold kI
      refine ⟨hn.imp_right .inl,fun i=> ?_,fun j=> ?_, ?_, ?_, ?_, ?_,fun e=> (ne e).elim⟩
      · rw [mI];exact row _
      · rw [mI (fun k=>M k (v j))];exact col _
      · exact fun i j k neq sib=>rs _ _ _ (v.injective.ne neq) (hv.1 _ _ sib)
      · exact fun i k j neq sib=>cs _ _ _ (u.injective.ne neq) (hu.1 _ _ sib)
      · intro _ i
        rw [mI]
        exact hu' i
      · intro e
        rw [mI (fun k=>M k (v 0)),hv' 0,if_pos (show (∑i,degree (M i))=11∧ (0:I)=0 from ⟨e,rfl⟩)]
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩:=tB h
    have hp':xR false p:=hp.weaken (by simp)
    have hq':xR false q:=hq.weaken (by simp)
    exact ⟨k,p.trans u,q.trans v,t,by simp [hk,ne],hp'.trans hu,hq'.trans hv,eq⟩
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
variable {b:Bool} {R:Inc} {s:Bool} {i j:Fin 12}
theorem Meet.short_edge (h:sA 35 R) (t:Trees true R)
    (m:Meet true R s i j) (hi:i.val/2=1) (hj:j.val/2=1):False:=by
  have rev (x y:V) (e:side R s x y=true):Adj R (s,x) (!s,y):=
    ⟨show s≠ !s by cases s<;> decide,e⟩
  have rev' (x y:V) (e:side R (!s) x y=true):Adj R (!s,x) (s,y):=
    ⟨show (!s)≠s by cases s<;> decide,e⟩
  have a:=t.last s i
  have d:=t.last (!s) j
  unfold zK at a d
  rw [hi] at a
  rw [hj] at d
  have r:side R s 1 5=true:=by
    have w:=t.two (!s) 1
    rw [Bool.not_not] at w
    exact w
  have w:side R s 1 4=true:=by
    have q:=t.two (!s) 0
    rw [Bool.not_not] at q
    exact q
  have ng (k:Fin 12) (e:k.val/2=1):leaf true k≠5∧leaf true k≠1:=
    (show∀u:Fin 12,u.val/2=1->leaf true u≠5∧leaf true u≠1 by decide) k e
  apply qW h (rev 5 _ a) (tY (rev _ _ m.2.2)) (tY (rev' 5 _ d))
    (tY (rev 1 5 r)) (rev 1 4 w) (tY (rev 4 4 (t.last s 0)))
    (tY (rev' 1 4 (t.two s 0))) (rev' 1 5 (t.two s 1))
  · exact fun e=> (ng j hj).1 (congrArg Prod.snd e).symm
  · exact fun e=> (ng i hi).1 (congrArg Prod.snd e)
  · exact fun e=> (ng j hj).2 (congrArg Prod.snd e)
  · exact fun e=> (by decide: (5:V)≠4) (congrArg Prod.snd e)
  · exact fun e=> (by decide: (1:V)≠4) (congrArg Prod.snd e)
  · exact fun e=> (by decide: (4:V)≠1) (congrArg Prod.snd e)
  · exact fun e=> (by decide: (4:V)≠5) (congrArg Prod.snd e)
def zG (b:Bool) (R:Inc) (s:Bool):Finset (Fin 12):=
  univ.filter (fun j=> ∃i,Meet b R s i j)
def zU (b:Bool) (R:Inc) (s:Bool):Finset V:=
  (univ.filter (zM b)).biUnion (fun i=>univ.filter (Down b R s i))
lemma mJ (h:sA 35 R) (t:Trees b R) (s:Bool):
    (zU b R s).card= (univ.filter (zM b)).card*2:=by
  unfold zU
  rw [card_biUnion]
  · simp [uZ h t]
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d=>
      ne ((mem_filter.mp a).2.unique h t (mem_filter.mp d).2)
lemma kJ (h:sA 35 R) (t:Trees b R) (s:Bool):
    zU b R s⊆ (univ.filter (fresh b))∪ (zG b R s).image (leaf b):=by
  intro y a
  obtain ⟨i,hi,hy⟩:=mem_biUnion.mp a
  rcases (mem_filter.mp hy).2.cases h t (mem_filter.mp hi).2 with f|⟨j,e,e'⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,f⟩)
  · exact mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,i,e⟩,e'.symm⟩)
theorem iT (h:sA 35 R) (t:Trees b R) (s:Bool):
    (if b then 8 else 11)≤ (zG b R s).card∧
    (zG b R s).card≤ (if b then 10 else 12):=by
  have lo:= (card_le_card (kJ h t s)).trans (card_union_le _ _)
  rw [mJ h t,card_image_of_injective _ (uY b)] at lo
  have sub:zG b R s⊆univ.filter (zL b):=by
    intro j hj
    obtain ⟨i,m⟩:= (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,m.2.1⟩
  have up:=card_le_card sub
  have na: (univ.filter (zL b)).card=if b then 10 else 12:=by cases b<;> decide
  have nb: (univ.filter (zM b)).card=if b then 11 else 12:=by cases b<;> decide
  have nf: (univ.filter (fresh b)).card=if b then 14 else 13:=by cases b<;> decide
  rw [na] at up
  rw [nb,nf] at lo
  exact ⟨by split_ifs at* <;> omega,up⟩
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE
def slot (i:Fin 12):I:= ⟨i.val/2,by omega⟩
def cross (b:Bool) (R:Inc) (s:Bool) (i j:I):Bool:=
  decide (∃k l,Meet b R s k l∧slot k=i∧slot l=j)
variable {b:Bool} {R:Inc} {s:Bool}
theorem rN {i j:I}:cross b R s i j=true↔
    ∃k l,Meet b R s k l∧slot k=i∧slot l=j:=decide_eq_true_iff
theorem rO (b:Bool) (R:Inc) (s:Bool) (i j:I):
    cross b R (!s) i j=cross b R s j i:=by
  apply Bool.eq_iff_iff.mpr
  rw [rN,rN]
  constructor
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,by simpa using m.rev,rfl,rfl⟩
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,m.rev,rfl,rfl⟩
theorem rP {i j k l:Fin 12} (h:sA 35 R) (t:Trees b R)
    (u:Meet b R s i j) (v:Meet b R s k l)
    (p:slot i=slot k) (q: (slot j).val/2= (slot l).val/2):
    i=k∧j=l:=by
  have hi:=u.siblings h t v
    ((show∀x y,slot x=slot y->zK x=zK y by decide) _ _ p)
    ((show∀x y, (slot x).val/2= (slot y).val/2->arm x=arm y by decide) _ _ q)
  subst k
  exact ⟨rfl,u.right_unique h t v⟩
theorem gZ (h:sA 35 R) (t:Trees b R) (s:Bool)
    (i j k:I) (ne:j≠k) (eq:j.val/2=k.val/2)
    (e:cross b R s i j=true):cross b R s i k=false:=by
  by_contra! a
  obtain ⟨u,v,m,hu,hv⟩:=rN.mp e
  obtain ⟨x,y,n,hx,hy⟩:=rN.mp ((show∀z:Bool,z≠false->z=true by decide) _ a)
  subst j k
  exact ne (congrArg slot (rP h t m n (hu.trans hx.symm) eq).2)
theorem kK (h:sA 35 R) (t:Trees b R) (s:Bool) (i:I):
    degree (cross b R s i)≤2:=by
  let S:=univ.filter fun k=>slot k=i
  let T:=univ.filter fun j=>cross b R s i j=true
  have witnesses (j:I) (e:j∈T): ∃k∈S,∃l,Meet b R s k l∧slot l=j:=by
    obtain ⟨k,l,m,hk,hl⟩:=rN.mp (mem_filter.mp e).2
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,l,m,hl⟩
  choose! f hf hg using witnesses
  have inj:Set.InjOn f (T:Set I):=by
    intro j hj k hk eq
    obtain ⟨l,m,hl⟩:=hg j hj
    obtain ⟨v,n,hv⟩:=hg k hk
    rw [<-eq] at n
    exact hl.symm.trans ((congrArg slot (m.right_unique h t n)).trans hv)
  have sub:T.image f⊆S:=by
    intro k hk
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hk
    exact hf j hj
  have two:S.card=2:=
    (show∀j:I, (univ.filter fun k=>slot k=j).card=2 by decide) i
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans two.le)
theorem rQ (h:sA 35 R) (t:Trees b R) (s:Bool):
    (if b then 8 else 11)≤ ∑i,degree (cross b R s i):=by
  let S:=univ.filter fun p:Fin 12×Fin 12=>Meet b R s p.1 p.2
  let T:=univ.filter fun p:I×I=>cross b R s p.1 p.2=true
  let f:=fun p:Fin 12×Fin 12=> (slot p.1,slot p.2)
  have inj:Set.InjOn f (S:Set (Fin 12×Fin 12)):=by
    intro a ha d hd eq
    have z:=rP h t (mem_filter.mp ha).2 (mem_filter.mp hd).2
      (congrArg Prod.fst eq)
      (congrArg (fun p:I×I=>p.2.val/2) eq)
    exact Prod.ext z.1 z.2
  have sub:S.image f⊆T:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,rN.mpr
      ⟨q.1,q.2,(mem_filter.mp hq).2,rfl,rfl⟩⟩
  have marks:zG b R s⊆S.image Prod.snd:=by
    intro j hj
    obtain ⟨i,m⟩:= (mem_filter.mp hj).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  calc
    _≤ (zG b R s).card:= (iT h t s).1
    _≤ S.card:= (card_le_card marks).trans card_image_le
    _= (S.image f).card:= (card_image_of_injOn inj).symm
    _≤ T.card:=card_le_card sub
    _=_:=by simp only [T,degree,card_filter,Fintype.sum_prod_type]
theorem pC (h:sA 35 R) (t:Trees true R) (s:Bool):
    (∀j,cross true R s 0 j=false)∧ (∀i,cross true R s i 0=false)∧
      cross true R s 1 1=false:=by
  have e: ∀x,zL true x->slot x≠0:=by decide
  refine ⟨?_,?_,?_⟩
  · intro j
    by_contra! q
    obtain ⟨k,l,m,hk,_⟩:=rN.mp ((show∀z:Bool,z≠false->z=true by decide) _ q)
    exact e _ m.1 hk
  · intro i
    by_contra! q
    obtain ⟨k,l,m,_,hl⟩:=rN.mp ((show∀z:Bool,z≠false->z=true by decide) _ q)
    exact e _ m.2.1 hl
  · by_contra! q
    obtain ⟨k,l,m,hk,hl⟩:=rN.mp ((show∀z:Bool,z≠false->z=true by decide) _ q)
    exact m.short_edge h t (congrArg Fin.val hk) (congrArg Fin.val hl)
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE
def zV (M:Mat) (s:Bool):Mat:=if s then fun i j=>M j i else M
theorem mK (M:Mat) (s:Bool) (i j:I):
    zV M (!s) i j=zV M s j i:=by cases s<;> rfl
def later (f:I->Bool) (i:I):=decide (∃j,j< i∧f j=true)
def child (i:I) (v:Bool):Fin 12:=
  ⟨2*i.val+if v then 1 else 0,by split<;> omega⟩
def upper (u:Fin 12):Bool:=decide (u.val%2=1)
def wing (M:Mat) (s:Bool) (i j:I):Fin 12:=child i (later (zV M s i) j)
theorem pD (i:I) (v:Bool):slot (child i v)=i:=by revert i v;decide
theorem mL (i:I) (v:Bool):upper (child i v)=v:=by revert i v;decide
theorem pE (u:Fin 12):child (slot u) (upper u)=u:=by revert u;decide
lemma vI {f:I->Bool} (d:degree f≤2) {i j:I} (a:f i=true)
    (b:f j=true) (lt:i< j):later f i≠later f j:=by
  have late:later f j=true:=decide_eq_true ⟨i,lt,a⟩
  intro eq
  obtain ⟨k,ki,c⟩:=of_decide_eq_true (eq.trans late)
  have sub: ({k,i,j}:Finset I)⊆univ.filter (fun t=>f t=true):=by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl<;> assumption
  have sz: ({k,i,j}:Finset I).card=3:=by
    rw [card_insert_of_notMem (by simp [ki.ne,(ki.trans lt).ne]),
        card_insert_of_notMem (by simp [lt.ne]),card_singleton]
  have bad:= (card_le_card sub).trans d
  omega
theorem vJ {f:I->Bool} (d:degree f≤2) {i j:I}
    (a:f i=true) (b:f j=true):later f i=later f j↔i=j:=by
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact iff_of_false (vI d a b lt) lt.ne
  · simp
  · exact iff_of_false (vI d b a lt).symm lt.ne.symm
def vK (p:Equiv.Perm I) (r:I->Equiv.Perm Bool):Equiv.Perm (Fin 12) where
  toFun u:=child (p (slot u)) (r (slot u) (upper u))
  invFun v:=child (p.symm (slot v)) ((r (p.symm (slot v))).symm (upper v))
  left_inv u:=by simp only [pD,mL,Equiv.symm_apply_apply,pE]
  right_inv v:=by simp only [pD,mL,Equiv.apply_symm_apply,pE]
variable {b:Bool} {R:Inc} {M:Mat}
abbrev zW:=Bool->Equiv.Perm I
def zX (b:Bool) (R:Inc) (M:Mat) (p:zW):=
  ∀s i j,zV M s i j=cross b R s (p s i) (p (!s) j)
theorem zX.bound {p:zW} (rank:zX b R M p)
    (h:sA 35 R) (t:Trees b R) (s:Bool) (i:I):
    degree (zV M s i)≤2:=by
  let S:=univ.filter (fun j=>zV M s i j=true)
  have sub:S.map (p (!s)).toEmbedding⊆
      univ.filter (fun j=>cross b R s (p s i) j=true):=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(rank s i j).symm.trans (mem_filter.mp hj).2⟩
  have le:= (card_le_card sub).trans (kK h t s (p s i))
  rw [card_map] at le
  exact le
theorem zX.order {p:zW} (rank:zX b R M p)
    (h:sA 35 R) (t:Trees b R) (s:Bool) (i:I):
    ∃r:Equiv.Perm Bool, (b=true->p s i=0->r false=false)∧
    ∀j u v,Meet b R s u v->slot u=p s i->slot v=p (!s) j->
      r (later (zV M s i) j)=upper u:=by
  let S:=univ.filter (fun j=>zV M s i j=true)
  have real (j:I) (hj:j∈S):
      ∃u v,Meet b R s u v∧slot u=p s i∧slot v=p (!s) j:=
    rN.mp ((rank s i j).symm.trans (mem_filter.mp hj).2)
  by_cases block:b=true∧p s i=0
  · refine ⟨Equiv.refl _,fun _ _=>rfl,?_⟩
    intro j u v e hu _
    exact ((show∀c k,zL c k->c=true->slot k≠0 by decide) b u e.1
      block.1 (hu.trans block.2)).elim
  choose! f g fg using real
  have inj (x:I) (hx:x∈S) (y:I) (hy:y∈S):
      upper (f x)=upper (f y)↔x=y:=by
    constructor
    · intro eq
      obtain ⟨u,a,c⟩:=fg x hx
      obtain ⟨v,d,e⟩:=fg y hy
      have key:f x=f y:=by
        rw [<-pE (f x),<-pE (f y),a,d,eq]
      rw [<-key] at v
      exact (p (!s)).injective (c.symm.trans ((congrArg slot (u.right_unique h t v)).trans e))
    · rintro rfl
      rfl
  obtain ⟨r,spec⟩:=aS.gU (later (zV M s i)) (fun j=>upper (f j)) S
    (fun x hx y hy=> (vJ (rank.bound h t s i) (mem_filter.mp hx).2
      (mem_filter.mp hy).2).trans (inj x hx y hy).symm)
  refine ⟨r,fun a d=> (block ⟨a,d⟩).elim,?_⟩
  intro j u v e hu hv
  have hj:j∈S:=mem_filter.mpr ⟨mem_univ _,(rank s i j).trans
    (rN.mpr ⟨u,v,e,hu,hv⟩)⟩
  obtain ⟨m,hf,hg⟩:=fg j hj
  have eq:=rP h t m e (hf.trans hu.symm)
    (congrArg (fun z:I=>z.val/2) (hg.trans hv.symm))
  exact (spec j hj).trans (congrArg upper eq.1)
end aO.aT
namespace aO.aT
open aC aO.aK aO.aK.aE aO.aF
abbrev Kids:=Bool->Equiv.Perm (Fin 12)
def pF (b:Bool) (R:Inc) (M:Mat) (p:zW) (q:Kids):Prop:=
  ∀s i j u v,Meet b R s u v->slot u=p s i->slot v=p (!s) j->
    q s (wing M s i j)=u
def pG (b:Bool) (R:Inc) (M:Mat):Prop:=
  ∀s u v,Meet b R s u v↔
    zV M s (slot u) (slot v)=true∧
    u=wing M s (slot u) (slot v)∧v=wing M (!s) (slot v) (slot u)
variable {b:Bool} {R:Inc} {M:Mat} {p:zW} {q:Kids}
theorem zX.children (rank:zX b R M p) (h:sA 35 R) (t:Trees b R)
    (hp0:b=true-> ∀s,p s 0=0):
    ∃q:Kids, (∀s i,slot (q s i)=p s (slot i))∧
      (b=true-> ∀s,q s 0=0)∧pF b R M p q:=by
  choose r fix order using rank.order h t
  refine ⟨fun s=>vK (p s) (r s),?_,?_,?_⟩
  · intro s i
    exact pD _ _
  · intro hb s
    change child (p s 0) (r s 0 false)=0
    rw [fix s 0 hb (hp0 hb s),hp0 hb s]
    rfl
  · intro s i j u v m hu hv
    change child (p s (slot (wing M s i j))) (r s (slot (wing M s i j))
      (upper (wing M s i j)))=u
    rw [wing,pD,mL,order s i j u v m hu hv,<-hu,pE]
theorem iU (rank:zX b R M p)
    (hp0:b=true-> ∀s,p s 0=0)
    (hq: ∀s i,slot (q s i)=p s (slot i)) (kids:pF b R M p q)
    (r:Perms) (hr: ∀s i,r (!s) (leaf b i)=leaf b (q s i)):
    pG b (xC R r) M:=by
  have ac (s:Bool) (u:Fin 12):zL b u↔zL b (q s u):=by
    have key: ∀a k,zL a k↔a=false∨slot k≠0:=by decide
    rw [key,key,hq]
    cases e:b
    · simp
    · have f:p s (slot u)≠0↔slot u≠0:=by
        have z:p s (slot u)≠p s 0↔slot u≠0:= (p s).injective.ne_iff
        rwa [hp0 e s] at z
      simp [f]
  have mv (s:Bool) (u v:Fin 12):
      Meet b (xC R r) s u v↔Meet b R s (q s u) (q (!s) v):=by
    have a:=hr (!s) v
    rw [Bool.not_not] at a
    unfold Meet
    rw [ac s u,ac (!s) v,kA,aO.aN.relabel,a,hr]
  intro s u v
  rw [mv,rank]
  constructor
  · intro m
    have l:=kids s _ _ _ _ m (hq s u) (hq (!s) v)
    have c:=kids (!s) (slot v) (slot u) _ _ m.rev (hq (!s) v) (by
      rw [Bool.not_not];exact hq s u)
    exact ⟨rN.mpr ⟨_,_,m,hq s u,hq (!s) v⟩,(q s).injective l.symm,
      (q (!s)).injective c.symm⟩
  · rintro ⟨edge,hu,hv⟩
    obtain ⟨a,d,m,ha,hd⟩:=rN.mp edge
    have x:q s u=a:= (congrArg (q s) hu).trans (kids s _ _ _ _ m ha hd)
    have y:q (!s) v=d:= (congrArg (q (!s)) hv).trans
      (kids (!s) (slot v) (slot u) _ _ m.rev hd (by rw [Bool.not_not];exact ha))
    rwa [x,y]
theorem pG.claim {s:Bool} {i j:I} (al:pG b R M)
    (e:zV M s i j=true):
    Meet b R s (wing M s i j) (wing M (!s) j i):=by
  apply (al _ _ _).mpr
  have key (a:Bool) (x y:I):slot (wing M a x y)=x:=pD _ _
  rw [key,key]
  exact ⟨e,rfl,rfl⟩
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE
def busy (M:Mat) (s:Bool) (i:Fin 12):Bool:=
  decide (∃j:I,zV M s (slot i) j=true∧wing M s (slot i) j=i)
def need (b:Bool) (M:Mat) (s:Bool) (i:Fin 12):ℕ:=
  if zM b i then (if busy M s i then 1 else 2) else 0
def rR (f:Fin 12->ℕ) (i:Fin 12):ℕ:=
  ∑u:Fin 12,if u< i then f u else 0
def rS (n:ℕ):V:=if n=13 then 10 else Fin.ofNat 35 (22+n)
def allot (b:Bool) (M:Mat) (s:Bool) (i:Fin 12):Finset V:=
  (range (need b M s i)).image fun k=>rS (rR (need b M s) i+k)
variable {b:Bool} {R:Inc} {M:Mat}
theorem rT (h:sA 35 R) (t:Trees b R) (al:pG b R M)
    (s:Bool) (i:Fin 12):
    need b M s i≤ (univ.filter fun x=>Down b R s i x∧fresh b x).card:=by
  let D:=univ.filter (Down b R s i)
  let U:=univ.filter (fun x=>Down b R s i x∧fresh b x)
  have two:D.card=2:=uZ h t s i
  unfold need
  by_cases a:zM b i
  · rw [if_pos a]
    by_cases seen: ∃j,Meet b R s i j
    · obtain ⟨j,m⟩:=seen
      have occ:busy M s i=true:=by
        obtain ⟨e,u,_⟩:= (al _ _ _).mp m
        exact decide_eq_true ⟨slot j,e,u.symm⟩
      have sub:D⊆insert (leaf b j) U:=by
        intro y hy
        have dy:= (mem_filter.mp hy).2
        rcases Down.cases h t dy a with f|⟨k,g,rfl⟩
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,dy,f⟩)
        · exact mem_insert.mpr (Or.inl (congrArg (leaf b) (m.right_unique h t g).symm))
      have count:= (card_le_card sub).trans (card_insert_le _ _)
      rw [if_pos occ]
      change 1≤ U.card
      omega
    · have sub:D⊆U:=by
        intro x hx
        have d:= (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _,d,?_⟩
        rcases Down.cases h t d a with e|⟨j,m,_⟩
        · exact e
        · exact (seen ⟨j,m⟩).elim
      have le:=card_le_card sub
      change (if busy M s i then 1 else 2)≤ U.card
      split<;> omega
  · rw [if_neg a]
    exact Nat.zero_le _
theorem vL (h:sA 35 R) (t:Trees b R) (al:pG b R M) (s:Bool):
    ∑i,need b M s i≤ if b then 14 else 13:=by
  let A (i:Fin 12):=univ.filter (fun x=>Down b R s i x∧fresh b x)
  have eq: (univ.biUnion A).card= ∑i, (A i).card:=by
    apply card_biUnion
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d=>
      ne (Down.unique h t (mem_filter.mp a).2.1 (mem_filter.mp d).2.1)
  have sub:univ.biUnion A⊆univ.filter (fresh b):=by
    intro x hx
    obtain ⟨i,_,e⟩:=mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2⟩
  calc
    _≤ ∑i, (A i).card:=sum_le_sum (fun i _=>rT h t al s i)
    _=_:=eq.symm
    _≤ _:=card_le_card sub
    _=_:=by cases b<;> decide
lemma mM (f:Fin 12->ℕ) (i:Fin 12):
    rR f i+f i= ∑u:Fin 12,if u≤ i then f u else 0:=by
  unfold rR
  have one:f i= ∑u:Fin 12,if u=i then f u else 0:=by simp
  conv_lhs=>rhs;rw [one]
  rw [<-sum_add_distrib]
  exact sum_congr rfl (fun u _=>by split_ifs<;> omega)
lemma mN (b:Bool) (x:ℕ) (lt:x< if b then 14 else 13):
    fresh b (rS x):=by
  cases b<;> norm_num at lt<;> interval_cases x<;> decide
lemma rU (x y:ℕ) (a:x<14) (c:y<14) (e:rS x=rS y):
    x=y:=by
  have h: ∀i j:Fin 14,rS i.val=rS j.val->i.val=j.val:=by decide
  exact h ⟨x,a⟩ ⟨y,c⟩ e
lemma mO (h:sA 35 R) (t:Trees b R) (al:pG b R M) (s:Bool)
    (i:Fin 12) {n:ℕ} (hn:n< need b M s i):
    rR (need b M s) i+n< if b then 14 else 13:=by
  apply lt_of_lt_of_le (Nat.add_lt_add_left hn _)
  rw [mM]
  exact (sum_le_sum (fun j _=>show (if j≤ i then need b M s j else 0)≤
    need b M s j by split<;> omega)).trans (vL h t al s)
theorem mP (h:sA 35 R) (t:Trees b R) (al:pG b R M)
    (s:Bool) (i:Fin 12) (x:V) (hx:x∈allot b M s i):fresh b x:=by
  obtain ⟨n,hn,rfl⟩:=mem_image.mp hx
  exact mN b _ (mO h t al s i (mem_range.mp hn))
theorem hA (h:sA 35 R) (t:Trees b R) (al:pG b R M)
    (s:Bool) (i j:Fin 12) (x:V) (hi:x∈allot b M s i) (hj:x∈allot b M s j):i=j:=by
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hi
  obtain ⟨v,hv,ev⟩:=mem_image.mp hj
  have lu:=mem_range.mp hu
  have lv:=mem_range.mp hv
  have eq:=rU _ _ ((mO h t al s j lv).trans_le (by split<;> decide))
    ((mO h t al s i lu).trans_le (by split<;> decide)) ev
  have mono (a d:Fin 12) (lt:a< d):
      rR (need b M s) a+need b M s a≤ rR (need b M s) d:=by
    rw [mM,rR]
    apply sum_le_sum
    intro z _
    split_ifs<;> omega
  rcases lt_trichotomy i j with l|e|g
  · have:=mono _ _ l
    omega
  · exact e
  · have:=mono _ _ g
    omega
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR
abbrev Arc:=Bool×V×V
def arcOk (R:Inc) (a:Arc):=side R a.1 a.2.1 a.2.2=true
def vM (b:Bool) (s:Bool):List Arc:=
  ((List.finRange 3).map fun i=> (s,0,Fin.ofNat 35 (1+i.val)))++
  ((List.finRange 6).map fun i=> (!s,Fin.ofNat 35 (1+i.val/2),Fin.ofNat 35 (4+i.val)))++
  ((List.finRange 12).map fun i=> (s,zK i,leaf b i))
def rV (b:Bool) (M:Mat):List Arc:=
  (List.finRange 6).flatMap fun i=>
    ((List.finRange 6).filter (M i)).map fun j=>
      (false,leaf b (wing M true j i),leaf b (wing M false i j))
def vN (b:Bool) (M:Mat) (s:Bool):List Arc:=
  (List.finRange 12).flatMap fun i=>
    (List.range (need b M s i)).map fun k=>
      (s,rS (rR (need b M s) i+k),leaf b i)
def zY (b:Bool) (M:Mat):List Arc:=
  vM b false++vM b true++rV b M++
    vN b M false++vN b M true
def zZ (g:Table) (a:Arc):=g.addI a.1 a.2.1 a.2.2
def build (b:Bool) (M:Mat):Table:= (zY b M).foldl zZ {}
variable {b:Bool} {M:Mat} {R:Inc}
theorem rW (t:Trees b R) (al:pG b R M)
    (extra: ∀s i x,x∈allot b M s i->Down b R s i x):
    ∀a∈zY b M,arcOk R a:=by
  have base (s:Bool): ∀a∈vM b s,arcOk R a:=by
    intro a ha
    simp only [vM,List.mem_append,List.mem_map] at ha
    rcases ha with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact t.one s i
    · exact t.two s i
    · exact t.last s i
  have pairs: ∀a∈rV b M,arcOk R a:=by
    intro a ha
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hi
    exact (al.claim (s:=false) (i:=i) (j:=j) (List.mem_filter.mp hj).2).2.2
  have extras (s:Bool): ∀a∈vN b M s,arcOk R a:=by
    intro a ha
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ha
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hi
    exact (extra s i _ (mem_image.mpr ⟨k,mem_range.mpr (List.mem_range.mp hk),rfl⟩)).2
  intro a ha
  simp only [zY,List.mem_append] at ha
  rcases ha with (((u|u)|u)|u)|u
  · exact base false a u
  · exact base true a u
  · exact pairs a u
  · exact extras false a u
  · exact extras true a u
def Fits (R:Inc) (g:Table):=
  SymmI g∧oL g (fun s x y=>side R s x y=true)
theorem rX (L:List Arc) (ok: ∀a∈L,arcOk R a)
    (g:Table) (hg:Fits R g):Fits R (L.foldl zZ g):=by
  induction L generalizing g with
  | nil=>exact hg
  | cons a L ih=>
    apply ih (fun x hx=>ok x (List.mem_cons_of_mem _ hx))
    have e:side R a.1 a.2.1 a.2.2=true:=ok a (by simp)
    have rev:side R (!a.1) a.2.2 a.2.1=true:=by rw [qU];exact e
    exact ⟨hg.1.add _ _ _,(hg.2.put e).put rev⟩
theorem pH (t:Trees b R) (al:pG b R M)
    (extra: ∀s i x,x∈allot b M s i->Down b R s i x):
    Fits R (build b M):=by
  apply rX _ (rW t al extra)
  refine ⟨?_,uI _⟩
  intro s x y
  simp [rB]
def pI (k:Fin 174):ℕ×ℕ:=
  let g:=build (decide (kind k=10)) (aO.aT.mask (aO.aT.seed k))
  (g.pt,g.ln)
end aO.aT
namespace aO.aI
open aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR Finset
def Avoid (R:Inc):= ∀s, ¬ ∃S:Finset V,S.card=5∧
  ∀i∈S,∀j∈S,i≠j->wU (side R s) i j
structure Fits (R:Inc) (q:Data):Prop where
  valid:sA 35 R
  avoid:Avoid R
  edges:oL q.g (fun s x y=>side R s x y=true)
  symm:SymmI q.g
  banned:oL q.ban (fun s x y=>side R s x y≠true)
variable {R:Inc} {q:Data} {s:Bool} {x y z:V}
def init (g:Table):Data:= {g:=g}
theorem Fits.reset (h:Fits R q):Fits R (init q.g):=
  ⟨h.valid,h.avoid,h.edges,h.symm,uI _⟩
theorem Fits.addI (h:Fits R q) (e:side R s x y=true):
    Fits R {q with g:=q.g.addI s x y}:=by
  have rev:side R (!s) y x=true:=by rw [qU];exact e
  exact {h with edges:= (h.edges.put e).put rev,symm:=h.symm.add s x y}
theorem Fits.addBan (h:Fits R q) (e:side R s x y≠true):
    Fits R {q with ban:=q.ban.addI s x y}:=by
  have rev:side R (!s) y x≠true:=by rw [qU];exact e
  exact {h with banned:= (h.banned.put e).put rev}
theorem Fits.neighbors_card (h:Fits R q) (s:Bool) (x:V):
    (neighbors R s x).card=3:= (oE h.valid s).rows x
theorem Fits.subG (h:Fits R q) (s:Bool) (x:V):
    bits (q.g.row s x)⊆neighbors R s x:=
  fun y hy=>mem_filter.mpr ⟨mem_univ _,h.edges s x y hy⟩
theorem Fits.space (h:Fits R q) (e:side R s x y=true)
    (miss:y∉bits (q.g.row s x)):q.g.full s x=false:=by
  have strict:bits (q.g.row s x)⊂neighbors R s x:=
    ⟨h.subG s x,fun bad=>miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt:=card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt:q.g.row s x<2^35:=mW _ _ _
  rw [Table.full,yI,hG hlt]
  change decide (min 3 (bits (q.g.row s x)).card=3)=false
  exact decide_eq_false (by omega)
theorem Fits.subU (h:Fits R q) (s:Bool) (x:V):
    neighbors R s x⊆bits (q.upper s x):=by
  intro y hy
  have edge:= (mem_filter.mp hy).2
  by_cases old:y∈bits (q.g.row s x)
  · unfold Data.upper
    dsimp only
    split
    · exact old
    · exact uH.mpr (yZ.mpr (Or.inl old))
  have rev:side R (!s) y x=true:=by rw [qU];exact edge
  have miss:x∉bits (q.g.row (!s) y):=mt (h.symm s x y).mpr old
  have room:y∈bits (q.g.room (!s)):=by
    apply mA.mpr
    exact ⟨List.mem_finRange _,by rw [h.space rev miss];rfl⟩
  have absent:y∉bits (sH 35 (q.g.get s) (q.g.get (!s)) x.val):=by
    intro hr
    have sub: ∀i j:V, (wA 35 (q.g.get s) i.val).testBit j.val=true->
        side R s i j=true:=fun i j v=>h.edges s i j (mem_bits.mpr v)
    have sym: ∀i j:V, (wA 35 (q.g.get s) i.val).testBit j.val=
        (wA 35 (q.g.get (!s)) j.val).testBit i.val:=by
      intro i j
      exact Bool.eq_iff_iff.mpr (mem_bits.symm.trans ((h.symm s i j).trans mem_bits))
    have no: (wA 35 (q.g.get s) x.val).testBit y.val=false:=by
      apply Bool.eq_false_iff.mpr
      exact fun eq=>old (mem_bits.mpr eq)
    exact fY (oE h.valid s) sub sym edge no (mem_bits.mp hr)
  simp only [Data.upper,h.space edge old,Bool.false_eq_true, ↓reduceIte]
  apply uH.mpr
  apply yZ.mpr
  right
  refine uF.mpr ⟨room,?_⟩
  intro z
  exact (yZ.mp z).elim (fun hz=>h.banned s x y hz edge) absent
theorem Fits.inBall (h:Fits R q) (a:yH (side R s) x y):y∈bits (q.ball s x):=by
  obtain ⟨_,l,first,yJ⟩:=a
  have rev:side R (!s) l y=true:=by rw [qU];exact yJ
  have u:=h.subU s x (show l∈neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v:=h.subU (!s) l (show y∈neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact yZ.mpr (Or.inr (oM (List.mem_finRange _) u v))
theorem Fits.missing (h:Fits R q) (test:q.missing s x y=true):
    wU (side R s) x y:=by
  rw [Data.missing,beq_iff_eq] at test
  have center (u:V):u∈bits (q.ball s u):=yZ.mpr (Or.inl (mem_mask.mpr rfl))
  refine ⟨?_,fun e=>hit (h.inBall e) (center y) test,?_⟩
  · intro eq
    subst y
    exact hit (center x) (center x) test
  · rintro m ⟨a,ne,l,ml,yl⟩
    have rev:yH (side R s) y m:= ⟨ne.symm,l,yl,ml⟩
    exact hit (h.inBall a) (h.inBall rev) test
def vO (q:Data) (s:Bool) (x:V):Bool:=
  decide (yI (q.upper s x)<3)
theorem Fits.enough (h:Fits R q) (bad:vO q s x=true):False:=by
  have le:=card_le_card (h.subU s x)
  rw [h.neighbors_card s x] at le
  rw [vO,yI,hG (uG q s x),decide_eq_true_eq] at bad
  change min 3 (bits (q.upper s x)).card<3 at bad
  omega
def prune (q:Data) (s:Bool) (x y:V):Data:=
  if vO {q with g:=q.g.addI s x y} s x then
    {q with ban:=q.ban.addI s x y}
  else q
theorem Fits.prune_ok (h:Fits R q) (s:Bool) (x y:V):
    Fits R (prune q s x y):=by
  unfold prune
  split
  · rename_i bad
    exact h.addBan (fun e=> (h.addI e).enough bad)
  · exact h
def Aa (q:Data) (s:Bool) (x y:V):Bool:=
  decide (cap 4 (q.upper s x)≤3)&& (q.upper s x).testBit y.val
theorem Fits.must (h:Fits R q) (test:Aa q s x y=true):
    side R s x y=true:=by
  rw [Aa,Bool.and_eq_true,decide_eq_true_eq,zA _ (uG _ _ _)] at test
  have eq:neighbors R s x=bits (q.upper s x):=
    eq_of_subset_of_card_le (h.subU s x) (by rw [h.neighbors_card s x];omega)
  have hy:y∈bits (q.upper s x):=mem_bits.mpr test.2
  rw [<-eq] at hy
  exact (mem_filter.mp hy).2
def five (q:Data) (s:Bool) (b:ℕ):Bool:=
  let m:=b%2^35
  (cap 6 m==5)&& (List.finRange 35).all fun i=>
    !m.testBit i.val|| (List.finRange 35).all fun j=>
      (!m.testBit j.val||i==j)||q.missing s i j
theorem Fits.no_five {b:ℕ} (h:Fits R q) (bad:five q s b=true):False:=by
  let m:=b%2^35
  have lt:m<2^35:=Nat.mod_lt _ (Nat.two_pow_pos _)
  change ((cap 6 m==5)&& (List.finRange 35).all fun i=>
    !m.testBit i.val|| (List.finRange 35).all fun j=>
      (!m.testBit j.val||i==j)||q.missing s i j)=true at bad
  rw [Bool.and_eq_true,beq_iff_eq,zA _ lt,List.all_eq_true] at bad
  refine h.avoid s ⟨bits m,by omega,?_⟩
  intro i hi j hj ne
  have ti:=bad.2 i (List.mem_finRange i)
  have ii:=mem_bits.mp hi
  have jj:=mem_bits.mp hj
  rw [ii,Bool.not_true,Bool.false_or,List.all_eq_true] at ti
  have tj:=ti j (List.mem_finRange j)
  apply h.missing
  simpa [jj,ne] using tj
end aO.aI
namespace aO.aI
open aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR Finset
variable {R:Inc} {q:Data} {s:Bool} {x y z:V}
theorem Avoid.perm (h:Avoid R) (p:Perms):Avoid (xC R p):=by
  rintro s ⟨A,card,far⟩
  apply h s
  refine ⟨A.image (p s), (card_image_of_injective _ (p s).injective).trans card,?_⟩
  intro i hi j hj ne
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hi
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hj
  exact (fK _ _ _ _ _).mp
    (far u hu v hv (fun e=>ne (congrArg (p s) e)))
theorem Fits.swap (h:Fits R q) (rows:q.g.row (!s) y=q.g.row (!s) z)
    (e:side R s x y=true): ∃R',Fits R' (init (q.g.addI s x z)):=by
  let p:Perms:=fun t=>if t=s then Equiv.refl V else Equiv.swap y z
  have ne: (!s)≠s:=by cases s<;> decide
  have fixed (u:V):p s u=u:=by simp [p]
  have same (u:V):q.g.row (!s) (p (!s) u)=q.g.row (!s) u:=by
    simp only [p,if_neg ne]
    by_cases eq:u=y
    · subst u
      rw [Equiv.swap_apply_left,rows]
    by_cases eq':u=z
    · subst u
      rw [Equiv.swap_apply_right,rows]
    rw [Equiv.swap_apply_of_ne_of_ne eq eq']
  have old:Fits (xC R p) (init q.g):=by
    refine ⟨h.valid.perm _ _,h.avoid.perm _,?_,h.symm,uI _⟩
    intro t i j hit
    change j∈bits (q.g.row t i) at hit
    rw [kA]
    change side R t (p t i) (p (!t) j)=true
    have dirs:t=s∨t= !s:=by cases t<;> cases s<;> decide
    rcases dirs with eq|eq
    · subst t
      rw [fixed]
      apply h.edges
      rw [h.symm,same]
      exact (h.symm _ _ _).mp hit
    · subst t
      rw [Bool.not_not,fixed]
      apply h.edges
      rw [same]
      exact hit
  refine ⟨xC R p,old.addI ?_⟩
  rw [kA]
  change side R s (p s x) (p (!s) z)=true
  have flip:p (!s) z=y:=by simp [p,ne]
  rw [fixed,flip]
  exact e
def Ab (q:Data) (s:Bool) (x:V):=wC (q.upper s x) (q.g.row s x)
def Ac (g:Table) (s:Bool) (x:V) (left:ℕ):Prop:=
  ∃y∈bits left,∃R,Fits R (init g)∧side R s x y=true
theorem Fits.choose (h:Fits R q) (short:q.g.full s x=false):
    Ac q.g s x (Ab q s x):=by
  have lt:q.g.row s x<2^35:=mW _ _ _
  have few: (bits (q.g.row s x)).card<3:=by
    rw [Table.full,yI,hG lt] at short
    change decide (min 3 (bits (q.g.row s x)).card=3)=false at short
    by_contra! big
    rw [decide_eq_true (by omega:min 3 (bits (q.g.row s x)).card=3)] at short
    contradiction
  have extra: ∃y∈neighbors R s x,y∉bits (q.g.row s x):=by
    by_contra! allEdges
    have sub:neighbors R s x⊆bits (q.g.row s x):=fun y hy=>allEdges y hy
    have le:=card_le_card sub
    rw [h.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩:=extra
  exact ⟨y,uF.mpr ⟨h.subU _ _ inc,miss⟩,R,h.reset,(mem_filter.mp inc).2⟩
def yF (g:Table) (s:Bool) (y z:V):ℕ:=
  if g.row (!s) y==g.row (!s) z then mask y|||mask z else mask y
theorem Ad {g:Table} {left:ℕ} (y z:V) (h:Ac g s x left)
    (bad: (∃R,Fits R (init (g.addI s x y)))->False):
    Ac g s x (wC left (yF g s y z)):=by
  obtain ⟨u,hu,R,ok,e⟩:=h
  refine ⟨u,uF.mpr ⟨hu,?_⟩,R,ok,e⟩
  have miss:u∉bits (mask y):=by
    intro hit
    have eq:=mem_mask.mp hit
    subst u
    exact bad ⟨R,ok.addI e⟩
  unfold yF
  split
  · rename_i test
    intro hit
    have eq:=mem_mask.mp ((yZ.mp hit).resolve_left miss)
    subst u
    exact bad (ok.swap (beq_iff_eq.mp test).symm e)
  · exact miss
end aO.aI
namespace aO.aI
open aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR Finset
inductive Task where
  | solve (q:Data)
  | choose (g:Table) (s:Bool) (x:V) (left:ℕ)
def Task.feasible:Task->Prop
  | .solve q=> ∃R,Fits R q
  | .choose g s x left=>Ac g s x left
inductive Tree where
  | close (s:Bool) (x:V)
  | clique (s:Bool) (b:ℕ)
  | cut (s:Bool) (x y:V) (tail:Tree)
  | force (s:Bool) (x y:V) (tail:Tree)
  | fork (s:Bool) (x:V) (choices:Tree)
  | take (y z:V) (child rest:Tree)
  | done
def Tree.check:Tree->Task->Bool
  | .close s x, .solve q=>vO q s x
  | .clique s b, .solve q=>five q s b
  | .cut s x y tail, .solve q=>tail.check (.solve (prune q s x y))
  | .force s x y tail, .solve q=>
    Aa q s x y&&tail.check (.solve (init (q.g.addI s x y)))
  | .fork s x choices, .solve q=>
    (!q.g.full s x)&&choices.check (.choose q.g s x (Ab q s x))
  | .take y z child rest, .choose g s x left=>
    child.check (.solve (init (g.addI s x y)))&&
      rest.check (.choose g s x (wC left (yF g s y z)))
  | .done, .choose _ _ _ left=>left==0
  | _,_=>false
theorem Tree.reject (t:Tree) {task:Task} (good:t.check task=true)
    (h:task.feasible):False:=by
  induction t generalizing task with
  | close s x=>
    cases task with
    | solve q=>
      obtain ⟨R,hq⟩:=h
      exact hq.enough (s:=s) (x:=x) good
    | choose=>simp [Tree.check] at good
  | clique s b=>
    cases task with
    | solve q=>
      obtain ⟨R,hq⟩:=h
      exact hq.no_five (s:=s) (b:=b) good
    | choose=>simp [Tree.check] at good
  | cut s x y tail ih=>
    cases task with
    | solve q=>
      obtain ⟨R,hq⟩:=h
      exact ih (task:= .solve (prune q s x y)) good ⟨R,hq.prune_ok s x y⟩
    | choose=>simp [Tree.check] at good
  | force s x y tail ih=>
    cases task with
    | solve q=>
      obtain ⟨R,hq⟩:=h
      rw [Tree.check,Bool.and_eq_true] at good
      exact ih good.2 ⟨R,(hq.addI (hq.must good.1)).reset⟩
    | choose=>simp [Tree.check] at good
  | fork s x choices ih=>
    cases task with
    | solve q=>
      obtain ⟨R,hq⟩:=h
      rw [Tree.check,Bool.and_eq_true] at good
      have short:q.g.full s x=false:=by simpa using good.1
      exact ih good.2 (hq.choose short)
    | choose=>simp [Tree.check] at good
  | take y z child rest ih jh=>
    cases task with
    | solve=>simp [Tree.check] at good
    | choose g s x left=>
      rw [Tree.check,Bool.and_eq_true] at good
      exact jh good.2 (Ad y z h (ih good.1))
  | done=>
    cases task with
    | solve=>simp [Tree.check] at good
    | choose g s x left=>
      obtain ⟨y,hit,_⟩:=h
      have eq:left=0:=by simpa [Tree.check] using good
      simp [eq] at hit
def decode:ℕ->Bool->ℕ->Tree
  | 0,_,_=> .done
  | d+1,mode,n=>
    if mode then
      if n=0 then .done else
      let pair:=n.testBit 0
      let off:=if pair then 13 else 8
      let key:= (n>>>2)% (if pair then 2048 else 64)-1
      let y:=Fin.ofNat 35 (if pair then key/35 else key)
      let z:=Fin.ofNat 35 key
      let tail:=n>>>off
      if n.testBit 1 then
        let width:=tail%131072
        .take y z (decode d false ((tail>>>17)% (1<<<width)))
          (decode d true (tail>>> (17+width)))
      else .take y z (decode d false tail) .done
    else
      let v:=n>>>2
      let k:=v%4096
      let x:=Fin.ofNat 35 (k/35)
      let y:=Fin.ofNat 35 k
      let s:=decide (1225≤ k)
      match n%4 with
      | 0=>if v<70 then .close (decide (35≤ v)) (Fin.ofNat 35 v)
             else .clique (v.testBit 0) (v>>>1)
      | 1=> .cut s x y (decode d false (n>>>14))
      | 2=> .force s x y (decode d false (n>>>14))
      | _=>
        let p:=v%128
        .fork (decide (35≤ p)) (Fin.ofNat 35 p) (decode d true (n>>>9))
def yG (u:ℕ×ℕ) (d n:ℕ):Bool:=
  (decode d false n).check (.solve (init ⟨u.1,u.2⟩))
def Ae (u:ℕ×ℕ):Prop:= ∀R,Fits R (init ⟨u.1,u.2⟩)->False
theorem kL {u:ℕ×ℕ} {d n:ℕ} (h:yG u d n=true):Ae u:=
  fun R f=> (decode d false n).reject (task:= .solve (init ⟨u.1,u.2⟩)) h ⟨R,f⟩
end aO.aI
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
open aO.aJ aO.aS.aR
theorem fO {R:Inc} {S:Finset V} (n:S.card=5)
    (far: ∀i∈S,∀j∈S,i≠j->wU R i j):Five R S:=by
  refine ⟨n, ?_⟩
  intro x hx y hy ne
  obtain ⟨_,nl,nw⟩:=far x hx y hy ne
  apply mem_compl.mpr
  intro hit
  rcases (mem_filter.mp hit).2 with eq | e | ⟨k,u,v⟩
  · exact ne eq.symm
  · exact nl e
  · exact nw k ⟨u,v⟩
theorem kM {R:Inc} (h:sA 35 R) (e: ¬Avoid R):
    sS nY nZ R:=by
  by_contra bad
  apply e
  intro s hs
  obtain ⟨S,sz,far⟩:=hs
  have cert:=iE (oE h s) (fO sz far)
  cases s
  · exact bad cert
  · exact bad (bK cert)
theorem mQ
    (start: ∀R:Inc,sA 35 R->Avoid R->
      ∃ (T:Inc) (k:Fin 174),sA 35 T∧Avoid T∧
        Fits T (build (decide (kind k=10)) (aO.aT.mask (aO.aT.seed k))))
    (cert: ∀k,aI.Ae (pI k)):
    OMA.aA.H2:=by
  intro R rows cols pair sq _columns
  have h:sA 35 R:= ⟨rows,cols,pair,sq⟩
  apply kM h
  intro no
  obtain ⟨T,k,ht,n,a⟩:=start R h no
  exact cert k T ⟨ht,n,a.2,a.1,uI _⟩
end aO.aT
namespace aO.aT
open Finset aC aO.aK aO.aK.aE aO.aF
variable {b:Bool} {R:Inc} {M:Mat}
theorem Trees.flip (t:Trees b R):Trees b (side R true):=by
  have eq (s:Bool):side (side R true) s=side R (!s):=by cases s<;> rfl
  constructor
  · intro s i
    rw [eq]
    exact t.one _ _
  · intro s i
    rw [eq]
    exact t.two (!s) i
  · intro s i
    rw [eq]
    exact t.three _ _
  · intro s i hi
    rw [eq]
    exact t.remote _ _ hi
theorem pJ {p:zW}
    (a: ∀i j,M i j=cross b R false (p false i) (p true j)):
    zX b R M p:=by
  intro s i j
  cases s
  · exact a i j
  · exact (a j i).trans (rO b R false _ _).symm
theorem iV (h:sA 35 R) (n:Avoid R) (t:Trees b R):
    ∃ (U:Inc) (k:Fin 174) (p:zW),sA 35 U∧Avoid U∧
      Trees b U∧b=decide (kind k=10)∧ (∀s,xR b (p s))∧
      zX b U (mask (seed k)) p:=by
  have rev (i j:I):cross b R false i j=cross b R true j i:=
    (rO b R false j i).symm
  have col (j:I):degree (fun i=>cross b R false i j)≤2:=by
    simp only [rev]
    exact kK h t true j
  have cs (i k j:I) (ne:i≠k) (eq:i.val/2=k.val/2):
      cross b R false i j=true->cross b R false k j=false:=by
    rw [rev,rev k j]
    exact gZ h t true _ _ _ ne eq
  have path (e:b=true): (∀j,cross b R false 0 j=false)∧
      (∀i,cross b R false i 0=false)∧cross b R false 1 1=false:=by
    subst b
    exact pC h t false
  obtain ⟨k,p,q,flip,hk,hp,hq,m⟩:=eL b (M:=cross b R false)
    (kK h t false) col (gZ h t false) cs path (rQ h t false)
  cases flip
  · refine ⟨R,k,(fun s=>if s then q else p),h,n,t,hk,?_,?_⟩
    · intro s;cases s
      · exact hp
      · exact hq
    · exact pJ (fun i j=> (m i j).symm)
  · refine ⟨side R true,k,(fun s=>if s then p else q),h.transpose,n.flip true,t.flip,hk,?_,?_⟩
    · intro s;cases s
      · exact hq
      · exact hp
    · apply pJ
      intro i j
      exact (m i j).symm.trans (rev (p j) (q i))
theorem fQ (h:sA 35 R) (n:Avoid R) (t:Trees b R)
    {p:zW} (hp: ∀s,xR b (p s)) (rank:zX b R M p):
    ∃U,sA 35 U∧Avoid U∧Trees b U∧pG b U M:=by
  have fixed (e:b=true) (s:Bool):= ((hp s).2 e).1
  obtain ⟨q,hq,hq0,aligned⟩:=rank.children h t fixed
  obtain ⟨r,tree,moves,_⟩:=iR t p q (fun s=>mH _ (hp s).1)
    fixed (fun s i=>congrArg Fin.val (hq s i)) hq0
  exact ⟨xC R r,h.perm _ _,n.move r,tree,iU rank fixed hq aligned r moves⟩
theorem rY (h:sA 35 R) (n:Avoid R) (t:Trees b R)
    (al:pG b R M):
    ∃U,sA 35 U∧Avoid U∧Fits U (build b M):=by
  have cap (s:Bool) (i:Fin 12):
      (allot b M s i).card≤ (univ.filter fun x=>Down b R s i x∧fresh b x).card:=by
    exact card_image_le.trans ((card_range _).le.trans (rT h t al s i))
  obtain ⟨r,fix,mapped⟩:=zP h t (allot b M) (mP h t al)
    (hA h t al) cap
  have pos:pG b (xC R r) M:=fun s i j=>
    (vA r fix).trans (al s i j)
  exact ⟨xC R r,h.perm _ _,n.move r,pH (t.fix r fix) pos
    (fun s i x a=> (vB r fix).mpr (mapped s i x a))⟩
theorem rZ (h:sA 35 R) (a:Avoid R):
    ∃ (T:Inc) (k:Fin 174),sA 35 T∧Avoid T∧
      Fits T (build (decide (kind k=10)) (mask (seed k))):=by
  obtain ⟨s,x,z,e⟩:=a.pair h
  have hS:=oE h s
  obtain ⟨p,b,t⟩:=fM hS x z e
  obtain ⟨U,k,q,hU,nU,tU,hk,allowed,rank⟩:=iV
    (R:=xC (side R s) p) (hS.perm _ _) ((a.flip s).move p) t
  obtain ⟨W,hW,nW,tW,pos⟩:=fQ hU nU tU allowed rank
  obtain ⟨T,hT,nT,fit⟩:=rY hW nW tW pos
  rw [hk] at fit
  exact ⟨T,k,hT,nT,fit⟩
end aO.aT
namespace aO.aI
open aC aO.aK aO.aK.aE aO.aF
open aO.aS.aR Finset
def Af:List (ℕ×ℕ):= (List.finRange 174).map aO.aT.pI
def safe (l:List (ℕ×ℕ)):= ∀p∈l,Ae p
def Ag:List ℕ->List (ℕ×ℕ)->Bool
  | [],_=>true
  | n::ns,p::ps=>yG p 64 n&&Ag ns ps
  | _, []=>false
theorem zP {ns:List ℕ} {l:List (ℕ×ℕ)} (h:Ag ns l=true)
    (r:safe (l.drop ns.length)):safe l:=by
  induction ns generalizing l with
  | nil=>exact r
  | cons n ns ih=>
    cases l with
    | nil=>simp [Ag] at h
    | cons u us=>
      rw [Ag,Bool.and_eq_true] at h
      have ok:=ih h.2 r
      intro v mem
      rcases List.mem_cons.mp mem with e|tail
      · subst v
        exact kL h.1
      · exact ok v tail
theorem vP:safe []:=by simp [safe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vQ:safe (Af.drop 98):=
  zP (ns:= [0x1c89788ba2c693fc4cd09c89788ba2c693fc27c876614d83060357ea4009a5cfb0058c17c876614d83060357ea6266002d973ee26d,
    0x4224e2934a4cb136a615138c04224e2934a4cb13680101dbe1316000b3922d30d,
    0x361e9279e9ddac9d82f10bb42f2800c98d68b8bcec3d24f453d04f3d3bb4009acdd82f10bb42f2800c98d68b,
    (Jr 0 [0,0x3f9176b866290e95b9b54002d667798150713518ecc69859d6a7149b3ac9d82f10bb42f2800c98d68b80,230,333,0,0x1316007933,90,364]),
    (Jr 0 [0,0xe491f5c3382479000ab33bcc0a8364ec49d926e49e40064c6b,90,199,87,177,0,0x141802e8c0e83]),
    (Jr 0 [0,0x186251a900a2eb209b448d51a94474006460739b865fefcf31a456e9431a5f6001c72,190,272,0,0x4bd5108c30a00e76358ae185]),
    0xe41746412f74c045e16349ee1496cf04348002cd5c82e8c825ee9808bc2869001598d67b,
    (Jr 0 [0,0x6091f8c7d31f2a3f3018261d964650591e58fd851a13284e613570cbfd27e80fa02a7eb801a66077bb1a4f70a4b67821a400166a,325,414,0,0x869005458d67b]),
    (Jr 0 [0,0xfa260293a8bc270738656e7bc9dda60541bf5c978a4ca2e8b1a4f70a4b67821a400166a,194,283,0,0x869003398d67b]),
    (Jr 0 [0,0x1e8820a4150629814e701b4054fab4825ee9808bc2c693dc292d910986a612982a60200406a,165,296,0,0x869002c58d67b]),
    (Jr 0 [0,0x1a1fe17d56212904bcd2fd1775c33d097ac42520973a5e22e8801598d67b70,100,244,0,0x21ac007070d,88,275,0,0x186b001918d67b]),
    (Jr 0 [0,0xf81d3a708a0c482122fc60539c3b501d4055110891f647591c4006660773b1a4f70a4b67821a400166a,242,331,0,0x869003f98d67b]),
    0x432509941650193f4f4574864a13282ca0327e9e8a8f944d2006b70dc045eb134800918d6834786269,
    (Jr 0 [0,0x3440daff0beab14f386608942a3f26871a0520,69,78,0,0x10020981cb62ed453c00d2635f6,199,261,0,0x102d98d6ff1769fe17d5402385cff]),
    (Jr 0 [0,0x6088fc9c4d17945c19d0574153052c0db14f3867b0e993834d818bcf098b65a180a5f9d6435f92f747aa40e003fbf16c5da8a7801f8c6b,129,438,251,424,0,0x200ee635bfc03465cff]),
    0x7c45a515d634a2e03e22d28aea62c0031635a2d2f9,
    0x7c458515d634a2e03e22c28aea62c0031635a2d2f9,
    (Jr 0 [0,0xe83ae4eb582ce83ae4eb50011bb19dc32ef302a0d93d10f243490d588b44014f793bb40064d46770cc0d30d17b60b27f7ea90353ea4f1d302a0c0248c6b,140,491,279,469,0,0x1021cc6b4180720c0e83]),
    (Jr 0 [0,0xc243c30aac19301ebf62e19f1176c4c32d544788bb6261645800626072d802458d70388,78,283,0,0xc70c005c70d,146,314,0,0x31c30027d8d703]),
    (Jr 0 [0,0xf61d327069b0260541b27c260a2f2bce7d130117840048dc7f80f9178c4cb0ecc06cff100135f96e7302a0c0212c6b,51,375,252,353,0,0x101e6c6b4180550c0e83]),
    0x3912f117458d27f7c884bf52f94bd52f100203b7225e22e8a2dd178c4ca004e6359fe265,
    0x3e22b28aaa2a28a6c0420eb538a4d9d3444c854c5800bae1bf88aca2aa98b000c58d68b,
    0x1b0f493d14f413bb61c98cd87a49e8a7a09ddb0e4c19c2ec801a5c36ef82945d9,
    0x703f44fcd3de58d22b74e07e89f9a7bc8bd4003f6358ac5d9,
    (Jr 0 [0,0xf4874638282c99e13582a5f9e634a2e0cd70cfc44c312a800918d70b8c,135,231,0,0xc944009570dfc44c312ac9440032635c2e479]),
    (Jr 0 [0,0x3004a04d0a302a0e26a79c96d8d30b3ad4e2936752fa8105fb580,164,209,0,0xc58015acdc898b000598d68b]),
    (Jr 0 [0,0xe83ae4eb582c99e47d70cbbcc0a83648a4c4330ecc3330a9e9b0e4c054ff143a7d115d43445e280a9fe200273d39cfa9302a0c0234c6b,94,435,269,413,0,0x10208c6b4180640c0e83]),
    (Jr 0 [0,0xe4988659564061d2f370cc3250994162e23448d0688,79,87,0,0x2004f30396c019ac6b81b86781faa7bc8008d8d68778,330,423,0,0x128200ab386f81faa7bca5040031635a1d26d]),
    (Jr 0 [0,0x7248fae19c123c8005599de60541b27c2092f39f44114002cdc2b3f4a02a7f8a1d3f08b0a1aaf39f445750d10012,60,174,0,0x40142f4e7302a0c02d6c6b,90,512,350,490,0,0x102aac6b4180774c0e83]),
    0xd075c9d6a730b864cf284c8fb1953866c49fb238c6540031635e4942647d70cd893f64710011b1ae06e19e07e89ef200236358ac01a25d03,
    (Jr 0 [0,0x3083ad4e293674d1132153164c2a1e54c4530d4c160b310986a612982a60200406a,176,265,0,0x13d802e58d67b]),
    0x11097ea5f297aa5e2f91097aa5e2871000c9c371097ea5f2871000c98d67b,
    (Jr 0 [0,0x1881d5511f11614574004660733b866022697eb98d273968a23e22c2001530398c0118ccf3688089a603a80a9276888448fb23cc8eb23880104c0ee7005831acf7059,292,528,0,0x60b27b009d35,177,567,0,0x30593d803198d67b]),
    (Jr 0 [0,0x3103d2622d0eed000b181ccee19861fa27a29a2c683447c454514d0011981cb60093635c1dc330117ac07501524f5110891d64710012981dcee1983802a98d67b7c,293,521,0,0x21c4013170d,172,552,0,0x1871002e18d67b]),
    (Jr 0 [0,0x182250a8fcc3a7f127d47c40048fcb3fbf54c6945c19ae19f8898625d89640064c6b87c27c44bb12cb1a61ee1977a634005e66,129,404,0,0x21987bf5498d002bd8d68b]),
    (Jr 0 [0,0x1ec3a64e0d3605932426b054b867042630528008d9a1efd50020d8d68b84ec3a64e0d360531a002033,133,267,0,0x198d002458d68b]),
    0x7c45b5169459515d634a0e33e22da8b4a2ca8aea414004d635a0d1e1,
    (Jr 0 [0,0xf820827da9e52f1f237d89940046c6b3fc4cb0e9d12ccca1a74d4a1a003f7a33b867f22e58b850d9001931ae2ee19f88b6a2d28b0800c58d6838c,360,467,0,0x482802e8e1bf88b6a2d28b0a414003f635a0d1e1]),
    0x7c45b5165458515d634a0e33e22da8b2a2c28aea414004d635a0d1e1,
    (Jr 0 [0,0x3f88269f8279a98f4c698b9d8271a9b52e19f88b6a2ca8b0800c58d6838c,130,237,0,0x4828011ce1bf88b6a2ca8b0a414003f635a0d1e1]),
    0x3b05e217685e5634a2e0cd80ec4c58002ccdd82f10bb42f2800c98d68b,
    0x180c0a838298e0d64ec49d926e49e40064c6bec3834d8164ec49d926e49e40064c6b4180214c0e83,
    (Jr 0 [0,0xc4482620001060731c14c706c6761c4400166a,75,151,0,0x670014999dec6915c0dad9d82f1000599,77,207,193,358,0,0x12f1004658d62b]),
    (Jr 0 [0,0xf625f30553e41128547e516e8bc9ce1417ea800cafcb,68,131,0,0x2b84e5faa0032baadeec6915c0dad9d87069b02002466,316,420,0,0x12f1005258d62b]),
    0x4124018ff63f98fd51f93888e0e38462d9,
    0x3b12f917660aa82945d9,
    (Jr 0 [0,0xf61c1a6c08bb5059c905915c1546c0800e598562f4b1a517066c076262c001666,170,259,0,0x98b002d98d68b]),
    0x3246ca7091c1b01d898b000599b246ca7091c1a98b000fd8d68b,
    (Jr 0 [0,0xe438360b30c947651994565119434d15634bfc00e6ec8b80c8706a62c002382d,117,222,0,0x33160040bb22d301]),
    0x3b0e263838e2180ec3898e0e4c580064f5d87131c1c710a62c004079da2d301,
    (Jr 0 [0,0x7c42930e9e90a280055ea167e69e8275ab1a517066c076262c001666,133,222,0,0x98b002458d68b]),
    0x180c0a838298e0d64ec49b60a682a40064c6bec3834d8164ec49b60a682a40064c6b4180214c0e83,
    (Jr 0 [0,0xfa1f727969d4317982250a8fc80095f8f70e9,130,147,0,0x1700433d4425898fda4018dc8e22853a0ce829a136852613180fa02e874bdc01aaf3b73b1a457036b6760bc4001666,559,649,0,0x12f1008f18d62b]),
    0x1d87069b02c9d897cc155052800c98d62b74ec3834d8117a80064cdd897cc155052800c98d62b,
    (Jr 0 [0,0xe48fc63658b6606e68c1037000559b247e31b2c5b30551b02004d2e77b1a517066c076262c001666,230,319,0,0x98b003c98d68b]),
    (Jr 0 [0,0x7a1e739236538480046dd0b874e48d94e0e84d602e874c2c00aaf3b73b1a517066c076262c001666,229,318,0,0x98b003c58d68b]),
    (Jr 0 [0,0x1f487561cd87261c58a7a0c63878e0e82cc3251d946650d34558d2ff79cc2c00daec8b80,120,284,0,0xa62c008682d,111,315,0,0x3316003dbb22d301]),
    0x180c0a838298e0d64ec49b60a682a40064c6bec3834d8164ec49b60a682a40064c6b4180214c0e83,
    0x1f068098eae1e87dc9e5a750b1a45703680159bbe0d0131d45e686140080cde87dc9e5a7508bc5108801398d62b,
    (Jr 0 [0,0x3a0ebd3984fc292293164c193193cb8e0e8d990dd79cb9d0c140d58d22b82cfc1a0263a80091cb631a456f397b9d4200416e,211,397,0,0x60b3e87dc9e5a750800c9b857108805098d62b]),
    0x111055466482ce40003bb0ae06e4be400b2d58206e000ab36482ce40003bb0ae0aa360400b25cef,
    (Jr 0 [0,0x1c909ac152f980c0a779694d19323614684c9f218946a2ea645000cd8d6fb904c0de722b81b8e0e84d40236f592146000ab5,264,354,0,0x628fc40236cc67]),
    0xf10993e7430298e13238440072f592146000ab57430298e14643340072ccf3,
    0x1e08693e7488e8000730398e132384400b2f592146000ab57488e8000730398e146433400b2ccf3,
    0xf0433613284d623a1814c70991c2200396af0433613284d40064c6bf03844d8568f0433613284d40064c6b3b80214c0e77,
    0x410e0e7c80444000012607779c1d09a80175ebc0e22000b3540222000009303bbce228fc400bacc67,
    (Jr 0 [0,0xc209000803f28faa3cb9e72b745e85ea45792829279fe2435906240e8eb63aa8e618528e263848d0a32f9e725b634a0e41317634c3e4128b8338d8284c63210840040252c93b23ed20973a1b475f1d447e54915019263c97b22e42f322cc8bec0dc7111a3c7071a1cf392db1a4def395bb1a61f2093bc28c6a54c3a01e96a,469,1011,0,0x1a98fd00f4b3,468,1028,0,0x186829403d25c63]),
    0x110904bbcd8284c623c10cd41040048d58261d96458fd904bbc008ecde0820b47648256e001e663180178c0e63,
    (Jr 0 [0,0x314634a0e321882ebce5ce860a06ac69418017e41708416,94,125,0,0x11,74,245,0,0x1904,75,206,0,0x40126090731e8033d8d683]),
    (Jr 0 [0,0x7a20ba82ca00a6c144588f963598b3658e634c3d06241190654166122068c991a83143b50e943c31db4825de7131c1c70e802ae0b66f79cbccc0a6300c9b574418505d4165005001fb3,383,516,0,0xe8e882ea0b20023663180728c0e63]),
    0x2022697eb98d27b96a9e72f3361a0a5888089a5fae6349ee5aa88f88b4a2ca8b0800c4c0e6379cbcc017cd5d106141750594014007ecdf1169459516168e882ea0b200236631801f8c0e63,
    (Jr 0 [0,0x3d8936a3c28aa9b0511920a98b6a2ed634c0e0b3d8706a2ac8bab1a5072095b80179d8def39799814c601006a,50,353,0,0xc4,51,58,0,0x800c8c0e630049b3,236,453,0,0x7,73,356,0,0xe63180518c0e63]),
    (Jr 0 [0,0x600986a5022f6b1a4f7059fc6349ec003cedd86d31b046053fc3b4980a4ea2f0b1a4f600886e80261a9408bdb059,115,225,0,0x401c9b8f7176803898d67b]),
    0x109136c3c311444230c280088c0ee7384a3664c3528117b58d27b82cfe1c3ac693d800b1dbd130149d515d17858d27b002b377a22ba86941650f136c3c311e8980a4ea2f0a1a4004086f445750d282c8ae211861400ac60773804d18d67b,
    (Jr 0 [0,0x7c10cd4104fb5361a0a588,50,86,58,58,0,0x2003230398c0126d5d911a0eb93ad60b3e90eea2bb0595b800e9d8566057780288c0e63006cb3,52,356,0,0x7,185,284,0,0xe631803f8c0e63]),
    (Jr 0 [0,0x610944a3fa8b89e847911e8a60535c6d486ea0a27e2b1a457059f86348ac003ce5e8868a08a7dcb1a45600486e,171,358,0,0x60b3e8868a08a7dc800c9b857108804698d62b])]) (by decide+kernel) vP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vR:safe (Af.drop 68):=
  zP (ns:= [(Jr 0 [0,0x6817f45f948da03d7ec653340bfa8d54072fd6800fa19ef07d347e1c3a68298f22f4a62498323e48f123da91b4a6781fa27da9b446c14a64f6f9923658b65906640a036809800b65cf746a801d10d1120a9cc52cd407501340dcc940bb32ad1e9275e800f8b90f299e880f5c2817a63b539880060dd13,115,243,0,0x58039a1ba203d80e5c2011aec6b200256e89801ccb9ef299b46414dd581b926e,67,77,0,0x5e20020435a320a6ea8bb507cca66883e606d0011,48,136,0,0x8048cc2b83e401b85cf700d2171fc087105d9052a3c298536,55,58,0,0xa0c0040635add2368326533623598b358d2b76c864a23286800958d6b746aa0c50054c3603f4a5327b375a14284d800aafcf701019739c1030c6bc06d29b427091c43037324423e48f123dafab001018d68794ce0369,53,187,0,0xfc17c85ea80da02680a5f56002e31ad0600ca86f03ed606e,51,2370,0,0x40159fb04c3b2c8ca0b0991c22e9e070f00059a,58,132,0,0xc2001fb33ce0f90079973dc06605c776c,204,3167,0,0x33d21e1877655a94cfa43c32670009218c6c9e82fd0bc486b43ab2998221ac00177ef417e85e294c9ee4050024391ee1d5007a973cc03485c77014ab5,2074,3646,0,0x1d9e90f0c3bb0ea8bc307d1c226c29f6d299,120,133,0,0x1003c43,107,278,121,264,0,0x201aa18e601036a39808ecb8ee0a7d,830,4259,445,4018,0,0x3a,108,1626,483,1904,0,0xe359dc0eae5c77]),
    (Jr 0 [0,0x704c3a6c30bfc2f1200d016bf4305985c0dcc9083d04eb546a9fe284884be511e0012416c98a4e62920a03a8098009a5cf76c841e8275ac0dc98125f498280174b8ef059,135,393,0,0x45261d9866615,54,409,0,0x3,153,409,0,0x580631da10872a0b22fa9b0c98125f49829ddc007972ec4c092fa4c1500685160b31097c8bc4777000c9cbb12f9398a0a600193742c01f45ce7026e31afb12f9829a0fa43350413ed5a2817f606e4be40060cc6782c,93,195,0,0x305933801c9aa817f60b26781b92f900233319c036c5c8780,141,1903,0,0x603e22d28b0a2ba6d33242248d921648117d400825cef383401705c8700b7b3,1245,2146,0,0x18084490b240c8830597b,66,626,0,0x604b90e0587,451,2317,210,2134,0,0x73,148,848,0,0xe35a1c066e5c87]),
    (Jr 0 [0,0x1c06c29bacd190e21387528a888a4c4a00172e7d98ecc69a1fe17d55c3905e6000b31ac5600672e899a94012466c0c7eb2502f08b426a54c3d314801318d7130048173bd938200d059f01774d8638393024bd93053de800d4edc0fb53de4c320018b1ae062f6c16721c4270ea3c48f6800fcb90f11d9054c14a00242e85c0703f14d86,54,183,0,0x2dee,64,183,0,0x2e7648021ba7e29a1263ea5850f2c165d71,102,123,0,0x284006b82dbae0b34430b07c9b0a00302e43c93d0140bb30c2a4ea00302e37bf3401e22e89812298d7d9054c1f4d16865e9862e16863b000598d6b781b800eecc6364e9200c5d3016bf432671d730592fc,96,121,0,0x4d160034c16cbf059b463f4e6100121742d28a88b463f4e61920400645cfb31d803a8c6bec47845d93608d85,52,184,0,0x751744c06965c7f88,538,2623,0,0x622212c4cbcd19087091c4b1c331a457059,50,85,0,0x305915801218d62b956801a5146364880bfac91017f4d4a36140066c6ba2185000a1744c014c5cef383403fe5c7f0221b3,1163,3193,0,0x1888649fa7a2a0750597b9f73014c0dc8f523c48f680274b8fe0551,856,3392,537,2812,0,0x73,176,1608,0,0xe359fc0c5e5c7f]),
    (Jr 0 [0,0x7a1e73d000086e73c18d05341532ad31a6e4166e0001dd8b6c69f487361c949d400645d1336a8d82361401905c7f8884927527e4a160b311020bf6b17f000c9d8cf0554ab46d31b0c6d4a23c00e766,119,630,0,0xc47641532ad1b0cc9d248d8974d0182cdc8b38d0517a40062ec83831a55a,54,698,0,0x6ec6b,145,245,0,0xb1a6270631b55053415200df2e89808c0b8fe02d1635,201,1249,226,1215,0,0x806cb3,579,1074,0,0xe359fc08325c7f]),
    0x108920647d91e647591c4fcd6c84490323ec8f323ac8e282c9f9a006b6358ac5d9,
    0x1c88a6a182c6915b672229a8608bc400326358ac5d9,
    (Jr 0 [0,0xfc1a1c681437329320bb209f83438d0286e591e4014009c6072db1a5feea9,231,243,0,0x40399b16ef64841e8275a9c526ce9a226429f9c7e31fb27bc98150f209,131,184,0,0x54fd1904a1c01566073bc07c8b1406cfd1007098d62b74,513,1017,0,0x25ea010733,454,1048,0,0x6f5007418d62b]),
    (Jr 0 [0,0x32110008438b8e223699b12f33f1a62e4188f2e3bb8d1e3408c0a7b80c9fa24c692f6458915a634a1d1ea92690599048eb28bc96d8d2ff754c84400210f463ce8ebe75,61,450,0,0x10b1ba,219,450,0,0xb3,48,450,0,0x80dab62ddec9f07989d4a70c9b1a86718150e98d25f51793bc07c8b1406cfd1003398d62b74,927,1187,0,0x25ea01d633,210,1218,0,0x6f5003718d62b]),
    0x884bd52f170884bd52f145880064d5108b1000598d67f,
    (Jr 0 [0,0xf03f54fd13de593d21c587061bd86e61b547a45e13029de03e80c9fa2005531ad1701c0fd53f44f790018b3,172,291,0,0x198b002e18d68b]),
    (Jr 0 [0,0x1f48615301754fa430a98080091b16f34bf45dd70cf225e22e8800918d67f74,154,248,0,0x8b300299c37c89788ba28b3000c98d67f]),
    (Jr 0 [0,0x18102400421a251f51924c697f9c651271b44d89799e747931d44ea9,106,220,0,0x1a544ac75d3aa5e67111c1c6c50033db16b73f58fca3de50f24338c0a83417a02e17b9fe249f926e7eb85d16349fd3164c0930d4c2530579cc42612982a60200326a,562,850,0,0xe2c981260a93f24dc82f0bdd0173fc4fd70ba2f393f80b798d67f]),
    0x11097ea5f297aa5e2e91097aa5e28b3000c9c371097ea5f28b3000c98d67f,
    0x1c0fb93ed4fb13eb4fa974e07d89f5a7d48bd4003f755f03ee4fad3ea45ea001fb62f81f727da9f622f5000fd8d62b,
    (Jr 0 [0,0xf2229a860b1a50f17d1d552ccca1aea9,76,127,0,0xb252c8ca0a00726c5bdd0453ee,91,194,199,321,0,0x5e81e9f6201346c5f2206a7d4800918d62b7c,309,742,0,0x4be40142755,312,773,0,0xdf200a1,53,787,0,0x6f9000c98d62b]),
    0x32426b054b867042630528008d9a16688990b01083ad4e293674d113215316002eb374418505d4015b3d11e917850460019181ce68b722b505943c07d0193f25ce98b004118d68b,
    0x884c3614e84ca14970cbbd26e634bee222130d853a1328525c32ef49ba26e4c145e5004731afe18d22b000f173ed305,
    0x1048fc63ed8fa63e547e5c3e44cb0ec8008d8d67f45661d9,
    0x3e429b0ed3f25ce8a6a182c6915c0dad9d82f1000599be429b0ed3f25ce8a6a1822f10018d8d62b,
    (Jr 0 [0,0x1f901abf5301820a58fb9c32f345698d2fb7,63,101,0,0xc697da2c4005d6af9132800558d67f008bbf2def09f20357ea61de0018c1,280,400,0,0xc3bc01257e5bde1c9]),
    (Jr 0 [0,0xe83986412389a2f25b634bfdc332110008441690463f59f92e747aa63e3ce8eee43c90c63ae8eae38c8c0a5f70cbce2464c692f6458915a634a1e412366a2f25b634bfc035eccef64f9132c3b301f406cfc973801558d62b74,572,711,0,0x25ea0124b3,89,742,0,0x6f50018d8d62b]),
    0x1f112cb1a616e1977b27c876515a0011b1ad1701f112cb1a616e1977a62c005066f90eca2b498b000c58d68b,
    (Jr 0 [0,0xc123fd70cc0128147d4d0a347591630298c00caccef79c96d8d30b3ad4e29367592091f8c7d31f2c4acf39,55,78,0,0x2e500105b90f01f4064fc9738038d8d68b80,259,539,0,0x13160087b3,229,570,0,0x198b003c58d68b]),
    0x444164cf0a54264e19f901abf530c3367a0bc28af44ca00326359fe265005031ae166cec07c80d5fa98619b3905d145780048c6b3f98ecc69859d6a7149b3a98b003820b7f114d89958d30b7e4bdd316002eb722d309,
    (Jr 0 [0,0x1e84c5a33a12f517551628bc4008105d08a88bcc00242e75bf25cec6943c3c30aac192e19f445745e6861a1e59288d12341a2341c646891a0c003130396dc33e89808bc30ed0bc200406679b86724c432cab202e19c130ecb22c7e800c599de00916643807e58d70388,275,840,0,0xc70c012170d,506,871,0,0x31c30081d8d703]),
    (Jr 0 [0,0x7e130579c9fe1d9852a13284e603a80da03d7e4b9d8d22b8ca930d70cc0130d17b4004ac6b,167,294,0,0x30cc0d8d22b00681740d30d]),
    0x2212fd4be52f54bc5d2212f54bc516689940080e1bf9178c4ca00236359fe265,
    (Jr 0 [0,0x3048fc63e98f9516d3cf5f92e7634a1e1d688,127,145,0,0x188489b603e80d9f92e76348ac00bc5cf70081bf,95,153,0,0x61d60036173de1dd]),
    0x7c45a515d634a2e03e22d28aea62c0031635a2d2f9,
    (Jr 0 [0,0x7b0e993834d81302a0d93d1301178515e7ea90353ea4f1d302a0c0100c6b,51,238,115,216,0,0x100d4c6b418032cc0e83])]) (by decide+kernel) vQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vS:safe (Af.drop 62):=
  zP (ns:= [(Jr 0 [0,0x7e22ea8b8a2da6c31a3468145e4b6c69,49,126,0,0x61326479916002d973fcdd668c87089a940023668004840801a24685191cc697d9fb47e31e44f395b9d647531d5a94724d48fd3f5cc693da2f488f22da82f428c6d51b0d0eb0bc5179,290,424,0,0x97a2f22,41,460,40,973,52,474,0,0x41bf6e159bacd1e10a29c222d136502f080050b8ff010c94965210012bcee17179c870880054b8b60108635bfc099c5cef64ec82960fa68f487361c9871613280ea03281b800d4cdc0fbd3ee62f3084a24d1132145f543590c6410a2f3682d0c0da730c42486b218c005c6a3b803d9b8de01482e33b4424192c913204c7ea125130c3ab01d406400862e7fbce7b20a982962da00191739c0654c6b,48,840,0,0xc,44,2475,0,0x2bfc2f340dc005b6633b4400e2117b85da177655a4815179,51,2666,0,0x804eb1ae2068c991a8af447880c5fa57cb11acb1a62f194476afab000898d76865e986200242e37802e5e76f74578023317,41,370,276,356,0,0x4042e2f67f00afb71fd16d0180973fc091e5c8b74,1600,3654,0,0x34fc8b3632a78a05d18a780044ec67688048051f93ce9e72e74305035634a1e2f3b236d,72,106,0,0x1002ebf,101,253,85,231,0,0x4011df90e00da635a1c03fc5cef3604054c5c8b0486b3,812,4391,0,0x7a7e45a31668bd303724dd179,78,91,0,0x100273f,65,194,78,180,0,0x40101f90e00af66438064cb91604e7,1181,4836,703,3197,0,0x1c,67,2151,357,2345,0,0xe35a2c12205c8b]),
    (Jr 0 [0,0x18046b2f39c06d29b427091cc5010bf2a005b6e83c0dcc968c7ac53c70f1c248033c402359000b9741de73010eea3d,75,170,0,0x61dd168a06d80ea03200271741c01a8dd106a5419d05345b517ab1a606f39,79,113,0,0x1004e635c0c01cc5ce70148b1afb12f9829a29e3878e12383400b85c877c,178,1004,0,0xf3a20c282ea0b282ab2783ce6067093c7e1c24001676f079cc0ce228b640074d4673754019a5cef383402885c87010eb3,659,1387,0,0x3f2817c606e38352fa70f481b92fa001237502f8a60d0f2c0dc7069b02005a6645803fcb90e03ba,106,1684,349,1467,0,0x73,274,768,0,0xe35a1c05ce5c87]),
    (Jr 0 [0,0x3f8984a4fa2f50b44fab31a5070940ba200142e7ba0bc82340420fcd17d4d123418c76634c4cebd17f58d27b7cfc8be629d634c0c00745d17007dbd1bde73f868298f282f208c2fb0bd42f6801a8b9e66d51b0c6d09bacd1d10594154d4a0018b3440da53464c8d17985e1375a13568a05e1398a0217e55b288ed45e635280060cd13004c31ae06f39,110,319,0,0xe73030040b5,154,358,0,0xf9cc0c015cc6b8180ab8b9dec90081b8e22383927e3f48f7a888046bb1ac80094ba0ef9e82f0a08cf1a0eb93ad4eb168ec1764002ccc630038b3,67,261,0,0x33007e971bde730038845ed3f18fb63448d023bb9e73110f2a125248c08501900138ba2f19e251d92450f1368606e3888e0e00349716d8d3920a9168800465cff748047a4e0e387400645c8788a20f9176,70,453,0,0x3a,71,993,0,0xd10554114fd23f18f4279cf6415200162e79,74,1090,0,0x1d266f1248c80b0214064003f2e89805e0b8d6044f6ef449d45e146aa0c6829a0a9002e1739c0d8cc6b8420b3109260a6891a0464931a721bab0548008cb9fee9f9166a612fab31a4f6f990dd582a4e1d00189741c0146e4877c,177,388,0,0x1286005ebb,165,419,0,0x1943002c5c90e93a80cecb8ff299,1494,4140,0,0xca67a20c282ea0b282ab24224f293a9c24f1f870900059da1127949d40048d4673754017a5cef383402685c7f039cb3,1735,4512,0,0xca66817f45f981b91e270f481b91e2001237502fe8bf3037387a40dc00166e41801c1990601152e3f8202,842,4836,339,3295,0,0xe6,295,1514,0,0xe359fc0ba25c7f]),
    (Jr 0 [0,0x681784eee8095f9979ce88085f9516880062dd0b81b992107e69e8275a8bea6c3260c97d2355091097c9b0488f000ca0a81774e62989603a8089e7340bba731427200306e85802acb9eed968c8c9a9307d1e54f39,55,77,0,0xa780080dd68c8c9a922ef40da00402e8580420b8f6f9e90371b4c6a5260497d1d8474f1d7277700219e7740bb322120b2731000f9bad18f54019e3f0d0531e505e78b930ccb1ac8d31f4003f635bfd0d93bba13d00653cefd11e945745fe1788e6284e400b8dd0b00c91739c0b04c6bec4be4d8236960fa68c06c09d8474f1d72fab001358d66f79c,75,201,0,0x3a26030e943bb0ecc3ab01d4065020beac00866359ac01eadd40baa2e8a60d0f2c6,54,70,0,0x59c003e6aec4be4002cccef81b401c65d0b416405d45c8780,172,2408,0,0xc04205f579cc205f5000bb74205e6000b9742e48d81b8e0d3604018a5c8700cdb3,1411,2664,0,0xc0502f48b432671914c6984490b24080094b9f705933b45893f58d2fb0015973bd2fa70f481b92fa001237,256,336,0,0xe1e903700059b916013d664580abcb90e085b,759,3393,223,3179,0,0x1c,258,1391,450,1727,0,0xe35a1c0d4c5c87]),
    (Jr 0 [0,0x1ec82a5fe26cec82a4002c5ce779cf6415200162e79b4784374002a5c6364f086ea1a28d5418d0534152005b2e89b1a7d21dd411632a4c350dd41460b25b634f6415200162e87c2648b660a941364424a2927a002dc16cd,73,599,0,0x16c332643884e1d37560a9910928a88ec4784d829879e73d88f09b040024668bcc4a00932e7d98ec0126635f623c3053415200322e8980cd0b8ff110c417655a32298d3109624002e5d0382cc4261a982800918d66f79cc42589000b9745cdaa64884b1b2c480094b9de706a23c019066,365,1665,0,0x622212c6cb1303723c4e1e903723c400246e884b1b2c4c0dce1e903700059b906007366418046cb8fe02b2635,821,2007,395,1973,0,0x80c133,302,1586,0,0xe359fc0c325c7f]),
    (Jr 0 [0,0x6011acc0dcc90117ac4d30eec074ff11ddce1c0fd53f44fcd3878e12398800b6ddb2629967651146aa2f580ea02600349741e0b3d897c9c1c8d543bb01d405507d34603694e124c092fa4c14009a5c7,54,238,0,0x977a06d168a06d002e1741c02d8e568960b2146eb45e516d45eac6981b6,93,122,0,0xc6d4006a635c0c02165ce7021131af01b4a6d09c1cd168c6981b65a320a0016635c0df560038b1acef059b464458d3036cb4644,56,179,0,0xe349bc012ae568c88b21,56,188,0,0x7212c82800c98d703004d9741ceb1012b9721df2011acc0dcf9a0ebd3ae4eb53ac4007e5c87004733,1060,1896,0,0x1f90417aa3b690163f98fd60b2f781b,53,664,0,0x674b90e04e9,613,2095,88,2016,0,0x73,176,916,0,0xe35a1c06f65c87])]) (by decide+kernel) vR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vT:safe (Af.drop 56):=
  zP (ns:= [(Jr 0 [0,0x3008eea3b22f30bd307d25fa9389bace198047751d935280064cdc88ec8ba27e51f5cc693db8,67,94,0,0x10d6002731acf6777387a43b309938660719e90ecc2651c5000c9c3703004d973fdd2e1a0a6d31b046ce9c6ce19f487665e636a80064cd44bca2f30bd200302e79a5fa9388044cb8b602e3635e83ad51aa831993c0d859875271642990d00271719e47d70cf61d327069b0297d1865238801718d7038c,183,335,0,0xc71400c570d,93,366,0,0x638a003531ae0602c32e87b866011e947850d643490d94335c328780,93,122,0,0x40171c368749b52c28cc06d29b3a8f723c4e19b4642606e4be40064cc6770cc023ca8f0800919a1123ec8f323ac8e200412e87a46c015b8a8a3214c868c042f30bd261948e2c6981c6,108,137,0,0x638a003cb1ae06e19f8896625500123343c02f85ce70219b1ae817463b63ac4e253434c817ca05ed7d590c1634a0e12c47cb1acb1ea00312e7db1a7910c1634a0e26a001d1745c0214e46f8c,91,406,0,0x2f4e00343f,269,437,0,0x7d380230e46f3cd406be5c7784,1718,3741,0,0x30,94,2225,0,0x3f381f828632182c69a05d1631800445c8384864a13282ca0326680104b9f6c69,59,112,0,0x3e80104ba2e015d,155,2714,350,520,0,0xfa7005adc8de79a81014b8ee0ae570d,1076,4829,0,0x309c0fbd4a2a23a05d53f08fae7cb9280c8ea6834a0319500135e8b6c69a05ed000a1745cf4e70864a13280c9fa00332e7da3dc01658682,68,5207,0,0x311f2c6b2c698b8c0200477237c6,67,186,0,0x2f4e0027bf,74,217,0,0x7d3800aae46f3cd4034e5ce74bc407005c7703ee,113,5767,171,1015,0,0xe2817b45a100111739d0c1634d02ee8baa2e8b18c003e2e41b1a6817b45a1634da197a61880090b90600752e8bc2502e8c99a619,54,924,0,0x80c45cfb0150,156,6173,673,843,0,0x7d38055ce46f3cd40d165c77]),
    (Jr 0 [0,0x701b4a709481c2f90bd48494062fd2c3ad03732502ecc30c7dc9e5a750a124f9e10cd40180046f504240410d168b48c86634becfda3ef8eba6418e22375860217b928a8328d82964916646aa53368c7e80058b8ef205407501741f4d1a0ebd3ae4c76634d11088bad053000c0ba1694524dc00ac2e3dbe74405b096261596264fd63d636a8d9a371634bfe0,107,135,0,0xc5e40077635bfe2d90099c141c02e65cf77cc91b2c5b2c8d320501d405d07d219cf9e02fb0bbd036800c8b9ee00d32e3781441e77d106141762f217c85ea424a1497c,78,113,0,0x25f53bb800d2f3bb463d4e620012373dc027c5ce7039631afc10cd1774e22383916e459917168c88b722cc8bea2e2f19214684da1494a2a0ca00269744c016ccc6394c,107,343,0,0x653263004035,183,382,0,0x65326300663318c05bc5c8b6c,151,2797,0,0xe7c45e517145b4e1e68f417da18687361c98714009c5cef3604018a5c8b00c133,1838,3053,0,0x7640240a8fcb843105d3f44d1532262f23a98e1e641990279cbae1,137,165,0,0x603a004abcedd70c3005bdb8f6f9d1039401516694ce43834dd549b9166001fbf7440e5005,63,136,0,0x8018bf1fc0106ec7f45c40292f3b,153,359,0,0xc322b0a5426509a800fdd8fe8b880414b9ce81a81184b9160bb7,748,4216,222,4027,0,0x73,1140,2149,0,0xe35a2c10985c8b]),
    (Jr 0 [0,0x7f0d0531e58c63759a321c226a50008d9bd05f6178,50,118,0,0x4640023635bfc01085cef64ec82960fa68f0851606e001233603694da182958c6001f9719e03b20a9829400485cf76ce8830b442250a0016663380154b8def39,65,210,0,0x9da2d18fd424a261875603a80c9e72e70039173fc050cc6bec82960fa68861b4268a991275d1d5d0e28bcd299,93,120,0,0x329915801cdc8570370046d98ced1e07089b0ad140bb29433f6400306359de533f117945c516d84c8e110026b5,88,202,0,0x100a6973fcd0531e405f85c8b74,301,1788,0,0x34fc8b3632a78,64,643,0,0xfc84493324ab22c0033635ade29e0057bb19da3f05e968a23b58a780044c6ba23b5000a173fc01285cef360403925c8b018eb3,648,2304,0,0x7a7c44aac6985c0dc9374041206e49b8004afd08d1f112ab1a616945482200482e77801e9990e012a2e4580f6,780,2644,482,2304,0,0x73,317,1616,0,0xe35a2c0c6e5c8b]),
    (Jr 0 [0,0x721c3a6c34a67c10413848e1d00193b0ad09280c5fa5875a06e64b4447590280e9fe279cc3128d17e4da2361a5326b002bb7,42,189,54,233,0,0x20064f3b7580214b9ee8493e7843350060011bd5a31fa80348032d7407501741f4d1d89369b5501741f46c11b0a8b3407423ba82b405c00322e89a40a00d42e3dbe74405b099190168ec82a60a581b66429878009cc6b7fba7e45a316680090b8fe00e0828980480b9ef299e82f9405c2f741f48673e7889850c6433400625cf70054171bc0712f3be882ac06484d60a90011b53fc5ea94c,99,125,0,0x329915801e1d8568494292f9e08669b0a2fd1f8c2d13a502f480050b8ff011498f66390012b1ae27299,75,699,0,0x16f00a03cefe22f28baa2db0a3219b099219a6eb41950550024db9ee034e2e73823358d7083f34f413ad45f5340a02d0f793bb4e611684d16340800b85c5b634d02f88b42ff0beaaf39,52,214,0,0x70c80080c6b899b4a00c02e7f9c3a8b34a66010371c4470722cc00417e,466,583,65,569,0,0x8019bf1fc0468ec7f45d409565c8b6c,206,3730,0,0xe7a439b0e4cab5299f487264ce00124318d928875a18687361c9871400985cef007d9722c03dec,44,3851,2213,4040,46,2571,0,0x4e28bc30371c1a6c0a4dd299,120,133,0,0x1003c43,107,278,120,264,0,0x401aa190e01036643808ecb9160b32,1209,4653,276,4409,0,0x7,111,1836,483,2114,0,0xe35a2c10525c8b]),
    (Jr 0 [0,0xfa40dcc9143f64f4d3b0655a45e58d38259184c51790018973ed09270a20ca9568da63608d853525092003435,178,326,97,312,0,0x1005a6a3d804ccb8f6f1109645179398a251634c5db,67,95,0,0x33130013d8d717861801c6f3b,213,257,0,0xbce610dd6832a0aa0019373dc026c5ce7027e31ae011fd47e58d27b708047f51f943580064c6b3da19a00a92e45b67a40dcd9f117545c516d3879a323202710c28c6d54b226c34b228bc9a9200852e779b0200fc2e45804f19,179,1532,1100,1858,0,0x764405fd369993d05fe861a1cd87261c50027173bd26e8bcc1206e49b8004afd1017f4da664f1018c3a,71,259,0,0x1d973bce0d005c3321c03a05c8b037b,184,2364,277,2300,0,0x73,483,982,0,0xe35a2c077a5c8b]),
    (Jr 0 [0,0x721c2265f4a6721c2200152e2db2422485000b973bd92091fec7f28b6c6547111c1c708801acb916c69c870898651acb1a616f3,56,84,0,0x1ce6160047635c2e0a664e9200a2da84944c30eac0750193ce5ce007f635f440e5035900516d001f9722c03ac5cff74,108,842,202,628,0,0x80308b9fec90892158d2ff0016973bdd3f20fa3878e12388400805c8b010cb3,128,858,0,0x18a79d2817445a194cfc44aac6987800b2190f0651c1d09ac53cd1923653838e118a78007ec6b,167,282,57,268,0,0x20031635bfc020e5cff01219722c05f4c6b,108,2020,89,1030,0,0x73,598,847,0,0xe35a2c066c5c8b])]) (by decide+kernel) vS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vU:safe (Af.drop 50):=
  zP (ns:= [(Jr 0 [0,0xfa43c30eeb27641822ec80090b8c71f7476cc698247d31f280094ba06e19b127eb1eb24348ed2d14a6611279000b1718e3b6,159,173,0,0xb8660e00a82e83b1a6091f8c7d31f2800ccba0601d9668247e31f6c7d31f280104b9e6d180da5366613188491ee4778c32634c2c5f580861fa22fc9a2c6814a64ff0140bfa00142e5b9864c69839d627129b322f8a50c93f24f2011b2e37b86c3d24f453d051aa89a603a80a800d25cf76c801d5a7108bda8bf22ac8bca085299,93,120,0,0x32993b801cda8ee82e8046cb917190c3d14e2e447a03e2269000b31ae27299c92998889c61e58108fae9228009d046b0042171de14684ea13584c5c330300bc9739c0a9ac6bec3a64e0d176528649f927948d4f2e84,120,128,0,0x1003c41,109,145,0,0x4035371bd9304c3b0989fb27a69b426a4a58493f48248f723c42f90bc42f2beac81a8039d8d67f94c,414,704,0,0x65327f00d9b3,232,743,0,0xca64fe00fd6359fc0b605c7b7c8247d31f2c1f4d104,129,2932,0,0xc9310cb2b09ac15314f1864c6983,79,2832,0,0x56e5c6f7,67,225,0,0x27a69e9,68,2874,0,0xc9973ddb341c6,59,2830,48,76,0,0x194c9dc008ed4774174018,384,2786,0,0x4058cb9ce0499635ec3cb4eb63a7a1341d7275a8008da8c,89,2477,107,2421,0,0x2bd8d67f94c,127,361,0,0xca64fe0094,86,2134,130,2078,0,0x8ac6b3f80c08b8f6f9d9056c153036c3bd0e543c319a19056cf08609a9400236683be,48,5276,0,0x563b53434009e5c87634bfc01e315624718f952c2,228,323,0,0x100db8a7f804d98d6ff01659740c1616e1b,145,6586,386,6502,0,0x405dd9a091f8c7da00252e79b47c454514d94cc20fcd3d0621249e4d12340800bb0c5b0057971edf2020397eb591,55,1630,0,0x5c63e63ea7cb442458fa969a5326791f63f100321721dc32ff0063c5,279,324,0,0x402c629fe013770dbfc05445d03030bb1ae011d989a4c32634c2e0219284ca0327ea0ba7e8a1bcfd30ba2c6945,56,4332,0,0x64b8df0e5465a31ea8d54072fd6c394004e86,303,424,68,410,0,0x10020433dc032ae4f7878406da5d03]),
    (Jr 0 [0,0x3008faa3d2961464023ea8f4a46c00328aa05ed17a52c2879602a8c8448eb238c0540033,74,160,0,0x390891d64710012c53ac011aeceb00a79739dc33d119d000088a73800e8ba1ec69d879c9e6a796b2502ecbf3d109000c18d68b8c,51,152,0,0x97d190d1968c90b8661e002c2e7da2c200b1635,92,359,0,0x800898d68b,70,260,0,0x71adf68b0803acb9f68b080a08b8ef0,52,532,0,0x3198261d964650581b92f949b400b6cd80da53684d9,61,173,0,0x800c599de93680268b9de936b86619284ca0b280c9fa00412e79a00c01f56a,607,1830,0,0x61381f8a7dca51511e10d945e915e45860b283002ac3,64,1840,0,0x632c49fb238c4e48f6a2c2004d635bed1ed458401ae5ce74bc4035c5c77021b,105,1960,551,2319,496,2285,0,0x80f3b5,449,1656,0,0xe359dc0cbe5c77]),
    (Jr 0 [0,0x7e22418cd075e80055ca062f50b45059a05ed17a400445c6783e9a3c21b270923c47bd3a784365a2021dd81b80048cc673bb800e2e56891a9bad09ac15301b4054005c2e81c167d206e47a91e200191722e33a05ea4b0a321123ac8e200258aa0f4e46aa1dd00183940e0b3010eea3c400242e33c26b054804acb9ce0305635c40ebd3694d19323606e3a64d8164,68,570,0,0x38d67f88,109,212,0,0x117a003cb3,52,243,0,0x317a002031acfe01cd2e3bb866011dd47661dd32fa6198dba2728849a2e1a3200152e3bc166d2272884904200191716c0230c6bb1238a584c697dc6708ff63718b961cd80a9fb66349ddc330b4a28c3291c58d2fb0063c55891c52c2,186,267,0,0x402c629f600fe635bec048c5d0f84,96,934,0,0x12c96d8f589ca212634,67,793,0,0x5891c52c289c80062c6b7d80264ba1f0968c8cc42463b416619284ca0b0c3000cdb90ec6,44,98,0,0x1a0327e80104ba166cec05889058d30b36764ce84d075e9d7200237633a51400a282d,66,313,0,0xc30c94500175b90e02592e3bb8,41,3347,46,856,45,78,0,0xc4e4003e635bee12218d2fb8cc06d29b426cea3c501cbf5a005b868a23c464944d4982801058d6fb0081171dc03be5cf302fab5,775,3795,0,0x1e198a4c4330ecc3330ab8508d5418cc940bb200142e33c8fa006e70dc0e0b3007dd00058b91701b4054fdb0053,52,2347,0,0x333a1211275000b415a235288e8009198cee19b464051a944745da17d4009c5d033f14f3982ca2e33d11e9872a1e587861cd80aa33d130149d4fba80a917a002741,83,203,54,189,0,0x800ca09d600aa7675c07201a52e73a3b28a680cecb8ee07e6,40,5044,0,0x6313464c8d9108d9e3618da9369,148,5086,124,254,0,0x117a0051,112,5128,610,3791,0,0x1e19,284,3570,0,0x1f301c535,846,2375,0,0xe359dc125c5c77]),
    (Jr 0 [0,0x3048fa63e58ed60ca648047b51e900121719dc330891f647591c,47,156,0,0x2002c5c630040b343e02a7f8a32212c6cb130a5426,98,355,0,0x30965658d9625f2212c4c294002570dbcc010ecd0f00a29739d8d3c0fbd3ee58d28780e07de9f72945000c58d68749b4014e5c7784,168,209,0,0x600c00b56a,714,1142,45,928,0,0x94524d493680134b8ee0341635,202,1278]),
    (Jr 0 [0,0x3008d9635d8d664ce3ae4e2d3684d1532251aa6486,72,101,0,0x25f946a800d6c6b,136,294,0,0x4021cb906e19b130ac8e2c7aa35277744ad01b405519531a6011e5478,72,133,0,0x400d45d0370cc023658d7635900199743dc2011e5478400485c8b8c,76,171,0,0x2e70115b1ae011e547851dd476400805c7784,463,1167,0,0x184884b2b2c8cb1b2c4c4247a71e6479eba5863d58d2ff3d38f363cf62120031b97c45651554475d3912654764fae,69,188,0,0xd391ec018ac6b3d807a4b8ee03e270d,556,1715,0,0x613c219a79b1e7a798a60d1,68,1201,0,0x17,69,1274,0,0xa1b513080175c367b898401b65ce7476514d00b7171dc078,80,2123,515,1618,0,0x1e1b,384,1021,0,0xe359dc07c85c77]),
    (Jr 0 [0,0x741d7ac8d321d19531a741d7ac8d321c00312e879bace19ec47845e217685a19568d1a3438f4e70b91f49e7a3010bb51773234c87001a4b9f694524fcf392db1a681795fe17ed917a6349cd91a643800e05d0f352803d4cd0c3ae4e2d3684d1532245a279cda31a61e75c9c5b0e70b4400566e8047751d91789e725b634c3ceb938b4da10044170ac03065cf368b464058f963d60367f88f7a74861d727168bf286721a27e51f5c8f523c48f8a352777002c5ca011b2c6bb1acc3c4d940bb200142e39c06d0150026cb9f6f39c909ac152ff11ef4e980d9d688047b51a900123319ceee0038b9502ec9bad09ac152003e2e7bb866091f8c7d31f2c39501b4054005d2e87806f5bbc21aa868b44023da8f48009198cee19,66,126,0,0x2002ccc630031b37c24f2f39f449d4002cdc7345ea03680a8010a5d0f00d09722e33c0ebe8fd4e9e8fd603680a99266429921375a13582a5c3368960a46a6a54263052801399a1e012d2e7381ba18d740bbb195261a9409a246851a2a65ebce4b6c69d075a9bace19821f926873ce4b6c6987b24c6a5001b599de00bf2e899d7a7189b4ac90891f647991d647189b9e730891f647591c61e20020b71ce0427f89d3845cb12cc39b0214054004d2e73805498d67f88,422,813,0,0x117a00d933,340,844,0,0x62f401606359fc0cfe5c7784,1122,4633,0,0xc25a31eb267424224f293a8009208cee19a05d1933a1211279000b4118c00c4cde82fd0bc4f39b11f2c6b2c6985c3ac00476e43c07a0bf42f12514003279d,73,193,0,0xca2800aadc8700b4973cc050a5c770388b5,1769,5337,0,0x309007dd1f5c7e49f828a90bf42ed0beb1091f7a798bce7b05fa17685f58618fb93cb400b8dc8b8c884bd52c13d38f3643490ce79c96d8d30c942650594064fd0020,75,4659,0,0xc55802510d148ff8f3d3b08eb28da530d8528e1282a64ce70cc305f9000bb3,80,840,0,0xc789e730c0004b70ac01285d0f94064fd00d21739c08785c7705a7,1677,6463,671,5299,0,0x3a,81,2649,1023,3489,0,0xe359dc1b105c77])]) (by decide+kernel) vT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vV:safe (Af.drop 46):=
  zP (ns:= [(Jr 0 [0,0x1f0862a18264931a6091fab24cc85000ccc0f0330299da321c1a64931a6212ccb1a61ec8d32151910966652e0012b1ae1e009d303c0cc0a6300853343250193f633c218a860c67843150c18c864a0327ec3cc00336e15802020,82,241,0,0x8c040031827b80201b85660533805f1aa20c91320c6052dca5d2830015d8d7030120181de6d10c94064fd8cf82fb0bc519048fe63f585680066d4673029ed93c12fd384915617d85e2,138,244,0,0x2020198f600f83039ec037ad503302b9c0444c6b,78,1154,0,0x8c042f31815e600556af88aeb1a4f62ff0bcd19f115d43c80046c6b3d9815de00af6633b47843150c132480062c6bf889a6265634c5ce3574f889a626598b80064c6b8bcc3a71ac6683ad4eb10011b33bce0d648626332834a0327ec6502ec9f9400227673802358d67b8c,290,484,0,0x10f2009733,143,515,0,0x61e4009b6359ec07da6078181754c0e7778,1091,3212,0,0x1c4023da8f4c64023da8f4c64023da8f4c64123f98fd632091fac674406b012c82d1fd00101ba2600817673803418d62b0091c5,270,316,0,0xc50ac023cc6b1598160602c37aec36050ea432909180c5fa5905a3fe3ac520a47ba1dd8ca05d19564d1948291ee877638a003431ae066057f80575d8ced1103464c8d47c8eb63a885fe17985f98e28c0aef3888e0e3874daa006ab3440d8288ec45550c9360800650dd88aaa1926d14b22004066319a9271b4152c80b45a1c3c6eb1c1b19e263582f60317e9651e941800b7145b93f58f50069b1af2320271a9c1a301476a004d2e81c6,261,628,0,0xc6641808002a5d0300a1b5,212,708,0,0x3191438d4da9323a3219280b1fd20b000cdf85600902e81806358d710978b24c70f1bac71a9c42706c643250163f98d30390580092fc2b006e9740c0cf46077983078c0e770846b5,548,6378,0,0x1f10c4c64da13454c8917e50ea432a3,115,115,0,0x13c21d28649b446c3467c260a7db1a24681465c91d4f4134090f2432,74,157,0,0x26d5219531a801a9fa1e00e186e07e4c64445fb19e2635000abf43c00ab0c63004a3518cc0b0301073d16d8d30c4c650e93688d8618085ee002e981e2603088a35b678426b098c1f2c814,72,72,0,0x2cd075a9d6319008d7635990580066fc6f0040393ac01d515008d76359,153,232,0,0x314eb0067b93ac04786077b81821b8ff01104c74f493af45fd36a8da63684d4945791563eda02817b45e9302bccfb600233f,150,266,66,252,0,0x80387e39803dda8e6879008c5fa81784f3e3c88ebe3a88eb180f084d61318cfc3414c7917a4da2375a36517b615a84c91f2004a4341c01c4fd14454a02288bea1e20025635c5e62143c60318c821e7a758c76c758c7142f6bc7a26028f5235400327633802e5a9e601786a39c6,95,767,0,0x73e18d30b85680058d473005841,227,870,0,0x632090ad0005da8e60123,166,935,0,0xf8634c2c003d04738ff,197,1021,0,0x3fb400c76a7980771a8e60702303b9c20306073b849a58d780da13524fb63cf8f223d058d36865e9863067219305521922fb0bd42f69815e66d11b0c00b83039fe0301b426a4c26319e097e9b0d283471463f001398d7130057181dee75144703cf8f223d258d287888046bb1acc67c45362658cc10989b526d2c5fc70ea3e4005b865b9814b600be635c2c02246077b9d44019682,548,1001,402,987,0,0x10311046b01eb371aceb,56,10483,1467,12584,0,0x7d,3121,11466,0,0x75,4139,10873,0,0x1c6b3b8a96cc0e77]),
    (Jr 0 [0,0x7f116546aa2697eb98d3b0f41000a971de5a694cec3d24f453d0400625c63634c1e0a68ca9c330470cc100012ccef8ca8009ec6b,278,414,78,400,0,0x801058d70300c59740d92d206e3838e626c801e726891a0482f2074619001758d6ff17a5d32426b054c8846ce9a226429e8479d1e8a00852e3fc05a32126eb426b05480100ba26e19f487761d981b8d824339092002e337c4482982a2c28d543bb01d405c006a2e83ca66213014be50d2433800805c7374f043490ce,43,501,48,467,0,0x100123341c01425ce70216b1afb20a982952f983e9a32,43,254,0,0x2220cd879a26631d80080c6b83beac978802cd8d67b6c,66,298,0,0x10d2002735,181,329,0,0x61a400c16359ec04f25c877c,846,2625,0,0x3c,75,278,0,0x18701d333,1071,2733,0,0x3f3d10d180c606e4c092fa4c1400b85c870259,648,2867,74,1982,0,0x73,111,871,0,0xe35a1c069c5c87]),
    (Jr 0 [0,0x30093d24fa8ef23c296131a6011dd476527a49f400805c7b8c884c151de47858d27b48d800ad15f916cc5a3166a4fa9614670922590d70cbfdd2011e1000b1722e04280a8012b04e7,78,499,0,0x191a80138b8f70a480660b9eed9e907d364224f293a80090b8f600646a,78,883,60,772,0,0x12360020,279,750,0,0x2021a5cf76ca05f1168621247b4c76634f423ba8a88bad0c343cb0f080170ba2675e9c626d2a085299,257,284,0,0x32993b8045da8ee82e8098cb8f6046b635,72,1454,0,0x3d5235,62,1356,0,0x75,630,836,0,0xe359ec06565c7b]),
    (Jr 0 [0,0xc123e98f960fa688247d31f2beac0033635c224d293280090b8f6e198247e31f6beacc6941b23b09048fc63ed8ed400665cf76c,65,271,0,0x5ee1048fc63ed00129744da,67,157,0,0x3b94c,65,511,0,0xb601f2635c123f18fb63e98f9400825d037c,214,858,0,0xe76415b054c0db0f343950ecc27843150c14244c328f965338213182958fd904a3ee8fd63f18f963b5343401265c7f634bfc024b05e10c543051aa,280,375,0,0x8087c13fc02d4c6b7f80cccba06042f70d,500,1736,0,0x3f2107e69e826891a04686a23d132c3b301f1134c4ca00247a8080e5fad64761de872a1e5876400d4e51394cf4418505d4249fa6634a2d925899a24689a61e6872a1dd87664860069c15a219c849218a86080100b8b71f280accba0604cf,79,2469,844,2217,0,0x1e1b,709,1677,0,0xe35c0c0ce85d03])]) (by decide+kernel) vU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vW:safe (Af.drop 45):=
  zP (ns:= [(Jr 0 [0,0x3d897ca2aa2ec9c3c7091d647571d6a6d31b0519c0e36850a1368c8a1e9a7609b4c6c122fc004f82f88aaa1e400237e7398156ec69,58,265,231,322,0,0x407331ad6e0146303adc04ecc6b3b9815070990daa3028ae0a68d9a32a64ec8294002c6073db1a61ef,157,184,0,0xca3c00a8635c3dfb6634c023da6d31c1c2f90bdd19008f68be42f7464324fd82fa5ba0019b318c011f1590e1d36aa5918cc870ec6643874daa0011c31ec00c4fcef005eb318c03ba6073f9815e6d110966613284d648a91da485634c3e03e8099f,95,151,0,0x180fa0269478010ec6b87c19cc968c7a9cc32dd1b4c6c11b0b1990e1d3608d853f38fb68cf03614fce3ed8f4e921603e809a321898c9a2a6449e9c7911f9c7db1d7c87921d400956e81804a5e85601a07eec4be4e0d36050ea432,329,442,0,0x385601a17a1580f80c0e7f302b9c0af0c6b8047b51a93ac8eae3b04eb5,82,1125,0,0x1c2ff0bd5198060217a800471590e1d36a80046d463302bbc01bccd082ff0bd519082ff0bd519008d763598cb130ac482c93323c003f635c3c0126cc7b0070c3683ad4eb1,172,249,0,0x1863d8038198f660573808f98d67f01f5181cee0d6b828046d31b2c155060cb352c94b3ac6987be,108,137,0,0x328f001e58d70f8569a304c3ac7ec28509b41f,76,331,118,149,0,0x651e0042b1ae1f1940bb30940bba2ec8008998f71940bb319d897c9c1a6c08c042ef0013998f6008c86a05dd,117,179,0,0x1863d8026998f66053f8077e0a883e606d4554e366419902809a32011aec6b2c8332050134a5c005d635c3cc0a7b00853f39c08dac6bec4be51553608d859874ec18fd632011aec6b2002566884be632212f98cf04bf4daa84ca0f900203b7825fa6c2c67c98e6266891a2fa8b68009af45b634adc01625c83903802b0fc6f7e68034cc6b3dbe5a3232c8a800918d70f8c,637,728,59,1896,0,0x30ca8cb4646632883e606d7f85f558bea2d28d99926646801090cfb00623916c025cc6b8780f69fad1919645,61,2306,271,410,0,0x7d0f00be31ae1e086e3039dc1cbe6077bb64023658ca,121,3726,88,137,57,3726,158,7307,782,7491,0,0x20e9a09ee60579b64023da8f4c64023da8f4c64023da8f4c64123f98fd632091facb7400257273801d18d62b0063c5,178,224,0,0xc50ac0184c6b15981606020b7a33b4683ad4e0e78ec4be45d93af8eae3ad51fa47b8e0e003c3b,57,145,0,0x11e3ab8eb5002e3319cdaa00a433643884e1d82a52f9879590147a63301a9271b34646404e1d36a80062ccef003f337092263fd4a5a1e180fa02a7e6800d2c6b3dbe6082950c9180a1da861a1e1877400d2cda23693424daa966a592967400b6c6b87c6,118,684,0,0x3190138760ce3608007ecd08934a4ca2f10bda8fd44d49829a2468318ec0094635c3e3304c3ac9906028d9a32a0018b1ae1f1980d4938d80046d5a0eb53ac,58,1109,0,0x186,114,1109,0,0x633b20a98ca05ed17945e13f38fae3cf800b4e4e78cf447a45e13f38f3e,74,304,0,0x2670025198c601586687807ad8d67b0261bf7a0bed0c343c28f4c67625f2c,157,544,0,0x2009a6359ec01befd0f8cec,84,1836,0,0x18cb463e58f5,60,100,0,0x4ce00353f43c01e0cc630131,100,2018,0,0xc6,149,1778,0,0xc6603604d498cf487761d98ca,72,101,0,0x12c7f3203190017b52968bea2d27ed98d27398b400e6ed070067bf20c02390cfb00bc3916c038acc7b0141bf43c0610c6b87834ccc0ef3088e181cee165a6af08649b4c6c124150,462,8896,0,0x20724c0ef73029fe03e22aa90542,247,8961,0,0x80f4303bdcc0a7b00ae3f,69,9975,0,0x1a,145,10124,0,0x1a,109,10124,105,14666,0,0xb24c003f635adcc0a83005ac3,1381,13474,0,0x42b1413dc0f3660773b,59,2582,0,0x2ec9e7c7911e827611d7c75a9d62875219519e90f0c3bb021407c6057d80159ca011b2c6bb1acc17d05340dac8f320519f917cc5a3166b23cc8146703f24da236185fe17685dd49fa32881b45dd4a5a2f96479902905800d0fc6f007db93ac02e715926218d9,83,509,265,423,0,0xc53ac031ce4eb302bdc07a6dc7f80864a0327ea6322fcc3cc60577a2bc8ab22c287900275fbc12fd84ca1358cb868a8bdc2f098ec003f635c2e03c218a8489d5c75a800fdfbb0e0d36050ca84d075a9d62002366864a0327e80094b8f6862c2b47089b0a00f56a39c6,165,543,0,0x39920a9324a2418bea2da634c2e33d21d9178632e1a2a6849d7c75723f48d518ec0069635c2cdaa0065333cc02aed4730110c1,64,945,0,0x632090ad0005da8e60080,253,1010,368,808,0,0x1828242b400177e3980a99a8e607ba303b9c1b926073b866118d70893cb1a456d90893ca4ea00246358acc0b133694d193234eae88f487761d98cfc4c24fae3878e123028ad8d3f90ad1c3c709000c8c0e2b005e31ae06605839d5c01337e,191,545,303,531,0,0x1024afc6b01073d1aceb58c,148,21477,0,0x520a84,1019,18398,0,0xc1,638,16149,1552,16877,0,0x1f706a137,4399,15552,0,0x75,3548,12549,0,0x1c6b3b8c39cc0e77])]) (by decide+kernel) vV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vX:safe (Af.drop 44):=
  zP (ns:= [(Jr 0 [0,0x18449b63304263052a4da7da9e9d2cec90b19c0fb53b080046dd07302badc,79,212,0,0xb85a31ea00166e83,193,361,0,0x202d9c9d6016d303bac04d0fc83848017b8fca3ed8fcd8ce07dac640130d48291e20019bd0ac00e4fdc0fb547e91e2,81,167,0,0x3856008e7a158060cc0ee73029fd8d308934a4ca86b21b31944bcb01f404d16d453d168c59af982591829526d3af4da943ca261947800eec6b87c24300012c6b5b,283,334,0,0xe4224d286b4a3c649001018d6b700bec3452625324991e94ba51e0027b1ad6e6057380dc18d67f01ef981cef0168c7acb74605779b4c6c146422485920652e9408c0ab7634c324fd,75,131,0,0x10082c6b5b8021cc0eb7008931acee6053d806b5fbe4c72c8cc7f51fec905221490ac697fc0,106,135,0,0x3179001dd8d6ff8b65f2011aec6b320747f51fecb352c94b3a0079635c3e3,107,348,202,483,0,0x63324c42c80c6d51b345e516945b3139384224da934a4ca6813c4224d293280091c8b719c8978a3b27e51f6c2fb0bb42eec67e45b31908936a4d268146502ee8bb268f1a04003e82fc8b6641600123f1ac01aedd03008bbd5a31fb13900091c8b601e86359dc054a6073d80d2d8d70f0256bf,122,1390,871,1036,0,0x3e8780fb98d70f055f181deed90c93f61e6302bcdb3c21aa868c,43,43,0,0x16400c0400166358acc0b03003f3d19da3c21aa6d50008d9bc21aa301430d0ecc3aac9a0daa,52,2847,0,0x17ec6b87c6,78,195,0,0x652e002db3,64,226,0,0xca5c004d635c3c03566077980b84c0e7701a5b5,619,6276,0,0x7029fe0,278,4671,0,0x3814f601287eec829606d64899023029be59d80da0268ca206d49b45dd45fa2f18994c0a6f810a0360046394023598c80324c0017635adcc0a6b0039b741c03846077bbe643884e0d3754d8636a4d814599152457526e43a90d6436,41,2433,0,0x1943452960018b9,51,285,45,243,0,0x13a90d64364da6,46,383,0,0x1a580196cc870105181d0709c23fd3f34602176a0f98ce880e5926001239,78,146,0,0x1649800b6dcb7302bdcc0a7f009dc17c44cb130c48316945b2c6987be,79,108,0,0x651e002e31ae1f1,392,8238,0,0xe053f806660a1927ec643,72,1786,0,0xec00e6fcf7019f181dced980da1352527649b9279,52,685,0,0x406d09b0a6a49c1c71a9c227a51e4479e9f6c75b1d5c75e9d6319a0eb13ab4fda0018c1,55,285,42,243,43,229,0,0x11e,48,383,0,0xed0032da8e6020a7e41c2643834dd547891aa477,55,691,0,0x383010bfc6057d800e5ca84a5926e49a,44,2358,48,5658,0,0xe447a0c66484d520a64799028338009acc2b005bc5,41,6160,0,0x26b21b,105,208,0,0x18a15802dd98566057b80885b8fe0314828046a5f2d11a93838dd68b64e358c88263a6d30009599e6708802ada8e67574040235275700091f,237,318,0,0xc040235200167e35804ade8d675ec6502f68bca2f09d647571d7a7ed001a20bc214184d613190580080fdf88a9407e22ca0016,45,8625,84,570,0,0x632090ad0005df8e601076a3981290c0ee70555981cee1784635dc84f845850d596e8d1a3408009c6072d981616c69a05f91685fe17d563287f85f556498c0a5b002331ae1600b3303c0ceae80ec49b61e18ce07da9f5a7d49a2468142502e880050c0e5b004831ae06605839d5c01077e,385,695,259,681,0,0x203e5f8d602a4,41,2050,989,12634,0,0x301e07dac7f,67,12609,0,0x50f200393f781f6a6c2cb231fe9d7a2eec6,93,100,0,0x132498d2fb0040391edf2d191964540048c6b87,101,253,45,4820,105,10772,0,0x2008e635c3e32d1919634,113,341,0,0x1a5c649001e18d6fb0069b91ec042cfd68c8cb22,153,503,0,0x18cb4646,44,10857,0,0x7b006e3f43c0254c6b8781384c0ef704bd37,756,10729,0,0x75,2750,7440,0,0x1c6b3b873c8c0e77])]) (by decide+kernel) vW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pK:safe Af:=
  zP (ns:= [(Jr 0 [0,0x721c527129d547569d4a75099f5110885692714794cfa0020c14111f9,69,104,0,0x1f7e,91,307,61,293,0,0x4019,76,279,0,0x10082fc5f00893517cd158cd07549d4a7509924003f8ae8826a092822c6723f52fd2c674,81,87,0,0x10c4c650f20012bf3bc00e6cc6f00603940c021cf45b00b4c37a208a7509a3509722b501aba,73,100,0,0x198009cd5d08b30005988fe8aac66438b4e2545991524554009aed0b8c864a0b280bf4cfd13f6319d08b322a48aac7147ed00139da1600c77a2d809e60a021518316320263d000b3576241400166641a3ba8ecc65c3454d1168d87989e5a00236641801c21a0f19c8fd4bf4af10891e64750012bb40e4160040bd16c03e8fde067ca3cd062be7819f28fd00091abb11f,52,553,0,0x319d88fd23c48eec9447e700139da011e147740048e503414,297,1904,0,0xc3,217,1470,0,0xc1,152,1099,0,0x716c0864f45b]),
    (Jr 0 [0,0xfa43928229d430ad22b286699f511f20c1454514d9288cfa0026c144261320b19f400327e,50,291,0,0x9a3523ac7d319084c5602089888005df8be93f0019a29e68aca19a01086a2f9a2b19a0ea93a94ea18ce1316ba683a94ea18c8098f60c60012331bc00e2e50300583d16e5ba008cc574413504941163391fad7ea652e00193d16c011b0d008dc636d8da632e47d3096a4e28669a2b19d097aa4d400248a7fba7c260a001672398036dda166490051a0b646db0e49e6a7989b1d23c9b4b1970d153445a301b426ce8008d990600708683c6723f5afd4bc42247991d4004aed038cd90e49e6b1c520a27e2c67498c637685680062d5f112cc4a3067000c9990600f3868380641e8b602bd7ef128e9a2a8654062866c67880c50cd833926d4784f26002db940d0513f1,186,1738,0,0x65ba005f45,68,1647,0,0xc3,423,995,0,0x716c0794f45b]),
    (Jr 0 [0,0x1f8898632011f94774c7e00192f42d92225b94c2930d7ed9265476400b8bc7380,115,256,0,0x2fce004033,95,287,0,0x7f3800d4bc733ed63324a1301b403c8eec64224ca6c7000919bd21c98568cfa00193144ce318ce880d632288bea1e319d101ac2b400246a2f801cd8a2600b376f131ac3ad01b403d01cc67a21a3021406c8ee9c6c004e6af87ed927a4998daa00203344c023cdc6b017d45583224c853204ec2001fbd6438b4e29389,206,694,0,0x628d6010e76881c626d2c66496e8002ad5104c74002ecd139634c8d8c88191b06724dc00338ab868a9a22686800c5f9ee8aec6,304,1093,0,0xc51ac055adc6b]),
    (Jr 0 [0,0x39250980da01e80c633e22c28aaa2a28f524fc93324ea6c7001dd9a267189a331160c893214c810018bd6438b4e2938940062ed1038c4da58c88263a00176a88263a00176689cb1268cc66096463ed36860ce40f5156002dc13dd27547a402a6dc6b8cd11b4c38a71b,68,831,0,0x284545fb649e92663a88e36002e3540130d78e8454626580c61e64574009cdc6b8ce845461d980c4ec28da63381f5319c21417ed80046bc7f0031413ec01b4e46300c9b3583214c8178c87149c4a002376359a3c007e628980cca2ac191264299031960c85320,58,900,0,0x2005b8a35c71400c4,57,1519,0,0x633a20318bf80049146b003f,348,1597,0,0x633e22698996592,58,1550,0,0x601d96e8e31369633a201d8c803668d8e41980064f4ef0039331fc01b904f700b1451ac05bedc6b]),
    (Jr 0 [0,0x1e07d8c6fd2dd18fd11c0fb131f8004705008f4a52d110131e8005a1a0720b23f263f00239fb81f631bf4b7511c0fb1000a,139,270,0,0x80807e2d80425e8b6644c67422a28629c5d23e9c1471ac8fa712c6744062001676884c24daa89280064e46b871632288bea1e293324ea71b0013dabe130570f889561e60012371ae321127d49d52f289c8ec200273918c01b8cd90e293894eaa3478007ec513016bc56438b4e29389633a20318cc8712a2fc0023827f8018e28d600be76e90ef36748744002ad5d897ca2aa864800c998ee81ac644131d36990ea43080082ccfb8c881b4a8bf406d00f464426132dd1b540032667d8027628d601df72881c626d2c644131d000bb544131d000bb344e58934661e649d51e98ce880c5a3e2255000b3344e1e60032451ac02d4dc6b]),
    (Jr 0 [0,0x3008108e0a78b11ac991afdb206a7d4a2c48a722fa8ae9c1400937680408,146,203,0,0x20215d8ce00c662339c3319d214582e51e140d65ba3af63384c5b1fec28519d10353c98f3d3b08007edd13004d3517c023f15d103d40d632190ad0005da8be006486f0850613d8cd879ea08481a9f64003f76c870498f46449d5c003f6e859a3c00f382d87a09e7a81f20ca820a06,182,705,0,0xc543215a000bc317c029ed45f]),
    (Jr 0 [0,0x3a1296878603e8e28e0a78821e7b09ec6424c830f0c5fc00328a759c14008f76,64,253,138,239,0,0x20205d8ce00ea62339c3319e10a0c27b199201d386638a3884d953ab800b6dd133478016f15d103d40d633d21d985680048d45f0038c34425f297a98f4644c6b319e097eb46c84f4f4983380062cc730038bb42ceb58cf4874633d24a23ad506600193d4213153ad4fda0019bb3cc017cd45f00efc16c3d04f3d40f9065410,77,698,0,0xc3,208,409,0,0xc117c0300d45f]),
    (Jr 0 [0,0x6c1912642a3e48f6a3d27053c4023da8f49c14003276884c6627238280064e5c0fa992263fd32162fe364520a47c91ed47a40126c4678c8485560c974f83864d8d0012394244db05b00091990f0aac645215a457a14e3ab80082dd138c884c2517e808046c31ac80095f9e72dd00205a8be01d38ae881ca06b19e90eec3b319d103940d50f20018bf43c00fed45f0066437622aa864a07d0ef43a50f0c645129548252fe879904640e903564e84bd4002cc4730055bb42ceb58cd0758a61d2dc9fb5014c91519c8978a29a8609e9478f1e427591d5d19d081c9f5a790a64497b4944005c7643803fa29e601836a2f80bb20a20646c2b48ac9b446c71b22757445896264fd8d6a32011e93828e1d49f8008114f34564eae005bbf440c8d,57,239,0,0x40062fc6b,74,273,0,0xf590013a29e68ac803e1e8d675a,155,1817,0,0xc5,145,1740,0,0xc3,405,1379,0,0xc117c0a94d45f]),
    (Jr 0 [0,0x360c8932151f247b51e93829e2011ed47a4e0a00193b4123f589c8e0a0019b9583224c8578f88108002ce46748291f247b51e9004db119e3304a3d0982505000abd7e261293ea3e2003276319b1b2dd1e9275ec67a43b32dd00091a8be01258af085361494bf633c12fd000b357625f281e9f620032663da18319d103940d40046fd0f8cf487761d98cd075a9d62879000c5fa1e007f6a2f807061,62,474,0,0x243874e193c880062e50b3ad633d21dd92880048d45f0074c17a43bb0ecc65c43a8002afcf349c51598cc06c89b1b09088568002f045f3b0800e515e08669a2d2c6c9446429d84005c,135,391,0,0x4ec20046bf1ac046cd45f]),
    0xfc3644d0531e4f36895633c218a860c4c2866800fddbe0f4e000b391bcf3d,
    (Jr 0 [0,0xc10d993434c817ce8431503967cf2218281a80091790713500215c8df19043664d0d3204f4e0020bf,136,265,0,0x1f4e0049b91bcf35]),
    0x1008d8635d8d65169848046c31aec6b28b4a0bd246801759f7d251992340046bc77411648d,
    0x11436a4d1d32463f63664d0d3204f4e9214f3e9214f45,
    (Jr 0 [0,0x3d0862b3e7910c1000b2f20e26a3cca32186d09a2a6449e64004186,105,217,61,203,0,0x100670c6f0063391bcf41]),
    0x2287a6c67a260293a9d44003286f44c052753aea6259664009cdc6b9664eb5,
    0x3d11e987192757cf449d51e90012391be33d11e987192753d380080fda0ebd3ae4eb50018b91bcf35,
    0xf44114e15988648d3d35166899602208bc8005dab21c1a7049c0b3109e9a004d67dc4e589,
    0x7098b651592261428546149851626a49e626289c5279,
    0x74946648d856a146854614d852626a49e626289c5279,
    0x643824e059654e158cc87049c0b2cac4e482f00135ea221e585662720019393ee261,
    0x1e10d567cc40e3167cb9ce9138140092bc7f853623c21aa8bd0008d9f71038c59f2e73a44e0545e800aebc7f853515d,
    0x78219a8f344d4799467c260a93c9e64003286f043351e63d3a26a4c15279002e391bcf41,
    0xfc3f04f35387a322070f0005e2b81f8a7e09f7a003182fc3f04f358cf049c51e500124119e59500403b19ce2d,
    0xfc3f04f35387a2381f8a7e09f7a003182fc3f04f3538ca50991f4009cec679424e35,
    0x6491f62fe8b6916584c87189c5a714800c5ab248fb17f45b48b2a0bc004d67d9dd045,
    0x324a1323ec5b519d104140f50390018c37440f50398bd8e36942647d002db53fe2f9,
    0x3f0f359468e1e84841c3c001782fc3cd651a38ba59591f4009cec679654e35,
    0x3f0fc13cd4e1e8c881c3c00178afc3f04f3538da59591f4009cec6791f4e2d,
    0x2287ec9e9b19143f64f4d38d80066f59262196540046ec673896595,
    0x22871a9b5268e992279f467423ba8a8b3e4f713124f524f1e7c007282c9310cb2ad1e886899fd30ccb1a004067dc1ceb100503f1bcf45,
    0x3a207281ac91a820c2420f3e000bc17440e503592350413d1a485002dbf1bcf4d,
    (Jr 0 [0,0xfe24fb2d71c6470f1c4279f467823ca8aca19d13124f524f1e7c006a82,78,231,102,217,0,0x100b9046f006a3f1bcf45]),
    0x78428b0a0a4e3199262196540046f5143f64f4d38d80066ec673896595,
    0x3e22aa8a8a29af9f1155454514d4388007edde087100059abe229a8710008d9f67b,
    0x3e22b28aaa2a2f9e087100059abe22b28710008d9f7f115945551514388007ebc7b,
    0x3f22dd3eea3341d3a74c9d2a748800fe0bf0fda8b7a2f50019371ccfd1,
    0x3a2093246a0a309084a24002f05d104992350513f4a4890026b71ccfd9,
    (Jr 0 [0,0xfc45861d63a8a0ad8085f958b7a33c21ba86aa2f4003182,96,187,77,173,0,0x2ff005b373fe2f5]),
    0x7c21aa824a4f517cc07e25140016768047751d98bd51e500203921d281,
    0x10047d51693cea32011f547c51ed0019434011f545a632011f147b400490c6f0039bd1bcf41,
    0x848be626d9238fcd3d0622122f989b649e00193d683a74e993a54e91001fbb42cf41,
    0x1004349e3e22d28b0a1a4003176f84348002ce5f116945840046dc7b,
    0x1d22e9897648e7cf8435504900123921e03a45d312ec91c945000fdfbe10d5412528a00193921d281,
    0xf0cf941c704940c6f51c4a5028b746fb132c47867ca0e3824a0637a8e2528145e800e2fd0045e8002ef47f8995165]) (by decide+kernel) vX
theorem Ah {R:Inc} (h:sA 35 R) {g:Table} (sym:SymmI g)
    (sub:oL g (fun s x y=>side R s x y=true))
    (member: (g.pt,g.ln)∈Af)
    (noClique: ∀s, ¬ ∃S:Finset V,S.card=5∧
      ∀i∈S,∀j∈S,i≠j->wU (side R s) i j):False:=
  pK _ member R ⟨h,noClique,sub,sym,uI _⟩
end aO.aI
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem Jt:OMA.aA.H2:=by
  apply aO.aT.mQ
  · exact fun _ h a=>aO.aT.rZ h a
  · intro k
    exact aO.aI.pK (aO.aT.pI k)
      (List.mem_map.mpr ⟨k,by simp,rfl⟩)

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1 :=
 OMA.aA.main Js Jt
