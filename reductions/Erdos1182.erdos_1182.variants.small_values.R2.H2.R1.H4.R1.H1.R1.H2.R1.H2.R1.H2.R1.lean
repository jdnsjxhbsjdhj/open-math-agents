import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Four low attachment vertices form a normalized thirteen-vertex
configuration. A finite extension certificate excludes it because
the remaining ten vertices would otherwise be independent.
The finite certificate is separated from the graph residual. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_share_edge :
  let support (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(u:Fin 23):Finset (Fin 23):=S.filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(x:Fin 3↪Fin 23)
 (h:∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (x i) (x j)∧
  (support C S (x i)∩support C S (x k)).Nonempty ∧
  (support C S (x j)∩support C S (x k)).Nonempty)
 (h01:C.Adj (x 0) (x 1)) (h02:¬C.Adj (x 0) (x 2)) (h12:¬C.Adj (x 1) (x 2)), (support C S (x 0)∩support C S (x 2)).Nonempty ∧
 (support C S (x 1)∩support C S (x 2)).Nonempty := by
  intro support
  have share_edge (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(x:Fin 3↪Fin 23)
   (h:∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (x i) (x j)∧
    (support C S (x i)∩support C S (x k)).Nonempty ∧
    (support C S (x j)∩support C S (x k)).Nonempty)
   (h01:C.Adj (x 0) (x 1)) (h02:¬C.Adj (x 0) (x 2)) (h12:¬C.Adj (x 1) (x 2)):
   (support C S (x 0)∩support C S (x 2)).Nonempty ∧
   (support C S (x 1)∩support C S (x 2)).Nonempty:=by
   obtain ⟨i,j,k,hij,hik,hjk,had,ha,hb⟩:=h
   fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [C.adj_comm (x 1) (x 0),C.adj_comm (x 2) (x 0),C.adj_comm (x 2) (x 1)]
  exact @share_edge

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_matching_grid :
  let support (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(u:Fin 23):Finset (Fin 23):=S.filter (C.Adj u)
  ∀ (C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
 (S:Finset (Fin 23))(x:Fin 4↪Fin 23)
 (hL:∀ i:Fin 4,(support C S (x i)).card≤2)
 (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
 (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
 (hmix:∀ y:Fin 3↪Fin 23,(∀ i:Fin 3,∃ j:Fin 4,y i=x j)→
   ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (y i) (y j)∧
   (support C S (y i)∩support C S (y k)).Nonempty ∧
   (support C S (y j)∩support C S (y k)).Nonempty), ∃ a b c d:Fin 23,
   a∈S ∧ b∈S ∧ c∈S ∧ d∈S ∧
   a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
   support C S (x 0)={a,b} ∧ support C S (x 1)={c,d} ∧
   support C S (x 2)={a,c} ∧ support C S (x 3)={b,d} := by
  intro support
  have share_edge : ∀ (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(x:Fin 3↪Fin 23)
   (h:∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (x i) (x j)∧
    (support C S (x i)∩support C S (x k)).Nonempty ∧
    (support C S (x j)∩support C S (x k)).Nonempty)
   (h01:C.Adj (x 0) (x 1)) (h02:¬C.Adj (x 0) (x 2)) (h12:¬C.Adj (x 1) (x 2)), (support C S (x 0)∩support C S (x 2)).Nonempty ∧
   (support C S (x 1)∩support C S (x 2)).Nonempty := @packed_share_edge
  have matching_grid (C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (S:Finset (Fin 23))(x:Fin 4↪Fin 23)
   (hL:∀ i:Fin 4,(support C S (x i)).card≤2)
   (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
   (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
   (hmix:∀ y:Fin 3↪Fin 23,(∀ i:Fin 3,∃ j:Fin 4,y i=x j)→
     ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (y i) (y j)∧
     (support C S (y i)∩support C S (y k)).Nonempty ∧
     (support C S (y j)∩support C S (y k)).Nonempty):
   ∃ a b c d:Fin 23,
     a∈S ∧ b∈S ∧ c∈S ∧ d∈S ∧
     a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
     support C S (x 0)={a,b} ∧ support C S (x 1)={c,d} ∧
     support C S (x 2)={a,c} ∧ support C S (x 3)={b,d} :=by
   classical
   let A (i:Fin 4):Finset (Fin 23):=support C S (x i)
   have hpair (i j:Fin 4)(h:C.Adj (x i) (x j)):Disjoint (A i) (A j):=by
     apply Finset.disjoint_left.mpr
     intro v hv hw
     exact C.isIndepSet_neighborSet_of_triangleFree ht v
       (mem_filter.mp hv).2.symm (mem_filter.mp hw).2.symm h.ne h
   have hshares (k:Fin 4)(hk:2≤k.val): (A 0∩A k).Nonempty ∧ (A 1∩A k).Nonempty:=by
     let y:Fin 3↪Fin 23:=⟨![x 0,x 1,x k],by
       intro a b he
       fin_cases a <;> fin_cases b <;> simp at he ⊢ <;> omega⟩
     have hy(i:Fin 3):∃ j:Fin 4,y i=x j:=by
       fin_cases i
       · exact ⟨0,rfl⟩
       · exact ⟨1,rfl⟩
       · exact ⟨k,rfl⟩
     exact share_edge C S y (hmix y hy) h01 (hcross 0 k (by decide) hk) (hcross 1 k (by decide) hk)
   obtain ⟨⟨a,ha⟩,⟨c,hc⟩⟩:=hshares 2 (by decide)
   obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩:=hshares 3 (by decide)
   obtain ⟨ha0,ha2⟩:=mem_inter.mp ha
   obtain ⟨hb0,hb3⟩:=mem_inter.mp hb
   obtain ⟨hc1,hc2⟩:=mem_inter.mp hc
   obtain ⟨hd1,hd3⟩:=mem_inter.mp hd
   have hD01:=Finset.disjoint_left.mp (hpair 0 1 h01)
   have hD23:=Finset.disjoint_left.mp (hpair 2 3 h23)
   have hab:a≠b:=fun h=>hD23 ha2 (h.symm ▸ hb3)
   have hac:a≠c:=fun h=>hD01 ha0 (h.symm ▸ hc1)
   have had:a≠d:=fun h=>hD01 ha0 (h.symm ▸ hd1)
   have hbc:b≠c:=fun h=>hD01 hb0 (h.symm ▸ hc1)
   have hbd:b≠d:=fun h=>hD01 hb0 (h.symm ▸ hd1)
   have hcd:c≠d:=fun h=>hD23 hc2 (h.symm ▸ hd3)
   have eqPair (i:Fin 4)(u v:Fin 23)(hn:u≠v)(hu:u∈A i)(hv:v∈A i):A i={u,v}:=by
     symm
     apply eq_of_subset_of_card_le
     · intro w hw
       simp only [mem_insert,mem_singleton] at hw
       rcases hw with rfl|rfl <;> assumption
     · simpa [hn] using hL i
   exact ⟨a,b,c,d,(mem_filter.mp ha0).1,(mem_filter.mp hb0).1,(mem_filter.mp hc1).1,(mem_filter.mp hd1).1,
     hab,hac,had,hbc,hbd,hcd,eqPair 0 a b hab ha0 hb0,eqPair 1 c d hcd hc1 hd1,
     eqPair 2 a c hac ha2 hc2,eqPair 3 b d hbd hb3 hd3⟩
  exact @matching_grid

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_bit_bound :
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  ∀ (p:Nat→Bool)(n:Nat), bitCode p n<2^n := by
  intro bitCode
  have bit_bound (p:Nat→Bool)(n:Nat):bitCode p n<2^n:=by
   induction n with
   | zero=>simp [bitCode]
   | succ n ih=>
     change 2^n*(if p n then 1 else 0)+bitCode p n<2^(n+1)
     rw [pow_succ]
     split <;> omega
  exact @bit_bound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_bit_correct :
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  ∀ (p:Nat→Bool)(n i:Nat)(hi:i<n), (bitCode p n).testBit i=p i := by
  intro bitCode
  have bit_bound : ∀ (p:Nat→Bool)(n:Nat), bitCode p n<2^n := @packed_bit_bound
  have bit_correct (p:Nat→Bool)(n i:Nat)(hi:i<n):(bitCode p n).testBit i=p i:=by
   induction n with
   | zero=>omega
   | succ n ih=>
     change (2^n*(if p n then 1 else 0)+bitCode p n).testBit i=p i
     rw [Nat.testBit_two_pow_mul_add _ (bit_bound p n)]
     by_cases h:i<n
     · rw [if_pos h]
       exact ih h
     · rw [if_neg h]
       have he:i=n:=by omega
       subst i
       simp only [Nat.sub_self]
       cases h:p n <;> simp [h]
  exact @bit_correct

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_support_lt :
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23), supportMask C g z<8192 := by
  intro bitCode supportMask
  have bit_bound : ∀ (p:Nat→Bool)(n:Nat), bitCode p n<2^n := @packed_bit_bound
  have support_lt (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):supportMask C g z<8192:=by unfold supportMask; exact bit_bound (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  exact @support_lt

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_support_bit :
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13), (supportMask C g z).testBit i.val=decide (C.Adj z (g i)) := by
  intro bitCode supportMask
  have bit_correct : ∀ (p:Nat→Bool)(n i:Nat)(hi:i<n), (bitCode p n).testBit i=p i := @packed_bit_correct
  have support_bit (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13):
   (supportMask C g z).testBit i.val=decide (C.Adj z (g i)):=by
   unfold supportMask
   rw [bit_correct _ _ _ i.isLt,dif_pos i.isLt]
  exact @support_bit

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_app_left :
  let appendEmb {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j):Fin (p+q)↪Fin n := ⟨Fin.addCases a b,by
     intro i j hEq
     cases i using Fin.addCases (m:=p) (n:=q) <;> cases j using Fin.addCases (m:=p) (n:=q)
     · rename_i i j
       simp only [Fin.addCases_left] at hEq
       exact congrArg (Fin.castAdd q) (a.injective hEq)
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h i j hEq).elim
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h j i hEq.symm).elim
     · rename_i i j
       simp only [Fin.addCases_right] at hEq
       exact congrArg (Fin.natAdd p) (b.injective hEq)⟩
  ∀ {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
 (h:∀ i j,a i≠b j)(i:Fin p), appendEmb a b h (Fin.castAdd q i)=a i := by
  intro appendEmb
  have app_left {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j)(i:Fin p):appendEmb a b h (Fin.castAdd q i)=a i:=by change Fin.addCases a b (Fin.castAdd q i)=a i; exact Fin.addCases_left _
  exact @app_left

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_app_right :
  let appendEmb {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j):Fin (p+q)↪Fin n := ⟨Fin.addCases a b,by
     intro i j hEq
     cases i using Fin.addCases (m:=p) (n:=q) <;> cases j using Fin.addCases (m:=p) (n:=q)
     · rename_i i j
       simp only [Fin.addCases_left] at hEq
       exact congrArg (Fin.castAdd q) (a.injective hEq)
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h i j hEq).elim
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h j i hEq.symm).elim
     · rename_i i j
       simp only [Fin.addCases_right] at hEq
       exact congrArg (Fin.natAdd p) (b.injective hEq)⟩
  ∀ {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
 (h:∀ i j,a i≠b j)(i:Fin q), appendEmb a b h (Fin.natAdd p i)=b i := by
  intro appendEmb
  have app_right {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j)(i:Fin q):appendEmb a b h (Fin.natAdd p i)=b i:=by change Fin.addCases a b (Fin.natAdd p i)=b i; exact Fin.addCases_right _
  exact @app_right

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_base_symm :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  ∀ (i j:Fin 13), baseEdge i j=baseEdge j i := by
  intro baseEdges baseEdge
  have base_symm (i j:Fin 13):baseEdge i j=baseEdge j i:=by simp [baseEdge,min_comm,max_comm]
  exact @base_symm

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_base_SS :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  ∀ i j:Fin 9,baseEdge (Fin.castAdd 4 i) (Fin.castAdd 4 j)=false := by
  intro baseEdges baseEdge
  have base_SS:∀ i j:Fin 9,baseEdge (Fin.castAdd 4 i) (Fin.castAdd 4 j)=false:=by decide
  exact @base_SS

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_base_qx :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let gridNbr : Fin 4→Finset (Fin 4):=![{0,1},{2,3},{0,2},{1,3}]
  ∀ i j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.castAdd 5 i)) (Fin.natAdd 9 j)=decide (i∈gridNbr j) := by
  intro baseEdges baseEdge gridNbr
  have base_qx:∀ i j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.castAdd 5 i)) (Fin.natAdd 9 j)=decide (i∈gridNbr j):=by decide
  exact @base_qx

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_base_rx :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  ∀ i:Fin 5,∀ j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.natAdd 4 i)) (Fin.natAdd 9 j)=false := by
  intro baseEdges baseEdge
  have base_rx:∀ i:Fin 5,∀ j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.natAdd 4 i)) (Fin.natAdd 9 j)=false:=by decide
  exact @base_rx

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_base_xx :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  ∀ i j:Fin 4,baseEdge (Fin.natAdd 9 i) (Fin.natAdd 9 j)=decide ((i=0∧j=1)∨(i=1∧j=0)∨(i=2∧j=3)∨(i=3∧j=2)) := by
  intro baseEdges baseEdge
  have base_xx:∀ i j:Fin 4,baseEdge (Fin.natAdd 9 i) (Fin.natAdd 9 j)=decide ((i=0∧j=1)∨(i=1∧j=0)∨(i=2∧j=3)∨(i=3∧j=2)):=by decide
  exact @base_xx

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_normalize_grid :
  let support (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(u:Fin 23):Finset (Fin 23):=S.filter (C.Adj u)
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  ∀ (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(hS:S.card=9)
 (hi:C.IsIndepSet (S:Set (Fin 23)))(x:Fin 4↪Fin 23)(hx:∀ i,x i∉S)
 (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
 (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
 (a b c d:Fin 23)(ha:a∈S)(hb:b∈S)(hc:c∈S)(hd:d∈S)
 (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d)
 (h0:support C S (x 0)={a,b})(h1:support C S (x 1)={c,d})
 (h2:support C S (x 2)={a,c})(h3:support C S (x 3)={b,d}), ∃ g:Fin 13↪Fin 23,
   (∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) ∧
   (univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))=S) ∧
   (∀ i:Fin 4,g (Fin.natAdd 9 i)=x i) := by
  intro support baseEdges baseEdge
  let appendEmb {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j):Fin (p+q)↪Fin n := ⟨Fin.addCases a b,by
     intro i j hEq
     cases i using Fin.addCases (m:=p) (n:=q) <;> cases j using Fin.addCases (m:=p) (n:=q)
     · rename_i i j
       simp only [Fin.addCases_left] at hEq
       exact congrArg (Fin.castAdd q) (a.injective hEq)
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h i j hEq).elim
     · rename_i i j
       simp only [Fin.addCases_left,Fin.addCases_right] at hEq
       exact (h j i hEq.symm).elim
     · rename_i i j
       simp only [Fin.addCases_right] at hEq
       exact congrArg (Fin.natAdd p) (b.injective hEq)⟩
  let gridNbr : Fin 4→Finset (Fin 4):=![{0,1},{2,3},{0,2},{1,3}]
  have app_left : ∀ {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j)(i:Fin p), appendEmb a b h (Fin.castAdd q i)=a i := @packed_app_left
  have app_right : ∀ {p q n:Nat}(a:Fin p↪Fin n)(b:Fin q↪Fin n)
   (h:∀ i j,a i≠b j)(i:Fin q), appendEmb a b h (Fin.natAdd p i)=b i := @packed_app_right
  have base_symm : ∀ (i j:Fin 13), baseEdge i j=baseEdge j i := @packed_base_symm
  have base_SS : ∀ i j:Fin 9,baseEdge (Fin.castAdd 4 i) (Fin.castAdd 4 j)=false := @packed_base_SS
  have base_qx : ∀ i j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.castAdd 5 i)) (Fin.natAdd 9 j)=decide (i∈gridNbr j) := @packed_base_qx
  have base_rx : ∀ i:Fin 5,∀ j:Fin 4,baseEdge (Fin.castAdd 4 (Fin.natAdd 4 i)) (Fin.natAdd 9 j)=false := @packed_base_rx
  have base_xx : ∀ i j:Fin 4,baseEdge (Fin.natAdd 9 i) (Fin.natAdd 9 j)=decide ((i=0∧j=1)∨(i=1∧j=0)∨(i=2∧j=3)∨(i=3∧j=2)) := @packed_base_xx
  have normalize_grid (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(hS:S.card=9)
   (hi:C.IsIndepSet (S:Set (Fin 23)))(x:Fin 4↪Fin 23)(hx:∀ i,x i∉S)
   (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
   (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
   (a b c d:Fin 23)(ha:a∈S)(hb:b∈S)(hc:c∈S)(hd:d∈S)
   (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d)
   (h0:support C S (x 0)={a,b})(h1:support C S (x 1)={c,d})
   (h2:support C S (x 2)={a,c})(h3:support C S (x 3)={b,d}):
   ∃ g:Fin 13↪Fin 23,
     (∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) ∧
     (univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))=S) ∧
     (∀ i:Fin 4,g (Fin.natAdd 9 i)=x i) :=by
   classical
   let q:Fin 4↪Fin 23:=⟨![a,b,c,d],by
     intro i j he
     fin_cases i <;> fin_cases j <;> simp at he ⊢ <;>
       first | exact (hab he).elim | exact (hab he.symm).elim
             | exact (hac he).elim | exact (hac he.symm).elim
             | exact (had he).elim | exact (had he.symm).elim
             | exact (hbc he).elim | exact (hbc he.symm).elim
             | exact (hbd he).elim | exact (hbd he.symm).elim
             | exact (hcd he).elim | exact (hcd he.symm).elim⟩
   have hq(i:Fin 4):q i∈S:=by fin_cases i <;> assumption
   let Q:Finset (Fin 23):=univ.image q
   have hQS:Q⊆S:=by
     intro v hv
     obtain ⟨i,_,rfl⟩:=mem_image.mp hv
     exact hq i
   have hQc:Q.card=4:=by simp [Q,card_image_of_injective _ q.injective]
   let W:=S\Q
   have hWc:W.card=5:=by simp [W,card_sdiff_of_subset hQS,hS,hQc]
   let e:Fin 5≃W:=Fintype.equivOfCardEq (by simp [hWc])
   let r:Fin 5↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
   have hr(i:Fin 5):r i∈W:=(e i).property
   have hqr(i:Fin 4)(j:Fin 5):q i≠r j:=fun h=>(mem_sdiff.mp (hr j)).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
   let s:Fin 9↪Fin 23:=appendEmb q r hqr
   have hs(i:Fin 9):s i∈S:=by
     cases i using Fin.addCases (m:=4) (n:=5) with
     | left i=>change appendEmb q r hqr (Fin.castAdd 5 i)∈S; rw [app_left q r hqr]; exact hq i
     | right i=>change appendEmb q r hqr (Fin.natAdd 4 i)∈S; rw [app_right q r hqr]; exact (mem_sdiff.mp (hr i)).1
   have hSimg:univ.image s=S:=by
     apply eq_of_subset_of_card_le
     · intro v hv
       obtain ⟨i,_,rfl⟩:=mem_image.mp hv
       exact hs i
     · simp [card_image_of_injective _ s.injective,hS]
   have hsx(i:Fin 9)(j:Fin 4):s i≠x j:=fun h=>hx j (h ▸ hs i)
   let g:Fin 13↪Fin 23:=appendEmb s x hsx
   have hgS(i:Fin 9):g (Fin.castAdd 4 i)=s i:=app_left s x hsx i
   have hgX(i:Fin 4):g (Fin.natAdd 9 i)=x i:=app_right s x hsx i
   have hsq(i:Fin 4):s (Fin.castAdd 5 i)=q i:=app_left q r hqr i
   have hsr(i:Fin 5):s (Fin.natAdd 4 i)=r i:=app_right q r hqr i
   have q0:q 0=a:=rfl
   have q1:q 1=b:=rfl
   have q2:q 2=c:=rfl
   have q3:q 3=d:=rfl
   have hA (j:Fin 4):support C S (x j)=(gridNbr j).image q:=by
     fin_cases j
     · simpa [gridNbr,q0,q1,q2,q3] using h0
     · simpa [gridNbr,q0,q1,q2,q3] using h1
     · simpa [gridNbr,q0,q1,q2,q3] using h2
     · simpa [gridNbr,q0,q1,q2,q3] using h3
   have hQadj(i j:Fin 4):C.Adj (q i) (x j)↔i∈gridNbr j:=by
     rw [C.adj_comm]
     have he:(q i∈support C S (x j))↔C.Adj (x j) (q i):=by simp [support,hq]
     rw [←he,hA]
     simp [mem_image,q.injective.eq_iff]
   have hRadj(i:Fin 5)(j:Fin 4):¬C.Adj (r i) (x j):=by
     intro h
     have hm:r i∈support C S (x j):=mem_filter.mpr ⟨(mem_sdiff.mp (hr i)).1,h.symm⟩
     rw [hA] at hm
     obtain ⟨v,hv,he⟩:=mem_image.mp hm
     exact hqr v i he
   have hXX(i j:Fin 4):C.Adj (x i) (x j)↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=2∧j=3)∨(i=3∧j=2):=by
     have h02:=hcross 0 2 (by decide) (by decide)
     have h03:=hcross 0 3 (by decide) (by decide)
     have h12:=hcross 1 2 (by decide) (by decide)
     have h13:=hcross 1 3 (by decide) (by decide)
     fin_cases i <;> fin_cases j <;> simp [h01,h23,h02,h03,h12,h13,
       ←C.adj_comm (x 0) (x 1),←C.adj_comm (x 2) (x 3),
       ←C.adj_comm (x 0) (x 2),←C.adj_comm (x 0) (x 3),
       ←C.adj_comm (x 1) (x 2),←C.adj_comm (x 1) (x 3)]
   have hSX(i:Fin 9)(j:Fin 4):baseEdge (Fin.castAdd 4 i) (Fin.natAdd 9 j)=true↔C.Adj (g (Fin.castAdd 4 i)) (g (Fin.natAdd 9 j)):=by
     rw [hgS,hgX]
     cases i using Fin.addCases (m:=4) (n:=5) with
     | left i=>rw [base_qx,hsq,decide_eq_true_eq,hQadj]
     | right i=>simp [base_rx,hsr,hRadj]
   refine ⟨g,?_,?_,hgX⟩
   · intro i j
     cases i using Fin.addCases (m:=9) (n:=4) <;> cases j using Fin.addCases (m:=9) (n:=4)
     · rename_i i j
       rw [base_SS,hgS,hgS]
       simp only [Bool.false_eq_true,false_iff]
       intro h
       exact hi (hs i) (hs j) h.ne h
     · exact hSX _ _
     · rw [base_symm,C.adj_comm]
       exact hSX _ _
     · rw [base_xx,hgX,hgX,decide_eq_true_eq,hXX]
   · exact (congrArg (fun f:Fin 9→Fin 23=>univ.image f) (funext hgS)).trans hSimg
  exact @normalize_grid

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_matchingFlags :
  ∀ (a b c d e f:Bool),
  (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1 →
  (if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1 →
  (if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1 →
  (if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
  (a=true ∧ f=true ∧ b=false ∧ c=false ∧ d=false ∧ e=false) ∨
  (b=true ∧ e=true ∧ a=false ∧ c=false ∧ d=false ∧ f=false) ∨
  (c=true ∧ d=true ∧ a=false ∧ b=false ∧ e=false ∧ f=false) := by
  have matchingFlags : ∀ (a b c d e f:Bool),
    (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1 →
    (if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1 →
    (if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1 →
    (if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
    (a=true ∧ f=true ∧ b=false ∧ c=false ∧ d=false ∧ e=false) ∨
    (b=true ∧ e=true ∧ a=false ∧ c=false ∧ d=false ∧ f=false) ∨
    (c=true ∧ d=true ∧ a=false ∧ b=false ∧ e=false ∧ f=false):=by
    intro a b c d e f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp
  exact @matchingFlags

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_order_matching :
  ∀ (C:SimpleGraph (Fin 23))(x:Fin 4↪Fin 23)
 (h:∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1), ∃ y:Fin 4↪Fin 23,(∀ i,∃ j:Fin 4,y i=x j) ∧
 C.Adj (y 0) (y 1) ∧ C.Adj (y 2) (y 3) ∧
 (∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (y i) (y j)) := by
  have matchingFlags : ∀ (a b c d e f:Bool),
    (if a then (1:Nat) else 0)+(if b then 1 else 0)+(if c then 1 else 0)=1 →
    (if a then (1:Nat) else 0)+(if d then 1 else 0)+(if e then 1 else 0)=1 →
    (if b then (1:Nat) else 0)+(if d then 1 else 0)+(if f then 1 else 0)=1 →
    (if c then (1:Nat) else 0)+(if e then 1 else 0)+(if f then 1 else 0)=1 →
    (a=true ∧ f=true ∧ b=false ∧ c=false ∧ d=false ∧ e=false) ∨
    (b=true ∧ e=true ∧ a=false ∧ c=false ∧ d=false ∧ f=false) ∨
    (c=true ∧ d=true ∧ a=false ∧ b=false ∧ e=false ∧ f=false) := @packed_matchingFlags
  have order_matching (C:SimpleGraph (Fin 23))(x:Fin 4↪Fin 23)
   (h:∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1):
   ∃ y:Fin 4↪Fin 23,(∀ i,∃ j:Fin 4,y i=x j) ∧
   C.Adj (y 0) (y 1) ∧ C.Adj (y 2) (y 3) ∧
   (∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (y i) (y j)):=by
   classical
   let d (i j:Fin 4):Bool:=decide (C.Adj (x i) (x j))
   have hh (i:Fin 4):(if C.Adj (x i) (x 0) then (1:Nat) else 0)+
       (if C.Adj (x i) (x 1) then 1 else 0)+
       (if C.Adj (x i) (x 2) then 1 else 0)+
       (if C.Adj (x i) (x 3) then 1 else 0)=1:=by
     have hh:=h i
     rw [card_filter,Fin.sum_univ_four] at hh
     exact hh
   have hF:=matchingFlags (d 0 1) (d 0 2) (d 0 3) (d 1 2) (d 1 3) (d 2 3)
     (by simpa [d] using hh 0)
     (by simpa [d,C.adj_comm (x 1) (x 0)] using hh 1)
     (by simpa [d,C.adj_comm (x 2) (x 0),C.adj_comm (x 2) (x 1)] using hh 2)
     (by simpa [d,C.adj_comm (x 3) (x 0),C.adj_comm (x 3) (x 1),C.adj_comm (x 3) (x 2)] using hh 3)
   simp only [d,decide_eq_true_eq,decide_eq_false_iff_not] at hF
   rcases hF with ⟨h01,h23,h02,h03,h12,h13⟩|⟨h02,h13,h01,h03,h12,h23⟩|⟨h03,h12,h01,h02,h13,h23⟩
   · refine ⟨x,fun i=>⟨i,rfl⟩,h01,h23,?_⟩
     intro i j hi hj
     fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num at hj <;> first | exact h02 | exact h03 | exact h12 | exact h13
   · let p:Fin 4↪Fin 4:=⟨![0,2,1,3],by decide⟩
     let y:=p.trans x
     refine ⟨y,fun i=>⟨p i,rfl⟩,h02,h13,?_⟩
     intro i j hi hj
     have hh':¬C.Adj (x 2) (x 1):=fun he=>h12 he.symm
     fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num at hj <;> first | exact h01 | exact h03 | exact hh' | exact h23
   · let p:Fin 4↪Fin 4:=⟨![0,3,1,2],by decide⟩
     let y:=p.trans x
     refine ⟨y,fun i=>⟨p i,rfl⟩,h03,h12,?_⟩
     intro i j hi hj
     have h31:¬C.Adj (x 3) (x 1):=fun he=>h13 he.symm
     have h32:¬C.Adj (x 3) (x 2):=fun he=>h23 he.symm
     fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num at hj <;> first | exact h01 | exact h02 | exact h31 | exact h32
  exact @order_matching

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_count_disjoint :
  ∀ (x y lo n:Nat) (h:x&&&y=0), ((List.range' lo n).filter (fun i=>x.testBit i)).length+
 ((List.range' lo n).filter (fun i=>y.testBit i)).length≤n := by
  have count_disjoint (x y lo n:Nat) (h:x&&&y=0):
   ((List.range' lo n).filter (fun i=>x.testBit i)).length+
   ((List.range' lo n).filter (fun i=>y.testBit i)).length≤n:=by
   classical
   let R:List Nat:=List.range' lo n
   let A:Finset Nat:=(R.filter fun i=>x.testBit i).toFinset
   let B:Finset Nat:=(R.filter fun i=>y.testBit i).toFinset
   have hA:A.card=(R.filter fun i=>x.testBit i).length:=List.toFinset_card_of_nodup ((List.nodup_range' (s:=lo) (n:=n)).filter _)
   have hB:B.card=(R.filter fun i=>y.testBit i).length:=List.toFinset_card_of_nodup ((List.nodup_range' (s:=lo) (n:=n)).filter _)
   have hD:Disjoint A B:=by
     apply Finset.disjoint_left.mpr
     intro i hi hj
     have hx: x.testBit i=true:=(List.mem_filter.mp (List.mem_toFinset.mp hi)).2
     have hy: y.testBit i=true:=(List.mem_filter.mp (List.mem_toFinset.mp hj)).2
     have hh:=congrArg (fun t:Nat=>t.testBit i) h
     simp [Nat.testBit_and,hx,hy] at hh
   have hSub:A∪B⊆R.toFinset:=by
     intro i hi
     rcases mem_union.mp hi with h|h
     · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
     · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
   have hC:=card_le_card hSub
   rw [card_union_of_disjoint hD,hA,hB,List.toFinset_card_of_nodup List.nodup_range'] at hC
   simpa [R] using hC
  exact @count_disjoint

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_count_split :
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  ∀ (x:Nat), countS x=countGrid x+countIso x := by
  intro countS countIso countGrid
  have count_split (x:Nat):countS x=countGrid x+countIso x:=by
   unfold countS countGrid countIso
   rw [show List.range 9=List.range 4++List.range' 4 5 from by decide,List.filter_append,List.length_append]
  exact @count_split

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_residualMeet :
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  let allow (x:Nat):Bool:=
   pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
  let residual (m:Fin 2)(x:Nat):Bool:=
   if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
  ∀ (m:Fin 2)(x y:Nat)(hx:allow x=true)(hy:allow y=true)
 (hrx:residual m x=true)(hry:residual m y=true), x&&&y≠0 := by
  intro pairMasks countS countIso countGrid allow residual
  have count_disjoint : ∀ (x y lo n:Nat) (h:x&&&y=0), ((List.range' lo n).filter (fun i=>x.testBit i)).length+
   ((List.range' lo n).filter (fun i=>y.testBit i)).length≤n := @packed_count_disjoint
  have count_split : ∀ (x:Nat), countS x=countGrid x+countIso x := @packed_count_split
  have residualMeet (m:Fin 2)(x y:Nat)(hx:allow x=true)(hy:allow y=true)
   (hrx:residual m x=true)(hry:residual m y=true):x&&&y≠0:=by
   intro hd
   have hS:=count_disjoint x y 0 9 hd
   have hI:=count_disjoint x y 4 5 hd
   rw [←List.range_eq_range'] at hS
   change countS x+countS y≤9 at hS
   change countIso x+countIso y≤5 at hI
   have hX:=count_split x
   have hY:=count_split y
   unfold allow at hx hy
   simp only [Bool.and_eq_true,decide_eq_true_eq] at hx hy
   fin_cases m
   · change decide (5≤countS x)=true at hrx
     change decide (5≤countS y)=true at hry
     have h1:=of_decide_eq_true hrx
     have h2:=of_decide_eq_true hry
     omega
   · change (decide (2≤countIso x) && (decide (5≤countS x)||decide (countGrid x=0)))=true at hrx
     change (decide (2≤countIso y) && (decide (5≤countS y)||decide (countGrid y=0)))=true at hry
     simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hrx hry
     omega
  exact @residualMeet

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_extend_sound :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)
 (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23)(hz:∀ i:Fin 13,z≠g i)
 (y:Nat)(hy:supportMask C g z &&& y=supportMask C g z), ∃ f:Fin 14↪Fin 23,∀ i j:Fin 14,C.Adj (f i) (f j)→edgeK y i.val j.val=true := by
  intro baseEdges baseEdge edgeK bitCode supportMask
  have support_bit : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13), (supportMask C g z).testBit i.val=decide (C.Adj z (g i)) := @packed_support_bit
  have extend_sound (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)
   (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23)(hz:∀ i:Fin 13,z≠g i)
   (y:Nat)(hy:supportMask C g z &&& y=supportMask C g z):
   ∃ f:Fin 14↪Fin 23,∀ i j:Fin 14,C.Adj (f i) (f j)→edgeK y i.val j.val=true:=by
   classical
   have hbit (i:Fin 13)(ha:C.Adj z (g i)):y.testBit i.val=true:=by
     have H:=congrArg (fun n:Nat=>n.testBit i.val) hy
     simp only [Nat.testBit_and,support_bit,decide_eq_true ha,Bool.true_and] at H
     exact H
   let f (i:Fin 14):Fin 23:=if hi:i.val<13 then g ⟨i.val,hi⟩ else z
   have fi:Function.Injective f:=by
     intro i j h
     by_cases hi:i.val<13 <;> by_cases hj:j.val<13
     · simp only [f,dif_pos hi,dif_pos hj] at h
       exact Fin.ext (congrArg (fun a:Fin 13=>a.val) (g.injective h))
     · simp only [f,dif_pos hi,dif_neg hj] at h
       exact (hz _ h.symm).elim
     · simp only [f,dif_neg hi,dif_pos hj] at h
       exact (hz _ h).elim
     · apply Fin.ext;have :=i.isLt;have :=j.isLt;omega
   refine ⟨⟨f,fi⟩,?_⟩
   intro i j had
   change C.Adj (f i) (f j) at had
   by_cases hi:i.val<13 <;> by_cases hj:j.val<13
   · have hi':i.val≠13:=by omega
     have hj':j.val≠13:=by omega
     simp only [f,dif_pos hi,dif_pos hj] at had
     have H:baseEdge ⟨i.val,hi⟩ ⟨j.val,hj⟩=true:=(he _ _).mpr had
     have hE (i:Fin 14)(hi:i.val<13):Fin.ofNat 13 i.val=⟨i.val,hi⟩:=by
       apply Fin.ext
       simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
     simpa only [edgeK,if_neg hi',if_neg hj',hE i hi,hE j hj] using H
   · have hi':i.val≠13:=by omega
     have hj':j.val=13:=by have :=j.isLt;omega
     simp only [f,dif_pos hi,dif_neg hj] at had
     simpa [edgeK,hi',hj'] using hbit ⟨i.val,hi⟩ had.symm
   · have hi':i.val=13:=by have :=i.isLt;omega
     have hj':j.val≠13:=by omega
     simp only [f,dif_neg hi,dif_pos hj] at had
     simpa [edgeK,hi',hj'] using hbit ⟨j.val,hj⟩ had
   · simp only [f,dif_neg hi,dif_neg hj] at had
     exact (had.ne rfl).elim
  exact @extend_sound

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_mapValidK :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let decode (n i:Nat):Nat:=n/16^i%16
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let validK (m:Fin 2)(x n:Nat):Bool:=
   let f:=(List.range 12).map (decode n)
   decide f.Nodup && f.all (fun i=>decide (i<14)) &&
   (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
       !edgeK x (decode n i) (decode n j)))
  ∀ (m:Fin 2)(C:SimpleGraph (Fin 23)) (y n:Nat)
 (g:Fin 14↪Fin 23)
 (he:∀ i j:Fin 14,C.Adj (g i) (g j)→edgeK y i.val j.val=true)
 (hf:validK m y n=true), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := by
  intro targetMask targetGraph decode baseEdges baseEdge edgeK validK
  have mapValidK (m:Fin 2)(C:SimpleGraph (Fin 23)) (y n:Nat)
   (g:Fin 14↪Fin 23)
   (he:∀ i j:Fin 14,C.Adj (g i) (g j)→edgeK y i.val j.val=true)
   (hf:validK m y n=true):targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ:=by
    classical
    simp only [validK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨hfn,hfr⟩,hcheck⟩:=hf
    let idx (i:Fin 12):Fin 14 := ⟨decode n i.val,hfr _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)⟩
    have idxInj:Function.Injective idx:=by
      intro i j h
      apply Fin.ext
      have hh:=congrArg Fin.val h
      change decode n i.val=decode n j.val at hh
      have hg:((List.range 12).map (decode n))[i.val]'(by simp) = ((List.range 12).map (decode n))[j.val]'(by simp):=by simpa only [List.getElem_map,List.getElem_range] using hh
      exact hfn.getElem_inj_iff.mp hg
    refine ⟨⟨⟨g ∘ idx,?_⟩,g.injective.comp idxInj⟩⟩
    intro i j hij
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>hij.1 (idxInj (g.injective he)),?_⟩
    intro ha
    have hs' := he _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun e=>hij.1 (Fin.ext e)
    change edgeK y (decode n i.val) (decode n j.val) = true at hs'
    have htb : (targetMask (Fin.castAdd 2 m)).testBit (min i.val j.val*12+max i.val j.val) =false := by simpa using hij.2
    rw [htb,hs'] at hc
    simp [hn'] at hc
  exact @mapValidK

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_pairDisjoint :
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
 (g:Fin 13↪Fin 23)(z w:Fin 23)(had:C.Adj z w), supportMask C g z &&& supportMask C g w=0 := by
  intro bitCode supportMask
  have support_lt : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23), supportMask C g z<8192 := @packed_support_lt
  have support_bit : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13), (supportMask C g z).testBit i.val=decide (C.Adj z (g i)) := @packed_support_bit
  have pairDisjoint (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
   (g:Fin 13↪Fin 23)(z w:Fin 23)(had:C.Adj z w):supportMask C g z &&& supportMask C g w=0:=by
   classical
   apply Nat.eq_of_testBit_eq
   intro i
   rw [Nat.testBit_and]
   by_cases hi:i<13
   · have H (j:Fin 13):¬(C.Adj z (g j)∧C.Adj w (g j)):=by
       rintro ⟨hz,hw⟩
       exact C.isIndepSet_neighborSet_of_triangleFree ht (g j) hz.symm hw.symm had.ne had
     have hz:=support_bit C g z ⟨i,hi⟩
     have hw:=support_bit C g w ⟨i,hi⟩
     change (supportMask C g z).testBit i=_ at hz
     change (supportMask C g w).testBit i=_ at hw
     rw [hz,hw]
     by_cases A:C.Adj z (g ⟨i,hi⟩)
     · have B:¬C.Adj w (g ⟨i,hi⟩):=fun hw=>H _ ⟨A,hw⟩
       rw [decide_eq_true A,decide_eq_false B]
       simp
     · rw [decide_eq_false A]
       simp
   · have H:8192≤2^i:=by change 2^13≤2^i;exact Nat.pow_le_pow_right (by decide) (by omega)
     rw [Nat.testBit_lt_two_pow ((support_lt C g z).trans_le H)]
     simp
  exact @pairDisjoint

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_excludeBase :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let decode (n i:Nat):Nat:=n/16^i%16
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  let allow (x:Nat):Bool:=
   pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
  let residual (m:Fin 2)(x:Nat):Bool:=
   if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let validK (m:Fin 2)(x n:Nat):Bool:=
   let f:=(List.range 12).map (decode n)
   decide f.Nodup && f.all (fun i=>decide (i<14)) &&
   (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
       !edgeK x (decode n i) (decode n j)))
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
 (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
 (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
 (hallow:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→allow (supportMask C g z)=true), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := by
  intro targetMask targetGraph decode baseEdges baseEdge pairMasks countS countIso countGrid allow residual edgeK validK bitCode supportMask
  have support_lt : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23), supportMask C g z<8192 := @packed_support_lt
  have residualMeet : ∀ (m:Fin 2)(x y:Nat)(hx:allow x=true)(hy:allow y=true)
   (hrx:residual m x=true)(hry:residual m y=true), x&&&y≠0 := @packed_residualMeet
  have extend_sound : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)
   (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23)(hz:∀ i:Fin 13,z≠g i)
   (y:Nat)(hy:supportMask C g z &&& y=supportMask C g z), ∃ f:Fin 14↪Fin 23,∀ i j:Fin 14,C.Adj (f i) (f j)→edgeK y i.val j.val=true := @packed_extend_sound
  have mapValidK : ∀ (m:Fin 2)(C:SimpleGraph (Fin 23)) (y n:Nat)
   (g:Fin 14↪Fin 23)
   (he:∀ i j:Fin 14,C.Adj (g i) (g j)→edgeK y i.val j.val=true)
   (hf:validK m y n=true), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := @packed_mapValidK
  have pairDisjoint : ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3)
   (g:Fin 13↪Fin 23)(z w:Fin 23)(had:C.Adj z w), supportMask C g z &&& supportMask C g w=0 := @packed_pairDisjoint
  have excludeBase (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
   (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
   (hallow:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→allow (supportMask C g z)=true):
   targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ:=by
   classical
   by_contra hNo
   let X:Finset (Fin 23):=univ\univ.image g
   have hOut (z:Fin 23)(hz:z∈X):∀ i:Fin 13,z≠g i:=by
     intro i h
     exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
   have hR (z:Fin 23)(hz:z∈X):residual m (supportMask C g z)=true:=by
     rcases hcert m _ (support_lt C g z) (hallow z (hOut z hz)) with h|⟨y,n,hy,hv⟩
     · exact h
     · obtain ⟨f,hf⟩:=extend_sound C g he z (hOut z hz) y hy
       exact (hNo (mapValidK m C y n f hf hv)).elim
   have hXI:C.IsIndepSet (X:Set (Fin 23)):=by
     intro z hz w hw hn had
     exact residualMeet m _ _ (hallow z (hOut z hz)) (hallow w (hOut w hw)) (hR z hz) (hR w hw)
       (pairDisjoint C ht g z w had)
   have hX:X.card=10:=by
     rw [show X=univ\univ.image g by rfl,card_sdiff_of_subset (subset_univ _),card_univ,card_image_of_injective _ g.injective,card_univ]
     decide
   have h:=hα X hXI
   omega
  exact @excludeBase

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_pair_masks_ok :
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3) (g:Fin 13↪Fin 23)
 (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23), pairMasks.all (fun r=>decide (supportMask C g z &&& r≠r))=true := by
  intro baseEdges baseEdge pairMasks bitCode supportMask
  have support_bit : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13), (supportMask C g z).testBit i.val=decide (C.Adj z (g i)) := @packed_support_bit
  have pair_masks_ok (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3) (g:Fin 13↪Fin 23)
   (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23):
   pairMasks.all (fun r=>decide (supportMask C g z &&& r≠r))=true:=by
   have bad (i j:Fin 13)(r:Nat)(hE:baseEdge i j=true)(hi:r.testBit i.val=true)(hj:r.testBit j.val=true):supportMask C g z &&& r≠r:=by
     intro h
     have H:=congrArg (fun n:Nat=>n.testBit i.val) h
     have H':=congrArg (fun n:Nat=>n.testBit j.val) h
     simp only [Nat.testBit_and,hi,hj,Bool.and_true,support_bit,decide_eq_true_eq] at H H'
     have ha: C.Adj (g i) (g j):=(he _ _).mp hE
     exact C.isIndepSet_neighborSet_of_triangleFree ht z H H' ha.ne ha
   simp only [pairMasks,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq]
   exact ⟨bad 0 9 513 (by decide) (by decide) (by decide),
    bad 0 11 2049 (by decide) (by decide) (by decide),
    bad 1 9 514 (by decide) (by decide) (by decide),
    bad 1 12 4098 (by decide) (by decide) (by decide),
    bad 2 10 1028 (by decide) (by decide) (by decide),
    bad 2 11 2052 (by decide) (by decide) (by decide),
    bad 3 10 1032 (by decide) (by decide) (by decide),
    bad 3 12 4104 (by decide) (by decide) (by decide),
    bad 9 10 1536 (by decide) (by decide) (by decide),
    bad 11 12 6144 (by decide) (by decide) (by decide),True.intro⟩
  exact @pair_masks_ok

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_support_count :
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23), countS (supportMask C g z)=((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card := by
  intro countS bitCode supportMask
  have support_bit : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23)(i:Fin 13), (supportMask C g z).testBit i.val=decide (C.Adj z (g i)) := @packed_support_bit
  have support_count (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):
   countS (supportMask C g z)=((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card:=by
   classical
   let j (i:Fin 9):Fin 23:=g (Fin.castAdd 4 i)
   have hinj:Function.Injective j:=g.injective.comp (Fin.castAdd_injective 9 4)
   unfold countS
   rw [show List.range 9=(List.finRange 9).map Fin.val from by decide,List.filter_map,List.length_map]
   have hF:(fun i:Fin 9=>(supportMask C g z).testBit i.val)=(fun i:Fin 9=>decide (C.Adj z (j i))):=by
     funext i
     exact support_bit C g z (Fin.castAdd 4 i)
   change (List.filter (fun i:Fin 9=>(supportMask C g z).testBit i.val) (List.finRange 9)).length = _
   rw [hF]
   let U:Finset (Fin 9):=univ.filter (fun i=>C.Adj z (j i))
   have hN:(List.finRange 9 |>.filter (fun i=>decide (C.Adj z (j i)))).Nodup:=(List.nodup_finRange _).filter _
   have hL:((List.finRange 9 |>.filter (fun i=>decide (C.Adj z (j i)))).toFinset)=U:=by
     ext i
     simp [U,List.mem_filter]
   rw [←List.toFinset_card_of_nodup hN,hL]
   have hE:((univ.image j).filter (C.Adj z))=U.image j:=by
     ext v
     constructor
     · intro hv
       obtain ⟨hS,hz⟩:=mem_filter.mp hv
       obtain ⟨i,_,rfl⟩:=mem_image.mp hS
       exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
     · intro hv
       obtain ⟨i,hi,rfl⟩:=mem_image.mp hv
       exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
   change U.card=((univ.image j).filter (C.Adj z)).card
   rw [hE,card_image_of_injective _ hinj]
  exact @support_count

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_excludeSupplied :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let decode (n i:Nat):Nat:=n/16^i%16
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  let allow (x:Nat):Bool:=
   pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
  let residual (m:Fin 2)(x:Nat):Bool:=
   if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let validK (m:Fin 2)(x n:Nat):Bool:=
   let f:=(List.range 12).map (decode n)
   decide f.Nodup && f.all (fun i=>decide (i<14)) &&
   (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
       !edgeK x (decode n i) (decode n j)))
  ∀ (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
 (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
 (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
 (hh:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→
  4≤((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := by
  intro targetMask targetGraph decode baseEdges baseEdge pairMasks countS countIso countGrid allow residual edgeK validK
  let bitCode (p:Nat→Bool)(n:Nat):Nat :=
   Nat.rec 0 (fun k z=>2^k*(if p k then 1 else 0)+z) n
  let supportMask (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23):Nat:=
   bitCode (fun i=>if h:i<13 then decide (C.Adj z (g ⟨i,h⟩)) else false) 13
  have excludeBase : ∀ (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
   (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
   (hallow:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→allow (supportMask C g z)=true), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := @packed_excludeBase
  have pair_masks_ok : ∀ (C:SimpleGraph (Fin 23)) (ht:C.CliqueFree 3) (g:Fin 13↪Fin 23)
   (he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) (z:Fin 23), pairMasks.all (fun r=>decide (supportMask C g z &&& r≠r))=true := @packed_pair_masks_ok
  have support_count : ∀ (C:SimpleGraph (Fin 23))(g:Fin 13↪Fin 23)(z:Fin 23), countS (supportMask C g z)=((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card := @packed_support_count
  have excludeSupplied (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
   (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
   (hh:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→
    4≤((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card):
   targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ:=by
   apply excludeBase hcert m C ht hα g he
   intro z hz
   unfold allow
   simp only [Bool.and_eq_true]
   exact ⟨pair_masks_ok C ht g he z,decide_eq_true (by rw [support_count];exact hh z hz)⟩
  exact @excludeSupplied

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem packed_exclude_four :
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let decode (n i:Nat):Nat:=n/16^i%16
  let support (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(u:Fin 23):Finset (Fin 23):=S.filter (C.Adj u)
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  let allow (x:Nat):Bool:=
   pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
  let residual (m:Fin 2)(x:Nat):Bool:=
   if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let validK (m:Fin 2)(x n:Nat):Bool:=
   let f:=(List.range 12).map (decode n)
   decide f.Nodup && f.all (fun i=>decide (i<14)) &&
   (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
       !edgeK x (decode n i) (decode n j)))
  ∀ (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
 (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
 (S:Finset (Fin 23))(hS:S.card=9)(hi:C.IsIndepSet (S:Set (Fin 23)))
 (L T:Finset (Fin 23))
 (hL:L=(univ\S).filter (fun u=>(support C S u).card≤2))
 (hT:T=(univ\S).filter (fun u=>(support C S u).card=3))
 (hLc:L.card=4)(hSum:L.card+T.card≤4)
 (hmix:∀ y:Fin 3↪Fin 23,y 0∈L→y 1∈L→y 2∈L∪T→
   ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (y i) (y j)∧
   (support C S (y i)∩support C S (y k)).Nonempty ∧
   (support C S (y j)∩support C S (y k)).Nonempty)
 (hfour:∀ x:Fin 4↪Fin 23,(∀ i:Fin 4,i.val<3→x i∈L)→x 3∈L∪T→
   ∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := by
  intro targetMask targetGraph decode support baseEdges baseEdge pairMasks countS countIso countGrid allow residual edgeK validK
  have matching_grid : ∀ (C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (S:Finset (Fin 23))(x:Fin 4↪Fin 23)
   (hL:∀ i:Fin 4,(support C S (x i)).card≤2)
   (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
   (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
   (hmix:∀ y:Fin 3↪Fin 23,(∀ i:Fin 3,∃ j:Fin 4,y i=x j)→
     ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (y i) (y j)∧
     (support C S (y i)∩support C S (y k)).Nonempty ∧
     (support C S (y j)∩support C S (y k)).Nonempty), ∃ a b c d:Fin 23,
     a∈S ∧ b∈S ∧ c∈S ∧ d∈S ∧
     a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
     support C S (x 0)={a,b} ∧ support C S (x 1)={c,d} ∧
     support C S (x 2)={a,c} ∧ support C S (x 3)={b,d} := @packed_matching_grid
  have normalize_grid : ∀ (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(hS:S.card=9)
   (hi:C.IsIndepSet (S:Set (Fin 23)))(x:Fin 4↪Fin 23)(hx:∀ i,x i∉S)
   (h01:C.Adj (x 0) (x 1))(h23:C.Adj (x 2) (x 3))
   (hcross:∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (x i) (x j))
   (a b c d:Fin 23)(ha:a∈S)(hb:b∈S)(hc:c∈S)(hd:d∈S)
   (hab:a≠b)(hac:a≠c)(had:a≠d)(hbc:b≠c)(hbd:b≠d)(hcd:c≠d)
   (h0:support C S (x 0)={a,b})(h1:support C S (x 1)={c,d})
   (h2:support C S (x 2)={a,c})(h3:support C S (x 3)={b,d}), ∃ g:Fin 13↪Fin 23,
     (∀ i j,baseEdge i j=true↔C.Adj (g i) (g j)) ∧
     (univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))=S) ∧
     (∀ i:Fin 4,g (Fin.natAdd 9 i)=x i) := @packed_normalize_grid
  have order_matching : ∀ (C:SimpleGraph (Fin 23))(x:Fin 4↪Fin 23)
   (h:∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1), ∃ y:Fin 4↪Fin 23,(∀ i,∃ j:Fin 4,y i=x j) ∧
   C.Adj (y 0) (y 1) ∧ C.Adj (y 2) (y 3) ∧
   (∀ i j:Fin 4,i.val<2→2≤j.val→¬C.Adj (y i) (y j)) := @packed_order_matching
  have excludeSupplied : ∀ (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
   (g:Fin 13↪Fin 23)(he:∀ i j,baseEdge i j=true↔C.Adj (g i) (g j))
   (hh:∀ z:Fin 23,(∀ i:Fin 13,z≠g i)→
    4≤((univ.image (fun i:Fin 9=>g (Fin.castAdd 4 i))).filter (C.Adj z)).card), targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ := @packed_excludeSupplied
  have exclude_four (hcert:(∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true → residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true)) (m:Fin 2)(C:SimpleGraph (Fin 23))(ht:C.CliqueFree 3)
   (hα:∀ S:Finset (Fin 23),C.IsIndepSet (S:Set (Fin 23))→S.card≤9)
   (S:Finset (Fin 23))(hS:S.card=9)(hi:C.IsIndepSet (S:Set (Fin 23)))
   (L T:Finset (Fin 23))
   (hL:L=(univ\S).filter (fun u=>(support C S u).card≤2))
   (hT:T=(univ\S).filter (fun u=>(support C S u).card=3))
   (hLc:L.card=4)(hSum:L.card+T.card≤4)
   (hmix:∀ y:Fin 3↪Fin 23,y 0∈L→y 1∈L→y 2∈L∪T→
     ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (y i) (y j)∧
     (support C S (y i)∩support C S (y k)).Nonempty ∧
     (support C S (y j)∩support C S (y k)).Nonempty)
   (hfour:∀ x:Fin 4↪Fin 23,(∀ i:Fin 4,i.val<3→x i∈L)→x 3∈L∪T→
     ∀ i:Fin 4,((univ:Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1):
   targetGraph (Fin.castAdd 2 m) ⊑ Cᶜ:=by
   classical
   let e:Fin 4≃L:=Fintype.equivOfCardEq (by simp [hLc])
   let x:Fin 4↪Fin 23:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
   have hx (i:Fin 4):x i∈L:=(e i).property
   have hxd:=hfour x (fun i _=>hx i) (mem_union_left _ (hx 3))
   obtain ⟨y,hy,h01,h23,hcross⟩:=order_matching C x hxd
   have hyL (i:Fin 4):y i∈L:=by
     obtain ⟨j,hj⟩:=hy i
     exact hj.symm ▸ hx j
   have hyS (i:Fin 4):y i∉S:=(mem_sdiff.mp (mem_filter.mp (hL ▸ hyL i)).1).2
   have hyD (i:Fin 4):(support C S (y i)).card≤2:=by
     have hh:=hyL i
     rw [hL] at hh
     exact (mem_filter.mp hh).2
   have hm (z:Fin 3↪Fin 23)(hz:∀ i:Fin 3,∃ j:Fin 4,z i=y j):
       ∃ i j k:Fin 3,i≠j∧i≠k∧j≠k∧C.Adj (z i) (z j)∧
         (support C S (z i)∩support C S (z k)).Nonempty ∧
         (support C S (z j)∩support C S (z k)).Nonempty:=by
     have hzL (i:Fin 3):z i∈L:=by
       obtain ⟨j,hj⟩:=hz i
       exact hj.symm ▸ hyL j
     exact hmix z (hzL 0) (hzL 1) (mem_union_left _ (hzL 2))
   obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,h0,h1,h2,h3⟩:=
     matching_grid C ht S y hyD h01 h23 hcross hm
   obtain ⟨g,hE,hGS,hGy⟩:=normalize_grid C S hS hi y hyS h01 h23 hcross
     a b c d ha hb hc hd hab hac had hbc hbd hcd h0 h1 h2 h3
   have hYimg:univ.image y=L:=by
     apply eq_of_subset_of_card_le
     · intro v hv
       obtain ⟨i,_,rfl⟩:=mem_image.mp hv
       exact hyL i
     · simp [card_image_of_injective _ y.injective,hLc]
   have hTc:T.card=0:=by omega
   apply excludeSupplied hcert m C ht hα g hE
   intro z hz
   rw [hGS]
   change 4≤(support C S z).card
   have hzS:z∉S:=by
     intro hzS
     rw [←hGS] at hzS
     obtain ⟨i,_,he⟩:=mem_image.mp hzS
     exact hz (Fin.castAdd 4 i) he.symm
   have hzL:z∉L:=by
     intro hzL
     rw [←hYimg] at hzL
     obtain ⟨i,_,he⟩:=mem_image.mp hzL
     exact hz (Fin.natAdd 9 i) ((hGy i).trans he).symm
   have hzT:z∉T:=by simp [card_eq_zero.mp hTc]
   by_contra! h
   by_cases h':(support C S z).card≤2
   · exact hzL (hL.symm ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzS⟩,h'⟩)
   · have h3:(support C S z).card=3:=by omega
     exact hzT (hT.symm ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzS⟩,h3⟩)
  exact @exclude_four
def H1 : Prop :=
  ∀ m : Fin 4, m.val<2 → ∀ C : SimpleGraph (Fin 23),
    let A (S : Finset (Fin 23)) (u : Fin 23) := S.filter (C.Adj u)
    let L (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card ≤ 2)
    let T (S : Finset (Fin 23)) := (univ \ S).filter (fun u => (A S u).card = 3)
    let I (S : Finset (Fin 23)) := S.card = 9 ∧ C.IsIndepSet (S : Set (Fin 23))
    C.CliqueFree 3 → (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    (∃ S, I S ∧ (L S).card ≥ 3) →
    (∀ S, I S → (L S).card ≤ 3 ∧ (2 ≤ (L S).card → (L S).card+(T S).card ≤ 4)) →
    (∀ S, I S → ∀ u ∈ S, ((T S).filter (C.Adj u)).card ≤ (if m.val=0 then 2 else 4)) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, x 0 ∈ L S → x 1 ∈ L S → x 2 ∈ L S ∪ T S →
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ C.Adj (x i) (x j) ∧
        (A S (x i) ∩ A S (x k)).Nonempty ∧ (A S (x j) ∩ A S (x k)).Nonempty) →
    (∀ S, I S → ∀ x : Fin 3 ↪ Fin 23, (∀ i,x i∈T S) → ∀ u∈S,
      (∀ i,C.Adj (x i) u) → m.val=1 ∧
      ((∀ i, A S (x i)=A S (x 0)) ∨ (∀ i j,i≠j → A S (x i) ∩ A S (x j) = {u}))) →
    (∀ S, I S → ∀ x : Fin 4 ↪ Fin 23, (∀ i : Fin 4,i.val<3 → x i∈L S) → x 3∈L S∪T S →
      ∀ i : Fin 4, ((univ : Finset (Fin 4)).filter (fun j=>C.Adj (x i) (x j))).card=1) →
    (fun m : Fin 4 =>({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ


-- H2 is the independent finite certificate for the thirteen-vertex normalized base.
def H2 : Prop :=
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let decode (n i:Nat):Nat:=n/16^i%16
  let baseEdges : List (Nat×Nat):=[(0,9),(0,11),(1,9),(1,12),(2,10),(2,11),(3,10),(3,12),(9,10),(11,12)]
  let baseEdge (i j:Fin 13):Bool:=decide ((min i.val j.val,max i.val j.val)∈baseEdges)
  let pairMasks:List Nat:=[513,2049,514,4098,1028,2052,1032,4104,1536,6144]
  let countS (x:Nat):Nat:=((List.range 9).filter (fun i=>x.testBit i)).length
  let countIso (x:Nat):Nat:=((List.range' 4 5).filter (fun i=>x.testBit i)).length
  let countGrid (x:Nat):Nat:=((List.range 4).filter (fun i=>x.testBit i)).length
  let allow (x:Nat):Bool:=
   pairMasks.all (fun r=>decide (x &&& r≠r)) && decide (4≤countS x)
  let residual (m:Fin 2)(x:Nat):Bool:=
   if m=0 then decide (5≤countS x) else decide (2≤countIso x) && (decide (5≤countS x) || decide (countGrid x=0))
  let edgeK (x i j:Nat):Bool:=
   if i=13 then if j=13 then false else x.testBit j
   else if j=13 then x.testBit i else baseEdge (Fin.ofNat 13 i) (Fin.ofNat 13 j)
  let validK (m:Fin 2)(x n:Nat):Bool:=
   let f:=(List.range 12).map (decode n)
   decide f.Nodup && f.all (fun i=>decide (i<14)) &&
   (List.range 12).all (fun i=>(List.range 12).all (fun j=>
       !(decide (i≠j) && !(targetMask (Fin.castAdd 2 m)).testBit (min i j*12+max i j)) ||
       !edgeK x (decode n i) (decode n j)))
  ∀ (m:Fin 2) (x:Nat),x<8192 → allow x=true →
    residual m x=true ∨ ∃ y n:Nat,x&&&y=x ∧ validK m y n=true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  let targetMask (m : Fin 4) : Nat := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
  let targetGraph (m : Fin 4) : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (targetMask m).testBit ((min i j).val*12+(max i j).val) = false,
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
      loopless := ⟨by simp⟩ }
  let support (C:SimpleGraph (Fin 23))(S:Finset (Fin 23))(u:Fin 23):Finset (Fin 23):=S.filter (C.Adj u)
  classical
  intro h1 h2 m hm C A L T I ht hα hex hbound hloc hmix hcommon hfour
  change targetGraph m ⊑ Cᶜ
  by_cases hsmall:∀ S:Finset (Fin 23), I S→(L S).card≤3
  · exact h1 m hm C ht hα hex (fun S hS=>⟨hsmall S hS,(hbound S hS).2⟩) hloc hmix hcommon hfour
  · push Not at hsmall
    obtain ⟨S,hI,hgt⟩:=hsmall
    have hLc:(L S).card=4:=by have h:=(hbound S hI).1;omega
    have hsum: (L S).card+(T S).card≤4:=(hbound S hI).2 (by omega)
    let k:Fin 2:=⟨m.val,hm⟩
    have hk:Fin.castAdd 2 k=m:=Fin.ext rfl
    rw [←hk]
    exact packed_exclude_four h2 k C ht hα S hI.1 hI.2 (L S) (T S)
      rfl rfl hLc hsum (hmix S hI) (hfour S hI)
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
