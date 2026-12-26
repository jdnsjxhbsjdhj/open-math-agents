import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Sum the eight local marked-fiber size cases over the occupied values. The argument is abstract finite counting and does not require any geometric properties of the values. -/
open Finset
open scoped Classical BigOperators
namespace E654MarkedChild

theorem smallFiberBudget (a b:Nat)(ha:a≤3)(hb:b≤2)(hab:b≤a):a*a+3*b≤5*a:=by
  interval_cases a <;> omega

/-- Abstract finite-fiber form; the range need not be finite or ordered. -/
theorem markedFiberBudget {α β:Type*} [Fintype α] (f:α→β) (L:Finset α)
    (ha:∀ r:β,((univ:Finset α).filter (fun j=>f j=r)).card≤3)
    (hb:∀ r:β,(L.filter (fun j=>f j=r)).card≤2):
    (∑ j:α,∑ k:α,if f j=f k then (1:Nat) else 0)+3*L.card≤5*Fintype.card α:=by
  classical
  let R:Finset β:=univ.image f
  let a(r:β):Nat:=((univ:Finset α).filter (fun j=>f j=r)).card
  let b(r:β):Nat:=(L.filter (fun j=>f j=r)).card
  have hR (i:α):f i∈R:=mem_image_of_mem f (mem_univ i)
  have hsumA:(∑ r∈R,a r)=Fintype.card α:=by
    have H:=sum_card_fiberwise_eq_card_filter (univ:Finset α) R f
    simpa only [a,Finset.filter_eq_self.mpr (fun i _=>hR i),card_univ] using H
  have hsumB:(∑ r∈R,b r)=L.card:=by
    have H:=sum_card_fiberwise_eq_card_filter L R f
    simpa only [b,Finset.filter_eq_self.mpr (fun i _=>hR i)] using H
  have hpairs:(∑ j:α,∑ k:α,if f j=f k then (1:Nat) else 0)=∑ r∈R,a r*a r:=by
    calc
      _=∑ j:α,a (f j):=by
        apply sum_congr rfl
        intro j _
        simp [a,Finset.sum_boole,eq_comm]
      _=∑ r∈R,∑ j∈(univ:Finset α).filter (fun j=>f j=r),a r:=
        (Finset.sum_fiberwise_of_maps_to' (s:=univ) (t:=R) (g:=f) (fun i _=>hR i) a).symm
      _=∑ r∈R,a r*a r:=by
        apply sum_congr rfl
        intro r _
        rw [Finset.sum_const_nat (fun _ _=>rfl)]
  have hlocal (r:β):a r*a r+3*b r≤5*a r:=by
    apply smallFiberBudget (a r) (b r) (ha r) (hb r)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have H: (∑ r∈R,(a r*a r+3*b r))≤∑ r∈R,5*a r:=sum_le_sum (fun r _=>hlocal r)
  rw [sum_add_distrib,←mul_sum,←mul_sum,hsumA,hsumB,←hpairs] at H
  exact H
end E654MarkedChild

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n f L ha hb
  simpa using E654MarkedChild.markedFiberBudget f L ha hb
