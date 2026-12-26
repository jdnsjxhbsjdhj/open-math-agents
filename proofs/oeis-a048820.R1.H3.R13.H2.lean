import OMAReductions.R_oeis_a048820_R1_H3_R13

/-! The first 4096 discarded halves pass the one-generation exclusion test. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance

def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))

@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl


end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
def checkInitial : ℕ→Registers→Bool
  | 0,_=>true
  | n+1,v=>extinct 1 (other v) && checkInitial n (next v)
private theorem advance_good (n:ℕ) (v:Registers) (h:checkInitial n v=true) (i:ℕ) (early:i<n) :
    extinct 1 (other ((next^[i]) v))=true:=by
  induction n generalizing i v with
  | zero=>omega
  | succ n ih=>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp h
    cases i with
    | zero=>exact first
    | succ i=>rw [Function.iterate_succ_apply];exact ih _ rest i (by omega)

private theorem iterate_registers (n:ℕ):registers n=(next^[n]) start:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change next (registers n)=_;rw [ih,Function.iterate_succ_apply']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem initial : checkInitial 4096 start=true:=by decide +kernel

theorem seed_extinctions : OMA.R_oeis_a048820_R1_H3_R13.H2:=by
  change ∀ n:ℕ,n<4096 → extinct 1 (other (registers n))=true
  intro n early
  rw [iterate_registers];exact advance_good _ _ initial n early
end MinkowskiSeparation.Bisection
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R13.H2:=MinkowskiSeparation.Bisection.seed_extinctions
