import OMAReductions.R_ComplexityTheory_P_ne_NP_R13
import Mathlib

-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (Apache-2.0, @NotoriousPyro)

-- Credit: @bigdegenenergy

/-!
# Testing whether the first component is empty is polynomial-time

The input `(x, w)` is encoded as `delimit (bitEncode x) ++ bitEncode w`. Its first bit is `false`
when `x = []` (because `delimit [] = [false]`) and `true` otherwise. A two-stack machine (input
stack `false`, output stack `true`) pops the first bit `b`, pushes `!b`, then pops the rest of the
input and halts on the empty stack in the initial state `none`. It takes `|input| + 1` steps.
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R13_H2

open Turing BitstringEncoding

abbrev G : Bool → Type := fun _ => Bool

def prog : Fin 2 → TM2.Stmt G (Fin 2) (Option Bool)
  | 0 => .pop false (fun _ o => o) (.push true (fun v => !(v.getD false)) (.goto fun _ => 1))
  | 1 => .pop false (fun _ o => o) (.branch (fun v => v.isSome) (.goto fun _ => 1) .halt)

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := G
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m := prog

/-- Stacks: `a` is the input stack (`false`), `b` the output stack (`true`). -/
def stks (a b : List Bool) : ∀ k : Bool, List (G k) := fun k => cond k b a

def cfg (l : Option (Fin 2)) (v : Option Bool) (a b : List Bool) : TM2.Cfg G (Fin 2) (Option Bool) :=
  ⟨l, v, stks a b⟩

theorem upd_in (a b a' : List Bool) : Function.update (stks a b) false a' = stks a' b := by
  funext k; cases k <;> rfl

theorem upd_out (a b b' : List Bool) : Function.update (stks a b) true b' = stks a b' := by
  funext k; cases k <;> rfl

abbrev stp := TM2.step prog

theorem adv {c d : TM2.Cfg G (Fin 2) (Option Bool)} (h : stp c = some d) (n : ℕ) :
    (flip bind stp)^[n + 1] (some c) = (flip bind stp)^[n] (some d) := by
  rw [Function.iterate_succ_apply]
  exact congrArg _ h

theorem adv1 {c d : TM2.Cfg G (Fin 2) (Option Bool)} (h : stp c = some d) :
    (flip bind stp)^[1] (some c) = some d := by
  rw [Function.iterate_succ_apply]
  exact h

theorem s0 (v : Option Bool) (b : Bool) (r out : List Bool) :
    stp (cfg (some 0) v (b :: r) out) = some (cfg (some 1) (some b) r ((!b) :: out)) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in, upd_out]
  rfl

theorem s1_cons (v : Option Bool) (c : Bool) (r out : List Bool) :
    stp (cfg (some 1) v (c :: r) out) = some (cfg (some 1) (some c) r out) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem s1_nil (v : Option Bool) (out : List Bool) :
    stp (cfg (some 1) v [] out) = some (cfg none none [] out) := by
  simp only [stp, cfg, TM2.step, prog, TM2.stepAux, stks, cond, upd_in]
  rfl

theorem drain (r out : List Bool) (v : Option Bool) :
    (flip bind stp)^[r.length + 1] (some (cfg (some 1) v r out)) = some (cfg none none [] out) := by
  induction r generalizing v with
  | nil => exact adv1 (s1_nil v out)
  | cons c r ih =>
    rw [List.length_cons, adv (s1_cons _ _ _ _)]
    exact ih _

theorem enc_cons (c : Bool) (l : List Bool) :
    bitEncode (c :: l) = true :: c :: false :: bitEncode l := rfl

theorem enc_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [enc_cons]; simp only [List.length_cons, ih]; ring

theorem head_split (x rest : List Bool) :
    delimit (bitEncode x) ++ rest = (!x.isEmpty) :: (delimit (bitEncode x) ++ rest).tail := by
  cases x <;> rfl

end OMA.P_ComplexityTheory_P_ne_NP_R13_H2

open OMA.P_ComplexityTheory_P_ne_NP_R13_H2 BitstringEncoding in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13.H2 := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := ?_ }⟩
  rintro ⟨x, w⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)) =
      delimit (bitEncode x) ++ bitEncode w := by
    simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    rfl
  have hlen : ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length =
      2 * (3 * x.length) + 1 + 3 * w.length := by
    change (delimit (bitEncode x) ++ bitEncode w).length = _
    rw [List.length_append, length_delimit, enc_len, enc_len]
  have hstart : Turing.initList machine (List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))) =
      cfg (some 0) none ((!x.isEmpty) :: (delimit (bitEncode x) ++ bitEncode w).tail) [] := by
    simp only [Turing.initList, cfg]
    congr 1
    funext k
    cases k
    · exact hin.trans (head_split x (bitEncode w))
    · rfl
  have hhalt : ∀ s : List Bool, Turing.haltList machine s = cfg none none [] s := by
    intro s
    simp only [Turing.haltList, cfg]
    congr 1
    funext k
    cases k <;> rfl
  have htl : (delimit (bitEncode x) ++ bitEncode w).tail.length + 1 =
      2 * (3 * x.length) + 1 + 3 * w.length := by
    rw [List.length_tail, List.length_append, length_delimit, enc_len, enc_len]
    omega
  refine ⟨⟨(delimit (bitEncode x) ++ bitEncode w).tail.length + 1 + 1, ?_⟩, ?_⟩
  · change (flip bind stp)^[(delimit (bitEncode x) ++ bitEncode w).tail.length + 1 + 1]
        (some (Turing.initList machine (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))))) =
        some (Turing.haltList machine
          (List.map (Equiv.refl Bool).invFun [x.isEmpty]))
    rw [hstart, adv (s0 _ _ _ _), drain, Bool.not_not]
    exact congrArg some (hhalt [x.isEmpty]).symm
  · change (delimit (bitEncode x) ++ bitEncode w).tail.length + 1 + 1 ≤
        Polynomial.eval _ (Polynomial.X + 1)
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hlen]
    omega
