import OMAStatements.S_b2_clopen_01104
import Mathlib
/- Rolling-die cycles with top-face return, b2-clopen-01104.
Statement by @sbkoth. This version adapts and modifies source from
Luka Uljaj, https://github.com/luljaj/rolling-die-np (tiles and machines)
and Nobody, https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle
(cycle construction), both Apache-2.0. Here an adjacent-wire program
implements the NP verifier by means of color transfers on strips.
SPDX-License-Identifier: Apache-2.0 -/
/-
Proof guide

* Sweep.compiled turns a polynomial-time verifier and its possible witnesses
  into a sequence of adjacent Boolean operations. Each input specifies a
  program, and the nondeterministic instructions supply the witness.
* Circuit.prepare implements the operations on matchings, adds the end
  tests and pads the diagram to constant width. Loom.raw and PS.compiled
  use a binary coloring count to detect one connected component.
* Direct.source combines these results to obtain a row layout.
* DirectTM implements a word-expression language on the required TM2.
  CheckWord.membership proves membership in NP. Cost.fast proves the time
  bound for printing the whole board with its two binary length fields.
* PS.read_cycle allows a possible orientation disagreement at the starting
  cell. PS.read_plate recovers each tile even with this one exception.
  PS.built verifies the converse construction. PS.pile_color relates global
  connectivity to the boundary colors of the tiles.
* PS.printed_iff and Direct.readBoard finish the reduction to the precise
  encoded language in the statement.
-/


section

/- Finite sweep characterization of arbitrary polynomial-time NP verifiers.
The machine is the one from the statement. Each row contains its control and
one horizontal slice of all its stacks. A single TM2 transition depends only
on a fixed-radius window and on the top of each stack, so each update can
be computed by a fixed finite transducer. Discarding r cells per row avoids
any extra space bound. This proves a characterization of the source problem.
Statement by @sbkoth. Uses the monotonicity and time-bound induction
from the rolling-die verifier bridge. SPDX-License-Identifier: Apache-2.0
-/
open Turing OMA.S_b2_clopen_01104
namespace Sweep
noncomputable section
variable (m : FinTM2)
abbrev St := ∀k, List (m.Γ k)
abbrev C := TM2.Cfg m.Γ m.Λ m.σ
abbrev P := TM2.Stmt m.Γ m.Λ m.σ
abbrev A := ∀k, Option (m.Γ k)
abbrev Q := Option m.Λ × m.σ
def near (r i j a b : ℕ) : Prop :=
  (a = b ∧ a ≤ r) ∨ (i + b = j + a ∧ a ≤ i + r ∧ i ≤ a + r)
def agree {m : FinTM2} (s t : ∀k, List (m.Γ k)) (r i j : ℕ) : Prop :=
  min r i = min r j ∧ ∀ k a b, near r i j a b → (s k)[a]? = (t k)[b]?
variable {m} {s t : St m} {r r' i j : ℕ}
theorem agree.mono (h : agree (m:=m) s t r i j) (le : r' ≤ r) :
    agree (m:=m) s t r' i j := by
  obtain ⟨hm,e⟩ := h
  refine ⟨by omega,fun k a b h => e k a b ?_⟩
  unfold near at *
  omega
theorem agree.top (h : agree (m:=m) s t r i j) (k) : (s k).head? = (t k).head? := by
  simpa only [List.head?_eq_getElem?] using h.2 k 0 0 (.inl ⟨rfl,Nat.zero_le _⟩)
theorem agree.push (h : agree (m:=m) s t (r+1) i j) (k) (g : m.Γ k) :
    agree (m:=m) (Function.update s k (g::s k)) (Function.update t k (g::t k)) r i j := by
  have sub := h.mono (Nat.le_succ _)
  refine ⟨sub.1,?_⟩
  intro l a b hab
  by_cases z : l = k
  · subst l
    simp only [Function.update_self]
    have hm := h.1
    unfold near at hab
    cases a <;> cases b
    · rfl
    · omega
    · omega
    · simp only [List.getElem?_cons_succ]
      apply h.2
      unfold near
      omega
  · rw [Function.update_of_ne z,Function.update_of_ne z]
    exact sub.2 _ _ _ hab
theorem agree.pop (h : agree (m:=m) s t (r+1) i j) (k) :
    agree (m:=m) (Function.update s k (s k).tail) (Function.update t k (t k).tail) r i j := by
  have sub := h.mono (Nat.le_succ _)
  refine ⟨sub.1,?_⟩
  intro l a b hab
  by_cases z : l = k
  · subst l
    simp only [Function.update_self,List.getElem?_tail]
    apply h.2
    unfold near at *
    omega
  · rw [Function.update_of_ne z,Function.update_of_ne z]
    exact sub.2 _ _ _ hab
variable (m)
def d : P m → ℕ
  | .push _ _ p | .pop _ _ p => d p + 1
  | .peek _ _ p | .load _ p => d p
  | .branch _ p q => d p + d q
  | .goto _ | .halt => 0
def eqC (x y : C m) (i j : ℕ) : Prop :=
  (x.l,x.var) = (y.l,y.var) ∧ ∀k, (x.stk k)[i]? = (y.stk k)[j]?
theorem dep (p : P m) (v : m.σ) (s t : St m) (h : agree (m:=m) s t (d m p) i j) :
    eqC m (TM2.stepAux p v s) (TM2.stepAux p v t) i j := by
  induction p generalizing v s t with
  | push k f p ih => exact ih v _ _ (h.push k (f v))
  | pop k f p ih =>
    simp only [TM2.stepAux,h.top k]
    exact ih _ _ _ (h.pop k)
  | peek k f p ih =>
    simp only [TM2.stepAux,h.top k]
    exact ih _ _ _ h
  | load a p ih => exact ih _ _ _ h
  | branch f p q hp hq =>
    cases hv : f v
    · simp only [TM2.stepAux,hv,cond_false]
      exact hq _ _ _ (h.mono (Nat.le_add_left ..))
    · simp only [TM2.stepAux,hv,cond_true]
      exact hp _ _ _ (h.mono (Nat.le_add_right ..))
  | goto | halt =>
    exact ⟨rfl, fun k => h.2 k i j (.inr ⟨Nat.add_comm ..,Nat.le_add_right ..,Nat.le_add_right ..⟩)⟩
def rad :=
  letI := m.ΛFin
  ∑ l : m.Λ, d m (m.m l)
def nxt (x : C m) : C m := (TM2.step m.m x).getD x
def head (x : C m) : Q m := (x.l,x.var)
def read (x : C m) (i : ℕ) : A m := fun k => (x.stk k)[i]?
theorem localStep (x y : C m) (hh : head m x = head m y)
    (h : agree (m:=m) x.stk y.stk (rad m) i j) : eqC m (nxt m x) (nxt m y) i j := by
  rcases x with ⟨l,v,s⟩
  rcases y with ⟨l',v',t⟩
  simp only [head,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩
  cases l with
  | none =>
    exact ⟨rfl, fun k => h.2 k i j (.inr ⟨Nat.add_comm ..,Nat.le_add_right ..,Nat.le_add_right ..⟩)⟩
  | some l =>
    let _ := m.ΛFin
    have le : d m (m.m l) ≤ rad m :=
      Finset.single_le_sum (f:=fun l => d m (m.m l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    exact dep m _ _ _ _ (h.mono le)
end
end Sweep
open Turing OMA.S_b2_clopen_01104
namespace Sweep
noncomputable section
abbrev View (α : Type) (r : ℕ) := Fin (r+1) × (Fin (r+1) → α) × (Fin (r+r+1) → α)
def look {α : Type} (r : ℕ) (w : ℕ → α) (i : ℕ) : View α r :=
  (⟨min r i,by omega⟩, fun j => w j, fun j => w (i + j - r))
def next {α : Type} (r : ℕ) (f : View α r → α) (blank : α) (l : List α) : List α :=
  List.ofFn fun i : Fin (l.length - r) => f (look r (fun j => l[j]?.getD blank) i)
theorem look_eq {α : Type} (r i : ℕ) {n : ℕ} (w : ℕ → α) (d : α) (hi : i+r < n) :
    look r (fun j => (List.ofFn fun k : Fin n => w k)[j]?.getD d) i = look r w i := by
  have e (j : ℕ) (h : j < n) : (List.ofFn fun k : Fin n => w k)[j]?.getD d = w j := by
    rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn]
    rfl
  refine congrArg (Prod.mk _) (Prod.ext ?_ ?_)
  · funext j; exact e _ (by omega)
  · funext j; exact e _ (by omega)
variable (m : FinTM2)
abbrev Cell := Q m × A m
def row (c : C m) (i : ℕ) : Cell m := (head m c,read m c i)
def view (z : C m × ℕ) := look (rad m) (row m z.1) z.2
def out (z : C m × ℕ) := row m (nxt m z.1) z.2
theorem congr (x y : C m × ℕ) (e : view m x = view m y) : out m x = out m y := by
  rcases x with ⟨x,i⟩; rcases y with ⟨y,j⟩
  simp only [view,look,Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨hm,hfront,hside⟩ := e
  have hh : head m x = head m y := congrArg Prod.fst (congrFun hfront ⟨0,by omega⟩)
  have hs : agree (m:=m) x.stk y.stk (rad m) i j := by
    refine ⟨hm,?_⟩
    intro k a b hab
    rcases hab with ⟨rfl,ha⟩ | ⟨he,ha,hb⟩
    · exact congrFun (congrArg Prod.snd (congrFun hfront ⟨a,Nat.lt_succ_of_le ha⟩)) k
    · let l : Fin (rad m+rad m+1) := ⟨a + rad m - i,by omega⟩
      have e := congrFun hside l
      rw [show i+l.val-rad m=a from by dsimp [l];omega,
          show j+l.val-rad m=b from by dsimp [l];omega] at e
      exact congrFun (congrArg Prod.snd e) k
  exact Prod.ext (localStep m x y hh hs).1 (funext (localStep m x y hh hs).2)
def trans : View (Cell m) (rad m) → Cell m := fun v =>
  letI : Nonempty (C m × ℕ) := ⟨⟨⟨none,m.initialState,fun _=>[]⟩,0⟩⟩
  out m (Function.invFun (view m) v)
def code (c : C m) (n : ℕ) := List.ofFn (fun i : Fin n => row m c i)
variable (blank : Cell m)
theorem once (c : C m) (n : ℕ) :
    next (rad m) (trans m) blank (code m c n) = code m (nxt m c) (n-rad m) := by
  unfold next code
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn,List.getElem_ofFn]
  dsimp only
  rw [look_eq _ _ _ _ (by omega)]
  apply congr m _ (c,i)
  exact Function.invFun_eq ⟨(c,i),rfl⟩
theorem many (t : ℕ) (c : C m) (n : ℕ) :
    (next (rad m) (trans m) blank)^[t] (code m c n) =
      code m ((nxt m)^[t] c) (n-t*rad m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,once,Function.iterate_succ_apply',Nat.succ_mul,Nat.sub_sub]
end
end Sweep
open Turing OMA.S_b2_clopen_01104 Polynomial
namespace Sweep
noncomputable section
theorem machineSteps (m : FinTM2) (c z : C m) (t : ℕ)
    (h : (fun x : Option (C m) => x.bind (TM2.step m.m))^[t] (some c) = some z) :
    (nxt m)^[t] c = z := by
  induction t generalizing c with
  | zero =>
    exact Option.some.inj h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_ | l,v,s⟩
    · have impossible : (fun x : Option (C m) => x.bind (TM2.step m.m))^[t] none = none :=
        Function.iterate_fixed (f:=fun x : Option (C m) => x.bind (TM2.step m.m)) rfl t
      have bad : (none : Option (C m)) = some z := impossible.symm.trans h
      cases bad
    · exact ih (TM2.stepAux (m.m l) v s) h
abbrev Verifier (V : List Bool → Bool) :=
  TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) V
variable {V : List Bool → Bool} (M : Verifier V)
abbrev first (x : List Bool) : C M.tm :=
  initList M.tm (x.map M.inputAlphabet.invFun)
abbrev last (b : Bool) : C M.tm :=
  haltList M.tm [M.outputAlphabet.invFun b]
theorem runVerifier (x : List Bool) (T : ℕ) (le : M.time.eval x.length ≤ T) :
    (nxt M.tm)^[T] (first M x) = last M (V x) := by
  have r := M.outputsFun x
  have h := machineSteps M.tm (first M x) (last M (V x)) r.steps r.evals_in_steps
  conv_lhs => rw [←Nat.sub_add_cancel (show r.steps ≤ T from r.steps_le_m.trans le)]
  rw [Function.iterate_add_apply,h]
  exact Function.iterate_fixed (x:=last M (V x)) (f:=nxt M.tm) rfl _
def digit (b : Option Bool) := row M.tm (first M b.toList) 0
def seed {α : Type} (enc : Option Bool → α) (x : List Bool) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => enc x[i.val]?
theorem start (x : List Bool) (n : ℕ) :
    seed (digit M) x n = code M.tm (first M x) n := by
  apply congrArg List.ofFn
  funext i
  refine Prod.ext rfl ?_
  funext k
  by_cases hk : k = M.tm.k₀
  · subst k
    simp [digit,row,read,first,initList,List.getElem?_map,←List.head?_eq_getElem?]
  · simp [digit,row,read,first,initList,hk]
def accept (e : Cell M.tm) := ((e.2 M.tm.k₁).map M.outputAlphabet).getD false
theorem mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro i j hij
  induction p using Polynomial.recOnHorner with
  | M0 => simp
  | MC p c _ _ ih =>
    simp only [eval_add,eval_C]
    exact Nat.add_le_add_right ih c
  | MX p _ ih =>
    simp only [eval_mul,eval_X]
    exact Nat.mul_le_mul ih hij

end
end Sweep
open OMA.S_b2_clopen_01104 Polynomial
namespace Sweep
noncomputable section
variable {α : Type} (r : ℕ) (z : α)
abbrev Buf (α : Type) (r : ℕ) :=
  Fin (r+r+2) × (Fin (r+1) → α) × (Fin (r+r+1) → α)
def init (x : List α) : Buf α r :=
  (⟨min (r+r+1) x.length,by omega⟩,fun j => x[j.val]?.getD z,
     fun j => x[x.length-1-j.val]?.getD z)
def feed (s : Buf α r) (a : α) : Buf α r :=
  (⟨min (r+r+1) (s.1.val+1),by omega⟩,
   fun j => if j.val = s.1.val then a else s.2.1 j,
   fun j => if j.val = 0 ∨ s.1.val = 0 then a else s.2.2 ⟨j.val-1,by omega⟩)
theorem feed_eq (x : List α) (a : α) :
    feed r (init r z x) a = init r z (x++[a]) := by
  dsimp only [feed,init]
  simp only [List.length_append,List.length_singleton,Prod.mk.injEq,Fin.mk.injEq]
  refine ⟨by omega,?_,?_⟩
  · funext j
    rw [List.getElem?_append]
    split_ifs
    · omega
    · rw [show j.val-x.length=0 from by omega]
      rfl
    · rfl
    · have h : x.length < j.val := by omega
      simp [List.getElem?_eq_none (show x.length ≤ j.val by omega),
        List.getElem?_eq_none (show [a].length ≤ j.val-x.length from by simp;omega)]
  · funext j
    rw [List.getElem?_append]
    split_ifs
    · omega
    · rw [show x.length+1-1-j.val-x.length=0 from by omega]
      rfl
    · rw [show x.length+1-1-j.val=x.length-1-(j.val-1) from by omega]
    · omega
def unpack (s : Buf α r) : View α r :=
  (⟨min r (s.1.val-r-1),by omega⟩,s.2.1,
    fun j => s.2.2 ⟨r+r-j.val,by omega⟩)
theorem unpack_eq (x : List α) (i : ℕ) (h : i+r < x.length) :
    unpack r (init r z (x.take (i+(r+1)))) =
       look r (fun j => x[j]?.getD z) i := by
  dsimp only [unpack,init,look]
  simp only [List.length_take,Prod.mk.injEq,Fin.mk.injEq]
  refine ⟨by omega,?_,?_⟩
  · funext j
    rw [List.getElem?_take]
    split
    · rfl
    · omega
  · funext j
    rw [List.getElem?_take]
    split
    · rw [show min (i+(r+1)) x.length-1-(r+r-j.val) = i+j.val-r from by omega]
    · omega
theorem sweep_eq (f : View α r → α) :
    next r f z = fun x =>
      ((x.scanl (feed r) (init r z [])).drop (r+1)).map (f ∘ unpack r) := by
  have fold (x : List α) : x.foldl (feed r) (init r z []) = init r z x := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih => simp [List.foldl_append,ih,feed_eq]
  funext x
  apply List.ext_getElem
  · simp [next]
  intro i hi _
  simp only [next,List.length_ofFn] at hi
  simp only [next,List.getElem_ofFn,List.getElem_map,List.getElem_drop,
    List.getElem_scanl,fold,Function.comp_apply]
  rw [Nat.add_comm (r+1) i,unpack_eq _ _ _ _ (by omega)]

end
end Sweep

open Turing OMA.S_b2_clopen_01104 Polynomial
namespace Sweep
noncomputable section
theorem seed_eq {α : Type} (e : Option Bool → α) (x : List Bool) (n : ℕ) :
    seed e x (x.length + n) = x.map (e ∘ some) ++ List.replicate n (e none) := by
  apply List.ext_getElem
  · simp [seed]
  intro i hi _
  simp only [seed,List.length_ofFn] at hi
  simp only [seed,List.getElem_ofFn]
  by_cases h : i < x.length
  · rw [List.getElem_append_left (by simpa using h),List.getElem_map]
    simp [List.getElem?_eq_getElem h]
  · rw [List.getElem_append_right (by simpa using not_lt.mp h),List.getElem_replicate]
    simp [List.getElem?_eq_none (not_lt.mp h)]
theorem test_pad {V : List Bool → Bool} (M : Verifier V) (x : List Bool) (T n : ℕ)
    (le : M.time.eval x.length ≤ T) (he : n > T * rad M.tm) :
    accept M (((next (rad M.tm) (trans M.tm) (digit M none))^[T]
      (x.map (digit M ∘ some) ++ List.replicate n (digit M none))).head?.getD (digit M none)) = V x := by
  rw [←seed_eq,start,many,runVerifier M x T le]
  have p : 0 < x.length + n - T * rad M.tm := by omega
  obtain ⟨a,h⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [h]
  simp [code,accept,row,read,last,haltList,List.ofFn_succ,Equiv.invFun_as_coe]
section
variable {α β : Type} (f : β → α) (g : β → α → β)
/- The first r input symbols update control only. Then an adjacent gate
   changes the carry β and the next symbol α into α and the next carry β.
   Each sweep starts with the same carry and drops the terminal carry. -/
def pass (q : β) : List α → List α
  | [] => []
  | a::xs => f (g q a) :: pass (g q a) xs
theorem pass_scan (q : β) (l : List α) :
    ((l.scanl g q).drop 1).map f = pass f g q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [pass,← ih (g q a)]
    cases l <;> simp [List.scanl_cons]
theorem drop_pass (r : ℕ) (q : β) (l : List α) :
    ((l.scanl g q).drop (r+1)).map f =
      pass f g ((l.take r).foldl g q) (l.drop r) := by
  induction r generalizing q l with
  | zero => simpa using pass_scan f g q l
  | succ r ih =>
    cases l with
    | nil => rfl
    | cons a l => simpa only [List.scanl_cons,List.drop_succ_cons,List.take_succ_cons,List.foldl_cons] using ih (g q a) l
end
theorem pairNP {L : List Bool → Prop} (h : InNP L) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (r : ℕ) (q : β) (g : β → α → β)
      (f : β → α) (u : Bool → α) (z : α) (done : α → Bool) (p t : Polynomial ℕ),
       let run := fun x : List α => pass f g ((x.take r).foldl g q) (x.drop r)
       ∀ x : List Bool,
        let T := t.eval x.length
        let P := p.eval x.length
        L x ↔ ∃ w : List Bool, w.length ≤ P ∧
         done ((run^[T] (x.flatMap (fun b => [u true,u b]) ++ [u false,u false] ++
             w.map u ++ List.replicate (P-w.length+T*r+1) z)).head?.getD z) = true := by
  obtain ⟨W,p,⟨N,fin⟩,H⟩ := h
  let _ := N.tm.kFin
  let _ := N.tm.ΛFin
  let _ := N.tm.σFin
  let _ := fin
  let R := rad N.tm
  let t := N.time.comp (X + X + Polynomial.C 2 + p)
  refine ⟨Cell N.tm,Buf (Cell N.tm) R,inferInstance,inferInstance,R,init R (digit N none) [],
    feed R,trans N.tm ∘ unpack R,digit N ∘ some,digit N none,accept N,p,t,?_⟩
  intro run x T P
  rw [H x]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have le : N.time.eval (encodePair x w).length ≤ T := by
    dsimp only [T,t]
    rw [eval_comp]
    apply mono
    simp [encodePair]
    omega
  have h := test_pad N (encodePair x w) T (P-w.length+T*R+1) le (by unfold R;omega)
  rw [sweep_eq] at h
  simp only [drop_pass] at h
  rw [←h]
  simp only [encodePair,List.map_append,List.map_flatMap,List.map_cons,List.map_nil]
  rfl
end
end Sweep

namespace Sweep
inductive Op
  | neg | band | dup | swap | drop | push (b : Bool) | guess | verify
  deriving DecidableEq, Repr
abbrev Bits := List Bool
abbrev Prog := List (ℕ × Op)
def action : Op → Bits → Bits → Prop
  | .neg, a::x, y => y = (!a)::x
  | .band, a::b::x, y => y = (a && b)::x
  | .dup, a::x, y => y = a::a::x
  | .swap, a::b::x, y => y = b::a::x
  | .drop, _::x, y => y = x
  | .push b, x, y => y = b::x
  | .guess, x, y => ∃ b, y = b::x
  | .verify, true::x, y => y = x
  | _, _, _ => False
def step (i : ℕ) (o : Op) (x y : Bits) : Prop :=
  ∃ p u v : Bits, p.length = i ∧ x = p ++ u ∧ y = p ++ v ∧ action o u v
def steps : Prog → Bits → Bits → Prop
  | [], x, y => y = x
  | (i,o)::l, x, y => ∃ z, step i o x z ∧ steps l z y
end Sweep

namespace Sweep
variable {p q : Prog} {x y z : Bits}
theorem seq_iff (p q : Prog) (x y : Bits) :
    steps (p++q) x y ↔ ∃ z, steps p x z ∧ steps q z y := by
  induction p generalizing x with
  | nil => simp [steps]
  | cons a p ih =>
    rcases a with ⟨i,o⟩
    simp only [List.cons_append,steps,ih]
    exact ⟨fun ⟨u,h,v,e,d⟩ => ⟨v,⟨u,h,e⟩,d⟩, fun ⟨v,⟨u,h,e⟩,d⟩ => ⟨u,h,v,e,d⟩⟩
theorem one_iff (o : Op) (x y : Bits) :
    steps [(0,o)] x y ↔ action o x y := by
  simp [steps,step]
def liftP (i : ℕ) (p : Prog) : Prog := p.map (fun z => (i+z.1,z.2))
theorem shiftOne (i : ℕ) (o : Op) (l x y : Bits) :
    step (l.length+i) o (l++x) y ↔ ∃ w, y=l++w ∧ step i o x w := by
  induction l generalizing y with
  | nil => simp
  | cons b l ih =>
    constructor
    · rintro ⟨_ | ⟨a,p⟩,u,v,h,e,rfl,hv⟩
      · simp only [List.length_nil,List.length_cons] at h;omega
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨w,hw,hs⟩ := (ih (p++v)).mp ⟨p,u,v,by simp at h; omega,eq,rfl,hv⟩
      exact ⟨w,congrArg (List.cons _) hw,hs⟩
    · rintro ⟨w,rfl,⟨p,u,v,h,rfl,rfl,hv⟩⟩
      refine ⟨b::l++p,u,v,by simp [h];omega,?_,?_,hv⟩ <;> simp
theorem shift_iff (p : Prog) (l x y : Bits) :
    steps (liftP l.length p) (l++x) y ↔ ∃ w, y=l++w ∧ steps p x w := by
  induction p generalizing x y with
  | nil => simp [liftP,steps]
  | cons a p ih =>
    rcases a with ⟨i,o⟩
    change (∃ z, step (l.length+i) o (l++x) z ∧ steps (liftP l.length p) z y) ↔ _
    simp only [shiftOne,steps]
    constructor
    · rintro ⟨_,⟨v,rfl,h⟩,e⟩
      obtain ⟨w,he,hy⟩ := (ih v y).mp e
      exact ⟨_,he,_,h,hy⟩
    · rintro ⟨w,rfl,z,h,e⟩
      exact ⟨_,⟨z,rfl,h⟩,(ih z _).mpr ⟨w,rfl,e⟩⟩
def Runs (p : Prog) (x y : Bits) : Prop := ∀ u v, steps p (x++u) v ↔ v=y++u
theorem Runs.nil (x : Bits) : Runs [] x x := fun _ _ => Iff.rfl
theorem Runs.seq (a : Runs p x y) (b : Runs q y z) : Runs (p++q) x z := by
  intro t v
  simp only [seq_iff,a t,exists_eq_left,b t]
theorem Runs.left (h : Runs p x y) (l : Bits) : Runs (liftP l.length p) (l++x) (l++y) := by
  intro t v
  simp only [List.append_assoc,shift_iff,h t,exists_eq_right]
theorem Runs.pre (h : Runs p x y) (b : Bool) : Runs (liftP 1 p) (b::x) (b::y) :=
  h.left [b]
theorem Runs.right (h : Runs p x y) (l : Bits) : Runs p (x++l) (y++l) := by
  intro t v
  simpa only [List.append_assoc] using h (l++t) v
theorem Runs.one (o : Op) (h : ∀ t v, action o (x++t) v ↔ v=y++t) :
    Runs [(0,o)] x y := fun t v => (one_iff _ _ _).trans (h t v)
theorem flip1 (a : Bool) (x : Bits) : Runs [(0,.neg)] (a::x) ((!a)::x) :=
  Runs.one _ fun _ _ => Iff.rfl
theorem copy1 (a : Bool) (x : Bits) : Runs [(0,.dup)] (a::x) (a::a::x) :=
  Runs.one _ fun _ _ => Iff.rfl
theorem swap1 (a b : Bool) (x : Bits) : Runs [(0,.swap)] (a::b::x) (b::a::x) :=
  Runs.one _ fun _ _ => Iff.rfl
theorem and1 (a b : Bool) (x : Bits) : Runs [(0,.band)] (a::b::x) ((a&&b)::x) :=
  Runs.one _ fun _ _ => Iff.rfl
theorem push1 (a : Bool) (x : Bits) : Runs [(0,.push a)] x (a::x) :=
  Runs.one _ fun _ _ => Iff.rfl
theorem drop1 (a : Bool) (x : Bits) : Runs [(0,.drop)] (a::x) x :=
  Runs.one _ fun _ _ => Iff.rfl
def pick : ℕ → Prog
  | 0 => [(0,.dup)]
  | n+1 => liftP 1 (pick n) ++ [(0,.swap)]
theorem pick_eq (u v : Bits) (a : Bool) : Runs (pick u.length) (u++a::v) (a::(u++a::v)) := by
  induction u with
  | nil => exact copy1 _ _
  | cons b l ih => exact (ih.pre b).seq (swap1 _ _ _)
def strip (n : ℕ) : Prog := List.replicate n (0,.drop)
theorem strip_eq (x : Bits) : Runs (strip x.length) x [] := by
  induction x with
  | nil => exact Runs.nil _
  | cons b t ih =>
    rw [List.length_cons,strip,List.replicate_succ]
    exact (drop1 b t).seq ih
end Sweep

namespace Sweep
noncomputable section
variable {I J : Type} {X : I → Bits} {a b : I → Bool}
def Build (X : I → Bits) (a : I → Bool) : Prop :=
  ∃ p, ∀ i, Runs p (X i) (a i :: X i)
theorem Build.neg (h : Build X a) : Build X (fun i => !a i) := by
  obtain ⟨p,h⟩ := h
  exact ⟨_,fun i => (h i).seq (flip1 _ _)⟩
theorem Build.and (ha : Build X a) (hb : Build X b) :
    Build X (fun i => a i && b i) := by
  obtain ⟨p,H⟩ := ha
  obtain ⟨q,G⟩ := hb
  exact ⟨_,fun i => ((H i).seq ((G i).pre (a i))).seq (and1 _ _ _)⟩
theorem Build.or (ha : Build X a) (hb : Build X b) :
    Build X (fun i => a i || b i) := by
  simpa using (ha.neg.and hb.neg).neg
def AllBits (X : I → Bits) : Prop := ∀ a : I → Bool, Build X a
theorem bits [Finite I] [DecidableEq I] (d : ∀ i : I, Build X (fun j => decide (j=i))) :
    AllBits X := by
  let _ := Fintype.ofFinite I
  have sel (l : List I) : Build X (fun i => decide (i ∈ l)) := by
    induction l with
    | nil =>
      simp only [List.not_mem_nil,decide_false]
      exact ⟨_,fun i => push1 false _⟩
    | cons a l ih =>
      simpa using (d a).or ih
  intro f
  simpa using sel (Finset.univ.filter (fun i => f i = true)).toList
structure Code (I : Type) where
  enc : I → Bits
  width : ℕ
  len : ∀ i, (enc i).length = width
  all : AllBits enc
def line : Code Bool where
  enc b := [b]
  width := 1
  len _ := rfl
  all := by
    apply bits
    have h : Build (fun i : Bool => [i]) id := ⟨_,fun i => copy1 i []⟩
    intro i
    cases i
    · simpa using h.neg
    · simpa using!  h
def onehot (I : Type) [Finite I] : Code I := by
  classical
  let _ := Fintype.ofFinite I
  let l : List I := Finset.univ.toList
  let f := fun x y : I => decide (x=y)
  refine ⟨fun i => l.map (f i),l.length,fun _ => List.length_map _,?_⟩
  apply bits
  intro i
  have h : i ∈ l := by simp [l]
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp h
  refine ⟨pick u.length,?_⟩
  intro j
  simp only [e,List.map_append,List.map_cons]
  simpa only [List.length_map] using pick_eq (u.map (f j)) (v.map (f j)) (f j i)
def bring : ℕ → Prog
  | 0 => []
  | n+1 => liftP 1 (bring n) ++ [(0,.swap)]
theorem bring_eq (u v : Bits) (a : Bool) : Runs (bring u.length) (u++a::v) (a::(u++v)) := by
  induction u with
  | nil => exact Runs.nil _
  | cons b l ih => exact (ih.pre b).seq (swap1 _ _ _)
def Code.prod (c : Code I) (d : Code J) [Finite I] [Finite J] : Code (I × J) where
  enc u := c.enc u.1 ++ d.enc u.2
  width := c.width+d.width
  len u := by simp [c.len,d.len]
  all := by
    classical
    apply bits
    rintro ⟨i,j⟩
    obtain ⟨p,h⟩ := c.all (fun x => decide (x=i))
    obtain ⟨q,k⟩ := d.all (fun x => decide (x=j))
    have A : Build (fun u : I × J => c.enc u.1 ++ d.enc u.2) (fun u => decide (u.1=i)) :=
      ⟨p,fun u => (h u.1).right _⟩
    have B : Build (fun u : I × J => c.enc u.1 ++ d.enc u.2) (fun u => decide (u.2=j)) := by
      refine ⟨liftP c.width q ++ bring c.width,fun u => ?_⟩
      have run := (k u.2).left (c.enc u.1)
      rw [c.len] at run
      have hr := bring_eq (c.enc u.1) (d.enc u.2) (decide (u.2=j))
      rw [c.len] at hr
      exact run.seq hr
    have eq : (fun u : I × J => decide (u=(i,j))) =
        (fun u : I × J => decide (u.1=i) && decide (u.2=j)) := by
      funext ⟨x,y⟩
      simp
    rw [eq]
    exact A.and B
theorem Code.compile (c : Code I) (Y : I → Bits) (n : ℕ) (h : ∀ i, (Y i).length=n) :
    ∃ p, ∀ i, Runs p (c.enc i) (Y i) := by
  have gen (l : ℕ) (y : I → Bits) (e : ∀ i, (y i).length=l) :
      ∃ p, ∀ i, Runs p (c.enc i) (y i ++ c.enc i) := by
    induction l generalizing y with
    | zero =>
      refine ⟨[],fun i => ?_⟩
      rw [List.eq_nil_of_length_eq_zero (e i),List.nil_append]
      exact Runs.nil _
    | succ l ih =>
      obtain ⟨p,hp⟩ := c.all (fun i => (y i).headD false)
      obtain ⟨q,hq⟩ := ih (fun i => (y i).tail) (fun i => by simp [e])
      refine ⟨p++liftP 1 q,fun i => ?_⟩
      have s := (hp i).seq ((hq i).pre _)
      have ex := e i
      cases eq : y i with
      | nil => simp [eq] at ex
      | cons a l =>
        simp only [eq] at s
        exact s
  obtain ⟨p,hp⟩ := gen _ _ h
  refine ⟨p++liftP n (strip c.width),fun i => ?_⟩
  have last := (strip_eq (c.enc i)).left (Y i)
  rw [h,c.len,List.append_nil] at last
  exact (hp i).seq last
end
end Sweep

namespace Sweep
variable {p q : Prog} {x y z : Bits}
def write : Bits → Prog
  | [] => []
  | a::l => write l ++ [(0,.push a)]
theorem write_eq (x : Bits) : Runs (write x) [] x := by
  induction x with
  | nil => exact Runs.nil _
  | cons a l ih => exact ih.seq (push1 a _)
def frame (k : ℕ) (a e : Prog) : ℕ → Prog
  | 0 => e
  | n+1 => a ++ liftP k (frame k a e n)
theorem appendUp (i : ℕ) (p q : Prog) :
    liftP i (p++q) = liftP i p ++ liftP i q := by simp [liftP]
theorem lifts (i j : ℕ) (p : Prog) :
    liftP i (liftP j p) = liftP (i+j) p := by simp [liftP,List.map_map,Function.comp_def,Nat.add_assoc]
theorem frame_eq (k : ℕ) (p e : Prog) (n : ℕ) :
    frame k p e n = ((List.range n).flatMap (fun i => liftP (i*k) p)) ++ liftP (n*k) e := by
  have zero (q : Prog) : liftP 0 q = q := by simp [liftP]
  induction n with
  | zero => simp [frame,zero]
  | succ n ih =>
    rw [frame,ih,appendUp,List.range_succ_eq_map]
    have map (l : List ℕ) : liftP k (l.flatMap fun i => liftP (i*k) p) =
        (l.map Nat.succ).flatMap fun i => liftP (i*k) p := by
      induction l with
      | nil => rfl
      | cons b l h =>
        rw [List.flatMap_cons,appendUp,h,lifts,List.map_cons,List.flatMap_cons,Nat.succ_mul,Nat.add_comm k]
    rw [map,lifts,List.flatMap_cons,Nat.succ_mul,Nat.add_comm k]
    simp [zero]
theorem Runs.frame1 (k : ℕ) (h : Runs p x (y ++ z)) (l : y.length = k)
    {u : Bits} (qrun : Runs q z u) : Runs (p ++ liftP k q) x (y ++ u) := by
  subst k
  exact h.seq (qrun.left y)
variable {A B : Type}
def wire (c : Code A) (x : List A) := x.flatMap c.enc
theorem wire_len (c : Code A) (x : List A) : (wire c x).length = x.length*c.width := by
  induction x with
  | nil => simp [wire]
  | cons a x ih =>
    change (c.enc a ++ wire c x).length = (x.length+1)*c.width
    rw [List.length_append,ih,c.len,Nat.succ_mul,Nat.add_comm]
def runS (r : ℕ) (q : B) (f : B → A) (g : B → A → B) (x : List A) :=
  pass f g ((x.take r).foldl g q) (x.drop r)
theorem passlen (f : B → A) (g : B → A → B) (q : B) (x : List A) :
    (pass f g q x).length = x.length := by
  induction x generalizing q with
  | nil => rfl
  | cons _ _ ih => simp [pass,ih]
theorem runlen (r : ℕ) (q : B) (f : B → A) (g : B → A → B) (x : List A) :
    (runS r q f g x).length = x.length-r := by simp [runS,passlen]
variable [Finite A] [Finite B] (c : Code A) (d : Code B)
include d in
theorem runProg (r : ℕ) (q : B) (f : B → A) (g : B → A → B) :
    ∃ a p e : Prog, ∀ x : List A, r ≤ x.length →
      Runs (a ++ frame c.width p e (x.length-r)) (wire c x) (wire c (runS r q f g x)) := by
  let input := d.prod c
  obtain ⟨u,hu⟩ := input.compile (fun i => d.enc (g i.1 i.2)) d.width (fun _ => d.len _)
  obtain ⟨v,hv⟩ := input.compile (fun i => c.enc (f (g i.1 i.2)) ++ d.enc (g i.1 i.2))
    (c.width+d.width) (fun _ => by simp [c.len,d.len])
  have first (q : B) (x : List A) (n : ℕ) (hn : n ≤ x.length) :
      Runs (frame 0 u [] n) (d.enc q ++ wire c x)
        (d.enc ((x.take n).foldl g q) ++ wire c (x.drop n)) := by
    induction n generalizing q x with
    | zero => simpa [frame] using Runs.nil (d.enc q ++ wire c x)
    | succ n ih =>
      cases x with
      | nil => simp at hn
      | cons b x =>
        have h := (hu (q,b)).right (wire c x)
        change Runs _ ((d.enc q ++ c.enc b) ++ _) (d.enc (g q b) ++ _) at h
        rw [List.append_assoc] at h
        rw [frame,show liftP 0 (frame 0 u [] n) = frame 0 u [] n from by simp [liftP]]
        exact h.seq (ih (g q b) x (Nat.le_of_succ_le_succ hn))
  have second (q : B) (x : List A) :
      Runs (frame c.width v (strip d.width) x.length) (d.enc q ++ wire c x)
        (wire c (pass f g q x)) := by
    induction x generalizing q with
    | nil =>
      simpa [wire,frame,pass,d.len] using strip_eq (d.enc q)
    | cons b x ih =>
      have h := (hv (q,b)).right (wire c x)
      change Runs _ ((d.enc q ++ c.enc b) ++ _) ((c.enc (f (g q b)) ++ d.enc (g q b)) ++ _) at h
      rw [List.append_assoc,List.append_assoc] at h
      exact Runs.frame1 _ h (c.len _) (ih _)
  refine ⟨write (d.enc q) ++ frame 0 u [] r,v,strip d.width,fun x hx => ?_⟩
  have H := second ((x.take r).foldl g q) (x.drop r)
  rw [List.length_drop] at H
  exact (((write_eq (d.enc q)).right (wire c x)).seq (first _ _ _ hx)).seq H
end Sweep

namespace Sweep
variable {A : Type} (c : Code A) (u : Bool → A) (z : A)
def free : Prog := [(0,.guess)]
theorem free_iff (x y : Bits) : steps free x y ↔ ∃ b, y=b::x := one_iff .guess x y
theorem seq_run {p : Prog} {x y : Bits} (h : Runs p x y) (q : Prog) (t v : Bits) :
    steps (p++q) (x++t) v ↔ steps q (y++t) v := by
  simp only [seq_iff,h t,exists_eq_left]
theorem run_exact {p : Prog} {x y : Bits} (h : Runs p x y) (v : Bits) :
    steps p x v ↔ v=y := by simpa using h [] v
theorem guessProg :
    ∃ p : Prog, ∀ (n : ℕ) (t y : Bits),
       steps (frame c.width p [(0,.drop)] n) (true::t) y ↔
         ∃ w : Bits, w.length ≤ n ∧ y = wire c (w.map u ++ List.replicate (n-w.length) z) ++ t := by
  let I := line.prod (line.prod line)
  let out := fun (b a s : Bool) => if s && a then u b else z
  obtain ⟨m,hm⟩ := I.compile (fun j => c.enc (out j.1 j.2.1 j.2.2) ++ [j.2.2 && j.2.1])
      (c.width+1) (fun _ => by simp [c.len])
  have calcM (b a s : Bool) :
      Runs m [b,a,s] (c.enc (out b a s) ++ [s && a]) := hm (b,a,s)
  let p := free ++ (free ++ m)
  let P := frame c.width p [(0,.drop)]
  have nextP (s : Bool) (n : ℕ) (t y : Bits) :
      steps (P (n+1)) (s::t) y ↔ ∃ a b v, y=c.enc (out b a s) ++ v ∧
          steps (P n) ((s && a)::t) v := by
    rw [show P (n+1) = free ++ (free ++ (m ++ liftP c.width (P n))) from by
      simp [P,p,frame]]
    simp only [seq_iff free,free_iff]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
      have E := (seq_run (calcM b a s) _ t y).mp h
      rw [List.append_assoc,← c.len (out b a s),shift_iff] at E
      exact ⟨a,b,E⟩
    · rintro ⟨a,b,E⟩
      refine ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,(seq_run (calcM b a s) _ t y).mpr ?_⟩
      rw [List.append_assoc,← c.len (out b a s),shift_iff]
      exact E
  have gen (n : ℕ) (t y : Bits) (s : Bool) :
      steps (P n) (s::t) y ↔ ∃ w : Bits, w.length ≤ n ∧ (s=false → w=[]) ∧
        y = wire c (w.map u ++ List.replicate (n-w.length) z) ++ t := by
    induction n generalizing s y with
    | zero =>
      rw [show P 0 = [(0,.drop)] from rfl,one_iff]
      simp [action,wire]
    | succ n ih =>
      rw [nextP]
      simp only [ih]
      constructor
      · rintro ⟨a,b,v,rfl,w,hw,hs,rfl⟩
        cases h : s && a with
        | false =>
          obtain rfl := hs h
          refine ⟨[],by simp,fun _ => rfl,?_⟩
          simp only [out,h]; simp [wire,List.replicate_succ]
        | true =>
          refine ⟨b::w,by simpa using hw,by intro hh;simp [hh] at h,?_⟩
          simp only [out,h]; simp [wire]
      · rintro ⟨_ | ⟨b,w⟩,hw,hs,rfl⟩
        · refine ⟨false,false,_,?_,[],by simp,fun _ => rfl,rfl⟩
          simp [wire,out,List.replicate_succ]
        · have h : s=true := by cases s <;> simp_all
          subst s
          refine ⟨true,b,_,?_,w,Nat.le_of_succ_le_succ hw,by simp,rfl⟩
          simp [wire,out]
  refine ⟨p,fun n t y => ?_⟩
  simpa only [Bool.true_eq_false,IsEmpty.forall_iff,true_and] using gen n t y true
end Sweep

namespace Sweep
variable {A B : Type} {p q : Prog} {x y z : Bits}
theorem Runs.writeFirst (x y : Bits) : Runs (write x) y (x++y) :=
  (write_eq x).right y
theorem runsAt (h : Runs p x y) (q : Prog) (v : Bits) :
    steps (p++q) x v ↔ steps q y v := by simpa using seq_run h q [] v
def rounds (a p e : Prog) (r k n t : ℕ) : Prog :=
  (List.range t).reverse.flatMap (fun i => a ++ frame k p e (n+i*r))
theorem rounds_eq (c : Code A) (r : ℕ) (f : List A → List A)
    (len : ∀ x, (f x).length=x.length-r) (a p e : Prog) (n t : ℕ)
    (run : ∀ x, r ≤ x.length →
        Runs (a ++ frame c.width p e (x.length-r)) (wire c x) (wire c (f x)))
    (x : List A) (h : x.length=n+t*r) :
    Runs (rounds a p e r c.width n t) (wire c x) (wire c (f^[t] x)) ∧
    (f^[t] x).length = n := by
  induction t generalizing x with
  | zero => simp at h;exact ⟨Runs.nil _,h⟩
  | succ t ih =>
    rw [Nat.succ_mul] at h
    have step := run x (by omega)
    rw [show x.length-r=n+t*r from by omega] at step
    obtain ⟨next,final⟩ := ih (f x) (by rw [len];omega)
    rw [Function.iterate_succ_apply,rounds,List.range_succ,List.reverse_append,
      List.reverse_singleton,List.singleton_append,List.flatMap_cons]
    exact ⟨step.seq next,final⟩
def manyProg (p : Prog) (n : ℕ) : Prog := (List.replicate n p).flatten
theorem manyProg_write (c : Code A) (z : A) (n : ℕ) :
    Runs (manyProg (write (c.enc z)) n) [] (wire c (List.replicate n z)) := by
  induction n with
  | zero => exact Runs.nil _
  | succ n ih =>
    rw [manyProg,List.replicate_succ',List.flatten_append,List.flatten_singleton,List.replicate_succ]
    exact ih.seq (Runs.writeFirst _ _)
theorem char_write (c : Code A) (u : Bool → A) (x : Bits) :
    Runs (x.reverse.flatMap (fun b => write (c.enc (u true) ++ c.enc (u b)))) []
      (wire c (x.flatMap (fun b => [u true,u b]))) := by
  induction x with
  | nil => exact Runs.nil _
  | cons b x ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    have h := ih.seq (Runs.writeFirst (c.enc (u true) ++ c.enc (u b)) _)
    simpa [wire] using h
def prep (k r P T : ℕ) (blank pick sep : Prog) (chars : Bool → Prog) (x : Bits) :=
  (manyProg blank (T*r+1) ++ [(0,Op.push true)]) ++
    (frame k pick [(0,.drop)] P ++ (sep ++ x.reverse.flatMap chars))
def startWord (r P T : ℕ) (u : Bool → A) (z : A) (x w : Bits) :=
  x.flatMap (fun b => [u true,u b]) ++ [u false,u false] ++ w.map u ++
  List.replicate (P-w.length+T*r+1) z
def countCells (P : ℕ) (x : Bits) := x.length+x.length+2+P+1
theorem startLen {r P T : ℕ} {x w : Bits} (u : Bool → A) (z : A) (h : w.length≤P) :
    (startWord r P T u z x w).length=countCells P x+T*r := by
  simp [startWord,countCells]; omega
theorem prep_eq (c : Code A) (u : Bool → A) (z : A) :
    ∃ (blank pick sep : Prog) (chars : Bool → Prog), ∀ r P T x y,
     steps (prep c.width r P T blank pick sep chars x) [] y ↔
       ∃ w : Bits, w.length ≤ P ∧ y=wire c (startWord r P T u z x w) := by
  obtain ⟨p,h⟩ := guessProg c u z
  refine ⟨write (c.enc z),p,write (wire c [u false,u false]),
     fun b => write (c.enc (u true) ++ c.enc (u b)),?_⟩
  intro r P T x y
  let L := wire c (List.replicate (T*r+1) z)
  have prefixReady := (manyProg_write c z (T*r+1)).seq (push1 true _)
  rw [prep,runsAt prefixReady,seq_iff]
  have H (v : Bits) := ((write_eq (wire c [u false,u false])).seq
    ((char_write c u x).right (wire c [u false,u false]))).right v
  have E (v : Bits) : steps
       (write (wire c [u false,u false]) ++
         x.reverse.flatMap (fun b => write (c.enc (u true) ++ c.enc (u b)))) v y ↔
       y=(wire c (x.flatMap fun b => [u true,u b]) ++ wire c [u false,u false]) ++ v :=
    run_exact (H v) y
  have F (w : Bits) : (wire c (x.flatMap fun b => [u true,u b]) ++ wire c [u false,u false]) ++
      (wire c (w.map u ++ List.replicate (P-w.length) z) ++ L) =
      wire c (startWord r P T u z x w) := by
    unfold startWord
    rw [Nat.add_assoc (P-w.length),List.replicate_add]
    simp only [L,wire,List.flatMap_append,List.append_assoc]
  simp only [h,E]
  exact ⟨fun ⟨v,⟨w,hw,hv⟩,hy⟩ => ⟨w,hw,by rw [hy,hv]; exact F w⟩,
    fun ⟨w,hw,hy⟩ => ⟨_,⟨w,hw,rfl⟩,hy.trans (F w).symm⟩⟩
end Sweep

namespace Sweep
open OMA.S_b2_clopen_01104
variable {A B : Type}
def cleanup (k n : ℕ) (finish : Prog) :=
  finish ++ liftP 1 (strip ((n-1)*k))
theorem clean (c : Code A) (z : A) (done : A → Bool) :
    ∃ finish : Prog, ∀ (n : ℕ) (x : List A), x.length=n → 0<n →
      Runs (cleanup c.width n finish) (wire c x) [done (x.headD z)] := by
  obtain ⟨p,h⟩ := c.compile (fun a => [done a]) 1 (fun _ => rfl)
  refine ⟨p,fun n x hx hn => ?_⟩
  cases x with
  | nil => simp at hx; omega
  | cons a x =>
    subst n
    have tailRun := (strip_eq (wire c x)).pre (done a)
    rw [wire_len] at tailRun
    exact ((h a).right _).seq tailRun
structure Recipe where
  k : ℕ
  r : ℕ
  p : Polynomial ℕ
  t : Polynomial ℕ
  blank : Prog
  pick : Prog
  sep : Prog
  chars : Bool → Prog
  start : Prog
  pair : Prog
  stop : Prog
  finish : Prog
def Recipe.circuit (d : Recipe) (x : Bits) : Prog :=
  let P := d.p.eval x.length
  let T := d.t.eval x.length
  let n := countCells P x
  prep d.k d.r P T d.blank d.pick d.sep d.chars x ++
    (rounds d.start d.pair d.stop d.r d.k n T ++ cleanup d.k n d.finish)
def Recipe.program (d : Recipe) (x : Bits) : Prog :=
  d.circuit x ++ [(0,.verify)]
theorem test_iff (p : Prog) : steps (p++[(0,.verify)]) [] [] ↔ steps p [] [true] := by
  have h (y : Bits) : steps [(0,.verify)] y [] ↔ y=[true] := by
    rw [one_iff]
    rcases y with _ | ⟨_|_,x⟩ <;> simp [action]
  simp only [seq_iff,h,exists_eq_right]
theorem compiled {L : Bits → Prop} (h : InNP L) :
    ∃ d : Recipe, ∀ x, (∃ b, steps (d.circuit x) [] [b]) ∧ (L x ↔ steps (d.program x) [] []) := by
  obtain ⟨A,B,fa,fb,r,q,g,f,u,z,done,p,t,hL⟩ := pairNP h
  let _ := fa
  let _ := fb
  let c := onehot A
  let d := onehot B
  obtain ⟨blank,pick,sep,chars,hprep⟩ := prep_eq c u z
  obtain ⟨a,b,e,hr⟩ := runProg c d r q f g
  obtain ⟨finish,hf⟩ := clean c z done
  let D : Recipe := ⟨c.width,r,p,t,blank,pick,sep,chars,a,b,e,finish⟩
  refine ⟨D,fun x => ?_⟩
  let P := p.eval x.length
  let T := t.eval x.length
  let n := countCells P x
  let F := runS r q f g
  let W := startWord r P T u z x
  let val := fun w => done ((F^[T] (W w)).headD z)
  let tailP := rounds a b e r c.width n T ++ cleanup c.width n finish
  let initial := prep c.width r P T blank pick sep chars x
  have tail (w : Bits) (hw : w.length ≤ P) :
      Runs tailP (wire c (W w)) [val w] := by
    obtain ⟨h1,h2⟩ := rounds_eq c r F (runlen r q f g) a b e n T hr (W w) (startLen u z hw)
    exact h1.seq (hf n _ h2 (by unfold n countCells;omega))
  have spec (v : Bits) : steps (D.circuit x) [] v ↔
      ∃ w : Bits, w.length ≤ P ∧ v=[val w] := by
    change steps (initial ++ tailP) [] v ↔ _
    rw [seq_iff]
    constructor
    · rintro ⟨y,h0,h1⟩
      obtain ⟨w,hw,rfl⟩ := (hprep r P T x y).mp h0
      exact ⟨w,hw,(run_exact (tail w hw) v).mp h1⟩
    · rintro ⟨w,hw,hv⟩
      exact ⟨_,(hprep r P T x _).mpr ⟨w,hw,rfl⟩,(run_exact (tail w hw) v).mpr hv⟩
  constructor
  · exact ⟨_,(spec _).mpr ⟨[],Nat.zero_le _,rfl⟩⟩
  · rw [Recipe.program,test_iff,spec]
    refine (hL x).trans ?_
    apply exists_congr
    intro w
    apply and_congr_right
    intro _
    change done ((F^[T] (W w)).head?.getD z) = true ↔ [true]=[val w]
    rw [List.singleton_inj,eq_comm]
    simp [val]
end Sweep
end

section

namespace Strand
abbrev M := List Nat
abbrev Cmd := Nat × Nat
def cup (i:Nat) (a:M) : M :=
 let u := fun j => if i ≤ j then j+2 else j
 (a.take i).map u ++ [i+1,i] ++ (a.drop i).map u
def cap (i:Nat) (a:M) : Option M :=
 let x := a[i]?.getD 0
 let y := a[i+1]?.getD 0
 if i+1 ≥ a.length ∨ x=i+1 then none else
 let u := fun j => if j=i then y else if j=i+1 then x else j
 let v := fun j => if i+2 ≤ j then j-2 else j
 some ((a.take i ++ a.drop (i+2)).map (v ∘ u))
def turn (i j:Nat) (a:M) : Option M :=
 ((cap i a).bind (cap i)).map (cup j ∘ cup j)
def step (q:Cmd) (a:M) : List M :=
 if q.1=0 then if q.2 ≤ a.length then [cup q.2 a] else []
 else if q.1=1 then (cap q.2 a).toList
 else if q.2+5 ≤ a.length then
    (turn q.2 (q.2+1) a).toList ++ (turn (q.2+1) q.2 a).toList
 else []
def run : List Cmd → M → List M
 | [],a => [a]
 | q::s,a => (step q a).flatMap (run s)
def code : List Bool → M
 | [] => []
 | b::bs => (if b then [1,0,3,2] else [3,2,1,0]) ++ (code bs).map (·+4)
def lift (k:Nat) (s:List Cmd) : List Cmd := s.map fun q => (q.1,q.2+k)
def fan (s:List Cmd) := lift 4 s ++ [(1,3),(1,2),(1,1),(1,1)]
def free2 : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(2,0),(2,4),(1,8)]
def freeAABB : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(2,0),(0,3),(0,4),(2,0),(0,4),(2,0),(0,3),(0,4),(2,0),(2,0),(1,4),(2,12),(1,16)]
def freeABAB : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(2,0),(0,8),(0,9),(2,5),(2,4),(0,12),(2,8),(0,12),(2,8),(2,4),(1,8)]
def freeABBA : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(2,0),(0,9),(0,10),(2,6),(0,10),(0,11),(2,7),(2,12),(1,16),(0,8),(2,4),(2,0),(1,4)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem pair : run free2 [] = [code [false,true],code [true,false]] := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem expand : run freeAABB [] = [code [false,false,true,true],code [true,true,false,false]] := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem alternate : run freeABAB [] = [code [false,true,false,true],code [true,false,true,false]] := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem sandwich : run freeABBA [] = [code [false,true,true,false],code [true,false,false,true]] := by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
theorem left (x:Bool) : run (fan freeAABB) (code [x]) = [code [!x,x,x]] := by cases x <;> decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
theorem mid (x:Bool) : run (fan freeABAB) (code [x]) = [code [x,!x,x]] := by cases x <;> decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
theorem right (x:Bool) : run (fan freeABBA) (code [x]) = [code [x,x,!x]] := by cases x <;> decide
end Strand
namespace Strand
def add : List Cmd := [(1,3),(1,2)]
theorem add_ok (x y:Bool) : run add (code [x,y]) =
    if x && y then [] else [code [x || y]] := by cases x <;> cases y <;> decide
def checkL (x:Bool) : List Cmd := [(1,x.toNat),(1,1)]
def checkR (x:Bool) : List Cmd := [(1,4+x.toNat),(1,3)]
theorem checkL_ok (z x y:Bool) : run (checkL z) (code [x,y]) =
    if z=x then [code [y]] else [] := by cases z <;> cases x <;> cases y <;> decide
theorem checkR_ok (z x y:Bool) : run (checkR z) (code [y,x]) =
    if z=x then [code [y]] else [] := by cases z <;> cases x <;> cases y <;> decide
def checkLast (x:Bool) : List Cmd := [(1,x.toNat)]
theorem checkLast_ok (z x:Bool) : run (checkLast z) (code [x]) =
    if z=x then [[1,0]] else [] := by cases z <;> cases x <;> decide
end Strand
namespace Strand
def bridge : List Cmd := [(0,0),(0,2),(0,3),(0,4),(0,5),(2,1),(0,3),(0,4),(0,5),(2,1),(1,5),(1,9)]
def dual : List Cmd := lift 8 bridge ++ [(1,7),(1,6),(1,5),(1,4),(1,3),(1,2),(1,1),(1,0)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem dual_ok (x y:Bool) : run dual (code [x,y]) =
   if x || y then [code [x && y]] else [] := by cases x <;> cases y <;> decide
def two : List Cmd := lift 12 bridge ++ [(1,11),(1,10),(1,9),(1,8),(1,7),(1,6),(1,5),(1,4),(1,3),(1,2),(1,1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem two_ok (x y z:Bool) : run two (code [x,y,z]) =
   if x.toNat+y.toNat+z.toNat=2 then [[1,0]] else [] := by cases x <;> cases y <;> cases z <;> decide
end Strand
namespace Strand

def box (l r a:M) := l ++ a.map (·+l.length) ++ r.map (·+(a.length+l.length))
@[simp] theorem blen (l r a:M) : (box l r a).length = a.length + l.length + r.length := by
 simp [box];omega
theorem takeB (l r a:M) {i:Nat} (h:i≤a.length) :
    (box l r a).take (i+l.length) = l ++ (a.take i).map (·+l.length) := by
 unfold box
 rw [List.take_append_of_le_length (by simp;omega),List.take_append,List.take_of_length_le (by omega)]
 simp
theorem dropB (l r a:M) {i:Nat} (h:i≤a.length) :
    (box l r a).drop (i+l.length) = (a.drop i).map (·+l.length) ++ r.map (·+(a.length+l.length)) := by
 unfold box
 rw [List.drop_append_of_le_length (by simp;omega),List.drop_append,List.drop_eq_nil_of_le (by omega)]
 simp
theorem getB (l r a:M) {i:Nat} (h:i<a.length) :
    ((box l r a)[i+l.length]?).getD 0 = a[i] + l.length := by
 unfold box
 rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega)]
 simp [List.getElem?_eq_getElem h]
theorem cup_len (a:M) (i:Nat) : (cup i a).length = a.length + 2 := by
 simp [cup];omega
theorem cap_len {a b:M} {i:Nat} (h:cap i a = some b) : b.length+2=a.length := by
 unfold cap at h
 dsimp only at h
 split at h
 · contradiction
 · simp only [Option.some.injEq] at h
   subst b
   simp;omega
set_option maxHeartbeats 1000000 in
theorem cupB {l:M} (r a:M) {i:Nat} (hl:∀x∈l,x<l.length) (h:i≤a.length) :
  cup (i+l.length) (box l r a) = box l r (cup i a) := by
 let u := fun i j : Nat => if i ≤ j then j+2 else j
 have fl : l.map (u (i+l.length)) = l := by
   refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
   intro x hx;specialize hl x hx;simp [u,show ¬i+l.length≤x by omega]
 have fa : u (i+l.length) ∘ (·+l.length) = (·+l.length) ∘ u i := by
   funext x;simp only [Function.comp_apply,u];split_ifs <;> omega
 have fr : u (i+l.length) ∘ (·+(a.length+l.length)) = (·+((a.length+2)+l.length)) := by
   funext x;simp only [Function.comp_apply,u];split_ifs <;> omega
 change (List.take _ (box l r a)).map (u _) ++ [i+l.length+1,i+l.length] ++ (List.drop _ (box l r a)).map (u _) = _
 rw [takeB _ _ _ h,dropB _ _ _ h]
 unfold box
 rw [cup_len]
 simp only [List.map_append,List.map_map,fl,fa,fr,List.append_assoc]
 simp [cup,u,Function.comp_def,Nat.add_right_comm i 1 l.length]
set_option maxHeartbeats 2500000 in
theorem capB {l:M} (r a:M) {i:Nat} (hl:∀x∈l,x<l.length) (h:i+2≤a.length) :
  cap (i+l.length) (box l r a) = (cap i a).map (box l r) := by
 have hi : i<a.length := by omega
 have hj : i+1<a.length := by omega
 let g := fun (i x y j:Nat) => if j=i then y else if j=i+1 then x else j
 let f := fun (i x y:Nat) => (fun j => if i+2≤j then j-2 else j) ∘ (g i x y)
 let big := f (i+l.length) (a[i]+l.length) (a[i+1]+l.length)
 let small := f i a[i] a[i+1]
 have fl : l.map big = l := by
   refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
   intro x hx;specialize hl x hx
   simp [big,f,g,show ¬x=i+l.length by omega,show ¬x=i+l.length+1 by omega,
     show ¬i+l.length+2≤x by omega]
 have fa : big ∘ (·+l.length) = (·+l.length) ∘ small := by
   funext x
   have shift : g (i+l.length) (a[i]+l.length) (a[i+1]+l.length) (x+l.length) =
      g i a[i] a[i+1] x + l.length := by unfold g;split_ifs <;> omega
   simp only [Function.comp_apply,big,small,f,shift]
   split_ifs <;> omega
 have fr : big ∘ (·+(a.length+l.length)) = (·+(a.length-2+l.length)) := by
   funext x;simp only [Function.comp_apply,big,f,g];split_ifs <;> omega
 unfold cap
 simp only [show i+l.length+1=i+1+l.length by omega,
      show i+l.length+2=i+2+l.length by omega,getB l r a hi,getB l r a hj,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,blen,
      Nat.add_left_inj,ge_iff_le,show ¬a.length+l.length+r.length ≤ i+1+l.length by omega,
      show ¬a.length ≤ i+1 by omega,false_or]
 split
 · rfl
 · rw [Option.map_some]
   simp only [show i+1+l.length=i+l.length+1 by omega,show i+2+l.length=i+l.length+2 by omega]
   change some (((box l r a).take (i+l.length) ++ (box l r a).drop (i+l.length+2)).map big) =
     some (box l r ((a.take i ++ a.drop (i+2)).map small))
   rw [show i+l.length+2=i+2+l.length by omega,takeB _ _ _ hi.le,dropB _ _ _ h]
   have eq : ((a.take i ++ a.drop (i+2)).map small).length = a.length-2 := by simp;omega
   unfold box
   rw [eq]
   simp only [List.map_append,List.map_map,fl,fa,fr,List.append_assoc]
theorem turnB {l:M} (r a:M) {i j:Nat} (hl:∀x∈l,x<l.length)
    (hi:i+4≤a.length) (hj:j+4≤a.length) :
    turn (i+l.length) (j+l.length) (box l r a) = (turn i j a).map (box l r) := by
 unfold turn
 rw [capB r a hl (show i+2≤a.length by omega)]
 cases h:cap i a with
 | none => rfl
 | some b =>
   have hb:=cap_len h
   simp only [Option.map_some,Option.bind_some]
   rw [capB r b hl (show i+2≤b.length by omega)]
   cases h':cap i b with
   | none => rfl
   | some c =>
     have hc:=cap_len h'
     simp only [Option.map_some,Function.comp_apply]
     rw [cupB r c hl (show j≤c.length by omega),cupB r (cup j c) hl (show j≤(cup j c).length by rw [cup_len];omega)]
theorem turn_len {a b:M} {i j:Nat} (h:turn i j a = some b) : b.length=a.length := by
 unfold turn at h
 cases hb:cap i a with
 | none => simp [hb] at h
 | some c =>
   have ec:=cap_len hb
   cases hc:cap i c with
   | none => simp [hb,hc] at h
   | some d =>
     have ed:=cap_len hc
     simp only [hb,hc,Option.bind_some,Option.map_some,Option.some.injEq,Function.comp_apply] at h
     subst b
     rw [cup_len,cup_len];omega
end Strand
namespace Strand
def room (q:Cmd) := if q.1=0 then q.2 else if q.1=1 then q.2+2 else q.2+5
def afterQ (q:Cmd) (n:Nat) := if q.1=0 then n+2 else if q.1=1 then n-2 else n
def fits : List Cmd → Nat → Bool
 | [],_ => true
 | q::s,n => decide (room q ≤ n) && fits s (afterQ q n)
theorem stepB {l:M} (r a:M) (q:Cmd) (hl:∀x∈l,x<l.length) (h:room q≤a.length) :
  step (q.1,q.2+l.length) (box l r a) = (step q a).map (box l r) := by
 unfold step
 by_cases h0:q.1=0
 · simp [room,h0] at h
   simp [h0,h,cupB _ _ hl h,show q.2+l.length≤a.length+l.length+r.length by omega]
 by_cases h1:q.1=1
 · simp [room,h0,h1] at h
   simp [h1,capB r a hl h,Option.toList_map]
 simp [room,h0,h1] at h
 have h4:q.2+4≤a.length:=by omega
 show (if _ then _ else _) = _
 simp only [h0,h1,if_false,blen,h,if_true,show q.2+l.length+5≤a.length+l.length+r.length by omega,
   show q.2+l.length+1=q.2+1+l.length by omega,turnB r a hl h4 (show q.2+1+4≤a.length by omega),
   turnB r a hl (show q.2+1+4≤a.length by omega) h4,Option.toList_map,List.map_append]
theorem step_len {a b:M} {q:Cmd} (h:b∈step q a) : b.length=afterQ q a.length := by
 unfold step at h
 unfold afterQ
 split at h
 · rename_i he
   split at h
   · simp only [List.mem_singleton] at h
     subst b;simp [he,cup_len]
   · contradiction
 · rename_i hn
   split at h
   · rename_i he
     have hh:=cap_len (Option.mem_toList.mp h)
     simp [he];omega
   · rename_i he
     split at h
     · rcases List.mem_append.mp h with h|h <;>
         simpa [hn,he] using turn_len (Option.mem_toList.mp h)
     · contradiction
theorem run_box {l:M} (r:M) {a:M} {s:List Cmd} (hl:∀x∈l,x<l.length) (h:fits s a.length) :
    run (lift l.length s) (box l r a) = (run s a).map (box l r) := by
 induction s generalizing a with
 | nil => rfl
 | cons q s ih =>
   simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
   rw [show lift l.length (q::s)=(q.1,q.2+l.length)::lift l.length s by rfl,run,run,stepB r a q hl h.1,
     List.flatMap_map,List.map_flatMap]
   simp only [List.flatMap_def]
   apply congrArg List.flatten
   apply List.map_congr_left
   intro b hb
   apply ih
   rw [step_len hb]
   exact h.2
end Strand
namespace Strand
@[simp] theorem code_len (x:List Bool) : (code x).length=4*x.length := by
 induction x with
 | nil => rfl
 | cons b x ih => cases b <;> simp [code, ih] <;> omega
theorem code_good (x:List Bool) : ∀i∈code x,i<(code x).length := by
 induction x with
 | nil => simp [code]
 | cons b x ih =>
   intro i hi
   rw [code_len,List.length_cons]
   rw [code] at hi
   rcases List.mem_append.mp hi with hl|hr
   · cases b <;> simp at hl <;> omega
   · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr
     specialize ih y hy
     rw [code_len] at ih;omega
theorem code_append (x y:List Bool) : code (x++y)=code x++(code y).map (·+(code x).length) := by
 induction x with
 | nil => simp [code]
 | cons b x ih =>
   rw [List.cons_append,code,ih]
   have h : (·+4) ∘ (·+(code x).length) = fun n:Nat => n+(code (b::x)).length := by
     funext n;simp only [Function.comp_apply,code_len,List.length_cons];omega
   rw [List.map_append,List.map_map,h,←List.append_assoc]
   rfl
theorem code_box (x y z:List Bool) : box (code x) (code z) (code y)=code (x++y++z) := by
 rw [code_append,code_append]
 unfold box
 simp [Nat.add_comm]
theorem context (x z y : List Bool) (s:List Cmd) (v:List (List Bool))
   (h:fits s (4*y.length)) (e:run s (code y)=v.map code) :
   run (lift (4*x.length) s) (code (x++y++z)) = v.map (fun k=>code (x++k++z)) := by
 rw [←code_box,←code_len,run_box _ (code_good x) (by simpa using h),e,List.map_map]
 simp [Function.comp_def,code_box]
end Strand
namespace Strand
def constBit (b:Bool) : List Cmd := [(0,0),(0,1+b.toNat)]
theorem const_ok (x:Bool) : run (constBit x) [] = [code [x]] := by cases x <;> decide
def kill : List Cmd := add ++ checkLast true
theorem kill_ok (x y:Bool) : run kill (code [x,y]) = if x=y then [] else [[1,0]] := by
 cases x <;> cases y <;> decide
def killL := kill ++ [(1,1)]
theorem killL_ok (x y z:Bool) : run killL (code [x,y,z]) = if x=y then [] else [code [z]] := by
 cases x <;> cases y <;> cases z <;> decide
def killR := lift 4 kill ++ [(1,3)]
theorem killR_ok (x y z:Bool) : run killR (code [z,x,y]) = if x=y then [] else [code [z]] := by
 cases x <;> cases y <;> cases z <;> decide
theorem run_append (s t: List Cmd) (a:M) : run (s++t) a = (run s a).flatMap (run t) := by
 induction s generalizing a with
 | nil => simp [run]
 | cons c s ih =>
   simp only [List.cons_append,run,List.flatMap_assoc]
   exact congrArg (fun f => (step c a).flatMap f) (funext ih)
theorem contextOne (x z y v: List Bool) (s:List Cmd)
   (h:fits s (4*y.length)) (e:run s (code y)=[code v]) :
   run (lift (4*x.length) s) (code (x++y++z)) = [code (x++v++z)] :=
 context x z y s [v] h e
theorem contextFail (x z y:List Bool) (s:List Cmd)
   (h:fits s (4*y.length)) (e:run s (code y)=[]) :
   run (lift (4*x.length) s) (code (x++y++z)) = [] :=
 context x z y s [] h e
end Strand
namespace Strand
abbrev B := List Bool
abbrev S := B → ℕ
abbrev Op := S → S
def c (f:S) (xs:B) := match xs with | a::b::t => if a=b then f t else 0 | _ => 0
def m (f:S) (t:B) := f (false::false::t) + f (true::true::t)
def r (o:Op) (f:S) (xs:B) := match xs with | [] => 0 | h::t => o (fun z=>f (h::z)) t
def t (b:Bool) (f:S) := if b then r (c ∘ c) (m (m f)) else c (c (r (m ∘ m) f))
abbrev sh (i:Nat) (o:Op) := r^[i] o
def E := c ∘ m
def pull (b:Bool) (f:S) : S := fun z=>f (b::z)
def Sup (n:Nat) (f:S) := ∀z:B,z.length<n→f z=0
theorem snoc (i:Nat) (u:Op) : sh (i+1) u = r (sh i u) := Function.iterate_succ_apply' ..
theorem addsh (i k:Nat) (u:Op) : sh (i+k) u = sh i (sh k u) := Function.iterate_add_apply ..
theorem atC (i:Nat) (u:Op) (f:S) (b:Bool) (z:B) :
  sh (i+1) u f (b::z)=sh i u (pull b f) z := by rw [snoc]; rfl
theorem atN (i:Nat) (u:Op) (f:S) : sh (i+1) u f []=0 := by rw [snoc];rfl
theorem comp (i:Nat) (u v:Op) (f:S) :
  sh i (u ∘ v) f = sh i u (sh i v f) := by
 induction i generalizing f with
 | zero => rfl
 | succ i ih =>
   funext z;cases z with
   | nil => simp only [atN]
   | cons a z =>
     rw [atC,atC,ih]
     congr 1
     funext k
     exact (atC i v f a k).symm
theorem Sup.pull {n:Nat} {f:S} (h:Sup (n+1) f) (b:Bool) : Sup n (Strand.pull b f) :=
 fun z hz=>h (b::z) (by simpa using hz)
theorem Sup.zero {n:Nat} {f:S} (h:Sup (n+1) f) : f []=0 := h [] (by simp)
theorem cup_sup {n i:Nat} {f:S} (h:Sup n f) (hi:i≤n) : Sup (n+2) (sh i c f) := by
 induction i generalizing n f with
 | zero =>
   intro z hz
   match z with
   | [] | [_] => rfl
   | a::b::z =>
     change (if a=b then f z else 0) = 0
     simp [h z (by simpa using hz)]
 | succ i ih =>
   cases n with
   | zero => omega
   | succ n =>
     intro z hz;cases z with
     | nil => exact atN ..
     | cons a z => rw [atC]; exact ih (h.pull a) (by omega) z (by simpa using hz)
theorem cap_sup {n i:Nat} {f:S} (h:Sup (n+2) f) (hi:i≤n) : Sup n (sh i m f) := by
 induction i generalizing n f with
 | zero =>
   intro z hz
   change f (false::false::z)+f (true::true::z)=0
   simp [h _ (by simp;omega : (false::false::z).length<n+2),
     h _ (by simp;omega : (true::true::z).length<n+2)]
 | succ i ih =>
   cases n with
   | zero => omega
   | succ n =>
     intro z hz;cases z with
     | nil => exact atN ..
     | cons a z => rw [atC];exact ih (h.pull a) (by omega) z (by simpa using hz)
theorem snakes {n i:Nat} {f:S} (h:Sup (n+1) f) (hi:i≤n) :
   sh i m (sh (i+1) c f) = f ∧ sh (i+1) m (sh i c f) = f := by
 induction i generalizing n f with
 | zero =>
    constructor <;> funext z <;> cases z with
    | nil => simp [sh,r,c,m,h.zero]
    | cons a z => cases a <;> simp [sh,r,c,m]
 | succ i ih =>
   cases n with
   | zero => omega
   | succ n =>
     constructor <;> funext z <;> cases z with
     | nil => simp only [atN,h.zero]
     | cons a z =>
       rw [atC]
       have eq (k:Nat) : pull a (sh (k+1) c f) = sh k c (pull a f) := funext (atC k c f a)
       rw [eq]
       first | exact congrFun (ih (h.pull a) (by omega)).1 z
             | exact congrFun (ih (h.pull a) (by omega)).2 z
end Strand
namespace Strand
def Reg (o:Op) := o 0 = 0
theorem cz : Reg c := by
 funext z
 match z with
 | [] | [_] => rfl
 | _::_::_ => simp [c]
theorem mz : Reg m := by funext z;simp [m]
theorem rz {o:Op} (h:Reg o) : Reg (r o) := by
 funext z; cases z with
 | nil => rfl
 | cons a b => exact congrFun (show o 0=0 from h) b
theorem compz {u v:Op} (hu:Reg u) (hv:Reg v) : Reg (u ∘ v) :=
 (congrArg u (show v 0 = 0 from hv)).trans hu
theorem shiftz {o:Op} (h:Reg o) (i:Nat) : Reg (sh i o) := by
 induction i with
 | zero => exact h
 | succ i ih => rw [snoc];exact rz ih
theorem Ez : Reg E := compz cz mz
theorem tz (b:Bool) : Reg (t b) := by
 cases b
 · exact compz (compz cz cz) (rz (compz mz mz))
 · exact compz (rz (compz cz cz)) (compz mz mz)
theorem across {u:Op} (h:Reg u) (i:Nat) (f:S) : sh (i+2) u (c f)= c (sh i u f) := by
 rw [snoc,snoc]
 funext z
 match z with
 | [] | [_] => rfl
 | a::b::z =>
   by_cases hab:a=b
   · simp [r,c,hab]
   · simp [r,c,hab];exact congrFun (show sh i u 0=0 from shiftz h i) z
theorem through {u:Op} (h:Reg u) (i k:Nat) (f:S) :
  sh (i+2*k) u (c^[k] f) = c^[k] (sh i u f) := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Nat.mul_succ,←Nat.add_assoc i,Function.iterate_succ_apply',across h,ih,Function.iterate_succ_apply']
theorem switch_formula (b:Bool) (i:Nat) (f:S) :
   sh i (t b) f =
    if b then sh (i+1) c (sh (i+1) c (sh i m (sh i m f)))
    else sh i c (sh i c (sh (i+1) m (sh (i+1) m f))) := by
 cases b
 · change sh i ((c ∘ c) ∘ r (m ∘ m)) f = _
   simp only [Bool.false_eq_true,if_false,comp]
   rw [←show sh (i+1) (m ∘ m) = sh i (r (m ∘ m)) from Function.iterate_succ_apply ..,comp]
 · change sh i (r (c ∘ c) ∘ (m ∘ m)) f = _
   simp only [if_true,comp]
   rw [←show sh (i+1) (c ∘ c) = sh i (r (c ∘ c)) from Function.iterate_succ_apply ..,comp]
theorem switch_sup {i n:Nat} {f:S} (h:Sup n f) (hi:i+5≤n) (b:Bool) :
  Sup n (sh i (t b) f) := by
 obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (show 4≤n by omega)
 rw [Nat.add_comm] at hj;subst n
 rw [switch_formula]
 split <;> exact cup_sup (cup_sup (cap_sup (cap_sup h (by omega)) (by omega)) (by omega)) (by omega)
end Strand
namespace Strand
abbrev G := Bool × Nat
abbrev Word := List G
def act (a:S×B) (q:G) : S×B :=
 (sh q.2 (if q.1 then t (a.2.headD false) else E) a.1,if q.1 then a.2.tail else a.2)
def actV (a:S×B) (q:Cmd) : S×B :=
 if q.1=0 then (sh q.2 c a.1,a.2) else
 if q.1=1 then (sh q.2 m a.1,a.2) else act a (true,q.2)
def up (k i:Nat) : Word := (List.range i).map fun j=>(false,(j+1)+2*k)
def down (k i:Nat) : Word := (List.range (i+1)).reverse.map fun j=>(false,j+2*k)
theorem iterE (i k:Nat) (f:S) (bs:B) :
  act (c^[k] f,bs) (false,i+2*k) = (c^[k] (sh i c (sh i m f)),bs) := by
 change (sh (i+2*k) E (c^[k] f),bs) = _
 rw [through Ez,show E = c ∘ m from rfl,comp]
theorem up_ok {n i:Nat} {f:S} (k:Nat) (bs:B) (h:Sup n f) (hi:i≤n) :
  (up k i).foldl act (c^[k+1] f,bs) = (c^[k] (sh i c f),bs) := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [show up k (i+1)=up k i++[(false,i+1+2*k)] by simp [up,List.range_succ],
      List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil,iterE]
   obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le (show 1≤n by omega)
   rw [Nat.add_comm] at eq;subst n
   rw [(snakes (i:=i) h (by omega)).2]
theorem down_ok {n i:Nat} {f:S} (k:Nat) (bs:B) (h:Sup (n+2) f) (hi:i≤n) :
  (down k i).foldl act (c^[k] f,bs) = (c^[k+1] (sh i m f),bs) := by
 induction i generalizing f with
 | zero =>
   change act (c^[k] f,bs) (false,0+2*k) = _
   rw [iterE]
   rfl
 | succ i ih =>
   rw [show down k (i+1)=(false,i+1+2*k)::down k i by simp [down,List.range_succ],
       List.foldl_cons,iterE,ih (cup_sup (cap_sup h hi) hi) (by omega)]
   obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le (show 1≤n by omega)
   rw [Nat.add_comm] at eq;subst n
   rw [(snakes (i:=i) (cap_sup h hi) (by omega)).1]
def Gfits (w:Nat) (g:Word) := ∀ q∈g, q.2+(if q.1 then 5 else 2)≤w
theorem up_fits {n i:Nat} (k:Nat) (hi:i≤n) : Gfits (n+2*(k+1)) (up k i) := by
 intro q h;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
 simp at hj ⊢;omega
theorem down_fits {n i:Nat} (k:Nat) (hi:i+2≤n) : Gfits (n+2*k) (down k i) := by
 intro q h;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
 simp at hj ⊢;omega
end Strand
namespace Strand
def lastG (l:List Nat) : Word := l.map fun i=>(false,2*i+1)
def finish (k:Nat) := lastG (List.range k)
theorem finish_fits (k:Nat) : Gfits (2+2*k) (finish k) := by
 intro q h;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h
 simp at hj ⊢;omega
theorem linearE (i:Nat) (f g:S) : sh i E (f+g) = sh i E f + sh i E g := by
 induction i generalizing f g with
 | zero =>
   funext z
   match z with
   | [] | [_] => rfl
   | a::b::z =>
     by_cases h:a=b
     · simp [sh,E,c,m,h];omega
     · simp [sh,E,c,h]
 | succ i ih =>
   funext z;cases z with
   | nil => simp [atN]
   | cons a z =>
     rw [Pi.add_apply,atC,atC,atC]
     exact congrFun (ih (pull a f) (pull a g)) z
theorem m_thru (i:Nat) (f:S) : m (sh (i+2) E f) = sh i E (m f) := by
 funext z
 unfold m
 rw [atC,atC,atC,atC]
 change sh i E (pull false (pull false f)) z + sh i E (pull true (pull true f)) z = _
 exact congrFun (linearE i (pull false (pull false f)) (pull true (pull true f))).symm z
theorem m_rest (l:List Nat) (f:S) (bs:B) :
   m (((lastG (l.map Nat.succ)).foldl act (f,bs)).1) =
    ((lastG l).foldl act (m f,bs)).1 := by
 induction l generalizing f with
 | nil => rfl
 | cons i l ih =>
   change m (((lastG (l.map Nat.succ)).foldl act (sh (2*(i+1)+1) E f,bs)).1) =
         ((lastG l).foldl act (sh (2*i+1) E (m f),bs)).1
   rw [ih,show 2*(i+1)+1=2*i+1+2 by omega,m_thru]
theorem last_sup {f:S} (h:Sup 2 f) (k:Nat) : Sup (2*k+2) (c^[k] f) := by
 induction k with
 | zero => exact h
 | succ k ih =>
   rw [Nat.mul_succ,Function.iterate_succ_apply']
   exact cup_sup ih (Nat.zero_le _)
theorem finish_ok {f:S} (h:Sup 2 f) (k:Nat) (bs:B) :
   m^[k+1] (((finish k).foldl act (c^[k] f,bs)).1) = m f := by
 induction k with
 | zero => rfl
 | succ k ih =>
   have p := last_sup h k
   rw [show finish (k+1)=(false,1)::lastG ((List.range k).map Nat.succ) by
       simp [finish,lastG,List.range_succ_eq_map],
       List.foldl_cons,Function.iterate_succ_apply,Function.iterate_succ_apply' c]
   change m^[k+1] (m (((lastG ((List.range k).map Nat.succ)).foldl act
     (sh 1 E (c (c^[k] f)),bs)).1)) = m f
   have e:= snakes (i:=0) p (by omega)
   rw [m_rest,show E = c ∘ m from rfl,comp]
   have q := e.2
   change sh 1 m (c _) = _ at q
   rw [q]
   have q' := e.1
   change m (sh 1 c _) = _ at q'
   rw [q']
   exact ih
end Strand
namespace Strand
def pads (q:Cmd) (k:Nat) := if q.1=0 then k-1 else if q.1=1 then k+1 else k
def lowerOne (q:Cmd) (k:Nat) : Word :=
 if q.1=0 then up (k-1) q.2 else if q.1=1 then down k q.2 else [(true,q.2+2*k)]
def lower : List Cmd → Nat → Word
 | [],k => finish k
 | q::s,k => lowerOne q k ++ lower s (pads q k)
def finalN (s:List Cmd) (n:Nat) := s.foldl (fun n q=>afterQ q n) n
def pad (k:Nat) (a:S×B) : S×B := (c^[k] a.1,a.2)
theorem dims {n k:Nat} {q:Cmd} (hk:0<k) (h:room q≤n) :
   afterQ q n + 2*pads q k = n+2*k ∧ k-1≤pads q k ∧ Gfits (n+2*k) (lowerOne q k) := by
 cases k with
 | zero => contradiction
 | succ k =>
   by_cases h0:q.1=0
   · simp only [room,h0,if_true,afterQ,pads,lowerOne,Nat.succ_sub_one] at h ⊢
     exact ⟨by omega, le_rfl, up_fits k h⟩
   by_cases h1:q.1=1
   · simp only [room,h0,h1,Nat.one_ne_zero,if_false,if_true,afterQ,pads,lowerOne,Nat.succ_sub_one] at h ⊢
     exact ⟨by omega,by omega,down_fits _ h⟩
   simp only [room,h0,h1,if_false,afterQ,pads,lowerOne,Nat.succ_sub_one] at h ⊢
   refine ⟨trivial,by omega,?_⟩
   intro x hx
   rw [List.mem_singleton] at hx
   subst x;simp;omega
theorem lowerOne_ok {k n:Nat} {a:S×B} {q:Cmd} (hk:0<k) (h:room q ≤ n) (ha:Sup n a.1) :
   (lowerOne q k).foldl act (pad k a) = pad (pads q k) (actV a q) ∧
   Sup (afterQ q n) (actV a q).1 := by
 cases k with
 | zero => contradiction
 | succ k =>
   by_cases h0:q.1=0
   · simp only [room,h0,if_true,afterQ,pads,lowerOne,Nat.succ_sub_one,actV] at h ⊢
     exact ⟨up_ok k a.2 ha h,cup_sup ha h⟩
   by_cases h1:q.1=1
   · simp only [room,h0,h1,Nat.one_ne_zero,if_false,if_true,afterQ,pads,lowerOne,Nat.succ_sub_one,actV] at h ⊢
     obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
     rw [Nat.add_comm] at hj;subst n
     rw [Nat.add_sub_cancel]
     exact ⟨down_ok (k+1) a.2 ha (by omega),cap_sup ha (by omega)⟩
   simp only [room,h0,h1,if_false,afterQ,pads,lowerOne,Nat.succ_sub_one,actV] at h ⊢
   refine ⟨?_,switch_sup ha h _⟩
   simp only [List.foldl_cons,List.foldl_nil,act,pad,if_true,through (tz _)]
def count (w:Nat) (p:Word) (a:S×B) := m^[w/2] (p.foldl act a).1
theorem norm {s:List Cmd} {k n:Nat} {a:S×B} (hk:s.length≤k)
   (h:fits s n) (hf:finalN s n=2) (ha:Sup n a.1) :
   Gfits (n+2*k) (lower s k) ∧
   count (n+2*k) (lower s k) (pad k a) = m (s.foldl actV a).1 := by
 induction s generalizing n k a with
 | nil =>
   change n=2 at hf;subst n
   refine ⟨finish_fits k,?_⟩
   unfold count
   rw [show (2+2*k)/2=k+1 by omega]
   exact finish_ok ha k a.2
 | cons q s ih =>
   simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
   simp only [List.length_cons] at hk
   obtain ⟨e,lo,fit⟩:=dims (k:=k) (by omega) h.1
   obtain ⟨eq,hv⟩:=lowerOne_ok (k:=k) (by omega) h.1 ha
   have res:=ih (k:=pads q k) (by omega) h.2 hf hv
   rw [e] at res
   constructor
   · intro x hx;rw [lower,List.mem_append] at hx
     exact hx.elim (fit x) (res.1 x)
   · unfold count;rw [lower,List.foldl_append,eq]
     exact res.2
def top (s:List Cmd) := lower s (s.length+1)
def width (s:List Cmd) := 2*(s.length+1)
def emptyS : S := fun z=>if z=[] then 1 else 0
def fixedCount (w:Nat) (g:Word) (bs:B) := count w g (c^[w/2] emptyS,bs) []
def rawCount (s:List Cmd) (bs:B) := m (s.foldl actV (emptyS,bs)).1 []
theorem lower_ok {s:List Cmd} (h:fits s 0) (hf:finalN s 0=2) :
   2≤width s ∧ width s%2=0 ∧ Gfits (width s) (top s) ∧
   ∀bs:B, fixedCount (width s) (top s) bs = rawCount s bs := by
 have d (bs:B):=norm (a:=(emptyS,bs)) (k:=s.length+1) (by omega) h hf (by intro z hz;omega)
 simp only [Nat.zero_add] at d
 refine ⟨by unfold width;omega,by unfold width;omega,(d []).1,?_⟩
 intro bs
 unfold fixedCount
 rw [show width s / 2=s.length+1 by unfold width;omega]
 exact congrFun (d bs).2 []
end Strand
end

section
namespace Circuit
open Strand
abbrev B := List Bool
inductive Cell where
 | left | mid | right | pair | plus | dual | test (b : Bool)
 deriving DecidableEq,Repr
open Cell
abbrev C := List (ℕ × Cell)
def arity : Cell → ℕ
 | .pair => 0
 | .plus | .dual | .test _ => 2
 | _ => 1
def effect : Cell → B → List B
 | .left,[x] => [[!x,x,x]]
 | .mid,[x] => [[x,!x,x]]
 | .right,[x] => [[x,x,!x]]
 | .pair,[] => [[false,true],[true,false]]
 | .plus,[x,y] => if x && y then [] else [[x||y]]
 | .dual,[x,y] => if x || y then [[x&&y]] else []
 | .test b,[x,y] => if b=x then [[y]] else []
 | _,_ => []
def emit : Cell → List Cmd
 | .left => fan freeAABB
 | .mid => fan freeABAB
 | .right => fan freeABBA
 | .pair => free2
 | .plus => Strand.add
 | .dual => Strand.dual
 | .test b => checkL b
def wire (q:ℕ × Cell) := Strand.lift (4*q.1) (emit q.2)
def put (q:ℕ × Cell) (x:B) :=
 (effect q.2 ((x.drop q.1).take (arity q.2))).map
   (fun v => x.take q.1 ++ v ++ (x.drop q.1).drop (arity q.2))
def calcB : C → B → List B
 | [],x => [x]
 | q::s,x => (put q x).flatMap (calcB s)
def move (i:ℕ) (s:C) : C := s.map fun q => (q.1+i,q.2)
def dualrail (x:B) := x.flatMap fun b => [b,!b]
def erase : C := [(0,.plus),(0,.test true)]
def ok : C := [(0,.mid),(3,.mid),(2,.dual),(1,.plus),(1,.plus),(1,.test true)]
def band : C := [(4,.pair),(4,.mid),(3,.plus),(3,.right),(2,.dual),(1,.plus)] ++
  move 1 ok ++ [(0,.dual)] ++ move 1 erase ++ erase
def flip : C := [(0,.left)] ++ move 2 erase
def nand : C := band ++ flip
def xorC : C := [(0,.mid),(4,.mid)] ++ move 2 nand ++ [(2,.mid)] ++ nand ++ move 2 nand ++ nand
def xLeft : C := [(0,.mid)] ++ move 2 xorC
def xRight : C := [(2,.mid)] ++ xorC
def swap : C := xLeft ++ xRight ++ xLeft
def impl : Sweep.Op → C
 | .neg => flip
 | .band => band
 | .dup => [(0,.mid)]
 | .swap => swap
 | .drop => erase
 | .push b => [(0,.pair),(0,.mid),(0,.test b),(0,.test (!b))]
 | .guess => [(0,.pair)]
 | .verify => [(0,.test true),(0,.test false)]
def eval (p:C) (x:B) := calcB p (dualrail x ++ [false])
def out (x:B) := [dualrail x ++ [false]]
end Circuit
end

section
namespace Circuit
open Strand
def result : Cell → ℕ
 | .left | .mid | .right => 3
 | .pair => 2
 | _ => 1
def valid : C → ℕ → Bool
 | [],_ => true
 | (i,c)::s,n => decide (i+arity c ≤ n) && valid s (n-arity c+result c)
theorem room_emit (c:Cell) : fits (emit c) (4*arity c) := by
 cases c <;> try decide
 case test b => cases b <;> decide
theorem len_two {x:B} (h:x.length=2) : ∃ b d, x=[b,d] := by
 match x with
 | [] => simp at h
 | [b] => simp at h
 | b::d::q =>
   simp at h
   exact ⟨b,d,by simp [h]⟩
theorem emit_ok (c:Cell) (x:B) (h:x.length=arity c) :
 run (emit c) (code x)=(effect c x).map code := by
 cases c <;> simp only [arity] at h
 · obtain ⟨b,rfl⟩:=List.length_eq_one_iff.mp h
   exact Strand.left b
 · obtain ⟨b,rfl⟩:=List.length_eq_one_iff.mp h
   exact Strand.mid b
 · obtain ⟨b,rfl⟩:=List.length_eq_one_iff.mp h
   exact Strand.right b
 · simp only [List.length_eq_zero_iff] at h
   subst x;exact Strand.pair
 · obtain ⟨b,d,rfl⟩:=len_two h
   rw [emit,add_ok,effect];split <;> rfl
 · obtain ⟨b,d,rfl⟩:=len_two h
   rw [emit,dual_ok,effect];split <;> rfl
 · obtain ⟨b,d,rfl⟩:=len_two h
   rw [emit,checkL_ok,effect];split <;> rfl
theorem effect_len (c:Cell) (x y:B) (h:y∈effect c x) :
 y.length=result c := by
 unfold effect at h
 split at h <;> (try split_ifs at h) <;> simp [result] at * <;> grind
theorem in_context (c:Cell) (x:B) (i:ℕ) (h:i+arity c≤x.length) :
 run (wire (i,c)) (code x)=(put (i,c) x).map code := by
 let a := (x.drop i).take (arity c)
 have ha : a.length=arity c := by simp [a];omega
 have k := Strand.context (x.take i) ((x.drop i).drop (arity c)) a (emit c)
     (effect c a) (by rw [ha]; exact room_emit c) (emit_ok c a ha)
 have eq : (x.take i).length=i := by simp; omega
 rw [eq,List.append_assoc,show a++(x.drop i).drop (arity c)=x.drop i from List.take_append_drop ..,
    List.take_append_drop] at k
 simpa only [wire,put,List.map_map,Function.comp_def] using k
theorem translated (p:C) (x:B) (h:valid p x.length) :
 run (p.flatMap wire) (code x)=(calcB p x).map code := by
 induction p generalizing x with
 | nil => rfl
 | cons q p ih =>
   rcases q with ⟨i,c⟩
   simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
   rw [List.flatMap_cons,run_append,in_context _ _ _ h.1,calcB,
       List.flatMap_map,List.map_flatMap]
   simp only [List.flatMap_def]
   apply congrArg List.flatten
   apply List.map_congr_left
   intro y hy
   apply ih
   simp only [put,List.mem_map] at hy
   obtain ⟨z,hz,rfl⟩:=hy
   have e:=effect_len _ _ _ hz
   simp only [List.length_append,List.length_take,List.length_drop,e]
   convert h.2 using 2
   omega
end Circuit
end

section
namespace Circuit
open Strand
def inputs : Sweep.Op → ℕ
 | .neg | .dup | .drop | .verify => 1
 | .band | .swap => 2
 | .push _ | .guess => 0
def results (a b : Bool) : Sweep.Op → List B
 | .neg => [[!a]]
 | .dup => [[a,a]]
 | .drop => [[]]
 | .verify => if a then [[]] else []
 | .band => [[a&&b]]
 | .swap => [[b,a]]
 | .push t => [[t]]
 | .guess => [[false],[true]]
def arg (a b : Bool) (o : Sweep.Op) := [a,b].take (inputs o)
def tape (u:B) (z:Bool) := dualrail u ++ [z]
def block (o:Sweep.Op) := (impl o).flatMap wire
set_option maxRecDepth 25000 in
set_option maxHeartbeats 18000000 in
theorem valid_impl (o:Sweep.Op) :
 valid (impl o) (2*inputs o+1) := by
 cases o <;> try decide
 case push x => cases x <;> decide
set_option maxRecDepth 25000 in
set_option maxHeartbeats 24000000 in
theorem spec (o:Sweep.Op) :
 ∀a b z:Bool, calcB (impl o) (tape (arg a b o) z) = (results a b o).map (tape · z) := by
 cases o <;> try decide
 case push x => cases x <;> decide
@[simp] theorem tape_len (x:B) (z:Bool) : (tape x z).length=2*x.length+1 := by
 simp only [tape,dualrail,List.length_append,List.length_singleton]
 suffices (x.flatMap fun b => [b,!b]).length=2*x.length by omega
 induction x with
 | nil => rfl
 | cons y x ih => simp [ih];omega
theorem arg_len (a b:Bool) (o:Sweep.Op) : (arg a b o).length=inputs o := by
 cases o <;> rfl
theorem block_ok (o:Sweep.Op) (a b z:Bool) :
 run (block o) (code (tape (arg a b o) z)) = ((results a b o).map (tape · z)).map code := by
 rw [block,translated, spec]
 rw [tape_len,arg_len]; exact valid_impl o
end Circuit
end

section
namespace Circuit
open Strand
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem fitsB (o:Sweep.Op) : fits (block o) (4*(2*inputs o+1)) := by
 cases o <;> try decide
 case push b => cases b <;> decide
def enc (x:B) := code (tape x false)
def single (i:ℕ) (o:Sweep.Op) := Strand.lift (4*(2*i)) (block o)
@[simp] theorem dr_append (x y:B) : dualrail (x++y)=dualrail x++dualrail y := by
 simp [dualrail]
@[simp] theorem dr_length (x:B) : (dualrail x).length=2*x.length := by
 have h := tape_len x false
 simpa [tape] using h
theorem local_block (o:Sweep.Op) (a b:Bool) (p r:B) :
 run (single p.length o) (enc (p++arg a b o++r)) =
   (results a b o).map (fun v=>enc (p++v++r)) := by
 obtain ⟨z,t,ht⟩ : ∃z:Bool, ∃ t:B,tape r false=z::t := by
   cases he:tape r false with
   | nil => have h:=tape_len r false;rw [he] at h;simp at h
   | cons z t => exact ⟨z,t,rfl⟩
 have re (v:B):enc (p++v++r)=code (dualrail p++tape v z++t) := by
   unfold tape at ht
   simp only [enc,tape,dr_append,List.append_assoc,List.singleton_append,ht]
 simp only [re,single]
 have h := Strand.context (dualrail p) t _ _ _
     (by rw [tape_len,arg_len];exact fitsB o) (block_ok o a b z)
 rw [dr_length,List.map_map] at h
 exact h
def sizeOut : Sweep.Op → ℕ
 | .dup | .swap => 2
 | .drop | .verify => 0
 | _ => 1
theorem action_results (o:Sweep.Op) (a b:Bool) (s y:B) :
 Sweep.action o (arg a b o++s) y ↔ ∃v∈results a b o,y=v++s := by
 cases o <;> cases a <;> cases b <;>
   simp [Sweep.action,arg,inputs,results,Bool.exists_bool] <;> tauto
theorem bounded (o:Sweep.Op) (a b:Bool) (v:B) (h:v∈results a b o) :
 v.length=sizeOut o := by
 cases o <;> cases a <;> simp [results,sizeOut] at * <;> grind
theorem decomposition (o:Sweep.Op) (x:B) (h:inputs o≤x.length) :
 ∃ (a b:Bool) (s:B), x=arg a b o ++ s := by
 cases o <;> simp [inputs,arg] at *
 all_goals
   cases x with
   | nil => simp at *
   | cons a l =>
     cases l <;> simp at * <;> grind
end Circuit
end

section
namespace Circuit
open Strand
theorem on_prefix (p u y : B) (o:Sweep.Op) :
 Sweep.step p.length o (p++u) y ↔ ∃v,y=p++v ∧ Sweep.action o u v := by
 constructor
 · rintro ⟨q,u',v,hq,he,hy,hv⟩
   have e : p=q := by
     have k:=congrArg (List.take p.length) he
     simpa [←hq] using k
   subst q
   have := List.append_cancel_left he
   subst u'
   exact ⟨v,hy,hv⟩
 · rintro ⟨v,hy,hv⟩;exact ⟨p,u,v,rfl,rfl,hy,hv⟩
theorem step_ok (o:Sweep.Op) (x:B) (i:ℕ) (h:i+inputs o≤x.length) (z:M) :
 z∈run (single i o) (enc x) ↔ ∃ y, Sweep.step i o x y ∧ z=enc y := by
 obtain ⟨a,b,s,he⟩:=decomposition o (x.drop i) (by rw [List.length_drop];omega)
 obtain ⟨p,hp,hx⟩:∃p:B,i=p.length ∧ x=p++arg a b o++s :=
  ⟨x.take i,by simp;omega,by rw [List.append_assoc,←he,List.take_append_drop]⟩
 subst i; subst x
 rw [local_block,List.mem_map]
 constructor
 · rintro ⟨v,hv,rfl⟩
   refine ⟨p++v++s,?_,rfl⟩
   rw [List.append_assoc,on_prefix]
   exact ⟨v++s,List.append_assoc ..,(action_results ..).mpr ⟨v,hv,rfl⟩⟩
 · rintro ⟨y,hy,rfl⟩
   rw [List.append_assoc,on_prefix] at hy
   obtain ⟨v,rfl,hv⟩:=hy
   obtain ⟨k,hk,rfl⟩:=(action_results ..).mp hv
   exact ⟨k,hk,by rw [List.append_assoc]⟩
theorem arity_step {o:Sweep.Op} {i:ℕ} {x y:B} (h:Sweep.step i o x y) :
 i+inputs o≤x.length ∧ y.length=x.length-inputs o+sizeOut o := by
 rcases h with ⟨p,u,v,rfl,rfl,rfl,hv⟩
 cases o <;> cases u with
 | nil => simp [inputs,sizeOut,Sweep.action] at * <;> grind
 | cons a l => cases l <;> cases a <;> simp [inputs,sizeOut,Sweep.action] at * <;> grind
def good : Sweep.Prog → ℕ → Bool
 | [],_ => true
 | (i,o)::s,n => decide (i+inputs o≤n) && good s (n-inputs o+sizeOut o)
def assembly (p:Sweep.Prog) := p.flatMap fun v => single v.1 v.2
theorem run_ok (p:Sweep.Prog) (x:B) (h:good p x.length) (z:M) :
 z∈run (assembly p) (enc x) ↔ ∃ y, Sweep.steps p x y ∧ z=enc y := by
 induction p generalizing x with
 | nil => simp [assembly,run,Sweep.steps]
 | cons q p ih =>
  rcases q with ⟨i,o⟩
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [show assembly ((i,o)::p)=single i o ++ assembly p by rfl,run_append,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hw'⟩
    obtain ⟨y,hy,rfl⟩:=(step_ok _ _ _ h.1 _).mp hw
    obtain ⟨t,ht,rfl⟩:=(ih y (by rw [(arity_step hy).2];exact h.2)).mp hw'
    exact ⟨t,⟨y,hy,ht⟩,rfl⟩
  · rintro ⟨t,⟨y,hy,ht⟩,rfl⟩
    exact ⟨enc y,(step_ok _ _ _ h.1 _).mpr ⟨y,hy,rfl⟩,
      (ih y (by rw [(arity_step hy).2];exact h.2)).mpr ⟨t,ht,rfl⟩⟩
end Circuit
end

section
namespace Strand

theorem finalN_cons (q:Cmd) (s:List Cmd) (n:Nat) :
 finalN (q::s) n = finalN s (afterQ q n) := rfl

theorem finalN_append (s t:List Cmd) (n:Nat) :
 finalN (s++t) n = finalN t (finalN s n) := List.foldl_append

theorem fits_append {s t:List Cmd} {n:Nat} (hs:fits s n) (ht:fits t (finalN s n)) :
 fits (s++t) n := by
 induction s generalizing n with
 | nil => exact ht
 | cons q s ih =>
   simp only [fits,Bool.and_eq_true] at hs
   simp only [List.cons_append,fits,Bool.and_eq_true]
   exact ⟨hs.1,ih hs.2 ht⟩

theorem fits_lift {s:List Cmd} {n:Nat} (hs:fits s n) (l r:Nat) :
 fits (lift l s) (l+n+r) ∧ finalN (lift l s) (l+n+r)=l+finalN s n+r := by
 induction s generalizing n with
 | nil => exact ⟨rfl,rfl⟩
 | cons q s ih =>
   simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hs
   rw [show lift l (q::s)=(q.1,q.2+l)::lift l s by rfl]
   simp only [fits,Bool.and_eq_true,decide_eq_true_eq,finalN_cons]
   have hroom := hs.1
   have h : afterQ (q.1,q.2+l) (l+n+r) = l+afterQ q n+r := by
     simp only [afterQ]
     unfold room at hroom
     split_ifs at * <;> omega
   rw [h,and_assoc]
   have hr : room (q.1,q.2+l) ≤ l+n+r := by
     simp only [room] at *;split_ifs at * <;> omega
   exact ⟨hr,(ih hs.2).1,(ih hs.2).2⟩
end Strand

namespace Circuit
open Strand
set_option maxRecDepth 25000 in
set_option maxHeartbeats 20000000 in
theorem finalB (o:Sweep.Op) :
 finalN (block o) (4*(2*inputs o+1)) = 4*(2*sizeOut o+1) := by
 cases o <;> try decide
 case push b => cases b <;> decide

theorem single_width {i n:ℕ} {o:Sweep.Op} (h:i+inputs o≤n) :
 fits (single i o) (8*n+4) ∧ finalN (single i o) (8*n+4)=8*(n-inputs o+sizeOut o)+4 := by
 have w := fits_lift (fitsB o) (4*(2*i)) (8*(n-i-inputs o))
 rw [show 4*(2*i)+4*(2*inputs o+1)+8*(n-i-inputs o)=8*n+4 by omega,
     finalB,show 4*(2*i)+4*(2*sizeOut o+1)+8*(n-i-inputs o)=8*(n-inputs o+sizeOut o)+4 by omega] at w
 exact w

def outs (p : Sweep.Prog) (n:ℕ) := p.foldl (fun k q => k - inputs q.2 + sizeOut q.2) n

theorem widths (p:Sweep.Prog) (n:ℕ) (h:good p n) :
 fits (assembly p) (8*n+4) ∧ finalN (assembly p) (8*n+4)=8*outs p n+4 := by
 induction p generalizing n with
 | nil => exact ⟨rfl,rfl⟩
 | cons q p ih =>
   rcases q with ⟨i,o⟩
   simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
   obtain ⟨hs,es⟩:=single_width h.1
   obtain ⟨ht,et⟩:=ih _ h.2
   rw [show assembly ((i,o)::p)=single i o++assembly p by rfl]
   refine ⟨fits_append hs (es.symm ▸ ht),?_⟩
   rw [finalN_append,es]
   exact et
end Circuit
end

section
namespace Circuit
open Strand

theorem dims_of_steps {p:Sweep.Prog} {x y:List Bool} (h:Sweep.steps p x y) :
 good p x.length ∧ y.length=outs p x.length := by
 induction p generalizing x with
 | nil =>
   change y=x at h
   subst y;exact ⟨rfl,rfl⟩
 | cons q p ih =>
   rcases q with ⟨i,o⟩
   obtain ⟨z,hs,ht⟩:=h
   obtain ⟨hr,he⟩:=arity_step hs
   have g:=ih ht
   rw [he] at g
   exact ⟨by simp only [good,Bool.and_eq_true,decide_eq_true_eq];exact ⟨hr,g.1⟩,g.2⟩

def closed (p:Sweep.Prog) : List Cmd := constBit false ++ assembly p ++ checkLast false

theorem closed_width (p:Sweep.Prog) (h:good p 0) (hf:outs p 0=0) :
 fits (closed p) 0 ∧ finalN (closed p) 0=2 := by
 obtain ⟨hp,he⟩:=widths p 0 h
 have hi : finalN (constBit false) 0=4:=by decide
 rw [hf] at he
 have eq : finalN (constBit false ++ assembly p) 0=4:=by
   rw [finalN_append,hi];exact he
 constructor
 · apply fits_append
   · apply fits_append (by decide)
     rw [hi];exact hp
   · rw [eq];decide
 · rw [closed,finalN_append,eq];decide
theorem closed_ok (p:Sweep.Prog) (h:good p 0) (hf:outs p 0=0) (z:M) :
 z∈run (closed p) [] ↔ Sweep.steps p [] [] ∧ z=[1,0] := by
 rw [closed,run_append,run_append,const_ok]
 change z∈((([enc []]).flatMap (run (assembly p))).flatMap (run (checkLast false))) ↔ _
 rw [List.flatMap_singleton,List.mem_flatMap]
 constructor
 · rintro ⟨w,hw,hz⟩
   obtain ⟨y,hy,rfl⟩:=(run_ok p [] h w).mp hw
   have he:= (dims_of_steps hy).2
   change y.length=outs p 0 at he
   rw [hf] at he
   have ey:=List.length_eq_zero_iff.mp he
   subst y
   exact ⟨hy,by simpa [show enc []=code [false] from rfl,checkLast_ok] using hz⟩
 · rintro ⟨hy,rfl⟩
   exact ⟨enc [],(run_ok p [] h _).mpr ⟨[],hy,rfl⟩,by decide⟩
end Circuit
end

section
namespace Circuit
open Strand

theorem good_test (p:Sweep.Prog) (h:∃ b,Sweep.steps p [] [b]) :
 good (p++[(0,.verify)]) 0 ∧ outs (p++[(0,.verify)]) 0=0 := by
 suffices ∀(s:Sweep.Prog) (n:ℕ),good s n → outs s n=1 →
     good (s++[(0,.verify)]) n ∧ outs (s++[(0,.verify)]) n=0 by
   obtain ⟨b,hb⟩:=h
   obtain ⟨g,e⟩:=dims_of_steps hb
   exact this p 0 g e.symm
 intro s
 induction s with
 | nil =>
   intro n _ e;change n=1 at e;subst n;exact ⟨rfl,rfl⟩
 | cons q s ih =>
   rcases q with ⟨i,o⟩
   intro n h e
   simp only [good,Bool.and_eq_true] at h
   obtain ⟨gs,es⟩:=ih _ h.2 e
   exact ⟨by simp only [List.cons_append,good,Bool.and_eq_true];exact ⟨h.1,gs⟩,es⟩

theorem prepare (p:Sweep.Prog) (h:∃ b,Sweep.steps p [] [b]) :
 let q := p++[(0,.verify)]
 let s := closed q
 fits s 0 ∧ finalN s 0=2 ∧
   (∀z:M,z∈run s [] ↔ Sweep.steps q [] [] ∧ z=[1,0]) ∧
   2≤width s ∧ width s%2=0 ∧ Gfits (width s) (top s) ∧
   ∀bs:B, fixedCount (width s) (top s) bs = rawCount s bs := by
 obtain ⟨g,e⟩:=good_test p h
 obtain ⟨a,b⟩:=closed_width _ g e
 exact ⟨a,b,closed_ok _ g e,lower_ok a b⟩
end Circuit
end

section
open Strand
namespace Loom
def rd {α:Type} [Inhabited α] (a:List α) (i:ℕ) : α := a[i]?.getD default
def shift (i j:ℕ) := if j < i then j else j+2
def back (i k:ℕ) := if i+2≤k then k-2 else k
def ins {α:Type} (i:ℕ) (x y:α) (a:List α) := a.take i ++ [x,y] ++ a.drop i
def cut {α:Type} (i:ℕ) (a:List α) := a.take i ++ a.drop (i+2)
variable {α:Type} [Inhabited α]
@[simp] theorem ilen (i:ℕ) (x y:α) (a:List α) :
 (ins i x y a).length=a.length+2 := by simp [ins];omega
theorem rd_map {β:Type} [Inhabited β] (g:α → β) (a:List α) {j:ℕ} (h:j < a.length) :
 rd (a.map g) j=g (rd a j) := by simp [rd,List.getElem?_eq_getElem,h]
theorem ct (a:List α) {i:ℕ} (hi:i+2≤a.length) (j:ℕ) :
 rd (cut i a) j=rd a (shift i j) := by
 unfold rd cut shift
 have e:(a.take i).length=i := by simp;omega
 split
 · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt (by omega)]
 · rw [List.getElem?_append_right (by omega),List.getElem?_drop,
     show i+2+(j-(a.take i).length)=j+2 by omega]
theorem getins (a:List α) {i:ℕ} (hi:i≤a.length) (x y:α) (j:ℕ) :
 rd (ins i x y a) j =
 if j=i then x else if j=i+1 then y else rd a (back i j) := by
 have e:(a.take i).length=i := by simp;omega
 unfold ins rd back
 rw [List.append_assoc]
 by_cases lt:j < i
 · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt,
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 rw [List.getElem?_append_right (by omega),e]
 by_cases h:j=i
 · subst j;simp
 by_cases k:j=i+1
 · subst j;simp
 rw [if_neg h,if_neg k,if_pos (by omega),List.getElem?_append_right (by simp;omega),
    List.getElem?_drop,show i+(j-i-[x,y].length)=j-2 by simp;omega]
@[simp] theorem inv (i j:ℕ) : back i (shift i j)=j := by unfold back shift;split_ifs <;> omega
theorem apart (i j:ℕ) : shift i j≠i ∧ shift i j≠i+1 := by unfold shift;split <;> omega
theorem atshift (a:List α) {i:ℕ} (hi:i≤a.length) (x y:α) (j:ℕ) :
 rd (ins i x y a) (shift i j)=rd a j := by
 rw [getins _ hi,if_neg (apart i j).1,if_neg (apart i j).2,inv]
structure Shape (a:M) : Prop where
 bound : ∀j,j < a.length → rd a j < a.length
 inv : ∀j,j < a.length → rd a (rd a j)=j
 ne : ∀j,j < a.length → rd a j≠j
def agrees (a:M) (z:B) := ∀j,j < a.length → rd z (rd a j)=rd z j
def Matches (a:M) (f:S) : Prop :=
 ∀z:B,z.length=a.length → (f z=1 ∧ agrees a z) ∨ (f z=0 ∧ ¬agrees a z)
def Full (f:S) (n:ℕ) := ∀x:Bool,2≤f (List.replicate n x)
def Links (a:Option M) (f:S) (n:ℕ) := match a with
 | some p => p.length=n ∧ Shape p ∧ Matches p f
 | none => Full f n
end Loom
end

section
open Strand
namespace Loom
theorem shift_c (i:ℕ) (z:B) (f:S) (x y:Bool) (hi:i≤z.length) :
 sh i c f (ins i x y z) = if x=y then f z else 0 := by
 induction i generalizing z f with
 | zero => simp [ins,sh,c]
 | succ i ih =>
   cases z with
   | nil => simp at hi
   | cons b z =>
     change sh (i+1) c f (b::ins i x y z)=_
     rw [atC,ih _ _ (by simpa using hi)]
     rfl
theorem shift_m (i:ℕ) (z:B) (f:S) (hi:i≤z.length) :
 sh i m f z = f (ins i false false z)+f (ins i true true z) := by
 induction i generalizing z f with
 | zero => simp [sh,m,ins]
 | succ i ih =>
   cases z with
   | nil => simp at hi
   | cons b z => rw [atC,ih _ _ (by simpa using hi)];rfl
theorem cases_pos {i n k:ℕ} (hi:i≤n) (hk:k < n+2) :
 k=i ∨ k=i+1 ∨ ∃ j, j < n ∧ k=shift i j := by
 by_cases h:k=i ∨ k=i+1
 · tauto
 exact Or.inr (Or.inr ⟨back i k, by unfold back;split <;> omega,by unfold shift back;split_ifs <;> omega⟩)
theorem shift_lt {n j:ℕ} (i:ℕ) (hj:j < n) : shift i j < n+2 := by unfold shift;split <;> omega
theorem cup_ins (i:ℕ) (a:M) : cup i a=ins i (i+1) i (a.map (shift i)) := by
 have e:(fun j:ℕ=>if i≤j then j+2 else j)=shift i := by
  funext j;unfold shift;split_ifs <;> omega
 simp only [cup,e,ins,List.map_take,List.map_drop]
theorem cup_first (a:M) {i:ℕ} (h:i≤a.length) : rd (cup i a) i=i+1 := by
 rw [cup_ins,getins _ (by simpa)];simp
theorem cup_second (a:M) {i:ℕ} (h:i≤a.length) : rd (cup i a) (i+1)=i := by
 rw [cup_ins,getins _ (by simpa)];simp
theorem cup_other (a:M) {i j:ℕ} (h:i≤a.length) (hj:j < a.length) :
 rd (cup i a) (shift i j)=shift i (rd a j) := by
 rw [cup_ins,atshift _ (by simpa),rd_map _ _ hj]
theorem cup_shape {a:M} (A:Shape a) {i:ℕ} (h:i≤a.length) : Shape (cup i a) := by
 have f:=cup_first a h
 have s:=cup_second a h
 constructor <;> intro k hk <;> rw [cup_len] at hk <;> rcases cases_pos h hk with rfl|rfl|⟨j,hj,rfl⟩
 · rw [f,cup_len];omega
 · rw [s,cup_len];omega
 · rw [cup_other a h hj,cup_len]; exact shift_lt i (A.bound j hj)
 · rw [f,s]
 · rw [s,f]
 · rw [cup_other a h hj,cup_other a h (A.bound j hj),A.inv j hj]
 · rw [f];omega
 · rw [s];omega
 · rw [cup_other a h hj]
   intro he
   exact A.ne j hj (by simpa using congrArg (back i) he)
theorem cup_agree {a:M} {z:B} (A:Shape a) (hz:z.length=a.length) {i:ℕ} (h:i≤a.length) (x y:Bool) :
 agrees (cup i a) (ins i x y z) ↔ x=y ∧ agrees a z := by
 have hz' : i≤z.length:=by omega
 constructor
 · intro r
   constructor
   · have e:=r i (by rw [cup_len];omega)
     rw [cup_first _ h,getins _ hz',getins _ hz'] at e
     simpa using e.symm
   intro j hj
   have e:=r (shift i j) (by rw [cup_len];exact shift_lt _ hj)
   rwa [cup_other _ h hj,atshift _ hz',atshift _ hz'] at e
 · rintro ⟨rfl,r⟩ k hk
   rw [cup_len] at hk
   rcases cases_pos h hk with rfl|rfl|⟨j,hj,rfl⟩
   · rw [cup_first _ h,getins _ hz',getins _ hz'];simp
   · rw [cup_second _ h,getins _ hz',getins _ hz'];simp
   · rw [cup_other _ h hj,atshift _ hz',atshift _ hz',r j hj]
theorem unins {i:ℕ} (z:B) (h:i+2≤z.length) :
 ∃ (v:B) (x y:Bool), i≤v.length ∧ z=ins i x y v := by
 induction i generalizing z with
 | zero =>
   match z with
   | [] | [_] => simp at h
   | x::y::s => exact ⟨s,x,y,Nat.zero_le _,rfl⟩
 | succ i ih =>
   cases z with
   | nil => simp at h
   | cons b z =>
     obtain ⟨v,x,y,le,rfl⟩:=ih z (by simp at h;omega)
     exact ⟨b::v,x,y,by simpa,rfl⟩
theorem ins_repeat (x:Bool) {i n:ℕ} (h:i≤n) :
 ins i x x (List.replicate n x)=List.replicate (n+2) x := by
 induction i generalizing n with
 | zero => simp [ins,List.replicate_succ]
 | succ i ih =>
   cases n with
   | zero => omega
   | succ n =>
     rw [List.replicate_succ,show List.replicate (n+1+2) x=x::List.replicate (n+2) x by rw [Nat.add_right_comm, List.replicate_succ]]
     exact congrArg (x::·) (ih (by omega))
theorem cup_link {u:Option M} {f:S} {i n:ℕ} (h:Links u f n) (hi:i≤n) :
 Links (u.map (cup i)) (sh i c f) (n+2) := by
 cases u with
 | none =>
   change Full f n at h
   change Full _ _
   intro x;rw [←ins_repeat x hi,shift_c _ _ _ _ _ (by simpa),if_pos rfl]
   exact h x
 | some a =>
   obtain ⟨rfl,A,P⟩:=h
   refine ⟨cup_len a i,cup_shape A hi,?_⟩
   intro z hz
   rw [cup_len] at hz
   obtain ⟨v,x,y,le,rfl⟩:=unins (i:=i) z (by omega)
   rw [ilen] at hz
   have e : v.length=a.length:=by omega
   rw [shift_c _ _ _ _ _ le,cup_agree A e hi]
   specialize P v e
   split <;> tauto
end Loom
end

section
namespace Loom
open Strand
variable {a:M} {i:ℕ}
def mate (a:M) (i k:ℕ) :=
 if k=i then rd a (i+1) else if k=i+1 then rd a i else k
def remove (a:M) (i:ℕ) := (cut i a).map (back i ∘ mate a i)
theorem cap_def (a:M) {i:ℕ} (hi:i+2≤a.length) :
 cap i a = if rd a i=i+1 then none else some (remove a i) := by
 have h:¬i+1≥a.length:=by omega
 unfold cap
 simp only [h,false_or]
 rfl
theorem rem_len (hi:i+2≤a.length) : (remove a i).length+2=a.length := by
 simp [remove,cut];omega
theorem rem_rd {j:ℕ} (hi:i+2≤a.length) (hj:j < (remove a i).length) :
 rd (remove a i) j = back i (mate a i (rd a (shift i j))) := by
 unfold remove at *
 rw [rd_map _ _ (by simpa using hj),Function.comp_apply,ct _ hi]
theorem normback {n k:ℕ} (h:i+2≤n) (hk:k < n) (e:k≠i) (f:k≠i+1) :
 back i k < n-2 ∧ shift i (back i k)=k := by
 unfold shift back;split_ifs <;> omega
theorem relink (A:Shape a) (hi:i+2≤a.length) (ok:rd a i≠i+1)
 {k:ℕ} (hk:k < a.length) (x:k≠i) (y:k≠i+1) :
 let z:=mate a i (rd a k)
 z < a.length ∧ z≠i ∧ z≠i+1 ∧ z≠k ∧ mate a i (rd a z)=k := by
 have ii:=A.inv i (by omega)
 have jj:=A.inv (i+1) (by omega)
 have kk:=A.inv k hk
 have ni:=A.ne i (by omega)
 have nj:=A.ne (i+1) (by omega)
 have nk:=A.ne k hk
 have bi:=A.bound i (by omega)
 have bj:=A.bound (i+1) (by omega)
 have bk:=A.bound k hk
 unfold mate
 split_ifs <;> grind
theorem rem_shape (A:Shape a) (hi:i+2≤a.length) (ok:rd a i≠i+1) :
 Shape (remove a i) := by
 have e:=rem_len hi
 have hh (j:ℕ) (hj:j < (remove a i).length) :
   rd (remove a i) j < (remove a i).length ∧
   rd (remove a i) (rd (remove a i) j)=j ∧ rd (remove a i) j≠j := by
  have hu:shift i j < a.length:=by rw [←e];exact shift_lt i hj
  obtain ⟨b,x,y,ne,eq⟩:=relink A hi ok hu (apart i j).1 (apart i j).2
  obtain ⟨b',inv'⟩:=normback hi b x y
  rw [rem_rd hi hj]
  refine ⟨by omega,?_,?_⟩
  · rw [rem_rd hi (by omega),inv',eq];exact inv _ _
  · exact fun he => ne (inv'.symm.trans (congrArg (shift i) he))
 exact ⟨fun j h=>(hh j h).1,fun j h=>(hh j h).2.1,fun j h=>(hh j h).2.2⟩
end Loom
end

section
namespace Loom
open Strand
variable {a:M} {i:ℕ} {z:B}
theorem agree_iff (A:Shape a) (hi:i+2≤a.length) (ok:rd a i≠i+1)
 (hz:z.length+2=a.length) (x:Bool) :
 agrees a (ins i x x z) ↔
 agrees (remove a i) z ∧ rd z (back i (rd a i))=x := by
 have e := rem_len hi
 have iz : i≤z.length := by omega
 have bi:=A.bound i (by omega)
 have bj:=A.bound (i+1) (by omega)
 have ii:=A.inv i (by omega)
 have jj:=A.inv (i+1) (by omega)
 have ni:=A.ne i (by omega)
 have nj:=A.ne (i+1) (by omega)
 have ji:rd a (i+1)≠i := by intro h;rw [h] at jj;contradiction
 have lemma1 : rd (ins i x x z) i=x := by rw [getins _ iz];simp
 have lemma2 : rd (ins i x x z) (i+1)=x := by rw [getins _ iz];simp
 constructor
 · intro h
   have x1:=h i (by omega)
   have x2:=h (i+1) (by omega)
   rw [lemma1,getins _ iz,if_neg ni,if_neg ok] at x1
   rw [lemma2,getins _ iz,if_neg ji,if_neg nj] at x2
   refine ⟨?_,x1⟩
   intro j hj
   have hu:shift i j < a.length := by rw [←e]; exact shift_lt i hj
   have u:=h _ hu
   rw [atshift _ iz,getins _ iz] at u
   rw [rem_rd hi hj]
   unfold mate
   split_ifs at * <;> grind
 · rintro ⟨P,x1⟩
   obtain ⟨bl,id⟩:=normback hi bi ni ok
   have x2:=P (back i (rd a i)) (by omega)
   rw [rem_rd hi (by omega),id,ii,x1] at x2
   simp only [mate,if_true] at x2
   intro k hk
   rw [←hz] at hk
   rcases cases_pos iz hk with rfl|rfl|⟨j,hj,rfl⟩
   · rw [lemma1,getins _ iz,if_neg ni,if_neg ok,x1]
   · rw [lemma2,getins _ iz,if_neg ji,if_neg nj,x2]
   · have t:=P j (by omega)
     rw [rem_rd hi (by omega)] at t
     rw [atshift _ iz,getins _ iz]
     unfold mate at t
     split_ifs at * <;> grind
theorem rd_repeat {n k:ℕ} (x:Bool) (h:k < n) : rd (List.replicate n x) k=x := by
 simp [rd,List.getElem?_eq_getElem,h]
theorem cap_link {u:Option M} {f:S} {n:ℕ} (h:Links u f (n+2)) (hi:i≤n) :
 Links (u.bind (cap i)) (sh i m f) n := by
 cases u with
 | none =>
   change Full f (n+2) at h
   change Full _ _
   intro x;rw [shift_m _ _ _ (by simpa)]
   specialize h x
   cases x <;> rw [ins_repeat _ hi] <;> omega
 | some a =>
   obtain ⟨ha,A,P⟩:=h
   have hi':i+2≤a.length:=by omega
   rw [Option.bind_some,cap_def _ hi']
   split
   next eq =>
    change Full _ _
    intro x
    have g (b:Bool) : agrees a (ins i b b (List.replicate n x)) := by
     have le:i≤(List.replicate n x).length:=by simpa
     intro j hj
     have bnd:=A.bound j hj
     have inv:=A.inv j hj
     have k (p:ℕ) (hp:p < a.length) (q:p≠i) (r:p≠i+1) :
       rd (ins i b b (List.replicate n x)) p=x := by
       rw [getins _ le,if_neg q,if_neg r,rd_repeat _ (by have := (normback hi' hp q r).1;omega)]
     have e2:=A.inv i (by omega)
     rw [eq] at e2
     by_cases l:j=i ∨ j=i+1
     · rcases l with rfl|l
       · rw [eq,getins _ le,getins _ le];simp
       · rw [l,e2,getins _ le,getins _ le];simp
     rw [k j hj (by tauto) (by tauto),k _ bnd (by grind) (by grind)]
    rw [shift_m _ _ _ (by simpa)]
    have hh (b:Bool):f (ins i b b (List.replicate n x))=1 :=
      ((P _ (by rw [ilen,List.length_replicate,ha])).resolve_right (fun bad=>bad.2 (g b))).1
    rw [hh,hh]
   next ok =>
    refine ⟨by have := rem_len hi';omega,rem_shape A hi' ok,?_⟩
    intro t he
    have len:t.length+2=a.length:=he ▸ rem_len hi'
    rw [shift_m _ _ _ (by omega)]
    have q (b:Bool):=P (ins i b b t) (by rw [ilen,len])
    simp only [agree_iff A hi' ok len] at q
    have q0:=q false
    have q1:=q true
    cases hx:rd t (back i (rd a i)) <;> grind
end Loom
end

section
open Strand
namespace Loom
def via (i j:ℕ) (a:Option M) :=
 (((a.bind (cap i)).bind (cap i)).map (cup j)).map (cup j)
def next (a:Option M) (q:Cmd) (b:Bool) :=
 if q.1=0 then a.map (cup q.2)
 else if q.1=1 then a.bind (cap q.2)
 else if b then via q.2 (q.2+1) a else via (q.2+1) q.2 a
theorem via_link {a:Option M} {f:S} {n i j:ℕ} (h:Links a f (n+4)) (hi:i≤n) (hj:j≤n) :
 Links (via i j a) (sh j c (sh j c (sh i m (sh i m f)))) (n+4) :=
 cup_link (cup_link (cap_link (cap_link h (by omega)) hi) hj) (by omega)
theorem next_link {a:Option M} {f:S} {n:ℕ} {q:Cmd} (bs:B) (h:Links a f n)
 (le:room q≤n) :
 Links (next a q (bs.headD false)) (actV (f,bs) q).1 (afterQ q n) := by
 by_cases h0:q.1=0
 · simp only [room,afterQ,next,actV,h0,if_true] at le ⊢
   exact cup_link h le
 by_cases h1:q.1=1
 · simp only [room,afterQ,next,actV,h1,Nat.one_ne_zero,if_false,if_true] at le ⊢
   have hn : n-2+2=n := by omega
   exact cap_link (n:=n-2) (by rw [hn];exact h) (by omega)
 simp only [room,afterQ,next,actV,act,h0,h1,if_false,if_true,switch_formula] at le ⊢
 obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show 4≤n by omega)
 rw [Nat.add_comm] at hk;subst n
 split <;> exact via_link h (by omega) (by omega)
theorem via_some (i j:ℕ) (a:M) : via i j (some a)=turn i j a := by
 unfold via turn
 rw [Option.bind_some,Option.map_map]
theorem step_spec {q:Cmd} {a:M} (le:room q≤a.length) (z:M) :
 z∈step q a ↔ ∃b:Bool,next (some a) q b=some z := by
 by_cases h0:q.1=0
 · simp [room,h0] at le
   simp [step,next,h0,le,eq_comm]
 by_cases h1:q.1=1
 · simp [step,next,h0,h1]
 simp [room,h0,h1] at le
 simp [step,next,h0,h1,le,Bool.exists_bool,via_some,or_comm]
def pass (s:List Cmd) (f:S) := ∃bs:B,m (s.foldl actV (f,bs)).1 []=2
theorem pass_cons (q:Cmd) (s:List Cmd) (f:S) :
 pass (q::s) f ↔ ∃b:Bool,pass s (actV (f,[b]) q).1 := by
 by_cases h:q.1=0
 · simp [pass,actV,h]
 by_cases k:q.1=1
 · simp [pass,actV,k]
 simp only [pass,List.foldl_cons,actV,h,k,if_false,act,if_true,List.headD_cons]
 constructor
 · rintro ⟨bs,hb⟩
   exact ⟨bs.headD false,bs.tail,hb⟩
 · rintro ⟨b,u,hu⟩
   exact ⟨b::u,hu⟩
theorem final {u:Option M} {f:S} (h:Links u f 2) :
 m f []=2 ↔ ∃ a:M,u=some a := by
 cases u with
 | none =>
   change Full f 2 at h
   have p:f [false,false]≥2:=h false
   have q:f [true,true]≥2:=h true
   simp [m];omega
 | some a =>
   obtain ⟨ha,A,P⟩:=h
   have g (b:Bool) : f [b,b]=1 := by
    have t:agrees a (List.replicate 2 b):=by
      intro j hj
      rw [rd_repeat b (by rw [←ha];exact A.bound j hj),rd_repeat b (by omega)]
    exact ((P [b,b] (by simp [ha])).resolve_right fun e=>e.2 t).1
   simp [m,g]
theorem simulation {u:Option M} {n:ℕ} {s:List Cmd} {f:S} (h:Links u f n)
 (hv:fits s n) (he:finalN s n=2) :
 pass s f ↔ ∃ a:M,u=some a ∧ ∃ z,z∈run s a := by
 induction s generalizing u f n with
 | nil =>
   change n=2 at he;subst n
   simpa [pass,run] using final h
 | cons q s ih =>
   simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hv
   rw [pass_cons]
   have e (b:Bool):=ih (next_link [b] h hv.1) hv.2 he
   simp only [e,List.headD_cons]
   cases u with
   | none =>
     simp [next,via,Bool.exists_bool]
   | some a =>
     obtain ⟨ha,_,_⟩:=h
     have ok : room q≤a.length:=ha ▸ hv.1
     constructor
     · rintro ⟨b,w,hw,z,hz⟩
       exact ⟨a,rfl,z,List.mem_flatMap.mpr ⟨w,(step_spec ok _).mpr ⟨b,hw⟩,hz⟩⟩
     · rintro ⟨a',ha',z,hz⟩
       cases ha'
       rw [run,List.mem_flatMap] at hz
       obtain ⟨w,hw,hw'⟩:=hz
       obtain ⟨b,hb⟩:=(step_spec ok _).mp hw
       exact ⟨b,w,hb,z,hw'⟩
theorem raw {s:List Cmd} (hv:fits s 0) (he:finalN s 0=2) :
 (∃ bs:B,rawCount s bs=2) ↔ ∃ z,z∈run s [] := by
 have h:Links (some []) emptyS 0 := by
   refine ⟨rfl,⟨by simp,by simp,by simp⟩,?_⟩
   intro z hz; simp at hz;subst z; simp [emptyS,agrees]
 simpa [pass,rawCount] using simulation h hv he
end Loom
end

section
/-!
# Color transfer for the rolled-die reduction

Original statement by @sbkoth. Tiles and history recurrence adapted from
Luka Uljaj, rolling-die-np (Apache-2.0).
https://github.com/luljaj/rolling-die-np
SPDX-License-Identifier: Apache-2.0

Tile.switch_color and Tile.rigid_color recover the exact tile wiring from
paired incidences with at most one pose disagreement and no interior cycles.
PS.compiled relates the existence of compatible incidence patterns with
constant boundary colorings to the arithmetic formula for all tile stacks.
-/

/-! Compressed certificates for the local masks of the rolling die tiles.
    Tile data adapted from Luka Uljaj's rolling-die-np (Apache 2.0). -/
namespace Tile
def angle (d e t : Nat) :=
 let v := (match d with
 | 1 => 430214 | 2 => 342041 | 3 => 304421
 | 4 => 324401 | 5 => 340241 | _ => 432014) / 10^(6-t) % 10
 if v == 4 then 4 else (v+4-e)%4
def cost (d w p i j : Nat) :=
 let t := d / 10^(p+w) % 10
 let atDir := fun a => angle t a (d / 10^(match a with
  | 0 => p | 1 => p+w+1 | 2 => p+w+w | _ => p+w-1) % 10)
 let x:=atDir i
 let y:=atDir j
 if x==4 || y==4 then 2 else if x==y then 0 else 1

def go (d w : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat×Nat)
 | 0, _, up, left, errs, h =>
   if up == 2^w - 1 && left == 0 then [(errs,h)] else []
 | n+1, p, up, left, errs, h =>
   let recStep := fun (r b i j : Nat) =>
    if (r == 1 && (p+1)%w==0) || (b==0 && n<w) then [] else
    let e := errs + cost d w p i j
    if e>1 then [] else go d w n (p+1) (up/2 + b*2^(w-1)) r e (h+r*2^p)
   if up%2==1 then
    if left==1 then recStep 0 0 0 3 else recStep 0 1 0 2 ++ recStep 1 0 0 1
   else
    if left==1 then recStep 1 0 1 3 ++ recStep 0 1 2 3 else recStep 1 1 1 2
def run (d w h : Nat) := go d w (w*h) 0 (2^w-1) 0 0 0


abbrev Tr := Nat × Nat × Nat
def H (a : Tr) : Tr := (7-a.2.1, a.1, a.2.2)
def V (a : Tr) : Tr := (7-a.2.2, a.2.1, a.1)
def bg (y x : Nat) := V^[y%4] (H^[x%4] (1,2,3))
def sw (p y x : Nat) :=
 let c := V^[y/5] (bg 0 p)
 (if y%5=0 then H^[x] c else V^[y%5-1] (H^[x] (V c))).1
def rg (m : Bool) (p y x : Nat) :=
 let t := bg 0 (if m then p+2 else p)
 let e := if m then 7-t.2.1 else t.2.1
 let v := 651336155631226133311224442511155446651 / 10^(3*y+(if m then 2-x else x))%10
 match v with
 | 1 => t.1 | 2 => e | 3 => t.2.2 | 4 => 7-t.2.2 | 5 => 7-e | _ => 7-t.1
def pack (width height phase : Nat) (f : Nat → Nat → Nat) :=
 let w := width+2
 (List.range ((height+2)*w)).foldr (fun i acc =>
   let y := i/w
   let x := i%w
   let v := if y==0 || y>height || x==0 || x>width then
     (bg (3+y) (3+phase+x)).1 else f (y-1) (x-1)
   v+10*acc) 0
def choices := [10,5].flatMap fun a => [10,5].flatMap fun b =>
 [10,5].flatMap fun c => [10,5].map fun d =>
 ((0,2*129*(a+2^35*(b+2^35*(c+2^35*d)))):Nat×Nat)
def rigid (m : Bool) :=
 let v := 2
 [(0,v*[1,1,2,2,1,1,2,2,1,3,2,1,1].foldr (fun x a => (if m then (2*x)%3 + 3*(x/3) else x) + 32*a) 0)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem switch : ∀ p : Fin 4, run (pack 5 17 p (sw p)) 7 17 = choices := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem rigidN : ∀ p : Fin 4, run (pack 3 13 p (rg false p)) 5 13 = rigid false := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem rigidM : ∀ p : Fin 4, run (pack 3 13 p (rg true p)) 5 13 = rigid true := by decide +kernel
end Tile
namespace Tile
def Pairing (north west right down i j : Nat) : Prop :=
 (north=1 ∧ west=1 ∧ right=0 ∧ down=0 ∧ i=0 ∧ j=3) ∨
 (north=1 ∧ west=0 ∧ right=0 ∧ down=1 ∧ i=0 ∧ j=2) ∨
 (north=1 ∧ west=0 ∧ right=1 ∧ down=0 ∧ i=0 ∧ j=1) ∨
 (north=0 ∧ west=1 ∧ right=1 ∧ down=0 ∧ i=1 ∧ j=3) ∨
 (north=0 ∧ west=1 ∧ right=0 ∧ down=1 ∧ i=2 ∧ j=3) ∨
 (north=0 ∧ west=0 ∧ right=1 ∧ down=1 ∧ i=1 ∧ j=2)

def bits (f : Nat → Nat) (p : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => f p + 2*bits f (p+1) n

lemma bits_slide (f : Nat → Nat) (p w : Nat) :
 bits f p (w+1) = bits f p w + f (p+w)*2^w := by
 induction w generalizing p with
 | zero => simp [bits]
 | succ w ih =>
   rw [bits,ih (p+1),bits]
   rw [show p+1+w=p+(w+1) by omega,pow_succ]
   ring
lemma bits_eq (f : Nat → Nat) (p w c : Nat) (h : ∀ i, p ≤ i → i < p+w → f i=c) :
 bits f p w = c*(2^w-1) := by
 induction w generalizing p with
 | zero => simp [bits]
 | succ w ih =>
   rw [bits,h p (by omega) (by omega),ih (p+1) (fun i hi hj => h i (by omega) (by omega)),pow_succ]
   have pos : 0<2^w := by positivity
   rw [show 2^w*2-1=1+2*(2^w-1) by omega]
   ring
structure Flow where
 e : Nat → Nat
 s : Nat → Nat
 i : Nat → Nat
 j : Nat → Nat

def Flow.n (f : Flow) (w p : Nat) := if p<w then 1 else f.s (p-w)
def Flow.l (f : Flow) (w p : Nat) := if p%w=0 then 0 else f.e (p-1)
structure Legal (d w h : Nat) (f : Flow) : Prop where
 hw : 0<w
 turn : ∀ p, p<w*h → Pairing (f.n w p) (f.l w p) (f.e p) (f.s p) (f.i p) (f.j p)
 east : ∀ p, p<w*h → (p+1)%w=0 → f.e p=0
 base : ∀ p, p<w*h → w*h≤p+w → f.s p=1

variable {d w h : Nat} {f : Flow}
lemma legal_step (L : Legal d w h f) (p : Nat) (hp : p<w*h) :
 (bits (f.n w) p w)%2=f.n w p ∧
 bits (f.n w) (p+1) w=bits (f.n w) p w/2+f.s p*2^(w-1) ∧
 f.l w (p+1)=f.e p := by
 have h₁ : f.n w p <2 := by have := L.turn p hp; unfold Pairing at this; omega
 have hw := L.hw
 refine ⟨?_,?_,?_⟩
 · rw [← Nat.sub_add_cancel hw,bits]
   rw [Nat.sub_add_cancel hw]; omega
 · have a := bits_slide (f.n w) (p+1) (w-1)
   rw [Nat.sub_add_cancel hw,show p+1+(w-1)=p+w by omega] at a
   have e : f.n w (p+w)=f.s p := by simp [Flow.n, Nat.not_lt_of_ge (Nat.le_add_left w p)]
   rw [e] at a
   have b : bits (f.n w) p w=f.n w p+2*bits (f.n w) (p+1) (w-1) := by
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel hw]
    rw [bits]
   rw [a,b];omega
 · unfold Flow.l
   split
   · exact (L.east p hp ‹_›).symm
   · rfl
def errors (f : Flow) (d w p n : Nat) :=
 ((List.range' p n).map (fun x => cost d w x (f.i x) (f.j x))).sum

lemma scan (L : Legal d w h f) (n p e a : Nat)
 (hp : p+n=w*h) (he : e+errors f d w p n ≤ 1) :
 (e+errors f d w p n, a+bits f.e p n*2^p) ∈
   go d w n p (bits (f.n w) p w) (f.l w p) e a := by
 induction n generalizing p e a with
 | zero =>
   have all : bits (f.n w) p w = 1*(2^w-1) :=
     bits_eq _ _ _ _ (by
       intro i hi hj
       simp only [Flow.n];split
       · rfl
       · apply L.base <;> omega)
   have endW : f.l w p=0 := by simp [Flow.l,show p=w*h by omega,Nat.mul_mod_right]
   simp [go,all,endW,bits,errors]
 | succ n ih =>
   have lt : p<w*h := by omega
   have e₀ : errors f d w p (n+1) = cost d w p (f.i p) (f.j p)+errors f d w (p+1) n := by
     simp [errors,List.range'_succ]
   rw [e₀] at he ⊢
   rw [bits,show a+(f.e p+2*bits f.e (p+1) n)*2^p =
       a+f.e p*2^p+bits f.e (p+1) n*2^(p+1) by rw [pow_succ];ring,← Nat.add_assoc]
   obtain ⟨ha,hb,hc⟩ := legal_step L p lt
   have hit := ih (p+1) (e+cost d w p (f.i p) (f.j p)) (a+f.e p*2^p) (by omega) (by omega)
   rw [hb,hc] at hit
   have side := L.east p lt
   have bottom := L.base p lt
   have budget : ¬e+cost d w p (f.i p) (f.j p)>1 := by omega
   rw [go]
   rcases L.turn p lt with ⟨u,v,x,y,i,j⟩|⟨u,v,x,y,i,j⟩|⟨u,v,x,y,i,j⟩|⟨u,v,x,y,i,j⟩|⟨u,v,x,y,i,j⟩|⟨u,v,x,y,i,j⟩ <;>
    simp only [ha,u,v,x,y,i,j] at hit budget side bottom ⊢ <;>
    simp [List.mem_append,budget] <;> grind
theorem realize (L : Legal d w h f) (he : errors f d w 0 (w*h) ≤ 1) :
 (errors f d w 0 (w*h),bits f.e 0 (w*h)) ∈ run d w h := by
 have all : bits (f.n w) 0 w = 1*(2^w-1) :=
   bits_eq _ _ _ _ (by intro i hi hj; simp [Flow.n,show i<w by omega])
 simpa [all,Flow.l,run] using scan L (w*h) 0 0 0 (by omega) (by omega)
theorem sw_all (p : Fin 4) (L : Legal (pack 5 17 p (sw p)) 7 17 f)
 (he : errors f (pack 5 17 p (sw p)) 7 0 119 ≤ 1) :
 errors f (pack 5 17 p (sw p)) 7 0 119 = 0 ∧
 ∃ a ∈ [10,5], ∃ b ∈ [10,5], ∃ c ∈ [10,5], ∃ d ∈ [10,5],
 bits f.e 0 119 = 258*(a+2^35*(b+2^35*(c+2^35*d))) := by
 have h' := realize L he
 rw [switch p] at h'
 simp only [choices,List.mem_flatMap,List.mem_map,Prod.mk.injEq] at h'
 obtain ⟨a,ha,b,hb,c,hc,d,hd,heq,hbits⟩ := h'
 exact ⟨heq.symm,a,ha,b,hb,c,hc,d,hd,hbits.symm⟩
theorem rg_all (p : Fin 4) (m : Bool) (L : Legal (pack 3 13 p (rg m p)) 5 13 f)
 (he : errors f (pack 3 13 p (rg m p)) 5 0 65 ≤ 1) :
 errors f (pack 3 13 p (rg m p)) 5 0 65 = 0 ∧
 bits f.e 0 65 = 2*[1,1,2,2,1,1,2,2,1,3,2,1,1].foldr
   (fun x a => (if m then (2*x)%3+3*(x/3) else x)+32*a) 0 := by
 have hr : run (pack 3 13 p (rg m p)) 5 13 = rigid m := by
  cases m
  · exact rigidN p
  · exact rigidM p
 have h' := realize L he
 rw [hr] at h'
 simpa only [rigid,List.mem_singleton,Prod.mk.injEq] using h'
end Tile
namespace Tile
def bit (x p : Nat) := x/2^p%2
def flow (w e s : Nat) : Flow :=
 let n := fun p => if p<w then 1 else bit s (p-w)
 let l := fun p => if p%w=0 then 0 else bit e (p-1)
 ⟨bit e,bit s,
   fun p => if n p==1 then 0 else if bit e p==1 then 1 else 2,
   fun p => if l p==1 then 3 else if bit s p==1 then 2 else 1⟩
instance (n l e s i j : Nat) : Decidable (Pairing n l e s i j) := by
 unfold Pairing
 infer_instance
def Test (d w h : Nat) (f : Flow) :=
 (List.range (w*h)).all fun p =>
   decide (Pairing (f.n w p) (f.l w p) (f.e p) (f.s p) (f.i p) (f.j p)) &&
   ((p+1)%w != 0 || f.e p==0) && (w*h>p+w || f.s p==1) &&
   cost d w p (f.i p) (f.j p)==0
def Good (d w h : Nat) (f : Flow) :=
 Legal d w h f ∧ ∀ p, p<w*h → cost d w p (f.i p) (f.j p)=0
lemma reflect {d w h : Nat} {f : Flow} (hw : 0<w) (ok : Test d w h f = true) :
 Good d w h f := by
 simp only [Test,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
   Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
 exact ⟨⟨hw,fun i h => (ok i h).1.1.1,fun i h q => ((ok i h).1.1.2).resolve_left (by simp [q]),
   fun i h q => ((ok i h).1.2).resolve_left (by omega)⟩,fun i h => (ok i h).2⟩

def pat (x : Bool) := if x then 10 else 5
def hmask (a b c d : Bool) :=
 258 * (pat a + 2^35*(pat b + 2^35*(pat c + 2^35*pat d)))
def vmask (a b c d : Bool) :=
 2^119 - 1 - 6 * (pat a + 2^35*(pat b + 2^35*(pat c + 2^35*pat d)))
def switchFlow (a b c d : Bool) := flow 7 (hmask a b c d) (vmask a b c d)
def rigidFlow (m : Bool) :=
 let h := 2*[1,1,2,2,1,1,2,2,1,3,2,1,1].foldr
   (fun x a => (if m then (2*x)%3+3*(x/3) else x)+32*a) 0
 flow 5 h (if m then 36460918276364429299 else 36676886542879281145)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem rigid_ok (p : Fin 4) (m : Bool) :
 Good (pack 3 13 p (rg m p)) 5 13 (rigidFlow m) := by
 apply reflect (by omega)
 revert p m
 decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem switch_ok (p : Fin 4) (a b c d : Bool) :
 Good (pack 5 17 p (sw p)) 7 17 (switchFlow a b c d) := by
 apply reflect (by omega)
 revert p a b c d
 decide +kernel
end Tile
namespace Tile
lemma bits_read (f : Nat → Nat) (p n i : Nat) (hi : i<n)
 (bd : ∀ j, p ≤ j → j < p+n → f j < 2) : bit (bits f p n) i=f (p+i) := by
 induction n generalizing i p with
 | zero => omega
 | succ n ih =>
   have top := bd p (by omega) (by omega)
   cases i with
   | zero => simp [bit,bits];omega
   | succ i =>
     unfold bit
     rw [bits,pow_succ',← Nat.div_div_eq_div_mul,
       show (f p + 2*bits f (p+1) n)/2=bits f (p+1) n by omega,
       show p+(i+1)=p+1+i by omega]
     exact ih _ _ (by omega) (fun j a b => bd _ (by omega) (by omega))
def Same (n : Nat) (f g : Flow) :=
 ∀ p, p<n → f.e p=g.e p ∧ f.s p=g.s p ∧ f.i p=g.i p ∧ f.j p=g.j p

lemma pair_det {n l r s i j s' i' j' : Nat}
 (p : Pairing n l r s i j) (q : Pairing n l r s' i' j') :
 s=s' ∧ i=i' ∧ j=j' := by
 unfold Pairing at *
 omega

lemma unique {d w h m y : Nat} {f : Flow} (a : Legal d w h f)
 (b : Legal d w h (flow w m y)) (e : bits f.e 0 (w*h)=m) :
 Same (w*h) f (flow w m y) := by
 let g := flow w m y
 have hh : ∀ p, p<w*h → f.e p=g.e p := by
   intro p hp
   change f.e p=bit m p
   rw [← e,bits_read f.e 0 _ _ hp (by
    intro j _ hj
    have hq := a.turn j (by omega)
    unfold Pairing at hq
    omega),Nat.zero_add]
 change Legal d w h g at b
 intro p
 induction p using Nat.strong_induction_on with
 | h p ih =>
   intro hp
   have wp := a.hw
   have hN : f.n w p=g.n w p := by
     unfold Flow.n
     split
     · rfl
     · exact (ih (p-w) (by omega) (by omega)).2.1
   have hL : f.l w p=g.l w p := by
     unfold Flow.l
     split
     · rfl
     · exact hh (p-1) (by omega)
   have ht := a.turn p hp
   rw [hN,hL,hh p hp] at ht
   exact ⟨hh p hp,pair_det ht (b.turn p hp)⟩

lemma pat_mem {a : Nat} (h : a ∈ [10,5]) : ∃ b, a=pat b := by
 simp at h
 rcases h with rfl|rfl
 · exact ⟨true,rfl⟩
 · exact ⟨false,rfl⟩

theorem switch_exact (p : Fin 4) (f : Flow)
 (L : Legal (pack 5 17 p (sw p)) 7 17 f) (he : errors f (pack 5 17 p (sw p)) 7 0 119 ≤ 1) :
 ∃ a b c d, Same 119 f (switchFlow a b c d) ∧ Good (pack 5 17 p (sw p)) 7 17 f := by
 obtain ⟨_,a,ha,b,hb,c,hc,d,hd,eq⟩ := sw_all p L he
 obtain ⟨a,rfl⟩ := pat_mem ha
 obtain ⟨b,rfl⟩ := pat_mem hb
 obtain ⟨c,rfl⟩ := pat_mem hc
 obtain ⟨d,rfl⟩ := pat_mem hd
 have t := switch_ok p a b c d
 have s : Same 119 f (switchFlow a b c d) := unique L t.1 eq
 refine ⟨a,b,c,d,s,L,?_⟩
 intro j hj
 rw [(s _ hj).2.2.1,(s _ hj).2.2.2]
 exact t.2 j hj

theorem rigid_exact (p : Fin 4) (m : Bool) (f : Flow)
 (L : Legal (pack 3 13 p (rg m p)) 5 13 f) (he : errors f (pack 3 13 p (rg m p)) 5 0 65 ≤ 1) :
 Same 65 f (rigidFlow m) ∧ Good (pack 3 13 p (rg m p)) 5 13 f := by
 have t := rigid_ok p m
 have s : Same 65 f (rigidFlow m) := unique L t.1 (rg_all p m L he).2
 refine ⟨s,L,?_⟩
 intro j hj
 rw [(s _ hj).2.2.1,(s _ hj).2.2.2]
 exact t.2 j hj
end Tile
namespace Tile
def Edge (f : Flow) (w n i j : Nat) : Prop :=
 i<n ∧ j<n ∧ ((f.e i=1 ∧ j=i+1) ∨ (f.s i=1 ∧ j=i+w))
instance (f : Flow) (w n i j : Nat) : Decidable (Edge f w n i j) := by
 unfold Edge;infer_instance
def Color {α : Type} (f : Flow) (w n : Nat) (C : Nat → α) : Prop :=
 ∀ i j, Edge f w n i j → C i=C j
structure Cert where
 rep : Nat → Nat
 back : Nat → Nat
 rank : Nat → Nat
def Valid (f : Flow) (w n : Nat) (t : Cert) : Prop :=
 ∀ i, i<n →
 (Edge f w n i (i+1) → t.rep i=t.rep (i+1)) ∧
 (Edge f w n i (i+w) → t.rep i=t.rep (i+w)) ∧
 (t.rep i=i ∨
   ((Edge f w n i (t.back i) ∨ Edge f w n (t.back i) i) ∧
    t.rank (t.back i)<t.rank i ∧ t.rep (t.back i)=t.rep i))

theorem coloring {f : Flow} {w n : Nat} {t : Cert} (ok : Valid f w n t)
 {α : Type} (C : Nat → α) :
 Color f w n C ↔ ∀ i, i<n → C i=C (t.rep i) := by
 constructor
 · intro col i
   induction i using (measure t.rank).wf.induction with
   | h i ih =>
    intro hi
    rcases (ok i hi).2.2 with h|⟨e,u,v⟩
    · rw [h]
    have eq : C i=C (t.back i) := e.elim (col _ _) (fun a => (col _ _ a).symm)
    have hl : t.back i<n := e.elim (fun a => a.2.1) (fun a => a.1)
    exact eq.trans ((ih _ u hl).trans (congrArg C v))
 · intro hc i j h
   have hr : t.rep i=t.rep j := by
    rcases h.2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (ok i h.1).1 h
    · exact (ok i h.1).2.1 h
   exact (hc _ h.1).trans ((congrArg C hr).trans (hc _ h.2.1).symm)

def Check (f : Flow) (w n : Nat) (t : Cert) :=
 (List.range n).all fun i => decide (
  (Edge f w n i (i+1) → t.rep i=t.rep (i+1)) ∧
  (Edge f w n i (i+w) → t.rep i=t.rep (i+w)) ∧
  (t.rep i=i ∨
   ((Edge f w n i (t.back i) ∨ Edge f w n (t.back i) i) ∧
    t.rank (t.back i)<t.rank i ∧ t.rep (t.back i)=t.rep i)))
lemma valid_check {f : Flow} {w n : Nat} {t : Cert} (ok : Check f w n t = true) : Valid f w n t :=
 fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
def read7 (z i : Nat) := z / 128^i % 128
def SW : Bool → Cert
 | false => ⟨read7 0x1ba74e5c82800c142850a140060a142850a003050a1428500182850a142800c142850a140060a142850a003050a1428500182850a142800c142850a140060a142850a003050a1428500182850a142800c142850a140060a142850a003050a1428500182830604080,
  read7 0x1bfa74e5cb569d19f765d98f161c1b6f6bb96ed59cd5f255a94e95fa17674d992ec51ad3e345892614780fdf3d94ee43970ddb43690593160bde2d74ad5295cd5633488d121507d31d386cd273094b15284d0113c3c70d1864517101c305242c80900182830604080,
  read7 0x4008002026101eddc41852c78e6ce604394386b574fe2491a31a3b7d1640c16cde3d8d1c58a64a541f3c284b1549d01d122182b4c84e080ebd625446c3865cb522334182850c3c8190a102071c44c04060c40d245c18204246132c08081142ca1502000010004000⟩
 | true => ⟨read7 0x180f3e7c78800c040810204006020408102003010204081001808102040800c040810204006020408102003010204081001808102040800c040810204006020408102003010204081001808102040800c04081020400602040810200301020408100182040408080,
  read7 0x1bf773e7c78e9d19f665d58f161c1b6f6bb96ed59cd5f255a94e95fa17674d9946c4fad1e345892e14980fdf3d94ee43970ddb43690593160bde2d74ad52950d5733588d1214c7d21d386cd273094b15284d0113c3c70d1864517101c30b242480100182040408080,
  read7 0x4260100040101f2e14170dc78e950e0396c386c988fdd351a324457ceda0c171e33d78cc58a3c7d429642849d409d5311220e214cad8080e6d12558bc386348d22d5c18299203c3050a10c111c1c204065c90d100c1822c4c6090408095282c50102000800200000⟩

set_option maxHeartbeats 12000000 in
theorem validSW (z : Bool) : Valid (switchFlow z (!z) z (!z)) 7 119 (SW z) := by
 apply valid_check
 revert z
 decide +kernel
theorem boundarySW0 : (List.range 7).map (SW false).rep = [0, 1, 1, 3, 3, 5, 6] ∧
 (List.range' 112 7).map (SW false).rep = [0, 5, 114, 114, 116, 116, 6] := by decide +kernel
theorem boundarySW1 : (List.range 7).map (SW true).rep = [0, 1, 2, 2, 4, 4, 6] ∧
 (List.range' 112 7).map (SW true).rep = [0, 113, 113, 115, 115, 1, 6] := by decide +kernel
def RG : Bool → Cert
 | false => ⟨read7 0x406f5e80080c18300101830600203060c004060c180080c18300101830600203060c004060c180080c18300101830600203060c0040604080,
  read7 0x3b74f5eb76cd5c3364c5a395cb562b60bd4274ca5223449551f3c74e213464c17406ca13245480f1c44b0b142440d0c14203181c0040604080,
  read7 0xc440400c1684f1d162901f3828499346c4883054a080e5cb130e1870f241828d20442841824404062c50706081030c0808108140800004000⟩
 | true => ⟨read7 0x47cf8080080408100100810200201020400402040800804081001008102002010204004020408008040810010081020020102040040408080,
  read7 0x3b7cf9c376cd5d3364c583968b562f5ca54274cad22344855253c74e1f3464c1b4054a13245c80f1c34b11142440b0c1420718040040408080,
  read7 0xc020110c1674f211628e1f402849b34644882854c080e4cb170e1890f1c1829120342841024604061c50b0608303040808508040800200000⟩

set_option maxHeartbeats 12000000 in
theorem validRG (z : Bool) : Valid (rigidFlow z) 5 65 (RG z) := by
 apply valid_check
 revert z
 decide +kernel
theorem boundaryRG0 : (List.range 5).map (RG false).rep = [0, 1, 1, 3, 4] ∧
 (List.range' 60 5).map (RG false).rep = [0, 61, 61, 3, 4] := by decide +kernel
theorem boundaryRG1 : (List.range 5).map (RG true).rep = [0, 1, 2, 2, 4] ∧
 (List.range' 60 5).map (RG true).rep = [0, 1, 62, 62, 4] := by decide +kernel
end Tile
namespace Tile
def defect (a b c : Bool) :=
 if a=b then (0,a) else if b=c then (5,b) else (10,c)
def inner (a b c : Bool) (p : Nat) : Bool :=
 let (t,b) := defect a b c
 let i := if b then 2 else 1
 t<p/7 && p/7≤t+5 && i≤p%7 && p%7≤ i+1
def index (a b c : Bool) :=
 let (t,b) := defect a b c
 7*(t+1)+(if b then 2 else 1)
def alt (a b c d : Bool) := b=(!a) ∧ c=a ∧ d=(!a)
instance (a b c d : Bool) : Decidable (alt a b c d) := by
 unfold alt; infer_instance

set_option maxHeartbeats 20000000 in
theorem check_defect : ∀ a b c d : Bool, ¬ alt a b c d →
 index a b c <119 ∧ inner a b c (index a b c)=true ∧
 ((List.range 119).all fun i => decide (
   ((i<7 ∨ 112≤ i) → inner a b c i=false) ∧
   (Edge (switchFlow a b c d) 7 119 i (i+1) → inner a b c i=inner a b c (i+1)) ∧
   (Edge (switchFlow a b c d) 7 119 i (i+7) → inner a b c i=inner a b c (i+7))))=true := by
 decide +kernel
def NoLoop (f : Flow) :=
 ∀ C : Nat → Bool, Color f 7 119 C →
 (∀ i, i<119 → (i<7 ∨ 112≤ i) → C i=false) → ∀ i, i<119 → C i=false
lemma alternating {a b c d : Bool} (ok : NoLoop (switchFlow a b c d)) :
 alt a b c d := by
 by_contra bad
 obtain ⟨hl,ht,h⟩ := check_defect a b c d bad
 simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
 have hc : Color (switchFlow a b c d) 7 119 (inner a b c) := by
  intro i j e
  rcases e.2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (h i e.1).2.1 e
  · exact (h i e.1).2.2 e
 exact Bool.noConfusion (ht.symm.trans (ok _ hc (fun i hi => (h i hi).1) _ hl))

theorem Edge.eq {f g : Flow} {w n i j : Nat} (s : Same n f g) :
 Edge f w n i j ↔ Edge g w n i j := by
 unfold Edge
 by_cases h : i<n
 · rw [(s _ h).1,(s _ h).2.1]
 · simp [h]
theorem Color.eq {f g : Flow} {w n : Nat} {α : Type} {C : Nat → α} (s : Same n f g) :
 Color f w n C ↔ Color g w n C := by
 simp only [Color,Edge.eq s]
theorem switch_color (p : Fin 4) (f : Flow)
 (L : Legal (pack 5 17 p (sw p)) 7 17 f) (he : errors f (pack 5 17 p (sw p)) 7 0 119 ≤ 1)
 (ok : NoLoop f) :
 ∃ a, Same 119 f (switchFlow a (!a) a (!a)) ∧
  Good (pack 5 17 p (sw p)) 7 17 f ∧
  ∀ C : Nat → Bool, Color f 7 119 C ↔ ∀ i, i<119 → C i=C ((SW a).rep i) := by
 obtain ⟨a,b,c,d,s,g⟩ := switch_exact p f L he
 obtain ⟨b1,c1,d1⟩ := alternating (a:=a) (b:=b) (c:=c) (d:=d)
   (fun C hc => ok C ((Color.eq s).mpr hc))
 subst b c d
 exact ⟨a,s,g,fun C => (Color.eq s).trans (coloring (validSW a) C)⟩
theorem rigid_color (p : Fin 4) (m : Bool) (f : Flow)
 (L : Legal (pack 3 13 p (rg m p)) 5 13 f) (he : errors f (pack 3 13 p (rg m p)) 5 0 65 ≤ 1) :
 Same 65 f (rigidFlow m) ∧ Good (pack 3 13 p (rg m p)) 5 13 f ∧
 ∀ C : Nat → Bool, Color f 5 65 C ↔ ∀ i, i<65 → C i=C ((RG m).rep i) := by
 obtain ⟨s,g⟩ := rigid_exact p m f L he
 exact ⟨s,g,fun C => (Color.eq s).trans (coloring (validRG m) C)⟩
end Tile
namespace Tile
theorem switch_spans (b : Bool) : NoLoop (switchFlow b (!b) b (!b)) := by
 have aux : ∀ b : Bool, ∀ i : Fin 119,
    (SW b).rep i < 119 ∧ ((SW b).rep i < 7 ∨ 112 ≤ (SW b).rep i) := by decide +kernel
 intro C hc z i hi
 rw [(coloring (validSW b) C).mp hc i hi]
 exact z _ (aux b ⟨i,hi⟩).1 (aux b ⟨i,hi⟩).2
theorem switch_has_mode (p : Fin 4) (b : Bool) :
 Good (pack 5 17 p (sw p)) 7 17 (switchFlow b (!b) b (!b)) ∧
 NoLoop (switchFlow b (!b) b (!b)) ∧
 ∀ C : Nat → Bool, Color (switchFlow b (!b) b (!b)) 7 119 C ↔
   ∀ i, i<119 → C i=C ((SW b).rep i) :=
 ⟨switch_ok _ _ _ _ _,switch_spans _,coloring (validSW b)⟩
end Tile
/- Counting double-colorings of adjacent strand matchings.
   Adapted from Luka Uljaj, rolling-die-np, Apache-2.0. -/
namespace PS
inductive Gate where
  | rigid (i : Nat) | switch (i : Nat)
  deriving DecidableEq, Repr
abbrev State := List Bool → Nat
abbrev Op := State → State
def cup : Op := fun f xs => match xs with
  | a::b::rest => if a = b then f rest else 0
  | _ => 0
def cap : Op := fun f rest => f (false::false::rest) + f (true::true::rest)
def rigid : Op := fun f => cup (cap f)
def onRight (act : Op) : Op := fun f xs => match xs with
  | [] => 0
  | h::t => act (fun z => f (h::z)) t
def atLane : Nat → Op → Op
  | 0, op => op
  | i+1, op => onRight (atLane i op)
def applyGate (mode : Bool) (switchOp : Bool → Op) : Gate → Op
  | .rigid i => atLane i rigid
  | .switch i => atLane i (switchOp mode)
def bank (a : Nat) : Nat → Op
  | 0, f => f
  | k+1, f => atLane a cup (bank a k f)
def switchAction (right : Bool) (f : State) : State := fun xs => match xs with
  | a::b::c::d::e::tail =>
    if right then
      if b=c ∧ d=e then
        f (false::false::false::false::a::tail) + f (false::false::true::true::a::tail) +
        f (true::true::false::false::a::tail) + f (true::true::true::true::a::tail)
      else 0
    else
      if a=b ∧ c=d then
        f (e::false::false::false::false::tail) + f (e::false::false::true::true::tail) +
        f (e::true::true::false::false::tail) + f (e::true::true::true::true::tail)
      else 0
  | _ => 0
def close : Nat → State → Nat
  | 0, f => f []
  | k+1, f => close k (fun xs => f (false::false::xs)) +
                close k (fun xs => f (true::true::xs))
def gateBits (bs : List Bool) : Gate → List Bool
  | .switch _ => bs.tail
  | .rigid _ => bs
def gateRun : List Bool → List Gate → State → State
  | _, [], f => f
  | bs, g::gs, f => gateRun (gateBits bs g) gs (applyGate (bs.headD false) switchAction g f)
def emptyState : State
  | [] => 1
  | _ :: _ => 0
def rigidRows : List Bool → List (List Bool)
  | a::b::t => if a=b then [false::false::t,true::true::t] else []
  | _ => []
def switchRows (right : Bool) : List Bool → List (List Bool)
  | a::b::c::d::e::t =>
    if right then
      if b=c ∧ d=e then [false::false::false::false::a::t,false::false::true::true::a::t,
        true::true::false::false::a::t,true::true::true::true::a::t] else []
    else
      if a=b ∧ c=d then [e::false::false::false::false::t,e::false::false::true::true::t,
        e::true::true::false::false::t,e::true::true::true::true::t] else []
  | _ => []
def carry : Nat → (List Bool → List (List Bool)) → List Bool → List (List Bool)
  | 0, fs, xs => fs xs
  | _+1, _, [] => []
  | i+1, fs, h::t => (carry i fs t).map (h::·)
def previous (g : Gate) (m : Bool) : List Bool → List (List Bool) :=
  match g with
  | .rigid i => carry i rigidRows
  | .switch i => carry i (switchRows m)
private theorem rigid_sum (f : State) (xs : List Bool) :
    rigid f xs = ((rigidRows xs).map f).sum := by
  match xs with
  | [] | [_] => rfl
  | a::b::t => by_cases eq : a=b <;> simp [rigid,cup,cap,rigidRows,eq]
private theorem switch_sum (m : Bool) (f : State) (xs : List Bool) :
    switchAction m f xs = ((switchRows m xs).map f).sum := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | a::b::c::d::e::t =>
    cases m
    · by_cases h : a=b ∧ c=d <;> simp [switchAction,switchRows,h,Nat.add_assoc]
    · by_cases h : b=c ∧ d=e <;> simp [switchAction,switchRows,h,Nat.add_assoc]
private theorem same_sum (op : Op) (fs : List Bool → List (List Bool))
    (law : ∀ f xs, op f xs = ((fs xs).map f).sum) (i : Nat) (f : State) (xs : List Bool) :
    atLane i op f xs = ((carry i fs xs).map f).sum := by
  induction i generalizing f xs with
  | zero => exact law f xs
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons h t => simpa [atLane,onRight,carry,List.map_map,Function.comp_def] using ih (fun z => f (h::z)) t
theorem previous_sum (g : Gate) (m : Bool) (f : State) (xs : List Bool) :
    applyGate m switchAction g f xs = ((previous g m xs).map f).sum := by
  cases g with
  | rigid i => exact same_sum _ _ rigid_sum _ _ _
  | switch i => exact same_sum _ _ (switch_sum m) _ _ _
theorem previous_nodup (g : Gate) (m : Bool) (xs : List Bool) :
    (previous g m xs).Nodup := by
  have go (i : Nat) (fs : List Bool → List (List Bool)) (base : ∀ s, (fs s).Nodup)
      (s : List Bool) : (carry i fs s).Nodup := by
    induction i generalizing s with
    | zero => exact base s
    | succ i ih =>
      cases s with
      | nil => simp [carry]
      | cons h t =>
        apply List.pairwise_map.mpr
        exact (ih t).imp (fun ne eq => ne (List.cons.inj eq).2)
  cases g with
  | rigid i =>
    apply go
    intro s
    match s with
    | [] | [_] => simp [rigidRows]
    | a::b::t => by_cases h : a=b <;> simp [rigidRows,h]
  | switch i =>
    apply go
    intro s
    match s with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [switchRows]
    | a::b::c::d::e::t =>
      cases m
      · by_cases h : a=b ∧ c=d <;> simp [switchRows,h]
      · by_cases h : b=c ∧ d=e <;> simp [switchRows,h]
theorem previous_length {g : Gate} {m : Bool} {x y : List Bool} (h : x ∈ previous g m y) :
    x.length = y.length := by
  have go (i : Nat) (fs : List Bool → List (List Bool))
      (base : ∀ t z, z ∈ fs t → z.length=t.length)
      (s z : List Bool) (hz : z∈carry i fs s) : z.length=s.length := by
    induction i generalizing s z with
    | zero => exact base _ _ hz
    | succ i ih =>
      cases s with
      | nil => contradiction
      | cons h t =>
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
        simp [ih _ _ hv]
  cases g with
  | rigid i =>
    refine go i rigidRows ?_ _ _ h
    intro s z hz
    match s with
    | [] | [_] => contradiction
    | a::b::t =>
      by_cases eq : a=b
      · simp [rigidRows,eq] at hz; rcases hz with rfl | rfl <;> rfl
      · simp [rigidRows,eq] at hz
  | switch i =>
    refine go i (switchRows m) ?_ _ _ h
    intro s z hz
    match s with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => contradiction
    | a::b::c::d::e::t =>
      cases m <;> unfold switchRows at hz <;> simp only [Bool.false_eq_true,if_false,if_true] at hz
      all_goals split at hz
      all_goals first | contradiction | (simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> rfl)
abbrev Row := List Bool
abbrev History := List Row
abbrev Chosen := Gate × Bool
def pairedRows : Nat → List Row
  | 0 => [[]]
  | k+1 => (pairedRows k).map (false::false::·) ++ (pairedRows k).map (true::true::·)
theorem paired_length {k : Nat} {row : Row} (h : row ∈ pairedRows k) : row.length=2*k := by
  induction k generalizing row with
  | zero =>
    have eq : row=[] := by simpa [pairedRows] using h
    simp [eq]
  | succ k ih =>
    rcases List.mem_append.mp h with l | l <;> obtain ⟨r,hr,rfl⟩ := List.mem_map.mp l <;>
      simp [ih hr,Nat.mul_succ]
private theorem cons_nodup {α : Type} {xs : List (List α)} (h : xs.Nodup) (v : α) :
    (xs.map (v::·)).Nodup :=
  List.pairwise_map.mpr (h.imp (fun ne e => ne (List.cons.inj e).2))
theorem paired_nodup (k : Nat) : (pairedRows k).Nodup := by
  induction k with
  | zero => simp [pairedRows]
  | succ k ih =>
    apply List.pairwise_append.mpr
    have nd (b : Bool) : ((pairedRows k).map (b::b::·)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun ne e => ne (List.cons.inj (List.cons.inj e).2).2))
    refine ⟨nd _,nd _,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp
theorem top_count (k : Nat) (row : Row) :
    bank 0 k emptyState row = if row ∈ pairedRows k then 1 else 0 := by
  induction k generalizing row with
  | zero => cases row <;> simp [pairedRows,bank,emptyState]
  | succ k ih =>
    cases row with
    | nil => simp [bank,atLane,cup,pairedRows]
    | cons a t =>
      cases t with
      | nil => simp [bank,atLane,cup,pairedRows]
      | cons b t => cases a <;> cases b <;> simp [bank,atLane,cup,pairedRows,ih]
theorem close_sum (k : Nat) (f : State) : close k f = ((pairedRows k).map f).sum := by
  have add (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.add_assoc]
  induction k generalizing f with
  | zero => simp [close,pairedRows]
  | succ k ih => simp [close,pairedRows,ih,List.map_map,Function.comp_def,add]
def withModes : List Bool → List Gate → List Chosen
  | _, [] => []
  | bs, g::gs => (g,bs.headD false)::withModes (gateBits bs g) gs
def advance : List Chosen → State → State
  | [], f => f
  | (g,m)::gs,f => advance gs (applyGate m switchAction g f)
theorem withModes_run (bs : List Bool) (gs : List Gate) (f : State) :
    advance (withModes bs gs) f = gateRun bs gs f := by
  induction gs generalizing bs f with
  | nil => rfl
  | cons _ _ ih => exact ih _ _
theorem advance_append (a b : List Chosen) (f : State) :
    advance (a++b) f = advance b (advance a f) := by
  induction a generalizing f with
  | nil => rfl
  | cons x a ih => exact ih _
def histories (k : Nat) : List Chosen → Row → List History
  | [], y => if y ∈ pairedRows k then [[y]] else []
  | (g,m)::more, y => (previous g m y).flatMap fun x => (histories k more x).map (y::·)
theorem history_head {k : Nat} (ops : List Chosen) {y : Row} {h : History}
    (hp : h ∈ histories k ops y) : h.head? = some y := by
  cases ops with
  | nil =>
    by_cases top : y ∈ pairedRows k
    · simp [histories,top] at hp; simp [hp]
    · simp [histories,top] at hp
  | cons step more =>
    obtain ⟨_,_,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    rfl
theorem histories_nodup (k : Nat) (ops : List Chosen) (y : Row) :
    (histories k ops y).Nodup := by
  induction ops generalizing y with
  | nil => by_cases top : y∈pairedRows k <;> simp [histories,top]
  | cons step more ih =>
    rcases step with ⟨g,m⟩
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => cons_nodup (ih x) y, (previous_nodup g m y).imp ?_⟩
    intro a b diff s hs t ht eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have uv := (List.cons.inj eq).2
    rw [← uv] at hv
    exact diff (Option.some.inj ((history_head more hu).symm.trans (history_head more hv)))
theorem histories_count (k : Nat) (ops : List Chosen) (y : Row) :
    (histories k ops y).length = advance ops.reverse (bank 0 k emptyState) y := by
  induction ops generalizing y with
  | nil => by_cases eq : y∈pairedRows k <;> simp [histories,advance,top_count,eq]
  | cons step more ih =>
    rcases step with ⟨g,m⟩
    simp [histories,List.length_flatMap,List.reverse_cons,advance_append,advance,previous_sum,ih]
def complete (k : Nat) (ops : List Chosen) : List History := (pairedRows k).flatMap (histories k ops.reverse)
theorem complete_nodup (k : Nat) (ops : List Chosen) : (complete k ops).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => histories_nodup _ _ _,(paired_nodup k).imp ?_⟩
  intro x y diff h hh h' hh' eq
  subst h'
  exact diff (Option.some.inj ((history_head _ hh).symm.trans (history_head _ hh')))
theorem complete_count (k : Nat) (ops : List Chosen) :
    (complete k ops).length = close k (advance ops (bank 0 k emptyState)) := by
  simp [complete,close_sum,List.length_flatMap,histories_count]
def consistent (k : Nat) : List Chosen → History → Prop
  | [], [t] => t ∈ pairedRows k
  | (g,m)::gs, y::x::xs => x ∈ previous g m y ∧ consistent k gs (x::xs)
  | _,_ => False
theorem histories_spec (k : Nat) (ops : List Chosen) (y : Row) (rs : History) :
    (y::rs) ∈ histories k ops y ↔ consistent k ops (y::rs) := by
  induction ops generalizing y rs with
  | nil => cases rs <;> by_cases eq : y∈pairedRows k <;> simp [histories,consistent,eq]
  | cons step more ih =>
    obtain ⟨g,m⟩ := step
    cases rs with
    | nil =>
      simp [consistent,histories]
      intro x hx empty
      have h := history_head more empty
      contradiction
    | cons x t =>
      simp only [histories,List.mem_flatMap,List.mem_map,List.cons.injEq,true_and,exists_eq_right,
        consistent]
      constructor
      · rintro ⟨u,hu,rest⟩
        have start := history_head more rest
        have eq : x=u := Option.some.inj start
        subst u
        exact ⟨hu,(ih _ _).mp rest⟩
      · rintro ⟨head,rest⟩
        exact ⟨_,head,(ih _ _).mpr rest⟩
theorem complete_spec (k : Nat) (ops : List Chosen) (x : Row) (rs : History) :
    x::rs ∈ complete k ops ↔ x ∈ pairedRows k ∧ consistent k ops.reverse (x::rs) := by
  constructor
  · intro mem
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp mem
    have eq : x=y := Option.some.inj (history_head _ hm)
    subst y
    exact ⟨hy,(histories_spec _ _ _ _).mp hm⟩
  · rintro ⟨h,ok⟩
    exact List.mem_flatMap.mpr ⟨x,h,(histories_spec _ _ _ _).mpr ok⟩
theorem carry_prefix (p t : Row) (fs : Row → List Row) :
    carry p.length fs (p++t) = (fs t).map (p++·) := by
  induction p with
  | nil => simp [carry]
  | cons h p ih => simp [carry,ih,List.map_map,Function.comp_def]
theorem mem_carried {p q x y : Row} (eq : p.length=q.length) (fs : Row → List Row) :
    p++x ∈ carry q.length fs (q++y) ↔ p=q ∧ x∈fs y := by
  rw [carry_prefix]
  constructor
  · rintro h
    obtain ⟨z,hz,append⟩ := List.mem_map.mp h
    exact ⟨List.append_inj_left append.symm eq,
      (List.append_inj_right append.symm eq) ▸ hz⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩
theorem count_nodup {α : Type} [DecidableEq α] {xs : List α} (nd : xs.Nodup) (x : α) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : v=x
    · subst v; simp [List.count_cons,List.count_eq_zero.mpr out]
    · simp [List.count_cons,eq,Ne.symm eq,ih tail]
theorem two_iff {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (nd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (ne : a≠b) :
    xs.length=2 ↔ ∀ x ∈ xs, x=a ∨ x=b := by
  constructor
  · intro len
    match xs with
    | [] | [_] | _::_::_::_ => simp at len
    | [p,q] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [or_comm]
  · intro cover
    have perm : xs.Perm [a,b] := by
      apply List.perm_iff_count.mpr
      intro x
      rw [count_nodup nd,count_nodup (by simp [ne] : [a,b].Nodup)]
      have iff : x ∈ xs ↔ x ∈ [a,b] := by
        constructor
        · intro h; simpa using cover x h
        · intro h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> assumption
      simp [iff]
    exact perm.length_eq
end PS
namespace PS
def swOp (b:Bool) (f:State) :=
 if b then onRight (cup ∘ cup) (cap (cap f)) else cup (cup (onRight (cap ∘ cap) f))
def act (a:State×Row) (q:Bool×ℕ) :=
 ((onRight^[q.2]) (if q.1 then swOp (a.2.headD false) else cup ∘ cap) a.1,
   if q.1 then a.2.tail else a.2)
def unpack (q:Bool×ℕ) := if q.1 then Gate.switch q.2 else Gate.rigid q.2

theorem swOp_eq (b:Bool) : swOp b=switchAction b := by
 funext f l
 match l with
 | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    cases b <;> simp [swOp,switchAction,cup,onRight,cap]
    all_goals split <;> rfl
 | a::c::d::e::g::t =>
   cases b <;> simp [swOp,switchAction,cup,onRight,cap] <;>
     split_ifs <;> first | contradiction | omega | grind
lemma iter (k:Nat) (o:Op) : (onRight^[k]) o=atLane k o := by
 induction k with
 | zero => rfl
 | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
lemma bank_eq (k:Nat) : (cup^[k]) (fun x => if x=[] then 1 else 0)=bank 0 k emptyState := by
 induction k with
 | zero => funext l;cases l <;> rfl
 | succ k ih => rw [Function.iterate_succ_apply',ih];rfl
lemma close_add (k:Nat) (f g:State) :
 close k (fun x => f x + g x)=close k f + close k g := by
 rw [close_sum,close_sum,close_sum]
 generalize pairedRows k = ys
 induction ys with
 | nil => rfl
 | cons a ys ih => simp [ih];omega
lemma close_eq (k:Nat) (f:State) : (cap^[k]) f []=close k f := by
 induction k generalizing f with
 | zero => rfl
 | succ k ih =>
   rw [Function.iterate_succ_apply,ih,close]
   exact close_add k (fun l => f (false::false::l)) (fun l => f (true::true::l))
lemma fold_eq (f:State) (bs:Row) (g:List (Bool×ℕ)) :
 (g.foldl act (f,bs)).1=gateRun bs (g.map unpack) f := by
 induction g generalizing f bs with
 | nil => rfl
 | cons q g ih =>
   simp only [List.foldl_cons,act,iter,swOp_eq,ih,List.map_cons,gateRun,unpack]
   cases q.1 <;> rfl
theorem eval (k:Nat) (g:List (Bool×ℕ)) (bs:Row) :
 (cap^[k]) (g.foldl act ((cup^[k]) (fun x => if x=[] then 1 else 0),bs)).1 [] =
 (complete k (withModes bs (g.map unpack))).length := by
 rw [close_eq,bank_eq,fold_eq,complete_count,withModes_run]
end PS
namespace PS
open Tile
inductive Style
 | sw (b : Bool)
 | rg (m : Bool)
namespace Style
def width : Style → Nat | sw _ => 5 | rg _ => 3
def n : Style → Nat | sw _ => 119 | rg _ => 65
def cert : Style → Cert | sw b => SW (!b) | rg m => RG m
def flow : Style → Flow
 | sw b => switchFlow (!b) b (!b) b
 | rg m => rigidFlow m
def pins (s : Style) (top : Bool) :=
 List.range' (if top then 1 else s.n-(s.width+2)+1) s.width
def rows : Style → Row → List Row
 | sw b => switchRows b
 | rg m => carry m.toNat rigidRows
def labels (s : Style) (x : Nat) : Nat :=
 let p : Fin 4 := ⟨x%4, by omega⟩
 match s with
 | sw _ => pack 5 17 p (Tile.sw p)
 | rg m => pack 3 13 p (Tile.rg m p)
def marked (s : Style) (x : Nat) (f : Flow) :=
 match s with
 | sw _ => Legal (s.labels x) 7 17 f ∧ errors f (s.labels x) 7 0 119 ≤ 1 ∧ NoLoop f
 | rg _ => Legal (s.labels x) 5 13 f ∧ errors f (s.labels x) 5 0 65 ≤ 1

theorem valid (s : Style) : Valid s.flow (s.width+2) s.n s.cert := by
 cases s with
 | sw b => simpa [flow,width,n,cert] using validSW (!b)
 | rg m => exact validRG m
def ls : Style → List Nat × List Nat
 | sw true => ([1,1,3,3,5],[5,114,114,116,116])
 | sw false => ([1,2,2,4,4],[113,113,115,115,1])
 | rg false => ([1,1,3],[61,61,3])
 | rg true => ([1,2,2],[1,62,62])
theorem endpoints : ∀ s : Style,
 (s.pins true).map s.cert.rep=s.ls.1 ∧ (s.pins false).map s.cert.rep=s.ls.2 := by
 intro s; cases s <;> rename_i b <;> cases b <;> decide +kernel

def Joined (s : Style) (u v : Row) :=
 ∃ C : Nat → Bool, Color s.flow (s.width+2) s.n C ∧
   (s.pins true).map C=u ∧ (s.pins false).map C=v

lemma joined (s : Style) (u v : Row) :
 s.Joined u v ↔ ∃ C : Nat → Bool, s.ls.1.map C=u ∧ s.ls.2.map C=v := by
 have top := (s.endpoints).1
 have bot := (s.endpoints).2
 rw [←top,←bot]
 simp only [List.map_map]
 constructor
 · rintro ⟨c,h,t,b⟩
   have he := (coloring s.valid c).mp h
   have equ (x : Bool) : (s.pins x).map (c ∘ s.cert.rep)=(s.pins x).map c := by
    apply List.map_congr_left
    intro i hi
    apply Eq.symm (he i _)
    simp only [pins,List.mem_range'_1] at hi
    cases s <;> cases x <;> simp [width,n] at * <;> omega
   exact ⟨c,(equ true).trans t,(equ false).trans b⟩
 · rintro ⟨c,t,b⟩
   refine ⟨c ∘ s.cert.rep,?_,t,b⟩
   intro i j h
   exact congrArg c (by
    rcases h.2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (s.valid _ h.1).1 h
    · exact (s.valid _ h.1).2.1 h)

lemma rows_of_joined (s : Style) {u v : Row} (h : s.Joined u v) :
 u ∈ s.rows v := by
 obtain ⟨c,rfl,rfl⟩ := (joined ..).mp h
 cases s with
 | sw b =>
   cases b
   · cases ha : c 2 <;> cases hb : c 4 <;> simp [ls,rows,switchRows,ha,hb]
   · cases ha : c 1 <;> cases hb : c 3 <;> simp [ls,rows,switchRows,ha,hb]
 | rg m =>
   cases m
   · cases ha : c 1 <;> simp [ls,rows,carry,rigidRows,ha]
   · cases ha : c 2 <;> simp [ls,rows,carry,rigidRows,ha]

lemma joined_of_rows (s : Style) {u v : Row} (hv : v.length=s.width) (h : u ∈ s.rows v) :
 s.Joined u v := by
 rw [joined]
 cases s with
 | sw b =>
   match v with
   | [a,d,e,f,g] =>
     cases b
     · simp [rows,switchRows] at h
       obtain ⟨⟨hd,hf⟩,h⟩ := h
       subst d f
       refine ⟨fun i => if i=113 then a else if i=115 then e else u[i-1]?.getD false,?_⟩
       rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
     · simp [rows,switchRows] at h
       obtain ⟨⟨he,hg⟩,h⟩ := h
       subst e g
       refine ⟨fun i => if i=114 then d else if i=116 then f else u[i-1]?.getD false,?_⟩
       rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
   | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp [width] at hv
 | rg m =>
   match v with
   | [a,b,c] =>
     cases m
     · simp [rows,carry,rigidRows] at h
       obtain ⟨hb,h⟩ := h
       subst b
       refine ⟨fun i => if i=61 then a else u[i-1]?.getD false,?_⟩
       rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩
     · simp [rows,carry,rigidRows] at h
       obtain ⟨z,⟨hc,hz⟩,rfl⟩ := h
       subst c
       refine ⟨fun i => if i=62 then b else (a::z)[i-1]?.getD false,?_⟩
       rcases hz with rfl|rfl <;> exact ⟨rfl,rfl⟩
   | [] | [_] | [_,_] | _::_::_::_::_ => simp [width] at hv
end Style
end PS
namespace PS
def site (w : Nat) (q : Chosen) : ℕ×Style :=
 match q.1 with
 | .switch i => (i,.sw q.2)
 | .rigid i => if i+2<w then (i,.rg false) else (i-1,.rg true)
def fits (w : Nat) (g : Gate) :=
 match g with
 | .switch i => i+5≤w
 | .rigid i => i+2≤w
def Panel (w : Nat) (q : Chosen) (u v : Row) :=
 let (i,s) := site w q
 ∃ l a b r : Row, l.length=i ∧ b.length=s.width ∧
  u=l++a++r ∧ v=l++b++r ∧ s.Joined a b

lemma bounds {w : Nat} (q : Chosen) (hw : 3≤w) (hq : fits w q.1) :
 (site w q).1 + (site w q).2.width ≤ w := by
 rcases q with ⟨g,m⟩
 cases g <;> simp [fits,site,Style.width] at *
 · split <;> simp [Style.width] <;> omega
 · exact hq

lemma rows_suffix (s : Style) (v t : Row) (hv : v.length=s.width) :
 s.rows (v++t)=(s.rows v).map (· ++t) := by
 cases s with
 | sw b =>
   match v with
   | [a,c,d,e,f] => cases b <;> simp [Style.rows,switchRows] <;> split <;> rfl
   | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp [Style.width] at hv
 | rg m =>
   match v with
   | [a,b,c] => cases m <;> simp [Style.rows,carry,rigidRows] <;> split <;> rfl
   | [] | [_] | [_,_] | _::_::_::_::_ => simp [Style.width] at hv

lemma prev_at_tile {w : Nat} (q : Chosen) (hw : 3≤w) (hq : fits w q.1)
 (p v : Row) (hp : p.length=(site w q).1) :
 previous q.1 q.2 (p++v) = ((site w q).2.rows v).map (p++·) := by
 rcases q with ⟨g,m⟩
 cases g with
 | switch i =>
   simp only [site] at hp
   simp only [previous,site,Style.rows]
   rw [← hp,carry_prefix]
 | rigid i =>
   simp only [site] at hp ⊢
   by_cases h : i+2<w
   · rw [if_pos h] at hp ⊢
     change p.length=i at hp
     subst i
     exact carry_prefix p v _
   · rw [if_neg h] at hp ⊢
     change p.length=i-1 at hp
     have hi : i=p.length+1 := by omega
     change carry i rigidRows (p++v)=_
     rw [hi]
     have hcarry (x : Row) : carry (p.length+1) rigidRows (p++x) =
       (carry 1 rigidRows x).map (p++·) := by
      clear hp hi
      induction p with
      | nil => simp
      | cons a p ih => simp [carry,ih,List.map_map,Function.comp_def]
     exact hcarry v

theorem panel_iff {w : Nat} (q : Chosen) (hw : 3≤w) (hq : fits w q.1)
 (u v : Row) (hv : v.length=w) :
 Panel w q u v ↔ u∈previous q.1 q.2 v := by
 let o := site w q
 change (∃ l a b r : Row, l.length=o.1 ∧ b.length=o.2.width ∧
   u=l++a++r ∧ v=l++b++r ∧ o.2.Joined a b) ↔ _
 constructor
 · rintro ⟨l,a,b,r,hp,hb,rfl,rfl,h⟩
   rw [List.append_assoc l b,prev_at_tile q hw hq l _ hp]
   change _ ∈ (o.2.rows (b++r)).map _
   rw [rows_suffix _ _ _ hb]
   exact List.mem_map.mpr ⟨a++r,List.mem_map.mpr ⟨a,o.2.rows_of_joined h,rfl⟩,
     (List.append_assoc ..).symm⟩
 · let l:=v.take o.1
   let b:=(v.drop o.1).take o.2.width
   let r:=(v.drop o.1).drop o.2.width
   have hlen : o.1+o.2.width≤w := bounds q hw hq
   have hl : l.length=o.1 := by simp [l];omega
   have hb : b.length=o.2.width := by simp [b];omega
   have eq : v=l++(b++r) := by simp [l,b,r]
   intro h
   rw [eq,prev_at_tile q hw hq l _ hl] at h
   change _ ∈ (o.2.rows (b++r)).map _ at h
   rw [rows_suffix _ _ _ hb] at h
   obtain ⟨_,ht,rfl⟩ := List.mem_map.mp h
   obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
   exact ⟨l,a,b,r,hl,hb,(List.append_assoc ..).symm,
     eq.trans (List.append_assoc ..).symm,o.2.joined_of_rows hb ha⟩
abbrev same (w : Nat) (b : Bool) := List.replicate w b

lemma same_panel {w : Nat} (q : Chosen) (hw : 3≤w) (hq : fits w q.1) (z : Bool) :
 Panel w q (same w z) (same w z) := by
 let o := site w q
 let b := same o.2.width z
 have bound : o.1 + o.2.width ≤ w := bounds q hw hq
 have eq : same w z=same o.1 z++b++same (w-(o.1+o.2.width)) z := by
  simp only [b,same, ← List.replicate_add]
  rw [Nat.add_sub_of_le bound]
 refine ⟨same o.1 z,b,b,same (w-(o.1+o.2.width)) z,List.length_replicate,
   List.length_replicate,eq,eq,fun _ => z,fun _ _ _ => rfl,?_,?_⟩ <;>
   simp [b,same,o,Style.pins,List.map_const'] <;> rfl

lemma same_paired (k : Nat) (z : Bool) : same (2*k) z ∈ pairedRows k := by
 induction k with
 | zero => simp [pairedRows,same]
 | succ k ih =>
   rw [pairedRows]
   have h : same (2*(k+1)) z=z::z::same (2*k) z := by
    simp [Nat.mul_succ,same,List.replicate_succ]
   rw [h]
   cases z
   · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
   · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
end PS
namespace PS
def Fits (w:ℕ) (gs : List Chosen) := ∀ q∈gs, fits w q.1
def stack (k:ℕ) : List Chosen → History → Prop
 | [],[t] => t∈pairedRows k
 | q::qs,y::x::xs => Panel (2*k) q x y ∧ stack k qs (x::xs)
 | _,_ => False
def Painted (k:ℕ) (gs:List Chosen) (s:History) :=
 ∃ y ys, s=y::ys ∧ y∈pairedRows k ∧ stack k gs.reverse s
def flat (k n : ℕ) (z : Bool) := List.replicate n (same (2*k) z)
def Connected (k:ℕ) (gs:List Chosen) :=
 ∀ s, Painted k gs s → ∃ b, s=flat k (gs.length+1) b

variable {k:ℕ} {gs : List Chosen}
theorem stack_iff (hk:3≤2*k) (fit : Fits (2*k) gs) {y:Row} (hy:y.length=2*k) (xs:History) :
 stack k gs (y::xs) ↔ consistent k gs (y::xs) := by
 induction gs generalizing y xs with
 | nil => cases xs <;> simp [stack,consistent]
 | cons q gs ih =>
   rcases q with ⟨g,m⟩
   cases xs with
   | nil => simp [stack,consistent]
   | cons x xs =>
     rw [stack,consistent,panel_iff _ hk (fit _ (by simp)) _ _ hy]
     apply and_congr_right
     intro a
     exact ih (fun g h => fit g (by simp [h])) ((previous_length a).trans hy) _

theorem painted_iff (hk:3≤2*k) (fit : Fits (2*k) gs) (s:History) :
 Painted k gs s ↔ s∈complete k gs := by
 cases s with
 | nil =>
   constructor
   · simp [Painted]
   · intro h
     obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
     have := history_head _ h
     contradiction
 | cons y ys =>
   rw [complete_spec]
   constructor
   · rintro ⟨t,ts,he,hp,hq⟩
     cases he
     exact ⟨hp,(stack_iff hk (gs:=gs.reverse) (fun g h => fit g (List.mem_reverse.mp h)) (paired_length hp) _).mp hq⟩
   · rintro ⟨hp,hq⟩
     exact ⟨y,ys,rfl,hp,(stack_iff hk (gs:=gs.reverse) (fun g h => fit g (List.mem_reverse.mp h)) (paired_length hp) _).mpr hq⟩

lemma const_stack (hk:3≤2*k) (fit:Fits (2*k) gs) (b : Bool) :
 stack k gs (flat k (gs.length+1) b) := by
 induction gs with
 | nil => exact same_paired k b
 | cons q qs ih =>
   simp only [flat,List.length_cons,List.replicate_succ,stack]
   constructor
   · exact same_panel _ hk (fit q (by simp)) b
   · simpa only [flat,List.replicate_succ] using
       ih (fun g h => fit g (by simp [h]))

lemma const_painted (hk:3≤2*k) (fit:Fits (2*k) gs) (b:Bool) :
 Painted k gs (flat k (gs.length+1) b) := by
 refine ⟨same (2*k) b,flat k gs.length b,by simp [flat,List.replicate_succ],same_paired _ _,?_⟩
 simpa only [List.length_reverse] using const_stack (gs:=gs.reverse) hk
   (fun q h => fit q (List.mem_reverse.mp h)) b

theorem count_iff (hk:3≤2*k) (fit:Fits (2*k) gs) :
 (complete k gs).length=2 ↔ Connected k gs := by
 have u := fun b => (painted_iff hk fit _).mp (const_painted hk fit b)
 have n : flat k (gs.length+1) false ≠ flat k (gs.length+1) true := by
  intro e
  have h := congrArg (fun s:History => (s.headD []).headD false) e
  have len : ∃ n,2*k=n+1 := ⟨2*k-1,by omega⟩
  obtain ⟨v,hv⟩ := len
  simp [flat,same,hv,List.replicate_succ] at h
 rw [two_iff (complete_nodup ..) (u false) (u true) n]
 constructor
 · intro h s hs
   rcases h s ((painted_iff hk fit s).mp hs) with h | h
   · exact ⟨false,h⟩
   · exact ⟨true,h⟩
 · intro h s hs
   obtain ⟨z,rfl⟩ := h _ ((painted_iff hk fit s).mpr hs)
   cases z <;> simp

theorem fits_chosen (bs:Row) (g:List Gate) (fit:∀q∈g,fits (2*k) q) :
 Fits (2*k) (withModes bs g) := by
 induction g generalizing bs with
 | nil => simp [Fits,withModes]
 | cons q g ih =>
   rw [withModes]
   intro x hx
   rcases List.mem_cons.mp hx with rfl|hx
   · exact fit q (by simp)
   · exact ih _ (fun t h => fit t (by simp [h])) _ hx

theorem connection (hk:3≤2*k) (g:List (Bool×ℕ))
 (fit:∀q∈g, q.2+(if q.1 then 5 else 2)≤2*k) (bs:Row) :
 (cap^[k]) (g.foldl act ((cup^[k]) (fun x => if x=[] then 1 else 0),bs)).1 [] = 2 ↔
 Connected k (withModes bs (g.map unpack)) := by
 rw [eval]
 apply count_iff hk
 apply fits_chosen
 intro q h
 obtain ⟨⟨b,i⟩,hi,rfl⟩ := List.mem_map.mp h
 specialize fit (b,i) hi
 cases b <;> exact fit
end PS
namespace PS
theorem arithmetic (w : Nat) (g:List (Bool×ℕ)) (wide : 6 ≤ w) (even:w%2=0)
 (fit:∀q∈g, q.2+(if q.1 then 5 else 2)≤w) :
    let B := List Bool
    let S := B → ℕ
    let c := fun (f:S) (xs:B) => match xs with | a::b::t => if a=b then f t else 0 | _ => 0
    let m := fun (f:S) (t:B) => f (false::false::t) + f (true::true::t)
    let r := fun (o:S→S) (f:S) (xs:B) => match xs with | [] => 0 | h::t => o (fun z=>f (h::z)) t
    let t := fun (b:Bool) (f:S) => if b then r (c ∘ c) (m (m f)) else c (c (r (m ∘ m) f))
    let act := fun (a:S×B) (q:Bool×ℕ) =>
      (r^[q.2] (if q.1 then t (a.2.headD false) else c ∘ m) a.1,if q.1 then a.2.tail else a.2)
    (∃ bs : B, (m^[w/2] (g.foldl act ((c^[w/2]) (fun x=>if x=[] then 1 else 0),bs)).1) []=2) ↔
      ∃bs, Connected (w/2) (withModes bs (g.map unpack)) := by
 intro B S c m r t ac
 have hw : 2*(w/2)=w := by omega
 exact exists_congr (fun bs => connection (k:=w/2) (by omega) g (by rw [hw];exact fit) bs)
end PS
namespace PS
open Tile
lemma zero_cost {d w h : Nat} {f : Flow} (g : Good d w h f) :
 errors f d w 0 (w*h) = 0 := by
 unfold errors
 have z : ((List.range' 0 (w*h)).map (fun x => cost d w x (f.i x) (f.j x))) =
    (List.range' 0 (w*h)).map (fun _ => (0:Nat)) := by
  apply List.map_congr_left
  intro a ha
  exact g.2 a (by simp at ha;exact ha)
 rw [z]
 simp

namespace Style
def variant (s : Style) (z : Bool) : Style := match s with
 | sw _ => sw z
 | rg m => rg m
lemma var_width (s:Style) (m:Bool) : (s.variant m).width=s.width := by cases s <;> rfl
lemma var_n (s:Style) (m:Bool) : (s.variant m).n=s.n := by cases s <;> rfl
lemma var_pins (s:Style) (m t:Bool) : (s.variant m).pins t=s.pins t := by cases s <;> rfl

lemma pick (s : Style) (x : Nat) (f : Flow) (m : s.marked x f) :
 ∃ z, Same s.n f (s.variant z).flow := by
 let p : Fin 4 := ⟨x%4,by omega⟩
 cases s with
 | sw b =>
   obtain ⟨a,h,_⟩ := switch_color p f m.1 m.2.1 m.2.2
   exact ⟨!a,by simpa [flow,variant,n] using h⟩
 | rg b => exact ⟨false,(rigid_exact p b f m.1 m.2).1⟩

lemma realize (s : Style) (x : Nat) (z : Bool) :
 s.marked x (s.variant z).flow := by
 let p : Fin 4 := ⟨x%4,by omega⟩
 cases s with
 | sw b =>
   have g := switch_ok p (!z) z (!z) z
   simp only [variant,flow,marked,labels]
   have r : errors (switchFlow (!z) z (!z) z) (pack 5 17 p (Tile.sw p)) 7 0 (7*17) ≤ 1 :=
     (zero_cost g).le.trans (Nat.zero_le _)
   simp only [Nat.reduceMul] at r
   exact ⟨g.1,r,by simpa only [Bool.not_not] using switch_spans (!z)⟩
 | rg b =>
   have g := rigid_ok p b
   simp only [variant,flow,marked,labels]
   have r : errors (rigidFlow b) (pack 3 13 p (Tile.rg b p)) 5 0 (5*13) ≤ 1 :=
    (zero_cost g).le.trans (Nat.zero_le _)
   simp only [Nat.reduceMul] at r
   exact ⟨g.1,r⟩

def Through (s : Style) (f : Flow) (a b : Row) :=
 ∃ C : Nat → Bool, Color f (s.width+2) s.n C ∧
   (s.pins true).map C=a ∧ (s.pins false).map C=b
lemma through (s : Style) {f : Flow} {z : Bool} (h : Same s.n f (s.variant z).flow)
 (a b : Row) : s.Through f a b ↔ (s.variant z).Joined a b := by
 simp only [Through,Joined,var_width,var_n,var_pins,Color.eq h]

def active (s : Style) (i : Nat) :=
 i<s.n ∧ 0 < i%(s.width+2) ∧ i%(s.width+2) ≤ s.width
instance (s : Style) (i : Nat) : Decidable (s.active i) := by unfold active;infer_instance
set_option maxHeartbeats 20000000 in
lemma covers (s : Style) {i : Nat} (h : s.active i) :
 s.cert.rep i ∈ s.pins true ∨ s.cert.rep i ∈ s.pins false := by
 have all : ∀ j : Fin 119, s.active j → s.cert.rep j ∈ s.pins true ∨
     s.cert.rep j ∈ s.pins false := by
   cases s <;> rename_i b <;> cases b <;> decide +kernel
 have le : s.n≤119 := by cases s <;> simp [n]
 exact all ⟨i,lt_of_lt_of_le h.1 le⟩ h
lemma monochrome (s : Style) {C : Nat → Bool} {z : Bool} (h : Color s.flow (s.width+2) s.n C)
 (e : ∀ v, (s.pins v).map C=same s.width z)
 {i : Nat} (hi : s.active i) : C i=z := by
 rw [(coloring s.valid C).mp h i hi.1]
 have k {v : Bool} (hv : s.cert.rep i ∈ s.pins v) : C (s.cert.rep i)=z := by
   have hz := List.mem_map_of_mem (f:=C) hv
   rw [e] at hz
   exact (List.mem_replicate.mp hz).2
 exact (s.covers hi).elim k k
end Style
abbrev Raw := Gate × Flow
def mark (w:Nat) (r:Raw) :=
 let (j,s) := site w (r.1,false)
 s.marked j r.2
def cross (w:Nat) (q:Raw) (u v : Row) :=
 let (i,s) := site w (q.1,false)
 ∃ l a b r : Row, l.length=i ∧ b.length=s.width ∧
  u=l++a++r ∧ v=l++b++r ∧ s.Through q.2 a b
def matchMode (w:Nat) (r:Raw) (q:Chosen) :=
 r.1=q.1 ∧ mark w r ∧ Same (site w (r.1,false)).2.n r.2
   ((site w (r.1,false)).2.variant q.2).flow

theorem panel_cross {w:Nat} {r:Raw} {q:Chosen} (m : matchMode w r q) (u v:Row) :
 cross w r u v ↔ Panel w q u v := by
 obtain ⟨g,f⟩ := r
 obtain ⟨q,z⟩ := q
 obtain ⟨h,_,m⟩ := m
 change g=q at h
 subst q
 have ve : site w (g,z)=((site w (g,false)).1,(site w (g,false)).2.variant z) := by
  cases g with
  | switch => rfl
  | rigid i => simp only [site]; split <;> rfl
 unfold cross Panel
 rw [ve]
 let x:=site w (g,false)
 change (∃ l a b r : Row, l.length=x.1 ∧ b.length=x.2.width ∧ u=l++a++r ∧ v=l++b++r ∧ x.2.Through f a b) ↔ _
 simp only [x,Style.var_width,Style.through _ m]
end PS
namespace PS
def rstack (k:ℕ) : List Raw → History → Prop
 | [],[t] => t∈pairedRows k
 | q::qs,y::x::xs => cross (2*k) q x y ∧ rstack k qs (x::xs)
 | _,_ => False
def rpaint (k:ℕ) (gs:List Raw) (s:History) :=
 ∃ y ys, s=y::ys ∧ y∈pairedRows k ∧ rstack k gs.reverse s
def rconn (k:ℕ) (gs:List Raw) :=
 ∀ s, rpaint k gs s → ∃ b, s=flat k (gs.length+1) b
def layout (k:ℕ) (gs:List Gate) :=
 ∃ a : List Raw, a.map Prod.fst=gs ∧ (∀r∈a,mark (2*k) r) ∧ rconn k a
variable {k w : Nat} {rs:List Raw} {gs:List Chosen}
lemma sameStack (m:List.Forall₂ (matchMode (2*k)) rs gs) (s:History) :
 rstack k rs s ↔ stack k gs s := by
 induction m generalizing s with
 | nil =>
   match s with
   | [] | [_] | _::_::_ => simp [rstack,stack]
 | cons a h ih =>
   match s with
   | [] | [_] => simp [rstack,stack]
   | _::_::_ => rw [rstack,stack,panel_cross a,ih]
lemma sameConn (m:List.Forall₂ (matchMode (2*k)) rs gs) :
 rconn k rs ↔ Connected k gs := by
 have h : List.Forall₂ (matchMode (2*k)) rs.reverse gs.reverse := List.rel_reverse m
 have len : rs.length=gs.length := m.length_eq
 simp only [rconn,Connected,rpaint,Painted,len,sameStack h]

lemma choose_list (w:Nat) {rs : List Raw} (hs:∀ r∈rs,mark w r) :
 ∃ bs, List.Forall₂ (matchMode w) rs (withModes bs (rs.map Prod.fst)) := by
 induction rs with
 | nil => exact ⟨[],.nil⟩
 | cons r rs ih =>
   obtain ⟨bs,hbs⟩ := ih (fun q h => hs q (by simp [h]))
   obtain ⟨g,f⟩ := r
   have m := hs (g,f) (by simp)
   let x := site w (g,false)
   have markF : x.2.marked x.1 f := m
   obtain ⟨z,hz⟩ := x.2.pick x.1 f markF
   cases g with
   | switch => exact ⟨z::bs,.cons ⟨rfl,m,hz⟩ hbs⟩
   | rigid i =>
     refine ⟨bs,.cons ⟨rfl,m,?_⟩ hbs⟩
     have eq : (x.2.variant (bs.headD false)).flow=(x.2.variant z).flow := by
      simp only [x,site]
      split <;> rfl
     change Tile.Same x.2.n f (x.2.variant (bs.headD false)).flow
     rw [eq]
     exact hz

lemma marked_list (w:Nat) (gs:List Gate) (bs:Row) :
 ∃ rs : List Raw, rs.map Prod.fst=gs ∧ (∀r∈rs,mark w r) ∧
  List.Forall₂ (matchMode w) rs (withModes bs gs) := by
 induction gs generalizing bs with
 | nil => exact ⟨[],rfl,by simp,.nil⟩
 | cons g gs ih =>
   obtain ⟨rs,rfl,m,rel⟩ := ih (gateBits bs g)
   let x := site w (g,false)
   let f := (x.2.variant (bs.headD false)).flow
   have ok : mark w (g,f) := Style.realize x.2 x.1 (bs.headD false)
   refine ⟨(g,f)::rs,rfl,?_,.cons ⟨rfl,ok,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩ rel⟩
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr
   · exact ok
   · exact m r hr

theorem layout_iff (k:ℕ) (gs:List Gate) : layout k gs ↔
 ∃ bs, Connected k (withModes bs gs) := by
 constructor
 · rintro ⟨rs,rfl,h,ok⟩
   obtain ⟨bs,t⟩ := choose_list _ h
   exact ⟨bs,(sameConn t).mp ok⟩
 · rintro ⟨bs,h⟩
   obtain ⟨rs,a,b,t⟩ := marked_list (2*k) gs bs
   exact ⟨rs,a,b,(sameConn t).mpr h⟩

theorem compiled (w:ℕ) (g:List (Bool×ℕ)) (wide:6≤w) (even:w%2=0)
 (fit:∀q∈g, q.2+(if q.1 then 5 else 2)≤w) :
 layout (w/2) (g.map unpack) ↔
 (∃ bs:Row, (cap^[w/2]) (g.foldl act ((cup^[w/2]) (fun x=>if x=[] then 1 else 0),bs)).1 []=2) :=
 (layout_iff _ _).trans (arithmetic _ _ wide even fit).symm
end PS
namespace PS.Style
open Tile
def hasSpine (s:Style) (f:Flow) : Prop :=
 ∀C:Nat→Bool, Color f (s.width+2) s.n C →
 ∀z, (∀v, (s.pins v).map C=same s.width z) → ∀i, s.active i → C i=z

def trial (s:Style) (x:Nat) (f:Flow) :=
 match s with
 | sw _ => Legal (s.labels x) 7 17 f ∧ errors f (s.labels x) 7 0 119 ≤ 1
 | rg _ => Legal (s.labels x) 5 13 f ∧ errors f (s.labels x) 5 0 65 ≤ 1

lemma interior (s:Style) (x:Nat) (f:Flow) (ok:s.marked x f) :
 s.hasSpine f := by
 obtain ⟨m,em⟩ := s.pick x f ok
 intro C hc z e i hi
 have h := (Color.eq em).mp hc
 apply (s.variant m).monochrome (C:=C) (by simpa only [var_width,var_n] using h)
 · intro v
   simpa only [var_pins,var_width] using e v
 · simpa only [active,var_width,var_n] using hi

lemma interior_alt (a b c d t : Bool)
 (ok : (sw t).hasSpine (switchFlow a b c d)) : alt a b c d := by
 by_contra bad
 obtain ⟨hl,ht,h⟩ := check_defect a b c d bad
 simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
 have hc : Color (switchFlow a b c d) 7 119 (inner a b c) := by
  intro i j e
  rcases e.2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (h i e.1).2.1 e
  · exact (h i e.1).2.2 e
 have zero : ∀ v, ((sw t).pins v).map (inner a b c)=same (sw t).width false := by
   intro v
   have tr : ((sw t).pins v).map (inner a b c)=((sw t).pins v).map (fun _ => false) := by
     apply List.map_congr_left
     intro i hi
     cases v <;> simp [pins,n,width] at hi <;> exact (h i (by omega)).1 (by omega)
   rw [tr]
   simp [same,pins,List.map_const']
 have activeI : (sw t).active (index a b c) := by
   suffices hs : ∀ a b c t : Bool, (sw t).active (index a b c) from hs a b c t
   decide +kernel
 exact Bool.noConfusion (ht.symm.trans (ok _ hc _ zero _ activeI))

lemma accepted (s:Style) (x:Nat) (f:Flow) : s.marked x f ↔
 s.trial x f ∧ s.hasSpine f := by
 constructor
 · intro h
   refine ⟨?_,s.interior x f h⟩
   cases s with
   | sw _ => exact ⟨h.1,h.2.1⟩
   | rg _ => exact h
 · rintro ⟨h,sp⟩
   cases s with
   | rg _ => exact h
   | sw b =>
     refine ⟨h.1,h.2,?_⟩
     obtain ⟨a,b',c,d,sameF,_⟩ := switch_exact ⟨x%4,by omega⟩ f h.1 h.2
     have altb := interior_alt a b' c d b (fun C hu => sp C ((Color.eq sameF).mpr hu))
     obtain ⟨e1,e2,e3⟩ := altb
     subst b' c d
     exact fun C hu => switch_spans a C ((Color.eq sameF).mp hu)

def guard (s:Style) (f:Flow) : Prop :=
 ∀ i, i<s.n →
  (¬s.active i → f.e i=0 ∧ f.s i=1) ∧ (i%(s.width+2)=s.width → f.e i=0)
lemma guard_ok (s:Style) : s.guard s.flow := by
 have h : ∀ i : Fin 119, i.val<s.n →
    (¬ s.active i → s.flow.e i=0 ∧ s.flow.s i=1) ∧
    (i.val%(s.width+2)=s.width → s.flow.e i=0) := by
   cases s <;> rename_i b <;> cases b <;> decide +kernel
 have hw : s.n≤119 := by cases s <;> simp [n]
 exact fun i hi => h ⟨i,by omega⟩ hi
lemma guard_of_marked (s:Style) (x:Nat) (f:Flow) (ok:s.marked x f) :
 s.guard f := by
 obtain ⟨m,em⟩ := s.pick x f ok
 have h := (s.variant m).guard_ok
 simp only [guard,active,var_width,var_n] at h ⊢
 intro i hi
 simpa only [(em i hi).1,(em i hi).2.1] using h i hi
end PS.Style
namespace PS
open SimpleGraph OMA.S_b2_clopen_01104

def OneColor {V : Type} (G : SimpleGraph V) :=
 ∀C : V→Bool, (∀x y, G.Adj x y → C x=C y) → ∀a b, C a=C b

theorem circuit {V : Type} (G : SimpleGraph V) [Fintype V] [Nonempty V]
 (deg : ∀v, (G.neighborSet v).ncard=2) (conn : OneColor G)
 (n : ℕ) (hc : Fintype.card V=n) :
 ∃ cells : Fin n→V, Function.Bijective cells ∧ ∀i, G.Adj (cells i)
     (cells ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) := by
 classical
 let x : V := Classical.arbitrary V
 let c := G.connectedComponentMk x
 have hx : x ∈ c.supp := (c.mem_supp_iff x).mpr rfl
 have all : ∀y, y ∈ c.supp := by
   intro y
   have k := conn (fun t => decide (t ∈ c.supp))
     (fun a b h => by simp only [c.mem_supp_congr_adj h]) x y
   simpa [hx] using k.symm
 have cycles : G.IsCycles := fun {v} _ => deg v
 obtain ⟨p,hp,ep⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx
   (Set.nonempty_of_ncard_ne_zero (by rw [deg]; decide))
 have len : 3 ≤ p.length := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
 let f : Fin p.length → V := fun i => p.getVert i
 have bij : Function.Bijective f := by
   constructor
   · intro i j e
     exact Fin.ext (hp.getVert_injOn' (by change i.val ≤ p.length-1; omega)
       (by change j.val ≤ p.length-1; omega) e)
   intro y
   have hy := all y
   rw [←ep,p.mem_verts_toSubgraph,Walk.mem_support_iff_exists_getVert] at hy
   obtain ⟨i,rfl,hi⟩ := hy
   rcases hi.eq_or_lt with rfl|h
   · exact ⟨⟨0,by omega⟩,p.getVert_zero.trans p.getVert_length.symm⟩
   · exact ⟨⟨i,h⟩,rfl⟩
 have hn := (Fintype.card_congr (Equiv.ofBijective f bij)).trans hc
 rw [Fintype.card_fin] at hn
 clear hc
 subst n
 refine ⟨f,bij,fun i=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert ((i.val+1)%p.length))
 have h := p.adj_getVert_succ i.isLt
 by_cases e : i.val+1<p.length
 · rwa [Nat.mod_eq_of_lt e]
 have e' : i.val+1=p.length := by omega
 rw [e',p.getVert_length] at h
 rwa [e',Nat.mod_self,p.getVert_zero]

theorem from_graph {a b : ℕ} (size:2≤a*b) (L : Fin a×Fin b→Fin 6)
 (G:SimpleGraph (Fin a×Fin b)) (deg:∀v,(G.neighborSet v).ncard=2)
 (conn:OneColor G) (P:Fin a×Fin b→Die) (ok:∀ v, IsValidDie (P v) ∧ (P v).top=L v)
 (step:∀ v w, G.Adj v w → ∃ k, Adjacent v w k ∧ roll (P v) k=P w) :
 HasRollCycle a b L := by
 have ha : 0<a := Nat.pos_of_mul_pos_right (by omega : 0<a*b)
 have hb : 0<b := Nat.pos_of_mul_pos_left (by omega : 0<a*b)
 letI : Nonempty (Fin a × Fin b) := ⟨⟨⟨0,ha⟩,⟨0,hb⟩⟩⟩
 obtain ⟨f,bij,h⟩ := circuit G deg conn (a*b) (by simp)
 choose dirs hd hr using fun i => step _ _ (h i)
 let d := P (f ⟨0,by omega⟩)
 refine ⟨ha,hb,size,f,d,dirs,bij,(ok _).1,(ok _).2,hd,?_⟩
 have run (t) (ht : t≤a*b) :
     dieAfter d dirs t ht=P (f ⟨t%(a*b),Nat.mod_lt _ (by omega)⟩) := by
   induction t with
   | zero => simp [dieAfter,d]
   | succ i ih =>
     rw [dieAfter,ih]
     simpa [Nat.mod_eq_of_lt (by omega : i<a*b)] using hr ⟨i,by omega⟩
 intro t ht
 rw [run]
 exact (ok _).2
end PS
namespace PS
open OMA.S_b2_clopen_01104
def Witness {a b : ℕ} (L: Fin a × Fin b → Fin 6) :=
 ∃ (S : Equiv.Perm (Fin a × Fin b)) (z:Fin a × Fin b) (D:Fin a × Fin b→Die) (d:Fin a × Fin b→Dir),
  (∀ C : Fin a × Fin b→Bool, (∀v, C v=C (S v)) → ∀v, C v=C z) ∧
  ∀ v, S (S v)≠v ∧ IsValidDie (D v) ∧ (D v).top=L v ∧ Adjacent v (S v) (d v) ∧
    (roll (D v) (d v)).top=L (S v) ∧ (S v ≠ z → roll (D v) (d v) = D (S v))
lemma no_two (n:ℕ) (h:2<n) (i:Fin n) : finRotate n (finRotate n i) ≠ i := by
 have hn : NeZero n := ⟨by omega⟩
 have h1 : (1:Fin n).val=1 := Nat.mod_eq_of_lt (by omega : 1 < n)
 intro e
 have e' := congrArg Fin.val e
 simp only [finRotate_apply,Fin.val_add,h1,Nat.mod_add_mod] at e'
 by_cases hh : i.val+1+1<n
 · rw [Nat.mod_eq_of_lt hh] at e'; omega
 · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val+1+1),Nat.mod_eq_of_lt (by omega : i.val+1+1-n<n)] at e'; omega
lemma gap {a b : ℕ} (size:2<a*b) (L : Fin a×Fin b→Fin 6)
 (h:HasRollCycle a b L) : Witness L := by
 obtain ⟨ha,hb,h2,f,D,d,bij,hD,_,adj,top⟩ := h
 let n := a*b
 have hn : NeZero n := ⟨by dsimp [n];omega⟩
 let e : Fin n ≃ Fin a × Fin b := Equiv.ofBijective f bij
 let S := (e.symm.trans (finRotate n)).trans e
 let P : Fin n → Die := fun i => dieAfter D d i.val i.isLt.le
 have se (i:Fin n) : S (e i)=e (finRotate n i) := by simp [S]
 have ri (i:Fin n) : finRotate n i=⟨(i.val+1)%n,Nat.mod_lt _ (by dsimp [n];omega)⟩ := by
   have h1 : (1:Fin n).val=1 := Nat.mod_eq_of_lt (by dsimp [n];omega : 1 < n)
   apply Fin.ext
   simp only [finRotate_apply,Fin.val_add,h1]
 have val (i) (hi:i≤n) : IsValidDie (dieAfter D d i hi) := by
   induction i with
   | zero => exact hD
   | succ i ih => exact .step _ (ih (by omega))
 refine ⟨S,e 0,P ∘ e.symm,d ∘ e.symm,?_,?_⟩
 · intro C hc v
   obtain ⟨⟨i,hi⟩,rfl⟩ := e.surjective v
   induction i with
   | zero => rfl
   | succ i ih =>
     have q := hc (e ⟨i,by omega⟩)
     simp only [se,ri,Nat.mod_eq_of_lt hi] at q
     exact q.symm.trans (ih (by omega))
 intro v
 obtain ⟨i,rfl⟩ := e.surjective v
 simp only [se,Function.comp_apply,Equiv.symm_apply_apply]
 refine ⟨fun h=>no_two n size i (e.injective h),val _ _,?_,?_,?_,?_⟩
 · have t := top i.val i.isLt.le
   exact t.trans (congrArg (L ∘ f) (Fin.ext (Nat.mod_eq_of_lt (show i.val < a*b from i.isLt))))
 · rw [ri]; exact adj i
 · rw [ri]; exact top (i.val+1) i.isLt
 · intro hne
   rw [ri] at hne ⊢
   by_cases h : i.val+1<n
   · simp only [Nat.mod_eq_of_lt h]; rfl
   · have he : i.val+1=n := by omega
     simp only [he,Nat.mod_self] at hne
     exact (hne rfl).elim
end PS
end

section
namespace Direct
open OMA.S_b2_clopen_01104
def pieces (d:Sweep.Recipe) (x:List Bool) := Circuit.closed (d.program x)
theorem wmin (p:Sweep.Prog) : 6≤Strand.width (Circuit.closed p) := by
 simp [Strand.width,Circuit.closed,Strand.constBit,Strand.checkLast]; omega
theorem source {L:List Bool → Prop} (h:InNP L) :
 ∃ d:Sweep.Recipe, ∀x,
    let s:=pieces d x
    let w:=Strand.width s
    let g:=Strand.top s
    6≤w ∧ w%2=0 ∧ Strand.Gfits w g ∧
       (L x ↔ PS.layout (w/2) (g.map PS.unpack)) := by
 obtain ⟨d,h⟩:=Sweep.compiled h
 refine ⟨d,fun x=>?_⟩
 obtain ⟨h0,h1⟩:=h x
 obtain ⟨hv,hf,hr,_,he,hg,eq⟩:=Circuit.prepare _ h0
 have hw:=wmin (d.program x)
 refine ⟨hw,he,hg,h1.trans ?_⟩
 refine Iff.trans ?_ (PS.compiled _ _ hw he hg).symm
 change _ ↔ ∃bs,Strand.fixedCount (Strand.width (pieces d x)) (Strand.top (pieces d x)) bs=2
 have hh:=Loom.raw hv hf
 simp only [hr] at hh
 have e (b:Strand.B) : Strand.fixedCount (Strand.width (pieces d x)) (Strand.top (pieces d x)) b=Strand.rawCount (pieces d x) b := eq b
 simp_rw [e]
 simpa only [exists_and_left,exists_eq,exists_eq',and_true] using! hh.symm
end Direct
end

section
namespace DirectTM
open Turing StateTransition
open scoped Classical
noncomputable section
abbrev B := List Bool
abbrev M := ℕ → B
inductive Cmd
| idle
| put (i : ℕ) (b : Bool)
| chain (p q : Cmd)
| loop (i : ℕ) (p : Bool → Cmd)
| check2 (i j : ℕ) (p q : Cmd)
open Cmd
abbrev L := List Cmd
abbrev U := ℕ ⊕ L
def pool : Cmd → L → Set U
| idle,l => {.inr (idle::l)}
| put i b,l => {.inr (put i b::l),.inl i}
| chain p q,l => {.inr (chain p q::l)} ∪ pool p (q::l) ∪ pool q l
| loop i p,l => {.inr (loop i p::l),.inl i} ∪ ⋃ b, pool (p b) (loop i p::l)
| check2 i j p q,l => {.inr (check2 i j p q::l),.inl i,.inl j} ∪ pool p l ∪ pool q l
theorem poolFin (p : Cmd) (l : L) : (pool p l).Finite := by
  induction p generalizing l with
  | idle => exact Set.finite_singleton _
  | put => exact (Set.finite_singleton _).insert _
  | chain p q hp hq => exact ((Set.finite_singleton _).union (hp _)).union (hq _)
  | loop i p h => exact ((Set.finite_singleton _).insert _).union (Set.finite_iUnion (fun b => h b _))
  | check2 i j p q hp hq => exact ((((Set.finite_singleton _).insert _).insert _).union (hp _)).union (hq _)
variable (s : Set U) [Nonempty s]
open scoped Classical in
def idx (k : U) : s := if h : k∈s then ⟨k,h⟩ else Classical.choice ‹Nonempty s›
theorem idx_ok {k : U} (h : k∈s) : (idx s k).val=k := by simp [idx,h]
abbrev reg (i : ℕ) := idx s (.inl i)
abbrev pc (l : L) := idx s (.inr l)
abbrev state := Option Bool × Option Bool
abbrev T := TM2.Stmt (fun _ : s => Bool) s state
abbrev C := TM2.Cfg (fun _ : s => Bool) s state
def go (l : L) : T s := .load (fun _ => (none,none)) (.goto (fun _ => pc s l))
def program (u : s) : T s :=
  match u.val with
  | .inr ((put i b)::l) => .push (reg s i) (fun _ => b) (go s l)
  | .inr ((chain p q)::l) => go s (p::q::l)
  | .inr ((loop i p)::l) => .pop (reg s i) (fun _ b => (b,none))
     (.branch (fun a => a.1.isSome)
       (.branch (fun a => a.1.getD false) (go s (p true::loop i p::l)) (go s (p false::loop i p::l))) (go s l))
  | .inr ((check2 i j p q)::l) =>
      .peek (reg s i) (fun _ b => (b,none))
       (.peek (reg s j) (fun a b => (a.1,b))
         (.branch (fun a => a.1.isSome && a.2.isSome)
           (.pop (reg s i) (fun a _=>a) (.pop (reg s j) (fun a _=>a) (go s (check2 i j p q::l))))
           (.branch (fun a => a.1.isSome == a.2.isSome) (go s (p::l)) (go s (q::l)))))
  | .inr (idle::l) => go s l
  | _ => .halt
def mem (m : M) (u : s) : B :=
  match u.val with
  | .inl i => m i
  | .inr _ => []
def cfg (l : L) (m : M) : C s := ⟨some (pc s l),(none,none),mem s m⟩
theorem get {i : ℕ} (h : .inl i∈s) (m : M) : mem s m (reg s i)=m i := by
  simp only [mem,reg,idx_ok s h]
theorem changeMem {i : ℕ} (h : .inl i∈s) (m : M) (v : B) :
    Function.update (mem s m) (reg s i) v = mem s (Function.update m i v) := by
  funext u
  by_cases e : u=reg s i
  · subst u; rw [Function.update_self,get s h,Function.update_self]
  rw [Function.update_of_ne e]
  unfold mem
  cases hu : u.val with
  | inr => rfl
  | inl j =>
    have ne : j ≠ i := by
      rintro rfl
      exact e (Subtype.ext (hu.trans (idx_ok s h).symm))
    exact (Function.update_of_ne ne _ _).symm
def Runs (x y : C s) (n : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step (program s)) x (some y) n)
variable {s} {a b c : C s} {m n : ℕ}
theorem one (h : TM2.step (program s) a = some b) : Runs s a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩
theorem Runs.trans (h : Runs s a b n) (e : Runs s b c m) : Runs s a c (n+m) := by
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h.some e.some⟩
theorem Runs.mono (h : Runs s a b n) (e : n≤ m) : Runs s a b m := by
  obtain ⟨v⟩ := h
  exact ⟨⟨v.toEvalsTo,v.steps_le_m.trans e⟩⟩
def Exec (p : Cmd) (x y : M) (n : ℕ) : Prop :=
  ∀ (s : Set U) [Nonempty s] (l : L), pool p l ⊆ s →
  Runs s (cfg s (p::l) x) (cfg s l y) n
variable {x y z : M} {p q : Cmd} {i j : ℕ}
theorem Exec.mono (h : Exec p x y n) (e : n≤ m) : Exec p x y m :=
  fun s _ l hsub => (h s l hsub).mono e
theorem skip (x : M) : Exec idle x x 1 := by
  intro s _ l h
  have e := idx_ok s (h (Set.mem_singleton _))
  apply one
  simp [cfg,TM2.step,program,pc,e,TM2.stepAux,go]
theorem write (i : ℕ) (b : Bool) (x : M) :
    Exec (put i b) x (Function.update x i (b::x i)) 1 := by
  intro s _ l h
  have e := idx_ok s (h (by simp [pool] : .inr (put i b::l) ∈ _))
  have t := h (by simp [pool] : .inl i ∈ _)
  apply one
  simp [cfg,TM2.step,program,pc,e,TM2.stepAux,go,get s t,changeMem s t]
theorem Exec.chain (h : Exec p x y n) (g : Exec q y z m) :
    Exec (.chain p q) x z (1+n+m) := by
  intro s _ l c
  simp only [pool,Set.union_subset_iff,Set.singleton_subset_iff] at c
  have e := idx_ok s c.1.1
  have start : Runs s (cfg s (Cmd.chain p q::l) x) (cfg s (p::q::l) x) 1 := by
    apply one
    simp [cfg,TM2.step,program,pc,e,TM2.stepAux,go]
  exact (start.trans (h s (q::l) c.1.2)).trans (g s l c.2)
end
end DirectTM
namespace DirectTM
open Turing StateTransition Cmd
open scoped Classical
noncomputable section
abbrev putAt (x : M) (i : ℕ) (a : B) : M := Function.update x i a
variable {x y z : M} {p q : Cmd} {i j m n : ℕ}
theorem stop (p : Bool → Cmd) (e : x i=[]) : Exec (loop i p) x x 1 := by
  intro s _ l h
  have f := idx_ok s (h (by simp [pool] : .inr (loop i p::l) ∈ _))
  have t := h (by simp [pool] : .inl i ∈ _)
  apply one
  simp [cfg,TM2.step,program,pc,f,TM2.stepAux,go,get s t,changeMem s t,e]
  rw [← e,Function.update_eq_self]
theorem more {p : Bool → Cmd} {b : Bool} {w : B} (e : x i=b::w)
    (h : Exec (p b) (putAt x i w) y n) (g : Exec (loop i p) y z m) :
    Exec (loop i p) x z (1+n+m) := by
  intro s _ l c
  have f := idx_ok s (c (by simp [pool] : .inr (loop i p::l) ∈ _))
  have t := c (by simp [pool] : .inl i ∈ _)
  have start : Runs s (cfg s (loop i p::l) x) (cfg s (p b::loop i p::l) (putAt x i w)) 1 := by
    apply one
    cases b <;> simp [cfg,TM2.step,program,pc,f,TM2.stepAux,go,get s t,changeMem s t,e,putAt]
  refine (start.trans (h s (loop i p::l) ?_)).trans (g s l c)
  exact fun w hw => c (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨b,hw⟩))
theorem cmpStop (hi : x i=[] ∨ x j=[]) (h : Exec (if (x i).length=(x j).length then p else q) x y n) :
    Exec (check2 i j p q) x y (1+n) := by
  intro s _ l c
  have f := idx_ok s (c (by simp [pool] : .inr (check2 i j p q::l) ∈ _))
  have ti := c (by simp [pool] : .inl i ∈ _)
  have tj := c (by simp [pool] : .inl j ∈ _)
  let r := if (x i).length=(x j).length then p else q
  have start : Runs s (cfg s (check2 i j p q::l) x) (cfg s (r::l) x) 1 := by
    apply one
    simp only [cfg,TM2.step,program,pc,f,TM2.stepAux,go,get s ti,get s tj]
    unfold r
    cases ei : x i <;> cases ej : x j <;> simp [ei,ej] at hi ⊢
  refine start.trans (h s l ?_)
  simp only [pool,Set.union_subset_iff] at c
  split
  · exact c.1.2
  · exact c.2
theorem cmpMore (ne : j ≠ i) {a b : Bool} {v w : B} (e : x i=a::v) (f : x j=b::w)
    (h : Exec (check2 i j p q) (putAt (putAt x i v) j w) y n) :
    Exec (check2 i j p q) x y (1+n) := by
  intro s _ l c
  have e₁ := idx_ok s (c (by simp [pool] : .inr (check2 i j p q::l) ∈ _))
  have ti := c (by simp [pool] : .inl i ∈ _)
  have tj := c (by simp [pool] : .inl j ∈ _)
  refine Runs.trans ?_ (h s l c)
  apply one
  simp [cfg,TM2.step,program,pc,e₁,TM2.stepAux,go,get s ti,get s tj,
    changeMem s ti,changeMem s tj,e,f,putAt,ne]
def space (p : Cmd) := insert (.inl 0) (insert (.inr []) (pool p []))
instance live (p : Cmd) : Nonempty (space p) := ⟨⟨.inl 0,by simp [space]⟩⟩
def machine (p : Cmd) : FinTM2 :=
  let _ : Fintype (space p) := (((poolFin p []).insert (.inr [])).insert (.inl 0)).fintype
  { K := space p
    Γ := fun _ => Bool
    k₀ := reg (space p) 0
    k₁ := reg (space p) 0
    Λ := space p
    main := pc (space p) [p]
    σ := state
    initialState := (none,none)
    m := program (space p) }
def blank : M := fun _ => []
def io (x : B) := putAt blank 0 x
theorem encode_mem (p : Cmd) (x : B) :
    (initList (machine p) x : C (space p)) = cfg (space p) [p] (io x) := by
  let s := space p
  have t : Sum.inl 0 ∈ s := by simp [s,space]
  have emp : mem s blank = fun _ => [] := by
    funext u
    unfold mem
    split <;> rfl
  have he : mem s (io x) = Function.update (fun _ : s => ([] : B)) (reg s 0) x := by
    rw [← emp,changeMem s t]
    rfl
  unfold initList cfg
  congr 1
  rw [he]
  funext u
  by_cases h : u = reg s 0
  · subst u; simp [machine,s];rfl
  · simp [machine,s] at h ⊢
    simp [h,Function.update_of_ne h]
theorem reflect {x' y' : B} (h : Exec p (io x') (io y') n) :
    Nonempty (TM2OutputsInTime (machine p) x' (some y') (n+1)) := by
  let s := space p
  have g := h s [] (show pool p [] ⊆ s from fun _ hz => .inr (.inr hz))
  have w : Runs s (cfg s [] (io y')) (haltList (machine p) y') 1 := by
    have l := idx_ok s (show Sum.inr []∈s from by simp [s,space])
    have h₂ : ((haltList (machine p) y') : C s).stk = mem s (io y') :=
      congrArg TM2.Cfg.stk (encode_mem p y')
    have e : ((haltList (machine p) y') : C s) = ⟨none,(none,none),mem s (io y')⟩ := by
      rw [← h₂]
      rfl
    rw [e]
    apply one
    simp [cfg,TM2.step,program,pc,l,TM2.stepAux]; rfl
  have h₁ := g.trans w
  rw [←encode_mem p x'] at h₁
  exact h₁
open OMA.S_b2_clopen_01104
theorem implements {D : Type} {f : B → D} {enc : D → B} (p : Cmd) (t : Polynomial ℕ)
    (h : ∀ x, Exec p (io x) (io (enc (f x))) (t.eval x.length)) :
    ∃ m : TM2ComputableInPolyTime (id : B → B) enc f, ∀ i, Finite (m.tm.Γ i) := by
  refine ⟨⟨⟨machine p,Equiv.refl Bool,Equiv.refl Bool⟩,t+1,fun x => Classical.choice ?_⟩,
    fun _ => (inferInstance : Finite Bool)⟩
  change Nonempty (TM2OutputsInTime (machine p) (x.map (id : Bool → Bool))
    (some ((enc (f x)).map (id : Bool → Bool))) ((t+1).eval x.length))
  erw [List.map_id,List.map_id,Polynomial.eval_add,Polynomial.eval_one]
  exact reflect (h x)
end
end DirectTM
namespace DirectTM
open Cmd
abbrev upd (x : M) (i : ℕ) (s : B) := Function.update x i s
abbrev add (x : M) (i : ℕ) (s : B) := upd x i (s.reverse ++ x i)
variable {x y z : M} {i j k n m : ℕ}
theorem addAt (x : M) (i : ℕ) (s : B) : add x i s i = s.reverse ++ x i :=
  Function.update_self ..
theorem addOther (x : M) (s : B) (h : j ≠ i) : add x i s j = x j :=
  Function.update_of_ne h _ _
theorem twice (x : M) (i : ℕ) (s t : B) : add (add x i s) i t = add x i (s++t) := by
  simp [add,upd,List.reverse_append]
theorem cleared (h : x i=[]) (s : B) : upd (add x i s) i [] = x := by
  simp [add,upd,h]
def emit (i : ℕ) : B → Cmd
  | [] => idle
  | b::l => chain (put i b) (emit i l)
theorem emitE (x : M) (i : ℕ) (s : B) :
    Exec (emit i s) x (add x i s) (2*s.length+1) := by
  induction s generalizing x with
  | nil => simpa [emit,add,upd] using skip x
  | cons b l ih =>
    have e := (write i b x).chain (ih _)
    have h : add (Function.update x i (b::x i)) i l = add x i (b::l) := by
      simp [add,upd]
    rw [h] at e
    exact e.mono (by simp;omega)
def clear (i : ℕ) := loop i (fun _=>idle)
theorem clearE (x : M) (i : ℕ) :
    Exec (clear i) x (upd x i []) (2*(x i).length+1) := by
  generalize e : x i = l
  induction l generalizing x with
  | nil => simpa [clear,show upd x i []=x from by simp [upd,e]] using stop (fun _=>idle) e
  | cons b l ih =>
    have tail := ih (putAt x i l) (by simp [putAt])
    rw [show upd (putAt x i l) i []=upd x i [] from by simp [upd,putAt]] at tail
    exact (more (p:=fun _=>idle) e (skip _) tail).mono (by simp;omega)
def move (i j : ℕ) := loop i (put j)
theorem moveE (x : M) (ji : j≠i) :
    Exec (move i j) x (add (upd x i []) j (x i)) (2*(x i).length+1) := by
  generalize e : x i = l
  induction l generalizing x with
  | nil => rw [show upd x i []=x from by simp [upd,e]]; simpa [move,add,upd] using stop (put j) e
  | cons b l ih =>
    have a := write j b (putAt x i l)
    have tail := ih _ (show Function.update (putAt x i l) j (b::putAt x i l j) i=l from by
      simp [putAt,ji.symm])
    have w := more (p:=put j) e a tail
    have he : add (upd (Function.update (putAt x i l) j (b::putAt x i l j)) i []) j l =
        add (upd x i []) j (b::l) := by
      simp only [add,upd,putAt]
      rw [Function.update_comm ji]
      simp [ji]
    rw [he] at w
    exact w.mono (by simp;omega)
def fan (i j k : ℕ) := loop i (fun b=>chain (put j b) (put k b))
theorem fanE (x : M) (ji : j≠i) (ki : k≠i) (kj : k≠j) :
    Exec (fan i j k) x (add (add (upd x i []) j (x i)) k (x i)) (4*(x i).length+1) := by
  generalize e : x i = l
  induction l generalizing x with
  | nil => rw [show upd x i []=x from by simp [upd,e]]; simpa [fan,add,upd] using stop (fun b=>chain (put j b) (put k b)) e
  | cons b l ih =>
    let y := putAt x i l
    let v := upd y j (b::y j)
    let u := upd v k (b::v k)
    have a : Exec (.chain (put j b) (put k b)) y u 3 := (write j b y).chain (write k b v)
    have tail := ih u (by simp [u,v,y,upd,putAt,ji.symm,ki.symm])
    have w := more (p:=fun b=>chain (put j b) (put k b)) e a tail
    have he : add (add (upd u i []) j l) k l = add (add (upd x i []) j (b::l)) k (b::l) := by
      funext a
      by_cases ai : a=i
      · subst a; simp [add,upd,ki.symm,ji.symm]
      by_cases aj : a=j
      · subst a; simp [add,upd,u,v,y,putAt,kj.symm,ji]
      by_cases ak : a=k
      · subst a; simp [add,upd,u,v,y,putAt,kj,ki]
      simp [add,upd,u,v,y,putAt,ai,aj,ak]
    rw [he] at w
    exact w.mono (by simp;omega)
def copy (i j k : ℕ) := chain (fan i j k) (move k i)
theorem copyE (x : M) (ji : j≠i) (ki : k≠i) (kj : k≠j) (hk : x k=[]) :
    Exec (copy i j k) x (add x j (x i)) (6*(x i).length+3) := by
  let z := add (add (upd x i []) j (x i)) k (x i)
  have t := (fanE x ji ki kj).chain (moveE z ki.symm)
  have zk : z k=(x i).reverse := by simp [z,add,upd,kj,ki,hk]
  change Exec _ _ (add (upd z k []) i (z k)) (1+(4*(x i).length+1)+(2*(z k).length+1)) at t
  rw [zk,List.length_reverse] at t
  have e : add (upd z k []) i (x i).reverse = add x j (x i) := by
    have h : (add (upd x i []) j (x i)) k=[] := by simp [add,upd,kj,ki,hk]
    unfold z
    rw [cleared h]
    simp only [add,upd]
    rw [Function.update_comm ji]
    simp [ji,ji.symm]
  rw [e] at t
  exact t.mono (by omega)
end DirectTM
namespace DirectTM
open Cmd
def byLen (i j : ℕ) (p q : Cmd) : Cmd :=
  let a := chain (clear i) (clear j)
  check2 i j (chain a p) (chain a q)
theorem cmpEnd {i j n : ℕ} {x y : M} {p q : Cmd} (h : j≠i) (z : x i=[] ∨ x j=[])
    (e : Exec (if (x i).length=(x j).length then p else q)
      (upd (upd x i []) j []) y n) :
    Exec (byLen i j p q) x y (2*(x i).length+2*(x j).length+n+5) := by
  have a := clearE (upd x i []) j
  rw [show upd x i [] j=x j from Function.update_of_ne h _ _] at a
  apply Exec.mono (n:=1+(1+(1+(2*(x i).length+1)+(2*(x j).length+1))+n)) _ (by omega)
  unfold byLen
  apply cmpStop z
  split <;> rename_i hh <;> simp only [hh,if_false,if_true] at e <;> exact ((clearE x i).chain a).chain e
theorem byLenE {i j n : ℕ} {x y : M} {p q : Cmd} (h : j≠i)
    (e : Exec (if (x i).length=(x j).length then p else q)
      (upd (upd x i []) j []) y n) :
    Exec (byLen i j p q) x y (2*(x i).length+2*(x j).length+n+5) := by
  generalize ei : x i=l at e ⊢
  induction l generalizing x with
  | nil =>
    rw [← ei]
    exact cmpEnd h (Or.inl ei) (by rw [ei];exact e)
  | cons b l ih =>
    cases ej : x j with
    | nil =>
      rw [←ei];revert ej;intro ej;have h0 := cmpEnd (p:=p) (q:=q) h (Or.inr ej) (by rw [ei];exact e);rw [ej] at h0
      exact h0
    | cons a w =>
      let m := upd (upd x i l) j w
      have em : m i=l := by simp [m,upd,h.symm]
      have en : m j=w := by simp [m,upd]
      have c : upd (upd m i []) j [] = upd (upd x i []) j [] := by
        unfold m upd
        rw [Function.update_comm h]
        simp
      have k := ih em (by rw [c,en];simp only [ej,List.length_cons,Nat.succ.injEq] at e;exact e)
      rw [en] at k
      exact (cmpMore h ei ej k).mono (by simp;omega)
end DirectTM
/- The syntax, evaluation, renaming and arithmetic interface are adapted from
Luka Uljaj, rolling-die-np, DiceReduction/FormulaLayoutBitExpressions.lean
and related files (Apache-2.0). The compiler to finite TM2 is direct. -/
namespace DiceReduction.Cook.Complexity
abbrev Bits := List Bool
end DiceReduction.Cook.Complexity
section
namespace DiceReduction.FormulaLayoutBit
namespace Query
abbrev ones (n : Nat) := List.replicate n true
end Query
open Cook.Complexity (Bits)
def enumerate (i : Nat) (f : Nat → Bool → Bits) : Bits → Bits
  | [] => []
  | b::xs => f i b ++ enumerate (i+1) f xs
open Query (ones)
inductive Word : Nat → Type
  | arg (i : Fin n) : Word n
  | bits (bs : Bits) : Word n
  | app (p q : Word n) : Word n
  | rev (p : Word n) : Word n
  | local (p : Word n) (q : Word (n+1)) : Word n
  | each (s : Word n) (zero one : Word (n+1)) : Word n
  | test (a b yes no : Word n) : Word n
namespace Word
abbrev Args (n : Nat) := Fin n → Bits
def cons (a : A) (v : Fin n→A) : Fin (n+1)→A := Fin.cases a v
abbrev z : Word (n+1) := .arg 0
def eval (v : Args n) : Word n → Bits
  | .arg i => v i
  | .bits bs => bs
  | .app p q => p.eval v ++ q.eval v
  | .rev p => (p.eval v).reverse
  | .local p q => q.eval (cons (p.eval v) v)
  | .each s a b => enumerate 0 (fun i bit => if bit then b.eval (cons (ones i) v)
      else a.eval (cons (ones i) v)) (s.eval v)
  | .test a b p q => if (a.eval v).length=(b.eval v).length then p.eval v else q.eval v
def renamed (f : Fin n→Fin m) : Word n → Word m
  | .arg i => .arg (f i)
  | .bits bs => .bits bs
  | .app p q => .app (renamed f p) (renamed f q)
  | .rev p => .rev (renamed f p)
  | .local p q => .local (renamed f p) (renamed (Fin.cases 0 (Fin.succ ∘ f)) q)
  | .each s a b => .each (renamed f s) (renamed (Fin.cases 0 (Fin.succ ∘ f)) a)
      (renamed (Fin.cases 0 (Fin.succ ∘ f)) b)
  | .test a b p q => .test (renamed f a) (renamed f b) (renamed f p) (renamed f q)
private theorem cons_comp (v : Fin m→A) (f : Fin n→Fin m) (x : A) :
    cons x v ∘ Fin.cases 0 (Fin.succ ∘ f) = cons x (v ∘ f) := by funext j; exact Fin.cases rfl (fun _ => rfl) j
theorem eval_renamed (s : Word n) (v : Args m) (f : Fin n→Fin m) :
    (s.renamed f).eval v = s.eval (v ∘ f) := by
  induction s generalizing m with
  | arg | bits => rfl
  | app | rev | test => simp [renamed,eval, *]
  | «local» | each => simp [renamed,eval, *,cons_comp]
def wk (p : Word n) : Word (n+1) := renamed Fin.succ p
@[simp] theorem eval_wk (p : Word n) (v : Args n) (x : Bits) : p.wk.eval (cons x v) = p.eval v := by
  rw [wk,eval_renamed];rfl
@[simp] theorem eval_z (v : Args n) (x : Bits) : z.eval (cons x v)=x := rfl
end Word
end DiceReduction.FormulaLayoutBit
end
namespace DirectTM
open Cmd DiceReduction.FormulaLayoutBit Word Query Polynomial
variable {n o k N : ℕ} {v : Fin n → ℕ} {a : Args n} {x : M}
structure Frame (v : Fin n→ℕ) (o k : ℕ) : Prop where
  below : ∀ i, v i < k
  apart : ∀ i, v i ≠ o
  lo : o < k
structure Safe (v : Fin n→ℕ) (k : ℕ) (a : Args n) (x : M) (N : ℕ) : Prop where
  val : ∀ i, x (v i)=a i
  len : ∀ i, (a i).length≤N
  free : ∀ j, k≤j → x j=[]
theorem Safe.addOut (s : Safe v k a x N) (f : Frame v o k) (y : B) :
    Safe v k a (add x o y) N := by
  refine ⟨fun i=>(addOther _ _ (f.apart i)).trans (s.val i),s.len,?_⟩
  intro j h
  rw [addOther _ _ (ne_of_gt (f.lo.trans_le h))]
  exact s.free j h
theorem Safe.inc (s : Safe v k a x N) {l} (h : k≤l) : Safe v l a x N :=
  ⟨s.val,s.len,fun j h' => s.free j (h.trans h')⟩
theorem Safe.addAux (s : Safe v k a x N) (f : Frame v o k) (y : B) :
    Safe v (k+2) a (add x k y) N := by
  refine ⟨fun i=>(addOther _ _ (ne_of_lt (f.below i))).trans (s.val i),s.len,?_⟩
  intro j h
  rw [addOther _ _ (by omega : j ≠ k)]
  exact s.free j (by omega)
theorem Frame.aux (f : Frame v o k) (j : ℕ) (a : k≤j) (b : j<k+2) :
    Frame v j (k+2) := by
  refine ⟨fun i=>?_,fun i=>?_,b⟩ <;> have := f.below i <;> omega
theorem Frame.bind (f : Frame v o k) (j : ℕ) (a : k≤j) (b : j<k+2) :
    Frame (cons j v) o (k+2) := by
  have := f.lo
  refine ⟨fun i => Fin.cases b (fun w => ?_) i,fun i => Fin.cases (by omega : j≠o) (f.apart) i,by omega⟩
  exact (f.below w).trans (by omega)
def Realize (e : Word n) : Prop :=
  ∀ (v : Fin n → ℕ) (o k : ℕ), Frame v o k →
    ∃ (p : Cmd) (T : Polynomial ℕ), ∀ N a x, Safe v k a x N →
       (e.eval a).length ≤ T.eval N ∧ Exec p x (add x o (e.eval a)) (T.eval N)
variable {e e' : Word n}
theorem bitsR (s : B) : Realize (.bits s : Word n) := by
  intro v o k f
  refine ⟨emit o s,Polynomial.C (2*s.length+1),?_⟩
  intro N a x h
  rw [eval_C,Word.eval]
  exact ⟨by omega,emitE x o s⟩
theorem argR (i : Fin n) : Realize (.arg i) := by
  intro v o k f
  refine ⟨copy (v i) o k,6*X+3,?_⟩
  intro N a x h
  have le := h.len i
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,Word.eval]
  have t := copyE x (f.apart i).symm (ne_of_gt (f.below i)) (ne_of_gt f.lo) (h.free k le_rfl)
  rw [h.val i] at t
  exact ⟨by omega,t.mono (by omega)⟩
theorem appR (p : Realize e) (q : Realize e') : Realize (.app e e') := by
  intro v o k f
  obtain ⟨c,P,h⟩ := p v o k f
  obtain ⟨d,Q,g⟩ := q v o k f
  refine ⟨chain c d,1+P+Q,?_⟩
  intro N a x s
  obtain ⟨l,u⟩ := h _ _ _ s
  obtain ⟨m,w⟩ := g _ _ _ (s.addOut f (e.eval a))
  have z := u.chain w
  rw [twice] at z
  simp only [Word.eval,List.length_append,eval_add,eval_one]
  exact ⟨by omega,z⟩
theorem revR (p : Realize e) : Realize (.rev e) := by
  intro v o k f
  obtain ⟨c,P,h⟩ := p v k (k+2) (f.aux _ le_rfl (by omega))
  refine ⟨chain c (move k o),3*P+2,?_⟩
  intro N a x s
  obtain ⟨l,u⟩ := h _ _ _ (s.inc (by omega))
  have z := u.chain (moveE (add x k (e.eval a)) (ne_of_lt f.lo))
  rw [cleared (s.free _ le_rfl),addAt,s.free _ le_rfl,List.append_nil,List.length_reverse] at z
  simp only [Word.eval,List.length_reverse,eval_add,eval_mul,eval_ofNat]
  exact ⟨by omega,z.mono (by omega)⟩
end DirectTM
namespace DirectTM
open Cmd DiceReduction.FormulaLayoutBit Word Query Polynomial
variable {n o k N : ℕ} {v : Fin n → ℕ} {a : Args n} {x : M}
variable {e e' u w : Word n}
theorem same {j : ℕ} (h : x j=[]) : Function.update x j []=x := by rw [←h,Function.update_eq_self]
theorem testR (p : Realize e) (q : Realize e') (r : Realize u) (t : Realize w) :
    Realize (.test e e' u w) := by
  intro v o k f
  obtain ⟨c,P,h⟩ := p v k (k+2) (f.aux _ le_rfl (by omega))
  obtain ⟨d,Q,g⟩ := q v (k+1) (k+2) (f.aux _ (by omega) (by omega))
  obtain ⟨j,R,H⟩ := r v o k f
  obtain ⟨l,T,G⟩ := t v o k f
  refine ⟨chain (chain c d) (byLen k (k+1) j l),3*P+3*Q+R+T+7,?_⟩
  intro N a x s
  obtain ⟨A,E⟩ := h _ _ _ (s.inc (by omega))
  obtain ⟨D,F⟩ := g _ _ _ (s.addAux f (e.eval a))
  let m := add (add x k (e.eval a)) (k+1) (e'.eval a)
  have b : m k = (e.eval a).reverse := by simp [m,add,upd,s.free _ le_rfl]
  have z : m (k+1) = (e'.eval a).reverse := by simp [m,add,upd,s.free (k+1) (by omega)]
  have out : upd (upd m k []) (k+1) []=x := by
    unfold m add upd
    rw [Function.update_comm (show k+1≠k by omega)]
    simp [same (s.free _ le_rfl),same (s.free (k+1) (by omega))]
  have hr := H _ _ _ s
  have ht := G _ _ _ s
  have res :
      Exec (if (m k).length = (m (k+1)).length then j else l)
        (upd (upd m k []) (k+1) []) (add x o (Word.eval a (.test e e' u w))) (R.eval N+T.eval N) := by
    rw [out,b,z,List.length_reverse,List.length_reverse,Word.eval]
    split
    · exact hr.2.mono (by omega)
    · exact ht.2.mono (by omega)
  have Z := (E.chain F).chain (byLenE (by omega : k+1≠k) res)
  unfold m at b z
  rw [b,z,List.length_reverse,List.length_reverse] at Z
  simp only [eval_add,eval_mul,eval_ofNat]
  exact ⟨by rw [Word.eval]; split <;> omega, Z.mono (by omega)⟩
theorem prepare (p : Realize e) (f : Frame v o k) :
    ∃ (c : Cmd) (P : Polynomial ℕ), ∀ N a x, Safe v k a x N →
      (e.eval a).length ≤ P.eval N ∧ Exec c x (upd x (k+1) (e.eval a)) (P.eval N) := by
  obtain ⟨c,P,h⟩ := p v k (k+2) (f.aux _ le_rfl (by omega))
  refine ⟨chain c (move k (k+1)),3*P+2,?_⟩
  intro N a x s
  obtain ⟨l,u⟩ := h _ _ _ (s.inc (by omega))
  have z := u.chain (moveE (add x k (e.eval a)) (by omega : k+1 ≠ k))
  rw [cleared (s.free _ le_rfl),addAt,s.free _ le_rfl,List.append_nil,List.length_reverse] at z
  simp only [add,List.reverse_reverse,s.free (k+1) (by omega),List.append_nil] at z
  simp only [eval_add,eval_mul,eval_ofNat]
  exact ⟨by omega,z.mono (by omega)⟩
theorem bindR {u : Word (n+1)} (p : Realize e) (q : Realize u) :
    Realize (.local e u) := by
  intro v o k f
  obtain ⟨c,P,h⟩ := prepare p f
  obtain ⟨d,Q,g⟩ := q _ _ _ (f.bind (k+1) (by omega) (by omega))
  refine ⟨chain (chain c d) (clear (k+1)),3*P+Q.comp (X+P)+3,?_⟩
  intro N a x s
  obtain ⟨A,E⟩ := h _ _ _ s
  have ss : Safe (cons (k+1) v) (k+2) (cons (e.eval a) a) (upd x (k+1) (e.eval a)) (N+P.eval N) := by
    refine ⟨fun i => Fin.cases (Function.update_self ..) (fun w => ?_) i,
      fun i => Fin.cases (A.trans (Nat.le_add_left _ _)) (fun w => (s.len w).trans (Nat.le_add_right _ _)) i,?_⟩
    · intro j h
      rw [upd,Function.update_of_ne (by omega : j≠k+1)]
      exact s.free _ (by omega)
    · exact (Function.update_of_ne (by have := f.below w;omega : v w≠k+1) _ _).trans (s.val w)
  obtain ⟨D,F⟩ := g _ _ _ ss
  let m := add (upd x (k+1) (e.eval a)) o (u.eval (cons (e.eval a) a))
  have lo := f.lo
  have b : m (k+1) = e.eval a := by simp [m,add,upd,show k+1≠o by omega]
  have out : upd m (k+1) [] = add x o (u.eval (cons (e.eval a) a)) := by
    unfold m add upd
    rw [Function.update_comm (by omega : o ≠ k+1)]
    simp [same (s.free (k+1) (by omega)),show o ≠ k+1 by omega]
  have Z := (E.chain F).chain (clearE m (k+1))
  rw [out,b] at Z
  simp only [Word.eval,eval_add,eval_mul,eval_ofNat,eval_comp,eval_X]
  exact ⟨by omega,Z.mono (by omega)⟩
end DirectTM
namespace DirectTM
open Cmd DiceReduction.FormulaLayoutBit Word Query Polynomial
variable {n o k N : ℕ} {v : Fin n → ℕ} {a : Args n} {x : M}
def scanMem (x : M) (k i : ℕ) (l : B) := upd (upd x k (ones i)) (k+1) l
theorem memStep (lo : o<k) (x : M) (i : ℕ) (l u : B) :
    let y := add (scanMem x k i l) o u
    upd y k (true::y k) = scanMem (add x o u) k (i+1) l := by
  dsimp only [add,scanMem,upd]
  rw [Function.update_comm (by omega : k+1≠o), Function.update_comm (by omega : k≠o)]
  rw [Function.update_comm (by omega : k+1≠k)]
  simp [show o ≠ k+1 by omega,lo.ne,ones,List.replicate_succ]
theorem scanE (f : Frame v o k) (b : Bool→Cmd) (F : ℕ→Bool→B) (D U : ℕ)
    (h : ∀ (i:ℕ) (d:Bool) (x:M) (tl:B), i ≤ U → Safe v k a x N →
      (F i d).length ≤ D ∧ Exec (b d) (scanMem x k i tl)
      (add (scanMem x k i tl) o (F i d)) D)
    (i : ℕ) (l:B) (bound:i+l.length ≤ U) (s:Safe v k a x N) :
    (enumerate i F l).length ≤ l.length*D ∧
    Exec (.loop (k+1) (fun d => .chain (b d) (.put k true)))
      (scanMem x k i l) (scanMem (add x o (enumerate i F l)) k (i+l.length) [])
      (l.length*(D+3)+1) := by
  induction l generalizing i x with
  | nil =>
    simp [enumerate,add,upd]
    exact stop _ (by simp [scanMem,upd])
  | cons d l ih =>
    simp only [List.length_cons] at bound
    obtain ⟨l1,z⟩ := h i d x l (by omega) s
    obtain ⟨l2,w⟩ := ih (i+1) (by omega) (s.addOut f (F i d))
    let y := add (scanMem x k i l) o (F i d)
    have a1 : Exec (.chain (b d) (.put k true)) (scanMem x k i l) (upd y k (true::y k)) (1+D+1) :=
      z.chain (write k true y)
    have eq : putAt (scanMem x k i (d::l)) (k+1) l=scanMem x k i l := by simp [putAt,scanMem,upd]
    unfold y at a1
    rw [memStep f.lo,←eq] at a1
    have a2 := more (p:=fun d => .chain (b d) (.put k true))
      (show scanMem x k i (d::l) (k+1)=d::l from by simp [scanMem,upd]) a1 w
    rw [twice,show i+1+l.length=i+(l.length+1) by omega] at a2
    simp only [enumerate,List.length_append,List.length_cons,Nat.succ_mul]
    exact ⟨by omega,a2.mono (by omega)⟩
theorem safeMem {i U : ℕ} (s : Safe v k a x N) (f : Frame v o k) (l:B) (hi : i≤U) :
    Safe (cons k v) (k+2) (cons (ones i) a) (scanMem x k i l) (N+U) := by
  have b : scanMem x k i l k=ones i := by simp [scanMem,upd]
  have z : (ones i).length ≤ N+U := by simp [ones];omega
  refine ⟨fun j => Fin.cases b (fun w => ?_) j,fun j => Fin.cases z
    (fun w => (s.len w).trans (Nat.le_add_right _ _)) j,?_⟩
  · intro j h
    simp [scanMem,upd,show j≠k+1 by omega,show j≠k by omega,s.free _ (by omega : k≤j)]
  · have y := f.below w
    change scanMem x k i l (v w) = a w
    simp [scanMem,upd,show v w ≠ k+1 by omega,y.ne,s.val]
theorem release (s : Safe v k a x N) (i : ℕ) :
    Exec (clear k) (scanMem x k i []) x (2*i+1) := by
  have h := clearE (scanMem x k i []) k
  have e : upd (scanMem x k i []) k []=x := by
    unfold scanMem upd
    rw [Function.update_comm (by omega : k+1≠k)]
    simp [same (s.free _ le_rfl),same (s.free (k+1) (by omega))]
  rw [e] at h
  simpa [scanMem,upd,ones] using h
end DirectTM
namespace DirectTM
open Cmd DiceReduction.FormulaLayoutBit Word Query Polynomial
variable {n : ℕ}
theorem eachR {e : Word n} {u w : Word (n+1)} (p : Realize e) (q : Realize u)
    (r : Realize w) : Realize (.each e u w) := by
  intro v o k f
  obtain ⟨c,P,h⟩ := prepare p f
  obtain ⟨d,Q,g⟩ := q _ _ _ (f.bind k le_rfl (by omega))
  obtain ⟨j,R,H⟩ := r _ _ _ (f.bind k le_rfl (by omega))
  let b (t : Bool) := if t then j else d
  refine ⟨chain (chain c (loop (k+1) (fun t => chain (b t) (put k true)))) (clear k),
    P*((Q+R).comp (X+P)+3)+3*P+4,?_⟩
  intro N a x s
  obtain ⟨A,E⟩ := h _ _ _ s
  let F (i : ℕ) (t : Bool) := if t then w.eval (cons (ones i) a) else u.eval (cons (ones i) a)
  let U := P.eval N
  let D := Q.eval (N+U)+R.eval (N+U)
  have body : ∀ (i : ℕ) (t : Bool) (y : M) (l:B), i≤U → Safe v k a y N →
      (F i t).length ≤ D ∧ Exec (b t) (scanMem y k i l) (add (scanMem y k i l) o (F i t)) D := by
    intro i t y l hi z
    have ss := safeMem z f l hi
    cases t
    · obtain ⟨L,Z⟩ := g _ _ _ ss
      exact ⟨L.trans (Nat.le_add_right _ _),Z.mono (Nat.le_add_right _ _)⟩
    · obtain ⟨L,Z⟩ := H _ _ _ ss
      exact ⟨L.trans (Nat.le_add_left _ _),Z.mono (Nat.le_add_left _ _)⟩
  obtain ⟨L,Z⟩ := scanE f b F D U body 0 (e.eval a) (by simpa using A) s
  have init : scanMem x k 0 (e.eval a)=upd x (k+1) (e.eval a) := by
    simp [scanMem,upd,ones,same (s.free _ le_rfl)]
  rw [init,Nat.zero_add] at Z
  have G := (E.chain Z).chain (release (s.addOut f (enumerate 0 F (e.eval a))) (e.eval a).length)
  simp only [eval_add,eval_mul,eval_ofNat,eval_comp,eval_X]
  change (enumerate 0 F (e.eval a)).length ≤ U*(D+3)+3*U+4 ∧
    Exec _ _ (add x o (enumerate 0 F (e.eval a))) (U*(D+3)+3*U+4)
  have le : (e.eval a).length≤U := A
  have ineq := Nat.mul_le_mul_right D le
  simp only [Nat.mul_add]
  exact ⟨by omega,G.mono (by rw [Nat.mul_add];omega)⟩
theorem realize (p : Word n) : Realize p := by
  induction p with
  | bits l => exact bitsR l
  | arg i => exact argR i
  | app _ _ h g => exact appR h g
  | rev _ h => exact revR h
  | «local» _ _ h g => exact bindR h g
  | each _ _ _ h g r => exact eachR h g r
  | test _ _ _ _ h g r t => exact testR h g r t
theorem basic (p : Word 1) :
    ∃ (c : Cmd) (T : Polynomial ℕ),
    ∀ x, Exec c (io x) (io (p.eval (fun _=>x))) (T.eval x.length) := by
  obtain ⟨c,P,h⟩ := realize p (fun _=>0) 1 2 ⟨by simp,by simp,by decide⟩
  refine ⟨chain (chain c (clear 0)) (move 1 0),3*P+2*X+4,?_⟩
  intro x
  have s : Safe (fun _ : Fin 1 => 0) 2 (fun _=>x) (io x) x.length := by
    refine ⟨by simp [io,putAt],by simp,?_⟩
    intro j hj
    simp [io,blank,putAt,show j≠0 by omega]
  obtain ⟨L,E⟩ := h _ _ _ s
  let y := p.eval (fun _=>x)
  have F := clearE (add (io x) 1 y) 0
  have eq : upd (add (io x) 1 y) 0 [] = add blank 1 y := by
    unfold add io putAt upd
    rw [Function.update_comm (show 1≠0 by decide)]
    have w : Function.update blank 0 []=blank := same rfl
    simp [w]
  rw [eq,show add (io x) 1 y 0=x from by simp [add,upd,io,putAt]] at F
  have G := moveE (add blank 1 y) (show 0≠1 by decide)
  rw [cleared (show blank 1=[] from rfl),addAt] at G
  have endEq : add blank 0 (y.reverse++blank 1) = io y := by simp [add,blank,io,upd,putAt]
  rw [endEq,show blank 1=[] from rfl,List.append_nil,List.length_reverse] at G
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]
  have Ly : y.length ≤ P.eval x.length := L
  exact ((E.chain F).chain G).mono (by omega)
end DirectTM
namespace DiceReduction.FormulaLayoutBit.Word
open OMA.S_b2_clopen_01104 Cook.Complexity
theorem poly (p : Word 1) : PolyTime (fun x => p.eval (fun _ => x)) := by
  obtain ⟨c,t,h⟩ := DirectTM.basic p
  exact DirectTM.implements c t h
theorem pred {f : Bits → Bool} (p : Word 1) (h : ∀ x, p.eval (fun _ => x) = [f x]) : PolyTimeBool f := by
  obtain ⟨c,t,H⟩ := DirectTM.basic p
  apply DirectTM.implements c t
  intro x
  rw [←h]
  exact H x
end DiceReduction.FormulaLayoutBit.Word
end

section
section
namespace RigidCycle
def faces : Nat → Nat
  | 1 => 430214
  | 2 => 342041
  | 3 => 304421
  | 4 => 324401
  | 5 => 340241
  | _ => 432014
def pose (top dir target : Nat) :=
  let j := faces top / 10 ^ (6 - target) % 10
  if j == 4 then 4 else (j + 4 - dir) % 4
end RigidCycle
end
section
namespace CycleRotationBridge
open OMA.S_b2_clopen_01104 RigidCycle
def idx : Dir → Nat
  | .N => 0 | .E => 1 | .S => 2 | .W => 3
def turn : Fin 4 → Dir
  | 0 => .N | 1 => .E | 2 => .S | _ => .W
def face : Fin 6 → Nat
  | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 3 | _ => 6
def sample : Fin 24 → Die
  | 0 => ⟨0, 1, 2⟩
  | 1 => ⟨0, 2, 4⟩
  | 2 => ⟨0, 3, 1⟩
  | 3 => ⟨0, 4, 3⟩
  | 4 => ⟨1, 0, 3⟩
  | 5 => ⟨1, 2, 0⟩
  | 6 => ⟨1, 3, 5⟩
  | 7 => ⟨1, 5, 2⟩
  | 8 => ⟨2, 0, 1⟩
  | 9 => ⟨2, 1, 5⟩
  | 10 => ⟨2, 4, 0⟩
  | 11 => ⟨2, 5, 4⟩
  | 12 => ⟨3, 0, 4⟩
  | 13 => ⟨3, 1, 0⟩
  | 14 => ⟨3, 4, 5⟩
  | 15 => ⟨3, 5, 1⟩
  | 16 => ⟨4, 0, 2⟩
  | 17 => ⟨4, 2, 5⟩
  | 18 => ⟨4, 3, 0⟩
  | 19 => ⟨4, 5, 3⟩
  | 20 => ⟨5, 1, 3⟩
  | 21 => ⟨5, 2, 1⟩
  | 22 => ⟨5, 3, 4⟩
  | _ => ⟨5, 4, 2⟩
def angle (d : Die) : Nat :=
  pose (face d.top) 0 (face (roll d .N).top)
set_option maxHeartbeats 3000000 in
private theorem closed : ∀ i : Fin 24, ∀ j : Fin 4,
    ∃ k : Fin 24, sample k = roll (sample i) (turn j) := by decide +kernel
theorem inSamples {d : Die} (h : IsValidDie d) : ∃ i, sample i = d := by
  induction h with
  | init => exact ⟨0, rfl⟩
  | step dir _ ih =>
    obtain ⟨i, rfl⟩ := ih
    cases dir
    · exact closed i 0
    · exact closed i 2
    · exact closed i 1
    · exact closed i 3
set_option maxHeartbeats 3000000 in
private theorem agrees : ∀ i : Fin 24, ∀ j : Fin 4,
    angle (sample i) < 4 ∧
    pose (face (sample i).top) (idx (turn j)) (face (roll (sample i) (turn j)).top)
      = angle (sample i) := by decide +kernel
theorem pose_matches {d : Die} (h : IsValidDie d) (dir : Dir) :
    angle d < 4 ∧ pose (face d.top) (idx dir) (face (roll d dir).top) = angle d := by
  obtain ⟨i, rfl⟩ := inSamples h
  cases dir
  · exact agrees i 0
  · exact agrees i 2
  · exact agrees i 1
  · exact agrees i 3
set_option maxHeartbeats 3000000 in
private theorem distinct : ∀ i j : Fin 24,
    (sample i).top = (sample j).top → angle (sample i) = angle (sample j) →
    sample i = sample j := by decide +kernel
theorem pose_unique {d e : Die} (hd : IsValidDie d) (he : IsValidDie e)
    (ht : d.top = e.top) (ha : angle d = angle e) : d = e := by
  obtain ⟨i, rfl⟩ := inSamples hd
  obtain ⟨j, rfl⟩ := inSamples he
  exact distinct i j ht ha
theorem sample_valid (i : Fin 24) : IsValidDie (sample i) := by
  fin_cases i
  · exact .init
  · exact .step .S (.step .E (.step .N (.init)))
  · exact .step .S (.step .W (.step .N (.init)))
  · exact .step .E (.step .E (.step .N (.step .N (.init))))
  · exact .step .E (.step .E (.step .N (.init)))
  · exact .step .S (.step .E (.init))
  · exact .step .S (.step .W (.init))
  · exact .step .S (.init)
  · exact .step .W (.step .N (.init))
  · exact .step .W (.init)
  · exact .step .W (.step .N (.step .N (.init)))
  · exact .step .W (.step .S (.init))
  · exact .step .E (.step .N (.init))
  · exact .step .E (.init)
  · exact .step .E (.step .N (.step .N (.init)))
  · exact .step .E (.step .S (.init))
  · exact .step .N (.init)
  · exact .step .N (.step .W (.init))
  · exact .step .N (.step .E (.init))
  · exact .step .N (.step .E (.step .E (.init)))
  · exact .step .E (.step .E (.init))
  · exact .step .N (.step .W (.step .N (.init)))
  · exact .step .N (.step .E (.step .N (.init)))
  · exact .step .N (.step .N (.init))
end CycleRotationBridge
end
section
namespace CycleRoute
open OMA.S_b2_clopen_01104 CycleRotationBridge RigidCycle
def rev : Dir → Dir
  | .N => .S | .S => .N | .E => .W | .W => .E
theorem undo (d : Die) (k : Dir) : roll (roll d k) (rev k) = d := by
  have ho : ∀ x, opp (opp x) = x := by decide
  cases d
  cases k <;> simp [roll, rev, ho]
def code (x y : Fin 6) (k : Dir) := pose (face x) (idx k) (face y)
set_option maxHeartbeats 5000000 in
private theorem possible : ∀ x y : Fin 6, ∀ j : Fin 4, code x y (turn j) < 4 →
    ∃ i : Fin 24, (sample i).top = x ∧ (roll (sample i) (turn j)).top = y := by
  decide +kernel
theorem lift_edge {x y : Fin 6} {k : Dir} (h : code x y k < 4) :
    ∃ d, IsValidDie d ∧ d.top = x ∧ (roll d k).top = y := by
  have h' : ∃ i : Fin 24, (sample i).top = x ∧ (roll (sample i) k).top = y := by
    cases k
    · exact possible x y 0 h
    · exact possible x y 2 h
    · exact possible x y 1 h
    · exact possible x y 3 h
  obtain ⟨i, hi⟩ := h'
  exact ⟨sample i, sample_valid i, hi⟩
theorem forward {d : Die} (h : IsValidDie d) (k : Dir) :
    code d.top (roll d k).top k = angle d := (pose_matches h k).2
theorem backward {d : Die} (h : IsValidDie d) (k : Dir) :
    code (roll d k).top d.top (rev k) = angle (roll d k) := by
  simpa only [undo] using forward (.step k h) (rev k)
variable {m : Nat}
def nxt (i : Fin m) : Fin m :=
  ⟨(i.val+1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem nxt_val {i : Fin m} (h : i.val+1 < m) : (nxt i).val = i.val+1 :=
  Nat.mod_eq_of_lt h
def goodEdges (lab : Fin m → Fin 6) (dirs : Fin m → Dir) : Prop :=
  ∀ i : Fin m,
    code (lab i) (lab (nxt i)) (dirs i) < 4 ∧
    (i.val + 1 < m →
      code (lab (nxt i)) (lab i) (rev (dirs i)) =
      code (lab (nxt i)) (lab (nxt (nxt i))) (dirs (nxt i)))
def spells (hm : 0 < m) (lab : Fin m → Fin 6) (dirs : Fin m → Dir) : Prop :=
  ∃ d : Die, IsValidDie d ∧ ∀ t (ht : t ≤ m),
      (dieAfter d dirs t ht).top = lab ⟨t % m, Nat.mod_lt _ hm⟩
private theorem die_valid {d : Die} (hd : IsValidDie d) (dirs : Fin m → Dir)
    (t : Nat) (ht : t ≤ m) : IsValidDie (dieAfter d dirs t ht) := by
  induction t with
  | zero => exact hd
  | succ t ih => exact .step _ (ih (by omega))
theorem local_test (hm : 0 < m) (lab : Fin m → Fin 6) (dirs : Fin m → Dir) :
    spells hm lab dirs ↔ goodEdges lab dirs := by
  constructor
  · rintro ⟨d, hd, trace⟩
    let p := fun i : Fin m => dieAfter d dirs i.val (Nat.le_of_lt i.isLt)
    have valid : ∀ i, IsValidDie (p i) := fun i => die_valid hd dirs i.val _
    have here (i : Fin m) : (p i).top = lab i := by
      simpa only [Nat.mod_eq_of_lt i.isLt, Fin.eta] using trace i.val (by omega)
    have there (i : Fin m) : (roll (p i) (dirs i)).top = lab (nxt i) :=
      trace (i.val+1) (by omega)
    intro i
    constructor
    · rw [← here i, ← there i, forward (valid i)]
      exact (pose_matches (valid i) (dirs i)).1
    · intro h
      have hn : p (nxt i) = roll (p i) (dirs i) := by
        dsimp [p]
        simp only [nxt_val h, dieAfter]
      calc
        _ = angle (roll (p i) (dirs i)) := by
          rw [← here i, ← there i, backward (valid i)]
        _ = angle (p (nxt i)) := by rw [hn]
        _ = _ := by rw [← here (nxt i), ← there (nxt i), forward (valid (nxt i))]
  · intro h
    have existsPose (i : Fin m) := lift_edge (h i).1
    choose p hp using existsPose
    have valid (i : Fin m) := (hp i).1
    have here (i : Fin m) := (hp i).2.1
    have there (i : Fin m) := (hp i).2.2
    have link (i : Fin m) (hi : i.val+1 < m) : roll (p i) (dirs i) = p (nxt i) := by
      apply pose_unique (.step _ (valid i)) (valid (nxt i)) ((there i).trans (here (nxt i)).symm)
      rw [← backward (valid i) (dirs i), ← forward (valid (nxt i)) (dirs (nxt i))]
      rw [there i, here i, there (nxt i), here (nxt i)]
      exact (h i).2 hi
    let d := p ⟨0, hm⟩
    have follow (t : Nat) (ht : t < m) :
        dieAfter d dirs t (by omega) = p ⟨t,ht⟩ := by
      induction t with
      | zero => rfl
      | succ t ih =>
        let i : Fin m := ⟨t,by omega⟩
        have hv : i.val + 1 < m := ht
        have eq : nxt i = ⟨t+1,ht⟩ := Fin.ext (nxt_val hv)
        rw [dieAfter, ih (by omega), ← eq]
        exact link i hv
    refine ⟨d, valid _, ?_⟩
    intro t ht
    cases t with
    | zero =>
      simp only [Nat.zero_mod]
      exact here ⟨0,hm⟩
    | succ t =>
      rw [dieAfter, follow t (by omega)]
      exact there ⟨t,by omega⟩
theorem cycle_iff {a b : Nat} (L : Fin a × Fin b → Fin 6) :
    HasRollCycle a b L ↔
    ∃ (cells : Fin (a*b) → Fin a × Fin b) (dirs : Fin (a*b) → Dir),
      2 ≤ a*b ∧ Function.Bijective cells ∧
      (∀ i, Adjacent (cells i) (cells (nxt i)) (dirs i)) ∧ goodEdges (L ∘ cells) dirs := by
  constructor
  · rintro ⟨ha,hb,h2,cells,d,dirs,hc,hd,_,ha',h⟩
    exact ⟨cells, dirs, h2, hc, ha', (local_test (by omega) _ _).mp ⟨d,hd,h⟩⟩
  · rintro ⟨cells,dirs,h2,hc,ha,h⟩
    obtain ⟨d,hd,trace⟩ := (local_test (by omega) _ _).mpr h
    have h₁ : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
    have h₂ : 0 < b := Nat.pos_of_mul_pos_left (show 0 < a*b by omega)
    exact ⟨h₁,h₂,h2,cells,d,dirs,hc,hd,trace 0 (by omega),ha,trace⟩
end CycleRoute
end
section
namespace Witness
open OMA.S_b2_clopen_01104 CycleRoute CycleRotationBridge
abbrev Bits := List Bool
def pack (t : List Nat) : Bits :=
  t.flatMap (fun n => List.replicate n true ++ [false])
def get (t : List Nat) (i : Nat) := t[i]?.getD 0
theorem get_ofFn {n} (f : Fin n → Nat) (i : Fin n) :
    get (List.ofFn f) i.val = f i := by
  simp [get]
abbrev Cell (a b : Nat) := Fin a × Fin b
def digit (t : List Nat) {a b} (p : Cell a b) : Fin 6 :=
  ⟨get t (finProdFinEquiv p).val % 6, Nat.mod_lt _ (by decide)⟩
def move (t : List Nat) {m : Nat} (i : Fin m) : Dir :=
  turn ⟨get t i.val / 6 % 4, Nat.mod_lt _ (by decide)⟩
def visit (t : List Nat) {a b : Nat} (i : Fin (a*b)) : Cell a b :=
  finProdFinEquiv.symm ⟨get t i.val / 24 % (a*b),
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def Valid (x : Bits) (a b : Nat) (t : List Nat) : Prop :=
  let cells : Fin (a*b) → Cell a b := visit t
  x = encBoard a b (digit t) ∧ 2 ≤ a*b ∧ Function.Injective cells ∧
  (∀ i, Adjacent (cells i) (cells (nxt i)) (move t i)) ∧
    goodEdges (digit t ∘ cells) (move t)
variable {a b : Nat}
def entry (L : Cell a b → Fin 6) (c : Fin (a*b) → Cell a b)
    (d : Fin (a*b) → Dir) (i : Fin (a*b)) : Nat :=
  (L (finProdFinEquiv.symm i)).val + 6 * idx (d i) + 24 * (finProdFinEquiv (c i)).val
theorem idx_lt (d : Dir) : idx d < 4 := by cases d <;> decide
theorem read_digit (L : Cell a b → Fin 6) (c : Fin (a*b) → Cell a b)
    (d : Fin (a*b) → Dir) :
    (digit (List.ofFn (entry L c d)) : Cell a b → Fin 6) = L := by
  funext p
  apply Fin.ext
  simp only [digit, get_ofFn, entry, Equiv.symm_apply_apply]
  omega
theorem read_move (L : Cell a b → Fin 6) (c : Fin (a*b) → Cell a b)
    (d : Fin (a*b) → Dir) :
    (move (List.ofFn (entry L c d)) : Fin (a*b) → Dir) = d := by
  funext i
  unfold move
  simp only [get_ofFn]
  have h : (⟨entry L c d i / 6 % 4, by omega⟩ : Fin 4) = ⟨idx (d i),idx_lt _⟩ := by
    apply Fin.ext
    simp only [entry]
    have := idx_lt (d i)
    omega
  rw [h]
  generalize d i = k
  cases k <;> rfl
theorem read_visit (L : Cell a b → Fin 6) (c : Fin (a*b) → Cell a b)
    (d : Fin (a*b) → Dir) :
    (visit (List.ofFn (entry L c d)) : Fin (a*b) → Cell a b) = c := by
  funext i
  apply finProdFinEquiv.injective
  simp only [visit, Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [get_ofFn, entry]
  have := idx_lt (d i)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
theorem vector_bound {m k : Nat} (u : Fin m → Bits) (h : ∀ i, k ≤ (u i).length) :
    m*k ≤ (List.ofFn u).flatten.length := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    have := ih (fun i => u i.succ) (fun i => h i.succ)
    have := h 0
    omega
theorem area_bound (L : Cell a b → Fin 6) : a*b ≤ (encBoard a b L).length := by
  have row (i : Fin a) : b ≤
      (List.ofFn fun j : Fin b => encNat (L (i,j)).val).flatten.length := by
    simpa only [Nat.mul_one] using
      vector_bound (k:=1) (fun j : Fin b => encNat (L (i,j)).val) (by intro j; simp [encNat])
  unfold encBoard
  rw [List.length_append]
  exact (vector_bound _ row).trans (Nat.le_add_left _ _)
theorem pack_bound {m k : Nat} (t : Fin m → Nat) (h : ∀ i, t i < k) :
    (pack (List.ofFn t)).length ≤ m*k := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have aux := ih (fun i => t i.succ) (fun i => h i.succ)
    rw [List.ofFn_succ,Nat.succ_mul]
    simp only [pack,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil] at aux ⊢
    have := h 0
    omega
noncomputable def budget : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 24 * Polynomial.X) + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
theorem budget_eval (n : Nat) : budget.eval n = n*(24*n)+2*n+2 := by simp [budget]
theorem short (L : Cell a b → Fin 6) (c : Fin (a*b) → Cell a b)
    (d : Fin (a*b) → Dir) (h2 : 2 ≤ a*b) :
    (pack (a::b::List.ofFn (entry L c d))).length ≤ budget.eval (encBoard a b L).length := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (show 0 < a*b by omega)
  have ba := Nat.le_mul_of_pos_right a hb
  have bb := Nat.le_mul_of_pos_left b ha
  have bound := area_bound L
  have tail := pack_bound (k := 24*(a*b)) (entry L c d) (by
    intro i; unfold entry; have := idx_lt (d i); omega)
  have big := Nat.mul_le_mul bound (Nat.mul_le_mul_left 24 bound)
  rw [budget_eval]
  simp only [pack,List.flatMap_cons,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil] at tail ⊢
  omega
theorem pack_terminated (a : Nat) (l : List Nat) : ∃ w, pack (a::l) = w ++ [false] := by
  induction l generalizing a with
  | nil => exact ⟨List.replicate a true, by simp [pack]⟩
  | cons b l ih =>
    obtain ⟨w,hw⟩ := ih b
    refine ⟨(List.replicate a true ++ [false]) ++ w,?_⟩
    change (List.replicate a true ++ [false]) ++ pack (b::l) = _
    simp only [hw,List.append_assoc]
end Witness
end
section
namespace CheckWord
open OMA.S_b2_clopen_01104 CycleRoute CycleRotationBridge Witness
theorem board_verifier (verify : Bits → Bool) (time : PolyTimeBool verify)
    (accept : ∀ x w, verify (encodePair x w) = true ↔
      ∃ a b t, w ++ [false] = pack (a::b::t) ∧ Valid x a b t) : InNP RollCycleLang := by
  refine ⟨verify,budget,time,fun x => ?_⟩
  constructor
  · rintro ⟨a,b,L,rfl,h⟩
    obtain ⟨c,d,h2,bij,ha,hg⟩ := (cycle_iff L).mp h
    obtain ⟨w,hw⟩ := pack_terminated a (b::List.ofFn (entry L c d))
    have shortW := short L c d h2
    rw [hw,List.length_append] at shortW
    refine ⟨w,by omega,(accept _ _).mpr ⟨a,b,_,hw.symm,?_⟩⟩
    simp only [Valid,read_digit,read_visit,read_move]
    exact ⟨trivial,h2,bij.1,ha,hg⟩
  · rintro ⟨w,_,hw⟩
    obtain ⟨a,b,t,_,e,h2,hi,ha,hg⟩ := (accept _ _).mp hw
    refine ⟨a,b,digit t,e,(cycle_iff _).mpr ⟨visit t,move t,h2,?_,ha,hg⟩⟩
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp⟩
end CheckWord
end
section
namespace DiceReduction.FormulaLayoutBit.Word
open Cook.Complexity (Bits)
open Query (ones)
@[local simp] private theorem cons_zero (x : Bits) (v : Args n) : cons x v 0=x := rfl
abbrev num (i : Nat) : Word n := .bits (ones i)
abbrev endBit : Word n := .bits [false]
def range (p : Word n) (body : Word (n+1)) := p.each body body
def size (p : Word n) := range p (num 1)
def truth (p : Prop) [Decidable p] : Bits := if p then [true] else []
def iteW (c yes no : Word n) := c.test (num 0) no yes
def ltW (a b : Word n) := range b (Word.test z a.wk (num 1) (num 0))
def ltCase (a b yes no : Word n) := iteW (ltW a b) yes no
private theorem enumRange (xs : Bits) (i : Nat) (f : Nat→Bits) :
    enumerate i (fun j _ => f j) xs = (List.range' i xs.length).flatMap f := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => simp [enumerate,List.range'_succ,ih]
@[simp] theorem eval_range (p : Word n) (body : Word (n+1)) (v : Args n) :
    (range p body).eval v=(List.range (p.eval v).length).flatMap (fun i => body.eval (cons (ones i) v)) := by
  simp [range,eval,enumRange,List.range_eq_range']
private theorem copies (xs : List A) : (xs.flatMap fun _ => [true])=ones xs.length := by
  induction xs <;> simp_all [ones,List.replicate_succ]
@[simp] theorem eval_size (p : Word n) (v : Args n) : (size p).eval v=ones (p.eval v).length := by
  simp [size,eval,copies]
private theorem member (xs : List Nat) (hd : xs.Nodup) (a : Nat) :
    (xs.flatMap fun i => if i=a then [true] else [])=truth (a∈xs) := by
  induction xs with
  | nil => simp [truth]
  | cons b bs ih =>
    have h := List.nodup_cons.mp hd
    by_cases eq : b=a
    · subst b;simp [ih h.2,truth,h.1]
    · simp [eq,Ne.symm eq,ih h.2,truth]
@[simp] theorem eval_lt (a b : Word n) (v : Args n) : (ltW a b).eval v = truth ((a.eval v).length<(b.eval v).length) := by
  simp only [ltW,eval_range,eval,cons_zero,List.length_replicate,eval_wk]
  change (List.flatMap (fun i => if i=(a.eval v).length then [true] else []) _) = _
  simpa using member (List.range (b.eval v).length) List.nodup_range (a.eval v).length
@[simp] theorem eval_ltCase (a b yes no : Word n) (v : Args n) :
    (ltCase a b yes no).eval v = if (a.eval v).length<(b.eval v).length then yes.eval v else no.eval v := by
  by_cases h : (a.eval v).length<(b.eval v).length <;> simp [ltCase,iteW,eval,truth,h]
def takeW (p lim : Word n) := p.each
  (ltCase z lim.wk (.bits [false]) (.bits []))
  (ltCase z lim.wk (.bits [true]) (.bits []))
private theorem enumTake (xs : Bits) (j lim : Nat) :
    enumerate j (fun i b => if i<lim then [b] else []) xs=xs.take (lim-j) := by
  induction xs generalizing j with
  | nil => simp [enumerate]
  | cons b xs ih =>
    by_cases h : j<lim
    · have eq : lim-j=(lim-(j+1))+1 := by omega
      simp [enumerate,h,eq,ih]
    · simp [enumerate,h,ih,show lim-j=0 by omega,show lim-(j+1)=0 by omega]
@[simp] theorem eval_takeW (p lim : Word n) (v : Args n) :
    (takeW p lim).eval v=(p.eval v).take (lim.eval v).length := by
  simp only [takeW,eval,eval_ltCase,cons_zero,List.length_replicate,eval_wk]
  have h (i : Nat) (b : Bool) :
      (if b then (if i<(lim.eval v).length then [true] else []) else
        (if i<(lim.eval v).length then [false] else [])) =
      if i<(lim.eval v).length then [b] else [] := by cases b <;> rfl
  simpa only [h,Nat.sub_zero] using enumTake (p.eval v) 0 (lim.eval v).length
def zeros (p : Word n) := p.each (num 1) (num 0)
private theorem enumZeros (xs : Bits) (i : Nat) :
    enumerate i (fun _ b => if b then [] else [true]) xs = ones (xs.count false) := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [enumerate,ih,List.replicate_succ]
@[simp] theorem eval_zeros (p : Word n) (v : Args n) : (zeros p).eval v=ones ((p.eval v).count false) :=
  enumZeros ..
def nth (p i : Word n) := p.each (num 0)
  ((zeros (takeW p.wk z)).test i.wk (num 1) (num 0))
private def tally (u s : Bits) (k : Nat) := enumerate u.length
  (fun i b => if b then if ((u++s).take i).count false = k then [true] else [] else []) s
private theorem step (u s : Bits) (b : Bool) (k : Nat) :
    tally u (b::s) k = (if b then if u.count false=k then [true] else [] else [])
      ++ tally (u++[b]) s k := by
  unfold tally
  rw [enumerate,List.take_left]
  simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]
private theorem tally_pack (u : Bits) (xs : List Nat) (k : Nat) :
    tally u (Witness.pack xs) k =
    if k < u.count false then [] else ones (xs[k - u.count false]?.getD 0) := by
  induction xs generalizing u with
  | nil => simp [tally,Witness.pack,enumerate,ones]
  | cons a xs ih =>
    induction a generalizing u with
    | zero =>
      change tally u (false::Witness.pack xs) k = _
      rw [step,ih]
      by_cases h : u.count false < k
      · simp [show ¬k < u.count false + 1 by omega,show ¬k < u.count false by omega,
           show k - u.count false = k - (u.count false + 1) + 1 by omega]
      · simp [show k < u.count false + 1 by omega,show k - u.count false = 0 by omega,ones]
    | succ a j =>
      change tally u (true::Witness.pack (a::xs)) k = _
      rw [step,j]
      by_cases h : u.count false < k
      · simp [h.ne,show k - u.count false = k - (u.count false + 1) + 1 by omega]
      · by_cases e : u.count false=k
        · simp [e,ones,List.replicate_succ]
        · simp [e,show k<u.count false by omega]
theorem eval_nth {p : Word n} (i : Word n) (v : Args n) (xs : List Nat) (hs : p.eval v=Witness.pack xs) :
    (nth p i).eval v=ones (xs[(i.eval v).length]?.getD 0) := by
  simp only [nth,eval,eval_zeros,eval_takeW,cons_zero,eval_wk,List.length_replicate,hs]
  simpa only [tally,List.length_nil,List.nil_append,List.count_nil,Nat.not_lt_zero,if_false,Nat.sub_zero]
    using! tally_pack [] xs (i.eval v).length
end DiceReduction.FormulaLayoutBit.Word
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open DiceReduction.Cook.Complexity (Bits)
variable {n : Nat}
@[simp] theorem cons_head (x : Bits) (v : Args n) : cons x v 0 = x := rfl
def times (a b : Word n) := Word.range a (size b.wk)
def divW (a b : Word n) := Word.test b (num 0) (num 0)
  (Word.range a (ltCase a.wk (times (.app z (num 1)) b.wk) (num 0) (num 1)))
def subW (a b : Word n) := Word.range a (ltCase (z.app b.wk) a.wk (num 1) (num 0))
def modW (a b : Word n) := subW a (times b (divW a b))
private theorem constant (l : List Nat) (k : Nat) :
    (l.flatMap fun _ => ones k) = ones (l.length*k) := by
  induction l with
  | nil => simp [ones]
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (List.replicate_add ..).symm
@[simp] theorem eval_times (a b : Word n) (v : Args n) :
    (times a b).eval v = ones ((a.eval v).length * (b.eval v).length) := by
  simp only [times,eval_range,eval_size,eval_wk,constant,List.length_range]
private theorem count (a k : Nat) (h : k ≤ a) (f : Nat → Bits)
    (init : ∀ i, i < k → f i = [true]) (rest : ∀ i, k ≤ i → f i = []) :
    (List.range a).flatMap f = ones k := by
  conv => lhs; arg 2; rw [← Nat.add_sub_of_le h,List.range_add]
  rw [List.flatMap_append]
  have l : (List.range k).flatMap f = (List.range k).flatMap (fun _ => ones 1) :=
    List.flatMap_congr (fun i hi => init i (List.mem_range.mp hi))
  have r : ((List.range (a-k)).map fun x => k+x).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact rest _ (by omega)
  rw [l,r,List.append_nil,constant,List.length_range,Nat.mul_one]
@[simp] theorem eval_divW (a b : Word n) (v : Args n) :
    (divW a b).eval v = ones ((a.eval v).length / (b.eval v).length) := by
  simp only [divW,Word.eval,ones,List.length_replicate,eval_range,eval_ltCase,
    eval_times, eval_wk, cons_head, List.length_append]
  by_cases h : (b.eval v).length = 0
  · simp [h]
  rw [if_neg h]
  apply count _ _ (Nat.div_le_self ..)
  · intro i hi
    have t := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mp hi
    rw [if_neg (Nat.not_lt_of_le t)]
    rfl
  · intro i hi
    have t := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mp (Nat.lt_succ_of_le hi)
    rw [if_pos t]
    rfl
@[simp] theorem eval_subW (a b : Word n) (v : Args n) :
    (subW a b).eval v = ones ((a.eval v).length - (b.eval v).length) := by
  simp only [subW,eval_range,eval_ltCase,cons_head,eval_wk,Word.eval,ones,List.length_replicate,List.length_append]
  apply count _ _ (Nat.sub_le ..)
  · intro i hi; rw [if_pos (by omega)]; rfl
  · intro i hi; rw [if_neg (by omega)]; rfl
@[simp] theorem eval_modW (a b : Word n) (v : Args n) :
    (modW a b).eval v = ones ((a.eval v).length % (b.eval v).length) := by
  simp only [modW,eval_subW,eval_times,eval_divW,List.length_replicate]
  congr 1
  have := Nat.div_add_mod (a.eval v).length (b.eval v).length
  omega
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open DiceReduction.Cook.Complexity (Bits)
variable {n : Nat}
def andW (p q : Word n) := iteW p q (num 0)
def impW (p q : Word n) := iteW p q (num 1)
def eqW (p q : Word n) := Word.test p q (num 1) (num 0)
def allW (r : Word n) (p : Word (n+1)) :=
  eqW (Word.range r (iteW p (num 0) (num 1))) (num 0)
abbrev yes (v : Args n) (p : Word n) := p.eval v ≠ []
@[simp] theorem yes_and (v : Args n) (p q : Word n) :
    yes v (andW p q) ↔ yes v p ∧ yes v q := by
  by_cases h : p.eval v = [] <;> simp [yes,andW,iteW,Word.eval,ones,h]
@[simp] theorem yes_imp (v : Args n) (p q : Word n) :
    yes v (impW p q) ↔ (yes v p → yes v q) := by
  by_cases h : p.eval v = [] <;> simp [yes,impW,iteW,Word.eval,ones,h]
@[simp] theorem yes_eq (v : Args n) (p q : Word n) :
    yes v (eqW p q) ↔ (p.eval v).length = (q.eval v).length := by
  simp [yes,eqW,Word.eval,ones]
@[simp] theorem yes_lt (v : Args n) (p q : Word n) :
    yes v (ltW p q) ↔ (p.eval v).length < (q.eval v).length := by
  simp [yes,truth]
theorem yes_all (v : Args n) (r : Word n) (p : Word (n+1)) {m : Nat}
    (h : (r.eval v).length = m) :
    yes v (allW r p) ↔ ∀ i : Fin m, yes (cons (ones i.val) v) p := by
  simp only [allW,yes_eq,eval_range,h]
  have zero : (Word.eval v (num 0)).length = 0 := rfl
  rw [zero,List.length_eq_zero_iff,List.flatMap_eq_nil_iff]
  simp only [List.mem_range,Fin.forall_iff]
  simp [iteW,Word.eval,yes,ones]
def tab : {k : Nat} → Word n → (Fin k → Word n) → Word n
  | 0, _, _ => num 0
  | k+1, p, f => Word.test p (num k) (f (Fin.last k))
      (tab p (fun j : Fin k => f j.castSucc))
theorem eval_tab {k : Nat} (p : Word n) (f : Fin k → Word n) (v : Args n)
    (i : Fin k) (h : (p.eval v).length = i.val) :
    (tab p f).eval v = (f i).eval v := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [tab,Word.eval]
    have t : ((num k : Word n).eval v).length = k := List.length_replicate ..
    rw [t,h]
    by_cases e : i.val = k
    · rw [if_pos e,show i = Fin.last k from Fin.ext e]
    · rw [if_neg e]
      exact ih _ ⟨i.val,by omega⟩ h
theorem flat_fin {m : Nat} (f : Nat → Bits) (g : Fin m → Bits)
    (agree : ∀ i : Fin m, f i.val = g i) :
    (List.range m).flatMap f = (List.ofFn g).flatten := by
  have h : List.range m = List.ofFn (fun i : Fin m => i.val) := by
    simp [List.ofFn_eq_map]
  rw [h,List.flatMap_def,List.map_ofFn]
  exact congrArg (fun u : Fin m → Bits => (List.ofFn u).flatten) (funext agree)
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word
open OMA.S_b2_clopen_01104
open DiceReduction.Cook.Complexity (Bits)
def decideW (p : Word 1) (s : Bits) : Bool := decide (p.eval (fun _ => s) ≠ [])
theorem decideW_iff (p : Word 1) (s : Bits) :
    decideW p s = true ↔ yes (fun _ => s) p := decide_eq_true_iff
theorem time (p : Word 1) (pred : ∀ {f : List Bool → Bool} (p : Word 1), (∀ x, p.eval (fun _ => x) = [f x]) → PolyTimeBool f) :
    PolyTimeBool (decideW p) := by
  let r := iteW p (.bits [true]) (.bits [false])
  apply pred r
  intro s
  by_cases h : p.eval (fun _ => s) = [] <;>
    simp [r,iteW,Word.eval,decideW,h]
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open OMA.S_b2_clopen_01104 CycleRoute CycleRotationBridge Witness
variable {n a b : Nat} {v : Args n} {p : Word n} {t : List Nat}
def height (p : Word n) := nth p (num 0)
def width (p : Word n) := nth p (num 1)
def area (p : Word n) := times (height p) (width p)
def fromW (p i : Word n) := nth p (i.app (num 2))
def digitW (p i : Word n) := modW (fromW p i) (num 6)
def dirW (p i : Word n) := modW (divW (fromW p i) (num 6)) (num 4)
def visitW (p i : Word n) := modW (divW (fromW p i) (num 24)) (area p)
def nextW (p i : Word n) := modW (i.app (num 1)) (area p)
def labW (p i : Word n) := digitW p (visitW p i)
def Reads (v : Args n) (p : Word n) (a b : Nat) (t : List Nat) :=
  p.eval v = Witness.pack (a::b::t)
theorem Reads.wk (h : Reads v p a b t) (u : Bits) :
    Reads (cons u v) p.wk a b t := by
  unfold Reads
  rw [eval_wk]
  exact h
@[simp] theorem num_len (v : Args n) (k : Nat) : ((num k).eval v).length = k :=
  List.length_replicate ..
@[simp] theorem add_len (v : Args n) (p q : Word n) :
    ((p.app q).eval v).length = (p.eval v).length + (q.eval v).length := List.length_append
@[simp] theorem z_len (v : Args n) (k : Nat) :
    (Word.eval (cons (ones k) v) z).length = k := List.length_replicate ..
theorem Reads.ht (h : Reads v p a b t) : ((height p).eval v).length = a := by
  rw [height,eval_nth _ _ (a::b::t) h,num_len,List.length_replicate]; rfl
theorem Reads.wd (h : Reads v p a b t) : ((width p).eval v).length = b := by
  rw [width,eval_nth _ _ (a::b::t) h,num_len,List.length_replicate]; rfl
theorem Reads.area_eq (h : Reads v p a b t) : ((area p).eval v).length = a*b := by
  rw [area,eval_times,List.length_replicate,h.ht,h.wd]
theorem Reads.field (h : Reads v p a b t) (u : Word n) :
    ((fromW p u).eval v).length = Witness.get t (u.eval v).length := by
  rw [fromW,eval_nth _ _ (a::b::t) h,List.length_replicate,add_len,num_len]; rfl
theorem Reads.digit_eq (h : Reads v p a b t) (u : Word n) (c : Cell a b)
    (e : (u.eval v).length = (finProdFinEquiv c).val) :
    ((digitW p u).eval v).length = (digit t c).val := by
  rw [digitW,eval_modW,List.length_replicate,h.field,num_len,e]; rfl
theorem Reads.vis (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((visitW p u).eval v).length = (finProdFinEquiv (visit t i)).val := by
  rw [visitW,eval_modW,List.length_replicate,eval_divW,List.length_replicate,h.field,
    num_len,e,h.area_eq,visit,Equiv.apply_symm_apply]
theorem Reads.lab (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((labW p u).eval v).length = (digit t (visit t i)).val :=
  h.digit_eq _ _ (h.vis u i e)
theorem Reads.next_eq (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((nextW p u).eval v).length = (nxt i).val := by
  rw [nextW,eval_modW,List.length_replicate,add_len,e,num_len,h.area_eq]; rfl
def direction (t : List Nat) (i : Nat) : Fin 4 :=
  ⟨Witness.get t i / 6 % 4,by omega⟩
theorem Reads.dir (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((dirW p u).eval v).length = (direction t i.val).val := by
  rw [dirW,eval_modW,List.length_replicate,eval_divW,List.length_replicate,h.field,
    num_len,e,num_len]; rfl
def injectiveW (p : Word n) := allW (area p) (allW (area p.wk)
  (impW (eqW (visitW p.wk.wk z.wk) (visitW p.wk.wk z)) (eqW z.wk z)))
theorem Reads.injective (h : Reads v p a b t) :
    yes v (injectiveW p) ↔ Function.Injective (visit t : Fin (a*b) → Cell a b) := by
  rw [injectiveW,yes_all _ _ _ h.area_eq]
  unfold Function.Injective
  apply forall_congr'
  intro i
  have hi := h.wk (ones i.val)
  rw [yes_all _ _ _ hi.area_eq]
  apply forall_congr'
  intro j
  have hj := hi.wk (ones j.val)
  have u : (Word.eval (cons (ones j.val) (cons (ones i.val) v)) z.wk).length = i.val := by
    rw [eval_wk,z_len]
  rw [yes_imp,yes_eq,yes_eq,hj.vis _ i u,hj.vis _ j (z_len _ _),u,z_len]
  simp only [Fin.val_inj,Equiv.apply_eq_iff_eq]
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open OMA.S_b2_clopen_01104 CycleRoute CycleRotationBridge Witness
variable {n a b : Nat} {v : Args n} {p : Word n} {t : List Nat}
def rowW (p u : Word n) := divW (visitW p u) (width p)
def colW (p u : Word n) := modW (visitW p u) (width p)
theorem Reads.row (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((rowW p u).eval v).length = (visit t i).1.val := by
  rw [rowW,eval_divW,List.length_replicate,h.vis _ i e,h.wd,visit,Equiv.apply_symm_apply]
  rfl
theorem Reads.col (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((colW p u).eval v).length = (visit t i).2.val := by
  rw [colW,eval_modW,List.length_replicate,h.vis _ i e,h.wd,visit,Equiv.apply_symm_apply]
  rfl
def shiftW (r c s d : Word n) : Dir → Word n
  | .N => andW (eqW r (s.app (num 1))) (eqW c d)
  | .S => andW (eqW (r.app (num 1)) s) (eqW c d)
  | .E => andW (eqW r s) (eqW (c.app (num 1)) d)
  | .W => andW (eqW r s) (eqW c (d.app (num 1)))
def adjW (p u : Word n) :=
  tab (dirW p u) (fun j : Fin 4 => shiftW (rowW p u) (colW p u)
    (rowW p (nextW p u)) (colW p (nextW p u)) (turn j))
theorem Reads.adj (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    yes v (adjW p u) ↔ Adjacent (visit t i) (visit t (nxt i)) (move t i) := by
  have en := h.next_eq u i e
  unfold adjW yes
  rw [eval_tab _ _ _ _ (h.dir u i e)]
  change yes v (shiftW _ _ _ _ (move t i)) ↔ _
  cases move t i <;> simp only [shiftW,yes_and,yes_eq,num_len,add_len,
    h.row _ _ e,h.col _ _ e,h.row _ _ en,h.col _ _ en,Adjacent,stepCell,Prod.mk.injEq] <;> omega
def poseW (x y d : Word n) (back : Bool) :=
  tab x (fun i : Fin 6 => tab y (fun j : Fin 6 => tab d (fun k : Fin 4 =>
    num (if back then code j i (CycleRoute.rev (turn k)) else code i j (turn k)))))
theorem eval_poseW (x y d : Word n) (v : Args n) (back : Bool)
    (i j : Fin 6) (k : Fin 4)
    (hx : (x.eval v).length = i.val) (hy : (y.eval v).length = j.val)
    (hd : (d.eval v).length = k.val) :
    ((poseW x y d back).eval v).length =
      if back then code j i (CycleRoute.rev (turn k)) else code i j (turn k) := by
  rw [poseW,eval_tab _ _ _ i hx,eval_tab _ _ _ j hy,eval_tab _ _ _ k hd,num_len]
def atEdge (p u : Word n) (back : Bool) :=
  poseW (labW p u) (labW p (nextW p u)) (dirW p u) back
abbrev labels {a b : Nat} (t : List Nat) : Fin (a*b) → Fin 6 :=
  digit t ∘ (visit t : Fin (a*b) → Cell a b)
theorem Reads.fwd (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((atEdge p u false).eval v).length = code (labels t i) (labels t (nxt i)) (move t i) :=
  eval_poseW _ _ _ _ false _ _ _ (h.lab u i e)
    (h.lab _ _ (h.next_eq u i e)) (h.dir _ _ e)
theorem Reads.back (h : Reads v p a b t) (u : Word n) (i : Fin (a*b))
    (e : (u.eval v).length = i.val) :
    ((atEdge p u true).eval v).length =
      code (labels t (nxt i)) (labels t i) (CycleRoute.rev (move t i)) :=
  eval_poseW _ _ _ _ true _ _ _ (h.lab u i e)
    (h.lab _ _ (h.next_eq u i e)) (h.dir _ _ e)
def goodW (p u : Word n) :=
  andW (ltW (atEdge p u false) (num 4))
    (impW (ltW (u.app (num 1)) (area p))
      (eqW (atEdge p u true) (atEdge p (nextW p u) false)))
theorem Reads.good (h : Reads v p a b t) :
    yes v (allW (area p) (goodW p.wk z)) ↔ goodEdges (labels (a:=a) (b:=b) t) (move t) := by
  rw [yes_all _ _ _ h.area_eq]
  apply forall_congr'
  intro i
  have hi := h.wk (ones i.val)
  have e := z_len v i.val
  rw [goodW,yes_and,yes_lt,yes_imp,yes_lt,yes_eq,hi.fwd z i e,num_len,add_len,e,num_len,
    hi.area_eq,hi.back z i e,hi.fwd _ _ (hi.next_eq z i e)]
def tourW (p : Word n) := andW (ltW (num 1) (area p)) (andW (injectiveW p)
  (andW (allW (area p) (adjW p.wk z)) (allW (area p) (goodW p.wk z))))
theorem Reads.tour (h : Reads v p a b t) :
    yes v (tourW p) ↔ 2 ≤ a*b ∧ Function.Injective (visit t : Fin (a*b) → Cell a b) ∧
      (∀ i : Fin (a*b), Adjacent (visit t i) (visit t (nxt i)) (move t i)) ∧
      goodEdges (labels (a:=a) (b:=b) t) (move t) := by
  rw [tourW,yes_and,yes_lt,num_len,h.area_eq,yes_and,h.injective,yes_and,h.good,
    yes_all _ _ _ h.area_eq]
  have z (i : Fin (a*b)) := (h.wk (ones i.val)).adj z i (z_len v _)
  simp only [z]
  rfl
end CheckWord
end
section
namespace CheckWord
open OMA.S_b2_clopen_01104
private def keep (d : Nat) := ∀ j : Nat, ¬(j+j+3) ∣ d
private theorem firstPlace : keep 1 := by
  intro j h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega
private theorem doublePlace (d : Nat) : keep (2*d) ↔ keep d := by
  constructor
  · intro h j hj
    exact h j (dvd_mul_of_dvd_right hj 2)
  · intro h j hj
    have co : (j+j+3).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    exact h j (co.dvd_of_dvd_mul_left hj)
private def digitPair (b : Bool) : List Bool := [true, b]
open scoped Classical in
private noncomputable def emit (m d : Nat) : List Bool :=
  if keep d then digitPair (decide (m / d % 2 = 1)) else []
private theorem emitOdd (m d : Nat) : emit m (2*d+3) = [] := by
  have h : ¬ keep (2*d+3) := fun g => g d (by rw [two_mul])
  simp [emit, h]
private theorem emitDouble (m d : Nat) : emit m (2*d) = emit (m/2) d := by
  by_cases h : keep d
  · simp only [emit, if_pos h, if_pos ((doublePlace d).mpr h), Nat.div_div_eq_div_mul]
  · simp only [emit, if_neg h, if_neg (mt (doublePlace d).mp h)]
private noncomputable def sweep (m r : Nat) :=
  (List.range r).flatMap (fun i => emit m (i+1))
private theorem sweepSucc (m r : Nat) :
    sweep m (r+1) = sweep m r ++ emit m (r+1) := by
  simp [sweep, List.range_succ]
private theorem sweepOdd (m r : Nat) :
    sweep m (2*r+1) = digitPair (decide (m%2 = 1)) ++ sweep (m/2) r := by
  induction r with
  | zero => simp [sweep, emit, firstPlace]
  | succ r ih =>
    rw [show 2*(r+1)+1=2*r+1+1+1 by omega, sweepSucc, sweepSucc, ih]
    rw [show 2*r+1+1+1=2*r+3 by omega, emitOdd, List.append_nil,
      show 2*r+1+1=2*(r+1) by omega, emitDouble, sweepSucc (m/2), List.append_assoc]
private theorem sweepExact (m : Nat) : sweep m m = m.bits.flatMap digitPair := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      rfl
    have half := ih (m/2) (by omega)
    let r := m / 2
    have odd := sweepOdd m r
    change sweep (m/2) r = _ at half
    rw [half] at odd
    by_cases h : m%2=1
    · have hm : m = 2*r+1 := by dsimp [r]; omega
      have hb : m.bits = true :: r.bits := by
        exact (congrArg Nat.bits hm).trans (Nat.bit1_bits r)
      rw [← hm] at odd
      rw [odd,hb,List.flatMap_cons]
      simp [r, h]
    · have hm : m = 2*r := by dsimp [r]; omega
      have hr : r ≠ 0 := by omega
      have hb : m.bits = false :: r.bits :=
        (congrArg Nat.bits hm).trans (Nat.bit0_bits r hr)
      have no : emit m (m+1) = [] := by
        rw [show m+1=2*(r-1)+3 by omega, emitOdd]
      rw [← hm,sweepSucc,no,List.append_nil] at odd
      rw [odd,hb,List.flatMap_cons]
      simp [r,h]
open DiceReduction.FormulaLayoutBit Word Query
variable {n : Nat}
private def divisors (p : Word n) :=
  Word.range p (Word.test (modW p.wk ((z.app z).app (num 3))) (num 0) (num 1) (num 0))
private theorem divisorsEq (p : Word n) (v : Args n) (hp : 0 < (p.eval v).length) :
    (divisors p).eval v = [] ↔ keep (p.eval v).length := by
  simp only [divisors, eval_range, List.flatMap_eq_nil_iff, List.mem_range,
    Word.eval, eval_modW, eval_wk, cons_head, List.length_append, ones, List.length_replicate]
  change (∀ j < (p.eval v).length,
    (if (p.eval v).length % (j+j+3) = 0 then [true] else []) = ([] : List Bool)) ↔ _
  constructor
  · intro h j hj
    have small := Nat.le_of_dvd hp hj
    have fail := h j (by omega)
    rw [if_pos (Nat.mod_eq_zero_of_dvd hj)] at fail
    contradiction
  · intro h j _
    exact if_neg (fun e => h j (Nat.dvd_of_mod_eq_zero e))
private def atPlace (p d : Word n) :=
  Word.test (divisors d) (num 0)
    (Word.test (modW (divW p d) (num 2)) (num 1)
      (.bits [true,true]) (.bits [true,false])) (num 0)
private theorem atPlaceEq (p d : Word n) (v : Args n) (hd : 0 < (d.eval v).length) :
    (atPlace p d).eval v = emit (p.eval v).length (d.eval v).length := by
  classical
  simp only [atPlace,Word.eval,eval_modW,eval_divW,ones,List.length_replicate]
  change (if ((divisors d).eval v).length = 0 then
    (if (p.eval v).length / (d.eval v).length % 2 = 1 then [true,true] else [true,false]) else []) = _
  rw [if_congr (List.length_eq_zero_iff.trans (divisorsEq d v hd)) rfl rfl]
  unfold emit
  split_ifs <;> simp_all [digitPair]
def binary (p : Word n) : Word n :=
  (Word.range p (atPlace p.wk (z.app (num 1)))).app (.bits [false,false])
@[simp] theorem eval_binary (p : Word n) (v : Args n) :
    (binary p).eval v = encNat (p.eval v).length := by
  have step (i : Nat) :
      (atPlace p.wk (z.app (num 1))).eval (cons (ones i) v) = emit (p.eval v).length (i+1) := by
    rw [atPlaceEq _ _ _ (by simp [Word.eval,ones])]
    simp only [eval_wk, Word.eval, cons_head, List.length_append, ones, List.length_replicate]
  rw [binary,Word.eval, eval_range]
  simp only [step]
  exact congrArg (fun bs => bs ++ [false,false]) (sweepExact _)
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open OMA.S_b2_clopen_01104
variable {n a b : Nat} {v : Args n} {p : Word n} {t : List Nat}
def boardW (p : Word n) :=
  ((binary (height p)).app (binary (width p))).app
    (Word.range (area p) (binary (digitW p.wk z)))
theorem Reads.board (h : Reads v p a b t) :
    (boardW p).eval v = encBoard a b (Witness.digit t) := by
  rw [boardW,Word.eval,Word.eval,eval_binary,eval_binary,h.ht,h.wd,eval_range,h.area_eq,encBoard]
  apply congrArg (fun xs => encNat a ++ encNat b ++ xs)
  let fields := fun i : Fin (a*b) => encNat (Witness.digit t (finProdFinEquiv.symm i)).val
  refine (flat_fin _ fields ?_).trans ?_
  · intro i
    dsimp only [fields]
    rw [eval_binary,(h.wk (ones i.val)).digit_eq z (finProdFinEquiv.symm i)
      (by rw [z_len,Equiv.apply_symm_apply])]
  · rw [List.ofFn_mul,List.flatten_flatten,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext r
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext c
    trans fields (finProdFinEquiv (r,c))
    · apply congrArg fields
      apply Fin.ext
      change r.val*b+c.val = c.val+b*r.val
      rw [Nat.mul_comm,Nat.add_comm]
    · simp only [fields,Equiv.symm_apply_apply]
end CheckWord
end
section
namespace PairWord
open DiceReduction DiceReduction.FormulaLayoutBit DiceReduction.FormulaLayoutBit.Word
open DiceReduction.Cook.Complexity (Bits)
open OMA.S_b2_clopen_01104 (encodePair)
open Query (ones)
variable {n : Nat}
@[local simp] private theorem head_cons (x : Bits) (v : Args n) : cons x v 0 = x := rfl
def skip (p i : Word n) := (takeW p.rev (CheckWord.subW p i)).rev
@[simp] theorem eval_skip (p i : Word n) (v : Args n) :
    (skip p i).eval v = (p.eval v).drop (i.eval v).length := by
  rw [skip,eval,eval_takeW,CheckWord.eval_subW,eval,List.length_replicate,←List.reverse_drop,List.reverse_reverse]
def atIndex (p i : Word n) := takeW (skip p i) (num 1)
@[simp] theorem eval_atIndex (p i : Word n) (v : Args n) :
    (atIndex p i).eval v = ((p.eval v)[(i.eval v).length]?).toList := by
  rw [atIndex,eval_takeW,eval_skip,CheckWord.num_len,List.take_one,List.head?_drop]
private def stride (s : Bits) (k n : Nat) : Bits :=
  (List.range n).flatMap fun i => (s[i+i+k]?).toList
private theorem stride_step (a b : Bool) (s : Bits) (k n : Nat) :
    stride (a::b::s) k (n+1) =
      ((a::b::s)[k]?).toList ++ stride s k n := by
  unfold stride
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  have idx (i : Nat) : i.succ + i.succ + k = i+i+k+1+1 := by omega
  simp only [Nat.zero_add,idx,List.getElem?_cons_succ]
def column (p : Word n) (k : Nat) : Word n :=
  Word.range p (atIndex p.wk ((z.app z).app (num k)))
private theorem eval_column (p : Word n) (v : Args n) (k : Nat) :
    (column p k).eval v = stride (p.eval v) k (p.eval v).length := by
  simp only [column,eval_range,eval_atIndex,eval_wk,eval,head_cons,
    List.length_append,List.length_replicate,stride]
theorem closedFields (s : Bits) : ∃ a xs, s ++ [false] = Witness.pack (a :: xs) := by
  induction s with
  | nil => exact ⟨0,[],rfl⟩
  | cons b s ih =>
    obtain ⟨a,xs,h⟩ := ih
    cases b
    · exact ⟨0,a::xs,congrArg (false :: ·) h⟩
    · exact ⟨a+1,xs,congrArg (true :: ·) h⟩
private theorem splitPair (x w : Bits) (r : Nat) (h : x.length < r) :
    ∃ xs, stride (encodePair x w) 0 r ++ [false] = Witness.pack (x.length::xs) ∧
      (stride (encodePair x w) 1 r).take x.length = x := by
  induction x generalizing r with
  | nil =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨a,xs,hx⟩ := closedFields (stride w 0 r)
      refine ⟨a::xs,?_,rfl⟩
      change stride (false::false::w) 0 (r+1) ++ [false] = _
      rw [stride_step]
      exact congrArg (false :: ·) hx
  | cons b x ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨xs,hm,ht⟩ := ih r (by simpa using h)
      refine ⟨xs,?_,?_⟩
      · change stride (true::b::encodePair x w) 0 (r+1) ++ [false] = _
        rw [stride_step]
        exact congrArg (true :: ·) hm
      · change (stride (true::b::encodePair x w) 1 (r+1)).take (x.length+1) = b::x
        rw [stride_step]
        exact congrArg (b :: ·) ht
private theorem prefixLen (x : Bits) :
    (x.flatMap (fun b => [true,b]) ++ [false,false]).length = x.length+x.length+2 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons]
    omega
def first (p : Word n) := takeW (column p 1) (nth ((column p 0).app endBit) (num 0))
theorem eval_first {p : Word n} {v : Args n} {x w : Bits} (h : p.eval v = encodePair x w) :
    (first p).eval v = x := by
  obtain ⟨xs,ha,hb⟩ := splitPair x w _ (show x.length < (encodePair x w).length by
    rw [encodePair,List.length_append,prefixLen]; omega)
  have e : ((column p 0).app endBit).eval v = Witness.pack (x.length::xs) := by
    rw [eval,eval_column,h]; exact ha
  rw [first,eval_takeW,eval_nth _ _ _ e,List.length_replicate,eval_column,h]
  exact hb
def rawSecond (p : Word n) : Word n := skip p (((first p).app (first p)).app (num 2))
def second (p : Word n) : Word n := (rawSecond p).app endBit
theorem eval_rawSecond {p : Word n} {v : Args n} {x w : Bits} (h : p.eval v = encodePair x w) :
    (rawSecond p).eval v = w := by
  simp only [rawSecond,eval_skip,eval,List.length_append,List.length_replicate,eval_first h,h]
  rw [← prefixLen x]
  exact List.drop_left
theorem eval_second {p : Word n} {v : Args n} {x w : Bits} (h : p.eval v = encodePair x w) :
    (second p).eval v = w ++ [false] := by
  simp only [second,endBit,eval,eval_rawSecond h]
def differences (a b : Word n) : Word n :=
  Word.range a (.test (zeros (atIndex a.wk z)) (zeros (atIndex b.wk z)) (num 0) (num 1))
def eqBits (a b : Word n) : Word n :=
  .test a b (.test (differences a b) (num 0) (num 1) (num 0)) (num 0)
private theorem same {a b : Word n} {v : Args n}
    (h : (a.eval v).length = (b.eval v).length) :
    (differences a b).eval v = [] ↔ a.eval v = b.eval v := by
  simp only [differences,eval_range,eval,eval_zeros,eval_atIndex,eval_wk,
    head_cons,List.length_replicate,List.flatMap_eq_nil_iff,List.mem_range]
  constructor
  · intro hd
    refine List.ext_getElem h (fun i ha hb => ?_)
    have e := hd i ha
    rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] at e
    cases h₁ : (a.eval v)[i] <;> cases h₂ : (b.eval v)[i] <;> simp [h₁,h₂,ones] at e ⊢
  · intro e i _
    simp [e,ones]
@[simp] theorem eval_eqBits (a b : Word n) (v : Args n) :
    (eqBits a b).eval v = Word.truth (a.eval v = b.eval v) := by
  by_cases h : (a.eval v).length = (b.eval v).length
  · simp only [eqBits,eval,h,if_true,List.length_replicate,List.length_eq_zero_iff,
      same h,Word.truth]
    rfl
  · have ne : a.eval v ≠ b.eval v := fun e => h (congrArg List.length e)
    simp [eqBits,eval,h,Word.truth,ne,ones]
end PairWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word Query
open OMA.S_b2_clopen_01104 CycleRoute Witness
open PairWord (first second)
variable {n a b : Nat} {v : Args n} {p : Word n} {t : List Nat} {x w : Bits}
def check (x p : Word n) := andW (PairWord.eqBits x (boardW p)) (tourW p)
theorem Reads.check_iff (h : Reads v p a b t) (u : Word n) :
    yes v (check u p) ↔ Valid (u.eval v) a b t := by
  have e : yes v (PairWord.eqBits u (boardW p)) ↔
      u.eval v = encBoard a b (digit t) := by
    unfold yes
    rw [PairWord.eval_eqBits,h.board]
    simp [truth]
  rw [check,yes_and,e,h.tour]
  rfl
def validator (p : Word n) := check (first p) (second p)
theorem validator_fields (h : p.eval v = encodePair x w) :
    yes v (validator p) ↔ ∃ a b t, w ++ [false] = Witness.pack (a::b::t) ∧ Valid x a b t := by
  constructor
  · intro ok
    obtain ⟨a,xs,hx⟩ := PairWord.closedFields w
    have eq := (PairWord.eval_second h).trans hx
    cases xs with
    | nil =>
      have low : ((width (second p)).eval v).length = 0 := by
        rw [width,eval_nth _ _ _ eq,num_len,List.length_replicate]
        rfl
      have too : 1 < ((area (second p)).eval v).length := by
        rw [validator,check,yes_and,tourW,yes_and,yes_lt,num_len] at ok
        exact ok.2.1
      rw [area,eval_times,List.length_replicate,low,Nat.mul_zero] at too
      omega
    | cons b t =>
      have read : Reads v (second p) a b t := eq
      rw [validator,read.check_iff,PairWord.eval_first h] at ok
      exact ⟨a,b,t,hx,ok⟩
  · rintro ⟨a,b,t,e,hv⟩
    have read : Reads v (second p) a b t := (PairWord.eval_second h).trans e
    rw [validator,read.check_iff,PairWord.eval_first h]
    exact hv
end CheckWord
end
section
namespace CheckWord
open DiceReduction.FormulaLayoutBit Word
open OMA.S_b2_clopen_01104
def program : Word 1 := validator (.arg 0)
theorem membership (pred : ∀ {f : List Bool → Bool} (p : Word 1), (∀ x, p.eval (fun _ => x) = [f x]) → PolyTimeBool f) : InNP RollCycleLang := by
  apply board_verifier (decideW program) (time program pred)
  intro x w
  rw [decideW_iff]
  exact validator_fields (p:=(.arg 0 : Word 1)) (v:=fun _ => encodePair x w)
    (x:=x) (w:=w) rfl
end CheckWord
end
end

section
/- Prefix-freeness of the official board encoding. SPDX-License-Identifier: Apache-2.0 -/
namespace Direct
namespace BoardRead
open OMA.S_b2_clopen_01104
def field (bits : List Bool) : List Bool :=
  bits.flatMap (fun bit => [true, bit]) ++ [false,false]
theorem unique_field {u v x y : List Bool} (e : field u ++ x = field v ++ y) :
    u = v ∧ x = y := by
  induction u generalizing v with
  | nil => cases v <;> simp [field] at e ⊢; exact e
  | cons b u ih =>
    cases v with
    | nil => simp [field] at e
    | cons c v =>
      change true :: b :: (field u ++ x) = true :: c :: (field v ++ y) at e
      obtain ⟨_,h⟩ := List.cons.inj e
      obtain ⟨rfl,h2⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := ih h2
      exact ⟨rfl,rfl⟩
theorem from_bits (n : Nat) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit _ _ hn, List.foldr_cons, ih]
def PrefixCode {α : Type} (encode : α → List Bool) : Prop :=
  ∀ {a b x y}, encode a ++ x = encode b ++ y → a = b ∧ x = y
theorem nat_code : PrefixCode encNat := by
  intro a b x y h
  obtain ⟨e,hxy⟩ := unique_field (u := a.bits) (v := b.bits) h
  refine ⟨?_,hxy⟩
  exact (from_bits a).symm.trans ((congrArg (fun z => z.foldr Nat.bit 0) e).trans (from_bits b))
theorem digit_code : PrefixCode (fun d : Fin 6 => encNat d.val) := by
  intro a b x y e
  obtain ⟨h,r⟩ := nat_code e
  exact ⟨Fin.ext h,r⟩
def vector {α : Type} (enc : α → List Bool) {m : Nat} (v : Fin m → α) :=
  (List.ofFn fun i => enc (v i)).flatten
theorem vec_code {α : Type} {enc : α → List Bool} (h : PrefixCode enc) (m : Nat) :
    PrefixCode (vector enc (m := m)) := by
  induction m with
  | zero =>
    intro f g x y e
    exact ⟨funext fun i => Fin.elim0 i, by simpa [vector] using e⟩
  | succ n ih =>
    intro f g x y e
    simp only [vector, List.ofFn_succ, List.flatten_cons, List.append_assoc] at e
    obtain ⟨e0,e1⟩ := h e
    obtain ⟨et,exy⟩ := ih (a := fun i => f i.succ) (b := fun i => g i.succ) e1
    refine ⟨funext ?_,exy⟩
    intro i
    exact Fin.cases e0 (fun j => congrFun et j) i
end BoardRead
open BoardRead OMA.S_b2_clopen_01104
theorem readBoard {a b : Nat} (L : Fin a × Fin b → Fin 6) :
    RollCycleLang (encBoard a b L) ↔ HasRollCycle a b L := by
  constructor
  · rintro ⟨c,d,K,e,w⟩
    simp only [encBoard, List.append_assoc] at e
    obtain ⟨rfl,e⟩ := nat_code e
    obtain ⟨rfl,e⟩ := nat_code e
    have eq := (vec_code (vec_code digit_code b) a (a := fun i j => L (i,j)) (b := fun i j => K (i,j))
        (x := []) (y := []) (by rw [List.append_nil,List.append_nil]; exact e)).1
    have hk : L = K := funext fun z => congrFun (congrFun eq z.1) z.2
    exact hk.symm ▸ w
  · exact fun w => ⟨a,b,L,rfl,w⟩
end Direct
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
abbrev B := List Bool
structure Env (X:Type) where
 n : ℕ
 args : X → Word.Args n
def W {X} (g:Env X) (s:X → B) := ∃ e:Word g.n, ∀ x,e.eval (g.args x)=s x
def N {X} (g:Env X) (s:X → ℕ) := ∃ f,W g f ∧ ∀x,(f x).length=s x
def P {X} (g:Env X) (s:X → Prop) := N g fun x=>by classical exact if s x then 1 else 0
def Pull {X Y} (g:Env X) (h:Env Y) (a:Y→X) := ∀ {s},W g s → W h fun y=>s (a y)
def more {X} (g:Env X) : Env (X×ℕ) := ⟨g.n+1,fun y=>Word.cons (ones y.2) (g.args y.1)⟩
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}
theorem refl (g:Env X) : Pull g g id := fun h=>h
theorem Pull.comp (u:Pull g h a) (v:Pull h j b) : Pull g j (fun z=>a (b z)) := fun h=>v (u h)
theorem extP (g:Env X) : Pull g (more g) Prod.fst := by
 rintro s ⟨e,he⟩
 exact ⟨e.wk,fun y=> (Word.eval_wk ..).trans (he y.1)⟩
theorem W.at' (u:W g s) (v:Pull g h a) : W h (fun y=>s (a y)) := v u
theorem N.at' (u:N g m) (v:Pull g h a) : N h (fun y=>m (a y)) := by
 obtain ⟨_,l,r⟩:=u
 exact ⟨_,v l,fun y=>r (a y)⟩
theorem P.at' (u:P g p) (v:Pull g h a) : P h (fun y=>p (a y)) := N.at' u v
theorem idx (g:Env X) : N (more g) Prod.snd :=
 ⟨fun y=>ones y.2,⟨Word.z,fun _=>rfl⟩,fun _=>List.length_replicate⟩
theorem W.eq (u:W g s) (v:∀x,s x=t x) : W g t := funext v ▸ u
theorem N.eq (u:N g m) (v:∀x,m x=n x) : N g n := funext v ▸ u
theorem P.iff (u:P g p) (v:∀x,p x↔q x) : P g q := (funext fun x=>propext (v x)) ▸ u
theorem wc (s:B) : W g (fun _=>s) := ⟨.bits s,fun _=>rfl⟩
theorem nc (k:ℕ) : N g (fun _=>k) := ⟨_,wc (ones k),fun _=>List.length_replicate⟩
theorem W.len (u:W g s) : N g (fun x=>(s x).length) := ⟨_,u,fun _=>rfl⟩
theorem W.app (u:W g s) (v:W g t) : W g (fun x=>s x++t x) := by
 obtain ⟨e,he⟩:=u;obtain ⟨f,hf⟩:=v
 exact ⟨.app e f,fun x=>by simp only [Word.eval,he,hf]⟩
theorem W.rev (u:W g s) : W g (fun x=>(s x).reverse) := by
 obtain ⟨e,he⟩:=u
 exact ⟨.rev e,fun x=>by simp only [Word.eval,he]⟩
theorem N.add (u:N g m) (v:N g n) : N g (fun x=>m x+n x) := by
 obtain ⟨_,u,r⟩:=u;obtain ⟨_,v,l⟩:=v
 exact ⟨_,u.app v,fun _=>by simp only [List.length_append,r,l]⟩
theorem condW (u:N g m) (v:N g n) (r:W g s) (l:W g t) :
 W g (fun x=>if m x=n x then s x else t x) := by
 obtain ⟨_,⟨e,he⟩,r'⟩:=u;obtain ⟨_,⟨f,hf⟩,l'⟩:=v
 obtain ⟨i,hi⟩:=r;obtain ⟨j,hj⟩:=l
 exact ⟨.test e f i j,fun x=>by simp only [Word.eval,he,hf,r',l',hi,hj]⟩
open Classical in
theorem P.ite (u:P g p) [∀x,Decidable (p x)] (v:W g s) (r:W g t) :
 W g (fun x=>if p x then s x else t x) :=
 (condW u (nc 1) v r).eq fun x=>by by_cases a:p x <;> simp [a]
theorem P.num (u:P g p) [∀x,Decidable (p x)] (v:N g m) (r:N g n) :
 N g (fun x=>if p x then m x else n x) := by
 obtain ⟨_,v,hv⟩:=v;obtain ⟨_,r,hr⟩:=r
 exact ⟨_,u.ite v r,fun x=>by by_cases a:p x <;> simp [a,hv,hr]⟩
theorem N.same (u:N g m) (v:N g n) : P g (fun x=>m x=n x) := by
 exact ⟨_,condW u v (wc [true]) (wc []),fun x=>by by_cases a:m x=n x <;> simp [a]⟩
theorem P.not (u:P g p) : P g (fun x=>¬p x) := by
 classical
 exact (u.num (nc 0) (nc 1)).eq fun x=>by by_cases e:p x <;> simp [e]
theorem P.and (u:P g p) (v:P g q) : P g (fun x=>p x ∧ q x) := by
 classical
 exact (u.num v (nc 0)).eq fun x=>by by_cases e:p x <;> simp [e]
theorem W.each (u:W g s) {F:X→ℕ→Bool→B}
 (v:∀b,W (more g) (fun y=>F y.1 y.2 b)) : W g (fun x=>enumerate 0 (F x) (s x)) := by
 obtain ⟨e,he⟩:=u;obtain ⟨z,hz⟩:=v false;obtain ⟨o,ho⟩:=v true
 refine ⟨.each e z o,fun x=>?_⟩
 simp only [Word.eval,he]
 congr 1
 funext i d;cases d
 · exact hz (x,i)
 · exact ho (x,i)
theorem enum_eq (i:ℕ) (l:B) (f:ℕ→B) :
 enumerate i (fun j _=>f j) l=(List.range l.length).flatMap (fun j=>f (i+j)) := by
 induction l generalizing i with
 | nil => rfl
 | cons a l ih =>
   rw [enumerate,ih,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
   simp [Nat.add_assoc,Nat.add_comm 1]
theorem N.loop (u:N g m) {F:X→ℕ→B}
 (v:W (more g) (fun y=>F y.1 y.2)) : W g (fun x=>(List.range (m x)).flatMap (F x)) := by
 obtain ⟨_,l,r⟩:=u
 exact (l.each (F:=fun x i _=>F x i) (fun _=>v)).eq fun x=>by simp [enum_eq,r]
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open OMA.S_b2_clopen_01104
theorem N.size (u:N g m) : W g (fun x=>ones (m x)) := by
 obtain ⟨_,⟨e,h⟩,r⟩:=u
 exact ⟨Word.size e,fun x=>by rw [Word.eval_size,h,r]⟩
theorem N.enc (u:N g m) : W g (fun x=>encNat (m x)) := by
 obtain ⟨_,⟨e,h⟩,r⟩:=u
 exact ⟨CheckWord.binary e,fun x=>by rw [CheckWord.eval_binary,h,r]⟩
theorem N.mul (u:N g m) (v:N g n) : N g (fun x=>m x*n x) := by
 obtain ⟨_,⟨e,h⟩,r⟩:=u;obtain ⟨_,⟨i,l⟩,b⟩:=v
 exact ⟨_,⟨CheckWord.times e i,fun _=>rfl⟩,fun x=>by rw [CheckWord.eval_times,h,l,r,b,List.length_replicate]⟩
theorem N.sub (u:N g m) (v:N g n) : N g (fun x=>m x-n x) := by
 obtain ⟨_,⟨e,h⟩,r⟩:=u;obtain ⟨_,⟨i,l⟩,b⟩:=v
 exact ⟨_,⟨CheckWord.subW e i,fun _=>rfl⟩,fun x=>by rw [CheckWord.eval_subW,h,l,r,b,List.length_replicate]⟩
theorem N.mod (u:N g m) (v:N g n) : N g (fun x=>m x%n x) := by
 obtain ⟨_,⟨e,h⟩,r⟩:=u;obtain ⟨_,⟨i,l⟩,b⟩:=v
 exact ⟨_,⟨CheckWord.modW e i,fun _=>rfl⟩,fun x=>by rw [CheckWord.eval_modW,h,l,r,b,List.length_replicate]⟩
theorem N.le (u:N g m) (v:N g n) : P g (fun x=>m x≤n x) :=
 ((u.sub v).same (nc 0)).iff fun _=>Nat.sub_eq_zero_iff_le
theorem N.lt (u:N g m) (v:N g n) : P g (fun x=>m x < n x) :=
 (v.le u).not.iff fun _=>not_le
theorem N.pol (u:N g m) (p:Polynomial ℕ) : N g (fun x=>p.eval (m x)) := by
 induction p using Polynomial.induction_on with
 | C c => simpa using (nc (g:=g) c)
 | add p q a b => simpa using a.add b
 | monomial n c a => simpa [pow_succ,mul_assoc] using a.mul u
theorem W.nth {l:X→List ℕ} (u:W g (fun x=>Witness.pack (l x))) (v:N g n) :
 N g (fun x=>(l x)[n x]?.getD 0) := by
 obtain ⟨e,h⟩:=u;obtain ⟨_,⟨i,l⟩,b⟩:=v
 exact ⟨_,⟨Word.nth e i,fun _=>rfl⟩,fun x=>by rw [Word.eval_nth _ _ _ (h x),l,b,List.length_replicate]⟩
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

variable {A:Type}
theorem constMap (l:List A) {F:X→A→B} (v:∀a,W g (fun x=>F x a)) :
 W g (fun x=>l.flatMap (F x)) := by
 induction l with
 | nil => exact wc []
 | cons a l ih => exact (v a).app ih
theorem enumFlat (l:B) (i:ℕ) (f:Bool→B) :
 enumerate i (fun _=>f) l=l.flatMap f := by
 induction l generalizing i with
 | nil => rfl
 | cons a l ih => rw [enumerate,ih,List.flatMap_cons]
theorem W.flat (u:W g s) (f:Bool→B) : W g (fun x=>(s x).flatMap f) :=
 (u.each (F:=fun _ _=>f) (fun _=>wc _)).eq fun x=>enumFlat ..
theorem N.back (u:N g m) {F:X→ℕ→B} (v:W (more g) (fun y=>F y.1 y.2)) :
 W g (fun x=>(List.range (m x)).reverse.flatMap (F x)) := by
 apply (u.loop (F:=fun x i=>(F x i).reverse) v.rev).rev.eq
 intro x
 generalize List.range (m x)=l
 induction l with
 | nil => rfl
 | cons a l ih => simp [ih]
theorem W.many (u:W g s) (v:N g m) : W g (fun x=>(List.replicate (m x) (s x)).flatten) := by
 apply (v.loop (F:=fun x _=>s x) (extP g u)).eq
 intro x
 generalize m x=k
 induction k with
 | zero => rfl
 | succ k ih => rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
    List.replicate_succ',List.flatten_append,List.flatten_singleton]
theorem N.rep (u:N g m) {F:X→A→B} {l:X→A}
 (v:W g (fun x=>F x (l x))) :
 W g (fun x=>(List.replicate (m x) (l x)).flatMap (F x)) := by
 apply (v.many u).eq
 intro x
 generalize m x=k
 induction k with
 | zero => rfl
 | succ k ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ,List.flatMap_cons]
end Cost
end

section
namespace Cost
open Sweep
def Gate {X} (g:Env X) (f:X → ℕ → Op → B) :=
  ∀ ⦃Y⦄ ⦃h:Env Y⦄ ⦃a:Y→X⦄ ⦃i:Y→ℕ⦄, Pull g h a → N h i → ∀ op, W h (fun y=>f (a y) (i y) op)
variable {X Y:Type} {g:Env X} {h:Env Y} {a:Y→X} {f:X→ℕ→Op→B}
  {m n:X→ℕ} {s:X→B}
theorem Gate.at' (u:Gate g f) (v:Pull g h a) : Gate h (fun y=>f (a y)) :=
  fun {_} {_} {_} {_} l=>u (v.comp l)
theorem Gate.lift (u:Gate g f) (v:N g n) (p:Prog) :
    W g (fun x=>(liftP (n x) p).flatMap (fun o => f x o.1 o.2)) := by
  induction p with
  | nil => exact wc []
  | cons o p ih =>
    exact (u (refl _) (v.add (nc o.1)) o.2).app ih
theorem Gate.fixed (u:Gate g f) (p:Prog) :
    W g (fun x=>p.flatMap (fun o => f x o.1 o.2)) := by
  have e : liftP 0 p=p := by simp [liftP]
  exact (u.lift (nc 0) p).eq fun _=>by rw [e]
theorem Gate.frame (u:Gate g f) (v:N g n) (k:ℕ) (p e:Prog) :
    W g (fun x=>(Sweep.frame k p e (n x)).flatMap (fun o=>f x o.1 o.2)) := by
  simp only [frame_eq,List.flatMap_append,List.flatMap_assoc]
  exact (v.loop (F:=fun x i=>(liftP (i*k) p).flatMap (fun o => f x o.1 o.2))
    ((u.at' (extP g)).lift ((idx g).mul (nc k)) p)).app (u.lift (v.mul (nc k)) e)
theorem Gate.rounds (u:Gate g f) (v:N g n) (t:N g m) (d:Recipe) :
    W g (fun x=>(Sweep.rounds d.start d.pair d.stop d.r d.k (n x) (m x)).flatMap
      (fun o=>f x o.1 o.2)) := by
  simp only [Sweep.rounds,List.flatMap_assoc,List.flatMap_append]
  refine t.back ?_
  have z := u.at' (extP g)
  exact (z.fixed d.start).app (z.frame ((v.at' (extP g)).add ((idx g).mul (nc d.r))) d.k d.pair d.stop)
theorem Gate.many (u:Gate g f) (v:N g n) (p:Prog) :
    W g (fun x=>(manyProg p (n x)).flatMap (fun o=>f x o.1 o.2)) := by
  apply ((u.fixed p).many v).eq
  intro x
  unfold manyProg
  generalize n x=k
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.flatten_cons,List.flatMap_append,ih]
theorem Gate.chars (u:Gate g f) (v:W g s) (d:Recipe) :
    W g (fun x=>((s x).reverse.flatMap d.chars).flatMap (fun o=>f x o.1 o.2)) := by
  apply (v.rev.each (F:=fun x _ t=>(d.chars t).flatMap (fun o=>f x o.1 o.2))
    (fun t=>extP g (u.fixed (d.chars t)))).eq
  intro x
  rw [enumFlat,List.flatMap_assoc]
theorem Gate.prep (u:Gate g f) (v:W g s) (p:N g n) (t:N g m) (d:Recipe) :
    W g (fun x=>(Sweep.prep d.k d.r (n x) (m x) d.blank d.pick d.sep d.chars (s x)).flatMap
      (fun o=>f x o.1 o.2)) := by
  simp only [Sweep.prep,List.flatMap_append]
  exact ((u.many ((t.mul (nc d.r)).add (nc 1)) d.blank).app (u.fixed [(0,.push true)])).app
    ((u.frame p d.k d.pick [(0,.drop)]).app ((u.fixed d.sep).app (u.chars v d)))
theorem Gate.cleanup (u:Gate g f) (v:N g n) (d:Recipe) :
    W g (fun x=>(Sweep.cleanup d.k (n x) d.finish).flatMap (fun o=>f x o.1 o.2)) := by
  simp only [Sweep.cleanup,List.flatMap_append,liftP,strip,List.flatMap_map]
  exact (u.fixed d.finish).app (((v.sub (nc 1)).mul (nc d.k)).rep
    (A:=ℕ × Op) (F:=fun x o => f x (1+o.1) o.2) (l:=fun _=>(0,Op.drop)) (u (refl g) (nc 1) Op.drop))
theorem W.program (u:W g s) (d:Recipe) (f:X→ℕ→Op→B)
    (hf:∀ {Y} {h:Env Y} {a:Y→X} {i:Y→ℕ}, Pull g h a → N h i → ∀ op, W h (fun y=>f (a y) (i y) op)) :
    W g (fun x=>(d.program (s x)).flatMap (fun o=>f x o.1 o.2)) := by
  have z : Gate g f := @hf
  have p := u.len.pol d.p
  have t := u.len.pol d.t
  have c := (((u.len.add u.len).add (nc 2)).add p).add (nc 1)
  simp only [Recipe.program,Recipe.circuit,List.flatMap_append]
  exact ((z.prep u p t d).app ((z.rounds c t d).app (z.cleanup c d))).app (z.fixed [(0,.verify)])
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open Strand
def col (l:List Cmd) (b:Bool) := l.map (fun q=>if b then q.1 else q.2)
def get (l:List Cmd) (i:ℕ) : Cmd := ((col l true)[i]?.getD 0,(col l false)[i]?.getD 0)
def rise (t:ℕ) := if t=0 then 0 else if t=1 then 2 else 1
def off (l:List Cmd) (k i:ℕ) :=
 k+((List.range i).flatMap fun r=>ones (rise (get l r).1)).length-i
theorem offS (q:Cmd) (l:List Cmd) (k i:ℕ) (h:0<k) :
 off (q::l) k (i+1)=off l (pads q k) i := by
 unfold off
 rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.length_append,List.length_replicate]
 have r (j:ℕ) : get (q::l) (j+1)=get l j := rfl
 have a : get (q::l) 0=q := rfl
 simp only [Function.comp_def,a,r,rise,pads]
 split_ifs <;> omega
theorem unfoldL (l:List Cmd) (k:ℕ) (h:l.length < k) :
 lower l k=(List.range l.length).flatMap (fun i=>lowerOne (get l i) (off l k i)) ++
  finish (off l k l.length) := by
 induction l generalizing k with
 | nil => simp [lower,off]
 | cons q l ih =>
   rw [List.length_cons] at h
   rw [lower,ih (pads q k) (by unfold pads;split_ifs <;> omega),List.length_cons,List.range_succ_eq_map,
       List.flatMap_cons,List.flatMap_map,List.append_assoc]
   have r (j:ℕ) : get (q::l) (j+1)=get l j := rfl
   simp only [Function.comp_def,r,offS q l k _ (by omega)]
   rfl
structure St (g:Env X) (l:X→List Cmd) : Prop where
 len : N g fun x=>(l x).length
 cols : ∀b,W g fun x=>Witness.pack (col (l x) b)
variable {l:X→List Cmd}
theorem St.at' (u:St g l) (v:Pull g h a) : St h (fun y=>l (a y)) :=
 ⟨u.len.at' v,fun b=>v (u.cols b)⟩
theorem St.tag (u:St g l) (v:N g n) : N g (fun x=>(get (l x) (n x)).1) :=
 W.nth (u.cols true) v
theorem St.dis (u:St g l) (v:N g n) : N g (fun x=>(get (l x) (n x)).2) :=
 W.nth (u.cols false) v
theorem St.off (u:St g l) (v:N g n) :
 N g (fun x=>Cost.off (l x) ((l x).length+1) (n x)) := by
 have r:=(u.at' (extP g)).tag (idx g)
 have d:=((r.same (nc 0)).num (nc 0) ((r.same (nc 1)).num (nc 2) (nc 1))).size
 have w:=v.loop (F:=fun x i=>ones (rise (get (l x) i).1)) d
 exact ((u.len.add (nc 1)).add w.len).sub v
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open Strand Circuit
theorem W.pieces (u:W g s) (d:Sweep.Recipe) (f:Cmd→B)
 (hf:∀ {Y} {h:Env Y} {i:Y→ℕ}, N h i → ∀t,W h (fun y=>f (t,i y))) :
 W g (fun x=>(Direct.pieces d (s x)).flatMap f) := by
 have r:=u.program d (fun _ i o=>(single i o).flatMap f) (by
   intro Y h a i _ v t
   simp only [single,Strand.lift,List.flatMap_map]
   apply constMap
   intro q
   exact hf ((nc q.2).add ((nc 4).mul ((nc 2).mul v))) q.1)
 simp only [Direct.pieces,closed,assembly,List.flatMap_append,List.flatMap_assoc]
 exact ((wc _).app r).app (wc _)
theorem W.st (u:W g s) (d:Sweep.Recipe) : St g (fun x=>Direct.pieces d (s x)) := by
 constructor
 · have w:=u.pieces d (fun _=>[true]) (by intros;exact wc _)
   apply w.len.eq
   intro x
   generalize Direct.pieces d (s x)=l
   induction l with
   | nil => rfl
   | cons a l ih => simp [ih]
 intro b
 simp only [Witness.pack,col,List.flatMap_map]
 apply u.pieces
 intro Y h i v t
 cases b
 · exact v.size.app (wc _)
 · exact wc (ones t ++ [false])
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open Strand
def Parts (g:Env X) (f:X→G→B) :=
 ∀ {Y} {h:Env Y} {a:Y→X} {i:Y→ℕ}, Pull g h a → N h i → ∀ d, W h (fun y=>f (a y) (d,i y))
variable {l:X→List Cmd} {f:X→G→B} {k:X→ℕ}
theorem Parts.at' (u:Parts g f) (v:Pull g h a) : Parts h (fun y=>f (a y)) := fun z=>u (v.comp z)
theorem Parts.one (u:Parts g f) (t:N g m) (r:N g n) (v:N g k) :
 W g (fun x=>(lowerOne (m x,n x) (k x)).flatMap (f x)) := by
 have a:=(nc 2).mul (v.at' (extP g))
 have b:=(nc 2).mul ((v.at' (extP g)).sub (nc 1))
 have s:=r.loop (F:=fun x j=>f x (false,(j+1)+2*(k x-1)))
   (u (extP g) (((idx g).add (nc 1)).add b) false)
 have z:=(r.add (nc 1)).back (F:=fun x j=>f x (false,j+2*k x)) (u (extP g) ((idx g).add a) false)
 have y:=u (refl g) (r.add ((nc 2).mul v)) true
 apply ((t.same (nc 0)).ite s ((t.same (nc 1)).ite z y)).eq
 intro x
 simp only [lowerOne];split_ifs <;> simp [up,down,List.flatMap_map,←List.map_reverse]
theorem Parts.fin (u:Parts g f) (v:N g k) :
 W g (fun x=>(finish (k x)).flatMap (f x)) := by
 apply (v.loop (F:=fun x j=>f x (false,2*j+1))
    (u (extP g) (((nc 2).mul (idx g)).add (nc 1)) false)).eq
 intro x;simp [finish,lastG,List.flatMap_map]
theorem St.parts (r:St g l) (u:Parts g f) :
 W g (fun x=>(top (l x)).flatMap (f x)) := by
 have R:=r.at' (extP g)
 have V:Parts (more g) (fun x=>f x.1):=u.at' (extP g)
 have y:=V.one (R.tag (idx g)) (R.dis (idx g)) (R.off (idx g))
 have H:=r.len.loop (F:=fun x i=>(lowerOne (get (l x) i) (Cost.off (l x) ((l x).length+1) i)).flatMap (f x)) y
 apply (H.app (u.fin (r.off r.len))).eq
 intro x
 rw [top,unfoldL _ _ (by omega),List.flatMap_append,List.flatMap_assoc]
end Cost
end

section
namespace PS
open Tile OMA.S_b2_clopen_01104

def face : Nat → Fin 6
 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 1 | 5 => 3 | _ => 5

namespace Style
def rowsN : Style → Nat | sw _ => 17 | rg _ => 13
def tile : Style → Nat → Nat → Nat → Nat
 | sw _ => Tile.sw
 | rg m => Tile.rg m
def band (s:Style) (i y x:Nat) :=
 if y<s.rowsN ∧ i≤x ∧ x < i+s.width then
  s.tile (i%4) y (x-i) else (Tile.bg y x).1
end Style

def span : Gate → Nat | .switch _ => 20 | .rigid _ => 16
def height (gs:List Gate) := 13+(gs.map span).sum
def body (w:Nat) : List Gate → Nat → Nat → Nat
 | [],y,x => (Tile.bg y x).1
 | g::gs,y,x =>
   if y<span g then
    let p:=site w (g,false)
    p.2.band p.1 y x
   else body w gs (y-span g) x
def printed (w:Nat) (gs:List Gate) (y x:Nat) :=
 if y<12 then (Tile.bg y x).1 else body w gs (y-12) x
def grid (w:Nat) (gs:List Gate) (v:Fin (height gs) × Fin w) : Fin 6 :=
 face (printed w gs v.1 v.2)
end PS
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open OMA.S_b2_clopen_01104 PS
theorem N.tab (u:N g m) (k:ℕ) {F:X→ℕ→B} (h:∀j,W g (fun x=>F x j)) (r:W g s) :
 W g (fun x=>if m x < k then F x (m x) else s x) := by
 induction k with
 | zero => simpa
 | succ k ih =>
   apply ((u.same (nc k)).ite (h k) ih).eq
   intro x;split_ifs <;> first | rfl | grind
theorem N.phase (u:N g m) {F:X→ℕ→B} (h:∀j,W g (fun x=>F x j)) :
 W g (fun x=>F x (m x%4)) := by
 apply ((u.mod (nc 4)).tab 4 h (wc [])).eq
 intro x;rw [if_pos (Nat.mod_lt _ (by decide))]
def ink (r:ℕ) := encNat (face r).val
def bg (y x:ℕ) := ink (Tile.bg y x).1
theorem N.bg (u:N g n) (y:ℕ) : W g (fun x=>Cost.bg y (n x)) := by
 exact u.phase (F:=fun _ j=>ink ((Tile.V^[y%4]) (Tile.H^[j] (1,2,3))).1) fun j=>wc _
theorem N.band (u:N g m) (v:N g n) (y:ℕ) (t:Style) :
 W g (fun x=>ink (t.band (m x) y (n x))) := by
 by_cases a:y < t.rowsN
 · have b:=(v.sub u).tab t.width (F:=fun x j=>ink (t.tile (m x%4) y j))
     (fun j=>u.phase (F:=fun _ i=>ink (t.tile i y j)) (fun _=>wc _)) (v.bg y)
   apply ((u.le v).ite b (v.bg y)).eq
   intro x
   unfold Style.band
   split_ifs <;> first | rfl | omega
 · apply (v.bg y).eq
   intro x; simp [Style.band,a,Cost.bg]
def row (w:ℕ) (f:ℕ→ℕ) := (List.range w).flatMap fun x=>ink (f x)
def stripe (w:ℕ) (q:PS.Gate) :=
 (List.range (span q)).flatMap fun y=>
   let p:=site w (q,false)
   row w (p.2.band p.1 y)
theorem N.stripe (u:N g m) (v:N g n) (b:Bool) :
 W g (fun x=>Cost.stripe (m x) (unpack (b,n x))) := by
 have r (t:Style) {k:X→ℕ} (c:N g k) (y:ℕ) : W g (fun x=>row (m x) (t.band (k x) y)) :=
  u.loop (F:=fun x i=>ink (t.band (k x) y i)) ((c.at' (extP g)).band (idx g) y t)
 cases b
 · apply constMap (List.range 16) (F:=fun x y=>
      let t:=site (m x) (.rigid (n x),false)
      row (m x) (t.2.band t.1 y))
   intro y
   apply (((v.add (nc 2)).lt u).ite (r (.rg false) v y) (r (.rg true) (v.sub (nc 1)) y)).eq
   intro x;by_cases a:n x+2 < m x <;> simp only [site, a, ↓reduceIte]
 · exact constMap (List.range 20) (F:=fun x y=>row (m x) ((Style.sw false).band (n x) y))
     (r (.sw false) v)
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open OMA.S_b2_clopen_01104 PS
def lines (w r:ℕ) (f:ℕ→ℕ→ℕ) := (List.range r).flatMap (fun y=>row w (f y))
def texture (y x:ℕ) := (Tile.bg y x).1
theorem linesSplit (w m n:ℕ) (f h t:ℕ→ℕ→ℕ)
 (a:∀y,y < m → f y=h y) (b:∀y,f (m+y)=t y) :
 lines w (m+n) f=lines w m h++lines w n t := by
 simp only [lines,List.range_add,List.flatMap_append,List.flatMap_map,b]
 exact congrArg (fun l=>l++lines w n t) (List.flatMap_congr (fun y hy=>congrArg (row w) (a y (List.mem_range.mp hy))))
theorem bodyOut (w:ℕ) (l:List PS.Gate) :
 lines w ((l.map span).sum+1) (body w l)=l.flatMap (stripe w)++row w (texture 0) := by
 induction l with
 | nil => simp [lines,body]; rfl
 | cons q l ih =>
   rw [List.map_cons,List.sum_cons,Nat.add_assoc,List.flatMap_cons,List.append_assoc,←ih]
   apply linesSplit _ (span q) _ _ (fun y=>(site w (q,false)).2.band (site w (q,false)).1 y)
   · intro y a;funext x;rw [body,if_pos a]
   · intro y;funext x;rw [body,if_neg (by omega),Nat.add_sub_cancel_left]
def output (w:ℕ) (l:List PS.Gate) := encBoard (height l) w (grid w l)
theorem output_eq (w:ℕ) (l:List PS.Gate) :
 output w l=encNat (height l)++encNat w++(lines w 12 texture++
  (l.flatMap (stripe w)++row w (texture 0))) := by
 unfold output encBoard
 rw [←bodyOut]
 have e:lines w (height l) (printed w l) =
    lines w 12 texture++lines w ((l.map span).sum+1) (body w l) := by
  rw [show height l=12+((l.map span).sum+1) by unfold height;omega]
  apply linesSplit
  · intro y h;funext i;exact if_pos h
  · intro y;funext i;rw [printed,if_neg (by omega),Nat.add_sub_cancel_left]
 rw [←e]
 apply congrArg (fun b=>encNat (height l)++encNat w++b)
 symm
 apply CheckWord.flat_fin
 intro i
 apply CheckWord.flat_fin
 intro j;rfl
end Cost
end

section
namespace Cost
open DiceReduction.FormulaLayoutBit
open Query (ones)
variable {X Y Z:Type} {g:Env X} {h:Env Y} {j:Env Z} {a:Y→X} {b:Z→Y}
 {s t:X→B} {m n:X→ℕ} {p q:X→Prop}

open OMA.S_b2_clopen_01104 PS
variable {l:X→List Strand.Cmd}
theorem N.head (u:N g m) (y:ℕ) : W g (fun x=>row (m x) (texture y)) :=
 u.loop (F:=fun _ i=>Cost.bg y i) ((idx g).bg y)
theorem St.height (r:St g l) : N g (fun x=>PS.height ((Strand.top (l x)).map unpack)) := by
 have w:=r.parts (f:=fun _ q=>ones (span (unpack q))) (by
   intro Y h a i _ _ b;cases b
   · exact wc (ones 16)
   · exact wc (ones 20))
 apply ((nc 13).add w.len).eq
 intro x;unfold PS.height
 generalize Strand.top (l x)=p
 induction p with
 | nil => rfl
 | cons q p ih =>
   simp only [List.flatMap_cons,List.length_append,List.length_replicate,List.map_cons,List.sum_cons]
   omega
theorem St.board (r:St g l) : W g (fun x=>output (Strand.width (l x)) ((Strand.top (l x)).map unpack)) := by
 have v:N g (fun x=>Strand.width (l x)):=(nc 2).mul (r.len.add (nc 1))
 have t:=constMap (List.range 12) (F:=fun x y=>row (Strand.width (l x)) (texture y)) v.head
 have z:=r.parts (f:=fun x q=>stripe (Strand.width (l x)) (unpack q)) (by
   intro Y h a i e j b;exact (v.at' e).stripe j b)
 apply ((r.height.enc.app v.enc).app (t.app (z.app (v.head 0)))).eq
 intro x;rw [output_eq,List.flatMap_map]; rfl
def encode (d:Sweep.Recipe) (x:B) :=
 let p:=Direct.pieces d x
 output (Strand.width p) ((Strand.top p).map unpack)
theorem fast (d:Sweep.Recipe) : PolyTime (encode d) := by
 let g:Env B:=⟨1,fun x _=>x⟩
 have r:W g id:=⟨.arg 0,fun _=>rfl⟩
 obtain ⟨e,he⟩:=(r.st d).board
 have q:(fun x=>e.eval (fun _=>x))=encode d:=funext he
 rw [←q];exact Word.poly e
end Cost
end

section
namespace PS
open Tile
structure Cut where
 n:ℕ
 w:ℕ
 e:ℕ
 s:ℕ
 i:ℕ
 j:ℕ
 deriving DecidableEq
lemma Cut.fields {a b : Cut} (hn:a.n=b.n) (hw:a.w=b.w) (he:a.e=b.e)
    (hs:a.s=b.s) (hi:a.i=b.i) (hj:a.j=b.j) : a=b := by
  cases a
  cases b
  simp only at *
  subst_vars
  rfl
def vertical : Cut := ⟨1,0,0,1,0,2⟩
def capAt (top:Bool) (x:ℕ) : Cut :=
 if top then (if x%2=0 then ⟨0,0,1,1,1,2⟩ else ⟨0,1,0,1,2,3⟩)
 else if x%2=0 then ⟨1,0,1,0,0,1⟩ else ⟨1,1,0,0,0,3⟩
abbrev Mesh := ℕ→ℕ→Cut
abbrev Ink := ℕ→ℕ→ℕ
structure Base (F:Mesh) (a b:ℕ) (L:Ink) : Prop where
 turn : ∀y x, y<a → x<b → Pairing (F y x).n (F y x).w (F y x).e (F y x).s (F y x).i (F y x).j
 ew : ∀y x, y<a → x+1<b → (F y x).e=(F y (x+1)).w
 sn : ∀y x, y+1<a → x<b → (F y x).s=(F (y+1) x).n
 west : ∀y, y<a → (F y 0).w=0
 east : ∀y, y<a → (F y (b-1)).e=0
 north : ∀x, x<b → (F 0 x).n=0
 south : ∀x, x<b → (F (a-1) x).s=0
 neq : ∀y x, y<a → x+1<b → (F y x).e=1 → L y x ≠ L y (x+1)

def Plain (L:Ink) (b y:ℕ) := ∀x, x<b → L y x=(Tile.bg y x).1
def Clear (s:Style) (L:Ink) (b t i:ℕ) :=
 ∀y x, y<s.rowsN → x<b → (x < i ∨ i+s.width≤x) → L (t+y) x=(Tile.bg (t+y) x).1
end PS
end

section
namespace PS
open Tile

def adjInk (L:Ink) (y x:ℕ) : ℕ→ℕ
 | 0 => L (y-1) x
 | 1 => L y (x+1)
 | 2 => L (y+1) x
 | _ => L y (x-1)
def score (a b:ℕ) := if a==4 || b==4 then 2 else if a==b then 0 else 1
def fee (L:Ink) (y x:ℕ) (v:Cut) :=
 let aim (d:ℕ) := angle (L y x) d (adjInk L y x d)
 score (aim v.i) (aim v.j)
abbrev Dye := ℕ→ℕ→Bool
def Hue (F:Mesh) (a b:ℕ) (C:Dye) :=
 ∀y x, y<a → x<b →
 (x+1<b → (F y x).e=1 → C y x=C y (x+1)) ∧
 (y+1<a → (F y x).s=1 → C y x=C (y+1) x)
def Solid (F:Mesh) (a b:ℕ) :=
 ∀ C, Hue F a b C → ∃ z, ∀y x, y<a → x<b → C y x=z
def Digits (L:Ink) (a b:ℕ) := ∀y x, y<a → x<b → 1 ≤ L y x ∧ L y x ≤ 6
end PS
end

section
namespace PS
open Tile
def start (p : List Gate) := 12 + (p.map span).sum
lemma start_step (p : List Gate) (g : Gate) :
 start (p++[g]) = start p + span g := by simp [start,Nat.add_assoc]
lemma start_le (p : List Gate) : 12 ≤ start p := by simp [start]
lemma start_height (p : List Gate) : height p = start p + 1 := by
 unfold height start; omega
lemma split_height (p : List Gate) (g : Gate) (q : List Gate) :
 height (p++g::q) = start p + span g + (q.map span).sum + 1 := by
 simp only [start,height,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
 omega
lemma span_rows (w : Nat) (g : Gate) :
 span g = (site w (g,false)).2.rowsN + 3 := by
 cases g <;> simp only [span,site] <;> try rfl
 split <;> rfl
lemma span_cases (g : Gate) : span g=16 ∨ span g=20 := by cases g <;> simp [span]
lemma start_mod (p : List Gate) : start p % 4 = 0 := by
 induction p using List.reverseRecOn with
 | nil => rfl
 | append_singleton p g ih => rw [start_step]; have := span_cases g; omega
lemma body_skip (w : Nat) (p q : List Gate) (k x : Nat) :
 body w (p++q) ((p.map span).sum+k) x = body w q k x := by
 induction p with
 | nil => simp
 | cons g p ih =>
   simp only [List.cons_append,List.map_cons,List.sum_cons,body,Nat.add_assoc]
   rw [if_neg (by omega),Nat.add_sub_cancel_left,ih]
lemma printed_here {k : Nat} (w : Nat) (p : List Gate) (g : Gate) (q : List Gate)
 (x : Nat) (hk : k < span g) :
 printed w (p++g::q) (start p+k) x =
  (site w (g,false)).2.band (site w (g,false)).1 k x := by
 unfold printed start
 rw [if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,body_skip,body,if_pos hk]
lemma printed_before (w : Nat) (p q : List Gate) (x : Nat) :
 printed w (p++q) (start p-1) x = (bg 3 x).1 := by
 induction p using List.reverseRecOn with
 | nil => rfl
 | append_singleton p g _ =>
   have h := span_cases g
   rw [List.append_assoc,List.singleton_append,start_step,
     show start p + span g - 1 = start p + (span g-1) by omega,printed_here _ _ _ _ _ (by omega)]
   rw [Style.band,if_neg (by have := span_rows w g;omega)]
   unfold bg; rw [show (span g-1)%4=3 by omega]
lemma bg_mod {y x y' x' : ℕ} (hy:y%4=y'%4) (hx:x%4=x'%4) :
 bg y x=bg y' x' := by simp only [bg,hy,hx]
lemma bg_digit (y x:ℕ) : 1 ≤ (bg y x).1 ∧ (bg y x).1 ≤ 6 := by
 have h : ∀ y x:Fin 4, 1 ≤ (bg y x).1 ∧ (bg y x).1 ≤ 6 := by decide +kernel
 simpa only [bg,Nat.mod_mod] using h ⟨y%4,by omega⟩ ⟨x%4,by omega⟩
namespace Style
lemma boundsN (s:Style) : s.rowsN≤17 ∧ s.width≤5 ∧ 2 ≤ s.width ∧ 3 ≤ s.rowsN ∧
    s.rowsN%4=1 ∧ s.n=(s.width+2)*s.rowsN := by cases s <;> simp [rowsN,width,n]
lemma tile_digits (s:Style) (p y x:ℕ) (hp:p<4) (hy:y < s.rowsN) (hx:x < s.width) :
 1 ≤ s.tile p y x ∧ s.tile p y x ≤ 6 ∧
 (y%4=0 → (y=0 ∨ y+1=s.rowsN) → s.tile p y x=(bg y (p+x)).1) := by
 have k : ∀ p:Fin 4, ∀y:Fin 17, ∀x:Fin 5, y.val < s.rowsN → x.val < s.width →
   1 ≤ s.tile p y x ∧ s.tile p y x ≤ 6 ∧
   (y.val%4=0 → (y.val=0 ∨ y.val+1=s.rowsN) → s.tile p y x=(bg y (p.val+x.val)).1) := by
   cases s <;> rename_i b <;> cases b <;> decide +kernel
 have := s.boundsN
 exact k ⟨p,hp⟩ ⟨y,by omega⟩ ⟨x,by omega⟩ hy hx
lemma bed_digits (s:Style) (i y x:ℕ) : 1 ≤ s.band i y x ∧ s.band i y x≤6 := by
 unfold band
 split
 · have t := s.tile_digits (i%4) y (x-i) (by omega) (by omega) (by omega)
   exact ⟨t.1,t.2.1⟩
 · exact bg_digit _ _
lemma ends (s:Style) (i y x:ℕ) (e:y=0 ∨ y+1=s.rowsN) :
 s.band i y x=(bg y x).1 := by
 have := s.boundsN
 unfold band
 split
 · rw [(s.tile_digits (i%4) y (x-i) (by omega) (by omega) (by omega)).2.2 (by omega) e]
   exact congrArg Prod.fst (bg_mod rfl (by omega))
 · rfl
end Style
lemma body_digits (w:ℕ) (gs:List Gate) (y x:ℕ) : 1≤body w gs y x ∧ body w gs y x≤6 := by
 induction gs generalizing y with
 | nil => exact bg_digit _ _
 | cons g gs ih =>
   rw [body]
   split
   · exact Style.bed_digits ..
   · exact ih _
lemma printed_digits (w:ℕ) (gs:List Gate) : Digits (printed w gs) (height gs) w := by
 intro y x _ _
 unfold printed
 split
 · exact bg_digit ..
 · exact body_digits ..
end PS
end

section
namespace PS
open Tile
lemma bg_row (y x z : Nat) (hy:y%2=1) : (bg y x).1=(bg y z).1 := by
 have all : ∀ i j : Fin 4, (bg 1 i).1=(bg 1 j).1 ∧ (bg 3 i).1=(bg 3 j).1 := by decide +kernel
 have h := all ⟨x%4,by omega⟩ ⟨z%4,by omega⟩
 simp only [bg,Nat.mod_mod] at h
 unfold bg
 rcases (show y%4=1 ∨ y%4=3 by omega) with e|e <;> rw [e]
 · exact h.1
 · exact h.2
private def valid (v:Cut) := Pairing v.n v.w v.e v.s v.i v.j
private lemma vWE (v:Cut) (h:valid v) (hw:v.w=0) (he:v.e=0) : v=vertical := by
 unfold valid Pairing at h
 apply Cut.fields <;> simp only [vertical] <;> omega
private lemma vNS (v:Cut) (h:valid v) (hn:v.n=1) (hs:v.s=1) : v=vertical := by
 unfold valid Pairing at h
 apply Cut.fields <;> simp only [vertical] <;> omega
private lemma capWE (v:Cut) (x:Nat) (top:Bool) (h:valid v)
 (hn:v.n=if top then 0 else 1) (hs:v.s=if top then 1 else 0) (hw:v.w=x%2) :
 v=capAt top x := by
 unfold valid Pairing at h
 cases top <;> by_cases e:x%2=0 <;> simp [capAt,e] at hn hs ⊢ <;>
   apply Cut.fields <;> simp only <;> omega
variable {F:Mesh} {a b t i:ℕ} {L:Ink}
private lemma noE (h:Base F a b L) {y x:ℕ} (hy:y<a) (hx:x+1<b)
 (u:L y x=L y (x+1)) : (F y x).e=0 := by
 have hn := mt (h.neq y x hy hx) (not_not.mpr u)
 have hp := h.turn y x hy (by omega)
 unfold Pairing at hp
 omega
private lemma oddV (h:Base F a b L) {y x:ℕ} (hy:y<a) (hx:x<b) (odd:y%2=1)
 (hl:∀z, z<b → z≤x+1 → x≤z+1 → L y z=(bg y z).1) : F y x=vertical := by
 apply vWE _ (h.turn _ _ hy hx)
 · cases x with
   | zero => exact h.west _ hy
   | succ x =>
      rw [← h.ew _ _ hy hx]
      apply noE h hy hx
      rw [hl _ (by omega) (by omega) (by omega),hl _ hx (by omega) (by omega),bg_row _ _ _ odd]
 · by_cases u:x+1<b
   · apply noE h hy u
     rw [hl _ hx (by omega) (by omega),hl _ u (by omega) (by omega),bg_row _ _ _ odd]
   · rw [show x=b-1 by omega]
     exact h.east _ hy
lemma plainV (h:Base F a b L) (y:ℕ) (hy:y<a) (odd:y%2=1)
 (hl:Plain L b y) : ∀x, x<b → F y x=vertical :=
 fun _ hx => oddV h hy hx odd fun z hz _ _ => hl z hz
private lemma midV (h:Base F a b L) {y x:ℕ} (hy:0<y) (ha:y+1<a) (hx:x<b)
 (l:F (y-1) x=vertical) (r:F (y+1) x=vertical) : F y x=vertical := by
 have hN := h.sn (y-1) x (by omega) hx
 rw [l,Nat.sub_add_cancel hy] at hN
 have hS := h.sn y x ha hx
 rw [r] at hS
 exact vNS _ (h.turn _ _ (by omega) hx) hN.symm hS
lemma plainRun (h:Base F a b L) (y:ℕ) (hy:0<y) (ha:y+1<a) (even:y%2=0)
 (l:Plain L b (y-1)) (r:Plain L b (y+1)) : ∀x, x<b → F y x=vertical := by
 intro x hx
 exact midV h hy ha hx (plainV h _ (by omega) (by omega) l _ hx)
   (plainV h _ (by omega) (by omega) r _ hx)
private lemma capRow (h:Base F a b L) (top:Bool) (y:ℕ) (hy:y<a)
 (n:∀x,x<b→(F y x).n=if top then 0 else 1)
 (s:∀x,x<b→(F y x).s=if top then 1 else 0) (x:ℕ) (hx:x<b) :
 F y x=capAt top x := by
 apply capWE _ _ _ (h.turn _ _ hy hx) (n _ hx) (s _ hx)
 induction x with
 | zero => exact h.west _ hy
 | succ x ih =>
   rw [←h.ew y x hy hx]
   have hw := ih (by omega)
   have hv := h.turn y x hy (by omega)
   have hn := n x (by omega)
   have hs := s x (by omega)
   unfold Pairing at hv
   cases top <;> simp only [Bool.false_eq_true,if_false,if_true] at hn hs <;> omega
lemma caps (h:Base F a b L) (size:3≤a) (ma:a%4=1) (_mb:b%2=0)
 (l:Plain L b 1) (r:Plain L b (a-2)) :
 ∀x, x<b → F 0 x=capAt true x ∧ F (a-1) x=capAt false x := by
 intro x hx
 constructor
 · refine capRow h _ _ (by omega) h.north ?_ x hx
   intro j hj
   have hs := h.sn 0 j (by omega) hj
   rw [plainV h 1 (by omega) rfl l _ hj] at hs
   exact hs
 · refine capRow h _ _ (by omega) ?_ h.south x hx
   intro j hj
   have hn := h.sn (a-2) j (by omega) hj
   rw [plainV h _ (by omega) (by omega) r _ hj,show a-2+1=a-1 by omega] at hn
   exact hn.symm
lemma border (h:Base F a b L) (s:Style) (lo:0<t) (hi:t+s.rowsN<a)
 (mt:t%4=0) (cl:Clear s L b t i)
 (l:Plain L b (t-1)) (r:Plain L b (t+s.rowsN)) :
 (∀x, x<b → (F t x).n=1 ∧ (F (t+(s.rowsN-1)) x).s=1) ∧
 ∀y x, y<s.rowsN → x<b → (x+1 < i ∨ i+s.width<x) → F (t+y) x=vertical := by
 have H : s.rowsN=13 ∨ s.rowsN=17 := by cases s <;> simp [Style.rowsN]
 have L1 := plainV h _ (by omega) (by omega) l
 have R1 := plainV h _ (by omega) (by omega) r
 constructor
 · intro x hx
   have u := h.sn (t-1) x (by omega) hx
   rw [L1 x hx,Nat.sub_add_cancel lo] at u
   have v := h.sn (t+(s.rowsN-1)) x (by omega) hx
   rw [show t+(s.rowsN-1)+1=t+s.rowsN by omega,R1 x hx] at v
   exact ⟨u.symm,v⟩
 intro y x hy hx he
 have odd (k:ℕ) (lk:t-1≤k) (hk:k≤t+s.rowsN) (o:k%2=1) : F k x=vertical := by
   by_cases a1:k=t-1
   · rw [a1,L1 x hx]
   by_cases b1:k=t+s.rowsN
   · rw [b1,R1 x hx]
   apply oddV h (by omega) hx o
   intro z hz h1 h2
   rw [show k=t+(k-t) by omega]
   exact cl _ _ (by omega) hz (by omega)
 by_cases e:(t+y)%2=1
 · exact odd _ (by omega) (by omega) e
 exact midV h (by omega) (by omega) hx (odd _ (by omega) (by omega) (by omega))
   (odd _ (by omega) (by omega) (by omega))
end PS
end

section
namespace PS
open Tile
def ix (d y x:ℕ) := x+d*y
variable {d y x h:ℕ}
lemma iy (hx:x<d) : ix d y x / d=y := by
 simp [ix,Nat.add_mul_div_left _ _ (by omega : 0<d),Nat.div_eq_of_lt hx]
lemma iz (hx:x<d) : ix d y x % d=x := by
 simp [ix,Nat.mod_eq_of_lt hx]
lemma ib (hy:y<h) (hx:x<d) : ix d y x < d*h := by
 have he := Nat.mul_le_mul_left d hy
 rw [Nat.mul_succ] at he
 unfold ix; omega
lemma idiv {p:ℕ} (hp:p<d*h) : p/d<h := by
 have a : 0<d := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hp)
 rw [Nat.div_lt_iff_lt_mul a]
 rwa [Nat.mul_comm]
lemma ir (d p:ℕ) : ix d (p/d) (p%d) = p := Nat.mod_add_div p d
lemma ibot (d y x:ℕ) : ix d (y+1) x = ix d y x + d := by simp [ix,Nat.mul_succ,Nat.add_assoc]
lemma iright (d y x:ℕ) : ix d y (x+1) = ix d y x + 1 := by unfold ix; omega

def turn (v:Cut) := Pairing v.n v.w v.e v.s v.i v.j
def mask (d:ℕ) (f:Flow) (p:ℕ) : Cut := ⟨f.n d p,f.l d p,f.e p,f.s p,f.i p,f.j p⟩
def slot (d:ℕ) (f:Flow) : Mesh := fun y x=>mask d f (ix d y x)
structure Box (d h:ℕ) (Z:Mesh) : Prop where
 pair : ∀ y x, y<h → x<d → turn (Z y x)
 ew : ∀ y x, y<h → x+1<d → (Z y x).e=(Z y (x+1)).w
 sn : ∀ y x, y+1<h → x<d → (Z y x).s=(Z (y+1) x).n
 top : ∀x,x<d → (Z 0 x).n=1
 bot : ∀x,x<d → (Z (h-1) x).s=1
 fst : ∀y,y<h → (Z y 0).w=0
 lst : ∀y,y<h → (Z y (d-1)).e=0

def squash (d:ℕ) (Z:Mesh) : Flow :=
 let v := fun p=>Z (p/d) (p%d)
 ⟨fun p=>(v p).e,fun p=>(v p).s,fun p=>(v p).i,fun p=>(v p).j⟩
lemma Box.slot_squash {Z:Mesh} (B:Box d h Z) (hy:y<h) (hx:x<d) :
 slot d (squash d Z) y x=Z y x := by
 simp only [slot,mask,Flow.n,Flow.l,squash,iy hx,iz hx]
 apply Cut.fields <;> simp only
 · cases y with
   | zero => simp [ix,hx,B.top x hx]
   | succ y =>
     rw [ibot,if_neg (by omega),Nat.add_sub_cancel,iy hx,iz hx,B.sn _ _ hy hx]
 · cases x with
   | zero => simp [B.fst y hy]
   | succ x =>
     have hx' : x<d := by omega
     rw [if_neg (by omega),iright,Nat.add_sub_cancel,iy hx',iz hx',B.ew _ _ hy hx]
lemma Box.legal {Z:Mesh} (B:Box d h Z) (hd:0<d) (D:ℕ) : Legal D d h (squash d Z) := by
 refine ⟨hd,?_,?_,?_⟩
 · intro p hp
   have hh := idiv hp
   have hx := Nat.mod_lt p hd
   have t := B.pair _ _ hh hx
   rw [←B.slot_squash hh hx,slot,ir] at t
   exact t
 · intro p hp he
   have hx : p%d=d-1 := by
     have h1 := Nat.mod_lt p hd
     have e : (p%d+1)%d=0 := by simpa using he
     by_contra hn
     rw [Nat.mod_eq_of_lt (by omega : p%d+1<d)] at e; omega
   simp only [squash,hx,B.lst _ (idiv hp)]
 · intro p hp he
   have hx : p/d=h-1 := by
     have hh := idiv hp
     by_contra hn
     have high : p/d+1<h := (show ∀x y:ℕ, x<y → x≠y-1 → x+1<y by omega) _ _ hh hn
     have a := ib high (Nat.mod_lt p hd)
     rw [ibot,ir] at a; omega
   simp only [squash,hx,B.bot _ (Nat.mod_lt p hd)]
lemma boxed {D:ℕ} {f:Flow} (L:Legal D d h f) (hh:0<h) : Box d h (slot d f) := by
 have hd := L.hw
 refine ⟨fun y x hy hx=> L.turn _ (ib hy hx),?_,?_,?_,?_,?_,?_⟩
 · intro y x _ hx
   simp only [slot,mask,Flow.l,iz hx]
   simp [iright]
 · intro y x _ _
   simp only [slot,mask,Flow.n,ibot,Nat.add_sub_cancel,if_neg (show ¬ix d y x+d<d by omega)]
 · intro x hx
   simp [slot,mask,Flow.n,ix,hx]
 · intro x hx
   apply L.base _ (ib (by omega) hx)
   have e := ibot d (h-1) x
   rw [Nat.sub_add_cancel hh] at e
   unfold ix at *
   omega
 · intro y _
   simp [slot,mask,Flow.l,ix]
 · intro y hy
   apply L.east _ (ib hy (by omega))
   rw [←iright,Nat.sub_add_cancel hd]
   simp [ix,Nat.add_mul_mod_self_left]
end PS
end

section
namespace PS
open Tile
def Style.lane (s:Style) (i:ℕ) (f:Flow) : Mesh :=
 fun y x => if y < s.rowsN ∧ i≤x ∧ x < i+s.width then slot (s.width+2) f y (x-i+1) else vertical
def plate (F:Mesh) (w t:ℕ) (r:Raw) :=
 let p := site w (r.1,false)
 ∀y x, y < span r.1 → x<w → F (t+y) x=p.2.lane p.1 r.2 y x
inductive Pile (F:Mesh) (w:ℕ) : ℕ → List Raw → Prop
 | base (cap:∀x,x<w → F 0 x=capAt true x)
   (stem:∀y x,0<y → y<12 → x<w → F y x=vertical) : Pile F w 12 []
 | add {t rs} (r:Raw) (prev:Pile F w t rs)
   (fit:fits w r.1) (valid:mark w r) (here:plate F w t r) :
   Pile F w (t+span r.1) (r::rs)
end PS
end

section
namespace PS
open Tile
def seg (c:ℕ→Bool) (i n:ℕ) : Row := (List.range' i n).map c
def Style.core (s:Style) (f:Flow) : Mesh :=
 fun y x => slot (s.width+2) f y (x+1)
namespace Style
lemma localBox (s:Style) (f:Flow) (i:ℕ) (m:s.marked i f) :
 Box (s.width+2) s.rowsN (slot (s.width+2) f) := by
 cases s with
 | sw _ => exact boxed m.1 (by simp [rowsN])
 | rg _ => exact boxed m.1 (by simp [rowsN])
def center (s:Style) (C:ℕ→Bool) : Dye := fun y x=>C (ix (s.width+2) y (x+1))
lemma center_hue (s:Style) (f:Flow) {C:ℕ→Bool} (h:Color f (s.width+2) s.n C) :
 Hue (s.core f) s.rowsN s.width (s.center C) := by
 intro y x hy hx
 have e:=s.boundsN.2.2.2.2.2
 have lo:ix (s.width+2) y (x+1)<s.n:=e.symm ▸ ib hy (by omega)
 constructor
 · intro ht a
   exact h _ _ ⟨lo,e.symm ▸ ib hy (by omega),Or.inl ⟨a,iright ..⟩⟩
 · intro ht a
   exact h _ _ ⟨lo,e.symm ▸ ib ht (by omega),Or.inr ⟨a,ibot ..⟩⟩
lemma pin_center (s:Style) (C:ℕ→Bool) (v:Bool) :
 (s.pins v).map C=seg (s.center C (if v then 0 else s.rowsN-1)) 0 s.width := by
 cases s <;> cases v <;> rfl
end Style
end PS
end

section
namespace PS.Style
open Tile
def rim (s:Style) (C:Dye) (y x:ℕ) := if 0<x ∧ x ≤ s.width then C y (x-1) else false
def widen (s:Style) (C:Dye) (p:ℕ) := s.rim C (p/(s.width+2)) (p%(s.width+2))
lemma widen_at (s:Style) (C:Dye) (y x:ℕ) (h:x<s.width+2) :
 s.widen C (ix (s.width+2) y x)=s.rim C y x := by rw [widen,iy h,iz h]
lemma widen_mid (s:Style) (C:Dye) (y x:ℕ) (h:x<s.width) :
 s.widen C (ix (s.width+2) y (x+1))=C y x := by
 rw [widen_at _ _ _ _ (by omega),rim,if_pos (by omega),Nat.add_sub_cancel]
lemma widen_color (s:Style) (f:Flow) (i:ℕ) (ok:s.marked i f)
 (C:Dye) (c:Hue (s.core f) s.rowsN s.width C) : Color f (s.width+2) s.n (s.widen C) := by
 intro p q h
 let d:=s.width+2
 have rd:=s.boundsN.2.2.2.2.2
 have guard:=s.guard_of_marked i f ok p h.1
 have hy:=idiv (d:=d) (h:=s.rowsN) (rd ▸ h.1)
 have hx:=Nat.mod_lt p (show 0<d by unfold d;omega)
 rcases h with ⟨hp,hq,⟨e,rfl⟩|⟨e,rfl⟩⟩
 · have act:s.active p:=by by_contra ha;have:=(guard.1 ha).1;omega
   have hb:p%d≠s.width:=by intro h;have:=guard.2 h;omega
   obtain ⟨_,hp',hx'⟩:=act
   change 0<p%d at hp';change p%d ≤ s.width at hx'
   have t:p%d=p%d-1+1:=by omega
   have hs:ix d (p/d) (p%d-1+1)=p:=by rw [←t,ir]
   have ht:= (c (p/d) (p%d-1) hy (by omega)).1 (by omega)
   have hv:(s.core f (p/d) (p%d-1)).e=1:=by
     change f.e (ix d (p/d) (p%d-1+1))=1
     rw [hs,e]
   have hq':ix d (p/d) (p%d-1+1+1)=p+1:=by rw [iright,hs]
   have h1:=s.widen_mid C (p/d) (p%d-1) (by omega)
   have h2:=s.widen_mid C (p/d) (p%d-1+1) (by omega)
   rw [hs] at h1
   rw [hq'] at h2
   exact h1.trans ((ht hv).trans h2.symm)
 · have hq':ix d (p/d+1) (p%d)=p+d:=by rw [ibot,ir]
   have hy':p/d+1<s.rowsN:=by
     have t:=idiv (d:=d) (h:=s.rowsN) (p:=ix d (p/d+1) (p%d)) (by rw [hq'];exact rd ▸ hq)
     rwa [iy hx] at t
   have v:s.widen C p=s.rim C (p/d) (p%d):=rfl
   have z:s.widen C (p+d)=s.rim C (p/d+1) (p%d):=by rw [←hq'];exact s.widen_at _ _ _ hx
   rw [v,z,rim,rim]
   split <;> rename_i a
   · apply (c _ _ hy (by omega)).2 hy'
     change f.s (ix d (p/d) (p%d-1+1))=1
     rw [Nat.sub_add_cancel a.1,ir,e]
   · rfl
lemma widen_pin (s:Style) (C:Dye) (v:Bool) :
 (s.pins v).map (s.widen C)=seg (C (if v then 0 else s.rowsN-1)) 0 s.width := by
 rw [pin_center]
 apply List.map_congr_left
 intro x hx
 have r:=List.mem_range'.mp hx
 exact s.widen_mid _ _ _ (by omega)
lemma core_through (s:Style) (f:Flow) (i:ℕ) (ok:s.marked i f)
 (a b:Row) : s.Through f a b ↔
 ∃C:Dye, Hue (s.core f) s.rowsN s.width C ∧
   seg (C 0) 0 s.width=a ∧ seg (C (s.rowsN-1)) 0 s.width=b := by
 constructor
 · rintro ⟨C,c,rfl,rfl⟩
   exact ⟨_,s.center_hue f c,(s.pin_center C true).symm,(s.pin_center C false).symm⟩
 · rintro ⟨C,c,rfl,rfl⟩
   exact ⟨_,s.widen_color f i ok C c,s.widen_pin C true,s.widen_pin C false⟩
lemma core_solid (s:Style) (f:Flow) (i:ℕ) (ok:s.marked i f)
 (C:Dye) (c:Hue (s.core f) s.rowsN s.width C) (z:Bool)
 (a:seg (C 0) 0 s.width=same s.width z)
 (b:seg (C (s.rowsN-1)) 0 s.width=same s.width z) :
 ∀ y x, y<s.rowsN → x<s.width → C y x=z := by
 intro y x hy hx
 rw [←s.widen_mid C y x hx]
 apply s.interior i f ok _ (s.widen_color f i ok C c) z
 · intro v
   rw [widen_pin]
   cases v
   · exact b
   · exact a
 · have h:x+1<s.width+2:=by omega
   exact ⟨s.boundsN.2.2.2.2.2.symm ▸ ib hy h,by rw [iz h];omega,by rw [iz h];omega⟩
lemma core_bot (s:Style) (f:Flow) (i:ℕ) (ok:s.marked i f)
 (x:ℕ) (hx:x<s.width) : (s.core f (s.rowsN-1) x).s=1 :=
 (s.localBox f i ok).bot (x+1) (by omega)
lemma core_edge (s:Style) (f:Flow) (i:ℕ) (ok:s.marked i f)
 (y:ℕ) (hy:y<s.rowsN) : (s.core f y (s.width-1)).e=0 := by
 have :=s.boundsN
 have hx:s.width-1+1<s.width+2:=by omega
 exact (s.guard_of_marked i f ok _ (s.boundsN.2.2.2.2.2.symm ▸ ib hy hx)).2 (by rw [iz hx];omega)
end PS.Style
end

section
namespace PS.Rim
open OMA.S_b2_clopen_01104 Tile
open CycleRotationBridge (idx pose_unique pose_matches)
open CycleRoute (rev code forward backward lift_edge)
abbrev V (a b:ℕ) := Fin a × Fin b
variable {a b:ℕ} {p q r:V a b} {d e:Dir} {F:Mesh} {L:Ink}
def Port (c:Cut) : Dir → ℕ
 | .N => c.n | .E => c.e | .S => c.s | .W => c.w
def joint (d e:Dir) : Cut :=
 let f (k:Dir) := if k=d ∨ k=e then 1 else 0
 ⟨f .N,f .W,f .E,f .S,min (idx d) (idx e),max (idx d) (idx e)⟩
def good (c:Cut) := Pairing c.n c.w c.e c.s c.i c.j
lemma joint_good (d e:Dir) (hne:d≠e) : good (joint d e) := by
 cases d <;> cases e <;> first | contradiction | unfold good Pairing; decide
lemma joint_eq (c:Cut) (h:good c) : ∃d e,d≠e ∧ c=joint d e := by
 rcases c with ⟨n,w,e,s,i,j⟩
 change Pairing n w e s i j at h
 rcases h with (h|h|h|h|h|h) <;> rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
 · exact ⟨.N,.W,by decide,rfl⟩
 · exact ⟨.N,.S,by decide,rfl⟩
 · exact ⟨.N,.E,by decide,rfl⟩
 · exact ⟨.E,.W,by decide,rfl⟩
 · exact ⟨.S,.W,by decide,rfl⟩
 · exact ⟨.E,.S,by decide,rfl⟩
lemma joint_port (k d e:Dir) : Port (joint d e) k=1 ↔ k=d ∨ k=e := by
 cases k <;> simp [Port,joint] <;> tauto
lemma bit (c:Cut) (h:good c) (k:Dir) : Port c k=0 ∨ Port c k=1 := by
 obtain ⟨d,e,_,rfl⟩ := joint_eq c h
 cases k <;> simp only [joint,Port] <;> split <;> simp
abbrev cut (F:Mesh) (p:V a b) := F p.1.val p.2.val
def edge (F:Mesh) (p:V a b) (d:Dir) := Port (cut F p) d=1
abbrev lab (L:Ink) (p:V a b) := face (L p.1.val p.2.val)
def aim (L:Ink) (p:V a b) (d:Dir) :=
 angle (L p.1.val p.2.val) (idx d) (adjInk L p.1.val p.2.val (idx d))
lemma fee_joint (L:Ink) (p:V a b) (d e:Dir) :
 fee L p.1 p.2 (joint d e)=score (aim L p d) (aim L p e) := by
 dsimp only [fee,joint,aim]
 rcases le_total (idx d) (idx e) with h|h
 · rw [min_eq_left h,max_eq_right h]
 · rw [min_eq_right h,max_eq_left h]
   suffices ∀x y:ℕ, score x y=score y x from this _ _
   intro x y
   simp only [score,Bool.or_eq_true,beq_iff_eq]
   split_ifs <;> omega
lemma rev2 (d:Dir) : rev (rev d)=d := by cases d <;> rfl
lemma back (h:Adjacent p q d) : Adjacent q p (rev d) := by
 cases d <;> simp only [Adjacent,stepCell,rev,Prod.mk.injEq] at * <;> constructor <;> omega
lemma different (h:Adjacent p q d) : p≠q := by
 rintro rfl
 cases d <;> simp only [Adjacent,stepCell,Prod.mk.injEq] at h <;> omega
lemma dir_eq (h:Adjacent p q d) (g:Adjacent p q e) : d=e := by
 cases d <;> cases e <;> simp only [Adjacent,stepCell,Prod.mk.injEq] at * <;> first | rfl | omega
lemma loc_eq (h:Adjacent p q d) (g:Adjacent p r d) : q=r := by
 have e := h.symm.trans g
 simp only [Prod.mk.injEq,Int.ofNat_inj] at e
 exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
lemma val_ne (x y:ℕ) (h:1≤x ∧ x≤6) (g:1≤y ∧ y≤6) (d:Dir) :
 angle x (idx d) y = code (face x) (face y) d := by
 have e (x:ℕ) (h:1≤x ∧ x≤6) : CycleRotationBridge.face (face x)=x := by
   obtain ⟨h1,h2⟩ := h
   interval_cases x <;> rfl
 rw [code,e x h,e y g]
 rfl
lemma read_aim (dig:Digits L a b) (h:Adjacent p q d) :
 aim L p d=code (lab L p) (lab L q) d := by
 have f : adjInk L p.1 p.2 (idx d)=L q.1 q.2 := by
   cases d <;> simp only [idx,adjInk,Adjacent,stepCell,Prod.mk.injEq] at * <;> congr 1 <;> omega
 rw [aim,f]
 exact val_ne _ _ (dig _ _ p.1.isLt p.2.isLt) (dig _ _ q.1.isLt q.2.isLt) d
lemma adj_N (p q:V a b) : Adjacent p q .N ↔ p.1.val=q.1.val+1 ∧ p.2.val=q.2.val := by
 simp only [Adjacent,stepCell,Prod.mk.injEq]; omega
lemma adj_W (p q:V a b) : Adjacent p q .W ↔ p.1.val=q.1.val ∧ p.2.val=q.2.val+1 := by
 simp only [Adjacent,stepCell,Prod.mk.injEq]; omega
lemma adj_E (p q:V a b) : Adjacent p q .E ↔ p.1.val=q.1.val ∧ p.2.val+1=q.2.val := by
 simp only [Adjacent,stepCell,Prod.mk.injEq]; omega
lemma adj_S (p q:V a b) : Adjacent p q .S ↔ p.1.val+1=q.1.val ∧ p.2.val=q.2.val := by
 simp only [Adjacent,stepCell,Prod.mk.injEq]; omega
end PS.Rim
end

section
namespace PS.Rim
open OMA.S_b2_clopen_01104
open CycleRoute (rev)
variable {a b:ℕ} {p q:V a b} {d:Dir} {F:Mesh} {L:Ink}

lemma align (h:Base F a b L) (u:Adjacent p q d) :
 Port (cut F p) d=Port (cut F q) (rev d) := by
 have E {v w:V a b} (u:Adjacent v w .E) : (cut F v).e=(cut F w).w := by
   obtain ⟨y,x⟩ := (adj_E ..).mp u
   simp only [cut,←y,←x]
   exact h.ew _ _ v.1.isLt (by omega)
 have S {v w:V a b} (u:Adjacent v w .S) : (cut F v).s=(cut F w).n := by
   obtain ⟨y,x⟩ := (adj_S ..).mp u
   simp only [cut,←y,←x]
   exact h.sn _ _ (by omega) v.2.isLt
 cases d
 · exact (S (back u)).symm
 · exact S u
 · exact E u
 · exact (E (back u)).symm

lemma exists_next (h:Base F a b L) (hd:edge F p d) : ∃q, Adjacent p q d := by
 cases d <;> simp only [edge,Port,cut] at hd
 · have hy : p.1.val≠0 := by
     intro e; rw [e,h.north _ p.2.isLt] at hd; contradiction
   exact ⟨(⟨p.1.val-1,by omega⟩,p.2),(adj_N ..).mpr ⟨by dsimp;omega,rfl⟩⟩
 · have hy : p.1.val≠a-1 := by
     intro e; rw [e,h.south _ p.2.isLt] at hd; contradiction
   exact ⟨(⟨p.1.val+1,by omega⟩,p.2),(adj_S ..).mpr ⟨rfl,rfl⟩⟩
 · have hx : p.2.val≠b-1 := by
     intro e; rw [e,h.east _ p.1.isLt] at hd; contradiction
   exact ⟨(p.1,⟨p.2.val+1,by omega⟩),(adj_E ..).mpr ⟨rfl,rfl⟩⟩
 · have hx : p.2.val≠0 := by
     intro e; rw [e,h.west _ p.1.isLt] at hd; contradiction
   exact ⟨(p.1,⟨p.2.val-1,by omega⟩),(adj_W ..).mpr ⟨rfl,by dsimp;omega⟩⟩

lemma hue_step (h:Base F a b L) {C:Dye} (hC:Hue F a b C)
 (u:Adjacent p q d) (hd:edge F p d) : C p.1 p.2=C q.1 q.2 := by
 have hx {v w:V a b} (u:Adjacent v w .E) (t:edge F v .E) : C v.1 v.2=C w.1 w.2 := by
   obtain ⟨y,x⟩ := (adj_E ..).mp u
   rw [←y,←x]
   exact (hC _ _ v.1.isLt v.2.isLt).1 (by omega) t
 have hy {v w:V a b} (u:Adjacent v w .S) (t:edge F v .S) : C v.1 v.2=C w.1 w.2 := by
   obtain ⟨y,x⟩ := (adj_S ..).mp u
   rw [←y,←x]
   exact (hC _ _ v.1.isLt v.2.isLt).2 (by omega) t
 have he : edge F q (rev d) := (align h u).symm.trans hd
 cases d
 · exact (hy (back u) he).symm
 · exact hy u hd
 · exact hx u hd
 · exact (hx (back u) he).symm

def more (F:Mesh) (L:Ink) (a b:ℕ) := ∀ (p:V a b) (d:Dir), edge F p d →
 ∃q, Adjacent p q d ∧ edge F q (rev d) ∧ lab L p≠lab L q
lemma base (ha:3≤a) (hb:3≤b) (turn:∀p:V a b,good (cut F p))
 (go:more F L a b) : Base F a b L := by
 have chk {p q:V a b} {d:Dir} (h:Adjacent p q d) (hd:edge F p d) :
     edge F q (rev d) ∧ lab L p≠lab L q := by
   obtain ⟨r,f,h'⟩ := go p d hd
   exact loc_eq f h ▸ h'
 have eq {p q:V a b} {d:Dir} (h:Adjacent p q d) :
     Port (cut F p) d=Port (cut F q) (rev d) := by
   rcases bit _ (turn p) d with z|u
   · rcases bit _ (turn q) (rev d) with v|v
     · exact z.trans v.symm
     · have a' := (chk (back h) v).1
       rw [rev2] at a'
       exact Eq.trans a' v.symm
   · exact u.trans (chk h u).1.symm
 have blocked (p:V a b) (d:Dir) (u:∀q, ¬ Adjacent p q d) : Port (cut F p) d=0 := by
   rcases bit _ (turn p) d with z|e
   · exact z
   obtain ⟨q,r,_⟩ := go p d e
   exact (u q r).elim
 refine ⟨fun y x hy hx=>turn (⟨y,hy⟩,⟨x,hx⟩),?_,?_,?_,?_,?_,?_,?_⟩
 · intro y x hy hx
   exact eq ((adj_E ((⟨y,hy⟩,⟨x,by omega⟩):V a b) (⟨y,hy⟩,⟨x+1,hx⟩)).mpr ⟨rfl,rfl⟩)
 · intro y x hy hx
   exact eq ((adj_S ((⟨y,by omega⟩,⟨x,hx⟩):V a b) (⟨y+1,hy⟩,⟨x,hx⟩)).mpr ⟨rfl,rfl⟩)
 · intro y hy
   apply blocked (⟨y,hy⟩,⟨0,by omega⟩) .W
   intro q; rw [adj_W]; dsimp;omega
 · intro y hy
   apply blocked (⟨y,hy⟩,⟨b-1,by omega⟩) .E
   intro q; rw [adj_E]; dsimp;omega
 · intro x hx
   apply blocked (⟨0,by omega⟩,⟨x,hx⟩) .N
   intro q; rw [adj_N]; dsimp;omega
 · intro x hx
   apply blocked (⟨a-1,by omega⟩,⟨x,hx⟩) .S
   intro q; rw [adj_S]; dsimp;omega
 · intro y x hy hx he
   have t := chk ((adj_E ((⟨y,hy⟩,⟨x,by omega⟩):V a b) (⟨y,hy⟩,⟨x+1,hx⟩)).mpr ⟨rfl,rfl⟩) he
   exact fun e => t.2 (congrArg face e)
end PS.Rim
end

section
namespace PS
open OMA.S_b2_clopen_01104
open CycleRotationBridge (idx pose_unique pose_matches)
open CycleRoute (rev code forward backward lift_edge)
namespace Rim
variable {a b:ℕ} {p q:V a b} {d:Dir} {F:Mesh} {L:Ink}
def clip (ha:3≤a) (hb:3≤b) (y x:ℕ) : V a b :=
 (⟨y%a,Nat.mod_lt _ (by omega)⟩,⟨x%b,Nat.mod_lt _ (by omega)⟩)
lemma clip_eq (ha:3≤a) (hb:3≤b) (p:V a b) : clip ha hb p.1 p.2=p :=
 Prod.ext (Fin.ext (Nat.mod_eq_of_lt p.1.isLt)) (Fin.ext (Nat.mod_eq_of_lt p.2.isLt))
def net (h:Base F a b L) : SimpleGraph (V a b) where
 Adj p q := ∃d, Adjacent p q d ∧ edge F p d
 symm := by
   constructor
   rintro p q ⟨d,u,t⟩
   exact ⟨rev d,back u,(align h u).symm.trans t⟩
 loopless := by
   constructor
   rintro p ⟨d,u,_⟩
   exact different u rfl
lemma degree (h:Base F a b L) (p:V a b) : ((net h).neighborSet p).ncard=2 := by
 obtain ⟨d,e,ne,he⟩ := joint_eq _ (h.turn _ _ p.1.isLt p.2.isLt)
 have both (k:Dir) : edge F p k ↔ k=d ∨ k=e := by
   unfold edge cut
   rw [he,joint_port]
 obtain ⟨q,u⟩ := exists_next h ((both d).mpr (Or.inl rfl))
 obtain ⟨r,v⟩ := exists_next h ((both e).mpr (Or.inr rfl))
 have sep : q≠r := by rintro rfl; exact ne (dir_eq u v)
 suffices (net h).neighborSet p={q,r} by rw [this,Set.ncard_pair sep]
 ext w
 change (∃k, Adjacent p w k ∧ edge F p k) ↔ w=q ∨ w=r
 constructor
 · rintro ⟨k,f,hk⟩
   rcases (both k).mp hk with rfl|rfl
   · exact Or.inl (loc_eq f u)
   · exact Or.inr (loc_eq f v)
 · rintro (rfl|rfl)
   · exact ⟨d,u,(both d).mpr (Or.inl rfl)⟩
   · exact ⟨e,v,(both e).mpr (Or.inr rfl)⟩
lemma one (ha:3≤a) (hb:3≤b) (h:Base F a b L) (s:Solid F a b) : OneColor (net h) := by
 intro C hc p q
 let f := fun y x => C (clip ha hb y x)
 have hue : Hue F a b f := by
   intro y x hy hx
   constructor
   · intro u e
     apply hc
     refine ⟨.E,(adj_E ..).mpr ?_,?_⟩ <;>
       simp only [clip,edge,cut,Port,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt u,e,and_self]
   · intro u e
     apply hc
     refine ⟨.S,(adj_S ..).mpr ?_,?_⟩ <;>
       simp only [clip,edge,cut,Port,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt u,e,and_self]
 obtain ⟨z,hz⟩ := s f hue
 simpa only [f,clip_eq] using (hz _ _ p.1.isLt p.2.isLt).trans (hz _ _ q.1.isLt q.2.isLt).symm

def Fits (L:Ink) (F:Mesh) (p:V a b) (D:Die) :=
 IsValidDie D ∧ D.top=lab L p ∧ ∀d, edge F p d → aim L p d=CycleRotationBridge.angle D

lemma fit (dig:Digits L a b) (h:Base F a b L)
 (ok:∀y x,y<a→x<b→fee L y x (F y x)=0) (p:V a b) : ∃D,Fits L F p D := by
 obtain ⟨d,e,_,he⟩ := joint_eq _ (h.turn _ _ p.1.isLt p.2.isLt)
 have both (k:Dir) : edge F p k ↔ k=d ∨ k=e := by
   unfold edge cut
   rw [he,joint_port]
 obtain ⟨q,u⟩ := exists_next h ((both d).mpr (Or.inl rfl))
 have v := ok _ _ p.1.isLt p.2.isLt
 rw [he,fee_joint L p] at v
 have bd : aim L p d≤4 := by dsimp only [aim,Tile.angle]; split_ifs <;> omega
 simp only [score,Bool.or_eq_true,beq_iff_eq] at v
 have hv : aim L p d<4 ∧ aim L p d=aim L p e := by split_ifs at v <;> omega
 have eq := read_aim dig u
 obtain ⟨D,i,t,r⟩ := lift_edge (eq ▸ hv.1 : code (lab L p) (lab L q) d<4)
 refine ⟨D,i,t,?_⟩
 have g := forward i d
 rw [r,t,←eq] at g
 intro k hk
 rcases (both k).mp hk with rfl|rfl
 · exact g
 · exact hv.2.symm.trans g

lemma along {D E:Die} (dig:Digits L a b) (h:Base F a b L)
 (δ:Fits L F p D) (η:Fits L F q E) (u:Adjacent p q d) (t:edge F p d) :
 roll D d=E := by
 have c := (read_aim dig u).symm.trans (δ.2.2 d t)
 have c' := (read_aim dig (back u)).symm.trans (η.2.2 _ ((align h u).symm.trans t))
 obtain ⟨D',i,t',r⟩ := lift_edge (c.trans_lt (pose_matches δ.1 d).1)
 have g := forward i d
 have f := backward i d
 rw [r,t'] at g f
 have e := pose_unique δ.1 i (δ.2.1.trans t'.symm) (c.symm.trans g)
 rw [e]
 exact pose_unique (.step d i) η.1 (r.trans η.2.1.symm) (f.symm.trans c')
end Rim
open Rim
variable {a b:ℕ} {L:Ink}
lemma make_cycle (ha:3≤a) (hb:3≤b) (dig:Digits L a b)
 {F:Mesh} (h:Base F a b L) (s:Solid F a b) (ok:∀y x, y<a → x<b → fee L y x (F y x)=0) :
 HasRollCycle a b (fun v=>face (L v.1 v.2)) := by
 choose D hd using fit dig h ok
 refine from_graph ((show 2≤3*3 by decide).trans (Nat.mul_le_mul ha hb)) _
    (net h) (degree h) (one ha hb h s) D (fun p=>⟨(hd p).1,(hd p).2.1⟩) ?_
 rintro p q ⟨d,u,t⟩
 exact ⟨d,u,along dig h (hd p) (hd q) u t⟩
end PS
end

section
namespace PS
open Tile OMA.S_b2_clopen_01104 Rim
open CycleRotationBridge (idx pose_unique pose_matches)
open CycleRoute (rev code forward backward lift_edge)
variable {a b:ℕ} {L:Ink}
private lemma changes (D:Die) (v:IsValidDie D) (k:Dir) : D.top≠(roll D k).top := by
 have h : ∀ i:Fin 24, ∀ j:Fin 4, (CycleRotationBridge.sample i).top ≠
    (roll (CycleRotationBridge.sample i) (CycleRotationBridge.turn j)).top := by decide +kernel
 obtain ⟨i,rfl⟩ := CycleRotationBridge.inSamples v
 cases k
 · exact h i 0
 · exact h i 2
 · exact h i 1
 · exact h i 3
private lemma mark_le (x y:ℕ) (l:x<4) (r:y<4) (P:Prop) [Decidable P] (h:¬P→x=y) :
 score x y ≤ if P then 1 else 0 := by
 simp only [score,Bool.or_eq_true,beq_iff_eq]
 by_cases m:P
 · rw [if_pos m]; split_ifs <;> omega
 · rw [if_neg m]; have := h m; split_ifs <;> omega
lemma read_cycle (ha:3≤a) (hb:3≤b) (dig:Digits L a b)
 (h:HasRollCycle a b (fun v=>face (L v.1 v.2))) :
 ∃ F:Mesh, Base F a b L ∧ Solid F a b ∧
  ∃p q:ℕ, ∀y x, y<a → x<b → fee L y x (F y x) ≤ if y=p ∧ x=q then 1 else 0 := by
 obtain ⟨S,z,D,d,mono,hv⟩ := gap ((show 2<3*3 by decide).trans_le (Nat.mul_le_mul ha hb)) _ h
 have val (p:V a b) := (hv p).2.1
 have top (p:V a b) : (D p).top=lab L p := (hv p).2.2.1
 have step (p:V a b) : Adjacent p (S p) (d p) := (hv p).2.2.2.1
 have land (p:V a b) : (roll (D p) (d p)).top=lab L (S p) := (hv p).2.2.2.2.1
 have neq (p:V a b) : lab L p≠lab L (S p) := by
   rw [←top p,←land p]
   exact changes _ (val _) _
 let e (p:V a b) := rev (d (S.symm p))
 have prev (p:V a b) : Adjacent p (S.symm p) (e p) := by
   simpa only [Equiv.apply_symm_apply] using back (step (S.symm p))
 have diff (p:V a b) : d p≠e p := by
   intro he
   have eq := step p
   rw [he] at eq
   have bad := congrArg S (loc_eq eq (prev p))
   rw [Equiv.apply_symm_apply] at bad
   exact (hv p).1 bad
 let F : Mesh := fun y x => joint (d (clip ha hb y x)) (e (clip ha hb y x))
 have fc (p:V a b) : cut F p=joint (d p) (e p) := by simp only [cut,F,clip_eq]
 have active (p:V a b) (k:Dir) : edge F p k ↔ k=d p ∨ k=e p := by rw [edge,fc,joint_port]
 have valid (p:V a b) : good (cut F p) := by rw [fc]; exact joint_good _ _ (diff p)
 have go : more F L a b := by
   intro p k hk
   rcases (active p k).mp hk with h|h <;> subst k
   · refine ⟨S p,step p,(active _ _).mpr (Or.inr ?_),neq p⟩
     simp only [e,Equiv.symm_apply_apply]
   · refine ⟨S.symm p,prev p,(active _ _).mpr (Or.inl (rev2 _)),?_⟩
     simpa only [Equiv.apply_symm_apply] using (neq (S.symm p)).symm
 have bh := base ha hb valid go
 refine ⟨F,bh,?_,z.1,z.2,?_⟩
 · intro C hc
   have eq := mono (fun p=>C p.1 p.2) fun p=>hue_step bh hc (step p) ((active p _).mpr (Or.inl rfl))
   exact ⟨C z.1 z.2,fun y x hy hx => eq (⟨y,hy⟩,⟨x,hx⟩)⟩
 intro y x hy hx
 let p : V a b := (⟨y,hy⟩,⟨x,hx⟩)
 change fee L p.1 p.2 (cut F p) ≤ _
 have f := forward (val p) (d p)
 rw [top,land] at f
 have g := backward (val (S.symm p)) (d (S.symm p))
 rw [top,land,Equiv.apply_symm_apply] at g
 rw [fc,fee_joint L p,read_aim dig (step p),read_aim dig (prev p),f]
 unfold e
 rw [g]
 apply mark_le _ _ (pose_matches (val p) .N).1 (pose_matches (.step (d (S.symm p)) (val _)) .N).1
 intro ne
 have nn : S (S.symm p) ≠ z := by
   rw [Equiv.apply_symm_apply]
   exact fun u=>ne ⟨congrArg (fun q:V a b=>q.1.val) u,congrArg (fun q:V a b=>q.2.val) u⟩
 rw [(hv (S.symm p)).2.2.2.2.2 nn,Equiv.apply_symm_apply]
end PS
end

section
namespace PS.Style
open Tile
def glyph (s:Style) (i y j:ℕ) :=
 s.labels i / 10^(ix (s.width+2) y j)%10
def off (s:Style) (i y j:ℕ) :=
 if 0<y ∧ y ≤ s.rowsN ∧ 0<j ∧ j ≤ s.width then s.tile (i%4) (y-1) (j-1)
 else (bg (y+3) (i+j+3)).1
variable (s:Style) (i:ℕ)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma decode {y j:ℕ} (hy:y < s.rowsN+2) (hj:j < s.width+2) :
 s.glyph i y j=s.off i y j := by
 have t : ∀ p:Fin 4, ∀ y:Fin 19, ∀ j:Fin 7,
   y.val < s.rowsN+2 → j.val < s.width+2 → s.glyph p y j=s.off p y j := by
    cases s <;> rename_i b <;> cases b <;> decide +kernel
 have h := s.boundsN
 have v := t ⟨i%4,by omega⟩ ⟨y,by omega⟩ ⟨j,by omega⟩ hy hj
 simpa only [glyph,labels,off,bg,Nat.mod_mod,Nat.add_assoc,Nat.mod_add_mod] using v
def Skin (t w:ℕ) (L:Ink) :=
 ∀ y j, y < s.rowsN+2 → j < s.width+2 → 0 < i+j → i+j≤w →
 L (t-1+y) (i+j-1)=s.glyph i y j
lemma skin {w:ℕ} (p:List Gate) (g:Gate) (q:List Gate)
 (e:site w (g,false)=(i,s)) :
 s.Skin i (start p) w (printed w (p++g::q)) := by
 have mt := start_mod p
 have ht := start_le p
 have z := span_rows w g
 rw [e] at z
 change span g=s.rowsN+3 at z
 intro y j hy hj lj _
 rw [decode _ _ hy hj,off]
 cases y with
 | zero =>
   rw [Nat.add_zero, printed_before]
   simp only [Nat.lt_irrefl,false_and,if_false]
   exact congrArg Prod.fst (bg_mod rfl (by omega))
 | succ y =>
   rw [show start p-1+(y+1)=start p+y by omega,printed_here _ _ _ _ _ (by omega),e]
   change s.band i y (i+j-1)=_
   unfold band
   split_ifs <;> first | omega | exact congrArg Prod.fst (bg_mod (by omega) (by omega)) | congr 1 <;> omega
def shift (s:Style) (i y j:ℕ) : ℕ→ℕ
 | 0 => s.glyph i y j
 | 1 => s.glyph i (y+1) (j+1)
 | 2 => s.glyph i (y+2) j
 | _ => s.glyph i (y+1) (j-1)
def bill (y j:ℕ) (v:Cut) :=
 let aim (d:ℕ) := angle (s.glyph i (y+1) j) d (s.shift i y j d)
 score (aim v.i) (aim v.j)
end PS.Style
end

section
namespace PS.Style
open Tile
variable (s:Style) (i:ℕ)
lemma bill_cost (y j:ℕ) (v:Cut) (tw:turn v) (bw:j=0 → v.w=0) :
 s.bill i y j v=cost (s.labels i) (s.width+2) (ix (s.width+2) y j) v.i v.j := by
 obtain ⟨a,b,c,d,u,v⟩:=v
 simp only [turn,Pairing] at tw
 change j=0 → b=0 at bw
 rcases tw with (⟨_,rfl,_,_,rfl,rfl⟩|⟨_,rfl,_,_,rfl,rfl⟩|⟨_,rfl,_,_,rfl,rfl⟩|
   ⟨_,rfl,_,_,rfl,rfl⟩|⟨_,rfl,_,_,rfl,rfl⟩|⟨_,rfl,_,_,rfl,rfl⟩)
 all_goals simp only [bill,glyph,shift,cost,score,ibot,iright,show ix (s.width+2) y j+1+(s.width+2)=ix (s.width+2) y j+(s.width+2)+1 by omega]
 all_goals
   rw [show ix (s.width+2) y (j-1)+(s.width+2)=ix (s.width+2) y j+(s.width+2)-1 by unfold ix;omega]
variable {s:Style} {i t b:ℕ} {L:Ink}
lemma Skin.pay (k:s.Skin i t b L) (ht:0<t) {y j:ℕ} (hy:y < s.rowsN) (hj:j < s.width+2)
 (jl:0 < i+j) (jr:i+j≤b) (v:Cut) (tw:turn v)
 (wl:i+j=1 ∨ j=0 → v.w=0) (er:i+j=b ∨ j+1=s.width+2 → v.e=0) :
 s.bill i y j v=fee L (t+y) (i+j-1) v := by
 have c := k (y+1) j (by omega) hj jl jr
 rw [show t-1+(y+1)=t+y by omega] at c
 have n := k y j (by omega) hj jl jr
 rw [show t-1+y=t+y-1 by omega] at n
 have u := k (y+2) j (by omega) hj jl jr
 rw [show t-1+(y+2)=t+y+1 by omega] at u
 have l (h:v.w=1) : L (t+y) (i+j-1-1)=s.glyph i (y+1) (j-1) := by
   rw [show t+y=t-1+(y+1) by omega, show i+j-1-1=i+(j-1)-1 by omega]
   exact k _ _ (by omega) (by omega) (by omega) (by omega)
 have r (h:v.e=1) : L (t+y) (i+j-1+1)=s.glyph i (y+1) (j+1) := by
   rw [show t+y=t-1+(y+1) by omega, show i+j-1+1=i+(j+1)-1 by omega]
   exact k _ _ (by omega) (by omega) (by omega) (by omega)
 obtain ⟨a,b,c',d,p,q⟩:=v
 simp only [turn,Pairing] at tw
 rcases tw with (⟨_,rfl,rfl,_,rfl,rfl⟩|⟨_,rfl,rfl,_,rfl,rfl⟩|⟨_,rfl,rfl,_,rfl,rfl⟩|
   ⟨_,rfl,rfl,_,rfl,rfl⟩|⟨_,rfl,rfl,_,rfl,rfl⟩|⟨_,rfl,rfl,_,rfl,rfl⟩)
 all_goals
  simp only [bill,shift,fee,adjInk,c,n,u]
  all_goals first | rw [l rfl,r rfl] | rw [r rfl] | rw [l rfl] | rfl
set_option maxHeartbeats 10000000 in
lemma ghost (s:Style) (i:ℕ) {y j:ℕ} (hy:y < s.rowsN) (hj:j=0 ∨ j=s.width+1) :
 s.bill i y j vertical=0 := by
 have t : ∀ p:Fin 4, ∀y:Fin 17, y.val < s.rowsN →
   s.bill p y 0 vertical=0 ∧ s.bill p y (s.width+1) vertical=0 := by
   cases s <;> rename_i b <;> cases b <;> decide +kernel
 have h := s.boundsN
 have v := t ⟨i%4,by omega⟩ ⟨y,by omega⟩ hy
 rcases hj with rfl|rfl
 · simpa only [bill,shift,glyph,labels,Nat.mod_mod] using v.1
 · simpa only [bill,shift,glyph,labels,Nat.mod_mod] using v.2
end PS.Style
end

section
namespace PS.Read
open Tile
variable {F:Mesh} {a w t i m h:ℕ} {L:Ink}
def pad (F:Mesh) (w t i:ℕ) : Mesh := fun y j =>
 if 0 < i+j ∧ i+j≤w then F (t+y) (i+j-1) else vertical
def outside (F:Mesh) (w t i m h:ℕ) :=
 ∀ y x, y<h → x<w → (x+1 < i ∨ i+m<x) → F (t+y) x=vertical
lemma boxPad (b:Base F a w L) (hi:t+h<a) (hh:0<h) (fit:i+m≤w)
 (sn:∀x,x<w → (F t x).n=1 ∧ (F (t+(h-1)) x).s=1)
 (side:outside F w t i m h) : Box (m+2) h (pad F w t i) := by
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 · intro y j hy hj
   unfold pad
   split
   · exact b.turn _ _ (by omega) (by omega)
   · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
 · intro y j hy hj
   have ht:t+y<a := by omega
   unfold pad
   split_ifs with u v
   · rw [b.ew (t+y) (i+j-1) ht (by omega),show i+j-1+1=i+(j+1)-1 by omega]
   · rw [show i+j-1=w-1 by omega,b.east _ ht]; rfl
   · rw [show i+(j+1)-1=0 by omega,b.west _ ht]; rfl
   · rfl
 · intro y j hy hj
   unfold pad
   split
   · rw [b.sn (t+y) _ (by omega) (by omega),Nat.add_assoc]
   · rfl
 · intro j hj
   unfold pad
   split
   · exact (sn _ (by omega)).1
   · rfl
 · intro j hj
   unfold pad
   split
   · exact (sn _ (by omega)).2
   · rfl
 · intro y hy
   unfold pad
   split
   · by_cases e:i=1
     · rw [show i+0-1=0 by omega]; exact b.west _ (by omega)
     rw [show i+0-1=(i-2)+1 by omega,←b.ew _ _ (by omega) (by omega),
        side _ _ hy (by omega) (by omega)]
     rfl
   · rfl
 · intro y hy
   unfold pad
   split
   · by_cases e:i+m+1=w
     · rw [show i+(m+2-1)-1=w-1 by omega]; exact b.east _ (by omega)
     rw [b.ew _ _ (by omega) (by omega),side _ _ hy (by omega) (by omega)]
     rfl
   · rfl
end PS.Read
end

section
namespace PS.Read
open Tile
variable {F:Mesh} {a w t i:ℕ} {L:Ink}
lemma free (b:Base F a w L) (c:Solid F a w) (lo:0<t) (hi:t+17<a) (fit:i+5≤w)
 (side:outside F w t i 5 17) (z:Box 7 17 (pad F w t i)) :
 NoLoop (squash 7 (pad F w t i)) := by
 intro C good ht
 let f := squash 7 (pad F w t i)
 let D : Dye := fun y x => if t≤y ∧ y<t+17 ∧ i≤x+1 ∧ x+1 < i+7
    then C (ix 7 (y-t) (x+1-i)) else false
 have real {y x:ℕ} (u:t≤y ∧ y<t+17 ∧ i≤x+1 ∧ x+1 < i+7) (hx:x<w) :
   slot 7 f (y-t) (x+1-i)=F y x := by
   rw [show f=squash 7 (pad F w t i) from rfl,z.slot_squash (by omega) (by omega),
     pad,if_pos (by omega),show t+(y-t)=y by omega,show i+(x+1-i)-1=x by omega]
 have vac {y x:ℕ} (u:t≤y ∧ y<t+17) (hx:x<w) (v:x+1 < i ∨ i+5<x) : F y x=vertical := by
   simpa only [Nat.add_sub_of_le u.1] using side (y-t) x (by omega) hx v
 have hue : Hue F a w D := by
   intro y x hy hx
   constructor
   · intro he he'
     by_cases h:t≤y ∧ y<t+17
     · have l : i≤x+1 := by
         by_contra bad
         rw [vac h hx (by omega)] at he'
         contradiction
       have r : x+2 < i+7 := by
         by_contra bad
         rw [b.ew y x hy he,vac h he (by omega)] at he'
         contradiction
       rw [←real (by omega) hx] at he'
       dsimp only [D]
       rw [if_pos (by omega),if_pos (by omega)]
       exact good _ _ ⟨ib (h:=17) (by omega) (by omega),ib (h:=17) (by omega) (by omega),
        Or.inl ⟨he',by unfold ix;omega⟩⟩
     · dsimp only [D]; split_ifs <;> first | rfl | omega
   · intro hv hv'
     dsimp only [D]
     split_ifs with u v
     · rw [←real u hx] at hv'
       exact good _ _ ⟨ib (h:=17) (by omega) (by omega),ib (h:=17) (by omega) (by omega),
         Or.inr ⟨hv',by unfold ix;omega⟩⟩
     · apply ht _ (ib (h:=17) (by omega) (by omega)); unfold ix; omega
     · symm; apply ht _ (ib (h:=17) (by omega) (by omega)); unfold ix; omega
     · rfl
 obtain ⟨u,hu⟩ := c D hue
 have zero := hu 0 0 (by omega) (by omega)
 dsimp only [D] at zero
 rw [if_neg (by omega)] at zero
 have all (y j:ℕ) (hy:y<17) (hj:j<7) : C (ix 7 y j)=false := by
   by_cases v:0 < i+j ∧ i+j≤w
   · have hh := (hu (t+y) (i+j-1) (by omega) (by omega)).trans zero.symm
     dsimp only [D] at hh
     rw [if_pos (by omega),show t+y-t=y by omega,show i+j-1+1-i=j by omega] at hh
     exact hh
   induction y with
   | zero => apply ht _ (ib (h:=17) (by omega) hj); unfold ix;omega
   | succ y ih =>
     have he : f.s (ix 7 y j)=1 := by
       change (slot 7 f y j).s=1
       rw [show f=squash 7 (pad F w t i) from rfl,z.slot_squash (by omega) hj,pad,if_neg v]
       rfl
     exact (good _ _ ⟨ib (h:=17) (by omega) hj,ib hy hj,Or.inr ⟨he,ibot ..⟩⟩).symm.trans (ih (by omega))
 intro p hp
 simpa only [ir] using all (p/7) (p%7) (by omega) (by omega)
end PS.Read
end

section
namespace PS.Read
open Tile
variable {F:Mesh} {a w t i:ℕ} {L:Ink}
private lemma total (g:ℕ→ℕ) (r:ℕ) (l:List ℕ) (nd:l.Nodup)
 (u:∀p,p∈l → g p ≤ if p=r then 1 else 0) : (l.map g).sum ≤ if r∈l then 1 else 0 := by
 induction l with
 | nil => simp
 | cons p l ih =>
   rw [List.nodup_cons] at nd
   have hp := u p (by simp)
   have hh := ih nd.2 (fun k hk => u k (by simp [hk]))
   rw [List.map_cons,List.sum_cons]
   by_cases e:p=r
   · subst p; simp [nd.1] at hp hh ⊢;omega
   · simp [e,Ne.symm e] at hp ⊢; omega

lemma costPad (s:Style) (b:Base F a w L) (lo:0<t) (hi:t+s.rowsN<a)
 (fit:i+s.width≤w) (skin:s.Skin i t w L)
 (z:Box (s.width+2) s.rowsN (pad F w t i))
 (err:∃p q:ℕ, ∀y x,y<a→x<w→fee L y x (F y x) ≤ if y=p ∧ x=q then 1 else 0) :
 let f := squash (s.width+2) (pad F w t i)
 errors f (s.labels i) (s.width+2) 0 s.n ≤ 1 := by
 intro f
 obtain ⟨p,q,u⟩ := err
 let d:=s.width+2
 have hd : 0<d := by dsimp [d];omega
 have n : s.n=d*s.rowsN := s.boundsN.2.2.2.2.2
 let r := ix d (p-t) (q+1-i)
 let g (k:ℕ) := cost (s.labels i) d k (f.i k) (f.j k)
 suffices ∀k,k∈List.range' 0 s.n → g k ≤ if k=r then 1 else 0 from
   (total g r _ (List.nodup_range' ..) this).trans (by split <;> omega)
 intro k hk
 have hk' : k<d*s.rowsN := by rw [←n];simpa using hk
 let y := k/d
 let j := k%d
 have hy : y<s.rowsN := idiv hk'
 have hj : j<s.width+2 := Nat.mod_lt k hd
 have slotE : mask d f k=pad F w t i y j := by
   have a := z.slot_squash hy hj
   change slot d f (k/d) (k%d)=_ at a
   rwa [slot,ir] at a
 have eq : g k=s.bill i y j (pad F w t i y j) := by
   rw [s.bill_cost i y j _ (z.pair y j hy hj) (fun h => h ▸ z.fst y hy)]
   rw [show ix (s.width+2) y j=k from ir d k,←slotE]
   rfl
 rw [eq]
 by_cases real:0 < i+j ∧ i+j≤w
 · have v : pad F w t i y j=F (t+y) (i+j-1) := if_pos real
   have wl : i+j=1 ∨ j=0 → (pad F w t i y j).w=0 := by
     rintro (h|h)
     · rw [v,h]; exact b.west _ (by omega)
     · rw [h,z.fst y hy]
   have er : i+j=w ∨ j+1=s.width+2 → (pad F w t i y j).e=0 := by
     rintro (h|h)
     · rw [v,h]; exact b.east _ (by omega)
     · rw [show j=s.width+2-1 by omega,z.lst y hy]
   rw [skin.pay lo hy hj real.1 real.2 _ (z.pair y j hy hj) wl er,v]
   apply (u _ _ (by omega) (by omega)).trans
   split
   · rename_i e
     have kr : k=r := by
       dsimp only [r];rw [←e.1,←e.2,Nat.add_sub_cancel_left,Nat.sub_add_cancel real.1,Nat.add_sub_cancel_left]
       exact (ir d k).symm
     rw [if_pos kr]
   · exact Nat.zero_le _
 · rw [pad,if_neg real,s.ghost i hy (by omega)]
   exact Nat.zero_le _
end PS.Read
end

section
namespace PS
open Tile
namespace Read
variable {F:Mesh} {a w t i:ℕ} {L:Ink}
lemma flat (v:Cut) (h:turn v) (u:v.w=0) (e:v.e=0) : v=vertical := by
 unfold turn Pairing at h
 apply Cut.fields <;> simp only [vertical] <;> omega
lemma guardSlot (s:Style) (i:ℕ) (f:Flow) (m:s.marked i f) {y j:ℕ}
 (hy:y<s.rowsN) (hj:j=0 ∨ j=s.width+1) :
 slot (s.width+2) f y j=vertical := by
 have e := s.boundsN
 have C : Box (s.width+2) s.rowsN (slot (s.width+2) f) := by
   cases s <;> exact boxed m.1 (by simp [Style.rowsN])
 have t := s.guard_of_marked i f m
 have r (j:ℕ) (h:j<s.width+2) : ix (s.width+2) y j<s.n := by
   rw [e.2.2.2.2.2];exact ib hy h
 have jh:j<s.width+2 := by omega
 apply flat _ (C.pair y j hy jh)
 · rcases hj with rfl|rfl
   · exact C.fst y hy
   · rw [←C.ew y s.width hy (by omega)]
     exact (t _ (r s.width (by omega))).2 (iz (by omega))
 · exact ((t _ (r j jh)).1 (by unfold Style.active; rw [iz jh];omega)).1

lemma setLane (s:Style) (f:Flow) (m:s.marked i f) (side:outside F w t i s.width s.rowsN)
 (slotE:∀y j,y<s.rowsN→j<s.width+2→slot (s.width+2) f y j=pad F w t i y j)
 (y x:ℕ) (hy:y<s.rowsN) (hx:x<w) : F (t+y) x=s.lane i f y x := by
 unfold Style.lane
 by_cases u:x+1 < i ∨ i+s.width<x
 · rw [if_neg (by omega),side _ _ hy hx u]
 let j:=x+1-i
 have jh:j<s.width+2 := by dsimp [j];omega
 have h:=slotE y j hy jh
 have v:i+j=x+1 := by dsimp [j];omega
 rw [pad,v,if_pos (by omega),Nat.add_sub_cancel] at h
 rw [←h]
 split
 · rw [show j=x-i+1 by omega]
 · exact guardSlot s i f m hy (by omega)

lemma readBand (s:Style) (b:Base F a w L) (c:Solid F a w)
 (lo:0<t) (hi:t+s.rowsN<a) (fit:i+s.width≤w)
 (sn:∀x,x<w → (F t x).n=1 ∧ (F (t+(s.rowsN-1)) x).s=1)
 (side:outside F w t i s.width s.rowsN) (skin:s.Skin i t w L)
 (err:∃p q:ℕ, ∀y x,y<a→x<w→fee L y x (F y x) ≤ if y=p ∧ x=q then 1 else 0) :
 ∃f:Flow, s.marked i f ∧ ∀y x,y<s.rowsN→x<w→F (t+y) x=s.lane i f y x := by
 have bn := s.boundsN
 have Z := boxPad b hi (by omega) fit sn side
 have cost := costPad s b lo hi fit skin Z err
 let f:=squash (s.width+2) (pad F w t i)
 have mk : s.marked i f := by
   cases s with
   | sw z => exact ⟨Z.legal (by omega) _,cost,free b c lo hi fit side Z⟩
   | rg z => exact ⟨Z.legal (by omega) _,cost⟩
 exact ⟨f,mk,setLane s f mk side (fun _ _ hy hj=>Z.slot_squash hy hj)⟩
end Read
lemma read_plate {w:ℕ} (hw:6≤w) {p q:List Gate} {g:Gate} (h:fits w g)
 {F:Mesh} (b:Base F (height (p++g::q)) w (printed w (p++g::q)))
 (c:Solid F (height (p++g::q)) w)
 (err:∃a d:ℕ, ∀y x, y<height (p++g::q) → x<w →
  fee (printed w (p++g::q)) y x (F y x) ≤ if y=a ∧ x=d then 1 else 0) :
 ∃ f:Flow, mark w (g,f) ∧ plate F w (start p) (g,f) := by
 obtain ⟨i,s,e⟩ : ∃ i s, site w (g,false)=(i,s) := ⟨_,_,rfl⟩
 have fit := bounds (w:=w) (g,false) (by omega) h
 have spanE := span_rows w g
 rw [e] at fit spanE
 change i+s.width≤w at fit
 change span g=s.rowsN+3 at spanE
 have bn := s.boundsN
 have ht:=start_le p
 have mt:=start_mod p
 have ha:=split_height p g q
 have clear : Clear s (printed w (p++g::q)) w (start p) i := by
   intro y x hy _ hx
   rw [printed_here _ _ _ _ _ (by omega),e]
   change s.band i y x=_
   rw [Style.band,if_neg (by omega)]
   exact congrArg Prod.fst (bg_mod (by omega) rfl)
 have low : Plain (printed w (p++g::q)) w (start p-1) := by
   intro x _
   rw [printed_before]
   exact congrArg Prod.fst (bg_mod (by omega) rfl)
 have rest (y:ℕ) (hy:s.rowsN≤y) (lt:y<span g) :
     Plain (printed w (p++g::q)) w (start p+y) := by
   intro x _
   rw [printed_here _ _ _ _ _ lt,e]
   change s.band i y x=_
   rw [Style.band,if_neg (by omega)]
   exact congrArg Prod.fst (bg_mod (by omega) rfl)
 obtain ⟨sn,side⟩ := border b s (by omega) (by omega) mt clear low (rest _ le_rfl (by omega))
 obtain ⟨f,m,v⟩ := Read.readBand s b c (by omega) (by omega) fit sn side (s.skin i p g q e) err
 refine ⟨f,?_,?_⟩
 · simp only [mark,e];exact m
 simp only [plate,e]
 intro y x hy hx
 by_cases u:y<s.rowsN
 · exact v y x u hx
 rw [Style.lane,if_neg (by omega)]
 by_cases odd:(start p+y)%2=1
 · exact plainV b _ (by omega) odd (rest y (by omega) hy) x hx
 apply plainRun b _ (by omega) (by omega) (by omega) _ _ x hx
 · rw [show start p+y-1=start p+(y-1) by omega]
   exact rest _ (by omega) (by omega)
 · rw [Nat.add_assoc]
   exact rest _ (by omega) (by omega)
end PS
end

section
namespace PS
open Tile
lemma straight : turn vertical := by
 unfold turn vertical Pairing
 simp
namespace Style
variable (s:Style) {i w:ℕ} {f:Flow}
lemma nocharge (m:s.marked i f) :
 Good (s.labels i) (s.width+2) s.rowsN f := by
 let p:Fin 4 := ⟨i%4,by omega⟩
 cases s with
 | sw b =>
   obtain ⟨_,_,_,_,_,t⟩ := switch_exact p f m.1 m.2.1
   exact t
 | rg b => exact (rigid_exact p b f m.1 m.2).2
lemma edge_clear (m:s.marked i f) {y:ℕ} (hy:y < s.rowsN) :
 (slot (s.width+2) f y 1).w=0 ∧ (slot (s.width+2) f y s.width).e=0 := by
 have h := s.guard_of_marked i f m
 have k := (s.boundsN).2.2.2.2.2
 have l := ib hy (show 0 < s.width+2 by omega)
 have r := ib hy (show s.width < s.width+2 by omega)
 rw [←k] at l r
 have b := boxed (s.nocharge m).1 (by omega)
 constructor
 · rw [←b.ew y 0 hy (by omega)]
   exact ((h _ l).1 (by simp [active,ix])).1
 · exact (h _ r).2 (iz (by omega))
lemma whole (m:s.marked i f) (fit:i+s.width≤w) :
 Box w (s.rowsN+3) (s.lane i f) := by
 have sn := s.boundsN
 have b := boxed (s.nocharge m).1 (by omega)
 constructor
 · intro y x hy hx
   unfold lane
   split
   · exact b.pair _ _ (by omega) (by omega)
   · exact straight
 · intro y x hy hx
   unfold lane
   split_ifs
   · rw [show x+1-i+1=x-i+1+1 by omega]
     exact b.ew _ _ (by omega) (by omega)
   · rw [show x-i+1=s.width by omega]
     exact (s.edge_clear m (by omega : y < s.rowsN)).2
   · rw [show x+1-i+1=1 by omega]
     exact (s.edge_clear m (by omega : y < s.rowsN)).1.symm
   · rfl
 · intro y x hy hx
   unfold lane
   split_ifs
   · exact b.sn _ _ (by omega) (by omega)
   · rw [show y=s.rowsN-1 by omega]
     exact b.bot _ (by omega)
   · omega
   · rfl
 · intro x hx
   unfold lane
   split
   · exact b.top _ (by omega)
   · rfl
 · intro x hx
   rw [lane,if_neg (by omega)]
   rfl
 · intro y hy
   unfold lane
   split
   · rw [show 0-i+1=1 by omega]
     exact (s.edge_clear m (by omega : y < s.rowsN)).1
   · rfl
 · intro y hy
   unfold lane
   split
   · rw [show w-1-i+1=s.width by omega]
     exact (s.edge_clear m (by omega : y < s.rowsN)).2
   · rfl
lemma paid (m:s.marked i f) (fit:i+s.width≤w) {t:ℕ} {L:Ink} (skin:s.Skin i t w L)
 (ht:0<t) {y x:ℕ} (hy:y < s.rowsN) (lx:i≤x) (hx:x < i+s.width) :
 fee L (t+y) x (s.lane i f y x)=0 := by
 let j := x-i+1
 have hj : 0<j ∧ j ≤ s.width := by dsimp [j];omega
 have ej : i+j-1=x := by dsimp [j];omega
 have bx := s.whole m fit
 have tw := bx.pair y x (by omega) (by omega)
 have e := skin.pay ht hy (by omega : j < s.width+2) (by omega) (by omega)
     (s.lane i f y x) tw
     (by intro h;rw [show x=0 by omega];exact bx.fst _ (by omega))
     (by intro h;rw [show x=w-1 by omega];exact bx.lst _ (by omega))
 rw [ej] at e
 rw [←e,s.bill_cost _ y j _ tw (by omega),lane,if_pos ⟨hy,lx,hx⟩]
 exact (s.nocharge m).2 _ (ib hy (by omega : j < s.width+2))
end Style
end PS
end

section
namespace PS
open Tile
variable {w:ℕ}
lemma edge_neq {L:Ink} {v:Cut} {y x:ℕ} (t:turn v)
 (d:1≤L y x ∧ L y x≤6) (pay:fee L y x v=0) (e:v.e=1) :
 L y x ≠ L y (x+1) := by
 intro eq
 have all : ∀a:Fin 7, 1≤a.val → angle a 1 a=4 := by decide +kernel
 have a := all ⟨L y x,by omega⟩ d.1
 have ix : v.i=1 ∨ v.j=1 := by unfold turn Pairing at t; omega
 unfold fee at pay
 rcases ix with ix|ix <;> simp [ix,adjInk,←eq,a,score] at pay
lemma free_v {L:Ink} {y x:ℕ} (h:0<y) (t:L (y-1) x=(bg (y-1) x).1)
 (c:L y x=(bg y x).1) (b:L (y+1) x=(bg (y+1) x).1) : fee L y x vertical=0 := by
 have a : ∀i j:Fin 4, score (angle (bg i j).1 0 (bg (i.val+3) j).1)
    (angle (bg i j).1 2 (bg (i.val+1) j).1) = 0 := by decide +kernel
 simp only [fee,vertical,adjInk,t,c,b]
 simpa only [bg,Nat.mod_mod,Nat.mod_add_mod,show (y-1)%4=(y+3)%4 by omega]
    using a ⟨y%4,by omega⟩ ⟨x%4,by omega⟩
lemma print_start (w:ℕ) (p q:List Gate) (x:ℕ) :
 printed w (p++q) (start p) x=(bg 0 x).1 := by
 cases q with
 | nil =>
   unfold printed start
   rw [if_neg (by omega),show 12+(p.map span).sum-12=(p.map span).sum+0 by omega,body_skip]
   rfl
 | cons g q =>
   simpa only [Nat.add_zero] using
     (printed_here w p g q x (by have := span_cases g;omega : 0 < span g)).trans (Style.ends _ _ _ _ (.inl rfl))
lemma free_cap {L:Ink} {y:ℕ} (z:Bool) (u:∀x,L y x=(bg 0 x).1)
 (d:if z then ∀x,L (y+1) x=(bg 1 x).1 else ∀x,L (y-1) x=(bg 3 x).1)
 (x:ℕ) : fee L y x (capAt z x)=0 := by
 have a : ∀j:Fin 4,
   (if j.val%2=0 then
    score (angle (bg 0 j).1 1 (bg 0 (j.val+1)).1) (angle (bg 0 j).1 2 (bg 1 j).1)
   else score (angle (bg 0 j).1 2 (bg 1 j).1) (angle (bg 0 j).1 3 (bg 0 (j.val+3)).1))=0 ∧
   (if j.val%2=0 then
    score (angle (bg 0 j).1 0 (bg 3 j).1) (angle (bg 0 j).1 1 (bg 0 (j.val+1)).1)
   else score (angle (bg 0 j).1 0 (bg 3 j).1) (angle (bg 0 j).1 3 (bg 0 (j.val+3)).1))=0 := by decide +kernel
 have v:=a ⟨x%4,by omega⟩
 have e : x%4%2=x%2 := by omega
 cases z <;> by_cases g : x%2=0
 all_goals
  simp only [Bool.false_eq_true,if_true,if_false] at d
  simp only [fee,capAt,adjInk,Bool.false_eq_true,if_false,if_true,g,not_false_eq_true,d,u,bg]
  simp only [e,g,if_false,if_true,Nat.mod_mod,bg,Nat.mod_add_mod] at v
  first | exact v.1 | exact v.2 | rw [show (x-1)%4=(x+3)%4 by omega]; first | exact v.1 | exact v.2
lemma lane_pay {i:ℕ} {s:Style} {f:Flow} (p:List Gate) (g:Gate) (q:List Gate)
 (e:site w (g,false)=(i,s)) (m:s.marked i f) (fit:i+s.width≤w)
 (y x:ℕ) (hy:y < span g) :
 fee (printed w (p++g::q)) (start p+y) x (s.lane i f y x)=0 := by
 have mt := start_mod p
 have ht := start_le p
 have z := span_rows w g
 rw [e] at z
 change span g=s.rowsN+3 at z
 by_cases inside : y < s.rowsN ∧ i≤x ∧ x < i+s.width
 · exact s.paid m fit (s.skin i p g q e) (by omega) inside.1 inside.2.1 inside.2.2
 rw [Style.lane,if_neg inside]
 have gen (u:ℕ) (lo:y≤u+1) (hi:u≤y+1) :
    printed w (p++g::q) (start p+u) x=(bg (start p+u) x).1 := by
   rcases lt_or_ge u (span g) with h|h
   · rw [printed_here _ _ _ _ _ h,e]
     change s.band i u x=_
     rw [bg_mod (y':=u) (x':=x) (by omega) rfl]
     by_cases int : u < s.rowsN ∧ i≤x ∧ x < i+s.width
     · exact s.ends _ _ _ (by omega)
     · exact if_neg int
   · rw [show u=span g by omega,←start_step,
      show p++g::q=(p++[g])++q by simp,print_start]
     exact congrArg Prod.fst (bg_mod (start_mod _).symm rfl)
 apply free_v (by omega) _ (gen y (by omega) (by omega)) _
 · by_cases a:y=0
   · subst y
     rw [Nat.add_zero,printed_before]
     exact congrArg Prod.fst (bg_mod (by omega) rfl)
   rw [show start p+y-1=start p+(y-1) by omega]
   exact gen _ (by omega) (by omega)
 · rw [Nat.add_assoc]
   exact gen _ (by omega) (by omega)
end PS
end

section
namespace PS
open Tile
structure Level (F:Mesh) (w:ℕ) (L:Ink) (y:ℕ) : Prop where
 cells : ∀x,x<w → turn (F y x)
 matchE : ∀x,x+1<w → (F y x).e=(F y (x+1)).w
 left : (F y 0).w=0
 right : (F y (w-1)).e=0
 paid : ∀x,x<w → fee L y x (F y x)=0
structure PrefixOK (F:Mesh) (w:ℕ) (L:Ink) (t:ℕ) : Prop where
 lev : ∀y,y<t → Level F w L y
 matchS : ∀y x,y+1<t → x<w → (F y x).s=(F (y+1) x).n
 first : ∀x,x<w → (F 0 x).n=0
 last : ∀x,x<w → (F (t-1) x).s=1

variable {F Z:Mesh} {w t h:ℕ} {L:Ink}
lemma cap_turn (z:Bool) (x:ℕ) : turn (capAt z x) ∧
 (capAt z x).n=(!z).toNat ∧ (capAt z x).s=z.toNat := by
 unfold turn capAt Pairing
 cases z <;> split_ifs <;> simp_all
lemma cap_level (hw:0<w) (even:w%2=0) {y:ℕ} {z:Bool}
 (eq:∀x,x<w → F y x=capAt z x) (paid:∀x,fee L y x (capAt z x)=0) :
 Level F w L y := by
 constructor
 · intro x hx
   rw [eq x hx]
   exact (cap_turn ..).1
 · intro x hx
   rw [eq x (by omega),eq _ hx]
   unfold capAt
   split_ifs <;> first | rfl | omega
 · rw [eq 0 hw]
   cases z <;> rfl
 · rw [eq _ (by omega)]
   have e : (w-1)%2≠0 := by omega
   cases z <;> simp [capAt,e]
 · intro x hx
   rw [eq _ hx,paid]
lemma PrefixOK.join (A:PrefixOK F w L t) (B:Box w h Z)
 (hw:0<w) (ht:0<t) (hh:0<h)
 (eq:∀y x,y<h → x<w → F (t+y) x=Z y x)
 (paid:∀y x,y<h → fee L (t+y) x (Z y x)=0) :
 PrefixOK F w L (t+h) := by
 constructor
 · intro y hy
   by_cases a : y<t
   · exact A.lev _ a
   obtain ⟨j,rfl⟩ : ∃j,y=t+j := ⟨y-t,by omega⟩
   have k : j<h := by omega
   constructor
   · intro x hx
     rw [eq j _ k hx]
     exact B.pair _ _ k hx
   · intro x hx
     rw [eq j _ k (by omega),eq j _ k hx]
     exact B.ew _ _ k hx
   · rw [eq _ _ k hw,B.fst _ k]
   · rw [eq _ _ k (by omega),B.lst _ k]
   · intro x hx
     rw [eq _ _ k hx,paid _ _ k]
 · intro y x hy hx
   rcases lt_trichotomy (y+1) t with a|a|a
   · exact A.matchS y x a hx
   · have e := eq 0 x hh hx
     rw [Nat.add_zero] at e
     rw [a,e,show y=t-1 by omega,A.last _ hx,B.top _ hx]
   · obtain ⟨j,rfl⟩ : ∃j,y=t+j := ⟨y-t,by omega⟩
     rw [Nat.add_assoc,eq j _ (by omega) hx,eq (j+1) _ (by omega) hx]
     exact B.sn _ _ (by omega) hx
 · exact A.first
 · intro x hx
   rw [show t+h-1=t+(h-1) by omega,eq _ _ (by omega) hx,B.bot _ hx]
lemma pre_base (hw:0<w) (even:w%2=0) (z:∀x,x<w → F 0 x=capAt true x)
 (u:∀y x,0<y → y<12 → x<w → F y x=vertical) (gs:List Gate) :
 PrefixOK F w (printed w gs) 12 := by
 have plain (y x:ℕ) (hy:y≤12) : printed w gs y x=(bg y x).1 := by
   rcases hy.eq_or_lt with rfl|hy
   · exact print_start w [] gs x
   · exact if_pos hy
 have pay (y x:ℕ) (a:0<y) (b:y<12) : fee (printed w gs) y x vertical=0 :=
   free_v a (plain _ x (by omega)) (plain _ x (by omega)) (plain _ x (by omega))
 constructor
 · intro y hy
   by_cases y0:y=0
   · subst y
     exact cap_level hw even z (free_cap _ (fun x=>rfl) (show ∀x, printed w gs 1 x=(bg 1 x).1 from fun _=>rfl))
   have e (x:ℕ) (hx:x<w) := u y x (by omega) hy hx
   constructor
   · intro x hx;rw [e x hx];exact straight
   · intro x hx;rw [e x (by omega),e _ hx];rfl
   · rw [e 0 hw];rfl
   · rw [e _ (by omega)];rfl
   · intro x hx;rw [e x hx,pay _ _ (by omega) hy]
 · intro y x hy hx
   rw [u _ _ (by omega) hy hx]
   cases y with
   | zero => rw [z _ hx];exact (cap_turn _ _).2.2
   | succ n => rw [u _ _ (by omega) (by omega) hx];rfl
 · intro x hx;rw [z x hx];exact (cap_turn _ _).2.1
 · intro x hx;rw [u _ _ (by omega) (by omega) hx];rfl
end PS
end

section
namespace PS
open Tile
variable {F:Mesh} {w t:ℕ} {rs:List Raw}
lemma pile_prefix (hw:6≤w) (even:w%2=0) (p:Pile F w t rs) :
 t=start (rs.reverse.map Prod.fst) ∧ ∀q,
 PrefixOK F w (printed w (rs.reverse.map Prod.fst ++ q)) t := by
 induction p with
 | base z u =>
   refine ⟨rfl,?_⟩
   intro q
   exact pre_base (by omega) even z u q
 | @add t rs r prev fit valid here ih =>
   obtain ⟨g,f⟩:=r
   obtain ⟨e,ih⟩:=ih
   subst t
   let p:=rs.reverse.map Prod.fst
   change fits w g at fit
   simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,start_step,List.append_assoc,List.singleton_append]
   refine ⟨trivial,?_⟩
   intro q
   obtain ⟨i,s,sc⟩ : ∃ i s, site w (g,false)=(i,s) :=
     ⟨(site w (g,false)).1,(site w (g,false)).2,rfl⟩
   have fit' := bounds (g,false) (by omega : 3≤w) fit
   have z := span_rows w g
   simp only [mark,plate,sc] at valid here fit' z
   have h := s.whole valid fit'
   rw [←z] at h
   exact (ih (g::q)).join h (by omega) (by have := start_le p; exact lt_of_lt_of_le (by decide : 0<12) this)
      (by have := span_cases g;omega) here (lane_pay p g q sc valid fit')
theorem built (hw:6≤w) (even:w%2=0) (pile:Pile F w t rs)
 (cap:∀x,x<w → F t x=capAt false x) :
 let L:=printed w (rs.reverse.map Prod.fst)
 Base F (t+1) w L ∧ ∀y x, y<t+1 → x<w → fee L y x (F y x)=0 := by
 obtain ⟨e,ok⟩ := pile_prefix hw even pile
 let g:=rs.reverse.map Prod.fst
 let l:=printed w g
 have a : PrefixOK F w l t := by simpa only [List.append_nil] using ok []
 have plain : ∀x,l t x=(bg 0 x).1 := by
   rw [e]
   simpa only [List.append_nil] using print_start w g []
 have prev : ∀x,l (t-1) x=(bg 3 x).1 := by
   rw [e]
   simpa only [List.append_nil] using printed_before w g []
 have d : Digits l (t+1) w := by
   rw [e]
   rw [←start_height]
   exact printed_digits w g
 have allLevels (y) (hy:y<t+1) : Level F w l y := by
   rcases (Nat.le_of_lt_succ hy).eq_or_lt with rfl|h
   · exact cap_level (by omega) even cap (free_cap false plain prev)
   · exact a.lev _ h
 refine ⟨⟨fun y x hy hx => (allLevels y hy).cells x hx,
          fun y x hy hx => (allLevels y hy).matchE x hx,?_,
          fun y hy => (allLevels y hy).left,fun y hy => (allLevels y hy).right,
          a.first,?_,?_⟩,fun y x hy hx => (allLevels y hy).paid x hx⟩
 · intro y x hy hx
   rcases (Nat.le_of_lt_succ hy).eq_or_lt with h|h
   · rw [h,cap _ hx,show y=t-1 by omega,a.last _ hx]
     exact (cap_turn false x).2.1.symm
   · exact a.matchS y x h hx
 · intro x hx
   rw [Nat.add_sub_cancel,cap _ hx]
   exact (cap_turn _ _).2.2
 · intro y x hy hx
   have h:=allLevels y hy
   exact edge_neq (h.cells x (by omega)) (d y x hy (by omega)) (h.paid x (by omega))
end PS
end

section
namespace PS
open Tile
variable {F G:Mesh} {t w:ℕ} {rs:List Raw} {l:List Gate}
lemma Pile.agree (h:Pile F w t rs) (e:∀y,y<t → G y=F y) : Pile G w t rs := by
 induction h with
 | base a b =>
   exact .base (fun x hx=>by rw [e _ (by decide),a x hx]) (fun y x hy hn hx=>by rw [e y hn,b y x hy hn hx])
 | @add t rs r h fi m ok ih =>
   refine .add r (ih (fun y hy=>e y (by omega))) fi m ?_
   intro y x hy hx;rw [e _ (by omega)]; exact ok y x hy hx
lemma lay (w:ℕ) (rs:List Raw) (fit:∀q∈rs,fits w q.1) (ok:∀q∈rs,mark w q) :
 ∃F:Mesh,Pile F w (start (rs.map Prod.fst)) rs.reverse ∧
   ∀x,x<w → F (start (rs.map Prod.fst)) x=capAt false x := by
 induction rs using List.reverseRecOn with
 | nil =>
   refine ⟨fun y x=>if y=0 then capAt true x else if y<12 then vertical else capAt false x,
    .base (fun _ _=>rfl) ?_,fun _ _=>rfl⟩
   intro y x hy hn _
   exact (if_neg (by omega)).trans (if_pos hn)
 | append_singleton rs r ih =>
   obtain ⟨F,h,_⟩:=ih (fun q m=>fit q (by simp [m])) (fun q m=>ok q (by simp [m]))
   let t:=start (rs.map Prod.fst)
   let a:=site w (r.1,false)
   let G:Mesh:=fun y x=>if y<t then F y x else
    if y<t+span r.1 then a.2.lane a.1 r.2 (y-t) x else capAt false x
   rw [List.map_append,List.map_singleton,start_step,List.reverse_append,List.reverse_singleton,List.singleton_append]
   refine ⟨G,Pile.add r (h.agree (fun y hy=>funext fun _=>if_pos hy))
    (fit _ (by simp)) (ok _ (by simp)) ?_,?_⟩
   · intro y x hy hx
     change G (t+y) x=a.2.lane a.1 r.2 y x
     rw [show G (t+y) x=a.2.lane a.1 r.2 (t+y-t) x by unfold G;rw [if_neg (by omega),if_pos (by omega)],Nat.add_sub_cancel_left]
   · intro x _
     change G (t+span r.1) x=_
     unfold G;rw [if_neg (by omega),if_neg (by omega)]
lemma base_marks (e:w%2=0) (b:Base F (height l) w (printed w l)) :
 Pile F w 12 [] ∧ ∀x,x<w → F (start l) x=capAt false x := by
 have p (y:ℕ) (h:y<12) : Plain (printed w l) w y:=fun _ _=>if_pos h
 have hl:=start_le l
 have hm:=start_mod l
 have eq:=start_height l
 have r:Plain (printed w l) w (height l-2):=by
   intro x hx
   rw [show height l-2=start l-1 by omega]
   have v:=printed_before w l [] x
   rw [List.append_nil] at v
   rw [v,bg_mod (y:=3) (y':=start l-1) (x:=x) (x':=x) (by omega) rfl]
 have h:=caps b (by omega) (by omega) e (p 1 (by decide)) r
 rw [show height l-1=start l by omega] at h
 refine ⟨.base (fun x hx=>(h x hx).1) ?_,fun x hx=>(h x hx).2⟩
 intro y x a c d
 by_cases z:y%2=1
 · exact plainV b y (by omega) z (p y c) x d
 exact plainRun b y a (by omega) (by omega) (p _ (by omega)) (p _ (by omega)) x d
end PS
end

section
namespace PS
open Tile OMA.S_b2_clopen_01104
variable {F:Mesh} {w:ℕ} {l:List Gate}
lemma Pile.marks {t:ℕ} {rs:List Raw} (h:Pile F w t rs) : ∀r∈rs,mark w r := by
 induction h with
 | base => simp
 | add r p _ m _ ih => simpa [m] using ih
lemma lift_plates (h0:Pile F w 12 [])
 (h:∀ (p:List Gate) (g:Gate) (q:List Gate), l=p++g::q →
   ∃f:Flow,mark w (g,f) ∧ plate F w (start p) (g,f)) (fit:∀g∈l,fits w g) :
 ∃rs:List Raw,rs.map Prod.fst=l ∧ Pile F w (start l) rs.reverse := by
 have r (p:List Gate) : ∀q:List Gate,l=p++q →
     ∃rs:List Raw,rs.map Prod.fst=p ∧ Pile F w (start p) rs.reverse := by
   induction p using List.reverseRecOn with
   | nil => exact fun _ _=>⟨[],rfl,h0⟩
   | append_singleton p g ih =>
     intro q e
     rw [List.append_assoc,List.singleton_append] at e
     obtain ⟨rs,eq,hp⟩:=ih (g::q) e
     obtain ⟨f,m,z⟩:=h p g q e
     refine ⟨rs++[(g,f)],by simp [eq],?_⟩
     rw [start_step,List.reverse_append,List.reverse_singleton,List.singleton_append]
     exact hp.add (g,f) (fit _ (by simp [e])) m z
 exact r l [] (List.append_nil _).symm
end PS
end

section
namespace PS.Shade
open Tile
abbrev Line := ℕ→Bool
variable {w i n t k : ℕ} {c d : Line} {z : Bool} {F:Mesh} {C:Dye}
@[simp] lemma len (c:Line) (i n:ℕ) : (seg c i n).length=n := by simp [seg]
lemma split (c:Line) (i a b:ℕ) : seg c i (a+b)=seg c i a++seg c (i+a) b := by
  unfold seg
  rw [←List.range'_append,Nat.one_mul,List.map_append]
lemma shift (c:Line) (i n:ℕ) :
    seg c i n=seg (fun x=>c (i+x)) 0 n := by
  simp [seg,List.range'_eq_map_range,List.map_map,Function.comp_def]
lemma eq (h:∀x,i≤x→x < i+n→c x=d x) : seg c i n=seg d i n := by
  refine List.map_congr_left ?_
  intro x hx
  rw [List.mem_range'_1] at hx
  exact h x hx.1 hx.2
lemma point (h:seg c 0 n=seg d 0 n) {x:ℕ} (hx:x<n) : c x=d x := by
  have a : x < (seg c 0 n).length := by simpa
  have b : (seg c 0 n)[x]=(seg d 0 n)[x]'(by simpa) := by simp [h]
  simpa [seg] using b
lemma mono : seg c 0 n=same n z ↔ ∀x,x<n→c x=z := by
  have a : seg (fun _=>z) 0 n=same n z := by simp [seg,same,List.map_const']
  rw [←a]
  exact ⟨fun h _ e => point h e,fun h => eq (fun x _ hx => h x (by omega))⟩
lemma build (v:Row) (i:ℕ) : ∃c, seg c i v.length=v := by
  refine ⟨fun x => v[x-i]?.getD false, List.ext_getElem (len ..) ?_⟩
  intro j h hj
  simp [seg,List.getElem?_eq_getElem hj]
def run (F:Mesh) (w t:ℕ) (C:Dye) :=
  ∀y x,y<t → x<w → (x+1<w → (F y x).e=1 → C y x=C y (x+1)) ∧
    ((F y x).s=1 → C y x=C (y+1) x)
def solid (w t:ℕ) (C:Dye) (z:Bool) := ∀y x,y≤t → x<w → C y x=z
lemma stable (h:run F w t C) {x a b:ℕ} (hx:x<w) (hab:a≤b) (hb:b≤t)
    (step:∀y, a≤y → y<b → (F y x).s=1) : C a x=C b x := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (by omega) (fun y u v=>step y u (by omega))).trans
      ((h _ _ (by omega : j<t) hx).2 (step j hj (by omega)))
def mate (k:ℕ) (c:Line) := ∀x, x+1<2*k → x%2=0 → c x=c (x+1)
lemma cap : seg c 0 (2*k) ∈ pairedRows k ↔ mate k c := by
  induction k generalizing c with
  | zero => simp [seg,pairedRows,mate]
  | succ k ih =>
    rw [Nat.mul_succ,seg,List.range'_succ,List.range'_succ,List.map_cons,List.map_cons]
    change c 0::c 1::seg c 2 (2*k) ∈ _ ↔ _
    rw [shift c 2]
    let d : Line := fun x=>c (2+x)
    have a : mate (k+1) c ↔ c 0=c 1 ∧ mate k d := by
      unfold mate d
      constructor
      · exact fun h=>⟨h 0 (by omega) rfl,fun x hx he=>by rw [← Nat.add_assoc]; exact h _ (by omega) (by omega)⟩
      · rintro ⟨e,g⟩ (_|_|x) hx he
        · exact e
        · omega
        · simpa only [Nat.add_comm 2] using g x (by omega) (by omega)
    rw [a,←ih]
    change c 0::c 1::seg d 0 (2*k) ∈ _ ↔ _
    cases e:c 0 <;> cases f:c 1 <;> simp [pairedRows]
end PS.Shade
namespace PS.Shade
open Tile
variable {w i n t k : ℕ} {C:Dye} {s:Style} {f:Flow}
def across (s:Style) (i:ℕ) (f:Flow) (u v:Row) :=
  ∃l a b r:Row, l.length=i ∧ b.length=s.width ∧ u=l++a++r ∧ v=l++b++r ∧ s.Through f a b
lemma triple (c:Line) (h:i+n≤w) :
    seg c 0 w = seg c 0 i ++ seg c i n ++ seg c (i+n) (w-(i+n)) := by
  calc
    _ = seg c 0 ((i+n)+(w-(i+n))) := by rw [Nat.add_sub_of_le h]
    _ = _ := by rw [split,split,Nat.zero_add,Nat.zero_add]
lemma inl (h:y<s.rowsN) (j:x<s.width) :
    s.lane i f y (i+x)=s.core f y x := by simp [Style.lane,Style.core,h,j]
lemma out (h:x < i ∨ i+s.width≤x) : s.lane i f y x=vertical := by
  rw [Style.lane,if_neg (by omega)]
lemma take (fit:i+s.width≤w) (ok:s.marked i f)
    (h:run (s.lane i f) w (s.rowsN+3) C) :
    across s i f (seg (C 0) 0 w) (seg (C (s.rowsN+3)) 0 w) ∧
    ∀z, seg (C 0) 0 w=same w z → seg (C (s.rowsN+3)) 0 w=same w z →
       solid w (s.rowsN+3) C z := by
  have b := s.boundsN
  let D : Dye := fun y x=>C y (i+x)
  have hue : Hue (s.core f) s.rowsN s.width D := by
    intro y x hy hx
    have m := h y (i+x) (by omega) (by omega)
    rw [inl hy hx] at m
    exact ⟨fun u e=>m.1 (by omega) e, fun _=>m.2⟩
  have sides (y x:ℕ) (hy:y≤ s.rowsN+3) (hx:x<w) (o:x < i ∨ i+s.width≤x) :
      C 0 x=C y x :=
    stable h hx (by omega) hy (fun _ _ _=>by rw [out o];rfl)
  have bottom (y x:ℕ) (hy:y≤ s.rowsN+3) (hx:x<s.width) (lo:s.rowsN-1≤y) :
      D (s.rowsN-1) x = D y x := by
    apply stable h (by omega : i+x<w) lo hy
    intro a ha _
    by_cases e : a<s.rowsN
    · rw [inl e hx,show a=s.rowsN-1 by omega]
      exact Style.core_bot s f i ok x hx
    · rw [Style.lane,if_neg (by omega)];rfl
  have T : seg (C (s.rowsN+3)) i s.width=seg (D (s.rowsN-1)) 0 s.width := by
    rw [shift]
    exact eq (fun x _ hx=>(bottom _ x le_rfl (by omega) (by omega)).symm)
  constructor
  · refine ⟨seg (C 0) 0 i,seg (D 0) 0 s.width,seg (D (s.rowsN-1)) 0 s.width,
        seg (C 0) (i+s.width) (w-(i+s.width)),len ..,len ..,?_,?_,?_⟩
    · rw [triple _ fit,shift (C 0) i]
    · rw [triple _ fit,T]
      have l : seg (C (s.rowsN+3)) 0 i=seg (C 0) 0 i :=
        eq fun x _ hx=>(sides _ x le_rfl (by omega) (by omega)).symm
      have r : seg (C (s.rowsN+3)) (i+s.width) (w-(i+s.width))=seg (C 0) (i+s.width) (w-(i+s.width)) :=
        eq fun x a hx=>(sides _ x le_rfl (by omega) (by omega)).symm
      rw [l,r]
    · exact (Style.core_through s f i ok _ _).mpr ⟨D,hue,rfl,rfl⟩
  · intro z a e
    have left := mono.mp a
    have right := mono.mp e
    have one := Style.core_solid s f i ok D hue z (mono.mpr (fun x hx=>left _ (by omega)))
      (mono.mpr (fun x hx=>(bottom _ x le_rfl hx (by omega)).trans (right _ (by omega))))
    intro y x hy hx
    by_cases o : x < i ∨ i+s.width≤x
    · exact (sides _ _ hy hx o).symm.trans (left _ hx)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i≤x by omega)
    by_cases hh : y<s.rowsN
    · exact one y j hh (by omega)
    · exact (bottom y j hy (by omega) (by omega)).symm.trans (one _ _ (by omega) (by omega))
end PS.Shade
namespace PS.Shade
open Tile
variable {w i n t k : ℕ} {C:Dye} {s:Style} {f:Flow}
def fill (l r:Line) (i n:ℕ) (d:Line) : Line :=
  fun x=>if x < i then l x else if x < i+n then d (x-i) else r x
lemma cover (l r d:Line) (i x n:ℕ) (hx:x<n) :
    fill l r i n d (i+x)=d x := by simp [fill,hx]
lemma coverEq (l r d:Line) (fit:i+n≤w) :
    seg (fill l r i n d) 0 w=seg l 0 i ++ seg d 0 n ++ seg r (i+n) (w-(i+n)) := by
  rw [triple _ fit]
  congr 1
  · congr 1
    · exact eq fun x _ hx=>by rw [fill,if_pos (by omega)]
    · rw [shift];exact eq fun x _ hx=>cover _ _ _ _ _ _ (by omega)
  · exact eq fun x lx _=>by rw [fill,if_neg (by omega),if_neg (by omega)]
lemma put (fit:i+s.width≤w) (ok:s.marked i f)
    {u v:Row} (a:across s i f u v) (hu:u.length=w) :
    ∃C:Dye, run (s.lane i f) w (s.rowsN+3) C ∧ seg (C 0) 0 w=u ∧ seg (C (s.rowsN+3)) 0 w=v := by
  obtain ⟨l,a,b,r,hl,hb,rfl,rfl,z⟩ := a
  obtain ⟨D,h,ha,he⟩ := (Style.core_through _ _ _ ok _ _).mp z
  obtain ⟨L,m⟩ := build l 0
  obtain ⟨R,j⟩ := build r (i+s.width)
  rw [hl] at m
  rw [←ha] at hu
  simp only [List.length_append,len,hl] at hu
  rw [show r.length=w-(i+s.width) by omega] at j
  let C : Dye := fun y=>fill L R i s.width (D (min y (s.rowsN-1)))
  refine ⟨C,?_,?_,?_⟩
  · intro y x hy hx
    by_cases o : x < i ∨ i+s.width≤x
    · rw [out o]
      rcases o with o|o
      · simp [vertical,C,fill,o]
      · simp [vertical,C,fill,show ¬ x < i by omega,show ¬ x < i+s.width by omega]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i≤x by omega)
    have hj : j<s.width := by omega
    have dj (v:ℕ) : C v (i+j)=D (min v (s.rowsN-1)) j := cover _ _ _ _ _ _ hj
    rw [dj,dj]
    by_cases hi : y<s.rowsN
    · rw [inl hi hj,min_eq_left (by omega : y≤ s.rowsN-1)]
      constructor
      · intro _ e
        have hj' : j+1<s.width := by
          by_contra bad
          rw [show j=s.width-1 by omega,Style.core_edge s f i ok y hi] at e
          contradiction
        rw [Nat.add_assoc]
        unfold C
        rw [cover _ _ _ _ _ _ hj',min_eq_left (by omega : y≤ s.rowsN-1)]
        exact (h _ _ hi hj).1 hj' e
      · intro d
        by_cases hy' : y+1<s.rowsN
        · rw [min_eq_left (by omega : y+1≤ s.rowsN-1)]
          exact (h _ _ hi hj).2 hy' d
        · rw [show min (y+1) (s.rowsN-1)=y by omega]
    · rw [Style.lane,if_neg (by omega)]
      simp [vertical,show min y (s.rowsN-1)=min (y+1) (s.rowsN-1) by omega]
  · simp only [C,coverEq _ _ _ fit,m,j,Nat.zero_min,ha]
  · simp only [C,coverEq _ _ _ fit,m,j,min_eq_right (by omega : s.rowsN-1≤ s.rowsN+3),he]
end PS.Shade
namespace PS.Shade
variable {F G:Mesh} {C D:Dye} {w t n k:ℕ} {z:Bool}
def behind {A:Type} (t:ℕ) (f:ℕ→A) := fun y=>f (t+y)
lemma limit (e:∀y x,y<n → x<w → F y x=G y x) : run F w n C ↔ run G w n C := by
  unfold run
  refine forall_congr' fun y=>forall_congr' fun x=>forall_congr' fun hy=>forall_congr' fun hx=>?_
  rw [e y x hy hx]
lemma first (h:run F w (t+n) C) : run F w t C := fun y x hy=>h y x (by omega)
lemma second (h:run F w (t+n) C) : run (behind t F) w n (behind t C) :=
  fun y x hy=>h (t+y) x (by omega)
lemma solidPair (a:solid w t C z) (b:solid w n (behind t C) z) : solid w (t+n) C z := by
  intro y x hy hx
  by_cases h:y≤t
  · exact a y x h hx
  · simpa [behind,show t+(y-t)=y by omega] using b (y-t) x (by omega) hx
lemma join (a:run F w t C) (b:run (behind t F) w n D) (e:seg (C t) 0 w=seg (D 0) 0 w) :
    ∃E:Dye,run F w (t+n) E ∧ seg (E (t+n)) 0 w=seg (D n) 0 w ∧
        ∀z, solid w (t+n) E z → solid w t C z := by
  let E : Dye := fun y=>if y<t then C y else D (y-t)
  have h (y x:ℕ) (hy:y≤t) (hx:x<w) : E y x=C y x := by
    rcases Nat.eq_or_lt_of_le hy with rfl|hh
    · simpa [E] using (point e hx).symm
    · simp [E,hh]
  have r (y:ℕ) : E (t+y)=D y := by simp [E]
  refine ⟨E,?_,by rw [r],?_⟩
  · intro y x hy hx
    by_cases e:y<t
    · rw [h y x (by omega) hx,h (y+1) x (by omega) hx]
      exact ⟨fun h' v=>by rw [h y _ (by omega) h']; exact (a y x e hx).1 h' v,(a y x e hx).2⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show t≤y by omega)
      rw [r,Nat.add_assoc,r]
      exact b i x (by omega) hx
  · intro z m y x hy hx
    rw [←h _ _ hy hx]
    exact m _ _ (by omega) hx
lemma foot (d:∀x,x<2*k → F t x=capAt false x) :
    Hue F (t+1) (2*k) C ↔ run F (2*k) t C ∧ seg (C t) 0 (2*k)∈pairedRows k := by
  rw [cap]
  constructor
  · intro h
    refine ⟨fun y x hy hx=>⟨(h y x (by omega) hx).1,(h y x (by omega) hx).2 (by omega)⟩,?_⟩
    intro x hx e
    exact (h t x (by omega) (by omega)).1 hx (by rw [d x (by omega)];simp [capAt,e])
  · rintro ⟨h,a⟩ y x hy hx
    by_cases u:y<t
    · exact ⟨(h y x u hx).1,fun _=>(h y x u hx).2⟩
    rw [show y=t by omega,d _ hx]
    refine ⟨?_,fun p=>by omega⟩
    intro hh e
    exact a x hh (by by_contra z;simp [capAt,z] at e)
lemma head (c:∀x,x<2*k → F 0 x=capAt true x)
    (d:∀y x,0<y → y<12 → x<2*k → F y x=vertical) :
    run F (2*k) 12 C ↔ seg (C 0) 0 (2*k)∈pairedRows k ∧
        ∀y x, y≤12 → x<2*k → C y x=C 0 x := by
  rw [cap]
  constructor
  · intro a
    refine ⟨fun x hx u=>(a 0 x (by omega) (by omega)).1 hx
      (by rw [c x (by omega)];simp [capAt,u]),?_⟩
    intro y x hy hx
    symm
    apply stable a hx (by omega) hy
    intro j _ hj
    cases j
    · rw [c x hx]; simp [capAt];split <;> rfl
    · rw [d _ x (by omega) (by omega) hx];rfl
  · rintro ⟨a,h⟩ y x hy hx
    refine ⟨?_,fun _=>by rw [h y x (by omega) hx,h (y+1) x (by omega) hx]⟩
    intro p v
    cases y
    · exact a x p (by by_contra z;rw [c _ hx] at v;simp [capAt,z] at v)
    · rw [d _ _ (by omega) hy hx] at v;contradiction
end PS.Shade
namespace PS.Shade
variable {F:Mesh} {C:Dye} {w t n k:ℕ} {r:Raw} {rs:List Raw}
lemma inPlate (wide:6≤w) (fit:fits w r.1) (valid:mark w r) (h:plate F w t r)
    (a:run (behind t F) w (span r.1) C) :
    cross w r (seg (C 0) 0 w) (seg (C (span r.1)) 0 w) ∧
    ∀z,seg (C 0) 0 w=same w z → seg (C (span r.1)) 0 w=same w z →
       solid w (span r.1) C z := by
  have u := (limit (F:=behind t F) (G:=(site w (r.1,false)).2.lane
     (site w (r.1,false)).1 r.2) (n:=span r.1) (w:=w) h).mp a
  rw [span_rows w r.1] at u ⊢
  exact take (bounds (r.1,false) (by omega : 3≤w) fit) valid u
lemma outPlate (wide:6≤w) (fit:fits w r.1) (valid:mark w r) (h:plate F w t r)
    {u v:Row} (h':cross w r u v) (hu:u.length=w) :
    ∃C:Dye,run (behind t F) w (span r.1) C ∧ seg (C 0) 0 w=u ∧ seg (C (span r.1)) 0 w=v := by
  obtain ⟨C,a,b,c⟩ := put (bounds (r.1,false) (by omega : 3≤w) fit) valid h' hu
  refine ⟨C,?_,b,by rw [span_rows w r.1];exact c⟩
  apply (limit (F:=behind t F) (G:=(site w (r.1,false)).2.lane (site w (r.1,false)).1 r.2)
    (n:=span r.1) (w:=w) h).mpr
  rw [span_rows w r.1]
  exact a
lemma contract (wide:6≤2*k) (h:Pile F (2*k) t rs) (a:run F (2*k) t C) :
    ∃xs:History,rstack k rs (seg (C t) 0 (2*k)::xs) ∧
      ∀z,(seg (C t) 0 (2*k)::xs)=flat k (rs.length+1) z → solid (2*k) t C z := by
  induction h with
  | base c d =>
    obtain ⟨p,m⟩ := (head c d).mp a
    have e : seg (C 12) 0 (2*k)=seg (C 0) 0 (2*k) := eq fun x _ hx=>m 12 x le_rfl (by omega)
    refine ⟨[],by rw [e,rstack];exact p,?_⟩
    intro z hz y x hy hx
    have b : seg (C 12) 0 (2*k)=same (2*k) z := (List.cons.inj hz).1
    rw [m _ _ hy hx]
    exact mono.mp (e.symm.trans b) x hx
  | @add t rs r prev fit valid p ih =>
    obtain ⟨xs,g,q⟩ := ih (first a)
    obtain ⟨u,v⟩ := inPlate wide fit valid p (second a)
    refine ⟨seg (C t) 0 (2*k)::xs,?_,?_⟩
    · rw [rstack];exact ⟨u,g⟩
    · intro z hz
      rw [List.length_cons,flat,List.replicate_succ] at hz
      obtain ⟨e,f⟩ := List.cons.inj hz
      have b := q z f
      have j : seg (C t) 0 (2*k)=same (2*k) z := (List.cons.inj f).1
      exact solidPair b (v z j e)
lemma expand (wide:6≤2*k) (h:Pile F (2*k) t rs) {u:Row} {xs:History}
    (a:rstack k rs (u::xs)) :
    ∃C:Dye,run F (2*k) t C ∧ seg (C t) 0 (2*k)=u ∧
      ∀z, solid (2*k) t C z → u::xs=flat k (rs.length+1) z := by
  induction h generalizing u xs with
  | base c d =>
    cases xs with
    | cons => simp [rstack] at a
    | nil =>
      change u∈pairedRows k at a
      obtain ⟨l,p⟩ := build u 0
      rw [paired_length a] at p
      refine ⟨fun _=>l,(head c d).mpr ⟨p.symm ▸ a,fun _ _ _ _=>rfl⟩,p,?_⟩
      intro z b
      have q : seg l 0 (2*k)=same (2*k) z := mono.mpr (fun x hx=>b 12 x le_rfl hx)
      rw [←p,q];rfl
  | @add t rs r prev fit valid p ih =>
    cases xs with
    | nil => simp [rstack] at a
    | cons v xs =>
      rw [rstack] at a
      obtain ⟨C,g,h,q⟩ := ih a.2
      have len' : v.length=2*k := by rw [←h,len]
      obtain ⟨D,j,l,b⟩ := outPlate wide fit valid p a.1 len'
      obtain ⟨E,e,m,R⟩ := join g j (h.trans l.symm)
      refine ⟨E,e,m.trans b,?_⟩
      intro z s
      have one : seg (E (t+span r.1)) 0 (2*k)=same (2*k) z :=
        mono.mpr (fun x hx=>s _ x le_rfl hx)
      rw [List.length_cons,flat,List.replicate_succ]
      exact congrArg₂ List.cons ((m.trans b).symm.trans one) (q z (R z s))
end PS.Shade
namespace PS
open Shade
lemma pile_color {F:Mesh} {k t:ℕ} {rs:List Raw} (wide:6≤2*k)
    (h:Pile F (2*k) t rs.reverse) (cap:∀x,x<2*k → F t x=capAt false x) :
    Solid F (t+1) (2*k) ↔ rconn k rs := by
  constructor
  · rintro s _ ⟨u,xs,rfl,p,a⟩
    obtain ⟨C,d,e,q⟩ := expand wide h a
    obtain ⟨z,m⟩ := s C ((foot cap).mpr ⟨d,e.symm ▸ p⟩)
    exact ⟨z,by simpa only [List.length_reverse] using q z (fun y x hy=>m y x (by omega))⟩
  · intro g C c
    obtain ⟨d,p⟩ := (foot cap).mp c
    obtain ⟨xs,m,q⟩ := contract wide h d
    obtain ⟨z,e⟩ := g _ ⟨_,_,rfl,p,m⟩
    exact ⟨z,fun y x hy=>q z (by simpa only [List.length_reverse] using e) y x (by omega)⟩
end PS
end

section
namespace PS
open OMA.S_b2_clopen_01104
theorem printed_iff (k:ℕ) (s:List Gate) (h:3≤k) (fit:∀q∈s,fits (2*k) q) :
 layout k s ↔ HasRollCycle (height s) (2*k) (grid (2*k) s) := by
 have hw:6≤2*k:=by omega
 have ev:2*k%2=0:=by omega
 have len:3≤height s:=by unfold height;omega
 have dig:=printed_digits (2*k) s
 constructor
 · rintro ⟨rs,e,ok,hc⟩
   have fit':∀q∈rs,fits (2*k) q.1:=fun q m=>fit _ (e ▸ List.mem_map_of_mem m)
   obtain ⟨F,hp,cap⟩:=lay _ rs fit' ok
   rw [e] at hp cap
   have v:=built hw ev hp cap
   simp only [List.reverse_reverse,e,←start_height] at v
   have m:=(pile_color hw hp cap).mpr hc
   rw [←start_height] at m
   exact make_cycle len (by omega) dig v.1 m v.2
 · intro hc
   obtain ⟨F,b,c,err⟩:=read_cycle len (by omega) dig hc
   obtain ⟨h0,cap⟩:=base_marks ev b
   have run (p:List Gate) (g:Gate) (q:List Gate) (e:s=p++g::q) :
     ∃f:Tile.Flow,mark (2*k) (g,f) ∧ plate F (2*k) (start p) (g,f):=by
     subst s
     exact read_plate hw (fit g (by simp)) b c err
   obtain ⟨rs,e,hp⟩:=lift_plates h0 run fit
   rw [start_height] at c
   exact ⟨rs,e,fun r m=>hp.marks r (List.mem_reverse.mpr m),(pile_color hw hp cap).mp c⟩
end PS
end

open OMA.S_b2_clopen_01104

theorem OMA.solution : type_of% @OMA.S_b2_clopen_01104.main := by
 change IsNPComplete RollCycleLang
 refine ⟨CheckWord.membership @DiceReduction.FormulaLayoutBit.Word.pred,?_⟩
 intro L h
 obtain ⟨d,hd⟩:=Direct.source h
 refine ⟨Cost.encode d,Cost.fast d,fun x=>?_⟩
 let w:=Strand.width (Direct.pieces d x)
 let g:=Strand.top (Direct.pieces d x)
 obtain ⟨hw,he,hf,ha⟩:=hd x
 have e:2*(w/2)=w:=by unfold w;omega
 have v:∀q∈g.map PS.unpack,PS.fits (2*(w/2)) q:=by
   rw [e]
   intro q hq
   obtain ⟨⟨b,j⟩,hj,rfl⟩:=List.mem_map.mp hq
   have d:=hf _ hj
   cases b <;> exact d
 have r:=PS.printed_iff (w/2) _ (by omega) v
 rw [e] at r
 exact (ha.trans r).trans (Direct.readBoard _).symm
