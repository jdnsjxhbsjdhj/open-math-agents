import OMAReductions.R_Erdos78_erdos_78_variants_li_R3_H2_R1
import Mathlib

/-! A linear-time comparison pass before running the given stack machine. -/
namespace Guard78
-- Simulation adapted from OMA78Serial by @marcusbuffett.
open Turing Function
open scoped Classical

private theorem run_map {X Y : Type} (f : X → Option X) (g : Y → Option Y) (e : X → Y)
    (step : ∀ {x z}, f x = some z → g (e x) = some (e z)) (n : ℕ) {x z : X}
    (run : (fun o : Option X => o.bind f)^[n] (some x) = some z) :
    (fun o : Option Y => o.bind g)^[n] (some (e x)) = some (e z) := by
  induction n generalizing x with
  | zero => exact congrArg (Option.map e) run
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (fun o : Option X => o.bind f)^[n] (f x) = some z at run
    change (fun o : Option Y => o.bind g)^[n] (g (e x)) = _
    cases h : f x with
    | none =>
      rw [h,Function.iterate_fixed (f := fun o : Option X => o.bind f) rfl] at run
      contradiction
    | some y => rw [step h]; exact ih (h ▸ run)

private lemma init_stk (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = update (fun _ => []) M.k₀ xs := by
  funext k
  by_cases h : k=M.k₀
  · subst k; simp [initList]
  · simp [initList,h]

private lemma halt_stk (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = update (fun _ => []) M.k₁ xs := by
  funext k
  by_cases h : k=M.k₁
  · subst k; simp [haltList]
  · simp [haltList,h]

private theorem cfg_ext {ι Λ σ : Type} {Γ : ι → Type} {c d : TM2.Cfg Γ Λ σ}
    (h : c.l = d.l) (v : c.var = d.var) (s : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

private theorem frame (M : FinTM2) {I Q V : Type} {A : I → Type} [DecidableEq I]
    (loc : M.K ↪ I) (sym : ∀ k, M.Γ k ≃ A (loc k))
    (into : M.σ → V) (out : V → M.σ) (retract : ∀ v, out (into v) = v)
    (tag : M.Λ → Q) (stop : Option Q) :
    ∃ (compile : M.Λ → TM2.Stmt A Q V) (cfg : M.Cfg → TM2.Cfg A Q V),
      (∀ (P : Q → TM2.Stmt A Q V), (∀ l, P (tag l) = compile l) →
        ∀ {c d : M.Cfg}, M.step c = some d → TM2.step P (cfg c) = some (cfg d)) ∧
      (∀ xs, cfg (initList M xs) = ⟨some (tag M.main), into M.initialState,
        update (fun _ => []) (loc M.k₀) (xs.map (sym M.k₀))⟩) ∧
      (∀ ys, cfg (haltList M ys) = ⟨stop, into M.initialState,
        update (fun _ => []) (loc M.k₁) (ys.map (sym M.k₁))⟩) := by
  let storeMap (s : ∀ k,List (M.Γ k)) (j : I) : List (A j) :=
    if h : ∃ k,loc k = j then h.choose_spec ▸ (s h.choose).map (sym h.choose) else []

  have storeMap_at (s : ∀ k,List (M.Γ k)) (k) : storeMap s (loc k) = (s k).map (sym k) := by
    unfold storeMap
    split
    · rename_i h
      have aux (i : M.K) (e : loc i = loc k) : (e ▸ (s i).map (sym i)) = (s k).map (sym k) := by
        obtain rfl := loc.injective e
        rfl
      exact aux h.choose h.choose_spec
    · rename_i h
      exact (h ⟨k,rfl⟩).elim

  have storeMap_update (s : ∀ k,List (M.Γ k)) (k) (xs : List (M.Γ k)) :
      storeMap (update s k xs) = update (storeMap s) (loc k) (xs.map (sym k)) := by
    funext j
    by_cases h : ∃ i,loc i = j
    · obtain ⟨i,rfl⟩ := h
      by_cases hi : i=k
      · subst i; simp [storeMap_at]
      · simp [storeMap_at,update_of_ne hi,update_of_ne (loc.injective.ne hi)]
    · simp [storeMap,h,update_of_ne (show j ≠ loc k from fun e => h ⟨k,e.symm⟩)]

  let lab (q : Option M.Λ) : Option Q := q.elim stop (fun l => some (tag l))

  let cfg (c : M.Cfg) : TM2.Cfg A Q V := ⟨lab c.l,into c.var,storeMap c.stk⟩

  let stmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt A Q V :=
    TM2.Stmt.rec (motive := fun _ => TM2.Stmt A Q V)
      (fun k f _ t => .push (loc k) (fun v => sym k (f (out v))) t)
      (fun k f _ t => .peek (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun k f _ t => .pop (loc k) (fun v a => into (f (out v) (a.map (sym k).symm))) t)
      (fun f _ t => .load (fun v => into (f (out v))) t)
      (fun f _ _ t u => .branch (fun v => f (out v)) t u)
      (fun l => .goto (fun v => tag (l (out v))))
      (match stop with | none => .halt | some l => .goto (fun _ => l))

  have sim_aux (t : TM2.Stmt M.Γ M.Λ M.σ) (v s) :
      TM2.stepAux (stmt t) (into v) (storeMap s) = cfg (TM2.stepAux t v s) := by
    have top (k) (s : ∀ j,List (M.Γ j)) :
        ((storeMap s (loc k)).head?).map (sym k).symm = (s k).head? := by
      rw [storeMap_at]
      cases s k <;> simp
    induction t generalizing v s with
    | push k f t ih =>
      simpa only [stmt,TM2.stepAux,retract,storeMap_at,List.map_cons,storeMap_update] using
        ih v (update s k (f v :: s k))
    | peek k f t ih => simp only [stmt,TM2.stepAux,retract,top,ih]
    | pop k f t ih =>
      simp only [stmt,TM2.stepAux,retract,top]
      simpa only [storeMap_at,List.map_tail,storeMap_update] using
        ih (f v (s k).head?) (update s k (s k).tail)
    | load f t ih => simp only [stmt,TM2.stepAux,retract,ih]
    | branch f t u ht hu => cases h : f v <;> simp [stmt,TM2.stepAux,retract,h,ht,hu]
    | goto f => simp [stmt,TM2.stepAux,cfg,lab,retract]
    | halt => cases h : stop <;> simp [stmt,TM2.stepAux,cfg,lab,h]

  have sim_step (P : Q → TM2.Stmt A Q V)
      (hp : ∀ l,P (tag l) = stmt (M.m l)) {c d : M.Cfg} (h : M.step c = some d) :
      TM2.step P (cfg c) = some (cfg d) := by
    rcases c with ⟨l,v,s⟩
    cases l with
    | none => cases h
    | some l =>
      have hd : TM2.stepAux (M.m l) v s = d := Option.some.inj h
      subst d
      change some (TM2.stepAux (P (tag l)) (into v) (storeMap s)) = _
      rw [hp,sim_aux]
  have store_nil : storeMap (fun _ => []) = fun _ => [] := by
    funext j
    by_cases h : ∃ k,loc k=j
    · obtain ⟨k,rfl⟩ := h
      exact storeMap_at (fun _ => []) k
    · simp [storeMap,h]

  have store_one (k) (xs : List (M.Γ k)) :
      storeMap (update (fun _ => []) k xs) =
        update (fun _ => []) (loc k) (xs.map (sym k)) := by
    rw [storeMap_update,store_nil]
  refine ⟨fun l => stmt (M.m l),cfg,fun P hp _ _ h => sim_step P hp h,?_,?_⟩
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (init_stk M xs)).trans (store_one _ _)
  · intro xs
    apply cfg_ext <;> try rfl
    exact (congrArg storeMap (halt_stk M xs)).trans (store_one _ _)

open BitstringEncoding Computability ComplexityTheory


def val : List Bool → ℕ
  | [] => 0
  | b :: t => 2 * val t + b.toNat

lemma val_nat (n : ℕ) : val (encodeNat n) = n := by
  have pos (p : PosNum) : val (encodePosNum p) = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih =>
      rw [encodePosNum,val,ih]
      change 2 * (p : ℕ) + 0 = p + (p : ℕ)
      omega
    | bit1 p ih =>
      rw [encodePosNum,val,ih]
      change 2 * (p : ℕ) + 1 = (p : ℕ) + p + 1
      omega
  have num (p : Num) : val (encodeNum p) = (p : ℕ) := by
    cases p with
    | zero => rfl
    | pos p => exact pos p
  exact (num n).trans (Num.to_of_nat n)

def cmp (a b : List Bool) (c : Bool) := decide (2 * val a < 2 * val b + c.toNat)
def nextBit (a b c : Bool) := if a = b then c else b

lemma cmp_step (a b : List Bool) (c : Bool) :
    cmp a b c = cmp a.tail b.tail (nextBit (a.head?.getD false) (b.head?.getD false) c) := by
  have split (l : List Bool) : val l = 2 * val l.tail + (l.head?.getD false).toNat := by
    cases l <;> rfl
  unfold cmp
  rw [split a, split b]
  cases a.head?.getD false <;> cases b.head?.getD false <;> cases c <;>
    simp [nextBit] <;> omega

inductive Phase where
  | skip | readX | revX | compareBits (c : Bool) | restore (c : Bool)
  deriving Fintype
open Phase

variable (M : FinTM2)
abbrev I := Fin 4 ⊕ M.K
abbrev A : I M → Type := Sum.elim (fun _ => Bool) M.Γ
abbrev Q := Phase ⊕ M.Λ
abbrev V := M.σ × Option Bool × Option Bool
abbrev St := TM2.Stmt (A M) (Q M) (V M)
abbrev S := ∀ i, List (A M i)
abbrev Cfg := TM2.Cfg (A M) (Q M) (V M)
abbrev initV : V M := (M.initialState,none,none)
abbrev empty : ∀ k, List (M.Γ k) := fun _ => []

def bank (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) : S M
  | .inl i => (![a,b,x,y] : Fin 4 → List Bool) i
  | .inr k => s k

def cfg (q : Phase) (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) : Cfg M :=
  ⟨some (.inl q), initV M, bank M a b x y s⟩

@[simp] lemma upd0 (a b x y z : List Bool) (s : ∀ k, List (M.Γ k)) :
    update (bank M a b x y s) (.inl 0) z = bank M z b x y s := by
  funext j
  rcases j with i | k
  · fin_cases i <;> simp [bank,update]
  · simp [bank,update]
@[simp] lemma get0 (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) :
    bank M a b x y s (.inl 0) = a := rfl
@[simp] lemma upd1 (a b x y z : List Bool) (s : ∀ k, List (M.Γ k)) :
    update (bank M a b x y s) (.inl 1) z = bank M a z x y s := by
  funext j
  rcases j with i | k
  · fin_cases i <;> simp [bank,update]
  · simp [bank,update]
@[simp] lemma get1 (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) :
    bank M a b x y s (.inl 1) = b := rfl
@[simp] lemma upd2 (a b x y z : List Bool) (s : ∀ k, List (M.Γ k)) :
    update (bank M a b x y s) (.inl 2) z = bank M a b z y s := by
  funext j
  rcases j with i | k
  · fin_cases i <;> simp [bank,update]
  · simp [bank,update]
@[simp] lemma get2 (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) :
    bank M a b x y s (.inl 2) = x := rfl
@[simp] lemma upd3 (a b x y z : List Bool) (s : ∀ k, List (M.Γ k)) :
    update (bank M a b x y s) (.inl 3) z = bank M a b x z s := by
  funext j
  rcases j with i | k
  · fin_cases i <;> simp [bank,update]
  · simp [bank,update]
@[simp] lemma get3 (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) :
    bank M a b x y s (.inl 3) = y := rfl
@[simp] lemma updK (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) (k : M.K) (z : List (M.Γ k)) :
    update (bank M a b x y s) (.inr k) z = bank M a b x y (update s k z) := by
  funext j
  rcases j with i | l
  · simp [bank,update]
  · by_cases h : l = k
    · subst l; simp [bank,update]
    · simp [bank,update,h]
@[simp] lemma getK (a b x y : List Bool) (s : ∀ k, List (M.Γ k)) (k : M.K) :
    bank M a b x y s (.inr k) = s k := rfl


variable (enc : Bool → M.Γ M.k₀) (out : Bool → M.Γ M.k₁)
def go (q : Phase) : St M := .load (fun _ => initV M) (.goto (fun _ => .inl q))
def popA (i : Fin 4) (t : St M) : St M :=
  .pop (.inl i) (fun v b => (v.1,b,v.2.2)) t
def bit (v : V M) := v.2.1.getD false
def block (q r : Phase) (save : Bool) : St M :=
  popA M 0 <| .push (.inl 1) (bit M) <| .branch (bit M)
    (popA M 0 <| .push (.inl 1) (bit M) <|
      if save then .push (.inl 2) (bit M) (go M q) else go M q)
    (go M r)

def front : Phase → St M
  | skip => block M skip readX false
  | readX => block M readX revX true
  | revX => popA M 2 <| .branch (fun v => v.2.1.isSome)
      (.push (.inl 3) (bit M) (go M revX)) (go M (compareBits false))
  | compareBits c =>
    popA M 0 <| .pop (.inl 3) (fun v x => (v.1,v.2.1,x)) <|
      let t : St M := .load (fun v => (M.initialState,
          some (nextBit (v.2.2.getD false) (bit M v) c),none))
        (.branch (bit M) (go M (compareBits true)) (go M (compareBits false)))
      .branch (fun v => v.2.1.isSome) (.push (.inl 1) (bit M) t)
        (.branch (fun v => v.2.2.isSome) t (go M (restore c)))
  | restore c => popA M 1 <| .branch (fun v => v.2.1.isSome)
      (if c then .push (.inr M.k₀) (fun v => enc (bit M v)) (go M (restore true))
       else go M (restore false))
      (.load (fun _ => initV M) (if c then .goto (fun _ => .inr M.main)
       else .push (.inr M.k₁) (fun _ => out false) .halt))

variable (back : M.Λ → St M)
def prog : Q M → St M := Sum.elim (front M enc out) back
def step := TM2.step (prog M enc out back)


def Run {X : Type} (f : X → Option X) (n : ℕ) (x y : X) :=
  (fun o : Option X => o.bind f)^[n] (some x) = some y

lemma Run.cons {X : Type} {f : X → Option X} {n : ℕ} {x y z : X}
    (h : f x = some y) (g : Run f n y z) : Run f (n+1) x z := by
  unfold Run
  rw [iterate_succ_apply]
  change (fun o : Option X => o.bind f)^[n] (f x) = _
  rw [h]
  exact g

lemma Run.join {X : Type} {f : X → Option X} {m n : ℕ} {x y z : X}
    (h : Run f n x y) (g : Run f m y z) : Run f (m+n) x z := by
  unfold Run at *
  rw [iterate_add_apply,h,g]

lemma scan (l a b : List Bool) : Run (step M enc out back) (l.length+1)
    (cfg M skip (delimit l ++ a) b [] [] (empty M))
    (cfg M readX a ((delimit l).reverse ++ b) [] [] (empty M)) := by
  induction l generalizing b with
  | nil => simp only [Run,List.length_nil]; simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]
  | cons d l ih =>
    simp only [delimit,List.cons_append,List.reverse_cons,List.append_assoc]
    exact Run.cons (by simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]) (ih (d :: true :: b))

lemma read (l a b x : List Bool) : Run (step M enc out back) (l.length+1)
    (cfg M readX (delimit l ++ a) b x [] (empty M))
    (cfg M revX a ((delimit l).reverse ++ b) (l.reverse ++ x) [] (empty M)) := by
  induction l generalizing b x with
  | nil => simp only [Run,List.length_nil]; simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]
  | cons d l ih =>
    simp only [delimit,List.cons_append,List.reverse_cons,List.append_assoc]
    exact Run.cons (by simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]) (ih (d :: true :: b) (d :: x))

lemma reverseX (l a b y : List Bool) : Run (step M enc out back) (l.length+1)
    (cfg M revX a b l y (empty M))
    (cfg M (compareBits false) a b [] (l.reverse ++ y) (empty M)) := by
  induction l generalizing y with
  | nil => simp only [Run,List.length_nil]; simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]
  | cons d l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact Run.cons (by simp [step,prog,TM2.step,TM2.stepAux,cfg,front,delimit,block,popA,go,bit,initV]) (ih (d :: y))


set_option maxHeartbeats 1000000 in
lemma compareRun (a x b : List Bool) (c : Bool) :
    Run (step M enc out back) (max a.length x.length + 1)
      (cfg M (compareBits c) a b [] x (empty M))
      (cfg M (restore (cmp x a c)) [] (a.reverse ++ b) [] [] (empty M)) := by
  induction a generalizing x b c with
  | nil =>
    induction x generalizing c with
    | nil =>
      cases c <;> simp [Run,cmp,val,step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV]
    | cons d x ih =>
      rw [cmp_step]
      simp only [List.tail_cons,List.tail_nil,List.head?_cons,List.head?_nil,Option.getD_some,
        Option.getD_none,List.length_nil,List.length_cons,zero_max] at ih ⊢
      refine Run.cons ?_ (ih (nextBit d false c))
      cases h : nextBit d false c <;> simp [step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV,h]
  | cons d a ih =>
    rw [cmp_step]
    cases x with
    | nil =>
      simp only [List.tail_cons,List.tail_nil,List.head?_cons,List.head?_nil,Option.getD_some,
        Option.getD_none,List.length_nil,List.length_cons,max_zero,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      have g := ih [] (d :: b) (nextBit false d c)
      simp only [List.length_nil,max_zero] at g
      refine Run.cons ?_ g
      cases h : nextBit false d c <;> simp [step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV,h]
    | cons e x =>
      simp only [List.tail_cons,List.head?_cons,Option.getD_some,List.length_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append,Nat.succ_max_succ]
      refine Run.cons ?_ (ih x (d :: b) (nextBit e d c))
      cases h : nextBit e d c <;> simp [step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV,h]


def finish (c : Bool) (l : List Bool) : Cfg M :=
  if c then ⟨some (.inr M.main),initV M,bank M [] [] [] []
    (update (empty M) M.k₀ (l.map enc))⟩
  else ⟨none,initV M,bank M [] [] [] [] (update (empty M) M.k₁ [out false])⟩

lemma replay (b t : List Bool) (c : Bool) :
    Run (step M enc out back) (b.length+1)
      (cfg M (restore c) [] b [] [] (if c then update (empty M) M.k₀ (t.map enc) else (empty M)))
      (finish M enc out c (b.reverse ++ t)) := by
  induction b generalizing t with
  | nil =>
    cases c <;> simp [Run,finish,step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV]
  | cons d b ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Run.cons ?_ (ih (d :: t))
    cases c <;> simp [step,prog,TM2.step,TM2.stepAux,cfg,front,popA,go,bit,initV]


lemma guardRun (l x a : List Bool) :
    let w := delimit l ++ (delimit x ++ a)
    ∃ n ≤ 5 * w.length + 5, Run (step M enc out back) n (cfg M skip w [] [] [] (empty M))
      (finish M enc out (cmp x a false) w) := by
  intro w
  have h₁ := scan M enc out back l (delimit x ++ a) []
  have h₂ := read M enc out back x a (delimit l).reverse []
  have h₃ := reverseX M enc out back x.reverse a ((delimit x).reverse ++ (delimit l).reverse) []
  have h₄ := compareRun M enc out back a x ((delimit x).reverse ++ (delimit l).reverse) false
  have h₅ := replay M enc out back w.reverse [] (cmp x a false)
  have emp : update (empty M) M.k₀ [] = (empty M) := by
    exact update_eq_self _ _
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₁ h₂ h₃ h₅
  simp only [List.map_nil,emp,ite_self] at h₅
  have hw : w.reverse = a.reverse ++ ((delimit x).reverse ++ (delimit l).reverse) := by
    simp [w]
  rw [hw] at h₅
  refine ⟨_,?_,((((h₁.join h₂).join h₃).join h₄).join h₅)⟩
  simp only [w,List.length_append,length_delimit]
  omega

lemma startBank (l : List Bool) :
    update (fun i : I M => ([] : List (A M i))) (.inl 0) l = bank M l [] [] [] (empty M) := by
  funext j
  rcases j with i | k
  · fin_cases i <;> simp [bank,update]
  · simp [bank,update,empty]

lemma endBank (k : M.K) (l : List (M.Γ k)) :
    update (fun i : I M => ([] : List (A M i))) (.inr k) l =
      bank M [] [] [] [] (update (empty M) k l) := by
  have he : (fun i : I M => ([] : List (A M i))) = bank M [] [] [] [] (empty M) := by
    funext j
    rcases j with i | t
    · fin_cases i <;> rfl
    · rfl
  rw [he,updK]


def machine : FinTM2 := {
  K := I M
  kFin := by letI := M.kFin; infer_instance
  k₀ := .inl 0
  k₁ := .inr M.k₁
  Γ := A M
  Λ := Q M
  main := .inl skip
  ΛFin := by letI := M.ΛFin; infer_instance
  σ := V M
  initialState := initV M
  σFin := by letI := M.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog M enc out back }

lemma start (l : List Bool) :
    initList (machine M enc out back) l = cfg M skip l [] [] [] (empty M) := by
  apply cfg_ext <;> try rfl
  exact (init_stk _ _).trans (startBank M l)

lemma stop (l : List (M.Γ M.k₁)) :
    haltList (machine M enc out back) l =
    (⟨none,initV M,bank M [] [] [] [] (update (empty M) M.k₁ l)⟩ : Cfg M) := by
  apply cfg_ext <;> try rfl
  exact (halt_stk _ _).trans (endBank M _ l)

abbrev Input := List Bool × ℕ × ℕ
lemma pre (p : Input) :
    ∃ n ≤ 5 * (bitEncode p).length + 5,
      Run (step M enc out back) n (initList (machine M enc out back) (bitEncode p))
        (finish M enc out (decide (p.2.1 < p.2.2)) (bitEncode p)) := by
  rw [start]
  have h : cmp (encodeNat p.2.1) (encodeNat p.2.2) false = decide (p.2.1 < p.2.2) := by
    simp [cmp,val_nat]
  rw [← h]
  exact guardRun M enc out back (bitEncode p.1) (encodeNat p.2.1) (encodeNat p.2.2)

end Guard78
open Guard78 Turing ComplexityTheory BitstringEncoding
open scoped Classical

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3_H2_R1.H3 := by
  intro f hf
  obtain ⟨F⟩ := hf
  let M := F.tm
  let enc : Bool → M.Γ M.k₀ := F.inputAlphabet.invFun
  let out : Bool → M.Γ M.k₁ := F.outputAlphabet.invFun
  obtain ⟨back,e,sim,si,so⟩ := frame M (A := A M) (Q := Q M) (V := V M)
    ⟨Sum.inr,Sum.inr_injective⟩ (fun _ => Equiv.refl _)
    (fun v => (v,none,none)) Prod.fst (fun _ => rfl) Sum.inr none
  let P := machine M enc out back
  refine ⟨{ tm := P
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := F.outputAlphabet
            time := F.time + (Polynomial.C 5 * Polynomial.X + Polynomial.C 5)
            outputsFun := ?_ }⟩
  intro p
  have hp := pre M enc out back p
  let n := hp.choose
  have hn := hp.choose_spec.1
  have hpre := hp.choose_spec.2
  have beginRun : Run P.step n (initList P ((bitEncode p).map id))
      (finish M enc out (decide (p.2.1 < p.2.2)) (bitEncode p)) := by
    erw [List.map_id (bitEncode p)]
    exact hpre
  by_cases h : p.2.1 < p.2.2
  · obtain ⟨⟨i,hi⟩,ht⟩ := F.outputsFun p
    have r := run_map M.step P.step e
      (fun h => sim (prog M enc out back) (fun _ => rfl) h) i
      (x := initList M ((bitEncode p).map enc))
      (z := haltList M [out (f p)]) hi
    rw [si,so] at r
    erw [endBank M M.k₀,endBank M M.k₁] at r
    have mid (xs : List (M.Γ M.k₀)) : xs.map (Equiv.refl _) = xs := List.map_id xs
    erw [mid ((bitEncode p).map enc)] at r
    rw [decide_eq_true h] at beginRun
    refine ⟨⟨i+n,?_⟩,?_⟩
    · rw [if_pos h]
      have last : Run P.step i (finish M enc out true (bitEncode p))
          (haltList P [out (f p)]) := by
        erw [stop M enc out back [out (f p)]]
        exact r
      exact beginRun.join last
    · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact Nat.add_le_add ht hn
  · rw [decide_eq_false h] at beginRun
    refine ⟨⟨n,?_⟩,?_⟩
    · rw [if_neg h]
      have last : finish M enc out false (bitEncode p) = haltList P [out false] :=
        (stop M enc out back _).symm
      rw [last] at beginRun
      exact beginRun
    · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      exact hn.trans (Nat.le_add_left _ _)

