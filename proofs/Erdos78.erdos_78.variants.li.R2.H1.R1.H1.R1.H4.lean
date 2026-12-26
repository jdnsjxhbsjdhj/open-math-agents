import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H4`:
any `TM2ComputableInPolyTime id (fun b : Bool => [b]) ext` machine can be wrapped
with a linear-time decoder for `BitstringEncoding (List Bool)` (which encodes each
bit `b` as `[true, b, false]`) to yield `IsPolyTime ext`.
-/

namespace OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H4

open Computability Turing StateTransition BitstringEncoding ComplexityTheory Function

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

inductive Aux
  | inp | rev
  deriving DecidableEq

instance : Fintype Aux :=
  ⟨{.inp, .rev}, by intro k; cases k <;> simp⟩

inductive Ph
  | read0 | read1 | read2 | emit
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.read0, .read1, .read2, .emit}, by intro x; cases x <;> simp⟩

abbrev Reg := Option Bool × Bool

def defaultReg : Reg := (none, false)

section Machine
variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Aux ⊕ M.K → Type :=
  fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def resetGoto (t : M.Λ ⊕ Ph) : TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg) :=
  .load (fun v => (v.1, defaultReg)) (.goto fun _ => t)

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Reg)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .read0 =>
    .pop (Sum.inl .inp) (fun v o => (v.1, o, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.branch (fun v => v.2.1.getD false)
          (resetGoto M (Sum.inr .read1))
          (resetGoto M (Sum.inr .emit)))
        (resetGoto M (Sum.inr .emit))
  | Sum.inr .read1 =>
    .pop (Sum.inl .inp) (fun v o => (v.1, none, o.getD false))
      (.goto fun _ => Sum.inr .read2)
  | Sum.inr .read2 =>
    .pop (Sum.inl .inp) (fun v _ => (v.1, none, v.2.2)) <|
      .push (Sum.inl .rev) (fun v => v.2.2)
        (resetGoto M (Sum.inr .read0))
  | Sum.inr .emit =>
    .pop (Sum.inl .rev) (fun v o => (v.1, o, false)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.1.getD false))
          (resetGoto M (Sum.inr .emit)))
        (resetGoto M (Sum.inl M.main))

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Aux ⊕ M.K
    k₀ := Sum.inl .inp
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .read0
    σ := M.σ × Reg
    initialState := (M.initialState, defaultReg)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i r : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : Aux ⊕ M.K, List (G M k)
  | Sum.inl .inp => i
  | Sum.inl .rev => r
  | Sum.inr k => S k

variable {M} {e}

@[simp] lemma upd_inp (i r i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i r S) (Sum.inl .inp) i' = mk M i' r S := by
  funext k; rcases k with (_ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_rev (i r r' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i r S) (Sum.inl .rev) r' = mk M i r' S := by
  funext k; rcases k with (_ | _) | k <;> simp [Function.update, mk]

@[simp] lemma upd_inr (i r : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (G M (Sum.inr k))) :
    Function.update (mk M i r S) (Sum.inr k) v = mk M i r (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h; simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, defaultReg), mk M [] [] c.stk⟩

def cfg (l : Ph) (rReg : Reg) (i r : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, rReg), mk M i r S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, defaultReg) (mk M [] [] S) =
      liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, upd_inr]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, defaultReg) (mk M [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

lemma liftCfg_haltList (out : List (M.Γ M.k₁)) :
    liftCfg (e := e) (haltList M out) = haltList (N M e) out := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne; exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq; exact absurd (Sum.inr.inj heq) h
      · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  change (flip bind (N M e).step)^[n] (Option.map (liftCfg (M := M) (e := e)) (some (initList M s))) =
    some (haltList (N M e) out)
  rw [iterate_lift]
  erw [hn]
  exact congrArg some (liftCfg_haltList out)

def emptyStk (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

lemma initList_N (inp : List Bool) :
    initList (N M e) inp = cfg (M := M) (e := e) .read0 defaultReg inp [] (emptyStk M) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _) | k <;> rfl

lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

lemma length_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitEncode_list_cons, ih]; omega

lemma read_run (l r : List Bool) :
    RIn (N M e).step
      (cfg .read0 defaultReg (bitEncode l) r (emptyStk M))
      (some (cfg .emit defaultReg [] (l.reverse ++ r) (emptyStk M)))
      (3 * l.length + 1) := by
  induction l generalizing r with
  | nil =>
    rw [bitEncode_list_nil, List.reverse_nil, List.nil_append, List.length_nil]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .read0)) _ _) = _
    simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
    rfl
  | cons b l ih =>
    have h0 : (N M e).step (cfg .read0 defaultReg (bitEncode (b :: l)) r (emptyStk M)) =
        some (cfg .read1 defaultReg (b :: false :: bitEncode l) r (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .read0)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg, bitEncode_list_cons]
      rfl
    have h1 : (N M e).step (cfg .read1 defaultReg (b :: false :: bitEncode l) r (emptyStk M)) =
        some (cfg .read2 (none, b) (false :: bitEncode l) r (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .read1)) _ _) = _
      simp [prog, TM2.stepAux, mk, cfg]
      rfl
    have h2 : (N M e).step (cfg .read2 (none, b) (false :: bitEncode l) r (emptyStk M)) =
        some (cfg .read0 defaultReg (bitEncode l) (b :: r) (emptyStk M)) := by
      show some (TM2.stepAux (prog M e (Sum.inr .read2)) _ _) = _
      simp [prog, resetGoto, defaultReg, TM2.stepAux, mk, cfg]
      rfl
    have hrest := ih (b :: r)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hcomb := ((RIn.single h0).trans (RIn.single h1)).trans ((RIn.single h2).trans hrest)
    refine hcomb.mono ?_
    simp only [List.length_cons]
    omega

lemma emit_run (rx acc : List Bool) :
    RIn (N M e).step
      ⟨some (Sum.inr .emit), (M.initialState, defaultReg),
        mk M [] rx (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
      (some (liftCfg (e := e) (initList M ((rx.reverse ++ acc).map e.symm))))
      (rx.length + 1) := by
  induction rx generalizing acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil]
    refine RIn.single ?_
    show some (TM2.stepAux (prog M e (Sum.inr .emit)) _ _) = _
    simp only [prog, resetGoto, defaultReg, TM2.stepAux, mk, List.head?_nil,
      Option.isSome_none, cond_false, List.tail_nil, upd_rev, liftCfg, initList, Option.map_some]
    congr 1
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · simp only [mk]
      split
      · rename_i h; subst h; rfl
      · rfl
  | cons b rx ih =>
    have hstep : (N M e).step
        ⟨some (Sum.inr .emit), (M.initialState, defaultReg),
          mk M [] (b :: rx) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩ =
        some ⟨some (Sum.inr .emit), (M.initialState, defaultReg),
          mk M [] rx (fun k => if h : k = M.k₀ then h ▸ (b :: acc).map e.symm else [])⟩ := by
      show some (TM2.stepAux (prog M e (Sum.inr .emit)) _ _) = _
      simp only [prog, resetGoto, defaultReg, TM2.stepAux, mk, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, upd_rev, upd_inr]
      congr 2
      funext k
      rcases k with (_ | _) | k
      · rfl
      · rfl
      · by_cases h : k = M.k₀
        · subst h; simp [Function.update, mk]
        · simp [Function.update, mk, h]
    have hrest := ih (b :: acc)
    have h1 : RIn (N M e).step
        ⟨some (Sum.inr .emit), (M.initialState, defaultReg),
          mk M [] (b :: rx) (fun k => if h : k = M.k₀ then h ▸ acc.map e.symm else [])⟩
        (some (liftCfg (e := e) (initList M ((rx.reverse ++ (b :: acc)).map e.symm))))
        ((b :: rx).length + 1) :=
      ((RIn.single hstep).trans hrest).mono (by simp only [List.length_cons]; omega)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h1

lemma decode_run (l : List Bool) :
    RIn (N M e).step
      (initList (N M e) (bitEncode l))
      (some (liftCfg (e := e) (initList M (l.map e.symm))))
      (4 * l.length + 2) := by
  rw [initList_N]
  have h1 := read_run (M := M) (e := e) l []
  simp only [List.append_nil] at h1
  have h2 := emit_run (M := M) (e := e) l.reverse []
  simp only [List.map_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h2' : cfg (M := M) (e := e) .emit defaultReg [] l.reverse (emptyStk M) =
      ⟨some (Sum.inr .emit), (M.initialState, defaultReg),
        mk M [] l.reverse (fun k => if h : k = M.k₀ then h ▸ ([] : List Bool).map e.symm else [])⟩ := by
    simp only [cfg, defaultReg]
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · simp only [mk]
      split
      · rename_i h; subst h; rfl
      · rfl
  rw [h2'] at h1
  exact (h1.trans h2).mono (by omega)

end Machine

end OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H4

open OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H4 Turing Computability ComplexityTheory BitstringEncoding in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1.H4 := by
  intro ext hExt
  obtain ⟨M⟩ := hExt
  let P : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + M.time
  refine ⟨{
    tm := N M.tm M.inputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := M.outputAlphabet
    time := P
    outputsFun := ?_ }⟩
  intro l
  have hpre := decode_run (M := M.tm) (e := M.inputAlphabet) l
  have hM := M.outputsFun l
  change TM2OutputsInTime M.tm (List.map M.inputAlphabet.invFun l) _ _ at hM
  have hrun := hpre.trans (run_M (M := M.tm) (e := M.inputAlphabet) hM)
  have hlen : l.length ≤ (bitEncode l).length := by
    rw [length_bitEncode_list]
    omega
  have htime : 4 * l.length + 2 + M.time.eval l.length ≤ P.eval (bitEncode l).length := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hm := eval_mono M.time hlen
    omega
  have hrun' := hrun.mono htime
  have hmap : List.map ((Equiv.refl Bool :
      (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := List Bool)).encode l) = bitEncode l :=
    List.map_id _
  have key : ∀ inp : List Bool, inp = bitEncode l →
      TM2OutputsInTime (N M.tm M.inputAlphabet) inp
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := Bool)).encode (ext l))))
        (P.eval ((BitstringEncoding.toEncoding (α := List Bool)).encode l).length) := by
    rintro inp rfl
    exact Classical.choice (by
      obtain ⟨n, hn, hexec⟩ := hrun'
      exact ⟨⟨⟨n, hexec⟩, hn⟩⟩)
  exact key _ hmap
