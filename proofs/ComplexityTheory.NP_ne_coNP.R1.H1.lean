import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1

/-
# Direct Cook–Reckhow verifier machine (H1)

Directly compiles a polynomial-time verifier `R` and witness-length polynomial `p` into a single
`FinTM2` computing `H1`, using unary Horner evaluation of `p.eval x.length` and direct embedded
simulation of `R`'s machine.
-/

namespace OMA.CookReckhowCompact

open ComplexityTheory BitstringEncoding Turing Turing.TM2 Turing.TM2.Stmt StateTransition

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

/- ### Generic `EvalsToInTime`, `Polynomial ℕ`, and `BitstringEncoding` helpers -/

private def evals_step {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evals_halt {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  evals_step h

private def evals_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hmn : m ≤ n) : EvalsToInTime f a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

private def evals_chain {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evals_mono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

private lemma bitEncode_pair_def (x w : List Bool) :
    bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl

private lemma bitEncode_bool_def (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_list_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitEncode_list_cons, ih]; omega

private lemma undelimit_eq_some_iff : ∀ {z x w : List Bool},
    undelimit z = some (x, w) → z = delimit x ++ w
  | [], _, _, h => by cases h
  | false :: rest, _, _, h => by simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | [true], _, _, h => by cases h
  | true :: b₂ :: rest, x, w, h => by
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨x', w'⟩, hrest, hpair⟩
      cases hpair
      simp [delimit, undelimit_eq_some_iff hrest]

private lemma length_pair_le_of_undelimit {z x w : List Bool} (h : undelimit z = some (x, w)) :
    (bitEncode (x, w)).length ≤ (bitEncode z).length ∧
    x.length ≤ z.length ∧ w.length ≤ z.length := by
  have hz := undelimit_eq_some_iff h
  subst hz
  simp only [bitEncode_pair_def, List.length_append, length_delimit, bitEncode_list_len]
  omega

/- ### Pushing constant lists onto a stack in a single TM2 step -/

private def pushMany {K Λ σ : Type} {Γ : K → Type} (k : K) (v : Γ k) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | n + 1, q => push k (fun _ => v) (pushMany k v n q)

private lemma stepAux_pushMany {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (k : K) (v : Γ k) (n : ℕ) (q : TM2.Stmt Γ Λ σ) (s : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushMany k v n q) s S =
      TM2.stepAux q s (Function.update S k (List.replicate n v ++ S k)) := by
  induction n generalizing S with
  | zero => simp [pushMany]
  | succ n ih =>
    simp only [pushMany, TM2.stepAux, ih, Function.update_idem, List.replicate_succ]
    congr 1; funext j; by_cases hj : j = k
    · subst hj; simp [List.cons_append]
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ']
      simp [List.append_assoc]
    · simp [hj]

private def pushBits {K Λ σ : Type} {Γ : K → Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | b :: bs, q => push k (fun _ => b) (pushBits k bs q)

private lemma stepAux_pushBits {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (k : K) (bs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (s : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushBits k bs q) s S =
      TM2.stepAux q s (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil => simp [pushBits]
  | cons b bs ih =>
    simp only [pushBits, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/- ### Main machine construction -/

noncomputable section Machine

variable (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (a : List Bool)
variable (c : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : Bool → List Bool) R)

private abbrev MK := c.tm.K ⊕ Fin 6

private abbrev MΓ : MK R c → Type
  | Sum.inl k => c.tm.Γ k
  | Sum.inr _ => Bool

private abbrev Mσ := c.tm.σ ⊕ Option Bool

private abbrev MΛ := c.tm.Λ ⊕ (Fin (p.natDegree + 1) × Fin 4) ⊕ Fin 16

private abbrev kIn {R c} : MK R c := Sum.inr 0
private abbrev sX {R c} : MK R c := Sum.inr 1
private abbrev sW {R c} : MK R c := Sum.inr 2
private abbrev sAcc {R c} : MK R c := Sum.inr 3
private abbrev sTmp {R c} : MK R c := Sum.inr 4
private abbrev sCnt {R c} : MK R c := Sum.inr 5

private abbrev lParse {p R c} : MΛ p R c := Sum.inr (Sum.inr 0)
private abbrev lReadW {p R c} : MΛ p R c := Sum.inr (Sum.inr 1)
private abbrev lCmp {p R c} : MΛ p R c := Sum.inr (Sum.inr 2)
private abbrev lClearAcc {p R c} : MΛ p R c := Sum.inr (Sum.inr 3)
private abbrev lRevW {p R c} : MΛ p R c := Sum.inr (Sum.inr 4)
private abbrev lPushW {p R c} : MΛ p R c := Sum.inr (Sum.inr 5)
private abbrev lPushX {p R c} : MΛ p R c := Sum.inr (Sum.inr 6)
private abbrev lAfterSim {p R c} : MΛ p R c := Sum.inr (Sum.inr 7)
private abbrev lRevX {p R c} : MΛ p R c := Sum.inr (Sum.inr 8)
private abbrev lEmitX {p R c} : MΛ p R c := Sum.inr (Sum.inr 9)
private abbrev lDrainIn {p R c} : MΛ p R c := Sum.inr (Sum.inr 10)
private abbrev lDrainX {p R c} : MΛ p R c := Sum.inr (Sum.inr 11)
private abbrev lDrainW {p R c} : MΛ p R c := Sum.inr (Sum.inr 12)
private abbrev lDrainAcc {p R c} : MΛ p R c := Sum.inr (Sum.inr 13)
private abbrev lDrainTmp {p R c} : MΛ p R c := Sum.inr (Sum.inr 14)
private abbrev lDrainCnt {p R c} : MΛ p R c := Sum.inr (Sum.inr 15)

private abbrev lHorner {p R c} (i : Fin (p.natDegree + 1)) (j : Fin 4) : MΛ p R c :=
  Sum.inr (Sum.inl (i, j))

private def unInl {R c} (v : Mσ R c) : c.tm.σ :=
  match v with
  | Sum.inl s => s
  | Sum.inr _ => c.tm.initialState

private def unBit {R c} (v : Mσ R c) : Bool :=
  match v with
  | Sum.inr (some b) => b
  | _ => false

private def isSome {R c} (v : Mσ R c) : Bool :=
  match v with
  | Sum.inr (some _) => true
  | _ => false

private def liftStmt :
    TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (MΓ R c) (MΛ p R c) (Mσ R c)
  | push k f q => push (Sum.inl k) (fun v => f (unInl v)) (liftStmt q)
  | peek k f q => peek (Sum.inl k) (fun v o => Sum.inl (f (unInl v) o)) (liftStmt q)
  | pop k f q => pop (Sum.inl k) (fun v o => Sum.inl (f (unInl v) o)) (liftStmt q)
  | load f q => load (fun v => Sum.inl (f (unInl v))) (liftStmt q)
  | branch f q₁ q₂ => branch (fun v => f (unInl v)) (liftStmt q₁) (liftStmt q₂)
  | goto f => goto (fun v => Sum.inl (f (unInl v)))
  | halt => goto (fun _ => lAfterSim)

private def prog : MΛ p R c → TM2.Stmt (MΓ R c) (MΛ p R c) (Mσ R c)
  | Sum.inl l => liftStmt p R c (c.tm.m l)
  | Sum.inr (Sum.inl (i, ⟨0, _⟩)) =>
      pop sAcc (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lHorner i 1)) (goto (fun _ => lHorner i 3)))
  | Sum.inr (Sum.inl (i, ⟨1, _⟩)) =>
      pop sX (fun _ o => Sum.inr o)
        (branch isSome
          (push sCnt unBit (push sTmp (fun _ => false) (goto (fun _ => lHorner i 1))))
          (goto (fun _ => lHorner i 2)))
  | Sum.inr (Sum.inl (i, ⟨2, _⟩)) =>
      pop sCnt (fun _ o => Sum.inr o)
        (branch isSome
          (push sX unBit (goto (fun _ => lHorner i 2)))
          (goto (fun _ => lHorner i 0)))
  | Sum.inr (Sum.inl (i, ⟨3, _⟩)) =>
      pop sTmp (fun _ o => Sum.inr o)
        (branch isSome
          (push sAcc (fun _ => false) (goto (fun _ => lHorner i 3)))
          (pushMany sAcc false (p.coeff i.val)
            (goto (fun _ =>
              if h : i.val > 0 then lHorner ⟨i.val - 1, by omega⟩ 0 else lCmp))))
  | Sum.inr (Sum.inl (_, ⟨_ + 4, h⟩)) => absurd h (by omega)
  | Sum.inr (Sum.inr ⟨0, _⟩) => -- lParse
      pop kIn (fun _ o => Sum.inr o)
        (branch isSome
          (pop kIn (fun _ o => Sum.inr o)
            (pop kIn (fun v _ => v)
              (branch unBit
                (pop kIn (fun _ o => Sum.inr o)
                  (branch isSome
                    (pop kIn (fun _ o => Sum.inr o)
                      (pop kIn (fun v _ => v)
                        (push sX unBit (goto (fun _ => lParse)))))
                    (goto (fun _ => lDrainIn))))
                (goto (fun _ => lReadW)))))
          (goto (fun _ => lDrainIn)))
  | Sum.inr (Sum.inr ⟨1, _⟩) => -- lReadW
      pop kIn (fun _ o => Sum.inr o)
        (branch isSome
          (pop kIn (fun _ o => Sum.inr o)
            (pop kIn (fun v _ => v)
              (push sW unBit (goto (fun _ => lReadW)))))
          (goto (fun _ => lHorner ⟨p.natDegree, Nat.lt_succ_self _⟩ 0)))
  | Sum.inr (Sum.inr ⟨2, _⟩) => -- lCmp
      pop sW (fun _ o => Sum.inr o)
        (branch isSome
          (push sCnt unBit
            (pop sAcc (fun _ o => Sum.inr o)
              (branch isSome (goto (fun _ => lCmp)) (goto (fun _ => lDrainIn)))))
          (goto (fun _ => lClearAcc)))
  | Sum.inr (Sum.inr ⟨3, _⟩) => -- lClearAcc
      pop sAcc (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lClearAcc)) (goto (fun _ => lRevW)))
  | Sum.inr (Sum.inr ⟨4, _⟩) => -- lRevW
      pop sCnt (fun _ o => Sum.inr o)
        (branch isSome (push sW unBit (goto (fun _ => lRevW))) (goto (fun _ => lPushW)))
  | Sum.inr (Sum.inr ⟨5, _⟩) => -- lPushW
      pop sW (fun _ o => Sum.inr o)
        (branch isSome
          (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm false)
            (push (Sum.inl c.tm.k₀) (fun v => c.inputAlphabet.symm (unBit v))
              (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm true)
                (goto (fun _ => lPushW)))))
          (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm false)
            (goto (fun _ => lPushX))))
  | Sum.inr (Sum.inr ⟨6, _⟩) => -- lPushX
      pop sX (fun _ o => Sum.inr o)
        (branch isSome
          (push sTmp unBit
            (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm false)
              (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm true)
                (push (Sum.inl c.tm.k₀) (fun v => c.inputAlphabet.symm (unBit v))
                  (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm true)
                    (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm true)
                      (push (Sum.inl c.tm.k₀) (fun _ => c.inputAlphabet.symm true)
                        (goto (fun _ => lPushX)))))))))
          (load (fun _ => Sum.inl c.tm.initialState) (goto (fun _ => Sum.inl c.tm.main))))
  | Sum.inr (Sum.inr ⟨7, _⟩) => -- lAfterSim
      pop (Sum.inl c.tm.k₁) (fun _ o => Sum.inr (o.map c.outputAlphabet))
        (branch unBit (goto (fun _ => lRevX)) (goto (fun _ => lDrainIn)))
  | Sum.inr (Sum.inr ⟨8, _⟩) => -- lRevX
      pop sTmp (fun _ o => Sum.inr o)
        (branch isSome (push sX unBit (goto (fun _ => lRevX))) (goto (fun _ => lEmitX)))
  | Sum.inr (Sum.inr ⟨9, _⟩) => -- lEmitX
      pop sX (fun _ o => Sum.inr o)
        (branch isSome
          (push kIn (fun _ => false)
            (push kIn unBit
              (push kIn (fun _ => true) (goto (fun _ => lEmitX)))))
          (load (fun _ => Sum.inl c.tm.initialState) halt))
  | Sum.inr (Sum.inr ⟨10, _⟩) => -- lDrainIn
      pop kIn (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainIn)) (goto (fun _ => lDrainX)))
  | Sum.inr (Sum.inr ⟨11, _⟩) => -- lDrainX
      pop sX (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainX)) (goto (fun _ => lDrainW)))
  | Sum.inr (Sum.inr ⟨12, _⟩) => -- lDrainW
      pop sW (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainW)) (goto (fun _ => lDrainAcc)))
  | Sum.inr (Sum.inr ⟨13, _⟩) => -- lDrainAcc
      pop sAcc (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainAcc)) (goto (fun _ => lDrainTmp)))
  | Sum.inr (Sum.inr ⟨14, _⟩) => -- lDrainTmp
      pop sTmp (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainTmp)) (goto (fun _ => lDrainCnt)))
  | Sum.inr (Sum.inr ⟨15, _⟩) => -- lDrainCnt
      pop sCnt (fun _ o => Sum.inr o)
        (branch isSome (goto (fun _ => lDrainCnt))
          (pushBits kIn (bitEncode a).reverse
            (load (fun _ => Sum.inl c.tm.initialState) halt)))

  | Sum.inr (Sum.inr ⟨_ + 16, h⟩) => absurd h (by omega)

private abbrev M : FinTM2 where
  K := MK R c
  k₀ := kIn
  k₁ := kIn
  Γ := MΓ R c
  Λ := MΛ p R c
  main := lParse
  σ := Mσ R c
  initialState := Sum.inl c.tm.initialState
  m := prog p R a c

/- ### Stack-tuple helper for clean configurations -/

private def mkStk (orig : ∀ k : c.tm.K, List (c.tm.Γ k))
    (i0 i1 i2 i3 i4 i5 : List Bool) : ∀ k : MK R c, List (MΓ R c k)
  | Sum.inl k => orig k
  | Sum.inr ⟨0, _⟩ => i0
  | Sum.inr ⟨1, _⟩ => i1
  | Sum.inr ⟨2, _⟩ => i2
  | Sum.inr ⟨3, _⟩ => i3
  | Sum.inr ⟨4, _⟩ => i4
  | Sum.inr ⟨5, _⟩ => i5
  | Sum.inr ⟨_ + 6, h⟩ => absurd h (by omega)

private def emptyOrig : ∀ k : c.tm.K, List (c.tm.Γ k) := fun _ => []

private def mkCfg (l : Option (MΛ p R c)) (v : Mσ R c)
    (orig : ∀ k : c.tm.K, List (c.tm.Γ k))
    (i0 i1 i2 i3 i4 i5 : List Bool) : (M p R a c).Cfg :=
  ⟨l, v, mkStk R c orig i0 i1 i2 i3 i4 i5⟩

private lemma mkStk_upd_inr0 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i0' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) kIn i0' =
      mkStk R c orig i0' i1 i2 i3 i4 i5 := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [kIn])]; rfl
  · match j with
    | 0 => change Function.update _ kIn _ kIn = _; rw [Function.update_self]; rfl
    | 1 | 2 | 3 | 4 | 5 => rw [Function.update_of_ne (by simp [kIn])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inr1 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i1' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) sX i1' =
      mkStk R c orig i0 i1' i2 i3 i4 i5 := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [sX])]; rfl
  · match j with
    | 1 => change Function.update _ sX _ sX = _; rw [Function.update_self]; rfl
    | 0 | 2 | 3 | 4 | 5 => rw [Function.update_of_ne (by simp [sX])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inr2 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i2' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) sW i2' =
      mkStk R c orig i0 i1 i2' i3 i4 i5 := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [sW])]; rfl
  · match j with
    | 2 => change Function.update _ sW _ sW = _; rw [Function.update_self]; rfl
    | 0 | 1 | 3 | 4 | 5 => rw [Function.update_of_ne (by simp [sW])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inr3 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i3' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) sAcc i3' =
      mkStk R c orig i0 i1 i2 i3' i4 i5 := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [sAcc])]; rfl
  · match j with
    | 3 => change Function.update _ sAcc _ sAcc = _; rw [Function.update_self]; rfl
    | 0 | 1 | 2 | 4 | 5 => rw [Function.update_of_ne (by simp [sAcc])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inr4 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i4' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) sTmp i4' =
      mkStk R c orig i0 i1 i2 i3 i4' i5 := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [sTmp])]; rfl
  · match j with
    | 4 => change Function.update _ sTmp _ sTmp = _; rw [Function.update_self]; rfl
    | 0 | 1 | 2 | 3 | 5 => rw [Function.update_of_ne (by simp [sTmp])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inr5 {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5 : _) (i5' : List Bool) :
    @Function.update (MK R c) (fun k => List (MΓ R c k)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) sCnt i5' =
      mkStk R c orig i0 i1 i2 i3 i4 i5' := by
  let _ : DecidableEq (MK R c) := inst; funext k; rcases k with k | ⟨j, hj⟩
  · rw [Function.update_of_ne (by simp [sCnt])]; rfl
  · match j with
    | 5 => change Function.update _ sCnt _ sCnt = _; rw [Function.update_self]; rfl
    | 0 | 1 | 2 | 3 | 4 => rw [Function.update_of_ne (by simp [sCnt])]; rfl
    | _ + 6 => omega

private lemma mkStk_upd_inl {inst : DecidableEq (MK R c)} (orig i0 i1 i2 i3 i4 i5) (k : c.tm.K) (s : List (c.tm.Γ k)) :
    @Function.update (MK R c) (fun j => List (MΓ R c j)) inst
      (mkStk R c orig i0 i1 i2 i3 i4 i5) (Sum.inl k) s =
      mkStk R c (Function.update orig k s) i0 i1 i2 i3 i4 i5 := by
  let _ : DecidableEq (MK R c) := inst; funext j; rcases j with j | ⟨j, hj⟩
  · by_cases h : j = k
    · subst h; rw [Function.update_self]; exact (Function.update_self j s orig).symm
    · rw [Function.update_of_ne (by simp [h])]; change orig j = Function.update orig k s j
      exact (Function.update_of_ne h s orig).symm
  · rw [Function.update_of_ne (by simp)]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega

private lemma initList_eq (s : List Bool) :
    initList (M p R a c) s = mkCfg p R a c (some lParse) (Sum.inl c.tm.initialState)
      (emptyOrig R c) s [] [] [] [] [] := by
  cases h : initList (M p R a c) s with
  | mk l v stk =>
    simp only [initList, M, mkCfg] at h ⊢
    cases h
    congr 1
    funext k; rcases k with k | ⟨j, hj⟩
    · change dite (Sum.inl k = (kIn : MK R c)) _ _ = _
      rw [dif_neg (by simp [kIn])]; rfl
    · match j with
      | 0 => change dite (kIn = (kIn : MK R c)) _ _ = _; rw [dif_pos rfl]; rfl
      | 1 | 2 | 3 | 4 | 5 =>
          change dite (Sum.inr ⟨_, hj⟩ = (kIn : MK R c)) _ _ = _
          rw [dif_neg (by simp [kIn])]; rfl
      | _ + 6 => omega

private lemma haltList_eq (s : List Bool) :
    haltList (M p R a c) s = mkCfg p R a c none (Sum.inl c.tm.initialState)
      (emptyOrig R c) s [] [] [] [] [] := by
  cases h : haltList (M p R a c) s with
  | mk l v stk =>
    simp only [haltList, M, mkCfg] at h ⊢
    cases h
    congr 1
    funext k; rcases k with k | ⟨j, hj⟩
    · change dite (Sum.inl k = (kIn : MK R c)) _ _ = _
      rw [dif_neg (by simp [kIn])]; rfl
    · match j with
      | 0 => change dite (kIn = (kIn : MK R c)) _ _ = _; rw [dif_pos rfl]; rfl
      | 1 | 2 | 3 | 4 | 5 =>
          change dite (Sum.inr ⟨_, hj⟩ = (kIn : MK R c)) _ _ = _
          rw [dif_neg (by simp [kIn])]; rfl
      | _ + 6 => omega

/- ### Embedded simulation of `c.tm` -/

private lemma stepAux_liftStmt (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ)
    (v : c.tm.σ) (orig : ∀ k : c.tm.K, List (c.tm.Γ k)) (i0 i1 i2 i3 i4 i5 : List Bool) :
    let r := TM2.stepAux q v orig
    TM2.stepAux (liftStmt p R c q) (Sum.inl v) (mkStk R c orig i0 i1 i2 i3 i4 i5) =
      mkCfg p R a c (match r.l with | some l => some (Sum.inl l) | none => some lAfterSim)
        (Sum.inl r.var) r.stk i0 i1 i2 i3 i4 i5 := by
  induction q generalizing v orig with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, unInl, mkStk, mkStk_upd_inl]
    exact ih v (Function.update orig k (f v :: orig k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, unInl, mkStk]
    exact ih (f v (orig k).head?) orig
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, unInl, mkStk, mkStk_upd_inl]
    exact ih (f v (orig k).head?) (Function.update orig k (orig k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux, unInl]
    exact ih (f v) orig
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, unInl]
    cases f v <;> [exact ih₂ v orig; exact ih₁ v orig]
  | goto f =>
    simp [liftStmt, TM2.stepAux, unInl, mkCfg]
  | halt =>
    simp [liftStmt, TM2.stepAux, mkCfg]

private lemma sim_iter (n : ℕ) (cfg₁ cfg₂ : c.tm.Cfg) (i0 i1 i2 i3 i4 i5 : List Bool)
    (h : (flip bind c.tm.step)^[n] (some cfg₁) = some cfg₂) :
    (flip bind (M p R a c).step)^[n]
      (some (mkCfg p R a c (match cfg₁.l with | some l => some (Sum.inl l) | none => some lAfterSim)
        (Sum.inl cfg₁.var) cfg₁.stk i0 i1 i2 i3 i4 i5)) =
      some (mkCfg p R a c (match cfg₂.l with | some l => some (Sum.inl l) | none => some lAfterSim)
        (Sum.inl cfg₂.var) cfg₂.stk i0 i1 i2 i3 i4 i5) := by
  induction n generalizing cfg₁ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases cfg₁ with ⟨_ | l, v, orig⟩
    · have hnone : ∀ m, (flip bind c.tm.step)^[m] none = none := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      change (flip bind c.tm.step)^[n] none = some cfg₂ at h
      rw [hnone] at h; cases h
    · simp only [flip, FinTM2.step] at h ⊢
      have hstep : (M p R a c).step (mkCfg p R a c (some (Sum.inl l)) (Sum.inl v) orig i0 i1 i2 i3 i4 i5) =
          some (mkCfg p R a c
            (match (TM2.stepAux (c.tm.m l) v orig).l with
              | some l' => some (Sum.inl l') | none => some lAfterSim)
            (Sum.inl (TM2.stepAux (c.tm.m l) v orig).var)
            (TM2.stepAux (c.tm.m l) v orig).stk i0 i1 i2 i3 i4 i5) := by
        simp only [FinTM2.step, TM2.step, mkCfg, M, prog]
        exact congrArg some (stepAux_liftStmt p R a c (c.tm.m l) v orig i0 i1 i2 i3 i4 i5)
      change (flip bind (M p R a c).step)^[n]
        ((M p R a c).step (mkCfg p R a c (some (Sum.inl l)) (Sum.inl v) orig i0 i1 i2 i3 i4 i5)) = _
      rw [hstep]
      exact ih (TM2.stepAux (c.tm.m l) v orig) h

private def runSim (x w : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (Sum.inl c.tm.main)) (Sum.inl c.tm.initialState)
        (initList c.tm ((bitEncode (x, w)).map c.inputAlphabet.symm)).stk [] [] [] [] x [])
      (some (mkCfg p R a c (some lAfterSim) (Sum.inl c.tm.initialState)
        (haltList c.tm ([R (x, w)].map c.outputAlphabet.symm)).stk [] [] [] [] x []))
      (c.time.eval (bitEncode (x, w)).length) := by
  have hout := c.outputsFun (x, w)
  refine ⟨⟨hout.steps, ?_⟩, hout.steps_le_m⟩
  have hsim := sim_iter p R a c hout.steps
    (initList c.tm ((bitEncode (x, w)).map c.inputAlphabet.symm))
    (haltList c.tm ([R (x, w)].map c.outputAlphabet.symm))
    [] [] [] [] x [] hout.evals_in_steps
  simpa [initList, haltList] using hsim

/- ### Drain & emit `a` phase -/

private def runDrain (v : Mσ R c) (i0 i1 i2 i3 i4 i5 : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainIn) v (emptyOrig R c) i0 i1 i2 i3 i4 i5)
      (some (haltList (M p R a c) (bitEncode a)))
      (i0.length + i1.length + i2.length + i3.length + i4.length + i5.length + 6) := by
  have d0 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainIn) v (emptyOrig R c) s i1 i2 i3 i4 i5)
      (some (mkCfg p R a c (some lDrainX) (Sum.inr none) (emptyOrig R c) [] i1 i2 i3 i4 i5))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      exact evals_step (by simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome]; rfl
  have d1 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainX) v (emptyOrig R c) [] s i2 i3 i4 i5)
      (some (mkCfg p R a c (some lDrainW) (Sum.inr none) (emptyOrig R c) [] [] i2 i3 i4 i5))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      exact evals_step (by simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, isSome]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, isSome]; rfl
  have d2 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainW) v (emptyOrig R c) [] [] s i3 i4 i5)
      (some (mkCfg p R a c (some lDrainAcc) (Sum.inr none) (emptyOrig R c) [] [] [] i3 i4 i5))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      exact evals_step (by simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, isSome]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, isSome]; rfl
  have d3 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainAcc) v (emptyOrig R c) [] [] [] s i4 i5)
      (some (mkCfg p R a c (some lDrainTmp) (Sum.inr none) (emptyOrig R c) [] [] [] [] i4 i5))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      exact evals_step (by simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl
  have d4 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainTmp) v (emptyOrig R c) [] [] [] [] s i5)
      (some (mkCfg p R a c (some lDrainCnt) (Sum.inr none) (emptyOrig R c) [] [] [] [] [] i5))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      exact evals_step (by simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, isSome]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, isSome]; rfl
  have d5 : ∀ v s, EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lDrainCnt) v (emptyOrig R c) [] [] [] [] [] s)
      (some (haltList (M p R a c) (bitEncode a)))
      (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      rw [haltList_eq]
      exact evals_step (by
        simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, mkStk_upd_inr0,
          isSome, stepAux_pushBits]; rfl)
    | cons b s ih =>
      refine evals_mono (evals_chain (evals_step ?_) (ih (Sum.inr (some b)))) (by simp; omega)
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, isSome]; rfl
  exact evals_mono
    (evals_chain (d0 v i0) (evals_chain (d1 _ i1) (evals_chain (d2 _ i2)
      (evals_chain (d3 _ i3) (evals_chain (d4 _ i4) (d5 _ i5))))))
    (by omega)

/- ### Parsing `bitEncode z` into `sX = x.reverse`, `sW = w.reverse` -/

private def runParseNone (v : Mσ R c) (z accX : List Bool) (hz : undelimit z = none) :
    Σ accX' : List Bool, Σ rest : List Bool,
      PLift (accX'.length ≤ accX.length + z.length ∧ rest.length ≤ 3 * z.length) ×
      EvalsToInTime (M p R a c).step
        (mkCfg p R a c (some lParse) v (emptyOrig R c) (bitEncode z) accX [] [] [] [])
        (some (mkCfg p R a c (some lDrainIn) (Sum.inr none) (emptyOrig R c) rest accX' [] [] [] []))
        (z.length + 1) := by
  match z with
  | [] =>
    refine ⟨accX, [], ⟨⟨by simp, by simp⟩⟩, evals_step ?_⟩
    simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome, bitEncode_list_nil]; rfl
  | false :: _ => simp [undelimit] at hz
  | [true] =>
    refine ⟨accX, [], ⟨⟨by simp, by simp⟩⟩, evals_mono (evals_step ?_) (by simp)⟩
    simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome, unBit,
      bitEncode_list_cons, bitEncode_list_nil]; rfl
  | true :: b :: rest =>
    have hrest : undelimit rest = none := by
      simp only [undelimit, Option.map_eq_none_iff] at hz; exact hz
    obtain ⟨accX', rest', ⟨⟨h1, h2⟩⟩, hrun⟩ := runParseNone (Sum.inr (some b)) rest (b :: accX) hrest
    refine ⟨accX', rest', ⟨⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega⟩⟩, ?_⟩
    refine evals_mono (evals_chain (evals_step ?_) hrun) (by simp; omega)
    simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, mkStk_upd_inr1,
      isSome, unBit, bitEncode_list_cons]; rfl

private def runParseSome (v : Mσ R c) (x w accX : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lParse) v (emptyOrig R c) (bitEncode (delimit x ++ w)) accX [] [] [] [])
      (some (mkCfg p R a c (some lReadW) (Sum.inr (some false)) (emptyOrig R c)
        (bitEncode w) (x.reverse ++ accX) [] [] [] []))
      (x.length + 1) := by
  induction x generalizing v accX with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome, unBit,
        delimit, bitEncode_list_cons]; rfl)
  | cons b x ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lParse) v (emptyOrig R c)
          (bitEncode (delimit (b :: x) ++ w)) accX [] [] [] []) =
        some (mkCfg p R a c (some lParse) (Sum.inr (some b)) (emptyOrig R c)
          (bitEncode (delimit x ++ w)) (b :: accX) [] [] [] []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, mkStk_upd_inr1,
        isSome, unBit, delimit, bitEncode_list_cons]; rfl
    have h := evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (b :: accX))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono h (by omega)

private def runReadW (v : Mσ R c) (xR w accW : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lReadW) v (emptyOrig R c) (bitEncode w) xR accW [] [] [])
      (some (mkCfg p R a c (some (lHorner ⟨p.natDegree, Nat.lt_succ_self _⟩ 0))
        (Sum.inr none) (emptyOrig R c) [] xR (w.reverse ++ accW) [] [] []))
      (w.length + 1) := by
  induction w generalizing v accW with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, isSome,
        bitEncode_list_nil]; rfl)
  | cons b w ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lReadW) v (emptyOrig R c) (bitEncode (b :: w)) xR accW [] [] []) =
        some (mkCfg p R a c (some lReadW) (Sum.inr (some b)) (emptyOrig R c)
          (bitEncode w) xR (b :: accW) [] [] []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr0, mkStk_upd_inr2,
        isSome, unBit, bitEncode_list_cons]; rfl
    have h := evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (b :: accW))
    simpa [List.reverse_cons, List.append_assoc] using evals_mono h (by omega)

/- ### Unary Horner evaluation of `p.eval x.length` -/

private def runMulInner (i : Fin (p.natDegree + 1)) (v : Mσ R c)
    (xL wR acc tmp cnt : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (lHorner i 1)) v (emptyOrig R c) [] xL wR acc tmp cnt)
      (some (mkCfg p R a c (some (lHorner i 2)) (Sum.inr none) (emptyOrig R c)
        [] [] wR acc (List.replicate xL.length false ++ tmp) (xL.reverse ++ cnt)))
      (xL.length + 1) := by
  induction xL generalizing v tmp cnt with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, isSome]; rfl)
  | cons b xs ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some (lHorner i 1)) v (emptyOrig R c) [] (b :: xs) wR acc tmp cnt) =
        some (mkCfg p R a c (some (lHorner i 1)) (Sum.inr (some b)) (emptyOrig R c)
          [] xs wR acc (false :: tmp) (b :: cnt)) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, mkStk_upd_inr4,
        mkStk_upd_inr5, isSome, unBit]; rfl
    have h := evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (false :: tmp) (b :: cnt))
    have hrep : List.replicate xs.length false ++ false :: tmp =
        List.replicate (xs.length + 1) false ++ tmp := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    simpa [List.reverse_cons, List.append_assoc, hrep] using evals_mono h (by omega)

private def runMulRestore (i : Fin (p.natDegree + 1)) (v : Mσ R c)
    (xL wR acc tmp cnt : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (lHorner i 2)) v (emptyOrig R c) [] xL wR acc tmp cnt)
      (some (mkCfg p R a c (some (lHorner i 0)) (Sum.inr none) (emptyOrig R c)
        [] (cnt.reverse ++ xL) wR acc tmp []))
      (cnt.length + 1) := by
  induction cnt generalizing v xL with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, isSome]; rfl)
  | cons b cs ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some (lHorner i 2)) v (emptyOrig R c) [] xL wR acc tmp (b :: cs)) =
        some (mkCfg p R a c (some (lHorner i 2)) (Sum.inr (some b)) (emptyOrig R c)
          [] (b :: xL) wR acc tmp cs) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, mkStk_upd_inr1,
        isSome, unBit]; rfl
    have h := evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (b :: xL))
    simpa [List.reverse_cons, List.append_assoc] using evals_mono h (by omega)

private def runMulOuter (i : Fin (p.natDegree + 1)) (v : Mσ R c)
    (xR wR acc tmp : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (lHorner i 0)) v (emptyOrig R c) [] xR wR acc tmp [])
      (some (mkCfg p R a c (some (lHorner i 3)) (Sum.inr none) (emptyOrig R c)
        [] xR wR [] (List.replicate (acc.length * xR.length) false ++ tmp) []))
      (acc.length * (2 * xR.length + 3) + 1) := by
  induction acc generalizing v tmp with
  | nil =>
    simp only [List.length_nil, zero_mul, zero_add, List.replicate_zero, List.nil_append]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl)
  | cons b acc ih =>
    have h1 : (M p R a c).step
        (mkCfg p R a c (some (lHorner i 0)) v (emptyOrig R c) [] xR wR (b :: acc) tmp []) =
        some (mkCfg p R a c (some (lHorner i 1)) (Sum.inr (some b)) (emptyOrig R c)
          [] xR wR acc tmp []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl
    have h2 := runMulInner p R a c i (Sum.inr (some b)) xR wR acc tmp []
    have h3 := runMulRestore p R a c i (Sum.inr none) [] wR acc
      (List.replicate xR.length false ++ tmp) xR.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
    have h4 := ih (Sum.inr none) (List.replicate xR.length false ++ tmp)
    have hrep : List.replicate (acc.length * xR.length) false ++
        (List.replicate xR.length false ++ tmp) =
        List.replicate ((acc.length + 1) * xR.length) false ++ tmp := by
      rw [← List.append_assoc, ← List.replicate_add]; congr 2; ring
    have hall := evals_chain (evals_step h1) (evals_chain h2 (evals_chain h3 h4))
    rw [hrep] at hall
    exact evals_mono hall (by simp; ring_nf; omega)

private def runMoveTmp (i : Fin (p.natDegree + 1)) (v : Mσ R c)
    (xR wR acc tmp : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (lHorner i 3)) v (emptyOrig R c) [] xR wR acc tmp [])
      (some (mkCfg p R a c
        (some (if h : i.val > 0 then lHorner ⟨i.val - 1, by omega⟩ 0 else lCmp))
        (Sum.inr none) (emptyOrig R c) [] xR wR
        (List.replicate (p.coeff i.val) false ++ List.replicate tmp.length false ++ acc) [] []))
      (tmp.length + 1) := by
  induction tmp generalizing v acc with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, mkStk_upd_inr3,
        isSome, stepAux_pushMany]; rfl)
  | cons b tmp ih =>
    have h1 : (M p R a c).step
        (mkCfg p R a c (some (lHorner i 3)) v (emptyOrig R c) [] xR wR acc (b :: tmp) []) =
        some (mkCfg p R a c (some (lHorner i 3)) (Sum.inr (some b)) (emptyOrig R c)
          [] xR wR (false :: acc) tmp []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, mkStk_upd_inr3, isSome]; rfl
    have h := evals_chain (evals_step h1) (ih (Sum.inr (some b)) (false :: acc))
    have hrep : List.replicate (p.coeff i.val) false ++ List.replicate tmp.length false ++ (false :: acc) =
        List.replicate (p.coeff i.val) false ++ List.replicate (tmp.length + 1) false ++ acc := by
      rw [List.append_assoc, List.append_assoc]; congr 1
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at h
    exact evals_mono h (by simp; omega)

private def hornerVal (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => hornerVal p n k (acc * n + p.coeff k)

private lemma hornerVal_eq (p : Polynomial ℕ) (n k acc : ℕ) :
    hornerVal p n k acc = acc * n ^ k + ∑ j ∈ Finset.range k, p.coeff j * n ^ j := by
  induction k generalizing acc with
  | zero => simp [hornerVal]
  | succ k ih =>
    rw [hornerVal, ih, Finset.sum_range_succ]
    ring

private lemma hornerVal_full (p : Polynomial ℕ) (n : ℕ) :
    hornerVal p n (p.natDegree + 1) 0 = p.eval n := by
  rw [hornerVal_eq, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

private def hornerTimePoly (p : Polynomial ℕ) : ℕ → Polynomial ℕ → Polynomial ℕ
  | 0, _ => 0
  | k + 1, accB =>
      accB * (3 * Polynomial.X + 3) + 2 +
        hornerTimePoly p k (accB * Polynomial.X + Polynomial.C (p.coeff k))

private def runHornerFrom (k : ℕ) (hk : k ≤ p.natDegree) (v : Mσ R c)
    (xR wR acc : List Bool) (accB : Polynomial ℕ) (hacc : acc.length ≤ accB.eval xR.length) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some (lHorner ⟨k, by omega⟩ 0)) v (emptyOrig R c) [] xR wR acc [] [])
      (some (mkCfg p R a c (some lCmp) (Sum.inr none) (emptyOrig R c)
        [] xR wR (List.replicate (hornerVal p xR.length (k + 1) acc.length) false) [] []))
      ((hornerTimePoly p (k + 1) accB).eval xR.length) := by
  induction k generalizing v acc accB with
  | zero =>
    have h1 := runMulOuter p R a c ⟨0, by omega⟩ v xR wR acc []
    have h2 := runMoveTmp p R a c ⟨0, by omega⟩ (Sum.inr none) xR wR []
      (List.replicate (acc.length * xR.length) false)
    simp only [List.append_nil, List.length_replicate, lt_self_iff_false, ↓reduceDIte] at h1 h2
    have hrep : List.replicate (p.coeff 0) false ++ List.replicate (acc.length * xR.length) false =
        List.replicate (hornerVal p xR.length 1 acc.length) false := by
      rw [← List.replicate_add]; congr 1; simp [hornerVal]; omega
    rw [hrep] at h2
    have h := evals_chain h1 h2
    refine evals_mono h ?_
    simp only [hornerTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_zero]
    have hm : acc.length * (3 * xR.length + 3) ≤ accB.eval xR.length * (3 * xR.length + 3) :=
      Nat.mul_le_mul_right _ hacc
    nlinarith
  | succ k ih =>
    have h1 := runMulOuter p R a c ⟨k + 1, by omega⟩ v xR wR acc []
    have h2 := runMoveTmp p R a c ⟨k + 1, by omega⟩ (Sum.inr none) xR wR []
      (List.replicate (acc.length * xR.length) false)
    simp only [List.append_nil, List.length_replicate, Nat.succ_pos, ↓reduceDIte,
      Nat.add_sub_cancel] at h1 h2
    let acc' := List.replicate (p.coeff (k + 1)) false ++
      List.replicate (acc.length * xR.length) false
    have hacc'len : acc'.length = acc.length * xR.length + p.coeff (k + 1) := by
      simp [acc']; omega
    have hacc'B : acc'.length ≤
        (accB * Polynomial.X + Polynomial.C (p.coeff (k + 1))).eval xR.length := by
      rw [hacc'len]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hacc) _
    have h3 := ih (by omega) (Sum.inr none) acc'
      (accB * Polynomial.X + Polynomial.C (p.coeff (k + 1))) hacc'B
    rw [hacc'len] at h3
    have h := evals_chain h1 (evals_chain h2 h3)
    refine evals_mono h ?_
    simp only [hornerTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_C]
    have hm : acc.length * (3 * xR.length + 3) ≤ accB.eval xR.length * (3 * xR.length + 3) :=
      Nat.mul_le_mul_right _ hacc
    nlinarith

/- ### Compare `w.length ≤ acc.length`, build `bitEncode (x, w)`, run `c.tm`, emit `x` or `a` -/

private def runCmpLe (v : Mσ R c) (xR wR acc cnt : List Bool) (hle : wR.length ≤ acc.length) :
    Σ acc' : List Bool, PLift (acc'.length = acc.length - wR.length) ×
      EvalsToInTime (M p R a c).step
        (mkCfg p R a c (some lCmp) v (emptyOrig R c) [] xR wR acc [] cnt)
        (some (mkCfg p R a c (some lClearAcc) (Sum.inr none) (emptyOrig R c)
          [] xR [] acc' [] (wR.reverse ++ cnt)))
        (wR.length + 1) := by
  induction wR generalizing v acc cnt with
  | nil =>
    refine ⟨acc, ⟨by simp⟩, evals_step ?_⟩
    simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, isSome]; rfl
  | cons b ws ih =>
    cases acc with
    | nil => simp at hle
    | cons a₀ acc' =>
      have hstep : (M p R a c).step
          (mkCfg p R a c (some lCmp) v (emptyOrig R c) [] xR (b :: ws) (a₀ :: acc') [] cnt) =
          some (mkCfg p R a c (some lCmp) (Sum.inr (some a₀)) (emptyOrig R c)
            [] xR ws acc' [] (b :: cnt)) := by
        simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, mkStk_upd_inr3,
          mkStk_upd_inr5, isSome, unBit]; rfl
      obtain ⟨acc'', ⟨hlen⟩, hrun⟩ := ih (Sum.inr (some a₀)) acc' (b :: cnt) (by simp at hle; omega)
      refine ⟨acc'', ⟨by simp at hlen ⊢; omega⟩, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using
        evals_mono (evals_chain (evals_step hstep) hrun) (by omega)

private def runCmpGt (v : Mσ R c) (xR wR acc cnt : List Bool) (hgt : acc.length < wR.length) :
    Σ wR' : List Bool, Σ cnt' : List Bool,
      PLift (wR'.length + cnt'.length = wR.length + cnt.length) ×
      EvalsToInTime (M p R a c).step
        (mkCfg p R a c (some lCmp) v (emptyOrig R c) [] xR wR acc [] cnt)
        (some (mkCfg p R a c (some lDrainIn) (Sum.inr none) (emptyOrig R c)
          [] xR wR' [] [] cnt'))
        (acc.length + 1) := by
  induction acc generalizing v wR cnt with
  | nil =>
    cases wR with
    | nil => simp at hgt
    | cons b ws =>
      refine ⟨ws, b :: cnt, ⟨by simp; omega⟩, evals_step ?_⟩
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, mkStk_upd_inr3,
        mkStk_upd_inr5, isSome, unBit]; rfl
  | cons a₀ acc' ih =>
    cases wR with
    | nil => simp at hgt
    | cons b ws =>
      have hstep : (M p R a c).step
          (mkCfg p R a c (some lCmp) v (emptyOrig R c) [] xR (b :: ws) (a₀ :: acc') [] cnt) =
          some (mkCfg p R a c (some lCmp) (Sum.inr (some a₀)) (emptyOrig R c)
            [] xR ws acc' [] (b :: cnt)) := by
        simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, mkStk_upd_inr3,
          mkStk_upd_inr5, isSome, unBit]; rfl
      obtain ⟨wR', cnt', ⟨hlen⟩, hrun⟩ := ih (Sum.inr (some a₀)) ws (b :: cnt) (by simp at hgt; omega)
      refine ⟨wR', cnt', ⟨by simp at hlen ⊢; omega⟩, ?_⟩
      exact evals_mono (evals_chain (evals_step hstep) hrun) (by simp; omega)

private def runClearAcc (v : Mσ R c) (xR acc cnt : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lClearAcc) v (emptyOrig R c) [] xR [] acc [] cnt)
      (some (mkCfg p R a c (some lRevW) (Sum.inr none) (emptyOrig R c) [] xR [] [] [] cnt))
      (acc.length + 1) := by
  induction acc generalizing v with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl)
  | cons b acc ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lClearAcc) v (emptyOrig R c) [] xR [] (b :: acc) [] cnt) =
        some (mkCfg p R a c (some lClearAcc) (Sum.inr (some b)) (emptyOrig R c)
          [] xR [] acc [] cnt) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr3, isSome]; rfl
    exact evals_mono (evals_chain (evals_step hstep) (ih (Sum.inr (some b)))) (by simp; omega)

private def runRevW (v : Mσ R c) (xR wAcc cnt : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lRevW) v (emptyOrig R c) [] xR wAcc [] [] cnt)
      (some (mkCfg p R a c (some lPushW) (Sum.inr none) (emptyOrig R c)
        [] xR (cnt.reverse ++ wAcc) [] [] []))
      (cnt.length + 1) := by
  induction cnt generalizing v wAcc with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, isSome]; rfl)
  | cons b cs ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lRevW) v (emptyOrig R c) [] xR wAcc [] [] (b :: cs)) =
        some (mkCfg p R a c (some lRevW) (Sum.inr (some b)) (emptyOrig R c)
          [] xR (b :: wAcc) [] [] cs) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr5, mkStk_upd_inr2,
        isSome, unBit]; rfl
    simpa [List.reverse_cons, List.append_assoc] using
      evals_mono (evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (b :: wAcc))) (by omega)

private def runPushW (v : Mσ R c) (orig : ∀ k : c.tm.K, List (c.tm.Γ k))
    (xR wR : List Bool) (suf : List Bool)
    (hsuf : orig c.tm.k₀ = suf.map c.inputAlphabet.symm) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lPushW) v orig [] xR wR [] [] [])
      (some (mkCfg p R a c (some lPushX) (Sum.inr none)
        (Function.update orig c.tm.k₀ ((false :: bitEncode wR.reverse ++ suf).map c.inputAlphabet.symm))
        [] xR [] [] [] []))
      (wR.length + 1) := by
  induction wR generalizing v orig suf with
  | nil =>
    have hstep : (M p R a c).step (mkCfg p R a c (some lPushW) v orig [] xR [] [] [] []) =
        some (mkCfg p R a c (some lPushX) (Sum.inr none)
          (Function.update orig c.tm.k₀ ((false :: suf).map c.inputAlphabet.symm))
          [] xR [] [] [] []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, mkStk_upd_inl,
        isSome, hsuf]; rfl
    exact evals_step hstep
  | cons b ws ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lPushW) v orig [] xR (b :: ws) [] [] []) =
        some (mkCfg p R a c (some lPushW) (Sum.inr (some b))
          (Function.update orig c.tm.k₀ ((true :: b :: false :: suf).map c.inputAlphabet.symm))
          [] xR ws [] [] []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr2, mkStk_upd_inl,
        isSome, unBit, hsuf, Function.update_idem]; rfl
    have hrec := ih (Sum.inr (some b))
      (Function.update orig c.tm.k₀ ((true :: b :: false :: suf).map c.inputAlphabet.symm))
      (true :: b :: false :: suf) (by simp)
    have hupd : Function.update
        (Function.update orig c.tm.k₀ ((true :: b :: false :: suf).map c.inputAlphabet.symm)) c.tm.k₀
        ((false :: bitEncode ws.reverse ++ (true :: b :: false :: suf)).map c.inputAlphabet.symm) =
        Function.update orig c.tm.k₀
          ((false :: bitEncode (b :: ws).reverse ++ suf).map c.inputAlphabet.symm) := by
      rw [Function.update_idem]
      congr 2
      have hbe : bitEncode (ws.reverse ++ [b]) = bitEncode ws.reverse ++ [true, b, false] := by
        clear hstep hrec ih
        induction ws.reverse with
        | nil => rfl
        | cons u us ihu => simp [bitEncode_list_cons, ihu]
      simp [List.reverse_cons, hbe, List.append_assoc]
    rw [hupd] at hrec
    exact evals_mono (evals_chain (evals_step hstep) hrec) (by simp; omega)

private def runPushX (v : Mσ R c) (orig : ∀ k : c.tm.K, List (c.tm.Γ k))
    (xR tmp : List Bool) (suf : List Bool)
    (hsuf : orig c.tm.k₀ = (delimit (bitEncode tmp) ++ suf).map c.inputAlphabet.symm) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lPushX) v orig [] xR [] [] tmp [])
      (some (mkCfg p R a c (some (Sum.inl c.tm.main)) (Sum.inl c.tm.initialState)
        (Function.update orig c.tm.k₀
          ((delimit (bitEncode (xR.reverse ++ tmp)) ++ suf).map c.inputAlphabet.symm))
        [] [] [] [] (xR.reverse ++ tmp) []))
      (xR.length + 1) := by
  induction xR generalizing v orig tmp with
  | nil =>
    have hupd : Function.update orig c.tm.k₀
        ((delimit (bitEncode tmp) ++ suf).map c.inputAlphabet.symm) = orig := by
      funext k; by_cases hk : k = c.tm.k₀
      · subst hk; simp [hsuf]
      · simp [hk]
    rw [List.reverse_nil, List.nil_append, hupd]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, isSome]; rfl)
  | cons b xs ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lPushX) v orig [] (b :: xs) [] [] tmp []) =
        some (mkCfg p R a c (some lPushX) (Sum.inr (some b))
          (Function.update orig c.tm.k₀
            ((delimit (bitEncode (b :: tmp)) ++ suf).map c.inputAlphabet.symm))
          [] xs [] [] (b :: tmp) []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, mkStk_upd_inr4,
        mkStk_upd_inl, isSome, unBit, hsuf, delimit_bitEncode_cons, Function.update_idem]; rfl
    have hrec := ih (Sum.inr (some b))
      (Function.update orig c.tm.k₀
        ((delimit (bitEncode (b :: tmp)) ++ suf).map c.inputAlphabet.symm))
      (b :: tmp) (by simp)
    simp only [Function.update_idem, List.reverse_cons, List.append_assoc, List.singleton_append] at hrec ⊢
    exact evals_mono (evals_chain (evals_step hstep) hrec) (by simp; omega)

private def runRevX (v : Mσ R c) (xAcc tmp : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lRevX) v (emptyOrig R c) [] xAcc [] [] tmp [])
      (some (mkCfg p R a c (some lEmitX) (Sum.inr none) (emptyOrig R c)
        [] (tmp.reverse ++ xAcc) [] [] [] []))
      (tmp.length + 1) := by
  induction tmp generalizing v xAcc with
  | nil =>
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, isSome]; rfl)
  | cons b ts ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lRevX) v (emptyOrig R c) [] xAcc [] [] (b :: ts) []) =
        some (mkCfg p R a c (some lRevX) (Sum.inr (some b)) (emptyOrig R c)
          [] (b :: xAcc) [] [] ts []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr4, mkStk_upd_inr1,
        isSome, unBit]; rfl
    simpa [List.reverse_cons, List.append_assoc] using
      evals_mono (evals_chain (evals_step hstep) (ih (Sum.inr (some b)) (b :: xAcc))) (by omega)

private def runEmitX (v : Mσ R c) (xR out : List Bool) :
    EvalsToInTime (M p R a c).step
      (mkCfg p R a c (some lEmitX) v (emptyOrig R c) out xR [] [] [] [])
      (some (haltList (M p R a c) (bitEncode xR.reverse ++ out)))
      (xR.length + 1) := by
  induction xR generalizing v out with
  | nil =>
    rw [List.reverse_nil, bitEncode_list_nil, List.nil_append, haltList_eq]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, isSome]; rfl)
  | cons b xs ih =>
    have hstep : (M p R a c).step
        (mkCfg p R a c (some lEmitX) v (emptyOrig R c) out (b :: xs) [] [] [] []) =
        some (mkCfg p R a c (some lEmitX) (Sum.inr (some b)) (emptyOrig R c)
          (true :: b :: false :: out) xs [] [] [] []) := by
      simp [FinTM2.step, TM2.step, M, prog, mkCfg, mkStk, mkStk_upd_inr1, mkStk_upd_inr0,
        isSome, unBit]; rfl
    have hrec := ih (Sum.inr (some b)) (true :: b :: false :: out)
    have hbe : bitEncode xs.reverse ++ (true :: b :: false :: out) =
        bitEncode (b :: xs).reverse ++ out := by
      have h1 : bitEncode (xs.reverse ++ [b]) = bitEncode xs.reverse ++ [true, b, false] := by
        clear hstep hrec ih
        induction xs.reverse with
        | nil => rfl
        | cons u us ihu => simp [bitEncode_list_cons, ihu]
      simp [List.reverse_cons, h1, List.append_assoc]
    rw [hbe] at hrec
    exact evals_mono (evals_chain (evals_step hstep) hrec) (by simp; omega)

/- ### Putting all phases together -/

private def totalTimePoly : Polynomial ℕ :=
  c.time + hornerTimePoly p (p.natDegree + 1) 0 + 2 * p + 6 * Polynomial.X + 25

private def computeF (z : List Bool) :
    TM2OutputsInTime (M p R a c) (bitEncode z)
      (some (bitEncode (match undelimit z with
        | none => a
        | some (x, w) => if w.length ≤ p.eval x.length ∧ R (x, w) then x else a)))
      ((totalTimePoly p R c).eval (bitEncode z).length) := by
  unfold TM2OutputsInTime
  rw [initList_eq]
  cases hz : undelimit z with
  | none =>
    simp only
    obtain ⟨accX', rest, ⟨⟨h1, h2⟩⟩, hp⟩ :=
      runParseNone p R a c (Sum.inl c.tm.initialState) z [] hz
    have hd := runDrain p R a c (Sum.inr none) rest accX' [] [] [] []
    refine evals_mono (evals_chain hp hd) ?_
    simp only [totalTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, bitEncode_list_len, List.length_nil] at h1 h2 ⊢
    omega
  | some pair =>
    rcases pair with ⟨x, w⟩
    simp only
    have ⟨hpairLen, hxLen, hwLen⟩ := length_pair_le_of_undelimit hz
    have hz_eq := undelimit_eq_some_iff hz
    have hparse := runParseSome p R a c (Sum.inl c.tm.initialState) x w []
    rw [← hz_eq, List.append_nil] at hparse
    have hreadW := runReadW p R a c (Sum.inr (some false)) x.reverse w []
    rw [List.append_nil] at hreadW
    have hhorner := runHornerFrom p R a c p.natDegree le_rfl (Sum.inr none) x.reverse w.reverse []
      0 (by simp)
    simp only [List.length_nil, List.length_reverse, hornerVal_full] at hhorner
    have hpre := evals_chain hparse (evals_chain hreadW hhorner)
    have hHmono : (hornerTimePoly p (p.natDegree + 1) 0).eval x.length ≤
        (hornerTimePoly p (p.natDegree + 1) 0).eval (bitEncode z).length :=
      poly_eval_mono _ (by rw [bitEncode_list_len]; omega)
    have hPmono : p.eval x.length ≤ p.eval (bitEncode z).length :=
      poly_eval_mono _ (by rw [bitEncode_list_len]; omega)
    have hCmono : c.time.eval (bitEncode (x, w)).length ≤ c.time.eval (bitEncode z).length :=
      poly_eval_mono _ hpairLen
    by_cases hw : w.length ≤ p.eval x.length
    · obtain ⟨acc', ⟨hacc'len⟩, hcmp⟩ := runCmpLe p R a c (Sum.inr none) x.reverse w.reverse
        (List.replicate (p.eval x.length) false) [] (by simp [hw])
      simp only [List.length_reverse, List.length_replicate, List.reverse_reverse,
        List.append_nil] at hacc'len hcmp
      have hclr := runClearAcc p R a c (Sum.inr none) x.reverse acc' w
      have hrevW := runRevW p R a c (Sum.inr none) x.reverse [] w
      simp only [List.append_nil] at hrevW
      have hpushW := runPushW p R a c (Sum.inr none) (emptyOrig R c) x.reverse w.reverse []
        (by simp [emptyOrig])
      simp only [List.reverse_reverse, List.append_nil] at hpushW
      have hpushX := runPushX p R a c (Sum.inr none)
        (Function.update (emptyOrig R c) c.tm.k₀ ((false :: bitEncode w).map c.inputAlphabet.symm))
        x.reverse [] (bitEncode w) (by simp [delimit_bitEncode_nil])
      simp only [List.reverse_reverse, List.append_nil, Function.update_idem] at hpushX
      have hinit_stk : Function.update (emptyOrig R c) c.tm.k₀
          ((delimit (bitEncode x) ++ bitEncode w).map c.inputAlphabet.symm) =
          (initList c.tm ((bitEncode (x, w)).map c.inputAlphabet.symm)).stk := by
        funext k; by_cases hk : k = c.tm.k₀
        · subst hk; simp [initList, bitEncode_pair_def]
        · simp [initList, emptyOrig, hk]
      rw [hinit_stk] at hpushX
      have hsim := runSim p R a c x w
      have hmid := evals_chain hpre (evals_chain hcmp (evals_chain hclr
        (evals_chain hrevW (evals_chain hpushW (evals_chain hpushX hsim)))))
      have hpop_halt : Function.update (haltList c.tm ([R (x, w)].map c.outputAlphabet.symm)).stk
          c.tm.k₁ ((haltList c.tm ([R (x, w)].map c.outputAlphabet.symm)).stk c.tm.k₁).tail =
          emptyOrig R c := by
        funext k; by_cases hk : k = c.tm.k₁
        · subst hk; simp [haltList, emptyOrig]
        · simp [haltList, emptyOrig, hk]
      cases hR : R (x, w) with
      | true =>
        rw [hR] at hmid hpop_halt
        simp only [hw, and_self, ↓reduceIte]
        have hafter : (M p R a c).step
            (mkCfg p R a c (some lAfterSim) (Sum.inl c.tm.initialState)
              (haltList c.tm ([true].map c.outputAlphabet.symm)).stk [] [] [] [] x []) =
            some (mkCfg p R a c (some lRevX) (Sum.inr (some true)) (emptyOrig R c)
              [] [] [] [] x []) := by
          simp only [List.map_cons, List.map_nil] at hpop_halt ⊢
          have h1 : (haltList c.tm [c.outputAlphabet.symm true]).stk c.tm.k₁ =
              [c.outputAlphabet.symm true] := by simp [haltList]
          simp only [h1, List.tail_cons] at hpop_halt
          simp [FinTM2.step, TM2.step, M, prog, lAfterSim, mkCfg, mkStk, mkStk_upd_inl,
            h1, unBit, hpop_halt]; rfl
        have hrevX := runRevX p R a c (Sum.inr (some true)) [] x
        have hemitX := runEmitX p R a c (Sum.inr none) x.reverse []
        simp only [List.append_nil, List.reverse_reverse] at hrevX hemitX
        refine evals_mono (evals_chain hmid (evals_chain (evals_step hafter)
          (evals_chain hrevX hemitX))) ?_
        simp only [totalTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat, bitEncode_list_len, List.length_reverse] at hHmono hPmono hCmono ⊢
        omega
      | false =>
        rw [hR] at hmid hpop_halt
        simp only [hw, Bool.false_eq_true, and_false, ↓reduceIte]
        have hafter : (M p R a c).step
            (mkCfg p R a c (some lAfterSim) (Sum.inl c.tm.initialState)
              (haltList c.tm ([false].map c.outputAlphabet.symm)).stk [] [] [] [] x []) =
            some (mkCfg p R a c (some lDrainIn) (Sum.inr (some false)) (emptyOrig R c)
              [] [] [] [] x []) := by
          simp only [List.map_cons, List.map_nil] at hpop_halt ⊢
          have h1 : (haltList c.tm [c.outputAlphabet.symm false]).stk c.tm.k₁ =
              [c.outputAlphabet.symm false] := by simp [haltList]
          simp only [h1, List.tail_cons] at hpop_halt
          simp [FinTM2.step, TM2.step, M, prog, lAfterSim, mkCfg, mkStk, mkStk_upd_inl,
            h1, unBit, hpop_halt]; rfl
        have hd := runDrain p R a c (Sum.inr (some false)) [] [] [] [] x []
        refine evals_mono (evals_chain hmid (evals_chain (evals_step hafter) hd)) ?_
        simp only [totalTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat, bitEncode_list_len, List.length_nil, List.length_reverse] at hHmono hPmono hCmono ⊢
        omega
    · simp only [hw, false_and, ↓reduceIte]
      obtain ⟨wR', cnt', ⟨hlen⟩, hcmp⟩ := runCmpGt p R a c (Sum.inr none) x.reverse w.reverse
        (List.replicate (p.eval x.length) false) [] (by simp; omega)
      simp only [List.length_reverse, List.length_replicate, List.length_nil, add_zero] at hlen hcmp
      have hd := runDrain p R a c (Sum.inr none) [] x.reverse wR' [] [] cnt'
      refine evals_mono (evals_chain hpre (evals_chain hcmp hd)) ?_
      simp only [totalTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, bitEncode_list_len, List.length_nil, List.length_reverse] at hHmono hPmono ⊢
      omega

end Machine

end OMA.CookReckhowCompact

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1 := by
  intro p R a ⟨c⟩
  refine ⟨⟨⟨OMA.CookReckhowCompact.M p R a c, Equiv.refl Bool, Equiv.refl Bool⟩,
    OMA.CookReckhowCompact.totalTimePoly p R c, fun z => ?_⟩⟩
  convert OMA.CookReckhowCompact.computeF p R a c z using 1
  · simp [BitstringEncoding.bitEncode]
  · congr 1
    dsimp [Equiv.refl, BitstringEncoding.bitEncode]
    rw [List.map_id]
    congr 1
  · rfl
