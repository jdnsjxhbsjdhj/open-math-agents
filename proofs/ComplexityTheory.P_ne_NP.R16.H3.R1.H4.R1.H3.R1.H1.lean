import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H3.R1.H1`

We prove that for every `c : ℕ` and every polynomial-time verifier `R : List Bool × List Bool → Bool`,
the unary-decoding Book-padding verifier checking:
1. every bit of `y` is `true`,
2. `1 ≤ y.length`,
3. `w.length ≤ 2 ^ (c * (decodeIdx y.length).length + c)`, and
4. `R (decodeIdx y.length, w) = true`

is computable in polynomial time (`IsPolyTime`).

On input `bitEncode (y, w)`:
- Decode `y` checking every bit is `true` while counting `1^|y|` on `yStk`; decode `w` onto
  `wStk = w.reverse`.
- Reject if `yStk` is empty (`|y| = 0`); otherwise repeatedly halve `yStk` until length `1`,
  recording the parity bits onto `xStk = (decodeIdx |y|).reverse` and adding `c` unary marks to
  `cntStk` per bit (plus `c` at termination, yielding `cntStk = 1^(c * |x| + c)`).
- Double `powStk` (`[true]`) `c * |x| + c` times to build `1^(2 ^ (c * |x| + c))` in time
  `O(2 ^ (c * |x| + c)) ≤ O(2 ^ c * |y| ^ c) = poly(|y|)`.
- Compare `|w| ≤ |powStk|`, restore `wStk`, emit `bitEncode (x, w)` onto `MR.tm.k₀`, execute lifted
  `MR.tm`, drain all 7 working stacks, and halt with the result.
-/

namespace OMA.PneNPR16H3R1H4R1H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1 (two_pow_decodeIdxAux_len_le)

private def decAux : ℕ → ℕ → List Bool :=
  Nat.rec (fun _ => [])
    (fun _ rec n => if n ≤ 1 then [] else decide (n % 2 = 1) :: rec (n / 2))

private def dec (n : ℕ) : List Bool := decAux n n

private lemma decAux_eq_of_ge :
    ∀ (n fuel : ℕ), n ≤ fuel → decAux fuel n = dec n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel hfuel
    cases n with
    | zero =>
      cases fuel with
      | zero => rfl
      | succ f => simp [dec, decAux]
    | succ m =>
      cases fuel with
      | zero => omega
      | succ f =>
        change (if m + 1 ≤ 1 then [] else decide ((m + 1) % 2 = 1) :: decAux f ((m + 1) / 2)) =
          (if m + 1 ≤ 1 then [] else decide ((m + 1) % 2 = 1) :: decAux m ((m + 1) / 2))
        split_ifs with hle
        · rfl
        · congr 1
          have hlt : (m + 1) / 2 < m + 1 := by omega
          rw [ih _ hlt f (by omega), ih _ hlt m (by omega)]

private lemma dec_one : dec 1 = [] := rfl

private lemma dec_ge_two {n : ℕ} (hn : 2 ≤ n) :
    dec n = decide (n % 2 = 1) :: dec (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    have hge : ¬ (m + 1 ≤ 1) := by omega
    change (if m + 1 ≤ 1 then [] else decide ((m + 1) % 2 = 1) :: decAux m ((m + 1) / 2)) = _
    rw [if_neg hge]
    congr 1
    exact decAux_eq_of_ge ((m + 1) / 2) m (by omega)

private lemma two_pow_dec_len_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (dec n).length ≤ n :=
  two_pow_decodeIdxAux_len_le n n hn

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_append :
    ∀ (a b : List Bool), bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_pair (a b : List Bool) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma bitEncode_pair_len (a b : List Bool) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private def delimitBitBody : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimitBitBody t

private lemma delimitBitBody_append_false :
    ∀ x : List Bool, delimitBitBody x ++ [false] = delimit (bitEncode x) := by
  intro x; induction x with
  | nil => rfl
  | cons b t ih => simp only [delimitBitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma delimitBitBody_append :
    ∀ a b : List Bool, delimitBitBody (a ++ b) = delimitBitBody a ++ delimitBitBody b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, delimitBitBody, ih]

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private def bookSpec (c : ℕ) (R : List Bool × List Bool → Bool)
    (yw : List Bool × List Bool) : Bool :=
  decide (∀ b ∈ yw.1, b = true) &&
  decide (1 ≤ yw.1.length) &&
  decide (yw.2.length ≤ 2 ^ (c * (dec yw.1.length).length + c)) &&
  R (dec yw.1.length, yw.2)

private inductive BPK
  | inp | yStk | wStk | xStk | cntStk | powStk | tmp | out
  deriving DecidableEq

private instance : Fintype BPK :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .yStk | 2 => .wStk | 3 => .xStk
        | 4 => .cntStk | 5 => .powStk | 6 => .tmp | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .yStk => ⟨1, by decide⟩ | .wStk => ⟨2, by decide⟩
        | .xStk => ⟨3, by decide⟩ | .cntStk => ⟨4, by decide⟩ | .powStk => ⟨5, by decide⟩
        | .tmp => ⟨6, by decide⟩ | .out => ⟨7, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure BPreStks where
  inp    : List Bool := []
  yStk   : List Bool := []
  wStk   : List Bool := []
  xStk   : List Bool := []
  cntStk : List Bool := []
  powStk : List Bool := []
  tmp    : List Bool := []
  out    : List Bool := []

private def BPreStks.get (st : BPreStks) : BPK → List Bool
  | .inp => st.inp | .yStk => st.yStk | .wStk => st.wStk | .xStk => st.xStk
  | .cntStk => st.cntStk | .powStk => st.powStk | .tmp => st.tmp | .out => st.out

private def BPreStks.set (st : BPreStks) (k : BPK) (v : List Bool) : BPreStks :=
  match k with
  | .inp => { st with inp := v } | .yStk => { st with yStk := v }
  | .wStk => { st with wStk := v } | .xStk => { st with xStk := v }
  | .cntStk => { st with cntStk := v } | .powStk => { st with powStk := v }
  | .tmp => { st with tmp := v } | .out => { st with out := v }

@[simp] private lemma BPreStks.get_set_self (st : BPreStks) (k : BPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma BPreStks.get_set_ne (st : BPreStks) {k₁ k₂ : BPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma BPreStks.set_set_self (st : BPreStks) (k : BPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma BPreStks.set_get_self (st : BPreStks) (k : BPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def BPreStks.totalLen (st : BPreStks) : ℕ :=
  st.inp.length + st.yStk.length + st.wStk.length + st.xStk.length +
  st.cntStk.length + st.powStk.length + st.tmp.length

private def bpkOfFin : Fin 7 → BPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .yStk | ⟨2, _⟩ => .wStk | ⟨3, _⟩ => .xStk
  | ⟨4, _⟩ => .cntStk | ⟨5, _⟩ => .powStk | ⟨6, _⟩ => .tmp

private inductive BLab
  | decodeY | decodeW | checkY
  | halveInit | halveLoop | halveRest
  | powOuter | powDouble | powRest
  | cmpW | restW | emitW | emitX | afterMR
  | drainAll (res : Bool) (idx : Fin 7)
  deriving DecidableEq

private def bLabEquiv : BLab ≃ Fin 14 ⊕ (Bool × Fin 7) where
  toFun
    | .decodeY => .inl 0 | .decodeW => .inl 1 | .checkY => .inl 2
    | .halveInit => .inl 3 | .halveLoop => .inl 4 | .halveRest => .inl 5
    | .powOuter => .inl 6 | .powDouble => .inl 7 | .powRest => .inl 8
    | .cmpW => .inl 9 | .restW => .inl 10 | .emitW => .inl 11
    | .emitX => .inl 12 | .afterMR => .inl 13
    | .drainAll b i => .inr (b, i)
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeY | 1 => .decodeW | 2 => .checkY
      | 3 => .halveInit | 4 => .halveLoop | 5 => .halveRest
      | 6 => .powOuter | 7 => .powDouble | 8 => .powRest
      | 9 => .cmpW | 10 => .restW | 11 => .emitW
      | 12 => .emitX | _ => .afterMR
    | .inr (b, i) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · rfl

private instance : Fintype BLab := Fintype.ofEquiv _ bLabEquiv.symm
private instance : Inhabited BLab := ⟨.decodeY⟩

section BookVerMachine

variable (c : ℕ) {R : List Bool × List Bool → Bool}
variable (MR : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode R)

local instance : DecidableEq MR.tm.K := MR.tm.kDecidableEq
local instance : Fintype MR.tm.K := MR.tm.kFin
local instance : Fintype MR.tm.Λ := MR.tm.ΛFin
local instance : Fintype MR.tm.σ := MR.tm.σFin
local instance : Fintype (MR.tm.Γ MR.tm.k₀) := MR.tm.Γk₀Fin

private abbrev BK := BPK ⊕ MR.tm.K
private abbrev BΓ : BK MR → Type
  | .inl _ => Bool
  | .inr k => MR.tm.Γ k
private abbrev BΛ := BLab ⊕ MR.tm.Λ
private abbrev Bσ := Option Bool ⊕ MR.tm.σ

private def bOpt : Bσ MR → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMRStmt :
    TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ → TM2.Stmt (BΓ MR) (BΛ MR) (Bσ MR)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f MR.tm.initialState)
        (liftMRStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v) (liftMRStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMRStmt q₁) (liftMRStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr MR.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMR)

private def pushTruesB (k : BPK) : ℕ →
    TM2.Stmt (BΓ MR) (BΛ MR) (Bσ MR) → TM2.Stmt (BΓ MR) (BΛ MR) (Bσ MR)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushTruesB k n s)

open Turing.TM2.Stmt in
private def bookProg : BΛ MR → TM2.Stmt (BΓ MR) (BΛ MR) (Bσ MR)
  | .inr l => liftMRStmt MR (MR.tm.m l)
  | .inl .decodeY =>
    peek (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       branch (fun v => (bOpt MR v).getD false)
         (push (.inl .yStk) (fun _ => true) <|
          pop (.inl .inp) (fun v _ => v) <|
          pop (.inl .inp) (fun _ _ => .inl none) <|
          goto fun _ => .inl .decodeY)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeW)
  | .inl .decodeW =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .wStk) (fun v => (bOpt MR v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeW)
      (load (fun _ => .inl none) (goto fun _ => .inl .checkY))
  | .inl .checkY =>
    peek (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .halveInit))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .halveInit =>
    pop (.inl .yStk) (fun _ _ => .inl none) <|
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .tmp) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .halveLoop))
      (pushTruesB MR .cntStk c <|
       push (.inl .powStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .powOuter))
  | .inl .halveLoop =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (pop (.inl .yStk) (fun _ o => .inl o) <|
       branch (fun v => (bOpt MR v).isSome)
         (push (.inl .tmp) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl .halveLoop))
         (push (.inl .xStk) (fun _ => true) <|
          pushTruesB MR .cntStk c <|
          load (fun _ => .inl none) (goto fun _ => .inl .halveRest)))
      (push (.inl .xStk) (fun _ => false) <|
       pushTruesB MR .cntStk c <|
       load (fun _ => .inl none) (goto fun _ => .inl .halveRest))
  | .inl .halveRest =>
    pop (.inl .tmp) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .yStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .halveRest))
      (load (fun _ => .inl none) (goto fun _ => .inl .halveInit))
  | .inl .powOuter =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .powDouble))
      (load (fun _ => .inl none) (goto fun _ => .inl .cmpW))
  | .inl .powDouble =>
    pop (.inl .powStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .tmp) (fun _ => true) <|
       push (.inl .tmp) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .powDouble))
      (load (fun _ => .inl none) (goto fun _ => .inl .powRest))
  | .inl .powRest =>
    pop (.inl .tmp) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .powStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .powRest))
      (load (fun _ => .inl none) (goto fun _ => .inl .powOuter))
  | .inl .cmpW =>
    pop (.inl .wStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .tmp) (fun v => (bOpt MR v).getD false) <|
       pop (.inl .powStk) (fun _ o => .inl o) <|
       branch (fun v => (bOpt MR v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpW))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .restW))
  | .inl .restW =>
    pop (.inl .tmp) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inl .wStk) (fun v => (bOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restW))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitW))
  | .inl .emitW =>
    pop (.inl .wStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((bOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitW))
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitX))
  | .inl .emitX =>
    pop (.inl .xStk) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((bOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitX))
      (load (fun _ => .inr MR.tm.initialState) (goto fun _ => .inr MR.tm.main))
  | .inl .afterMR =>
    pop (.inr MR.tm.k₁) (fun _ o => .inl (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (bOpt MR v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl (.drainAll res idx) =>
    pop (.inl (bpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (bOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 6 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private def bookTM : FinTM2 where
  K := BK MR
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := BΓ MR
  Λ := BΛ MR
  main := .inl .decodeY
  σ := Bσ MR
  initialState := .inl none
  m := bookProg c MR

private abbrev BCfg := TM2.Cfg (BΓ MR) (BΛ MR) (Bσ MR)

private def mkBStk (st : BPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    ∀ k : BK MR, List (BΓ MR k)
  | .inl k => st.get k
  | .inr k => sm k

private def empMR : ∀ k : MR.tm.K, List (MR.tm.Γ k) := fun _ => []

private def mkBCfg (l : Option (BΛ MR)) (v : Bσ MR) (st : BPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) : BCfg MR :=
  ⟨l, v, mkBStk MR st sm⟩

@[simp] private lemma mkBStk_inl (st : BPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : BPK) : mkBStk MR st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkBStk_inr (st : BPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : MR.tm.K) : mkBStk MR st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkBStk_inl (st : BPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : BPK) (val : List Bool) :
    Function.update (mkBStk MR st sm) (.inl k) val = mkBStk MR (st.set k val) sm := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkBStk_inr (st : BPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : MR.tm.K) (val : List (MR.tm.Γ k)) :
    Function.update (mkBStk MR st sm) (.inr k) val =
    mkBStk MR st (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sm k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def bStepIter (t : ℕ) (cfg : BCfg MR) : Option (BCfg MR) :=
  (fun o => Option.bind o (TM2.step (bookProg c MR)))^[t] (some cfg)

private lemma bStepIter_succ (t : ℕ) (cfg cfg' : BCfg MR)
    (h : TM2.step (bookProg c MR) cfg = some cfg') :
    bStepIter c MR (t + 1) cfg = bStepIter c MR t cfg' := by
  unfold bStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma bStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : BCfg MR} {res : Option (BCfg MR)}
    (h1 : bStepIter c MR t1 cfg = some cfg1) (h2 : bStepIter c MR t2 cfg1 = res) :
    bStepIter c MR (t1 + t2) cfg = res := by
  unfold bStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesB (k : BPK) (n : ℕ)
    (s : TM2.Stmt (BΓ MR) (BΛ MR) (Bσ MR))
    (v : Bσ MR) (st : BPreStks) (sm : ∀ j : MR.tm.K, List (MR.tm.Γ j)) :
    TM2.stepAux (pushTruesB MR k n s) v (mkBStk MR st sm) =
    TM2.stepAux s v (mkBStk MR (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesB, List.replicate_zero, List.nil_append, BPreStks.set_get_self]
  | succ n ih =>
    simp only [pushTruesB, TM2.stepAux, mkBStk_inl, update_mkBStk_inl]
    rw [ih]
    simp only [BPreStks.get_set_self, BPreStks.set_set_self, replicate_true_append_cons]

private def liftMRCfg (st : BPreStks) (cfg : MR.tm.Cfg) : BCfg MR :=
  match cfg.l with
  | some l => mkBCfg MR (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkBCfg MR (some (.inl .afterMR)) (.inl none) st cfg.stk

private lemma stepAux_liftMRStmt (st : BPreStks)
    (s : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt MR s) (.inr v) (mkBStk MR st S) =
    liftMRCfg MR st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkBStk_inr, update_mkBStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkBStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkBStk_inr, update_mkBStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (S k).tail =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMRStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMRStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkBCfg]
  | halt => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkBCfg]

private lemma run_MR_iter (st : BPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MR.tm.Cfg),
      (fun o => Option.bind o MR.tm.step)^[t] (some cfg) = some cfg' →
      bStepIter c MR t (liftMRCfg MR st cfg) = some (liftMRCfg MR st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MR.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MR.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MR.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (bookProg c MR) (liftMRCfg MR st ⟨some l, v, S⟩) =
            some (liftMRCfg MR st cfg1) := by
          simp only [liftMRCfg, TM2.step, bookProg, mkBCfg]
          rw [stepAux_liftMRStmt]
          have hst' : some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [bStepIter_succ c MR t _ _ hstep]
        exact ih cfg1 cfg' h

private lemma run_drainOne (res : Bool) (idx : Fin 7) :
    ∀ (l : List Bool) (st : BPreStks), st.get (bpkOfFin idx) = l →
      bStepIter c MR l.length
        (mkBCfg MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
      some (mkBCfg MR (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (bpkOfFin idx) []) (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro st h
    have hset : st.set (bpkOfFin idx) [] = st := by rw [← h, BPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st h
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
      some (mkBCfg MR (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (bpkOfFin idx) t) (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, h]
    rw [bStepIter_succ c MR t.length _ _ hst, ih (st.set (bpkOfFin idx) t) (by simp)]
    simp only [BPreStks.set_set_self]

private lemma step_drainNext (res : Bool) (idx : Fin 7) (hidx : idx.val < 6)
    (st : BPreStks) (hemp : st.get (bpkOfFin idx) = []) :
    bStepIter c MR 1
      (mkBCfg MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
    some (mkBCfg MR (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      st (empMR MR)) := by
  refine bStepIter_succ c MR 0 _ _ ?_
  have hset : st.set (bpkOfFin idx) [] = st := by rw [← hemp, BPreStks.set_get_self]
  simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, hemp, hidx, hset]

private lemma run_drainAll (res : Bool) (st : BPreStks) (hout : st.out = []) :
    bStepIter c MR (st.totalLen + 7)
      (mkBCfg MR (some (.inl (.drainAll res 0))) (.inl none) st (empMR MR)) =
    some (haltList (bookTM c MR) (List.map (Equiv.refl Bool).invFun [res])) := by
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, sout⟩
  dsimp only at hout; subst hout
  let st0 : BPreStks :=
    { inp := s0, yStk := s1, wStk := s2, xStk := s3,
      cntStk := s4, powStk := s5, tmp := s6, out := [] }
  let st1 : BPreStks := { st0 with inp := [] }
  let st2 : BPreStks := { st1 with yStk := [] }
  let st3 : BPreStks := { st2 with wStk := [] }
  let st4 : BPreStks := { st3 with xStk := [] }
  let st5 : BPreStks := { st4 with cntStk := [] }
  let st6 : BPreStks := { st5 with powStk := [] }
  have d0 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨0, by omega⟩ s0 st0 rfl)
    (step_drainNext c MR res ⟨0, by omega⟩ (by decide) st1 rfl)
  have d1 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨1, by omega⟩ s1 st1 rfl)
    (step_drainNext c MR res ⟨1, by omega⟩ (by decide) st2 rfl)
  have d2 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨2, by omega⟩ s2 st2 rfl)
    (step_drainNext c MR res ⟨2, by omega⟩ (by decide) st3 rfl)
  have d3 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨3, by omega⟩ s3 st3 rfl)
    (step_drainNext c MR res ⟨3, by omega⟩ (by decide) st4 rfl)
  have d4 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨4, by omega⟩ s4 st4 rfl)
    (step_drainNext c MR res ⟨4, by omega⟩ (by decide) st5 rfl)
  have d5 := bStepIter_trans c MR
    (run_drainOne c MR res ⟨5, by omega⟩ s5 st5 rfl)
    (step_drainNext c MR res ⟨5, by omega⟩ (by decide) st6 rfl)
  have d6a := run_drainOne c MR res ⟨6, by omega⟩ s6 st6 rfl
  have d6b : bStepIter c MR 1
      (mkBCfg MR (some (.inl (.drainAll res ⟨6, by omega⟩))) (.inl none)
        { inp := [], yStk := [], wStk := [], xStk := [],
          cntStk := [], powStk := [], tmp := [], out := [] } (empMR MR)) =
      some (haltList (bookTM c MR) (List.map (Equiv.refl Bool).invFun [res])) := by
    refine bStepIter_succ c MR 0 _ _ ?_
    simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inl, update_mkBStk_inl,
      bpkOfFin, BPreStks.get, BPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, bookTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · rfl
  have d6 := bStepIter_trans c MR d6a d6b
  have c1 := bStepIter_trans c MR d0 d1
  have c2 := bStepIter_trans c MR c1 d2
  have c3 := bStepIter_trans c MR c2 d3
  have c4 := bStepIter_trans c MR c3 d4
  have c5 := bStepIter_trans c MR c4 d5
  have c6 := bStepIter_trans c MR c5 d6
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) =
      BPreStks.totalLen
        { inp := s0, yStk := s1, wStk := s2, xStk := s3,
          cntStk := s4, powStk := s5, tmp := s6, out := [] } + 7 := by
    dsimp only [BPreStks.totalLen]; omega
  rw [← hsum]; exact c6

private lemma run_decodeY_true :
    ∀ (y w : List Bool) (nAcc : ℕ), (∀ b ∈ y, b = true) →
      bStepIter c MR (y.length + 1)
        (mkBCfg MR (some (.inl .decodeY)) (.inl none)
          { inp := delimit (bitEncode y) ++ bitEncode w, yStk := List.replicate nAcc true }
          (empMR MR)) =
      some (mkBCfg MR (some (.inl .decodeW)) (.inl none)
        { inp := bitEncode w, yStk := List.replicate (y.length + nAcc) true } (empMR MR)) := by
  intro y; induction y with
  | nil =>
    intro w nAcc _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.zero_add]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, delimit_bitEncode_nil,
      BPreStks.get, BPreStks.set]
  | cons b t ih =>
    intro w nAcc hall
    have hb : b = true := hall b List.mem_cons_self
    subst hb
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .decodeY)) (.inl none)
          { inp := delimit (bitEncode (true :: t)) ++ bitEncode w,
            yStk := List.replicate nAcc true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .decodeY)) (.inl none)
        { inp := delimit (bitEncode t) ++ bitEncode w,
          yStk := List.replicate (nAcc + 1) true } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, delimit_bitEncode_cons,
        BPreStks.get, BPreStks.set, List.replicate_succ]
    rw [bStepIter_succ c MR (t.length + 1) _ _ hst,
        ih w (nAcc + 1) (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    rw [show t.length + (nAcc + 1) = t.length + 1 + nAcc by omega]

private lemma run_decodeY_false :
    ∀ (y w : List Bool) (nAcc : ℕ), ¬ (∀ b ∈ y, b = true) →
      ∃ (t : ℕ) (st : BPreStks),
        t ≤ y.length + 1 ∧ st.out = [] ∧
        st.totalLen ≤ (bitEncode (y, w)).length + nAcc ∧
        bStepIter c MR t
          (mkBCfg MR (some (.inl .decodeY)) (.inl none)
            { inp := delimit (bitEncode y) ++ bitEncode w, yStk := List.replicate nAcc true }
            (empMR MR)) =
        some (mkBCfg MR (some (.inl (.drainAll false 0))) (.inl none) st (empMR MR)) := by
  intro y; induction y with
  | nil => intro w nAcc h; exact absurd (fun _ hb => by cases hb) h
  | cons b t ih =>
    intro w nAcc hnot
    cases b with
    | false =>
      refine ⟨1,
        { inp := true :: false :: delimit (bitEncode t) ++ bitEncode w,
          yStk := List.replicate nAcc true },
        by omega, rfl, ?_, bStepIter_succ c MR 0 _ _ ?_⟩
      · dsimp only [BPreStks.totalLen]
        have hl := bitEncode_pair_len (false :: t) w
        have hlt := bitEncode_pair_len t w
        rw [bitEncode_pair] at hlt
        simp only [List.length_cons, List.length_append, List.length_nil, List.length_replicate] at hl hlt ⊢
        omega
      · simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, delimit_bitEncode_cons,
          BPreStks.get, BPreStks.set]
    | true =>
      have hnot' : ¬ (∀ x ∈ t, x = true) := by
        intro h; apply hnot; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact h x hx'
      have hst : TM2.step (bookProg c MR)
          (mkBCfg MR (some (.inl .decodeY)) (.inl none)
            { inp := delimit (bitEncode (true :: t)) ++ bitEncode w,
              yStk := List.replicate nAcc true } (empMR MR)) =
        some (mkBCfg MR (some (.inl .decodeY)) (.inl none)
          { inp := delimit (bitEncode t) ++ bitEncode w,
            yStk := List.replicate (nAcc + 1) true } (empMR MR)) := by
        simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, delimit_bitEncode_cons,
          BPreStks.get, BPreStks.set, List.replicate_succ]
      obtain ⟨tm, st, htm, hout, hlen, hrun⟩ := ih w (nAcc + 1) hnot'
      refine ⟨tm + 1, st, by simp; omega, hout, ?_, ?_⟩
      · have h1 := bitEncode_pair_len (true :: t) w
        have h2 := bitEncode_pair_len t w
        simp only [List.length_cons] at h1
        omega
      · rw [bStepIter_succ c MR tm _ _ hst]; exact hrun

private lemma run_decodeW (yStk : List Bool) :
    ∀ (w acc : List Bool),
      bStepIter c MR (w.length + 1)
        (mkBCfg MR (some (.inl .decodeW)) (.inl none)
          { inp := bitEncode w, yStk := yStk, wStk := acc } (empMR MR)) =
      some (mkBCfg MR (some (.inl .checkY)) (.inl none)
        { inp := [], yStk := yStk, wStk := w.reverse ++ acc } (empMR MR)) := by
  intro w; induction w with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, bitEncode_list_nil,
      BPreStks.get, BPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .decodeW)) (.inl none)
          { inp := bitEncode (b :: t), yStk := yStk, wStk := acc } (empMR MR)) =
      some (mkBCfg MR (some (.inl .decodeW)) (.inl none)
        { inp := bitEncode t, yStk := yStk, wStk := b :: acc } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, bitEncode_list_cons,
        BPreStks.get, BPreStks.set]
    rw [bStepIter_succ c MR (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_halveLoop (st : BPreStks) :
    ∀ (k : ℕ) (r : Bool) (tAcc : ℕ) (xAcc : List Bool) (cAcc : ℕ),
      bStepIter c MR (k + 1)
        (mkBCfg MR (some (.inl .halveLoop)) (.inl none)
          { st with
            yStk := List.replicate (2 * k + cond r 1 0) true,
            xStk := xAcc,
            cntStk := List.replicate cAcc true,
            tmp := List.replicate tAcc true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .halveRest)) (.inl none)
        { st with
          yStk := [],
          xStk := r :: xAcc,
          cntStk := List.replicate (c + cAcc) true,
          tmp := List.replicate (k + tAcc) true } (empMR MR)) := by
  intro k; induction k with
  | zero =>
    intro r tAcc xAcc cAcc
    cases r with
    | false =>
      have hpush : List.replicate c true ++ List.replicate cAcc true =
          List.replicate (c + cAcc) true := (List.replicate_add c cAcc true).symm
      rw [Nat.zero_add]
      refine bStepIter_succ c MR 0 _ _ ?_
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, stepAux_pushTruesB,
        BPreStks.get, BPreStks.set, hpush]
    | true =>
      have hpush : List.replicate c true ++ List.replicate cAcc true =
          List.replicate (c + cAcc) true := (List.replicate_add c cAcc true).symm
      rw [Nat.zero_add]
      refine bStepIter_succ c MR 0 _ _ ?_
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, stepAux_pushTruesB,
        BPreStks.get, BPreStks.set, hpush]
  | succ k ih =>
    intro r tAcc xAcc cAcc
    have hrep : 2 * (k + 1) + cond r 1 0 = (2 * k + cond r 1 0) + 2 := by omega
    rw [hrep]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .halveLoop)) (.inl none)
          { st with
            yStk := List.replicate ((2 * k + cond r 1 0) + 2) true,
            xStk := xAcc,
            cntStk := List.replicate cAcc true,
            tmp := List.replicate tAcc true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .halveLoop)) (.inl none)
        { st with
          yStk := List.replicate (2 * k + cond r 1 0) true,
          xStk := xAcc,
          cntStk := List.replicate cAcc true,
          tmp := List.replicate (tAcc + 1) true } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
        List.replicate_succ]
    rw [bStepIter_succ c MR (k + 1) _ _ hst, ih r (tAcc + 1) xAcc cAcc]
    rw [show k + (tAcc + 1) = k + 1 + tAcc by omega]

private lemma run_halveRest (st : BPreStks) :
    ∀ (a b : ℕ),
      bStepIter c MR (a + 1)
        (mkBCfg MR (some (.inl .halveRest)) (.inl none)
          { st with yStk := List.replicate b true, tmp := List.replicate a true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .halveInit)) (.inl none)
        { st with yStk := List.replicate (a + b) true, tmp := [] } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .halveRest)) (.inl none)
          { st with yStk := List.replicate b true, tmp := List.replicate (a + 1) true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .halveRest)) (.inl none)
        { st with yStk := List.replicate (b + 1) true, tmp := List.replicate a true } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
        List.replicate_succ]
    rw [bStepIter_succ c MR (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_halve (st : BPreStks) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (xAcc : List Bool) (cAcc : ℕ),
      ∃ t ≤ 5 * n,
        bStepIter c MR t
          (mkBCfg MR (some (.inl .halveInit)) (.inl none)
            { st with
              yStk := List.replicate n true,
              xStk := xAcc,
              cntStk := List.replicate cAcc true,
              powStk := [], tmp := [] } (empMR MR)) =
        some (mkBCfg MR (some (.inl .powOuter)) (.inl none)
          { st with
            yStk := [],
            xStk := (dec n).reverse ++ xAcc,
            cntStk := List.replicate (c * (dec n).length + c + cAcc) true,
            powStk := [true], tmp := [] } (empMR MR)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn xAcc cAcc
    by_cases h1 : n = 1
    · subst h1
      have hpush : List.replicate c true ++ List.replicate cAcc true =
          List.replicate (c + cAcc) true := (List.replicate_add c cAcc true).symm
      refine ⟨1, by omega, bStepIter_succ c MR 0 _ _ ?_⟩
      simp [dec_one, TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, stepAux_pushTruesB,
        BPreStks.get, BPreStks.set, hpush]
    · have h2 : 2 ≤ n := by omega
      let q := n / 2
      let r : Bool := decide (n % 2 = 1)
      have hq1 : 1 ≤ q := by omega
      have hq_lt : q < n := by omega
      have hn_eq : n = 2 * (q - 1) + cond r 1 0 + 2 := by
        dsimp only [q, r]
        by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega
      have s1 : bStepIter c MR 1
          (mkBCfg MR (some (.inl .halveInit)) (.inl none)
            { st with
              yStk := List.replicate n true,
              xStk := xAcc,
              cntStk := List.replicate cAcc true,
              powStk := [], tmp := [] } (empMR MR)) =
          some (mkBCfg MR (some (.inl .halveLoop)) (.inl none)
            { st with
              yStk := List.replicate (2 * (q - 1) + cond r 1 0) true,
              xStk := xAcc,
              cntStk := List.replicate cAcc true,
              powStk := [], tmp := List.replicate 1 true } (empMR MR)) := by
        rw [hn_eq]
        refine bStepIter_succ c MR 0 _ _ ?_
        simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
          List.replicate_succ]
      have s2 := run_halveLoop c MR { st with powStk := [] } (q - 1) r 1 xAcc cAcc
      rw [show q - 1 + 1 = q by omega] at s2
      have s3 := run_halveRest c MR
        { st with xStk := r :: xAcc, cntStk := List.replicate (c + cAcc) true, powStk := [] }
        q 0
      simp only [List.replicate_zero, Nat.add_zero] at s3
      obtain ⟨tr, htr, s4⟩ := ih q hq_lt hq1 (r :: xAcc) (c + cAcc)
      have c1 := bStepIter_trans c MR s1 s2
      have c2 := bStepIter_trans c MR c1 s3
      have c3 := bStepIter_trans c MR c2 s4
      rw [dec_ge_two h2]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      have hc_eq : c * (dec q).length + c + (c + cAcc) = c * ((dec q).length + 1) + c + cAcc := by
        ring
      rw [hc_eq] at c3
      refine ⟨_, ?_, c3⟩
      omega

private lemma run_powDouble (st : BPreStks) :
    ∀ (a b : ℕ),
      bStepIter c MR (a + 1)
        (mkBCfg MR (some (.inl .powDouble)) (.inl none)
          { st with powStk := List.replicate a true, tmp := List.replicate b true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .powRest)) (.inl none)
        { st with powStk := [], tmp := List.replicate (2 * a + b) true } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add, Nat.mul_zero, Nat.zero_add]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .powDouble)) (.inl none)
          { st with powStk := List.replicate (a + 1) true, tmp := List.replicate b true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .powDouble)) (.inl none)
        { st with powStk := List.replicate a true, tmp := List.replicate (b + 2) true } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
        List.replicate_succ]
    rw [bStepIter_succ c MR (a + 1) _ _ hst, ih (b + 2)]
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega]

private lemma run_powRest (st : BPreStks) :
    ∀ (a b : ℕ),
      bStepIter c MR (a + 1)
        (mkBCfg MR (some (.inl .powRest)) (.inl none)
          { st with powStk := List.replicate b true, tmp := List.replicate a true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .powOuter)) (.inl none)
        { st with powStk := List.replicate (a + b) true, tmp := [] } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .powRest)) (.inl none)
          { st with powStk := List.replicate b true, tmp := List.replicate (a + 1) true } (empMR MR)) =
      some (mkBCfg MR (some (.inl .powRest)) (.inl none)
        { st with powStk := List.replicate (b + 1) true, tmp := List.replicate a true } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
        List.replicate_succ]
    rw [bStepIter_succ c MR (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_powOuter (st : BPreStks) :
    ∀ (k j : ℕ),
      ∃ t ≤ 3 * (2 ^ (j + k) - 2 ^ j) + 3 * k + 1,
        bStepIter c MR t
          (mkBCfg MR (some (.inl .powOuter)) (.inl none)
            { st with
              cntStk := List.replicate k true,
              powStk := List.replicate (2 ^ j) true,
              tmp := [] } (empMR MR)) =
        some (mkBCfg MR (some (.inl .cmpW)) (.inl none)
          { st with
            cntStk := [],
            powStk := List.replicate (2 ^ (j + k)) true,
            tmp := [] } (empMR MR)) := by
  intro k; induction k with
  | zero =>
    intro j
    refine ⟨1, by omega, bStepIter_succ c MR 0 _ _ ?_⟩
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | succ k ih =>
    intro j
    have s1 : bStepIter c MR 1
        (mkBCfg MR (some (.inl .powOuter)) (.inl none)
          { st with
            cntStk := List.replicate (k + 1) true,
            powStk := List.replicate (2 ^ j) true,
            tmp := [] } (empMR MR)) =
        some (mkBCfg MR (some (.inl .powDouble)) (.inl none)
          { st with
            cntStk := List.replicate k true,
            powStk := List.replicate (2 ^ j) true,
            tmp := [] } (empMR MR)) := by
      refine bStepIter_succ c MR 0 _ _ ?_
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
        List.replicate_succ]
    have s2 := run_powDouble c MR { st with cntStk := List.replicate k true } (2 ^ j) 0
    simp only [List.replicate_zero, Nat.add_zero] at s2
    have s3 := run_powRest c MR { st with cntStk := List.replicate k true } (2 * 2 ^ j) 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ']] at s2 s3
    obtain ⟨t', ht', s4⟩ := ih (j + 1)
    have c1 := bStepIter_trans c MR s1 s2
    have c2 := bStepIter_trans c MR c1 s3
    have c3 := bStepIter_trans c MR c2 s4
    rw [show j + 1 + k = j + (k + 1) by omega] at ht' c3
    refine ⟨_, ?_, c3⟩
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ (j + (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    omega

private lemma run_cmpW_le (st : BPreStks) :
    ∀ (wl acc : List Bool) (pn : ℕ), wl.length ≤ pn →
      bStepIter c MR (wl.length + 1)
        (mkBCfg MR (some (.inl .cmpW)) (.inl none)
          { st with wStk := wl, powStk := List.replicate pn true, tmp := acc } (empMR MR)) =
      some (mkBCfg MR (some (.inl .restW)) (.inl none)
        { st with
          wStk := [], powStk := List.replicate (pn - wl.length) true,
          tmp := wl.reverse ++ acc } (empMR MR)) := by
  intro wl; induction wl with
  | nil =>
    intro acc pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | cons b t ih =>
    intro acc pn hle
    cases pn with
    | zero => simp at hle
    | succ pn =>
      rw [List.length_cons]
      have hst : TM2.step (bookProg c MR)
          (mkBCfg MR (some (.inl .cmpW)) (.inl none)
            { st with wStk := b :: t, powStk := List.replicate (pn + 1) true, tmp := acc }
            (empMR MR)) =
        some (mkBCfg MR (some (.inl .cmpW)) (.inl none)
          { st with wStk := t, powStk := List.replicate pn true, tmp := b :: acc }
          (empMR MR)) := by
        simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
          List.replicate_succ]
      rw [bStepIter_succ c MR (t.length + 1) _ _ hst, ih (b :: acc) pn (by simp at hle; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.succ_sub_succ]

private lemma run_cmpW_gt (st : BPreStks) :
    ∀ (pn : ℕ) (wl acc : List Bool), pn < wl.length →
      ∃ st' : BPreStks, st'.out = st.out ∧
        st'.totalLen ≤ ({ st with wStk := wl, powStk := [], tmp := acc } : BPreStks).totalLen ∧
        bStepIter c MR (pn + 1)
          (mkBCfg MR (some (.inl .cmpW)) (.inl none)
            { st with wStk := wl, powStk := List.replicate pn true, tmp := acc } (empMR MR)) =
        some (mkBCfg MR (some (.inl (.drainAll false 0))) (.inl none) st' (empMR MR)) := by
  intro pn; induction pn with
  | zero =>
    intro wl acc hlt
    cases wl with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨{ st with wStk := t, powStk := [], tmp := b :: acc }, rfl,
        by dsimp only [BPreStks.totalLen]; simp; omega, bStepIter_succ c MR 0 _ _ ?_⟩
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | succ pn ih =>
    intro wl acc hlt
    cases wl with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (bookProg c MR)
          (mkBCfg MR (some (.inl .cmpW)) (.inl none)
            { st with wStk := b :: t, powStk := List.replicate (pn + 1) true, tmp := acc }
            (empMR MR)) =
        some (mkBCfg MR (some (.inl .cmpW)) (.inl none)
          { st with wStk := t, powStk := List.replicate pn true, tmp := b :: acc }
          (empMR MR)) := by
        simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout, hlen, hrun⟩ := ih t (b :: acc) (by simp at hlt; omega)
      refine ⟨st', hout, ?_, ?_⟩
      · dsimp only [BPreStks.totalLen] at hlen ⊢; simp at hlen ⊢; omega
      · rw [bStepIter_succ c MR (pn + 1) _ _ hst]; exact hrun

private lemma run_restW (st : BPreStks) :
    ∀ (l acc : List Bool),
      bStepIter c MR (l.length + 1)
        (mkBCfg MR (some (.inl .restW)) (.inl none)
          { st with wStk := acc, tmp := l } (empMR MR)) =
      some (mkBCfg MR (some (.inl .emitW)) (.inl none)
        { st with wStk := l.reverse ++ acc, tmp := [] } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .restW)) (.inl none)
          { st with wStk := acc, tmp := b :: t } (empMR MR)) =
      some (mkBCfg MR (some (.inl .restW)) (.inl none)
        { st with wStk := b :: acc, tmp := t } (empMR MR)) := by
      simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
    rw [bStepIter_succ c MR (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitW (st : BPreStks) :
    ∀ (l : List Bool) (acc : List (MR.tm.Γ MR.tm.k₀)),
      bStepIter c MR (l.length + 1)
        (mkBCfg MR (some (.inl .emitW)) (.inl none)
          { st with wStk := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkBCfg MR (some (.inl .emitX)) (.inl none)
        { st with wStk := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun false ::
            (List.map MR.inputAlphabet.invFun (bitEncode l.reverse) ++ acc)))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
      List.map_nil, List.nil_append]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inl, update_mkBStk_inl,
      mkBStk_inr, update_mkBStk_inr, BPreStks.get, BPreStks.set, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, Function.update_self, Function.update_idem]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .emitW)) (.inl none)
          { st with wStk := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkBCfg MR (some (.inl .emitW)) (.inl none)
        { st with wStk := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun b ::
            MR.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inl, update_mkBStk_inl,
        mkBStk_inr, update_mkBStk_inr, BPreStks.get, BPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [bStepIter_succ c MR (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

private lemma run_emitX (st : BPreStks) :
    ∀ (l : List Bool) (acc : List (MR.tm.Γ MR.tm.k₀)),
      bStepIter c MR (l.length + 1)
        (mkBCfg MR (some (.inl .emitX)) (.inl none)
          { st with xStk := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkBCfg MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState)
        { st with xStk := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (List.map MR.inputAlphabet.invFun (delimitBitBody l.reverse) ++ acc))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, delimitBitBody,
      List.map_nil, List.nil_append]
    refine bStepIter_succ c MR 0 _ _ ?_
    simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, BPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (bookProg c MR)
        (mkBCfg MR (some (.inl .emitX)) (.inl none)
          { st with xStk := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkBCfg MR (some (.inl .emitX)) (.inl none)
        { st with xStk := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun true ::
            MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun b ::
            MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inl, update_mkBStk_inl,
        mkBStk_inr, update_mkBStk_inr, BPreStks.get, BPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [bStepIter_succ c MR (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, delimitBitBody_append, delimitBitBody, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

private noncomputable def bookTimePoly : Polynomial ℕ :=
  Polynomial.C 20 * Polynomial.X + Polynomial.C 40 +
  Polynomial.C (8 * 2 ^ c) * Polynomial.X ^ c +
  MR.time

private lemma bookTimePoly_eval (N : ℕ) :
    (bookTimePoly c MR).eval N =
    20 * N + 40 + 8 * 2 ^ c * N ^ c + MR.time.eval N := by
  simp only [bookTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma book_exists_steps (yw : List Bool × List Bool) :
    ∃ t ≤ (bookTimePoly c MR).eval (bitEncode yw).length,
      bStepIter c MR t
        (initList (bookTM c MR) (List.map (Equiv.refl Bool).invFun (bitEncode yw))) =
      some (haltList (bookTM c MR)
        (List.map (Equiv.refl Bool).invFun [bookSpec c R yw])) := by
  rcases yw with ⟨y, w⟩
  set N := (bitEncode (y, w)).length
  have hN : N = 6 * y.length + 1 + 3 * w.length := bitEncode_pair_len y w
  have hy_le : y.length ≤ N := by omega
  have hw_le : w.length ≤ N := by omega
  have hBT : (bookTimePoly c MR).eval N =
      20 * N + 40 + 8 * 2 ^ c * N ^ c + MR.time.eval N := bookTimePoly_eval c MR N
  have hinit : initList (bookTM c MR) (List.map (Equiv.refl Bool).invFun (bitEncode (y, w))) =
      mkBCfg MR (some (.inl .decodeY)) (.inl none)
        { inp := delimit (bitEncode y) ++ bitEncode w } (empMR MR) := by
    dsimp only [initList, mkBCfg, bookTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkBStk, BPreStks.get, bitEncode_pair]
    · simp [mkBStk, empMR]
  dsimp only [bookSpec]
  by_cases hall : ∀ b ∈ y, b = true
  · have sDecY := run_decodeY_true c MR y w 0 hall
    simp only [List.replicate_zero, Nat.add_zero] at sDecY
    have sDecW := run_decodeW c MR (List.replicate y.length true) w []
    simp only [List.append_nil] at sDecW
    have c1 := bStepIter_trans c MR sDecY sDecW
    by_cases hy1 : 1 ≤ y.length
    · have sChk : bStepIter c MR 1
          (mkBCfg MR (some (.inl .checkY)) (.inl none)
            { yStk := List.replicate y.length true, wStk := w.reverse } (empMR MR)) =
          some (mkBCfg MR (some (.inl .halveInit)) (.inl none)
            { yStk := List.replicate y.length true, wStk := w.reverse } (empMR MR)) := by
        cases hyc : y.length with
        | zero => omega
        | succ m =>
          refine bStepIter_succ c MR 0 _ _ ?_
          simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get, List.replicate_succ]
      set x := dec y.length
      have hx_pow : 2 ^ x.length ≤ y.length := two_pow_dec_len_le hy1
      have hx_le : x.length ≤ y.length := (nat_le_two_pow x.length).trans hx_pow
      set K := c * x.length + c
      have h2K_le : 2 ^ K ≤ 2 ^ c * N ^ c := by
        have h1 : 2 ^ K = 2 ^ c * (2 ^ x.length) ^ c := by
          dsimp only [K]; rw [pow_add, mul_comm c, pow_mul, mul_comm _ (2 ^ c)]
        rw [h1]
        exact Nat.mul_le_mul_left (2 ^ c) (Nat.pow_le_pow_left (hx_pow.trans hy_le) c)
      have hK_le : K ≤ 2 ^ K := nat_le_two_pow K
      obtain ⟨tH, htH, sHalve⟩ := run_halve c MR { wStk := w.reverse } y.length hy1 [] 0
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at sHalve
      obtain ⟨tP, htP, sPow⟩ := run_powOuter c MR { wStk := w.reverse, xStk := x.reverse } K 0
      simp only [Nat.zero_add, pow_zero, List.replicate_one] at htP sPow
      have htP_le : tP ≤ 3 * 2 ^ K + 3 * K + 1 := by omega
      have c2 := bStepIter_trans c MR (bStepIter_trans c MR c1 sChk)
        (bStepIter_trans c MR sHalve sPow)
      by_cases hw_ok : w.length ≤ 2 ^ K
      · have hspec : (decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) &&
            decide (w.length ≤ 2 ^ K) && R (x, w)) = R (x, w) := by
          rw [decide_eq_true hall, decide_eq_true hy1, decide_eq_true hw_ok]
          simp
        rw [hspec]
        have sCmp := run_cmpW_le c MR { xStk := x.reverse } w.reverse [] (2 ^ K) (by simpa using hw_ok)
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sCmp
        set remP := 2 ^ K - w.length
        have sRest := run_restW c MR
          { xStk := x.reverse, powStk := List.replicate remP true } w []
        simp only [List.append_nil] at sRest
        set stHold : BPreStks := { powStk := List.replicate remP true }
        have hempK0 : (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ []) = empMR MR := by
          funext k; dsimp only [Function.update, empMR]; split_ifs with h
          · subst h; rfl
          · rfl
        have sEmitW := run_emitW c MR { stHold with xStk := x.reverse } w.reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sEmitW
        rw [hempK0] at sEmitW
        have sEmitX := run_emitX c MR stHold x.reverse
          (MR.inputAlphabet.invFun false :: List.map MR.inputAlphabet.invFun (bitEncode w))
        simp only [List.length_reverse, List.reverse_reverse] at sEmitX
        have hBitEq :
            List.map MR.inputAlphabet.invFun (delimitBitBody x) ++
              MR.inputAlphabet.invFun false :: List.map MR.inputAlphabet.invFun (bitEncode w) =
            List.map MR.inputAlphabet.invFun (bitEncode (x, w)) := by
          simp only [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc,
            List.map_append, List.map_cons, List.singleton_append]
        rw [hBitEq] at sEmitX
        have hmr := MR.outputsFun (x, w)
        have hmr_init :
            mkBCfg MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode (x, w)))) =
            liftMRCfg MR stHold
              (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (x, w)))) := by
          dsimp only [liftMRCfg, initList, mkBCfg]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkBStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        have hmr_halt :
            liftMRCfg MR stHold
              (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (x, w))))) =
            mkBCfg MR (some (.inl .afterMR)) (.inl none) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (x, w))]) := by
          dsimp only [liftMRCfg, haltList, mkBCfg, bitEncode_bool, List.map_cons, List.map_nil]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkBStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        have sMR := run_MR_iter c MR stHold hmr.steps _ _ hmr.evals_in_steps
        dsimp only [bitEncode] at hmr_init hmr_halt
        rw [← hmr_init, hmr_halt] at sMR
        have hAfterStep : ∀ b : Bool, TM2.step (bookProg c MR)
            (mkBCfg MR (some (.inl .afterMR)) (.inl none) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b])) =
          some (mkBCfg MR (some (.inl (.drainAll b 0))) (.inl none) stHold (empMR MR)) := by
          intro b
          have hclear :
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b])
                MR.tm.k₁ []) = empMR MR := by
            funext k; dsimp only [Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
          have hinv : MR.outputAlphabet.toFun (MR.outputAlphabet.invFun b) = b :=
            MR.outputAlphabet.right_inv b
          cases b
          · simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkBStk_inr,
              List.tail_cons, Option.getD_some, hinv, cond_false, hclear]
          · simp only [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, mkBStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkBStk_inr,
              List.tail_cons, Option.getD_some, hinv, cond_true, hclear]
        have sAfter : bStepIter c MR 1 _ = some _ :=
          bStepIter_succ c MR 0 _ _ (hAfterStep (R (x, w)))
        have sDrain := run_drainAll c MR (R (x, w)) stHold rfl
        have c3 := bStepIter_trans c MR
          (bStepIter_trans c MR (bStepIter_trans c MR c2 sCmp) sRest)
          (bStepIter_trans c MR sEmitW
            (bStepIter_trans c MR sEmitX
              (bStepIter_trans c MR sMR (bStepIter_trans c MR sAfter sDrain))))
        rw [← hinit] at c3
        refine ⟨_, ?_, c3⟩
        have hmr_le : hmr.steps ≤ MR.time.eval N := by
          have h0 := hmr.steps_le_m
          have hlen_xw : (bitEncode (x, w)).length ≤ N := by
            have := bitEncode_pair_len x w; omega
          dsimp only [bitEncode] at hlen_xw ⊢
          exact h0.trans (eval_mono_nat MR.time hlen_xw)
        have hHoldLen : stHold.totalLen ≤ 2 ^ K := by
          dsimp only [stHold, BPreStks.totalLen, remP]
          simp only [List.length_nil, List.length_replicate]; omega
        rw [hBT]; linarith
      · -- `|w| > 2 ^ K`: reject
        have hspec : (decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) &&
            decide (w.length ≤ 2 ^ K) && R (x, w)) = false := by simp [hw_ok]
        rw [hspec]
        obtain ⟨stF, houtF, hlenF, sCmp⟩ := run_cmpW_gt c MR { xStk := x.reverse } (2 ^ K)
          w.reverse [] (by simp; omega)
        have sDrain := run_drainAll c MR false stF houtF
        have cF := bStepIter_trans c MR (bStepIter_trans c MR c2 sCmp) sDrain
        rw [← hinit] at cF
        refine ⟨_, ?_, cF⟩
        have hstF : stF.totalLen ≤ w.length + x.length := by
          dsimp only [BPreStks.totalLen] at hlenF ⊢
          simp only [List.length_nil, List.length_reverse] at hlenF
          omega
        rw [hBT]; linarith [Nat.zero_le (MR.time.eval N)]
    · -- `|y| = 0`: reject
      have hy0 : y.length = 0 := by omega
      have hspec : (decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) &&
          decide (w.length ≤ 2 ^ (c * (dec y.length).length + c)) && R (dec y.length, w)) =
          false := by simp [hy0]
      rw [hspec]
      rw [hy0] at c1
      simp only [List.replicate_zero] at c1
      have sChk : bStepIter c MR 1
          (mkBCfg MR (some (.inl .checkY)) (.inl none) { wStk := w.reverse } (empMR MR)) =
          some (mkBCfg MR (some (.inl (.drainAll false 0))) (.inl none)
            { wStk := w.reverse } (empMR MR)) := by
        refine bStepIter_succ c MR 0 _ _ ?_
        simp [TM2.step, bookProg, TM2.stepAux, mkBCfg, bOpt, BPreStks.get]
      have sDrain := run_drainAll c MR false { wStk := w.reverse } rfl
      have cF := bStepIter_trans c MR (bStepIter_trans c MR c1 sChk) sDrain
      rw [← hinit] at cF
      refine ⟨_, ?_, cF⟩
      have hlenW : ({ wStk := w.reverse } : BPreStks).totalLen = w.length := by
        dsimp only [BPreStks.totalLen]; simp
      rw [hBT, hlenW]; linarith [Nat.zero_le (8 * 2 ^ c * N ^ c), Nat.zero_le (MR.time.eval N)]
  · -- some bit of `y` is `false`: reject
    have hspec : (decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) &&
        decide (w.length ≤ 2 ^ (c * (dec y.length).length + c)) && R (dec y.length, w)) =
        false := by
      rw [decide_eq_false hall]
      simp
    rw [hspec]
    obtain ⟨tD, stF, htD, houtF, hlenF, sDecF⟩ := run_decodeY_false c MR y w 0 hall
    simp only [List.replicate_zero, Nat.add_zero] at hlenF sDecF
    have sDrain := run_drainAll c MR false stF houtF
    have cF := bStepIter_trans c MR sDecF sDrain
    rw [← hinit] at cF
    refine ⟨_, ?_, cF⟩
    rw [hBT]; linarith [Nat.zero_le (8 * 2 ^ c * N ^ c), Nat.zero_le (MR.time.eval N)]

private noncomputable def bookComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (bookSpec c R) where
  tm := bookTM c MR
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := bookTimePoly c MR
  outputsFun yw :=
    { steps := (book_exists_steps c MR yw).choose
      evals_in_steps := (book_exists_steps c MR yw).choose_spec.2
      steps_le_m := (book_exists_steps c MR yw).choose_spec.1 }

end BookVerMachine

end OMA.PneNPR16H3R1H4R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1.H1 := by
  intro c R ⟨MR⟩
  exact ⟨OMA.PneNPR16H3R1H4R1H3R1H1.bookComputable c MR⟩
