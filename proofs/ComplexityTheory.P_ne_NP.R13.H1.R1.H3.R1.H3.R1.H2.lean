import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H2`

We prove that for all polynomials `p q : Polynomial ℕ` and every polynomial-time verifier
`S : List Bool × List Bool → Bool`, the Stockmeyer quantifier-merging `Σ₂ᴾ` verifier `mergeSpec p q S`
is computable in polynomial time (`IsPolyTime`).

On input `(U, y)`:
1. Decode `bitEncode (U, y)` into `inp = U`, `yStk = y.reverse`.
2. Scan `undelimit U = some (x, W)` (pushing `x.reverse` onto `xStk` and `1^|x|` onto `nStk`)
   and `undelimit W = some (w1, u)` (pushing `w1.reverse` onto `w1Stk`, leaving `u` on `inp`).
3. Evaluate `p.eval |x|` via unary Horner (call 0) and check `|w1| ≤ p.eval |x|`.
4. Build `z := delimit x ++ w1` on `zStk` while accumulating `1^|z|` on `nStk`.
5. Evaluate `q.eval |z|` via unary Horner (call 1) and check `|u| ≤ q.eval |z|` (moving `u.reverse` to `uStk`).
6. Build `delimit z ++ u` on `zStk` while accumulating `1^|delimit z ++ u|` on `nStk`, evaluate
   `q.eval |delimit z ++ u|` via unary Horner (call 2), and compare `|y| ≤ q.eval |delimit z ++ u|`.
   If `|y| > q.eval |delimit z ++ u|`, drain and output `true`; otherwise emit
   `bitEncode (delimit z ++ u, y)` onto `MS.tm.k₀`, run lifted `MS.tm`, drain, and output the result.
-/

namespace OMA.PneNPR13H1R1H3R1H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1 (eval_mono_nat undelimit_length_le)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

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

private lemma delimit_eq_foldl_reverse :
    ∀ (x tail : List Bool),
      x.reverse.foldl (fun acc b => true :: b :: acc) (false :: tail) = delimit x ++ tail := by
  intro x; induction x with
  | nil => intro tail; rfl
  | cons b t ih =>
    intro tail
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      delimit, List.cons_append, ih]

private def hornerAcc (poly : Polynomial ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc poly d n k * n + poly.coeff (d - k)

private lemma hornerAcc_eval (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    ∀ k, k ≤ d + 1 →
      hornerAcc poly d n k * n ^ (d + 1 - k) +
        ∑ i ∈ Finset.range (d + 1 - k), poly.coeff i * n ^ i = poly.eval n := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [hornerAcc, Nat.zero_mul, zero_add, Nat.sub_zero]
    exact (Polynomial.eval_eq_sum_range' (p := poly) (n := d + 1) (by omega) n).symm
  | succ k ih =>
    intro hk
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    have hsub1 : d + 1 - (k + 1) = d - k := by omega
    have hprev := ih (by omega)
    rw [hsub, Finset.sum_range_succ, pow_succ] at hprev
    rw [hornerAcc, hsub1]
    have : (hornerAcc poly d n k * n + poly.coeff (d - k)) * n ^ (d - k) +
        ∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i =
        hornerAcc poly d n k * (n ^ (d - k) * n) +
        (∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i +
          poly.coeff (d - k) * n ^ (d - k)) := by ring
    rw [this]; exact hprev

private lemma hornerAcc_full (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    hornerAcc poly d n (d + 1) = poly.eval n := by
  have h := hornerAcc_eval poly d n hd (d + 1) (le_refl _)
  simpa using h

private lemma hornerAcc_mono_n (poly : Polynomial ℕ) (d : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k, hornerAcc poly d n₁ k ≤ hornerAcc poly d n₂ k
  | 0 => le_refl 0
  | k + 1 => Nat.add_le_add_right (Nat.mul_le_mul (hornerAcc_mono_n poly d h k) h) _

private lemma hornerAcc_le_eval_succ (poly : Polynomial ℕ) (d n k : ℕ)
    (hd : poly.natDegree ≤ d) (hk : k ≤ d + 1) :
    hornerAcc poly d n k ≤ poly.eval (n + 1) := by
  have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → hornerAcc poly d (n + 1) j₁ ≤ hornerAcc poly d (n + 1) j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 : hornerAcc poly d (n + 1) m ≤ hornerAcc poly d (n + 1) m * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact ih.trans (h1.trans (Nat.le_add_right _ _))
  calc hornerAcc poly d n k ≤ hornerAcc poly d (n + 1) k := hornerAcc_mono_n poly d (Nat.le_succ n) k
    _ ≤ hornerAcc poly d (n + 1) (d + 1) := hmono k (d + 1) hk
    _ = poly.eval (n + 1) := hornerAcc_full poly d (n + 1) hd

private def mergeSpec (p q : Polynomial ℕ) (S : List Bool × List Bool → Bool)
    (uy : List Bool × List Bool) : Bool :=
  match undelimit uy.1 with
  | none => false
  | some (x, W) =>
    match undelimit W with
    | none => false
    | some (w1, u) =>
      let z := delimit x ++ w1
      decide (w1.length ≤ p.eval x.length) &&
      decide (u.length ≤ q.eval z.length) &&
      (if uy.2.length ≤ q.eval (delimit z ++ u).length then
         S (delimit z ++ u, uy.2)
       else true)

private inductive MPK
  | inp | yStk | xStk | w1Stk | uStk | zStk | nStk | pStk | tmp1 | tmp2 | out
  deriving DecidableEq

private instance : Fintype MPK :=
  Fintype.ofEquiv (Fin 11)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .yStk | 2 => .xStk | 3 => .w1Stk | 4 => .uStk
        | 5 => .zStk | 6 => .nStk | 7 => .pStk | 8 => .tmp1 | 9 => .tmp2 | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .yStk => ⟨1, by decide⟩ | .xStk => ⟨2, by decide⟩
        | .w1Stk => ⟨3, by decide⟩ | .uStk => ⟨4, by decide⟩ | .zStk => ⟨5, by decide⟩
        | .nStk => ⟨6, by decide⟩ | .pStk => ⟨7, by decide⟩ | .tmp1 => ⟨8, by decide⟩
        | .tmp2 => ⟨9, by decide⟩ | .out => ⟨10, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure MPreStks where
  inp   : List Bool := []
  yStk  : List Bool := []
  xStk  : List Bool := []
  w1Stk : List Bool := []
  uStk  : List Bool := []
  zStk  : List Bool := []
  nStk  : List Bool := []
  pStk  : List Bool := []
  tmp1  : List Bool := []
  tmp2  : List Bool := []
  out   : List Bool := []

private def MPreStks.get (st : MPreStks) : MPK → List Bool
  | .inp => st.inp | .yStk => st.yStk | .xStk => st.xStk | .w1Stk => st.w1Stk
  | .uStk => st.uStk | .zStk => st.zStk | .nStk => st.nStk | .pStk => st.pStk
  | .tmp1 => st.tmp1 | .tmp2 => st.tmp2 | .out => st.out

private def MPreStks.set (st : MPreStks) (k : MPK) (v : List Bool) : MPreStks :=
  match k with
  | .inp => { st with inp := v } | .yStk => { st with yStk := v }
  | .xStk => { st with xStk := v } | .w1Stk => { st with w1Stk := v }
  | .uStk => { st with uStk := v } | .zStk => { st with zStk := v }
  | .nStk => { st with nStk := v } | .pStk => { st with pStk := v }
  | .tmp1 => { st with tmp1 := v } | .tmp2 => { st with tmp2 := v }
  | .out => { st with out := v }

@[simp] private lemma MPreStks.get_set_self (st : MPreStks) (k : MPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma MPreStks.get_set_ne (st : MPreStks) {k₁ k₂ : MPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma MPreStks.set_set_self (st : MPreStks) (k : MPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private def MPreStks.totalLen (st : MPreStks) : ℕ :=
  st.inp.length + st.yStk.length + st.xStk.length + st.w1Stk.length + st.uStk.length +
  st.zStk.length + st.nStk.length + st.pStk.length + st.tmp1.length + st.tmp2.length

private def mpkOfFin : Fin 10 → MPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .yStk | ⟨2, _⟩ => .xStk | ⟨3, _⟩ => .w1Stk | ⟨4, _⟩ => .uStk
  | ⟨5, _⟩ => .zStk | ⟨6, _⟩ => .nStk | ⟨7, _⟩ => .pStk | ⟨8, _⟩ => .tmp1 | ⟨9, _⟩ => .tmp2

private inductive MLab (d : ℕ)
  | decodeU | decodeY | revU
  | parseX | parseW1
  | cmpW1 | drainP1 | restW1 | drainN0
  | buildZW1 | buildZX
  | cmpU | drainP2 | revZBuild | buildDU | buildDZ
  | cmpY | restY | revDZU | emitMSY | emitMSDZU | afterMS
  | hAdd (c : Fin 3) (j : Fin (d + 1))
  | hMulMove (c : Fin 3) (j : Fin d)
  | hMulOuter (c : Fin 3) (j : Fin d)
  | hMulCopy (c : Fin 3) (j : Fin d)
  | hMulRest (c : Fin 3) (j : Fin d)
  | drainAll (res : Bool) (idx : Fin 10)
  deriving DecidableEq

private def mLabEquiv (d : ℕ) :
    MLab d ≃ Fin 22 ⊕ (Fin 3 × Fin (d + 1)) ⊕ (Fin 4 × Fin 3 × Fin d) ⊕ (Bool × Fin 10) where
  toFun
    | .decodeU => .inl 0 | .decodeY => .inl 1 | .revU => .inl 2
    | .parseX => .inl 3 | .parseW1 => .inl 4
    | .cmpW1 => .inl 5 | .drainP1 => .inl 6 | .restW1 => .inl 7 | .drainN0 => .inl 8
    | .buildZW1 => .inl 9 | .buildZX => .inl 10
    | .cmpU => .inl 11 | .drainP2 => .inl 12 | .revZBuild => .inl 13
    | .buildDU => .inl 14 | .buildDZ => .inl 15
    | .cmpY => .inl 16 | .restY => .inl 17 | .revDZU => .inl 18
    | .emitMSY => .inl 19 | .emitMSDZU => .inl 20 | .afterMS => .inl 21
    | .hAdd c j => .inr (.inl (c, j))
    | .hMulMove c j => .inr (.inr (.inl (0, c, j)))
    | .hMulOuter c j => .inr (.inr (.inl (1, c, j)))
    | .hMulCopy c j => .inr (.inr (.inl (2, c, j)))
    | .hMulRest c j => .inr (.inr (.inl (3, c, j)))
    | .drainAll b i => .inr (.inr (.inr (b, i)))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .decodeY | 2 => .revU
      | 3 => .parseX | 4 => .parseW1
      | 5 => .cmpW1 | 6 => .drainP1 | 7 => .restW1 | 8 => .drainN0
      | 9 => .buildZW1 | 10 => .buildZX
      | 11 => .cmpU | 12 => .drainP2 | 13 => .revZBuild
      | 14 => .buildDU | 15 => .buildDZ
      | 16 => .cmpY | 17 => .restY | 18 => .revDZU
      | 19 => .emitMSY | 20 => .emitMSDZU | _ => .afterMS
    | .inr (.inl (c, j)) => .hAdd c j
    | .inr (.inr (.inl (i, c, j))) =>
      match i.val with
      | 0 => .hMulMove c j | 1 => .hMulOuter c j | 2 => .hMulCopy c j | _ => .hMulRest c j
    | .inr (.inr (.inr (b, i))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | ⟨c, j⟩ | ⟨a, c, j⟩ | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · rfl

private instance (d : ℕ) : Fintype (MLab d) := Fintype.ofEquiv _ (mLabEquiv d).symm
private instance (d : ℕ) : Inhabited (MLab d) := ⟨.decodeU⟩

section MergeMachine

variable (p q : Polynomial ℕ) {S : List Bool × List Bool → Bool}
variable (MS : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode S)

local instance : DecidableEq MS.tm.K := MS.tm.kDecidableEq
local instance : Fintype MS.tm.K := MS.tm.kFin
local instance : Fintype MS.tm.Λ := MS.tm.ΛFin
local instance : Fintype MS.tm.σ := MS.tm.σFin
local instance : Fintype (MS.tm.Γ MS.tm.k₀) := MS.tm.Γk₀Fin

private abbrev md := max p.natDegree q.natDegree
private abbrev MK := MPK ⊕ MS.tm.K
private abbrev MΓ : MK MS → Type
  | .inl _ => Bool
  | .inr k => MS.tm.Γ k
private abbrev MΛ := MLab (md p q) ⊕ MS.tm.Λ
private abbrev Mσ := Option Bool ⊕ MS.tm.σ

private def mOpt : Mσ MS → Option Bool
  | .inl o => o
  | .inr _ => none

private def hornerPoly : Fin 3 → Polynomial ℕ
  | ⟨0, _⟩ => p
  | _ => q

private lemma hornerPoly_deg_le (c : Fin 3) : (hornerPoly p q c).natDegree ≤ md p q := by
  rcases c with ⟨c, hc⟩
  match c, hc with
  | 0, _ => exact le_max_left _ _
  | 1, _ => exact le_max_right _ _
  | 2, _ => exact le_max_right _ _

private def hornerRetLab (d : ℕ) : Fin 3 → MLab d
  | ⟨0, _⟩ => .cmpW1
  | ⟨1, _⟩ => .cmpU
  | _ => .cmpY

private def liftMSStmt :
    TM2.Stmt MS.tm.Γ MS.tm.Λ MS.tm.σ → TM2.Stmt (MΓ MS) (MΛ p q MS) (Mσ MS)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f MS.tm.initialState)
        (liftMSStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMSStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMSStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v) (liftMSStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMSStmt q₁) (liftMSStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr MS.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMS)

private def pushTruesM (k : MPK) : ℕ →
    TM2.Stmt (MΓ MS) (MΛ p q MS) (Mσ MS) → TM2.Stmt (MΓ MS) (MΛ p q MS) (Mσ MS)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushTruesM k n s)

open Turing.TM2.Stmt in
private def mergeProg : MΛ p q MS → TM2.Stmt (MΓ MS) (MΛ p q MS) (Mσ MS)
  | .inr l => liftMSStmt p q MS (MS.tm.m l)
  -- Phase 0: decode `(U, y)`
  | .inl .decodeU =>
    peek (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (mOpt MS v).getD false) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeU)
      (pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeY)
  | .inl .decodeY =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .yStk) (fun v => (mOpt MS v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeY)
      (load (fun _ => .inl none) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .inp) (fun v => (mOpt MS v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revU))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseX))
  -- Phase 1: parse `undelimit U = some (x, W)` and `undelimit W = some (w1, u)`
  | .inl .parseX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (branch (fun v => (mOpt MS v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (mOpt MS v).isSome)
           (push (.inl .xStk) (fun v => (mOpt MS v).getD false) <|
            push (.inl .nStk) (fun _ => true) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseX))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .parseW1)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .parseW1 =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (branch (fun v => (mOpt MS v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (mOpt MS v).isSome)
           (push (.inl .w1Stk) (fun v => (mOpt MS v).getD false) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseW1))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 0 ⟨0, Nat.zero_lt_succ _⟩))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  -- Phase 2: compare `|w1| ≤ p.eval |x|`, drain leftover `pStk`, restore `w1Stk`, drain `nStk`
  | .inl .cmpW1 =>
    pop (.inl .w1Stk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .tmp1) (fun v => (mOpt MS v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (mOpt MS v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpW1))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP1))
  | .inl .drainP1 =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP1))
      (load (fun _ => .inl none) (goto fun _ => .inl .restW1))
  | .inl .restW1 =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .w1Stk) (fun v => (mOpt MS v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restW1))
      (load (fun _ => .inl none) (goto fun _ => .inl .drainN0))
  | .inl .drainN0 =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainN0))
      (load (fun _ => .inl none) (goto fun _ => .inl .buildZW1))
  -- Phase 3: build `z = delimit x ++ w1` on `zStk` and `1^|z|` on `nStk`
  | .inl .buildZW1 =>
    pop (.inl .w1Stk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .zStk) (fun v => (mOpt MS v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZW1))
      (push (.inl .zStk) (fun _ => false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZX))
  | .inl .buildZX =>
    pop (.inl .xStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .zStk) (fun v => (mOpt MS v).getD false) <|
       push (.inl .zStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZX))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 1 ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 4: compare `|u| ≤ q.eval |z|` (moving `u` from `inp` to `uStk = u.reverse`)
  | .inl .cmpU =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .uStk) (fun v => (mOpt MS v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (mOpt MS v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpU))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP2))
  | .inl .drainP2 =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP2))
      (load (fun _ => .inl none) (goto fun _ => .inl .revZBuild))
  -- Phase 5: build `delimit z ++ u` on `zStk` and `1^|delimit z ++ u|` on `nStk`
  | .inl .revZBuild =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .tmp1) (fun v => (mOpt MS v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revZBuild))
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildDU))
  | .inl .buildDU =>
    pop (.inl .uStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .zStk) (fun v => (mOpt MS v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildDU))
      (push (.inl .zStk) (fun _ => false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildDZ))
  | .inl .buildDZ =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .zStk) (fun v => (mOpt MS v).getD false) <|
       push (.inl .zStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildDZ))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 2 ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 6: compare `|y| ≤ q.eval |delimit z ++ u|`; if `>` accept vacuously, else emit & run `MS`
  | .inl .cmpY =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .tmp1) (fun v => (mOpt MS v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (mOpt MS v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpY))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .restY))
  | .inl .restY =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .yStk) (fun v => (mOpt MS v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restY))
      (load (fun _ => .inl none) (goto fun _ => .inl .revDZU))
  | .inl .revDZU =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .tmp1) (fun v => (mOpt MS v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revDZU))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitMSY))
  | .inl .emitMSY =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun false) <|
       push (.inr MS.tm.k₀) (fun v => MS.inputAlphabet.invFun ((mOpt MS v).getD false)) <|
       push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMSY))
      (push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMSDZU))
  | .inl .emitMSDZU =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun false) <|
       push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun true) <|
       push (.inr MS.tm.k₀) (fun v => MS.inputAlphabet.invFun ((mOpt MS v).getD false)) <|
       push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun true) <|
       push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun true) <|
       push (.inr MS.tm.k₀) (fun _ => MS.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMSDZU))
      (load (fun _ => .inr MS.tm.initialState) (goto fun _ => .inr MS.tm.main))
  | .inl .afterMS =>
    pop (.inr MS.tm.k₁) (fun _ o => .inl (o.map MS.outputAlphabet.toFun)) <|
    branch (fun v => (mOpt MS v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  -- Shared unary Horner evaluator for `hornerPoly p q c`
  | .inl (.hAdd c j) =>
    pushTruesM p q MS .pStk ((hornerPoly p q c).coeff (md p q - j.val)) <|
    if h : j.val < md p q then
      load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove c ⟨j.val, h⟩))
    else
      load (fun _ => .inl none) (goto fun _ => .inl (hornerRetLab (md p q) c))
  | .inl (.hMulMove c j) =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter c j)))
  | .inl (.hMulOuter c j) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd c ⟨j.val + 1, by omega⟩)))
  | .inl (.hMulCopy c j) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .pStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest c j)))
  | .inl (.hMulRest c j) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter c j)))
  -- Drain all 10 working stacks and halt with `res`
  | .inl (.drainAll res idx) =>
    pop (.inl (mpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (mOpt MS v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 9 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private def mergeTM : FinTM2 where
  K := MK MS
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := MΓ MS
  Λ := MΛ p q MS
  main := .inl .decodeU
  σ := Mσ MS
  initialState := .inl none
  m := mergeProg p q MS

private abbrev MCfg := TM2.Cfg (MΓ MS) (MΛ p q MS) (Mσ MS)

private def mkMStk (st : MPreStks) (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k)) :
    ∀ k : MK MS, List (MΓ MS k)
  | .inl k => st.get k
  | .inr k => sm k

private def empMS : ∀ k : MS.tm.K, List (MS.tm.Γ k) := fun _ => []

private def mkMCfg (l : Option (MΛ p q MS)) (v : Mσ MS) (st : MPreStks)
    (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k)) : MCfg p q MS :=
  ⟨l, v, mkMStk MS st sm⟩

@[simp] private lemma mkMStk_inl (st : MPreStks) (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k))
    (k : MPK) : mkMStk MS st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkMStk_inr (st : MPreStks) (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k))
    (k : MS.tm.K) : mkMStk MS st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkMStk_inl (st : MPreStks)
    (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k)) (k : MPK) (val : List Bool) :
    Function.update (mkMStk MS st sm) (.inl k) val = mkMStk MS (st.set k val) sm := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkMStk_inr (st : MPreStks)
    (sm : ∀ k : MS.tm.K, List (MS.tm.Γ k)) (k : MS.tm.K) (val : List (MS.tm.Γ k)) :
    Function.update (mkMStk MS st sm) (.inr k) val =
    mkMStk MS st (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq sm k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def mStepIter (t : ℕ) (cfg : MCfg p q MS) : Option (MCfg p q MS) :=
  (fun o => Option.bind o (TM2.step (mergeProg p q MS)))^[t] (some cfg)

private lemma mStepIter_succ (t : ℕ) (cfg cfg' : MCfg p q MS)
    (h : TM2.step (mergeProg p q MS) cfg = some cfg') :
    mStepIter p q MS (t + 1) cfg = mStepIter p q MS t cfg' := by
  unfold mStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma mStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : MCfg p q MS} {res : Option (MCfg p q MS)}
    (h1 : mStepIter p q MS t1 cfg = some cfg1) (h2 : mStepIter p q MS t2 cfg1 = res) :
    mStepIter p q MS (t1 + t2) cfg = res := by
  unfold mStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesM (k : MPK) (n : ℕ)
    (s : TM2.Stmt (MΓ MS) (MΛ p q MS) (Mσ MS))
    (v : Mσ MS) (st : MPreStks) (sm : ∀ j : MS.tm.K, List (MS.tm.Γ j)) :
    TM2.stepAux (pushTruesM p q MS k n s) v (mkMStk MS st sm) =
    TM2.stepAux s v (mkMStk MS (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesM, List.replicate_zero, List.nil_append]
    have hset : st.set k (st.get k) = st := by cases k <;> cases st <;> rfl
    rw [hset]
  | succ n ih =>
    simp only [pushTruesM, TM2.stepAux, mkMStk_inl, update_mkMStk_inl]
    rw [ih]
    simp only [MPreStks.get_set_self, MPreStks.set_set_self, replicate_true_append_cons]

private def liftMSCfg (st : MPreStks) (cfg : MS.tm.Cfg) : MCfg p q MS :=
  match cfg.l with
  | some l => mkMCfg p q MS (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkMCfg p q MS (some (.inl .afterMS)) (.inl none) st cfg.stk

private lemma stepAux_liftMSStmt (st : MPreStks)
    (s : TM2.Stmt MS.tm.Γ MS.tm.Λ MS.tm.σ)
    (v : MS.tm.σ) (S : ∀ k : MS.tm.K, List (MS.tm.Γ k)) :
    TM2.stepAux (liftMSStmt p q MS s) (.inr v) (mkMStk MS st S) =
    liftMSCfg p q MS st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMSStmt, TM2.stepAux, mkMStk_inr, update_mkMStk_inr]
    have hfun : @Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) (Classical.decEq MS.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMSStmt, TM2.stepAux, mkMStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMSStmt, TM2.stepAux, mkMStk_inr, update_mkMStk_inr]
    have hfun : @Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq S k (S k).tail =
        @Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) (Classical.decEq MS.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMSStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMSStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMSStmt, TM2.stepAux, liftMSCfg, mkMCfg]
  | halt => simp [liftMSStmt, TM2.stepAux, liftMSCfg, mkMCfg]

private lemma run_MS_iter (st : MPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MS.tm.Cfg),
      (fun o => Option.bind o MS.tm.step)^[t] (some cfg) = some cfg' →
      mStepIter p q MS t (liftMSCfg p q MS st cfg) = some (liftMSCfg p q MS st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MS.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MS.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MS.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (mergeProg p q MS) (liftMSCfg p q MS st ⟨some l, v, S⟩) =
            some (liftMSCfg p q MS st cfg1) := by
          simp only [liftMSCfg, TM2.step, mergeProg, mkMCfg]
          rw [stepAux_liftMSStmt]
          have hst' : some (TM2.stepAux (MS.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [mStepIter_succ p q MS t _ _ hstep]
        exact ih cfg1 cfg' h


-- ============================================================================
-- Part 2: Phase lemmas, polynomial time bound, and final theorem
-- ============================================================================

private lemma bitEncode_list_append :
    ∀ (a b : List Bool), bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma MPreStks.set_get_self (st : MPreStks) (k : MPK) :
    st.set k (st.get k) = st := by
  cases k <;> cases st <;> rfl

private lemma run_drainOne (res : Bool) (idx : Fin 10) :
    ∀ (l : List Bool) (st : MPreStks), st.get (mpkOfFin idx) = l →
      mStepIter p q MS l.length
        (mkMCfg p q MS (some (.inl (.drainAll res idx))) (.inl none) st (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (mpkOfFin idx) []) (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro st h
    have hset : st.set (mpkOfFin idx) [] = st := by rw [← h, MPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st h
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl (.drainAll res idx))) (.inl none) st (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (mpkOfFin idx) t) (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, h]
    rw [mStepIter_succ p q MS t.length _ _ hst, ih (st.set (mpkOfFin idx) t) (by simp)]
    simp only [MPreStks.set_set_self]

private lemma step_drainNext (res : Bool) (idx : Fin 10) (hidx : idx.val < 9)
    (st : MPreStks) (hemp : st.get (mpkOfFin idx) = []) :
    mStepIter p q MS 1
      (mkMCfg p q MS (some (.inl (.drainAll res idx))) (.inl none) st (empMS MS)) =
    some (mkMCfg p q MS (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      st (empMS MS)) := by
  refine mStepIter_succ p q MS 0 _ _ ?_
  have hset : st.set (mpkOfFin idx) [] = st := by rw [← hemp, MPreStks.set_get_self]
  simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, hemp, hidx, hset]

private lemma run_drainAll (res : Bool) (st : MPreStks) (hout : st.out = []) :
    mStepIter p q MS (st.totalLen + 10)
      (mkMCfg p q MS (some (.inl (.drainAll res 0))) (.inl none) st (empMS MS)) =
    some (haltList (mergeTM p q MS) (List.map (Equiv.refl Bool).invFun [res])) := by
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, sout⟩
  dsimp only at hout; subst hout
  let st0 : MPreStks :=
    { inp := s0, yStk := s1, xStk := s2, w1Stk := s3, uStk := s4,
      zStk := s5, nStk := s6, pStk := s7, tmp1 := s8, tmp2 := s9, out := [] }
  let st1 : MPreStks := { st0 with inp := [] }
  let st2 : MPreStks := { st1 with yStk := [] }
  let st3 : MPreStks := { st2 with xStk := [] }
  let st4 : MPreStks := { st3 with w1Stk := [] }
  let st5 : MPreStks := { st4 with uStk := [] }
  let st6 : MPreStks := { st5 with zStk := [] }
  let st7 : MPreStks := { st6 with nStk := [] }
  let st8 : MPreStks := { st7 with pStk := [] }
  let st9 : MPreStks := { st8 with tmp1 := [] }
  have d0 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨0, by omega⟩ s0 st0 rfl)
    (step_drainNext p q MS res ⟨0, by omega⟩ (by decide) st1 rfl)
  have d1 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨1, by omega⟩ s1 st1 rfl)
    (step_drainNext p q MS res ⟨1, by omega⟩ (by decide) st2 rfl)
  have d2 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨2, by omega⟩ s2 st2 rfl)
    (step_drainNext p q MS res ⟨2, by omega⟩ (by decide) st3 rfl)
  have d3 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨3, by omega⟩ s3 st3 rfl)
    (step_drainNext p q MS res ⟨3, by omega⟩ (by decide) st4 rfl)
  have d4 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨4, by omega⟩ s4 st4 rfl)
    (step_drainNext p q MS res ⟨4, by omega⟩ (by decide) st5 rfl)
  have d5 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨5, by omega⟩ s5 st5 rfl)
    (step_drainNext p q MS res ⟨5, by omega⟩ (by decide) st6 rfl)
  have d6 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨6, by omega⟩ s6 st6 rfl)
    (step_drainNext p q MS res ⟨6, by omega⟩ (by decide) st7 rfl)
  have d7 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨7, by omega⟩ s7 st7 rfl)
    (step_drainNext p q MS res ⟨7, by omega⟩ (by decide) st8 rfl)
  have d8 := mStepIter_trans p q MS
    (run_drainOne p q MS res ⟨8, by omega⟩ s8 st8 rfl)
    (step_drainNext p q MS res ⟨8, by omega⟩ (by decide) st9 rfl)
  have d9a := run_drainOne p q MS res ⟨9, by omega⟩ s9 st9 rfl
  have d9b : mStepIter p q MS 1
      (mkMCfg p q MS (some (.inl (.drainAll res ⟨9, by omega⟩))) (.inl none)
        { inp := [], yStk := [], xStk := [], w1Stk := [], uStk := [],
          zStk := [], nStk := [], pStk := [], tmp1 := [], tmp2 := [], out := [] } (empMS MS)) =
      some (haltList (mergeTM p q MS) (List.map (Equiv.refl Bool).invFun [res])) := by
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inl, update_mkMStk_inl,
      mpkOfFin, MPreStks.get, MPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, mergeTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · rfl
  have d9 := mStepIter_trans p q MS d9a d9b
  have c1 := mStepIter_trans p q MS d0 d1
  have c2 := mStepIter_trans p q MS c1 d2
  have c3 := mStepIter_trans p q MS c2 d3
  have c4 := mStepIter_trans p q MS c3 d4
  have c5 := mStepIter_trans p q MS c4 d5
  have c6 := mStepIter_trans p q MS c5 d6
  have c7 := mStepIter_trans p q MS c6 d7
  have c8 := mStepIter_trans p q MS c7 d8
  have c9 := mStepIter_trans p q MS c8 d9
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) + (s7.length + 1) +
        (s8.length + 1) + (s9.length + 1) =
      MPreStks.totalLen
        { inp := s0, yStk := s1, xStk := s2, w1Stk := s3, uStk := s4,
          zStk := s5, nStk := s6, pStk := s7, tmp1 := s8, tmp2 := s9, out := [] } + 10 := by
    dsimp only [MPreStks.totalLen]; omega
  rw [← hsum]; exact c9

private lemma run_decodeU :
    ∀ (U y acc : List Bool),
      mStepIter p q MS (U.length + 1)
        (mkMCfg p q MS (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode U) ++ bitEncode y, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .decodeY)) (.inl none)
        { inp := bitEncode y, tmp1 := U.reverse ++ acc } (empMS MS)) := by
  intro U; induction U with
  | nil =>
    intro y acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, delimit_bitEncode_nil,
      MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro y acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode (b :: t)) ++ bitEncode y, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode t) ++ bitEncode y, tmp1 := b :: acc } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, delimit_bitEncode_cons,
        MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih y (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeY :
    ∀ (y uAcc yAcc : List Bool),
      mStepIter p q MS (y.length + 1)
        (mkMCfg p q MS (some (.inl .decodeY)) (.inl none)
          { inp := bitEncode y, yStk := yAcc, tmp1 := uAcc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revU)) (.inl none)
        { inp := [], yStk := y.reverse ++ yAcc, tmp1 := uAcc } (empMS MS)) := by
  intro y; induction y with
  | nil =>
    intro uAcc yAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, bitEncode_list_nil,
      MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro uAcc yAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .decodeY)) (.inl none)
          { inp := bitEncode (b :: t), yStk := yAcc, tmp1 := uAcc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .decodeY)) (.inl none)
        { inp := bitEncode t, yStk := b :: yAcc, tmp1 := uAcc } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, bitEncode_list_cons,
        MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih uAcc (b :: yAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revU :
    ∀ (l acc yStk : List Bool),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .revU)) (.inl none)
          { inp := acc, yStk := yStk, tmp1 := l } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
        { inp := l.reverse ++ acc, yStk := yStk, tmp1 := [] } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro acc yStk
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc yStk
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .revU)) (.inl none)
          { inp := acc, yStk := yStk, tmp1 := b :: t } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revU)) (.inl none)
        { inp := b :: acc, yStk := yStk, tmp1 := t } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc) yStk]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseX :
    ∀ (U yStk xAcc nAcc : List Bool),
      match undelimit U with
      | none =>
        ∃ (t : ℕ) (st : MPreStks),
          t ≤ U.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ U.length + yStk.length + xAcc.length + nAcc.length ∧
          mStepIter p q MS t
            (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
              { inp := U, yStk := yStk, xStk := xAcc, nStk := nAcc } (empMS MS)) =
          some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st (empMS MS))
      | some (x, W) =>
        mStepIter p q MS (x.length + 1)
          (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
            { inp := U, yStk := yStk, xStk := xAcc, nStk := nAcc } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
          { inp := W, yStk := yStk, xStk := x.reverse ++ xAcc,
            nStk := List.replicate x.length true ++ nAcc } (empMS MS)) := by
  have haux : ∀ (n : ℕ) (U yStk xAcc nAcc : List Bool), U.length ≤ n →
      match undelimit U with
      | none =>
        ∃ (t : ℕ) (st : MPreStks),
          t ≤ U.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ U.length + yStk.length + xAcc.length + nAcc.length ∧
          mStepIter p q MS t
            (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
              { inp := U, yStk := yStk, xStk := xAcc, nStk := nAcc } (empMS MS)) =
          some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st (empMS MS))
      | some (x, W) =>
        mStepIter p q MS (x.length + 1)
          (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
            { inp := U, yStk := yStk, xStk := xAcc, nStk := nAcc } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
          { inp := W, yStk := yStk, xStk := x.reverse ++ xAcc,
            nStk := List.replicate x.length true ++ nAcc } (empMS MS)) := by
    intro n; induction n with
    | zero =>
      intro U yStk xAcc nAcc hU
      cases U with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], yStk := yStk, xStk := xAcc, nStk := nAcc }, by simp, rfl,
          by dsimp only [MPreStks.totalLen]; simp, ?_⟩
        refine mStepIter_succ p q MS 0 _ _ ?_
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
      | cons _ _ => simp at hU
    | succ n ih =>
      intro U yStk xAcc nAcc hU
      cases U with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], yStk := yStk, xStk := xAcc, nStk := nAcc }, by simp, rfl,
          by dsimp only [MPreStks.totalLen]; simp, ?_⟩
        refine mStepIter_succ p q MS 0 _ _ ?_
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
            List.length_nil, List.replicate_zero, List.nil_append]
          refine mStepIter_succ p q MS 0 _ _ ?_
          simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, { inp := [], yStk := yStk, xStk := xAcc, nStk := nAcc }, by simp, rfl,
              by dsimp only [MPreStks.totalLen]; simp, ?_⟩
            refine mStepIter_succ p q MS 0 _ _ ?_
            simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
          | cons c rest =>
            have hst : TM2.step (mergeProg p q MS)
                (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
                  { inp := true :: c :: rest, yStk := yStk, xStk := xAcc, nStk := nAcc } (empMS MS)) =
              some (mkMCfg p q MS (some (.inl .parseX)) (.inl none)
                { inp := rest, yStk := yStk, xStk := c :: xAcc, nStk := true :: nAcc } (empMS MS)) := by
              simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
            have hrec := ih rest yStk (c :: xAcc) (true :: nAcc) (by simp at hU; omega)
            have hu : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun pr => (c :: pr.1, pr.2)) := rfl
            rw [hu]
            cases hr : undelimit rest with
            | none =>
              rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, st, ht, hout, hlen, hrun⟩
              refine ⟨t + 1, st, by simp; omega, hout, by simp at hlen ⊢; omega, ?_⟩
              rw [mStepIter_succ p q MS t _ _ hst]; exact hrun
            | some pr =>
              rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, mStepIter_succ p q MS (pr.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
                replicate_true_append_cons]
  exact fun U yStk xAcc nAcc => haux U.length U yStk xAcc nAcc (le_refl _)

private lemma run_parseW1 :
    ∀ (W yStk xStk w1Acc nStk : List Bool),
      match undelimit W with
      | none =>
        ∃ (t : ℕ) (st : MPreStks),
          t ≤ W.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ W.length + yStk.length + xStk.length + w1Acc.length + nStk.length ∧
          mStepIter p q MS t
            (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
              { inp := W, yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk } (empMS MS)) =
          some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st (empMS MS))
      | some (w1, u) =>
        mStepIter p q MS (w1.length + 1)
          (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
            { inp := W, yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.hAdd 0 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { inp := u, yStk := yStk, xStk := xStk, w1Stk := w1.reverse ++ w1Acc, nStk := nStk }
          (empMS MS)) := by
  have haux : ∀ (n : ℕ) (W yStk xStk w1Acc nStk : List Bool), W.length ≤ n →
      match undelimit W with
      | none =>
        ∃ (t : ℕ) (st : MPreStks),
          t ≤ W.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ W.length + yStk.length + xStk.length + w1Acc.length + nStk.length ∧
          mStepIter p q MS t
            (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
              { inp := W, yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk } (empMS MS)) =
          some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st (empMS MS))
      | some (w1, u) =>
        mStepIter p q MS (w1.length + 1)
          (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
            { inp := W, yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.hAdd 0 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { inp := u, yStk := yStk, xStk := xStk, w1Stk := w1.reverse ++ w1Acc, nStk := nStk }
          (empMS MS)) := by
    intro n; induction n with
    | zero =>
      intro W yStk xStk w1Acc nStk hW
      cases W with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk },
          by simp, rfl, by dsimp only [MPreStks.totalLen]; simp, ?_⟩
        refine mStepIter_succ p q MS 0 _ _ ?_
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
      | cons _ _ => simp at hW
    | succ n ih =>
      intro W yStk xStk w1Acc nStk hW
      cases W with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk },
          by simp, rfl, by dsimp only [MPreStks.totalLen]; simp, ?_⟩
        refine mStepIter_succ p q MS 0 _ _ ?_
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
          refine mStepIter_succ p q MS 0 _ _ ?_
          simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, { inp := [], yStk := yStk, xStk := xStk, w1Stk := w1Acc, nStk := nStk },
              by simp, rfl, by dsimp only [MPreStks.totalLen]; simp, ?_⟩
            refine mStepIter_succ p q MS 0 _ _ ?_
            simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
          | cons c rest =>
            have hst : TM2.step (mergeProg p q MS)
                (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
                  { inp := true :: c :: rest, yStk := yStk, xStk := xStk,
                    w1Stk := w1Acc, nStk := nStk } (empMS MS)) =
              some (mkMCfg p q MS (some (.inl .parseW1)) (.inl none)
                { inp := rest, yStk := yStk, xStk := xStk,
                  w1Stk := c :: w1Acc, nStk := nStk } (empMS MS)) := by
              simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
            have hrec := ih rest yStk xStk (c :: w1Acc) nStk (by simp at hW; omega)
            have hu : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun pr => (c :: pr.1, pr.2)) := rfl
            rw [hu]
            cases hr : undelimit rest with
            | none =>
              rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, st, ht, hout, hlen, hrun⟩
              refine ⟨t + 1, st, by simp; omega, hout, by simp at hlen ⊢; omega, ?_⟩
              rw [mStepIter_succ p q MS t _ _ hst]; exact hrun
            | some pr =>
              rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, mStepIter_succ p q MS (pr.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact fun W yStk xStk w1Acc nStk => haux W.length W yStk xStk w1Acc nStk (le_refl _)

private lemma run_hMulMove (c : Fin 3) (j : Fin (md p q)) (st : MPreStks) :
    ∀ (a b : ℕ),
      mStepIter p q MS (a + 1)
        (mkMCfg p q MS (some (.inl (.hMulMove c j))) (.inl none)
          { st with pStk := List.replicate a true, tmp1 := List.replicate b true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulOuter c j))) (.inl none)
        { st with pStk := [], tmp1 := List.replicate (a + b) true } (empMS MS)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl (.hMulMove c j))) (.inl none)
          { st with pStk := List.replicate (a + 1) true, tmp1 := List.replicate b true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulMove c j))) (.inl none)
        { st with pStk := List.replicate a true, tmp1 := List.replicate (b + 1) true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_hMulCopy (c : Fin 3) (j : Fin (md p q)) (st : MPreStks) :
    ∀ (a b e : ℕ),
      mStepIter p q MS (a + 1)
        (mkMCfg p q MS (some (.inl (.hMulCopy c j))) (.inl none)
          { st with
            nStk := List.replicate a true, pStk := List.replicate b true,
            tmp2 := List.replicate e true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulRest c j))) (.inl none)
        { st with
          nStk := [], pStk := List.replicate (a + b) true,
          tmp2 := List.replicate (a + e) true } (empMS MS)) := by
  intro a; induction a with
  | zero =>
    intro b e
    simp only [Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ a ih =>
    intro b e
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl (.hMulCopy c j))) (.inl none)
          { st with
            nStk := List.replicate (a + 1) true, pStk := List.replicate b true,
            tmp2 := List.replicate e true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulCopy c j))) (.inl none)
        { st with
          nStk := List.replicate a true, pStk := List.replicate (b + 1) true,
          tmp2 := List.replicate (e + 1) true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (a + 1) _ _ hst, ih (b + 1) (e + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega, show a + (e + 1) = a + 1 + e by omega]

private lemma run_hMulRest (c : Fin 3) (j : Fin (md p q)) (st : MPreStks) :
    ∀ (a b : ℕ),
      mStepIter p q MS (a + 1)
        (mkMCfg p q MS (some (.inl (.hMulRest c j))) (.inl none)
          { st with nStk := List.replicate b true, tmp2 := List.replicate a true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulOuter c j))) (.inl none)
        { st with nStk := List.replicate (a + b) true, tmp2 := [] } (empMS MS)) := by
  intro a; induction a with
  | zero =>
    intro b
    rw [Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl (.hMulRest c j))) (.inl none)
          { st with nStk := List.replicate b true, tmp2 := List.replicate (a + 1) true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulRest c j))) (.inl none)
        { st with nStk := List.replicate (b + 1) true, tmp2 := List.replicate a true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_hMulOuter (c : Fin 3) (j : Fin (md p q)) (st : MPreStks) (n : ℕ) :
    ∀ (a acc : ℕ),
      mStepIter p q MS (a * (2 * n + 3) + 1)
        (mkMCfg p q MS (some (.inl (.hMulOuter c j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate acc true,
            tmp1 := List.replicate a true, tmp2 := [] } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hAdd c ⟨j.val + 1, by omega⟩))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (a * n + acc) true,
          tmp1 := [], tmp2 := [] } (empMS MS)) := by
  intro a; induction a with
  | zero =>
    intro acc
    simp only [Nat.zero_mul, Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ a ih =>
    intro acc
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl (.hMulOuter c j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate acc true,
            tmp1 := List.replicate (a + 1) true, tmp2 := [] } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hMulCopy c j))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate acc true,
          tmp1 := List.replicate a true, tmp2 := [] } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    have s1 : mStepIter p q MS 1 _ = some _ := mStepIter_succ p q MS 0 _ _ hst
    have s2 := run_hMulCopy p q MS c j { st with tmp1 := List.replicate a true } n acc 0
    simp only [List.replicate_zero, Nat.add_zero] at s2
    have s3 := run_hMulRest p q MS c j
      { st with pStk := List.replicate (n + acc) true, tmp1 := List.replicate a true } n 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    have s4 := ih (n + acc)
    have c1 := mStepIter_trans p q MS s1 s2
    have c2 := mStepIter_trans p q MS c1 s3
    have c3 := mStepIter_trans p q MS c2 s4
    rw [show 1 + (n + 1) + (n + 1) + (a * (2 * n + 3) + 1) = (a + 1) * (2 * n + 3) + 1 by ring,
        show a * n + (n + acc) = (a + 1) * n + acc by ring] at c3
    exact c3

private lemma run_horner_from (c : Fin 3) (st : MPreStks) (n : ℕ) :
    ∀ (rem : ℕ) (j : Fin (md p q + 1)), md p q - j.val = rem →
      ∃ t ≤ (rem + 1) * ((hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3),
        mStepIter p q MS t
          (mkMCfg p q MS (some (.inl (.hAdd c j))) (.inl none)
            { st with
              nStk := List.replicate n true,
              pStk := List.replicate (hornerAcc (hornerPoly p q c) (md p q) n j.val * n) true,
              tmp1 := [], tmp2 := [] } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (hornerRetLab (md p q) c))) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate ((hornerPoly p q c).eval n) true,
            tmp1 := [], tmp2 := [] } (empMS MS)) := by
  intro rem; induction rem with
  | zero =>
    intro j hj
    have hj_eq : j.val = md p q := by omega
    have hnotlt : ¬ j.val < md p q := by omega
    have hpush :
        List.replicate ((hornerPoly p q c).coeff (md p q - j.val)) true ++
        List.replicate (hornerAcc (hornerPoly p q c) (md p q) n j.val * n) true =
        List.replicate ((hornerPoly p q c).eval n) true := by
      rw [← List.replicate_add]
      congr 1
      have hfull := hornerAcc_full (hornerPoly p q c) (md p q) n (hornerPoly_deg_le p q c)
      rw [← hfull]
      have h1 : hornerAcc (hornerPoly p q c) (md p q) n (md p q + 1) =
          hornerAcc (hornerPoly p q c) (md p q) n (j.val + 1) := by rw [hj_eq]
      rw [h1, hornerAcc]; omega
    refine ⟨1, by nlinarith, mStepIter_succ p q MS 0 _ _ ?_⟩
    simp only [TM2.step, mergeProg, mkMCfg, stepAux_pushTruesM, MPreStks.get, MPreStks.set,
      hpush, hnotlt, dite_false, TM2.stepAux]
  | succ rem ih =>
    intro j hj
    have hlt : j.val < md p q := by omega
    set A := hornerAcc (hornerPoly p q c) (md p q) n (j.val + 1)
    have hpush :
        List.replicate ((hornerPoly p q c).coeff (md p q - j.val)) true ++
        List.replicate (hornerAcc (hornerPoly p q c) (md p q) n j.val * n) true =
        List.replicate A true := by
      rw [← List.replicate_add]
      congr 1; simp only [A, hornerAcc]; omega
    have s1 : mStepIter p q MS 1
        (mkMCfg p q MS (some (.inl (.hAdd c j))) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate (hornerAcc (hornerPoly p q c) (md p q) n j.val * n) true,
            tmp1 := [], tmp2 := [] } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.hMulMove c ⟨j.val, hlt⟩))) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate A true, tmp1 := [], tmp2 := [] } (empMS MS)) := by
      refine mStepIter_succ p q MS 0 _ _ ?_
      simp only [TM2.step, mergeProg, mkMCfg, stepAux_pushTruesM, MPreStks.get, MPreStks.set,
        hpush, hlt, dite_true, TM2.stepAux]
    have s2 := run_hMulMove p q MS c ⟨j.val, hlt⟩
      { st with nStk := List.replicate n true, tmp2 := [] } A 0
    simp only [List.replicate_zero, Nat.add_zero] at s2
    have s3 := run_hMulOuter p q MS c ⟨j.val, hlt⟩ st n A 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    obtain ⟨t', ht', s4⟩ := ih ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
    have c1 := mStepIter_trans p q MS s1 s2
    have c2 := mStepIter_trans p q MS c1 s3
    have c3 := mStepIter_trans p q MS c2 s4
    refine ⟨_, ?_, c3⟩
    have hA : A ≤ (hornerPoly p q c).eval (n + 1) :=
      hornerAcc_le_eval_succ (hornerPoly p q c) (md p q) n (j.val + 1)
        (hornerPoly_deg_le p q c) (by omega)
    have hstage : 1 + (A + 1) + (A * (2 * n + 3) + 1) ≤
        (hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3 := by
      have hmul : A * (2 * n + 4) ≤ (hornerPoly p q c).eval (n + 1) * (2 * n + 4) :=
        Nat.mul_le_mul_right _ hA
      nlinarith
    have hmul_add : (rem + 1 + 1) * ((hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3) =
        ((hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3) +
        (rem + 1) * ((hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3) := by ring
    linarith

private lemma run_horner (c : Fin 3) (st : MPreStks) (n : ℕ) :
    ∃ t ≤ (md p q + 1) * ((hornerPoly p q c).eval (n + 1) * (2 * n + 4) + 3),
      mStepIter p q MS t
        (mkMCfg p q MS (some (.inl (.hAdd c ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { st with nStk := List.replicate n true, pStk := [], tmp1 := [], tmp2 := [] }
          (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (hornerRetLab (md p q) c))) (.inl none)
        { st with
          nStk := List.replicate n true,
          pStk := List.replicate ((hornerPoly p q c).eval n) true,
          tmp1 := [], tmp2 := [] } (empMS MS)) := by
  have h := run_horner_from p q MS c st n (md p q) ⟨0, Nat.zero_lt_succ _⟩ (by simp)
  simpa [hornerAcc] using h

private lemma run_cmpW1_le (st : MPreStks) :
    ∀ (w1l acc : List Bool) (pn : ℕ), w1l.length ≤ pn →
      mStepIter p q MS (w1l.length + 1)
        (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
          { st with w1Stk := w1l, pStk := List.replicate pn true, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainP1)) (.inl none)
        { st with
          w1Stk := [], pStk := List.replicate (pn - w1l.length) true,
          tmp1 := w1l.reverse ++ acc } (empMS MS)) := by
  intro w1l; induction w1l with
  | nil =>
    intro acc pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc pn hle
    cases pn with
    | zero => simp at hle
    | succ pn =>
      rw [List.length_cons]
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
            { st with w1Stk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
          { st with w1Stk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc) pn (by simp at hle; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.succ_sub_succ]

private lemma run_cmpW1_gt (st : MPreStks) :
    ∀ (pn : ℕ) (w1l acc : List Bool), pn < w1l.length →
      ∃ st' : MPreStks, st'.out = st.out ∧
        st'.totalLen ≤ ({ st with w1Stk := w1l, pStk := [], tmp1 := acc } : MPreStks).totalLen ∧
        mStepIter p q MS (pn + 1)
          (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
            { st with w1Stk := w1l, pStk := List.replicate pn true, tmp1 := acc } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st' (empMS MS)) := by
  intro pn; induction pn with
  | zero =>
    intro w1l acc hlt
    cases w1l with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨{ st with w1Stk := t, pStk := [], tmp1 := b :: acc }, rfl,
        by dsimp only [MPreStks.totalLen]; simp; omega, mStepIter_succ p q MS 0 _ _ ?_⟩
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ pn ih =>
    intro w1l acc hlt
    cases w1l with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
            { st with w1Stk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpW1)) (.inl none)
          { st with w1Stk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout, hlen, hrun⟩ := ih t (b :: acc) (by simp at hlt; omega)
      refine ⟨st', hout, ?_, ?_⟩
      · dsimp only [MPreStks.totalLen] at hlen ⊢; simp at hlen ⊢; omega
      · rw [mStepIter_succ p q MS (pn + 1) _ _ hst]; exact hrun

private lemma run_drainP1 (st : MPreStks) :
    ∀ (r : ℕ),
      mStepIter p q MS (r + 1)
        (mkMCfg p q MS (some (.inl .drainP1)) (.inl none)
          { st with pStk := List.replicate r true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .restW1)) (.inl none)
        { st with pStk := [] } (empMS MS)) := by
  intro r; induction r with
  | zero =>
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ r ih =>
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .drainP1)) (.inl none)
          { st with pStk := List.replicate (r + 1) true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainP1)) (.inl none)
        { st with pStk := List.replicate r true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (r + 1) _ _ hst]; exact ih

private lemma run_restW1 (st : MPreStks) :
    ∀ (l acc : List Bool),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .restW1)) (.inl none)
          { st with w1Stk := acc, tmp1 := l } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainN0)) (.inl none)
        { st with w1Stk := l.reverse ++ acc, tmp1 := [] } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .restW1)) (.inl none)
          { st with w1Stk := acc, tmp1 := b :: t } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .restW1)) (.inl none)
        { st with w1Stk := b :: acc, tmp1 := t } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainN0 (st : MPreStks) :
    ∀ (r : ℕ),
      mStepIter p q MS (r + 1)
        (mkMCfg p q MS (some (.inl .drainN0)) (.inl none)
          { st with nStk := List.replicate r true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildZW1)) (.inl none)
        { st with nStk := [] } (empMS MS)) := by
  intro r; induction r with
  | zero =>
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ r ih =>
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .drainN0)) (.inl none)
          { st with nStk := List.replicate (r + 1) true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainN0)) (.inl none)
        { st with nStk := List.replicate r true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (r + 1) _ _ hst]; exact ih

private lemma run_buildZW1 (st : MPreStks) :
    ∀ (l zAcc : List Bool) (nAcc : ℕ),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .buildZW1)) (.inl none)
          { st with w1Stk := l, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildZX)) (.inl none)
        { st with
          w1Stk := [], zStk := false :: (l.reverse ++ zAcc),
          nStk := List.replicate (l.length + 1 + nAcc) true } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro zAcc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      Nat.add_comm 1 nAcc]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
      List.replicate_succ]
  | cons b t ih =>
    intro zAcc nAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .buildZW1)) (.inl none)
          { st with w1Stk := b :: t, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildZW1)) (.inl none)
        { st with w1Stk := t, zStk := b :: zAcc, nStk := List.replicate (nAcc + 1) true }
        (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: zAcc) (nAcc + 1)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show t.length + 1 + (nAcc + 1) = t.length + 1 + 1 + nAcc by omega]

private lemma run_buildZX (st : MPreStks) :
    ∀ (l zAcc : List Bool) (nAcc : ℕ),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .buildZX)) (.inl none)
          { st with xStk := l, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hAdd 1 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with
          xStk := [], zStk := l.foldl (fun acc b => true :: b :: acc) zAcc,
          nStk := List.replicate (2 * l.length + nAcc) true } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro zAcc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.foldl_nil, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro zAcc nAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .buildZX)) (.inl none)
          { st with xStk := b :: t, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildZX)) (.inl none)
        { st with
          xStk := t, zStk := true :: b :: zAcc,
          nStk := List.replicate (nAcc + 2) true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (true :: b :: zAcc) (nAcc + 2)]
    simp only [List.foldl_cons]
    rw [show 2 * t.length + (nAcc + 2) = 2 * (t.length + 1) + nAcc by omega]

private lemma run_cmpU_le (st : MPreStks) :
    ∀ (ul acc : List Bool) (pn : ℕ), ul.length ≤ pn →
      mStepIter p q MS (ul.length + 1)
        (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
          { st with inp := ul, uStk := acc, pStk := List.replicate pn true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainP2)) (.inl none)
        { st with
          inp := [], uStk := ul.reverse ++ acc,
          pStk := List.replicate (pn - ul.length) true } (empMS MS)) := by
  intro ul; induction ul with
  | nil =>
    intro acc pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc pn hle
    cases pn with
    | zero => simp at hle
    | succ pn =>
      rw [List.length_cons]
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
            { st with inp := b :: t, uStk := acc, pStk := List.replicate (pn + 1) true }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
          { st with inp := t, uStk := b :: acc, pStk := List.replicate pn true }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc) pn (by simp at hle; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.succ_sub_succ]

private lemma run_cmpU_gt (st : MPreStks) :
    ∀ (pn : ℕ) (ul acc : List Bool), pn < ul.length →
      ∃ st' : MPreStks, st'.out = st.out ∧
        st'.totalLen ≤ ({ st with inp := ul, uStk := acc, pStk := [] } : MPreStks).totalLen ∧
        mStepIter p q MS (pn + 1)
          (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
            { st with inp := ul, uStk := acc, pStk := List.replicate pn true } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.drainAll false 0))) (.inl none) st' (empMS MS)) := by
  intro pn; induction pn with
  | zero =>
    intro ul acc hlt
    cases ul with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨{ st with inp := t, uStk := b :: acc, pStk := [] }, rfl,
        by dsimp only [MPreStks.totalLen]; simp; omega, mStepIter_succ p q MS 0 _ _ ?_⟩
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ pn ih =>
    intro ul acc hlt
    cases ul with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
            { st with inp := b :: t, uStk := acc, pStk := List.replicate (pn + 1) true }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpU)) (.inl none)
          { st with inp := t, uStk := b :: acc, pStk := List.replicate pn true }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout, hlen, hrun⟩ := ih t (b :: acc) (by simp at hlt; omega)
      refine ⟨st', hout, ?_, ?_⟩
      · dsimp only [MPreStks.totalLen] at hlen ⊢; simp at hlen ⊢; omega
      · rw [mStepIter_succ p q MS (pn + 1) _ _ hst]; exact hrun

private lemma run_drainP2 (st : MPreStks) :
    ∀ (r : ℕ),
      mStepIter p q MS (r + 1)
        (mkMCfg p q MS (some (.inl .drainP2)) (.inl none)
          { st with pStk := List.replicate r true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revZBuild)) (.inl none)
        { st with pStk := [] } (empMS MS)) := by
  intro r; induction r with
  | zero =>
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ r ih =>
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .drainP2)) (.inl none)
          { st with pStk := List.replicate (r + 1) true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .drainP2)) (.inl none)
        { st with pStk := List.replicate r true } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (r + 1) _ _ hst]; exact ih

private lemma run_revZBuild (st : MPreStks) :
    ∀ (l acc : List Bool) (nAcc : ℕ),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .revZBuild)) (.inl none)
          { st with zStk := l, nStk := List.replicate nAcc true, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildDU)) (.inl none)
        { st with
          zStk := [], nStk := List.replicate (l.length + 1 + nAcc) true,
          tmp1 := l.reverse ++ acc } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro acc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      Nat.add_comm 1 nAcc]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
      List.replicate_succ]
  | cons b t ih =>
    intro acc nAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .revZBuild)) (.inl none)
          { st with zStk := b :: t, nStk := List.replicate nAcc true, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revZBuild)) (.inl none)
        { st with zStk := t, nStk := List.replicate (nAcc + 1) true, tmp1 := b :: acc }
        (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc) (nAcc + 1)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show t.length + 1 + (nAcc + 1) = t.length + 1 + 1 + nAcc by omega]

private lemma run_buildDU (st : MPreStks) :
    ∀ (l zAcc : List Bool) (nAcc : ℕ),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .buildDU)) (.inl none)
          { st with uStk := l, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildDZ)) (.inl none)
        { st with
          uStk := [], zStk := false :: (l.reverse ++ zAcc),
          nStk := List.replicate (l.length + nAcc) true } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro zAcc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_add]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro zAcc nAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .buildDU)) (.inl none)
          { st with uStk := b :: t, zStk := zAcc, nStk := List.replicate nAcc true } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildDU)) (.inl none)
        { st with uStk := t, zStk := b :: zAcc, nStk := List.replicate (nAcc + 1) true }
        (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
        List.replicate_succ]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: zAcc) (nAcc + 1)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show t.length + (nAcc + 1) = t.length + 1 + nAcc by omega]

private lemma run_buildDZ (st : MPreStks) :
    ∀ (l zAcc : List Bool),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .buildDZ)) (.inl none)
          { st with zStk := zAcc, tmp1 := l } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl (.hAdd 2 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with zStk := l.foldl (fun acc b => true :: b :: acc) zAcc, tmp1 := [] } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro zAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.foldl_nil]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro zAcc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .buildDZ)) (.inl none)
          { st with zStk := zAcc, tmp1 := b :: t } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .buildDZ)) (.inl none)
        { st with zStk := true :: b :: zAcc, tmp1 := t } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (true :: b :: zAcc)]
    simp only [List.foldl_cons]

private lemma run_cmpY_le (st : MPreStks) :
    ∀ (yl acc : List Bool) (pn : ℕ), yl.length ≤ pn →
      mStepIter p q MS (yl.length + 1)
        (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
          { st with yStk := yl, pStk := List.replicate pn true, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .restY)) (.inl none)
        { st with
          yStk := [], pStk := List.replicate (pn - yl.length) true,
          tmp1 := yl.reverse ++ acc } (empMS MS)) := by
  intro yl; induction yl with
  | nil =>
    intro acc pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc pn hle
    cases pn with
    | zero => simp at hle
    | succ pn =>
      rw [List.length_cons]
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
            { st with yStk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
          { st with yStk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc) pn (by simp at hle; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.succ_sub_succ]

private lemma run_cmpY_gt (st : MPreStks) :
    ∀ (pn : ℕ) (yl acc : List Bool), pn < yl.length →
      ∃ st' : MPreStks, st'.out = st.out ∧
        st'.totalLen ≤ ({ st with yStk := yl, pStk := [], tmp1 := acc } : MPreStks).totalLen ∧
        mStepIter p q MS (pn + 1)
          (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
            { st with yStk := yl, pStk := List.replicate pn true, tmp1 := acc } (empMS MS)) =
        some (mkMCfg p q MS (some (.inl (.drainAll true 0))) (.inl none) st' (empMS MS)) := by
  intro pn; induction pn with
  | zero =>
    intro yl acc hlt
    cases yl with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨{ st with yStk := t, pStk := [], tmp1 := b :: acc }, rfl,
        by dsimp only [MPreStks.totalLen]; simp; omega, mStepIter_succ p q MS 0 _ _ ?_⟩
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | succ pn ih =>
    intro yl acc hlt
    cases yl with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (mergeProg p q MS)
          (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
            { st with yStk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMS MS)) =
        some (mkMCfg p q MS (some (.inl .cmpY)) (.inl none)
          { st with yStk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMS MS)) := by
        simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout, hlen, hrun⟩ := ih t (b :: acc) (by simp at hlt; omega)
      refine ⟨st', hout, ?_, ?_⟩
      · dsimp only [MPreStks.totalLen] at hlen ⊢; simp at hlen ⊢; omega
      · rw [mStepIter_succ p q MS (pn + 1) _ _ hst]; exact hrun

private lemma run_restY (st : MPreStks) :
    ∀ (l acc : List Bool),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .restY)) (.inl none)
          { st with yStk := acc, tmp1 := l } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revDZU)) (.inl none)
        { st with yStk := l.reverse ++ acc, tmp1 := [] } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .restY)) (.inl none)
          { st with yStk := acc, tmp1 := b :: t } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .restY)) (.inl none)
        { st with yStk := b :: acc, tmp1 := t } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revDZU (st : MPreStks) :
    ∀ (l acc : List Bool),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .revDZU)) (.inl none)
          { st with zStk := l, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .emitMSY)) (.inl none)
        { st with zStk := [], tmp1 := l.reverse ++ acc } (empMS MS)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .revDZU)) (.inl none)
          { st with zStk := b :: t, tmp1 := acc } (empMS MS)) =
      some (mkMCfg p q MS (some (.inl .revDZU)) (.inl none)
        { st with zStk := t, tmp1 := b :: acc } (empMS MS)) := by
      simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitMSY (st : MPreStks) :
    ∀ (l : List Bool) (acc : List (MS.tm.Γ MS.tm.k₀)),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .emitMSY)) (.inl none)
          { st with yStk := l }
          (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
            (empMS MS) MS.tm.k₀ acc)) =
      some (mkMCfg p q MS (some (.inl .emitMSDZU)) (.inl none)
        { st with yStk := [] }
        (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
          (empMS MS) MS.tm.k₀
          (MS.inputAlphabet.invFun false ::
            (List.map MS.inputAlphabet.invFun (bitEncode l.reverse) ++ acc)))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
      List.map_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inl, update_mkMStk_inl,
      mkMStk_inr, update_mkMStk_inr, MPreStks.get, MPreStks.set, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, Function.update_self, Function.update_idem]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .emitMSY)) (.inl none)
          { st with yStk := b :: t }
          (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
            (empMS MS) MS.tm.k₀ acc)) =
      some (mkMCfg p q MS (some (.inl .emitMSY)) (.inl none)
        { st with yStk := t }
        (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
          (empMS MS) MS.tm.k₀
          (MS.inputAlphabet.invFun true :: MS.inputAlphabet.invFun b ::
            MS.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inl, update_mkMStk_inl,
        mkMStk_inr, update_mkMStk_inr, MPreStks.get, MPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

private lemma run_emitMSDZU (st : MPreStks) :
    ∀ (l : List Bool) (acc : List (MS.tm.Γ MS.tm.k₀)),
      mStepIter p q MS (l.length + 1)
        (mkMCfg p q MS (some (.inl .emitMSDZU)) (.inl none)
          { st with tmp1 := l }
          (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
            (empMS MS) MS.tm.k₀ acc)) =
      some (mkMCfg p q MS (some (.inr MS.tm.main)) (.inr MS.tm.initialState)
        { st with tmp1 := [] }
        (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
          (empMS MS) MS.tm.k₀
          (List.map MS.inputAlphabet.invFun (delimitBitBody l.reverse) ++ acc))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, delimitBitBody,
      List.map_nil, List.nil_append]
    refine mStepIter_succ p q MS 0 _ _ ?_
    simp [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, MPreStks.get, MPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (mergeProg p q MS)
        (mkMCfg p q MS (some (.inl .emitMSDZU)) (.inl none)
          { st with tmp1 := b :: t }
          (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
            (empMS MS) MS.tm.k₀ acc)) =
      some (mkMCfg p q MS (some (.inl .emitMSDZU)) (.inl none)
        { st with tmp1 := t }
        (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
          (empMS MS) MS.tm.k₀
          (MS.inputAlphabet.invFun true :: MS.inputAlphabet.invFun true ::
            MS.inputAlphabet.invFun true :: MS.inputAlphabet.invFun b ::
            MS.inputAlphabet.invFun true :: MS.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inl, update_mkMStk_inl,
        mkMStk_inr, update_mkMStk_inr, MPreStks.get, MPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [mStepIter_succ p q MS (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, delimitBitBody_append, delimitBitBody, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

private noncomputable def mergeTimePoly : Polynomial ℕ :=
  Polynomial.C 30 * Polynomial.X + Polynomial.C 80 +
  Polynomial.C 2 * p.comp (Polynomial.X + Polynomial.C 1) +
  Polynomial.C 2 * q.comp (Polynomial.X + Polynomial.C 1) +
  Polynomial.C 2 * q.comp (Polynomial.X + Polynomial.C 3) +
  Polynomial.C (md p q + 1) *
    (p.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  Polynomial.C (md p q + 1) *
    (q.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  Polynomial.C (md p q + 1) *
    (q.comp (Polynomial.X + Polynomial.C 3) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 8) +
      Polynomial.C 3) +
  MS.time.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 15)

private lemma mergeTimePoly_eval (N : ℕ) :
    (mergeTimePoly p q MS).eval N =
    30 * N + 80 +
    2 * p.eval (N + 1) +
    2 * q.eval (N + 1) +
    2 * q.eval (N + 3) +
    (md p q + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
    (md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) +
    (md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3) +
    MS.time.eval (4 * N + 15) := by
  simp only [mergeTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]

private lemma merge_exists_steps (uy : List Bool × List Bool) :
    ∃ t ≤ (mergeTimePoly p q MS).eval (bitEncode uy).length,
      mStepIter p q MS t
        (initList (mergeTM p q MS) (List.map (Equiv.refl Bool).invFun (bitEncode uy))) =
      some (haltList (mergeTM p q MS)
        (List.map (Equiv.refl Bool).invFun [mergeSpec p q S uy])) := by
  rcases uy with ⟨U, y⟩
  set N := (bitEncode (U, y)).length
  have hN : N = 6 * U.length + 1 + 3 * y.length := bitEncode_pair_len U y
  have hU_le : U.length ≤ N := by omega
  have hy_le : y.length ≤ N := by omega
  have hMT : (mergeTimePoly p q MS).eval N =
      30 * N + 80 +
      2 * p.eval (N + 1) +
      2 * q.eval (N + 1) +
      2 * q.eval (N + 3) +
      (md p q + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
      (md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) +
      (md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3) +
      MS.time.eval (4 * N + 15) := mergeTimePoly_eval p q MS N
  have hinit : initList (mergeTM p q MS) (List.map (Equiv.refl Bool).invFun (bitEncode (U, y))) =
      mkMCfg p q MS (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode U) ++ bitEncode y } (empMS MS) := by
    dsimp only [initList, mkMCfg, mergeTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkMStk, MPreStks.get, bitEncode_pair]
    · simp [mkMStk, empMS]
  have s0a := run_decodeU p q MS U y []
  simp only [List.append_nil] at s0a
  have s0b := run_decodeY p q MS y U.reverse []
  simp only [List.append_nil] at s0b
  have s0c := run_revU p q MS U.reverse [] y.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0c
  have c0 := mStepIter_trans p q MS (mStepIter_trans p q MS s0a s0b) s0c
  have hpx := run_parseX p q MS U y.reverse [] []
  simp only [List.length_nil, add_zero, List.append_nil] at hpx
  dsimp only [mergeSpec]
  cases hU_und : undelimit U with
  | none =>
    rw [hU_und] at hpx; dsimp only at hpx ⊢
    rcases hpx with ⟨tpx, stF, htpx, houtF, hlenF, hrunPx⟩
    have sDrain := run_drainAll p q MS false stF houtF
    have cF := mStepIter_trans p q MS (mStepIter_trans p q MS c0 hrunPx) sDrain
    rw [← hinit] at cF
    refine ⟨_, ?_, cF⟩
    rw [List.length_reverse] at hlenF
    rw [hMT]; linarith [Nat.zero_le (2 * p.eval (N + 1)), Nat.zero_le (2 * q.eval (N + 1)),
      Nat.zero_le (2 * q.eval (N + 3)),
      Nat.zero_le ((md p q + 1) * (p.eval (N + 1) * (2 * N + 4) + 3)),
      Nat.zero_le ((md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3)),
      Nat.zero_le ((md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3)),
      Nat.zero_le (MS.time.eval (4 * N + 15))]
  | some prU =>
    rcases prU with ⟨x, W⟩
    rw [hU_und] at hpx; dsimp only at hpx ⊢
    have hxW := undelimit_length_le U x W hU_und
    have c1 := mStepIter_trans p q MS c0 hpx
    have hpw := run_parseW1 p q MS W y.reverse x.reverse [] (List.replicate x.length true)
    simp only [List.length_nil, add_zero, List.append_nil] at hpw
    cases hW_und : undelimit W with
    | none =>
      rw [hW_und] at hpw; dsimp only at hpw ⊢
      rcases hpw with ⟨tpw, stF, htpw, houtF, hlenF, hrunPw⟩
      have sDrain := run_drainAll p q MS false stF houtF
      have cF := mStepIter_trans p q MS (mStepIter_trans p q MS c1 hrunPw) sDrain
      rw [← hinit] at cF
      refine ⟨_, ?_, cF⟩
      simp only [List.length_reverse, List.length_replicate] at hlenF
      rw [hMT]; linarith [Nat.zero_le (2 * p.eval (N + 1)), Nat.zero_le (2 * q.eval (N + 1)),
        Nat.zero_le (2 * q.eval (N + 3)),
        Nat.zero_le ((md p q + 1) * (p.eval (N + 1) * (2 * N + 4) + 3)),
        Nat.zero_le ((md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3)),
        Nat.zero_le ((md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3)),
        Nat.zero_le (MS.time.eval (4 * N + 15))]
    | some prW =>
      rcases prW with ⟨w1, u⟩
      rw [hW_und] at hpw; dsimp only at hpw ⊢
      have hw1u := undelimit_length_le W w1 u hW_und
      have c2 := mStepIter_trans p q MS c1 hpw
      -- Horner call 0: `p.eval |x|`
      obtain ⟨tH0, htH0, sH0⟩ := run_horner p q MS ⟨0, by omega⟩
        { inp := u, yStk := y.reverse, xStk := x.reverse, w1Stk := w1.reverse } x.length
      simp only [hornerPoly, hornerRetLab] at htH0 sH0
      have htH0_le : tH0 ≤ (md p q + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
        have hp1 : p.eval (x.length + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
        have hmul : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
          Nat.mul_le_mul hp1 (by omega)
        exact htH0.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
      have hp_le : p.eval x.length ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
      have c3 := mStepIter_trans p q MS c2 sH0
      by_cases hw1_ok : w1.length ≤ p.eval x.length
      · -- `|w1| ≤ p.eval |x|`
        have sCmp1 := run_cmpW1_le p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse, nStk := List.replicate x.length true }
          w1.reverse [] (p.eval x.length) (by simpa using hw1_ok)
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sCmp1
        have sDP1 := run_drainP1 p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse,
            nStk := List.replicate x.length true, tmp1 := w1 }
          (p.eval x.length - w1.length)
        have sRW1 := run_restW1 p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse, nStk := List.replicate x.length true }
          w1 []
        simp only [List.append_nil] at sRW1
        have sDN0 := run_drainN0 p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse, w1Stk := w1.reverse } x.length
        have sBZW1 := run_buildZW1 p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse } w1.reverse [] 0
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil, Nat.add_zero,
          List.replicate_zero] at sBZW1
        have sBZX := run_buildZX p q MS
          { inp := u, yStk := y.reverse } x.reverse (false :: w1) (w1.length + 1)
        simp only [List.length_reverse, delimit_eq_foldl_reverse] at sBZX
        set z := delimit x ++ w1
        have hz_len : z.length = 2 * x.length + (w1.length + 1) := by
          simp only [z, List.length_append, length_delimit]; omega
        have hz_le : z.length ≤ N := by omega
        rw [← hz_len] at sBZX
        have c4 := mStepIter_trans p q MS
          (mStepIter_trans p q MS (mStepIter_trans p q MS c3 sCmp1) sDP1)
          (mStepIter_trans p q MS sRW1
            (mStepIter_trans p q MS sDN0 (mStepIter_trans p q MS sBZW1 sBZX)))
        -- Horner call 1: `q.eval |z|`
        obtain ⟨tH1, htH1, sH1⟩ := run_horner p q MS ⟨1, by omega⟩
          { inp := u, yStk := y.reverse, zStk := z } z.length
        simp only [hornerPoly, hornerRetLab] at htH1 sH1
        have htH1_le : tH1 ≤ (md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3) := by
          have hq1 : q.eval (z.length + 1) ≤ q.eval (N + 1) := eval_mono_nat q (by omega)
          have hmul : q.eval (z.length + 1) * (2 * z.length + 4) ≤ q.eval (N + 1) * (2 * N + 4) :=
            Nat.mul_le_mul hq1 (by omega)
          exact htH1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
        have hq1_le : q.eval z.length ≤ q.eval (N + 1) := eval_mono_nat q (by omega)
        have c5 := mStepIter_trans p q MS c4 sH1
        by_cases hu_ok : u.length ≤ q.eval z.length
        · -- `|u| ≤ q.eval |z|`
          have sCmpU := run_cmpU_le p q MS
            { yStk := y.reverse, zStk := z, nStk := List.replicate z.length true }
            u [] (q.eval z.length) hu_ok
          simp only [List.append_nil] at sCmpU
          have sDP2 := run_drainP2 p q MS
            { yStk := y.reverse, uStk := u.reverse, zStk := z,
              nStk := List.replicate z.length true }
            (q.eval z.length - u.length)
          have sRZB := run_revZBuild p q MS
            { yStk := y.reverse, uStk := u.reverse } z [] z.length
          simp only [List.append_nil] at sRZB
          have sBDU := run_buildDU p q MS
            { yStk := y.reverse, tmp1 := z.reverse } u.reverse [] (z.length + 1 + z.length)
          simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sBDU
          set dzu := delimit z ++ u
          have hdzu_len : dzu.length = u.length + (z.length + 1 + z.length) := by
            simp only [dzu, List.length_append, length_delimit]; omega
          have hdzu_le : dzu.length ≤ N + 2 := by omega
          rw [← hdzu_len] at sBDU
          have sBDZ := run_buildDZ p q MS
            { yStk := y.reverse, nStk := List.replicate dzu.length true } z.reverse (false :: u)
          simp only [List.length_reverse, delimit_eq_foldl_reverse] at sBDZ
          have c6 := mStepIter_trans p q MS
            (mStepIter_trans p q MS (mStepIter_trans p q MS c5 sCmpU) sDP2)
            (mStepIter_trans p q MS sRZB (mStepIter_trans p q MS sBDU sBDZ))
          -- Horner call 2: `q.eval |dzu|`
          obtain ⟨tH2, htH2, sH2⟩ := run_horner p q MS ⟨2, by omega⟩
            { yStk := y.reverse, zStk := dzu } dzu.length
          simp only [hornerPoly, hornerRetLab] at htH2 sH2
          have htH2_le : tH2 ≤ (md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3) := by
            have hq2 : q.eval (dzu.length + 1) ≤ q.eval (N + 3) := eval_mono_nat q (by omega)
            have hmul : q.eval (dzu.length + 1) * (2 * dzu.length + 4) ≤
                q.eval (N + 3) * (2 * N + 8) := Nat.mul_le_mul hq2 (by omega)
            exact htH2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
          have hq2_le : q.eval dzu.length ≤ q.eval (N + 3) := eval_mono_nat q (by omega)
          have c7 := mStepIter_trans p q MS c6 sH2
          by_cases hy_ok : y.length ≤ q.eval dzu.length
          · -- `|y| ≤ q.eval |dzu|`: emit `bitEncode (dzu, y)`, run `MS`, drain, output `S (dzu, y)`
            have hspec : (decide (w1.length ≤ p.eval x.length) &&
                decide (u.length ≤ q.eval z.length) &&
                if y.length ≤ q.eval dzu.length then S (dzu, y) else true) = S (dzu, y) := by
              simp [hw1_ok, hu_ok, hy_ok]
            rw [hspec]
            have sCmpY := run_cmpY_le p q MS
              { zStk := dzu, nStk := List.replicate dzu.length true }
              y.reverse [] (q.eval dzu.length) (by simpa using hy_ok)
            simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sCmpY
            set remP := q.eval dzu.length - y.length
            have sRestY := run_restY p q MS
              { zStk := dzu, nStk := List.replicate dzu.length true,
                pStk := List.replicate remP true } y []
            simp only [List.append_nil] at sRestY
            have sRevDZU := run_revDZU p q MS
              { yStk := y.reverse, nStk := List.replicate dzu.length true,
                pStk := List.replicate remP true } dzu []
            simp only [List.append_nil] at sRevDZU
            set stHold : MPreStks :=
              { nStk := List.replicate dzu.length true, pStk := List.replicate remP true }
            have hempK0 : (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                (empMS MS) MS.tm.k₀ []) = empMS MS := by
              funext k; dsimp only [Function.update, empMS]; split_ifs with h
              · subst h; rfl
              · rfl
            have sEmitY := run_emitMSY p q MS { stHold with tmp1 := dzu.reverse } y.reverse []
            simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sEmitY
            rw [hempK0] at sEmitY
            have sEmitDZU := run_emitMSDZU p q MS stHold dzu.reverse
              (MS.inputAlphabet.invFun false :: List.map MS.inputAlphabet.invFun (bitEncode y))
            simp only [List.length_reverse, List.reverse_reverse] at sEmitDZU
            have hBitEq :
                List.map MS.inputAlphabet.invFun (delimitBitBody dzu) ++
                  MS.inputAlphabet.invFun false :: List.map MS.inputAlphabet.invFun (bitEncode y) =
                List.map MS.inputAlphabet.invFun (bitEncode (dzu, y)) := by
              simp only [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc,
                List.map_append, List.map_cons, List.singleton_append]
            rw [hBitEq] at sEmitDZU
            have hms := MS.outputsFun (dzu, y)
            have hms_init :
                mkMCfg p q MS (some (.inr MS.tm.main)) (.inr MS.tm.initialState) stHold
                  (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                    (empMS MS) MS.tm.k₀ (List.map MS.inputAlphabet.invFun (bitEncode (dzu, y)))) =
                liftMSCfg p q MS stHold
                  (initList MS.tm (List.map MS.inputAlphabet.invFun (bitEncode (dzu, y)))) := by
              dsimp only [liftMSCfg, initList, mkMCfg]
              congr 1; funext j; rcases j with j | j
              · rfl
              · dsimp only [mkMStk, Function.update, empMS]; split_ifs with h
                · subst h; rfl
                · rfl
            have hms_halt :
                liftMSCfg p q MS stHold
                  (haltList MS.tm (List.map MS.outputAlphabet.invFun (bitEncode (S (dzu, y))))) =
                mkMCfg p q MS (some (.inl .afterMS)) (.inl none) stHold
                  (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                    (empMS MS) MS.tm.k₁ [MS.outputAlphabet.invFun (S (dzu, y))]) := by
              dsimp only [liftMSCfg, haltList, mkMCfg, bitEncode_bool, List.map_cons, List.map_nil]
              congr 1; funext j; rcases j with j | j
              · rfl
              · dsimp only [mkMStk, Function.update, empMS]; split_ifs with h
                · subst h; rfl
                · rfl
            have sMS := run_MS_iter p q MS stHold hms.steps _ _ hms.evals_in_steps
            dsimp only [bitEncode] at hms_init hms_halt
            rw [← hms_init, hms_halt] at sMS
            have hAfterStep : ∀ b : Bool, TM2.step (mergeProg p q MS)
                (mkMCfg p q MS (some (.inl .afterMS)) (.inl none) stHold
                  (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                    (empMS MS) MS.tm.k₁ [MS.outputAlphabet.invFun b])) =
              some (mkMCfg p q MS (some (.inl (.drainAll b 0))) (.inl none)
                stHold (empMS MS)) := by
              intro b
              have hclear :
                  (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                    (@Function.update MS.tm.K (fun k => List (MS.tm.Γ k)) MS.tm.kDecidableEq
                      (empMS MS) MS.tm.k₁ [MS.outputAlphabet.invFun b])
                    MS.tm.k₁ []) = empMS MS := by
                funext k; dsimp only [Function.update, empMS]; split_ifs with h
                · subst h; rfl
                · rfl
              have hinv : MS.outputAlphabet.toFun (MS.outputAlphabet.invFun b) = b :=
                MS.outputAlphabet.right_inv b
              cases b
              · simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inr,
                  Function.update_self, List.head?_cons, Option.map_some, update_mkMStk_inr,
                  List.tail_cons, Option.getD_some, hinv, cond_false, hclear]
              · simp only [TM2.step, mergeProg, TM2.stepAux, mkMCfg, mOpt, mkMStk_inr,
                  Function.update_self, List.head?_cons, Option.map_some, update_mkMStk_inr,
                  List.tail_cons, Option.getD_some, hinv, cond_true, hclear]
            have sAfter : mStepIter p q MS 1 _ = some _ :=
              mStepIter_succ p q MS 0 _ _ (hAfterStep (S (dzu, y)))
            have sDrain := run_drainAll p q MS (S (dzu, y)) stHold rfl
            have c8 := mStepIter_trans p q MS
              (mStepIter_trans p q MS c7 sCmpY)
              (mStepIter_trans p q MS sRestY (mStepIter_trans p q MS sRevDZU sEmitY))
            have c9 := mStepIter_trans p q MS
              (mStepIter_trans p q MS c8 sEmitDZU)
              (mStepIter_trans p q MS sMS (mStepIter_trans p q MS sAfter sDrain))
            rw [← hinit] at c9
            refine ⟨_, ?_, c9⟩
            have hms_le : hms.steps ≤ MS.time.eval (4 * N + 15) := by
              have h0 := hms.steps_le_m
              have hlen_dzu : (bitEncode (dzu, y)).length ≤ 4 * N + 15 := by
                have := bitEncode_pair_len dzu y
                omega
              dsimp only [bitEncode] at hlen_dzu ⊢
              exact h0.trans (eval_mono_nat MS.time hlen_dzu)
            have hHoldLen : stHold.totalLen ≤ dzu.length + q.eval dzu.length := by
              dsimp only [stHold, MPreStks.totalLen, remP]
              simp only [List.length_nil, List.length_replicate]; omega
            have hremP1 : p.eval x.length - w1.length ≤ p.eval x.length := Nat.sub_le _ _
            have hremQ1 : q.eval z.length - u.length ≤ q.eval z.length := Nat.sub_le _ _
            rw [hMT]; linarith
          · -- `|y| > q.eval |dzu|`: accept vacuously (`true`)
            have hspec : (decide (w1.length ≤ p.eval x.length) &&
                decide (u.length ≤ q.eval z.length) &&
                if y.length ≤ q.eval dzu.length then S (dzu, y) else true) = true := by
              simp [hw1_ok, hu_ok, hy_ok]
            rw [hspec]
            obtain ⟨stF, houtF, hlenF, sCmpY⟩ := run_cmpY_gt p q MS
              { zStk := dzu, nStk := List.replicate dzu.length true }
              (q.eval dzu.length) y.reverse [] (by simp; omega)
            have sDrain := run_drainAll p q MS true stF houtF
            have cF := mStepIter_trans p q MS (mStepIter_trans p q MS c7 sCmpY) sDrain
            rw [← hinit] at cF
            refine ⟨_, ?_, cF⟩
            have hstF : stF.totalLen ≤ y.length + dzu.length + dzu.length := by
              dsimp only [MPreStks.totalLen] at hlenF ⊢
              simp only [List.length_nil, List.length_reverse, List.length_replicate] at hlenF
              omega
            have hremP1 : p.eval x.length - w1.length ≤ p.eval x.length := Nat.sub_le _ _
            have hremQ1 : q.eval z.length - u.length ≤ q.eval z.length := Nat.sub_le _ _
            rw [hMT]; linarith [Nat.zero_le (MS.time.eval (4 * N + 15))]
        · -- `|u| > q.eval |z|`: reject (`false`)
          have hspec : (decide (w1.length ≤ p.eval x.length) &&
              decide (u.length ≤ q.eval z.length) &&
              if y.length ≤ q.eval (delimit z ++ u).length then S (delimit z ++ u, y) else true) =
              false := by simp [hw1_ok, hu_ok]
          rw [hspec]
          obtain ⟨stF, houtF, hlenF, sCmpU⟩ := run_cmpU_gt p q MS
            { yStk := y.reverse, zStk := z, nStk := List.replicate z.length true }
            (q.eval z.length) u [] (by omega)
          have sDrain := run_drainAll p q MS false stF houtF
          have cF := mStepIter_trans p q MS (mStepIter_trans p q MS c5 sCmpU) sDrain
          rw [← hinit] at cF
          refine ⟨_, ?_, cF⟩
          have hstF : stF.totalLen ≤ u.length + y.length + z.length + z.length := by
            dsimp only [MPreStks.totalLen] at hlenF ⊢
            simp only [List.length_nil, List.length_reverse, List.length_replicate] at hlenF
            omega
          have hremP1 : p.eval x.length - w1.length ≤ p.eval x.length := Nat.sub_le _ _
          rw [hMT]; linarith [Nat.zero_le (2 * q.eval (N + 3)),
            Nat.zero_le ((md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3)),
            Nat.zero_le (MS.time.eval (4 * N + 15))]
      · -- `|w1| > p.eval |x|`: reject (`false`)
        have hspec : (decide (w1.length ≤ p.eval x.length) &&
            decide (u.length ≤ q.eval (delimit x ++ w1).length) &&
            if y.length ≤ q.eval (delimit (delimit x ++ w1) ++ u).length then
              S (delimit (delimit x ++ w1) ++ u, y) else true) = false := by simp [hw1_ok]
        rw [hspec]
        obtain ⟨stF, houtF, hlenF, sCmp1⟩ := run_cmpW1_gt p q MS
          { inp := u, yStk := y.reverse, xStk := x.reverse, nStk := List.replicate x.length true }
          (p.eval x.length) w1.reverse [] (by simp; omega)
        have sDrain := run_drainAll p q MS false stF houtF
        have cF := mStepIter_trans p q MS (mStepIter_trans p q MS c3 sCmp1) sDrain
        rw [← hinit] at cF
        refine ⟨_, ?_, cF⟩
        have hstF : stF.totalLen ≤ u.length + y.length + x.length + w1.length + x.length := by
          dsimp only [MPreStks.totalLen] at hlenF ⊢
          simp only [List.length_nil, List.length_reverse, List.length_replicate] at hlenF
          omega
        rw [hMT]; linarith [Nat.zero_le (2 * q.eval (N + 1)), Nat.zero_le (2 * q.eval (N + 3)),
          Nat.zero_le ((md p q + 1) * (q.eval (N + 1) * (2 * N + 4) + 3)),
          Nat.zero_le ((md p q + 1) * (q.eval (N + 3) * (2 * N + 8) + 3)),
          Nat.zero_le (MS.time.eval (4 * N + 15))]

private noncomputable def mergeComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (mergeSpec p q S) where
  tm := mergeTM p q MS
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := mergeTimePoly p q MS
  outputsFun uy :=
    { steps := (merge_exists_steps p q MS uy).choose
      evals_in_steps := (merge_exists_steps p q MS uy).choose_spec.2
      steps_le_m := (merge_exists_steps p q MS uy).choose_spec.1 }

end MergeMachine

end OMA.PneNPR13H1R1H3R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1.H2 := by
  intro p q S ⟨MS⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H3R1H2.mergeComputable p q MS⟩
