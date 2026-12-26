import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H1`

We prove that for every polynomial-time function `f : List Bool → List Bool`, the composed
function `fun x => f (repOut x)` is computable in polynomial time (`IsPolyTime`), where `repOut`
parses a 1-output unary-encoded NAND circuit `(n, (gs, o))` with `n ≥ 1` and replicates its
output wire `n` times to produce `(n, (gs, replicate n o))` (returning `[]` on malformed or
`n = 0` inputs).

Our `TM2` machine decodes `bitEncode x`, streams `n`, `g`, the `g` gates, and `o` onto working
stacks, emits `bitEncode (repOut x)` in reverse directly onto `Mf.tm.k₀`, runs the lifted
machine `Mf.tm` with output stack `.inr Mf.tm.k₁`, drains all 7 working stacks, and halts.
-/

namespace OMA.PneNPR18H4R2H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def rUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def rGates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (a, bs) ← rUnary bs; let (b, bs) ← rUnary bs; let (gs, bs) ← prev bs
      some ((a, b) :: gs, bs))

private def rCirc1 (bs : List Bool) : Option ((List (ℕ × ℕ) × ℕ) × List Bool) := do
  let (g, bs) ← rUnary bs; let (gs, bs) ← rGates g bs; let (o, bs) ← rUnary bs
  some ((gs, o), bs)

private def rEncUnary (k : ℕ) : List Bool := List.replicate k true ++ [false]
private def rEncNats (ns : List ℕ) : List Bool := ns.flatMap rEncUnary
private def rEncGates (gs : List (ℕ × ℕ)) : List Bool :=
  gs.flatMap (fun p => rEncUnary p.1 ++ rEncUnary p.2)

private def repOut (x : List Bool) : List Bool :=
  match do let (n, bs) ← rUnary x; let (c, _) ← rCirc1 bs; some (n, c) with
  | none => []
  | some (n, (gs, o)) =>
    if n = 0 then []
    else rEncUnary n ++ rEncUnary gs.length ++ rEncGates gs ++ rEncNats (List.replicate n o)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma rUnary_len : ∀ bs k rest, rUnary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      change some (0, r) = some (k, rest) at h
      cases h; simp only [List.length_cons]; omega
    | true =>
      change (rUnary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) at h
      cases hr : rUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hk := ih p.1 p.2 hr
        simp only [List.length_cons]; omega

private lemma rGates_len : ∀ g bs gs rest, rGates g bs = some (gs, rest) →
    gs.length = g ∧ (rEncGates gs).length + rest.length = bs.length := by
  intro g; induction g with
  | zero =>
    intro bs gs rest h
    change some ([], bs) = some (gs, rest) at h
    cases h; simp [rEncGates]
  | succ g ih =>
    intro bs gs rest h
    change (do let (a, bs1) ← rUnary bs; let (b, bs2) ← rUnary bs1; let (gs1, bs3) ← rGates g bs2
               some ((a, b) :: gs1, bs3)) = some (gs, rest) at h
    cases h1 : rUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : rUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : rGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h
          have hl1 := rUnary_len bs p1.1 p1.2 h1
          have hl2 := rUnary_len p1.2 p2.1 p2.2 h2
          obtain ⟨hgl, hbl⟩ := ih p2.2 p3.1 p3.2 h3
          refine ⟨by simp [hgl], ?_⟩
          simp only [rEncGates, List.flatMap_cons, rEncUnary, List.length_append,
            List.length_replicate, List.length_cons, List.length_nil] at hbl ⊢
          omega

private lemma rEncUnary_append_rev (a : ℕ) :
    (rEncUnary a).reverse = false :: List.replicate a true := by
  simp [rEncUnary, List.reverse_append, List.reverse_replicate]

private lemma rEncNats_replicate_succ_right (k o : ℕ) :
    rEncNats (List.replicate k o) ++ rEncUnary o = rEncNats (List.replicate (k + 1) o) := by
  induction k with
  | zero => simp [rEncNats]
  | succ k ih =>
    simp only [List.replicate_succ, rEncNats, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [ih]

private lemma rEncNats_replicate_len (k o : ℕ) :
    (rEncNats (List.replicate k o)).length = k * (o + 1) := by
  induction k with
  | zero => simp [rEncNats]
  | succ k ih =>
    simp only [List.replicate_succ, rEncNats, List.flatMap_cons, rEncUnary, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]; ring

private inductive RPK
  | inp | nStk | gStk | oStk | cntStk | gatesStk | tmp1
  deriving DecidableEq

private instance : Fintype RPK :=
  Fintype.ofEquiv (Fin 7)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .nStk | 2 => .gStk | 3 => .oStk
        | 4 => .cntStk | 5 => .gatesStk | _ => .tmp1
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .nStk => ⟨1, by decide⟩ | .gStk => ⟨2, by decide⟩
        | .oStk => ⟨3, by decide⟩ | .cntStk => ⟨4, by decide⟩ | .gatesStk => ⟨5, by decide⟩
        | .tmp1 => ⟨6, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure RPreStks where
  inp      : List Bool := []
  nStk     : List Bool := []
  gStk     : List Bool := []
  oStk     : List Bool := []
  cntStk   : List Bool := []
  gatesStk : List Bool := []
  tmp1     : List Bool := []

private def RPreStks.get (st : RPreStks) : RPK → List Bool
  | .inp => st.inp | .nStk => st.nStk | .gStk => st.gStk | .oStk => st.oStk
  | .cntStk => st.cntStk | .gatesStk => st.gatesStk | .tmp1 => st.tmp1

private def RPreStks.set (st : RPreStks) (k : RPK) (v : List Bool) : RPreStks :=
  match k with
  | .inp => { st with inp := v } | .nStk => { st with nStk := v }
  | .gStk => { st with gStk := v } | .oStk => { st with oStk := v }
  | .cntStk => { st with cntStk := v } | .gatesStk => { st with gatesStk := v }
  | .tmp1 => { st with tmp1 := v }

@[simp] private lemma RPreStks.get_set_self (st : RPreStks) (k : RPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma RPreStks.get_set_ne (st : RPreStks) {k₁ k₂ : RPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma RPreStks.set_set_self (st : RPreStks) (k : RPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma RPreStks.set_get_self (st : RPreStks) (k : RPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def RPreStks.totalLen (st : RPreStks) : ℕ :=
  st.inp.length + st.nStk.length + st.gStk.length + st.oStk.length +
  st.cntStk.length + st.gatesStk.length + st.tmp1.length

private def rpkOfFin : Fin 7 → RPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .nStk | ⟨2, _⟩ => .gStk | ⟨3, _⟩ => .oStk
  | ⟨4, _⟩ => .cntStk | ⟨5, _⟩ => .gatesStk | ⟨6, _⟩ => .tmp1

private inductive RLab
  | decodeX | revX | parseN | parseG | parseGates | copyGateNat | parseO
  | emitOutLoop | emitOutO | restO
  | emitGates | emitG | emitN
  | drainAll (idx : Fin 7)
  deriving DecidableEq

private def rLabEquiv : RLab ≃ Fin 13 ⊕ Fin 7 where
  toFun
    | .decodeX => .inl 0 | .revX => .inl 1 | .parseN => .inl 2 | .parseG => .inl 3
    | .parseGates => .inl 4 | .copyGateNat => .inl 5 | .parseO => .inl 6
    | .emitOutLoop => .inl 7 | .emitOutO => .inl 8 | .restO => .inl 9
    | .emitGates => .inl 10 | .emitG => .inl 11 | .emitN => .inl 12
    | .drainAll i => .inr i
  invFun
    | .inl i => match i.val with
      | 0 => .decodeX | 1 => .revX | 2 => .parseN | 3 => .parseG
      | 4 => .parseGates | 5 => .copyGateNat | 6 => .parseO
      | 7 => .emitOutLoop | 8 => .emitOutO | 9 => .restO
      | 10 => .emitGates | 11 => .emitG | _ => .emitN
    | .inr i => .drainAll i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | i)
    · fin_cases a <;> rfl
    · rfl

private instance : Fintype RLab := Fintype.ofEquiv _ rLabEquiv.symm
private instance : Inhabited RLab := ⟨.decodeX⟩

section RepOutMachine

variable {f : List Bool → List Bool}
variable (Mf : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq Mf.tm.K := Mf.tm.kDecidableEq
local instance : Fintype Mf.tm.K := Mf.tm.kFin
local instance : Fintype Mf.tm.Λ := Mf.tm.ΛFin
local instance : Fintype Mf.tm.σ := Mf.tm.σFin
local instance : Fintype (Mf.tm.Γ Mf.tm.k₀) := Mf.tm.Γk₀Fin

private abbrev RK := RPK ⊕ Mf.tm.K
private abbrev RΓ : RK Mf → Type
  | .inl _ => Bool
  | .inr k => Mf.tm.Γ k
private abbrev RΛ := RLab ⊕ Mf.tm.Λ
private abbrev Rσ := Option Bool ⊕ Mf.tm.σ

private def rOpt : Rσ Mf → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMfStmt :
    TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ → TM2.Stmt (RΓ Mf) (RΛ Mf) (Rσ Mf)
  | .push k g q =>
      .push (.inr k)
        (fun v => match v with | .inr s => g s | _ => g Mf.tm.initialState)
        (liftMfStmt q)
  | .peek k g q =>
      .peek (.inr k)
        (fun v o => match v with | .inr s => .inr (g s o) | _ => v)
        (liftMfStmt q)
  | .pop k g q =>
      .pop (.inr k)
        (fun v o => match v with | .inr s => .inr (g s o) | _ => v)
        (liftMfStmt q)
  | .load g q =>
      .load (fun v => match v with | .inr s => .inr (g s) | _ => v)
        (liftMfStmt q)
  | .branch g q₁ q₂ =>
      .branch (fun v => match v with | .inr s => g s | _ => false)
        (liftMfStmt q₁) (liftMfStmt q₂)
  | .goto g =>
      .goto (fun v => match v with | .inr s => .inr (g s) | _ => .inr Mf.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl (.drainAll ⟨0, by decide⟩))

private def emitBitMf (b : Bool) (q : TM2.Stmt (RΓ Mf) (RΛ Mf) (Rσ Mf)) :
    TM2.Stmt (RΓ Mf) (RΛ Mf) (Rσ Mf) :=
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun b) <|
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) q

open Turing.TM2.Stmt in
private noncomputable def repOutProg : RΛ Mf → TM2.Stmt (RΓ Mf) (RΛ Mf) (Rσ Mf)
  | .inr l => liftMfStmt Mf (Mf.tm.m l)
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (rOpt Mf v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (load (fun _ => .inl none) (goto fun _ => .inl .revX))
  | .inl .revX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (push (.inl .inp) (fun v => (rOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revX))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseN))
  | .inl .parseN =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (branch (fun v => (rOpt Mf v).getD false)
        (push (.inl .nStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseN))
        (peek (.inl .nStk) (fun _ o => .inl o) <|
         branch (fun v => (rOpt Mf v).isSome)
           (load (fun _ => .inl none) (goto fun _ => .inl .parseG))
           (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .parseG =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (branch (fun v => (rOpt Mf v).getD false)
        (push (.inl .gStk) (fun _ => true) <|
         push (.inl .cntStk) (fun _ => true) <|
         push (.inl .cntStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseG))
        (load (fun _ => .inl none) (goto fun _ => .inl .parseGates)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .parseGates =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .copyGateNat))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseO))
  | .inl .copyGateNat =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (branch (fun v => (rOpt Mf v).getD false)
        (push (.inl .gatesStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .copyGateNat))
        (push (.inl .gatesStk) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseGates)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .parseO =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (branch (fun v => (rOpt Mf v).getD false)
        (push (.inl .oStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseO))
        (load (fun _ => .inl none) (goto fun _ => .inl .emitOutLoop)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .emitOutLoop =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (push (.inl .cntStk) (fun _ => true) <|
       emitBitMf Mf false <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOutO))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitGates))
  | .inl .emitOutO =>
    pop (.inl .oStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOutO))
      (load (fun _ => .inl none) (goto fun _ => .inl .restO))
  | .inl .restO =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (push (.inl .oStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restO))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOutLoop))
  | .inl .emitGates =>
    pop (.inl .gatesStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
       push (.inr Mf.tm.k₀) (fun v => Mf.inputAlphabet.invFun ((rOpt Mf v).getD false)) <|
       push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitGates))
      (emitBitMf Mf false <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitG))
  | .inl .emitG =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitG))
      (emitBitMf Mf false <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitN))
  | .inl .emitN =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitN))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl (.drainAll idx) =>
    pop (.inl (rpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (rOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll idx)))
      (if h : idx.val < 6 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨idx.val + 1, by omega⟩))
      else
        load (fun _ => .inl none) halt)

private noncomputable abbrev repOutTM : FinTM2 where
  K := RK Mf
  k₀ := .inl .inp
  k₁ := .inr Mf.tm.k₁
  Γ := RΓ Mf
  Λ := RΛ Mf
  main := .inl .decodeX
  σ := Rσ Mf
  initialState := .inl none
  m := repOutProg Mf

private abbrev RCfg := TM2.Cfg (RΓ Mf) (RΛ Mf) (Rσ Mf)

private def mkRStk (st : RPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ k : RK Mf, List (RΓ Mf k)
  | .inl k => st.get k
  | .inr k => sf k

private def empMf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) := fun _ => []

private def mfK0Stk (l : List (Mf.tm.Γ Mf.tm.k₀)) : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) :=
  @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (empMf Mf) Mf.tm.k₀ l

private def mkRCfg (l : Option (RΛ Mf)) (v : Rσ Mf) (st : RPreStks)
    (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) : RCfg Mf :=
  ⟨l, v, mkRStk Mf st sf⟩

@[simp] private lemma mkRStk_inl (st : RPreStks) (sf) (k : RPK) :
    mkRStk Mf st sf (.inl k) = st.get k := rfl

@[simp] private lemma mkRStk_inr (st : RPreStks) (sf) (k : Mf.tm.K) :
    mkRStk Mf st sf (.inr k) = sf k := rfl

@[simp] private lemma update_mkRStk_inl (st : RPreStks) (sf) (k : RPK) (val : List Bool) :
    Function.update (mkRStk Mf st sf) (.inl k) val = mkRStk Mf (st.set k val) sf := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkRStk_inr (st : RPreStks) (sf) (k : Mf.tm.K) (val : List (Mf.tm.Γ k)) :
    Function.update (mkRStk Mf st sf) (.inr k) val =
    mkRStk Mf st (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

@[simp] private lemma mfK0Stk_nil : mfK0Stk Mf [] = empMf Mf := by
  funext k; dsimp only [mfK0Stk, Function.update, empMf]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mfK0Stk_self (l : List (Mf.tm.Γ Mf.tm.k₀)) : mfK0Stk Mf l Mf.tm.k₀ = l := by
  dsimp only [mfK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma update_mfK0Stk (l₁ l₂ : List (Mf.tm.Γ Mf.tm.k₀)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
      (mfK0Stk Mf l₁) Mf.tm.k₀ l₂ = mfK0Stk Mf l₂ := by
  funext k; dsimp only [mfK0Stk, Function.update]; split_ifs <;> rfl

private noncomputable def rStepIter (t : ℕ) (cfg : RCfg Mf) : Option (RCfg Mf) :=
  (fun o => Option.bind o (TM2.step (repOutProg Mf)))^[t] (some cfg)

private lemma rStepIter_succ (t : ℕ) (cfg cfg' : RCfg Mf)
    (h : TM2.step (repOutProg Mf) cfg = some cfg') :
    rStepIter Mf (t + 1) cfg = rStepIter Mf t cfg' := by
  unfold rStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma rStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : RCfg Mf} {res : Option (RCfg Mf)}
    (h1 : rStepIter Mf t1 cfg = some cfg1) (h2 : rStepIter Mf t2 cfg1 = res) :
    rStepIter Mf (t1 + t2) cfg = res := by
  unfold rStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMfCfg (st : RPreStks) (cfg : Mf.tm.Cfg) : RCfg Mf :=
  match cfg.l with
  | some l => mkRCfg Mf (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkRCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st cfg.stk

private lemma stepAux_liftMfStmt (st : RPreStks)
    (s : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ)
    (v : Mf.tm.σ) (S : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    TM2.stepAux (liftMfStmt Mf s) (.inr v) (mkRStk Mf st S) =
    liftMfCfg Mf st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkRStk_inr, update_mkRStk_inr]
    have hfun : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq S k (g v :: S k) =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) (Classical.decEq Mf.tm.K) S k (g v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkRStk_inr]; exact ih (g v (S k).head?) S
  | pop k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkRStk_inr, update_mkRStk_inr]
    have hfun : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq S k (S k).tail =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) (Classical.decEq Mf.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (g v (S k).head?) _
  | load g s ih =>
    simp only [liftMfStmt, TM2.stepAux]; exact ih (g v) S
  | branch g s₁ s₂ ih₁ ih₂ =>
    simp only [liftMfStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkRCfg]
  | halt => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkRCfg]

private lemma run_Mf_iter (st : RPreStks) :
    ∀ (t : ℕ) (cfg cfg' : Mf.tm.Cfg),
      (fun o => Option.bind o Mf.tm.step)^[t] (some cfg) = some cfg' →
      rStepIter Mf t (liftMfCfg Mf st cfg) = some (liftMfCfg Mf st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o Mf.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : Mf.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : Mf.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (repOutProg Mf) (liftMfCfg Mf st ⟨some l, v, S⟩) =
            some (liftMfCfg Mf st cfg1) := by
          simp only [liftMfCfg, TM2.step, repOutProg, mkRCfg]
          rw [stepAux_liftMfStmt]
          have hst' : some (TM2.stepAux (Mf.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [rStepIter_succ Mf t _ _ hstep]
        exact ih cfg1 cfg' h

private lemma run_drainOne (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) (idx : Fin 7) :
    ∀ (l : List Bool) (st : RPreStks),
      st.get (rpkOfFin idx) = l →
      rStepIter Mf l.length
        (mkRCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
      some (mkRCfg Mf (some (.inl (.drainAll idx))) (.inl none) (st.set (rpkOfFin idx) []) sf) := by
  intro l; induction l with
  | nil =>
    intro st hget
    have hset : st.set (rpkOfFin idx) [] = st := by rw [← hget, RPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st hget
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
      some (mkRCfg Mf (some (.inl (.drainAll idx))) (.inl none) (st.set (rpkOfFin idx) t) sf) := by
      simp only [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, mkRStk_inl, update_mkRStk_inl,
        hget, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    rw [List.length_cons, rStepIter_succ Mf t.length _ _ hst]
    have hrec := ih (st.set (rpkOfFin idx) t) (RPreStks.get_set_self st _ t)
    simpa only [RPreStks.set_set_self] using hrec

private lemma step_drainNext (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k))
    (idx : Fin 7) (h : idx.val < 6) (st : RPreStks) (hget : st.get (rpkOfFin idx) = []) :
    rStepIter Mf 1 (mkRCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
    some (mkRCfg Mf (some (.inl (.drainAll ⟨idx.val + 1, by omega⟩))) (.inl none) st sf) := by
  refine rStepIter_succ Mf 0 _ _ ?_
  have hset : st.set (rpkOfFin idx) [] = st := by rw [← hget, RPreStks.set_get_self]
  simp only [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, mkRStk_inl, update_mkRStk_inl,
    hget, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, dif_pos h, hset]

private lemma run_drainAll (out : List (Mf.tm.Γ Mf.tm.k₁)) (st : RPreStks) :
    rStepIter Mf (st.totalLen + 7)
      (mkRCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (empMf Mf) Mf.tm.k₁ out)) =
    some (haltList (repOutTM Mf) out) := by
  set sf := @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
    (empMf Mf) Mf.tm.k₁ out
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6⟩
  let st0 : RPreStks :=
    { inp := s0, nStk := s1, gStk := s2, oStk := s3, cntStk := s4, gatesStk := s5, tmp1 := s6 }
  let st1 : RPreStks := { st0 with inp := [] }
  let st2 : RPreStks := { st1 with nStk := [] }
  let st3 : RPreStks := { st2 with gStk := [] }
  let st4 : RPreStks := { st3 with oStk := [] }
  let st5 : RPreStks := { st4 with cntStk := [] }
  let st6 : RPreStks := { st5 with gatesStk := [] }
  have d0 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨0, by decide⟩ s0 st0 rfl)
    (step_drainNext Mf sf ⟨0, by decide⟩ (by decide) st1 rfl)
  have d1 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨1, by decide⟩ s1 st1 rfl)
    (step_drainNext Mf sf ⟨1, by decide⟩ (by decide) st2 rfl)
  have d2 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨2, by decide⟩ s2 st2 rfl)
    (step_drainNext Mf sf ⟨2, by decide⟩ (by decide) st3 rfl)
  have d3 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨3, by decide⟩ s3 st3 rfl)
    (step_drainNext Mf sf ⟨3, by decide⟩ (by decide) st4 rfl)
  have d4 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨4, by decide⟩ s4 st4 rfl)
    (step_drainNext Mf sf ⟨4, by decide⟩ (by decide) st5 rfl)
  have d5 := rStepIter_trans Mf
    (run_drainOne Mf sf ⟨5, by decide⟩ s5 st5 rfl)
    (step_drainNext Mf sf ⟨5, by decide⟩ (by decide) st6 rfl)
  have d6a := run_drainOne Mf sf ⟨6, by decide⟩ s6 st6 rfl
  have d6b : rStepIter Mf 1
      (mkRCfg Mf (some (.inl (.drainAll ⟨6, by decide⟩))) (.inl none) {} sf) =
      some (haltList (repOutTM Mf) out) := by
    refine rStepIter_succ Mf 0 _ _ ?_
    simp only [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, mkRStk_inl, update_mkRStk_inl,
      rpkOfFin, RPreStks.get, RPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, repOutTM]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = Mf.tm.k₁
      · subst h; simp [mkRStk, sf]
      · simp [mkRStk, sf, empMf, h]
  have d6 := rStepIter_trans Mf d6a d6b
  have c1 := rStepIter_trans Mf d0 d1
  have c2 := rStepIter_trans Mf c1 d2
  have c3 := rStepIter_trans Mf c2 d3
  have c4 := rStepIter_trans Mf c3 d4
  have c5 := rStepIter_trans Mf c4 d5
  have c6 := rStepIter_trans Mf c5 d6
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) = st0.totalLen + 7 := by
    dsimp only [st0, RPreStks.totalLen]; omega
  rw [← hsum]; exact c6

private lemma run_Mf_and_drain (st : RPreStks) (y : List Bool) :
    ∃ t ≤ Mf.time.eval (bitEncode y).length + st.totalLen + 7,
      rStepIter Mf t
        (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode y)))) =
      some (haltList (repOutTM Mf) (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) := by
  have hmf := Mf.outputsFun y
  have hinit :
      mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode y))) =
      liftMfCfg Mf st (initList Mf.tm (List.map Mf.inputAlphabet.invFun (bitEncode y))) := by
    dsimp only [liftMfCfg, initList, mkRCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkRStk, mfK0Stk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have hhalt :
      liftMfCfg Mf st (haltList Mf.tm (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) =
      mkRCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (empMf Mf) Mf.tm.k₁ (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) := by
    dsimp only [liftMfCfg, haltList, mkRCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkRStk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMf := run_Mf_iter Mf st hmf.steps _ _ hmf.evals_in_steps
  dsimp only [bitEncode] at hinit hhalt
  rw [← hinit, hhalt] at sMf
  have sDr := run_drainAll Mf (List.map Mf.outputAlphabet.invFun (bitEncode (f y))) st
  dsimp only [bitEncode] at sDr
  have sFull := rStepIter_trans Mf sMf sDr
  refine ⟨hmf.steps + (st.totalLen + 7), ?_, sFull⟩
  have hle := hmf.steps_le_m
  dsimp only [bitEncode] at hle ⊢
  omega

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      rStepIter Mf (x.length + 1)
        (mkRCfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode x, tmp1 := acc } (empMf Mf)) =
      some (mkRCfg Mf (some (.inl .revX)) (.inl none)
        { inp := [], tmp1 := x.reverse ++ acc } (empMf Mf)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, bitEncode_list_nil,
      RPreStks.get, RPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), tmp1 := acc } (empMf Mf)) =
      some (mkRCfg Mf (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, bitEncode_list_cons,
        RPreStks.get, RPreStks.set]
    rw [rStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revX :
    ∀ (l acc : List Bool),
      rStepIter Mf (l.length + 1)
        (mkRCfg Mf (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := l } (empMf Mf)) =
      some (mkRCfg Mf (some (.inl .parseN)) (.inl none)
        { inp := l.reverse ++ acc, tmp1 := [] } (empMf Mf)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := b :: t } (empMf Mf)) =
      some (mkRCfg Mf (some (.inl .revX)) (.inl none)
        { inp := b :: acc, tmp1 := t } (empMf Mf)) := by
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
    rw [rStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseN :
    ∀ (bs : List Bool) (a : ℕ),
      match rUnary bs with
      | none =>
        ∃ (t : ℕ) (st : RPreStks),
          t ≤ bs.length + 1 ∧ st.totalLen ≤ bs.length + a ∧
          rStepIter Mf t
            (mkRCfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, nStk := List.replicate a true } (empMf Mf)) =
          some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
      | some (n, rest) =>
        if n + a = 0 then
          ∃ (t : ℕ) (st : RPreStks),
            t ≤ bs.length + 1 ∧ st.totalLen ≤ bs.length + a ∧
            rStepIter Mf t
              (mkRCfg Mf (some (.inl .parseN)) (.inl none)
                { inp := bs, nStk := List.replicate a true } (empMf Mf)) =
            some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
        else
          rStepIter Mf (n + 1)
            (mkRCfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, nStk := List.replicate a true } (empMf Mf)) =
          some (mkRCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := rest, nStk := List.replicate (n + a) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro a; dsimp only [rUnary]
    refine ⟨1, { nStk := List.replicate a true },
      by simp, by dsimp only [RPreStks.totalLen]; simp, rStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | cons b r ih =>
    intro a
    cases b with
    | false =>
      change (if 0 + a = 0 then _ else _)
      cases a with
      | zero =>
        rw [if_pos rfl]
        refine ⟨1, { inp := r }, by simp, by dsimp only [RPreStks.totalLen]; simp,
          rStepIter_succ Mf 0 _ _ ?_⟩
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
      | succ a =>
        rw [if_neg (by omega), show 0 + 1 = 1 from rfl, zero_add]
        refine rStepIter_succ Mf 0 _ _ ?_
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
          List.replicate_succ]
    | true =>
      have hst : TM2.step (repOutProg Mf)
          (mkRCfg Mf (some (.inl .parseN)) (.inl none)
            { inp := true :: r, nStk := List.replicate a true } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseN)) (.inl none)
          { inp := r, nStk := List.replicate (a + 1) true } (empMf Mf)) := by
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      have hu1 : rUnary (true :: r) = (rUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : rUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st, ht, hlen, hrun⟩
        refine ⟨t + 1, st, by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [rStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        have hnz1 : pr.1 + (a + 1) ≠ 0 := by omega
        have hnz2 : pr.1 + 1 + a ≠ 0 := by omega
        rw [if_neg hnz1] at hrec
        rw [if_neg hnz2]
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, rStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (a + 1) = pr.1 + 1 + a by omega]

private lemma run_parseG (n : ℕ) :
    ∀ (bs : List Bool) (g : ℕ),
      match rUnary bs with
      | none =>
        ∃ (t : ℕ) (st : RPreStks),
          t ≤ bs.length + 1 ∧ st.totalLen ≤ n + 3 * (bs.length + g) ∧
          rStepIter Mf t
            (mkRCfg Mf (some (.inl .parseG)) (.inl none)
              { inp := bs, nStk := List.replicate n true, gStk := List.replicate g true,
                cntStk := List.replicate (2 * g) true } (empMf Mf)) =
          some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
      | some (k, rest) =>
        rStepIter Mf (k + 1)
          (mkRCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := bs, nStk := List.replicate n true, gStk := List.replicate g true,
              cntStk := List.replicate (2 * g) true } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
          { inp := rest, nStk := List.replicate n true, gStk := List.replicate (k + g) true,
            cntStk := List.replicate (2 * (k + g)) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro g; dsimp only [rUnary]
    refine ⟨1,
      { nStk := List.replicate n true
        gStk := List.replicate g true
        cntStk := List.replicate (2 * g) true },
      by simp, by dsimp only [RPreStks.totalLen]; simp; omega, rStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | cons b r ih =>
    intro g
    cases b with
    | false =>
      change rStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
    | true =>
      have hst : TM2.step (repOutProg Mf)
          (mkRCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := true :: r, nStk := List.replicate n true, gStk := List.replicate g true,
              cntStk := List.replicate (2 * g) true } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseG)) (.inl none)
          { inp := r, nStk := List.replicate n true, gStk := List.replicate (g + 1) true,
            cntStk := List.replicate (2 * (g + 1)) true } (empMf Mf)) := by
        rw [show 2 * (g + 1) = (2 * g + 1) + 1 by omega]
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
          List.replicate_succ]
      have hrec := ih (g + 1)
      have hu1 : rUnary (true :: r) = (rUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : rUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st, ht, hlen, hrun⟩
        refine ⟨t + 1, st, by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [rStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, rStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (g + 1) = pr.1 + 1 + g by omega]

private lemma run_copyGateNat (st : RPreStks) :
    ∀ (bs acc : List Bool),
      match rUnary bs with
      | none =>
        ∃ (t : ℕ) (st' : RPreStks),
          t ≤ bs.length + 1 ∧ st'.totalLen ≤ st.totalLen + bs.length + acc.length ∧
          rStepIter Mf t
            (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
              { st with
                inp := bs
                gatesStk := acc } (empMf Mf)) =
          some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (a, rest) =>
        rStepIter Mf (a + 1)
          (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
            { st with
              inp := bs
              gatesStk := acc } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
          { st with
            inp := rest
            gatesStk := (rEncUnary a).reverse ++ acc } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro acc; dsimp only [rUnary]
    refine ⟨1, { st with inp := [], gatesStk := acc }, by simp,
      by dsimp only [RPreStks.totalLen]; simp; omega, rStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | cons b r ih =>
    intro acc
    cases b with
    | false =>
      change rStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, rEncUnary_append_rev, List.replicate_zero, List.singleton_append]
      refine rStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
    | true =>
      have hst : TM2.step (repOutProg Mf)
          (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
            { st with
              inp := true :: r
              gatesStk := acc } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
          { st with
            inp := r
            gatesStk := true :: acc } (empMf Mf)) := by
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
      have hrec := ih (true :: acc)
      have hu1 : rUnary (true :: r) = (rUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : rUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st', ht, hlen, hrun⟩
        refine ⟨t + 1, st', by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [rStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, rStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec]
        simp only [rEncUnary_append_rev, List.cons_append, replicate_true_append_cons]

private lemma run_parseGates (st : RPreStks) :
    ∀ (g : ℕ) (bs acc : List Bool),
      match rGates g bs with
      | none =>
        ∃ (t : ℕ) (st' : RPreStks),
          t ≤ bs.length + 2 * g + 2 ∧ st'.totalLen ≤ st.totalLen + bs.length + acc.length + 2 * g ∧
          rStepIter Mf t
            (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
              { st with
                inp := bs
                cntStk := List.replicate (2 * g) true
                gatesStk := acc } (empMf Mf)) =
          some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (gs, rest) =>
        rStepIter Mf ((rEncGates gs).length + 2 * g + 1)
          (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
            { st with
              inp := bs
              cntStk := List.replicate (2 * g) true
              gatesStk := acc } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseO)) (.inl none)
          { st with
            inp := rest
            cntStk := []
            gatesStk := (rEncGates gs).reverse ++ acc } (empMf Mf)) := by
  intro g; induction g with
  | zero =>
    intro bs acc
    change rStepIter Mf ((rEncGates []).length + 2 * 0 + 1) _ = some _
    simp only [rEncGates, List.flatMap_nil, List.length_nil, Nat.mul_zero, zero_add,
      List.replicate_zero, List.reverse_nil, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | succ g ih =>
    intro bs acc
    have hstep1 : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
          { st with
            inp := bs
            cntStk := List.replicate (2 * (g + 1)) true
            gatesStk := acc } (empMf Mf)) =
      some (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
        { st with
          inp := bs
          cntStk := List.replicate (2 * g + 1) true
          gatesStk := acc } (empMf Mf)) := by
      rw [show 2 * (g + 1) = (2 * g + 1) + 1 by omega]
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ]
    have s1 : rStepIter Mf 1 _ = some _ := rStepIter_succ Mf 0 _ _ hstep1
    have hc1 := run_copyGateNat Mf { st with cntStk := List.replicate (2 * g + 1) true } bs acc
    have hpg : rGates (g + 1) bs =
        (do let (a, bs1) ← rUnary bs; let (b, bs2) ← rUnary bs1; let (gs1, bs3) ← rGates g bs2
            some ((a, b) :: gs1, bs3)) := rfl
    rw [hpg]
    cases hu1 : rUnary bs with
    | none =>
      rw [hu1] at hc1; simp only [Option.bind_eq_bind, Option.bind_none]
      rcases hc1 with ⟨t1, st1, ht1, hlen1, hrun1⟩
      refine ⟨1 + t1, st1, by omega, ?_, rStepIter_trans Mf s1 hrun1⟩
      dsimp only [RPreStks.totalLen] at hlen1 ⊢; simp at hlen1; omega
    | some p1 =>
      rw [hu1] at hc1; simp only [Option.bind_eq_bind, Option.bind_some]
      have hl1 := rUnary_len bs p1.1 p1.2 hu1
      have hstep2 : TM2.step (repOutProg Mf)
          (mkRCfg Mf (some (.inl .parseGates)) (.inl none)
            { st with
              inp := p1.2
              cntStk := List.replicate (2 * g + 1) true
              gatesStk := (rEncUnary p1.1).reverse ++ acc } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .copyGateNat)) (.inl none)
          { st with
            inp := p1.2
            cntStk := List.replicate (2 * g) true
            gatesStk := (rEncUnary p1.1).reverse ++ acc } (empMf Mf)) := by
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
          List.replicate_succ]
      have s2 : rStepIter Mf 1 _ = some _ := rStepIter_succ Mf 0 _ _ hstep2
      have hc2 := run_copyGateNat Mf { st with cntStk := List.replicate (2 * g) true }
        p1.2 ((rEncUnary p1.1).reverse ++ acc)
      cases hu2 : rUnary p1.2 with
      | none =>
        rw [hu2] at hc2; simp only [Option.bind_none]
        rcases hc2 with ⟨t2, st2, ht2, hlen2, hrun2⟩
        refine ⟨1 + (p1.1 + 1) + 1 + t2, st2, by omega, ?_,
          rStepIter_trans Mf (rStepIter_trans Mf (rStepIter_trans Mf s1 hc1) s2) hrun2⟩
        dsimp only [RPreStks.totalLen] at hlen2 ⊢
        simp only [List.length_append, List.length_reverse, rEncUnary, List.length_replicate,
          List.length_cons, List.length_nil] at hlen2; omega
      | some p2 =>
        rw [hu2] at hc2; simp only [Option.bind_some]
        have hl2 := rUnary_len p1.2 p2.1 p2.2 hu2
        have hrec := ih p2.2 ((rEncUnary p2.1).reverse ++ ((rEncUnary p1.1).reverse ++ acc))
        cases hg : rGates g p2.2 with
        | none =>
          rw [hg] at hrec; simp only [Option.bind_none]
          rcases hrec with ⟨t3, st3, ht3, hlen3, hrun3⟩
          refine ⟨1 + (p1.1 + 1) + 1 + (p2.1 + 1) + t3, st3, by omega, ?_,
            rStepIter_trans Mf
              (rStepIter_trans Mf (rStepIter_trans Mf (rStepIter_trans Mf s1 hc1) s2) hc2)
              hrun3⟩
          simp only [List.length_append, List.length_reverse, rEncUnary, List.length_replicate,
            List.length_cons, List.length_nil] at hlen3; omega
        | some p3 =>
          rw [hg] at hrec; simp only [Option.bind_some]
          have hfull := rStepIter_trans Mf
            (rStepIter_trans Mf (rStepIter_trans Mf (rStepIter_trans Mf s1 hc1) s2) hc2)
            hrec
          have ht : 1 + (p1.1 + 1) + 1 + (p2.1 + 1) + ((rEncGates p3.1).length + 2 * g + 1) =
              (rEncGates ((p1.1, p2.1) :: p3.1)).length + 2 * (g + 1) + 1 := by
            simp only [rEncGates, List.flatMap_cons, rEncUnary, List.length_append,
              List.length_replicate, List.length_cons, List.length_nil]; omega
          have hrev : (rEncGates p3.1).reverse ++
              ((rEncUnary p2.1).reverse ++ ((rEncUnary p1.1).reverse ++ acc)) =
              (rEncGates ((p1.1, p2.1) :: p3.1)).reverse ++ acc := by
            simp only [rEncGates, List.flatMap_cons, List.reverse_append, List.append_assoc]
          rw [ht, hrev] at hfull
          exact hfull

private lemma run_parseO (st : RPreStks) :
    ∀ (bs : List Bool) (a : ℕ),
      match rUnary bs with
      | none =>
        ∃ (t : ℕ) (st' : RPreStks),
          t ≤ bs.length + 1 ∧ st'.totalLen ≤ st.totalLen + bs.length + a ∧
          rStepIter Mf t
            (mkRCfg Mf (some (.inl .parseO)) (.inl none)
              { st with
                inp := bs
                oStk := List.replicate a true } (empMf Mf)) =
          some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (o, rest) =>
        rStepIter Mf (o + 1)
          (mkRCfg Mf (some (.inl .parseO)) (.inl none)
            { st with
              inp := bs
              oStk := List.replicate a true } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .emitOutLoop)) (.inl none)
          { st with
            inp := rest
            oStk := List.replicate (o + a) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro a; dsimp only [rUnary]
    refine ⟨1, { st with inp := [], oStk := List.replicate a true }, by simp,
      by dsimp only [RPreStks.totalLen]; simp; omega, rStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | cons b r ih =>
    intro a
    cases b with
    | false =>
      change rStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, zero_add]
      refine rStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
    | true =>
      have hst : TM2.step (repOutProg Mf)
          (mkRCfg Mf (some (.inl .parseO)) (.inl none)
            { st with
              inp := true :: r
              oStk := List.replicate a true } (empMf Mf)) =
        some (mkRCfg Mf (some (.inl .parseO)) (.inl none)
          { st with
            inp := r
            oStk := List.replicate (a + 1) true } (empMf Mf)) := by
        simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      have hu1 : rUnary (true :: r) = (rUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : rUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st', ht, hlen, hrun⟩
        refine ⟨t + 1, st', by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [rStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, rStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (a + 1) = pr.1 + 1 + a by omega]

private lemma run_emitOutO (st : RPreStks) :
    ∀ (k a : ℕ) (acc : List Bool),
      rStepIter Mf (k + 1)
        (mkRCfg Mf (some (.inl .emitOutO)) (.inl none)
          { st with
            oStk := List.replicate k true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .restO)) (.inl none)
        { st with
          oStk := []
          tmp1 := List.replicate (k + a) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate k true ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro a acc; simp only [zero_add, List.replicate_zero, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | succ k ih =>
    intro a acc
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .emitOutO)) (.inl none)
          { st with
            oStk := List.replicate (k + 1) true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitOutO)) (.inl none)
        { st with
          oStk := List.replicate k true
          tmp1 := List.replicate (a + 1) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, rStepIter_succ Mf (k + 1) _ _ hst,
      ih (a + 1) (true :: acc), show k + (a + 1) = k + 1 + a by omega, replicate_true_append_cons]

private lemma run_restO (st : RPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ (k a : ℕ),
      rStepIter Mf (k + 1)
        (mkRCfg Mf (some (.inl .restO)) (.inl none)
          { st with
            oStk := List.replicate a true
            tmp1 := List.replicate k true } sf) =
      some (mkRCfg Mf (some (.inl .emitOutLoop)) (.inl none)
        { st with
          oStk := List.replicate (k + a) true
          tmp1 := [] } sf) := by
  intro k; induction k with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .restO)) (.inl none)
          { st with
            oStk := List.replicate a true
            tmp1 := List.replicate (k + 1) true } sf) =
      some (mkRCfg Mf (some (.inl .restO)) (.inl none)
        { st with
          oStk := List.replicate (a + 1) true
          tmp1 := List.replicate k true } sf) := by
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, rStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_emitOutLoop (st : RPreStks) (o : ℕ) :
    ∀ (k a : ℕ) (acc : List Bool),
      rStepIter Mf (k * (2 * o + 3) + 1)
        (mkRCfg Mf (some (.inl .emitOutLoop)) (.inl none)
          { st with
            nStk := List.replicate k true
            oStk := List.replicate o true
            cntStk := List.replicate a true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitGates)) (.inl none)
        { st with
          nStk := []
          oStk := List.replicate o true
          cntStk := List.replicate (k + a) true
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun
          (bitEncode (rEncNats (List.replicate k o) ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro a acc
    simp only [Nat.zero_mul, zero_add, List.replicate_zero, rEncNats, List.flatMap_nil,
      List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | succ k ih =>
    intro a acc
    have hstep0 : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .emitOutLoop)) (.inl none)
          { st with
            nStk := List.replicate (k + 1) true
            oStk := List.replicate o true
            cntStk := List.replicate a true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitOutO)) (.inl none)
        { st with
          nStk := List.replicate k true
          oStk := List.replicate o true
          cntStk := List.replicate (a + 1) true
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (false :: acc))))) := by
      simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    have s0 : rStepIter Mf 1 _ = some _ := rStepIter_succ Mf 0 _ _ hstep0
    have sO := run_emitOutO Mf
      { st with
        nStk := List.replicate k true
        cntStk := List.replicate (a + 1) true } o 0 (false :: acc)
    simp only [add_zero, List.replicate_zero] at sO
    have sR := run_restO Mf
      { st with
        nStk := List.replicate k true
        cntStk := List.replicate (a + 1) true }
      (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate o true ++ false :: acc))))
      o 0
    simp only [add_zero, List.replicate_zero] at sR
    have h1 := rStepIter_trans Mf (rStepIter_trans Mf s0 sO) sR
    have henc : List.replicate o true ++ false :: acc = rEncUnary o ++ acc := by
      simp [rEncUnary]
    rw [henc] at h1
    have hfull := rStepIter_trans Mf h1 (ih (a + 1) (rEncUnary o ++ acc))
    have ht : 1 + (o + 1) + (o + 1) + (k * (2 * o + 3) + 1) = (k + 1) * (2 * o + 3) + 1 := by ring
    have ha : k + (a + 1) = k + 1 + a := by omega
    have hrep : rEncNats (List.replicate k o) ++ (rEncUnary o ++ acc) =
        rEncNats (List.replicate (k + 1) o) ++ acc := by
      rw [← List.append_assoc, rEncNats_replicate_succ_right]
    rw [ht, ha, hrep] at hfull
    exact hfull

private lemma run_emitGates (st : RPreStks) :
    ∀ (l acc : List Bool),
      rStepIter Mf (l.length + 1)
        (mkRCfg Mf (some (.inl .emitGates)) (.inl none)
          { st with
            gatesStk := l }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitG)) (.inl none)
        { st with
          gatesStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (false :: (l.reverse ++ acc)))))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
      bitEncode_list_cons]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .emitGates)) (.inl none)
          { st with
            gatesStk := b :: t }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitGates)) (.inl none)
        { st with
          gatesStk := t }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        bitEncode_list_cons]
    rw [rStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitG (st : RPreStks) :
    ∀ (g : ℕ) (acc : List Bool),
      rStepIter Mf (g + 1)
        (mkRCfg Mf (some (.inl .emitG)) (.inl none)
          { st with
            gStk := List.replicate g true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitN)) (.inl none)
        { st with
          gStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun
          (bitEncode (false :: (List.replicate g true ++ acc)))))) := by
  intro g; induction g with
  | zero =>
    intro acc
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
      bitEncode_list_cons]
  | succ g ih =>
    intro acc
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .emitG)) (.inl none)
          { st with
            gStk := List.replicate (g + 1) true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitG)) (.inl none)
        { st with
          gStk := List.replicate g true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show g + 1 + 1 = (g + 1) + 1 from rfl, rStepIter_succ Mf (g + 1) _ _ hst,
      ih (true :: acc), replicate_true_append_cons]

private lemma run_emitN (st : RPreStks) :
    ∀ (n : ℕ) (acc : List Bool),
      rStepIter Mf (n + 1)
        (mkRCfg Mf (some (.inl .emitN)) (.inl none)
          { st with
            cntStk := List.replicate n true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState)
        { st with
          cntStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate n true ++ acc))))) := by
  intro n; induction n with
  | zero =>
    intro acc
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine rStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, repOutProg, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set]
  | succ n ih =>
    intro acc
    have hst : TM2.step (repOutProg Mf)
        (mkRCfg Mf (some (.inl .emitN)) (.inl none)
          { st with
            cntStk := List.replicate (n + 1) true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkRCfg Mf (some (.inl .emitN)) (.inl none)
        { st with
          cntStk := List.replicate n true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, repOutProg, emitBitMf, TM2.stepAux, mkRCfg, rOpt, RPreStks.get, RPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, rStepIter_succ Mf (n + 1) _ _ hst,
      ih (true :: acc), replicate_true_append_cons]

private noncomputable def repOutLenPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C 6

private noncomputable def repOutTimePoly : Polynomial ℕ :=
  Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 40 +
  Mf.time.comp repOutLenPoly

private lemma repOutTimePoly_eval (N : ℕ) :
    (repOutTimePoly Mf).eval N =
    10 * N ^ 2 + 30 * N + 40 + Mf.time.eval (3 * N ^ 2 + 9 * N + 6) := by
  simp only [repOutTimePoly, repOutLenPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]

private lemma repOut_exists_steps (x : List Bool) :
    ∃ t ≤ (repOutTimePoly Mf).eval (bitEncode x).length,
      rStepIter Mf t
        (initList (repOutTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (repOutTM Mf)
        (List.map Mf.outputAlphabet.invFun (bitEncode (f (repOut x))))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hx_le : x.length ≤ N := by omega
  have hPT : (repOutTimePoly Mf).eval N =
      10 * N ^ 2 + 30 * N + 40 + Mf.time.eval (3 * N ^ 2 + 9 * N + 6) :=
    repOutTimePoly_eval Mf N
  have hMf0_le : Mf.time.eval (bitEncode ([] : List Bool)).length ≤
      Mf.time.eval (3 * N ^ 2 + 9 * N + 6) :=
    eval_mono_nat Mf.time (by simp [bitEncode_list_nil])
  have hinit : initList (repOutTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkRCfg Mf (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMf Mf) := by
    dsimp only [initList, mkRCfg, repOutTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkRStk, RPreStks.get]
    · simp [mkRStk, empMf]
  have s0a := run_decodeX Mf x []
  simp only [List.append_nil] at s0a
  have s0b := run_revX Mf x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0b
  have c0 := rStepIter_trans Mf s0a s0b
  have hpn := run_parseN Mf x 0
  simp only [add_zero, List.replicate_zero] at hpn
  let mkRes : List Bool → Option (RCfg Mf) := fun z =>
    some (haltList (repOutTM Mf) (List.map Mf.outputAlphabet.invFun (bitEncode (f z))))
  cases huN : rUnary x with
  | none =>
    rw [huN] at hpn; dsimp only at hpn
    rcases hpn with ⟨tN, stF, htN, hlenF, hrunN⟩
    obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
    simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
    have cF := rStepIter_trans Mf (rStepIter_trans Mf c0 hrunN) sMf
    rw [← hinit] at cF
    have hrep : repOut x = [] := by simp [repOut, huN]
    refine ⟨_, ?_, cF.trans (congrArg mkRes hrep.symm)⟩
    rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
  | some p1 =>
    rcases p1 with ⟨n, bs1⟩
    rw [huN] at hpn; dsimp only at hpn
    have hlN := rUnary_len x n bs1 huN
    by_cases hn0 : n = 0
    · rw [if_pos hn0] at hpn
      rcases hpn with ⟨tN, stF, htN, hlenF, hrunN⟩
      obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
      simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
      have cF := rStepIter_trans Mf (rStepIter_trans Mf c0 hrunN) sMf
      rw [← hinit] at cF
      have hrep : repOut x = [] := by
        dsimp only [repOut]; rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases rCirc1 bs1 <;> simp [hn0]
      refine ⟨_, ?_, cF.trans (congrArg mkRes hrep.symm)⟩
      rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
    · rw [if_neg hn0] at hpn
      have c1 := rStepIter_trans Mf c0 hpn
      have hpg := run_parseG Mf n bs1 0
      simp only [add_zero, Nat.mul_zero, List.replicate_zero] at hpg
      cases huG : rUnary bs1 with
      | none =>
        rw [huG] at hpg; dsimp only at hpg
        rcases hpg with ⟨tG, stF, htG, hlenF, hrunG⟩
        obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
        simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
        have cF := rStepIter_trans Mf (rStepIter_trans Mf c1 hrunG) sMf
        rw [← hinit] at cF
        have hrep : repOut x = [] := by simp [repOut, rCirc1, huN, huG]
        refine ⟨_, ?_, cF.trans (congrArg mkRes hrep.symm)⟩
        rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
      | some p2 =>
        rcases p2 with ⟨g, bs2⟩
        rw [huG] at hpg; dsimp only at hpg
        have hlG := rUnary_len bs1 g bs2 huG
        have c2 := rStepIter_trans Mf c1 hpg
        have hpgs := run_parseGates Mf
          { nStk := List.replicate n true, gStk := List.replicate g true } g bs2 []
        cases hGs : rGates g bs2 with
        | none =>
          rw [hGs] at hpgs; dsimp only at hpgs
          rcases hpgs with ⟨tGs, stF, htGs, hlenF, hrunGs⟩
          obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
          simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
          have cF := rStepIter_trans Mf (rStepIter_trans Mf c2 hrunGs) sMf
          rw [← hinit] at cF
          have hrep : repOut x = [] := by simp [repOut, rCirc1, huN, huG, hGs]
          refine ⟨_, ?_, cF.trans (congrArg mkRes hrep.symm)⟩
          have hstF : stF.totalLen ≤ n + g + bs2.length + 2 * g := by
            dsimp only [RPreStks.totalLen] at hlenF ⊢
            simp only [List.length_nil, List.length_replicate] at hlenF; omega
          rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
        | some p3 =>
          rcases p3 with ⟨gs, bs3⟩
          rw [hGs] at hpgs; dsimp only at hpgs; simp only [List.append_nil] at hpgs
          obtain ⟨hgs_len, hgs_blen⟩ := rGates_len g bs2 gs bs3 hGs
          have c3 := rStepIter_trans Mf c2 hpgs
          have hpo := run_parseO Mf
            { nStk := List.replicate n true, gStk := List.replicate g true,
              gatesStk := (rEncGates gs).reverse } bs3 0
          simp only [add_zero, List.replicate_zero] at hpo
          cases huO : rUnary bs3 with
          | none =>
            rw [huO] at hpo; dsimp only at hpo
            rcases hpo with ⟨tO, stF, htO, hlenF, hrunO⟩
            obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
            simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
            have cF := rStepIter_trans Mf (rStepIter_trans Mf c3 hrunO) sMf
            rw [← hinit] at cF
            have hrep : repOut x = [] := by simp [repOut, rCirc1, huN, huG, hGs, huO]
            refine ⟨_, ?_, cF.trans (congrArg mkRes hrep.symm)⟩
            have hstF : stF.totalLen ≤ n + g + (rEncGates gs).length + bs3.length := by
              dsimp only [RPreStks.totalLen] at hlenF ⊢
              simp only [List.length_nil, List.length_replicate, List.length_reverse] at hlenF; omega
            rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
          | some p4 =>
            rcases p4 with ⟨o, bs4⟩
            rw [huO] at hpo; dsimp only at hpo
            have hlO := rUnary_len bs3 o bs4 huO
            have c4 := rStepIter_trans Mf c3 hpo
            have sOut := run_emitOutLoop Mf
              { inp := bs4, gStk := List.replicate g true, gatesStk := (rEncGates gs).reverse }
              o n 0 []
            simp only [add_zero, List.replicate_zero, bitEncode_list_nil, List.map_nil,
              mfK0Stk_nil, List.append_nil] at sOut
            have sGates := run_emitGates Mf
              { inp := bs4, gStk := List.replicate g true, oStk := List.replicate o true,
                cntStk := List.replicate n true }
              (rEncGates gs).reverse (rEncNats (List.replicate n o))
            simp only [List.length_reverse, List.reverse_reverse] at sGates
            have sG := run_emitG Mf
              { inp := bs4, oStk := List.replicate o true, cntStk := List.replicate n true }
              g (false :: (rEncGates gs ++ rEncNats (List.replicate n o)))
            have sN := run_emitN Mf
              { inp := bs4, oStk := List.replicate o true }
              n (false :: (List.replicate g true ++ (false :: (rEncGates gs ++ rEncNats (List.replicate n o)))))
            set yOut := rEncUnary n ++ rEncUnary gs.length ++ rEncGates gs ++ rEncNats (List.replicate n o)
            have hyOut_eq :
                List.replicate n true ++
                  (false :: (List.replicate g true ++
                    (false :: (rEncGates gs ++ rEncNats (List.replicate n o))))) = yOut := by
              dsimp only [yOut]
              rw [hgs_len]
              simp only [rEncUnary, List.append_assoc, List.cons_append, List.nil_append]
            rw [hyOut_eq] at sN
            set stEnd : RPreStks := { inp := bs4, oStk := List.replicate o true }
            obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stEnd yOut
            have cFinal := rStepIter_trans Mf c4
              (rStepIter_trans Mf (rStepIter_trans Mf (rStepIter_trans Mf sOut sGates) sG)
                (rStepIter_trans Mf sN sMf))
            rw [← hinit] at cFinal
            have hrep : repOut x = yOut := by
              simp [repOut, rCirc1, huN, huG, hGs, huO, hn0, yOut]
            refine ⟨_, ?_, cFinal.trans (congrArg mkRes hrep.symm)⟩
            have hno1 : n * (o + 1) ≤ x.length ^ 2 := by
              calc n * (o + 1) ≤ x.length * x.length := Nat.mul_le_mul (by omega) (by omega)
                _ = x.length ^ 2 := by ring
            have hyOut_len : yOut.length ≤ x.length ^ 2 + 3 * x.length + 2 := by
              rw [← hyOut_eq]
              simp only [List.length_append, List.length_cons, List.length_replicate,
                rEncNats_replicate_len]
              linarith
            have hx2 : x.length ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hx_le 2
            have hMf_le : Mf.time.eval (bitEncode yOut).length ≤
                Mf.time.eval (3 * N ^ 2 + 9 * N + 6) := by
              apply eval_mono_nat Mf.time
              rw [bitEncode_list_len]
              linarith
            have hEndLen : stEnd.totalLen ≤ bs4.length + o := by
              dsimp only [stEnd, RPreStks.totalLen]
              simp only [List.length_nil, List.length_replicate]; omega
            have hno2 : n * (2 * o + 3) ≤ 2 * N ^ 2 + 3 * N := by
              calc n * (2 * o + 3) ≤ N * (2 * N + 3) := Nat.mul_le_mul (by omega) (by omega)
                _ = 2 * N ^ 2 + 3 * N := by ring
            rw [hPT]; linarith

private noncomputable def repOutComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun x => f (repOut x)) where
  tm := repOutTM Mf
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Mf.outputAlphabet
  time := repOutTimePoly Mf
  outputsFun x :=
    { steps := (repOut_exists_steps Mf x).choose
      evals_in_steps := (repOut_exists_steps Mf x).choose_spec.2
      steps_le_m := (repOut_exists_steps Mf x).choose_spec.1 }

end RepOutMachine

end OMA.PneNPR18H4R2H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1.H1 := by
  intro f ⟨Mf⟩
  exact ⟨OMA.PneNPR18H4R2H2R1H1.repOutComputable Mf⟩
