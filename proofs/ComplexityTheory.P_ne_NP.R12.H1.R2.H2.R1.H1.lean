import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R2_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R12.H1.R2.H2.R1.H1`

We prove that for every polynomial-time function `f : List Bool → List Bool`, the composed
function `fun x => f (pwppToPpp x)` is computable in polynomial time (`IsPolyTime`), where
`pwppToPpp` transforms a unary-encoded shrinking NAND circuit `C : {0,1}^{2n} → {0,1}^n` (`n ≥ 1`)
into the `2n`-output `PPP` circuit `C' : {0,1}^{2n} → {0,1}^{2n}` obtained by appending the
constant-`true` gate `(2n + g, 2n + g)`, remapping output indices equal to `2n + g` to `2n + g + 1`,
and padding outputs to length `2n` with wire `2n + g`.

Our `TM2` machine decodes `bitEncode x`, streams `n`, `g`, the `g` gates, and the `n` remapped
output indices onto working stacks, emits `bitEncode (pwppToPpp x)` in reverse directly onto
`Mf.tm.k₀` (or emits `[]` on malformed / `n = 0` inputs), runs the lifted machine `Mf.tm` with
output stack `.inr Mf.tm.k₁`, drains all 10 working stacks, and halts.
-/

namespace OMA.PneNPR12H1R2H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def pUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def pNats : ℕ → List Bool → Option (List ℕ × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do let (a, bs) ← pUnary bs; let (as, bs) ← prev bs; some (a :: as, bs))

private def pGates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (a, bs) ← pUnary bs; let (b, bs) ← pUnary bs; let (gs, bs) ← prev bs
      some ((a, b) :: gs, bs))

private def pCirc (n : ℕ) (bs : List Bool) : Option ((List (ℕ × ℕ) × List ℕ) × List Bool) := do
  let (g, bs) ← pUnary bs; let (gs, bs) ← pGates g bs; let (os, bs) ← pNats n bs
  some ((gs, os), bs)

private def pEncUnary (k : ℕ) : List Bool := List.replicate k true ++ [false]
private def pEncNats (ns : List ℕ) : List Bool := ns.flatMap pEncUnary
private def pEncGates (gs : List (ℕ × ℕ)) : List Bool :=
  gs.flatMap (fun p => pEncUnary p.1 ++ pEncUnary p.2)
private def pEncCirc (c : List (ℕ × ℕ) × List ℕ) : List Bool :=
  pEncUnary c.1.length ++ pEncGates c.1 ++ pEncNats c.2

private def pwppToPpp (x : List Bool) : List Bool :=
  match do let (n, bs) ← pUnary x; let (c, _) ← pCirc n bs; some (n, c) with
  | none => []
  | some (n, (gs, os)) =>
    if n = 0 then []
    else
      let L := 2 * n + gs.length
      let gs' := gs ++ [(L, L)]
      let os' := L :: os.map (fun i => if i = L then L + 1 else i) ++ List.replicate (n - 1) L
      pEncUnary (2 * n) ++ pEncCirc (gs', os')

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

private lemma pUnary_len : ∀ bs k rest, pUnary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      change some (0, r) = some (k, rest) at h
      cases h; simp only [List.length_cons]; omega
    | true =>
      change (pUnary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) at h
      cases hr : pUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hk := ih p.1 p.2 hr
        simp only [List.length_cons]; omega

private lemma pGates_len : ∀ g bs gs rest, pGates g bs = some (gs, rest) →
    gs.length = g ∧ (pEncGates gs).length + rest.length = bs.length := by
  intro g; induction g with
  | zero =>
    intro bs gs rest h
    change some ([], bs) = some (gs, rest) at h
    cases h; simp [pEncGates]
  | succ g ih =>
    intro bs gs rest h
    change (do let (a, bs1) ← pUnary bs; let (b, bs2) ← pUnary bs1; let (gs1, bs3) ← pGates g bs2
               some ((a, b) :: gs1, bs3)) = some (gs, rest) at h
    cases h1 : pUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : pUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : pGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h
          have hl1 := pUnary_len bs p1.1 p1.2 h1
          have hl2 := pUnary_len p1.2 p2.1 p2.2 h2
          obtain ⟨hgl, hbl⟩ := ih p2.2 p3.1 p3.2 h3
          refine ⟨by simp [hgl], ?_⟩
          simp only [pEncGates, List.flatMap_cons, pEncUnary, List.length_append,
            List.length_replicate, List.length_cons, List.length_nil] at hbl ⊢
          omega

private lemma pNats_len : ∀ n bs os rest, pNats n bs = some (os, rest) →
    os.length = n ∧ (pEncNats os).length + rest.length = bs.length := by
  intro n; induction n with
  | zero =>
    intro bs os rest h
    change some ([], bs) = some (os, rest) at h
    cases h; simp [pEncNats]
  | succ n ih =>
    intro bs os rest h
    change (do let (a, bs1) ← pUnary bs; let (as, bs2) ← pNats n bs1
               some (a :: as, bs2)) = some (os, rest) at h
    cases h1 : pUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : pNats n p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h
        have hl1 := pUnary_len bs p1.1 p1.2 h1
        obtain ⟨hol, hbl⟩ := ih p1.2 p2.1 p2.2 h2
        refine ⟨by simp [hol], ?_⟩
        simp only [pEncNats, List.flatMap_cons, pEncUnary, List.length_append,
          List.length_replicate, List.length_cons, List.length_nil] at hbl ⊢
        omega

private lemma pEncNats_bump_len (L : ℕ) (os : List ℕ) :
    (pEncNats (os.map (fun i => if i = L then L + 1 else i))).length ≤
    (pEncNats os).length + os.length := by
  induction os with
  | nil => simp [pEncNats]
  | cons a as ih =>
    simp only [List.map_cons, pEncNats, List.flatMap_cons, pEncUnary, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] at ih ⊢
    split_ifs <;> omega

private lemma pEncNats_replicate_len (k L : ℕ) :
    (pEncNats (List.replicate k L)).length = k * (L + 1) := by
  induction k with
  | zero => simp [pEncNats]
  | succ k ih =>
    simp only [List.replicate_succ, pEncNats, List.flatMap_cons, pEncUnary, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]; ring

private lemma pEncUnary_append_rev (a : ℕ) :
    (pEncUnary a).reverse = false :: List.replicate a true := by
  simp [pEncUnary, List.reverse_append, List.reverse_replicate]

private inductive PPK
  | inp | nStk | gStk | lStk | cntStk | gatesStk | outsStk | idxStk | tmp1 | tmp2
  deriving DecidableEq

private instance : Fintype PPK :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .nStk | 2 => .gStk | 3 => .lStk | 4 => .cntStk
        | 5 => .gatesStk | 6 => .outsStk | 7 => .idxStk | 8 => .tmp1 | _ => .tmp2
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .nStk => ⟨1, by decide⟩ | .gStk => ⟨2, by decide⟩
        | .lStk => ⟨3, by decide⟩ | .cntStk => ⟨4, by decide⟩ | .gatesStk => ⟨5, by decide⟩
        | .outsStk => ⟨6, by decide⟩ | .idxStk => ⟨7, by decide⟩ | .tmp1 => ⟨8, by decide⟩
        | .tmp2 => ⟨9, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure PPreStks where
  inp      : List Bool := []
  nStk     : List Bool := []
  gStk     : List Bool := []
  lStk     : List Bool := []
  cntStk   : List Bool := []
  gatesStk : List Bool := []
  outsStk  : List Bool := []
  idxStk   : List Bool := []
  tmp1     : List Bool := []
  tmp2     : List Bool := []

private def PPreStks.get (st : PPreStks) : PPK → List Bool
  | .inp => st.inp | .nStk => st.nStk | .gStk => st.gStk | .lStk => st.lStk
  | .cntStk => st.cntStk | .gatesStk => st.gatesStk | .outsStk => st.outsStk
  | .idxStk => st.idxStk | .tmp1 => st.tmp1 | .tmp2 => st.tmp2

private def PPreStks.set (st : PPreStks) (k : PPK) (v : List Bool) : PPreStks :=
  match k with
  | .inp => { st with inp := v } | .nStk => { st with nStk := v }
  | .gStk => { st with gStk := v } | .lStk => { st with lStk := v }
  | .cntStk => { st with cntStk := v } | .gatesStk => { st with gatesStk := v }
  | .outsStk => { st with outsStk := v } | .idxStk => { st with idxStk := v }
  | .tmp1 => { st with tmp1 := v } | .tmp2 => { st with tmp2 := v }

@[simp] private lemma PPreStks.get_set_self (st : PPreStks) (k : PPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma PPreStks.get_set_ne (st : PPreStks) {k₁ k₂ : PPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma PPreStks.set_set_self (st : PPreStks) (k : PPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma PPreStks.set_get_self (st : PPreStks) (k : PPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def PPreStks.totalLen (st : PPreStks) : ℕ :=
  st.inp.length + st.nStk.length + st.gStk.length + st.lStk.length +
  st.cntStk.length + st.gatesStk.length + st.outsStk.length +
  st.idxStk.length + st.tmp1.length + st.tmp2.length

private def ppkOfFin : Fin 10 → PPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .nStk | ⟨2, _⟩ => .gStk | ⟨3, _⟩ => .lStk
  | ⟨4, _⟩ => .cntStk | ⟨5, _⟩ => .gatesStk | ⟨6, _⟩ => .outsStk
  | ⟨7, _⟩ => .idxStk | ⟨8, _⟩ => .tmp1 | ⟨9, _⟩ => .tmp2

private inductive PLab
  | decodeX | revX | parseN | parseG
  | parseGates | copyGateNat
  | parseOuts | readOutNat | cmpOutL | restL | emitOutIdx1 | emitOutIdx2
  | emitStart | emitPadLoop | emitPadL | restLPad
  | emitOuts | emitThreeLoop | emitThreeL | restLThree
  | emitGates | emitG | emitN
  | drainAll (idx : Fin 10)
  deriving DecidableEq

private def pLabEquiv : PLab ≃ Fin 23 ⊕ Fin 10 where
  toFun
    | .decodeX => .inl 0 | .revX => .inl 1 | .parseN => .inl 2 | .parseG => .inl 3
    | .parseGates => .inl 4 | .copyGateNat => .inl 5 | .parseOuts => .inl 6
    | .readOutNat => .inl 7 | .cmpOutL => .inl 8 | .restL => .inl 9
    | .emitOutIdx1 => .inl 10 | .emitOutIdx2 => .inl 11 | .emitStart => .inl 12
    | .emitPadLoop => .inl 13 | .emitPadL => .inl 14 | .restLPad => .inl 15
    | .emitOuts => .inl 16 | .emitThreeLoop => .inl 17 | .emitThreeL => .inl 18
    | .restLThree => .inl 19 | .emitGates => .inl 20 | .emitG => .inl 21 | .emitN => .inl 22
    | .drainAll i => .inr i
  invFun
    | .inl i => match i.val with
      | 0 => .decodeX | 1 => .revX | 2 => .parseN | 3 => .parseG
      | 4 => .parseGates | 5 => .copyGateNat | 6 => .parseOuts
      | 7 => .readOutNat | 8 => .cmpOutL | 9 => .restL
      | 10 => .emitOutIdx1 | 11 => .emitOutIdx2 | 12 => .emitStart
      | 13 => .emitPadLoop | 14 => .emitPadL | 15 => .restLPad
      | 16 => .emitOuts | 17 => .emitThreeLoop | 18 => .emitThreeL
      | 19 => .restLThree | 20 => .emitGates | 21 => .emitG | _ => .emitN
    | .inr i => .drainAll i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | i)
    · fin_cases a <;> rfl
    · rfl

private instance : Fintype PLab := Fintype.ofEquiv _ pLabEquiv.symm
private instance : Inhabited PLab := ⟨.decodeX⟩

section PwppMachine

variable {f : List Bool → List Bool}
variable (Mf : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq Mf.tm.K := Mf.tm.kDecidableEq
local instance : Fintype Mf.tm.K := Mf.tm.kFin
local instance : Fintype Mf.tm.Λ := Mf.tm.ΛFin
local instance : Fintype Mf.tm.σ := Mf.tm.σFin
local instance : Fintype (Mf.tm.Γ Mf.tm.k₀) := Mf.tm.Γk₀Fin

private abbrev PK := PPK ⊕ Mf.tm.K
private abbrev PΓ : PK Mf → Type
  | .inl _ => Bool
  | .inr k => Mf.tm.Γ k
private abbrev PΛ := PLab ⊕ Mf.tm.Λ
private abbrev Pσ := Option Bool ⊕ Mf.tm.σ

private def pOpt : Pσ Mf → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMfStmt :
    TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ → TM2.Stmt (PΓ Mf) (PΛ Mf) (Pσ Mf)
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

private def emitBitMf (b : Bool) (q : TM2.Stmt (PΓ Mf) (PΛ Mf) (Pσ Mf)) :
    TM2.Stmt (PΓ Mf) (PΛ Mf) (Pσ Mf) :=
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun b) <|
  .push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) q

open Turing.TM2.Stmt in
private noncomputable def pwppProg : PΛ Mf → TM2.Stmt (PΓ Mf) (PΛ Mf) (Pσ Mf)
  | .inr l => liftMfStmt Mf (Mf.tm.m l)
  -- Phase 0: decode `bitEncode x` onto `inp = x`
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (pOpt Mf v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (load (fun _ => .inl none) (goto fun _ => .inl .revX))
  | .inl .revX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .inp) (fun v => (pOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revX))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseN))
  -- Phase 1: parse `n ≥ 1`, initializing `nStk = 1^n`, `lStk = 1^(2n)`
  | .inl .parseN =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (branch (fun v => (pOpt Mf v).getD false)
        (push (.inl .nStk) (fun _ => true) <|
         push (.inl .lStk) (fun _ => true) <|
         push (.inl .lStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseN))
        (peek (.inl .nStk) (fun _ o => .inl o) <|
         branch (fun v => (pOpt Mf v).isSome)
           (load (fun _ => .inl none) (goto fun _ => .inl .parseG))
           (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  -- Phase 2: parse `g`, setting `gStk = 1^g`, `lStk = 1^(2n+g)`, `cntStk = 1^(2g)`
  | .inl .parseG =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (branch (fun v => (pOpt Mf v).getD false)
        (push (.inl .gStk) (fun _ => true) <|
         push (.inl .lStk) (fun _ => true) <|
         push (.inl .cntStk) (fun _ => true) <|
         push (.inl .cntStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseG))
        (load (fun _ => .inl none) (goto fun _ => .inl .parseGates)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  -- Phase 3: copy `2g` unary integers onto `gatesStk`
  | .inl .parseGates =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .copyGateNat))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseOuts))
  | .inl .copyGateNat =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (branch (fun v => (pOpt Mf v).getD false)
        (push (.inl .gatesStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .copyGateNat))
        (push (.inl .gatesStk) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseGates)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  -- Phase 4: parse `n` output indices, bumping `i = L` to `L + 1`, onto `outsStk`
  | .inl .parseOuts =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .cntStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .readOutNat))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitStart))
  | .inl .readOutNat =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (branch (fun v => (pOpt Mf v).getD false)
        (push (.inl .idxStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .readOutNat))
        (load (fun _ => .inl none) (goto fun _ => .inl .cmpOutL)))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .cmpOutL =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       pop (.inl .lStk) (fun _ o => .inl o) <|
       branch (fun v => (pOpt Mf v).isSome)
         (push (.inl .tmp2) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl .cmpOutL))
         (load (fun _ => .inl none) (goto fun _ => .inl .restL)))
      (peek (.inl .lStk) (fun _ o => .inl o) <|
       branch (fun v => (pOpt Mf v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .restL))
         (push (.inl .tmp1) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl .restL)))
  | .inl .restL =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .lStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restL))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOutIdx1))
  | .inl .emitOutIdx1 =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .outsStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOutIdx1))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOutIdx2))
  | .inl .emitOutIdx2 =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .outsStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOutIdx2))
      (push (.inl .outsStk) (fun _ => false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .parseOuts))
  -- Phase 5: emit `bitEncode (pwppToPpp x)` in reverse onto `Mf.tm.k₀`
  | .inl .emitStart =>
    pop (.inl .cntStk) (fun _ _ => .inl none) <|
    goto fun _ => .inl .emitPadLoop
  | .inl .emitPadLoop =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       emitBitMf Mf false <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitPadL))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOuts))
  | .inl .emitPadL =>
    pop (.inl .lStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitPadL))
      (load (fun _ => .inl none) (goto fun _ => .inl .restLPad))
  | .inl .restLPad =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .lStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restLPad))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitPadLoop))
  | .inl .emitOuts =>
    pop (.inl .outsStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
       push (.inr Mf.tm.k₀) (fun v => Mf.inputAlphabet.invFun ((pOpt Mf v).getD false)) <|
       push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOuts))
      (push (.inl .cntStk) (fun _ => true) <|
       push (.inl .cntStk) (fun _ => true) <|
       push (.inl .cntStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitThreeLoop))
  | .inl .emitThreeLoop =>
    pop (.inl .cntStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (emitBitMf Mf false <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitThreeL))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitGates))
  | .inl .emitThreeL =>
    pop (.inl .lStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitThreeL))
      (load (fun _ => .inl none) (goto fun _ => .inl .restLThree))
  | .inl .restLThree =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inl .lStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restLThree))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitThreeLoop))
  | .inl .emitGates =>
    pop (.inl .gatesStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
       push (.inr Mf.tm.k₀) (fun v => Mf.inputAlphabet.invFun ((pOpt Mf v).getD false)) <|
       push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitGates))
      (emitBitMf Mf false <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitG))
  | .inl .emitG =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitG))
      (emitBitMf Mf false <|
       emitBitMf Mf true <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitN))
  | .inl .emitN =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (emitBitMf Mf true <|
       emitBitMf Mf true <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitN))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  -- Phase 6: drain all 10 working stacks (leaving `Mf`'s output stack intact) and halt
  | .inl (.drainAll idx) =>
    pop (.inl (ppkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (pOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll idx)))
      (if h : idx.val < 9 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨idx.val + 1, by omega⟩))
      else
        load (fun _ => .inl none) halt)

private noncomputable abbrev pwppTM : FinTM2 where
  K := PK Mf
  k₀ := .inl .inp
  k₁ := .inr Mf.tm.k₁
  Γ := PΓ Mf
  Λ := PΛ Mf
  main := .inl .decodeX
  σ := Pσ Mf
  initialState := .inl none
  m := pwppProg Mf

private abbrev PCfg := TM2.Cfg (PΓ Mf) (PΛ Mf) (Pσ Mf)

private def mkPStk (st : PPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ k : PK Mf, List (PΓ Mf k)
  | .inl k => st.get k
  | .inr k => sf k

private def empMf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) := fun _ => []

private def mfK0Stk (l : List (Mf.tm.Γ Mf.tm.k₀)) : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) :=
  @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (empMf Mf) Mf.tm.k₀ l

private def mkPCfg (l : Option (PΛ Mf)) (v : Pσ Mf) (st : PPreStks)
    (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) : PCfg Mf :=
  ⟨l, v, mkPStk Mf st sf⟩

@[simp] private lemma mkPStk_inl (st : PPreStks) (sf) (k : PPK) :
    mkPStk Mf st sf (.inl k) = st.get k := rfl

@[simp] private lemma mkPStk_inr (st : PPreStks) (sf) (k : Mf.tm.K) :
    mkPStk Mf st sf (.inr k) = sf k := rfl

@[simp] private lemma update_mkPStk_inl (st : PPreStks) (sf) (k : PPK) (val : List Bool) :
    Function.update (mkPStk Mf st sf) (.inl k) val = mkPStk Mf (st.set k val) sf := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkPStk_inr (st : PPreStks) (sf) (k : Mf.tm.K) (val : List (Mf.tm.Γ k)) :
    Function.update (mkPStk Mf st sf) (.inr k) val =
    mkPStk Mf st (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf k val) := by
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

private noncomputable def pStepIter (t : ℕ) (cfg : PCfg Mf) : Option (PCfg Mf) :=
  (fun o => Option.bind o (TM2.step (pwppProg Mf)))^[t] (some cfg)

private lemma pStepIter_succ (t : ℕ) (cfg cfg' : PCfg Mf)
    (h : TM2.step (pwppProg Mf) cfg = some cfg') :
    pStepIter Mf (t + 1) cfg = pStepIter Mf t cfg' := by
  unfold pStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : PCfg Mf} {res : Option (PCfg Mf)}
    (h1 : pStepIter Mf t1 cfg = some cfg1) (h2 : pStepIter Mf t2 cfg1 = res) :
    pStepIter Mf (t1 + t2) cfg = res := by
  unfold pStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMfCfg (st : PPreStks) (cfg : Mf.tm.Cfg) : PCfg Mf :=
  match cfg.l with
  | some l => mkPCfg Mf (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkPCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st cfg.stk

private lemma stepAux_liftMfStmt (st : PPreStks)
    (s : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ)
    (v : Mf.tm.σ) (S : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    TM2.stepAux (liftMfStmt Mf s) (.inr v) (mkPStk Mf st S) =
    liftMfCfg Mf st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkPStk_inr, update_mkPStk_inr]
    have hfun : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq S k (g v :: S k) =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) (Classical.decEq Mf.tm.K) S k (g v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkPStk_inr]; exact ih (g v (S k).head?) S
  | pop k g s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkPStk_inr, update_mkPStk_inr]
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
  | goto g => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkPCfg]
  | halt => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkPCfg]

private lemma run_Mf_iter (st : PPreStks) :
    ∀ (t : ℕ) (cfg cfg' : Mf.tm.Cfg),
      (fun o => Option.bind o Mf.tm.step)^[t] (some cfg) = some cfg' →
      pStepIter Mf t (liftMfCfg Mf st cfg) = some (liftMfCfg Mf st cfg') := by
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
        have hstep : TM2.step (pwppProg Mf) (liftMfCfg Mf st ⟨some l, v, S⟩) =
            some (liftMfCfg Mf st cfg1) := by
          simp only [liftMfCfg, TM2.step, pwppProg, mkPCfg]
          rw [stepAux_liftMfStmt]
          have hst' : some (TM2.stepAux (Mf.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [pStepIter_succ Mf t _ _ hstep]
        exact ih cfg1 cfg' h


private lemma run_drainOne (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) (idx : Fin 10) :
    ∀ (l : List Bool) (st : PPreStks),
      st.get (ppkOfFin idx) = l →
      pStepIter Mf l.length
        (mkPCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
      some (mkPCfg Mf (some (.inl (.drainAll idx))) (.inl none) (st.set (ppkOfFin idx) []) sf) := by
  intro l; induction l with
  | nil =>
    intro st hget
    have hset : st.set (ppkOfFin idx) [] = st := by rw [← hget, PPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st hget
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
      some (mkPCfg Mf (some (.inl (.drainAll idx))) (.inl none) (st.set (ppkOfFin idx) t) sf) := by
      simp only [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, mkPStk_inl, update_mkPStk_inl,
        hget, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    rw [List.length_cons, pStepIter_succ Mf t.length _ _ hst]
    have hrec := ih (st.set (ppkOfFin idx) t) (PPreStks.get_set_self st _ t)
    simpa only [PPreStks.set_set_self] using hrec

private lemma step_drainNext (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k))
    (idx : Fin 10) (h : idx.val < 9) (st : PPreStks) (hget : st.get (ppkOfFin idx) = []) :
    pStepIter Mf 1 (mkPCfg Mf (some (.inl (.drainAll idx))) (.inl none) st sf) =
    some (mkPCfg Mf (some (.inl (.drainAll ⟨idx.val + 1, by omega⟩))) (.inl none) st sf) := by
  refine pStepIter_succ Mf 0 _ _ ?_
  have hset : st.set (ppkOfFin idx) [] = st := by rw [← hget, PPreStks.set_get_self]
  simp only [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, mkPStk_inl, update_mkPStk_inl,
    hget, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, dif_pos h, hset]

private lemma run_drainAll (out : List (Mf.tm.Γ Mf.tm.k₁)) (st : PPreStks) :
    pStepIter Mf (st.totalLen + 10)
      (mkPCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (empMf Mf) Mf.tm.k₁ out)) =
    some (haltList (pwppTM Mf) out) := by
  set sf := @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
    (empMf Mf) Mf.tm.k₁ out
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  let st0 : PPreStks :=
    { inp := s0, nStk := s1, gStk := s2, lStk := s3, cntStk := s4,
      gatesStk := s5, outsStk := s6, idxStk := s7, tmp1 := s8, tmp2 := s9 }
  let st1 : PPreStks := { st0 with inp := [] }
  let st2 : PPreStks := { st1 with nStk := [] }
  let st3 : PPreStks := { st2 with gStk := [] }
  let st4 : PPreStks := { st3 with lStk := [] }
  let st5 : PPreStks := { st4 with cntStk := [] }
  let st6 : PPreStks := { st5 with gatesStk := [] }
  let st7 : PPreStks := { st6 with outsStk := [] }
  let st8 : PPreStks := { st7 with idxStk := [] }
  let st9 : PPreStks := { st8 with tmp1 := [] }
  have d0 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨0, by decide⟩ s0 st0 rfl)
    (step_drainNext Mf sf ⟨0, by decide⟩ (by decide) st1 rfl)
  have d1 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨1, by decide⟩ s1 st1 rfl)
    (step_drainNext Mf sf ⟨1, by decide⟩ (by decide) st2 rfl)
  have d2 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨2, by decide⟩ s2 st2 rfl)
    (step_drainNext Mf sf ⟨2, by decide⟩ (by decide) st3 rfl)
  have d3 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨3, by decide⟩ s3 st3 rfl)
    (step_drainNext Mf sf ⟨3, by decide⟩ (by decide) st4 rfl)
  have d4 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨4, by decide⟩ s4 st4 rfl)
    (step_drainNext Mf sf ⟨4, by decide⟩ (by decide) st5 rfl)
  have d5 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨5, by decide⟩ s5 st5 rfl)
    (step_drainNext Mf sf ⟨5, by decide⟩ (by decide) st6 rfl)
  have d6 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨6, by decide⟩ s6 st6 rfl)
    (step_drainNext Mf sf ⟨6, by decide⟩ (by decide) st7 rfl)
  have d7 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨7, by decide⟩ s7 st7 rfl)
    (step_drainNext Mf sf ⟨7, by decide⟩ (by decide) st8 rfl)
  have d8 := pStepIter_trans Mf
    (run_drainOne Mf sf ⟨8, by decide⟩ s8 st8 rfl)
    (step_drainNext Mf sf ⟨8, by decide⟩ (by decide) st9 rfl)
  have d9a := run_drainOne Mf sf ⟨9, by decide⟩ s9 st9 rfl
  have d9b : pStepIter Mf 1
      (mkPCfg Mf (some (.inl (.drainAll ⟨9, by decide⟩))) (.inl none) {} sf) =
      some (haltList (pwppTM Mf) out) := by
    refine pStepIter_succ Mf 0 _ _ ?_
    simp only [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, mkPStk_inl, update_mkPStk_inl,
      ppkOfFin, PPreStks.get, PPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, pwppTM]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = Mf.tm.k₁
      · subst h; simp [mkPStk, sf]
      · simp [mkPStk, sf, empMf, h]
  have d9 := pStepIter_trans Mf d9a d9b
  have c1 := pStepIter_trans Mf d0 d1
  have c2 := pStepIter_trans Mf c1 d2
  have c3 := pStepIter_trans Mf c2 d3
  have c4 := pStepIter_trans Mf c3 d4
  have c5 := pStepIter_trans Mf c4 d5
  have c6 := pStepIter_trans Mf c5 d6
  have c7 := pStepIter_trans Mf c6 d7
  have c8 := pStepIter_trans Mf c7 d8
  have c9 := pStepIter_trans Mf c8 d9
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) + (s7.length + 1) +
        (s8.length + 1) + (s9.length + 1) = st0.totalLen + 10 := by
    dsimp only [st0, PPreStks.totalLen]; omega
  rw [← hsum]; exact c9

private lemma run_Mf_and_drain (st : PPreStks) (y : List Bool) :
    ∃ t ≤ Mf.time.eval (bitEncode y).length + st.totalLen + 10,
      pStepIter Mf t
        (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode y)))) =
      some (haltList (pwppTM Mf) (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) := by
  have hmf := Mf.outputsFun y
  have hinit :
      mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode y))) =
      liftMfCfg Mf st (initList Mf.tm (List.map Mf.inputAlphabet.invFun (bitEncode y))) := by
    dsimp only [liftMfCfg, initList, mkPCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkPStk, mfK0Stk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have hhalt :
      liftMfCfg Mf st (haltList Mf.tm (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) =
      mkPCfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st
        (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
          (empMf Mf) Mf.tm.k₁ (List.map Mf.outputAlphabet.invFun (bitEncode (f y)))) := by
    dsimp only [liftMfCfg, haltList, mkPCfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkPStk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMf := run_Mf_iter Mf st hmf.steps _ _ hmf.evals_in_steps
  dsimp only [bitEncode] at hinit hhalt
  rw [← hinit, hhalt] at sMf
  have sDr := run_drainAll Mf (List.map Mf.outputAlphabet.invFun (bitEncode (f y))) st
  dsimp only [bitEncode] at sDr
  have sFull := pStepIter_trans Mf sMf sDr
  refine ⟨hmf.steps + (st.totalLen + 10), ?_, sFull⟩
  have hle := hmf.steps_le_m
  dsimp only [bitEncode] at hle ⊢
  omega

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      pStepIter Mf (x.length + 1)
        (mkPCfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode x, tmp1 := acc } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .revX)) (.inl none)
        { inp := [], tmp1 := x.reverse ++ acc } (empMf Mf)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, bitEncode_list_nil,
      PPreStks.get, PPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), tmp1 := acc } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, bitEncode_list_cons,
        PPreStks.get, PPreStks.set]
    rw [pStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revX :
    ∀ (l acc : List Bool),
      pStepIter Mf (l.length + 1)
        (mkPCfg Mf (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := l } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .parseN)) (.inl none)
        { inp := l.reverse ++ acc, tmp1 := [] } (empMf Mf)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .revX)) (.inl none)
          { inp := acc, tmp1 := b :: t } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .revX)) (.inl none)
        { inp := b :: acc, tmp1 := t } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
    rw [pStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseN :
    ∀ (bs : List Bool) (a : ℕ),
      match pUnary bs with
      | none =>
        ∃ (t : ℕ) (st : PPreStks),
          t ≤ bs.length + 1 ∧ st.totalLen ≤ 3 * (bs.length + a) ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, nStk := List.replicate a true, lStk := List.replicate (2 * a) true }
              (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
      | some (n, rest) =>
        if n + a = 0 then
          ∃ (t : ℕ) (st : PPreStks),
            t ≤ bs.length + 1 ∧ st.totalLen ≤ 3 * (bs.length + a) ∧
            pStepIter Mf t
              (mkPCfg Mf (some (.inl .parseN)) (.inl none)
                { inp := bs, nStk := List.replicate a true, lStk := List.replicate (2 * a) true }
                (empMf Mf)) =
            some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
        else
          pStepIter Mf (n + 1)
            (mkPCfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, nStk := List.replicate a true, lStk := List.replicate (2 * a) true }
              (empMf Mf)) =
          some (mkPCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := rest, nStk := List.replicate (n + a) true,
              lStk := List.replicate (2 * (n + a)) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro a
    dsimp only [pUnary]
    refine ⟨1, { nStk := List.replicate a true, lStk := List.replicate (2 * a) true },
      by simp, by dsimp only [PPreStks.totalLen]; simp; omega, pStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b r ih =>
    intro a
    cases b with
    | false =>
      change (if 0 + a = 0 then _ else _)
      cases a with
      | zero =>
        rw [if_pos rfl]
        refine ⟨1, { inp := r }, by simp, by dsimp only [PPreStks.totalLen]; simp; omega,
          pStepIter_succ Mf 0 _ _ ?_⟩
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
      | succ a =>
        rw [if_neg (by omega)]
        rw [show 0 + 1 = 1 from rfl, zero_add]
        refine pStepIter_succ Mf 0 _ _ ?_
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
    | true =>
      have hst : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .parseN)) (.inl none)
            { inp := true :: r, nStk := List.replicate a true,
              lStk := List.replicate (2 * a) true } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .parseN)) (.inl none)
          { inp := r, nStk := List.replicate (a + 1) true,
            lStk := List.replicate (2 * (a + 1)) true } (empMf Mf)) := by
        rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega]
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      have hu1 : pUnary (true :: r) = (pUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : pUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st, ht, hlen, hrun⟩
        refine ⟨t + 1, st, by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [pStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        have hnz1 : pr.1 + (a + 1) ≠ 0 := by omega
        have hnz2 : pr.1 + 1 + a ≠ 0 := by omega
        rw [if_neg hnz1] at hrec
        rw [if_neg hnz2]
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, pStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (a + 1) = pr.1 + 1 + a by omega]

private lemma run_parseG (n : ℕ) :
    ∀ (bs : List Bool) (g : ℕ),
      match pUnary bs with
      | none =>
        ∃ (t : ℕ) (st : PPreStks),
          t ≤ bs.length + 1 ∧ st.totalLen ≤ 3 * n + 4 * (bs.length + g) ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .parseG)) (.inl none)
              { inp := bs, nStk := List.replicate n true, gStk := List.replicate g true,
                lStk := List.replicate (2 * n + g) true, cntStk := List.replicate (2 * g) true }
              (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st (empMf Mf))
      | some (k, rest) =>
        pStepIter Mf (k + 1)
          (mkPCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := bs, nStk := List.replicate n true, gStk := List.replicate g true,
              lStk := List.replicate (2 * n + g) true, cntStk := List.replicate (2 * g) true }
            (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
          { inp := rest, nStk := List.replicate n true, gStk := List.replicate (k + g) true,
            lStk := List.replicate (2 * n + (k + g)) true,
            cntStk := List.replicate (2 * (k + g)) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro g; dsimp only [pUnary]
    refine ⟨1,
      { nStk := List.replicate n true
        gStk := List.replicate g true
        lStk := List.replicate (2 * n + g) true
        cntStk := List.replicate (2 * g) true },
      by simp, by dsimp only [PPreStks.totalLen]; simp; omega, pStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b r ih =>
    intro g
    cases b with
    | false =>
      change pStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, zero_add]
      refine pStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
    | true =>
      have hst : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .parseG)) (.inl none)
            { inp := true :: r, nStk := List.replicate n true, gStk := List.replicate g true,
              lStk := List.replicate (2 * n + g) true, cntStk := List.replicate (2 * g) true }
            (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .parseG)) (.inl none)
          { inp := r, nStk := List.replicate n true, gStk := List.replicate (g + 1) true,
            lStk := List.replicate (2 * n + (g + 1)) true,
            cntStk := List.replicate (2 * (g + 1)) true } (empMf Mf)) := by
        rw [show 2 * n + (g + 1) = (2 * n + g) + 1 by omega,
          show 2 * (g + 1) = (2 * g + 1) + 1 by omega]
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
      have hrec := ih (g + 1)
      have hu1 : pUnary (true :: r) = (pUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : pUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st, ht, hlen, hrun⟩
        refine ⟨t + 1, st, by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [pStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, pStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (g + 1) = pr.1 + 1 + g by omega]

private lemma run_copyGateNat (st : PPreStks) :
    ∀ (bs acc : List Bool),
      match pUnary bs with
      | none =>
        ∃ (t : ℕ) (st' : PPreStks),
          t ≤ bs.length + 1 ∧ st'.totalLen ≤ st.totalLen + bs.length + acc.length ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
              { st with
                inp := bs
                gatesStk := acc } (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (a, rest) =>
        pStepIter Mf (a + 1)
          (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
            { st with
              inp := bs
              gatesStk := acc } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
          { st with
            inp := rest
            gatesStk := (pEncUnary a).reverse ++ acc } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro acc; dsimp only [pUnary]
    refine ⟨1, { st with inp := [], gatesStk := acc }, by simp,
      by dsimp only [PPreStks.totalLen]; simp; omega, pStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b r ih =>
    intro acc
    cases b with
    | false =>
      change pStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, pEncUnary_append_rev, List.replicate_zero, List.singleton_append]
      refine pStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
    | true =>
      have hst : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
            { st with
              inp := true :: r
              gatesStk := acc } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
          { st with
            inp := r
            gatesStk := true :: acc } (empMf Mf)) := by
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
      have hrec := ih (true :: acc)
      have hu1 : pUnary (true :: r) = (pUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : pUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st', ht, hlen, hrun⟩
        refine ⟨t + 1, st', by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [pStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, pStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec]
        simp only [pEncUnary_append_rev, List.cons_append, replicate_true_append_cons]

private lemma run_parseGates (st : PPreStks) :
    ∀ (g : ℕ) (bs acc : List Bool),
      match pGates g bs with
      | none =>
        ∃ (t : ℕ) (st' : PPreStks),
          t ≤ bs.length + 2 * g + 2 ∧ st'.totalLen ≤ st.totalLen + bs.length + acc.length + 2 * g ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
              { st with
                inp := bs
                cntStk := List.replicate (2 * g) true
                gatesStk := acc } (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (gs, rest) =>
        pStepIter Mf ((pEncGates gs).length + 2 * g + 1)
          (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
            { st with
              inp := bs
              cntStk := List.replicate (2 * g) true
              gatesStk := acc } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .parseOuts)) (.inl none)
          { st with
            inp := rest
            cntStk := []
            gatesStk := (pEncGates gs).reverse ++ acc } (empMf Mf)) := by
  intro g; induction g with
  | zero =>
    intro bs acc
    change pStepIter Mf ((pEncGates []).length + 2 * 0 + 1) _ = some _
    simp only [pEncGates, List.flatMap_nil, List.length_nil, Nat.mul_zero, zero_add,
      List.replicate_zero, List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ g ih =>
    intro bs acc
    have hstep1 : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
          { st with
            inp := bs
            cntStk := List.replicate (2 * (g + 1)) true
            gatesStk := acc } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
        { st with
          inp := bs
          cntStk := List.replicate (2 * g + 1) true
          gatesStk := acc } (empMf Mf)) := by
      rw [show 2 * (g + 1) = (2 * g + 1) + 1 by omega]
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    have s1 : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstep1
    have hc1 := run_copyGateNat Mf { st with cntStk := List.replicate (2 * g + 1) true } bs acc
    have hpg : pGates (g + 1) bs =
        (do let (a, bs1) ← pUnary bs; let (b, bs2) ← pUnary bs1; let (gs1, bs3) ← pGates g bs2
            some ((a, b) :: gs1, bs3)) := rfl
    rw [hpg]
    cases hu1 : pUnary bs with
    | none =>
      rw [hu1] at hc1; simp only [Option.bind_eq_bind, Option.bind_none]
      rcases hc1 with ⟨t1, st1, ht1, hlen1, hrun1⟩
      refine ⟨1 + t1, st1, by omega, ?_, pStepIter_trans Mf s1 hrun1⟩
      dsimp only [PPreStks.totalLen] at hlen1 ⊢; simp at hlen1; omega
    | some p1 =>
      rw [hu1] at hc1; simp only [Option.bind_eq_bind, Option.bind_some]
      have hl1 := pUnary_len bs p1.1 p1.2 hu1
      have hstep2 : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .parseGates)) (.inl none)
            { st with
              inp := p1.2
              cntStk := List.replicate (2 * g + 1) true
              gatesStk := (pEncUnary p1.1).reverse ++ acc } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .copyGateNat)) (.inl none)
          { st with
            inp := p1.2
            cntStk := List.replicate (2 * g) true
            gatesStk := (pEncUnary p1.1).reverse ++ acc } (empMf Mf)) := by
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
      have s2 : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstep2
      have hc2 := run_copyGateNat Mf { st with cntStk := List.replicate (2 * g) true }
        p1.2 ((pEncUnary p1.1).reverse ++ acc)
      cases hu2 : pUnary p1.2 with
      | none =>
        rw [hu2] at hc2; simp only [Option.bind_none]
        rcases hc2 with ⟨t2, st2, ht2, hlen2, hrun2⟩
        refine ⟨1 + (p1.1 + 1) + 1 + t2, st2, by omega, ?_,
          pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf s1 hc1) s2) hrun2⟩
        dsimp only [PPreStks.totalLen] at hlen2 ⊢
        simp only [List.length_append, List.length_reverse, pEncUnary, List.length_replicate,
          List.length_cons, List.length_nil] at hlen2; omega
      | some p2 =>
        rw [hu2] at hc2; simp only [Option.bind_some]
        have hl2 := pUnary_len p1.2 p2.1 p2.2 hu2
        have hrec := ih p2.2 ((pEncUnary p2.1).reverse ++ ((pEncUnary p1.1).reverse ++ acc))
        cases hg : pGates g p2.2 with
        | none =>
          rw [hg] at hrec; simp only [Option.bind_none]
          rcases hrec with ⟨t3, st3, ht3, hlen3, hrun3⟩
          refine ⟨1 + (p1.1 + 1) + 1 + (p2.1 + 1) + t3, st3, by omega, ?_,
            pStepIter_trans Mf
              (pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf s1 hc1) s2) hc2)
              hrun3⟩
          simp only [List.length_append, List.length_reverse, pEncUnary, List.length_replicate,
            List.length_cons, List.length_nil] at hlen3; omega
        | some p3 =>
          rw [hg] at hrec; simp only [Option.bind_some]
          have hfull := pStepIter_trans Mf
            (pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf s1 hc1) s2) hc2)
            hrec
          have ht : 1 + (p1.1 + 1) + 1 + (p2.1 + 1) + ((pEncGates p3.1).length + 2 * g + 1) =
              (pEncGates ((p1.1, p2.1) :: p3.1)).length + 2 * (g + 1) + 1 := by
            simp only [pEncGates, List.flatMap_cons, pEncUnary, List.length_append,
              List.length_replicate, List.length_cons, List.length_nil]; omega
          have hrev : (pEncGates p3.1).reverse ++
              ((pEncUnary p2.1).reverse ++ ((pEncUnary p1.1).reverse ++ acc)) =
              (pEncGates ((p1.1, p2.1) :: p3.1)).reverse ++ acc := by
            simp only [pEncGates, List.flatMap_cons, List.reverse_append, List.append_assoc]
          rw [ht, hrev] at hfull
          exact hfull

private lemma run_readOutNat (st : PPreStks) :
    ∀ (bs : List Bool) (a : ℕ),
      match pUnary bs with
      | none =>
        ∃ (t : ℕ) (st' : PPreStks),
          t ≤ bs.length + 1 ∧ st'.totalLen ≤ st.totalLen + bs.length + a ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .readOutNat)) (.inl none)
              { st with
                inp := bs
                idxStk := List.replicate a true } (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (i, rest) =>
        pStepIter Mf (i + 1)
          (mkPCfg Mf (some (.inl .readOutNat)) (.inl none)
            { st with
              inp := bs
              idxStk := List.replicate a true } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .cmpOutL)) (.inl none)
          { st with
            inp := rest
            idxStk := List.replicate (i + a) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro a; dsimp only [pUnary]
    refine ⟨1, { st with inp := [], idxStk := List.replicate a true }, by simp,
      by dsimp only [PPreStks.totalLen]; simp; omega, pStepIter_succ Mf 0 _ _ ?_⟩
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b r ih =>
    intro a
    cases b with
    | false =>
      change pStepIter Mf (0 + 1) _ = some _
      rw [show 0 + 1 = 1 from rfl, zero_add]
      refine pStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
    | true =>
      have hst : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .readOutNat)) (.inl none)
            { st with
              inp := true :: r
              idxStk := List.replicate a true } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .readOutNat)) (.inl none)
          { st with
            inp := r
            idxStk := List.replicate (a + 1) true } (empMf Mf)) := by
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      have hu1 : pUnary (true :: r) = (pUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hu1]
      cases hr : pUnary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨t, st', ht, hlen, hrun⟩
        refine ⟨t + 1, st', by simp; omega, by simp at hlen ⊢; omega, ?_⟩
        rw [pStepIter_succ Mf t _ _ hst]; exact hrun
      | some pr =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rw [show pr.1 + 1 + 1 = (pr.1 + 1) + 1 from rfl, pStepIter_succ Mf (pr.1 + 1) _ _ hst,
          hrec, show pr.1 + (a + 1) = pr.1 + 1 + a by omega]

private lemma run_cmpOutL (st : PPreStks) :
    ∀ (i L a : ℕ),
      pStepIter Mf (min i L + 1)
        (mkPCfg Mf (some (.inl .cmpOutL)) (.inl none)
          { st with
            lStk := List.replicate L true
            idxStk := List.replicate i true
            tmp1 := List.replicate a true
            tmp2 := List.replicate a true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .restL)) (.inl none)
        { st with
          lStk := List.replicate (L - i) true
          idxStk := List.replicate (i - L - 1) true
          tmp1 := List.replicate (if i = L then L + 1 + a else if i < L then i + a else L + 1 + a) true
          tmp2 := List.replicate (min i L + a) true } (empMf Mf)) := by
  intro i; induction i with
  | zero =>
    intro L a
    cases L with
    | zero =>
      simp only [Nat.zero_min, zero_add, Nat.sub_self, ite_true, List.replicate_zero]
      refine pStepIter_succ Mf 0 _ _ ?_
      rw [show 1 + a = a + 1 by omega]
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    | succ L =>
      simp only [Nat.zero_min, zero_add, Nat.sub_zero, Nat.zero_sub, Nat.zero_ne_add_one,
        ite_false, Nat.zero_lt_succ, ite_true, List.replicate_zero]
      refine pStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
  | succ i ih =>
    intro L a
    cases L with
    | zero =>
      simp only [Nat.min_zero, zero_add, Nat.zero_sub, Nat.sub_zero, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, ite_false, Nat.not_lt_zero, List.replicate_zero]
      refine pStepIter_succ Mf 0 _ _ ?_
      rw [show 1 + a = a + 1 by omega]
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    | succ L =>
      have hst : TM2.step (pwppProg Mf)
          (mkPCfg Mf (some (.inl .cmpOutL)) (.inl none)
            { st with
              lStk := List.replicate (L + 1) true
              idxStk := List.replicate (i + 1) true
              tmp1 := List.replicate a true
              tmp2 := List.replicate a true } (empMf Mf)) =
        some (mkPCfg Mf (some (.inl .cmpOutL)) (.inl none)
          { st with
            lStk := List.replicate L true
            idxStk := List.replicate i true
            tmp1 := List.replicate (a + 1) true
            tmp2 := List.replicate (a + 1) true } (empMf Mf)) := by
        simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
          List.replicate_succ]
      rw [show min (i + 1) (L + 1) + 1 = (min i L + 1) + 1 by omega,
        pStepIter_succ Mf (min i L + 1) _ _ hst, ih L (a + 1)]
      congr 3; congr 1
      · rw [Nat.succ_sub_succ_eq_sub]
      · rw [Nat.succ_sub_succ_eq_sub]
      · by_cases h1 : i = L
        · subst h1; simp only [ite_true]; rw [show i + 1 + (a + 1) = i + 1 + 1 + a by omega]
        · have h1' : i + 1 ≠ L + 1 := by omega
          rw [if_neg h1, if_neg h1']
          by_cases h2 : i < L
          · have h2' : i + 1 < L + 1 := by omega
            rw [if_pos h2, if_pos h2', show i + (a + 1) = i + 1 + a by omega]
          · have h2' : ¬ (i + 1 < L + 1) := by omega
            rw [if_neg h2, if_neg h2', show L + 1 + (a + 1) = L + 1 + 1 + a by omega]
      · rw [show min i L + (a + 1) = min (i + 1) (L + 1) + a by omega]

private lemma run_restL (st : PPreStks) :
    ∀ (k a : ℕ),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .restL)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp2 := List.replicate k true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .emitOutIdx1)) (.inl none)
        { st with
          lStk := List.replicate (k + a) true
          tmp2 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .restL)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp2 := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .restL)) (.inl none)
        { st with
          lStk := List.replicate (a + 1) true
          tmp2 := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_emitOutIdx1 (st : PPreStks) :
    ∀ (k : ℕ) (acc : List Bool),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .emitOutIdx1)) (.inl none)
          { st with
            outsStk := acc
            idxStk := List.replicate k true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .emitOutIdx2)) (.inl none)
        { st with
          outsStk := List.replicate k true ++ acc
          idxStk := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro acc; simp only [zero_add, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitOutIdx1)) (.inl none)
          { st with
            outsStk := acc
            idxStk := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .emitOutIdx1)) (.inl none)
        { st with
          outsStk := true :: acc
          idxStk := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst, ih (true :: acc),
      replicate_true_append_cons]

private lemma run_emitOutIdx2 (st : PPreStks) :
    ∀ (k : ℕ) (acc : List Bool),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .emitOutIdx2)) (.inl none)
          { st with
            outsStk := acc
            tmp1 := List.replicate k true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .parseOuts)) (.inl none)
        { st with
          outsStk := false :: (List.replicate k true ++ acc)
          tmp1 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro acc; simp only [zero_add, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitOutIdx2)) (.inl none)
          { st with
            outsStk := acc
            tmp1 := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .emitOutIdx2)) (.inl none)
        { st with
          outsStk := true :: acc
          tmp1 := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst, ih (true :: acc),
      replicate_true_append_cons]

private lemma run_parseOuts (st : PPreStks) (L : ℕ) :
    ∀ (k c : ℕ) (bs acc : List Bool),
      match pNats k bs with
      | none =>
        ∃ (t : ℕ) (st' : PPreStks),
          t ≤ 2 * bs.length + k * (2 * L + 8) + 2 ∧
          st'.totalLen ≤ st.totalLen + k + c + L + bs.length + acc.length + k ∧
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .parseOuts)) (.inl none)
              { st with
                inp := bs
                nStk := List.replicate k true
                lStk := List.replicate L true
                cntStk := List.replicate c true
                outsStk := acc
                idxStk := []
                tmp1 := []
                tmp2 := [] } (empMf Mf)) =
          some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) st' (empMf Mf))
      | some (os, rest) =>
        ∃ t ≤ 2 * (pEncNats os).length + k * (2 * L + 8) + 1,
          pStepIter Mf t
            (mkPCfg Mf (some (.inl .parseOuts)) (.inl none)
              { st with
                inp := bs
                nStk := List.replicate k true
                lStk := List.replicate L true
                cntStk := List.replicate c true
                outsStk := acc
                idxStk := []
                tmp1 := []
                tmp2 := [] } (empMf Mf)) =
          some (mkPCfg Mf (some (.inl .emitStart)) (.inl none)
            { st with
              inp := rest
              nStk := []
              lStk := List.replicate L true
              cntStk := List.replicate (k + c) true
              outsStk := (pEncNats (os.map (fun i => if i = L then L + 1 else i))).reverse ++ acc
              idxStk := []
              tmp1 := []
              tmp2 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro c bs acc
    change ∃ t ≤ _, pStepIter Mf t _ = some _
    refine ⟨1, by omega, ?_⟩
    simp only [zero_add, List.replicate_zero, List.map_nil, pEncNats, List.flatMap_nil,
      List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro c bs acc
    have hstep0 : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .parseOuts)) (.inl none)
          { st with
            inp := bs
            nStk := List.replicate (k + 1) true
            lStk := List.replicate L true
            cntStk := List.replicate c true
            outsStk := acc
            idxStk := []
            tmp1 := []
            tmp2 := [] } (empMf Mf)) =
      some (mkPCfg Mf (some (.inl .readOutNat)) (.inl none)
        { st with
          inp := bs
          nStk := List.replicate k true
          lStk := List.replicate L true
          cntStk := List.replicate (c + 1) true
          outsStk := acc
          idxStk := []
          tmp1 := []
          tmp2 := [] } (empMf Mf)) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    have s0 : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstep0
    set st1 : PPreStks :=
      { st with
        nStk := List.replicate k true
        lStk := List.replicate L true
        cntStk := List.replicate (c + 1) true
        outsStk := acc
        tmp1 := []
        tmp2 := [] }
    have hread := run_readOutNat Mf st1 bs 0
    simp only [add_zero, List.replicate_zero] at hread
    have hpn : pNats (k + 1) bs =
        (do let (i, bs1) ← pUnary bs; let (as, bs2) ← pNats k bs1; some (i :: as, bs2)) := rfl
    rw [hpn]
    cases hu : pUnary bs with
    | none =>
      rw [hu] at hread; simp only [Option.bind_eq_bind, Option.bind_none]
      rcases hread with ⟨tr, stF, htr, hlenF, hrunR⟩
      refine ⟨1 + tr, stF, by omega, ?_, pStepIter_trans Mf s0 hrunR⟩
      dsimp only [st1, PPreStks.totalLen] at hlenF ⊢
      simp only [List.length_nil, List.length_replicate] at hlenF; omega
    | some p1 =>
      rw [hu] at hread; simp only [Option.bind_eq_bind, Option.bind_some]
      have hl1 := pUnary_len bs p1.1 p1.2 hu
      set i := p1.1
      set st2 : PPreStks := { st1 with inp := p1.2 }
      have hcmp := run_cmpOutL Mf st2 i L 0
      simp only [add_zero, List.replicate_zero] at hcmp
      set m1 := if i = L then L + 1 else if i < L then i else L + 1
      have hrest := run_restL Mf
        { st2 with
          idxStk := List.replicate (i - L - 1) true
          tmp1 := List.replicate m1 true } (min i L) (L - i)
      have hLsum : min i L + (L - i) = L := by omega
      rw [hLsum] at hrest
      have he1 := run_emitOutIdx1 Mf
        { st2 with
          lStk := List.replicate L true
          tmp1 := List.replicate m1 true
          tmp2 := [] } (i - L - 1) acc
      have he2 := run_emitOutIdx2 Mf
        { st2 with
          lStk := List.replicate L true
          idxStk := []
          tmp2 := [] } m1 (List.replicate (i - L - 1) true ++ acc)
      have htot_true : m1 + (i - L - 1) = if i = L then L + 1 else i := by
        dsimp only [m1]
        by_cases h1 : i = L
        · subst h1; simp
        · simp only [h1, ite_false]
          by_cases h2 : i < L
          · rw [if_pos h2]; omega
          · rw [if_neg h2]; omega
      have houts_eq :
          false :: (List.replicate m1 true ++ (List.replicate (i - L - 1) true ++ acc)) =
          (pEncUnary (if i = L then L + 1 else i)).reverse ++ acc := by
        rw [← List.append_assoc, List.replicate_append_replicate, htot_true,
          pEncUnary_append_rev, List.cons_append]
      rw [houts_eq] at he2
      have sOne := pStepIter_trans Mf
        (pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf s0 hread) hcmp) hrest)
        (pStepIter_trans Mf he1 he2)
      set acc' := (pEncUnary (if i = L then L + 1 else i)).reverse ++ acc
      have hm_sum : m1 + (i - L - 1) ≤ i + 1 := by
        rw [htot_true]; split_ifs <;> omega
      have hmin_le : min i L ≤ L := Nat.min_le_right i L
      have hmul_k : (k + 1) * (2 * L + 8) = k * (2 * L + 8) + (2 * L + 8) := by ring
      have hrec := ih (c + 1) p1.2 acc'
      cases hn : pNats k p1.2 with
      | none =>
        rw [hn] at hrec; simp only [Option.bind_none]
        rcases hrec with ⟨tRec, stF, htRec, hlenF, hrunRec⟩
        refine ⟨_, stF, ?_, ?_, pStepIter_trans Mf sOne hrunRec⟩
        · omega
        · have hacc'_len : acc'.length ≤ i + 2 + acc.length := by
            dsimp only [acc', pEncUnary]
            simp only [List.length_append, List.length_reverse, List.length_replicate,
              List.length_cons, List.length_nil]
            split_ifs <;> omega
          omega
      | some p2 =>
        rw [hn] at hrec; simp only [Option.bind_some]
        rcases hrec with ⟨tRec, htRec, hrunRec⟩
        have hfull := pStepIter_trans Mf sOne hrunRec
        have hcc : k + (c + 1) = k + 1 + c := by omega
        have hrev_all :
            (pEncNats (p2.1.map (fun j => if j = L then L + 1 else j))).reverse ++ acc' =
            (pEncNats ((i :: p2.1).map (fun j => if j = L then L + 1 else j))).reverse ++ acc := by
          dsimp only [acc', pEncNats]
          simp only [List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
        rw [hcc, hrev_all] at hfull
        refine ⟨_, ?_, hfull⟩
        have hlen_os : (pEncNats (i :: p2.1)).length = i + 1 + (pEncNats p2.1).length := by
          simp only [pEncNats, List.flatMap_cons, pEncUnary, List.length_append,
            List.length_replicate, List.length_cons, List.length_nil]
        omega

private lemma pEncNats_replicate_succ_right (k L : ℕ) :
    pEncNats (List.replicate k L) ++ pEncUnary L = pEncNats (List.replicate (k + 1) L) := by
  induction k with
  | zero => simp [pEncNats]
  | succ k ih =>
    simp only [List.replicate_succ, pEncNats, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [ih]

private lemma run_emitPadL (st : PPreStks) :
    ∀ (k a : ℕ) (acc : List Bool),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .emitPadL)) (.inl none)
          { st with
            lStk := List.replicate k true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .restLPad)) (.inl none)
        { st with
          lStk := []
          tmp1 := List.replicate (k + a) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate k true ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro a acc; simp only [zero_add, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitPadL)) (.inl none)
          { st with
            lStk := List.replicate (k + 1) true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitPadL)) (.inl none)
        { st with
          lStk := List.replicate k true
          tmp1 := List.replicate (a + 1) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst,
      ih (a + 1) (true :: acc), show k + (a + 1) = k + 1 + a by omega, replicate_true_append_cons]

private lemma run_restLPad (st : PPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ (k a : ℕ),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .restLPad)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp1 := List.replicate k true } sf) =
      some (mkPCfg Mf (some (.inl .emitPadLoop)) (.inl none)
        { st with
          lStk := List.replicate (k + a) true
          tmp1 := [] } sf) := by
  intro k; induction k with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .restLPad)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp1 := List.replicate (k + 1) true } sf) =
      some (mkPCfg Mf (some (.inl .restLPad)) (.inl none)
        { st with
          lStk := List.replicate (a + 1) true
          tmp1 := List.replicate k true } sf) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_emitPadLoop (st : PPreStks) (L : ℕ) :
    ∀ (k a : ℕ) (acc : List Bool),
      pStepIter Mf (k * (2 * L + 3) + 1)
        (mkPCfg Mf (some (.inl .emitPadLoop)) (.inl none)
          { st with
            nStk := List.replicate a true
            lStk := List.replicate L true
            cntStk := List.replicate k true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitOuts)) (.inl none)
        { st with
          nStk := List.replicate (k + a) true
          lStk := List.replicate L true
          cntStk := []
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun
          (bitEncode (pEncNats (List.replicate k L) ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro a acc
    simp only [Nat.zero_mul, zero_add, List.replicate_zero, pEncNats, List.flatMap_nil,
      List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a acc
    have hstep0 : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitPadLoop)) (.inl none)
          { st with
            nStk := List.replicate a true
            lStk := List.replicate L true
            cntStk := List.replicate (k + 1) true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitPadL)) (.inl none)
        { st with
          nStk := List.replicate (a + 1) true
          lStk := List.replicate L true
          cntStk := List.replicate k true
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (false :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    have s0 : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstep0
    have sL := run_emitPadL Mf
      { st with
        nStk := List.replicate (a + 1) true
        cntStk := List.replicate k true } L 0 (false :: acc)
    simp only [add_zero, List.replicate_zero] at sL
    have sR := run_restLPad Mf
      { st with
        nStk := List.replicate (a + 1) true
        cntStk := List.replicate k true }
      (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate L true ++ false :: acc))))
      L 0
    simp only [add_zero, List.replicate_zero] at sR
    have h1 := pStepIter_trans Mf (pStepIter_trans Mf s0 sL) sR
    have henc : List.replicate L true ++ false :: acc = pEncUnary L ++ acc := by
      simp [pEncUnary]
    rw [henc] at h1
    have hfull := pStepIter_trans Mf h1 (ih (a + 1) (pEncUnary L ++ acc))
    have ht : 1 + (L + 1) + (L + 1) + (k * (2 * L + 3) + 1) = (k + 1) * (2 * L + 3) + 1 := by ring
    have ha : k + (a + 1) = k + 1 + a := by omega
    have hrep : pEncNats (List.replicate k L) ++ (pEncUnary L ++ acc) =
        pEncNats (List.replicate (k + 1) L) ++ acc := by
      rw [← List.append_assoc, pEncNats_replicate_succ_right]
    rw [ht, ha, hrep] at hfull
    exact hfull

private lemma run_emitOuts (st : PPreStks) :
    ∀ (l acc : List Bool),
      pStepIter Mf (l.length + 1)
        (mkPCfg Mf (some (.inl .emitOuts)) (.inl none)
          { st with
            cntStk := []
            outsStk := l }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitThreeLoop)) (.inl none)
        { st with
          cntStk := List.replicate 3 true
          outsStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (l.reverse ++ acc))))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitOuts)) (.inl none)
          { st with
            cntStk := []
            outsStk := b :: t }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitOuts)) (.inl none)
        { st with
          cntStk := []
          outsStk := t }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        bitEncode_list_cons]
    rw [pStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitThreeL (st : PPreStks) :
    ∀ (k a : ℕ) (acc : List Bool),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .emitThreeL)) (.inl none)
          { st with
            lStk := List.replicate k true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .restLThree)) (.inl none)
        { st with
          lStk := []
          tmp1 := List.replicate (k + a) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate k true ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro a acc; simp only [zero_add, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitThreeL)) (.inl none)
          { st with
            lStk := List.replicate (k + 1) true
            tmp1 := List.replicate a true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitThreeL)) (.inl none)
        { st with
          lStk := List.replicate k true
          tmp1 := List.replicate (a + 1) true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst,
      ih (a + 1) (true :: acc), show k + (a + 1) = k + 1 + a by omega, replicate_true_append_cons]

private lemma run_restLThree (st : PPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ (k a : ℕ),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .restLThree)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp1 := List.replicate k true } sf) =
      some (mkPCfg Mf (some (.inl .emitThreeLoop)) (.inl none)
        { st with
          lStk := List.replicate (k + a) true
          tmp1 := [] } sf) := by
  intro k; induction k with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .restLThree)) (.inl none)
          { st with
            lStk := List.replicate a true
            tmp1 := List.replicate (k + 1) true } sf) =
      some (mkPCfg Mf (some (.inl .restLThree)) (.inl none)
        { st with
          lStk := List.replicate (a + 1) true
          tmp1 := List.replicate k true } sf) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_emitThreeLoop (st : PPreStks) (L : ℕ) :
    ∀ (k : ℕ) (acc : List Bool),
      pStepIter Mf (k * (2 * L + 3) + 1)
        (mkPCfg Mf (some (.inl .emitThreeLoop)) (.inl none)
          { st with
            lStk := List.replicate L true
            cntStk := List.replicate k true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitGates)) (.inl none)
        { st with
          lStk := List.replicate L true
          cntStk := []
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun
          (bitEncode (pEncNats (List.replicate k L) ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro acc
    simp only [Nat.zero_mul, zero_add, List.replicate_zero, pEncNats, List.flatMap_nil,
      List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro acc
    have hstep0 : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitThreeLoop)) (.inl none)
          { st with
            lStk := List.replicate L true
            cntStk := List.replicate (k + 1) true
            tmp1 := [] }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitThreeL)) (.inl none)
        { st with
          lStk := List.replicate L true
          cntStk := List.replicate k true
          tmp1 := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (false :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    have s0 : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstep0
    have sL := run_emitThreeL Mf { st with cntStk := List.replicate k true } L 0 (false :: acc)
    simp only [add_zero, List.replicate_zero] at sL
    have sR := run_restLThree Mf { st with cntStk := List.replicate k true }
      (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate L true ++ false :: acc))))
      L 0
    simp only [add_zero, List.replicate_zero] at sR
    have h1 := pStepIter_trans Mf (pStepIter_trans Mf s0 sL) sR
    have henc : List.replicate L true ++ false :: acc = pEncUnary L ++ acc := by
      simp [pEncUnary]
    rw [henc] at h1
    have hfull := pStepIter_trans Mf h1 (ih (pEncUnary L ++ acc))
    have ht : 1 + (L + 1) + (L + 1) + (k * (2 * L + 3) + 1) = (k + 1) * (2 * L + 3) + 1 := by ring
    have hrep : pEncNats (List.replicate k L) ++ (pEncUnary L ++ acc) =
        pEncNats (List.replicate (k + 1) L) ++ acc := by
      rw [← List.append_assoc, pEncNats_replicate_succ_right]
    rw [ht, hrep] at hfull
    exact hfull

private lemma run_emitGates (st : PPreStks) :
    ∀ (l acc : List Bool),
      pStepIter Mf (l.length + 1)
        (mkPCfg Mf (some (.inl .emitGates)) (.inl none)
          { st with
            gatesStk := l }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitG)) (.inl none)
        { st with
          gatesStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: false :: (l.reverse ++ acc)))))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
      bitEncode_list_cons]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitGates)) (.inl none)
          { st with
            gatesStk := b :: t }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitGates)) (.inl none)
        { st with
          gatesStk := t }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        bitEncode_list_cons]
    rw [pStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitG (st : PPreStks) :
    ∀ (g : ℕ) (acc : List Bool),
      pStepIter Mf (g + 1)
        (mkPCfg Mf (some (.inl .emitG)) (.inl none)
          { st with
            gStk := List.replicate g true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitN)) (.inl none)
        { st with
          gStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun
          (bitEncode (true :: true :: false :: (List.replicate g true ++ acc)))))) := by
  intro g; induction g with
  | zero =>
    intro acc
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
      bitEncode_list_cons]
  | succ g ih =>
    intro acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitG)) (.inl none)
          { st with
            gStk := List.replicate (g + 1) true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitG)) (.inl none)
        { st with
          gStk := List.replicate g true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show g + 1 + 1 = (g + 1) + 1 from rfl, pStepIter_succ Mf (g + 1) _ _ hst,
      ih (true :: acc), replicate_true_append_cons]

private lemma run_emitN (st : PPreStks) :
    ∀ (k : ℕ) (acc : List Bool),
      pStepIter Mf (k + 1)
        (mkPCfg Mf (some (.inl .emitN)) (.inl none)
          { st with
            nStk := List.replicate k true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState)
        { st with
          nStk := [] }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (List.replicate (2 * k) true ++ acc))))) := by
  intro k; induction k with
  | zero =>
    intro acc
    simp only [zero_add, Nat.mul_zero, List.replicate_zero, List.nil_append]
    refine pStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set]
  | succ k ih =>
    intro acc
    have hst : TM2.step (pwppProg Mf)
        (mkPCfg Mf (some (.inl .emitN)) (.inl none)
          { st with
            nStk := List.replicate (k + 1) true }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkPCfg Mf (some (.inl .emitN)) (.inl none)
        { st with
          nStk := List.replicate k true }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (true :: true :: acc))))) := by
      simp [TM2.step, pwppProg, emitBitMf, TM2.stepAux, mkPCfg, pOpt, PPreStks.get, PPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pStepIter_succ Mf (k + 1) _ _ hst,
      ih (true :: true :: acc)]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ← replicate_true_append_cons,
      ← replicate_true_append_cons]

private noncomputable def pwppOutLenPoly : Polynomial ℕ :=
  Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.C 45 * Polynomial.X + Polynomial.C 30

private noncomputable def pwppTimePoly : Polynomial ℕ :=
  Polynomial.C 25 * Polynomial.X ^ 2 + Polynomial.C 80 * Polynomial.X + Polynomial.C 100 +
  Mf.time.comp (pwppOutLenPoly)

private lemma pwppTimePoly_eval (N : ℕ) :
    (pwppTimePoly Mf).eval N =
    25 * N ^ 2 + 80 * N + 100 + Mf.time.eval (9 * N ^ 2 + 45 * N + 30) := by
  simp only [pwppTimePoly, pwppOutLenPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]

private lemma pwpp_exists_steps (x : List Bool) :
    ∃ t ≤ (pwppTimePoly Mf).eval (bitEncode x).length,
      pStepIter Mf t
        (initList (pwppTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (pwppTM Mf)
        (List.map Mf.outputAlphabet.invFun (bitEncode (f (pwppToPpp x))))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hx_le : x.length ≤ N := by omega
  have hPT : (pwppTimePoly Mf).eval N =
      25 * N ^ 2 + 80 * N + 100 + Mf.time.eval (9 * N ^ 2 + 45 * N + 30) :=
    pwppTimePoly_eval Mf N
  have hMf0_le : Mf.time.eval (bitEncode ([] : List Bool)).length ≤
      Mf.time.eval (9 * N ^ 2 + 45 * N + 30) :=
    eval_mono_nat Mf.time (by simp [bitEncode_list_nil])
  have hinit : initList (pwppTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkPCfg Mf (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMf Mf) := by
    dsimp only [initList, mkPCfg, pwppTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkPStk, PPreStks.get]
    · simp [mkPStk, empMf]
  have s0a := run_decodeX Mf x []
  simp only [List.append_nil] at s0a
  have s0b := run_revX Mf x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0b
  have c0 := pStepIter_trans Mf s0a s0b
  have hpn := run_parseN Mf x 0
  simp only [add_zero, Nat.mul_zero, List.replicate_zero] at hpn
  let mkRes : List Bool → Option (PCfg Mf) := fun z =>
    some (haltList (pwppTM Mf) (List.map Mf.outputAlphabet.invFun (bitEncode (f z))))
  cases huN : pUnary x with
  | none =>
    rw [huN] at hpn; dsimp only at hpn
    rcases hpn with ⟨tN, stF, htN, hlenF, hrunN⟩
    obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
    simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
    have cF := pStepIter_trans Mf (pStepIter_trans Mf c0 hrunN) sMf
    rw [← hinit] at cF
    have hpw : pwppToPpp x = [] := by
      simp [pwppToPpp, huN]
    refine ⟨_, ?_, cF.trans (congrArg mkRes hpw.symm)⟩
    rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
  | some p1 =>
    rcases p1 with ⟨n, bs1⟩
    rw [huN] at hpn; dsimp only at hpn
    have hlN := pUnary_len x n bs1 huN
    by_cases hn0 : n = 0
    · rw [if_pos hn0] at hpn
      rcases hpn with ⟨tN, stF, htN, hlenF, hrunN⟩
      obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
      simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
      have cF := pStepIter_trans Mf (pStepIter_trans Mf c0 hrunN) sMf
      rw [← hinit] at cF
      have hpw : pwppToPpp x = [] := by
        dsimp only [pwppToPpp]; rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases pCirc n bs1 <;> simp [hn0]
      refine ⟨_, ?_, cF.trans (congrArg mkRes hpw.symm)⟩
      rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
    · rw [if_neg hn0] at hpn
      have c1 := pStepIter_trans Mf c0 hpn
      have hpg := run_parseG Mf n bs1 0
      simp only [add_zero, Nat.mul_zero, List.replicate_zero] at hpg
      cases huG : pUnary bs1 with
      | none =>
        rw [huG] at hpg; dsimp only at hpg
        rcases hpg with ⟨tG, stF, htG, hlenF, hrunG⟩
        obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
        simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
        have cF := pStepIter_trans Mf (pStepIter_trans Mf c1 hrunG) sMf
        rw [← hinit] at cF
        have hpw : pwppToPpp x = [] := by
          simp [pwppToPpp, pCirc, huN, huG]
        refine ⟨_, ?_, cF.trans (congrArg mkRes hpw.symm)⟩
        rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
      | some p2 =>
        rcases p2 with ⟨g, bs2⟩
        rw [huG] at hpg; dsimp only at hpg
        have hlG := pUnary_len bs1 g bs2 huG
        have c2 := pStepIter_trans Mf c1 hpg
        set L := 2 * n + g
        have hL_le : L ≤ 3 * x.length := by omega
        have hpgs := run_parseGates Mf
          { nStk := List.replicate n true, gStk := List.replicate g true,
            lStk := List.replicate L true } g bs2 []
        cases hGs : pGates g bs2 with
        | none =>
          rw [hGs] at hpgs; dsimp only at hpgs
          rcases hpgs with ⟨tGs, stF, htGs, hlenF, hrunGs⟩
          obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
          simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
          have cF := pStepIter_trans Mf (pStepIter_trans Mf c2 hrunGs) sMf
          rw [← hinit] at cF
          have hpw : pwppToPpp x = [] := by
            simp [pwppToPpp, pCirc, huN, huG, hGs]
          refine ⟨_, ?_, cF.trans (congrArg mkRes hpw.symm)⟩
          have hstF : stF.totalLen ≤ n + g + L + bs2.length + 2 * g := by
            dsimp only [PPreStks.totalLen] at hlenF ⊢
            simp only [List.length_nil, List.length_replicate] at hlenF; omega
          rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
        | some p3 =>
          rcases p3 with ⟨gs, bs3⟩
          rw [hGs] at hpgs; dsimp only at hpgs; simp only [List.append_nil] at hpgs
          obtain ⟨hgs_len, hgs_blen⟩ := pGates_len g bs2 gs bs3 hGs
          have c3 := pStepIter_trans Mf c2 hpgs
          have hpos := run_parseOuts Mf
            { gStk := List.replicate g true, gatesStk := (pEncGates gs).reverse } L n 0 bs3 []
          simp only [add_zero, List.replicate_zero, List.append_nil] at hpos
          cases hOs : pNats n bs3 with
          | none =>
            rw [hOs] at hpos; dsimp only at hpos
            rcases hpos with ⟨tOs, stF, htOs, hlenF, hrunOs⟩
            obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stF []
            simp only [bitEncode_list_nil, List.map_nil, mfK0Stk_nil] at sMf
            have cF := pStepIter_trans Mf (pStepIter_trans Mf c3 hrunOs) sMf
            rw [← hinit] at cF
            have hpw : pwppToPpp x = [] := by
              simp [pwppToPpp, pCirc, huN, huG, hGs, hOs]
            refine ⟨_, ?_, cF.trans (congrArg mkRes hpw.symm)⟩
            have hstF : stF.totalLen ≤ g + (pEncGates gs).length + n + L + bs3.length + n := by
              dsimp only [PPreStks.totalLen] at hlenF ⊢
              simp only [List.length_nil, List.length_replicate, List.length_reverse] at hlenF; omega
            have h_nL : n * (2 * L + 8) ≤ 6 * N ^ 2 + 8 * N := by
              calc n * (2 * L + 8) ≤ N * (6 * N + 8) := Nat.mul_le_mul (by omega) (by omega)
                _ = 6 * N ^ 2 + 8 * N := by ring
            rw [hPT]; linarith
          | some p4 =>
            rcases p4 with ⟨os, bs4⟩
            rw [hOs] at hpos; dsimp only at hpos
            obtain ⟨hos_len, hos_blen⟩ := pNats_len n bs3 os bs4 hOs
            rcases hpos with ⟨tOs, htOs, hrunOs⟩
            have c4 := pStepIter_trans Mf c3 hrunOs
            set osBump := os.map (fun i => if i = L then L + 1 else i)
            have hstepStart : TM2.step (pwppProg Mf)
                (mkPCfg Mf (some (.inl .emitStart)) (.inl none)
                  { inp := bs4, gStk := List.replicate g true, lStk := List.replicate L true,
                    cntStk := List.replicate n true, gatesStk := (pEncGates gs).reverse,
                    outsStk := (pEncNats osBump).reverse } (empMf Mf)) =
              some (mkPCfg Mf (some (.inl .emitPadLoop)) (.inl none)
                { inp := bs4, gStk := List.replicate g true, lStk := List.replicate L true,
                  cntStk := List.replicate (n - 1) true, gatesStk := (pEncGates gs).reverse,
                  outsStk := (pEncNats osBump).reverse } (empMf Mf)) := by
              have hn1 : n = (n - 1) + 1 := by omega
              conv_lhs => rw [hn1]
              simp [TM2.step, pwppProg, TM2.stepAux, mkPCfg, PPreStks.get, PPreStks.set,
                List.replicate_succ]
            have sStart : pStepIter Mf 1 _ = some _ := pStepIter_succ Mf 0 _ _ hstepStart
            have sPad := run_emitPadLoop Mf
              { inp := bs4, gStk := List.replicate g true, gatesStk := (pEncGates gs).reverse,
                outsStk := (pEncNats osBump).reverse } L (n - 1) 0 []
            simp only [add_zero, List.replicate_zero, bitEncode_list_nil, List.map_nil,
              mfK0Stk_nil, List.append_nil] at sPad
            have sOuts := run_emitOuts Mf
              { inp := bs4, nStk := List.replicate (n - 1) true, gStk := List.replicate g true,
                lStk := List.replicate L true, gatesStk := (pEncGates gs).reverse }
              (pEncNats osBump).reverse (pEncNats (List.replicate (n - 1) L))
            simp only [List.length_reverse, List.reverse_reverse] at sOuts
            have sThree := run_emitThreeLoop Mf
              { inp := bs4, nStk := List.replicate (n - 1) true, gStk := List.replicate g true,
                gatesStk := (pEncGates gs).reverse }
              L 3 (pEncNats osBump ++ pEncNats (List.replicate (n - 1) L))
            have sGates := run_emitGates Mf
              { inp := bs4, nStk := List.replicate (n - 1) true, gStk := List.replicate g true,
                lStk := List.replicate L true }
              (pEncGates gs).reverse
              (pEncNats (List.replicate 3 L) ++ (pEncNats osBump ++ pEncNats (List.replicate (n - 1) L)))
            simp only [List.length_reverse, List.reverse_reverse] at sGates
            have sG := run_emitG Mf
              { inp := bs4, nStk := List.replicate (n - 1) true, lStk := List.replicate L true }
              g (true :: false :: (pEncGates gs ++
                (pEncNats (List.replicate 3 L) ++ (pEncNats osBump ++ pEncNats (List.replicate (n - 1) L)))))
            have sN := run_emitN Mf
              { inp := bs4, lStk := List.replicate L true }
              (n - 1) (true :: true :: false :: (List.replicate g true ++
                (true :: false :: (pEncGates gs ++
                  (pEncNats (List.replicate 3 L) ++ (pEncNats osBump ++ pEncNats (List.replicate (n - 1) L)))))))
            set yOut := pEncUnary (2 * n) ++
              pEncCirc (gs ++ [(2 * n + gs.length, 2 * n + gs.length)],
                (2 * n + gs.length) :: os.map (fun i => if i = 2 * n + gs.length then 2 * n + gs.length + 1 else i) ++
                  List.replicate (n - 1) (2 * n + gs.length))
            have hyOut_eq :
                List.replicate (2 * (n - 1)) true ++
                  (true :: true :: false :: (List.replicate g true ++
                    (true :: false :: (pEncGates gs ++
                      (pEncNats (List.replicate 3 L) ++
                        (pEncNats osBump ++ pEncNats (List.replicate (n - 1) L))))))) = yOut := by
              have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
              have hrep2n : List.replicate (2 * (n - 1)) true ++ true :: true :: false :: [] =
                  pEncUnary (2 * n) := by
                rw [← h2n, pEncUnary, ← replicate_true_append_cons, ← replicate_true_append_cons]
              have hrepg : List.replicate g true ++ true :: false :: [] = pEncUnary (g + 1) := by
                rw [pEncUnary, ← replicate_true_append_cons]
              have h3L : pEncNats (List.replicate 3 L) =
                  pEncUnary L ++ pEncUnary L ++ pEncUnary L := by
                simp [pEncNats, List.replicate_succ, List.append_assoc]
              rw [h3L]
              dsimp only [yOut, pEncCirc, pEncGates, pEncNats, osBump]
              rw [hgs_len]
              simp only [List.length_append, List.length_singleton, hgs_len, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.append_assoc]
              have hL1 : List.replicate (2 * (n - 1)) true ++
                  (true :: true :: false :: (List.replicate g true ++
                    (true :: false :: (List.flatMap (fun p => pEncUnary p.1 ++ pEncUnary p.2) gs ++
                      (pEncUnary L ++ (pEncUnary L ++ (pEncUnary L ++
                        (List.flatMap pEncUnary (os.map (fun i => if i = L then L + 1 else i)) ++
                          List.flatMap pEncUnary (List.replicate (n - 1) L))))))))) =
                  (List.replicate (2 * (n - 1)) true ++ true :: true :: false :: []) ++
                  ((List.replicate g true ++ true :: false :: []) ++
                    (List.flatMap (fun p => pEncUnary p.1 ++ pEncUnary p.2) gs ++
                      (pEncUnary L ++ (pEncUnary L ++ (pEncUnary L ++
                        (List.flatMap pEncUnary (os.map (fun i => if i = L then L + 1 else i)) ++
                          List.flatMap pEncUnary (List.replicate (n - 1) L))))))) := by
                simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [hL1, hrep2n, hrepg]
            rw [hyOut_eq] at sN
            set stEnd : PPreStks := { inp := bs4, lStk := List.replicate L true }
            obtain ⟨tMf, htMf, sMf⟩ := run_Mf_and_drain Mf stEnd yOut
            have cEmit := pStepIter_trans Mf
              (pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf sStart sPad) sOuts) sThree)
              (pStepIter_trans Mf (pStepIter_trans Mf (pStepIter_trans Mf sGates sG) sN) sMf)
            have cFinal := pStepIter_trans Mf c4 cEmit
            rw [← hinit] at cFinal
            have hpw : pwppToPpp x = yOut := by
              simp [pwppToPpp, pCirc, huN, huG, hGs, hOs, hn0, yOut]
            refine ⟨_, ?_, cFinal.trans (congrArg mkRes hpw.symm)⟩
            have hbump_le : (pEncNats osBump).length ≤ (pEncNats os).length + n := by
              rw [← hos_len]; exact pEncNats_bump_len L os
            have hn_sub : n - 1 ≤ n := Nat.sub_le n 1
            have h_nL1 : (n - 1) * (L + 1) ≤ 3 * x.length ^ 2 + x.length := by
              calc (n - 1) * (L + 1) ≤ x.length * (3 * x.length + 1) :=
                    Nat.mul_le_mul (by omega) (by omega)
                _ = 3 * x.length ^ 2 + x.length := by ring
            have hyOut_len : yOut.length ≤ 3 * x.length ^ 2 + 15 * x.length + 10 := by
              rw [← hyOut_eq]
              simp only [List.length_append, List.length_cons, List.length_replicate,
                pEncNats_replicate_len]
              linarith
            have hx2 : x.length ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hx_le 2
            have hMf_le : Mf.time.eval (bitEncode yOut).length ≤
                Mf.time.eval (9 * N ^ 2 + 45 * N + 30) := by
              apply eval_mono_nat Mf.time
              rw [bitEncode_list_len]
              linarith
            have hEndLen : stEnd.totalLen ≤ bs4.length + L := by
              dsimp only [stEnd, PPreStks.totalLen]
              simp only [List.length_nil, List.length_replicate]; omega
            have h_nL2 : n * (2 * L + 8) ≤ 6 * N ^ 2 + 8 * N := by
              calc n * (2 * L + 8) ≤ N * (6 * N + 8) := Nat.mul_le_mul (by omega) (by omega)
                _ = 6 * N ^ 2 + 8 * N := by ring
            have h_nL3 : (n - 1) * (2 * L + 3) ≤ 6 * N ^ 2 + 3 * N := by
              calc (n - 1) * (2 * L + 3) ≤ N * (6 * N + 3) := Nat.mul_le_mul (by omega) (by omega)
                _ = 6 * N ^ 2 + 3 * N := by ring
            rw [hPT]; linarith

private noncomputable def pwppComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun x => f (pwppToPpp x)) where
  tm := pwppTM Mf
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Mf.outputAlphabet
  time := pwppTimePoly Mf
  outputsFun x :=
    { steps := (pwpp_exists_steps Mf x).choose
      evals_in_steps := (pwpp_exists_steps Mf x).choose_spec.2
      steps_le_m := (pwpp_exists_steps Mf x).choose_spec.1 }

end PwppMachine

end OMA.PneNPR12H1R2H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2_H2_R1.H1 := by
  intro f ⟨Mf⟩
  exact ⟨OMA.PneNPR12H1R2H2R1H1.pwppComputable Mf⟩
