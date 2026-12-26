import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R12.H1.R1.H2.R1.H1`

We prove that for every polynomial-time function `f : List Bool → List Bool`, the post-processing
map `eoplPost f` (parsing `(n, cS, cP, cV)` from `x`, computing `w := f x`, and returning
`pw := eval cP w` whenever `|w| = n`, `pw ≠ w`, `eval cS pw = w`, and `val (eval cV w) ≤ val (eval cV pw)`,
else `w` when `|w| = n`, else `[]`) is computable in polynomial time (`IsPolyTime`).

On input `bitEncode x`:
1. Decode `x` onto `inp`, feed `bitEncode x` to lifted `Mf.tm`, and decode `w := f x` from
   `Mf.tm.k₁` onto `wStk` (bounding `|w|` via `iter_stk_len_le`).
2. Parse `n ≥ 1` onto `nStk` and split the three circuits `cS`, `cP`, `cV` verbatim (reversed)
   onto `sStk`, `pStk`, `vStk`, then verify `|w| = n` (emitting `[]` on any failure).
3. Using a single reusable NAND-circuit evaluator `evalCirc`, evaluate `pw := eval cP w`, check
   `pw ≠ w`, evaluate `spw := eval cS pw`, check `spw = w`, evaluate `vw := eval cV w` and
   `vpw := eval cV pw` (collected MSB-first), and compare `val vw ≤ val vpw` lexicographically.
4. Emit `bitEncode pw` or `bitEncode w` onto `out`, drain all 15 working stacks, and halt.
-/

namespace OMA.PneNPR12H1R1H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private def eUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def eNats : ℕ → List Bool → Option (List ℕ × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do let (a, bs) ← eUnary bs; let (as, bs) ← prev bs; some (a :: as, bs))

private def eGates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (a, bs) ← eUnary bs; let (b, bs) ← eUnary bs; let (gs, bs) ← prev bs
      some ((a, b) :: gs, bs))

private def eCirc (n : ℕ) (bs : List Bool) : Option ((List (ℕ × ℕ) × List ℕ) × List Bool) := do
  let (g, bs) ← eUnary bs; let (gs, bs) ← eGates g bs; let (os, bs) ← eNats n bs
  some ((gs, os), bs)

private def eNandStep (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]

private def eEval (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) : List Bool :=
  let ws := c.1.foldl eNandStep v
  c.2.map (fun i => ws[i]?.getD false)

private def eVal : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0

private def eoplPost (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  match do let (n, bs) ← eUnary x; let (cS, bs) ← eCirc n bs; let (cP, bs) ← eCirc n bs
           let (cV, _) ← eCirc n bs; some (n, cS, cP, cV) with
  | none => []
  | some (n, cS, cP, cV) =>
    if n = 0 then []
    else
      let w := f x
      if w.length = n then
        let pw := eEval cP w
        if decide (pw ≠ w) && decide (eEval cS pw = w) &&
           decide (eVal (eEval cV w) ≤ eVal (eEval cV pw)) then pw
        else w
      else []

private lemma eUnary_nil : eUnary [] = none := rfl
private lemma eUnary_false (t : List Bool) : eUnary (false :: t) = some (0, t) := rfl
private lemma eUnary_true (t : List Bool) :
    eUnary (true :: t) = (eUnary t).map (fun p => (p.1 + 1, p.2)) := rfl
private lemma eGates_zero (bs : List Bool) : eGates 0 bs = some ([], bs) := rfl
private lemma eGates_succ (g : ℕ) (bs : List Bool) :
    eGates (g + 1) bs = (do let (a, bs1) ← eUnary bs; let (b, bs2) ← eUnary bs1
                            let (gs1, bs3) ← eGates g bs2; some ((a, b) :: gs1, bs3)) := rfl
private lemma eNats_zero (bs : List Bool) : eNats 0 bs = some ([], bs) := rfl
private lemma eNats_succ (k : ℕ) (bs : List Bool) :
    eNats (k + 1) bs = (do let (a, bs1) ← eUnary bs; let (as, bs2) ← eNats k bs1
                           some (a :: as, bs2)) := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma eUnary_len : ∀ bs k rest, eUnary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      rw [eUnary_false] at h; cases h; simp only [List.length_cons]; omega
    | true =>
      rw [eUnary_true] at h
      cases hr : eUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hk := ih p.1 p.2 hr
        simp only [List.length_cons]; omega

private lemma eUnary_exact : ∀ bs k rest, eUnary bs = some (k, rest) →
    bs = List.replicate k true ++ (false :: rest) := by
  intro bs; induction bs with
  | nil => intro k rest h; cases h
  | cons b r ih =>
    intro k rest h
    cases b with
    | false =>
      rw [eUnary_false] at h; cases h; rfl
    | true =>
      rw [eUnary_true] at h
      cases hr : eUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        rw [ih p.1 p.2 hr]; rfl

private lemma eUnary_prefix (raw rest : List Bool) (k : ℕ)
    (h : eUnary raw = some (k, [])) : eUnary (raw ++ rest) = some (k, rest) := by
  have heq := eUnary_exact raw k [] h
  rw [heq]
  clear h heq raw
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    rw [eUnary_true, ih]; rfl

private lemma eGates_len : ∀ g bs gs rest, eGates g bs = some (gs, rest) →
    gs.length = g ∧ 2 * g + rest.length ≤ bs.length := by
  intro g; induction g with
  | zero =>
    intro bs gs rest h; rw [eGates_zero] at h; cases h; simp
  | succ g ih =>
    intro bs gs rest h; rw [eGates_succ] at h
    cases h1 : eUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : eUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : eGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h
          have hl1 := eUnary_len bs p1.1 p1.2 h1
          have hl2 := eUnary_len p1.2 p2.1 p2.2 h2
          obtain ⟨hgl, hbl⟩ := ih p2.2 p3.1 p3.2 h3
          refine ⟨by simp [hgl], by omega⟩

private lemma eNats_len : ∀ k bs os rest, eNats k bs = some (os, rest) →
    os.length = k ∧ k + rest.length ≤ bs.length := by
  intro k; induction k with
  | zero =>
    intro bs os rest h; rw [eNats_zero] at h; cases h; simp
  | succ k ih =>
    intro bs os rest h; rw [eNats_succ] at h
    cases h1 : eUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : eNats k p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h
        have hl1 := eUnary_len bs p1.1 p1.2 h1
        obtain ⟨hol, hbl⟩ := ih p1.2 p2.1 p2.2 h2
        refine ⟨by simp [hol], by omega⟩

private lemma foldl_eNandStep_len (gs : List (ℕ × ℕ)) :
    ∀ w : List Bool, (gs.foldl eNandStep w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons p ps ih =>
    intro w
    simp only [List.foldl_cons, ih, eNandStep, List.length_append, List.length_cons, List.length_nil]
    omega

private def cmpLeRev : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then cmpLeRev as bs else !a && b
  | _, _ => false

private lemma eVal_append_singleton (xs : List Bool) (b : Bool) :
    eVal (xs ++ [b]) = eVal xs + 2 ^ xs.length * b.toNat := by
  induction xs with
  | nil => simp [eVal]
  | cons c t ih =>
    simp only [List.cons_append, eVal, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    rw [ih]; ring

private lemma eVal_lt_pow (xs : List Bool) : eVal xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [eVal]
  | cons c t ih =>
    simp only [eVal, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    cases c <;> simp <;> omega

private lemma cmpLeRev_iff : ∀ (xs ys : List Bool), xs.length = ys.length →
    (cmpLeRev xs.reverse ys.reverse = true ↔ eVal xs ≤ eVal ys) := by
  intro xs; induction xs using List.reverseRecOn with
  | nil =>
    intro ys hlen
    cases ys with
    | nil => simp [cmpLeRev, eVal]
    | cons _ _ => simp at hlen
  | append_singleton as a ih =>
    intro ys hlen
    induction ys using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton bs b _ =>
      simp only [List.length_append, List.length_singleton] at hlen
      have hlen' : as.length = bs.length := by omega
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, cmpLeRev]
      rw [eVal_append_singleton as a, eVal_append_singleton bs b, hlen']
      have ha := eVal_lt_pow as
      have hb := eVal_lt_pow bs
      rw [hlen'] at ha
      cases a <;> cases b <;> simp [ih bs hlen'] <;> omega

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushCount q
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k0 : K) :
    ∀ (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k : K, List (Γ k)),
      ((TM2.stepAux s v S).stk k0).length ≤ (S k0).length + stmtPushCount s := by
  intro s; induction s with
  | push k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih v (Function.update S k (g v :: S k))
    have h2 : (Function.update S k (g v :: S k) k0).length ≤ (S k0).length + 1 := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · omega
    omega
  | peek k g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | pop k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (g v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (Function.update S k (S k).tail k0).length ≤ (S k0).length := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    omega
  | load g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]
    cases g v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto g => intro v S; simp [TM2.stepAux, stmtPushCount]
  | halt => intro v S; simp [TM2.stepAux, stmtPushCount]

private def maxPush (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l => stmtPushCount (tm.m l))

private lemma iter_stk_len_le (tm : FinTM2) (k0 : tm.K) :
    ∀ (t : ℕ) (cfg cfg' : tm.Cfg),
      (fun o => Option.bind o tm.step)^[t] (some cfg) = some cfg' →
      (cfg'.stk k0).length ≤ (cfg.stk k0).length + t * maxPush tm := by
  let : DecidableEq tm.K := tm.kDecidableEq
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have h1 : (cfg1.stk k0).length ≤ (S k0).length + stmtPushCount (tm.m l) := by
          have hst' : some (TM2.stepAux (tm.m l) v S) = some cfg1 := hst
          cases hst'
          exact stepAux_stk_len_le k0 (tm.m l) v S
        have hsup : stmtPushCount (tm.m l) ≤ maxPush tm :=
          Finset.le_sup (f := fun l => stmtPushCount (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
        have h2 := ih cfg1 cfg' h
        have hmul : (t + 1) * maxPush tm = maxPush tm + t * maxPush tm := by ring
        dsimp only
        omega

private inductive EPK
  | inp | nStk | wStk | pwStk | sStk | pStk | vStk | wireStk
  | gStk | idxStk | bitStk | res1Stk | res2Stk | tmp1 | tmp2 | out
  deriving DecidableEq

private instance : Fintype EPK :=
  Fintype.ofEquiv (Fin 16)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .nStk | 2 => .wStk | 3 => .pwStk
        | 4 => .sStk | 5 => .pStk | 6 => .vStk | 7 => .wireStk
        | 8 => .gStk | 9 => .idxStk | 10 => .bitStk | 11 => .res1Stk
        | 12 => .res2Stk | 13 => .tmp1 | 14 => .tmp2 | _ => .out
      invFun := fun
        | .inp => 0 | .nStk => 1 | .wStk => 2 | .pwStk => 3
        | .sStk => 4 | .pStk => 5 | .vStk => 6 | .wireStk => 7
        | .gStk => 8 | .idxStk => 9 | .bitStk => 10 | .res1Stk => 11
        | .res2Stk => 12 | .tmp1 => 13 | .tmp2 => 14 | .out => 15
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure EPreStks where
  inp     : List Bool := []
  nStk    : List Bool := []
  wStk    : List Bool := []
  pwStk   : List Bool := []
  sStk    : List Bool := []
  pStk    : List Bool := []
  vStk    : List Bool := []
  wireStk : List Bool := []
  gStk    : List Bool := []
  idxStk  : List Bool := []
  bitStk  : List Bool := []
  res1Stk : List Bool := []
  res2Stk : List Bool := []
  tmp1    : List Bool := []
  tmp2    : List Bool := []
  out     : List Bool := []

private def EPreStks.get (st : EPreStks) : EPK → List Bool
  | .inp => st.inp | .nStk => st.nStk | .wStk => st.wStk | .pwStk => st.pwStk
  | .sStk => st.sStk | .pStk => st.pStk | .vStk => st.vStk | .wireStk => st.wireStk
  | .gStk => st.gStk | .idxStk => st.idxStk | .bitStk => st.bitStk | .res1Stk => st.res1Stk
  | .res2Stk => st.res2Stk | .tmp1 => st.tmp1 | .tmp2 => st.tmp2 | .out => st.out

private def EPreStks.set (st : EPreStks) (k : EPK) (v : List Bool) : EPreStks :=
  match k with
  | .inp => { st with inp := v } | .nStk => { st with nStk := v }
  | .wStk => { st with wStk := v } | .pwStk => { st with pwStk := v }
  | .sStk => { st with sStk := v } | .pStk => { st with pStk := v }
  | .vStk => { st with vStk := v } | .wireStk => { st with wireStk := v }
  | .gStk => { st with gStk := v } | .idxStk => { st with idxStk := v }
  | .bitStk => { st with bitStk := v } | .res1Stk => { st with res1Stk := v }
  | .res2Stk => { st with res2Stk := v } | .tmp1 => { st with tmp1 := v }
  | .tmp2 => { st with tmp2 := v } | .out => { st with out := v }

@[simp] private lemma EPreStks.get_set_self (st : EPreStks) (k : EPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma EPreStks.get_set_ne (st : EPreStks) {k₁ k₂ : EPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma EPreStks.set_set_self (st : EPreStks) (k : EPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma EPreStks.set_comm (st : EPreStks) {k₁ k₂ : EPK} (h : k₁ ≠ k₂) (v₁ v₂ : List Bool) :
    (st.set k₁ v₁).set k₂ v₂ = (st.set k₂ v₂).set k₁ v₁ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | (cases st; rfl)

private def EPreStks.totalLen (st : EPreStks) : ℕ :=
  st.inp.length + st.nStk.length + st.wStk.length + st.pwStk.length +
  st.sStk.length + st.pStk.length + st.vStk.length + st.wireStk.length +
  st.gStk.length + st.idxStk.length + st.bitStk.length + st.res1Stk.length +
  st.res2Stk.length + st.tmp1.length + st.tmp2.length

private def epkOfFin : Fin 15 → EPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .nStk | ⟨2, _⟩ => .wStk | ⟨3, _⟩ => .pwStk
  | ⟨4, _⟩ => .sStk | ⟨5, _⟩ => .pStk | ⟨6, _⟩ => .vStk | ⟨7, _⟩ => .wireStk
  | ⟨8, _⟩ => .gStk | ⟨9, _⟩ => .idxStk | ⟨10, _⟩ => .bitStk | ⟨11, _⟩ => .res1Stk
  | ⟨12, _⟩ => .res2Stk | ⟨13, _⟩ => .tmp1 | ⟨14, _⟩ => .tmp2

private inductive ParseTag | S | P | V deriving DecidableEq

private instance : Fintype ParseTag :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .S | 1 => .P | _ => .V
      invFun := fun | .S => 0 | .P => 1 | .V => 2
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun t => by cases t <;> rfl }

private inductive EvalTag | evalP | evalS | evalVW | evalVPW deriving DecidableEq

private instance : Fintype EvalTag :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .evalP | 1 => .evalS | 2 => .evalVW | _ => .evalVPW
      invFun := fun | .evalP => 0 | .evalS => 1 | .evalVW => 2 | .evalVPW => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun t => by cases t <;> rfl }

private inductive ELab
  | decodeX | revCopyX | decodeW | revW | parseN | drainTrailInp
  -- Parse 3 circuits `S, P, V` into `sStk, pStk, vStk` (reversed)
  | pcReadG (t : ParseTag) | pcGateLoop (t : ParseTag) | pcGateA (t : ParseTag) | pcGateB (t : ParseTag)
  | pcCopyN (t : ParseTag) | pcRestN (t : ParseTag) | pcOutLoop (t : ParseTag) | pcOutSkip (t : ParseTag)
  -- Verify `|w| = n`
  | cmpWLen | restWLen | restNLen
  -- Prepare & run `evalCirc` for each of the 4 calls
  | prepCirc (t : EvalTag) | prepVRest | prepWiresMove (t : EvalTag) | prepWiresRest (t : EvalTag)
  | evReadG (t : EvalTag) | evGateLoop (t : EvalTag)
  | evReadA (t : EvalTag) | evLookA (t : EvalTag) | evRestWA (t : EvalTag)
  | evReadB (t : EvalTag) | evLookB (t : EvalTag) | evRestWB (t : EvalTag)
  | evAppMove (t : EvalTag) | evAppRest (t : EvalTag)
  | evCopyN (t : EvalTag) | evRestN (t : EvalTag) | evOutLoop (t : EvalTag)
  | evReadO (t : EvalTag) | evLookO (t : EvalTag) | evRestWO (t : EvalTag)
  | evDrainWires (t : EvalTag)
  -- Post-evaluation transitions and comparisons
  | revPW | cmpNePW | cmpNeRest (isNe : Bool)
  | revWForSPW | cmpEqSPW (isEq : Bool)
  | cmpLeV
  -- Emit chosen output (`w` or `pw` or `[]`) and drain all working stacks
  | emitMoveW | emitMovePW | emitOutLoop
  | drainAll (idx : Fin 15)
  deriving DecidableEq

private def eLabEquiv :
    ELab ≃ (Fin 21 ⊕ (Fin 8 × ParseTag)) ⊕ ((Fin 20 × EvalTag) ⊕ Fin 15) where
  toFun
    | .decodeX => .inl (.inl 0) | .revCopyX => .inl (.inl 1) | .decodeW => .inl (.inl 2)
    | .revW => .inl (.inl 3) | .parseN => .inl (.inl 4) | .drainTrailInp => .inl (.inl 5)
    | .cmpWLen => .inl (.inl 6) | .restWLen => .inl (.inl 7) | .restNLen => .inl (.inl 8)
    | .prepVRest => .inl (.inl 9) | .revPW => .inl (.inl 10) | .cmpNePW => .inl (.inl 11)
    | .cmpNeRest false => .inl (.inl 12) | .cmpNeRest true => .inl (.inl 13)
    | .revWForSPW => .inl (.inl 14) | .cmpEqSPW false => .inl (.inl 15)
    | .cmpEqSPW true => .inl (.inl 16) | .cmpLeV => .inl (.inl 17)
    | .emitMoveW => .inl (.inl 18) | .emitMovePW => .inl (.inl 19) | .emitOutLoop => .inl (.inl 20)
    | .pcReadG t => .inl (.inr (0, t)) | .pcGateLoop t => .inl (.inr (1, t))
    | .pcGateA t => .inl (.inr (2, t)) | .pcGateB t => .inl (.inr (3, t))
    | .pcCopyN t => .inl (.inr (4, t)) | .pcRestN t => .inl (.inr (5, t))
    | .pcOutLoop t => .inl (.inr (6, t)) | .pcOutSkip t => .inl (.inr (7, t))
    | .prepCirc t => .inr (.inl (0, t)) | .prepWiresMove t => .inr (.inl (1, t))
    | .prepWiresRest t => .inr (.inl (2, t)) | .evReadG t => .inr (.inl (3, t))
    | .evGateLoop t => .inr (.inl (4, t)) | .evReadA t => .inr (.inl (5, t))
    | .evLookA t => .inr (.inl (6, t)) | .evRestWA t => .inr (.inl (7, t))
    | .evReadB t => .inr (.inl (8, t)) | .evLookB t => .inr (.inl (9, t))
    | .evRestWB t => .inr (.inl (10, t)) | .evAppMove t => .inr (.inl (11, t))
    | .evAppRest t => .inr (.inl (12, t)) | .evCopyN t => .inr (.inl (13, t))
    | .evRestN t => .inr (.inl (14, t)) | .evOutLoop t => .inr (.inl (15, t))
    | .evReadO t => .inr (.inl (16, t)) | .evLookO t => .inr (.inl (17, t))
    | .evRestWO t => .inr (.inl (18, t)) | .evDrainWires t => .inr (.inl (19, t))
    | .drainAll i => .inr (.inr i)
  invFun
    | .inl (.inl i) => match i.1 with
      | 0 => .decodeX | 1 => .revCopyX | 2 => .decodeW | 3 => .revW | 4 => .parseN
      | 5 => .drainTrailInp | 6 => .cmpWLen | 7 => .restWLen | 8 => .restNLen
      | 9 => .prepVRest | 10 => .revPW | 11 => .cmpNePW | 12 => .cmpNeRest false
      | 13 => .cmpNeRest true | 14 => .revWForSPW | 15 => .cmpEqSPW false
      | 16 => .cmpEqSPW true | 17 => .cmpLeV | 18 => .emitMoveW | 19 => .emitMovePW
      | _ => .emitOutLoop
    | .inl (.inr (i, t)) => match i.1 with
      | 0 => .pcReadG t | 1 => .pcGateLoop t | 2 => .pcGateA t | 3 => .pcGateB t
      | 4 => .pcCopyN t | 5 => .pcRestN t | 6 => .pcOutLoop t | _ => .pcOutSkip t
    | .inr (.inl (i, t)) => match i.1 with
      | 0 => .prepCirc t | 1 => .prepWiresMove t | 2 => .prepWiresRest t | 3 => .evReadG t
      | 4 => .evGateLoop t | 5 => .evReadA t | 6 => .evLookA t | 7 => .evRestWA t
      | 8 => .evReadB t | 9 => .evLookB t | 10 => .evRestWB t | 11 => .evAppMove t
      | 12 => .evAppRest t | 13 => .evCopyN t | 14 => .evRestN t | 15 => .evOutLoop t
      | 16 => .evReadO t | 17 => .evLookO t | 18 => .evRestWO t | _ => .evDrainWires t
    | .inr (.inr i) => .drainAll i
  left_inv := by
    intro x; cases x with
    | cmpNeRest b => cases b <;> rfl
    | cmpEqSPW b => cases b <;> rfl
    | _ => rfl
  right_inv := by
    rintro ((i | ⟨i, t⟩) | (⟨i, t⟩ | i))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rfl

private instance : Fintype ELab := Fintype.ofEquiv _ eLabEquiv.symm
private instance : Inhabited ELab := ⟨.decodeX⟩

private def pcDest : ParseTag → EPK
  | .S => .sStk | .P => .pStk | .V => .vStk

private def pcNext : ParseTag → ELab
  | .S => .pcReadG .P | .P => .pcReadG .V | .V => .drainTrailInp

private def evCircSrc : EvalTag → EPK
  | .evalP => .pStk | .evalS => .sStk | .evalVW => .vStk | .evalVPW => .vStk

private def evWireSrc : EvalTag → EPK
  | .evalP => .wStk | .evalS => .pwStk | .evalVW => .wStk | .evalVPW => .pwStk

private def evResDest : EvalTag → EPK
  | .evalP => .res1Stk | .evalS => .res1Stk | .evalVW => .res1Stk | .evalVPW => .res2Stk

private def evAfter : EvalTag → ELab
  | .evalP => .revPW | .evalS => .revWForSPW | .evalVW => .prepCirc .evalVPW | .evalVPW => .cmpLeV

section EOPLPostMachine

variable {f : List Bool → List Bool}
variable (Mf : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq Mf.tm.K := Mf.tm.kDecidableEq
local instance : Fintype Mf.tm.K := Mf.tm.kFin
local instance : Fintype Mf.tm.Λ := Mf.tm.ΛFin
local instance : Fintype Mf.tm.σ := Mf.tm.σFin
local instance : Fintype (Mf.tm.Γ Mf.tm.k₀) := Mf.tm.Γk₀Fin

private abbrev EK := EPK ⊕ Mf.tm.K
private abbrev EΓ : EK Mf → Type
  | .inl _ => Bool
  | .inr k => Mf.tm.Γ k
private abbrev EΛ := ELab ⊕ Mf.tm.Λ
private abbrev Eσ := Option Bool ⊕ Mf.tm.σ

private def eOpt : Eσ Mf → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftMfStmt :
    TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ → TM2.Stmt (EΓ Mf) (EΛ Mf) (Eσ Mf)
  | .push k f q =>
      .push (.inr k)
        (fun v => match v with | .inr s => f s | _ => f Mf.tm.initialState)
        (liftMfStmt q)
  | .peek k f q =>
      .peek (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMfStmt q)
  | .pop k f q =>
      .pop (.inr k)
        (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMfStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v)
        (liftMfStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMfStmt q₁) (liftMfStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr Mf.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .decodeW)

open Turing.TM2.Stmt in
private noncomputable def eoplProg : EΛ Mf → TM2.Stmt (EΓ Mf) (EΛ Mf) (Eσ Mf)
  | .inr l => liftMfStmt Mf (Mf.tm.m l)
  -- Phase 0: decode `x`, run lifted `Mf`, decode `w := f x`
  | .inl .decodeX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeX)
      (load (fun _ => .inl none) (goto fun _ => .inl .revCopyX))
  | .inl .revCopyX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .inp) (fun v => (eOpt Mf v).getD false) <|
       push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun false) <|
       push (.inr Mf.tm.k₀) (fun v => Mf.inputAlphabet.invFun ((eOpt Mf v).getD false)) <|
       push (.inr Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revCopyX))
      (load (fun _ => .inr Mf.tm.initialState) (goto fun _ => .inr Mf.tm.main))
  | .inl .decodeW =>
    pop (.inr Mf.tm.k₁) (fun _ o => .inl (o.map Mf.outputAlphabet.toFun)) <|
    branch (fun v => (eOpt Mf v).isSome)
      (pop (.inr Mf.tm.k₁) (fun _ o => .inl (o.map Mf.outputAlphabet.toFun)) <|
       push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       pop (.inr Mf.tm.k₁) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeW)
      (load (fun _ => .inl none) (goto fun _ => .inl .revW))
  | .inl .revW =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revW))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseN))
  -- Phase 1: parse `n ≥ 1`, split `cS, cP, cV` onto `sStk, pStk, vStk` (reversed), verify `|w| = n`
  | .inl .parseN =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (push (.inl .nStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl .parseN))
        (peek (.inl .nStk) (fun _ o => .inl o) <|
         branch (fun v => (eOpt Mf v).isSome)
           (load (fun _ => .inl none) (goto fun _ => .inl (.pcReadG .S)))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl (.pcReadG t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (push (.inl (pcDest t)) (fun _ => true) <|
         push (.inl .gStk) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcReadG t)))
        (push (.inl (pcDest t)) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcGateLoop t))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl (.pcGateLoop t) =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.pcGateA t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.pcCopyN t)))
  | .inl (.pcGateA t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (push (.inl (pcDest t)) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcGateA t)))
        (push (.inl (pcDest t)) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcGateB t))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl (.pcGateB t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (push (.inl (pcDest t)) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcGateB t)))
        (push (.inl (pcDest t)) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcGateLoop t))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl (.pcCopyN t) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .gStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.pcCopyN t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.pcRestN t)))
  | .inl (.pcRestN t) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.pcRestN t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.pcOutLoop t)))
  | .inl (.pcOutLoop t) =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.pcOutSkip t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (pcNext t)))
  | .inl (.pcOutSkip t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (push (.inl (pcDest t)) (fun _ => true) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcOutSkip t)))
        (push (.inl (pcDest t)) (fun _ => false) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.pcOutLoop t))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl .drainTrailInp =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainTrailInp))
      (load (fun _ => .inl none) (goto fun _ => .inl .cmpWLen))
  | .inl .cmpWLen =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp2) (fun _ => true) <|
       pop (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).isSome)
         (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .cmpWLen))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩))))
      (peek (.inl .wStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
         (load (fun _ => .inl none) (goto fun _ => .inl .restWLen)))
  | .inl .restWLen =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restWLen))
      (load (fun _ => .inl none) (goto fun _ => .inl .restNLen))
  | .inl .restNLen =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restNLen))
      (load (fun _ => .inl none) (goto fun _ => .inl (.prepCirc .evalP)))
  -- Phase 2: reusable multi-output NAND circuit evaluator `evalCirc`
  | .inl (.prepCirc t) =>
    pop (.inl (evCircSrc t)) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .inp) (fun v => (eOpt Mf v).getD false) <|
       match t with
       | .evalVW =>
         push (.inl .tmp2) (fun v => (eOpt Mf v).getD false) <|
         load (fun _ => .inl none) (goto fun _ => .inl (.prepCirc .evalVW))
       | _ => load (fun _ => .inl none) (goto fun _ => .inl (.prepCirc t)))
      (match t with
       | .evalVW => load (fun _ => .inl none) (goto fun _ => .inl .prepVRest)
       | _ => load (fun _ => .inl none) (goto fun _ => .inl (.prepWiresMove t)))
  | .inl .prepVRest =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .vStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .prepVRest))
      (load (fun _ => .inl none) (goto fun _ => .inl (.prepWiresMove .evalVW)))
  | .inl (.prepWiresMove t) =>
    pop (.inl (evWireSrc t)) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.prepWiresMove t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.prepWiresRest t)))
  | .inl (.prepWiresRest t) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl (evWireSrc t)) (fun v => (eOpt Mf v).getD false) <|
       push (.inl .wireStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.prepWiresRest t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evReadG t)))
  | .inl (.evReadG t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).getD false)
      (push (.inl .gStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evReadG t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evGateLoop t)))
  | .inl (.evGateLoop t) =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.evReadA t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evCopyN t)))
  | .inl (.evReadA t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).getD false)
      (push (.inl .idxStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evReadA t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evLookA t)))
  | .inl (.evLookA t) =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (pop (.inl .wireStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).isSome)
         (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.evLookA t)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.evLookA t))))
      (peek (.inl .wireStk) (fun _ o => .inl o) <|
       push (.inl .bitStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWA t)))
  | .inl (.evRestWA t) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wireStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWA t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evReadB t)))
  | .inl (.evReadB t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).getD false)
      (push (.inl .idxStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evReadB t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evLookB t)))
  | .inl (.evLookB t) =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (pop (.inl .wireStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).isSome)
         (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.evLookB t)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.evLookB t))))
      (peek (.inl .wireStk) (fun _ o => .inl o) <|
       push (.inl .bitStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWB t)))
  | .inl (.evRestWB t) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wireStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWB t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evAppMove t)))
  | .inl (.evAppMove t) =>
    pop (.inl .wireStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evAppMove t)))
      (pop (.inl .bitStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).getD false)
         (pop (.inl .bitStk) (fun _ o => .inl o) <|
          branch (fun v => (eOpt Mf v).getD false)
            (push (.inl .wireStk) (fun _ => false) <|
             load (fun _ => .inl none) (goto fun _ => .inl (.evAppRest t)))
            (push (.inl .wireStk) (fun _ => true) <|
             load (fun _ => .inl none) (goto fun _ => .inl (.evAppRest t))))
         (pop (.inl .bitStk) (fun _ _ => .inl none) <|
          push (.inl .wireStk) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.evAppRest t))))
  | .inl (.evAppRest t) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wireStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evAppRest t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evGateLoop t)))
  | .inl (.evCopyN t) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .gStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evCopyN t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evRestN t)))
  | .inl (.evRestN t) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestN t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evOutLoop t)))
  | .inl (.evOutLoop t) =>
    pop (.inl .gStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.evReadO t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evDrainWires t)))
  | .inl (.evReadO t) =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).getD false)
      (push (.inl .idxStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evReadO t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evLookO t)))
  | .inl (.evLookO t) =>
    pop (.inl .idxStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (pop (.inl .wireStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt Mf v).isSome)
         (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.evLookO t)))
         (load (fun _ => .inl none) (goto fun _ => .inl (.evLookO t))))
      (peek (.inl .wireStk) (fun _ o => .inl o) <|
       push (.inl (evResDest t)) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWO t)))
  | .inl (.evRestWO t) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wireStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.evRestWO t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.evOutLoop t)))
  | .inl (.evDrainWires t) =>
    pop (.inl .wireStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.evDrainWires t)))
      (load (fun _ => .inl none) (goto fun _ => .inl (evAfter t)))
  -- Phase 3: comparisons (`pw ≠ w`, `spw = w`, `val vw ≤ val vpw`)
  | .inl .revPW =>
    pop (.inl .res1Stk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .pwStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revPW))
      (load (fun _ => .inl none) (goto fun _ => .inl .cmpNePW))
  | .inl .cmpNePW =>
    pop (.inl .pwStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       branch (fun v => (eOpt Mf v).getD false)
         (pop (.inl .wStk) (fun _ o => .inl o) <|
          push (.inl .tmp2) (fun v => (eOpt Mf v).getD false) <|
          branch (fun v => (eOpt Mf v).getD false)
            (load (fun _ => .inl none) (goto fun _ => .inl .cmpNePW))
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpNeRest true))))
         (pop (.inl .wStk) (fun _ o => .inl o) <|
          push (.inl .tmp2) (fun v => (eOpt Mf v).getD false) <|
          branch (fun v => (eOpt Mf v).getD false)
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpNeRest true)))
            (load (fun _ => .inl none) (goto fun _ => .inl .cmpNePW))))
      (load (fun _ => .inl none) (goto fun _ => .inl (.cmpNeRest false)))
  | .inl (.cmpNeRest isNe) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .pwStk) (fun v => (eOpt Mf v).getD false) <|
       pop (.inl .tmp2) (fun _ o => .inl o) <|
       push (.inl .wStk) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.cmpNeRest isNe)))
      (if isNe then
        load (fun _ => .inl none) (goto fun _ => .inl (.prepCirc .evalS))
      else
        load (fun _ => .inl none) (goto fun _ => .inl .emitMoveW))
  | .inl .revWForSPW =>
    pop (.inl .wStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revWForSPW))
      (load (fun _ => .inl none) (goto fun _ => .inl (.cmpEqSPW true)))
  | .inl (.cmpEqSPW isEq) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .wStk) (fun v => (eOpt Mf v).getD false) <|
       branch (fun v => (eOpt Mf v).getD false)
         (pop (.inl .res1Stk) (fun _ o => .inl o) <|
          branch (fun v => (eOpt Mf v).getD false)
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpEqSPW isEq)))
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpEqSPW false))))
         (pop (.inl .res1Stk) (fun _ o => .inl o) <|
          branch (fun v => (eOpt Mf v).getD false)
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpEqSPW false)))
            (load (fun _ => .inl none) (goto fun _ => .inl (.cmpEqSPW isEq)))))
      (if isEq then
        load (fun _ => .inl none) (goto fun _ => .inl (.prepCirc .evalVW))
      else
        load (fun _ => .inl none) (goto fun _ => .inl .emitMoveW))
  | .inl .cmpLeV =>
    pop (.inl .res1Stk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (branch (fun v => (eOpt Mf v).getD false)
        (pop (.inl .res2Stk) (fun _ o => .inl o) <|
         branch (fun v => (eOpt Mf v).getD false)
           (load (fun _ => .inl none) (goto fun _ => .inl .cmpLeV))
           (load (fun _ => .inl none) (goto fun _ => .inl .emitMoveW)))
        (pop (.inl .res2Stk) (fun _ o => .inl o) <|
         branch (fun v => (eOpt Mf v).getD false)
           (load (fun _ => .inl none) (goto fun _ => .inl .emitMovePW))
           (load (fun _ => .inl none) (goto fun _ => .inl .cmpLeV))))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitMovePW))
  -- Phase 4: emit chosen output (`bitEncode w`, `bitEncode pw`, or `[]`) and drain all 15 working stacks
  | .inl .emitMoveW =>
    pop (.inl .wStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMoveW))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOutLoop))
  | .inl .emitMovePW =>
    pop (.inl .pwStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt Mf v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMovePW))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitOutLoop))
  | .inl .emitOutLoop =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (push (.inl .out) (fun _ => false) <|
       push (.inl .out) (fun v => (eOpt Mf v).getD false) <|
       push (.inl .out) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitOutLoop))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))
  | .inl (.drainAll idx) =>
    pop (.inl (epkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (eOpt Mf v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll idx)))
      (if h : idx.val < 14 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll ⟨idx.val + 1, by omega⟩))
      else
        load (fun _ => .inl none) halt)

private noncomputable abbrev eoplTM : FinTM2 where
  K := EK Mf
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := EΓ Mf
  Λ := EΛ Mf
  main := .inl .decodeX
  σ := Eσ Mf
  initialState := .inl none
  m := eoplProg Mf

private abbrev ECfg := TM2.Cfg (EΓ Mf) (EΛ Mf) (Eσ Mf)

private def mkEStk (st : EPreStks) (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    ∀ k : EK Mf, List (EΓ Mf k)
  | .inl k => st.get k
  | .inr k => sf k

private def empMf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) := fun _ => []

private def mfK0Stk (l : List (Mf.tm.Γ Mf.tm.k₀)) : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) :=
  @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (empMf Mf) Mf.tm.k₀ l

private def mfK1Stk (l : List (Mf.tm.Γ Mf.tm.k₁)) : ∀ k : Mf.tm.K, List (Mf.tm.Γ k) :=
  @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq (empMf Mf) Mf.tm.k₁ l

private def mkECfg (l : Option (EΛ Mf)) (v : Eσ Mf) (st : EPreStks)
    (sf : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) : ECfg Mf :=
  ⟨l, v, mkEStk Mf st sf⟩

@[simp] private lemma mkEStk_inl (st : EPreStks) (sf) (k : EPK) :
    mkEStk Mf st sf (.inl k) = st.get k := rfl

@[simp] private lemma mkEStk_inr (st : EPreStks) (sf) (k : Mf.tm.K) :
    mkEStk Mf st sf (.inr k) = sf k := rfl

@[simp] private lemma update_mkEStk_inl (st : EPreStks) (sf) (k : EPK) (val : List Bool) :
    Function.update (mkEStk Mf st sf) (.inl k) val = mkEStk Mf (st.set k val) sf := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkEStk_inr (st : EPreStks) (sf) (k : Mf.tm.K) (val : List (Mf.tm.Γ k)) :
    Function.update (mkEStk Mf st sf) (.inr k) val =
    mkEStk Mf st (@Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq sf k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

@[simp] private lemma mfK0Stk_nil : mfK0Stk Mf [] = empMf Mf := by
  funext k; dsimp only [mfK0Stk, Function.update, empMf]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mfK1Stk_nil : mfK1Stk Mf [] = empMf Mf := by
  funext k; dsimp only [mfK1Stk, Function.update, empMf]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mfK0Stk_self (l : List (Mf.tm.Γ Mf.tm.k₀)) : mfK0Stk Mf l Mf.tm.k₀ = l := by
  dsimp only [mfK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma mfK1Stk_self (l : List (Mf.tm.Γ Mf.tm.k₁)) : mfK1Stk Mf l Mf.tm.k₁ = l := by
  dsimp only [mfK1Stk]; exact Function.update_self _ _ _

@[simp] private lemma update_mfK0Stk (l₁ l₂ : List (Mf.tm.Γ Mf.tm.k₀)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
      (mfK0Stk Mf l₁) Mf.tm.k₀ l₂ = mfK0Stk Mf l₂ := by
  funext k; dsimp only [mfK0Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_mfK1Stk (l₁ l₂ : List (Mf.tm.Γ Mf.tm.k₁)) :
    @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq
      (mfK1Stk Mf l₁) Mf.tm.k₁ l₂ = mfK1Stk Mf l₂ := by
  funext k; dsimp only [mfK1Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_empMf_nil (k : Mf.tm.K) :
    @Function.update Mf.tm.K (fun j => List (Mf.tm.Γ j)) Mf.tm.kDecidableEq
      (empMf Mf) k [] = empMf Mf := by
  funext j; dsimp only [Function.update, empMf]; split_ifs with h
  · subst h; rfl
  · rfl

private noncomputable def eStepIter (t : ℕ) (cfg : ECfg Mf) : Option (ECfg Mf) :=
  (fun o => Option.bind o (TM2.step (eoplProg Mf)))^[t] (some cfg)

private lemma eStepIter_succ (t : ℕ) (cfg cfg' : ECfg Mf)
    (h : TM2.step (eoplProg Mf) cfg = some cfg') :
    eStepIter Mf (t + 1) cfg = eStepIter Mf t cfg' := by
  unfold eStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma eStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : ECfg Mf} {res : Option (ECfg Mf)}
    (h1 : eStepIter Mf t1 cfg = some cfg1) (h2 : eStepIter Mf t2 cfg1 = res) :
    eStepIter Mf (t1 + t2) cfg = res := by
  unfold eStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private def liftMfCfg (st : EPreStks) (cfg : Mf.tm.Cfg) : ECfg Mf :=
  match cfg.l with
  | some l => mkECfg Mf (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkECfg Mf (some (.inl .decodeW)) (.inl none) st cfg.stk

private lemma stepAux_liftMfStmt (st : EPreStks)
    (s : TM2.Stmt Mf.tm.Γ Mf.tm.Λ Mf.tm.σ)
    (v : Mf.tm.σ) (S : ∀ k : Mf.tm.K, List (Mf.tm.Γ k)) :
    TM2.stepAux (liftMfStmt Mf s) (.inr v) (mkEStk Mf st S) =
    liftMfCfg Mf st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq S k (f v :: S k) =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) (Classical.decEq Mf.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkEStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMfStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) Mf.tm.kDecidableEq S k (S k).tail =
        @Function.update Mf.tm.K (fun k => List (Mf.tm.Γ k)) (Classical.decEq Mf.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMfStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMfStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkECfg]
  | halt => simp [liftMfStmt, TM2.stepAux, liftMfCfg, mkECfg]

private lemma run_Mf_iter (st : EPreStks) :
    ∀ (t : ℕ) (cfg cfg' : Mf.tm.Cfg),
      (fun o => Option.bind o Mf.tm.step)^[t] (some cfg) = some cfg' →
      eStepIter Mf t (liftMfCfg Mf st cfg) = some (liftMfCfg Mf st cfg') := by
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
        have hstep : TM2.step (eoplProg Mf) (liftMfCfg Mf st ⟨some l, v, S⟩) =
            some (liftMfCfg Mf st cfg1) := by
          simp only [liftMfCfg, TM2.step, eoplProg, mkECfg]
          rw [stepAux_liftMfStmt]
          have hst' : some (TM2.stepAux (Mf.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [eStepIter_succ Mf t _ _ hstep]
        exact ih cfg1 cfg' h

-- Drain all 15 working stacks while preserving `st.out`
private lemma run_drainOne (idx : Fin 15) (st : EPreStks) :
    ∀ l : List Bool,
      eStepIter Mf l.length
        (mkECfg Mf (some (.inl (.drainAll idx))) (.inl none)
          (st.set (epkOfFin idx) l) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.drainAll idx))) (.inl none)
        (st.set (epkOfFin idx) []) (empMf Mf)) := by
  intro l; induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.drainAll idx))) (.inl none)
          (st.set (epkOfFin idx) (b :: t)) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.drainAll idx))) (.inl none)
        (st.set (epkOfFin idx) t) (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt]
    rw [eStepIter_succ Mf t.length _ _ hst]
    exact ih

private lemma step_drainNext (idx : Fin 15) (h : idx.val < 14) (st : EPreStks) :
    TM2.step (eoplProg Mf)
      (mkECfg Mf (some (.inl (.drainAll idx))) (.inl none)
        (st.set (epkOfFin idx) []) (empMf Mf)) =
    some (mkECfg Mf (some (.inl (.drainAll ⟨idx.val + 1, by omega⟩))) (.inl none)
      (st.set (epkOfFin idx) []) (empMf Mf)) := by
  simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, h]

private lemma step_drainLast (st : EPreStks) :
    TM2.step (eoplProg Mf)
      (mkECfg Mf (some (.inl (.drainAll ⟨14, by decide⟩))) (.inl none)
        (st.set .tmp2 []) (empMf Mf)) =
    some (mkECfg Mf none (.inl none) (st.set .tmp2 []) (empMf Mf)) := by
  simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, epkOfFin, EPreStks.get, EPreStks.set]

private lemma haltList_eopl (res : List Bool) :
    mkECfg Mf none (.inl none) { out := bitEncode res } (empMf Mf) =
    haltList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode res)) := by
  dsimp only [haltList, mkECfg, eoplTM]
  congr 1; funext j; rcases j with j | j
  · cases j <;> simp [mkEStk, EPreStks.get]
  · simp [mkEStk, empMf]

private lemma eStepIter_zero (c : ECfg Mf) : eStepIter Mf 0 c = some c := rfl

private lemma run_drainAll (st : EPreStks) (res : List Bool) (hout : st.out = bitEncode res) :
    eStepIter Mf (st.totalLen + 15)
      (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st (empMf Mf)) =
    some (haltList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode res))) := by
  rcases st with ⟨inp, nStk, wStk, pwStk, sStk, pStk, vStk, wireStk,
                  gStk, idxStk, bitStk, res1Stk, res2Stk, tmp1, tmp2, out⟩
  simp only at hout; subst hout
  dsimp only [EPreStks.totalLen]
  have s0a := run_drainOne Mf ⟨0, by decide⟩
    { inp := [], nStk := nStk, wStk := wStk, pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } inp
  have s0b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨0, by decide⟩ (by decide)
    { inp := [], nStk := nStk, wStk := wStk, pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s1a := run_drainOne Mf ⟨1, by decide⟩
    { nStk := [], wStk := wStk, pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } nStk
  have s1b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨1, by decide⟩ (by decide)
    { nStk := [], wStk := wStk, pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s2a := run_drainOne Mf ⟨2, by decide⟩
    { wStk := [], pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } wStk
  have s2b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨2, by decide⟩ (by decide)
    { wStk := [], pwStk := pwStk, sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s3a := run_drainOne Mf ⟨3, by decide⟩
    { pwStk := [], sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } pwStk
  have s3b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨3, by decide⟩ (by decide)
    { pwStk := [], sStk := sStk, pStk := pStk,
      vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s4a := run_drainOne Mf ⟨4, by decide⟩
    { sStk := [], pStk := pStk, vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk,
      bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2,
      out := bitEncode res } sStk
  have s4b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨4, by decide⟩ (by decide)
    { sStk := [], pStk := pStk, vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk,
      bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2,
      out := bitEncode res })
  have s5a := run_drainOne Mf ⟨5, by decide⟩
    { pStk := [], vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk,
      bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2,
      out := bitEncode res } pStk
  have s5b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨5, by decide⟩ (by decide)
    { pStk := [], vStk := vStk, wireStk := wireStk, gStk := gStk, idxStk := idxStk,
      bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2,
      out := bitEncode res })
  have s6a := run_drainOne Mf ⟨6, by decide⟩
    { vStk := [], wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } vStk
  have s6b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨6, by decide⟩ (by decide)
    { vStk := [], wireStk := wireStk, gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s7a := run_drainOne Mf ⟨7, by decide⟩
    { wireStk := [], gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } wireStk
  have s7b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨7, by decide⟩ (by decide)
    { wireStk := [], gStk := gStk, idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s8a := run_drainOne Mf ⟨8, by decide⟩
    { gStk := [], idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } gStk
  have s8b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨8, by decide⟩ (by decide)
    { gStk := [], idxStk := idxStk, bitStk := bitStk,
      res1Stk := res1Stk, res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s9a := run_drainOne Mf ⟨9, by decide⟩
    { idxStk := [], bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk,
      tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } idxStk
  have s9b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨9, by decide⟩ (by decide)
    { idxStk := [], bitStk := bitStk, res1Stk := res1Stk, res2Stk := res2Stk,
      tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s10a := run_drainOne Mf ⟨10, by decide⟩
    { bitStk := [], res1Stk := res1Stk, res2Stk := res2Stk,
      tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } bitStk
  have s10b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨10, by decide⟩ (by decide)
    { bitStk := [], res1Stk := res1Stk, res2Stk := res2Stk,
      tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s11a := run_drainOne Mf ⟨11, by decide⟩
    { res1Stk := [], res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } res1Stk
  have s11b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨11, by decide⟩ (by decide)
    { res1Stk := [], res2Stk := res2Stk, tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s12a := run_drainOne Mf ⟨12, by decide⟩
    { res2Stk := [], tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res } res2Stk
  have s12b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨12, by decide⟩ (by decide)
    { res2Stk := [], tmp1 := tmp1, tmp2 := tmp2, out := bitEncode res })
  have s13a := run_drainOne Mf ⟨13, by decide⟩
    { tmp1 := [], tmp2 := tmp2, out := bitEncode res } tmp1
  have s13b := eStepIter_succ Mf 0 _ _ (step_drainNext Mf ⟨13, by decide⟩ (by decide)
    { tmp1 := [], tmp2 := tmp2, out := bitEncode res })
  have s14a := run_drainOne Mf ⟨14, by decide⟩
    { tmp2 := [], out := bitEncode res } tmp2
  have s14b := eStepIter_succ Mf 0 _ _ (step_drainLast Mf { tmp2 := [], out := bitEncode res })
  dsimp only [epkOfFin, EPreStks.set] at s0a s0b s1a s1b s2a s2b s3a s3b s4a s4b s5a s5b s6a s6b
  dsimp only [epkOfFin, EPreStks.set] at s7a s7b s8a s8b s9a s9b s10a s10b s11a s11b s12a s12b s13a s13b s14a s14b
  simp only [Nat.zero_add, eStepIter_zero] at s0b s1b s2b s3b s4b s5b s6b s7b s8b s9b s10b s11b s12b s13b s14b
  have c := eStepIter_trans Mf s0a s0b
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s1a s1b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s2a s2b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s3a s3b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s4a s4b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s5a s5b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s6a s6b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s7a s7b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s8a s8b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s9a s9b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s10a s10b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s11a s11b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s12a s12b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s13a s13b)
  have c := eStepIter_trans Mf c (eStepIter_trans Mf s14a s14b)
  have hsum :
      inp.length + 1 + (nStk.length + 1) + (wStk.length + 1) + (pwStk.length + 1) +
        (sStk.length + 1) + (pStk.length + 1) + (vStk.length + 1) + (wireStk.length + 1) +
        (gStk.length + 1) + (idxStk.length + 1) + (bitStk.length + 1) + (res1Stk.length + 1) +
        (res2Stk.length + 1) + (tmp1.length + 1) + (tmp2.length + 1) =
      inp.length + nStk.length + wStk.length + pwStk.length + sStk.length + pStk.length +
        vStk.length + wireStk.length + gStk.length + idxStk.length + bitStk.length +
        res1Stk.length + res2Stk.length + tmp1.length + tmp2.length + 15 := by omega
  rw [hsum] at c
  exact c.trans (congrArg some (haltList_eopl Mf res))


private lemma eUnary_enc (k : ℕ) (rest : List Bool) :
    eUnary (List.replicate k true ++ (false :: rest)) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    rw [eUnary_true, ih]; rfl

private lemma eGates_append : ∀ (g : ℕ) (r1 r2 : List Bool) (gs : List (ℕ × ℕ)),
    eGates g r1 = some (gs, []) → eGates g (r1 ++ r2) = some (gs, r2) := by
  intro g; induction g with
  | zero =>
    intro r1 r2 gs h; rw [eGates_zero] at h; cases h; rfl
  | succ g ih =>
    intro r1 r2 gs h; rw [eGates_succ] at h ⊢
    cases h1 : eUnary r1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : eUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : eGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨gs1, r3⟩
          rw [h3] at h; simp only [Option.bind_some] at h; cases h
          have heq1 := eUnary_exact r1 p1.1 p1.2 h1
          have heq2 := eUnary_exact p1.2 p2.1 p2.2 h2
          have hu1 : eUnary (r1 ++ r2) = some (p1.1, p1.2 ++ r2) := by
            rw [heq1, List.append_assoc, List.cons_append]
            exact eUnary_enc p1.1 (p1.2 ++ r2)
          have hu2 : eUnary (p1.2 ++ r2) = some (p2.1, p2.2 ++ r2) := by
            rw [heq2, List.append_assoc, List.cons_append]
            exact eUnary_enc p2.1 (p2.2 ++ r2)
          rw [hu1]; simp only [Option.bind_eq_bind, Option.bind_some]
          rw [hu2]; simp only [Option.bind_some]
          rw [ih p2.2 r2 gs1 h3]; rfl

private lemma eNats_append : ∀ (k : ℕ) (r1 r2 : List Bool) (os : List ℕ),
    eNats k r1 = some (os, []) → eNats k (r1 ++ r2) = some (os, r2) := by
  intro k; induction k with
  | zero =>
    intro r1 r2 os h; rw [eNats_zero] at h; cases h; rfl
  | succ k ih =>
    intro r1 r2 os h; rw [eNats_succ] at h ⊢
    cases h1 : eUnary r1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : eNats k p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨os1, r2'⟩
        rw [h2] at h; simp only [Option.bind_some] at h; cases h
        have heq1 := eUnary_exact r1 p1.1 p1.2 h1
        have hu1 : eUnary (r1 ++ r2) = some (p1.1, p1.2 ++ r2) := by
          rw [heq1, List.append_assoc, List.cons_append]
          exact eUnary_enc p1.1 (p1.2 ++ r2)
        rw [hu1]; simp only [Option.bind_eq_bind, Option.bind_some]
        rw [ih p1.2 r2 os1 h2]; rfl

private lemma ePreStks_totalLen_set (st : EPreStks) (k : EPK) (hk : k ≠ .out) (v : List Bool) :
    (st.set k v).totalLen + (st.get k).length = st.totalLen + v.length := by
  cases k <;> first | exact absurd rfl hk | (cases st; dsimp only [EPreStks.set, EPreStks.get, EPreStks.totalLen]; omega)

-- Phase 0 lemmas
private lemma run_decodeX :
    ∀ (x acc : List Bool),
      eStepIter Mf (x.length + 1)
        (mkECfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode x, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .revCopyX)) (.inl none)
        { tmp1 := x.reverse ++ acc } (empMf Mf)) := by
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .decodeX)) (.inl none)
          { inp := bitEncode (b :: t), tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .decodeX)) (.inl none)
        { inp := bitEncode t, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        bitEncode_list_cons]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revCopyX :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .revCopyX)) (.inl none)
          { inp := acc, tmp1 := xs }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkECfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState)
        { inp := xs.reverse ++ acc }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (xs.reverse ++ acc))))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .revCopyX)) (.inl none)
          { inp := acc, tmp1 := b :: t }
          (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkECfg Mf (some (.inl .revCopyX)) (.inl none)
        { inp := b :: acc, tmp1 := t }
        (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode (b :: acc))))) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        bitEncode_list_cons]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeW (inp : List Bool) :
    ∀ (w acc : List Bool),
      eStepIter Mf (w.length + 1)
        (mkECfg Mf (some (.inl .decodeW)) (.inl none)
          { inp := inp, tmp1 := acc }
          (mfK1Stk Mf (List.map Mf.outputAlphabet.invFun (bitEncode w)))) =
      some (mkECfg Mf (some (.inl .revW)) (.inl none)
        { inp := inp, tmp1 := w.reverse ++ acc } (empMf Mf)) := by
  intro w; induction w with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set, empMf]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .decodeW)) (.inl none)
          { inp := inp, tmp1 := acc }
          (mfK1Stk Mf (List.map Mf.outputAlphabet.invFun (bitEncode (b :: t))))) =
      some (mkECfg Mf (some (.inl .decodeW)) (.inl none)
        { inp := inp, tmp1 := b :: acc }
        (mfK1Stk Mf (List.map Mf.outputAlphabet.invFun (bitEncode t)))) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        bitEncode_list_cons]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revW (inp : List Bool) :
    ∀ (ws acc : List Bool),
      eStepIter Mf (ws.length + 1)
        (mkECfg Mf (some (.inl .revW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := ws } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .parseN)) (.inl none)
        { inp := inp, wStk := ws.reverse ++ acc } (empMf Mf)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .revW)) (.inl none)
          { inp := inp, wStk := acc, tmp1 := b :: t } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .revW)) (.inl none)
        { inp := inp, wStk := b :: acc, tmp1 := t } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

-- Phase 1 lemmas: `parseN`, `parseCirc`, `drainTrailInp`, `cmpWLen`, `restWLen`, `restNLen`
private lemma run_parseN (w : List Bool) :
    ∀ (bs : List Bool) (a : ℕ),
      match eUnary bs with
      | none =>
        ∃ t st', t ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ bs.length + w.length + a ∧
          eStepIter Mf t
            (mkECfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, wStk := w, nStk := List.replicate a true } (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
      | some (n, rest) =>
        if n + a = 0 then
          ∃ t st', t ≤ 1 ∧ st'.out = [] ∧
            st'.totalLen ≤ rest.length + w.length ∧
            eStepIter Mf t
              (mkECfg Mf (some (.inl .parseN)) (.inl none)
                { inp := bs, wStk := w, nStk := List.replicate a true } (empMf Mf)) =
            some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
        else
          eStepIter Mf (n + 1)
            (mkECfg Mf (some (.inl .parseN)) (.inl none)
              { inp := bs, wStk := w, nStk := List.replicate a true } (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.pcReadG .S))) (.inl none)
            { inp := rest, wStk := w, nStk := List.replicate (n + a) true } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    intro a
    rw [eUnary_nil]; dsimp only
    refine ⟨1, { wStk := w, nStk := List.replicate a true }, le_rfl, rfl, ?_, ?_⟩
    · simp [EPreStks.totalLen]; omega
    · refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro a
    cases b with
    | false =>
      rw [eUnary_false]; dsimp only
      by_cases ha : 0 + a = 0
      · rw [if_pos ha]
        have ha0 : a = 0 := by omega
        subst ha0
        refine ⟨1, { inp := t, wStk := w }, le_rfl, rfl, ?_, ?_⟩
        · simp [EPreStks.totalLen]
        · refine eStepIter_succ Mf 0 _ _ ?_
          simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      · rw [if_neg ha]
        have ha_pos : ∃ k, a = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rcases ha_pos with ⟨k, rfl⟩
        simp only [zero_add]
        refine eStepIter_succ Mf 0 _ _ ?_
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
    | true =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl .parseN)) (.inl none)
            { inp := true :: t, wStk := w, nStk := List.replicate a true } (empMf Mf)) =
        some (mkECfg Mf (some (.inl .parseN)) (.inl none)
          { inp := t, wStk := w, nStk := List.replicate (a + 1) true } (empMf Mf)) := by
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      have hrec := ih (a + 1)
      rw [eUnary_true]
      cases hu : eUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout, htot, hrun⟩
        refine ⟨t1 + 1, st', by simp; omega, hout, by simp; omega, ?_⟩
        rw [eStepIter_succ Mf t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        have hne1 : n + (a + 1) ≠ 0 := by omega
        have hne2 : n + 1 + a ≠ 0 := by omega
        rw [if_neg hne1] at hrec
        rw [if_neg hne2, eStepIter_succ Mf (n + 1) _ _ hst,
          show n + 1 + a = n + (a + 1) by omega]
        exact hrec

private lemma run_pcReadG (t : ParseTag) (st : EPreStks) (hout : st.out = []) :
    ∀ (bs acc : List Bool) (a : ℕ),
      let mkS (i r : List Bool) (c : ℕ) :=
        ((st.set .inp i).set (pcDest t) r).set .gStk (List.replicate c true)
      match eUnary bs with
      | none =>
        ∃ t1 st', t1 ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ (mkS bs acc a).totalLen + bs.length ∧
          eStepIter Mf t1 (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none) (mkS bs acc a) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
      | some (g, rest) =>
        eStepIter Mf (g + 1) (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none) (mkS bs acc a) (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.pcGateLoop t))) (.inl none)
          (mkS rest ((List.replicate g true ++ [false]).reverse ++ acc) (g + a)) (empMf Mf)) := by
  have hd_inp : pcDest t ≠ .inp := by cases t <;> decide
  have hd_g : pcDest t ≠ .gStk := by cases t <;> decide
  have hd_out : pcDest t ≠ .out := by cases t <;> decide
  have hinp_g : EPK.inp ≠ .gStk := by decide
  intro bs; induction bs with
  | nil =>
    intro acc a
    rw [eUnary_nil]; dsimp only
    refine ⟨1, ((st.set .inp []).set (pcDest t) acc).set .gStk (List.replicate a true),
      le_rfl, ?_, by omega, ?_⟩
    · cases t <;> cases st <;> simpa [pcDest, EPreStks.set] using hout
    · refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt,
        EPreStks.get_set_ne _ hinp_g.symm]
      cases t <;> cases st <;> rfl
  | cons b r ih =>
    intro acc a
    cases b with
    | false =>
      rw [eUnary_false]; dsimp only
      simp only [zero_add, List.replicate_zero, List.nil_append, List.reverse_singleton,
        List.singleton_append]
      refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt,
        EPreStks.get_set_ne _ hinp_g.symm, EPreStks.get_set_ne _ hd_inp]
      cases t <;> cases st <;> rfl
    | true =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none)
            (((st.set .inp (true :: r)).set (pcDest t) acc).set .gStk (List.replicate a true))
            (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none)
          (((st.set .inp r).set (pcDest t) (true :: acc)).set .gStk (List.replicate (a + 1) true))
          (empMf Mf)) := by
        simp only [TM2.step, eoplProg, TM2.stepAux, mkECfg, mkEStk_inl,
          EPreStks.get_set_ne _ hinp_g.symm, EPreStks.get_set_ne _ hd_inp.symm,
          EPreStks.get_set_self, List.head?_cons, List.tail_cons, eOpt, Option.isSome_some,
          cond_true, Option.getD_some, update_mkEStk_inl, EPreStks.get_set_ne _ hd_inp,
          EPreStks.get_set_ne _ hd_g.symm, EPreStks.get_set_ne _ hinp_g,
          EPreStks.get_set_ne _ hd_g, List.replicate_succ]
        congr 2; cases t <;> cases st <;> rfl
      have hrec := ih (true :: acc) (a + 1)
      rw [eUnary_true]
      cases hu : eUnary r with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout', htot, hrun⟩
        have htot_step :
            (((st.set .inp r).set (pcDest t) (true :: acc)).set .gStk (List.replicate (a + 1) true)).totalLen ≤
            (((st.set .inp (true :: r)).set (pcDest t) acc).set .gStk (List.replicate a true)).totalLen + 1 := by
          cases t <;> cases st <;> simp [pcDest, EPreStks.set, EPreStks.totalLen] <;> omega
        refine ⟨t1 + 1, st', by simp; omega, hout', by simp; omega, ?_⟩
        rw [eStepIter_succ Mf t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨g, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [eStepIter_succ Mf (g + 1) _ _ hst, show g + 1 + a = g + (a + 1) by omega]
        simpa only [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.nil_append] using hrec

private lemma run_pcSkipUnary (t : ParseTag) (lbl nxt : ELab)
    (hprog : eoplProg Mf (.inl lbl) =
      TM2.Stmt.pop (.inl .inp) (fun _ o => .inl o)
        (TM2.Stmt.branch (fun v => (eOpt Mf v).isSome)
          (TM2.Stmt.branch (fun v => (eOpt Mf v).getD false)
            (TM2.Stmt.push (.inl (pcDest t)) (fun _ => true)
              (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl lbl)))
            (TM2.Stmt.push (.inl (pcDest t)) (fun _ => false)
              (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl nxt))))
          (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl (.drainAll ⟨0, by decide⟩)))))
    (st : EPreStks) (hout : st.out = []) :
    ∀ (bs acc : List Bool),
      let mkS (i r : List Bool) := (st.set .inp i).set (pcDest t) r
      match eUnary bs with
      | none =>
        ∃ t1 st', t1 ≤ bs.length + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ (mkS bs acc).totalLen ∧
          eStepIter Mf t1 (mkECfg Mf (some (.inl lbl)) (.inl none) (mkS bs acc) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
      | some (k, rest) =>
        eStepIter Mf (k + 1) (mkECfg Mf (some (.inl lbl)) (.inl none) (mkS bs acc) (empMf Mf)) =
        some (mkECfg Mf (some (.inl nxt)) (.inl none)
          (mkS rest ((List.replicate k true ++ [false]).reverse ++ acc)) (empMf Mf)) := by
  have hd_inp : pcDest t ≠ .inp := by cases t <;> decide
  intro bs; induction bs with
  | nil =>
    intro acc
    rw [eUnary_nil]; dsimp only
    refine ⟨1, (st.set .inp []).set (pcDest t) acc, le_rfl, ?_, le_rfl, ?_⟩
    · cases t <;> cases st <;> simpa [pcDest, EPreStks.set] using hout
    · refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt]
      cases t <;> cases st <;> rfl
  | cons b r ih =>
    intro acc
    cases b with
    | false =>
      rw [eUnary_false]; dsimp only
      simp only [zero_add, List.replicate_zero, List.nil_append, List.reverse_singleton,
        List.singleton_append]
      refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get_set_ne _ hd_inp]
      cases t <;> cases st <;> rfl
    | true =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl lbl)) (.inl none) ((st.set .inp (true :: r)).set (pcDest t) acc)
            (empMf Mf)) =
        some (mkECfg Mf (some (.inl lbl)) (.inl none)
          ((st.set .inp r).set (pcDest t) (true :: acc)) (empMf Mf)) := by
        simp only [TM2.step, hprog, TM2.stepAux, mkECfg, mkEStk_inl,
          EPreStks.get_set_ne _ hd_inp.symm, EPreStks.get_set_self, List.head?_cons,
          List.tail_cons, eOpt, Option.isSome_some, cond_true, Option.getD_some,
          update_mkEStk_inl, EPreStks.get_set_ne _ hd_inp]
        congr 2; cases t <;> cases st <;> rfl
      have hrec := ih (true :: acc)
      rw [eUnary_true]
      cases hu : eUnary r with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rcases hrec with ⟨t1, st', ht1, hout', htot, hrun⟩
        have htot_eq :
            ((st.set .inp r).set (pcDest t) (true :: acc)).totalLen =
            ((st.set .inp (true :: r)).set (pcDest t) acc).totalLen := by
          cases t <;> cases st <;> simp [pcDest, EPreStks.set, EPreStks.totalLen] <;> omega
        refine ⟨t1 + 1, st', by simp; omega, hout', by omega, ?_⟩
        rw [eStepIter_succ Mf t1 _ _ hst]; exact hrun
      | some p =>
        rcases p with ⟨k, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        rw [eStepIter_succ Mf (k + 1) _ _ hst]
        simpa only [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.nil_append] using hrec

private lemma run_pcGateLoop (t : ParseTag) (st : EPreStks) (hout : st.out = []) :
    ∀ (g : ℕ) (bs acc : List Bool),
      let mkS (i r : List Bool) (c : ℕ) :=
        ((st.set .inp i).set (pcDest t) r).set .gStk (List.replicate c true)
      match eGates g bs with
      | none =>
        ∃ t1 st', t1 ≤ bs.length + g + 2 ∧ st'.out = [] ∧
          st'.totalLen ≤ (mkS bs acc g).totalLen ∧
          eStepIter Mf t1 (mkECfg Mf (some (.inl (.pcGateLoop t))) (.inl none) (mkS bs acc g) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
      | some (gs, rest) =>
        ∃ rawG : List Bool, bs = rawG ++ rest ∧ eGates g rawG = some (gs, []) ∧
          eStepIter Mf (rawG.length + g + 1)
            (mkECfg Mf (some (.inl (.pcGateLoop t))) (.inl none) (mkS bs acc g) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.pcCopyN t))) (.inl none)
            (mkS rest (rawG.reverse ++ acc) 0) (empMf Mf)) := by
  have hd_g : pcDest t ≠ .gStk := by cases t <;> decide
  have hinp_g : EPK.inp ≠ .gStk := by decide
  intro g; induction g with
  | zero =>
    intro bs acc
    rw [eGates_zero]; dsimp only
    refine ⟨[], rfl, rfl, ?_⟩
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt]
  | succ g ih =>
    intro bs acc
    have hstep0 : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.pcGateLoop t))) (.inl none)
          (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (g + 1) true)) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcGateA t))) (.inl none)
        (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate g true)) (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, List.replicate_succ]
    have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hstep0
    let stG := st.set .gStk (List.replicate g true)
    have houtG : stG.out = [] := by cases st; simpa [stG, EPreStks.set] using hout
    have hstG_eq : ∀ i r,
        ((st.set .inp i).set (pcDest t) r).set .gStk (List.replicate g true) =
        (stG.set .inp i).set (pcDest t) r := by
      intro i r; cases t <;> cases st <;> rfl
    have htot_dec :
        ((stG.set .inp bs).set (pcDest t) acc).totalLen ≤
        (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (g + 1) true)).totalLen := by
      cases t <;> cases st <;> simp [stG, pcDest, EPreStks.set, EPreStks.totalLen]
    rw [eGates_succ]
    have hA := run_pcSkipUnary Mf t (.pcGateA t) (.pcGateB t) rfl stG houtG bs acc
    cases huA : eUnary bs with
    | none =>
      rw [huA] at hA; simp only [Option.bind_eq_bind, Option.bind_none] at ⊢; dsimp only at hA ⊢
      rcases hA with ⟨tA, st', htA, hout', htotA, hrunA⟩
      rw [← hstG_eq] at hrunA
      refine ⟨1 + tA, st', by omega, hout', by omega, eStepIter_trans Mf s0 hrunA⟩
    | some pA =>
      rcases pA with ⟨a, bs1⟩
      rw [huA] at hA; simp only [Option.bind_eq_bind, Option.bind_some] at ⊢; dsimp only at hA ⊢
      have hlA := eUnary_len bs a bs1 huA
      have hexA := eUnary_exact bs a bs1 huA
      set rA := List.replicate a true ++ [false]
      have hrA_len : rA.length = a + 1 := by simp [rA]
      rw [← hstG_eq, ← hstG_eq] at hA
      have hB := run_pcSkipUnary Mf t (.pcGateB t) (.pcGateLoop t) rfl stG houtG bs1 (rA.reverse ++ acc)
      cases huB : eUnary bs1 with
      | none =>
        rw [huB] at hB; simp only [Option.bind_none] at ⊢; dsimp only at hB ⊢
        rcases hB with ⟨tB, st', htB, hout', htotB, hrunB⟩
        rw [← hstG_eq] at hrunB
        have htot_mid :
            ((stG.set .inp bs1).set (pcDest t) (rA.reverse ++ acc)).totalLen =
            ((stG.set .inp bs).set (pcDest t) acc).totalLen := by
          cases t <;> cases st <;>
            simp [stG, pcDest, EPreStks.set, EPreStks.totalLen, hrA_len] <;> omega
        refine ⟨1 + (a + 1) + tB, st', by omega, hout', by omega,
          eStepIter_trans Mf (eStepIter_trans Mf s0 hA) hrunB⟩
      | some pB =>
        rcases pB with ⟨b, bs2⟩
        rw [huB] at hB; simp only [Option.bind_some] at ⊢; dsimp only at hB ⊢
        have hlB := eUnary_len bs1 b bs2 huB
        have hexB := eUnary_exact bs1 b bs2 huB
        set rB := List.replicate b true ++ [false]
        have hrB_len : rB.length = b + 1 := by simp [rB]
        rw [← hstG_eq, ← hstG_eq] at hB
        have hrec := ih bs2 (rB.reverse ++ (rA.reverse ++ acc))
        cases hGs : eGates g bs2 with
        | none =>
          rw [hGs] at hrec; simp only [Option.bind_none] at ⊢; dsimp only at hrec ⊢
          rcases hrec with ⟨t2, st', ht2, hout', htot2, hrun2⟩
          have htot_mid2 :
              (((st.set .inp bs2).set (pcDest t) (rB.reverse ++ (rA.reverse ++ acc))).set .gStk
                (List.replicate g true)).totalLen ≤
              (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (g + 1) true)).totalLen := by
            cases t <;> cases st <;>
              simp [pcDest, EPreStks.set, EPreStks.totalLen, hrA_len, hrB_len] <;> omega
          refine ⟨1 + (a + 1) + (b + 1) + t2, st', by omega, hout', by omega,
            eStepIter_trans Mf (eStepIter_trans Mf (eStepIter_trans Mf s0 hA) hB) hrun2⟩
        | some pGs =>
          rcases pGs with ⟨gs1, rest⟩
          rw [hGs] at hrec; simp only [Option.bind_some] at ⊢; dsimp only at hrec ⊢
          rcases hrec with ⟨rawG1, hbs2_eq, hrawG1, hrun2⟩
          refine ⟨rA ++ rB ++ rawG1, ?_, ?_, ?_⟩
          · rw [hexA, hexB, hbs2_eq]
            simp only [rA, rB, List.append_assoc, List.cons_append, List.nil_append]
          · rw [eGates_succ]
            have h1 : eUnary (rA ++ rB ++ rawG1) = some (a, rB ++ rawG1) := by
              simp only [rA, List.append_assoc, List.cons_append, List.nil_append]
              exact eUnary_enc a (rB ++ rawG1)
            have h2 : eUnary (rB ++ rawG1) = some (b, rawG1) := by
              simp only [rB, List.append_assoc, List.cons_append, List.nil_append]
              exact eUnary_enc b rawG1
            rw [h1]; simp only [Option.bind_eq_bind, Option.bind_some]
            rw [h2]; simp only [Option.bind_some, hrawG1]
          · have c := eStepIter_trans Mf (eStepIter_trans Mf (eStepIter_trans Mf s0 hA) hB) hrun2
            rw [show 1 + (a + 1) + (b + 1) + (rawG1.length + g + 1) =
                (rA ++ rB ++ rawG1).length + (g + 1) + 1 by
                  simp only [List.length_append, hrA_len, hrB_len]; omega] at c
            simpa only [List.reverse_append, List.append_assoc] using c

private lemma run_pcCopyN (t : ParseTag) (st : EPreStks) :
    ∀ (k a b : ℕ),
      eStepIter Mf (k + 1)
        (mkECfg Mf (some (.inl (.pcCopyN t))) (.inl none)
          { st with nStk := List.replicate k true, gStk := List.replicate a true,
                    tmp2 := List.replicate b true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcRestN t))) (.inl none)
        { st with nStk := [], gStk := List.replicate (k + a) true,
                  tmp2 := List.replicate (k + b) true } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a b
    simp only [zero_add, List.replicate_zero]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro a b
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.pcCopyN t))) (.inl none)
          { st with nStk := List.replicate (k + 1) true, gStk := List.replicate a true,
                    tmp2 := List.replicate b true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcCopyN t))) (.inl none)
        { st with nStk := List.replicate k true, gStk := List.replicate (a + 1) true,
                  tmp2 := List.replicate (b + 1) true } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst,
      ih (a + 1) (b + 1), show k + (a + 1) = k + 1 + a by omega,
      show k + (b + 1) = k + 1 + b by omega]

private lemma run_pcRestN (t : ParseTag) (st : EPreStks) :
    ∀ (k a : ℕ),
      eStepIter Mf (k + 1)
        (mkECfg Mf (some (.inl (.pcRestN t))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate k true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcOutLoop t))) (.inl none)
        { st with nStk := List.replicate (k + a) true, tmp2 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.pcRestN t))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcRestN t))) (.inl none)
        { st with nStk := List.replicate (a + 1) true, tmp2 := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_pcOutLoop (t : ParseTag) (st : EPreStks) (hout : st.out = []) :
    ∀ (k : ℕ) (bs acc : List Bool),
      let mkS (i r : List Bool) (c : ℕ) :=
        ((st.set .inp i).set (pcDest t) r).set .gStk (List.replicate c true)
      match eNats k bs with
      | none =>
        ∃ t1 st', t1 ≤ bs.length + k + 2 ∧ st'.out = [] ∧
          st'.totalLen ≤ (mkS bs acc k).totalLen ∧
          eStepIter Mf t1 (mkECfg Mf (some (.inl (.pcOutLoop t))) (.inl none) (mkS bs acc k) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
      | some (os, rest) =>
        ∃ rawO : List Bool, bs = rawO ++ rest ∧ eNats k rawO = some (os, []) ∧
          eStepIter Mf (rawO.length + k + 1)
            (mkECfg Mf (some (.inl (.pcOutLoop t))) (.inl none) (mkS bs acc k) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (pcNext t))) (.inl none)
            (mkS rest (rawO.reverse ++ acc) 0) (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro bs acc
    rw [eNats_zero]; dsimp only
    refine ⟨[], rfl, rfl, ?_⟩
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt]
  | succ k ih =>
    intro bs acc
    have hstep0 : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.pcOutLoop t))) (.inl none)
          (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (k + 1) true)) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.pcOutSkip t))) (.inl none)
        (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate k true)) (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, List.replicate_succ]
    have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hstep0
    let stG := st.set .gStk (List.replicate k true)
    have houtG : stG.out = [] := by cases st; simpa [stG, EPreStks.set] using hout
    have hstG_eq : ∀ i r,
        ((st.set .inp i).set (pcDest t) r).set .gStk (List.replicate k true) =
        (stG.set .inp i).set (pcDest t) r := by
      intro i r; cases t <;> cases st <;> rfl
    have htot_dec :
        ((stG.set .inp bs).set (pcDest t) acc).totalLen ≤
        (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (k + 1) true)).totalLen := by
      cases t <;> cases st <;> simp [stG, pcDest, EPreStks.set, EPreStks.totalLen]
    rw [eNats_succ]
    have hO := run_pcSkipUnary Mf t (.pcOutSkip t) (.pcOutLoop t) rfl stG houtG bs acc
    cases huO : eUnary bs with
    | none =>
      rw [huO] at hO; simp only [Option.bind_eq_bind, Option.bind_none] at ⊢; dsimp only at hO ⊢
      rcases hO with ⟨tO, st', htO, hout', htotO, hrunO⟩
      rw [← hstG_eq] at hrunO
      refine ⟨1 + tO, st', by omega, hout', by omega, eStepIter_trans Mf s0 hrunO⟩
    | some pO =>
      rcases pO with ⟨a, bs1⟩
      rw [huO] at hO; simp only [Option.bind_eq_bind, Option.bind_some] at ⊢; dsimp only at hO ⊢
      have hlO := eUnary_len bs a bs1 huO
      have hexO := eUnary_exact bs a bs1 huO
      set rO := List.replicate a true ++ [false]
      have hrO_len : rO.length = a + 1 := by simp [rO]
      rw [← hstG_eq, ← hstG_eq] at hO
      have hrec := ih bs1 (rO.reverse ++ acc)
      cases hNs : eNats k bs1 with
      | none =>
        rw [hNs] at hrec; simp only [Option.bind_none] at ⊢; dsimp only at hrec ⊢
        rcases hrec with ⟨t2, st', ht2, hout', htot2, hrun2⟩
        have htot_mid :
            (((st.set .inp bs1).set (pcDest t) (rO.reverse ++ acc)).set .gStk
              (List.replicate k true)).totalLen ≤
            (((st.set .inp bs).set (pcDest t) acc).set .gStk (List.replicate (k + 1) true)).totalLen := by
          cases t <;> cases st <;>
            simp [pcDest, EPreStks.set, EPreStks.totalLen, hrO_len] <;> omega
        refine ⟨1 + (a + 1) + t2, st', by omega, hout', by omega,
          eStepIter_trans Mf (eStepIter_trans Mf s0 hO) hrun2⟩
      | some pNs =>
        rcases pNs with ⟨os1, rest⟩
        rw [hNs] at hrec; simp only [Option.bind_some] at ⊢; dsimp only at hrec ⊢
        rcases hrec with ⟨rawO1, hbs1_eq, hrawO1, hrun2⟩
        refine ⟨rO ++ rawO1, ?_, ?_, ?_⟩
        · rw [hexO, hbs1_eq]
          simp only [rO, List.append_assoc, List.cons_append, List.nil_append]
        · rw [eNats_succ]
          have h1 : eUnary (rO ++ rawO1) = some (a, rawO1) := by
            simp only [rO, List.append_assoc, List.cons_append, List.nil_append]
            exact eUnary_enc a rawO1
          rw [h1]; simp only [Option.bind_eq_bind, Option.bind_some, hrawO1]
        · have c := eStepIter_trans Mf (eStepIter_trans Mf s0 hO) hrun2
          rw [show 1 + (a + 1) + (rawO1.length + k + 1) =
              (rO ++ rawO1).length + (k + 1) + 1 by
                simp only [List.length_append, hrO_len]; omega] at c
          simpa only [List.reverse_append, List.append_assoc] using c

private lemma run_parseCirc (t : ParseTag) (st : EPreStks) (n : ℕ) (bs : List Bool)
    (hout : st.out = []) (hn : st.nStk = List.replicate n true) (hg : st.gStk = [])
    (ht2 : st.tmp2 = []) (hdest : st.get (pcDest t) = []) (hinp : st.inp = bs) :
    match eCirc n bs with
    | none =>
      ∃ t1 st', t1 ≤ 2 * bs.length + 3 * n + 6 ∧ st'.out = [] ∧
        st'.totalLen ≤ st.totalLen + bs.length + n ∧
        eStepIter Mf t1 (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none) st (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf))
    | some (c, rest) =>
      ∃ rawC : List Bool, bs = rawC ++ rest ∧ eCirc n rawC = some (c, []) ∧
        ∃ t1, t1 ≤ 2 * rawC.length + 3 * n + 6 ∧
          eStepIter Mf t1 (mkECfg Mf (some (.inl (.pcReadG t))) (.inl none) st (empMf Mf)) =
          some (mkECfg Mf (some (.inl (pcNext t))) (.inl none)
            ((st.set .inp rest).set (pcDest t) rawC.reverse) (empMf Mf)) := by
  have hst_eq : ((st.set .inp bs).set (pcDest t) []).set .gStk (List.replicate 0 true) = st := by
    cases t <;> cases st <;> simp only [pcDest, EPreStks.get, EPreStks.set, List.replicate_zero] at hdest hinp hg ⊢ <;>
      subst hinp <;> subst hg <;> subst hdest <;> rfl
  dsimp only [eCirc]
  have hrG := run_pcReadG Mf t st hout bs [] 0
  simp only [add_zero, List.append_nil, hst_eq] at hrG
  cases huG : eUnary bs with
  | none =>
    rw [huG] at hrG; simp only [Option.bind_eq_bind, Option.bind_none] at ⊢; dsimp only at hrG ⊢
    rcases hrG with ⟨tG, st', htG, hout', htotG, hrunG⟩
    refine ⟨tG, st', by omega, hout', by omega, hrunG⟩
  | some pG =>
    rcases pG with ⟨g, bs1⟩
    rw [huG] at hrG; simp only [Option.bind_eq_bind, Option.bind_some] at ⊢; dsimp only at hrG ⊢
    have hlG := eUnary_len bs g bs1 huG
    have hexG := eUnary_exact bs g bs1 huG
    set rG := List.replicate g true ++ [false]
    have hrG_len : rG.length = g + 1 := by simp [rG]
    have hGL := run_pcGateLoop Mf t st hout g bs1 rG.reverse
    cases hGs : eGates g bs1 with
    | none =>
      rw [hGs] at hGL; simp only [Option.bind_none] at ⊢; dsimp only at hGL ⊢
      rcases hGL with ⟨tGL, st', htGL, hout', htotGL, hrunGL⟩
      have htot_mid :
          (((st.set .inp bs1).set (pcDest t) rG.reverse).set .gStk (List.replicate g true)).totalLen ≤
          st.totalLen + bs.length := by
        cases t <;> cases st <;>
          simp only [pcDest, EPreStks.get, EPreStks.set, EPreStks.totalLen] at hdest hinp hg ⊢ <;>
          subst hinp <;> subst hg <;> subst hdest <;>
          simp [hrG_len] <;> omega
      refine ⟨g + 1 + tGL, st', by omega, hout', by omega, eStepIter_trans Mf hrG hrunGL⟩
    | some pGs =>
      rcases pGs with ⟨gs, bs2⟩
      rw [hGs] at hGL; simp only [Option.bind_some] at ⊢; dsimp only at hGL ⊢
      rcases hGL with ⟨rawG, hbs1_eq, hrawG, hrunGL⟩
      have hrawG_len : rawG.length + bs2.length = bs1.length := by
        rw [hbs1_eq, List.length_append]
      let stMid := (st.set .inp bs2).set (pcDest t) (rawG.reverse ++ rG.reverse)
      have hmid_eq :
          ((st.set .inp bs2).set (pcDest t) (rawG.reverse ++ rG.reverse)).set .gStk (List.replicate 0 true) =
          { stMid with nStk := List.replicate n true, gStk := [], tmp2 := [] } := by
        cases t <;> cases st <;>
          simp only [pcDest, EPreStks.set, List.replicate_zero, stMid] at hn hg ht2 ⊢ <;>
          subst hn <;> subst hg <;> subst ht2 <;> rfl
      rw [hmid_eq] at hrunGL
      have sCp := run_pcCopyN Mf t stMid n 0 0
      simp only [add_zero, List.replicate_zero] at sCp
      have sRn := run_pcRestN Mf t { stMid with gStk := List.replicate n true } n 0
      simp only [add_zero, List.replicate_zero] at sRn
      have hmid_eq2 :
          { stMid with gStk := List.replicate n true, nStk := List.replicate n true, tmp2 := [] } =
          ((st.set .inp bs2).set (pcDest t) (rawG.reverse ++ rG.reverse)).set .gStk (List.replicate n true) := by
        cases t <;> cases st <;>
          simp only [pcDest, EPreStks.set, stMid] at hn hg ht2 ⊢ <;>
          subst hn <;> subst hg <;> subst ht2 <;> rfl
      rw [hmid_eq2] at sRn
      have cPre := eStepIter_trans Mf (eStepIter_trans Mf hrG hrunGL) (eStepIter_trans Mf sCp sRn)
      have hOL := run_pcOutLoop Mf t st hout n bs2 (rawG.reverse ++ rG.reverse)
      cases hNs : eNats n bs2 with
      | none =>
        rw [hNs] at hOL; simp only [Option.bind_none] at ⊢; dsimp only at hOL ⊢
        rcases hOL with ⟨tOL, st', htOL, hout', htotOL, hrunOL⟩
        have htot_mid2 :
            (((st.set .inp bs2).set (pcDest t) (rawG.reverse ++ rG.reverse)).set .gStk
              (List.replicate n true)).totalLen ≤ st.totalLen + n := by
          cases t <;> cases st <;>
            simp only [pcDest, EPreStks.get, EPreStks.set, EPreStks.totalLen] at hdest hinp hg ⊢ <;>
            subst hinp <;> subst hg <;> subst hdest <;>
            simp [hrG_len] <;> omega
        refine ⟨_, st', by omega, hout', by omega, eStepIter_trans Mf cPre hrunOL⟩
      | some pNs =>
        rcases pNs with ⟨os, rest⟩
        rw [hNs] at hOL; simp only [Option.bind_some] at ⊢; dsimp only at hOL ⊢
        rcases hOL with ⟨rawO, hbs2_eq, hrawO, hrunOL⟩
        have hrawO_len : rawO.length + rest.length = bs2.length := by
          rw [hbs2_eq, List.length_append]
        have c := eStepIter_trans Mf cPre hrunOL
        have hrev : rawO.reverse ++ (rawG.reverse ++ rG.reverse) = (rG ++ rawG ++ rawO).reverse := by
          simp only [List.reverse_append, List.append_assoc]
        have hzero : ((st.set .inp rest).set (pcDest t) (rG ++ rawG ++ rawO).reverse).set .gStk
            (List.replicate 0 true) =
            (st.set .inp rest).set (pcDest t) (rG ++ rawG ++ rawO).reverse := by
          cases t <;> cases st <;> simp only [pcDest, EPreStks.set, List.replicate_zero] at hg ⊢ <;>
            subst hg <;> rfl
        rw [hrev, hzero] at c
        refine ⟨rG ++ rawG ++ rawO, ?_, ?_,
          g + 1 + (rawG.length + g + 1) + (n + 1 + (n + 1)) + (rawO.length + n + 1), ?_, c⟩
        · rw [hexG, hbs1_eq, hbs2_eq]
          simp only [rG, List.append_assoc, List.cons_append, List.nil_append]
        · have h1 : eUnary (rG ++ rawG ++ rawO) = some (g, rawG ++ rawO) := by
            simp only [rG, List.append_assoc, List.cons_append, List.nil_append]
            exact eUnary_enc g (rawG ++ rawO)
          rw [h1]; simp only [Option.bind_some]
          rw [eGates_append g rawG rawO gs hrawG]; simp only [Option.bind_some, hrawO]
        · simp only [List.length_append, hrG_len]; omega

private lemma run_drainTrailInp (st : EPreStks) :
    ∀ bs : List Bool,
      eStepIter Mf (bs.length + 1)
        (mkECfg Mf (some (.inl .drainTrailInp)) (.inl none) { st with inp := bs } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .cmpWLen)) (.inl none) { st with inp := [] } (empMf Mf)) := by
  intro bs; induction bs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .drainTrailInp)) (.inl none) { st with inp := b :: t } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .drainTrailInp)) (.inl none) { st with inp := t } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst]; exact ih

private lemma run_cmpWLen (st : EPreStks) (hout : st.out = []) :
    ∀ (k : ℕ) (w acc1 : List Bool) (c2 : ℕ),
      let mkS (wl a1 : List Bool) (nk c : ℕ) :=
        { st with nStk := List.replicate nk true, wStk := wl, tmp1 := a1,
                  tmp2 := List.replicate c true }
      if w.length = k then
        eStepIter Mf (k + 1)
          (mkECfg Mf (some (.inl .cmpWLen)) (.inl none) (mkS w acc1 k c2) (empMf Mf)) =
        some (mkECfg Mf (some (.inl .restWLen)) (.inl none)
          (mkS [] (w.reverse ++ acc1) 0 (k + c2)) (empMf Mf))
      else
        ∃ t1 st', t1 ≤ k + 1 ∧ st'.out = [] ∧
          st'.totalLen ≤ (mkS w acc1 k c2).totalLen ∧
          eStepIter Mf t1
            (mkECfg Mf (some (.inl .cmpWLen)) (.inl none) (mkS w acc1 k c2) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none) st' (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro w acc1 c2
    cases w with
    | nil =>
      simp only [List.length_nil, ite_true, zero_add, List.replicate_zero, List.reverse_nil,
        List.nil_append]
      refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | cons b t =>
      rw [if_neg (by simp)]
      refine ⟨1, { st with nStk := [], wStk := b :: t, tmp1 := acc1, tmp2 := List.replicate c2 true },
        le_rfl, hout, le_rfl, ?_⟩
      refine eStepIter_succ Mf 0 _ _ ?_
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro w acc1 c2
    cases w with
    | nil =>
      rw [if_neg (by simp)]
      refine ⟨1, { st with nStk := List.replicate k true, wStk := [], tmp1 := acc1,
                           tmp2 := List.replicate (c2 + 1) true },
        by omega, hout, ?_, ?_⟩
      · cases st; simp [EPreStks.totalLen]; omega
      · refine eStepIter_succ Mf 0 _ _ ?_
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
    | cons b t =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl .cmpWLen)) (.inl none)
            { st with nStk := List.replicate (k + 1) true, wStk := b :: t, tmp1 := acc1,
                      tmp2 := List.replicate c2 true } (empMf Mf)) =
        some (mkECfg Mf (some (.inl .cmpWLen)) (.inl none)
          { st with nStk := List.replicate k true, wStk := t, tmp1 := b :: acc1,
                    tmp2 := List.replicate (c2 + 1) true } (empMf Mf)) := by
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      have hrec := ih t (b :: acc1) (c2 + 1)
      by_cases hlen : t.length = k
      · rw [if_pos hlen] at hrec
        rw [if_pos (by simp [hlen])]
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, hrec,
          show k + (c2 + 1) = k + 1 + c2 by omega]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · rw [if_neg hlen] at hrec
        rw [if_neg (by simp [hlen])]
        rcases hrec with ⟨t1, st', ht1, hout', htot, hrun⟩
        dsimp only at htot ⊢
        have htot_eq :
            ({ st with nStk := List.replicate k true, wStk := t, tmp1 := b :: acc1,
                       tmp2 := List.replicate (c2 + 1) true } : EPreStks).totalLen =
            ({ st with nStk := List.replicate (k + 1) true, wStk := b :: t, tmp1 := acc1,
                       tmp2 := List.replicate c2 true } : EPreStks).totalLen := by
          cases st; simp [EPreStks.totalLen]; omega
        refine ⟨t1 + 1, st', by omega, hout', by omega, ?_⟩
        rw [eStepIter_succ Mf t1 _ _ hst]; exact hrun

private lemma run_restWLen (st : EPreStks) :
    ∀ (ws acc : List Bool),
      eStepIter Mf (ws.length + 1)
        (mkECfg Mf (some (.inl .restWLen)) (.inl none)
          { st with wStk := acc, tmp1 := ws } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .restNLen)) (.inl none)
        { st with wStk := ws.reverse ++ acc, tmp1 := [] } (empMf Mf)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .restWLen)) (.inl none)
          { st with wStk := acc, tmp1 := b :: t } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .restWLen)) (.inl none)
        { st with wStk := b :: acc, tmp1 := t } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_restNLen (st : EPreStks) :
    ∀ (k a : ℕ),
      eStepIter Mf (k + 1)
        (mkECfg Mf (some (.inl .restNLen)) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate k true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepCirc .evalP))) (.inl none)
        { st with nStk := List.replicate (k + a) true, tmp2 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .restNLen)) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .restNLen)) (.inl none)
        { st with nStk := List.replicate (a + 1) true, tmp2 := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

-- Phase 2 lemmas: reusable multi-output NAND circuit evaluator `evalCirc`
private lemma run_prepCirc_move (t : EvalTag) (hne : t ≠ .evalVW) (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.prepCirc t))) (.inl none)
          ((st.set (evCircSrc t) xs).set .inp acc) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepWiresMove t))) (.inl none)
        ((st.set (evCircSrc t) []).set .inp (xs.reverse ++ acc)) (empMf Mf)) := by
  have h1 : evCircSrc t ≠ .inp := by cases t <;> decide
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases t with
    | evalVW => exact absurd rfl hne
    | evalP => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
    | evalS => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
    | evalVPW => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.prepCirc t))) (.inl none)
          ((st.set (evCircSrc t) (b :: r)).set .inp acc) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepCirc t))) (.inl none)
        ((st.set (evCircSrc t) r).set .inp (b :: acc)) (empMf Mf)) := by
      cases t with
      | evalVW => exact absurd rfl hne
      | evalP => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
      | evalS => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
      | evalVPW => cases st; simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_prepCirc_VW (st : EPreStks) :
    ∀ (xs acc1 acc2 : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.prepCirc .evalVW))) (.inl none)
          { st with vStk := xs, inp := acc1, tmp2 := acc2 } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .prepVRest)) (.inl none)
        { st with vStk := [], inp := xs.reverse ++ acc1, tmp2 := xs.reverse ++ acc2 } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc1 acc2
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc1 acc2
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.prepCirc .evalVW))) (.inl none)
          { st with vStk := b :: r, inp := acc1, tmp2 := acc2 } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepCirc .evalVW))) (.inl none)
        { st with vStk := r, inp := b :: acc1, tmp2 := b :: acc2 } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evCircSrc, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc1) (b :: acc2)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_prepVRest (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .prepVRest)) (.inl none)
          { st with vStk := acc, tmp2 := xs } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepWiresMove .evalVW))) (.inl none)
        { st with vStk := xs.reverse ++ acc, tmp2 := [] } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .prepVRest)) (.inl none)
          { st with vStk := acc, tmp2 := b :: r } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .prepVRest)) (.inl none)
        { st with vStk := b :: acc, tmp2 := r } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_prepWiresMove (t : EvalTag) (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.prepWiresMove t))) (.inl none)
          ((st.set (evWireSrc t) xs).set .tmp1 acc) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepWiresRest t))) (.inl none)
        ((st.set (evWireSrc t) []).set .tmp1 (xs.reverse ++ acc)) (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases t <;> cases st <;>
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evWireSrc, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.prepWiresMove t))) (.inl none)
          ((st.set (evWireSrc t) (b :: r)).set .tmp1 acc) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepWiresMove t))) (.inl none)
        ((st.set (evWireSrc t) r).set .tmp1 (b :: acc)) (empMf Mf)) := by
      cases t <;> cases st <;>
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evWireSrc, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_prepWiresRest (t : EvalTag) (st : EPreStks) :
    ∀ (xs acc1 acc2 : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.prepWiresRest t))) (.inl none)
          (((st.set (evWireSrc t) acc1).set .wireStk acc2).set .tmp1 xs) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evReadG t))) (.inl none)
        (((st.set (evWireSrc t) (xs.reverse ++ acc1)).set .wireStk (xs.reverse ++ acc2)).set
          .tmp1 []) (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc1 acc2
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases t <;> cases st <;>
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evWireSrc, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc1 acc2
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.prepWiresRest t))) (.inl none)
          (((st.set (evWireSrc t) acc1).set .wireStk acc2).set .tmp1 (b :: r)) (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.prepWiresRest t))) (.inl none)
        (((st.set (evWireSrc t) (b :: acc1)).set .wireStk (b :: acc2)).set .tmp1 r) (empMf Mf)) := by
      cases t <;> cases st <;>
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evWireSrc, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc1) (b :: acc2)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_evReadUnary (lbl nxt : ELab) (dst : EPK) (hdst : dst ≠ .inp)
    (hprog : eoplProg Mf (.inl lbl) =
      TM2.Stmt.pop (.inl .inp) (fun _ o => .inl o)
        (TM2.Stmt.branch (fun v => (eOpt Mf v).getD false)
          (TM2.Stmt.push (.inl dst) (fun _ => true)
            (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl lbl)))
          (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl nxt))))
    (st : EPreStks) :
    ∀ (bs : List Bool) (_k rest : List Bool) (val a : ℕ),
      eUnary bs = some (val, rest) →
      eStepIter Mf (val + 1)
        (mkECfg Mf (some (.inl lbl)) (.inl none)
          ((st.set .inp bs).set dst (List.replicate a true)) (empMf Mf)) =
      some (mkECfg Mf (some (.inl nxt)) (.inl none)
        ((st.set .inp rest).set dst (List.replicate (val + a) true)) (empMf Mf)) := by
  intro bs; induction bs with
  | nil => intro _ _ _ _ h; cases h
  | cons b r ih =>
    intro _ rest val a h
    cases b with
    | false =>
      rw [eUnary_false] at h; cases h
      simp only [zero_add]
      refine eStepIter_succ Mf 0 _ _ ?_
      simp only [TM2.step, hprog, TM2.stepAux, mkECfg, mkEStk_inl,
        EPreStks.get_set_ne _ hdst, EPreStks.get_set_self, List.head?_cons, List.tail_cons,
        eOpt, Option.getD_some, cond_false, update_mkEStk_inl]
      congr 2
      rw [EPreStks.set_comm (st.set .inp (false :: r)) hdst, EPreStks.set_set_self]
    | true =>
      rw [eUnary_true] at h
      cases hr : eUnary r with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; cases h
        have hst : TM2.step (eoplProg Mf)
            (mkECfg Mf (some (.inl lbl)) (.inl none)
              ((st.set .inp (true :: r)).set dst (List.replicate a true)) (empMf Mf)) =
          some (mkECfg Mf (some (.inl lbl)) (.inl none)
            ((st.set .inp r).set dst (List.replicate (a + 1) true)) (empMf Mf)) := by
          simp only [TM2.step, hprog, TM2.stepAux, mkECfg, mkEStk_inl,
            EPreStks.get_set_ne _ hdst.symm, EPreStks.get_set_self, List.head?_cons,
            List.tail_cons, eOpt, Option.getD_some, cond_true, update_mkEStk_inl,
            EPreStks.get_set_ne _ hdst, List.replicate_succ]
          congr 2
          rw [EPreStks.set_comm (st.set .inp (true :: r)) hdst,
            EPreStks.set_set_self, EPreStks.set_set_self]
        rw [show p.1 + 1 + 1 = (p.1 + 1) + 1 from rfl, eStepIter_succ Mf (p.1 + 1) _ _ hst,
          ih [] p.2 p.1 (a + 1) hr, show p.1 + (a + 1) = p.1 + 1 + a by omega]

private lemma run_evLookWire (lbl nxt : ELab) (dst : EPK)
    (hd1 : dst ≠ .idxStk) (hd2 : dst ≠ .wireStk) (hd3 : dst ≠ .tmp1)
    (hprog : eoplProg Mf (.inl lbl) =
      TM2.Stmt.pop (.inl .idxStk) (fun _ o => .inl o)
        (TM2.Stmt.branch (fun v => (eOpt Mf v).isSome)
          (TM2.Stmt.pop (.inl .wireStk) (fun _ o => .inl o)
            (TM2.Stmt.branch (fun v => (eOpt Mf v).isSome)
              (TM2.Stmt.push (.inl .tmp1) (fun v => (eOpt Mf v).getD false)
                (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl lbl)))
              (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl lbl))))
          (TM2.Stmt.peek (.inl .wireStk) (fun _ o => .inl o)
            (TM2.Stmt.push (.inl dst) (fun v => (eOpt Mf v).getD false)
              (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl nxt))))))
    (st : EPreStks) :
    ∀ (idx : ℕ) (w acc : List Bool),
      eStepIter Mf (idx + 1)
        (mkECfg Mf (some (.inl lbl)) (.inl none)
          { st with wireStk := w, idxStk := List.replicate idx true, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl nxt)) (.inl none)
        (({ st with wireStk := w.drop idx, idxStk := [],
                    tmp1 := (w.take idx).reverse ++ acc }).set dst
          ((w[idx]?.getD false) :: st.get dst)) (empMf Mf)) := by
  intro idx; induction idx with
  | zero =>
    intro w acc
    simp only [zero_add, List.replicate_zero, List.drop_zero, List.take_zero, List.reverse_nil,
      List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases w <;> cases dst <;> first
      | exact absurd rfl hd1 | exact absurd rfl hd2 | exact absurd rfl hd3
      | (cases st; simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set])
  | succ k ih =>
    intro w acc
    cases w with
    | nil =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl lbl)) (.inl none)
            { st with wireStk := [], idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMf Mf)) =
        some (mkECfg Mf (some (.inl lbl)) (.inl none)
          { st with wireStk := [], idxStk := List.replicate k true, tmp1 := acc } (empMf Mf)) := by
        simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, ih [] acc]
      simp
    | cons b t =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl lbl)) (.inl none)
            { st with wireStk := b :: t, idxStk := List.replicate (k + 1) true, tmp1 := acc } (empMf Mf)) =
        some (mkECfg Mf (some (.inl lbl)) (.inl none)
          { st with wireStk := t, idxStk := List.replicate k true, tmp1 := b :: acc } (empMf Mf)) := by
        simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, ih t (b :: acc)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.getElem?_cons_succ]

private lemma run_evRestWire (lbl nxt : ELab)
    (hprog : eoplProg Mf (.inl lbl) =
      TM2.Stmt.pop (.inl .tmp1) (fun _ o => .inl o)
        (TM2.Stmt.branch (fun v => (eOpt Mf v).isSome)
          (TM2.Stmt.push (.inl .wireStk) (fun v => (eOpt Mf v).getD false)
            (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl lbl)))
          (TM2.Stmt.load (fun _ => .inl none) (TM2.Stmt.goto fun _ => .inl nxt))))
    (st : EPreStks) :
    ∀ (ws acc : List Bool),
      eStepIter Mf (ws.length + 1)
        (mkECfg Mf (some (.inl lbl)) (.inl none)
          { st with wireStk := acc, tmp1 := ws } (empMf Mf)) =
      some (mkECfg Mf (some (.inl nxt)) (.inl none)
        { st with wireStk := ws.reverse ++ acc, tmp1 := [] } (empMf Mf)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl lbl)) (.inl none)
          { st with wireStk := acc, tmp1 := b :: t } (empMf Mf)) =
      some (mkECfg Mf (some (.inl lbl)) (.inl none)
        { st with wireStk := b :: acc, tmp1 := t } (empMf Mf)) := by
      simp [TM2.step, hprog, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_evAppMove (t : EvalTag) (st : EPreStks) (vb va : Bool) :
    ∀ (ws acc : List Bool),
      eStepIter Mf (ws.length + 1)
        (mkECfg Mf (some (.inl (.evAppMove t))) (.inl none)
          { st with wireStk := ws, bitStk := [vb, va], tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evAppRest t))) (.inl none)
        { st with wireStk := [!(va && vb)], bitStk := [], tmp1 := ws.reverse ++ acc } (empMf Mf)) := by
  intro ws; induction ws with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases vb <;> cases va <;>
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.evAppMove t))) (.inl none)
          { st with wireStk := b :: r, bitStk := [vb, va], tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evAppMove t))) (.inl none)
        { st with wireStk := r, bitStk := [vb, va], tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_evGateLoop (t : EvalTag) (st : EPreStks) :
    ∀ (g : ℕ) (bs w : List Bool) (gs : List (ℕ × ℕ)) (rest : List Bool),
      eGates g bs = some (gs, rest) →
      ∃ t1, t1 ≤ 2 * bs.length + g * (4 * (w.length + g) + 6) + 1 ∧
        eStepIter Mf t1
          (mkECfg Mf (some (.inl (.evGateLoop t))) (.inl none)
            { st with inp := bs, wireStk := w, gStk := List.replicate g true,
                      idxStk := [], bitStk := [], tmp1 := [] } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.evCopyN t))) (.inl none)
          { st with inp := rest, wireStk := gs.foldl eNandStep w,
                    gStk := [], idxStk := [], bitStk := [], tmp1 := [] } (empMf Mf)) := by
  intro g; induction g with
  | zero =>
    intro bs w gs rest h
    rw [eGates_zero] at h; cases h
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.foldl_nil]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ g ih =>
    intro bs w gs rest h
    rw [eGates_succ] at h
    cases huA : eUnary bs with
    | none => rw [huA] at h; cases h
    | some pA =>
      rcases pA with ⟨a, bs1⟩
      rw [huA] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases huB : eUnary bs1 with
      | none => rw [huB] at h; cases h
      | some pB =>
        rcases pB with ⟨b, bs2⟩
        rw [huB] at h; simp only [Option.bind_some] at h
        cases hGs : eGates g bs2 with
        | none => rw [hGs] at h; cases h
        | some pGs =>
          rcases pGs with ⟨gs1, rest1⟩
          rw [hGs] at h; simp only [Option.bind_some] at h; cases h
          have hlA := eUnary_len bs a bs1 huA
          have hlB := eUnary_len bs1 b bs2 huB
          have hstep0 : TM2.step (eoplProg Mf)
              (mkECfg Mf (some (.inl (.evGateLoop t))) (.inl none)
                { st with inp := bs, wireStk := w, gStk := List.replicate (g + 1) true,
                          idxStk := [], bitStk := [], tmp1 := [] } (empMf Mf)) =
            some (mkECfg Mf (some (.inl (.evReadA t))) (.inl none)
              { st with inp := bs, wireStk := w, gStk := List.replicate g true,
                        idxStk := [], bitStk := [], tmp1 := [] } (empMf Mf)) := by
            simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
              List.replicate_succ]
          have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hstep0
          let stB := { st with wireStk := w, gStk := List.replicate g true, bitStk := [], tmp1 := [] }
          have sRA := run_evReadUnary Mf (.evReadA t) (.evLookA t) .idxStk (by decide) rfl
            stB bs [] bs1 a 0 huA
          simp only [add_zero, List.replicate_zero, EPreStks.set] at sRA
          have sLA := run_evLookWire Mf (.evLookA t) (.evRestWA t) .bitStk (by decide) (by decide)
            (by decide) rfl { st with inp := bs1, gStk := List.replicate g true, bitStk := [] } a w []
          simp only [List.append_nil, EPreStks.get, EPreStks.set] at sLA
          set va := w[a]?.getD false
          have sRWA := run_evRestWire Mf (.evRestWA t) (.evReadB t) rfl
            { st with inp := bs1, gStk := List.replicate g true, idxStk := [], bitStk := [va] }
            (w.take a).reverse (w.drop a)
          simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at sRWA
          have sRB := run_evReadUnary Mf (.evReadB t) (.evLookB t) .idxStk (by decide) rfl
            { st with wireStk := w, gStk := List.replicate g true, bitStk := [va], tmp1 := [] }
            bs1 [] bs2 b 0 huB
          simp only [add_zero, List.replicate_zero, EPreStks.set] at sRB
          have sLB := run_evLookWire Mf (.evLookB t) (.evRestWB t) .bitStk (by decide) (by decide)
            (by decide) rfl { st with inp := bs2, gStk := List.replicate g true, bitStk := [va] } b w []
          simp only [List.append_nil, EPreStks.get, EPreStks.set] at sLB
          set vb := w[b]?.getD false
          have sRWB := run_evRestWire Mf (.evRestWB t) (.evAppMove t) rfl
            { st with inp := bs2, gStk := List.replicate g true, idxStk := [], bitStk := [vb, va] }
            (w.take b).reverse (w.drop b)
          simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at sRWB
          have sAM := run_evAppMove Mf t
            { st with inp := bs2, gStk := List.replicate g true, idxStk := [] } vb va w []
          simp only [List.append_nil] at sAM
          have sAR := run_evRestWire Mf (.evAppRest t) (.evGateLoop t) rfl
            { st with inp := bs2, gStk := List.replicate g true, idxStk := [], bitStk := [] }
            w.reverse [!(va && vb)]
          simp only [List.length_reverse, List.reverse_reverse] at sAR
          set w' := eNandStep w (a, b)
          have hw'_len : w'.length = w.length + 1 := by simp [w', eNandStep]
          obtain ⟨t2, ht2, hrun2⟩ := ih bs2 w' gs1 rest hGs
          have cOne := eStepIter_trans Mf s0 (eStepIter_trans Mf sRA (eStepIter_trans Mf sLA
            (eStepIter_trans Mf sRWA (eStepIter_trans Mf sRB (eStepIter_trans Mf sLB
              (eStepIter_trans Mf sRWB (eStepIter_trans Mf sAM sAR)))))))
          have htakeA : (w.take a).length ≤ w.length := by simp
          have htakeB : (w.take b).length ≤ w.length := by simp
          have hmul : (g + 1) * (4 * (w.length + (g + 1)) + 6) =
              (4 * (w.length + (g + 1)) + 6) + g * (4 * (w.length + (g + 1)) + 6) := by ring
          rw [show w'.length + g = w.length + (g + 1) by omega] at ht2
          refine ⟨_, ?_, eStepIter_trans Mf cOne hrun2⟩
          omega

private lemma run_evCopyN (t : EvalTag) (st : EPreStks) :
    ∀ (k a b : ℕ),
      eStepIter Mf (k + 1)
        (mkECfg Mf (some (.inl (.evCopyN t))) (.inl none)
          { st with nStk := List.replicate k true, gStk := List.replicate a true,
                    tmp2 := List.replicate b true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evRestN t))) (.inl none)
        { st with nStk := [], gStk := List.replicate (k + a) true,
                  tmp2 := List.replicate (k + b) true } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a b
    simp only [zero_add, List.replicate_zero]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro a b
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.evCopyN t))) (.inl none)
          { st with nStk := List.replicate (k + 1) true, gStk := List.replicate a true,
                    tmp2 := List.replicate b true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evCopyN t))) (.inl none)
        { st with nStk := List.replicate k true, gStk := List.replicate (a + 1) true,
                  tmp2 := List.replicate (b + 1) true } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst,
      ih (a + 1) (b + 1), show k + (a + 1) = k + 1 + a by omega,
      show k + (b + 1) = k + 1 + b by omega]

private lemma run_evRestN (t : EvalTag) (st : EPreStks) :
    ∀ (k a : ℕ),
      eStepIter Mf (k + 1)
        (mkECfg Mf (some (.inl (.evRestN t))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate k true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evOutLoop t))) (.inl none)
        { st with nStk := List.replicate (k + a) true, tmp2 := [] } (empMf Mf)) := by
  intro k; induction k with
  | zero =>
    intro a
    simp only [zero_add, List.replicate_zero]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro a
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.evRestN t))) (.inl none)
          { st with nStk := List.replicate a true, tmp2 := List.replicate (k + 1) true } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evRestN t))) (.inl none)
        { st with nStk := List.replicate (a + 1) true, tmp2 := List.replicate k true } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, eStepIter_succ Mf (k + 1) _ _ hst, ih (a + 1),
      show k + (a + 1) = k + 1 + a by omega]

private lemma run_evOutLoop (t : EvalTag) (st : EPreStks) (ws : List Bool) :
    ∀ (k : ℕ) (bs acc : List Bool) (os : List ℕ) (rest : List Bool),
      eNats k bs = some (os, rest) →
      ∃ t1, t1 ≤ 2 * bs.length + k * (ws.length + 3) + 1 ∧
        eStepIter Mf t1
          (mkECfg Mf (some (.inl (.evOutLoop t))) (.inl none)
            (({ st with inp := bs, wireStk := ws, gStk := List.replicate k true,
                        idxStk := [], tmp1 := [] }).set (evResDest t) acc) (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.evDrainWires t))) (.inl none)
          (({ st with inp := rest, wireStk := ws, gStk := [], idxStk := [], tmp1 := [] }).set
            (evResDest t) ((os.map (fun i => ws[i]?.getD false)).reverse ++ acc)) (empMf Mf)) := by
  have hd1 : evResDest t ≠ .idxStk := by cases t <;> decide
  have hd2 : evResDest t ≠ .wireStk := by cases t <;> decide
  have hd3 : evResDest t ≠ .tmp1 := by cases t <;> decide
  intro k; induction k with
  | zero =>
    intro bs acc os rest h
    rw [eNats_zero] at h; cases h
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.map_nil, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    cases t <;> cases st <;>
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evResDest, EPreStks.get, EPreStks.set]
  | succ k ih =>
    intro bs acc os rest h
    rw [eNats_succ] at h
    cases huO : eUnary bs with
    | none => rw [huO] at h; cases h
    | some pO =>
      rcases pO with ⟨o, bs1⟩
      rw [huO] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hNs : eNats k bs1 with
      | none => rw [hNs] at h; cases h
      | some pNs =>
        rcases pNs with ⟨os1, rest1⟩
        rw [hNs] at h; simp only [Option.bind_some] at h; cases h
        have hlO := eUnary_len bs o bs1 huO
        have hstep0 : TM2.step (eoplProg Mf)
            (mkECfg Mf (some (.inl (.evOutLoop t))) (.inl none)
              (({ st with inp := bs, wireStk := ws, gStk := List.replicate (k + 1) true,
                          idxStk := [], tmp1 := [] }).set (evResDest t) acc) (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.evReadO t))) (.inl none)
            (({ st with inp := bs, wireStk := ws, gStk := List.replicate k true,
                        idxStk := [], tmp1 := [] }).set (evResDest t) acc) (empMf Mf)) := by
          cases t <;> cases st <;>
            simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, evResDest, EPreStks.get,
              EPreStks.set, List.replicate_succ]
        have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hstep0
        let stBase := ({ st with wireStk := ws, gStk := List.replicate k true, tmp1 := [] }).set
          (evResDest t) acc
        have sRO := run_evReadUnary Mf (.evReadO t) (.evLookO t) .idxStk (by decide) rfl
          stBase bs [] bs1 o 0 huO
        simp only [add_zero, List.replicate_zero] at sRO
        have hset1 : ∀ x y, ((stBase.set .inp x).set .idxStk y) =
            ({ st with inp := x, wireStk := ws, gStk := List.replicate k true,
                       idxStk := y, tmp1 := [] }).set (evResDest t) acc := by
          intro x y; cases t <;> cases st <;> rfl
        rw [hset1, hset1] at sRO
        have sLO := run_evLookWire Mf (.evLookO t) (.evRestWO t) (evResDest t) hd1 hd2 hd3 rfl
          (({ st with inp := bs1, gStk := List.replicate k true }).set (evResDest t) acc) o ws []
        simp only [List.append_nil, EPreStks.get_set_self] at sLO
        have hset2 :
            ({ (({ st with inp := bs1, gStk := List.replicate k true }).set (evResDest t) acc) with
               wireStk := ws, idxStk := List.replicate o true, tmp1 := [] }) =
            ({ st with inp := bs1, wireStk := ws, gStk := List.replicate k true,
                       idxStk := List.replicate o true, tmp1 := [] }).set (evResDest t) acc := by
          cases t <;> cases st <;> rfl
        have hset3 :
            ({ (({ st with inp := bs1, gStk := List.replicate k true }).set (evResDest t) acc) with
               wireStk := ws.drop o, idxStk := [], tmp1 := (ws.take o).reverse }).set (evResDest t)
              ((ws[o]?.getD false) :: acc) =
            ({ st with inp := bs1, wireStk := ws.drop o, gStk := List.replicate k true,
                       idxStk := [], tmp1 := (ws.take o).reverse }).set (evResDest t)
              ((ws[o]?.getD false) :: acc) := by
          cases t <;> cases st <;> rfl
        rw [hset2, hset3] at sLO
        set vo := ws[o]?.getD false
        have sRWO := run_evRestWire Mf (.evRestWO t) (.evOutLoop t) rfl
          (({ st with inp := bs1, gStk := List.replicate k true, idxStk := [] }).set
            (evResDest t) (vo :: acc)) (ws.take o).reverse (ws.drop o)
        simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop] at sRWO
        have hset4 : ∀ wv tv,
            ({ (({ st with inp := bs1, gStk := List.replicate k true, idxStk := [] }).set
                 (evResDest t) (vo :: acc)) with wireStk := wv, tmp1 := tv }) =
            ({ st with inp := bs1, wireStk := wv, gStk := List.replicate k true,
                       idxStk := [], tmp1 := tv }).set (evResDest t) (vo :: acc) := by
          intro wv tv; cases t <;> cases st <;> rfl
        rw [hset4, hset4] at sRWO
        obtain ⟨t2, ht2, hrun2⟩ := ih bs1 (vo :: acc) os1 rest hNs
        have htake : (ws.take o).length ≤ ws.length := by simp
        have hmul : (k + 1) * (ws.length + 3) = (ws.length + 3) + k * (ws.length + 3) := by ring
        have cAll := eStepIter_trans Mf s0 (eStepIter_trans Mf sRO
          (eStepIter_trans Mf sLO (eStepIter_trans Mf sRWO hrun2)))
        refine ⟨1 + (o + 1 + (o + 1 + ((ws.take o).length + 1 + t2))), by omega, ?_⟩
        simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          using cAll

private lemma run_evDrainWires (t : EvalTag) (st : EPreStks) :
    ∀ ws : List Bool,
      eStepIter Mf (ws.length + 1)
        (mkECfg Mf (some (.inl (.evDrainWires t))) (.inl none)
          { st with wireStk := ws } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (evAfter t))) (.inl none)
        { st with wireStk := [] } (empMf Mf)) := by
  intro ws; induction ws with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl (.evDrainWires t))) (.inl none)
          { st with wireStk := b :: r } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.evDrainWires t))) (.inl none)
        { st with wireStk := r } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst]; exact ih

private lemma run_evalCirc_core (t : EvalTag) (st : EPreStks) (n : ℕ) (rawC initW : List Bool)
    (c : List (ℕ × ℕ) × List ℕ) (hCirc : eCirc n rawC = some (c, []))
    (hinitLen : initW.length = n) (hn : st.nStk = List.replicate n true)
    (hinp : st.inp = rawC) (hwire : st.wireStk = initW)
    (hg : st.gStk = []) (hi : st.idxStk = []) (hb : st.bitStk = [])
    (ht1 : st.tmp1 = []) (ht2 : st.tmp2 = []) (hres : st.get (evResDest t) = []) :
    ∃ t1, t1 ≤ 5 * rawC.length + rawC.length * (4 * (n + rawC.length) + 6) +
               n * (n + rawC.length + 6) + 10 ∧
      eStepIter Mf t1 (mkECfg Mf (some (.inl (.evReadG t))) (.inl none) st (empMf Mf)) =
      some (mkECfg Mf (some (.inl (evAfter t))) (.inl none)
        (((st.set .inp []).set .wireStk []).set (evResDest t) (eEval c initW).reverse) (empMf Mf)) := by
  dsimp only [eCirc] at hCirc
  cases huG : eUnary rawC with
  | none => rw [huG] at hCirc; cases hCirc
  | some pG =>
    rcases pG with ⟨g, bs1⟩
    rw [huG] at hCirc; simp only [Option.bind_eq_bind, Option.bind_some] at hCirc
    cases hGs : eGates g bs1 with
    | none => rw [hGs] at hCirc; cases hCirc
    | some pGs =>
      rcases pGs with ⟨gs, bs2⟩
      rw [hGs] at hCirc; simp only [Option.bind_some] at hCirc
      cases hNs : eNats n bs2 with
      | none => rw [hNs] at hCirc; cases hCirc
      | some pNs =>
        rcases pNs with ⟨os, rest⟩
        rw [hNs] at hCirc; simp only [Option.bind_some] at hCirc; cases hCirc
        have hlG := eUnary_len rawC g bs1 huG
        obtain ⟨hgs_len, hgs_bs⟩ := eGates_len g bs1 gs bs2 hGs
        obtain ⟨hos_len, hos_bs⟩ := eNats_len n bs2 os [] hNs
        simp only [List.length_nil, add_zero] at hos_bs
        have sRG := run_evReadUnary Mf (.evReadG t) (.evGateLoop t) .gStk (by decide) rfl
          st rawC [] bs1 g 0 huG
        simp only [add_zero, List.replicate_zero] at sRG
        have hst0 : (st.set .inp rawC).set .gStk [] = st := by
          cases st; simp only [EPreStks.set] at hinp hg ⊢; subst hinp; subst hg; rfl
        have hst1 : (st.set .inp bs1).set .gStk (List.replicate g true) =
            { st with inp := bs1, wireStk := initW, gStk := List.replicate g true,
                      idxStk := [], bitStk := [], tmp1 := [] } := by
          cases st; simp only [EPreStks.set] at hwire hi hb ht1 ⊢
          subst hwire; subst hi; subst hb; subst ht1; rfl
        rw [hst0, hst1] at sRG
        obtain ⟨tG, htG, sGL⟩ := run_evGateLoop Mf t st g bs1 initW gs bs2 hGs
        set ws := gs.foldl eNandStep initW
        have hws_len : ws.length = n + g := by
          dsimp only [ws]; rw [foldl_eNandStep_len, hinitLen, hgs_len]
        have hst2 : { st with inp := bs2, wireStk := ws, gStk := [], idxStk := [],
                              bitStk := [], tmp1 := [] } =
            { ({ st with inp := bs2, wireStk := ws, idxStk := [], bitStk := [], tmp1 := [] }) with
              nStk := List.replicate n true, gStk := [], tmp2 := [] } := by
          cases st; simp only at hn ht2 ⊢; subst hn; subst ht2; rfl
        rw [hst2] at sGL
        have sCN := run_evCopyN Mf t
          { st with inp := bs2, wireStk := ws, idxStk := [], bitStk := [], tmp1 := [] } n 0 0
        simp only [add_zero, List.replicate_zero] at sCN
        have sRN := run_evRestN Mf t
          { st with inp := bs2, wireStk := ws, gStk := List.replicate n true,
                    idxStk := [], bitStk := [], tmp1 := [] } n 0
        simp only [add_zero, List.replicate_zero] at sRN
        have hst3 :
            { st with inp := bs2, wireStk := ws, gStk := List.replicate n true,
                      idxStk := [], bitStk := [], tmp1 := [], nStk := List.replicate n true, tmp2 := [] } =
            ({ st with inp := bs2, wireStk := ws, gStk := List.replicate n true,
                       idxStk := [], tmp1 := [] }).set (evResDest t) [] := by
          cases t <;> cases st <;>
            simp only [evResDest, EPreStks.get, EPreStks.set] at hn hb ht2 hres ⊢ <;>
            subst hn <;> subst hb <;> subst ht2 <;> subst hres <;> rfl
        rw [hst3] at sRN
        obtain ⟨tO, htO, sOL⟩ := run_evOutLoop Mf t st ws n bs2 [] os [] hNs
        simp only [List.append_nil] at sOL
        have hEvalEq : List.map (fun i => ws[i]?.getD false) os = eEval (gs, os) initW := rfl
        rw [hEvalEq] at sOL
        have hst4 :
            ({ st with inp := [], wireStk := ws, gStk := [], idxStk := [], tmp1 := [] }).set
              (evResDest t) (eEval (gs, os) initW).reverse =
            { (({ st with inp := [], gStk := [], idxStk := [], tmp1 := [] }).set
                (evResDest t) (eEval (gs, os) initW).reverse) with wireStk := ws } := by
          cases t <;> cases st <;> rfl
        rw [hst4] at sOL
        have sDW := run_evDrainWires Mf t
          (({ st with inp := [], gStk := [], idxStk := [], tmp1 := [] }).set
            (evResDest t) (eEval (gs, os) initW).reverse) ws
        have hst5 :
            { (({ st with inp := [], gStk := [], idxStk := [], tmp1 := [] }).set
                (evResDest t) (eEval (gs, os) initW).reverse) with wireStk := [] } =
            ((st.set .inp []).set .wireStk []).set (evResDest t) (eEval (gs, os) initW).reverse := by
          cases t <;> cases st <;>
            simp only [evResDest, EPreStks.set] at hg hi ht1 ⊢ <;>
            subst hg <;> subst hi <;> subst ht1 <;> rfl
        rw [hst5] at sDW
        have cAll := eStepIter_trans Mf sRG (eStepIter_trans Mf sGL
          (eStepIter_trans Mf sCN (eStepIter_trans Mf sRN (eStepIter_trans Mf sOL sDW))))
        have hmul1 : g * (4 * (initW.length + g) + 6) ≤ rawC.length * (4 * (n + rawC.length) + 6) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul2 : n * (ws.length + 3) + 3 * n ≤ n * (n + rawC.length + 6) := by
          calc n * (ws.length + 3) + 3 * n = n * (ws.length + 6) := by ring
            _ ≤ n * (n + rawC.length + 6) := Nat.mul_le_mul_left n (by omega)
        refine ⟨_, by omega, cAll⟩

-- Phase 3 lemmas: `revPW`, `cmpNePW`, `revWForSPW`, `cmpEqSPW`, `cmpLeV`
private lemma run_revPW (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .revPW)) (.inl none)
          { st with pwStk := acc, res1Stk := xs } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
        { st with pwStk := xs.reverse ++ acc, res1Stk := [] } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .revPW)) (.inl none)
          { st with pwStk := acc, res1Stk := b :: r } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .revPW)) (.inl none)
        { st with pwStk := b :: acc, res1Stk := r } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_cmpNeRest (isNe : Bool) (st : EPreStks) :
    ∀ (xs ys acc1 acc2 : List Bool),
      xs.length = ys.length →
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.cmpNeRest isNe))) (.inl none)
          { st with pwStk := acc1, wStk := acc2, tmp1 := xs, tmp2 := ys } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (if isNe then .prepCirc .evalS else .emitMoveW))) (.inl none)
        { st with pwStk := xs.reverse ++ acc1, wStk := ys.reverse ++ acc2, tmp1 := [], tmp2 := [] }
        (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro ys acc1 acc2 hlen
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
        List.nil_append]
      refine eStepIter_succ Mf 0 _ _ ?_
      cases isNe <;> simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons a as ih =>
    intro ys acc1 acc2 hlen
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.length_cons]
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl (.cmpNeRest isNe))) (.inl none)
            { st with pwStk := acc1, wStk := acc2, tmp1 := a :: as, tmp2 := b :: bs } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.cmpNeRest isNe))) (.inl none)
          { st with pwStk := a :: acc1, wStk := b :: acc2, tmp1 := as, tmp2 := bs } (empMf Mf)) := by
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      rw [eStepIter_succ Mf (as.length + 1) _ _ hst, ih bs (a :: acc1) (b :: acc2) (by simp at hlen; exact hlen)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_cmpNePW (st : EPreStks) :
    ∀ (xs ys acc1 acc2 : List Bool),
      xs.length = ys.length → acc1.length = acc2.length →
      ∃ t1, t1 ≤ 2 * xs.length + acc1.length + 2 ∧
        eStepIter Mf t1
          (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
            { st with pwStk := xs, wStk := ys, tmp1 := acc1, tmp2 := acc2 } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (if decide (xs ≠ ys) then .prepCirc .evalS else .emitMoveW)))
          (.inl none)
          { st with pwStk := acc1.reverse ++ xs, wStk := acc2.reverse ++ ys, tmp1 := [], tmp2 := [] }
          (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro ys acc1 acc2 hlen hacc
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
            { st with pwStk := [], wStk := [], tmp1 := acc1, tmp2 := acc2 } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.cmpNeRest false))) (.inl none)
          { st with pwStk := [], wStk := [], tmp1 := acc1, tmp2 := acc2 } (empMf Mf)) := by
        simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hst
      have sR := run_cmpNeRest Mf false st acc1 acc2 [] [] hacc
      simp only [Bool.false_eq_true, ite_false] at sR
      refine ⟨1 + (acc1.length + 1), by simp; omega, eStepIter_trans Mf s0 sR⟩
  | cons a as ih =>
    intro ys acc1 acc2 hlen hacc
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have hst : TM2.step (eoplProg Mf)
            (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
              { st with pwStk := a :: as, wStk := a :: bs, tmp1 := acc1, tmp2 := acc2 } (empMf Mf)) =
          some (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
            { st with pwStk := as, wStk := bs, tmp1 := a :: acc1, tmp2 := a :: acc2 } (empMf Mf)) := by
          cases a <;>
            simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
        have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hst
        obtain ⟨t1, ht1, hrun⟩ := ih bs (a :: acc1) (a :: acc2)
          (by simp at hlen; exact hlen) (by simp [hacc])
        have hne_eq : decide (a :: as ≠ a :: bs) = decide (as ≠ bs) := by simp
        rw [hne_eq]
        refine ⟨1 + t1, by simp at ht1 ⊢; omega, ?_⟩
        have c := eStepIter_trans Mf s0 hrun
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using c
      · have hst : TM2.step (eoplProg Mf)
            (mkECfg Mf (some (.inl .cmpNePW)) (.inl none)
              { st with pwStk := a :: as, wStk := b :: bs, tmp1 := acc1, tmp2 := acc2 } (empMf Mf)) =
          some (mkECfg Mf (some (.inl (.cmpNeRest true))) (.inl none)
            { st with pwStk := as, wStk := bs, tmp1 := a :: acc1, tmp2 := b :: acc2 } (empMf Mf)) := by
          cases a <;> cases b <;> first
            | exact absurd rfl hab
            | simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
        have s0 : eStepIter Mf 1 _ = _ := eStepIter_succ Mf 0 _ _ hst
        have sR := run_cmpNeRest Mf true st (a :: acc1) (b :: acc2) as bs (by simp [hacc])
        simp only [ite_true] at sR
        have hne : decide (a :: as ≠ b :: bs) = true := by
          rw [decide_eq_true_eq]; intro h; exact hab (List.cons.inj h).1
        rw [hne, if_pos rfl]
        refine ⟨1 + ((a :: acc1).length + 1), by simp; omega, ?_⟩
        have c := eStepIter_trans Mf s0 sR
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using c

private lemma run_revWForSPW (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .revWForSPW)) (.inl none)
          { st with wStk := xs, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.cmpEqSPW true))) (.inl none)
        { st with wStk := [], tmp1 := xs.reverse ++ acc } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .revWForSPW)) (.inl none)
          { st with wStk := b :: r, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .revWForSPW)) (.inl none)
        { st with wStk := r, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_cmpEqSPW (st : EPreStks) :
    ∀ (xs ys acc : List Bool) (isEq : Bool),
      xs.length = ys.length →
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl (.cmpEqSPW isEq))) (.inl none)
          { st with wStk := acc, res1Stk := ys, tmp1 := xs } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (if isEq && decide (ys = xs) then .prepCirc .evalVW else .emitMoveW)))
        (.inl none)
        { st with wStk := xs.reverse ++ acc, res1Stk := [], tmp1 := [] } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro ys acc isEq hlen
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      simp only [decide_true, Bool.and_true]
      refine eStepIter_succ Mf 0 _ _ ?_
      cases isEq <;> simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons a as ih =>
    intro ys acc isEq hlen
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.length_cons]
      have hst : TM2.step (eoplProg Mf)
          (mkECfg Mf (some (.inl (.cmpEqSPW isEq))) (.inl none)
            { st with wStk := acc, res1Stk := b :: bs, tmp1 := a :: as } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (.cmpEqSPW (if a = b then isEq else false)))) (.inl none)
          { st with wStk := a :: acc, res1Stk := bs, tmp1 := as } (empMf Mf)) := by
        cases a <;> cases b <;> cases isEq <;>
          simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      rw [eStepIter_succ Mf (as.length + 1) _ _ hst,
        ih bs (a :: acc) (if a = b then isEq else false) (by simp at hlen; exact hlen)]
      have hbool : ((if a = b then isEq else false) && decide (bs = as)) =
          (isEq && decide (b :: bs = a :: as)) := by
        cases a <;> cases b <;> cases isEq <;> simp
      rw [hbool]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_cmpLeV (st : EPreStks) :
    ∀ (xs ys : List Bool),
      xs.length = ys.length →
      ∃ t1 xs' ys', t1 ≤ xs.length + 1 ∧ xs'.length ≤ xs.length ∧ ys'.length ≤ ys.length ∧
        eStepIter Mf t1
          (mkECfg Mf (some (.inl .cmpLeV)) (.inl none)
            { st with res1Stk := xs, res2Stk := ys } (empMf Mf)) =
        some (mkECfg Mf (some (.inl (if cmpLeRev xs ys then .emitMovePW else .emitMoveW))) (.inl none)
          { st with res1Stk := xs', res2Stk := ys' } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro ys hlen
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨1, [], [], le_rfl, le_rfl, le_rfl, eStepIter_succ Mf 0 _ _ ?_⟩
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set, cmpLeRev]
  | cons a as ih =>
    intro ys hlen
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have hst : TM2.step (eoplProg Mf)
            (mkECfg Mf (some (.inl .cmpLeV)) (.inl none)
              { st with res1Stk := a :: as, res2Stk := a :: bs } (empMf Mf)) =
          some (mkECfg Mf (some (.inl .cmpLeV)) (.inl none)
            { st with res1Stk := as, res2Stk := bs } (empMf Mf)) := by
          cases a <;> simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
        obtain ⟨t1, xs', ys', ht1, hxs', hys', hrun⟩ := ih bs (by simp at hlen; exact hlen)
        refine ⟨t1 + 1, xs', ys', by simp; omega, by simp; omega, by simp; omega, ?_⟩
        rw [eStepIter_succ Mf t1 _ _ hst]
        simpa only [cmpLeRev, ite_true] using hrun
      · refine ⟨1, as, bs, by simp, by simp, by simp, eStepIter_succ Mf 0 _ _ ?_⟩
        cases a <;> cases b <;> first
          | exact absurd rfl hab
          | simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set, cmpLeRev]

-- Phase 4 lemmas: emit chosen output (`w` or `pw`) onto `out`
private lemma run_emitMoveW (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .emitMoveW)) (.inl none)
          { st with wStk := xs, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .emitOutLoop)) (.inl none)
        { st with wStk := [], tmp1 := xs.reverse ++ acc } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .emitMoveW)) (.inl none)
          { st with wStk := b :: r, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .emitMoveW)) (.inl none)
        { st with wStk := r, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitMovePW (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .emitMovePW)) (.inl none)
          { st with pwStk := xs, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .emitOutLoop)) (.inl none)
        { st with pwStk := [], tmp1 := xs.reverse ++ acc } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .emitMovePW)) (.inl none)
          { st with pwStk := b :: r, tmp1 := acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .emitMovePW)) (.inl none)
        { st with pwStk := r, tmp1 := b :: acc } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitOutLoop (st : EPreStks) :
    ∀ (xs acc : List Bool),
      eStepIter Mf (xs.length + 1)
        (mkECfg Mf (some (.inl .emitOutLoop)) (.inl none)
          { st with tmp1 := xs, out := bitEncode acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl (.drainAll ⟨0, by decide⟩))) (.inl none)
        { st with tmp1 := [], out := bitEncode (xs.reverse ++ acc) } (empMf Mf)) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ Mf 0 _ _ ?_
    simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b r ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (eoplProg Mf)
        (mkECfg Mf (some (.inl .emitOutLoop)) (.inl none)
          { st with tmp1 := b :: r, out := bitEncode acc } (empMf Mf)) =
      some (mkECfg Mf (some (.inl .emitOutLoop)) (.inl none)
        { st with tmp1 := r, out := bitEncode (b :: acc) } (empMf Mf)) := by
      simp [TM2.step, eoplProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        bitEncode_list_cons]
    rw [eStepIter_succ Mf (r.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma eEval_circ_len (n : ℕ) (rawC : List Bool) (c : List (ℕ × ℕ) × List ℕ)
    (h : eCirc n rawC = some (c, [])) (u : List Bool) : (eEval c u).length = n := by
  dsimp only [eCirc] at h
  cases h1 : eUnary rawC with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨g, r1⟩
    rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : eGates g r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨gs, r2⟩
      rw [h2] at h; simp only [Option.bind_some] at h
      cases h3 : eNats n r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨os, r3⟩
        rw [h3] at h; simp only [Option.bind_some] at h; cases h
        simp only [eEval, List.length_map]
        exact (eNats_len n r2 os [] h3).1

private def eEvalChoice (cS cP cV : List (ℕ × ℕ) × List ℕ) (w : List Bool) : List Bool :=
  let pw := eEval cP w
  if decide (pw ≠ w) && decide (eEval cS pw = w) &&
     decide (eVal (eEval cV w) ≤ eVal (eEval cV pw)) then pw else w

private lemma run_evalPhase (N n : ℕ) (w rawS rawP rawV : List Bool)
    (cS cP cV : List (ℕ × ℕ) × List ℕ)
    (hN_bound : n + rawS.length + rawP.length + rawV.length ≤ N)
    (hlen : w.length = n)
    (hrawS : eCirc n rawS = some (cS, []))
    (hrawP : eCirc n rawP = some (cP, []))
    (hrawV : eCirc n rawV = some (cV, [])) :
    ∃ t ≤ 20 * N ^ 2 + 95 * N + 80,
      eStepIter Mf t
        (mkECfg Mf (some (.inl (.prepCirc .evalP))) (.inl none)
          { wStk := w, nStk := List.replicate n true,
            sStk := rawS.reverse, pStk := rawP.reverse, vStk := rawV.reverse } (empMf Mf)) =
      some (haltList (eoplTM Mf)
        (List.map (Equiv.refl Bool).invFun (bitEncode (eEvalChoice cS cP cV w)))) := by
  let mkRes : List Bool → Option (ECfg Mf) := fun z =>
    some (haltList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode z)))
  -- Evaluate `pw := eEval cP w`
  have sPP1 := run_prepCirc_move Mf .evalP (by decide)
    { wStk := w, nStk := List.replicate n true, sStk := rawS.reverse, vStk := rawV.reverse }
    rawP.reverse []
  simp only [evCircSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
    List.append_nil] at sPP1
  have sPP2 := run_prepWiresMove Mf .evalP
    { inp := rawP, nStk := List.replicate n true, sStk := rawS.reverse, vStk := rawV.reverse }
    w []
  simp only [evWireSrc, EPreStks.set, List.append_nil] at sPP2
  have sPP3 := run_prepWiresRest Mf .evalP
    { inp := rawP, nStk := List.replicate n true, sStk := rawS.reverse, vStk := rawV.reverse }
    w.reverse [] []
  simp only [evWireSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
    List.append_nil] at sPP3
  obtain ⟨tEvP, htEvP, sEvP⟩ := run_evalCirc_core Mf .evalP
    { inp := rawP, nStk := List.replicate n true, wStk := w, wireStk := w,
      sStk := rawS.reverse, vStk := rawV.reverse }
    n rawP w cP hrawP hlen rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only [evAfter, evResDest, EPreStks.set] at sEvP
  set pw := eEval cP w
  have hpw_len : pw.length = n := eEval_circ_len n rawP cP hrawP w
  have sRevPW := run_revPW Mf
    { nStk := List.replicate n true, wStk := w,
      sStk := rawS.reverse, vStk := rawV.reverse } pw.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sRevPW
  have c6 := eStepIter_trans Mf sPP1 (eStepIter_trans Mf sPP2
    (eStepIter_trans Mf sPP3 (eStepIter_trans Mf sEvP sRevPW)))
  have hEvP_q : rawP.length * (4 * (n + rawP.length) + 6) ≤ 4 * N ^ 2 + 6 * N := by
    calc rawP.length * (4 * (n + rawP.length) + 6)
        ≤ N * (4 * N + 6) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * N ^ 2 + 6 * N := by ring
  have hEvP_n : n * (n + rawP.length + 6) ≤ N ^ 2 + 6 * N := by
    calc n * (n + rawP.length + 6)
        ≤ N * (N + 6) := Nat.mul_le_mul (by omega) (by omega)
      _ = N ^ 2 + 6 * N := by ring
  -- Compare `pw ≠ w`
  obtain ⟨tNe, htNe, sNe⟩ := run_cmpNePW Mf
    { nStk := List.replicate n true, sStk := rawS.reverse, vStk := rawV.reverse }
    pw w [] [] (by omega) rfl
  simp only [List.length_nil, add_zero] at htNe
  simp only [List.reverse_nil, List.nil_append] at sNe
  by_cases hne : pw ≠ w
  · rw [decide_eq_true hne, if_pos rfl] at sNe
    have c7 := eStepIter_trans Mf c6 sNe
    -- Evaluate `spw := eEval cS pw`
    have sPS1 := run_prepCirc_move Mf .evalS (by decide)
      { nStk := List.replicate n true, wStk := w, pwStk := pw, vStk := rawV.reverse }
      rawS.reverse []
    simp only [evCircSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
      List.append_nil] at sPS1
    have sPS2 := run_prepWiresMove Mf .evalS
      { inp := rawS, nStk := List.replicate n true, wStk := w, vStk := rawV.reverse }
      pw []
    simp only [evWireSrc, EPreStks.set, List.append_nil] at sPS2
    have sPS3 := run_prepWiresRest Mf .evalS
      { inp := rawS, nStk := List.replicate n true, wStk := w, vStk := rawV.reverse }
      pw.reverse [] []
    simp only [evWireSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
      List.append_nil] at sPS3
    obtain ⟨tEvS, htEvS, sEvS⟩ := run_evalCirc_core Mf .evalS
      { inp := rawS, nStk := List.replicate n true, wStk := w, pwStk := pw,
        wireStk := pw, vStk := rawV.reverse }
      n rawS pw cS hrawS hpw_len rfl rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only [evAfter, evResDest, EPreStks.set] at sEvS
    set spw := eEval cS pw
    have hspw_len : spw.length = n := eEval_circ_len n rawS cS hrawS pw
    have sRevW := run_revWForSPW Mf
      { nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse,
        res1Stk := spw.reverse } w []
    simp only [List.append_nil] at sRevW
    have sEq := run_cmpEqSPW Mf
      { nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse }
      w.reverse spw.reverse [] true (by simp [hlen, hspw_len])
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
      Bool.true_and, List.reverse_inj] at sEq
    have c8 := eStepIter_trans Mf c7
      (eStepIter_trans Mf sPS1 (eStepIter_trans Mf sPS2
        (eStepIter_trans Mf sPS3 (eStepIter_trans Mf sEvS
          (eStepIter_trans Mf sRevW sEq)))))
    have hEvS_q : rawS.length * (4 * (n + rawS.length) + 6) ≤ 4 * N ^ 2 + 6 * N := by
      calc rawS.length * (4 * (n + rawS.length) + 6)
          ≤ N * (4 * N + 6) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * N ^ 2 + 6 * N := by ring
    have hEvS_n : n * (n + rawS.length + 6) ≤ N ^ 2 + 6 * N := by
      calc n * (n + rawS.length + 6)
          ≤ N * (N + 6) := Nat.mul_le_mul (by omega) (by omega)
        _ = N ^ 2 + 6 * N := by ring
    by_cases heqS : spw = w
    · rw [decide_eq_true heqS, if_pos rfl] at c8
      -- Evaluate `vw := eEval cV w` and `vpw := eEval cV pw`
      have sPV1 := run_prepCirc_VW Mf
        { nStk := List.replicate n true, wStk := w, pwStk := pw } rawV.reverse [] []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sPV1
      have sPV1r := run_prepVRest Mf
        { inp := rawV, nStk := List.replicate n true, wStk := w, pwStk := pw } rawV []
      simp only [List.append_nil] at sPV1r
      have sPV2 := run_prepWiresMove Mf .evalVW
        { inp := rawV, nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse }
        w []
      simp only [evWireSrc, EPreStks.set, List.append_nil] at sPV2
      have sPV3 := run_prepWiresRest Mf .evalVW
        { inp := rawV, nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse }
        w.reverse [] []
      simp only [evWireSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
        List.append_nil] at sPV3
      obtain ⟨tEvVW, htEvVW, sEvVW⟩ := run_evalCirc_core Mf .evalVW
        { inp := rawV, nStk := List.replicate n true, wStk := w, pwStk := pw,
          wireStk := w, vStk := rawV.reverse }
        n rawV w cV hrawV hlen rfl rfl rfl rfl rfl rfl rfl rfl rfl
      dsimp only [evAfter, evResDest, EPreStks.set] at sEvVW
      set vw := eEval cV w
      have sPVp1 := run_prepCirc_move Mf .evalVPW (by decide)
        { nStk := List.replicate n true, wStk := w, pwStk := pw, res1Stk := vw.reverse }
        rawV.reverse []
      simp only [evCircSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
        List.append_nil] at sPVp1
      have sPVp2 := run_prepWiresMove Mf .evalVPW
        { inp := rawV, nStk := List.replicate n true, wStk := w, res1Stk := vw.reverse }
        pw []
      simp only [evWireSrc, EPreStks.set, List.append_nil] at sPVp2
      have sPVp3 := run_prepWiresRest Mf .evalVPW
        { inp := rawV, nStk := List.replicate n true, wStk := w, res1Stk := vw.reverse }
        pw.reverse [] []
      simp only [evWireSrc, EPreStks.set, List.length_reverse, List.reverse_reverse,
        List.append_nil] at sPVp3
      obtain ⟨tEvVPW, htEvVPW, sEvVPW⟩ := run_evalCirc_core Mf .evalVPW
        { inp := rawV, nStk := List.replicate n true, wStk := w, pwStk := pw,
          wireStk := pw, res1Stk := vw.reverse }
        n rawV pw cV hrawV hpw_len rfl rfl rfl rfl rfl rfl rfl rfl rfl
      dsimp only [evAfter, evResDest, EPreStks.set] at sEvVPW
      set vpw := eEval cV pw
      have hvw_len : vw.length = n := eEval_circ_len n rawV cV hrawV w
      have hvpw_len : vpw.length = n := eEval_circ_len n rawV cV hrawV pw
      have hEvV_q : rawV.length * (4 * (n + rawV.length) + 6) ≤ 4 * N ^ 2 + 6 * N := by
        calc rawV.length * (4 * (n + rawV.length) + 6)
            ≤ N * (4 * N + 6) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * N ^ 2 + 6 * N := by ring
      have hEvV_n : n * (n + rawV.length + 6) ≤ N ^ 2 + 6 * N := by
        calc n * (n + rawV.length + 6)
            ≤ N * (N + 6) := Nat.mul_le_mul (by omega) (by omega)
          _ = N ^ 2 + 6 * N := by ring
      have c9 := eStepIter_trans Mf c8
        (eStepIter_trans Mf sPV1 (eStepIter_trans Mf sPV1r
          (eStepIter_trans Mf sPV2 (eStepIter_trans Mf sPV3
            (eStepIter_trans Mf sEvVW (eStepIter_trans Mf sPVp1
              (eStepIter_trans Mf sPVp2 (eStepIter_trans Mf sPVp3 sEvVPW))))))))
      -- Compare `eVal vw ≤ eVal vpw`
      obtain ⟨tLe, xs', ys', htLe, hxs', hys', sLe⟩ := run_cmpLeV Mf
        { nStk := List.replicate n true, wStk := w, pwStk := pw }
        vw.reverse vpw.reverse (by simp [hvw_len, hvpw_len])
      simp only [List.length_reverse] at htLe hxs' hys'
      have hcmp_iff := cmpLeRev_iff vw vpw (by omega)
      by_cases hleV : eVal vw ≤ eVal vpw
      · have hcmp_t : cmpLeRev vw.reverse vpw.reverse = true := hcmp_iff.mpr hleV
        rw [hcmp_t, if_pos rfl] at sLe
        have sEm1 := run_emitMovePW Mf
          { nStk := List.replicate n true, wStk := w, res1Stk := xs', res2Stk := ys' } pw []
        simp only [List.append_nil] at sEm1
        have sEm2 := run_emitOutLoop Mf
          { nStk := List.replicate n true, wStk := w, res1Stk := xs', res2Stk := ys' }
          pw.reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
          bitEncode_list_nil] at sEm2
        set stD : EPreStks :=
          { nStk := List.replicate n true, wStk := w, res1Stk := xs', res2Stk := ys',
            out := bitEncode pw }
        have hD_len : stD.totalLen ≤ 4 * n := by
          dsimp only [stD, EPreStks.totalLen]; simp; omega
        have sD := run_drainAll Mf stD pw rfl
        have cF := eStepIter_trans Mf c9
          (eStepIter_trans Mf sLe (eStepIter_trans Mf sEm1 (eStepIter_trans Mf sEm2 sD)))
        have hval : eEvalChoice cS cP cV w = pw := by
          simp [eEvalChoice, pw, hne, spw, heqS, vw, vpw, hleV]
        refine ⟨_, by linarith, cF.trans (congrArg mkRes hval.symm)⟩
      · have hcmp_f : cmpLeRev vw.reverse vpw.reverse = false :=
          Bool.eq_false_iff.mpr (fun ht => hleV (hcmp_iff.mp ht))
        rw [hcmp_f, if_neg (by decide)] at sLe
        have sEm1 := run_emitMoveW Mf
          { nStk := List.replicate n true, pwStk := pw, res1Stk := xs', res2Stk := ys' } w []
        simp only [List.append_nil] at sEm1
        have sEm2 := run_emitOutLoop Mf
          { nStk := List.replicate n true, pwStk := pw, res1Stk := xs', res2Stk := ys' }
          w.reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
          bitEncode_list_nil] at sEm2
        set stD : EPreStks :=
          { nStk := List.replicate n true, pwStk := pw, res1Stk := xs', res2Stk := ys',
            out := bitEncode w }
        have hD_len : stD.totalLen ≤ 4 * n := by
          dsimp only [stD, EPreStks.totalLen]; simp; omega
        have sD := run_drainAll Mf stD w rfl
        have cF := eStepIter_trans Mf c9
          (eStepIter_trans Mf sLe (eStepIter_trans Mf sEm1 (eStepIter_trans Mf sEm2 sD)))
        have hval : eEvalChoice cS cP cV w = w := by
          simp [eEvalChoice, pw, hne, spw, heqS, vw, vpw, hleV]
        refine ⟨_, by linarith, cF.trans (congrArg mkRes hval.symm)⟩
    · rw [decide_eq_false heqS, if_neg (by decide)] at c8
      have sEm1 := run_emitMoveW Mf
        { nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse } w []
      simp only [List.append_nil] at sEm1
      have sEm2 := run_emitOutLoop Mf
        { nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse } w.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
        bitEncode_list_nil] at sEm2
      set stD : EPreStks :=
        { nStk := List.replicate n true, pwStk := pw, vStk := rawV.reverse,
          out := bitEncode w }
      have hD_len : stD.totalLen ≤ 2 * n + rawV.length := by
        dsimp only [stD, EPreStks.totalLen]; simp; omega
      have sD := run_drainAll Mf stD w rfl
      have cF := eStepIter_trans Mf c8
        (eStepIter_trans Mf sEm1 (eStepIter_trans Mf sEm2 sD))
      have hval : eEvalChoice cS cP cV w = w := by
        simp [eEvalChoice, pw, hne, spw, heqS]
      refine ⟨_, by linarith [Nat.zero_le (N ^ 2)], cF.trans (congrArg mkRes hval.symm)⟩
  · rw [decide_eq_false hne, if_neg (by decide)] at sNe
    have sEm1 := run_emitMoveW Mf
      { nStk := List.replicate n true, pwStk := pw,
        sStk := rawS.reverse, vStk := rawV.reverse } w []
    simp only [List.append_nil] at sEm1
    have sEm2 := run_emitOutLoop Mf
      { nStk := List.replicate n true, pwStk := pw,
        sStk := rawS.reverse, vStk := rawV.reverse } w.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
      bitEncode_list_nil] at sEm2
    set stD : EPreStks :=
      { nStk := List.replicate n true, pwStk := pw,
        sStk := rawS.reverse, vStk := rawV.reverse, out := bitEncode w }
    have hD_len : stD.totalLen ≤ 2 * n + rawS.length + rawV.length := by
      dsimp only [stD, EPreStks.totalLen]; simp; omega
    have sD := run_drainAll Mf stD w rfl
    have cF := eStepIter_trans Mf (eStepIter_trans Mf c6 sNe)
      (eStepIter_trans Mf sEm1 (eStepIter_trans Mf sEm2 sD))
    have hval : eEvalChoice cS cP cV w = w := by
      simp [eEvalChoice, pw, hne]
    refine ⟨_, by linarith [Nat.zero_le (N ^ 2)], cF.trans (congrArg mkRes hval.symm)⟩

private noncomputable def eoplTimePoly : Polynomial ℕ :=
  Polynomial.C 40 * Polynomial.X ^ 2 + Polynomial.C 150 * Polynomial.X + Polynomial.C 200 +
  Polynomial.C (maxPush Mf.tm + 1) * Mf.time

private lemma eoplTimePoly_eval (N : ℕ) :
    (eoplTimePoly Mf).eval N =
    40 * N ^ 2 + 150 * N + 200 + (maxPush Mf.tm + 1) * Mf.time.eval N := by
  simp only [eoplTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma eopl_exists_steps (x : List Bool) :
    ∃ t ≤ (eoplTimePoly Mf).eval (bitEncode x).length,
      eStepIter Mf t
        (initList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (eoplTM Mf)
        (List.map (Equiv.refl Bool).invFun (bitEncode (eoplPost f x)))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hx_le : x.length ≤ N := by omega
  have hPT : (eoplTimePoly Mf).eval N =
      40 * N ^ 2 + 150 * N + 200 + (maxPush Mf.tm + 1) * Mf.time.eval N :=
    eoplTimePoly_eval Mf N
  have hPT_expand : (maxPush Mf.tm + 1) * Mf.time.eval N =
      maxPush Mf.tm * Mf.time.eval N + Mf.time.eval N := by ring
  have hinit : initList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      mkECfg Mf (some (.inl .decodeX)) (.inl none) { inp := bitEncode x } (empMf Mf) := by
    dsimp only [initList, mkECfg, eoplTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkEStk, EPreStks.get]
    · simp [mkEStk, empMf]
  -- Phase 0: decode `x`, run lifted `Mf`, decode `w := f x`
  have s0a := run_decodeX Mf x []
  simp only [List.append_nil] at s0a
  have s0b := run_revCopyX Mf x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, bitEncode_list_nil,
    List.map_nil, mfK0Stk_nil] at s0b
  let hmf := Mf.outputsFun x
  have hmf_steps : hmf.steps ≤ Mf.time.eval N := hmf.steps_le_m
  have hmf_init : mkECfg Mf (some (.inr Mf.tm.main)) (.inr Mf.tm.initialState) { inp := x }
      (mfK0Stk Mf (List.map Mf.inputAlphabet.invFun (bitEncode x))) =
      liftMfCfg Mf { inp := x }
        (initList Mf.tm (List.map Mf.inputAlphabet.invFun (bitEncode x))) := by
    dsimp only [liftMfCfg, initList, mkECfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkEStk, mfK0Stk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have hmf_halt : liftMfCfg Mf { inp := x }
      (haltList Mf.tm (List.map Mf.outputAlphabet.invFun (bitEncode (f x)))) =
      mkECfg Mf (some (.inl .decodeW)) (.inl none) { inp := x }
        (mfK1Stk Mf (List.map Mf.outputAlphabet.invFun (bitEncode (f x)))) := by
    dsimp only [liftMfCfg, haltList, mkECfg]
    congr 1; funext j; rcases j with j | j
    · rfl
    · dsimp only [mkEStk, mfK1Stk, Function.update, empMf]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMf := run_Mf_iter Mf { inp := x } hmf.steps _ _ hmf.evals_in_steps
  dsimp only [bitEncode] at hmf_init hmf_halt
  rw [← hmf_init, hmf_halt] at sMf
  -- Bound `(f x).length` via `iter_stk_len_le`
  have hstk_le := iter_stk_len_le Mf.tm Mf.tm.k₁ hmf.steps _ _ hmf.evals_in_steps
  have hinit_k1_all : ∀ k : Mf.tm.K,
      ((initList Mf.tm (List.map Mf.inputAlphabet.invFun (bitEncode x))).stk k).length ≤ N := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [N]
    · simp
  have hinit_k1_le := hinit_k1_all Mf.tm.k₁
  have hhalt_k1 :
      ((haltList Mf.tm (List.map Mf.outputAlphabet.invFun (bitEncode (f x)))).stk Mf.tm.k₁).length =
      3 * (f x).length := by
    simp [haltList, bitEncode_list_len]
  dsimp only [bitEncode] at hinit_k1_le hhalt_k1
  have hmul_steps : hmf.steps * maxPush Mf.tm ≤ Mf.time.eval N * maxPush Mf.tm :=
    Nat.mul_le_mul_right (maxPush Mf.tm) hmf_steps
  have hW3_le : 3 * (f x).length ≤ N + maxPush Mf.tm * Mf.time.eval N := by
    have : Mf.time.eval N * maxPush Mf.tm = maxPush Mf.tm * Mf.time.eval N := by ring
    omega
  have s1a := run_decodeW Mf x (f x) []
  simp only [List.append_nil] at s1a
  have s1b := run_revW Mf x (f x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s1b
  have cPre := eStepIter_trans Mf (eStepIter_trans Mf s0a s0b)
    (eStepIter_trans Mf sMf (eStepIter_trans Mf s1a s1b))
  let mkRes : List Bool → Option (ECfg Mf) := fun z =>
    some (haltList (eoplTM Mf) (List.map (Equiv.refl Bool).invFun (bitEncode z)))
  -- Phase 1: parse `n ≥ 1`, `cS`, `cP`, `cV`, and verify `|w| = n`
  have hpn := run_parseN Mf (f x) x 0
  simp only [add_zero, List.replicate_zero] at hpn
  cases huN : eUnary x with
  | none =>
    rw [huN] at hpn; dsimp only at hpn
    rcases hpn with ⟨tN, stF, htN, houtF, hlenF, hrunN⟩
    have sD := run_drainAll Mf stF [] houtF
    have cF := eStepIter_trans Mf (eStepIter_trans Mf cPre hrunN) sD
    rw [← hinit] at cF
    have hval : eoplPost f x = [] := by simp [eoplPost, huN]
    refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
    rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
  | some pN =>
    rcases pN with ⟨n, bs1⟩
    rw [huN] at hpn; dsimp only at hpn
    have hlN := eUnary_len x n bs1 huN
    by_cases hn0 : n = 0
    · rw [if_pos hn0] at hpn
      rcases hpn with ⟨tN, stF, htN, houtF, hlenF, hrunN⟩
      have sD := run_drainAll Mf stF [] houtF
      have cF := eStepIter_trans Mf (eStepIter_trans Mf cPre hrunN) sD
      rw [← hinit] at cF
      have hval : eoplPost f x = [] := by
        dsimp only [eoplPost]; rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases eCirc n bs1 with
        | none => rfl
        | some p1 =>
          simp only [Option.bind_some]
          cases eCirc n p1.2 with
          | none => rfl
          | some p2 =>
            simp only [Option.bind_some]
            cases eCirc n p2.2 with
            | none => rfl
            | some p3 => simp [hn0]
      refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
      rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
    · rw [if_neg hn0] at hpn
      have c1 := eStepIter_trans Mf cPre hpn
      let stS0 : EPreStks := { inp := bs1, wStk := f x, nStk := List.replicate n true }
      have htotS0 : stS0.totalLen = bs1.length + (f x).length + n := by
        simp [stS0, EPreStks.totalLen]; omega
      have hpS := run_parseCirc Mf .S stS0 n bs1 rfl rfl rfl rfl rfl rfl
      cases hcS : eCirc n bs1 with
      | none =>
        rw [hcS] at hpS; dsimp only at hpS
        rcases hpS with ⟨tS, stF, htS, houtF, hlenF, hrunS⟩
        have sD := run_drainAll Mf stF [] houtF
        have cF := eStepIter_trans Mf (eStepIter_trans Mf c1 hrunS) sD
        rw [← hinit] at cF
        have hval : eoplPost f x = [] := by simp [eoplPost, huN, hcS]
        refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
        rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
      | some pS =>
        rcases pS with ⟨cS, bs2⟩
        rw [hcS] at hpS; dsimp only at hpS
        rcases hpS with ⟨rawS, hbs1_eq, hrawS, tS, htS, hrunS⟩
        have hrawS_len : rawS.length + bs2.length = bs1.length := by rw [hbs1_eq, List.length_append]
        dsimp only [pcNext, pcDest, EPreStks.set, stS0] at hrunS
        have c2 := eStepIter_trans Mf c1 hrunS
        let stP0 : EPreStks :=
          { inp := bs2, wStk := f x, nStk := List.replicate n true, sStk := rawS.reverse }
        have htotP0 : stP0.totalLen = bs2.length + (f x).length + n + rawS.length := by
          simp [stP0, EPreStks.totalLen]; omega
        have hpP := run_parseCirc Mf .P stP0 n bs2 rfl rfl rfl rfl rfl rfl
        cases hcP : eCirc n bs2 with
        | none =>
          rw [hcP] at hpP; dsimp only at hpP
          rcases hpP with ⟨tP, stF, htP, houtF, hlenF, hrunP⟩
          have sD := run_drainAll Mf stF [] houtF
          have cF := eStepIter_trans Mf (eStepIter_trans Mf c2 hrunP) sD
          rw [← hinit] at cF
          have hval : eoplPost f x = [] := by simp [eoplPost, huN, hcS, hcP]
          refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
          rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
        | some pP =>
          rcases pP with ⟨cP, bs3⟩
          rw [hcP] at hpP; dsimp only at hpP
          rcases hpP with ⟨rawP, hbs2_eq, hrawP, tP, htP, hrunP⟩
          have hrawP_len : rawP.length + bs3.length = bs2.length := by rw [hbs2_eq, List.length_append]
          dsimp only [pcNext, pcDest, EPreStks.set, stP0] at hrunP
          have c3 := eStepIter_trans Mf c2 hrunP
          let stV0 : EPreStks :=
            { inp := bs3, wStk := f x, nStk := List.replicate n true,
              sStk := rawS.reverse, pStk := rawP.reverse }
          have htotV0 : stV0.totalLen = bs3.length + (f x).length + n + rawS.length + rawP.length := by
            simp [stV0, EPreStks.totalLen]; omega
          have hpV := run_parseCirc Mf .V stV0 n bs3 rfl rfl rfl rfl rfl rfl
          cases hcV : eCirc n bs3 with
          | none =>
            rw [hcV] at hpV; dsimp only at hpV
            rcases hpV with ⟨tV, stF, htV, houtF, hlenF, hrunV⟩
            have sD := run_drainAll Mf stF [] houtF
            have cF := eStepIter_trans Mf (eStepIter_trans Mf c3 hrunV) sD
            rw [← hinit] at cF
            have hval : eoplPost f x = [] := by simp [eoplPost, huN, hcS, hcP, hcV]
            refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
            rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
          | some pV =>
            rcases pV with ⟨cV, bs4⟩
            rw [hcV] at hpV; dsimp only at hpV
            rcases hpV with ⟨rawV, hbs3_eq, hrawV, tV, htV, hrunV⟩
            have hrawV_len : rawV.length + bs4.length = bs3.length := by rw [hbs3_eq, List.length_append]
            dsimp only [pcNext, pcDest, EPreStks.set, stV0] at hrunV
            let stBase : EPreStks :=
              { wStk := f x, nStk := List.replicate n true,
                sStk := rawS.reverse, pStk := rawP.reverse, vStk := rawV.reverse }
            have sDrainI := run_drainTrailInp Mf stBase bs4
            have c4 := eStepIter_trans Mf (eStepIter_trans Mf c3 hrunV) sDrainI
            have hcmp := run_cmpWLen Mf stBase rfl n (f x) [] 0
            simp only [add_zero, List.replicate_zero, List.append_nil] at hcmp
            by_cases hlen : (f x).length = n
            · rw [if_pos hlen] at hcmp
              set w := f x
              have sRW := run_restWLen Mf
                { nStk := [], sStk := rawS.reverse, pStk := rawP.reverse,
                  vStk := rawV.reverse, tmp2 := List.replicate n true } w.reverse []
              simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sRW
              have sRN := run_restNLen Mf
                { wStk := w, sStk := rawS.reverse, pStk := rawP.reverse, vStk := rawV.reverse } n 0
              simp only [add_zero, List.replicate_zero] at sRN
              have c5 := eStepIter_trans Mf c4
                (eStepIter_trans Mf hcmp (eStepIter_trans Mf sRW sRN))
              obtain ⟨tEv, htEv, sEv⟩ := run_evalPhase Mf N n w rawS rawP rawV cS cP cV
                (by omega) hlen hrawS hrawP hrawV
              have cF := eStepIter_trans Mf c5 sEv
              rw [← hinit] at cF
              have hval : eoplPost f x = eEvalChoice cS cP cV w := by
                simp [eoplPost, eEvalChoice, huN, hcS, hcP, hcV, hn0, hlen, w]
              refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
              rw [hPT]; linarith [Nat.zero_le (N ^ 2)]
            · rw [if_neg hlen] at hcmp
              rcases hcmp with ⟨tC, stF, htC, houtF, hlenF, hrunC⟩
              have htotB : ({ stBase with nStk := List.replicate n true, wStk := f x,
                                          tmp1 := [], tmp2 := [] } : EPreStks).totalLen =
                  n + (f x).length + rawS.length + rawP.length + rawV.length := by
                simp [stBase, EPreStks.totalLen]
              have sD := run_drainAll Mf stF [] houtF
              have cF := eStepIter_trans Mf (eStepIter_trans Mf c4 hrunC) sD
              rw [← hinit] at cF
              have hval : eoplPost f x = [] := by
                simp [eoplPost, huN, hcS, hcP, hcV, hn0, hlen]
              refine ⟨_, ?_, cF.trans (congrArg mkRes hval.symm)⟩
              rw [hPT]; linarith [Nat.zero_le (N ^ 2)]

private noncomputable def eoplComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (eoplPost f) where
  tm := eoplTM Mf
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := eoplTimePoly Mf
  outputsFun x :=
    { steps := (eopl_exists_steps Mf x).choose
      evals_in_steps := (eopl_exists_steps Mf x).choose_spec.2
      steps_le_m := (eopl_exists_steps Mf x).choose_spec.1 }

end EOPLPostMachine

end OMA.PneNPR12H1R1H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1.H1 := by
  intro f ⟨Mf⟩
  exact ⟨OMA.PneNPR12H1R1H2R1H1.eoplComputable Mf⟩
