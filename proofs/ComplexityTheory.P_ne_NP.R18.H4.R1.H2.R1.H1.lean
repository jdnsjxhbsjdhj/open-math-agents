import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R1_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R18.H4.R1.H2.R1.H1`

We prove that for every polynomial-time function `f : List Bool → List Bool`, the unary-padded
function
`fun x => match unary x with | none => [] | some (n, _) => f x ++ List.replicate (n - 1) false`
is computable in polynomial time (`IsPolyTime`).

On input `bitEncode x`:
1. Decode `x` onto `tmp`, then copy `x` onto `inp` while writing `bitEncode x` onto `M.tm.k₀`.
2. Run the lifted machine `M.tm`, leaving `bitEncode (f x)` on `M.tm.k₁` while preserving `inp = x`.
3. Scan the leading `true`s of `inp = x` onto `nStk`:
   - If `inp` runs out before a `false` (`unary x = none`), drain `nStk` and `M.tm.k₁` and halt
     with `out = [] = bitEncode []`.
   - If a terminating `false` is found (`unary x = some (n, rest)`), drain `rest` from `inp`,
     pop one `true` from `nStk` (leaving `n - 1` ones), reverse `M.tm.k₁` onto `tmp`, push
     `bitEncode (List.replicate (n - 1) false)` onto `out`, then push `tmp` back onto `out`
     (yielding `bitEncode (f x) ++ bitEncode (List.replicate (n - 1) false)`) and halt.
-/

namespace OMA.PneNPR18H4R1H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding

private def aUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private lemma aUnary_nil : aUnary [] = none := rfl
private lemma aUnary_false (r : List Bool) : aUnary (false :: r) = some (0, r) := rfl
private lemma aUnary_true (r : List Bool) :
    aUnary (true :: r) = (aUnary r).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma bitEncode_list_nil :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode [] = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (b :: t) =
    true :: b :: false ::
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode t := rfl

private lemma bitEncode_list_append (xs ys : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (xs ++ ys) =
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs ++
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode ys := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_len (xs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs).length =
    3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k0 : K) (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      ((TM2.stepAux q v S).stk k0).length ≤ (S k0).length + stmtPushCount q := by
  induction q with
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
        dsimp only; omega

private inductive APK | inp | nStk | tmp | out deriving DecidableEq

private instance : Fintype APK :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .nStk | 2 => .tmp | _ => .out
      invFun := fun | .inp => 0 | .nStk => 1 | .tmp => 2 | .out => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive ALab
  | decodeX | revCopyX | parseN | drainInp | popOneN
  | copyK1Rev | pushZeros | emitW | drainNFail | drainK1Fail
  deriving DecidableEq

private instance : Fintype ALab :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun i => match i.1 with
        | 0 => .decodeX | 1 => .revCopyX | 2 => .parseN | 3 => .drainInp | 4 => .popOneN
        | 5 => .copyK1Rev | 6 => .pushZeros | 7 => .emitW | 8 => .drainNFail | _ => .drainK1Fail
      invFun := fun
        | .decodeX => 0 | .revCopyX => 1 | .parseN => 2 | .drainInp => 3 | .popOneN => 4
        | .copyK1Rev => 5 | .pushZeros => 6 | .emitW => 7 | .drainNFail => 8 | .drainK1Fail => 9
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section AvoidPadMachine

variable {f : List Bool → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev AK := APK ⊕ M.tm.K
private abbrev AΓ : AK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev AΛ := ALab ⊕ M.tm.Λ
private abbrev Aσ := Option Bool ⊕ M.tm.σ

private def aOpt : Aσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (AΓ M) (AΛ M) (Aσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftStmt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftStmt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftStmt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftStmt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftStmt q₁) (liftStmt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .parseN))

private def avoidPadProg : AΛ M → TM2.Stmt (AΓ M) (AΛ M) (Aσ M)
  | .inl .decodeX =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .tmp) (fun v => (aOpt M v).getD false)
            (.pop (.inl .inp) (fun _ _ => .inl none)
              (.goto fun _ => .inl .decodeX))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revCopyX)))
  | .inl .revCopyX =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .inp) (fun v => (aOpt M v).getD false)
          (.push (.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false)
            (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((aOpt M v).getD false))
              (.push (.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .revCopyX))))))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .parseN =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.branch (fun v => (aOpt M v).getD false)
          (.push (.inl .nStk) (fun _ => true)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .parseN)))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainNFail)))
  | .inl .drainInp =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .popOneN)))
  | .inl .popOneN =>
    .pop (.inl .nStk) (fun _ _ => .inl none) (.goto fun _ => .inl .copyK1Rev)
  | .inl .copyK1Rev =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (aOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyK1Rev)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .pushZeros)))
  | .inl .pushZeros =>
    .pop (.inl .nStk) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .out) (fun _ => false)
          (.push (.inl .out) (fun _ => false)
            (.push (.inl .out) (fun _ => true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .pushZeros)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .emitW)))
  | .inl .emitW =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .out) (fun v => (aOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitW)))
        (.load (fun _ => .inl none) .halt))
  | .inl .drainNFail =>
    .pop (.inl .nStk) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainNFail))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainK1Fail)))
  | .inl .drainK1Fail =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun _ => true))
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainK1Fail))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftStmt M (M.tm.m l)

private noncomputable abbrev avoidPadTM : FinTM2 where
  K := AK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := AΓ M
  Λ := AΛ M
  main := .inl .decodeX
  σ := Aσ M
  initialState := .inl none
  m := avoidPadProg M

private abbrev ACfg := TM2.Cfg (AΓ M) (AΛ M) (Aσ M)

private noncomputable def aStepIter (n : ℕ) (c : ACfg M) : Option (ACfg M) :=
  (fun o => Option.bind o (TM2.step (avoidPadProg M)))^[n] (some c)

private lemma aStepIter_succ (n : ℕ) (c₁ c₂ : ACfg M)
    (h : TM2.step (avoidPadProg M) c₁ = some c₂) :
    aStepIter M (n + 1) c₁ = aStepIter M n c₂ := by
  dsimp only [aStepIter]
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma aStepIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : ACfg M}
    (h₁ : aStepIter M n₁ c₁ = some c₂) (h₂ : aStepIter M n₂ c₂ = some c₃) :
    aStepIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [aStepIter] at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private def mkAStk (inp nStk tmp out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : AK M, List (AΓ M k)
  | .inl .inp => inp
  | .inl .nStk => nStk
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => sM k

private def empM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkK0Stk (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkK1Stk (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkK0Stk_nil : mkK0Stk M [] = empM M := by
  funext k; dsimp only [mkK0Stk, empM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkK1Stk_nil : mkK1Stk M [] = empM M := by
  funext k; dsimp only [mkK1Stk, empM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma update_mkAStk_inp (inp nStk tmp out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
    Function.update (mkAStk M inp nStk tmp out sM) (.inl .inp) inp' =
      mkAStk M inp' nStk tmp out sM := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma update_mkAStk_nStk (inp nStk tmp out nStk' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
    Function.update (mkAStk M inp nStk tmp out sM) (.inl .nStk) nStk' =
      mkAStk M inp nStk' tmp out sM := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma update_mkAStk_tmp (inp nStk tmp out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
    Function.update (mkAStk M inp nStk tmp out sM) (.inl .tmp) tmp' =
      mkAStk M inp nStk tmp' out sM := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma update_mkAStk_out (inp nStk tmp out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
    Function.update (mkAStk M inp nStk tmp out sM) (.inl .out) out' =
      mkAStk M inp nStk tmp out' sM := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma update_mkAStk_inr (inp nStk tmp out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
    let : DecidableEq M.tm.K := M.tm.kDecidableEq
    Function.update (mkAStk M inp nStk tmp out sM) (.inr k) v =
      mkAStk M inp nStk tmp out (Function.update sM k v) := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp only [Function.update, mkAStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private lemma run_decodeX :
    ∀ (x acc : List Bool),
      aStepIter M (x.length + 1)
        ⟨some (.inl .decodeX), .inl none, mkAStk M (bitEncode x) [] acc [] (empM M)⟩ =
      some ⟨some (.inl .revCopyX), .inl none, mkAStk M [] [] (x.reverse ++ acc) [] (empM M)⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro x; induction x with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, bitEncode, bitEncode_list_nil,
      aOpt, update_mkAStk_inp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .decodeX), .inl none, mkAStk M (bitEncode (b :: t)) [] acc [] (empM M)⟩ =
      some ⟨some (.inl .decodeX), .inl none, mkAStk M (bitEncode t) [] (b :: acc) [] (empM M)⟩ := by
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, bitEncode, bitEncode_list_cons,
        aOpt, update_mkAStk_inp, update_mkAStk_tmp]
    rw [aStepIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revCopyX :
    ∀ (xs acc : List Bool),
      aStepIter M (xs.length + 1)
        ⟨some (.inl .revCopyX), .inl none,
          mkAStk M acc [] xs [] (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkAStk M (xs.reverse ++ acc) [] [] []
          (mkK0Stk M ((bitEncode (xs.reverse ++ acc)).map M.inputAlphabet.invFun))⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_tmp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hupd : Function.update
        (Function.update
          (Function.update (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun)) M.tm.k₀
            (M.inputAlphabet.invFun false ::
              mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun) M.tm.k₀)) M.tm.k₀
          (M.inputAlphabet.invFun b ::
            Function.update (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun)) M.tm.k₀
              (M.inputAlphabet.invFun false ::
                mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun) M.tm.k₀) M.tm.k₀)) M.tm.k₀
        (M.inputAlphabet.invFun true ::
          Function.update
            (Function.update (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun)) M.tm.k₀
              (M.inputAlphabet.invFun false ::
                mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun) M.tm.k₀)) M.tm.k₀
            (M.inputAlphabet.invFun b ::
              Function.update (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun)) M.tm.k₀
                (M.inputAlphabet.invFun false ::
                  mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun) M.tm.k₀) M.tm.k₀) M.tm.k₀) =
        mkK0Stk M ((bitEncode (b :: acc)).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkK0Stk, bitEncode, bitEncode_list_cons]
      · simp [Function.update, mkK0Stk, h]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .revCopyX), .inl none,
          mkAStk M acc [] (b :: t) [] (mkK0Stk M ((bitEncode acc).map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revCopyX), .inl none,
        mkAStk M (b :: acc) [] t [] (mkK0Stk M ((bitEncode (b :: acc)).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, List.head?_cons, List.tail_cons,
        aOpt, Option.isSome_some, cond_true, Option.getD_some,
        update_mkAStk_tmp, update_mkAStk_inp, update_mkAStk_inr, hupd]
    rw [aStepIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftCfg (x : List Bool) (c : M.tm.Cfg) : ACfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkAStk M x [] [] [] c.stk⟩
  | none => ⟨some (.inl .parseN), .inl none, mkAStk M x [] [] [] c.stk⟩

private lemma stepAux_lift (x : List Bool) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftStmt M q) (.inr v) (mkAStk M x [] [] [] S) =
      liftCfg M x (TM2.stepAux q v S) := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction q with
  | push k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkAStk, update_mkAStk_inr]; exact ih v _
  | peek k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkAStk]; exact ih _ S
  | pop k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkAStk, update_mkAStk_inr]; exact ih _ _
  | load g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_M_iter (x : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      aStepIter M t (liftCfg M x c₁) = some (liftCfg M x c₂) := by
  intro t; induction t with
  | zero =>
    intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o M.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩
    cases l with
    | none =>
      have : M.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (avoidPadProg M) (liftCfg M x ⟨some l, v, S⟩) =
          some (liftCfg M x (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftCfg, TM2.step, avoidPadProg]
        exact congrArg some (stepAux_lift M x (M.tm.m l) v S)
      rw [aStepIter_succ M t _ _ hst]
      exact ih (TM2.stepAux (M.tm.m l) v S) c₂ h

private lemma run_parseN (sM : ∀ k, List (M.tm.Γ k)) :
    ∀ (bs : List Bool) (a : ℕ),
      match aUnary bs with
      | none =>
        aStepIter M (bs.length + 1)
          ⟨some (.inl .parseN), .inl none, mkAStk M bs (List.replicate a true) [] [] sM⟩ =
        some ⟨some (.inl .drainNFail), .inl none,
          mkAStk M [] (List.replicate (bs.length + a) true) [] [] sM⟩
      | some (n, rest) =>
        n + 1 + rest.length = bs.length ∧
        aStepIter M (n + 1)
          ⟨some (.inl .parseN), .inl none, mkAStk M bs (List.replicate a true) [] [] sM⟩ =
        some ⟨some (.inl .drainInp), .inl none,
          mkAStk M rest (List.replicate (n + a) true) [] [] sM⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro bs; induction bs with
  | nil =>
    intro a
    rw [aUnary_nil]; dsimp only
    simp only [List.length_nil, zero_add]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_inp]
  | cons b t ih =>
    intro a
    cases b with
    | false =>
      rw [aUnary_false]; dsimp only
      refine ⟨by simp; omega, ?_⟩
      simp only [zero_add]
      refine aStepIter_succ M 0 _ _ ?_
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_inp]
    | true =>
      have hst : TM2.step (avoidPadProg M)
          ⟨some (.inl .parseN), .inl none, mkAStk M (true :: t) (List.replicate a true) [] [] sM⟩ =
        some ⟨some (.inl .parseN), .inl none,
          mkAStk M t (List.replicate (a + 1) true) [] [] sM⟩ := by
        simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt,
          update_mkAStk_inp, update_mkAStk_nStk, List.replicate_succ]
      have hrec := ih (a + 1)
      rw [aUnary_true]
      cases hu : aUnary t with
      | none =>
        rw [hu] at hrec; dsimp only at hrec ⊢
        rw [List.length_cons, aStepIter_succ M (t.length + 1) _ _ hst,
          show t.length + 1 + a = t.length + (a + 1) by omega]
        exact hrec
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [hu] at hrec; simp only [Option.map_some] at ⊢; dsimp only at hrec ⊢
        refine ⟨by simp; omega, ?_⟩
        rw [aStepIter_succ M (n + 1) _ _ hst, show n + 1 + a = n + (a + 1) by omega]
        exact hrec.2

private lemma run_drainInp (nStk : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    ∀ rest : List Bool,
      aStepIter M (rest.length + 1)
        ⟨some (.inl .drainInp), .inl none, mkAStk M rest nStk [] [] sM⟩ =
      some ⟨some (.inl .popOneN), .inl none, mkAStk M [] nStk [] [] sM⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro rest; induction rest with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .drainInp), .inl none, mkAStk M (b :: t) nStk [] [] sM⟩ =
      some ⟨some (.inl .drainInp), .inl none, mkAStk M t nStk [] [] sM⟩ := by
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_inp]
    rw [aStepIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma step_popOneN (n : ℕ) (sM : ∀ k, List (M.tm.Γ k)) :
    aStepIter M 1
      ⟨some (.inl .popOneN), .inl none, mkAStk M [] (List.replicate n true) [] [] sM⟩ =
    some ⟨some (.inl .copyK1Rev), .inl none, mkAStk M [] (List.replicate (n - 1) true) [] [] sM⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  refine aStepIter_succ M 0 _ _ ?_
  cases n with
  | zero => simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, update_mkAStk_nStk]
  | succ k =>
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, update_mkAStk_nStk, List.replicate_succ]

private lemma run_copyK1Rev (nStk : List Bool) :
    ∀ (xs acc : List Bool),
      aStepIter M (xs.length + 1)
        ⟨some (.inl .copyK1Rev), .inl none,
          mkAStk M [] nStk acc [] (mkK1Stk M (xs.map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .pushZeros), .inl none,
        mkAStk M [] nStk (xs.reverse ++ acc) [] (empM M)⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aStepIter_succ M 0 _ _ ?_
    simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, List.map_nil, mkK1Stk_nil,
      empM, List.head?_nil, List.tail_nil, Option.map_none, aOpt, Option.isSome_none,
      cond_false, update_mkAStk_inr]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkAStk, Function.update, empM]
      · simp [mkAStk, Function.update, empM, h]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .copyK1Rev), .inl none,
          mkAStk M [] nStk acc [] (mkK1Stk M ((b :: t).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .copyK1Rev), .inl none,
        mkAStk M [] nStk (b :: acc) [] (mkK1Stk M (t.map M.outputAlphabet.invFun))⟩ := by
      simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, mkK1Stk, dite_true,
        List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        aOpt, Option.isSome_some, cond_true, Option.getD_some,
        update_mkAStk_inr, update_mkAStk_tmp]
      congr 2; funext j; rcases j with j | j
      · cases j <;> simp [mkAStk]
      · by_cases h : j = M.tm.k₁
        · subst h; simp [mkAStk, Function.update]
        · simp [mkAStk, Function.update, h]
    rw [aStepIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_pushZeros (tmp : List Bool) :
    ∀ (k : ℕ) (acc : List Bool),
      aStepIter M (k + 1)
        ⟨some (.inl .pushZeros), .inl none,
          mkAStk M [] (List.replicate k true) tmp (bitEncode acc) (empM M)⟩ =
      some ⟨some (.inl .emitW), .inl none,
        mkAStk M [] [] tmp (bitEncode (List.replicate k false ++ acc)) (empM M)⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro k; induction k with
  | zero =>
    intro acc
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_nStk]
  | succ k ih =>
    intro acc
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .pushZeros), .inl none,
          mkAStk M [] (List.replicate (k + 1) true) tmp (bitEncode acc) (empM M)⟩ =
      some ⟨some (.inl .pushZeros), .inl none,
        mkAStk M [] (List.replicate k true) tmp (bitEncode (false :: acc)) (empM M)⟩ := by
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, List.replicate_succ,
        bitEncode, bitEncode_list_cons, update_mkAStk_nStk, update_mkAStk_out]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, aStepIter_succ M (k + 1) _ _ hst, ih (false :: acc)]
    have hrep : ∀ m, List.replicate m false ++ (false :: acc) =
        false :: (List.replicate m false ++ acc) := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp only [List.replicate_succ, List.cons_append, ihm]
    congr 3; simp only [List.replicate_succ, List.cons_append]; exact congrArg bitEncode (hrep k)

private lemma run_emitW :
    ∀ (xs out : List Bool),
      aStepIter M (xs.length + 1)
        ⟨some (.inl .emitW), .inl none, mkAStk M [] [] xs out (empM M)⟩ =
      some (haltList (avoidPadTM M) (List.map (Equiv.refl Bool).invFun (xs.reverse ++ out))) := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro xs; induction xs with
  | nil =>
    intro out
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aStepIter_succ M 0 _ _ ?_
    simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, List.head?_nil, List.tail_nil,
      aOpt, Option.isSome_none, cond_false, update_mkAStk_tmp]
    congr 1; dsimp only [haltList, avoidPadTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk]
    · simp [mkAStk, empM]
  | cons b t ih =>
    intro out
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .emitW), .inl none, mkAStk M [] [] (b :: t) out (empM M)⟩ =
      some ⟨some (.inl .emitW), .inl none, mkAStk M [] [] t (b :: out) (empM M)⟩ := by
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt,
        update_mkAStk_tmp, update_mkAStk_out]
    rw [aStepIter_succ M (t.length + 1) _ _ hst, ih (b :: out)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private lemma run_drainNFail (sM : ∀ k, List (M.tm.Γ k)) :
    ∀ xs : List Bool,
      aStepIter M (xs.length + 1)
        ⟨some (.inl .drainNFail), .inl none, mkAStk M [] xs [] [] sM⟩ =
      some ⟨some (.inl .drainK1Fail), .inl none, mkAStk M [] [] [] [] sM⟩ := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aStepIter_succ M 0 _ _ ?_
    simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_nStk]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .drainNFail), .inl none, mkAStk M [] (b :: t) [] [] sM⟩ =
      some ⟨some (.inl .drainNFail), .inl none, mkAStk M [] t [] [] sM⟩ := by
      simp [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, aOpt, update_mkAStk_nStk]
    rw [aStepIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainK1Fail :
    ∀ xs : List (M.tm.Γ M.tm.k₁),
      aStepIter M (xs.length + 1)
        ⟨some (.inl .drainK1Fail), .inl none, mkAStk M [] [] [] [] (mkK1Stk M xs)⟩ =
      some (haltList (avoidPadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool)))) := by
  let : DecidableEq (AK M) := (avoidPadTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List (M.tm.Γ M.tm.k₁)).length + 1 = 1 from rfl]
    refine aStepIter_succ M 0 _ _ ?_
    simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, mkK1Stk_nil, empM,
      List.head?_nil, List.tail_nil, Option.map_none, aOpt, Option.isSome_none,
      cond_false, update_mkAStk_inr]
    congr 1; dsimp only [haltList, avoidPadTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk, bitEncode, bitEncode_list_nil]
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkAStk, Function.update]
      · simp [mkAStk, Function.update, empM, h]
  | cons c t ih =>
    rw [List.length_cons]
    have hst : TM2.step (avoidPadProg M)
        ⟨some (.inl .drainK1Fail), .inl none, mkAStk M [] [] [] [] (mkK1Stk M (c :: t))⟩ =
      some ⟨some (.inl .drainK1Fail), .inl none, mkAStk M [] [] [] [] (mkK1Stk M t)⟩ := by
      simp only [TM2.step, avoidPadProg, TM2.stepAux, mkAStk, mkK1Stk, dite_true,
        List.head?_cons, List.tail_cons, Option.map_some, aOpt, Option.isSome_some,
        cond_true, update_mkAStk_inr]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · by_cases h : j = M.tm.k₁
        · subst h; simp [mkAStk, Function.update]
        · simp [mkAStk, Function.update, h]
    rw [aStepIter_succ M (t.length + 1) _ _ hst]; exact ih

private noncomputable def avoidPadTimePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 10 +
  Polynomial.C (2 * maxPush M.tm + 1) * M.time

private lemma avoidPad_exists_steps (x : List Bool) :
    ∃ t ≤ (avoidPadTimePoly M).eval (bitEncode x).length,
      aStepIter M t
        (initList (avoidPadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (avoidPadTM M)
        (List.map (Equiv.refl Bool).invFun
          (bitEncode (match aUnary x with
            | none => []
            | some (n, _) => f x ++ List.replicate (n - 1) false)))) := by
  set N := (bitEncode x).length
  have hN : N = 3 * x.length := bitEncode_list_len x
  have hInit : initList (avoidPadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some (.inl .decodeX), .inl none, mkAStk M (bitEncode x) [] [] [] (empM M)⟩ := by
    dsimp only [initList, avoidPadTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk]
    · simp [mkAStk, empM]
  have s1 := run_decodeX M x []
  simp only [List.append_nil] at s1
  have s2 := run_revCopyX M x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
    bitEncode, bitEncode_list_nil, List.map_nil, mkK0Stk_nil] at s2
  let hm := M.outputsFun x
  have hm_le : hm.steps ≤ M.time.eval N := hm.steps_le_m
  have hMInit : liftCfg M x (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkAStk M x [] [] [] (mkK0Stk M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftCfg, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkAStk, mkK0Stk]; split_ifs with h
      · subst h; rfl
      · rfl
  have hMHalt : liftCfg M x (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))) =
      ⟨some (.inl .parseN), .inl none,
        mkAStk M x [] [] [] (mkK1Stk M ((bitEncode (f x)).map M.outputAlphabet.invFun))⟩ := by
    dsimp only [liftCfg, haltList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkAStk, mkK1Stk]; split_ifs with h
      · subst h; rfl
      · rfl
  have s3 := run_M_iter M x hm.steps _ _ hm.evals_in_steps
  dsimp only [bitEncode] at hMInit hMHalt
  rw [hMInit, hMHalt] at s3
  have hstk := iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk k).length ≤ N := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [N]
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))).stk M.tm.k₁).length =
      (bitEncode (f x)).length := by
    simp [haltList]
  dsimp only [bitEncode] at hinit_k1 hhalt_k1
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval N * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm_le
  have hW_le : (bitEncode (f x)).length ≤ N + maxPush M.tm * M.time.eval N := by
    dsimp only [bitEncode]
    have : M.time.eval N * maxPush M.tm = maxPush M.tm * M.time.eval N := by ring
    omega
  have hPT : (avoidPadTimePoly M).eval N =
      4 * N + 10 + (2 * maxPush M.tm + 1) * M.time.eval N := by
    simp only [avoidPadTimePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT_exp : (2 * maxPush M.tm + 1) * M.time.eval N =
      2 * (maxPush M.tm * M.time.eval N) + M.time.eval N := by ring
  have cPre := aStepIter_trans M (aStepIter_trans M s1 s2) s3
  have hpN := run_parseN M (mkK1Stk M ((bitEncode (f x)).map M.outputAlphabet.invFun)) x 0
  simp only [add_zero, List.replicate_zero] at hpN
  cases hu : aUnary x with
  | none =>
    rw [hu] at hpN; dsimp only at hpN
    have sD1 := run_drainNFail M (mkK1Stk M ((bitEncode (f x)).map M.outputAlphabet.invFun))
      (List.replicate x.length true)
    simp only [List.length_replicate] at sD1
    have sD2 := run_drainK1Fail M ((bitEncode (f x)).map M.outputAlphabet.invFun)
    simp only [List.length_map] at sD2
    have cAll := aStepIter_trans M cPre (aStepIter_trans M hpN (aStepIter_trans M sD1 sD2))
    rw [← hInit] at cAll
    exact ⟨_, by rw [hPT, hPT_exp]; omega, cAll⟩
  | some p =>
    rcases p with ⟨n, rest⟩
    rw [hu] at hpN; dsimp only at hpN
    rcases hpN with ⟨hlenN, sPN⟩
    have sDI := run_drainInp M (List.replicate n true)
      (mkK1Stk M ((bitEncode (f x)).map M.outputAlphabet.invFun)) rest
    have sP1 := step_popOneN M n (mkK1Stk M ((bitEncode (f x)).map M.outputAlphabet.invFun))
    have sCK := run_copyK1Rev M (List.replicate (n - 1) true) (bitEncode (f x)) []
    simp only [List.append_nil] at sCK
    have sPZ := run_pushZeros M (bitEncode (f x)).reverse (n - 1) []
    simp only [List.append_nil] at sPZ
    have sEW := run_emitW M (bitEncode (f x)).reverse (bitEncode (List.replicate (n - 1) false))
    simp only [List.length_reverse, List.reverse_reverse] at sEW
    have hEncApp : bitEncode (f x) ++ bitEncode (List.replicate (n - 1) false) =
        bitEncode (f x ++ List.replicate (n - 1) false) :=
      (bitEncode_list_append (f x) (List.replicate (n - 1) false)).symm
    rw [hEncApp] at sEW
    have cAll := aStepIter_trans M cPre
      (aStepIter_trans M sPN (aStepIter_trans M sDI
        (aStepIter_trans M sP1 (aStepIter_trans M sCK (aStepIter_trans M sPZ sEW)))))
    rw [← hInit] at cAll
    exact ⟨_, by rw [hPT, hPT_exp]; omega, cAll⟩

private noncomputable def avoidPadComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun x : List Bool =>
        match aUnary x with
        | none => []
        | some (n, _) => f x ++ List.replicate (n - 1) false) where
  tm := avoidPadTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := avoidPadTimePoly M
  outputsFun x :=
    { steps := (avoidPad_exists_steps M x).choose
      evals_in_steps := (avoidPad_exists_steps M x).choose_spec.2
      steps_le_m := (avoidPad_exists_steps M x).choose_spec.1 }

end AvoidPadMachine

end OMA.PneNPR18H4R1H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1_H2_R1.H1 := by
  intro f ⟨M⟩
  exact ⟨OMA.PneNPR18H4R1H2R1H1.avoidPadComputable M⟩
