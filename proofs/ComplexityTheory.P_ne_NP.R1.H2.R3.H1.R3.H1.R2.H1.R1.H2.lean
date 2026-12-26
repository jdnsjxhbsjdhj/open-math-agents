import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1.H2`

Given `IsPolyTime (fun x => bit x :: f x)` via a `FinTM2` `M`, we construct six polynomial-time
`FinTM2` machines witnessing:
1. `IsPolyTime f` (run `M`, drop the leading 3-bit encoded element `[true, bit x, false]`, copy out),
2. `IsPolyTime bit` (run `M`, extract the second bit `bit x` from `M.tm.k₁`, drain the rest),
3. `IsPolyTime (fun z => match z with | [] => [] | _ :: x => f x)` (halt with `[]` on empty input,
   otherwise drop 3 input bits and run the machine for `f`),
4. `IsPolyTime (fun z => z.headD false)` (pop first 2 bits from input, emit second bit defaulting
   to `false`, drain remaining input),
5. `IsPolyTime (fun _ => false)` (drain input and emit `false`),
6. `IsPolyTime (fun z => bit z.tail)` (pop up to 3 input bits, leaving `bitEncode z.tail`,
   and run the machine for `bit`).
-/

namespace OMA.PneNPR1H2R3H1R3H1R2H1R1H2

open Computability Turing ComplexityTheory BitstringEncoding

private lemma bitEncode_list_nil :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (b :: t) =
    true :: b :: false ::
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode t := rfl

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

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

private inductive WPK | inp | tmp | out deriving DecidableEq

private instance : Fintype WPK :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | _ => .out
      invFun := fun | .inp => 0 | .tmp => 1 | .out => 2
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive TLab | dropHead | revIn | toK0 | skip3 | revK1 | emitOut deriving DecidableEq

private instance : Fintype TLab :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i.1 with
        | 0 => .dropHead | 1 => .revIn | 2 => .toK0 | 3 => .skip3 | 4 => .revK1 | _ => .emitOut
      invFun := fun
        | .dropHead => 0 | .revIn => 1 | .toK0 => 2 | .skip3 => 3 | .revK1 => 4 | .emitOut => 5
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private inductive HLab | dropHead | revIn | toK0 | takeBit | drainK1 deriving DecidableEq

private instance : Fintype HLab :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.1 with
        | 0 => .dropHead | 1 => .revIn | 2 => .toK0 | 3 => .takeBit | _ => .drainK1
      invFun := fun
        | .dropHead => 0 | .revIn => 1 | .toK0 => 2 | .takeBit => 3 | .drainK1 => 4
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section ConsSplit

variable {f : List Bool → List Bool} {bit : List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (fun x => bit x :: f x))

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev WK := WPK ⊕ M.tm.K
private abbrev WΓ : WK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev Wσ := Option Bool ⊕ M.tm.σ

private def wOpt : Wσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def mkWStk (inp tmp out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : WK M, List (WΓ M k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => sM k

private def empM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkK0_nil : mkK0 M [] = empM M := by
  funext k; dsimp only [mkK0, empM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkK1_nil : mkK1 M [] = empM M := by
  funext k; dsimp only [mkK1, empM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkK1 M xs M.tm.k₁ = xs := by
  simp [mkK1]

private lemma upd_mkK1 (xs ys : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkK1 M xs) M.tm.k₁ ys = mkK1 M ys := by
  funext j; by_cases h : j = M.tm.k₁
  · subst h; simp [Function.update, mkK1]
  · simp [Function.update, mkK1, h]

private lemma upd_inp (inp tmp out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkWStk M inp tmp out sM) (.inl .inp) inp' = mkWStk M inp' tmp out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkWStk]
  · simp [Function.update, mkWStk]

private lemma upd_tmp (inp tmp out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkWStk M inp tmp out sM) (.inl .tmp) tmp' = mkWStk M inp tmp' out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkWStk]
  · simp [Function.update, mkWStk]

private lemma upd_out (inp tmp out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkWStk M inp tmp out sM) (.inl .out) out' = mkWStk M inp tmp out' sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkWStk]
  · simp [Function.update, mkWStk]

private lemma upd_inr (inp tmp out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkWStk M inp tmp out sM) (.inr k) v =
      mkWStk M inp tmp out (Function.update sM k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkWStk]
  · simp only [Function.update, mkWStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private def liftStmtTo {L : Type} (afterHalt : L) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (WΓ M) (L ⊕ M.tm.Λ) (Wσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftStmtTo afterHalt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftStmtTo afterHalt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftStmtTo afterHalt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftStmtTo afterHalt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftStmtTo afterHalt q₁) (liftStmtTo afterHalt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl afterHalt))

private def liftCfgTo {L : Type} (afterHalt : L) (c : M.tm.Cfg) :
    TM2.Cfg (WΓ M) (L ⊕ M.tm.Λ) (Wσ M) :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkWStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl afterHalt), .inl none, mkWStk M [] [] [] c.stk⟩

private lemma stepAux_liftTo {L : Type} (afterHalt : L) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftStmtTo M afterHalt q) (.inr v) (mkWStk M [] [] [] S) =
      liftCfgTo M afterHalt (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih =>
    intro v S; simp only [liftStmtTo, TM2.stepAux, mkWStk, upd_inr]; exact ih v _
  | peek k g q ih =>
    intro v S; simp only [liftStmtTo, TM2.stepAux, mkWStk]; exact ih _ S
  | pop k g q ih =>
    intro v S; simp only [liftStmtTo, TM2.stepAux, mkWStk, upd_inr]; exact ih _ _
  | load g q ih =>
    intro v S; simp only [liftStmtTo, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftStmtTo, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

/- ### Machines 1 & 3: `f` and `fun z => match z with | [] => [] | _ :: x => f x` -/

private def tailProg : (TLab ⊕ M.tm.Λ) → TM2.Stmt (WΓ M) (TLab ⊕ M.tm.Λ) (Wσ M)
  | .inl .dropHead =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.pop (.inl .inp) (fun _ _ => .inl none)
          (.pop (.inl .inp) (fun _ _ => .inl none)
            (.goto fun _ => .inl .revIn)))
        (.load (fun _ => .inl none) .halt))
  | .inl .revIn =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (wOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revIn)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .toK0)))
  | .inl .toK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((wOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .toK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .skip3 =>
    .pop (.inr M.tm.k₁) (fun _ _ => .inl none)
      (.pop (.inr M.tm.k₁) (fun _ _ => .inl none)
        (.pop (.inr M.tm.k₁) (fun _ _ => .inl none)
          (.goto fun _ => .inl .revK1)))
  | .inl .revK1 =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (wOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revK1)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
  | .inl .emitOut =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inl .out) (fun v => (wOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftStmtTo M .skip3 (M.tm.m l)

private noncomputable abbrev tailTM : FinTM2 where
  K := WK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := WΓ M
  Λ := TLab ⊕ M.tm.Λ
  main := .inl .revIn
  σ := Wσ M
  initialState := .inl none
  m := tailProg M

private noncomputable abbrev dropTailTM : FinTM2 where
  K := WK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := WΓ M
  Λ := TLab ⊕ M.tm.Λ
  main := .inl .dropHead
  σ := Wσ M
  initialState := .inl none
  m := tailProg M

private abbrev TCfg := TM2.Cfg (WΓ M) (TLab ⊕ M.tm.Λ) (Wσ M)

private noncomputable def tIter (n : ℕ) (c : TCfg M) : Option (TCfg M) :=
  (fun o => Option.bind o (TM2.step (tailProg M)))^[n] (some c)

private lemma tIter_succ (n : ℕ) (c₁ c₂ : TCfg M) (h : TM2.step (tailProg M) c₁ = some c₂) :
    tIter M (n + 1) c₁ = tIter M n c₂ := by
  dsimp only [tIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma tIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : TCfg M}
    (h₁ : tIter M n₁ c₁ = some c₂) (h₂ : tIter M n₂ c₂ = some c₃) :
    tIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [tIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_tRevIn :
    ∀ (xs acc : List Bool),
      tIter M (xs.length + 1) ⟨some (.inl .revIn), .inl none, mkWStk M xs acc [] (empM M)⟩ =
      some ⟨some (.inl .toK0), .inl none, mkWStk M [] (xs.reverse ++ acc) [] (empM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine tIter_succ M 0 _ _ ?_
    simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (tailProg M)
        ⟨some (.inl .revIn), .inl none, mkWStk M (b :: t) acc [] (empM M)⟩ =
      some ⟨some (.inl .revIn), .inl none, mkWStk M t (b :: acc) [] (empM M)⟩ := by
      simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_inp, upd_tmp]
    rw [tIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_tToK0 :
    ∀ (xs acc : List Bool),
      tIter M (xs.length + 1)
        ⟨some (.inl .toK0), .inl none, mkWStk M [] xs [] (mkK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkWStk M [] [] [] (mkK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine tIter_succ M 0 _ _ ?_
    simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkK0]
      · simp [Function.update, mkK0, h]
    have hst : TM2.step (tailProg M)
        ⟨some (.inl .toK0), .inl none, mkWStk M [] (b :: t) [] (mkK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .toK0), .inl none, mkWStk M [] t [] (mkK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, tailProg, TM2.stepAux, mkWStk, List.head?_cons, List.tail_cons,
        wOpt, Option.isSome_some, cond_true, Option.getD_some, upd_tmp, upd_inr, hupd]
    rw [tIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_tM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      tIter M t (liftCfgTo M TLab.skip3 c₁) = some (liftCfgTo M TLab.skip3 c₂) := by
  intro t; induction t with
  | zero =>
    intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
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
      have hst : TM2.step (tailProg M) (liftCfgTo M TLab.skip3 ⟨some l, v, S⟩) =
          some (liftCfgTo M TLab.skip3 (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftCfgTo, TM2.step, tailProg]
        exact congrArg some (stepAux_liftTo M TLab.skip3 (M.tm.m l) v S)
      rw [tIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_tSkip3 (a b c : Bool) (rest : List Bool) :
    tIter M 1 ⟨some (.inl .skip3), .inl none,
      mkWStk M [] [] [] (mkK1 M ((a :: b :: c :: rest).map M.outputAlphabet.invFun))⟩ =
    some ⟨some (.inl .revK1), .inl none,
      mkWStk M [] [] [] (mkK1 M (rest.map M.outputAlphabet.invFun))⟩ := by
  refine tIter_succ M 0 _ _ ?_
  simp [TM2.step, tailProg, TM2.stepAux, mkWStk, upd_inr, mkK1_at, upd_mkK1]

private lemma run_tRevK1 :
    ∀ (xs acc : List Bool),
      tIter M (xs.length + 1)
        ⟨some (.inl .revK1), .inl none, mkWStk M [] acc [] (mkK1 M (xs.map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkWStk M [] (xs.reverse ++ acc) [] (empM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine tIter_succ M 0 _ _ ?_
    simp only [TM2.step, tailProg, TM2.stepAux, mkWStk, List.map_nil, mkK1_nil, empM,
      List.head?_nil, List.tail_nil, Option.map_none, wOpt, Option.isSome_none, cond_false, upd_inr]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkWStk, Function.update, empM]
      · simp [mkWStk, Function.update, empM, h]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (tailProg M)
        ⟨some (.inl .revK1), .inl none, mkWStk M [] acc [] (mkK1 M ((b :: t).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revK1), .inl none, mkWStk M [] (b :: acc) [] (mkK1 M (t.map M.outputAlphabet.invFun))⟩ := by
      simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_inr, upd_tmp, mkK1_at, upd_mkK1]
    rw [tIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_tEmitOut :
    ∀ (xs acc : List Bool),
      tIter M (xs.length + 1) ⟨some (.inl .emitOut), .inl none, mkWStk M [] xs acc (empM M)⟩ =
      some (haltList (tailTM M) (List.map (Equiv.refl Bool).invFun (xs.reverse ++ acc))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine tIter_succ M 0 _ _ ?_
    simp only [TM2.step, tailProg, TM2.stepAux, mkWStk, List.head?_nil, List.tail_nil,
      wOpt, Option.isSome_none, cond_false, upd_tmp]
    congr 1; dsimp only [haltList, tailTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkWStk]
    · simp [mkWStk, empM]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (tailProg M)
        ⟨some (.inl .emitOut), .inl none, mkWStk M [] (b :: t) acc (empM M)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkWStk M [] t (b :: acc) (empM M)⟩ := by
      simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_tmp, upd_out]
    rw [tIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private noncomputable def tailTimePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 10 +
  Polynomial.C (2 * maxPush M.tm + 1) * M.time

private lemma tail_exists_steps (x : List Bool) :
    ∃ t ≤ (tailTimePoly M).eval (bitEncode x).length,
      tIter M t (initList (tailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (tailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (f x)))) := by
  set N := (bitEncode x).length
  have hInit : initList (tailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some (.inl .revIn), .inl none, mkWStk M (bitEncode x) [] [] (empM M)⟩ := by
    dsimp only [initList, tailTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkWStk]
    · simp [mkWStk, empM]
  have s1 := run_tRevIn M (bitEncode x) []
  simp only [List.append_nil] at s1
  have s2 := run_tToK0 M (bitEncode x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil, mkK0_nil] at s2
  let hm := M.outputsFun x
  have hm_le : hm.steps ≤ M.time.eval N := hm.steps_le_m
  have hMInit : liftCfgTo M TLab.skip3 (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkWStk M [] [] [] (mkK0 M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftCfgTo, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkWStk, mkK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have hMHalt : liftCfgTo M TLab.skip3
        (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (bit x :: f x)))) =
      ⟨some (.inl .skip3), .inl none,
        mkWStk M [] [] [] (mkK1 M ((true :: bit x :: false :: bitEncode (f x)).map M.outputAlphabet.invFun))⟩ := by
    dsimp only [liftCfgTo, haltList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkWStk, mkK1, bitEncode, bitEncode_list_cons]; split_ifs with h
      · subst h; rfl
      · rfl
  have s3 := run_tM M hm.steps _ _ hm.evals_in_steps
  dsimp only [bitEncode] at hMInit hMHalt
  rw [hMInit, hMHalt] at s3
  have s4 := step_tSkip3 M true (bit x) false (bitEncode (f x))
  have s5 := run_tRevK1 M (bitEncode (f x)) []
  simp only [List.append_nil] at s5
  have s6 := run_tEmitOut M (bitEncode (f x)).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s6
  have cAll := tIter_trans M (tIter_trans M (tIter_trans M s1 s2) s3)
    (tIter_trans M s4 (tIter_trans M s5 s6))
  rw [← hInit] at cAll
  have hstk := iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk k).length ≤ N := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [N]
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (bit x :: f x)))).stk M.tm.k₁).length =
      (bitEncode (f x)).length + 3 := by
    simp [haltList, bitEncode, bitEncode_list_cons]
  dsimp only [bitEncode] at hinit_k1 hhalt_k1
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval N * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm_le
  have hF_le : (bitEncode (f x)).length ≤ N + maxPush M.tm * M.time.eval N := by
    dsimp only [bitEncode]
    have : M.time.eval N * maxPush M.tm = maxPush M.tm * M.time.eval N := by ring
    omega
  have hPT : (tailTimePoly M).eval N =
      4 * N + 10 + (2 * maxPush M.tm + 1) * M.time.eval N := by
    simp only [tailTimePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT_exp : (2 * maxPush M.tm + 1) * M.time.eval N =
      2 * (maxPush M.tm * M.time.eval N) + M.time.eval N := by ring
  exact ⟨_, by rw [hPT, hPT_exp]; omega, cAll⟩

private noncomputable def tailComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f where
  tm := tailTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := tailTimePoly M
  outputsFun x :=
    { steps := (tail_exists_steps M x).choose
      evals_in_steps := (tail_exists_steps M x).choose_spec.2
      steps_le_m := (tail_exists_steps M x).choose_spec.1 }

private lemma dropTail_exists_steps (z : List Bool) :
    ∃ t ≤ (tailTimePoly M + Polynomial.C 1).eval (bitEncode z).length,
      tIter M t (initList (dropTailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
      some (haltList (dropTailTM M) (List.map (Equiv.refl Bool).invFun
        (bitEncode (match z with | [] => [] | _ :: x => f x)))) := by
  cases z with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
    · refine tIter_succ M 0 _ _ ?_
      have hInit : initList (dropTailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool))) =
          ⟨some (.inl .dropHead), .inl none, mkWStk M [] [] [] (empM M)⟩ := by
        dsimp only [initList, dropTailTM, bitEncode, bitEncode_list_nil]
        congr 1; funext j; rcases j with j | j
        · cases j <;> simp [mkWStk]
        · simp [mkWStk, empM]
      rw [hInit]
      simp only [TM2.step, tailProg, TM2.stepAux, mkWStk, List.head?_nil, List.tail_nil,
        wOpt, Option.isSome_none, cond_false, upd_inp]
      congr 1; dsimp only [haltList, dropTailTM, bitEncode, bitEncode_list_nil]
      congr 1; funext j; rcases j with j | j
      · cases j <;> simp [mkWStk]
      · simp [mkWStk, empM]
  | cons b x =>
    have hInit : initList (dropTailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (b :: x))) =
        ⟨some (.inl .dropHead), .inl none,
          mkWStk M (true :: b :: false :: bitEncode x) [] [] (empM M)⟩ := by
      dsimp only [initList, dropTailTM, bitEncode, bitEncode_list_cons]
      congr 1; funext j; rcases j with j | j
      · cases j <;> simp [mkWStk]
      · simp [mkWStk, empM]
    have hTailInit : initList (tailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
        ⟨some (.inl .revIn), .inl none, mkWStk M (bitEncode x) [] [] (empM M)⟩ := by
      dsimp only [initList, tailTM]; congr 1; funext j; rcases j with j | j
      · cases j <;> simp [mkWStk]
      · simp [mkWStk, empM]
    have s0 : tIter M 1 (initList (dropTailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (b :: x)))) =
        some (initList (tailTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x))) := by
      rw [hInit, hTailInit]
      refine tIter_succ M 0 _ _ ?_
      simp [TM2.step, tailProg, TM2.stepAux, mkWStk, wOpt, upd_inp]
    obtain ⟨t, ht_le, ht_run⟩ := tail_exists_steps M x
    have hMono : (tailTimePoly M).eval (bitEncode x).length ≤
        (tailTimePoly M).eval (bitEncode (b :: x)).length := by
      refine poly_eval_mono (tailTimePoly M) ?_
      simp [bitEncode, bitEncode_list_cons]; omega
    refine ⟨1 + t, ?_, tIter_trans M s0 ht_run⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

private noncomputable def dropTailComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun z : List Bool => match z with | [] => [] | _ :: x => f x) where
  tm := dropTailTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := tailTimePoly M + Polynomial.C 1
  outputsFun z :=
    { steps := (dropTail_exists_steps M z).choose
      evals_in_steps := (dropTail_exists_steps M z).choose_spec.2
      steps_le_m := (dropTail_exists_steps M z).choose_spec.1 }

/- ### Machines 2 & 6: `bit` and `fun z => bit z.tail` -/

private def headProg : (HLab ⊕ M.tm.Λ) → TM2.Stmt (WΓ M) (HLab ⊕ M.tm.Λ) (Wσ M)
  | .inl .dropHead =>
    .pop (.inl .inp) (fun _ _ => .inl none)
      (.pop (.inl .inp) (fun _ _ => .inl none)
        (.pop (.inl .inp) (fun _ _ => .inl none)
          (.goto fun _ => .inl .revIn)))
  | .inl .revIn =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (wOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revIn)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .toK0)))
  | .inl .toK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (wOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((wOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .toK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .takeBit =>
    .pop (.inr M.tm.k₁) (fun _ _ => .inl none)
      (.pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
        (.push (.inl .out) (fun v => (wOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainK1))))
  | .inl .drainK1 =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun _ => true))
      (.branch (fun v => (wOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainK1))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftStmtTo M .takeBit (M.tm.m l)

private noncomputable abbrev headTM : FinTM2 where
  K := WK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := WΓ M
  Λ := HLab ⊕ M.tm.Λ
  main := .inl .revIn
  σ := Wσ M
  initialState := .inl none
  m := headProg M

private noncomputable abbrev tailHeadTM : FinTM2 where
  K := WK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := WΓ M
  Λ := HLab ⊕ M.tm.Λ
  main := .inl .dropHead
  σ := Wσ M
  initialState := .inl none
  m := headProg M

private abbrev HCfg := TM2.Cfg (WΓ M) (HLab ⊕ M.tm.Λ) (Wσ M)

private noncomputable def hIter (n : ℕ) (c : HCfg M) : Option (HCfg M) :=
  (fun o => Option.bind o (TM2.step (headProg M)))^[n] (some c)

private lemma hIter_succ (n : ℕ) (c₁ c₂ : HCfg M) (h : TM2.step (headProg M) c₁ = some c₂) :
    hIter M (n + 1) c₁ = hIter M n c₂ := by
  dsimp only [hIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma hIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : HCfg M}
    (h₁ : hIter M n₁ c₁ = some c₂) (h₂ : hIter M n₂ c₂ = some c₃) :
    hIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [hIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_hRevIn :
    ∀ (xs acc : List Bool),
      hIter M (xs.length + 1) ⟨some (.inl .revIn), .inl none, mkWStk M xs acc [] (empM M)⟩ =
      some ⟨some (.inl .toK0), .inl none, mkWStk M [] (xs.reverse ++ acc) [] (empM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine hIter_succ M 0 _ _ ?_
    simp [TM2.step, headProg, TM2.stepAux, mkWStk, wOpt, upd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (headProg M)
        ⟨some (.inl .revIn), .inl none, mkWStk M (b :: t) acc [] (empM M)⟩ =
      some ⟨some (.inl .revIn), .inl none, mkWStk M t (b :: acc) [] (empM M)⟩ := by
      simp [TM2.step, headProg, TM2.stepAux, mkWStk, wOpt, upd_inp, upd_tmp]
    rw [hIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_hToK0 :
    ∀ (xs acc : List Bool),
      hIter M (xs.length + 1)
        ⟨some (.inl .toK0), .inl none, mkWStk M [] xs [] (mkK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkWStk M [] [] [] (mkK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine hIter_succ M 0 _ _ ?_
    simp [TM2.step, headProg, TM2.stepAux, mkWStk, wOpt, upd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkK0]
      · simp [Function.update, mkK0, h]
    have hst : TM2.step (headProg M)
        ⟨some (.inl .toK0), .inl none, mkWStk M [] (b :: t) [] (mkK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .toK0), .inl none, mkWStk M [] t [] (mkK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, headProg, TM2.stepAux, mkWStk, List.head?_cons, List.tail_cons,
        wOpt, Option.isSome_some, cond_true, Option.getD_some, upd_tmp, upd_inr, hupd]
    rw [hIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_hM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      hIter M t (liftCfgTo M HLab.takeBit c₁) = some (liftCfgTo M HLab.takeBit c₂) := by
  intro t; induction t with
  | zero =>
    intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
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
      have hst : TM2.step (headProg M) (liftCfgTo M HLab.takeBit ⟨some l, v, S⟩) =
          some (liftCfgTo M HLab.takeBit (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftCfgTo, TM2.step, headProg]
        exact congrArg some (stepAux_liftTo M HLab.takeBit (M.tm.m l) v S)
      rw [hIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_hTakeBit (a b : Bool) (rest : List Bool) :
    hIter M 1 ⟨some (.inl .takeBit), .inl none,
      mkWStk M [] [] [] (mkK1 M ((a :: b :: rest).map M.outputAlphabet.invFun))⟩ =
    some ⟨some (.inl .drainK1), .inl none,
      mkWStk M [] [] [b] (mkK1 M (rest.map M.outputAlphabet.invFun))⟩ := by
  refine hIter_succ M 0 _ _ ?_
  simp [TM2.step, headProg, TM2.stepAux, mkWStk, wOpt, upd_inr, upd_out, mkK1_at, upd_mkK1]

private lemma run_hDrainK1 (b : Bool) :
    ∀ xs : List (M.tm.Γ M.tm.k₁),
      hIter M (xs.length + 1) ⟨some (.inl .drainK1), .inl none, mkWStk M [] [] [b] (mkK1 M xs)⟩ =
      some (haltList (headTM M) (List.map (Equiv.refl Bool).invFun [b])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List (M.tm.Γ M.tm.k₁)).length + 1 = 1 from rfl]
    refine hIter_succ M 0 _ _ ?_
    simp only [TM2.step, headProg, TM2.stepAux, mkWStk, mkK1_nil, empM,
      List.head?_nil, List.tail_nil, Option.map_none, wOpt, Option.isSome_none, cond_false, upd_inr]
    congr 1; dsimp only [haltList, headTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkWStk]
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkWStk, Function.update]
      · simp [mkWStk, Function.update, empM, h]
  | cons c t ih =>
    rw [List.length_cons]
    have hst : TM2.step (headProg M)
        ⟨some (.inl .drainK1), .inl none, mkWStk M [] [] [b] (mkK1 M (c :: t))⟩ =
      some ⟨some (.inl .drainK1), .inl none, mkWStk M [] [] [b] (mkK1 M t)⟩ := by
      simp [TM2.step, headProg, TM2.stepAux, mkWStk, wOpt, upd_inr, mkK1_at, upd_mkK1]
    rw [hIter_succ M (t.length + 1) _ _ hst]; exact ih

private noncomputable def headTimePoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + Polynomial.C 10 +
  Polynomial.C (maxPush M.tm + 1) * M.time

private lemma head_exists_steps (x : List Bool) :
    ∃ t ≤ (headTimePoly M).eval (bitEncode x).length,
      hIter M t (initList (headTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (headTM M) (List.map (Equiv.refl Bool).invFun [bit x])) := by
  set N := (bitEncode x).length
  have hInit : initList (headTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some (.inl .revIn), .inl none, mkWStk M (bitEncode x) [] [] (empM M)⟩ := by
    dsimp only [initList, headTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkWStk]
    · simp [mkWStk, empM]
  have s1 := run_hRevIn M (bitEncode x) []
  simp only [List.append_nil] at s1
  have s2 := run_hToK0 M (bitEncode x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil, mkK0_nil] at s2
  let hm := M.outputsFun x
  have hm_le : hm.steps ≤ M.time.eval N := hm.steps_le_m
  have hMInit : liftCfgTo M HLab.takeBit (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkWStk M [] [] [] (mkK0 M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftCfgTo, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkWStk, mkK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have hMHalt : liftCfgTo M HLab.takeBit
        (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (bit x :: f x)))) =
      ⟨some (.inl .takeBit), .inl none,
        mkWStk M [] [] [] (mkK1 M ((true :: bit x :: false :: bitEncode (f x)).map M.outputAlphabet.invFun))⟩ := by
    dsimp only [liftCfgTo, haltList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkWStk, mkK1, bitEncode, bitEncode_list_cons]; split_ifs with h
      · subst h; rfl
      · rfl
  have s3 := run_hM M hm.steps _ _ hm.evals_in_steps
  dsimp only [bitEncode] at hMInit hMHalt
  rw [hMInit, hMHalt] at s3
  have s4 := step_hTakeBit M true (bit x) (false :: bitEncode (f x))
  have s5 := run_hDrainK1 M (bit x) ((false :: bitEncode (f x)).map M.outputAlphabet.invFun)
  simp only [List.length_map, List.length_cons] at s5
  have cAll := hIter_trans M (hIter_trans M (hIter_trans M s1 s2) s3) (hIter_trans M s4 s5)
  rw [← hInit] at cAll
  have hstk := iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk k).length ≤ N := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [N]
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (bit x :: f x)))).stk M.tm.k₁).length =
      (bitEncode (f x)).length + 3 := by
    simp [haltList, bitEncode, bitEncode_list_cons]
  dsimp only [bitEncode] at hinit_k1 hhalt_k1
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval N * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm_le
  have hF_le : (bitEncode (f x)).length ≤ N + maxPush M.tm * M.time.eval N := by
    dsimp only [bitEncode]
    have : M.time.eval N * maxPush M.tm = maxPush M.tm * M.time.eval N := by ring
    omega
  have hPT : (headTimePoly M).eval N =
      3 * N + 10 + (maxPush M.tm + 1) * M.time.eval N := by
    simp only [headTimePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT_exp : (maxPush M.tm + 1) * M.time.eval N =
      maxPush M.tm * M.time.eval N + M.time.eval N := by ring
  exact ⟨_, by rw [hPT, hPT_exp]; omega, cAll⟩

private noncomputable def headComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode bit where
  tm := headTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := headTimePoly M
  outputsFun x :=
    { steps := (head_exists_steps M x).choose
      evals_in_steps := (head_exists_steps M x).choose_spec.2
      steps_le_m := (head_exists_steps M x).choose_spec.1 }

private lemma tailHead_exists_steps (z : List Bool) :
    ∃ t ≤ (headTimePoly M + Polynomial.C 1).eval (bitEncode z).length,
      hIter M t (initList (tailHeadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
      some (haltList (tailHeadTM M) (List.map (Equiv.refl Bool).invFun [bit z.tail])) := by
  have hStep : hIter M 1
      (initList (tailHeadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
      some (initList (headTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z.tail))) := by
    have hHeadInit : initList (headTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z.tail)) =
        ⟨some (.inl .revIn), .inl none, mkWStk M (bitEncode z.tail) [] [] (empM M)⟩ := by
      dsimp only [initList, headTM]; congr 1; funext j; rcases j with j | j
      · cases j <;> simp [mkWStk]
      · simp [mkWStk, empM]
    cases z with
    | nil =>
      have hInit : initList (tailHeadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool))) =
          ⟨some (.inl .dropHead), .inl none, mkWStk M [] [] [] (empM M)⟩ := by
        dsimp only [initList, tailHeadTM, bitEncode, bitEncode_list_nil]
        congr 1; funext j; rcases j with j | j
        · cases j <;> simp [mkWStk]
        · simp [mkWStk, empM]
      rw [hInit, hHeadInit]
      refine hIter_succ M 0 _ _ ?_
      simp [TM2.step, headProg, TM2.stepAux, mkWStk, upd_inp, bitEncode, bitEncode_list_nil]
    | cons b x =>
      have hInit : initList (tailHeadTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (b :: x))) =
          ⟨some (.inl .dropHead), .inl none,
            mkWStk M (true :: b :: false :: bitEncode x) [] [] (empM M)⟩ := by
        dsimp only [initList, tailHeadTM, bitEncode, bitEncode_list_cons]
        congr 1; funext j; rcases j with j | j
        · cases j <;> simp [mkWStk]
        · simp [mkWStk, empM]
      rw [hInit, hHeadInit]
      refine hIter_succ M 0 _ _ ?_
      simp [TM2.step, headProg, TM2.stepAux, mkWStk, upd_inp]
  obtain ⟨t, ht_le, ht_run⟩ := head_exists_steps M z.tail
  have hMono : (headTimePoly M).eval (bitEncode z.tail).length ≤
      (headTimePoly M).eval (bitEncode z).length := by
    refine poly_eval_mono (headTimePoly M) ?_
    cases z with
    | nil => simp
    | cons b x => simp [bitEncode, bitEncode_list_cons]; omega
  refine ⟨1 + t, ?_, hIter_trans M hStep ht_run⟩
  simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

private noncomputable def tailHeadComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun z : List Bool => bit z.tail) where
  tm := tailHeadTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := headTimePoly M + Polynomial.C 1
  outputsFun z :=
    { steps := (tailHead_exists_steps M z).choose
      evals_in_steps := (tailHead_exists_steps M z).choose_spec.2
      steps_le_m := (tailHead_exists_steps M z).choose_spec.1 }

end ConsSplit

/- ### Machines 4 & 5: `fun z => z.headD false` and `fun _ => false` -/

private inductive K2 | inp | out deriving DecidableEq

private instance : Fintype K2 :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun i => match i.1 with | 0 => .inp | _ => .out
      invFun := fun | .inp => 0 | .out => 1
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private def mk2 (inp out : List Bool) : ∀ _ : K2, List Bool
  | .inp => inp
  | .out => out

private lemma upd2_inp (inp out inp' : List Bool) :
    Function.update (mk2 inp out) .inp inp' = mk2 inp' out := by
  funext k; cases k <;> simp [Function.update, mk2]

private lemma upd2_out (inp out out' : List Bool) :
    Function.update (mk2 inp out) .out out' = mk2 inp out' := by
  funext k; cases k <;> simp [Function.update, mk2]

private inductive HDLab | take | drain deriving DecidableEq

private instance : Fintype HDLab :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun i => match i.1 with | 0 => .take | _ => .drain
      invFun := fun | .take => 0 | .drain => 1
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private def hdProg : HDLab → TM2.Stmt (fun _ : K2 => Bool) HDLab (Option Bool)
  | .take =>
    .pop .inp (fun _ _ => none)
      (.pop .inp (fun _ o => o)
        (.push .out (fun v => v.getD false)
          (.load (fun _ => none) (.goto fun _ => .drain))))
  | .drain =>
    .pop .inp (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.load (fun _ => none) (.goto fun _ => .drain))
        (.load (fun _ => none) .halt))

private abbrev hdTM : FinTM2 where
  K := K2
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := HDLab
  main := .take
  σ := Option Bool
  initialState := none
  m := hdProg

private abbrev HDCfg := TM2.Cfg (fun _ : K2 => Bool) HDLab (Option Bool)

private def hdIter (n : ℕ) (c : HDCfg) : Option HDCfg :=
  (fun o => Option.bind o (TM2.step hdProg))^[n] (some c)

private lemma hdIter_succ (n : ℕ) (c₁ c₂ : HDCfg) (h : TM2.step hdProg c₁ = some c₂) :
    hdIter (n + 1) c₁ = hdIter n c₂ := by
  dsimp only [hdIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma hdIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : HDCfg}
    (h₁ : hdIter n₁ c₁ = some c₂) (h₂ : hdIter n₂ c₂ = some c₃) :
    hdIter (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [hdIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_hdDrain (b : Bool) :
    ∀ xs : List Bool,
      hdIter (xs.length + 1) ⟨some .drain, none, mk2 xs [b]⟩ =
      some (haltList hdTM (List.map (Equiv.refl Bool).invFun [b])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine hdIter_succ 0 _ _ ?_
    simp only [TM2.step, hdProg, TM2.stepAux, mk2, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, upd2_inp]
    congr 1; dsimp only [haltList, hdTM]; congr 1; funext k; cases k <;> simp [mk2]
  | cons a t ih =>
    rw [List.length_cons]
    have hst : TM2.step hdProg ⟨some .drain, none, mk2 (a :: t) [b]⟩ =
        some ⟨some .drain, none, mk2 t [b]⟩ := by
      simp [TM2.step, hdProg, TM2.stepAux, mk2, upd2_inp]
    rw [hdIter_succ (t.length + 1) _ _ hst]; exact ih

private lemma hd_exists_steps (z : List Bool) :
    ∃ t ≤ (Polynomial.X + Polynomial.C 2).eval (bitEncode z).length,
      hdIter t (initList hdTM (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
      some (haltList hdTM (List.map (Equiv.refl Bool).invFun [z.headD false])) := by
  have hInit : ∀ xs : List Bool,
      initList hdTM (List.map (Equiv.refl Bool).invFun xs) = ⟨some .take, none, mk2 xs []⟩ := by
    intro xs; dsimp only [initList, hdTM]; congr 1; funext k; cases k <;> simp [mk2]
  cases z with
  | nil =>
    have s1 : hdIter 1 ⟨some .take, none, mk2 [] []⟩ = some ⟨some .drain, none, mk2 [] [false]⟩ := by
      refine hdIter_succ 0 _ _ ?_
      simp [TM2.step, hdProg, TM2.stepAux, mk2, upd2_inp, upd2_out]
    have s2 := run_hdDrain false []
    refine ⟨2, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
    · rw [hInit]; exact hdIter_trans s1 s2
  | cons b x =>
    have s1 : hdIter 1 ⟨some .take, none, mk2 (true :: b :: false :: bitEncode x) []⟩ =
        some ⟨some .drain, none, mk2 (false :: bitEncode x) [b]⟩ := by
      refine hdIter_succ 0 _ _ ?_
      simp [TM2.step, hdProg, TM2.stepAux, mk2, upd2_inp, upd2_out]
    have s2 := run_hdDrain b (false :: bitEncode x)
    refine ⟨1 + ((false :: bitEncode x).length + 1), ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        bitEncode, bitEncode_list_cons, List.length_cons]; omega
    · rw [hInit]; exact hdIter_trans s1 s2

private noncomputable def headDComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun z : List Bool => z.headD false) where
  tm := hdTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 2
  outputsFun z :=
    { steps := (hd_exists_steps z).choose
      evals_in_steps := (hd_exists_steps z).choose_spec.2
      steps_le_m := (hd_exists_steps z).choose_spec.1 }

private def cfProg : Unit → TM2.Stmt (fun _ : K2 => Bool) Unit (Option Bool) := fun () =>
  .pop .inp (fun _ o => o)
    (.branch (fun v => v.isSome)
      (.load (fun _ => none) (.goto fun _ => ()))
      (.push .out (fun _ => false) (.load (fun _ => none) .halt)))

private abbrev cfTM : FinTM2 where
  K := K2
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := cfProg

private abbrev CFCfg := TM2.Cfg (fun _ : K2 => Bool) Unit (Option Bool)

private def cfIter (n : ℕ) (c : CFCfg) : Option CFCfg :=
  (fun o => Option.bind o (TM2.step cfProg))^[n] (some c)

private lemma cfIter_succ (n : ℕ) (c₁ c₂ : CFCfg) (h : TM2.step cfProg c₁ = some c₂) :
    cfIter (n + 1) c₁ = cfIter n c₂ := by
  dsimp only [cfIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma run_cf :
    ∀ xs : List Bool,
      cfIter (xs.length + 1) ⟨some (), none, mk2 xs []⟩ =
      some (haltList cfTM (List.map (Equiv.refl Bool).invFun [false])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine cfIter_succ 0 _ _ ?_
    simp only [TM2.step, cfProg, TM2.stepAux, mk2, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, upd2_inp, upd2_out]
    congr 1; dsimp only [haltList, cfTM]; congr 1; funext k; cases k <;> simp [mk2]
  | cons a t ih =>
    rw [List.length_cons]
    have hst : TM2.step cfProg ⟨some (), none, mk2 (a :: t) []⟩ =
        some ⟨some (), none, mk2 t []⟩ := by
      simp [TM2.step, cfProg, TM2.stepAux, mk2, upd2_inp]
    rw [cfIter_succ (t.length + 1) _ _ hst]; exact ih

private noncomputable def constFalseComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun _ : List Bool => false) where
  tm := cfTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 1
  outputsFun z := by
    have hInit : initList cfTM (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
        ⟨some (), none, mk2 (bitEncode z) []⟩ := by
      dsimp only [initList, cfTM]; congr 1; funext k; cases k <;> simp [mk2]
    have hRun : cfIter ((bitEncode z).length + 1)
        (initList cfTM (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
        some (haltList cfTM (List.map (Equiv.refl Bool).invFun [false])) := by
      rw [hInit]; exact run_cf (bitEncode z)
    exact
      { steps := (bitEncode z).length + 1
        evals_in_steps := hRun
        steps_le_m := by
          change (bitEncode z).length + 1 ≤ (Polynomial.X + Polynomial.C 1).eval (bitEncode z).length
          simp [Polynomial.eval_add, Polynomial.eval_X] }

end OMA.PneNPR1H2R3H1R3H1R2H1R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1.H2 := by
  intro f bit ⟨M⟩
  exact ⟨⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.tailComputable M⟩,
         ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.headComputable M⟩,
         ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.dropTailComputable M⟩,
         ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.headDComputable⟩,
         ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.constFalseComputable⟩,
         ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H2.tailHeadComputable M⟩⟩
