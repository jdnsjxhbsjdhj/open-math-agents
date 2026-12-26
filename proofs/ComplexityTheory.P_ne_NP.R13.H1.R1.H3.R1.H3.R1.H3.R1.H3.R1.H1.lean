import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`

We prove by induction on `k` a stronger closure property of `inSigma k`: for every polynomial-time
predicate `pred : List Bool → Bool`, polynomial-time function `g : List Bool → List Bool`, and
default bit `pol : Bool`, if `inSigma k L` then `inSigma k (fun u => if pred u then L (g u) else pol)`.
Specializing to `pred u := (undelimit u).isSome`, `g u := match undelimit u with | none => [] | some (x, _) => x`,
and `pol := false` yields `H1`.
-/

namespace OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding

/- Basic bit-encoding and polynomial helpers -/

private lemma bitEncode_list_nil :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (b :: t) =
    true :: b :: false ::
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode t := rfl

private lemma bitEncode_append (xs ys : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (xs ++ ys) =
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs ++
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode ys := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]

private lemma bitEncode_list_len (xs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs).length =
    3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private def repF : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: false :: false :: repF n

private lemma bitEncode_replicate_false (n : ℕ) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (List.replicate n false) =
    repF n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitEncode_list_cons, repF, ih]

private lemma repF_add (a b : ℕ) : repF (a + b) = repF a ++ repF b := by
  induction a with
  | zero => simp [repF]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp [repF, ih]

private lemma undelimit_lengths : ∀ {r x rest : List Bool}, undelimit r = some (x, rest) →
    2 * x.length + 1 + rest.length = r.length
  | [], _, _, h => by cases h
  | false :: r', x, rest, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp; omega
  | [true], _, _, h => by cases h
  | true :: b :: t, x, rest, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨x', rest'⟩, ht, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have := undelimit_lengths ht
    simp only [List.length_cons]; omega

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
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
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
      have hstep : tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := rfl
      rw [hstep] at h
      have h1 : ((TM2.stepAux (tm.m l) v S).stk k0).length ≤ (S k0).length + stmtPushCount (tm.m l) :=
        stepAux_stk_len_le k0 (tm.m l) v S
      have h2 : stmtPushCount (tm.m l) ≤ maxPush tm :=
        @Finset.le_sup _ _ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => stmtPushCount (tm.m l)) l
          (@Finset.mem_univ _ tm.ΛFin l)
      have h3 := ih (TM2.stepAux (tm.m l) v S) cfg' h
      dsimp only
      rw [Nat.succ_mul]; omega

private lemma output_bitEncode_len_le {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)
    (x : List Bool) :
    (bitEncode (f x)).length ≤
      (bitEncode x).length + maxPush M.tm * M.time.eval (bitEncode x).length := by
  let hm := M.outputsFun x
  have hstk : ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))).stk M.tm.k₁).length ≤
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk M.tm.k₁).length +
      hm.steps * maxPush M.tm :=
    iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk k).length ≤
      (bitEncode x).length := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))).stk M.tm.k₁).length =
      (bitEncode (f x)).length := by simp [haltList]
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval (bitEncode x).length * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm.steps_le_m
  have hcomm : M.time.eval (bitEncode x).length * maxPush M.tm =
      maxPush M.tm * M.time.eval (bitEncode x).length := by ring
  omega

private lemma isPolyTime_len_bound {g : List Bool → List Bool} (hg : IsPolyTime g) :
    ∃ q : Polynomial ℕ, ∀ u : List Bool, (g u).length ≤ q.eval u.length := by
  rcases hg with ⟨M⟩
  refine ⟨Polynomial.C 3 * Polynomial.X +
    Polynomial.C (maxPush M.tm) * M.time.comp (Polynomial.C 3 * Polynomial.X), ?_⟩
  intro u
  have h1 := output_bitEncode_len_le M u
  have hgu : (bitEncode (g u)).length = 3 * (g u).length := bitEncode_list_len (g u)
  have hu : (bitEncode u).length = 3 * u.length := bitEncode_list_len u
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  rw [hu] at h1
  omega

/- 1. Constant functions `constNil` and `constTrue` -/

section ConstMachines

private inductive CLoc | inp | out deriving DecidableEq
private instance : Fintype CLoc :=
  ⟨⟨[CLoc.inp, CLoc.out], by decide⟩, fun x => by cases x <;> simp⟩

private def mkCStk (inp out : List Bool) : CLoc → List Bool
  | .inp => inp
  | .out => out

private lemma cupd_inp (inp out v : List Bool) :
    Function.update (mkCStk inp out) .inp v = mkCStk v out := by
  funext j; cases j <;> rfl

private lemma cupd_out (inp out v : List Bool) :
    Function.update (mkCStk inp out) .out v = mkCStk inp v := by
  funext j; cases j <;> rfl

private def nilProg : Unit → TM2.Stmt (fun _ : CLoc => Bool) Unit (Option Bool)
  | () =>
    .pop .inp (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.load (fun _ => none) (.goto fun _ => ()))
        (.load (fun _ => none) .halt))

private abbrev nilTM : FinTM2 where
  K := CLoc
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := nilProg

private lemma run_nil :
    ∀ xs : List Bool,
      (fun o => Option.bind o (TM2.step nilProg))^[xs.length + 1]
        (some ⟨some (), none, mkCStk xs []⟩) =
      some (haltList nilTM (List.map (Equiv.refl Bool).invFun [])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl, Function.iterate_one, Option.bind_some]
    simp only [TM2.step, nilProg, TM2.stepAux, mkCStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, cupd_inp]
    congr 1; dsimp only [haltList, nilTM]; congr 1; funext j; cases j <;> simp [mkCStk]
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, Option.bind_some]
    have hst : TM2.step nilProg ⟨some (), none, mkCStk (b :: t) []⟩ =
        some ⟨some (), none, mkCStk t []⟩ := by
      simp [TM2.step, nilProg, TM2.stepAux, mkCStk, cupd_inp]
    rw [hst]; exact ih

private lemma isPolyTime_constNil : IsPolyTime (fun _ : List Bool => ([] : List Bool)) := by
  refine ⟨{
    tm := nilTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun u => {
      steps := (bitEncode u).length + 1
      evals_in_steps := by
        have hInit : initList nilTM (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
            ⟨some (), none, mkCStk (bitEncode u) []⟩ := by
          dsimp only [initList, nilTM]; congr 1; funext j; cases j <;> simp [mkCStk]
        change (fun o => Option.bind o (TM2.step nilProg))^[(bitEncode u).length + 1]
          (some (initList nilTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) = _
        rw [hInit]
        exact run_nil (bitEncode u)
      steps_le_m := by simp [bitEncode]
    }
  }⟩

private def trueProg : Unit → TM2.Stmt (fun _ : CLoc => Bool) Unit (Option Bool)
  | () =>
    .pop .inp (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.load (fun _ => none) (.goto fun _ => ()))
        (.push .out (fun _ => true) (.load (fun _ => none) .halt)))

private abbrev trueTM : FinTM2 where
  K := CLoc
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := trueProg

private lemma run_true :
    ∀ xs : List Bool,
      (fun o => Option.bind o (TM2.step trueProg))^[xs.length + 1]
        (some ⟨some (), none, mkCStk xs []⟩) =
      some (haltList trueTM (List.map (Equiv.refl Bool).invFun [true])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl, Function.iterate_one, Option.bind_some]
    simp only [TM2.step, trueProg, TM2.stepAux, mkCStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, cupd_inp, cupd_out]
    congr 1; dsimp only [haltList, trueTM]; congr 1; funext j; cases j <;> simp [mkCStk]
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, Option.bind_some]
    have hst : TM2.step trueProg ⟨some (), none, mkCStk (b :: t) []⟩ =
        some ⟨some (), none, mkCStk t []⟩ := by
      simp [TM2.step, trueProg, TM2.stepAux, mkCStk, cupd_inp]
    rw [hst]; exact ih

private lemma isPolyTime_constTrue : IsPolyTime (fun _ : List Bool => true) := by
  refine ⟨{
    tm := trueTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun u => {
      steps := (bitEncode u).length + 1
      evals_in_steps := by
        have hInit : initList trueTM (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
            ⟨some (), none, mkCStk (bitEncode u) []⟩ := by
          dsimp only [initList, trueTM]; congr 1; funext j; cases j <;> simp [mkCStk]
        change (fun o => Option.bind o (TM2.step trueProg))^[(bitEncode u).length + 1]
          (some (initList trueTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) = _
        rw [hInit]
        exact run_true (bitEncode u)
      steps_le_m := by simp [bitEncode]
    }
  }⟩

end ConstMachines

/- 2. `consFalse`: `IsPolyTime f → IsPolyTime (fun x => false :: f x)` in 1 extra step -/

section ConsFalseMachine

variable {f : List Bool → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private def liftCFStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt M.tm.Γ (Option M.tm.Λ) M.tm.σ
  | .push k g q => .push k g (liftCFStmt q)
  | .peek k g q => .peek k g (liftCFStmt q)
  | .pop k g q => .pop k g (liftCFStmt q)
  | .load g q => .load g (liftCFStmt q)
  | .branch g q₁ q₂ => .branch g (liftCFStmt q₁) (liftCFStmt q₂)
  | .goto g => .goto (fun v => some (g v))
  | .halt => .goto (fun _ => none)

private def cfProg : Option M.tm.Λ → TM2.Stmt M.tm.Γ (Option M.tm.Λ) M.tm.σ
  | some l => liftCFStmt M (M.tm.m l)
  | none =>
    .push M.tm.k₁ (fun _ => M.outputAlphabet.invFun false)
      (.push M.tm.k₁ (fun _ => M.outputAlphabet.invFun false)
        (.push M.tm.k₁ (fun _ => M.outputAlphabet.invFun true) .halt))

private noncomputable abbrev cfTM : FinTM2 where
  K := M.tm.K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := M.tm.Γ
  Λ := Option M.tm.Λ
  main := some M.tm.main
  ΛFin := inferInstance
  σ := M.tm.σ
  initialState := M.tm.initialState
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := cfProg M

private def liftCFCfg (c : M.tm.Cfg) : TM2.Cfg M.tm.Γ (Option M.tm.Λ) M.tm.σ :=
  ⟨some c.l, c.var, c.stk⟩

private lemma stepAux_liftCF (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftCFStmt M q) v S = liftCFCfg M (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; exact ih v _
  | peek k g q ih => intro v S; exact ih _ S
  | pop k g q ih => intro v S; exact ih _ _
  | load g q ih => intro v S; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftCFStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_cfM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      (fun o => Option.bind o (TM2.step (cfProg M)))^[t] (some (liftCFCfg M c₁)) =
        some (liftCFCfg M c₂) := by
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
      have hst : TM2.step (cfProg M) (liftCFCfg M ⟨some l, v, S⟩) =
          some (liftCFCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftCFCfg, TM2.step, cfProg]
        exact congrArg some (stepAux_liftCF M (M.tm.m l) v S)
      rw [Function.iterate_succ_apply, Option.bind_some, hst]
      exact ih _ c₂ h

private noncomputable def cfComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun x => false :: f x) where
  tm := cfTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time + Polynomial.C 1
  outputsFun x := by
    let hm := M.outputsFun x
    refine {
      steps := hm.steps + 1
      steps_le_m := by
        simp only [Polynomial.eval_add, Polynomial.eval_C]
        exact Nat.add_le_add_right hm.steps_le_m 1
      evals_in_steps := by
        have h1 : (fun o => Option.bind o (TM2.step (cfProg M)))^[hm.steps]
              (some (liftCFCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))))) =
            some (liftCFCfg M (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x))))) :=
          run_cfM M hm.steps _ _ hm.evals_in_steps
        have h2 : (fun o => Option.bind o (TM2.step (cfProg M)))^[1]
            (some (liftCFCfg M (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))))) =
            some (haltList (cfTM M) (List.map M.outputAlphabet.invFun (bitEncode (false :: f x)))) := by
          rw [Function.iterate_one, Option.bind_some]
          simp only [liftCFCfg, TM2.step, cfProg, TM2.stepAux, haltList, cfTM]
          congr 2; funext k; by_cases hk : k = M.tm.k₁
          · subst hk
            simp [Function.update, bitEncode, bitEncode_list_cons]
          · simp [Function.update, hk]
        change (fun o => Option.bind o (TM2.step (cfProg M)))^[hm.steps + 1]
          (some (liftCFCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))))) = _
        rw [Nat.add_comm, Function.iterate_add_apply, h1]
        exact h2
    }

end ConsFalseMachine

private lemma isPolyTime_consFalse {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => false :: f x) := by
  rcases hf with ⟨M⟩; exact ⟨cfComputable M⟩

private lemma isPolyTime_replicate_add {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∀ c : ℕ, IsPolyTime (fun x => List.replicate c false ++ f x)
  | 0 => by simpa using hf
  | c + 1 => by
    have ih := isPolyTime_replicate_add hf c
    simpa [List.replicate_succ] using isPolyTime_consFalse ih

/- 3. `mulX`: `IsPolyTime f → IsPolyTime (fun x => List.replicate (x.length * (f x).length) false)` -/

private inductive XLoc | inp | tmp | xLen | fLen | out deriving DecidableEq
private instance : Fintype XLoc :=
  ⟨⟨[XLoc.inp, XLoc.tmp, XLoc.xLen, XLoc.fLen, XLoc.out], by decide⟩,
    fun x => by cases x <;> simp⟩

private inductive XLab
  | copyIn | revToK0 | countF | outerLoop | innerEmit | restoreF | drainF
  deriving DecidableEq
private instance : Fintype XLab :=
  ⟨⟨[XLab.copyIn, XLab.revToK0, XLab.countF, XLab.outerLoop, XLab.innerEmit,
     XLab.restoreF, XLab.drainF], by decide⟩,
    fun x => by cases x <;> simp⟩

section MulXMachine

variable {f : List Bool → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev XK := XLoc ⊕ M.tm.K
private abbrev XΓ : XK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev XΛ := XLab ⊕ M.tm.Λ
private abbrev Xσ := Option Bool ⊕ M.tm.σ
private abbrev XStmt := TM2.Stmt (XΓ M) (XΛ M) (Xσ M)

private def xOpt : Xσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftXStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → XStmt M
  | .push k g q => .push (.inr k) (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftXStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftXStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftXStmt q)
  | .load g q => .load (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState)) (liftXStmt q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftXStmt q₁) (liftXStmt q₂)
  | .goto g => .goto (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .countF)

private def xProg : XΛ M → XStmt M
  | .inl .copyIn =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.push (.inl .tmp) (fun _ => true)
              (.push (.inl .tmp) (fun s => (xOpt M s).getD false)
                (.push (.inl .tmp) (fun _ => false)
                  (.push (.inl .xLen) (fun _ => true)
                    (.load (fun _ => .inl none) (.goto fun _ => .inl .copyIn))))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((xOpt M s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .countF =>
    .pop (.inr M.tm.k₁) (fun _ x => .inl (x.map fun _ => true))
      (.branch (fun s => (xOpt M s).isSome)
        (.pop (.inr M.tm.k₁) (fun s _ => s)
          (.pop (.inr M.tm.k₁) (fun s _ => s)
            (.push (.inl .fLen) (fun _ => true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .countF)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .outerLoop)))
  | .inl .outerLoop =>
    .pop (.inl .xLen) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .innerEmit))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainF)))
  | .inl .innerEmit =>
    .pop (.inl .fLen) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inl .out) (fun _ => false)
            (.push (.inl .out) (fun _ => false)
              (.push (.inl .out) (fun _ => true)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .innerEmit))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreF)))
  | .inl .restoreF =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.push (.inl .fLen) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreF)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .outerLoop)))
  | .inl .drainF =>
    .pop (.inl .fLen) (fun _ x => .inl x)
      (.branch (fun s => (xOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainF))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftXStmt M (M.tm.m l)

private noncomputable abbrev xTM : FinTM2 where
  K := XK M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := XΓ M
  Λ := XΛ M
  main := .inl .copyIn
  ΛFin := inferInstance
  σ := Xσ M
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := xProg M

private abbrev XCfg := TM2.Cfg (XΓ M) (XΛ M) (Xσ M)
private abbrev XStk := ∀ k : XK M, List (XΓ M k)

private def mkXStk (inp tmp xLen fLen out : List Bool) (mStk : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    XStk M
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .xLen => xLen
  | .inl .fLen => fLen
  | .inl .out => out
  | .inr k => mStk k

private def empXM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkXK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkXK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkXK0_nil : mkXK0 M [] = empXM M := by
  funext k; dsimp only [mkXK0, empXM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkXK0_at (xs : List (M.tm.Γ M.tm.k₀)) : mkXK0 M xs M.tm.k₀ = xs := by simp [mkXK0]
private lemma upd_mkXK0 (xs ys : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkXK0 M xs) M.tm.k₀ ys = mkXK0 M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkXK0]
  · simp [Function.update, mkXK0, h]

private lemma mkXK1_nil : mkXK1 M [] = empXM M := by
  funext k; dsimp only [mkXK1, empXM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkXK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkXK1 M xs M.tm.k₁ = xs := by simp [mkXK1]
private lemma upd_mkXK1 (xs ys : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkXK1 M xs) M.tm.k₁ ys = mkXK1 M ys := by
  funext k; by_cases h : k = M.tm.k₁
  · subst h; simp [Function.update, mkXK1]
  · simp [Function.update, mkXK1, h]

private lemma xupd_inp (inp tmp xLen fLen out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inl .inp) v =
    mkXStk M v tmp xLen fLen out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma xupd_tmp (inp tmp xLen fLen out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inl .tmp) v =
    mkXStk M inp v xLen fLen out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma xupd_xLen (inp tmp xLen fLen out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inl .xLen) v =
    mkXStk M inp tmp v fLen out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma xupd_fLen (inp tmp xLen fLen out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inl .fLen) v =
    mkXStk M inp tmp xLen v out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma xupd_out (inp tmp xLen fLen out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inl .out) v =
    mkXStk M inp tmp xLen fLen v mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma xupd_inr (inp tmp xLen fLen out : List Bool) (mStk)
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkXStk M inp tmp xLen fLen out mStk) (.inr k) v =
    mkXStk M inp tmp xLen fLen out (Function.update mStk k v) := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkXStk]
    · simp [Function.update, mkXStk, h]

private noncomputable def xIter (n : ℕ) (c : XCfg M) : Option (XCfg M) :=
  (fun o => Option.bind o (TM2.step (xProg M)))^[n] (some c)

private lemma xIter_succ (n : ℕ) (c₁ c₂ : XCfg M) (h : TM2.step (xProg M) c₁ = some c₂) :
    xIter M (n + 1) c₁ = xIter M n c₂ := by
  dsimp only [xIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma xIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : XCfg M}
    (h₁ : xIter M n₁ c₁ = some c₂) (h₂ : xIter M n₂ c₂ = some c₃) :
    xIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [xIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_xCopyIn :
    ∀ (x acc cnt : List Bool),
      xIter M (x.length + 1)
        ⟨some (.inl .copyIn), .inl none, mkXStk M (bitEncode x) acc cnt [] [] (empXM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkXStk M [] ((bitEncode x).reverse ++ acc) (List.replicate x.length true ++ cnt) [] []
          (empXM M)⟩ := by
  intro x; induction x with
  | nil =>
    intro acc cnt
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, bitEncode, bitEncode_list_nil, xOpt, xupd_inp]
  | cons b t ih =>
    intro acc cnt; rw [List.length_cons]
    have hst : TM2.step (xProg M)
        ⟨some (.inl .copyIn), .inl none, mkXStk M (bitEncode (b :: t)) acc cnt [] [] (empXM M)⟩ =
      some ⟨some (.inl .copyIn), .inl none,
        mkXStk M (bitEncode t) (false :: b :: true :: acc) (true :: cnt) [] [] (empXM M)⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, bitEncode, bitEncode_list_cons,
        xOpt, xupd_inp, xupd_tmp, xupd_xLen]
    rw [xIter_succ M (t.length + 1) _ _ hst, ih (false :: b :: true :: acc) (true :: cnt)]
    simp only [bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_xRevToK0 (xLen : List Bool) :
    ∀ (xs acc : List Bool),
      xIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkXStk M [] xs xLen [] [] (mkXK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkXStk M [] [] xLen [] [] (mkXK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, xOpt, xupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (xProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkXStk M [] (b :: t) xLen [] [] (mkXK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkXStk M [] t xLen [] [] (mkXK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, xOpt, xupd_tmp, xupd_inr, mkXK0_at, upd_mkXK0]
    rw [xIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftXCfg (xLen : List Bool) (c : M.tm.Cfg) : XCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkXStk M [] [] xLen [] [] c.stk⟩
  | none => ⟨some (.inl .countF), .inl none, mkXStk M [] [] xLen [] [] c.stk⟩

private lemma stepAux_liftX (xLen : List Bool) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftXStmt M q) (.inr v) (mkXStk M [] [] xLen [] [] S) =
      liftXCfg M xLen (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftXStmt, TM2.stepAux, mkXStk, xupd_inr]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftXStmt, TM2.stepAux, mkXStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftXStmt, TM2.stepAux, mkXStk, xupd_inr]; exact ih _ _
  | load g q ih => intro v S; simp only [liftXStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftXStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_xM (xLen : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      xIter M t (liftXCfg M xLen c₁) = some (liftXCfg M xLen c₂) := by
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
      have hst : TM2.step (xProg M) (liftXCfg M xLen ⟨some l, v, S⟩) =
          some (liftXCfg M xLen (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftXCfg, TM2.step, xProg]
        exact congrArg some (stepAux_liftX M xLen (M.tm.m l) v S)
      rw [xIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma run_countF (xLen : List Bool) :
    ∀ (ys acc : List Bool),
      xIter M (ys.length + 1)
        ⟨some (.inl .countF), .inl none,
          mkXStk M [] [] xLen acc [] (mkXK1 M ((bitEncode ys).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .outerLoop), .inl none,
        mkXStk M [] [] xLen (List.replicate ys.length true ++ acc) [] (empXM M)⟩ := by
  intro ys; induction ys with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, bitEncode, bitEncode_list_nil,
      mkXK1_at, upd_mkXK1, xOpt, xupd_inr]
    rw [mkXK1_nil]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (xProg M)
        ⟨some (.inl .countF), .inl none,
          mkXStk M [] [] xLen acc [] (mkXK1 M ((bitEncode (b :: t)).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .countF), .inl none,
        mkXStk M [] [] xLen (true :: acc) [] (mkXK1 M ((bitEncode t).map M.outputAlphabet.invFun))⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, bitEncode, bitEncode_list_cons,
        mkXK1_at, upd_mkXK1, xOpt, xupd_inr, xupd_fLen]
    rw [xIter_succ M (t.length + 1) _ _ hst, ih (true :: acc)]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_innerEmit (xLen : List Bool) :
    ∀ (m : ℕ) (tmp out : List Bool),
      xIter M (m + 1)
        ⟨some (.inl .innerEmit), .inl none,
          mkXStk M [] tmp xLen (List.replicate m true) out (empXM M)⟩ =
      some ⟨some (.inl .restoreF), .inl none,
        mkXStk M [] (List.replicate m true ++ tmp) xLen [] (repF m ++ out) (empXM M)⟩ := by
  intro m; induction m with
  | zero =>
    intro tmp out
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, repF, xOpt, xupd_fLen]
  | succ m ih =>
    intro tmp out
    have hst : TM2.step (xProg M)
        ⟨some (.inl .innerEmit), .inl none,
          mkXStk M [] tmp xLen (List.replicate (m + 1) true) out (empXM M)⟩ =
      some ⟨some (.inl .innerEmit), .inl none,
        mkXStk M [] (true :: tmp) xLen (List.replicate m true)
          (true :: false :: false :: out) (empXM M)⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, List.replicate_succ, xOpt,
        xupd_fLen, xupd_tmp, xupd_out]
    rw [xIter_succ M (m + 1) _ _ hst, ih (true :: tmp) (true :: false :: false :: out)]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
      · have hrf : ∀ k, repF k ++ [true, false, false] = repF (k + 1) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [repF, ihk]
        rw [← hrf m, List.append_assoc]; rfl
    · rfl

private lemma run_restoreF (xLen out : List Bool) :
    ∀ (m : ℕ) (acc : List Bool),
      xIter M (m + 1)
        ⟨some (.inl .restoreF), .inl none,
          mkXStk M [] (List.replicate m true) xLen acc out (empXM M)⟩ =
      some ⟨some (.inl .outerLoop), .inl none,
        mkXStk M [] [] xLen (List.replicate m true ++ acc) out (empXM M)⟩ := by
  intro m; induction m with
  | zero =>
    intro acc
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, xOpt, xupd_tmp]
  | succ m ih =>
    intro acc
    have hst : TM2.step (xProg M)
        ⟨some (.inl .restoreF), .inl none,
          mkXStk M [] (List.replicate (m + 1) true) xLen acc out (empXM M)⟩ =
      some ⟨some (.inl .restoreF), .inl none,
        mkXStk M [] (List.replicate m true) xLen (true :: acc) out (empXM M)⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, List.replicate_succ, xOpt, xupd_tmp, xupd_fLen]
    rw [xIter_succ M (m + 1) _ _ hst, ih (true :: acc)]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_xDrainF (out : List Bool) :
    ∀ xs : List Bool,
      xIter M (xs.length + 1)
        ⟨some (.inl .drainF), .inl none, mkXStk M [] [] [] xs out (empXM M)⟩ =
      some (haltList (xTM M) (List.map (Equiv.refl Bool).invFun out)) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine xIter_succ M 0 _ _ ?_
    simp only [TM2.step, xProg, TM2.stepAux, mkXStk, List.head?_nil, List.tail_nil,
      xOpt, Option.isSome_none, cond_false, xupd_fLen]
    congr 1; dsimp only [haltList, xTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
    · simp [mkXStk, empXM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (xProg M)
        ⟨some (.inl .drainF), .inl none, mkXStk M [] [] [] (b :: t) out (empXM M)⟩ =
      some ⟨some (.inl .drainF), .inl none, mkXStk M [] [] [] t out (empXM M)⟩ := by
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, xOpt, xupd_fLen]
    rw [xIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_outerLoop (m : ℕ) :
    ∀ (n : ℕ) (out : List Bool),
      xIter M (n * (2 * m + 3) + 1)
        ⟨some (.inl .outerLoop), .inl none,
          mkXStk M [] [] (List.replicate n true) (List.replicate m true) out (empXM M)⟩ =
      some ⟨some (.inl .drainF), .inl none,
        mkXStk M [] [] [] (List.replicate m true) (repF (n * m) ++ out) (empXM M)⟩ := by
  intro n; induction n with
  | zero =>
    intro out
    simp only [Nat.zero_mul, Nat.zero_add, repF, List.nil_append]
    refine xIter_succ M 0 _ _ ?_
    simp [TM2.step, xProg, TM2.stepAux, mkXStk, xOpt, xupd_xLen]
  | succ n ih =>
    intro out
    have s1 : xIter M 1
        ⟨some (.inl .outerLoop), .inl none,
          mkXStk M [] [] (List.replicate (n + 1) true) (List.replicate m true) out (empXM M)⟩ =
      some ⟨some (.inl .innerEmit), .inl none,
        mkXStk M [] [] (List.replicate n true) (List.replicate m true) out (empXM M)⟩ := by
      refine xIter_succ M 0 _ _ ?_
      simp [TM2.step, xProg, TM2.stepAux, mkXStk, List.replicate_succ, xOpt, xupd_xLen]
    have s2 := run_innerEmit M (List.replicate n true) m [] out
    simp only [List.append_nil] at s2
    have s3 := run_restoreF M (List.replicate n true) (repF m ++ out) m []
    simp only [List.append_nil] at s3
    have s4 := ih (repF m ++ out)
    have hcomb := xIter_trans M (xIter_trans M (xIter_trans M s1 s2) s3) s4
    rw [show 1 + (m + 1) + (m + 1) + (n * (2 * m + 3) + 1) = (n + 1) * (2 * m + 3) + 1 by ring] at hcomb
    rw [hcomb]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
      · rw [← List.append_assoc, ← repF_add, show n * m + m = (n + 1) * m by ring]
    · rfl

private noncomputable def xTimePoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C 10 +
  (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) * (Polynomial.C (maxPush M.tm) * M.time) + M.time

private lemma x_exists_steps (x : List Bool) :
    ∃ t ≤ (xTimePoly M).eval (bitEncode x).length,
      xIter M t (initList (xTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList (xTM M) (List.map (Equiv.refl Bool).invFun
        (bitEncode (List.replicate (x.length * (f x).length) false)))) := by
  set N := (bitEncode x).length
  have hN_eq : N = 3 * x.length := bitEncode_list_len x
  have hInit : initList (xTM M) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some (.inl .copyIn), .inl none, mkXStk M (bitEncode x) [] [] [] [] (empXM M)⟩ := by
    dsimp only [initList, xTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkXStk]
    · simp [mkXStk, empXM]
  have s1 := run_xCopyIn M x [] []
  simp only [List.append_nil] at s1
  have s2 := run_xRevToK0 M (List.replicate x.length true) (bitEncode x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkXK0_nil] at s2
  let hm := M.outputsFun x
  have hMInit : liftXCfg M (List.replicate x.length true)
        (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkXStk M [] [] (List.replicate x.length true) [] []
          (mkXK0 M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftXCfg, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkXStk, mkXK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have hMHalt : liftXCfg M (List.replicate x.length true)
        (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))) =
      ⟨some (.inl .countF), .inl none,
        mkXStk M [] [] (List.replicate x.length true) [] []
          (mkXK1 M ((bitEncode (f x)).map M.outputAlphabet.invFun))⟩ := by
    dsimp only [liftXCfg, haltList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkXStk, mkXK1]; split_ifs with h
      · subst h; rfl
      · rfl
  have s3 : xIter M hm.steps (liftXCfg M (List.replicate x.length true)
        (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x)))) =
      some (liftXCfg M (List.replicate x.length true)
        (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x))))) :=
    run_xM M (List.replicate x.length true) hm.steps _ _ hm.evals_in_steps
  rw [hMInit, hMHalt] at s3
  have s4 := run_countF M (List.replicate x.length true) (f x) []
  simp only [List.append_nil] at s4
  have s5 := run_outerLoop M (f x).length x.length []
  simp only [List.append_nil] at s5
  have s6 := run_xDrainF M (repF (x.length * (f x).length)) (List.replicate (f x).length true)
  simp only [List.length_replicate] at s6
  have cAll := xIter_trans M (xIter_trans M (xIter_trans M s1 s2) (xIter_trans M s3 s4))
    (xIter_trans M s5 s6)
  rw [← hInit] at cAll
  have hOutEq : repF (x.length * (f x).length) =
      bitEncode (List.replicate (x.length * (f x).length) false) :=
    (bitEncode_replicate_false _).symm
  rw [hOutEq] at cAll
  have hF_enc := output_bitEncode_len_le M x
  have hF_len : (bitEncode (f x)).length = 3 * (f x).length := bitEncode_list_len (f x)
  set K := maxPush M.tm * M.time.eval N
  have hm_le : hm.steps ≤ M.time.eval N := hm.steps_le_m
  have hF_le : (f x).length ≤ N + K := by omega
  have hX_le : x.length ≤ N := by omega
  have hLoop_le : x.length * (2 * (f x).length + 3) ≤ N * (2 * (N + K) + 3) :=
    Nat.mul_le_mul hX_le (by omega)
  have hExp : N * (2 * (N + K) + 3) = 2 * N ^ 2 + 2 * N * K + 3 * N := by ring
  rw [hExp] at hLoop_le
  have hPT : (xTimePoly M).eval N =
      2 * N ^ 2 + 9 * N + 10 + (2 * N + 3) * K + M.time.eval N := by
    simp only [xTimePoly, K, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT2 : (2 * N + 3) * K = 2 * N * K + 3 * K := by ring
  refine ⟨_, ?_, cAll⟩
  rw [hPT, hPT2]; omega

private noncomputable def xComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun x => List.replicate (x.length * (f x).length) false) where
  tm := xTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := xTimePoly M
  outputsFun x :=
    { steps := (x_exists_steps M x).choose
      evals_in_steps := (x_exists_steps M x).choose_spec.2
      steps_le_m := (x_exists_steps M x).choose_spec.1 }

end MulXMachine

private lemma isPolyTime_mulX {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (x.length * (f x).length) false) := by
  rcases hf with ⟨M⟩; exact ⟨xComputable M⟩

private lemma isPolyTime_polyLen_deg :
    ∀ (d : ℕ) (p : Polynomial ℕ), p.natDegree ≤ d →
      IsPolyTime (fun x : List Bool => List.replicate (p.eval x.length) false)
  | 0, p, hd => by
    have hp : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have h0 := isPolyTime_replicate_add isPolyTime_constNil (p.coeff 0)
    have heq : (fun x : List Bool => List.replicate (p.eval x.length) false) =
        (fun x : List Bool => List.replicate (p.coeff 0) false ++ []) := by
      funext x; rw [hp]; simp
    rw [heq]; exact h0
  | d + 1, p, hd => by
    have hdiv_deg : p.divX.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have ih := isPolyTime_polyLen_deg d p.divX hdiv_deg
    have hmul := isPolyTime_mulX ih
    have hadd := isPolyTime_replicate_add hmul (p.coeff 0)
    have heq : (fun x : List Bool => List.replicate (p.eval x.length) false) =
        (fun x : List Bool => List.replicate (p.coeff 0) false ++
          List.replicate (x.length * (List.replicate (p.divX.eval x.length) false).length) false) := by
      funext x
      rw [List.length_replicate, ← List.replicate_add]
      congr 1
      have h := congrArg (fun q : Polynomial ℕ => q.eval x.length) (Polynomial.X_mul_divX_add p)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
      omega
    rw [heq]; exact hadd

private lemma isPolyTime_polyLen (p : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (p.eval x.length) false) :=
  isPolyTime_polyLen_deg p.natDegree p (le_refl _)

/- 4. Composition `IsPolyTime g → IsPolyTime L → IsPolyTime (L ∘ g)` -/

private inductive CompLab | revG | revToL deriving DecidableEq
private instance : Fintype CompLab :=
  ⟨⟨[CompLab.revG, CompLab.revToL], by decide⟩, fun x => by cases x <;> simp⟩

section CompMachine

variable {g : List Bool → List Bool} {L : List Bool → Bool}
variable (Mg : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode g)
variable (ML : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L)

local instance : DecidableEq Mg.tm.K := Mg.tm.kDecidableEq
local instance : Fintype Mg.tm.K := Mg.tm.kFin
local instance : Fintype Mg.tm.Λ := Mg.tm.ΛFin
local instance : Fintype Mg.tm.σ := Mg.tm.σFin
local instance : Fintype (Mg.tm.Γ Mg.tm.k₀) := Mg.tm.Γk₀Fin
local instance : DecidableEq ML.tm.K := ML.tm.kDecidableEq
local instance : Fintype ML.tm.K := ML.tm.kFin
local instance : Fintype ML.tm.Λ := ML.tm.ΛFin
local instance : Fintype ML.tm.σ := ML.tm.σFin
local instance : Fintype (ML.tm.Γ ML.tm.k₀) := ML.tm.Γk₀Fin

private abbrev CompK := Unit ⊕ (Mg.tm.K ⊕ ML.tm.K)
private abbrev CompΓ : CompK Mg ML → Type
  | .inl () => Bool
  | .inr (.inl k) => Mg.tm.Γ k
  | .inr (.inr k) => ML.tm.Γ k
private abbrev CompΛ := CompLab ⊕ (Mg.tm.Λ ⊕ ML.tm.Λ)
private abbrev Compσ := Option Bool ⊕ (Mg.tm.σ ⊕ ML.tm.σ)
private abbrev CompStmt := TM2.Stmt (CompΓ Mg ML) (CompΛ Mg ML) (Compσ Mg ML)

private def compOpt : Compσ Mg ML → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftCompG : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ → CompStmt Mg ML
  | .push k g q => .push (.inr (.inl k)) (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mg.tm.initialState) (liftCompG q)
  | .peek k g q => .peek (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mg.tm.initialState o))) (liftCompG q)
  | .pop k g q => .pop (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mg.tm.initialState o))) (liftCompG q)
  | .load g q => .load (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mg.tm.initialState))) (liftCompG q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mg.tm.initialState) (liftCompG q₁) (liftCompG q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mg.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .revG)

private def liftCompL : TM2.Stmt ML.tm.Γ ML.tm.Λ ML.tm.σ → CompStmt Mg ML
  | .push k g q => .push (.inr (.inr k)) (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g ML.tm.initialState) (liftCompL q)
  | .peek k g q => .peek (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g ML.tm.initialState o))) (liftCompL q)
  | .pop k g q => .pop (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g ML.tm.initialState o))) (liftCompL q)
  | .load g q => .load (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g ML.tm.initialState))) (liftCompL q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g ML.tm.initialState) (liftCompL q₁) (liftCompL q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g ML.tm.initialState)))
  | .halt => .load (fun _ => .inr (.inl Mg.tm.initialState)) .halt

private def compProg : CompΛ Mg ML → CompStmt Mg ML
  | .inl .revG =>
    .pop (.inr (.inl Mg.tm.k₁)) (fun _ x => .inl (x.map Mg.outputAlphabet.toFun))
      (.branch (fun s => (compOpt Mg ML s).isSome)
        (.push (.inl ()) (fun s => (compOpt Mg ML s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revG)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToL)))
  | .inl .revToL =>
    .pop (.inl ()) (fun _ x => .inl x)
      (.branch (fun s => (compOpt Mg ML s).isSome)
        (.push (.inr (.inr ML.tm.k₀)) (fun s => ML.inputAlphabet.invFun ((compOpt Mg ML s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToL)))
        (.load (fun _ => .inr (.inr ML.tm.initialState)) (.goto fun _ => .inr (.inr ML.tm.main))))
  | .inr (.inl l) => liftCompG Mg ML (Mg.tm.m l)
  | .inr (.inr l) => liftCompL Mg ML (ML.tm.m l)

private noncomputable abbrev compTM : FinTM2 where
  K := CompK Mg ML
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inr (.inl Mg.tm.k₀)
  k₁ := .inr (.inr ML.tm.k₁)
  Γ := CompΓ Mg ML
  Λ := CompΛ Mg ML
  main := .inr (.inl Mg.tm.main)
  ΛFin := inferInstance
  σ := Compσ Mg ML
  initialState := .inr (.inl Mg.tm.initialState)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := compProg Mg ML

private abbrev CompCfg := TM2.Cfg (CompΓ Mg ML) (CompΛ Mg ML) (Compσ Mg ML)

private def mkCompStk (tmp : List Bool) (sg : ∀ k, List (Mg.tm.Γ k))
    (sl : ∀ k, List (ML.tm.Γ k)) : ∀ k : CompK Mg ML, List (CompΓ Mg ML k)
  | .inl () => tmp
  | .inr (.inl k) => sg k
  | .inr (.inr k) => sl k

private def empG : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) := fun _ => []
private def empL : ∀ k : ML.tm.K, List (ML.tm.Γ k) := fun _ => []

private def mkGK1 (xs : List (Mg.tm.Γ Mg.tm.k₁)) : ∀ k, List (Mg.tm.Γ k) :=
  fun k => if h : k = Mg.tm.k₁ then h ▸ xs else []
private def mkLK0 (xs : List (ML.tm.Γ ML.tm.k₀)) : ∀ k, List (ML.tm.Γ k) :=
  fun k => if h : k = ML.tm.k₀ then h ▸ xs else []

private lemma mkGK1_nil : mkGK1 Mg [] = empG Mg := by
  funext k; dsimp only [mkGK1, empG]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkGK1_at (xs) : mkGK1 Mg xs Mg.tm.k₁ = xs := by simp [mkGK1]
private lemma upd_mkGK1 (xs ys) : Function.update (mkGK1 Mg xs) Mg.tm.k₁ ys = mkGK1 Mg ys := by
  funext k; by_cases h : k = Mg.tm.k₁
  · subst h; simp [Function.update, mkGK1]
  · simp [Function.update, mkGK1, h]

private lemma mkLK0_nil : mkLK0 ML [] = empL ML := by
  funext k; dsimp only [mkLK0, empL]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkLK0_at (xs) : mkLK0 ML xs ML.tm.k₀ = xs := by simp [mkLK0]
private lemma upd_mkLK0 (xs ys) : Function.update (mkLK0 ML xs) ML.tm.k₀ ys = mkLK0 ML ys := by
  funext k; by_cases h : k = ML.tm.k₀
  · subst h; simp [Function.update, mkLK0]
  · simp [Function.update, mkLK0, h]

private lemma cupd_tmp (tmp sg sl v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inl ()) v = mkCompStk Mg ML v sg sl := by
  funext j; rcases j with ⟨⟩ | (k | k) <;> rfl

private lemma cupd_g (tmp sg sl k v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inr (.inl k)) v =
    mkCompStk Mg ML tmp (Function.update sg k v) sl := by
  funext j; rcases j with ⟨⟩ | (j | j)
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkCompStk]
    · simp [Function.update, mkCompStk, h]
  · rfl

private lemma cupd_l (tmp sg sl k v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inr (.inr k)) v =
    mkCompStk Mg ML tmp sg (Function.update sl k v) := by
  funext j; rcases j with ⟨⟩ | (j | j)
  · rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkCompStk]
    · simp [Function.update, mkCompStk, h]

private noncomputable def cIter (n : ℕ) (c : CompCfg Mg ML) : Option (CompCfg Mg ML) :=
  (fun o => Option.bind o (TM2.step (compProg Mg ML)))^[n] (some c)

private lemma cIter_succ (n : ℕ) (c₁ c₂ : CompCfg Mg ML) (h : TM2.step (compProg Mg ML) c₁ = some c₂) :
    cIter Mg ML (n + 1) c₁ = cIter Mg ML n c₂ := by
  dsimp only [cIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma cIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : CompCfg Mg ML}
    (h₁ : cIter Mg ML n₁ c₁ = some c₂) (h₂ : cIter Mg ML n₂ c₂ = some c₃) :
    cIter Mg ML (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [cIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private def liftCompCfgG (c : Mg.tm.Cfg) : CompCfg Mg ML :=
  match c.l with
  | some l => ⟨some (.inr (.inl l)), .inr (.inl c.var), mkCompStk Mg ML [] c.stk (empL ML)⟩
  | none => ⟨some (.inl .revG), .inl none, mkCompStk Mg ML [] c.stk (empL ML)⟩

private def liftCompCfgL (c : ML.tm.Cfg) : CompCfg Mg ML :=
  match c.l with
  | some l => ⟨some (.inr (.inr l)), .inr (.inr c.var), mkCompStk Mg ML [] (empG Mg) c.stk⟩
  | none => ⟨none, .inr (.inl Mg.tm.initialState), mkCompStk Mg ML [] (empG Mg) c.stk⟩

private lemma stepAux_liftCompG (q : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ) :
    ∀ (v : Mg.tm.σ) (S : ∀ k, List (Mg.tm.Γ k)),
      TM2.stepAux (liftCompG Mg ML q) (.inr (.inl v)) (mkCompStk Mg ML [] S (empL ML)) =
      liftCompCfgG Mg ML (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk, cupd_g]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk, cupd_g]; exact ih _ _
  | load g q ih => intro v S; simp only [liftCompG, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftCompG, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma stepAux_liftCompL (q : TM2.Stmt ML.tm.Γ ML.tm.Λ ML.tm.σ) :
    ∀ (v : ML.tm.σ) (S : ∀ k, List (ML.tm.Γ k)),
      TM2.stepAux (liftCompL Mg ML q) (.inr (.inr v)) (mkCompStk Mg ML [] (empG Mg) S) =
      liftCompCfgL Mg ML (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk, cupd_l]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk, cupd_l]; exact ih _ _
  | load g q ih => intro v S; simp only [liftCompL, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftCompL, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_compG :
    ∀ (t : ℕ) (c₁ c₂ : Mg.tm.Cfg),
      (fun o => Option.bind o Mg.tm.step)^[t] (some c₁) = some c₂ →
      cIter Mg ML t (liftCompCfgG Mg ML c₁) = some (liftCompCfgG Mg ML c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o Mg.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : Mg.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (compProg Mg ML) (liftCompCfgG Mg ML ⟨some l, v, S⟩) =
          some (liftCompCfgG Mg ML (TM2.stepAux (Mg.tm.m l) v S)) := by
        simp only [liftCompCfgG, TM2.step, compProg]
        exact congrArg some (stepAux_liftCompG Mg ML (Mg.tm.m l) v S)
      rw [cIter_succ Mg ML t _ _ hst]; exact ih _ c₂ h

private lemma run_compL :
    ∀ (t : ℕ) (c₁ c₂ : ML.tm.Cfg),
      (fun o => Option.bind o ML.tm.step)^[t] (some c₁) = some c₂ →
      cIter Mg ML t (liftCompCfgL Mg ML c₁) = some (liftCompCfgL Mg ML c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o ML.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : ML.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (compProg Mg ML) (liftCompCfgL Mg ML ⟨some l, v, S⟩) =
          some (liftCompCfgL Mg ML (TM2.stepAux (ML.tm.m l) v S)) := by
        simp only [liftCompCfgL, TM2.step, compProg]
        exact congrArg some (stepAux_liftCompL Mg ML (ML.tm.m l) v S)
      rw [cIter_succ Mg ML t _ _ hst]; exact ih _ c₂ h

private lemma run_compRevG :
    ∀ (xs acc : List Bool),
      cIter Mg ML (xs.length + 1)
        ⟨some (.inl .revG), .inl none,
          mkCompStk Mg ML acc (mkGK1 Mg (xs.map Mg.outputAlphabet.invFun)) (empL ML)⟩ =
      some ⟨some (.inl .revToL), .inl none,
        mkCompStk Mg ML (xs.reverse ++ acc) (empG Mg) (empL ML)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cIter_succ Mg ML 0 _ _ ?_
    simp [TM2.step, compProg, TM2.stepAux, mkCompStk, mkGK1_at, upd_mkGK1,
      compOpt, cupd_g]
    rw [mkGK1_nil]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (compProg Mg ML)
        ⟨some (.inl .revG), .inl none,
          mkCompStk Mg ML acc (mkGK1 Mg ((b :: t).map Mg.outputAlphabet.invFun)) (empL ML)⟩ =
      some ⟨some (.inl .revG), .inl none,
        mkCompStk Mg ML (b :: acc) (mkGK1 Mg (t.map Mg.outputAlphabet.invFun)) (empL ML)⟩ := by
      simp [TM2.step, compProg, TM2.stepAux, mkCompStk, mkGK1_at, upd_mkGK1,
        compOpt, cupd_g, cupd_tmp]
    rw [cIter_succ Mg ML (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_compRevToL :
    ∀ (xs acc : List Bool),
      cIter Mg ML (xs.length + 1)
        ⟨some (.inl .revToL), .inl none,
          mkCompStk Mg ML xs (empG Mg) (mkLK0 ML (acc.map ML.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr (.inr ML.tm.main)), .inr (.inr ML.tm.initialState),
        mkCompStk Mg ML [] (empG Mg) (mkLK0 ML ((xs.reverse ++ acc).map ML.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cIter_succ Mg ML 0 _ _ ?_
    simp [TM2.step, compProg, TM2.stepAux, mkCompStk, compOpt, cupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (compProg Mg ML)
        ⟨some (.inl .revToL), .inl none,
          mkCompStk Mg ML (b :: t) (empG Mg) (mkLK0 ML (acc.map ML.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToL), .inl none,
        mkCompStk Mg ML t (empG Mg) (mkLK0 ML ((b :: acc).map ML.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, compProg, TM2.stepAux, mkCompStk, compOpt, cupd_tmp, cupd_l,
        mkLK0_at, upd_mkLK0]
    rw [cIter_succ Mg ML (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private noncomputable def compTimePoly : Polynomial ℕ :=
  let q := Polynomial.X + Polynomial.C (maxPush Mg.tm) * Mg.time
  Mg.time + Polynomial.C 2 * q + Polynomial.C 4 + ML.time.comp q

private lemma comp_exists_steps (u : List Bool) :
    ∃ t ≤ (compTimePoly Mg ML).eval (bitEncode u).length,
      cIter Mg ML t (initList (compTM Mg ML) (List.map Mg.inputAlphabet.invFun (bitEncode u))) =
      some (haltList (compTM Mg ML) (List.map ML.outputAlphabet.invFun [L (g u)])) := by
  set N := (bitEncode u).length
  let hmg := Mg.outputsFun u
  let hml := ML.outputsFun (g u)
  have hInit : initList (compTM Mg ML) (List.map Mg.inputAlphabet.invFun (bitEncode u)) =
      liftCompCfgG Mg ML (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u))) := by
    dsimp only [initList, compTM, liftCompCfgG]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · dsimp only [mkCompStk]
      by_cases hj : j = Mg.tm.k₀
      · subst hj; simp
      · simp [hj]
    · rfl
  have hGHalt : liftCompCfgG Mg ML (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u)))) =
      ⟨some (.inl .revG), .inl none,
        mkCompStk Mg ML [] (mkGK1 Mg ((bitEncode (g u)).map Mg.outputAlphabet.invFun)) (empL ML)⟩ := by
    dsimp only [liftCompCfgG, haltList]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · dsimp only [mkCompStk, mkGK1]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
  have hLInit : liftCompCfgL Mg ML (initList ML.tm (List.map ML.inputAlphabet.invFun (bitEncode (g u)))) =
      ⟨some (.inr (.inr ML.tm.main)), .inr (.inr ML.tm.initialState),
        mkCompStk Mg ML [] (empG Mg) (mkLK0 ML ((bitEncode (g u)).map ML.inputAlphabet.invFun))⟩ := by
    dsimp only [liftCompCfgL, initList]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · rfl
    · dsimp only [mkCompStk, mkLK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have hLHalt : liftCompCfgL Mg ML (haltList ML.tm (List.map ML.outputAlphabet.invFun [L (g u)])) =
      haltList (compTM Mg ML) (List.map ML.outputAlphabet.invFun [L (g u)]) := by
    dsimp only [liftCompCfgL, haltList, compTM]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · rfl
    · dsimp only [mkCompStk]
      by_cases hj : j = ML.tm.k₁
      · subst hj; simp
      · simp [hj]
  have s1 : cIter Mg ML hmg.steps
        (liftCompCfgG Mg ML (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u)))) =
      some (liftCompCfgG Mg ML (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u))))) :=
    run_compG Mg ML hmg.steps _ _ hmg.evals_in_steps
  rw [← hInit, hGHalt] at s1
  have s2 := run_compRevG Mg ML (bitEncode (g u)) []
  simp only [List.append_nil] at s2
  have s3 := run_compRevToL Mg ML (bitEncode (g u)).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkLK0_nil] at s3
  have s4 : cIter Mg ML hml.steps
        (liftCompCfgL Mg ML (initList ML.tm (List.map ML.inputAlphabet.invFun (bitEncode (g u))))) =
      some (liftCompCfgL Mg ML (haltList ML.tm (List.map ML.outputAlphabet.invFun [L (g u)]))) :=
    run_compL Mg ML hml.steps _ _ hml.evals_in_steps
  rw [hLInit, hLHalt] at s4
  have cAll := cIter_trans Mg ML (cIter_trans Mg ML (cIter_trans Mg ML s1 s2) s3) s4
  have hG_le : (bitEncode (g u)).length ≤ N + maxPush Mg.tm * Mg.time.eval N :=
    output_bitEncode_len_le Mg u
  have hmg_le : hmg.steps ≤ Mg.time.eval N := hmg.steps_le_m
  have hml_le : hml.steps ≤ ML.time.eval (N + maxPush Mg.tm * Mg.time.eval N) :=
    hml.steps_le_m.trans (poly_eval_mono ML.time hG_le)
  have hPT : (compTimePoly Mg ML).eval N =
      Mg.time.eval N + 2 * (N + maxPush Mg.tm * Mg.time.eval N) + 4 +
      ML.time.eval (N + maxPush Mg.tm * Mg.time.eval N) := by
    simp only [compTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def compComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode (fun u => L (g u)) where
  tm := compTM Mg ML
  inputAlphabet := Mg.inputAlphabet
  outputAlphabet := ML.outputAlphabet
  time := compTimePoly Mg ML
  outputsFun u :=
    { steps := (comp_exists_steps Mg ML u).choose
      evals_in_steps := (comp_exists_steps Mg ML u).choose_spec.2
      steps_le_m := (comp_exists_steps Mg ML u).choose_spec.1 }

end CompMachine

private lemma isPolyTime_comp {g : List Bool → List Bool} {L : List Bool → Bool}
    (hg : IsPolyTime g) (hL : IsPolyTime L) : IsPolyTime (fun u => L (g u)) := by
  rcases hg with ⟨Mg⟩; rcases hL with ⟨ML⟩; exact ⟨compComputable Mg ML⟩

/- 5. Guarded choice `IsPolyTime pred → IsPolyTime Q → IsPolyTime (fun u => if pred u then Q u else pol)` -/

private inductive IteLoc | inp | uSav | tmp | out deriving DecidableEq
private instance : Fintype IteLoc :=
  ⟨⟨[IteLoc.inp, IteLoc.uSav, IteLoc.tmp, IteLoc.out], by decide⟩,
    fun x => by cases x <;> simp⟩

private inductive IteLab
  | copyIn | revToP | checkP | drainU | revToQ | readQ
  deriving DecidableEq
private instance : Fintype IteLab :=
  ⟨⟨[IteLab.copyIn, IteLab.revToP, IteLab.checkP, IteLab.drainU, IteLab.revToQ, IteLab.readQ],
    by decide⟩, fun x => by cases x <;> simp⟩

section IteMachine

variable {pred Q : List Bool → Bool}
variable (Mp : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode pred)
variable (MQ : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode Q)
variable (pol : Bool)

local instance : DecidableEq Mp.tm.K := Mp.tm.kDecidableEq
local instance : Fintype Mp.tm.K := Mp.tm.kFin
local instance : Fintype Mp.tm.Λ := Mp.tm.ΛFin
local instance : Fintype Mp.tm.σ := Mp.tm.σFin
local instance : Fintype (Mp.tm.Γ Mp.tm.k₀) := Mp.tm.Γk₀Fin
local instance : DecidableEq MQ.tm.K := MQ.tm.kDecidableEq
local instance : Fintype MQ.tm.K := MQ.tm.kFin
local instance : Fintype MQ.tm.Λ := MQ.tm.ΛFin
local instance : Fintype MQ.tm.σ := MQ.tm.σFin
local instance : Fintype (MQ.tm.Γ MQ.tm.k₀) := MQ.tm.Γk₀Fin

private abbrev IteK := IteLoc ⊕ (Mp.tm.K ⊕ MQ.tm.K)
private abbrev IteΓ : IteK Mp MQ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Mp.tm.Γ k
  | .inr (.inr k) => MQ.tm.Γ k
private abbrev IteΛ := IteLab ⊕ (Mp.tm.Λ ⊕ MQ.tm.Λ)
private abbrev Iteσ := Option Bool ⊕ (Mp.tm.σ ⊕ MQ.tm.σ)
private abbrev IteStmt := TM2.Stmt (IteΓ Mp MQ) (IteΛ Mp MQ) (Iteσ Mp MQ)

private def iteOpt : Iteσ Mp MQ → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftIteP : TM2.Stmt Mp.tm.Γ Mp.tm.Λ Mp.tm.σ → IteStmt Mp MQ
  | .push k g q => .push (.inr (.inl k)) (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mp.tm.initialState) (liftIteP q)
  | .peek k g q => .peek (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mp.tm.initialState o))) (liftIteP q)
  | .pop k g q => .pop (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mp.tm.initialState o))) (liftIteP q)
  | .load g q => .load (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mp.tm.initialState))) (liftIteP q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mp.tm.initialState) (liftIteP q₁) (liftIteP q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mp.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .checkP)

private def liftIteQ : TM2.Stmt MQ.tm.Γ MQ.tm.Λ MQ.tm.σ → IteStmt Mp MQ
  | .push k g q => .push (.inr (.inr k)) (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g MQ.tm.initialState) (liftIteQ q)
  | .peek k g q => .peek (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g MQ.tm.initialState o))) (liftIteQ q)
  | .pop k g q => .pop (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g MQ.tm.initialState o))) (liftIteQ q)
  | .load g q => .load (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g MQ.tm.initialState))) (liftIteQ q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g MQ.tm.initialState) (liftIteQ q₁) (liftIteQ q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g MQ.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .readQ)

private def iteProg : IteΛ Mp MQ → IteStmt Mp MQ
  | .inl .copyIn =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (iteOpt Mp MQ s).isSome)
        (.push (.inl .uSav) (fun s => (iteOpt Mp MQ s).getD false)
          (.push (.inl .tmp) (fun s => (iteOpt Mp MQ s).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .copyIn))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToP)))
  | .inl .revToP =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (iteOpt Mp MQ s).isSome)
        (.push (.inr (.inl Mp.tm.k₀)) (fun s => Mp.inputAlphabet.invFun ((iteOpt Mp MQ s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToP)))
        (.load (fun _ => .inr (.inl Mp.tm.initialState)) (.goto fun _ => .inr (.inl Mp.tm.main))))
  | .inl .checkP =>
    .pop (.inr (.inl Mp.tm.k₁)) (fun _ x => .inl (x.map Mp.outputAlphabet.toFun))
      (.branch (fun s => (iteOpt Mp MQ s).getD false)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToQ))
        (.push (.inl .out) (fun _ => pol)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))))
  | .inl .drainU =>
    .pop (.inl .uSav) (fun _ x => .inl x)
      (.branch (fun s => (iteOpt Mp MQ s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))
        (.load (fun _ => .inl none) .halt))
  | .inl .revToQ =>
    .pop (.inl .uSav) (fun _ x => .inl x)
      (.branch (fun s => (iteOpt Mp MQ s).isSome)
        (.push (.inr (.inr MQ.tm.k₀)) (fun s => MQ.inputAlphabet.invFun ((iteOpt Mp MQ s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToQ)))
        (.load (fun _ => .inr (.inr MQ.tm.initialState)) (.goto fun _ => .inr (.inr MQ.tm.main))))
  | .inl .readQ =>
    .pop (.inr (.inr MQ.tm.k₁)) (fun _ x => .inl (x.map MQ.outputAlphabet.toFun))
      (.push (.inl .out) (fun s => (iteOpt Mp MQ s).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr (.inl l) => liftIteP Mp MQ (Mp.tm.m l)
  | .inr (.inr l) => liftIteQ Mp MQ (MQ.tm.m l)

private noncomputable abbrev iteTM : FinTM2 where
  K := IteK Mp MQ
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := IteΓ Mp MQ
  Λ := IteΛ Mp MQ
  main := .inl .copyIn
  ΛFin := inferInstance
  σ := Iteσ Mp MQ
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := iteProg Mp MQ pol

private abbrev IteCfg := TM2.Cfg (IteΓ Mp MQ) (IteΛ Mp MQ) (Iteσ Mp MQ)

private def mkIteStk (inp uSav tmp out : List Bool)
    (sp : ∀ k, List (Mp.tm.Γ k)) (sq : ∀ k, List (MQ.tm.Γ k)) :
    ∀ k : IteK Mp MQ, List (IteΓ Mp MQ k)
  | .inl .inp => inp
  | .inl .uSav => uSav
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr (.inl k) => sp k
  | .inr (.inr k) => sq k

private def empP : ∀ k : Mp.tm.K, List (Mp.tm.Γ k) := fun _ => []
private def empQ : ∀ k : MQ.tm.K, List (MQ.tm.Γ k) := fun _ => []

private def mkPK0 (xs : List (Mp.tm.Γ Mp.tm.k₀)) : ∀ k, List (Mp.tm.Γ k) :=
  fun k => if h : k = Mp.tm.k₀ then h ▸ xs else []
private def mkPK1 (xs : List (Mp.tm.Γ Mp.tm.k₁)) : ∀ k, List (Mp.tm.Γ k) :=
  fun k => if h : k = Mp.tm.k₁ then h ▸ xs else []
private def mkQK0 (xs : List (MQ.tm.Γ MQ.tm.k₀)) : ∀ k, List (MQ.tm.Γ k) :=
  fun k => if h : k = MQ.tm.k₀ then h ▸ xs else []
private def mkQK1 (xs : List (MQ.tm.Γ MQ.tm.k₁)) : ∀ k, List (MQ.tm.Γ k) :=
  fun k => if h : k = MQ.tm.k₁ then h ▸ xs else []

private lemma mkPK0_nil : mkPK0 Mp [] = empP Mp := by
  funext k; dsimp only [mkPK0, empP]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkPK0_at (xs) : mkPK0 Mp xs Mp.tm.k₀ = xs := by simp [mkPK0]
private lemma upd_mkPK0 (xs ys) : Function.update (mkPK0 Mp xs) Mp.tm.k₀ ys = mkPK0 Mp ys := by
  funext k; by_cases h : k = Mp.tm.k₀
  · subst h; simp [Function.update, mkPK0]
  · simp [Function.update, mkPK0, h]
private lemma mkPK1_at (xs) : mkPK1 Mp xs Mp.tm.k₁ = xs := by simp [mkPK1]
private lemma upd_mkPK1_nil (xs) : Function.update (mkPK1 Mp xs) Mp.tm.k₁ [] = empP Mp := by
  funext k; by_cases h : k = Mp.tm.k₁
  · subst h; simp [Function.update, empP]
  · simp [Function.update, mkPK1, empP, h]

private lemma mkQK0_nil : mkQK0 MQ [] = empQ MQ := by
  funext k; dsimp only [mkQK0, empQ]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkQK0_at (xs) : mkQK0 MQ xs MQ.tm.k₀ = xs := by simp [mkQK0]
private lemma upd_mkQK0 (xs ys) : Function.update (mkQK0 MQ xs) MQ.tm.k₀ ys = mkQK0 MQ ys := by
  funext k; by_cases h : k = MQ.tm.k₀
  · subst h; simp [Function.update, mkQK0]
  · simp [Function.update, mkQK0, h]
private lemma mkQK1_at (xs) : mkQK1 MQ xs MQ.tm.k₁ = xs := by simp [mkQK1]
private lemma upd_mkQK1_nil (xs) : Function.update (mkQK1 MQ xs) MQ.tm.k₁ [] = empQ MQ := by
  funext k; by_cases h : k = MQ.tm.k₁
  · subst h; simp [Function.update, empQ]
  · simp [Function.update, mkQK1, empQ, h]

private lemma iupd_inp (inp uSav tmp out sp sq v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inl .inp) v =
    mkIteStk Mp MQ v uSav tmp out sp sq := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl

private lemma iupd_uSav (inp uSav tmp out sp sq v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inl .uSav) v =
    mkIteStk Mp MQ inp v tmp out sp sq := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl

private lemma iupd_tmp (inp uSav tmp out sp sq v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inl .tmp) v =
    mkIteStk Mp MQ inp uSav v out sp sq := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl

private lemma iupd_out (inp uSav tmp out sp sq v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inl .out) v =
    mkIteStk Mp MQ inp uSav tmp v sp sq := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl

private lemma iupd_p (inp uSav tmp out sp sq k v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inr (.inl k)) v =
    mkIteStk Mp MQ inp uSav tmp out (Function.update sp k v) sq := by
  funext j; rcases j with j | (j | j)
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkIteStk]
    · simp [Function.update, mkIteStk, h]
  · rfl

private lemma iupd_q (inp uSav tmp out sp sq k v) :
    Function.update (mkIteStk Mp MQ inp uSav tmp out sp sq) (.inr (.inr k)) v =
    mkIteStk Mp MQ inp uSav tmp out sp (Function.update sq k v) := by
  funext j; rcases j with j | (j | j)
  · cases j <;> rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkIteStk]
    · simp [Function.update, mkIteStk, h]

private noncomputable def iteIter (n : ℕ) (c : IteCfg Mp MQ) : Option (IteCfg Mp MQ) :=
  (fun o => Option.bind o (TM2.step (iteProg Mp MQ pol)))^[n] (some c)

private lemma iteIter_succ (n : ℕ) (c₁ c₂ : IteCfg Mp MQ)
    (h : TM2.step (iteProg Mp MQ pol) c₁ = some c₂) :
    iteIter Mp MQ pol (n + 1) c₁ = iteIter Mp MQ pol n c₂ := by
  dsimp only [iteIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma iteIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : IteCfg Mp MQ}
    (h₁ : iteIter Mp MQ pol n₁ c₁ = some c₂) (h₂ : iteIter Mp MQ pol n₂ c₂ = some c₃) :
    iteIter Mp MQ pol (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [iteIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_iteCopyIn :
    ∀ (xs a1 a2 : List Bool),
      iteIter Mp MQ pol (xs.length + 1)
        ⟨some (.inl .copyIn), .inl none, mkIteStk Mp MQ xs a1 a2 [] (empP Mp) (empQ MQ)⟩ =
      some ⟨some (.inl .revToP), .inl none,
        mkIteStk Mp MQ [] (xs.reverse ++ a1) (xs.reverse ++ a2) [] (empP Mp) (empQ MQ)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro a1 a2
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iteIter_succ Mp MQ pol 0 _ _ ?_
    simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_inp]
  | cons b t ih =>
    intro a1 a2; rw [List.length_cons]
    have hst : TM2.step (iteProg Mp MQ pol)
        ⟨some (.inl .copyIn), .inl none, mkIteStk Mp MQ (b :: t) a1 a2 [] (empP Mp) (empQ MQ)⟩ =
      some ⟨some (.inl .copyIn), .inl none,
        mkIteStk Mp MQ t (b :: a1) (b :: a2) [] (empP Mp) (empQ MQ)⟩ := by
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_inp, iupd_uSav, iupd_tmp]
    rw [iteIter_succ Mp MQ pol (t.length + 1) _ _ hst, ih (b :: a1) (b :: a2)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_iteRevToP (uSav : List Bool) :
    ∀ (xs acc : List Bool),
      iteIter Mp MQ pol (xs.length + 1)
        ⟨some (.inl .revToP), .inl none,
          mkIteStk Mp MQ [] uSav xs [] (mkPK0 Mp (acc.map Mp.inputAlphabet.invFun)) (empQ MQ)⟩ =
      some ⟨some (.inr (.inl Mp.tm.main)), .inr (.inl Mp.tm.initialState),
        mkIteStk Mp MQ [] uSav [] []
          (mkPK0 Mp ((xs.reverse ++ acc).map Mp.inputAlphabet.invFun)) (empQ MQ)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iteIter_succ Mp MQ pol 0 _ _ ?_
    simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (iteProg Mp MQ pol)
        ⟨some (.inl .revToP), .inl none,
          mkIteStk Mp MQ [] uSav (b :: t) [] (mkPK0 Mp (acc.map Mp.inputAlphabet.invFun)) (empQ MQ)⟩ =
      some ⟨some (.inl .revToP), .inl none,
        mkIteStk Mp MQ [] uSav t [] (mkPK0 Mp ((b :: acc).map Mp.inputAlphabet.invFun)) (empQ MQ)⟩ := by
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_tmp, iupd_p, mkPK0_at, upd_mkPK0]
    rw [iteIter_succ Mp MQ pol (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftIteCfgP (uSav : List Bool) (c : Mp.tm.Cfg) : IteCfg Mp MQ :=
  match c.l with
  | some l => ⟨some (.inr (.inl l)), .inr (.inl c.var), mkIteStk Mp MQ [] uSav [] [] c.stk (empQ MQ)⟩
  | none => ⟨some (.inl .checkP), .inl none, mkIteStk Mp MQ [] uSav [] [] c.stk (empQ MQ)⟩

private def liftIteCfgQ (c : MQ.tm.Cfg) : IteCfg Mp MQ :=
  match c.l with
  | some l => ⟨some (.inr (.inr l)), .inr (.inr c.var), mkIteStk Mp MQ [] [] [] [] (empP Mp) c.stk⟩
  | none => ⟨some (.inl .readQ), .inl none, mkIteStk Mp MQ [] [] [] [] (empP Mp) c.stk⟩

private lemma stepAux_liftIteP (uSav : List Bool) (q : TM2.Stmt Mp.tm.Γ Mp.tm.Λ Mp.tm.σ) :
    ∀ (v : Mp.tm.σ) (S : ∀ k, List (Mp.tm.Γ k)),
      TM2.stepAux (liftIteP Mp MQ q) (.inr (.inl v)) (mkIteStk Mp MQ [] uSav [] [] S (empQ MQ)) =
      liftIteCfgP Mp MQ uSav (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftIteP, TM2.stepAux, mkIteStk, iupd_p]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftIteP, TM2.stepAux, mkIteStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftIteP, TM2.stepAux, mkIteStk, iupd_p]; exact ih _ _
  | load g q ih => intro v S; simp only [liftIteP, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftIteP, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma stepAux_liftIteQ (q : TM2.Stmt MQ.tm.Γ MQ.tm.Λ MQ.tm.σ) :
    ∀ (v : MQ.tm.σ) (S : ∀ k, List (MQ.tm.Γ k)),
      TM2.stepAux (liftIteQ Mp MQ q) (.inr (.inr v)) (mkIteStk Mp MQ [] [] [] [] (empP Mp) S) =
      liftIteCfgQ Mp MQ (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftIteQ, TM2.stepAux, mkIteStk, iupd_q]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftIteQ, TM2.stepAux, mkIteStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftIteQ, TM2.stepAux, mkIteStk, iupd_q]; exact ih _ _
  | load g q ih => intro v S; simp only [liftIteQ, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftIteQ, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_iteP (uSav : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : Mp.tm.Cfg),
      (fun o => Option.bind o Mp.tm.step)^[t] (some c₁) = some c₂ →
      iteIter Mp MQ pol t (liftIteCfgP Mp MQ uSav c₁) = some (liftIteCfgP Mp MQ uSav c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o Mp.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : Mp.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (iteProg Mp MQ pol) (liftIteCfgP Mp MQ uSav ⟨some l, v, S⟩) =
          some (liftIteCfgP Mp MQ uSav (TM2.stepAux (Mp.tm.m l) v S)) := by
        simp only [liftIteCfgP, TM2.step, iteProg]
        exact congrArg some (stepAux_liftIteP Mp MQ uSav (Mp.tm.m l) v S)
      rw [iteIter_succ Mp MQ pol t _ _ hst]; exact ih _ c₂ h

private lemma run_iteQ :
    ∀ (t : ℕ) (c₁ c₂ : MQ.tm.Cfg),
      (fun o => Option.bind o MQ.tm.step)^[t] (some c₁) = some c₂ →
      iteIter Mp MQ pol t (liftIteCfgQ Mp MQ c₁) = some (liftIteCfgQ Mp MQ c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o MQ.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : MQ.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (iteProg Mp MQ pol) (liftIteCfgQ Mp MQ ⟨some l, v, S⟩) =
          some (liftIteCfgQ Mp MQ (TM2.stepAux (MQ.tm.m l) v S)) := by
        simp only [liftIteCfgQ, TM2.step, iteProg]
        exact congrArg some (stepAux_liftIteQ Mp MQ (MQ.tm.m l) v S)
      rw [iteIter_succ Mp MQ pol t _ _ hst]; exact ih _ c₂ h

private lemma run_iteDrainU :
    ∀ xs : List Bool,
      iteIter Mp MQ pol (xs.length + 1)
        ⟨some (.inl .drainU), .inl none, mkIteStk Mp MQ [] xs [] [pol] (empP Mp) (empQ MQ)⟩ =
      some (haltList (iteTM Mp MQ pol) (List.map (Equiv.refl Bool).invFun [pol])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iteIter_succ Mp MQ pol 0 _ _ ?_
    simp only [TM2.step, iteProg, TM2.stepAux, mkIteStk, List.head?_nil, List.tail_nil,
      iteOpt, Option.isSome_none, cond_false, iupd_uSav]
    congr 1; dsimp only [haltList, iteTM]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkIteStk]
    · simp [mkIteStk, empP]
    · simp [mkIteStk, empQ]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (iteProg Mp MQ pol)
        ⟨some (.inl .drainU), .inl none, mkIteStk Mp MQ [] (b :: t) [] [pol] (empP Mp) (empQ MQ)⟩ =
      some ⟨some (.inl .drainU), .inl none, mkIteStk Mp MQ [] t [] [pol] (empP Mp) (empQ MQ)⟩ := by
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_uSav]
    rw [iteIter_succ Mp MQ pol (t.length + 1) _ _ hst]; exact ih

private lemma run_iteRevToQ :
    ∀ (xs acc : List Bool),
      iteIter Mp MQ pol (xs.length + 1)
        ⟨some (.inl .revToQ), .inl none,
          mkIteStk Mp MQ [] xs [] [] (empP Mp) (mkQK0 MQ (acc.map MQ.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr (.inr MQ.tm.main)), .inr (.inr MQ.tm.initialState),
        mkIteStk Mp MQ [] [] [] [] (empP Mp)
          (mkQK0 MQ ((xs.reverse ++ acc).map MQ.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iteIter_succ Mp MQ pol 0 _ _ ?_
    simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_uSav]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (iteProg Mp MQ pol)
        ⟨some (.inl .revToQ), .inl none,
          mkIteStk Mp MQ [] (b :: t) [] [] (empP Mp) (mkQK0 MQ (acc.map MQ.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToQ), .inl none,
        mkIteStk Mp MQ [] t [] [] (empP Mp) (mkQK0 MQ ((b :: acc).map MQ.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, iteOpt, iupd_uSav, iupd_q, mkQK0_at, upd_mkQK0]
    rw [iteIter_succ Mp MQ pol (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma step_iteReadQ (b : Bool) :
    iteIter Mp MQ pol 1
      ⟨some (.inl .readQ), .inl none,
        mkIteStk Mp MQ [] [] [] [] (empP Mp) (mkQK1 MQ [MQ.outputAlphabet.invFun b])⟩ =
    some (haltList (iteTM Mp MQ pol) (List.map (Equiv.refl Bool).invFun [b])) := by
  refine iteIter_succ Mp MQ pol 0 _ _ ?_
  simp only [TM2.step, iteProg, TM2.stepAux, mkIteStk, mkQK1_at, List.head?_cons, List.tail_cons,
    Option.map_some, iteOpt, Option.getD_some, iupd_q, upd_mkQK1_nil, iupd_out]
  congr 1; dsimp only [haltList, iteTM]; congr 1; funext j; rcases j with j | (j | j)
  · cases j <;> simp [mkIteStk]
  · simp [mkIteStk, empP]
  · simp [mkIteStk, empQ]

private noncomputable def iteTimePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 10 + Mp.time + MQ.time

private lemma ite_exists_steps (u : List Bool) :
    ∃ t ≤ (iteTimePoly Mp MQ).eval (bitEncode u).length,
      iteIter Mp MQ pol t (initList (iteTM Mp MQ pol) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
      some (haltList (iteTM Mp MQ pol) (List.map (Equiv.refl Bool).invFun
        [if pred u then Q u else pol])) := by
  set N := (bitEncode u).length
  have hInit : initList (iteTM Mp MQ pol) (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
      ⟨some (.inl .copyIn), .inl none, mkIteStk Mp MQ (bitEncode u) [] [] [] (empP Mp) (empQ MQ)⟩ := by
    dsimp only [initList, iteTM]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkIteStk]
    · simp [mkIteStk, empP]
    · simp [mkIteStk, empQ]
  have s1 := run_iteCopyIn Mp MQ pol (bitEncode u) [] []
  simp only [List.append_nil] at s1
  have s2 := run_iteRevToP Mp MQ pol (bitEncode u).reverse (bitEncode u).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkPK0_nil] at s2
  let hmp := Mp.outputsFun u
  have hPInit : liftIteCfgP Mp MQ (bitEncode u).reverse
        (initList Mp.tm (List.map Mp.inputAlphabet.invFun (bitEncode u))) =
      ⟨some (.inr (.inl Mp.tm.main)), .inr (.inl Mp.tm.initialState),
        mkIteStk Mp MQ [] (bitEncode u).reverse [] []
          (mkPK0 Mp ((bitEncode u).map Mp.inputAlphabet.invFun)) (empQ MQ)⟩ := by
    dsimp only [liftIteCfgP, initList]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> rfl
    · dsimp only [mkIteStk, mkPK0]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
  have hPHalt : liftIteCfgP Mp MQ (bitEncode u).reverse
        (haltList Mp.tm (List.map Mp.outputAlphabet.invFun [pred u])) =
      ⟨some (.inl .checkP), .inl none,
        mkIteStk Mp MQ [] (bitEncode u).reverse [] []
          (mkPK1 Mp [Mp.outputAlphabet.invFun (pred u)]) (empQ MQ)⟩ := by
    dsimp only [liftIteCfgP, haltList]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> rfl
    · dsimp only [mkIteStk, mkPK1]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
  have s3 : iteIter Mp MQ pol hmp.steps
        (liftIteCfgP Mp MQ (bitEncode u).reverse
          (initList Mp.tm (List.map Mp.inputAlphabet.invFun (bitEncode u)))) =
      some (liftIteCfgP Mp MQ (bitEncode u).reverse
        (haltList Mp.tm (List.map Mp.outputAlphabet.invFun [pred u]))) :=
    run_iteP Mp MQ pol (bitEncode u).reverse hmp.steps _ _ hmp.evals_in_steps
  rw [hPInit, hPHalt] at s3
  have s13 := iteIter_trans Mp MQ pol (iteIter_trans Mp MQ pol s1 s2) s3
  have hPT : (iteTimePoly Mp MQ).eval N = 4 * N + 10 + Mp.time.eval N + MQ.time.eval N := by
    simp only [iteTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have hmp_le : hmp.steps ≤ Mp.time.eval N := hmp.steps_le_m
  cases hpred : pred u with
  | false =>
    have s4 : iteIter Mp MQ pol 1
        ⟨some (.inl .checkP), .inl none,
          mkIteStk Mp MQ [] (bitEncode u).reverse [] []
            (mkPK1 Mp [Mp.outputAlphabet.invFun false]) (empQ MQ)⟩ =
      some ⟨some (.inl .drainU), .inl none,
        mkIteStk Mp MQ [] (bitEncode u).reverse [] [pol] (empP Mp) (empQ MQ)⟩ := by
      refine iteIter_succ Mp MQ pol 0 _ _ ?_
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, mkPK1_at, upd_mkPK1_nil,
        iteOpt, iupd_p, iupd_out]
    rw [← hpred] at s4
    have s5 := run_iteDrainU Mp MQ pol (bitEncode u).reverse
    simp only [List.length_reverse] at s5
    have cAll := iteIter_trans Mp MQ pol s13 (iteIter_trans Mp MQ pol s4 s5)
    rw [← hInit] at cAll
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, by rw [hPT]; omega, cAll⟩
  | true =>
    have s4 : iteIter Mp MQ pol 1
        ⟨some (.inl .checkP), .inl none,
          mkIteStk Mp MQ [] (bitEncode u).reverse [] []
            (mkPK1 Mp [Mp.outputAlphabet.invFun true]) (empQ MQ)⟩ =
      some ⟨some (.inl .revToQ), .inl none,
        mkIteStk Mp MQ [] (bitEncode u).reverse [] [] (empP Mp) (empQ MQ)⟩ := by
      refine iteIter_succ Mp MQ pol 0 _ _ ?_
      simp [TM2.step, iteProg, TM2.stepAux, mkIteStk, mkPK1_at, upd_mkPK1_nil, iteOpt, iupd_p]
    rw [← hpred] at s4
    have s5 := run_iteRevToQ Mp MQ pol (bitEncode u).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
      mkQK0_nil] at s5
    let hmq := MQ.outputsFun u
    have hQInit : liftIteCfgQ Mp MQ (initList MQ.tm (List.map MQ.inputAlphabet.invFun (bitEncode u))) =
        ⟨some (.inr (.inr MQ.tm.main)), .inr (.inr MQ.tm.initialState),
          mkIteStk Mp MQ [] [] [] [] (empP Mp)
            (mkQK0 MQ ((bitEncode u).map MQ.inputAlphabet.invFun))⟩ := by
      dsimp only [liftIteCfgQ, initList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · rfl
      · dsimp only [mkIteStk, mkQK0]; split_ifs with h
        · subst h; rfl
        · rfl
    have hQHalt : liftIteCfgQ Mp MQ (haltList MQ.tm (List.map MQ.outputAlphabet.invFun [Q u])) =
        ⟨some (.inl .readQ), .inl none,
          mkIteStk Mp MQ [] [] [] [] (empP Mp) (mkQK1 MQ [MQ.outputAlphabet.invFun (Q u)])⟩ := by
      dsimp only [liftIteCfgQ, haltList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · rfl
      · dsimp only [mkIteStk, mkQK1]; split_ifs with h
        · subst h; rfl
        · rfl
    have s6 : iteIter Mp MQ pol hmq.steps
          (liftIteCfgQ Mp MQ (initList MQ.tm (List.map MQ.inputAlphabet.invFun (bitEncode u)))) =
        some (liftIteCfgQ Mp MQ (haltList MQ.tm (List.map MQ.outputAlphabet.invFun [Q u]))) :=
      run_iteQ Mp MQ pol hmq.steps _ _ hmq.evals_in_steps
    rw [hQInit, hQHalt] at s6
    have s7 := step_iteReadQ Mp MQ pol (Q u)
    have cAll := iteIter_trans Mp MQ pol (iteIter_trans Mp MQ pol s13 s4)
      (iteIter_trans Mp MQ pol (iteIter_trans Mp MQ pol s5 s6) s7)
    rw [← hInit] at cAll
    simp only [↓reduceIte]
    have hmq_le : hmq.steps ≤ MQ.time.eval N := hmq.steps_le_m
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def iteComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun u => if pred u then Q u else pol) where
  tm := iteTM Mp MQ pol
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := iteTimePoly Mp MQ
  outputsFun u :=
    { steps := (ite_exists_steps Mp MQ pol u).choose
      evals_in_steps := (ite_exists_steps Mp MQ pol u).choose_spec.2
      steps_le_m := (ite_exists_steps Mp MQ pol u).choose_spec.1 }

end IteMachine

private lemma isPolyTime_ite {pred Q : List Bool → Bool}
    (hpred : IsPolyTime pred) (hQ : IsPolyTime Q) (pol : Bool) :
    IsPolyTime (fun u => if pred u then Q u else pol) := by
  rcases hpred with ⟨Mp⟩; rcases hQ with ⟨MQ⟩; exact ⟨iteComputable Mp MQ pol⟩

/- 6. `undelPred`: `IsPolyTime pred → IsPolyTime (fun v => match undelimit v with | none => false | some (u, _) => pred u)` -/

private inductive ULoc | inp | xRev | out deriving DecidableEq
private instance : Fintype ULoc :=
  ⟨⟨[ULoc.inp, ULoc.xRev, ULoc.out], by decide⟩, fun x => by cases x <;> simp⟩

private inductive ULab | parseTag | parseBit | drainFail | drainInp | revToK0 | readOut
  deriving DecidableEq
private instance : Fintype ULab :=
  ⟨⟨[ULab.parseTag, ULab.parseBit, ULab.drainFail, ULab.drainInp, ULab.revToK0, ULab.readOut],
    by decide⟩, fun x => by cases x <;> simp⟩

section UndelPredMachine

variable {L : DecisionProblem}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev UK := ULoc ⊕ M.tm.K
private abbrev UΓ : UK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev UΛ := ULab ⊕ M.tm.Λ
private abbrev Uσ := Option Bool ⊕ M.tm.σ
private abbrev UStmt := TM2.Stmt (UΓ M) (UΛ M) (Uσ M)

private def uOpt : Uσ M → Option Bool | .inl o => o | .inr _ => none

private def liftUStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → UStmt M
  | .push k g q => .push (.inr k) (fun s => match s with | .inr v => g v | .inl _ => g M.tm.initialState) (liftUStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => match s with | .inr v => .inr (g v o) | .inl _ => .inr (g M.tm.initialState o)) (liftUStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => match s with | .inr v => .inr (g v o) | .inl _ => .inr (g M.tm.initialState o)) (liftUStmt q)
  | .load g q => .load (fun s => match s with | .inr v => .inr (g v) | .inl _ => .inr (g M.tm.initialState)) (liftUStmt q)
  | .branch g q₁ q₂ => .branch (fun s => match s with | .inr v => g v | .inl _ => g M.tm.initialState) (liftUStmt q₁) (liftUStmt q₂)
  | .goto g => .goto (fun s => match s with | .inr v => .inr (g v) | .inl _ => .inr (g M.tm.initialState))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .readOut)

private def uProg : UΛ M → UStmt M
  | .inl .parseTag =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (uOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.branch (fun s => (uOpt M s).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .parseBit))
              (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp)))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))))
  | .inl .parseBit =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (uOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.push (.inl .xRev) (fun _ => true)
              (.push (.inl .xRev) (fun s => (uOpt M s).getD false)
                (.push (.inl .xRev) (fun _ => false)
                  (.load (fun _ => .inl none) (.goto fun _ => .inl .parseTag)))))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))))
  | .inl .drainFail =>
    .pop (.inl .xRev) (fun _ x => .inl x)
      (.branch (fun s => (uOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))
        (.load (fun _ => .inl none) .halt))
  | .inl .drainInp =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (uOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .xRev) (fun _ x => .inl x)
      (.branch (fun s => (uOpt M s).isSome)
        (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((uOpt M s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .readOut =>
    .pop (.inr M.tm.k₁) (fun _ x => .inl (x.map M.outputAlphabet.toFun))
      (.push (.inl .out) (fun s => (uOpt M s).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftUStmt M (M.tm.m l)

private noncomputable abbrev uTM : FinTM2 where
  K := UK M; kDecidableEq := inferInstance; kFin := inferInstance
  k₀ := .inl .inp; k₁ := .inl .out; Γ := UΓ M; Λ := UΛ M; main := .inl .parseTag
  ΛFin := inferInstance; σ := Uσ M; initialState := .inl none
  σFin := inferInstance; Γk₀Fin := inferInstance; m := uProg M

private abbrev UCfg := TM2.Cfg (UΓ M) (UΛ M) (Uσ M)
private def mkUStk (inp xRev out : List Bool) (mStk : ∀ k, List (M.tm.Γ k)) :
    ∀ k : UK M, List (UΓ M k)
  | .inl .inp => inp | .inl .xRev => xRev | .inl .out => out | .inr k => mStk k
private def empUM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []
private def mkUK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []
private def mkUK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkUK0_nil : mkUK0 M [] = empUM M := by
  funext k; dsimp only [mkUK0, empUM]; split_ifs with h; · subst h; rfl
  · rfl
private lemma mkUK0_at (xs) : mkUK0 M xs M.tm.k₀ = xs := by simp [mkUK0]
private lemma upd_mkUK0 (xs ys) : Function.update (mkUK0 M xs) M.tm.k₀ ys = mkUK0 M ys := by
  funext k; by_cases h : k = M.tm.k₀; · subst h; simp [Function.update, mkUK0]
  · simp [Function.update, mkUK0, h]
private lemma mkUK1_at (xs) : mkUK1 M xs M.tm.k₁ = xs := by simp [mkUK1]
private lemma upd_mkUK1_nil (xs) : Function.update (mkUK1 M xs) M.tm.k₁ [] = empUM M := by
  funext k; by_cases h : k = M.tm.k₁; · subst h; simp [Function.update, empUM]
  · simp [Function.update, mkUK1, empUM, h]

private lemma uupd_inp (inp xRev out mStk v) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .inp) v = mkUStk M v xRev out mStk := by
  funext j; rcases j with j | j; · cases j <;> rfl
  · rfl
private lemma uupd_xRev (inp xRev out mStk v) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .xRev) v = mkUStk M inp v out mStk := by
  funext j; rcases j with j | j; · cases j <;> rfl
  · rfl
private lemma uupd_out (inp xRev out mStk v) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .out) v = mkUStk M inp xRev v mStk := by
  funext j; rcases j with j | j; · cases j <;> rfl
  · rfl
private lemma uupd_inr (inp xRev out mStk k v) :
    Function.update (mkUStk M inp xRev out mStk) (.inr k) v =
    mkUStk M inp xRev out (Function.update mStk k v) := by
  funext j; rcases j with j | j; · cases j <;> rfl
  · by_cases h : j = k; · subst h; simp [Function.update, mkUStk]
    · simp [Function.update, mkUStk, h]

private noncomputable def uIter (n : ℕ) (c : UCfg M) : Option (UCfg M) :=
  (fun o => Option.bind o (TM2.step (uProg M)))^[n] (some c)
private lemma uIter_succ (n : ℕ) (c₁ c₂ : UCfg M) (h : TM2.step (uProg M) c₁ = some c₂) :
    uIter M (n + 1) c₁ = uIter M n c₂ := by
  dsimp only [uIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]
private lemma uIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : UCfg M}
    (h₁ : uIter M n₁ c₁ = some c₂) (h₂ : uIter M n₂ c₂ = some c₃) :
    uIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [uIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_uDrainFail :
    ∀ xs : List Bool,
      uIter M (xs.length + 1) ⟨some (.inl .drainFail), .inl none, mkUStk M [] xs [false] (empUM M)⟩ =
      some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine uIter_succ M 0 _ _ ?_
    simp only [TM2.step, uProg, TM2.stepAux, mkUStk, List.head?_nil, List.tail_nil,
      uOpt, Option.isSome_none, cond_false, uupd_xRev]
    congr 1; dsimp only [haltList, uTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk]
    · simp [mkUStk, empUM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (uProg M) ⟨some (.inl .drainFail), .inl none, mkUStk M [] (b :: t) [false] (empUM M)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkUStk M [] t [false] (empUM M)⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev]
    rw [uIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_uParse_none :
    ∀ (u xRev : List Bool), undelimit u = none →
      ∃ t ≤ 3 * u.length + xRev.length + 3,
        uIter M t ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode u) xRev [] (empUM M)⟩ =
        some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro u; match u with
  | [] =>
    intro xRev _
    have s1 : uIter M 1 ⟨some (.inl .parseTag), .inl none, mkUStk M [] xRev [] (empUM M)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkUStk M [] xRev [false] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_out]
    exact ⟨1 + (xRev.length + 1), by simp; omega, uIter_trans M s1 (run_uDrainFail M xRev)⟩
  | false :: _ => intro _ h; simp [undelimit] at h
  | [true] =>
    intro xRev _
    have s1 : uIter M 1 ⟨some (.inl .parseTag), .inl none, mkUStk M [true, true, false] xRev [] (empUM M)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkUStk M [] xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1 ⟨some (.inl .parseBit), .inl none, mkUStk M [] xRev [] (empUM M)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkUStk M [] xRev [false] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_out]
    exact ⟨1 + 1 + (xRev.length + 1), by simp; omega, uIter_trans M (uIter_trans M s1 s2) (run_uDrainFail M xRev)⟩
  | true :: b :: rest =>
    intro xRev hnone
    have hrest : undelimit rest = none := by simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : uIter M 1 ⟨some (.inl .parseTag), .inl none,
        mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkUStk M (true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1 ⟨some (.inl .parseBit), .inl none,
        mkUStk M (true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ =
        some ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode rest) (false :: b :: true :: xRev) [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_xRev]
    obtain ⟨tr, htr, sr⟩ := run_uParse_none rest (false :: b :: true :: xRev) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega, uIter_trans M (uIter_trans M s1 s2) sr⟩

private lemma run_uParse_some :
    ∀ (u x rest xRev : List Bool), undelimit u = some (x, rest) →
      uIter M (2 * x.length + 1) ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode u) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .drainInp), .inl none, mkUStk M (bitEncode rest) ((bitEncode x).reverse ++ xRev) [] (empUM M)⟩ := by
  intro u; match u with
  | [] => intro _ _ _ h; cases h
  | [true] => intro _ _ _ h; cases h
  | false :: rest' =>
    intro x rest xRev h; simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, uProg, TM2.stepAux, mkUStk, bitEncode, bitEncode_list_cons, bitEncode_list_nil, uOpt, uupd_inp]
  | true :: b :: t =>
    intro x rest xRev h; simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨x', rest'⟩, ht, hpair⟩; simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
    have s1 : uIter M 1 ⟨some (.inl .parseTag), .inl none,
        mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkUStk M (true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1 ⟨some (.inl .parseBit), .inl none,
        mkUStk M (true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ =
        some ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode t) (false :: b :: true :: xRev) [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_xRev]
    have s3 := run_uParse_some t x' rest' (false :: b :: true :: xRev) ht
    have hcomb := uIter_trans M (uIter_trans M s1 s2) s3
    rw [show 1 + 1 + (2 * x'.length + 1) = 2 * (b :: x').length + 1 by simp; omega] at hcomb
    change uIter M _ ⟨some (.inl .parseTag), .inl none,
      mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ = _
    rw [hcomb]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
    · rfl

private lemma run_uDrainInp (xRev : List Bool) :
    ∀ xs : List Bool,
      uIter M (xs.length + 1) ⟨some (.inl .drainInp), .inl none, mkUStk M xs xRev [] (empUM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkUStk M [] xRev [] (empUM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (uProg M) ⟨some (.inl .drainInp), .inl none, mkUStk M (b :: t) xRev [] (empUM M)⟩ =
        some ⟨some (.inl .drainInp), .inl none, mkUStk M t xRev [] (empUM M)⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    rw [uIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_uRevToK0 :
    ∀ (xs acc : List Bool),
      uIter M (xs.length + 1) ⟨some (.inl .revToK0), .inl none, mkUStk M [] xs [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState, mkUStk M [] [] [] (mkUK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine uIter_succ M 0 _ _ ?_; simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (uProg M) ⟨some (.inl .revToK0), .inl none, mkUStk M [] (b :: t) [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
        some ⟨some (.inl .revToK0), .inl none, mkUStk M [] t [] (mkUK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev, uupd_inr, mkUK0_at, upd_mkUK0]
    rw [uIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftUCfg (c : M.tm.Cfg) : UCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkUStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl .readOut), .inl none, mkUStk M [] [] [] c.stk⟩

private lemma stepAux_liftU (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftUStmt M q) (.inr v) (mkUStk M [] [] [] S) = liftUCfg M (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftUStmt, TM2.stepAux, mkUStk, uupd_inr]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftUStmt, TM2.stepAux, mkUStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftUStmt, TM2.stepAux, mkUStk, uupd_inr]; exact ih _ _
  | load g q ih => intro v S; simp only [liftUStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftUStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_uM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      uIter M t (liftUCfg M c₁) = some (liftUCfg M c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o M.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : M.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (uProg M) (liftUCfg M ⟨some l, v, S⟩) =
          some (liftUCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftUCfg, TM2.step, uProg]; exact congrArg some (stepAux_liftU M (M.tm.m l) v S)
      rw [uIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_uReadOut (b : Bool) :
    uIter M 1 ⟨some (.inl .readOut), .inl none, mkUStk M [] [] [] (mkUK1 M [M.outputAlphabet.invFun b])⟩ =
    some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun [b])) := by
  refine uIter_succ M 0 _ _ ?_
  simp only [TM2.step, uProg, TM2.stepAux, mkUStk, mkUK1_at, List.head?_cons, List.tail_cons,
    Option.map_some, uOpt, Option.getD_some, uupd_inr, upd_mkUK1_nil, uupd_out]
  congr 1; dsimp only [haltList, uTM]; congr 1; funext j; rcases j with j | j
  · cases j <;> simp [mkUStk]
  · simp [mkUStk, empUM]

private noncomputable def uTimePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 10 + M.time

private lemma u_exists_steps (u : List Bool) :
    ∃ t ≤ (uTimePoly M).eval (bitEncode u).length,
      uIter M t (initList (uTM M) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
      some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun
        [match undelimit u with | none => false | some (x, _) => L x])) := by
  set N := (bitEncode u).length
  have hN_eq : N = 3 * u.length := bitEncode_list_len u
  have hInit : initList (uTM M) (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
      ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode u) [] [] (empUM M)⟩ := by
    dsimp only [initList, uTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk]
    · simp [mkUStk, empUM]
  have hPT : (uTimePoly M).eval N = 4 * N + 10 + M.time.eval N := by
    simp only [uTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hUnd : undelimit u with
  | none =>
    obtain ⟨t, ht, sr⟩ := run_uParse_none M u [] hUnd; rw [← hInit] at sr; simp only [List.length_nil] at ht
    exact ⟨t, by rw [hPT]; omega, sr⟩
  | some xr =>
    rcases xr with ⟨x, rest⟩
    have hLen := undelimit_lengths hUnd
    have hX_len : (bitEncode x).length = 3 * x.length := bitEncode_list_len x
    have hRest_len : (bitEncode rest).length = 3 * rest.length := bitEncode_list_len rest
    have s1 := run_uParse_some M u x rest [] hUnd; simp only [List.append_nil] at s1
    have s2 := run_uDrainInp M (bitEncode x).reverse (bitEncode rest)
    have s3 := run_uRevToK0 M (bitEncode x).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil, mkUK0_nil] at s3
    let hm := M.outputsFun x
    have hMInit : liftUCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState, mkUStk M [] [] [] (mkUK0 M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftUCfg, initList]; congr 1; funext j; rcases j with j | j; · cases j <;> rfl
      · dsimp only [mkUStk, mkUK0]; split_ifs with h; · subst h; rfl
        · rfl
    have hMHalt : liftUCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [L x])) =
        ⟨some (.inl .readOut), .inl none, mkUStk M [] [] [] (mkUK1 M [M.outputAlphabet.invFun (L x)])⟩ := by
      dsimp only [liftUCfg, haltList]; congr 1; funext j; rcases j with j | j; · cases j <;> rfl
      · dsimp only [mkUStk, mkUK1]; split_ifs with h; · subst h; rfl
        · rfl
    have s4 : uIter M hm.steps (liftUCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x)))) =
        some (liftUCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [L x]))) :=
      run_uM M hm.steps _ _ hm.evals_in_steps
    rw [hMInit, hMHalt] at s4
    have s5 := step_uReadOut M (L x)
    have cAll := uIter_trans M (uIter_trans M (uIter_trans M s1 s2) s3) (uIter_trans M s4 s5)
    rw [← hInit] at cAll
    have hX_le_N : (bitEncode x).length ≤ N := by omega
    have hm_le : hm.steps ≤ M.time.eval N := hm.steps_le_m.trans (poly_eval_mono M.time hX_le_N)
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def uComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun u => match undelimit u with | none => false | some (x, _) => L x) where
  tm := uTM M; inputAlphabet := Equiv.refl Bool; outputAlphabet := Equiv.refl Bool
  time := uTimePoly M
  outputsFun u :=
    { steps := (u_exists_steps M u).choose
      evals_in_steps := (u_exists_steps M u).choose_spec.2
      steps_le_m := (u_exists_steps M u).choose_spec.1 }

end UndelPredMachine

private lemma isPolyTime_undelPred {L : DecisionProblem} (hL : IsPolyTime L) :
    IsPolyTime (fun u => match undelimit u with | none => false | some (x, _) => L x) := by
  rcases hL with ⟨M⟩; exact ⟨uComputable M⟩

/- 7. `undelFst`: `IsPolyTime (fun u => match undelimit u with | none => [] | some (x, _) => x)` -/

private inductive FstLab | parseTag | parseBit | drainFail | drainInp | emitOut
  deriving DecidableEq
private instance : Fintype FstLab :=
  ⟨⟨[FstLab.parseTag, FstLab.parseBit, FstLab.drainFail, FstLab.drainInp, FstLab.emitOut],
    by decide⟩, fun x => by cases x <;> simp⟩

section UndelFstMachine

private def mkFStk (inp xRev out : List Bool) : ULoc → List Bool
  | .inp => inp | .xRev => xRev | .out => out

private lemma fupd_inp (inp xRev out v : List Bool) :
    Function.update (mkFStk inp xRev out) .inp v = mkFStk v xRev out := by funext j; cases j <;> rfl
private lemma fupd_xRev (inp xRev out v : List Bool) :
    Function.update (mkFStk inp xRev out) .xRev v = mkFStk inp v out := by funext j; cases j <;> rfl
private lemma fupd_out (inp xRev out v : List Bool) :
    Function.update (mkFStk inp xRev out) .out v = mkFStk inp xRev v := by funext j; cases j <;> rfl

private def fstProg : FstLab → TM2.Stmt (fun _ : ULoc => Bool) FstLab (Option Bool)
  | .parseTag =>
    .pop .inp (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.pop .inp (fun _ x => x)
          (.pop .inp (fun s _ => s)
            (.branch (fun s => s.getD false)
              (.load (fun _ => none) (.goto fun _ => .parseBit))
              (.load (fun _ => none) (.goto fun _ => .drainInp)))))
        (.load (fun _ => none) (.goto fun _ => .drainFail)))
  | .parseBit =>
    .pop .inp (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.pop .inp (fun _ x => x)
          (.pop .inp (fun s _ => s)
            (.push .xRev (fun _ => true)
              (.push .xRev (fun s => s.getD false)
                (.push .xRev (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => .parseTag)))))))
        (.load (fun _ => none) (.goto fun _ => .drainFail)))
  | .drainFail =>
    .pop .xRev (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.load (fun _ => none) (.goto fun _ => .drainFail))
        (.load (fun _ => none) .halt))
  | .drainInp =>
    .pop .inp (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.load (fun _ => none) (.goto fun _ => .drainInp))
        (.load (fun _ => none) (.goto fun _ => .emitOut)))
  | .emitOut =>
    .pop .xRev (fun _ x => x)
      (.branch (fun s => s.isSome)
        (.push .out (fun s => s.getD false)
          (.load (fun _ => none) (.goto fun _ => .emitOut)))
        (.load (fun _ => none) .halt))

private abbrev fstTM : FinTM2 where
  K := ULoc; k₀ := .inp; k₁ := .out; Γ := fun _ => Bool
  Λ := FstLab; main := .parseTag; σ := Option Bool; initialState := none; m := fstProg

private abbrev FCfg := TM2.Cfg (fun _ : ULoc => Bool) FstLab (Option Bool)
private def fIter (n : ℕ) (c : FCfg) : Option FCfg :=
  (fun o => Option.bind o (TM2.step fstProg))^[n] (some c)
private lemma fIter_succ (n : ℕ) (c₁ c₂ : FCfg) (h : TM2.step fstProg c₁ = some c₂) :
    fIter (n + 1) c₁ = fIter n c₂ := by
  dsimp only [fIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]
private lemma fIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : FCfg}
    (h₁ : fIter n₁ c₁ = some c₂) (h₂ : fIter n₂ c₂ = some c₃) :
    fIter (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [fIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_fDrainFail :
    ∀ xs : List Bool,
      fIter (xs.length + 1) ⟨some .drainFail, none, mkFStk [] xs []⟩ =
      some (haltList fstTM (List.map (Equiv.refl Bool).invFun [])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine fIter_succ 0 _ _ ?_
    simp only [TM2.step, fstProg, TM2.stepAux, mkFStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, fupd_xRev]
    congr 1; dsimp only [haltList, fstTM]; congr 1; funext j; cases j <;> simp [mkFStk]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step fstProg ⟨some .drainFail, none, mkFStk [] (b :: t) []⟩ =
        some ⟨some .drainFail, none, mkFStk [] t []⟩ := by
      simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_xRev]
    rw [fIter_succ (t.length + 1) _ _ hst]; exact ih

private lemma run_fParse_none :
    ∀ (u xRev : List Bool), undelimit u = none →
      ∃ t ≤ 3 * u.length + xRev.length + 3,
        fIter t ⟨some .parseTag, none, mkFStk (bitEncode u) xRev []⟩ =
        some (haltList fstTM (List.map (Equiv.refl Bool).invFun [])) := by
  intro u; match u with
  | [] =>
    intro xRev _
    have s1 : fIter 1 ⟨some .parseTag, none, mkFStk [] xRev []⟩ =
        some ⟨some .drainFail, none, mkFStk [] xRev []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    exact ⟨1 + (xRev.length + 1), by simp; omega, fIter_trans s1 (run_fDrainFail xRev)⟩
  | false :: _ => intro _ h; simp [undelimit] at h
  | [true] =>
    intro xRev _
    have s1 : fIter 1 ⟨some .parseTag, none, mkFStk [true, true, false] xRev []⟩ =
        some ⟨some .parseBit, none, mkFStk [] xRev []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    have s2 : fIter 1 ⟨some .parseBit, none, mkFStk [] xRev []⟩ =
        some ⟨some .drainFail, none, mkFStk [] xRev []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    exact ⟨1 + 1 + (xRev.length + 1), by simp; omega, fIter_trans (fIter_trans s1 s2) (run_fDrainFail xRev)⟩
  | true :: b :: rest =>
    intro xRev hnone
    have hrest : undelimit rest = none := by simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : fIter 1 ⟨some .parseTag, none, mkFStk (true :: true :: false :: true :: b :: false :: bitEncode rest) xRev []⟩ =
        some ⟨some .parseBit, none, mkFStk (true :: b :: false :: bitEncode rest) xRev []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    have s2 : fIter 1 ⟨some .parseBit, none, mkFStk (true :: b :: false :: bitEncode rest) xRev []⟩ =
        some ⟨some .parseTag, none, mkFStk (bitEncode rest) (false :: b :: true :: xRev) []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp, fupd_xRev]
    obtain ⟨tr, htr, sr⟩ := run_fParse_none rest (false :: b :: true :: xRev) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega, fIter_trans (fIter_trans s1 s2) sr⟩

private lemma run_fParse_some :
    ∀ (u x rest xRev : List Bool), undelimit u = some (x, rest) →
      fIter (2 * x.length + 1) ⟨some .parseTag, none, mkFStk (bitEncode u) xRev []⟩ =
      some ⟨some .drainInp, none, mkFStk (bitEncode rest) ((bitEncode x).reverse ++ xRev) []⟩ := by
  intro u; match u with
  | [] => intro _ _ _ h; cases h
  | [true] => intro _ _ _ h; cases h
  | false :: rest' =>
    intro x rest xRev h; simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    refine fIter_succ 0 _ _ ?_
    simp [TM2.step, fstProg, TM2.stepAux, mkFStk, bitEncode, bitEncode_list_cons, bitEncode_list_nil, fupd_inp]
  | true :: b :: t =>
    intro x rest xRev h; simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨x', rest'⟩, ht, hpair⟩; simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
    have s1 : fIter 1 ⟨some .parseTag, none, mkFStk (true :: true :: false :: true :: b :: false :: bitEncode t) xRev []⟩ =
        some ⟨some .parseBit, none, mkFStk (true :: b :: false :: bitEncode t) xRev []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    have s2 : fIter 1 ⟨some .parseBit, none, mkFStk (true :: b :: false :: bitEncode t) xRev []⟩ =
        some ⟨some .parseTag, none, mkFStk (bitEncode t) (false :: b :: true :: xRev) []⟩ := by
      refine fIter_succ 0 _ _ ?_; simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp, fupd_xRev]
    have s3 := run_fParse_some t x' rest' (false :: b :: true :: xRev) ht
    have hcomb := fIter_trans (fIter_trans s1 s2) s3
    rw [show 1 + 1 + (2 * x'.length + 1) = 2 * (b :: x').length + 1 by simp; omega] at hcomb
    change fIter _ ⟨some .parseTag, none, mkFStk (true :: true :: false :: true :: b :: false :: bitEncode t) xRev []⟩ = _
    rw [hcomb]; congr 2; funext j
    cases j <;> simp [mkFStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]

private lemma run_fDrainInp (xRev : List Bool) :
    ∀ xs : List Bool,
      fIter (xs.length + 1) ⟨some .drainInp, none, mkFStk xs xRev []⟩ =
      some ⟨some .emitOut, none, mkFStk [] xRev []⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine fIter_succ 0 _ _ ?_
    simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step fstProg ⟨some .drainInp, none, mkFStk (b :: t) xRev []⟩ =
        some ⟨some .drainInp, none, mkFStk t xRev []⟩ := by
      simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_inp]
    rw [fIter_succ (t.length + 1) _ _ hst]; exact ih

private lemma run_fEmitOut :
    ∀ (xs acc : List Bool),
      fIter (xs.length + 1) ⟨some .emitOut, none, mkFStk [] xs acc⟩ =
      some (haltList fstTM (List.map (Equiv.refl Bool).invFun (xs.reverse ++ acc))) := by
  intro xs; induction xs with
  | nil =>
    intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine fIter_succ 0 _ _ ?_
    simp only [TM2.step, fstProg, TM2.stepAux, mkFStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, fupd_xRev]
    congr 1; dsimp only [haltList, fstTM]; congr 1; funext j; cases j <;> simp [mkFStk]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step fstProg ⟨some .emitOut, none, mkFStk [] (b :: t) acc⟩ =
        some ⟨some .emitOut, none, mkFStk [] t (b :: acc)⟩ := by
      simp [TM2.step, fstProg, TM2.stepAux, mkFStk, fupd_xRev, fupd_out]
    rw [fIter_succ (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private lemma fst_exists_steps (u : List Bool) :
    ∃ t ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 10).eval (bitEncode u).length,
      fIter t (initList fstTM (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
      some (haltList fstTM (List.map (Equiv.refl Bool).invFun
        (bitEncode (match undelimit u with | none => [] | some (x, _) => x)))) := by
  set N := (bitEncode u).length
  have hN_eq : N = 3 * u.length := bitEncode_list_len u
  have hInit : initList fstTM (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
      ⟨some .parseTag, none, mkFStk (bitEncode u) [] []⟩ := by
    dsimp only [initList, fstTM]; congr 1; funext j; cases j <;> simp [mkFStk]
  have hPT : (Polynomial.C 4 * Polynomial.X + Polynomial.C 10).eval N = 4 * N + 10 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hUnd : undelimit u with
  | none =>
    obtain ⟨t, ht, sr⟩ := run_fParse_none u [] hUnd; rw [← hInit] at sr; simp only [List.length_nil] at ht
    exact ⟨t, by rw [hPT]; omega, sr⟩
  | some xr =>
    rcases xr with ⟨x, rest⟩
    have hLen := undelimit_lengths hUnd
    have hX_len : (bitEncode x).length = 3 * x.length := bitEncode_list_len x
    have hRest_len : (bitEncode rest).length = 3 * rest.length := bitEncode_list_len rest
    have s1 := run_fParse_some u x rest [] hUnd; simp only [List.append_nil] at s1
    have s2 := run_fDrainInp (bitEncode x).reverse (bitEncode rest)
    have s3 := run_fEmitOut (bitEncode x).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s3
    have cAll := fIter_trans (fIter_trans s1 s2) s3; rw [← hInit] at cAll
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private lemma isPolyTime_undelFst :
    IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (x, _) => x) :=
  ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 10
    outputsFun := fun u =>
      { steps := (fst_exists_steps u).choose
        evals_in_steps := (fst_exists_steps u).choose_spec.2
        steps_le_m := (fst_exists_steps u).choose_spec.1 }
  }⟩

end UndelFstMachine

/- 8. `liftG`: `IsPolyTime g → IsPolyTime pLen → IsPolyTime (fun v => match undelimit v with | none => [] | some (u, w) => delimit (g u) ++ w.take (pLen (g u)).length)` -/

private inductive LLoc | inp | uRev | delRev | tmp | out deriving DecidableEq
private instance : Fintype LLoc :=
  ⟨⟨[LLoc.inp, LLoc.uRev, LLoc.delRev, LLoc.tmp, LLoc.out], by decide⟩,
    fun x => by cases x <;> simp⟩

private inductive LLab
  | parseTag | parseBit | drainFail | revUToMg | copyMgK1 | revTmpToMp
  | takeLoop | drainInp | drainMpK1 | emitOut
  deriving DecidableEq
private instance : Fintype LLab :=
  ⟨⟨[LLab.parseTag, LLab.parseBit, LLab.drainFail, LLab.revUToMg, LLab.copyMgK1,
     LLab.revTmpToMp, LLab.takeLoop, LLab.drainInp, LLab.drainMpK1, LLab.emitOut],
    by decide⟩, fun x => by cases x <;> simp⟩

section LiftGMachine

variable {g pLen : List Bool → List Bool}
variable (Mg : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode g)
variable (Mp : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode pLen)

local instance : DecidableEq Mg.tm.K := Mg.tm.kDecidableEq
local instance : Fintype Mg.tm.K := Mg.tm.kFin
local instance : Fintype Mg.tm.Λ := Mg.tm.ΛFin
local instance : Fintype Mg.tm.σ := Mg.tm.σFin
local instance : Fintype (Mg.tm.Γ Mg.tm.k₀) := Mg.tm.Γk₀Fin
local instance : DecidableEq Mp.tm.K := Mp.tm.kDecidableEq
local instance : Fintype Mp.tm.K := Mp.tm.kFin
local instance : Fintype Mp.tm.Λ := Mp.tm.ΛFin
local instance : Fintype Mp.tm.σ := Mp.tm.σFin
local instance : Fintype (Mp.tm.Γ Mp.tm.k₀) := Mp.tm.Γk₀Fin

private abbrev LK := LLoc ⊕ (Mg.tm.K ⊕ Mp.tm.K)
private abbrev LΓ : LK Mg Mp → Type
  | .inl _ => Bool
  | .inr (.inl k) => Mg.tm.Γ k
  | .inr (.inr k) => Mp.tm.Γ k
private abbrev LΛ := LLab ⊕ (Mg.tm.Λ ⊕ Mp.tm.Λ)
private abbrev Lσ := Option Bool ⊕ (Mg.tm.σ ⊕ Mp.tm.σ)
private abbrev LStmt := TM2.Stmt (LΓ Mg Mp) (LΛ Mg Mp) (Lσ Mg Mp)

private def lOpt : Lσ Mg Mp → Option Bool | .inl o => o | .inr _ => none

private def liftLMg : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ → LStmt Mg Mp
  | .push k f q => .push (.inr (.inl k)) (fun s => match s with | .inr (.inl v) => f v | _ => f Mg.tm.initialState) (liftLMg q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => match s with | .inr (.inl v) => .inr (.inl (f v o)) | _ => .inr (.inl (f Mg.tm.initialState o))) (liftLMg q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => match s with | .inr (.inl v) => .inr (.inl (f v o)) | _ => .inr (.inl (f Mg.tm.initialState o))) (liftLMg q)
  | .load f q => .load (fun s => match s with | .inr (.inl v) => .inr (.inl (f v)) | _ => .inr (.inl (f Mg.tm.initialState))) (liftLMg q)
  | .branch f q₁ q₂ => .branch (fun s => match s with | .inr (.inl v) => f v | _ => f Mg.tm.initialState) (liftLMg q₁) (liftLMg q₂)
  | .goto f => .goto (fun s => match s with | .inr (.inl v) => .inr (.inl (f v)) | _ => .inr (.inl (f Mg.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .copyMgK1)

private def liftLMp : TM2.Stmt Mp.tm.Γ Mp.tm.Λ Mp.tm.σ → LStmt Mg Mp
  | .push k f q => .push (.inr (.inr k)) (fun s => match s with | .inr (.inr v) => f v | _ => f Mp.tm.initialState) (liftLMp q)
  | .peek k f q => .peek (.inr (.inr k)) (fun s o => match s with | .inr (.inr v) => .inr (.inr (f v o)) | _ => .inr (.inr (f Mp.tm.initialState o))) (liftLMp q)
  | .pop k f q => .pop (.inr (.inr k)) (fun s o => match s with | .inr (.inr v) => .inr (.inr (f v o)) | _ => .inr (.inr (f Mp.tm.initialState o))) (liftLMp q)
  | .load f q => .load (fun s => match s with | .inr (.inr v) => .inr (.inr (f v)) | _ => .inr (.inr (f Mp.tm.initialState))) (liftLMp q)
  | .branch f q₁ q₂ => .branch (fun s => match s with | .inr (.inr v) => f v | _ => f Mp.tm.initialState) (liftLMp q₁) (liftLMp q₂)
  | .goto f => .goto (fun s => match s with | .inr (.inr v) => .inr (.inr (f v)) | _ => .inr (.inr (f Mp.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .takeLoop)

private def lProg : LΛ Mg Mp → LStmt Mg Mp
  | .inl .parseTag =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.branch (fun s => (lOpt Mg Mp s).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .parseBit))
              (.load (fun _ => .inl none) (.goto fun _ => .inl .revUToMg)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail)))
  | .inl .parseBit =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.push (.inl .uRev) (fun _ => true)
              (.push (.inl .uRev) (fun s => (lOpt Mg Mp s).getD false)
                (.push (.inl .uRev) (fun _ => false)
                  (.load (fun _ => .inl none) (.goto fun _ => .inl .parseTag)))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail)))
  | .inl .drainFail =>
    .pop (.inl .uRev) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))
        (.load (fun _ => .inl none) .halt))
  | .inl .revUToMg =>
    .pop (.inl .uRev) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.push (.inr (.inl Mg.tm.k₀)) (fun s => Mg.inputAlphabet.invFun ((lOpt Mg Mp s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revUToMg)))
        (.load (fun _ => .inr (.inl Mg.tm.initialState)) (.goto fun _ => .inr (.inl Mg.tm.main))))
  | .inl .copyMgK1 =>
    .pop (.inr (.inl Mg.tm.k₁)) (fun _ x => .inl (x.map Mg.outputAlphabet.toFun))
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.pop (.inr (.inl Mg.tm.k₁)) (fun _ x => .inl (x.map Mg.outputAlphabet.toFun))
          (.pop (.inr (.inl Mg.tm.k₁)) (fun s _ => s)
            (.push (.inl .delRev) (fun _ => true)
              (.push (.inl .delRev) (fun _ => true)
                (.push (.inl .delRev) (fun _ => false)
                  (.push (.inl .delRev) (fun _ => true)
                    (.push (.inl .delRev) (fun s => (lOpt Mg Mp s).getD false)
                      (.push (.inl .delRev) (fun _ => false)
                        (.push (.inl .tmp) (fun _ => true)
                          (.push (.inl .tmp) (fun s => (lOpt Mg Mp s).getD false)
                            (.push (.inl .tmp) (fun _ => false)
                              (.load (fun _ => .inl none) (.goto fun _ => .inl .copyMgK1)))))))))))))
        (.push (.inl .delRev) (fun _ => true)
          (.push (.inl .delRev) (fun _ => false)
            (.push (.inl .delRev) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .revTmpToMp))))))
  | .inl .revTmpToMp =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.push (.inr (.inr Mp.tm.k₀)) (fun s => Mp.inputAlphabet.invFun ((lOpt Mg Mp s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revTmpToMp)))
        (.load (fun _ => .inr (.inr Mp.tm.initialState)) (.goto fun _ => .inr (.inr Mp.tm.main))))
  | .inl .takeLoop =>
    .pop (.inr (.inr Mp.tm.k₁)) (fun _ x => .inl (x.map fun _ => true))
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.pop (.inr (.inr Mp.tm.k₁)) (fun s _ => s)
          (.pop (.inr (.inr Mp.tm.k₁)) (fun s _ => s)
            (.pop (.inl .inp) (fun _ x => .inl x)
              (.branch (fun s => (lOpt Mg Mp s).isSome)
                (.pop (.inl .inp) (fun _ x => .inl x)
                  (.pop (.inl .inp) (fun s _ => s)
                    (.push (.inl .delRev) (fun _ => true)
                      (.push (.inl .delRev) (fun s => (lOpt Mg Mp s).getD false)
                        (.push (.inl .delRev) (fun _ => false)
                          (.load (fun _ => .inl none) (.goto fun _ => .inl .takeLoop)))))))
                (.load (fun _ => .inl none) (.goto fun _ => .inl .drainMpK1))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp)))
  | .inl .drainInp =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainInp))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
  | .inl .drainMpK1 =>
    .pop (.inr (.inr Mp.tm.k₁)) (fun _ x => .inl (x.map fun _ => true))
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainMpK1))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
  | .inl .emitOut =>
    .pop (.inl .delRev) (fun _ x => .inl x)
      (.branch (fun s => (lOpt Mg Mp s).isSome)
        (.push (.inl .out) (fun s => (lOpt Mg Mp s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
        (.load (fun _ => .inl none) .halt))
  | .inr (.inl l) => liftLMg Mg Mp (Mg.tm.m l)
  | .inr (.inr l) => liftLMp Mg Mp (Mp.tm.m l)

private noncomputable abbrev lTM : FinTM2 where
  K := LK Mg Mp; kDecidableEq := inferInstance; kFin := inferInstance
  k₀ := .inl .inp; k₁ := .inl .out; Γ := LΓ Mg Mp; Λ := LΛ Mg Mp; main := .inl .parseTag
  ΛFin := inferInstance; σ := Lσ Mg Mp; initialState := .inl none
  σFin := inferInstance; Γk₀Fin := inferInstance; m := lProg Mg Mp

private abbrev LCfg := TM2.Cfg (LΓ Mg Mp) (LΛ Mg Mp) (Lσ Mg Mp)

private def mkLStk (inp uRev delRev tmp out : List Bool)
    (sg : ∀ k, List (Mg.tm.Γ k)) (sp : ∀ k, List (Mp.tm.Γ k)) :
    ∀ k : LK Mg Mp, List (LΓ Mg Mp k)
  | .inl .inp => inp | .inl .uRev => uRev | .inl .delRev => delRev
  | .inl .tmp => tmp | .inl .out => out
  | .inr (.inl k) => sg k | .inr (.inr k) => sp k

private def empLG : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) := fun _ => []
private def empLP : ∀ k : Mp.tm.K, List (Mp.tm.Γ k) := fun _ => []
private def mkLGK0 (xs : List (Mg.tm.Γ Mg.tm.k₀)) : ∀ k, List (Mg.tm.Γ k) :=
  fun k => if h : k = Mg.tm.k₀ then h ▸ xs else []
private def mkLGK1 (xs : List (Mg.tm.Γ Mg.tm.k₁)) : ∀ k, List (Mg.tm.Γ k) :=
  fun k => if h : k = Mg.tm.k₁ then h ▸ xs else []
private def mkLPK0 (xs : List (Mp.tm.Γ Mp.tm.k₀)) : ∀ k, List (Mp.tm.Γ k) :=
  fun k => if h : k = Mp.tm.k₀ then h ▸ xs else []
private def mkLPK1 (xs : List (Mp.tm.Γ Mp.tm.k₁)) : ∀ k, List (Mp.tm.Γ k) :=
  fun k => if h : k = Mp.tm.k₁ then h ▸ xs else []

private lemma mkLGK0_nil : mkLGK0 Mg [] = empLG Mg := by
  funext k; dsimp only [mkLGK0, empLG]; split_ifs with h; · subst h; rfl
  · rfl
private lemma mkLGK0_at (xs) : mkLGK0 Mg xs Mg.tm.k₀ = xs := by simp [mkLGK0]
private lemma upd_mkLGK0 (xs ys) : Function.update (mkLGK0 Mg xs) Mg.tm.k₀ ys = mkLGK0 Mg ys := by
  funext k; by_cases h : k = Mg.tm.k₀; · subst h; simp [Function.update, mkLGK0]
  · simp [Function.update, mkLGK0, h]
private lemma mkLGK1_nil : mkLGK1 Mg [] = empLG Mg := by
  funext k; dsimp only [mkLGK1, empLG]; split_ifs with h; · subst h; rfl
  · rfl
private lemma mkLGK1_at (xs) : mkLGK1 Mg xs Mg.tm.k₁ = xs := by simp [mkLGK1]
private lemma upd_mkLGK1 (xs ys) : Function.update (mkLGK1 Mg xs) Mg.tm.k₁ ys = mkLGK1 Mg ys := by
  funext k; by_cases h : k = Mg.tm.k₁; · subst h; simp [Function.update, mkLGK1]
  · simp [Function.update, mkLGK1, h]

private lemma mkLPK0_nil : mkLPK0 Mp [] = empLP Mp := by
  funext k; dsimp only [mkLPK0, empLP]; split_ifs with h; · subst h; rfl
  · rfl
private lemma mkLPK0_at (xs) : mkLPK0 Mp xs Mp.tm.k₀ = xs := by simp [mkLPK0]
private lemma upd_mkLPK0 (xs ys) : Function.update (mkLPK0 Mp xs) Mp.tm.k₀ ys = mkLPK0 Mp ys := by
  funext k; by_cases h : k = Mp.tm.k₀; · subst h; simp [Function.update, mkLPK0]
  · simp [Function.update, mkLPK0, h]
private lemma mkLPK1_nil : mkLPK1 Mp [] = empLP Mp := by
  funext k; dsimp only [mkLPK1, empLP]; split_ifs with h; · subst h; rfl
  · rfl
private lemma mkLPK1_at (xs) : mkLPK1 Mp xs Mp.tm.k₁ = xs := by simp [mkLPK1]
private lemma upd_mkLPK1 (xs ys) : Function.update (mkLPK1 Mp xs) Mp.tm.k₁ ys = mkLPK1 Mp ys := by
  funext k; by_cases h : k = Mp.tm.k₁; · subst h; simp [Function.update, mkLPK1]
  · simp [Function.update, mkLPK1, h]

private lemma lupd_inp (inp uRev delRev tmp out sg sp v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inl .inp) v =
    mkLStk Mg Mp v uRev delRev tmp out sg sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl
private lemma lupd_uRev (inp uRev delRev tmp out sg sp v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inl .uRev) v =
    mkLStk Mg Mp inp v delRev tmp out sg sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl
private lemma lupd_delRev (inp uRev delRev tmp out sg sp v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inl .delRev) v =
    mkLStk Mg Mp inp uRev v tmp out sg sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl
private lemma lupd_tmp (inp uRev delRev tmp out sg sp v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inl .tmp) v =
    mkLStk Mg Mp inp uRev delRev v out sg sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl
private lemma lupd_out (inp uRev delRev tmp out sg sp v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inl .out) v =
    mkLStk Mg Mp inp uRev delRev tmp v sg sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · rfl
private lemma lupd_g (inp uRev delRev tmp out sg sp k v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inr (.inl k)) v =
    mkLStk Mg Mp inp uRev delRev tmp out (Function.update sg k v) sp := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · by_cases h : j = k; · subst h; simp [Function.update, mkLStk]
    · simp [Function.update, mkLStk, h]
  · rfl
private lemma lupd_p (inp uRev delRev tmp out sg sp k v) :
    Function.update (mkLStk Mg Mp inp uRev delRev tmp out sg sp) (.inr (.inr k)) v =
    mkLStk Mg Mp inp uRev delRev tmp out sg (Function.update sp k v) := by
  funext j; rcases j with j | (j | j); · cases j <;> rfl
  · rfl
  · by_cases h : j = k; · subst h; simp [Function.update, mkLStk]
    · simp [Function.update, mkLStk, h]

private noncomputable def lIter (n : ℕ) (c : LCfg Mg Mp) : Option (LCfg Mg Mp) :=
  (fun o => Option.bind o (TM2.step (lProg Mg Mp)))^[n] (some c)
private lemma lIter_succ (n : ℕ) (c₁ c₂ : LCfg Mg Mp) (h : TM2.step (lProg Mg Mp) c₁ = some c₂) :
    lIter Mg Mp (n + 1) c₁ = lIter Mg Mp n c₂ := by
  dsimp only [lIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]
private lemma lIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : LCfg Mg Mp}
    (h₁ : lIter Mg Mp n₁ c₁ = some c₂) (h₂ : lIter Mg Mp n₂ c₂ = some c₃) :
    lIter Mg Mp (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [lIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_lDrainFail :
    ∀ xs : List Bool,
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .drainFail), .inl none, mkLStk Mg Mp [] xs [] [] [] (empLG Mg) (empLP Mp)⟩ =
      some (haltList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun [])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine lIter_succ Mg Mp 0 _ _ ?_
    simp only [TM2.step, lProg, TM2.stepAux, mkLStk, List.head?_nil, List.tail_nil,
      lOpt, Option.isSome_none, cond_false, lupd_uRev]
    congr 1; dsimp only [haltList, lTM]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkLStk]
    · simp [mkLStk, empLG]
    · simp [mkLStk, empLP]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp) ⟨some (.inl .drainFail), .inl none, mkLStk Mg Mp [] (b :: t) [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkLStk Mg Mp [] t [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_uRev]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst]; exact ih

private lemma run_lParse_none :
    ∀ (v uRev : List Bool), undelimit v = none →
      ∃ t ≤ 3 * v.length + uRev.length + 3,
        lIter Mg Mp t ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp (bitEncode v) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some (haltList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun [])) := by
  intro v; match v with
  | [] =>
    intro uRev _
    have s1 : lIter Mg Mp 1 ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp [] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkLStk Mg Mp [] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    exact ⟨1 + (uRev.length + 1), by simp; omega, lIter_trans Mg Mp s1 (run_lDrainFail Mg Mp uRev)⟩
  | false :: _ => intro _ h; simp [undelimit] at h
  | [true] =>
    intro uRev _
    have s1 : lIter Mg Mp 1 ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp [true, true, false] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkLStk Mg Mp [] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    have s2 : lIter Mg Mp 1 ⟨some (.inl .parseBit), .inl none, mkLStk Mg Mp [] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .drainFail), .inl none, mkLStk Mg Mp [] uRev [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    exact ⟨1 + 1 + (uRev.length + 1), by simp; omega, lIter_trans Mg Mp (lIter_trans Mg Mp s1 s2) (run_lDrainFail Mg Mp uRev)⟩
  | true :: b :: rest =>
    intro uRev hnone
    have hrest : undelimit rest = none := by simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : lIter Mg Mp 1 ⟨some (.inl .parseTag), .inl none,
        mkLStk Mg Mp (true :: true :: false :: true :: b :: false :: bitEncode rest) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkLStk Mg Mp (true :: b :: false :: bitEncode rest) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    have s2 : lIter Mg Mp 1 ⟨some (.inl .parseBit), .inl none,
        mkLStk Mg Mp (true :: b :: false :: bitEncode rest) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp (bitEncode rest) (false :: b :: true :: uRev) [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp, lupd_uRev]
    obtain ⟨tr, htr, sr⟩ := run_lParse_none rest (false :: b :: true :: uRev) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega, lIter_trans Mg Mp (lIter_trans Mg Mp s1 s2) sr⟩

private lemma run_lParse_some :
    ∀ (v u w uRev : List Bool), undelimit v = some (u, w) →
      lIter Mg Mp (2 * u.length + 1) ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp (bitEncode v) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
      some ⟨some (.inl .revUToMg), .inl none, mkLStk Mg Mp (bitEncode w) ((bitEncode u).reverse ++ uRev) [] [] [] (empLG Mg) (empLP Mp)⟩ := by
  intro v; match v with
  | [] => intro _ _ _ h; cases h
  | [true] => intro _ _ _ h; cases h
  | false :: w' =>
    intro u w uRev h; simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    refine lIter_succ Mg Mp 0 _ _ ?_
    simp [TM2.step, lProg, TM2.stepAux, mkLStk, bitEncode, bitEncode_list_cons, bitEncode_list_nil, lOpt, lupd_inp]
  | true :: b :: t =>
    intro u w uRev h; simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨u', w'⟩, ht, hpair⟩; simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
    have s1 : lIter Mg Mp 1 ⟨some (.inl .parseTag), .inl none,
        mkLStk Mg Mp (true :: true :: false :: true :: b :: false :: bitEncode t) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .parseBit), .inl none, mkLStk Mg Mp (true :: b :: false :: bitEncode t) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    have s2 : lIter Mg Mp 1 ⟨some (.inl .parseBit), .inl none,
        mkLStk Mg Mp (true :: b :: false :: bitEncode t) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp (bitEncode t) (false :: b :: true :: uRev) [] [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp, lupd_uRev]
    have s3 := run_lParse_some t u' w' (false :: b :: true :: uRev) ht
    have hcomb := lIter_trans Mg Mp (lIter_trans Mg Mp s1 s2) s3
    rw [show 1 + 1 + (2 * u'.length + 1) = 2 * (b :: u').length + 1 by simp; omega] at hcomb
    change lIter Mg Mp _ ⟨some (.inl .parseTag), .inl none,
      mkLStk Mg Mp (true :: true :: false :: true :: b :: false :: bitEncode t) uRev [] [] [] (empLG Mg) (empLP Mp)⟩ = _
    rw [hcomb]; congr 2; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkLStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
    · rfl
    · rfl

private lemma run_lRevUToMg (inp : List Bool) :
    ∀ (xs acc : List Bool),
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .revUToMg), .inl none,
          mkLStk Mg Mp inp xs [] [] [] (mkLGK0 Mg (acc.map Mg.inputAlphabet.invFun)) (empLP Mp)⟩ =
      some ⟨some (.inr (.inl Mg.tm.main)), .inr (.inl Mg.tm.initialState),
        mkLStk Mg Mp inp [] [] [] []
          (mkLGK0 Mg ((xs.reverse ++ acc).map Mg.inputAlphabet.invFun)) (empLP Mp)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_uRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp)
        ⟨some (.inl .revUToMg), .inl none,
          mkLStk Mg Mp inp (b :: t) [] [] [] (mkLGK0 Mg (acc.map Mg.inputAlphabet.invFun)) (empLP Mp)⟩ =
      some ⟨some (.inl .revUToMg), .inl none,
        mkLStk Mg Mp inp t [] [] [] (mkLGK0 Mg ((b :: acc).map Mg.inputAlphabet.invFun)) (empLP Mp)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_uRev, lupd_g, mkLGK0_at, upd_mkLGK0]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftLCfgG (inp : List Bool) (c : Mg.tm.Cfg) : LCfg Mg Mp :=
  match c.l with
  | some l => ⟨some (.inr (.inl l)), .inr (.inl c.var), mkLStk Mg Mp inp [] [] [] [] c.stk (empLP Mp)⟩
  | none => ⟨some (.inl .copyMgK1), .inl none, mkLStk Mg Mp inp [] [] [] [] c.stk (empLP Mp)⟩

private def liftLCfgP (inp delRev : List Bool) (c : Mp.tm.Cfg) : LCfg Mg Mp :=
  match c.l with
  | some l => ⟨some (.inr (.inr l)), .inr (.inr c.var), mkLStk Mg Mp inp [] delRev [] [] (empLG Mg) c.stk⟩
  | none => ⟨some (.inl .takeLoop), .inl none, mkLStk Mg Mp inp [] delRev [] [] (empLG Mg) c.stk⟩

private lemma stepAux_liftLMg (inp : List Bool) (q : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ) :
    ∀ (v : Mg.tm.σ) (S : ∀ k, List (Mg.tm.Γ k)),
      TM2.stepAux (liftLMg Mg Mp q) (.inr (.inl v)) (mkLStk Mg Mp inp [] [] [] [] S (empLP Mp)) =
      liftLCfgG Mg Mp inp (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih => intro v S; simp only [liftLMg, TM2.stepAux, mkLStk, lupd_g]; exact ih v _
  | peek k f q ih => intro v S; simp only [liftLMg, TM2.stepAux, mkLStk]; exact ih _ S
  | pop k f q ih => intro v S; simp only [liftLMg, TM2.stepAux, mkLStk, lupd_g]; exact ih _ _
  | load f q ih => intro v S; simp only [liftLMg, TM2.stepAux]; exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftLMg, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private lemma stepAux_liftLMp (inp delRev : List Bool) (q : TM2.Stmt Mp.tm.Γ Mp.tm.Λ Mp.tm.σ) :
    ∀ (v : Mp.tm.σ) (S : ∀ k, List (Mp.tm.Γ k)),
      TM2.stepAux (liftLMp Mg Mp q) (.inr (.inr v)) (mkLStk Mg Mp inp [] delRev [] [] (empLG Mg) S) =
      liftLCfgP Mg Mp inp delRev (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih => intro v S; simp only [liftLMp, TM2.stepAux, mkLStk, lupd_p]; exact ih v _
  | peek k f q ih => intro v S; simp only [liftLMp, TM2.stepAux, mkLStk]; exact ih _ S
  | pop k f q ih => intro v S; simp only [liftLMp, TM2.stepAux, mkLStk, lupd_p]; exact ih _ _
  | load f q ih => intro v S; simp only [liftLMp, TM2.stepAux]; exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftLMp, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_lMg (inp : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : Mg.tm.Cfg),
      (fun o => Option.bind o Mg.tm.step)^[t] (some c₁) = some c₂ →
      lIter Mg Mp t (liftLCfgG Mg Mp inp c₁) = some (liftLCfgG Mg Mp inp c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o Mg.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : Mg.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (lProg Mg Mp) (liftLCfgG Mg Mp inp ⟨some l, v, S⟩) =
          some (liftLCfgG Mg Mp inp (TM2.stepAux (Mg.tm.m l) v S)) := by
        simp only [liftLCfgG, TM2.step, lProg]; exact congrArg some (stepAux_liftLMg Mg Mp inp (Mg.tm.m l) v S)
      rw [lIter_succ Mg Mp t _ _ hst]; exact ih _ c₂ h

private lemma run_lMp (inp delRev : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : Mp.tm.Cfg),
      (fun o => Option.bind o Mp.tm.step)^[t] (some c₁) = some c₂ →
      lIter Mg Mp t (liftLCfgP Mg Mp inp delRev c₁) = some (liftLCfgP Mg Mp inp delRev c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o Mp.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : Mp.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (lProg Mg Mp) (liftLCfgP Mg Mp inp delRev ⟨some l, v, S⟩) =
          some (liftLCfgP Mg Mp inp delRev (TM2.stepAux (Mp.tm.m l) v S)) := by
        simp only [liftLCfgP, TM2.step, lProg]; exact congrArg some (stepAux_liftLMp Mg Mp inp delRev (Mp.tm.m l) v S)
      rw [lIter_succ Mg Mp t _ _ hst]; exact ih _ c₂ h

private lemma run_lCopyMgK1 (inp : List Bool) :
    ∀ (ys delRev tmp : List Bool),
      lIter Mg Mp (ys.length + 1)
        ⟨some (.inl .copyMgK1), .inl none,
          mkLStk Mg Mp inp [] delRev tmp []
            (mkLGK1 Mg ((bitEncode ys).map Mg.outputAlphabet.invFun)) (empLP Mp)⟩ =
      some ⟨some (.inl .revTmpToMp), .inl none,
        mkLStk Mg Mp inp [] ((bitEncode (delimit ys)).reverse ++ delRev)
          ((bitEncode ys).reverse ++ tmp) [] (empLG Mg) (empLP Mp)⟩ := by
  intro ys; induction ys with
  | nil =>
    intro delRev tmp
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine lIter_succ Mg Mp 0 _ _ ?_
    simp [TM2.step, lProg, TM2.stepAux, mkLStk, delimit, bitEncode, bitEncode_list_nil,
      bitEncode_list_cons, mkLGK1_at, upd_mkLGK1, lOpt, lupd_g, lupd_delRev]
    rw [mkLGK1_nil]
  | cons b t ih =>
    intro delRev tmp; rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp)
        ⟨some (.inl .copyMgK1), .inl none,
          mkLStk Mg Mp inp [] delRev tmp []
            (mkLGK1 Mg ((bitEncode (b :: t)).map Mg.outputAlphabet.invFun)) (empLP Mp)⟩ =
      some ⟨some (.inl .copyMgK1), .inl none,
        mkLStk Mg Mp inp [] (false :: b :: true :: false :: true :: true :: delRev)
          (false :: b :: true :: tmp) []
          (mkLGK1 Mg ((bitEncode t).map Mg.outputAlphabet.invFun)) (empLP Mp)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, bitEncode, bitEncode_list_cons,
        mkLGK1_at, upd_mkLGK1, lOpt, lupd_g, lupd_delRev, lupd_tmp]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst,
      ih (false :: b :: true :: false :: true :: true :: delRev) (false :: b :: true :: tmp)]
    simp only [delimit, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]; rfl

private lemma run_lRevTmpToMp (inp delRev : List Bool) :
    ∀ (xs acc : List Bool),
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .revTmpToMp), .inl none,
          mkLStk Mg Mp inp [] delRev xs [] (empLG Mg) (mkLPK0 Mp (acc.map Mp.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr (.inr Mp.tm.main)), .inr (.inr Mp.tm.initialState),
        mkLStk Mg Mp inp [] delRev [] [] (empLG Mg)
          (mkLPK0 Mp ((xs.reverse ++ acc).map Mp.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine lIter_succ Mg Mp 0 _ _ ?_; simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp)
        ⟨some (.inl .revTmpToMp), .inl none,
          mkLStk Mg Mp inp [] delRev (b :: t) [] (empLG Mg) (mkLPK0 Mp (acc.map Mp.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revTmpToMp), .inl none,
        mkLStk Mg Mp inp [] delRev t [] (empLG Mg) (mkLPK0 Mp ((b :: acc).map Mp.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_tmp, lupd_p, mkLPK0_at, upd_mkLPK0]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_lDrainInp (delRev : List Bool) :
    ∀ xs : List Bool,
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .drainInp), .inl none, mkLStk Mg Mp xs [] delRev [] [] (empLG Mg) (empLP Mp)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkLStk Mg Mp [] [] delRev [] [] (empLG Mg) (empLP Mp)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]; refine lIter_succ Mg Mp 0 _ _ ?_
    simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp) ⟨some (.inl .drainInp), .inl none, mkLStk Mg Mp (b :: t) [] delRev [] [] (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .drainInp), .inl none, mkLStk Mg Mp t [] delRev [] [] (empLG Mg) (empLP Mp)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_inp]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst]; exact ih

private lemma run_lDrainMpK1 (delRev : List Bool) :
    ∀ xs : List (Mp.tm.Γ Mp.tm.k₁),
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .drainMpK1), .inl none, mkLStk Mg Mp [] [] delRev [] [] (empLG Mg) (mkLPK1 Mp xs)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkLStk Mg Mp [] [] delRev [] [] (empLG Mg) (empLP Mp)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List (Mp.tm.Γ Mp.tm.k₁)).length + 1 = 1 from rfl]; refine lIter_succ Mg Mp 0 _ _ ?_
    simp [TM2.step, lProg, TM2.stepAux, mkLStk, mkLPK1_at, upd_mkLPK1, lOpt, lupd_p]
    rw [mkLPK1_nil]
  | cons a t ih =>
    rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp)
        ⟨some (.inl .drainMpK1), .inl none, mkLStk Mg Mp [] [] delRev [] [] (empLG Mg) (mkLPK1 Mp (a :: t))⟩ =
      some ⟨some (.inl .drainMpK1), .inl none, mkLStk Mg Mp [] [] delRev [] [] (empLG Mg) (mkLPK1 Mp t)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, mkLPK1_at, upd_mkLPK1, lOpt, lupd_p]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst]; exact ih

private lemma run_lEmitOut :
    ∀ (xs acc : List Bool),
      lIter Mg Mp (xs.length + 1)
        ⟨some (.inl .emitOut), .inl none, mkLStk Mg Mp [] [] xs [] acc (empLG Mg) (empLP Mp)⟩ =
      some (haltList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun (xs.reverse ++ acc))) := by
  intro xs; induction xs with
  | nil =>
    intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine lIter_succ Mg Mp 0 _ _ ?_
    simp only [TM2.step, lProg, TM2.stepAux, mkLStk, List.head?_nil, List.tail_nil,
      lOpt, Option.isSome_none, cond_false, lupd_delRev]
    congr 1; dsimp only [haltList, lTM]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkLStk]
    · simp [mkLStk, empLG]
    · simp [mkLStk, empLP]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (lProg Mg Mp) ⟨some (.inl .emitOut), .inl none, mkLStk Mg Mp [] [] (b :: t) [] acc (empLG Mg) (empLP Mp)⟩ =
        some ⟨some (.inl .emitOut), .inl none, mkLStk Mg Mp [] [] t [] (b :: acc) (empLG Mg) (empLP Mp)⟩ := by
      simp [TM2.step, lProg, TM2.stepAux, mkLStk, lOpt, lupd_delRev, lupd_out]
    rw [lIter_succ Mg Mp (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private lemma run_lTakeLoop :
    ∀ (ys w delRev : List Bool),
      ∃ t ≤ 3 * ys.length + 3 * w.length + 2,
        lIter Mg Mp t
          ⟨some (.inl .takeLoop), .inl none,
            mkLStk Mg Mp (bitEncode w) [] delRev [] [] (empLG Mg)
              (mkLPK1 Mp ((bitEncode ys).map Mp.outputAlphabet.invFun))⟩ =
        some ⟨some (.inl .emitOut), .inl none,
          mkLStk Mg Mp [] [] ((bitEncode (w.take ys.length)).reverse ++ delRev) [] []
            (empLG Mg) (empLP Mp)⟩ := by
  intro ys; induction ys with
  | nil =>
    intro w delRev
    have s1 : lIter Mg Mp 1
        ⟨some (.inl .takeLoop), .inl none,
          mkLStk Mg Mp (bitEncode w) [] delRev [] [] (empLG Mg)
            (mkLPK1 Mp ((bitEncode ([] : List Bool)).map Mp.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .drainInp), .inl none,
        mkLStk Mg Mp (bitEncode w) [] delRev [] [] (empLG Mg) (empLP Mp)⟩ := by
      refine lIter_succ Mg Mp 0 _ _ ?_
      simp only [TM2.step, lProg, TM2.stepAux, mkLStk, bitEncode, bitEncode_list_nil,
        List.map_nil, mkLPK1_at, List.head?_nil, List.tail_nil, Option.map_none,
        lOpt, Option.isSome_none, cond_false, lupd_p, upd_mkLPK1]
      rw [mkLPK1_nil]
    have s2 := run_lDrainInp Mg Mp delRev (bitEncode w)
    have hw : (bitEncode w).length = 3 * w.length := bitEncode_list_len w
    refine ⟨1 + ((bitEncode w).length + 1), by simp; omega, ?_⟩
    exact lIter_trans Mg Mp s1 s2
  | cons a yt ih =>
    intro w delRev
    cases w with
    | nil =>
      have s1 : lIter Mg Mp 1
          ⟨some (.inl .takeLoop), .inl none,
            mkLStk Mg Mp (bitEncode ([] : List Bool)) [] delRev [] [] (empLG Mg)
              (mkLPK1 Mp ((bitEncode (a :: yt)).map Mp.outputAlphabet.invFun))⟩ =
        some ⟨some (.inl .drainMpK1), .inl none,
          mkLStk Mg Mp [] [] delRev [] [] (empLG Mg)
            (mkLPK1 Mp ((bitEncode yt).map Mp.outputAlphabet.invFun))⟩ := by
        refine lIter_succ Mg Mp 0 _ _ ?_
        simp [TM2.step, lProg, TM2.stepAux, mkLStk, bitEncode, bitEncode_list_nil,
          bitEncode_list_cons, mkLPK1_at, upd_mkLPK1, lOpt, lupd_p, lupd_inp]
      have s2 := run_lDrainMpK1 Mg Mp delRev ((bitEncode yt).map Mp.outputAlphabet.invFun)
      have hyt : (bitEncode yt).length = 3 * yt.length := bitEncode_list_len yt
      refine ⟨1 + (((bitEncode yt).map Mp.outputAlphabet.invFun).length + 1), by simp [hyt]; omega, ?_⟩
      exact lIter_trans Mg Mp s1 s2
    | cons b wt =>
      have s1 : lIter Mg Mp 1
          ⟨some (.inl .takeLoop), .inl none,
            mkLStk Mg Mp (bitEncode (b :: wt)) [] delRev [] [] (empLG Mg)
              (mkLPK1 Mp ((bitEncode (a :: yt)).map Mp.outputAlphabet.invFun))⟩ =
        some ⟨some (.inl .takeLoop), .inl none,
          mkLStk Mg Mp (bitEncode wt) [] (false :: b :: true :: delRev) [] [] (empLG Mg)
            (mkLPK1 Mp ((bitEncode yt).map Mp.outputAlphabet.invFun))⟩ := by
        refine lIter_succ Mg Mp 0 _ _ ?_
        simp [TM2.step, lProg, TM2.stepAux, mkLStk, bitEncode, bitEncode_list_cons,
          mkLPK1_at, upd_mkLPK1, lOpt, lupd_p, lupd_inp, lupd_delRev]
      obtain ⟨tr, htr, sr⟩ := ih wt (false :: b :: true :: delRev)
      refine ⟨1 + tr, by simp only [List.length_cons]; omega, ?_⟩
      have hc := lIter_trans Mg Mp s1 sr
      rw [hc]; congr 2; funext j; rcases j with j | (j | j)
      · cases j <;> simp [mkLStk, List.take_succ_cons, bitEncode, bitEncode_list_cons,
          List.reverse_cons, List.append_assoc]
      · rfl
      · rfl

private noncomputable def lTimePoly : Polynomial ℕ :=
  let qG := Polynomial.X + Polynomial.C (maxPush Mg.tm) * Mg.time
  let qP := qG + Polynomial.C (maxPush Mp.tm) * Mp.time.comp qG
  Polynomial.C 6 * Polynomial.X + Polynomial.C 20 +
  Polynomial.C 5 * qG + Polynomial.C 2 * qP + Mg.time + Mp.time.comp qG

private lemma l_exists_steps (v : List Bool) :
    ∃ t ≤ (lTimePoly Mg Mp).eval (bitEncode v).length,
      lIter Mg Mp t (initList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun (bitEncode v))) =
      some (haltList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun
        (bitEncode (match undelimit v with
          | none => []
          | some (u, w) => delimit (g u) ++ w.take (pLen (g u)).length)))) := by
  set N := (bitEncode v).length
  have hN_eq : N = 3 * v.length := bitEncode_list_len v
  have hInit : initList (lTM Mg Mp) (List.map (Equiv.refl Bool).invFun (bitEncode v)) =
      ⟨some (.inl .parseTag), .inl none, mkLStk Mg Mp (bitEncode v) [] [] [] [] (empLG Mg) (empLP Mp)⟩ := by
    dsimp only [initList, lTM]; congr 1; funext j; rcases j with j | (j | j)
    · cases j <;> simp [mkLStk]
    · simp [mkLStk, empLG]
    · simp [mkLStk, empLP]
  set G_b := N + maxPush Mg.tm * Mg.time.eval N
  set P_b := G_b + maxPush Mp.tm * Mp.time.eval G_b
  have hPT : (lTimePoly Mg Mp).eval N =
      6 * N + 20 + 5 * G_b + 2 * P_b + Mg.time.eval N + Mp.time.eval G_b := by
    simp only [lTimePoly, G_b, P_b, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  cases hUnd : undelimit v with
  | none =>
    obtain ⟨t, ht, sr⟩ := run_lParse_none Mg Mp v [] hUnd
    rw [← hInit] at sr; simp only [List.length_nil] at ht
    exact ⟨t, by rw [hPT]; omega, sr⟩
  | some uw =>
    rcases uw with ⟨u, w⟩
    have hLen := undelimit_lengths hUnd
    have hU_len : (bitEncode u).length = 3 * u.length := bitEncode_list_len u
    have hW_len : (bitEncode w).length = 3 * w.length := bitEncode_list_len w
    have s1 := run_lParse_some Mg Mp v u w [] hUnd
    simp only [List.append_nil] at s1
    have s2 := run_lRevUToMg Mg Mp (bitEncode w) (bitEncode u).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil, mkLGK0_nil] at s2
    let hmg := Mg.outputsFun u
    have hGInit : liftLCfgG Mg Mp (bitEncode w)
          (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u))) =
        ⟨some (.inr (.inl Mg.tm.main)), .inr (.inl Mg.tm.initialState),
          mkLStk Mg Mp (bitEncode w) [] [] [] []
            (mkLGK0 Mg ((bitEncode u).map Mg.inputAlphabet.invFun)) (empLP Mp)⟩ := by
      dsimp only [liftLCfgG, initList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · dsimp only [mkLStk, mkLGK0]; split_ifs with h; · subst h; rfl
        · rfl
      · rfl
    have hGHalt : liftLCfgG Mg Mp (bitEncode w)
          (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u)))) =
        ⟨some (.inl .copyMgK1), .inl none,
          mkLStk Mg Mp (bitEncode w) [] [] [] []
            (mkLGK1 Mg ((bitEncode (g u)).map Mg.outputAlphabet.invFun)) (empLP Mp)⟩ := by
      dsimp only [liftLCfgG, haltList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · dsimp only [mkLStk, mkLGK1]; split_ifs with h; · subst h; rfl
        · rfl
      · rfl
    have s3 : lIter Mg Mp hmg.steps (liftLCfgG Mg Mp (bitEncode w)
          (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u)))) =
        some (liftLCfgG Mg Mp (bitEncode w)
          (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u))))) :=
      run_lMg Mg Mp (bitEncode w) hmg.steps _ _ hmg.evals_in_steps
    rw [hGInit, hGHalt] at s3
    have s4 := run_lCopyMgK1 Mg Mp (bitEncode w) (g u) [] []
    simp only [List.append_nil] at s4
    have s5 := run_lRevTmpToMp Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse
      (bitEncode (g u)).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil, mkLPK0_nil] at s5
    let hmp := Mp.outputsFun (g u)
    have hPInit : liftLCfgP Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse
          (initList Mp.tm (List.map Mp.inputAlphabet.invFun (bitEncode (g u)))) =
        ⟨some (.inr (.inr Mp.tm.main)), .inr (.inr Mp.tm.initialState),
          mkLStk Mg Mp (bitEncode w) [] (bitEncode (delimit (g u))).reverse [] [] (empLG Mg)
            (mkLPK0 Mp ((bitEncode (g u)).map Mp.inputAlphabet.invFun))⟩ := by
      dsimp only [liftLCfgP, initList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · rfl
      · dsimp only [mkLStk, mkLPK0]; split_ifs with h; · subst h; rfl
        · rfl
    have hPHalt : liftLCfgP Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse
          (haltList Mp.tm (List.map Mp.outputAlphabet.invFun (bitEncode (pLen (g u))))) =
        ⟨some (.inl .takeLoop), .inl none,
          mkLStk Mg Mp (bitEncode w) [] (bitEncode (delimit (g u))).reverse [] [] (empLG Mg)
            (mkLPK1 Mp ((bitEncode (pLen (g u))).map Mp.outputAlphabet.invFun))⟩ := by
      dsimp only [liftLCfgP, haltList]; congr 1; funext j; rcases j with j | (j | j)
      · cases j <;> rfl
      · rfl
      · dsimp only [mkLStk, mkLPK1]; split_ifs with h; · subst h; rfl
        · rfl
    have s6 : lIter Mg Mp hmp.steps
          (liftLCfgP Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse
            (initList Mp.tm (List.map Mp.inputAlphabet.invFun (bitEncode (g u))))) =
        some (liftLCfgP Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse
          (haltList Mp.tm (List.map Mp.outputAlphabet.invFun (bitEncode (pLen (g u)))))) :=
      run_lMp Mg Mp (bitEncode w) (bitEncode (delimit (g u))).reverse hmp.steps _ _ hmp.evals_in_steps
    rw [hPInit, hPHalt] at s6
    obtain ⟨tTake, htTake, s7⟩ := run_lTakeLoop Mg Mp (pLen (g u)) w (bitEncode (delimit (g u))).reverse
    let outL := delimit (g u) ++ w.take (pLen (g u)).length
    have hOutRev : (bitEncode (w.take (pLen (g u)).length)).reverse ++ (bitEncode (delimit (g u))).reverse =
        (bitEncode outL).reverse := by
      dsimp only [outL, bitEncode]
      rw [bitEncode_append, List.reverse_append]
    rw [hOutRev] at s7
    have s8 := run_lEmitOut Mg Mp (bitEncode outL).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s8
    have cAll := lIter_trans Mg Mp
      (lIter_trans Mg Mp (lIter_trans Mg Mp (lIter_trans Mg Mp s1 s2) s3) (lIter_trans Mg Mp s4 s5))
      (lIter_trans Mg Mp (lIter_trans Mg Mp s6 s7) s8)
    rw [← hInit] at cAll
    have hU_le_N : (bitEncode u).length ≤ N := by omega
    have hmg_le : hmg.steps ≤ Mg.time.eval N := hmg.steps_le_m.trans (poly_eval_mono Mg.time hU_le_N)
    have hGU_enc_le : (bitEncode (g u)).length ≤ G_b := by
      have h1 := output_bitEncode_len_le Mg u
      have h2 := poly_eval_mono Mg.time hU_le_N
      have h3 := Nat.mul_le_mul_left (maxPush Mg.tm) h2
      omega
    have hGU_len : (bitEncode (g u)).length = 3 * (g u).length := bitEncode_list_len (g u)
    have hmp_le : hmp.steps ≤ Mp.time.eval G_b := hmp.steps_le_m.trans (poly_eval_mono Mp.time hGU_enc_le)
    have hP_enc_le : (bitEncode (pLen (g u))).length ≤ P_b := by
      have h1 := output_bitEncode_len_le Mp (g u)
      have h2 := poly_eval_mono Mp.time hGU_enc_le
      have h3 := Nat.mul_le_mul_left (maxPush Mp.tm) h2
      omega
    have hP_len : (bitEncode (pLen (g u))).length = 3 * (pLen (g u)).length := bitEncode_list_len (pLen (g u))
    have hOut_len : (bitEncode outL).length ≤ 2 * (bitEncode (g u)).length + 3 + (bitEncode w).length := by
      have h1 : (bitEncode outL).length = 3 * outL.length := bitEncode_list_len outL
      have h2 : outL.length = 2 * (g u).length + 1 + (w.take (pLen (g u)).length).length := by
        dsimp only [outL]; rw [List.length_append, length_delimit]
      have h3 : (w.take (pLen (g u)).length).length ≤ w.length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      omega
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def lComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun v => match undelimit v with
        | none => []
        | some (u, w) => delimit (g u) ++ w.take (pLen (g u)).length) where
  tm := lTM Mg Mp; inputAlphabet := Equiv.refl Bool; outputAlphabet := Equiv.refl Bool
  time := lTimePoly Mg Mp
  outputsFun v :=
    { steps := (l_exists_steps Mg Mp v).choose
      evals_in_steps := (l_exists_steps Mg Mp v).choose_spec.2
      steps_le_m := (l_exists_steps Mg Mp v).choose_spec.1 }

end LiftGMachine

private lemma isPolyTime_liftG {g pLen : List Bool → List Bool}
    (hg : IsPolyTime g) (hp : IsPolyTime pLen) :
    IsPolyTime (fun v => match undelimit v with
      | none => []
      | some (u, w) => delimit (g u) ++ w.take (pLen (g u)).length) := by
  rcases hg with ⟨Mg⟩; rcases hp with ⟨Mp⟩; exact ⟨lComputable Mg Mp⟩

/- 9. Main induction on `k` for `inSigma k` closure under guarded polynomial-time reductions -/

private def myInSigma : ℕ → DecisionProblem → Prop :=
  Nat.rec (fun L => L ∈ P)
    (fun _ prev L =>
      ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        prev M ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ M (delimit x ++ w) = false)

private lemma inSigma_guard_comp :
    ∀ (k : ℕ) (L : DecisionProblem) (pred : List Bool → Bool) (g : List Bool → List Bool) (pol : Bool),
      IsPolyTime pred → IsPolyTime g → myInSigma k L →
      myInSigma k (fun u => if pred u then L (g u) else pol)
  | 0, L, pred, g, pol, hpred, hg, hL =>
    isPolyTime_ite hpred (isPolyTime_comp hg hL) pol
  | k + 1, L, pred, g, pol, hpred, hg, ⟨p, M, hM, hLM⟩ => by
    obtain ⟨q, hq⟩ := isPolyTime_len_bound hg
    let pred' : List Bool → Bool := fun v =>
      match undelimit v with | none => false | some (u, _) => pred u
    let pLen : List Bool → List Bool := fun y => List.replicate (p.eval y.length) false
    let g' : List Bool → List Bool := fun v =>
      match undelimit v with
      | none => []
      | some (u, w) => delimit (g u) ++ w.take (pLen (g u)).length
    have hpred' : IsPolyTime pred' := isPolyTime_undelPred hpred
    have hg' : IsPolyTime g' := isPolyTime_liftG hg (isPolyTime_polyLen p)
    have hM' : myInSigma k (fun v => if pred' v then M (g' v) else !pol) :=
      inSigma_guard_comp k M pred' g' (!pol) hpred' hg' hM
    refine ⟨p.comp q, fun v => if pred' v then M (g' v) else !pol, hM', ?_⟩
    intro u
    dsimp only
    cases hpu : pred u with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hpol
        refine ⟨[], by simp, ?_⟩
        simp only [pred', BitstringEncoding.undelimit_delimit, hpu, Bool.false_eq_true, ↓reduceIte]
        rw [hpol]; rfl
      · rintro ⟨w, _, hw⟩
        simp only [pred', BitstringEncoding.undelimit_delimit, hpu, Bool.false_eq_true, ↓reduceIte] at hw
        cases pol <;> simp_all
    | true =>
      simp only [↓reduceIte, hLM (g u)]
      constructor
      · rintro ⟨w, hw_le, hMw⟩
        have hlen : (pLen (g u)).length = p.eval (g u).length := by simp [pLen]
        refine ⟨w, hw_le.trans (by rw [Polynomial.eval_comp]; exact poly_eval_mono p (hq u)), ?_⟩
        simp only [pred', g', BitstringEncoding.undelimit_delimit, hpu, ↓reduceIte, hlen,
          List.take_of_length_le hw_le]
        exact hMw
      · rintro ⟨w, _, hMw⟩
        have hlen : (pLen (g u)).length = p.eval (g u).length := by simp [pLen]
        simp only [pred', g', BitstringEncoding.undelimit_delimit, hpu, ↓reduceIte, hlen] at hMw
        refine ⟨w.take (p.eval (g u).length), ?_, hMw⟩
        rw [List.length_take]; exact Nat.min_le_left _ _

end OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro k L hL
  have hPred : ComplexityTheory.IsPolyTime
      (fun u : List Bool => match BitstringEncoding.undelimit u with | none => false | some (_, _) => true) :=
    OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1.isPolyTime_undelPred
      OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1.isPolyTime_constTrue
  have hG := OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1.isPolyTime_undelFst
  have hRes := OMA.PneNPR13H1R1H3R1H3R1H3R1H3R1H1.inSigma_guard_comp k L _ _ false hPred hG hL
  have heq : (fun u : List Bool =>
      if (match BitstringEncoding.undelimit u with | none => false | some (_, _) => true)
      then L (match BitstringEncoding.undelimit u with | none => [] | some (x, _) => x)
      else false) =
      (fun u : List Bool =>
        match BitstringEncoding.undelimit u with | none => false | some (x, _) => L x) := by
    funext u; cases BitstringEncoding.undelimit u <;> rfl
  rw [heq] at hRes
  exact hRes
