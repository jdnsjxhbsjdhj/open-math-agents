import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R3.H3` (`P ⊆ coNP`)

Given any polynomial-time decision problem `L : List Bool → Bool` (`IsPolyTime L`), we prove
`L ∈ coNP` (i.e., `Lᶜ ∈ NP`) with witness bound polynomial `0` and verifier `R (x, w) := !L x`.
To show `IsPolyTime R`, we lift a `TM2ComputableInPolyTime` machine `M` for `L`: on input
`delimit (bitEncode x) ++ bitEncode w`, our wrapper extracts `bitEncode x` onto `M.tm.k₀`,
drains `bitEncode w`, runs `M.tm`, negates the single output bit from `M.tm.k₁`, and halts.
-/

namespace OMA.PneNPR1H2R2H2R3H3

open Computability Turing ComplexityTheory BitstringEncoding

private inductive PPK | inp | tmp | out deriving DecidableEq

private instance : Fintype PPK :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | _ => .out
      invFun := fun | .inp => 0 | .tmp => 1 | .out => 2
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive PLab | undel | drain | revToK0 | finish deriving DecidableEq

private instance : Fintype PLab :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .undel | 1 => .drain | 2 => .revToK0 | _ => .finish
      invFun := fun | .undel => 0 | .drain => 1 | .revToK0 => 2 | .finish => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section NegProjMachine

variable {L : List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev PK := PPK ⊕ M.tm.K
private abbrev PΓ : PK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev PΛ := PLab ⊕ M.tm.Λ
private abbrev Pσ := Option Bool ⊕ M.tm.σ

private def pOpt : Pσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (PΓ M) (PΛ M) (Pσ M)
  | .push k f q =>
    .push (.inr k) (fun | .inr s => f s | .inl _ => f M.tm.initialState) (liftStmt q)
  | .peek k f q =>
    .peek (.inr k) (fun | .inr s, o => .inr (f s o) | .inl _, o => .inr (f M.tm.initialState o))
      (liftStmt q)
  | .pop k f q =>
    .pop (.inr k) (fun | .inr s, o => .inr (f s o) | .inl _, o => .inr (f M.tm.initialState o))
      (liftStmt q)
  | .load f q =>
    .load (fun | .inr s => .inr (f s) | .inl _ => .inr (f M.tm.initialState)) (liftStmt q)
  | .branch f q₁ q₂ =>
    .branch (fun | .inr s => f s | .inl _ => false) (liftStmt q₁) (liftStmt q₂)
  | .goto f =>
    .goto (fun | .inr s => .inr (f s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .finish))

private def negProjProg : PΛ M → TM2.Stmt (PΓ M) (PΛ M) (Pσ M)
  | .inl .undel =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).getD false)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .tmp) (fun v => (pOpt M v).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .undel))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drain)))
  | .inl .drain =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drain))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((pOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .finish =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => !(M.outputAlphabet.toFun c)))
      (.push (.inl .out) (fun v => (pOpt M v).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftStmt M (M.tm.m l)

private noncomputable abbrev negProjTM : FinTM2 where
  K := PK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := PΓ M
  Λ := PΛ M
  main := .inl .undel
  σ := Pσ M
  initialState := .inl none
  m := negProjProg M

private abbrev PCfg := TM2.Cfg (PΓ M) (PΛ M) (Pσ M)

private noncomputable def pStepIter (n : ℕ) (c : PCfg M) : Option (PCfg M) :=
  (fun o => Option.bind o (TM2.step (negProjProg M)))^[n] (some c)

private lemma pStepIter_succ (n : ℕ) (c₁ c₂ : PCfg M)
    (h : TM2.step (negProjProg M) c₁ = some c₂) :
    pStepIter M (n + 1) c₁ = pStepIter M n c₂ := by
  dsimp only [pStepIter]
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pStepIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : PCfg M}
    (h₁ : pStepIter M n₁ c₁ = some c₂) (h₂ : pStepIter M n₂ c₂ = some c₃) :
    pStepIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [pStepIter] at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private def mkPStk (inp tmp out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : PK M, List (PΓ M k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => sM k

private def empM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkK0Stk (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private lemma mkK0Stk_nil : mkK0Stk M [] = empM M := by
  funext k; dsimp only [mkK0Stk, empM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma update_mkPStk_inp (inp tmp out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
    Function.update (mkPStk M inp tmp out sM) (.inl .inp) inp' = mkPStk M inp' tmp out sM := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPStk]
  · simp [Function.update, mkPStk]

private lemma update_mkPStk_tmp (inp tmp out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
    Function.update (mkPStk M inp tmp out sM) (.inl .tmp) tmp' = mkPStk M inp tmp' out sM := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPStk]
  · simp [Function.update, mkPStk]

private lemma update_mkPStk_out (inp tmp out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
    Function.update (mkPStk M inp tmp out sM) (.inl .out) out' = mkPStk M inp tmp out' sM := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPStk]
  · simp [Function.update, mkPStk]

private lemma update_mkPStk_inr (inp tmp out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
    let : DecidableEq M.tm.K := M.tm.kDecidableEq
    Function.update (mkPStk M inp tmp out sM) (.inr k) v =
      mkPStk M inp tmp out (Function.update sM k v) := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkPStk]
  · simp only [Function.update, mkPStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private lemma run_undel (rest : List Bool) :
    ∀ (xs acc : List Bool),
      pStepIter M (xs.length + 1)
        ⟨some (.inl .undel), .inl none, mkPStk M (delimit xs ++ rest) acc [] (empM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkPStk M rest (xs.reverse ++ acc) [] (empM M)⟩ := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ M 0 _ _ ?_
    simp [TM2.step, negProjProg, TM2.stepAux, mkPStk, delimit, pOpt, update_mkPStk_inp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (negProjProg M)
        ⟨some (.inl .undel), .inl none, mkPStk M (delimit (b :: t) ++ rest) acc [] (empM M)⟩ =
      some ⟨some (.inl .undel), .inl none, mkPStk M (delimit t ++ rest) (b :: acc) [] (empM M)⟩ := by
      simp [TM2.step, negProjProg, TM2.stepAux, mkPStk, delimit, pOpt,
        update_mkPStk_inp, update_mkPStk_tmp]
    rw [pStepIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drain (acc : List Bool) :
    ∀ ys : List Bool,
      pStepIter M (ys.length + 1)
        ⟨some (.inl .drain), .inl none, mkPStk M ys acc [] (empM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkPStk M [] acc [] (empM M)⟩ := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  intro ys; induction ys with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine pStepIter_succ M 0 _ _ ?_
    simp [TM2.step, negProjProg, TM2.stepAux, mkPStk, pOpt, update_mkPStk_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (negProjProg M)
        ⟨some (.inl .drain), .inl none, mkPStk M (b :: t) acc [] (empM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkPStk M t acc [] (empM M)⟩ := by
      simp [TM2.step, negProjProg, TM2.stepAux, mkPStk, pOpt, update_mkPStk_inp]
    rw [pStepIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_revToK0 :
    ∀ (xs acc : List Bool),
      pStepIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkPStk M [] xs [] (mkK0Stk M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkPStk M [] [] [] (mkK0Stk M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pStepIter_succ M 0 _ _ ?_
    simp [TM2.step, negProjProg, TM2.stepAux, mkPStk, pOpt, update_mkPStk_tmp]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hupd : Function.update (mkK0Stk M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkK0Stk M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkK0Stk M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkK0Stk]
      · simp [Function.update, mkK0Stk, h]
    have hst : TM2.step (negProjProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkPStk M [] (b :: t) [] (mkK0Stk M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkPStk M [] t [] (mkK0Stk M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, negProjProg, TM2.stepAux, mkPStk, List.head?_cons, List.tail_cons,
        pOpt, Option.isSome_some, cond_true, Option.getD_some,
        update_mkPStk_tmp, update_mkPStk_inr, hupd]
    rw [pStepIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftCfg (c : M.tm.Cfg) : PCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkPStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl .finish), .inl none, mkPStk M [] [] [] c.stk⟩

private lemma stepAux_lift (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftStmt M q) (.inr v) (mkPStk M [] [] [] S) =
      liftCfg M (TM2.stepAux q v S) := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  induction q with
  | push k f q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkPStk, update_mkPStk_inr]; exact ih v _
  | peek k f q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkPStk]; exact ih _ S
  | pop k f q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux, mkPStk, update_mkPStk_inr]; exact ih _ _
  | load f q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]; exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftStmt, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_M_iter :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      pStepIter M t (liftCfg M c₁) = some (liftCfg M c₂) := by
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
      have hst : TM2.step (negProjProg M) (liftCfg M ⟨some l, v, S⟩) =
          some (liftCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftCfg, TM2.step, negProjProg]
        exact congrArg some (stepAux_lift M (M.tm.m l) v S)
      rw [pStepIter_succ M t _ _ hst]
      exact ih (TM2.stepAux (M.tm.m l) v S) c₂ h

private lemma step_finish (b : Bool) :
    pStepIter M 1
      (liftCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [b]))) =
    some (haltList (negProjTM M) (List.map (Equiv.refl Bool).invFun [!b])) := by
  let : DecidableEq (PK M) := (negProjTM M).kDecidableEq
  let : DecidableEq M.tm.K := M.tm.kDecidableEq
  refine pStepIter_succ M 0 _ _ ?_
  simp only [liftCfg, haltList, TM2.step, negProjProg, TM2.stepAux, mkPStk, dite_true,
    List.map_cons, List.map_nil, pOpt, update_mkPStk_inr, update_mkPStk_out]
  congr 2; funext j; rcases j with j | j
  · cases j <;> simp [mkPStk]
  · by_cases h : j = M.tm.k₁
    · subst h; simp [mkPStk, Function.update]
    · simp [mkPStk, Function.update, h]

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private noncomputable def negProjComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun p : List Bool × List Bool => !L p.1) where
  tm := negProjTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 3 + M.time
  outputsFun p := by
    rcases p with ⟨x, w⟩
    let bx := (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode x
    let bw := (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode w
    have hEnc : (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode (x, w) =
        delimit bx ++ bw := rfl
    have hInit : initList (negProjTM M) (List.map (Equiv.refl Bool).invFun (delimit bx ++ bw)) =
        ⟨some (.inl .undel), .inl none, mkPStk M (delimit bx ++ bw) [] [] (empM M)⟩ := by
      dsimp only [initList, negProjTM]; congr 1; funext j; rcases j with j | j
      · cases j <;> simp [mkPStk]
      · simp [mkPStk, empM]
    have s1 := run_undel M bw bx []
    simp only [List.append_nil] at s1
    have s2 := run_drain M bx.reverse bw
    have s3 := run_revToK0 M bx.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
      mkK0Stk_nil] at s3
    let hm := M.outputsFun x
    have hMInit : liftCfg M (initList M.tm (List.map M.inputAlphabet.invFun bx)) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState,
          mkPStk M [] [] [] (mkK0Stk M (bx.map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftCfg, initList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkPStk, mkK0Stk]; split_ifs with h
        · subst h; rfl
        · rfl
    have s4 := run_M_iter M hm.steps _ _ hm.evals_in_steps
    rw [hMInit] at s4
    have s5 := step_finish M (L x)
    have cAll := pStepIter_trans M (pStepIter_trans M (pStepIter_trans M s1 s2) s3)
      (pStepIter_trans M s4 s5)
    rw [← hInit] at cAll
    have hLen : (delimit bx ++ bw).length = 2 * bx.length + 1 + bw.length := by
      simp [List.length_append, length_delimit]
    have hMono : M.time.eval bx.length ≤ M.time.eval (delimit bx ++ bw).length :=
      poly_eval_mono M.time (by omega)
    have hm_le : hm.steps ≤ M.time.eval bx.length := hm.steps_le_m
    refine
      { steps := bx.length + 1 + (bw.length + 1) + (bx.length + 1) + (hm.steps + 1)
        evals_in_steps := cAll
        steps_le_m := by
          simp only [hEnc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          omega }

end NegProjMachine

end OMA.PneNPR1H2R2H2R3H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R3.H3 := by
  intro L ⟨M⟩
  refine ⟨0, fun p => !L p.1, ⟨OMA.PneNPR1H2R2H2R3H3.negProjComputable M⟩, fun x => ?_⟩
  simp only [Pi.compl_apply, Polynomial.eval_zero, Nat.le_zero, List.length_eq_zero_iff]
  have hcb : (L x)ᶜ = !L x := by cases L x <;> rfl
  rw [hcb]
  exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
