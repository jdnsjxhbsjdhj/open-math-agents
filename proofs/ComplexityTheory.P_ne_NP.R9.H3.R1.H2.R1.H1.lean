import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H1`

We prove both polynomial-time closure properties required by
`OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1.H1`:
1. `IsPolyTime L → IsPolyTime Lᶜ` (composing the output alphabet equivalence of a `FinTM2`
   decider for `L` with Boolean negation).
2. `IsPolyTime L → ∃ M, IsPolyTime M ∧ ∀ x w, M (delimit x ++ w) = !L x` (lifting a `FinTM2`
   decider for `L` behind a streaming undelimiter that parses `bitEncode (delimit x ++ w)` in
   3-bit blocks, writes `bitEncode x` onto `M.tm.k₀`, simulates `M`, and negates the output bit).
-/

namespace OMA.PneNPR9H3R1H2R1H1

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

/- Part 1: Complementation closure `IsPolyTime L → IsPolyTime Lᶜ` -/

private def boolNotEquiv : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private noncomputable def complComputable {L : DecisionProblem}
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L) :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode Lᶜ where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet.trans boolNotEquiv
  time := M.time
  outputsFun x := by
    let hm := M.outputsFun x
    have hEq :
        List.map (M.outputAlphabet.trans boolNotEquiv).invFun
          ((BitstringEncoding.toEncoding : Encoding Bool Bool).encode (Lᶜ x)) =
        List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding : Encoding Bool Bool).encode (L x)) := by
      change [M.outputAlphabet.invFun (!(!L x))] = [M.outputAlphabet.invFun (L x)]
      simp
    exact
      { steps := hm.steps
        evals_in_steps := by rw [hEq]; exact hm.evals_in_steps
        steps_le_m := hm.steps_le_m }

/- Part 2: Delimited projection + negation `M (delimit x ++ w) = !L x` -/

private def undel : List Bool → List Bool
  | true :: b :: rest => b :: undel rest
  | _ => []

private lemma undel_delimit_append (x w : List Bool) : undel (delimit x ++ w) = x := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change b :: undel (delimit t ++ w) = b :: t
    rw [ih]

private lemma undel_len_le : ∀ z : List Bool, (undel z).length ≤ z.length := by
  intro z
  match z with
  | [] => simp [undel]
  | [a] => simp [undel]
  | false :: _ :: _ => simp [undel]
  | true :: _ :: rest =>
    simp only [undel, List.length_cons]
    have ih := undel_len_le rest
    omega

private lemma bitEncode_list_len (xs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs).length =
    3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private inductive UPK | inp | tmp | out deriving DecidableEq

private instance : Fintype UPK :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | _ => .out
      invFun := fun | .inp => 0 | .tmp => 1 | .out => 2
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive ULab | undel | readBit | drain | revToK0 | finish deriving DecidableEq

private instance : Fintype ULab :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.1 with
        | 0 => .undel | 1 => .readBit | 2 => .drain | 3 => .revToK0 | _ => .finish
      invFun := fun
        | .undel => 0 | .readBit => 1 | .drain => 2 | .revToK0 => 3 | .finish => 4
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section UndelNeg

variable {L : DecisionProblem}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev UK := UPK ⊕ M.tm.K
private abbrev UΓ : UK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev UΛ := ULab ⊕ M.tm.Λ
private abbrev Uσ := Option Bool ⊕ M.tm.σ

private def uOpt : Uσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def mkUStk (inp tmp out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : UK M, List (UΓ M k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => sM k

private def empUM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkUK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private lemma mkUK0_nil : mkUK0 M [] = empUM M := by
  funext k; dsimp only [mkUK0, empUM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma uupd_inp (inp tmp out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkUStk M inp tmp out sM) (.inl .inp) inp' = mkUStk M inp' tmp out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkUStk]
  · simp [Function.update, mkUStk]

private lemma uupd_tmp (inp tmp out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkUStk M inp tmp out sM) (.inl .tmp) tmp' = mkUStk M inp tmp' out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkUStk]
  · simp [Function.update, mkUStk]

private lemma uupd_out (inp tmp out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkUStk M inp tmp out sM) (.inl .out) out' = mkUStk M inp tmp out' sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkUStk]
  · simp [Function.update, mkUStk]

private lemma uupd_inr (inp tmp out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkUStk M inp tmp out sM) (.inr k) v =
      mkUStk M inp tmp out (Function.update sM k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkUStk]
  · simp only [Function.update, mkUStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private def liftUStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (UΓ M) (UΛ M) (Uσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftUStmt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftUStmt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftUStmt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftUStmt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftUStmt q₁) (liftUStmt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .finish))

private def undelProg : UΛ M → TM2.Stmt (UΓ M) (UΛ M) (Uσ M)
  | .inl .undel =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (uOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.pop (.inl .inp) (fun v _ => v)
            (.branch (fun v => (uOpt M v).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .readBit))
              (.load (fun _ => .inl none) (.goto fun _ => .inl .drain)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .readBit =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (uOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.pop (.inl .inp) (fun v _ => v)
            (.push (.inl .tmp) (fun _ => true)
              (.push (.inl .tmp) (fun v => (uOpt M v).getD false)
                (.push (.inl .tmp) (fun _ => false)
                  (.load (fun _ => .inl none) (.goto fun _ => .inl .undel)))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .drain =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (uOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drain))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (uOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((uOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .finish =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => !(M.outputAlphabet.toFun c)))
      (.push (.inl .out) (fun v => (uOpt M v).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftUStmt M (M.tm.m l)

private noncomputable abbrev undelTM : FinTM2 where
  K := UK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := UΓ M
  Λ := UΛ M
  main := .inl .undel
  σ := Uσ M
  initialState := .inl none
  m := undelProg M

private abbrev UCfg := TM2.Cfg (UΓ M) (UΛ M) (Uσ M)

private noncomputable def uIter (n : ℕ) (c : UCfg M) : Option (UCfg M) :=
  (fun o => Option.bind o (TM2.step (undelProg M)))^[n] (some c)

private lemma uIter_succ (n : ℕ) (c₁ c₂ : UCfg M) (h : TM2.step (undelProg M) c₁ = some c₂) :
    uIter M (n + 1) c₁ = uIter M n c₂ := by
  dsimp only [uIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma uIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : UCfg M}
    (h₁ : uIter M n₁ c₁ = some c₂) (h₂ : uIter M n₂ c₂ = some c₃) :
    uIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [uIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_uDrain (acc : List Bool) :
    ∀ ys : List Bool,
      uIter M (ys.length + 1) ⟨some (.inl .drain), .inl none, mkUStk M ys acc [] (empUM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkUStk M [] acc [] (empUM M)⟩ := by
  intro ys; induction ys with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (undelProg M)
        ⟨some (.inl .drain), .inl none, mkUStk M (b :: t) acc [] (empUM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkUStk M t acc [] (empUM M)⟩ := by
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    rw [uIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_uUndel :
    ∀ (z acc : List Bool),
      ∃ t ≤ 3 * z.length + 2,
        uIter M t ⟨some (.inl .undel), .inl none, mkUStk M (bitEncode z) acc [] (empUM M)⟩ =
        some ⟨some (.inl .revToK0), .inl none,
          mkUStk M [] ((bitEncode (undel z)).reverse ++ acc) [] (empUM M)⟩ := by
  intro z
  match z with
  | [] =>
    intro acc
    refine ⟨1, by omega, ?_⟩
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, undel, bitEncode, bitEncode_list_nil]
  | [false] =>
    intro acc
    have s1 : uIter M 1
        ⟨some (.inl .undel), .inl none, mkUStk M [true, false, false] acc [] (empUM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkUStk M [] acc [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 := run_uDrain M acc []
    refine ⟨1 + 1, by simp, uIter_trans M s1 s2⟩
  | [true] =>
    intro acc
    have s1 : uIter M 1
        ⟨some (.inl .undel), .inl none, mkUStk M [true, true, false] acc [] (empUM M)⟩ =
      some ⟨some (.inl .readBit), .inl none, mkUStk M [] acc [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1
        ⟨some (.inl .readBit), .inl none, mkUStk M [] acc [] (empUM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkUStk M [] acc [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    refine ⟨1 + 1, by simp, uIter_trans M s1 s2⟩
  | false :: c :: rest =>
    intro acc
    have s1 : uIter M 1
        ⟨some (.inl .undel), .inl none,
          mkUStk M (true :: false :: false :: bitEncode (c :: rest)) acc [] (empUM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkUStk M (bitEncode (c :: rest)) acc [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 := run_uDrain M acc (bitEncode (c :: rest))
    have hlen : (bitEncode (c :: rest)).length = 3 * (c :: rest).length := bitEncode_list_len _
    refine ⟨1 + ((bitEncode (c :: rest)).length + 1), by simp only [hlen, List.length_cons]; omega,
      uIter_trans M s1 s2⟩
  | true :: b :: rest =>
    intro acc
    have s1 : uIter M 1
        ⟨some (.inl .undel), .inl none,
          mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode rest) acc [] (empUM M)⟩ =
      some ⟨some (.inl .readBit), .inl none,
          mkUStk M (true :: b :: false :: bitEncode rest) acc [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1
        ⟨some (.inl .readBit), .inl none,
          mkUStk M (true :: b :: false :: bitEncode rest) acc [] (empUM M)⟩ =
      some ⟨some (.inl .undel), .inl none,
          mkUStk M (bitEncode rest) (false :: b :: true :: acc) [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_tmp]
    obtain ⟨t, ht_le, ht_run⟩ := run_uUndel rest (false :: b :: true :: acc)
    refine ⟨1 + 1 + t, by simp only [List.length_cons]; omega, ?_⟩
    have hrev : (bitEncode (undel (true :: b :: rest))).reverse ++ acc =
        (bitEncode (undel rest)).reverse ++ (false :: b :: true :: acc) := by
      simp [undel, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
    rw [hrev, bitEncode, bitEncode_list_cons, bitEncode_list_cons]
    exact uIter_trans M (uIter_trans M s1 s2) ht_run

private lemma run_uRevToK0 :
    ∀ (xs acc : List Bool),
      uIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none, mkUStk M [] xs [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkUStk M [] [] [] (mkUK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, undelProg, TM2.stepAux, mkUStk, uOpt, uupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkUK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkUK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkUK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkUK0]
      · simp [Function.update, mkUK0, h]
    have hst : TM2.step (undelProg M)
        ⟨some (.inl .revToK0), .inl none, mkUStk M [] (b :: t) [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkUStk M [] t [] (mkUK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, undelProg, TM2.stepAux, mkUStk, List.head?_cons, List.tail_cons,
        uOpt, Option.isSome_some, cond_true, Option.getD_some, uupd_tmp, uupd_inr, hupd]
    rw [uIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftUCfg (c : M.tm.Cfg) : UCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkUStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl .finish), .inl none, mkUStk M [] [] [] c.stk⟩

private lemma stepAux_liftU (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftUStmt M q) (.inr v) (mkUStk M [] [] [] S) =
      liftUCfg M (TM2.stepAux q v S) := by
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
      have hst : TM2.step (undelProg M) (liftUCfg M ⟨some l, v, S⟩) =
          some (liftUCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftUCfg, TM2.step, undelProg]
        exact congrArg some (stepAux_liftU M (M.tm.m l) v S)
      rw [uIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_uFinish (b : Bool) :
    uIter M 1 (liftUCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [b]))) =
    some (haltList (undelTM M) (List.map (Equiv.refl Bool).invFun [!b])) := by
  refine uIter_succ M 0 _ _ ?_
  simp only [liftUCfg, haltList, TM2.step, undelProg, TM2.stepAux, mkUStk, dite_true,
    List.map_cons, List.map_nil, uOpt, uupd_inr, uupd_out]
  congr 2; funext j; rcases j with j | j
  · cases j <;> simp [mkUStk]
  · by_cases h : j = M.tm.k₁
    · subst h; simp [mkUStk, Function.update]
    · simp [mkUStk, Function.update, h]

private lemma undelNeg_exists_steps (z : List Bool) :
    ∃ t ≤ (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + M.time).eval (bitEncode z).length,
      uIter M t (initList (undelTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
      some (haltList (undelTM M) (List.map (Equiv.refl Bool).invFun [!L (undel z)])) := by
  have hInit : initList (undelTM M) (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
      ⟨some (.inl .undel), .inl none, mkUStk M (bitEncode z) [] [] (empUM M)⟩ := by
    dsimp only [initList, undelTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk]
    · simp [mkUStk, empUM]
  obtain ⟨t₁, ht₁_le, s1⟩ := run_uUndel M z []
  simp only [List.append_nil] at s1
  have s2 := run_uRevToK0 M (bitEncode (undel z)).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkUK0_nil] at s2
  let hm := M.outputsFun (undel z)
  have hMInit : liftUCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode (undel z)))) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkUStk M [] [] [] (mkUK0 M ((bitEncode (undel z)).map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftUCfg, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkUStk, mkUK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have s3 := run_uM M hm.steps _ _ hm.evals_in_steps
  dsimp only [bitEncode] at hMInit
  rw [hMInit] at s3
  have s4 := step_uFinish M (L (undel z))
  have cAll := uIter_trans M (uIter_trans M (uIter_trans M s1 s2) s3) s4
  rw [← hInit] at cAll
  have hlenZ : (bitEncode z).length = 3 * z.length := bitEncode_list_len z
  have hlenU : (bitEncode (undel z)).length = 3 * (undel z).length := bitEncode_list_len (undel z)
  have hU_le_Z : (bitEncode (undel z)).length ≤ (bitEncode z).length := by
    have := undel_len_le z; omega
  have hMono : M.time.eval (bitEncode (undel z)).length ≤ M.time.eval (bitEncode z).length :=
    poly_eval_mono M.time hU_le_Z
  have hm_le : hm.steps ≤ M.time.eval (bitEncode (undel z)).length := hm.steps_le_m
  refine ⟨t₁ + ((bitEncode (undel z)).length + 1) + hm.steps + 1, ?_, cAll⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private noncomputable def undelNegComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun z : List Bool => !L (undel z)) where
  tm := undelTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + M.time
  outputsFun z :=
    { steps := (undelNeg_exists_steps M z).choose
      evals_in_steps := (undelNeg_exists_steps M z).choose_spec.2
      steps_le_m := (undelNeg_exists_steps M z).choose_spec.1 }

end UndelNeg

end OMA.PneNPR9H3R1H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro L ⟨M⟩
    exact ⟨OMA.PneNPR9H3R1H2R1H1.complComputable M⟩
  · intro L ⟨M⟩
    exact ⟨fun z => !L (OMA.PneNPR9H3R1H2R1H1.undel z),
           ⟨OMA.PneNPR9H3R1H2R1H1.undelNegComputable M⟩,
           fun x w => by dsimp only; rw [OMA.PneNPR9H3R1H2R1H1.undel_delimit_append]⟩
