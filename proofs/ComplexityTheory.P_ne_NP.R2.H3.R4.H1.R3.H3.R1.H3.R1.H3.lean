import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1.H3`

Given a polynomial-time `FinTM2` computing `h : ((List Bool × List Bool) × List Bool) → List Bool`,
we construct a polynomial-time `FinTM2` computing
`arg ↦ (h (arg.1, (arg.2 ++ (true :: List.replicate (arg.2.length + 1) false)) ++ List.replicate (arg.2.length + 1) false)).dropLast`:
1. Copy the delimited prefix `delimit (bitEncode arg.1)` verbatim to `.tmp`.
2. Copy `bitEncode arg.2` to `.tmp` while counting `arg.2.length` on `.cnt`, then append
   `bitEncode true` and `2 * (arg.2.length + 1)` copies of `bitEncode false`.
3. Reverse `.tmp` onto `M.tm.k₀` and simulate `M`.
4. Reverse `M.tm.k₁` onto `.tmp`, drop the top 3 bits (corresponding to the last element of the
   output list, or leaving `[]` if empty), and reverse `.tmp` onto `.out`.
-/

namespace OMA.PneNPR2R3H3R1H3R1H3

open Computability Turing ComplexityTheory BitstringEncoding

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

private lemma repF_len (n : ℕ) : (repF n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repF, ih]; omega

private lemma drop3_reverse_bitEncode (zs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode zs).reverse.drop 3 =
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode zs.dropLast).reverse := by
  induction zs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre b _ =>
    rw [List.dropLast_concat, bitEncode_append]
    simp [bitEncode_list_cons, bitEncode_list_nil]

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

private def myEncode (y : List Bool) : List Bool :=
  let b := y.length + 1
  (y ++ (true :: List.replicate b false)) ++ List.replicate b false

private def myInvFun (h : ((List Bool × List Bool) × List Bool) → List Bool)
    (arg : (List Bool × List Bool) × List Bool) : List Bool :=
  (h (arg.1, myEncode arg.2)).dropLast

private inductive IPK | inp | tmp | cnt | out deriving DecidableEq

private instance : Fintype IPK :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .inp | 1 => .tmp | 2 => .cnt | _ => .out
      invFun := fun | .inp => 0 | .tmp => 1 | .cnt => 2 | .out => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive ILab | copyDel | copyY | emitZeros | revToK0 | revK1 | drop3 | emitOut
  deriving DecidableEq

private instance : Fintype ILab :=
  Fintype.ofEquiv (Fin 7)
    { toFun := fun i => match i.1 with
        | 0 => .copyDel | 1 => .copyY | 2 => .emitZeros | 3 => .revToK0
        | 4 => .revK1 | 5 => .drop3 | _ => .emitOut
      invFun := fun
        | .copyDel => 0 | .copyY => 1 | .emitZeros => 2 | .revToK0 => 3
        | .revK1 => 4 | .drop3 => 5 | .emitOut => 6
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section InvMachine

variable {h : ((List Bool × List Bool) × List Bool) → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding ((List Bool × List Bool) × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode h)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev IK := IPK ⊕ M.tm.K
private abbrev IΓ : IK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev IΛ := ILab ⊕ M.tm.Λ
private abbrev Iσ := Option Bool ⊕ M.tm.σ

private def iOpt : Iσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def mkIStk (inp tmp cnt out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : IK M, List (IΓ M k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .cnt => cnt
  | .inl .out => out
  | .inr k => sM k

private def empIM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkIK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkIK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkIK0_nil : mkIK0 M [] = empIM M := by
  funext k; dsimp only [mkIK0, empIM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkIK1_nil : mkIK1 M [] = empIM M := by
  funext k; dsimp only [mkIK1, empIM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkIK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkIK1 M xs M.tm.k₁ = xs := by
  simp [mkIK1]

private lemma upd_mkIK1 (xs ys : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkIK1 M xs) M.tm.k₁ ys = mkIK1 M ys := by
  funext j; by_cases h : j = M.tm.k₁
  · subst h; simp [Function.update, mkIK1]
  · simp [Function.update, mkIK1, h]

private lemma iupd_inp (inp tmp cnt out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkIStk M inp tmp cnt out sM) (.inl .inp) inp' =
      mkIStk M inp' tmp cnt out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkIStk]
  · simp [Function.update, mkIStk]

private lemma iupd_tmp (inp tmp cnt out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkIStk M inp tmp cnt out sM) (.inl .tmp) tmp' =
      mkIStk M inp tmp' cnt out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkIStk]
  · simp [Function.update, mkIStk]

private lemma iupd_cnt (inp tmp cnt out cnt' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkIStk M inp tmp cnt out sM) (.inl .cnt) cnt' =
      mkIStk M inp tmp cnt' out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkIStk]
  · simp [Function.update, mkIStk]

private lemma iupd_out (inp tmp cnt out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkIStk M inp tmp cnt out sM) (.inl .out) out' =
      mkIStk M inp tmp cnt out' sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkIStk]
  · simp [Function.update, mkIStk]

private lemma iupd_inr (inp tmp cnt out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkIStk M inp tmp cnt out sM) (.inr k) v =
      mkIStk M inp tmp cnt out (Function.update sM k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkIStk]
  · simp only [Function.update, mkIStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private def liftIStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftIStmt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftIStmt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftIStmt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftIStmt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftIStmt q₁) (liftIStmt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .revK1))

private def invProg : IΛ M → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .inl .copyDel =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (iOpt M v).getD false)
        (.push (.inl .tmp) (fun _ => true)
          (.pop (.inl .inp) (fun _ o => .inl o)
            (.push (.inl .tmp) (fun v => (iOpt M v).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .copyDel)))))
        (.push (.inl .tmp) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyY))))
  | .inl .copyY =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (iOpt M v).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.pop (.inl .inp) (fun _ o => .inl o)
            (.push (.inl .tmp) (fun v => (iOpt M v).getD false)
              (.pop (.inl .inp) (fun _ _ => .inl none)
                (.push (.inl .tmp) (fun _ => false)
                  (.push (.inl .cnt) (fun _ => true)
                    (.goto fun _ => .inl .copyY)))))))
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inl .tmp) (fun _ => true)
            (.push (.inl .tmp) (fun _ => false)
              (.push (.inl .tmp) (fun _ => true)
                (.push (.inl .tmp) (fun _ => false)
                  (.push (.inl .tmp) (fun _ => false)
                    (.push (.inl .tmp) (fun _ => true)
                      (.push (.inl .tmp) (fun _ => false)
                        (.push (.inl .tmp) (fun _ => false)
                          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitZeros))))))))))))
  | .inl .emitZeros =>
    .pop (.inl .cnt) (fun _ o => .inl o)
      (.branch (fun v => (iOpt M v).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inl .tmp) (fun _ => false)
            (.push (.inl .tmp) (fun _ => false)
              (.push (.inl .tmp) (fun _ => true)
                (.push (.inl .tmp) (fun _ => false)
                  (.push (.inl .tmp) (fun _ => false)
                    (.load (fun _ => .inl none) (.goto fun _ => .inl .emitZeros))))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (iOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((iOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .revK1 =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
      (.branch (fun v => (iOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (iOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revK1)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drop3)))
  | .inl .drop3 =>
    .pop (.inl .tmp) (fun _ _ => .inl none)
      (.pop (.inl .tmp) (fun _ _ => .inl none)
        (.pop (.inl .tmp) (fun _ _ => .inl none)
          (.goto fun _ => .inl .emitOut)))
  | .inl .emitOut =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (iOpt M v).isSome)
        (.push (.inl .out) (fun v => (iOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftIStmt M (M.tm.m l)

private noncomputable abbrev invTM : FinTM2 where
  K := IK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := IΓ M
  Λ := IΛ M
  main := .inl .copyDel
  σ := Iσ M
  initialState := .inl none
  m := invProg M

private abbrev ICfg := TM2.Cfg (IΓ M) (IΛ M) (Iσ M)

private noncomputable def iIter (n : ℕ) (c : ICfg M) : Option (ICfg M) :=
  (fun o => Option.bind o (TM2.step (invProg M)))^[n] (some c)

private lemma iIter_succ (n : ℕ) (c₁ c₂ : ICfg M) (h : TM2.step (invProg M) c₁ = some c₂) :
    iIter M (n + 1) c₁ = iIter M n c₂ := by
  dsimp only [iIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma iIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : ICfg M}
    (h₁ : iIter M n₁ c₁ = some c₂) (h₂ : iIter M n₂ c₂ = some c₃) :
    iIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [iIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_copyDel (rest : List Bool) :
    ∀ (xs acc : List Bool),
      iIter M (xs.length + 1)
        ⟨some (.inl .copyDel), .inl none, mkIStk M (delimit xs ++ rest) acc [] [] (empIM M)⟩ =
      some ⟨some (.inl .copyY), .inl none,
        mkIStk M rest ((delimit xs).reverse ++ acc) [] [] (empIM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iIter_succ M 0 _ _ ?_
    simp [TM2.step, invProg, TM2.stepAux, mkIStk, delimit, iOpt, iupd_inp, iupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (invProg M)
        ⟨some (.inl .copyDel), .inl none, mkIStk M (delimit (b :: t) ++ rest) acc [] [] (empIM M)⟩ =
      some ⟨some (.inl .copyDel), .inl none,
        mkIStk M (delimit t ++ rest) (b :: true :: acc) [] [] (empIM M)⟩ := by
      simp [TM2.step, invProg, TM2.stepAux, mkIStk, delimit, iOpt, iupd_inp, iupd_tmp]
    rw [iIter_succ M (t.length + 1) _ _ hst, ih (b :: true :: acc)]
    simp [delimit, List.reverse_cons, List.append_assoc]

private lemma run_copyY :
    ∀ (y acc cnt : List Bool),
      iIter M (y.length + 1)
        ⟨some (.inl .copyY), .inl none, mkIStk M (bitEncode y) acc cnt [] (empIM M)⟩ =
      some ⟨some (.inl .emitZeros), .inl none,
        mkIStk M []
          ((repF 2).reverse ++ [false, true, true] ++ (bitEncode y).reverse ++ acc)
          (List.replicate y.length true ++ cnt) [] (empIM M)⟩ := by
  intro y; induction y with
  | nil =>
    intro acc cnt
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iIter_succ M 0 _ _ ?_
    simp [TM2.step, invProg, TM2.stepAux, mkIStk, bitEncode, bitEncode_list_nil,
      repF, iOpt, iupd_inp, iupd_tmp]
  | cons b t ih =>
    intro acc cnt; rw [List.length_cons]
    have hst : TM2.step (invProg M)
        ⟨some (.inl .copyY), .inl none, mkIStk M (bitEncode (b :: t)) acc cnt [] (empIM M)⟩ =
      some ⟨some (.inl .copyY), .inl none,
        mkIStk M (bitEncode t) (false :: b :: true :: acc) (true :: cnt) [] (empIM M)⟩ := by
      simp [TM2.step, invProg, TM2.stepAux, mkIStk, bitEncode, bitEncode_list_cons,
        iOpt, iupd_inp, iupd_tmp, iupd_cnt]
    rw [iIter_succ M (t.length + 1) _ _ hst, ih (false :: b :: true :: acc) (true :: cnt)]
    simp only [bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkIStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_emitZeros :
    ∀ (n : ℕ) (acc : List Bool),
      iIter M (n + 1)
        ⟨some (.inl .emitZeros), .inl none, mkIStk M [] acc (List.replicate n true) [] (empIM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkIStk M [] ((repF (2 * n)).reverse ++ acc) [] [] (empIM M)⟩ := by
  intro n; induction n with
  | zero =>
    intro acc
    refine iIter_succ M 0 _ _ ?_
    simp [TM2.step, invProg, TM2.stepAux, mkIStk, repF, iOpt, iupd_cnt]
  | succ n ih =>
    intro acc
    have hst : TM2.step (invProg M)
        ⟨some (.inl .emitZeros), .inl none,
          mkIStk M [] acc (List.replicate (n + 1) true) [] (empIM M)⟩ =
      some ⟨some (.inl .emitZeros), .inl none,
        mkIStk M [] (false :: false :: true :: false :: false :: true :: acc)
          (List.replicate n true) [] (empIM M)⟩ := by
      simp [TM2.step, invProg, TM2.stepAux, mkIStk, List.replicate_succ, iOpt, iupd_cnt, iupd_tmp]
    rw [iIter_succ M (n + 1) _ _ hst, ih]
    have hrep : (repF (2 * (n + 1))).reverse =
        (repF (2 * n)).reverse ++ [false, false, true, false, false, true] := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, repF_add, List.reverse_append]
      rfl
    rw [hrep, List.append_assoc]
    rfl

private lemma run_iRevToK0 :
    ∀ (xs acc : List Bool),
      iIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkIStk M [] xs [] [] (mkIK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkIStk M [] [] [] [] (mkIK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iIter_succ M 0 _ _ ?_
    simp [TM2.step, invProg, TM2.stepAux, mkIStk, iOpt, iupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkIK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkIK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkIK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkIK0]
      · simp [Function.update, mkIK0, h]
    have hst : TM2.step (invProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkIStk M [] (b :: t) [] [] (mkIK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkIStk M [] t [] [] (mkIK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, invProg, TM2.stepAux, mkIStk, List.head?_cons, List.tail_cons,
        iOpt, Option.isSome_some, cond_true, Option.getD_some, iupd_tmp, iupd_inr, hupd]
    rw [iIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftICfg (c : M.tm.Cfg) : ICfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkIStk M [] [] [] [] c.stk⟩
  | none => ⟨some (.inl .revK1), .inl none, mkIStk M [] [] [] [] c.stk⟩

private lemma stepAux_liftI (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftIStmt M q) (.inr v) (mkIStk M [] [] [] [] S) =
      liftICfg M (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftIStmt, TM2.stepAux, mkIStk, iupd_inr]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftIStmt, TM2.stepAux, mkIStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftIStmt, TM2.stepAux, mkIStk, iupd_inr]; exact ih _ _
  | load g q ih => intro v S; simp only [liftIStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftIStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_iM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      iIter M t (liftICfg M c₁) = some (liftICfg M c₂) := by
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
      have hst : TM2.step (invProg M) (liftICfg M ⟨some l, v, S⟩) =
          some (liftICfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftICfg, TM2.step, invProg]
        exact congrArg some (stepAux_liftI M (M.tm.m l) v S)
      rw [iIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma run_iRevK1 :
    ∀ (xs acc : List Bool),
      iIter M (xs.length + 1)
        ⟨some (.inl .revK1), .inl none,
          mkIStk M [] acc [] [] (mkIK1 M (xs.map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .drop3), .inl none,
        mkIStk M [] (xs.reverse ++ acc) [] [] (empIM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iIter_succ M 0 _ _ ?_
    simp only [TM2.step, invProg, TM2.stepAux, mkIStk, List.map_nil, mkIK1_nil, empIM,
      List.head?_nil, List.tail_nil, Option.map_none, iOpt, Option.isSome_none, cond_false, iupd_inr]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkIStk, Function.update, empIM]
      · simp [mkIStk, Function.update, empIM, h]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (invProg M)
        ⟨some (.inl .revK1), .inl none,
          mkIStk M [] acc [] [] (mkIK1 M ((b :: t).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revK1), .inl none,
        mkIStk M [] (b :: acc) [] [] (mkIK1 M (t.map M.outputAlphabet.invFun))⟩ := by
      simp [TM2.step, invProg, TM2.stepAux, mkIStk, iOpt, iupd_inr, iupd_tmp, mkIK1_at, upd_mkIK1]
    rw [iIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma step_drop3 (xs : List Bool) :
    iIter M 1 ⟨some (.inl .drop3), .inl none, mkIStk M [] xs [] [] (empIM M)⟩ =
    some ⟨some (.inl .emitOut), .inl none, mkIStk M [] (xs.drop 3) [] [] (empIM M)⟩ := by
  refine iIter_succ M 0 _ _ ?_
  have htail3 : xs.tail.tail.tail = xs.drop 3 := by
    cases xs with
    | nil => rfl
    | cons a r1 => cases r1 with
      | nil => rfl
      | cons b r2 => cases r2 with
        | nil => rfl
        | cons c r3 => rfl
  simp [TM2.step, invProg, TM2.stepAux, mkIStk, iupd_tmp, htail3]

private lemma run_iEmitOut :
    ∀ (xs acc : List Bool),
      iIter M (xs.length + 1) ⟨some (.inl .emitOut), .inl none, mkIStk M [] xs [] acc (empIM M)⟩ =
      some (haltList (invTM M) (List.map (Equiv.refl Bool).invFun (xs.reverse ++ acc))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iIter_succ M 0 _ _ ?_
    simp only [TM2.step, invProg, TM2.stepAux, mkIStk, List.head?_nil, List.tail_nil,
      iOpt, Option.isSome_none, cond_false, iupd_tmp]
    congr 1; dsimp only [haltList, invTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkIStk]
    · simp [mkIStk, empIM]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (invProg M)
        ⟨some (.inl .emitOut), .inl none, mkIStk M [] (b :: t) [] acc (empIM M)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkIStk M [] t [] (b :: acc) (empIM M)⟩ := by
      simp [TM2.step, invProg, TM2.stepAux, mkIStk, iOpt, iupd_tmp, iupd_out]
    rw [iIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private noncomputable def invTimePoly : Polynomial ℕ :=
  Polynomial.C 12 * Polynomial.X + Polynomial.C 40 +
  Polynomial.C (2 * maxPush M.tm + 1) * M.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 9)

private lemma inv_exists_steps (arg : (List Bool × List Bool) × List Bool) :
    ∃ t ≤ (invTimePoly M).eval (bitEncode arg).length,
      iIter M t (initList (invTM M) (List.map (Equiv.refl Bool).invFun (bitEncode arg))) =
      some (haltList (invTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (myInvFun h arg)))) := by
  rcases arg with ⟨p1, y⟩
  let ep1 := (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode p1
  set N := (delimit ep1 ++ bitEncode y).length
  have hEncIn : (bitEncode (p1, y)) = delimit ep1 ++ bitEncode y := rfl
  have hEncEncode : bitEncode (myEncode y) =
      bitEncode y ++ [true, true, false] ++ repF (2 * y.length + 2) := by
    dsimp only [myEncode, bitEncode]
    rw [bitEncode_append, bitEncode_append, bitEncode_list_cons, bitEncode_replicate_false]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← repF_add, show y.length + 1 + (y.length + 1) = 2 * y.length + 2 by omega]
  let encPair := delimit ep1 ++ bitEncode (myEncode y)
  have hEncPairEq : (bitEncode (p1, myEncode y)) = encPair := rfl
  have hInit : initList (invTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (p1, y))) =
      ⟨some (.inl .copyDel), .inl none, mkIStk M (delimit ep1 ++ bitEncode y) [] [] [] (empIM M)⟩ := by
    dsimp only [initList, invTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkIStk, hEncIn]
    · simp [mkIStk, empIM]
  have s1 := run_copyDel M (bitEncode y) ep1 []
  simp only [List.append_nil] at s1
  have s2 := run_copyY M y (delimit ep1).reverse []
  simp only [List.append_nil] at s2
  have s3 := run_emitZeros M y.length
    ((repF 2).reverse ++ [false, true, true] ++ (bitEncode y).reverse ++ (delimit ep1).reverse)
  have hRevEnc : (repF (2 * y.length)).reverse ++
      ((repF 2).reverse ++ [false, true, true] ++ (bitEncode y).reverse ++ (delimit ep1).reverse) =
      encPair.reverse := by
    dsimp only [encPair]
    rw [hEncEncode, List.reverse_append, List.reverse_append, List.reverse_append]
    rw [show 2 * y.length + 2 = 2 + 2 * y.length by omega, repF_add, List.reverse_append]
    simp [List.append_assoc]
  rw [hRevEnc] at s3
  have s4 := run_iRevToK0 M encPair.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkIK0_nil] at s4
  let hm := M.outputsFun (p1, myEncode y)
  have hMInit : liftICfg M (initList M.tm (List.map M.inputAlphabet.invFun encPair)) =
      ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkIStk M [] [] [] [] (mkIK0 M (encPair.map M.inputAlphabet.invFun))⟩ := by
    dsimp only [liftICfg, initList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkIStk, mkIK0]; split_ifs with h
      · subst h; rfl
      · rfl
  let zs := h (p1, myEncode y)
  have hMHalt : liftICfg M (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode zs))) =
      ⟨some (.inl .revK1), .inl none,
        mkIStk M [] [] [] [] (mkIK1 M ((bitEncode zs).map M.outputAlphabet.invFun))⟩ := by
    dsimp only [liftICfg, haltList]; congr 1; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkIStk, mkIK1]; split_ifs with h
      · subst h; rfl
      · rfl
  have s5 : iIter M hm.steps (liftICfg M (initList M.tm (List.map M.inputAlphabet.invFun encPair))) =
      some (liftICfg M (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode zs)))) :=
    run_iM M hm.steps _ _ hm.evals_in_steps
  rw [hMInit, hMHalt] at s5
  have s6 := run_iRevK1 M (bitEncode zs) []
  simp only [List.append_nil] at s6
  have s7 := step_drop3 M (bitEncode zs).reverse
  have hDrop3 : (bitEncode zs).reverse.drop 3 = (bitEncode zs.dropLast).reverse :=
    drop3_reverse_bitEncode zs
  rw [hDrop3] at s7
  have s8 := run_iEmitOut M (bitEncode zs.dropLast).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s8
  have cAll := iIter_trans M
    (iIter_trans M (iIter_trans M (iIter_trans M s1 s2) s3) s4)
    (iIter_trans M (iIter_trans M s5 s6) (iIter_trans M s7 s8))
  rw [← hInit] at cAll
  -- Length bounds
  have hN_eq : N = 2 * ep1.length + 1 + 3 * y.length := by
    dsimp only [N, bitEncode]; rw [List.length_append, length_delimit, bitEncode_list_len]
  have hEncPair_len : encPair.length = 2 * ep1.length + 1 + 9 * y.length + 9 := by
    dsimp only [encPair]
    rw [List.length_append, length_delimit, hEncEncode, List.length_append, List.length_append]
    dsimp only [bitEncode]
    rw [bitEncode_list_len, repF_len]
    simp; omega
  have hEncPair_le : encPair.length ≤ 3 * N + 9 := by omega
  have hm_le : hm.steps ≤ M.time.eval (3 * N + 9) :=
    hm.steps_le_m.trans (poly_eval_mono M.time hEncPair_le)
  have hstk : ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode zs))).stk M.tm.k₁).length ≤
      ((initList M.tm (List.map M.inputAlphabet.invFun encPair)).stk M.tm.k₁).length +
      hm.steps * maxPush M.tm :=
    iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun encPair)).stk k).length ≤ encPair.length := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode zs))).stk M.tm.k₁).length =
      (bitEncode zs).length := by
    simp [haltList]
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval (3 * N + 9) * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm_le
  have hZs_le : (bitEncode zs).length ≤ 3 * N + 9 + maxPush M.tm * M.time.eval (3 * N + 9) := by
    have : M.time.eval (3 * N + 9) * maxPush M.tm = maxPush M.tm * M.time.eval (3 * N + 9) := by ring
    omega
  have hDrop_le : (bitEncode zs.dropLast).length ≤ (bitEncode zs).length := by
    dsimp only [bitEncode]
    rw [bitEncode_list_len, bitEncode_list_len, List.length_dropLast]; omega
  have hPT : (invTimePoly M).eval N =
      12 * N + 40 + (2 * maxPush M.tm + 1) * M.time.eval (3 * N + 9) := by
    simp only [invTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  have hPT_exp : (2 * maxPush M.tm + 1) * M.time.eval (3 * N + 9) =
      2 * (maxPush M.tm * M.time.eval (3 * N + 9)) + M.time.eval (3 * N + 9) := by ring
  exact ⟨_, by rw [hEncIn]; change _ ≤ (invTimePoly M).eval N; rw [hPT, hPT_exp]; omega, cAll⟩

private noncomputable def invComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding ((List Bool × List Bool) × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (myInvFun h) where
  tm := invTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := invTimePoly M
  outputsFun arg :=
    { steps := (inv_exists_steps M arg).choose
      evals_in_steps := (inv_exists_steps M arg).choose_spec.2
      steps_le_m := (inv_exists_steps M arg).choose_spec.1 }

end InvMachine

end OMA.PneNPR2R3H3R1H3R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1.H3 := by
  intro h ⟨M⟩
  exact ⟨OMA.PneNPR2R3H3R1H3R1H3.invComputable M⟩
