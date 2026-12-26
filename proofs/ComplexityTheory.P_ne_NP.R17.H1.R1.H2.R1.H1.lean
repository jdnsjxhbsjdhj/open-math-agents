import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R17.H1.R1.H2.R1.H1`

We prove that every polynomial-time function `t : List Bool → List Bool` (`IsPolyTime t`) is
polynomially length-bounded: there exists `p : Polynomial ℕ` such that
`∀ π : List Bool, (t π).length ≤ p.eval π.length`.

Given a `TM2ComputableInPolyTime` machine `M` computing `t`, each step of `M.tm` pushes at most
`maxPush M.tm` symbols onto the output stack `M.tm.k₁`. Starting from `initList` (whose `k₁` stack
has length at most `|bitEncode π| = 3 * |π|`), after `hm.steps ≤ M.time.eval (3 * |π|)` steps the
halted output stack has length `3 * |t π| ≤ 3 * |π| + maxPush M.tm * M.time.eval (3 * |π|)`.
Dividing by 3 yields `|t π| ≤ p.eval |π|` for
`p := Polynomial.X + Polynomial.C (maxPush M.tm) * M.time.comp (Polynomial.C 3 * Polynomial.X)`.
-/

namespace OMA.PneNPR17H1R1H2R1H1

open Computability Turing ComplexityTheory BitstringEncoding

private lemma bitEncode_list_len (xs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs).length =
    3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false ::
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode t).length =
      3 * (b :: t).length
    simp [ih]; omega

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

end OMA.PneNPR17H1R1H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1_H2_R1.H1 := by
  open Computability Turing ComplexityTheory BitstringEncoding OMA.PneNPR17H1R1H2R1H1 in
  intro t ⟨M⟩
  refine ⟨Polynomial.X + Polynomial.C (maxPush M.tm) * M.time.comp (Polynomial.C 3 * Polynomial.X),
    fun π => ?_⟩
  let hm := M.outputsFun π
  have hstk := iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode π))).stk k).length ≤
      3 * π.length := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp [bitEncode, bitEncode_list_len]
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (t π)))).stk M.tm.k₁).length =
      3 * (t π).length := by
    simp [haltList, bitEncode, bitEncode_list_len]
  dsimp only [bitEncode] at hinit_k1 hhalt_k1
  have hm_le : hm.steps ≤ M.time.eval (3 * π.length) :=
    hm.steps_le_m.trans (le_of_eq (congrArg (fun n => M.time.eval n) (bitEncode_list_len π)))
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval (3 * π.length) * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm_le
  have hcomm : M.time.eval (3 * π.length) * maxPush M.tm =
      maxPush M.tm * M.time.eval (3 * π.length) := by ring
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp]
  omega
