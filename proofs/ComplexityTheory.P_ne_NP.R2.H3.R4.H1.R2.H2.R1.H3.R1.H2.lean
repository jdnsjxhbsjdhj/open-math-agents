import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1.H2`

Given a polynomial-time `FinTM2` computing `f : List Bool → List Bool`, we construct a
polynomial-time `FinTM2` computing `relFun f (x, w)`:
- If `x.headD false = false`, return `true`.
- Otherwise parse `undelimit x`: if `none`, return `false`; if `some (y, pos)`, check
  1. `w[pos.length]?.getD false = true`,
  2. `(w.drop y.length).all (!·) = true`,
  3. `f (w.take y.length) = y` (by running the lifted machine `M` once on `w.take y.length`
     and comparing `(bitEncode (f (w.take y.length))).reverse` against `(bitEncode y).reverse`).
-/

namespace OMA.PneNPR2R2H2R1H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding

private lemma bitEncode_list_nil :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (b :: t) =
    true :: b :: false ::
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode t := rfl

private lemma bitEncode_list_len (xs : List Bool) :
    ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs).length =
    3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private lemma bitEncode_injective :
    Function.Injective (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode := by
  intro xs; induction xs with
  | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
  | cons a t ih =>
    intro ys h; cases ys with
    | nil => cases h
    | cons b r =>
      simp only [bitEncode_list_cons, List.cons.injEq, true_and] at h
      rw [h.1, ih h.2]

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
  | peek k g q ih => intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | pop k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (g v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (Function.update S k (S k).tail k0).length ≤ (S k0).length := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    omega
  | load g q ih => intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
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

private def myRelFun (f : List Bool → List Bool) (xw : List Bool × List Bool) : Bool :=
  if xw.1.headD false then
    match undelimit xw.1 with
    | none => false
    | some (y, pos) =>
      decide (f (xw.2.take y.length) = y) &&
        ((xw.2.drop y.length).all (fun b => !b) &&
          xw.2[pos.length]?.getD false)
  else true

private inductive RPK | inp | xBuf | ySav | yLen | wRev | out deriving DecidableEq

private instance : Fintype RPK :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .xBuf | 2 => .ySav | 3 => .yLen | 4 => .wRev | _ => .out
      invFun := fun
        | .inp => 0 | .xBuf => 1 | .ySav => 2 | .yLen => 3 | .wRev => 4 | .out => 5
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive RLab
  | undelX | revX | checkHead | parseTag | parseBit | scanPos | copyWRest | revWBack
  | takeY | drainYLen | checkDrop | revToK0 | revK1 | cmp
  | dInp | dX | dYSav | dYLen | dWRev
  deriving DecidableEq

private instance : Fintype RLab :=
  Fintype.ofEquiv (Fin 19)
    { toFun := fun i => match i.1 with
        | 0 => .undelX | 1 => .revX | 2 => .checkHead | 3 => .parseTag | 4 => .parseBit
        | 5 => .scanPos | 6 => .copyWRest | 7 => .revWBack | 8 => .takeY | 9 => .drainYLen
        | 10 => .checkDrop | 11 => .revToK0 | 12 => .revK1 | 13 => .cmp
        | 14 => .dInp | 15 => .dX | 16 => .dYSav | 17 => .dYLen | _ => .dWRev
      invFun := fun
        | .undelX => 0 | .revX => 1 | .checkHead => 2 | .parseTag => 3 | .parseBit => 4
        | .scanPos => 5 | .copyWRest => 6 | .revWBack => 7 | .takeY => 8 | .drainYLen => 9
        | .checkDrop => 10 | .revToK0 => 11 | .revK1 => 12 | .cmp => 13
        | .dInp => 14 | .dX => 15 | .dYSav => 16 | .dYLen => 17 | .dWRev => 18
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section RelMachine

variable {f : List Bool → List Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev RK := RPK ⊕ M.tm.K
private abbrev RΓ : RK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev RΛ := RLab ⊕ M.tm.Λ
private abbrev Rσ := Option Bool ⊕ M.tm.σ

private def rOpt : Rσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def mkRStk (inp xBuf ySav yLen wRev out : List Bool)
    (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) : ∀ k : RK M, List (RΓ M k)
  | .inl .inp => inp
  | .inl .xBuf => xBuf
  | .inl .ySav => ySav
  | .inl .yLen => yLen
  | .inl .wRev => wRev
  | .inl .out => out
  | .inr k => sM k

private def empRM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkRK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkRK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkRK0_nil : mkRK0 M [] = empRM M := by
  funext k; dsimp only [mkRK0, empRM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkRK1_nil : mkRK1 M [] = empRM M := by
  funext k; dsimp only [mkRK1, empRM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkRK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkRK1 M xs M.tm.k₁ = xs := by
  simp [mkRK1]

private lemma upd_mkRK1 (xs ys : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkRK1 M xs) M.tm.k₁ ys = mkRK1 M ys := by
  funext j; by_cases h : j = M.tm.k₁
  · subst h; simp [Function.update, mkRK1]
  · simp [Function.update, mkRK1, h]

private lemma rupd_inp (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .inp) v =
      mkRStk M v xBuf ySav yLen wRev out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_xBuf (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .xBuf) v =
      mkRStk M inp v ySav yLen wRev out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_ySav (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .ySav) v =
      mkRStk M inp xBuf v yLen wRev out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_yLen (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .yLen) v =
      mkRStk M inp xBuf ySav v wRev out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_wRev (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .wRev) v =
      mkRStk M inp xBuf ySav yLen v out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_out (inp xBuf ySav yLen wRev out v : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inl .out) v =
      mkRStk M inp xBuf ySav yLen wRev v sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp [Function.update, mkRStk]

private lemma rupd_inr (inp xBuf ySav yLen wRev out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkRStk M inp xBuf ySav yLen wRev out sM) (.inr k) v =
      mkRStk M inp xBuf ySav yLen wRev out (Function.update sM k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkRStk]
  · simp only [Function.update, mkRStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private def liftRStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (RΓ M) (RΛ M) (Rσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftRStmt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftRStmt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftRStmt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftRStmt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftRStmt q₁) (liftRStmt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .revK1))

private def relProg : RΛ M → TM2.Stmt (RΓ M) (RΛ M) (Rσ M)
  | .inl .undelX =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).getD false)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .wRev) (fun v => (rOpt M v).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .undelX))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revX)))
  | .inl .revX =>
    .pop (.inl .wRev) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.push (.inl .xBuf) (fun v => (rOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revX)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .checkHead)))
  | .inl .checkHead =>
    .pop (.inl .xBuf) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .xBuf) (fun _ o => .inl o)
          (.pop (.inl .xBuf) (fun v _ => v)
            (.branch (fun v => (rOpt M v).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .parseBit))
              (.push (.inl .out) (fun _ => true)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))))
        (.push (.inl .out) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))
  | .inl .parseTag =>
    .pop (.inl .xBuf) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .xBuf) (fun _ o => .inl o)
          (.pop (.inl .xBuf) (fun v _ => v)
            (.branch (fun v => (rOpt M v).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .parseBit))
              (.load (fun _ => .inl none) (.goto fun _ => .inl .scanPos)))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))
  | .inl .parseBit =>
    .pop (.inl .xBuf) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .xBuf) (fun _ o => .inl o)
          (.pop (.inl .xBuf) (fun v _ => v)
            (.push (.inl .ySav) (fun _ => true)
              (.push (.inl .ySav) (fun v => (rOpt M v).getD false)
                (.push (.inl .ySav) (fun _ => false)
                  (.push (.inl .yLen) (fun _ => true)
                    (.load (fun _ => .inl none) (.goto fun _ => .inl .parseTag))))))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))
  | .inl .scanPos =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.pop (.inl .inp) (fun v _ => v)
            (.push (.inl .wRev) (fun _ => true)
              (.push (.inl .wRev) (fun v => (rOpt M v).getD false)
                (.push (.inl .wRev) (fun _ => false)
                  (.branch (fun v => (rOpt M v).getD false)
                    (.pop (.inl .xBuf) (fun _ o => .inl o)
                      (.branch (fun v => (rOpt M v).isSome)
                        (.pop (.inl .xBuf) (fun _ _ => .inl none)
                          (.pop (.inl .xBuf) (fun _ _ => .inl none)
                            (.goto fun _ => .inl .scanPos)))
                        (.load (fun _ => .inl none) (.goto fun _ => .inl .copyWRest))))
                    (.pop (.inl .xBuf) (fun _ o => .inl o)
                      (.branch (fun v => (rOpt M v).isSome)
                        (.pop (.inl .xBuf) (fun _ _ => .inl none)
                          (.pop (.inl .xBuf) (fun _ _ => .inl none)
                            (.goto fun _ => .inl .scanPos)))
                        (.push (.inl .out) (fun _ => false)
                          (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp)))))))))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))
  | .inl .copyWRest =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.push (.inl .wRev) (fun v => (rOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyWRest)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revWBack)))
  | .inl .revWBack =>
    .pop (.inl .wRev) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.push (.inl .inp) (fun v => (rOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revWBack)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .takeY)))
  | .inl .takeY =>
    .pop (.inl .yLen) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.branch (fun v => (rOpt M v).isSome)
            (.pop (.inl .inp) (fun _ o => .inl o)
              (.pop (.inl .inp) (fun v _ => v)
                (.push (.inl .wRev) (fun _ => true)
                  (.push (.inl .wRev) (fun v => (rOpt M v).getD false)
                    (.push (.inl .wRev) (fun _ => false)
                      (.load (fun _ => .inl none) (.goto fun _ => .inl .takeY)))))))
            (.load (fun _ => .inl none) (.goto fun _ => .inl .drainYLen))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .checkDrop)))
  | .inl .drainYLen =>
    .pop (.inl .yLen) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainYLen))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .checkDrop =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.pop (.inl .inp) (fun v _ => v)
            (.branch (fun v => (rOpt M v).getD false)
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp)))
              (.load (fun _ => .inl none) (.goto fun _ => .inl .checkDrop)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .wRev) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((rOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .revK1 =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
      (.branch (fun v => (rOpt M v).isSome)
        (.push (.inl .wRev) (fun v => (rOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revK1)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp)))
  | .inl .cmp =>
    .pop (.inl .wRev) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.branch (fun v => (rOpt M v).getD false)
          (.pop (.inl .ySav) (fun _ o => .inl o)
            (.branch (fun v => (rOpt M v) == some true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp))
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp)))))
          (.pop (.inl .ySav) (fun _ o => .inl o)
            (.branch (fun v => (rOpt M v) == some false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp))
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))))
        (.pop (.inl .ySav) (fun _ o => .inl o)
          (.branch (fun v => (rOpt M v).isNone)
            (.push (.inl .out) (fun _ => true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp)))
            (.push (.inl .out) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))))))
  | .inl .dInp =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dInp))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dX)))
  | .inl .dX =>
    .pop (.inl .xBuf) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dX))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dYSav)))
  | .inl .dYSav =>
    .pop (.inl .ySav) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dYSav))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dYLen)))
  | .inl .dYLen =>
    .pop (.inl .yLen) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dYLen))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dWRev)))
  | .inl .dWRev =>
    .pop (.inl .wRev) (fun _ o => .inl o)
      (.branch (fun v => (rOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .dWRev))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftRStmt M (M.tm.m l)

private noncomputable abbrev relTM : FinTM2 where
  K := RK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := RΓ M
  Λ := RΛ M
  main := .inl .undelX
  σ := Rσ M
  initialState := .inl none
  m := relProg M

private abbrev RCfg := TM2.Cfg (RΓ M) (RΛ M) (Rσ M)

private noncomputable def rIter (n : ℕ) (c : RCfg M) : Option (RCfg M) :=
  (fun o => Option.bind o (TM2.step (relProg M)))^[n] (some c)

private lemma rIter_succ (n : ℕ) (c₁ c₂ : RCfg M) (h : TM2.step (relProg M) c₁ = some c₂) :
    rIter M (n + 1) c₁ = rIter M n c₂ := by
  dsimp only [rIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma rIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : RCfg M}
    (h₁ : rIter M n₁ c₁ = some c₂) (h₂ : rIter M n₂ c₂ = some c₃) :
    rIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [rIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_dInp (xBuf ySav yLen wRev : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .dInp), .inl none, mkRStk M xs xBuf ySav yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dX), .inl none, mkRStk M [] xBuf ySav yLen wRev [ans] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .dInp), .inl none, mkRStk M (b :: t) xBuf ySav yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dInp), .inl none, mkRStk M t xBuf ySav yLen wRev [ans] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_dX (ySav yLen wRev : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .dX), .inl none, mkRStk M [] xs ySav yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dYSav), .inl none, mkRStk M [] [] ySav yLen wRev [ans] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .dX), .inl none, mkRStk M [] (b :: t) ySav yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dX), .inl none, mkRStk M [] t ySav yLen wRev [ans] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_dYSav (yLen wRev : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .dYSav), .inl none, mkRStk M [] [] xs yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dYLen), .inl none, mkRStk M [] [] [] yLen wRev [ans] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_ySav]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .dYSav), .inl none, mkRStk M [] [] (b :: t) yLen wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dYSav), .inl none, mkRStk M [] [] t yLen wRev [ans] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_ySav]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_dYLen (wRev : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .dYLen), .inl none, mkRStk M [] [] [] xs wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dWRev), .inl none, mkRStk M [] [] [] [] wRev [ans] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .dYLen), .inl none, mkRStk M [] [] [] (b :: t) wRev [ans] (empRM M)⟩ =
      some ⟨some (.inl .dYLen), .inl none, mkRStk M [] [] [] t wRev [ans] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_dWRev (ans : Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .dWRev), .inl none, mkRStk M [] [] [] [] xs [ans] (empRM M)⟩ =
      some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [ans])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp only [TM2.step, relProg, TM2.stepAux, mkRStk, List.head?_nil, List.tail_nil,
      rOpt, Option.isSome_none, cond_false, rupd_wRev]
    congr 1; dsimp only [haltList, relTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkRStk]
    · simp [mkRStk, empRM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .dWRev), .inl none, mkRStk M [] [] [] [] (b :: t) [ans] (empRM M)⟩ =
      some ⟨some (.inl .dWRev), .inl none, mkRStk M [] [] [] [] t [ans] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainAll (inp xBuf ySav yLen wRev : List Bool) (ans : Bool) :
    ∃ t ≤ inp.length + xBuf.length + ySav.length + yLen.length + wRev.length + 5,
      rIter M t ⟨some (.inl .dInp), .inl none, mkRStk M inp xBuf ySav yLen wRev [ans] (empRM M)⟩ =
      some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [ans])) := by
  have c1 := rIter_trans M (run_dInp M xBuf ySav yLen wRev ans inp) (run_dX M ySav yLen wRev ans xBuf)
  have c2 := rIter_trans M c1 (run_dYSav M yLen wRev ans ySav)
  have c3 := rIter_trans M c2 (run_dYLen M wRev ans yLen)
  have c4 := rIter_trans M c3 (run_dWRev M ans wRev)
  exact ⟨_, by omega, c4⟩

private lemma run_undelX (rest : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .undelX), .inl none, mkRStk M (delimit xs ++ rest) [] [] [] acc [] (empRM M)⟩ =
      some ⟨some (.inl .revX), .inl none,
        mkRStk M rest [] [] [] (xs.reverse ++ acc) [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, delimit, rOpt, rupd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .undelX), .inl none,
          mkRStk M (delimit (b :: t) ++ rest) [] [] [] acc [] (empRM M)⟩ =
      some ⟨some (.inl .undelX), .inl none,
        mkRStk M (delimit t ++ rest) [] [] [] (b :: acc) [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, delimit, rOpt, rupd_inp, rupd_wRev]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revX (inp : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .revX), .inl none, mkRStk M inp acc [] [] xs [] (empRM M)⟩ =
      some ⟨some (.inl .checkHead), .inl none,
        mkRStk M inp (xs.reverse ++ acc) [] [] [] [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .revX), .inl none, mkRStk M inp acc [] [] (b :: t) [] (empRM M)⟩ =
      some ⟨some (.inl .revX), .inl none, mkRStk M inp (b :: acc) [] [] t [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_xBuf]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseTag_none (inp : List Bool) :
    ∀ (r ySav yLen : List Bool), undelimit r = none →
      ∃ t ≤ 3 * r.length + inp.length + ySav.length + yLen.length + 7,
        rIter M t ⟨some (.inl .parseTag), .inl none,
          mkRStk M inp (bitEncode r) ySav yLen [] [] (empRM M)⟩ =
        some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro r
  match r with
  | [] =>
    intro ySav yLen _
    have s1 : rIter M 1
        ⟨some (.inl .parseTag), .inl none, mkRStk M inp [] ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .dInp), .inl none, mkRStk M inp [] ySav yLen [] [false] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_out]
    obtain ⟨td, htd, sd⟩ := run_drainAll M inp [] ySav yLen [] false
    exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩
  | [false] => intro _ _ h; simp [undelimit] at h
  | false :: _ :: _ => intro _ _ h; simp [undelimit] at h
  | [true] =>
    intro ySav yLen _
    have s1 : rIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkRStk M inp [true, true, false] ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none, mkRStk M inp [] ySav yLen [] [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf]
    have s2 : rIter M 1
        ⟨some (.inl .parseBit), .inl none, mkRStk M inp [] ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .dInp), .inl none, mkRStk M inp [] ySav yLen [] [false] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_out]
    obtain ⟨td, htd, sd⟩ := run_drainAll M inp [] ySav yLen [] false
    exact ⟨1 + 1 + td, by simp at htd ⊢; omega, rIter_trans M (rIter_trans M s1 s2) sd⟩
  | true :: b :: rest =>
    intro ySav yLen hnone
    have hrest : undelimit rest = none := by
      simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : rIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkRStk M inp (true :: true :: false :: true :: b :: false :: bitEncode rest)
            ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkRStk M inp (true :: b :: false :: bitEncode rest) ySav yLen [] [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf]
    have s2 : rIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkRStk M inp (true :: b :: false :: bitEncode rest) ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkRStk M inp (bitEncode rest) (false :: b :: true :: ySav) (true :: yLen) [] [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_ySav, rupd_yLen]
    obtain ⟨tr, htr, sr⟩ := run_parseTag_none inp rest (false :: b :: true :: ySav) (true :: yLen) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega,
      rIter_trans M (rIter_trans M s1 s2) sr⟩

private lemma run_parseTag_some (inp : List Bool) :
    ∀ (r y pos ySav yLen : List Bool), undelimit r = some (y, pos) →
      rIter M (2 * y.length + 1)
        ⟨some (.inl .parseTag), .inl none, mkRStk M inp (bitEncode r) ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .scanPos), .inl none,
        mkRStk M inp (bitEncode pos) ((bitEncode y).reverse ++ ySav)
          (List.replicate y.length true ++ yLen) [] [] (empRM M)⟩ := by
  intro r
  match r with
  | [] => intro _ _ _ _ h; cases h
  | [true] => intro _ _ _ _ h; cases h
  | false :: pos' =>
    intro y pos ySav yLen h
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
      bitEncode_list_nil, rOpt, rupd_xBuf]
  | true :: b :: rest =>
    intro y pos ySav yLen h
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨y', pos'⟩, hrest, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have s1 : rIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkRStk M inp (true :: true :: false :: true :: b :: false :: bitEncode rest)
            ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkRStk M inp (true :: b :: false :: bitEncode rest) ySav yLen [] [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf]
    have s2 : rIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkRStk M inp (true :: b :: false :: bitEncode rest) ySav yLen [] [] (empRM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkRStk M inp (bitEncode rest) (false :: b :: true :: ySav) (true :: yLen) [] [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_ySav, rupd_yLen]
    have s3 := run_parseTag_some inp rest y' pos' (false :: b :: true :: ySav) (true :: yLen) hrest
    have hcomb := rIter_trans M (rIter_trans M s1 s2) s3
    rw [show 1 + 1 + (2 * y'.length + 1) = 2 * (b :: y').length + 1 by simp; omega] at hcomb
    change rIter M _
      ⟨some (.inl .parseTag), .inl none,
        mkRStk M inp (true :: true :: false :: true :: b :: false :: bitEncode rest)
          ySav yLen [] [] (empRM M)⟩ = _
    rw [hcomb]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkRStk, bitEncode, bitEncode_list_cons, List.reverse_cons,
        List.append_assoc]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_copyWRest (ySav yLen : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .copyWRest), .inl none, mkRStk M xs [] ySav yLen acc [] (empRM M)⟩ =
      some ⟨some (.inl .revWBack), .inl none,
        mkRStk M [] [] ySav yLen (xs.reverse ++ acc) [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .copyWRest), .inl none, mkRStk M (b :: t) [] ySav yLen acc [] (empRM M)⟩ =
      some ⟨some (.inl .copyWRest), .inl none, mkRStk M t [] ySav yLen (b :: acc) [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp, rupd_wRev]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_scanPos_true (ySav yLen : List Bool) :
    ∀ (pos w acc : List Bool), w[pos.length]?.getD false = true →
      ∃ t ≤ 3 * w.length + 2,
        rIter M t ⟨some (.inl .scanPos), .inl none,
          mkRStk M (bitEncode w) (bitEncode pos) ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .revWBack), .inl none,
          mkRStk M [] [] ySav yLen ((bitEncode w).reverse ++ acc) [] (empRM M)⟩ := by
  intro pos; induction pos with
  | nil =>
    intro w acc hw
    cases w with
    | nil => simp at hw
    | cons b wt =>
      simp only [List.length_nil, List.getElem?_cons_zero, Option.getD_some] at hw
      subst hw
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M (bitEncode (true :: wt)) [] ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .copyWRest), .inl none,
          mkRStk M (bitEncode wt) [] ySav yLen (false :: true :: true :: acc) [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_inp, rupd_wRev, rupd_xBuf]
      have s2 := run_copyWRest M ySav yLen (bitEncode wt) (false :: true :: true :: acc)
      have hlen : (bitEncode wt).length = 3 * wt.length := bitEncode_list_len wt
      refine ⟨1 + ((bitEncode wt).length + 1), by simp only [hlen, List.length_cons]; omega, ?_⟩
      have hc := rIter_trans M s1 s2
      change rIter M _
        ⟨some (.inl .scanPos), .inl none,
          mkRStk M (bitEncode (true :: wt)) [] ySav yLen acc [] (empRM M)⟩ = _
      rw [hc]; congr 2; funext j; rcases j with j | j
      · cases j <;> simp [mkRStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
      · rfl
  | cons p pt ih =>
    intro w acc hw
    cases w with
    | nil => simp at hw
    | cons b wt =>
      simp only [List.length_cons, List.getElem?_cons_succ] at hw
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M (bitEncode (b :: wt)) (bitEncode (p :: pt)) ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .scanPos), .inl none,
          mkRStk M (bitEncode wt) (bitEncode pt) ySav yLen (false :: b :: true :: acc) [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        cases b <;> simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_inp, rupd_wRev, rupd_xBuf]
      obtain ⟨tr, htr, sr⟩ := ih wt (false :: b :: true :: acc) hw
      refine ⟨1 + tr, by simp only [List.length_cons]; omega, ?_⟩
      have hc := rIter_trans M s1 sr
      rw [hc]; congr 2; funext j; rcases j with j | j
      · cases j <;> simp [mkRStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
      · rfl

private lemma run_scanPos_false (ySav yLen : List Bool) :
    ∀ (pos w acc : List Bool), w[pos.length]?.getD false = false →
      ∃ t ≤ 3 * pos.length + 6 * w.length + acc.length + ySav.length + yLen.length + 7,
        rIter M t ⟨some (.inl .scanPos), .inl none,
          mkRStk M (bitEncode w) (bitEncode pos) ySav yLen acc [] (empRM M)⟩ =
        some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro pos; induction pos with
  | nil =>
    intro w acc hw
    cases w with
    | nil =>
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M [] [] ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .dInp), .inl none,
          mkRStk M [] [] ySav yLen acc [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M [] [] ySav yLen acc false
      exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩
    | cons b wt =>
      simp only [List.length_nil, List.getElem?_cons_zero, Option.getD_some] at hw
      subst hw
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M (bitEncode (false :: wt)) [] ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .dInp), .inl none,
          mkRStk M (bitEncode wt) [] ySav yLen (false :: false :: true :: acc) [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_inp, rupd_wRev, rupd_xBuf, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M (bitEncode wt) [] ySav yLen (false :: false :: true :: acc) false
      have hlen : (bitEncode wt).length = 3 * wt.length := bitEncode_list_len wt
      exact ⟨1 + td, by simp only [hlen, List.length_nil, List.length_cons] at htd ⊢; omega, rIter_trans M s1 sd⟩
  | cons p pt ih =>
    intro w acc hw
    cases w with
    | nil =>
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M [] (bitEncode (p :: pt)) ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .dInp), .inl none,
          mkRStk M [] (bitEncode (p :: pt)) ySav yLen acc [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inp, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M [] (bitEncode (p :: pt)) ySav yLen acc false
      have hlen : (bitEncode (p :: pt)).length = 3 * (p :: pt).length := bitEncode_list_len _
      exact ⟨1 + td, by simp only [hlen, List.length_nil, List.length_cons] at htd ⊢; omega, rIter_trans M s1 sd⟩
    | cons b wt =>
      simp only [List.length_cons, List.getElem?_cons_succ] at hw
      have s1 : rIter M 1
          ⟨some (.inl .scanPos), .inl none,
            mkRStk M (bitEncode (b :: wt)) (bitEncode (p :: pt)) ySav yLen acc [] (empRM M)⟩ =
        some ⟨some (.inl .scanPos), .inl none,
          mkRStk M (bitEncode wt) (bitEncode pt) ySav yLen (false :: b :: true :: acc) [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        cases b <;> simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_inp, rupd_wRev, rupd_xBuf]
      obtain ⟨tr, htr, sr⟩ := ih wt (false :: b :: true :: acc) hw
      exact ⟨1 + tr, by simp only [List.length_cons] at htr ⊢; omega, rIter_trans M s1 sr⟩

private lemma run_revWBack (ySav yLen : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .revWBack), .inl none, mkRStk M acc [] ySav yLen xs [] (empRM M)⟩ =
      some ⟨some (.inl .takeY), .inl none,
        mkRStk M (xs.reverse ++ acc) [] ySav yLen [] [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .revWBack), .inl none, mkRStk M acc [] ySav yLen (b :: t) [] (empRM M)⟩ =
      some ⟨some (.inl .revWBack), .inl none, mkRStk M (b :: acc) [] ySav yLen t [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_inp]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_drainYLen (ySav wRev : List Bool) :
    ∀ xs : List Bool,
      rIter M (xs.length + 1)
        ⟨some (.inl .drainYLen), .inl none, mkRStk M [] [] ySav xs wRev [] (empRM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkRStk M [] [] ySav [] wRev [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .drainYLen), .inl none, mkRStk M [] [] ySav (b :: t) wRev [] (empRM M)⟩ =
      some ⟨some (.inl .drainYLen), .inl none, mkRStk M [] [] ySav t wRev [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_checkDrop_true (ySav wRev : List Bool) :
    ∀ xs : List Bool, xs.all (fun b => !b) = true →
      rIter M (xs.length + 1)
        ⟨some (.inl .checkDrop), .inl none, mkRStk M (bitEncode xs) [] ySav [] wRev [] (empRM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkRStk M [] [] ySav [] wRev [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro _
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_nil, rOpt, rupd_inp]
  | cons b t ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    rcases hall with ⟨rfl, ht⟩
    rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .checkDrop), .inl none,
          mkRStk M (bitEncode (false :: t)) [] ySav [] wRev [] (empRM M)⟩ =
      some ⟨some (.inl .checkDrop), .inl none,
        mkRStk M (bitEncode t) [] ySav [] wRev [] (empRM M)⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons, rOpt, rupd_inp]
    rw [rIter_succ M (t.length + 1) _ _ hst]; exact ih ht

private lemma run_checkDrop_false (ySav wRev : List Bool) :
    ∀ xs : List Bool, xs.all (fun b => !b) = false →
      ∃ t ≤ 4 * xs.length + ySav.length + wRev.length + 7,
        rIter M t ⟨some (.inl .checkDrop), .inl none,
          mkRStk M (bitEncode xs) [] ySav [] wRev [] (empRM M)⟩ =
        some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro xs; induction xs with
  | nil => intro h; simp at h
  | cons b t ih =>
    intro hall
    cases b with
    | true =>
      have s1 : rIter M 1
          ⟨some (.inl .checkDrop), .inl none,
            mkRStk M (bitEncode (true :: t)) [] ySav [] wRev [] (empRM M)⟩ =
        some ⟨some (.inl .dInp), .inl none,
          mkRStk M (bitEncode t) [] ySav [] wRev [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_inp, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M (bitEncode t) [] ySav [] wRev false
      have hlen : (bitEncode t).length = 3 * t.length := bitEncode_list_len t
      exact ⟨1 + td, by simp only [hlen, List.length_nil, List.length_cons] at htd ⊢; omega, rIter_trans M s1 sd⟩
    | false =>
      simp only [List.all_cons, Bool.not_false, Bool.true_and] at hall
      have s1 : rIter M 1
          ⟨some (.inl .checkDrop), .inl none,
            mkRStk M (bitEncode (false :: t)) [] ySav [] wRev [] (empRM M)⟩ =
        some ⟨some (.inl .checkDrop), .inl none,
          mkRStk M (bitEncode t) [] ySav [] wRev [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons, rOpt, rupd_inp]
      obtain ⟨tr, htr, sr⟩ := ih hall
      exact ⟨1 + tr, by simp only [List.length_cons] at htr ⊢; omega, rIter_trans M s1 sr⟩

private lemma run_takeY_true (ySav : List Bool) :
    ∀ (n : ℕ) (w acc : List Bool), (w.drop n).all (fun b => !b) = true →
      ∃ t ≤ n + w.length + 2,
        rIter M t ⟨some (.inl .takeY), .inl none,
          mkRStk M (bitEncode w) [] ySav (List.replicate n true) acc [] (empRM M)⟩ =
        some ⟨some (.inl .revToK0), .inl none,
          mkRStk M [] [] ySav [] ((bitEncode (w.take n)).reverse ++ acc) [] (empRM M)⟩ := by
  intro n; induction n with
  | zero =>
    intro w acc hall
    simp only [List.drop_zero] at hall
    have s1 : rIter M 1
        ⟨some (.inl .takeY), .inl none, mkRStk M (bitEncode w) [] ySav [] acc [] (empRM M)⟩ =
      some ⟨some (.inl .checkDrop), .inl none, mkRStk M (bitEncode w) [] ySav [] acc [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
    have s2 := run_checkDrop_true M ySav acc w hall
    exact ⟨1 + (w.length + 1), by omega, rIter_trans M s1 s2⟩
  | succ n ih =>
    intro w acc hall
    cases w with
    | nil =>
      have s1 : rIter M 1
          ⟨some (.inl .takeY), .inl none,
            mkRStk M [] [] ySav (List.replicate (n + 1) true) acc [] (empRM M)⟩ =
        some ⟨some (.inl .drainYLen), .inl none,
          mkRStk M [] [] ySav (List.replicate n true) acc [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, List.replicate_succ, rOpt, rupd_yLen, rupd_inp]
      have s2 := run_drainYLen M ySav acc (List.replicate n true)
      simp only [List.length_replicate] at s2
      exact ⟨1 + (n + 1), by simp; omega, rIter_trans M s1 s2⟩
    | cons b wt =>
      simp only [List.drop_succ_cons] at hall
      have s1 : rIter M 1
          ⟨some (.inl .takeY), .inl none,
            mkRStk M (bitEncode (b :: wt)) [] ySav (List.replicate (n + 1) true) acc [] (empRM M)⟩ =
        some ⟨some (.inl .takeY), .inl none,
          mkRStk M (bitEncode wt) [] ySav (List.replicate n true)
            (false :: b :: true :: acc) [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          List.replicate_succ, rOpt, rupd_yLen, rupd_inp, rupd_wRev]
      obtain ⟨tr, htr, sr⟩ := ih wt (false :: b :: true :: acc) hall
      refine ⟨1 + tr, by simp only [List.length_cons]; omega, ?_⟩
      have hc := rIter_trans M s1 sr
      rw [hc]; congr 2; funext j; rcases j with j | j
      · cases j <;> simp [mkRStk, List.take_succ_cons, bitEncode, bitEncode_list_cons,
          List.reverse_cons, List.append_assoc]
      · rfl

private lemma run_takeY_false (ySav : List Bool) :
    ∀ (n : ℕ) (w acc : List Bool), (w.drop n).all (fun b => !b) = false →
      ∃ t ≤ n + 4 * w.length + ySav.length + acc.length + 8,
        rIter M t ⟨some (.inl .takeY), .inl none,
          mkRStk M (bitEncode w) [] ySav (List.replicate n true) acc [] (empRM M)⟩ =
        some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro n; induction n with
  | zero =>
    intro w acc hall
    simp only [List.drop_zero] at hall
    have s1 : rIter M 1
        ⟨some (.inl .takeY), .inl none, mkRStk M (bitEncode w) [] ySav [] acc [] (empRM M)⟩ =
      some ⟨some (.inl .checkDrop), .inl none, mkRStk M (bitEncode w) [] ySav [] acc [] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_yLen]
    obtain ⟨tc, htc, sc⟩ := run_checkDrop_false M ySav acc w hall
    exact ⟨1 + tc, by omega, rIter_trans M s1 sc⟩
  | succ n ih =>
    intro w acc hall
    cases w with
    | nil => simp at hall
    | cons b wt =>
      simp only [List.drop_succ_cons] at hall
      have s1 : rIter M 1
          ⟨some (.inl .takeY), .inl none,
            mkRStk M (bitEncode (b :: wt)) [] ySav (List.replicate (n + 1) true) acc [] (empRM M)⟩ =
        some ⟨some (.inl .takeY), .inl none,
          mkRStk M (bitEncode wt) [] ySav (List.replicate n true)
            (false :: b :: true :: acc) [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          List.replicate_succ, rOpt, rupd_yLen, rupd_inp, rupd_wRev]
      obtain ⟨tr, htr, sr⟩ := ih wt (false :: b :: true :: acc) hall
      exact ⟨1 + tr, by simp only [List.length_cons] at htr ⊢; omega, rIter_trans M s1 sr⟩

private lemma run_rRevToK0 (ySav : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkRStk M [] [] ySav [] xs [] (mkRK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkRStk M [] [] ySav [] [] [] (mkRK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkRK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkRK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkRK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkRK0]
      · simp [Function.update, mkRK0, h]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkRStk M [] [] ySav [] (b :: t) [] (mkRK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkRStk M [] [] ySav [] t [] (mkRK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, relProg, TM2.stepAux, mkRStk, List.head?_cons, List.tail_cons,
        rOpt, Option.isSome_some, cond_true, Option.getD_some, rupd_wRev, rupd_inr, hupd]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftRCfg (ySav : List Bool) (c : M.tm.Cfg) : RCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkRStk M [] [] ySav [] [] [] c.stk⟩
  | none => ⟨some (.inl .revK1), .inl none, mkRStk M [] [] ySav [] [] [] c.stk⟩

private lemma stepAux_liftR (ySav : List Bool) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftRStmt M q) (.inr v) (mkRStk M [] [] ySav [] [] [] S) =
      liftRCfg M ySav (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih =>
    intro v S; simp only [liftRStmt, TM2.stepAux, mkRStk, rupd_inr]; exact ih v _
  | peek k g q ih =>
    intro v S; simp only [liftRStmt, TM2.stepAux, mkRStk]; exact ih _ S
  | pop k g q ih =>
    intro v S; simp only [liftRStmt, TM2.stepAux, mkRStk, rupd_inr]; exact ih _ _
  | load g q ih =>
    intro v S; simp only [liftRStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftRStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_rM (ySav : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      rIter M t (liftRCfg M ySav c₁) = some (liftRCfg M ySav c₂) := by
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
      have hst : TM2.step (relProg M) (liftRCfg M ySav ⟨some l, v, S⟩) =
          some (liftRCfg M ySav (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftRCfg, TM2.step, relProg]
        exact congrArg some (stepAux_liftR M ySav (M.tm.m l) v S)
      rw [rIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma run_rRevK1 (ySav : List Bool) :
    ∀ (xs acc : List Bool),
      rIter M (xs.length + 1)
        ⟨some (.inl .revK1), .inl none,
          mkRStk M [] [] ySav [] acc [] (mkRK1 M (xs.map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .cmp), .inl none,
        mkRStk M [] [] ySav [] (xs.reverse ++ acc) [] (empRM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine rIter_succ M 0 _ _ ?_
    simp only [TM2.step, relProg, TM2.stepAux, mkRStk, List.map_nil, mkRK1_nil, empRM,
      List.head?_nil, List.tail_nil, Option.map_none, rOpt, Option.isSome_none, cond_false, rupd_inr]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkRStk, Function.update, empRM]
      · simp [mkRStk, Function.update, empRM, h]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (relProg M)
        ⟨some (.inl .revK1), .inl none,
          mkRStk M [] [] ySav [] acc [] (mkRK1 M ((b :: t).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revK1), .inl none,
        mkRStk M [] [] ySav [] (b :: acc) [] (mkRK1 M (t.map M.outputAlphabet.invFun))⟩ := by
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_inr, rupd_wRev, mkRK1_at, upd_mkRK1]
    rw [rIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_rCmp :
    ∀ (xs ys : List Bool),
      ∃ t ≤ xs.length + ys.length + 6,
        rIter M t ⟨some (.inl .cmp), .inl none, mkRStk M [] [] ys [] xs [] (empRM M)⟩ =
        some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [decide (xs = ys)])) := by
  intro xs; induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil =>
      have s1 : rIter M 1 ⟨some (.inl .cmp), .inl none, mkRStk M [] [] [] [] [] [] (empRM M)⟩ =
          some ⟨some (.inl .dInp), .inl none, mkRStk M [] [] [] [] [] [true] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_ySav, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M [] [] [] [] [] true
      exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩
    | cons y yt =>
      have s1 : rIter M 1
          ⟨some (.inl .cmp), .inl none, mkRStk M [] [] (y :: yt) [] [] [] (empRM M)⟩ =
          some ⟨some (.inl .dInp), .inl none, mkRStk M [] [] yt [] [] [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_ySav, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M [] [] yt [] [] false
      exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩
  | cons x xt ih =>
    intro ys
    cases ys with
    | nil =>
      have s1 : rIter M 1
          ⟨some (.inl .cmp), .inl none, mkRStk M [] [] [] [] (x :: xt) [] (empRM M)⟩ =
          some ⟨some (.inl .dInp), .inl none, mkRStk M [] [] [] [] xt [false] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        cases x <;> simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_ySav, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M [] [] [] [] xt false
      exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩
    | cons y yt =>
      by_cases hxy : x = y
      · subst hxy
        have s1 : rIter M 1
            ⟨some (.inl .cmp), .inl none, mkRStk M [] [] (x :: yt) [] (x :: xt) [] (empRM M)⟩ =
            some ⟨some (.inl .cmp), .inl none, mkRStk M [] [] yt [] xt [] (empRM M)⟩ := by
          refine rIter_succ M 0 _ _ ?_
          cases x <;> simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_ySav]
        obtain ⟨tr, htr, sr⟩ := ih yt
        have hdec : decide (x :: xt = x :: yt) = decide (xt = yt) := by simp
        rw [hdec]
        exact ⟨1 + tr, by simp; omega, rIter_trans M s1 sr⟩
      · have s1 : rIter M 1
            ⟨some (.inl .cmp), .inl none, mkRStk M [] [] (y :: yt) [] (x :: xt) [] (empRM M)⟩ =
            some ⟨some (.inl .dInp), .inl none, mkRStk M [] [] yt [] xt [false] (empRM M)⟩ := by
          refine rIter_succ M 0 _ _ ?_
          cases x <;> cases y <;> simp at hxy <;>
            simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_wRev, rupd_ySav, rupd_out]
        obtain ⟨td, htd, sd⟩ := run_drainAll M [] [] yt [] xt false
        have hdec : decide (x :: xt = y :: yt) = false := by simp [hxy]
        rw [hdec]
        exact ⟨1 + td, by simp at htd ⊢; omega, rIter_trans M s1 sd⟩

private lemma undelimit_lengths : ∀ {r y pos : List Bool}, undelimit r = some (y, pos) →
    2 * y.length + 1 + pos.length = r.length
  | [], _, _, h => by cases h
  | false :: r', y, pos, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp; omega
  | [true], _, _, h => by cases h
  | true :: b :: rest, y, pos, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨y', pos'⟩, hrest, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have := undelimit_lengths hrest
    simp only [List.length_cons]; omega

private noncomputable def relTimePoly : Polynomial ℕ :=
  Polynomial.C 12 * Polynomial.X + Polynomial.C 40 +
  Polynomial.C (2 * maxPush M.tm + 1) * M.time

private lemma rel_exists_steps (xw : List Bool × List Bool) :
    ∃ t ≤ (relTimePoly M).eval (bitEncode xw).length,
      rIter M t (initList (relTM M) (List.map (Equiv.refl Bool).invFun (bitEncode xw))) =
      some (haltList (relTM M) (List.map (Equiv.refl Bool).invFun [myRelFun f xw])) := by
  rcases xw with ⟨x, w⟩
  set N := (delimit (bitEncode x) ++ bitEncode w).length
  have hEncIn : (bitEncode (x, w)) = delimit (bitEncode x) ++ bitEncode w := rfl
  have hN_eq : N = 2 * (bitEncode x).length + 1 + (bitEncode w).length := by
    dsimp only [N]; rw [List.length_append, length_delimit]
  have hX_len : (bitEncode x).length = 3 * x.length := bitEncode_list_len x
  have hW_len : (bitEncode w).length = 3 * w.length := bitEncode_list_len w
  have hInit : initList (relTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (x, w))) =
      ⟨some (.inl .undelX), .inl none,
        mkRStk M (delimit (bitEncode x) ++ bitEncode w) [] [] [] [] [] (empRM M)⟩ := by
    dsimp only [initList, relTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkRStk, hEncIn]
    · simp [mkRStk, empRM]
  have s1 := run_undelX M (bitEncode w) (bitEncode x) []
  simp only [List.append_nil] at s1
  have s2 := run_revX M (bitEncode w) (bitEncode x).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s2
  have s12 := rIter_trans M s1 s2
  have hPT : (relTimePoly M).eval N =
      12 * N + 40 + (2 * maxPush M.tm + 1) * M.time.eval N := by
    simp only [relTimePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT_exp : (2 * maxPush M.tm + 1) * M.time.eval N =
      2 * (maxPush M.tm * M.time.eval N) + M.time.eval N := by ring
  cases x with
  | nil =>
    have s3 : rIter M 1
        ⟨some (.inl .checkHead), .inl none, mkRStk M (bitEncode w) [] [] [] [] [] (empRM M)⟩ =
      some ⟨some (.inl .dInp), .inl none, mkRStk M (bitEncode w) [] [] [] [] [true] (empRM M)⟩ := by
      refine rIter_succ M 0 _ _ ?_
      simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_out]
    obtain ⟨td, htd, sd⟩ := run_drainAll M (bitEncode w) [] [] [] [] true
    have cAll := rIter_trans M (rIter_trans M s12 s3) sd
    rw [← hInit] at cAll
    have hVal : myRelFun f ([], w) = true := rfl
    rw [hVal]
    exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; simp at htd hX_len ⊢; omega, cAll⟩
  | cons a r =>
    cases a with
    | false =>
      have s3 : rIter M 1
          ⟨some (.inl .checkHead), .inl none,
            mkRStk M (bitEncode w) (bitEncode (false :: r)) [] [] [] [] (empRM M)⟩ =
        some ⟨some (.inl .dInp), .inl none,
          mkRStk M (bitEncode w) (bitEncode r) [] [] [] [true] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_xBuf, rupd_out]
      obtain ⟨td, htd, sd⟩ := run_drainAll M (bitEncode w) (bitEncode r) [] [] [] true
      have cAll := rIter_trans M (rIter_trans M s12 s3) sd
      rw [← hInit] at cAll
      have hVal : myRelFun f (false :: r, w) = true := rfl
      rw [hVal]
      have hR_len : (bitEncode r).length = 3 * r.length := bitEncode_list_len r
      exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; simp at htd hX_len ⊢; omega, cAll⟩
    | true =>
      have s3 : rIter M 1
          ⟨some (.inl .checkHead), .inl none,
            mkRStk M (bitEncode w) (bitEncode (true :: r)) [] [] [] [] (empRM M)⟩ =
        some ⟨some (.inl .parseBit), .inl none,
          mkRStk M (bitEncode w) (bitEncode r) [] [] [] [] (empRM M)⟩ := by
        refine rIter_succ M 0 _ _ ?_
        simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
          rOpt, rupd_xBuf]
      cases r with
      | nil =>
        have s4 : rIter M 1
            ⟨some (.inl .parseBit), .inl none, mkRStk M (bitEncode w) [] [] [] [] [] (empRM M)⟩ =
          some ⟨some (.inl .dInp), .inl none, mkRStk M (bitEncode w) [] [] [] [] [false] (empRM M)⟩ := by
          refine rIter_succ M 0 _ _ ?_
          simp [TM2.step, relProg, TM2.stepAux, mkRStk, rOpt, rupd_xBuf, rupd_out]
        obtain ⟨td, htd, sd⟩ := run_drainAll M (bitEncode w) [] [] [] [] false
        have cAll := rIter_trans M (rIter_trans M (rIter_trans M s12 s3) s4) sd
        rw [← hInit] at cAll
        have hVal : myRelFun f ([true], w) = false := rfl
        rw [hVal]
        exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; simp at htd hX_len ⊢; omega, cAll⟩
      | cons b rest =>
        have s4 : rIter M 1
            ⟨some (.inl .parseBit), .inl none,
              mkRStk M (bitEncode w) (bitEncode (b :: rest)) [] [] [] [] (empRM M)⟩ =
          some ⟨some (.inl .parseTag), .inl none,
            mkRStk M (bitEncode w) (bitEncode rest) [false, b, true] [true] [] [] (empRM M)⟩ := by
          refine rIter_succ M 0 _ _ ?_
          simp [TM2.step, relProg, TM2.stepAux, mkRStk, bitEncode, bitEncode_list_cons,
            rOpt, rupd_xBuf, rupd_ySav, rupd_yLen]
        cases hUnd : undelimit rest with
        | none =>
          obtain ⟨tp, htp, sp⟩ := run_parseTag_none M (bitEncode w) rest [false, b, true] [true] hUnd
          have cAll := rIter_trans M (rIter_trans M (rIter_trans M s12 s3) s4) sp
          rw [← hInit] at cAll
          have hVal : myRelFun f (true :: b :: rest, w) = false := by
            simp [myRelFun, undelimit, hUnd]
          rw [hVal]
          exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; simp at hX_len htp; omega, cAll⟩
        | some yp =>
          rcases yp with ⟨y', pos⟩
          let y := b :: y'
          have hUndFull : undelimit (true :: b :: rest) = some (y, pos) := by
            simp [undelimit, hUnd, y]
          have hLenUnd := undelimit_lengths hUndFull
          have hy'_len : y'.length + 1 = y.length := by simp [y]
          have s5 := run_parseTag_some M (bitEncode w) rest y' pos [false, b, true] [true] hUnd
          have hySav_eq : (bitEncode y').reverse ++ [false, b, true] = (bitEncode y).reverse := by
            simp [y, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
          have hyLen_eq : List.replicate y'.length true ++ [true] = List.replicate y.length true := by
            simp [y, List.replicate_succ']
          rw [hySav_eq, hyLen_eq] at s5
          have s15 := rIter_trans M (rIter_trans M (rIter_trans M s12 s3) s4) s5
          have hY_enc_len : (bitEncode y).length = 3 * y.length := bitEncode_list_len y
          cases hPos : w[pos.length]?.getD false with
          | false =>
            obtain ⟨ts, hts, ss⟩ := run_scanPos_false M (bitEncode y).reverse
              (List.replicate y.length true) pos w [] hPos
            have cAll := rIter_trans M s15 ss
            rw [← hInit] at cAll
            have hVal : myRelFun f (true :: b :: rest, w) = false := by
              simp [myRelFun, hUndFull, hPos]
            rw [hVal]
            simp only [List.length_nil, List.length_reverse, List.length_replicate] at hts
            exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; omega, cAll⟩
          | true =>
            obtain ⟨ts, hts, s6⟩ := run_scanPos_true M (bitEncode y).reverse
              (List.replicate y.length true) pos w [] hPos
            simp only [List.append_nil] at s6
            have s7 := run_revWBack M (bitEncode y).reverse (List.replicate y.length true)
              (bitEncode w).reverse []
            simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s7
            have s17 := rIter_trans M (rIter_trans M s15 s6) s7
            cases hDrop : (w.drop y.length).all (fun b => !b) with
            | false =>
              obtain ⟨tt, htt, s8⟩ := run_takeY_false M (bitEncode y).reverse y.length w [] hDrop
              have cAll := rIter_trans M s17 s8
              rw [← hInit] at cAll
              have hVal : myRelFun f (true :: b :: rest, w) = false := by
                simp [myRelFun, hUndFull, hDrop]
              rw [hVal]
              simp only [List.length_nil, List.length_reverse] at htt
              exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT]; omega, cAll⟩
            | true =>
              obtain ⟨tt, htt, s8⟩ := run_takeY_true M (bitEncode y).reverse y.length w [] hDrop
              simp only [List.append_nil] at s8
              let wt := w.take y.length
              have s9 := run_rRevToK0 M (bitEncode y).reverse (bitEncode wt).reverse []
              simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
                mkRK0_nil] at s9
              let hm := M.outputsFun wt
              have hMInit : liftRCfg M (bitEncode y).reverse
                    (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode wt))) =
                  ⟨some (.inr M.tm.main), .inr M.tm.initialState,
                    mkRStk M [] [] (bitEncode y).reverse [] [] []
                      (mkRK0 M ((bitEncode wt).map M.inputAlphabet.invFun))⟩ := by
                dsimp only [liftRCfg, initList]; congr 1; funext j; rcases j with j | j
                · cases j <;> rfl
                · dsimp only [mkRStk, mkRK0]; split_ifs with h
                  · subst h; rfl
                  · rfl
              have hMHalt : liftRCfg M (bitEncode y).reverse
                    (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f wt)))) =
                  ⟨some (.inl .revK1), .inl none,
                    mkRStk M [] [] (bitEncode y).reverse [] [] []
                      (mkRK1 M ((bitEncode (f wt)).map M.outputAlphabet.invFun))⟩ := by
                dsimp only [liftRCfg, haltList]; congr 1; funext j; rcases j with j | j
                · cases j <;> rfl
                · dsimp only [mkRStk, mkRK1]; split_ifs with h
                  · subst h; rfl
                  · rfl
              have s10 : rIter M hm.steps (liftRCfg M (bitEncode y).reverse
                    (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode wt)))) =
                  some (liftRCfg M (bitEncode y).reverse
                    (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f wt))))) :=
                run_rM M (bitEncode y).reverse hm.steps _ _ hm.evals_in_steps
              rw [hMInit, hMHalt] at s10
              have s11 := run_rRevK1 M (bitEncode y).reverse (bitEncode (f wt)) []
              simp only [List.append_nil] at s11
              obtain ⟨tc, htc, s12'⟩ := run_rCmp M (bitEncode (f wt)).reverse (bitEncode y).reverse
              simp only [List.length_reverse] at htc
              have cAll := rIter_trans M (rIter_trans M (rIter_trans M s17 s8) s9)
                (rIter_trans M (rIter_trans M s10 s11) s12')
              rw [← hInit] at cAll
              have hVal : myRelFun f (true :: b :: rest, w) =
                  decide ((bitEncode (f wt)).reverse = (bitEncode y).reverse) := by
                simp only [myRelFun, List.headD_cons, ↓reduceIte, hUndFull, hDrop, hPos,
                  Bool.and_true]
                refine decide_eq_decide.mpr ?_
                constructor
                · intro heq; rw [heq]
                · intro heq; exact bitEncode_injective (List.reverse_inj.mp heq)
              rw [hVal]
              have hWt_le_N : (bitEncode wt).length ≤ N := by
                have : (bitEncode wt).length ≤ (bitEncode w).length := by
                  dsimp only [bitEncode]
                  rw [bitEncode_list_len, bitEncode_list_len]; simp [wt]
                omega
              have hm_le : hm.steps ≤ M.time.eval N :=
                hm.steps_le_m.trans (poly_eval_mono M.time hWt_le_N)
              have hstk : ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f wt)))).stk M.tm.k₁).length ≤
                  ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode wt))).stk M.tm.k₁).length +
                  hm.steps * maxPush M.tm :=
                iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
              have hinit_all : ∀ k : M.tm.K,
                  ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode wt))).stk k).length ≤
                  (bitEncode wt).length := by
                intro k; dsimp only [initList]; split_ifs with h
                · subst h; simp
                · simp
              have hinit_k1 := hinit_all M.tm.k₁
              have hhalt_k1 :
                  ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f wt)))).stk M.tm.k₁).length =
                  (bitEncode (f wt)).length := by
                simp [haltList]
              have hmul : hm.steps * maxPush M.tm ≤ M.time.eval N * maxPush M.tm :=
                Nat.mul_le_mul_right (maxPush M.tm) hm_le
              have hF_le : (bitEncode (f wt)).length ≤ N + maxPush M.tm * M.time.eval N := by
                have : M.time.eval N * maxPush M.tm = maxPush M.tm * M.time.eval N := by ring
                omega
              exact ⟨_, by rw [hEncIn]; change _ ≤ (relTimePoly M).eval N; rw [hPT, hPT_exp]; omega, cAll⟩

private noncomputable def relComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode (myRelFun f) where
  tm := relTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := relTimePoly M
  outputsFun xw :=
    { steps := (rel_exists_steps M xw).choose
      evals_in_steps := (rel_exists_steps M xw).choose_spec.2
      steps_le_m := (rel_exists_steps M xw).choose_spec.1 }

end RelMachine

end OMA.PneNPR2R2H2R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1.H2 := by
  intro f ⟨M⟩
  exact ⟨OMA.PneNPR2R2H2R1H3R1H2.relComputable M⟩
