import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1.H3.R1.H2`

Given a polynomial-time `FinTM2` computing `f : List Bool → List Bool`, we construct a
polynomial-time `FinTM2` computing
`(u, w) ↦ decide (w.getLast? = some true) && decide (u = f w.dropLast ++ (true :: List.replicate w.length false))`:
1. Undelimit `delimit (bitEncode u)` onto `.uSav` (storing `(bitEncode u).reverse`).
2. Reverse `bitEncode w` onto `.tmp` while counting `w.length` on `.cnt`.
3. Pop the top 3 bits of `.tmp` (`[false, last, true]`): if `w = []` or `last = false`, push `false`
   onto `.out` and drain all auxiliary stacks; otherwise `.tmp` holds `(bitEncode w.dropLast).reverse`.
4. Reverse `.tmp` onto `M.tm.k₀` and simulate `M` to obtain `bitEncode (f w.dropLast)` on `M.tm.k₁`.
5. Reverse `M.tm.k₁` onto `.tmp`, append `bitEncode [true]` and `w.length` copies of `bitEncode [false]`
   using `.cnt`, producing `(bitEncode (f w.dropLast ++ (true :: List.replicate w.length false))).reverse`.
6. Compare `.tmp` and `.uSav` bit-by-bit, push the equality result onto `.out`, drain remaining stacks,
   and halt.
-/

namespace OMA.PneNPR2R3H3R1H3R1H2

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

private lemma bitEncode_injective :
    Function.Injective (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b t => cases h
  | cons a t ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons b r =>
      simp only [bitEncode_list_cons, List.cons.injEq, true_and] at h
      rw [h.1, ih h.2]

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

private def myAcceptFun (f : List Bool → List Bool) (u w : List Bool) : Bool :=
  decide (w.getLast? = some true) &&
    decide (u = f w.dropLast ++ (true :: List.replicate w.length false))

private inductive APK | inp | uSav | tmp | cnt | out deriving DecidableEq

private instance : Fintype APK :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .uSav | 2 => .tmp | 3 => .cnt | _ => .out
      invFun := fun
        | .inp => 0 | .uSav => 1 | .tmp => 2 | .cnt => 3 | .out => 4
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive ALab
  | undelU | revW | checkLast | revToK0 | revK1 | appendZeros | cmp | drainU | drainT | drainC
  deriving DecidableEq

private instance : Fintype ALab :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun i => match i.1 with
        | 0 => .undelU | 1 => .revW | 2 => .checkLast | 3 => .revToK0 | 4 => .revK1
        | 5 => .appendZeros | 6 => .cmp | 7 => .drainU | 8 => .drainT | _ => .drainC
      invFun := fun
        | .undelU => 0 | .revW => 1 | .checkLast => 2 | .revToK0 => 3 | .revK1 => 4
        | .appendZeros => 5 | .cmp => 6 | .drainU => 7 | .drainT => 8 | .drainC => 9
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

section AcceptMachine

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

private def mkAStk (inp uSav tmp cnt out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : AK M, List (AΓ M k)
  | .inl .inp => inp
  | .inl .uSav => uSav
  | .inl .tmp => tmp
  | .inl .cnt => cnt
  | .inl .out => out
  | .inr k => sM k

private def empAM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkAK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkAK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkAK0_nil : mkAK0 M [] = empAM M := by
  funext k; dsimp only [mkAK0, empAM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkAK1_nil : mkAK1 M [] = empAM M := by
  funext k; dsimp only [mkAK1, empAM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkAK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkAK1 M xs M.tm.k₁ = xs := by
  simp [mkAK1]

private lemma upd_mkAK1 (xs ys : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkAK1 M xs) M.tm.k₁ ys = mkAK1 M ys := by
  funext j; by_cases h : j = M.tm.k₁
  · subst h; simp [Function.update, mkAK1]
  · simp [Function.update, mkAK1, h]

private lemma aupd_inp (inp uSav tmp cnt out inp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inl .inp) inp' =
      mkAStk M inp' uSav tmp cnt out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma aupd_uSav (inp uSav tmp cnt out uSav' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inl .uSav) uSav' =
      mkAStk M inp uSav' tmp cnt out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma aupd_tmp (inp uSav tmp cnt out tmp' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inl .tmp) tmp' =
      mkAStk M inp uSav tmp' cnt out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma aupd_cnt (inp uSav tmp cnt out cnt' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inl .cnt) cnt' =
      mkAStk M inp uSav tmp cnt' out sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma aupd_out (inp uSav tmp cnt out out' : List Bool) (sM : ∀ k, List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inl .out) out' =
      mkAStk M inp uSav tmp cnt out' sM := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp [Function.update, mkAStk]

private lemma aupd_inr (inp uSav tmp cnt out : List Bool) (sM : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkAStk M inp uSav tmp cnt out sM) (.inr k) v =
      mkAStk M inp uSav tmp cnt out (Function.update sM k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update, mkAStk]
  · simp only [Function.update, mkAStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private def liftAStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (AΓ M) (AΛ M) (Aσ M)
  | .push k g q =>
    .push (.inr k) (fun | .inr s => g s | .inl _ => g M.tm.initialState) (liftAStmt q)
  | .peek k g q =>
    .peek (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftAStmt q)
  | .pop k g q =>
    .pop (.inr k) (fun | .inr s, o => .inr (g s o) | .inl _, o => .inr (g M.tm.initialState o))
      (liftAStmt q)
  | .load g q =>
    .load (fun | .inr s => .inr (g s) | .inl _ => .inr (g M.tm.initialState)) (liftAStmt q)
  | .branch g q₁ q₂ =>
    .branch (fun | .inr s => g s | .inl _ => false) (liftAStmt q₁) (liftAStmt q₂)
  | .goto g =>
    .goto (fun | .inr s => .inr (g s) | .inl _ => .inr M.tm.main)
  | .halt =>
    .load (fun _ => .inl none) (.goto (fun _ => .inl .revK1))

private def accProg : AΛ M → TM2.Stmt (AΓ M) (AΛ M) (Aσ M)
  | .inl .undelU =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).getD false)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .uSav) (fun v => (aOpt M v).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .undelU))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revW)))
  | .inl .revW =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.pop (.inl .inp) (fun _ o => .inl o)
            (.push (.inl .tmp) (fun v => (aOpt M v).getD false)
              (.pop (.inl .inp) (fun _ _ => .inl none)
                (.push (.inl .tmp) (fun _ => false)
                  (.push (.inl .cnt) (fun _ => true)
                    (.goto fun _ => .inl .revW)))))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .checkLast)))
  | .inl .checkLast =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.pop (.inl .tmp) (fun _ o => .inl o)
          (.pop (.inl .tmp) (fun v _ => v)
            (.branch (fun v => (aOpt M v).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0))
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))))))
        (.push (.inl .out) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((aOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .revK1 =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map fun c => M.outputAlphabet.toFun c))
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .tmp) (fun v => (aOpt M v).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revK1)))
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inl .tmp) (fun _ => true)
            (.push (.inl .tmp) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .appendZeros))))))
  | .inl .appendZeros =>
    .pop (.inl .cnt) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inl .tmp) (fun _ => false)
            (.push (.inl .tmp) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .appendZeros)))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp)))
  | .inl .cmp =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.branch (fun v => (aOpt M v).getD false)
          (.pop (.inl .uSav) (fun _ o => .inl o)
            (.branch (fun v => (aOpt M v) == some true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp))
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU)))))
          (.pop (.inl .uSav) (fun _ o => .inl o)
            (.branch (fun v => (aOpt M v) == some false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .cmp))
              (.push (.inl .out) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))))))
        (.pop (.inl .uSav) (fun _ o => .inl o)
          (.branch (fun v => (aOpt M v).isNone)
            (.push (.inl .out) (fun _ => true)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU)))
            (.push (.inl .out) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))))))
  | .inl .drainU =>
    .pop (.inl .uSav) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainU))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainT)))
  | .inl .drainT =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainT))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainC)))
  | .inl .drainC =>
    .pop (.inl .cnt) (fun _ o => .inl o)
      (.branch (fun v => (aOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainC))
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftAStmt M (M.tm.m l)

private noncomputable abbrev accTM : FinTM2 where
  K := AK M
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := AΓ M
  Λ := AΛ M
  main := .inl .undelU
  σ := Aσ M
  initialState := .inl none
  m := accProg M

private abbrev ACfg := TM2.Cfg (AΓ M) (AΛ M) (Aσ M)

private noncomputable def aIter (n : ℕ) (c : ACfg M) : Option (ACfg M) :=
  (fun o => Option.bind o (TM2.step (accProg M)))^[n] (some c)

private lemma aIter_succ (n : ℕ) (c₁ c₂ : ACfg M) (h : TM2.step (accProg M) c₁ = some c₂) :
    aIter M (n + 1) c₁ = aIter M n c₂ := by
  dsimp only [aIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma aIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : ACfg M}
    (h₁ : aIter M n₁ c₁ = some c₂) (h₂ : aIter M n₂ c₂ = some c₃) :
    aIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [aIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_undelU (rest : List Bool) :
    ∀ (xs acc : List Bool),
      aIter M (xs.length + 1)
        ⟨some (.inl .undelU), .inl none, mkAStk M (delimit xs ++ rest) acc [] [] [] (empAM M)⟩ =
      some ⟨some (.inl .revW), .inl none,
        mkAStk M rest (xs.reverse ++ acc) [] [] [] (empAM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, delimit, aOpt, aupd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .undelU), .inl none, mkAStk M (delimit (b :: t) ++ rest) acc [] [] [] (empAM M)⟩ =
      some ⟨some (.inl .undelU), .inl none,
        mkAStk M (delimit t ++ rest) (b :: acc) [] [] [] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, delimit, aOpt, aupd_inp, aupd_uSav]
    rw [aIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revW (uSav : List Bool) :
    ∀ (w acc cnt : List Bool),
      aIter M (w.length + 1)
        ⟨some (.inl .revW), .inl none, mkAStk M (bitEncode w) uSav acc cnt [] (empAM M)⟩ =
      some ⟨some (.inl .checkLast), .inl none,
        mkAStk M [] uSav ((bitEncode w).reverse ++ acc)
          (List.replicate w.length true ++ cnt) [] (empAM M)⟩ := by
  intro w; induction w with
  | nil =>
    intro acc cnt
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, bitEncode, bitEncode_list_nil, aOpt, aupd_inp]
  | cons b t ih =>
    intro acc cnt; rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .revW), .inl none, mkAStk M (bitEncode (b :: t)) uSav acc cnt [] (empAM M)⟩ =
      some ⟨some (.inl .revW), .inl none,
        mkAStk M (bitEncode t) uSav (false :: b :: true :: acc) (true :: cnt) [] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, bitEncode, bitEncode_list_cons,
        aOpt, aupd_inp, aupd_tmp, aupd_cnt]
    rw [aIter_succ M (t.length + 1) _ _ hst, ih (false :: b :: true :: acc) (true :: cnt)]
    simp only [bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_drainU (tmp cnt : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      aIter M (xs.length + 1)
        ⟨some (.inl .drainU), .inl none, mkAStk M [] xs tmp cnt [ans] (empAM M)⟩ =
      some ⟨some (.inl .drainT), .inl none, mkAStk M [] [] tmp cnt [ans] (empAM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_uSav]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .drainU), .inl none, mkAStk M [] (b :: t) tmp cnt [ans] (empAM M)⟩ =
      some ⟨some (.inl .drainU), .inl none, mkAStk M [] t tmp cnt [ans] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_uSav]
    rw [aIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainT (cnt : List Bool) (ans : Bool) :
    ∀ xs : List Bool,
      aIter M (xs.length + 1)
        ⟨some (.inl .drainT), .inl none, mkAStk M [] [] xs cnt [ans] (empAM M)⟩ =
      some ⟨some (.inl .drainC), .inl none, mkAStk M [] [] [] cnt [ans] (empAM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .drainT), .inl none, mkAStk M [] [] (b :: t) cnt [ans] (empAM M)⟩ =
      some ⟨some (.inl .drainT), .inl none, mkAStk M [] [] t cnt [ans] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp]
    rw [aIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainC (ans : Bool) :
    ∀ xs : List Bool,
      aIter M (xs.length + 1)
        ⟨some (.inl .drainC), .inl none, mkAStk M [] [] [] xs [ans] (empAM M)⟩ =
      some (haltList (accTM M) (List.map (Equiv.refl Bool).invFun [ans])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine aIter_succ M 0 _ _ ?_
    simp only [TM2.step, accProg, TM2.stepAux, mkAStk, List.head?_nil, List.tail_nil,
      aOpt, Option.isSome_none, cond_false, aupd_cnt]
    congr 1; dsimp only [haltList, accTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk]
    · simp [mkAStk, empAM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .drainC), .inl none, mkAStk M [] [] [] (b :: t) [ans] (empAM M)⟩ =
      some ⟨some (.inl .drainC), .inl none, mkAStk M [] [] [] t [ans] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_cnt]
    rw [aIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainAll (uSav tmp cnt : List Bool) (ans : Bool) :
    aIter M ((uSav.length + 1) + (tmp.length + 1) + (cnt.length + 1))
      ⟨some (.inl .drainU), .inl none, mkAStk M [] uSav tmp cnt [ans] (empAM M)⟩ =
    some (haltList (accTM M) (List.map (Equiv.refl Bool).invFun [ans])) :=
  aIter_trans M (aIter_trans M (run_drainU M tmp cnt ans uSav) (run_drainT M cnt ans tmp))
    (run_drainC M ans cnt)

private lemma run_aRevToK0 (uSav cnt : List Bool) :
    ∀ (xs acc : List Bool),
      aIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkAStk M [] uSav xs cnt [] (mkAK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkAStk M [] uSav [] cnt [] (mkAK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hupd : Function.update (mkAK0 M (acc.map M.inputAlphabet.invFun)) M.tm.k₀
        (M.inputAlphabet.invFun b :: mkAK0 M (acc.map M.inputAlphabet.invFun) M.tm.k₀) =
        mkAK0 M ((b :: acc).map M.inputAlphabet.invFun) := by
      funext k; by_cases h : k = M.tm.k₀
      · subst h; simp [Function.update, mkAK0]
      · simp [Function.update, mkAK0, h]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkAStk M [] uSav (b :: t) cnt [] (mkAK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkAStk M [] uSav t cnt [] (mkAK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp only [TM2.step, accProg, TM2.stepAux, mkAStk, List.head?_cons, List.tail_cons,
        aOpt, Option.isSome_some, cond_true, Option.getD_some, aupd_tmp, aupd_inr, hupd]
    rw [aIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftACfg (uSav cnt : List Bool) (c : M.tm.Cfg) : ACfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkAStk M [] uSav [] cnt [] c.stk⟩
  | none => ⟨some (.inl .revK1), .inl none, mkAStk M [] uSav [] cnt [] c.stk⟩

private lemma stepAux_liftA (uSav cnt : List Bool) (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftAStmt M q) (.inr v) (mkAStk M [] uSav [] cnt [] S) =
      liftACfg M uSav cnt (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih =>
    intro v S; simp only [liftAStmt, TM2.stepAux, mkAStk, aupd_inr]; exact ih v _
  | peek k g q ih =>
    intro v S; simp only [liftAStmt, TM2.stepAux, mkAStk]; exact ih _ S
  | pop k g q ih =>
    intro v S; simp only [liftAStmt, TM2.stepAux, mkAStk, aupd_inr]; exact ih _ _
  | load g q ih =>
    intro v S; simp only [liftAStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftAStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_aM (uSav cnt : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      aIter M t (liftACfg M uSav cnt c₁) = some (liftACfg M uSav cnt c₂) := by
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
      have hst : TM2.step (accProg M) (liftACfg M uSav cnt ⟨some l, v, S⟩) =
          some (liftACfg M uSav cnt (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftACfg, TM2.step, accProg]
        exact congrArg some (stepAux_liftA M uSav cnt (M.tm.m l) v S)
      rw [aIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma run_aRevK1 (uSav cnt : List Bool) :
    ∀ (xs acc : List Bool),
      aIter M (xs.length + 1)
        ⟨some (.inl .revK1), .inl none,
          mkAStk M [] uSav acc cnt [] (mkAK1 M (xs.map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .appendZeros), .inl none,
        mkAStk M [] uSav (false :: true :: true :: (xs.reverse ++ acc)) cnt [] (empAM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine aIter_succ M 0 _ _ ?_
    simp only [TM2.step, accProg, TM2.stepAux, mkAStk, List.map_nil, mkAK1_nil, empAM,
      List.head?_nil, List.tail_nil, Option.map_none, aOpt, Option.isSome_none, cond_false,
      aupd_inr, aupd_tmp]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · by_cases h : j = M.tm.k₁
      · subst h; simp [mkAStk, Function.update, empAM]
      · simp [mkAStk, Function.update, empAM, h]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (accProg M)
        ⟨some (.inl .revK1), .inl none,
          mkAStk M [] uSav acc cnt [] (mkAK1 M ((b :: t).map M.outputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revK1), .inl none,
        mkAStk M [] uSav (b :: acc) cnt [] (mkAK1 M (t.map M.outputAlphabet.invFun))⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_inr, aupd_tmp, mkAK1_at, upd_mkAK1]
    rw [aIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_appendZeros (uSav : List Bool) :
    ∀ (n : ℕ) (acc : List Bool),
      aIter M (n + 1)
        ⟨some (.inl .appendZeros), .inl none,
          mkAStk M [] uSav acc (List.replicate n true) [] (empAM M)⟩ =
      some ⟨some (.inl .cmp), .inl none,
        mkAStk M [] uSav ((repF n).reverse ++ acc) [] [] (empAM M)⟩ := by
  intro n; induction n with
  | zero =>
    intro acc
    refine aIter_succ M 0 _ _ ?_
    simp [TM2.step, accProg, TM2.stepAux, mkAStk, repF, aOpt, aupd_cnt]
  | succ n ih =>
    intro acc
    have hst : TM2.step (accProg M)
        ⟨some (.inl .appendZeros), .inl none,
          mkAStk M [] uSav acc (List.replicate (n + 1) true) [] (empAM M)⟩ =
      some ⟨some (.inl .appendZeros), .inl none,
        mkAStk M [] uSav (false :: false :: true :: acc) (List.replicate n true) [] (empAM M)⟩ := by
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, List.replicate_succ, aOpt, aupd_cnt, aupd_tmp]
    rw [aIter_succ M (n + 1) _ _ hst, ih]
    have hrep : (repF (n + 1)).reverse = (repF n).reverse ++ [false, false, true] := by
      rw [show n + 1 = 1 + n by omega, repF_add, List.reverse_append]; rfl
    rw [hrep, List.append_assoc]; rfl

private lemma run_cmp :
    ∀ (xs ys : List Bool),
      ∃ t ≤ xs.length + ys.length + 4,
        aIter M t ⟨some (.inl .cmp), .inl none, mkAStk M [] ys xs [] [] (empAM M)⟩ =
        some (haltList (accTM M) (List.map (Equiv.refl Bool).invFun [decide (ys = xs)])) := by
  intro xs; induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil =>
      have s1 : aIter M 1 ⟨some (.inl .cmp), .inl none, mkAStk M [] [] [] [] [] (empAM M)⟩ =
          some ⟨some (.inl .drainU), .inl none, mkAStk M [] [] [] [] [true] (empAM M)⟩ := by
        refine aIter_succ M 0 _ _ ?_
        simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_uSav, aupd_out]
      have s2 := run_drainAll M [] [] [] true
      exact ⟨1 + _, by simp, aIter_trans M s1 s2⟩
    | cons y yt =>
      have s1 : aIter M 1
          ⟨some (.inl .cmp), .inl none, mkAStk M [] (y :: yt) [] [] [] (empAM M)⟩ =
          some ⟨some (.inl .drainU), .inl none, mkAStk M [] yt [] [] [false] (empAM M)⟩ := by
        refine aIter_succ M 0 _ _ ?_
        simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_uSav, aupd_out]
      have s2 := run_drainAll M yt [] [] false
      exact ⟨1 + _, by simp; omega, aIter_trans M s1 s2⟩
  | cons x xt ih =>
    intro ys
    cases ys with
    | nil =>
      have s1 : aIter M 1
          ⟨some (.inl .cmp), .inl none, mkAStk M [] [] (x :: xt) [] [] (empAM M)⟩ =
          some ⟨some (.inl .drainU), .inl none, mkAStk M [] [] xt [] [false] (empAM M)⟩ := by
        refine aIter_succ M 0 _ _ ?_
        cases x <;> simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_uSav, aupd_out]
      have s2 := run_drainAll M [] xt [] false
      exact ⟨1 + _, by simp; omega, aIter_trans M s1 s2⟩
    | cons y yt =>
      by_cases hxy : y = x
      · subst hxy
        have s1 : aIter M 1
            ⟨some (.inl .cmp), .inl none, mkAStk M [] (y :: yt) (y :: xt) [] [] (empAM M)⟩ =
            some ⟨some (.inl .cmp), .inl none, mkAStk M [] yt xt [] [] (empAM M)⟩ := by
          refine aIter_succ M 0 _ _ ?_
          cases y <;> simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_uSav]
        obtain ⟨t, ht_le, ht_run⟩ := ih yt
        have hdec : decide (y :: yt = y :: xt) = decide (yt = xt) := by simp
        rw [hdec]
        exact ⟨1 + t, by simp; omega, aIter_trans M s1 ht_run⟩
      · have s1 : aIter M 1
            ⟨some (.inl .cmp), .inl none, mkAStk M [] (y :: yt) (x :: xt) [] [] (empAM M)⟩ =
            some ⟨some (.inl .drainU), .inl none, mkAStk M [] yt xt [] [false] (empAM M)⟩ := by
          refine aIter_succ M 0 _ _ ?_
          cases x <;> cases y <;> simp at hxy <;>
            simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_uSav, aupd_out]
        have s2 := run_drainAll M yt xt [] false
        have hdec : decide (y :: yt = x :: xt) = false := by simp [hxy]
        rw [hdec]
        exact ⟨1 + _, by simp; omega, aIter_trans M s1 s2⟩

private noncomputable def accTimePoly : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X + Polynomial.C 30 +
  Polynomial.C (2 * maxPush M.tm + 1) * M.time

private lemma acc_exists_steps (p : List Bool × List Bool) :
    ∃ t ≤ (accTimePoly M).eval (bitEncode p).length,
      aIter M t (initList (accTM M) (List.map (Equiv.refl Bool).invFun (bitEncode p))) =
      some (haltList (accTM M) (List.map (Equiv.refl Bool).invFun [myAcceptFun f p.1 p.2])) := by
  rcases p with ⟨u, w⟩
  set N := (delimit (bitEncode u) ++ bitEncode w).length
  have hEncIn : (bitEncode (u, w)) = delimit (bitEncode u) ++ bitEncode w := rfl
  have hN_eq : N = 2 * (bitEncode u).length + 1 + (bitEncode w).length := by
    dsimp only [N]; rw [List.length_append, length_delimit]
  have hW_len : (bitEncode w).length = 3 * w.length := bitEncode_list_len w
  have hInit : initList (accTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (u, w))) =
      ⟨some (.inl .undelU), .inl none,
        mkAStk M (delimit (bitEncode u) ++ bitEncode w) [] [] [] [] (empAM M)⟩ := by
    dsimp only [initList, accTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkAStk, hEncIn]
    · simp [mkAStk, empAM]
  have s1 := run_undelU M (bitEncode w) (bitEncode u) []
  simp only [List.append_nil] at s1
  have s2 := run_revW M (bitEncode u).reverse w [] []
  simp only [List.append_nil] at s2
  have hPT : (accTimePoly M).eval N =
      6 * N + 30 + (2 * maxPush M.tm + 1) * M.time.eval N := by
    simp only [accTimePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPT_exp : (2 * maxPush M.tm + 1) * M.time.eval N =
      2 * (maxPush M.tm * M.time.eval N) + M.time.eval N := by ring
  cases w using List.reverseRecOn with
  | nil =>
    have s3 : aIter M 1
        ⟨some (.inl .checkLast), .inl none,
          mkAStk M [] (bitEncode u).reverse [] [] [] (empAM M)⟩ =
        some ⟨some (.inl .drainU), .inl none,
          mkAStk M [] (bitEncode u).reverse [] [] [false] (empAM M)⟩ := by
      refine aIter_succ M 0 _ _ ?_
      simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_out]
    have s4 := run_drainAll M (bitEncode u).reverse [] [] false
    simp only [List.length_reverse] at s4
    have cAll := aIter_trans M (aIter_trans M s1 s2) (aIter_trans M s3 s4)
    rw [← hInit] at cAll
    have hVal : myAcceptFun f u [] = false := by simp [myAcceptFun]
    rw [hVal]
    refine ⟨_, ?_, cAll⟩
    rw [hEncIn]; change _ ≤ (accTimePoly M).eval N; rw [hPT]; omega
  | append_singleton pre last =>
    have hRevW : (bitEncode (pre ++ [last])).reverse =
        false :: last :: true :: (bitEncode pre).reverse := by
      dsimp only [bitEncode]
      rw [bitEncode_append]; simp [bitEncode_list_cons, bitEncode_list_nil]
    cases last with
    | false =>
      have s3 : aIter M 1
          ⟨some (.inl .checkLast), .inl none,
            mkAStk M [] (bitEncode u).reverse (bitEncode (pre ++ [false])).reverse
              (List.replicate (pre ++ [false]).length true) [] (empAM M)⟩ =
          some ⟨some (.inl .drainU), .inl none,
            mkAStk M [] (bitEncode u).reverse (bitEncode pre).reverse
              (List.replicate (pre ++ [false]).length true) [false] (empAM M)⟩ := by
        rw [hRevW]
        refine aIter_succ M 0 _ _ ?_
        simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp, aupd_out]
      have s4 := run_drainAll M (bitEncode u).reverse (bitEncode pre).reverse
        (List.replicate (pre ++ [false]).length true) false
      simp only [List.length_reverse, List.length_replicate] at s4
      have cAll := aIter_trans M (aIter_trans M s1 s2) (aIter_trans M s3 s4)
      rw [← hInit] at cAll
      have hVal : myAcceptFun f u (pre ++ [false]) = false := by simp [myAcceptFun]
      rw [hVal]
      have hPre_le : (bitEncode pre).length ≤ (bitEncode (pre ++ [false])).length := by
        dsimp only [bitEncode]
        rw [bitEncode_list_len, bitEncode_list_len]; simp
      refine ⟨_, ?_, cAll⟩
      rw [hEncIn]; change _ ≤ (accTimePoly M).eval N; rw [hPT]; omega
    | true =>
      let cnt := List.replicate (pre ++ [true]).length true
      have s3 : aIter M 1
          ⟨some (.inl .checkLast), .inl none,
            mkAStk M [] (bitEncode u).reverse (bitEncode (pre ++ [true])).reverse
              cnt [] (empAM M)⟩ =
          some ⟨some (.inl .revToK0), .inl none,
            mkAStk M [] (bitEncode u).reverse (bitEncode pre).reverse cnt [] (empAM M)⟩ := by
        rw [hRevW]
        refine aIter_succ M 0 _ _ ?_
        simp [TM2.step, accProg, TM2.stepAux, mkAStk, aOpt, aupd_tmp]
      have s4 := run_aRevToK0 M (bitEncode u).reverse cnt (bitEncode pre).reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
        mkAK0_nil] at s4
      let hm := M.outputsFun pre
      have hMInit : liftACfg M (bitEncode u).reverse cnt
            (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode pre))) =
          ⟨some (.inr M.tm.main), .inr M.tm.initialState,
            mkAStk M [] (bitEncode u).reverse [] cnt []
              (mkAK0 M ((bitEncode pre).map M.inputAlphabet.invFun))⟩ := by
        dsimp only [liftACfg, initList]; congr 1; funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkAStk, mkAK0]; split_ifs with h
          · subst h; rfl
          · rfl
      have hMHalt : liftACfg M (bitEncode u).reverse cnt
            (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f pre)))) =
          ⟨some (.inl .revK1), .inl none,
            mkAStk M [] (bitEncode u).reverse [] cnt []
              (mkAK1 M ((bitEncode (f pre)).map M.outputAlphabet.invFun))⟩ := by
        dsimp only [liftACfg, haltList]; congr 1; funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkAStk, mkAK1]; split_ifs with h
          · subst h; rfl
          · rfl
      have s5 : aIter M hm.steps (liftACfg M (bitEncode u).reverse cnt
            (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode pre)))) =
          some (liftACfg M (bitEncode u).reverse cnt
            (haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f pre))))) :=
        run_aM M (bitEncode u).reverse cnt hm.steps _ _ hm.evals_in_steps
      rw [hMInit, hMHalt] at s5
      have s6 := run_aRevK1 M (bitEncode u).reverse cnt (bitEncode (f pre)) []
      simp only [List.append_nil] at s6
      have s7 := run_appendZeros M (bitEncode u).reverse (pre ++ [true]).length
        (false :: true :: true :: (bitEncode (f pre)).reverse)
      let rhs := f pre ++ (true :: List.replicate (pre ++ [true]).length false)
      have hRhsRev : (repF (pre ++ [true]).length).reverse ++
          (false :: true :: true :: (bitEncode (f pre)).reverse) = (bitEncode rhs).reverse := by
        dsimp only [rhs, bitEncode]
        rw [bitEncode_append, bitEncode_list_cons, bitEncode_replicate_false,
          List.reverse_append]
        simp [List.append_assoc]
      rw [hRhsRev] at s7
      obtain ⟨tCmp, htCmp_le, s8⟩ := run_cmp M (bitEncode rhs).reverse (bitEncode u).reverse
      simp only [List.length_reverse] at htCmp_le
      have cAll := aIter_trans M
        (aIter_trans M (aIter_trans M (aIter_trans M s1 s2) s3) s4)
        (aIter_trans M (aIter_trans M s5 s6) (aIter_trans M s7 s8))
      rw [← hInit] at cAll
      have hVal : myAcceptFun f u (pre ++ [true]) = decide ((bitEncode u).reverse = (bitEncode rhs).reverse) := by
        dsimp only [myAcceptFun, rhs]
        rw [List.getLast?_concat, List.dropLast_concat]
        simp only [decide_true, Bool.true_and]
        refine decide_eq_decide.mpr ?_
        constructor
        · intro heq; rw [heq]
        · intro heq; exact bitEncode_injective (List.reverse_inj.mp heq)
      rw [hVal]
      -- Bound steps
      have hPre_le_N : (bitEncode pre).length ≤ N := by
        have : (bitEncode pre).length ≤ (bitEncode (pre ++ [true])).length := by
          dsimp only [bitEncode]
          rw [bitEncode_list_len, bitEncode_list_len]; simp
        omega
      have hm_le : hm.steps ≤ M.time.eval N :=
        hm.steps_le_m.trans (poly_eval_mono M.time hPre_le_N)
      have hstk : ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f pre)))).stk M.tm.k₁).length ≤
          ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode pre))).stk M.tm.k₁).length +
          hm.steps * maxPush M.tm :=
        iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
      have hinit_all : ∀ k : M.tm.K,
          ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode pre))).stk k).length ≤
          (bitEncode pre).length := by
        intro k; dsimp only [initList]; split_ifs with h
        · subst h; simp
        · simp
      have hinit_k1 := hinit_all M.tm.k₁
      have hhalt_k1 :
          ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f pre)))).stk M.tm.k₁).length =
          (bitEncode (f pre)).length := by
        simp [haltList]
      have hmul : hm.steps * maxPush M.tm ≤ M.time.eval N * maxPush M.tm :=
        Nat.mul_le_mul_right (maxPush M.tm) hm_le
      have hF_le : (bitEncode (f pre)).length ≤ N + maxPush M.tm * M.time.eval N := by
        have : M.time.eval N * maxPush M.tm = maxPush M.tm * M.time.eval N := by ring
        omega
      have hRhs_len : (bitEncode rhs).length = (bitEncode (f pre)).length + 3 + 3 * (pre ++ [true]).length := by
        dsimp only [rhs, bitEncode]
        rw [bitEncode_append, bitEncode_list_cons, bitEncode_replicate_false,
          List.length_append, List.length_cons, List.length_cons, List.length_cons, repF_len]
        omega
      refine ⟨_, ?_, cAll⟩
      rw [hEncIn]; change _ ≤ (accTimePoly M).eval N; rw [hPT, hPT_exp]; omega

private noncomputable def accComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun p : List Bool × List Bool => myAcceptFun f p.1 p.2) where
  tm := accTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := accTimePoly M
  outputsFun p :=
    { steps := (acc_exists_steps M p).choose
      evals_in_steps := (acc_exists_steps M p).choose_spec.2
      steps_le_m := (acc_exists_steps M p).choose_spec.1 }

end AcceptMachine

end OMA.PneNPR2R3H3R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1_H3_R1.H2 := by
  intro f ⟨M⟩
  exact ⟨OMA.PneNPR2R3H3R1H3R1H2.accComputable M⟩
