import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H1`

Given a polynomial-time `FinTM2` deciding `L : List Bool → Bool`, we construct a polynomial-time
`FinTM2` deciding `u ↦ match undelimit u with | none => false | some (x, _) => L x`:
1. Parse `undelimit u` from `bitEncode u` on `.inp`, accumulating `(bitEncode x).reverse` on `.xRev`.
2. If malformed (`undelimit u = none`), push `false` to `.out`, drain `.xRev`, and halt.
3. Otherwise (`undelimit u = some (x, rest)`), drain `bitEncode rest` from `.inp`, reverse `.xRev`
   onto `M.tm.k₀`, simulate `M`, copy the 1-bit answer from `M.tm.k₁` to `.out`, and halt.
-/

namespace OMA.PneNPR13H1R1H3R1H3R1H3R1H1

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

private inductive ULoc : Type
  | inp | xRev | out
  deriving DecidableEq

private instance : Fintype ULoc :=
  ⟨⟨[ULoc.inp, ULoc.xRev, ULoc.out], by decide⟩, fun x => by cases x <;> simp⟩

private inductive ULab : Type
  | parseTag | parseBit | drainFail | drainInp | revToK0 | readOut
  deriving DecidableEq

private instance : Fintype ULab :=
  ⟨⟨[ULab.parseTag, ULab.parseBit, ULab.drainFail, ULab.drainInp, ULab.revToK0, ULab.readOut],
    by decide⟩, fun x => by cases x <;> simp⟩

section UndelMachine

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

private def uOpt : Uσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftUStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → UStmt M
  | .push k g q => .push (.inr k) (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftUStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftUStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftUStmt q)
  | .load g q => .load (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState)) (liftUStmt q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftUStmt q₁) (liftUStmt q₂)
  | .goto g => .goto (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState))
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
  K := UK M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := UΓ M
  Λ := UΛ M
  main := .inl .parseTag
  ΛFin := inferInstance
  σ := Uσ M
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := uProg M

private abbrev UCfg := TM2.Cfg (UΓ M) (UΛ M) (Uσ M)
private abbrev UStk := ∀ k : UK M, List (UΓ M k)

private def mkUStk (inp xRev out : List Bool) (mStk : ∀ k : M.tm.K, List (M.tm.Γ k)) : UStk M
  | .inl .inp => inp
  | .inl .xRev => xRev
  | .inl .out => out
  | .inr k => mStk k

private def empUM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkUK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkUK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkUK0_nil : mkUK0 M [] = empUM M := by
  funext k; dsimp only [mkUK0, empUM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkUK0_at (xs : List (M.tm.Γ M.tm.k₀)) : mkUK0 M xs M.tm.k₀ = xs := by
  simp [mkUK0]

private lemma upd_mkUK0 (xs ys : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkUK0 M xs) M.tm.k₀ ys = mkUK0 M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkUK0]
  · simp [Function.update, mkUK0, h]

private lemma mkUK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkUK1 M xs M.tm.k₁ = xs := by
  simp [mkUK1]

private lemma upd_mkUK1_nil (xs : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkUK1 M xs) M.tm.k₁ [] = empUM M := by
  funext k; by_cases h : k = M.tm.k₁
  · subst h; simp [Function.update, empUM]
  · simp [Function.update, mkUK1, empUM, h]

private lemma uupd_inp (inp xRev out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .inp) v = mkUStk M v xRev out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma uupd_xRev (inp xRev out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .xRev) v = mkUStk M inp v out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma uupd_out (inp xRev out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkUStk M inp xRev out mStk) (.inl .out) v = mkUStk M inp xRev v mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma uupd_inr (inp xRev out : List Bool) (mStk) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkUStk M inp xRev out mStk) (.inr k) v =
    mkUStk M inp xRev out (Function.update mStk k v) := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkUStk]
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

private lemma run_drainFail :
    ∀ xs : List Bool,
      uIter M (xs.length + 1)
        ⟨some (.inl .drainFail), .inl none, mkUStk M [] xs [false] (empUM M)⟩ =
      some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine uIter_succ M 0 _ _ ?_
    simp only [TM2.step, uProg, TM2.stepAux, mkUStk, List.head?_nil, List.tail_nil,
      uOpt, Option.isSome_none, cond_false, uupd_xRev]
    congr 1; dsimp only [haltList, uTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk]
    · simp [mkUStk, empUM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (uProg M)
        ⟨some (.inl .drainFail), .inl none, mkUStk M [] (b :: t) [false] (empUM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkUStk M [] t [false] (empUM M)⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev]
    rw [uIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_parse_none :
    ∀ (u xRev : List Bool), undelimit u = none →
      ∃ t ≤ 3 * u.length + xRev.length + 3,
        uIter M t ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode u) xRev [] (empUM M)⟩ =
        some (haltList (uTM M) (List.map (Equiv.refl Bool).invFun [false])) := by
  intro u
  match u with
  | [] =>
    intro xRev _
    have s1 : uIter M 1
        ⟨some (.inl .parseTag), .inl none, mkUStk M [] xRev [] (empUM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkUStk M [] xRev [false] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_out]
    exact ⟨1 + (xRev.length + 1), by simp; omega, uIter_trans M s1 (run_drainFail M xRev)⟩
  | false :: _ => intro _ h; simp [undelimit] at h
  | [true] =>
    intro xRev _
    have s1 : uIter M 1
        ⟨some (.inl .parseTag), .inl none, mkUStk M [true, true, false] xRev [] (empUM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none, mkUStk M [] xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1
        ⟨some (.inl .parseBit), .inl none, mkUStk M [] xRev [] (empUM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkUStk M [] xRev [false] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_out]
    exact ⟨1 + 1 + (xRev.length + 1), by simp; omega,
      uIter_trans M (uIter_trans M s1 s2) (run_drainFail M xRev)⟩
  | true :: b :: rest =>
    intro xRev hnone
    have hrest : undelimit rest = none := by
      simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : uIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkUStk M (true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkUStk M (true :: b :: false :: bitEncode rest) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkUStk M (bitEncode rest) (false :: b :: true :: xRev) [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_xRev]
    obtain ⟨tr, htr, sr⟩ := run_parse_none rest (false :: b :: true :: xRev) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega,
      uIter_trans M (uIter_trans M s1 s2) sr⟩

private lemma run_parse_some :
    ∀ (u x rest xRev : List Bool), undelimit u = some (x, rest) →
      uIter M (2 * x.length + 1)
        ⟨some (.inl .parseTag), .inl none, mkUStk M (bitEncode u) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .drainInp), .inl none,
        mkUStk M (bitEncode rest) ((bitEncode x).reverse ++ xRev) [] (empUM M)⟩ := by
  intro u
  match u with
  | [] => intro _ _ _ h; cases h
  | [true] => intro _ _ _ h; cases h
  | false :: rest' =>
    intro x rest xRev h
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, uProg, TM2.stepAux, mkUStk, bitEncode, bitEncode_list_cons,
      bitEncode_list_nil, uOpt, uupd_inp]
  | true :: b :: t =>
    intro x rest xRev h
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨x', rest'⟩, ht, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have s1 : uIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkUStk M (true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    have s2 : uIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkUStk M (true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkUStk M (bitEncode t) (false :: b :: true :: xRev) [] (empUM M)⟩ := by
      refine uIter_succ M 0 _ _ ?_
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp, uupd_xRev]
    have s3 := run_parse_some t x' rest' (false :: b :: true :: xRev) ht
    have hcomb := uIter_trans M (uIter_trans M s1 s2) s3
    rw [show 1 + 1 + (2 * x'.length + 1) = 2 * (b :: x').length + 1 by simp; omega] at hcomb
    change uIter M _
      ⟨some (.inl .parseTag), .inl none,
        mkUStk M (true :: true :: false :: true :: b :: false :: bitEncode t) xRev [] (empUM M)⟩ = _
    rw [hcomb]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkUStk, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc]
    · rfl

private lemma run_drainInp (xRev : List Bool) :
    ∀ xs : List Bool,
      uIter M (xs.length + 1)
        ⟨some (.inl .drainInp), .inl none, mkUStk M xs xRev [] (empUM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkUStk M [] xRev [] (empUM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (uProg M)
        ⟨some (.inl .drainInp), .inl none, mkUStk M (b :: t) xRev [] (empUM M)⟩ =
      some ⟨some (.inl .drainInp), .inl none, mkUStk M t xRev [] (empUM M)⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_inp]
    rw [uIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_uRevToK0 :
    ∀ (xs acc : List Bool),
      uIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkUStk M [] xs [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkUStk M [] [] [] (mkUK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine uIter_succ M 0 _ _ ?_
    simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (uProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkUStk M [] (b :: t) [] (mkUK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkUStk M [] t [] (mkUK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, uProg, TM2.stepAux, mkUStk, uOpt, uupd_xRev, uupd_inr, mkUK0_at, upd_mkUK0]
    rw [uIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftUCfg (c : M.tm.Cfg) : UCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkUStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl .readOut), .inl none, mkUStk M [] [] [] c.stk⟩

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
      have hst : TM2.step (uProg M) (liftUCfg M ⟨some l, v, S⟩) =
          some (liftUCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftUCfg, TM2.step, uProg]
        exact congrArg some (stepAux_liftU M (M.tm.m l) v S)
      rw [uIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_readOut (b : Bool) :
    uIter M 1
      ⟨some (.inl .readOut), .inl none, mkUStk M [] [] [] (mkUK1 M [M.outputAlphabet.invFun b])⟩ =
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
    simp only [uTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  cases hUnd : undelimit u with
  | none =>
    obtain ⟨t, ht, sr⟩ := run_parse_none M u [] hUnd
    rw [← hInit] at sr
    simp only [List.length_nil] at ht
    exact ⟨t, by rw [hPT]; omega, sr⟩
  | some xr =>
    rcases xr with ⟨x, rest⟩
    have hLen := undelimit_lengths hUnd
    have hX_len : (bitEncode x).length = 3 * x.length := bitEncode_list_len x
    have hRest_len : (bitEncode rest).length = 3 * rest.length := bitEncode_list_len rest
    have s1 := run_parse_some M u x rest [] hUnd
    simp only [List.append_nil] at s1
    have s2 := run_drainInp M (bitEncode x).reverse (bitEncode rest)
    have s3 := run_uRevToK0 M (bitEncode x).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
      mkUK0_nil] at s3
    let hm := M.outputsFun x
    have hMInit : liftUCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState,
          mkUStk M [] [] [] (mkUK0 M ((bitEncode x).map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftUCfg, initList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkUStk, mkUK0]; split_ifs with h
        · subst h; rfl
        · rfl
    have hMHalt : liftUCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [L x])) =
        ⟨some (.inl .readOut), .inl none,
          mkUStk M [] [] [] (mkUK1 M [M.outputAlphabet.invFun (L x)])⟩ := by
      dsimp only [liftUCfg, haltList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkUStk, mkUK1]; split_ifs with h
        · subst h; rfl
        · rfl
    have s4 : uIter M hm.steps (liftUCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x)))) =
        some (liftUCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [L x]))) :=
      run_uM M hm.steps _ _ hm.evals_in_steps
    rw [hMInit, hMHalt] at s4
    have s5 := step_readOut M (L x)
    have cAll := uIter_trans M (uIter_trans M (uIter_trans M s1 s2) s3) (uIter_trans M s4 s5)
    rw [← hInit] at cAll
    have hX_le_N : (bitEncode x).length ≤ N := by omega
    have hm_le : hm.steps ≤ M.time.eval N :=
      hm.steps_le_m.trans (poly_eval_mono M.time hX_le_N)
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def uComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun u : List Bool => match undelimit u with | none => false | some (x, _) => L x) where
  tm := uTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := uTimePoly M
  outputsFun u :=
    { steps := (u_exists_steps M u).choose
      evals_in_steps := (u_exists_steps M u).choose_spec.2
      steps_le_m := (u_exists_steps M u).choose_spec.1 }

end UndelMachine

end OMA.PneNPR13H1R1H3R1H3R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro L ⟨M⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H3R1H3R1H1.uComputable M⟩
