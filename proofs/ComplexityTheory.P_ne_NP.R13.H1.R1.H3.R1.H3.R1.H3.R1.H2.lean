import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H2`

Given a polynomial-time `FinTM2` deciding `S : List Bool × List Bool → Bool`, we construct a
polynomial-time `FinTM2` deciding `u ↦ match undelimit u with | none => true | some (z, y) => S (z, y)`:
1. Parse `undelimit u` from `bitEncode u` on `.inp`, accumulating `(delimit (bitEncode z)).reverse`
   on `.buf` (each bit `b` of `z` contributes `[false, true, b, true, true, true]`, and the
   terminating `false` tag contributes `[false]`).
2. If malformed (`undelimit u = none`), push `true` to `.out`, drain `.buf`, and halt.
3. Otherwise, copy `bitEncode y` verbatim from `.inp` onto `.buf` so `.buf` holds
   `(bitEncode (z, y)).reverse`, reverse `.buf` onto `M.tm.k₀`, simulate `M`, copy the 1-bit
   answer from `M.tm.k₁` to `.out`, and halt.
-/

namespace OMA.PneNPR13H1R1H3R1H3R1H3R1H2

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

private lemma undelimit_lengths : ∀ {r z y : List Bool}, undelimit r = some (z, y) →
    2 * z.length + 1 + y.length = r.length
  | [], _, _, h => by cases h
  | false :: r', z, y, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp; omega
  | [true], _, _, h => by cases h
  | true :: b :: t, z, y, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨z', y'⟩, ht, hpair⟩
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

private inductive PLoc : Type
  | inp | buf | out
  deriving DecidableEq

private instance : Fintype PLoc :=
  ⟨⟨[PLoc.inp, PLoc.buf, PLoc.out], by decide⟩, fun x => by cases x <;> simp⟩

private inductive PLab : Type
  | parseTag | parseBit | drainFail | copyY | revToK0 | readOut
  deriving DecidableEq

private instance : Fintype PLab :=
  ⟨⟨[PLab.parseTag, PLab.parseBit, PLab.drainFail, PLab.copyY, PLab.revToK0, PLab.readOut],
    by decide⟩, fun x => by cases x <;> simp⟩

section PairUndelMachine

variable {S : List Bool × List Bool → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode S)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev PK := PLoc ⊕ M.tm.K
private abbrev PΓ : PK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev PΛ := PLab ⊕ M.tm.Λ
private abbrev Pσ := Option Bool ⊕ M.tm.σ
private abbrev PStmt := TM2.Stmt (PΓ M) (PΛ M) (Pσ M)

private def pOpt : Pσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftPStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → PStmt M
  | .push k g q => .push (.inr k) (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftPStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftPStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftPStmt q)
  | .load g q => .load (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState)) (liftPStmt q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftPStmt q₁) (liftPStmt q₂)
  | .goto g => .goto (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .readOut)

private def pProg : PΛ M → PStmt M
  | .inl .parseTag =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (pOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.branch (fun s => (pOpt M s).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .parseBit))
              (.push (.inl .buf) (fun _ => false)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .copyY))))))
        (.push (.inl .out) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))))
  | .inl .parseBit =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (pOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.push (.inl .buf) (fun _ => true)
              (.push (.inl .buf) (fun _ => true)
                (.push (.inl .buf) (fun _ => true)
                  (.push (.inl .buf) (fun s => (pOpt M s).getD false)
                    (.push (.inl .buf) (fun _ => true)
                      (.push (.inl .buf) (fun _ => false)
                        (.load (fun _ => .inl none) (.goto fun _ => .inl .parseTag))))))))))
        (.push (.inl .out) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))))
  | .inl .drainFail =>
    .pop (.inl .buf) (fun _ x => .inl x)
      (.branch (fun s => (pOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainFail))
        (.load (fun _ => .inl none) .halt))
  | .inl .copyY =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (pOpt M s).isSome)
        (.push (.inl .buf) (fun s => (pOpt M s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyY)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .buf) (fun _ x => .inl x)
      (.branch (fun s => (pOpt M s).isSome)
        (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((pOpt M s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .readOut =>
    .pop (.inr M.tm.k₁) (fun _ x => .inl (x.map M.outputAlphabet.toFun))
      (.push (.inl .out) (fun s => (pOpt M s).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftPStmt M (M.tm.m l)

private noncomputable abbrev pTM : FinTM2 where
  K := PK M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := PΓ M
  Λ := PΛ M
  main := .inl .parseTag
  ΛFin := inferInstance
  σ := Pσ M
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := pProg M

private abbrev PCfg := TM2.Cfg (PΓ M) (PΛ M) (Pσ M)
private abbrev PStk := ∀ k : PK M, List (PΓ M k)

private def mkPStk (inp buf out : List Bool) (mStk : ∀ k : M.tm.K, List (M.tm.Γ k)) : PStk M
  | .inl .inp => inp
  | .inl .buf => buf
  | .inl .out => out
  | .inr k => mStk k

private def empPM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkPK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkPK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkPK0_nil : mkPK0 M [] = empPM M := by
  funext k; dsimp only [mkPK0, empPM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkPK0_at (xs : List (M.tm.Γ M.tm.k₀)) : mkPK0 M xs M.tm.k₀ = xs := by
  simp [mkPK0]

private lemma upd_mkPK0 (xs ys : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkPK0 M xs) M.tm.k₀ ys = mkPK0 M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkPK0]
  · simp [Function.update, mkPK0, h]

private lemma mkPK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkPK1 M xs M.tm.k₁ = xs := by
  simp [mkPK1]

private lemma upd_mkPK1_nil (xs : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkPK1 M xs) M.tm.k₁ [] = empPM M := by
  funext k; by_cases h : k = M.tm.k₁
  · subst h; simp [Function.update, empPM]
  · simp [Function.update, mkPK1, empPM, h]

private lemma pupd_inp (inp buf out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkPStk M inp buf out mStk) (.inl .inp) v = mkPStk M v buf out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma pupd_buf (inp buf out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkPStk M inp buf out mStk) (.inl .buf) v = mkPStk M inp v out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma pupd_out (inp buf out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkPStk M inp buf out mStk) (.inl .out) v = mkPStk M inp buf v mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma pupd_inr (inp buf out : List Bool) (mStk) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkPStk M inp buf out mStk) (.inr k) v =
    mkPStk M inp buf out (Function.update mStk k v) := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkPStk]
    · simp [Function.update, mkPStk, h]

private noncomputable def pIter (n : ℕ) (c : PCfg M) : Option (PCfg M) :=
  (fun o => Option.bind o (TM2.step (pProg M)))^[n] (some c)

private lemma pIter_succ (n : ℕ) (c₁ c₂ : PCfg M) (h : TM2.step (pProg M) c₁ = some c₂) :
    pIter M (n + 1) c₁ = pIter M n c₂ := by
  dsimp only [pIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : PCfg M}
    (h₁ : pIter M n₁ c₁ = some c₂) (h₂ : pIter M n₂ c₂ = some c₃) :
    pIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [pIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_pDrainFail :
    ∀ xs : List Bool,
      pIter M (xs.length + 1)
        ⟨some (.inl .drainFail), .inl none, mkPStk M [] xs [true] (empPM M)⟩ =
      some (haltList (pTM M) (List.map (Equiv.refl Bool).invFun [true])) := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine pIter_succ M 0 _ _ ?_
    simp only [TM2.step, pProg, TM2.stepAux, mkPStk, List.head?_nil, List.tail_nil,
      pOpt, Option.isSome_none, cond_false, pupd_buf]
    congr 1; dsimp only [haltList, pTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkPStk]
    · simp [mkPStk, empPM]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (pProg M)
        ⟨some (.inl .drainFail), .inl none, mkPStk M [] (b :: t) [true] (empPM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkPStk M [] t [true] (empPM M)⟩ := by
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_buf]
    rw [pIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_pParse_none :
    ∀ (u buf : List Bool), undelimit u = none →
      ∃ t ≤ 4 * u.length + buf.length + 3,
        pIter M t ⟨some (.inl .parseTag), .inl none, mkPStk M (bitEncode u) buf [] (empPM M)⟩ =
        some (haltList (pTM M) (List.map (Equiv.refl Bool).invFun [true])) := by
  intro u
  match u with
  | [] =>
    intro buf _
    have s1 : pIter M 1
        ⟨some (.inl .parseTag), .inl none, mkPStk M [] buf [] (empPM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkPStk M [] buf [true] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp, pupd_out]
    exact ⟨1 + (buf.length + 1), by simp; omega, pIter_trans M s1 (run_pDrainFail M buf)⟩
  | false :: _ => intro _ h; simp [undelimit] at h
  | [true] =>
    intro buf _
    have s1 : pIter M 1
        ⟨some (.inl .parseTag), .inl none, mkPStk M [true, true, false] buf [] (empPM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none, mkPStk M [] buf [] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp]
    have s2 : pIter M 1
        ⟨some (.inl .parseBit), .inl none, mkPStk M [] buf [] (empPM M)⟩ =
      some ⟨some (.inl .drainFail), .inl none, mkPStk M [] buf [true] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp, pupd_out]
    exact ⟨1 + 1 + (buf.length + 1), by simp; omega,
      pIter_trans M (pIter_trans M s1 s2) (run_pDrainFail M buf)⟩
  | true :: b :: rest =>
    intro buf hnone
    have hrest : undelimit rest = none := by
      simp only [undelimit, Option.map_eq_none_iff] at hnone; exact hnone
    have s1 : pIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkPStk M (true :: true :: false :: true :: b :: false :: bitEncode rest) buf [] (empPM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkPStk M (true :: b :: false :: bitEncode rest) buf [] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp]
    have s2 : pIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkPStk M (true :: b :: false :: bitEncode rest) buf [] (empPM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkPStk M (bitEncode rest) (false :: true :: b :: true :: true :: true :: buf) [] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp, pupd_buf]
    obtain ⟨tr, htr, sr⟩ := run_pParse_none rest (false :: true :: b :: true :: true :: true :: buf) hrest
    exact ⟨1 + 1 + tr, by simp only [List.length_cons] at htr ⊢; omega,
      pIter_trans M (pIter_trans M s1 s2) sr⟩

private lemma run_pParse_some :
    ∀ (u z y buf : List Bool), undelimit u = some (z, y) →
      pIter M (2 * z.length + 1)
        ⟨some (.inl .parseTag), .inl none, mkPStk M (bitEncode u) buf [] (empPM M)⟩ =
      some ⟨some (.inl .copyY), .inl none,
        mkPStk M (bitEncode y) ((delimit (bitEncode z)).reverse ++ buf) [] (empPM M)⟩ := by
  intro u
  match u with
  | [] => intro _ _ _ h; cases h
  | [true] => intro _ _ _ h; cases h
  | false :: y' =>
    intro z y buf h
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine pIter_succ M 0 _ _ ?_
    simp [TM2.step, pProg, TM2.stepAux, mkPStk, delimit, bitEncode, bitEncode_list_cons,
      bitEncode_list_nil, pOpt, pupd_inp, pupd_buf]
  | true :: b :: t =>
    intro z y buf h
    simp only [undelimit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨z', y'⟩, ht, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have s1 : pIter M 1
        ⟨some (.inl .parseTag), .inl none,
          mkPStk M (true :: true :: false :: true :: b :: false :: bitEncode t) buf [] (empPM M)⟩ =
      some ⟨some (.inl .parseBit), .inl none,
        mkPStk M (true :: b :: false :: bitEncode t) buf [] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp]
    have s2 : pIter M 1
        ⟨some (.inl .parseBit), .inl none,
          mkPStk M (true :: b :: false :: bitEncode t) buf [] (empPM M)⟩ =
      some ⟨some (.inl .parseTag), .inl none,
        mkPStk M (bitEncode t) (false :: true :: b :: true :: true :: true :: buf) [] (empPM M)⟩ := by
      refine pIter_succ M 0 _ _ ?_
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp, pupd_buf]
    have s3 := run_pParse_some t z' y' (false :: true :: b :: true :: true :: true :: buf) ht
    have hcomb := pIter_trans M (pIter_trans M s1 s2) s3
    rw [show 1 + 1 + (2 * z'.length + 1) = 2 * (b :: z').length + 1 by simp; omega] at hcomb
    change pIter M _
      ⟨some (.inl .parseTag), .inl none,
        mkPStk M (true :: true :: false :: true :: b :: false :: bitEncode t) buf [] (empPM M)⟩ = _
    rw [hcomb]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkPStk, delimit, bitEncode, bitEncode_list_cons, List.reverse_cons,
        List.append_assoc]
    · rfl

private lemma run_pCopyY :
    ∀ (xs acc : List Bool),
      pIter M (xs.length + 1)
        ⟨some (.inl .copyY), .inl none, mkPStk M xs acc [] (empPM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkPStk M [] (xs.reverse ++ acc) [] (empPM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pIter_succ M 0 _ _ ?_
    simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (pProg M)
        ⟨some (.inl .copyY), .inl none, mkPStk M (b :: t) acc [] (empPM M)⟩ =
      some ⟨some (.inl .copyY), .inl none, mkPStk M t (b :: acc) [] (empPM M)⟩ := by
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_inp, pupd_buf]
    rw [pIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_pRevToK0 :
    ∀ (xs acc : List Bool),
      pIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkPStk M [] xs [] (mkPK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkPStk M [] [] [] (mkPK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine pIter_succ M 0 _ _ ?_
    simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_buf]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (pProg M)
        ⟨some (.inl .revToK0), .inl none,
          mkPStk M [] (b :: t) [] (mkPK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToK0), .inl none,
        mkPStk M [] t [] (mkPK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, pProg, TM2.stepAux, mkPStk, pOpt, pupd_buf, pupd_inr, mkPK0_at, upd_mkPK0]
    rw [pIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftPCfg (c : M.tm.Cfg) : PCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkPStk M [] [] [] c.stk⟩
  | none => ⟨some (.inl .readOut), .inl none, mkPStk M [] [] [] c.stk⟩

private lemma stepAux_liftP (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftPStmt M q) (.inr v) (mkPStk M [] [] [] S) =
      liftPCfg M (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftPStmt, TM2.stepAux, mkPStk, pupd_inr]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftPStmt, TM2.stepAux, mkPStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftPStmt, TM2.stepAux, mkPStk, pupd_inr]; exact ih _ _
  | load g q ih => intro v S; simp only [liftPStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftPStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_pM :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      pIter M t (liftPCfg M c₁) = some (liftPCfg M c₂) := by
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
      have hst : TM2.step (pProg M) (liftPCfg M ⟨some l, v, S⟩) =
          some (liftPCfg M (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftPCfg, TM2.step, pProg]
        exact congrArg some (stepAux_liftP M (M.tm.m l) v S)
      rw [pIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_pReadOut (b : Bool) :
    pIter M 1
      ⟨some (.inl .readOut), .inl none, mkPStk M [] [] [] (mkPK1 M [M.outputAlphabet.invFun b])⟩ =
    some (haltList (pTM M) (List.map (Equiv.refl Bool).invFun [b])) := by
  refine pIter_succ M 0 _ _ ?_
  simp only [TM2.step, pProg, TM2.stepAux, mkPStk, mkPK1_at, List.head?_cons, List.tail_cons,
    Option.map_some, pOpt, Option.getD_some, pupd_inr, upd_mkPK1_nil, pupd_out]
  congr 1; dsimp only [haltList, pTM]; congr 1; funext j; rcases j with j | j
  · cases j <;> simp [mkPStk]
  · simp [mkPStk, empPM]

private noncomputable def pTimePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 10 + M.time

private lemma p_exists_steps (u : List Bool) :
    ∃ t ≤ (pTimePoly M).eval (bitEncode u).length,
      pIter M t (initList (pTM M) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
      some (haltList (pTM M) (List.map (Equiv.refl Bool).invFun
        [match undelimit u with | none => true | some (z, y) => S (z, y)])) := by
  set N := (bitEncode u).length
  have hN_eq : N = 3 * u.length := bitEncode_list_len u
  have hInit : initList (pTM M) (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
      ⟨some (.inl .parseTag), .inl none, mkPStk M (bitEncode u) [] [] (empPM M)⟩ := by
    dsimp only [initList, pTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkPStk]
    · simp [mkPStk, empPM]
  have hPT : (pTimePoly M).eval N = 4 * N + 10 + M.time.eval N := by
    simp only [pTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  cases hUnd : undelimit u with
  | none =>
    obtain ⟨t, ht, sr⟩ := run_pParse_none M u [] hUnd
    rw [← hInit] at sr
    simp only [List.length_nil] at ht
    exact ⟨t, by rw [hPT]; omega, sr⟩
  | some zy =>
    rcases zy with ⟨z, y⟩
    have hLen := undelimit_lengths hUnd
    have hZ_len : (bitEncode z).length = 3 * z.length := bitEncode_list_len z
    have hY_len : (bitEncode y).length = 3 * y.length := bitEncode_list_len y
    have hEncPair : bitEncode (z, y) = delimit (bitEncode z) ++ bitEncode y := rfl
    have hPair_len : (bitEncode (z, y)).length = 2 * (bitEncode z).length + 1 + (bitEncode y).length := by
      rw [hEncPair, List.length_append, length_delimit]
    have s1 := run_pParse_some M u z y [] hUnd
    simp only [List.append_nil] at s1
    have s2 := run_pCopyY M (bitEncode y) (delimit (bitEncode z)).reverse
    have hBufRev : (bitEncode y).reverse ++ (delimit (bitEncode z)).reverse =
        (bitEncode (z, y)).reverse := by
      rw [hEncPair, List.reverse_append]
    rw [hBufRev] at s2
    have s3 := run_pRevToK0 M (bitEncode (z, y)).reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
      mkPK0_nil] at s3
    let hm := M.outputsFun (z, y)
    have hMInit : liftPCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode (z, y)))) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState,
          mkPStk M [] [] [] (mkPK0 M ((bitEncode (z, y)).map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftPCfg, initList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkPStk, mkPK0]; split_ifs with h
        · subst h; rfl
        · rfl
    have hMHalt : liftPCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [S (z, y)])) =
        ⟨some (.inl .readOut), .inl none,
          mkPStk M [] [] [] (mkPK1 M [M.outputAlphabet.invFun (S (z, y))])⟩ := by
      dsimp only [liftPCfg, haltList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkPStk, mkPK1]; split_ifs with h
        · subst h; rfl
        · rfl
    have s4 : pIter M hm.steps (liftPCfg M (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode (z, y))))) =
        some (liftPCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [S (z, y)]))) :=
      run_pM M hm.steps _ _ hm.evals_in_steps
    rw [hMInit, hMHalt] at s4
    have s5 := step_pReadOut M (S (z, y))
    have cAll := pIter_trans M (pIter_trans M (pIter_trans M s1 s2) s3) (pIter_trans M s4 s5)
    rw [← hInit] at cAll
    have hPair_le_N : (bitEncode (z, y)).length ≤ N := by omega
    have hm_le : hm.steps ≤ M.time.eval N :=
      hm.steps_le_m.trans (poly_eval_mono M.time hPair_le_N)
    exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def pComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun u : List Bool => match undelimit u with | none => true | some (z, y) => S (z, y)) where
  tm := pTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pTimePoly M
  outputsFun u :=
    { steps := (p_exists_steps M u).choose
      evals_in_steps := (p_exists_steps M u).choose_spec.2
      steps_le_m := (p_exists_steps M u).choose_spec.1 }

end PairUndelMachine

end OMA.PneNPR13H1R1H3R1H3R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro S ⟨M⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H3R1H3R1H2.pComputable M⟩
