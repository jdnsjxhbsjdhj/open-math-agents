import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1.H3.R1.H3`

Given a polynomial-time `FinTM2` computing `test : ((List Bool × List Bool) × List Bool) → Bool`,
we construct a polynomial-time `FinTM2` computing
`arg ↦ (List.range arg.2.length).map fun i => test (arg.1, delimit arg.2 ++ List.replicate i false)`:
1. Copy `delimit (bitEncode arg.1)` verbatim onto `.base`.
2. Scan `bitEncode arg.2`, pushing `(bitEncode (delimit arg.2)).reverse` onto `.base` and
   counting `arg.2.length` on `.rem`.
3. Loop `arg.2.length` times (`i = 0, 1, ..., arg.2.length - 1`):
   - Push `repF i` onto `M.tm.k₀` while moving `.idx` to `.tmp`, then restore `.idx` incremented by `1`.
   - Copy `.base` onto `M.tm.k₀` (saving in `.tmp`), then restore `.base` from `.tmp`.
   - Simulate `M` on `delimit (bitEncode arg.1) ++ bitEncode (delimit arg.2) ++ repF i`.
   - Pop the 1-bit answer `b_i` from `M.tm.k₁` and push `false :: b_i :: true` onto `.res`.
4. Drain `.base` and `.idx`, reverse `.res` onto `.out`, and halt.
-/

namespace OMA.PneNPR2R2H2R1H3R1H3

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

private def myInvFun (test : ((List Bool × List Bool) × List Bool) → Bool)
    (arg : (List Bool × List Bool) × List Bool) : List Bool :=
  (List.range arg.2.length).map fun i =>
    test (arg.1, delimit arg.2 ++ List.replicate i false)

private inductive QLoc : Type
  | inp | base | tmp | rem | idx | res | out
  deriving DecidableEq

private instance : Fintype QLoc :=
  ⟨⟨[QLoc.inp, QLoc.base, QLoc.tmp, QLoc.rem, QLoc.idx, QLoc.res, QLoc.out], by decide⟩,
    fun x => by cases x <;> simp⟩

private inductive QLab : Type
  | copyDel | copyY
  | loopHead | pushZeros | restoreIdx | pushBase | restoreBase | readBit
  | drainBase | drainIdx | emitOut
  deriving DecidableEq

private instance : Fintype QLab :=
  ⟨⟨[QLab.copyDel, QLab.copyY, QLab.loopHead, QLab.pushZeros, QLab.restoreIdx,
     QLab.pushBase, QLab.restoreBase, QLab.readBit, QLab.drainBase, QLab.drainIdx,
     QLab.emitOut], by decide⟩,
    fun x => by cases x <;> simp⟩

section QueryMachine

variable {test : ((List Bool × List Bool) × List Bool) → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding ((List Bool × List Bool) × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode test)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev QK := QLoc ⊕ M.tm.K
private abbrev QΓ : QK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev QΛ := QLab ⊕ M.tm.Λ
private abbrev Qσ := Option Bool ⊕ M.tm.σ
private abbrev QStmt := TM2.Stmt (QΓ M) (QΛ M) (Qσ M)

private def qOpt : Qσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftQStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → QStmt M
  | .push k g q => .push (.inr k) (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftQStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftQStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => match s with
      | .inr v => .inr (g v o)
      | .inl _ => .inr (g M.tm.initialState o)) (liftQStmt q)
  | .load g q => .load (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState)) (liftQStmt q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr v => g v
      | .inl _ => g M.tm.initialState) (liftQStmt q₁) (liftQStmt q₂)
  | .goto g => .goto (fun s => match s with
      | .inr v => .inr (g v)
      | .inl _ => .inr (g M.tm.initialState))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .readBit)

private def qProg : QΛ M → QStmt M
  | .inl .copyDel =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).getD false)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.push (.inl .base) (fun _ => true)
            (.push (.inl .base) (fun s => (qOpt M s).getD false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .copyDel)))))
        (.push (.inl .base) (fun _ => false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyY))))
  | .inl .copyY =>
    .pop (.inl .inp) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.pop (.inl .inp) (fun _ x => .inl x)
          (.pop (.inl .inp) (fun s _ => s)
            (.push (.inl .base) (fun _ => true)
              (.push (.inl .base) (fun _ => true)
                (.push (.inl .base) (fun _ => false)
                  (.push (.inl .base) (fun _ => true)
                    (.push (.inl .base) (fun s => (qOpt M s).getD false)
                      (.push (.inl .base) (fun _ => false)
                        (.push (.inl .rem) (fun _ => true)
                          (.load (fun _ => .inl none) (.goto fun _ => .inl .copyY)))))))))))
        (.push (.inl .base) (fun _ => true)
          (.push (.inl .base) (fun _ => false)
            (.push (.inl .base) (fun _ => false)
              (.load (fun _ => .inl none) (.goto fun _ => .inl .loopHead))))))
  | .inl .loopHead =>
    .pop (.inl .rem) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .pushZeros))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainBase)))
  | .inl .pushZeros =>
    .pop (.inl .idx) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.push (.inl .tmp) (fun _ => true)
          (.push (.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false)
            (.push (.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun false)
              (.push (.inr M.tm.k₀) (fun _ => M.inputAlphabet.invFun true)
                (.load (fun _ => .inl none) (.goto fun _ => .inl .pushZeros))))))
        (.push (.inl .idx) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreIdx))))
  | .inl .restoreIdx =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.push (.inl .idx) (fun _ => true)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreIdx)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .pushBase)))
  | .inl .pushBase =>
    .pop (.inl .base) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.push (.inl .tmp) (fun s => (qOpt M s).getD false)
          (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((qOpt M s).getD false))
            (.load (fun _ => .inl none) (.goto fun _ => .inl .pushBase))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreBase)))
  | .inl .restoreBase =>
    .pop (.inl .tmp) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.push (.inl .base) (fun s => (qOpt M s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .restoreBase)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .readBit =>
    .pop (.inr M.tm.k₁) (fun _ x => .inl (x.map M.outputAlphabet.toFun))
      (.push (.inl .res) (fun _ => true)
        (.push (.inl .res) (fun s => (qOpt M s).getD false)
          (.push (.inl .res) (fun _ => false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .loopHead)))))
  | .inl .drainBase =>
    .pop (.inl .base) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainBase))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainIdx)))
  | .inl .drainIdx =>
    .pop (.inl .idx) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drainIdx))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
  | .inl .emitOut =>
    .pop (.inl .res) (fun _ x => .inl x)
      (.branch (fun s => (qOpt M s).isSome)
        (.push (.inl .out) (fun s => (qOpt M s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .emitOut)))
        .halt)
  | .inr l => liftQStmt M (M.tm.m l)

private noncomputable abbrev qTM : FinTM2 where
  K := QK M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := QΓ M
  Λ := QΛ M
  main := .inl .copyDel
  ΛFin := inferInstance
  σ := Qσ M
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := qProg M

private abbrev QCfg := TM2.Cfg (QΓ M) (QΛ M) (Qσ M)
private abbrev QStk := ∀ k : QK M, List (QΓ M k)

private def mkQStk (inp base tmp rem idx res out : List Bool)
    (mStk : ∀ k : M.tm.K, List (M.tm.Γ k)) : QStk M
  | .inl .inp => inp
  | .inl .base => base
  | .inl .tmp => tmp
  | .inl .rem => rem
  | .inl .idx => idx
  | .inl .res => res
  | .inl .out => out
  | .inr k => mStk k

private def empQM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkQK0 (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private def mkQK1 (xs : List (M.tm.Γ M.tm.k₁)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₁ then h ▸ xs else []

private lemma mkQK0_nil : mkQK0 M [] = empQM M := by
  funext k; dsimp only [mkQK0, empQM]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma mkQK0_at (xs : List (M.tm.Γ M.tm.k₀)) : mkQK0 M xs M.tm.k₀ = xs := by
  simp [mkQK0]

private lemma upd_mkQK0 (xs ys : List (M.tm.Γ M.tm.k₀)) :
    Function.update (mkQK0 M xs) M.tm.k₀ ys = mkQK0 M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkQK0]
  · simp [Function.update, mkQK0, h]

private lemma mkQK1_at (xs : List (M.tm.Γ M.tm.k₁)) : mkQK1 M xs M.tm.k₁ = xs := by
  simp [mkQK1]

private lemma upd_mkQK1_nil (xs : List (M.tm.Γ M.tm.k₁)) :
    Function.update (mkQK1 M xs) M.tm.k₁ [] = empQM M := by
  funext k; by_cases h : k = M.tm.k₁
  · subst h; simp [Function.update, empQM]
  · simp [Function.update, mkQK1, empQM, h]

private lemma qupd_inp (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .inp) v =
    mkQStk M v base tmp rem idx res out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_base (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .base) v =
    mkQStk M inp v tmp rem idx res out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_tmp (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .tmp) v =
    mkQStk M inp base v rem idx res out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_rem (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .rem) v =
    mkQStk M inp base tmp v idx res out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_idx (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .idx) v =
    mkQStk M inp base tmp rem v res out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_res (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .res) v =
    mkQStk M inp base tmp rem idx v out mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_out (inp base tmp rem idx res out : List Bool) (mStk) (v : List Bool) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inl .out) v =
    mkQStk M inp base tmp rem idx res v mStk := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · rfl

private lemma qupd_inr (inp base tmp rem idx res out : List Bool) (mStk)
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkQStk M inp base tmp rem idx res out mStk) (.inr k) v =
    mkQStk M inp base tmp rem idx res out (Function.update mStk k v) := by
  funext j; rcases j with j | j
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkQStk]
    · simp [Function.update, mkQStk, h]

private noncomputable def qIter (n : ℕ) (c : QCfg M) : Option (QCfg M) :=
  (fun o => Option.bind o (TM2.step (qProg M)))^[n] (some c)

private lemma qIter_succ (n : ℕ) (c₁ c₂ : QCfg M) (h : TM2.step (qProg M) c₁ = some c₂) :
    qIter M (n + 1) c₁ = qIter M n c₂ := by
  dsimp only [qIter]; rw [Function.iterate_succ_apply, Option.bind_some]; exact congrArg _ h

private lemma qIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : QCfg M}
    (h₁ : qIter M n₁ c₁ = some c₂) (h₂ : qIter M n₂ c₂ = some c₃) :
    qIter M (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [qIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private lemma run_copyDel (rest : List Bool) :
    ∀ (xs acc : List Bool),
      qIter M (xs.length + 1)
        ⟨some (.inl .copyDel), .inl none, mkQStk M (delimit xs ++ rest) acc [] [] [] [] [] (empQM M)⟩ =
      some ⟨some (.inl .copyY), .inl none,
        mkQStk M rest ((delimit xs).reverse ++ acc) [] [] [] [] [] (empQM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, delimit, qOpt, qupd_inp, qupd_base]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .copyDel), .inl none,
          mkQStk M (delimit (b :: t) ++ rest) acc [] [] [] [] [] (empQM M)⟩ =
      some ⟨some (.inl .copyDel), .inl none,
        mkQStk M (delimit t ++ rest) (b :: true :: acc) [] [] [] [] [] (empQM M)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, delimit, qOpt, qupd_inp, qupd_base]
    rw [qIter_succ M (t.length + 1) _ _ hst, ih (b :: true :: acc)]
    simp only [delimit, List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private lemma run_copyY :
    ∀ (y acc rem : List Bool),
      qIter M (y.length + 1)
        ⟨some (.inl .copyY), .inl none, mkQStk M (bitEncode y) acc [] rem [] [] [] (empQM M)⟩ =
      some ⟨some (.inl .loopHead), .inl none,
        mkQStk M [] ((bitEncode (delimit y)).reverse ++ acc) []
          (List.replicate y.length true ++ rem) [] [] [] (empQM M)⟩ := by
  intro y; induction y with
  | nil =>
    intro acc rem
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, delimit, bitEncode, bitEncode_list_nil,
      bitEncode_list_cons, qOpt, qupd_inp, qupd_base]
  | cons b t ih =>
    intro acc rem; rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .copyY), .inl none,
          mkQStk M (bitEncode (b :: t)) acc [] rem [] [] [] (empQM M)⟩ =
      some ⟨some (.inl .copyY), .inl none,
        mkQStk M (bitEncode t) (false :: b :: true :: false :: true :: true :: acc) []
          (true :: rem) [] [] [] (empQM M)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, bitEncode, bitEncode_list_cons,
        qOpt, qupd_inp, qupd_base, qupd_rem]
    rw [qIter_succ M (t.length + 1) _ _ hst,
      ih (false :: b :: true :: false :: true :: true :: acc) (true :: rem)]
    simp only [delimit, bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_pushZeros (base rem res : List Bool) :
    ∀ (i : ℕ) (tmp acc : List Bool),
      qIter M (i + 1)
        ⟨some (.inl .pushZeros), .inl none,
          mkQStk M [] base tmp rem (List.replicate i true) res []
            (mkQK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .restoreIdx), .inl none,
        mkQStk M [] base (List.replicate i true ++ tmp) rem [true] res []
          (mkQK0 M ((repF i ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro i; induction i with
  | zero =>
    intro tmp acc
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, repF, qOpt, qupd_idx]
  | succ i ih =>
    intro tmp acc
    have hst : TM2.step (qProg M)
        ⟨some (.inl .pushZeros), .inl none,
          mkQStk M [] base tmp rem (List.replicate (i + 1) true) res []
            (mkQK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .pushZeros), .inl none,
        mkQStk M [] base (true :: tmp) rem (List.replicate i true) res []
          (mkQK0 M ((true :: false :: false :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, List.replicate_succ, qOpt,
        qupd_idx, qupd_tmp, qupd_inr, mkQK0_at, upd_mkQK0]
    rw [qIter_succ M (i + 1) _ _ hst, ih (true :: tmp) (true :: false :: false :: acc)]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · simp only [mkQStk]
      have hrf : repF i ++ true :: false :: false :: acc = repF (i + 1) ++ acc := by
        have h1 : ∀ k, repF k ++ [true, false, false] = repF (k + 1) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [repF, ihk]
        rw [← h1 i, List.append_assoc]; rfl
      rw [hrf]

private lemma run_restoreIdx (base rem res : List Bool) (k0 : List (M.tm.Γ M.tm.k₀)) :
    ∀ (i : ℕ) (acc : List Bool),
      qIter M (i + 1)
        ⟨some (.inl .restoreIdx), .inl none,
          mkQStk M [] base (List.replicate i true) rem acc res [] (mkQK0 M k0)⟩ =
      some ⟨some (.inl .pushBase), .inl none,
        mkQStk M [] base [] rem (List.replicate i true ++ acc) res [] (mkQK0 M k0)⟩ := by
  intro i; induction i with
  | zero =>
    intro acc
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_tmp]
  | succ i ih =>
    intro acc
    have hst : TM2.step (qProg M)
        ⟨some (.inl .restoreIdx), .inl none,
          mkQStk M [] base (List.replicate (i + 1) true) rem acc res [] (mkQK0 M k0)⟩ =
      some ⟨some (.inl .restoreIdx), .inl none,
        mkQStk M [] base (List.replicate i true) rem (true :: acc) res [] (mkQK0 M k0)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, List.replicate_succ, qOpt, qupd_tmp, qupd_idx]
    rw [qIter_succ M (i + 1) _ _ hst, ih (true :: acc)]
    congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk]
      · rw [List.replicate_succ', List.append_assoc]; rfl
    · rfl

private lemma run_pushBase (rem idx res : List Bool) :
    ∀ (xs tmp acc : List Bool),
      qIter M (xs.length + 1)
        ⟨some (.inl .pushBase), .inl none,
          mkQStk M [] xs tmp rem idx res [] (mkQK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .restoreBase), .inl none,
        mkQStk M [] [] (xs.reverse ++ tmp) rem idx res []
          (mkQK0 M ((xs.reverse ++ acc).map M.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro tmp acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_base]
  | cons b t ih =>
    intro tmp acc; rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .pushBase), .inl none,
          mkQStk M [] (b :: t) tmp rem idx res [] (mkQK0 M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .pushBase), .inl none,
        mkQStk M [] t (b :: tmp) rem idx res []
          (mkQK0 M ((b :: acc).map M.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_base, qupd_tmp, qupd_inr,
        mkQK0_at, upd_mkQK0]
    rw [qIter_succ M (t.length + 1) _ _ hst, ih (b :: tmp) (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_restoreBase (rem idx res : List Bool) (k0 : List (M.tm.Γ M.tm.k₀)) :
    ∀ (xs acc : List Bool),
      qIter M (xs.length + 1)
        ⟨some (.inl .restoreBase), .inl none,
          mkQStk M [] acc xs rem idx res [] (mkQK0 M k0)⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkQStk M [] (xs.reverse ++ acc) [] rem idx res [] (mkQK0 M k0)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .restoreBase), .inl none,
          mkQStk M [] acc (b :: t) rem idx res [] (mkQK0 M k0)⟩ =
      some ⟨some (.inl .restoreBase), .inl none,
        mkQStk M [] (b :: acc) t rem idx res [] (mkQK0 M k0)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_tmp, qupd_base]
    rw [qIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def liftQCfg (base rem idx res : List Bool) (c : M.tm.Cfg) : QCfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, mkQStk M [] base [] rem idx res [] c.stk⟩
  | none => ⟨some (.inl .readBit), .inl none, mkQStk M [] base [] rem idx res [] c.stk⟩

private lemma stepAux_liftQ (base rem idx res : List Bool)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftQStmt M q) (.inr v) (mkQStk M [] base [] rem idx res [] S) =
      liftQCfg M base rem idx res (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih =>
    intro v S; simp only [liftQStmt, TM2.stepAux, mkQStk, qupd_inr]; exact ih v _
  | peek k g q ih =>
    intro v S; simp only [liftQStmt, TM2.stepAux, mkQStk]; exact ih _ S
  | pop k g q ih =>
    intro v S; simp only [liftQStmt, TM2.stepAux, mkQStk, qupd_inr]; exact ih _ _
  | load g q ih =>
    intro v S; simp only [liftQStmt, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftQStmt, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_qM (base rem idx res : List Bool) :
    ∀ (t : ℕ) (c₁ c₂ : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      qIter M t (liftQCfg M base rem idx res c₁) = some (liftQCfg M base rem idx res c₂) := by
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
      have hst : TM2.step (qProg M) (liftQCfg M base rem idx res ⟨some l, v, S⟩) =
          some (liftQCfg M base rem idx res (TM2.stepAux (M.tm.m l) v S)) := by
        simp only [liftQCfg, TM2.step, qProg]
        exact congrArg some (stepAux_liftQ M base rem idx res (M.tm.m l) v S)
      rw [qIter_succ M t _ _ hst]; exact ih _ c₂ h

private lemma step_readBit (base rem idx res : List Bool) (b : Bool) :
    qIter M 1
      ⟨some (.inl .readBit), .inl none,
        mkQStk M [] base [] rem idx res [] (mkQK1 M [M.outputAlphabet.invFun b])⟩ =
    some ⟨some (.inl .loopHead), .inl none,
      mkQStk M [] base [] rem idx (false :: b :: true :: res) [] (empQM M)⟩ := by
  refine qIter_succ M 0 _ _ ?_
  simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_inr, qupd_res,
    mkQK1_at, upd_mkQK1_nil]

private lemma step_loopHead_nil (base idx res : List Bool) :
    qIter M 1
      ⟨some (.inl .loopHead), .inl none, mkQStk M [] base [] [] idx res [] (empQM M)⟩ =
    some ⟨some (.inl .drainBase), .inl none, mkQStk M [] base [] [] idx res [] (empQM M)⟩ := by
  refine qIter_succ M 0 _ _ ?_
  simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_rem]

private lemma step_loopHead_succ (base rem idx res : List Bool) (b : Bool) :
    qIter M 1
      ⟨some (.inl .loopHead), .inl none, mkQStk M [] base [] (b :: rem) idx res [] (empQM M)⟩ =
    some ⟨some (.inl .pushZeros), .inl none, mkQStk M [] base [] rem idx res [] (empQM M)⟩ := by
  refine qIter_succ M 0 _ _ ?_
  simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_rem]

private lemma run_drainBase (idx res : List Bool) :
    ∀ xs : List Bool,
      qIter M (xs.length + 1)
        ⟨some (.inl .drainBase), .inl none, mkQStk M [] xs [] [] idx res [] (empQM M)⟩ =
      some ⟨some (.inl .drainIdx), .inl none, mkQStk M [] [] [] [] idx res [] (empQM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_base]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .drainBase), .inl none, mkQStk M [] (b :: t) [] [] idx res [] (empQM M)⟩ =
      some ⟨some (.inl .drainBase), .inl none, mkQStk M [] t [] [] idx res [] (empQM M)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_base]
    rw [qIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_drainIdx (res : List Bool) :
    ∀ xs : List Bool,
      qIter M (xs.length + 1)
        ⟨some (.inl .drainIdx), .inl none, mkQStk M [] [] [] [] xs res [] (empQM M)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkQStk M [] [] [] [] [] res [] (empQM M)⟩ := by
  intro xs; induction xs with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine qIter_succ M 0 _ _ ?_
    simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_idx]
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .drainIdx), .inl none, mkQStk M [] [] [] [] (b :: t) res [] (empQM M)⟩ =
      some ⟨some (.inl .drainIdx), .inl none, mkQStk M [] [] [] [] t res [] (empQM M)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_idx]
    rw [qIter_succ M (t.length + 1) _ _ hst]; exact ih

private lemma run_qEmitOut :
    ∀ (xs acc : List Bool),
      qIter M (xs.length + 1)
        ⟨some (.inl .emitOut), .inl none, mkQStk M [] [] [] [] [] xs acc (empQM M)⟩ =
      some (haltList (qTM M) (List.map (Equiv.refl Bool).invFun (xs.reverse ++ acc))) := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine qIter_succ M 0 _ _ ?_
    simp only [TM2.step, qProg, TM2.stepAux, mkQStk, List.head?_nil, List.tail_nil,
      qOpt, Option.isSome_none, cond_false, qupd_res]
    congr 1; dsimp only [haltList, qTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk]
    · simp [mkQStk, empQM]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (qProg M)
        ⟨some (.inl .emitOut), .inl none, mkQStk M [] [] [] [] [] (b :: t) acc (empQM M)⟩ =
      some ⟨some (.inl .emitOut), .inl none, mkQStk M [] [] [] [] [] t (b :: acc) (empQM M)⟩ := by
      simp [TM2.step, qProg, TM2.stepAux, mkQStk, qOpt, qupd_res, qupd_out]
    rw [qIter_succ M (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private lemma run_loop (p1 : List Bool × List Bool) (y : List Bool) (N : ℕ)
    (hBase_le : (delimit (bitEncode p1) ++ bitEncode (delimit y)).length ≤ 2 * N + 3)
    (hY3 : 3 * y.length ≤ N) :
    ∀ (r i : ℕ) (acc : List Bool),
      i + r = y.length →
      ∃ t ≤ r * (6 * N + 12 + M.time.eval (3 * N + 3)),
        qIter M t
          ⟨some (.inl .loopHead), .inl none,
            mkQStk M [] (delimit (bitEncode p1) ++ bitEncode (delimit y)).reverse []
              (List.replicate r true) (List.replicate i true) acc [] (empQM M)⟩ =
        some ⟨some (.inl .loopHead), .inl none,
          mkQStk M [] (delimit (bitEncode p1) ++ bitEncode (delimit y)).reverse []
            [] (List.replicate (i + r) true)
            ((bitEncode ((List.range' i r).map fun j =>
              test (p1, delimit y ++ List.replicate j false))).reverse ++ acc)
            [] (empQM M)⟩ := by
  let base := delimit (bitEncode p1) ++ bitEncode (delimit y)
  have hBase_le' : base.length ≤ 2 * N + 3 := hBase_le
  intro r; induction r with
  | zero =>
    intro i acc _
    exact ⟨0, by simp, by simp [qIter, bitEncode, bitEncode_list_nil]⟩
  | succ r ih =>
    intro i acc hir
    have s1 := step_loopHead_succ M base.reverse (List.replicate r true) (List.replicate i true) acc true
    rw [← List.replicate_succ] at s1
    have s2 := run_pushZeros M base.reverse (List.replicate r true) acc i [] []
    simp only [List.append_nil, List.map_nil, mkQK0_nil] at s2
    have s3 := run_restoreIdx M base.reverse (List.replicate r true) acc
      ((repF i).map M.inputAlphabet.invFun) i [true]
    rw [← List.replicate_succ'] at s3
    have s4 := run_pushBase M (List.replicate r true) (List.replicate (i + 1) true) acc
      base.reverse [] (repF i)
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s4
    have s5 := run_restoreBase M (List.replicate r true) (List.replicate (i + 1) true) acc
      ((base ++ repF i).map M.inputAlphabet.invFun) base []
    simp only [List.append_nil] at s5
    let qArg : (List Bool × List Bool) × List Bool := (p1, delimit y ++ List.replicate i false)
    have hEncQ : bitEncode qArg = base ++ repF i := by
      change delimit (bitEncode p1) ++ bitEncode (delimit y ++ List.replicate i false) = base ++ repF i
      dsimp only [base, bitEncode]
      rw [bitEncode_append, bitEncode_replicate_false, List.append_assoc]
    let hm := M.outputsFun qArg
    let bi := test qArg
    have hMInit : liftQCfg M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc
          (initList M.tm (List.map M.inputAlphabet.invFun (base ++ repF i))) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState,
          mkQStk M [] base.reverse [] (List.replicate r true) (List.replicate (i + 1) true) acc []
            (mkQK0 M ((base ++ repF i).map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftQCfg, initList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkQStk, mkQK0]; split_ifs with h
        · subst h; rfl
        · rfl
    have hMHalt : liftQCfg M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc
          (haltList M.tm (List.map M.outputAlphabet.invFun [bi])) =
        ⟨some (.inl .readBit), .inl none,
          mkQStk M [] base.reverse [] (List.replicate r true) (List.replicate (i + 1) true) acc []
            (mkQK1 M [M.outputAlphabet.invFun bi])⟩ := by
      dsimp only [liftQCfg, haltList]; congr 1; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkQStk, mkQK1]; split_ifs with h
        · subst h; rfl
        · rfl
    have s6 : qIter M hm.steps
        (liftQCfg M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc
          (initList M.tm (List.map M.inputAlphabet.invFun (base ++ repF i)))) =
        some (liftQCfg M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc
          (haltList M.tm (List.map M.outputAlphabet.invFun [bi]))) := by
      have hev := hm.evals_in_steps
      change (fun o => Option.bind o M.tm.step)^[hm.steps]
        (some (initList M.tm (List.map M.inputAlphabet.invFun (bitEncode qArg)))) =
        some (haltList M.tm (List.map M.outputAlphabet.invFun [bi])) at hev
      rw [hEncQ] at hev
      exact run_qM M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc
        hm.steps _ _ hev
    rw [hMInit, hMHalt] at s6
    have s7 := step_readBit M base.reverse (List.replicate r true) (List.replicate (i + 1) true) acc bi
    have sOne := qIter_trans M
      (qIter_trans M (qIter_trans M (qIter_trans M s1 s2) s3) s4)
      (qIter_trans M (qIter_trans M s5 s6) s7)
    obtain ⟨tRest, htRest_le, sRest⟩ := ih (i + 1) (false :: bi :: true :: acc) (by omega)
    have hAll := qIter_trans M sOne sRest
    have hQLen : (bitEncode qArg).length ≤ 3 * N + 3 := by
      rw [hEncQ, List.length_append, repF_len]
      omega
    have hm_le : hm.steps ≤ M.time.eval (3 * N + 3) :=
      hm.steps_le_m.trans (poly_eval_mono M.time hQLen)
    have hStepBound :
        1 + (i + 1) + (i + 1) + (base.length + 1) + (base.length + 1 + hm.steps + 1) + tRest ≤
        (r + 1) * (6 * N + 12 + M.time.eval (3 * N + 3)) := by
      have hmul : (r + 1) * (6 * N + 12 + M.time.eval (3 * N + 3)) =
          (6 * N + 12 + M.time.eval (3 * N + 3)) + r * (6 * N + 12 + M.time.eval (3 * N + 3)) := by
        ring
      rw [hmul]; omega
    refine ⟨_, hStepBound, ?_⟩
    change qIter M _
      ⟨some (.inl .loopHead), .inl none,
        mkQStk M [] base.reverse [] (List.replicate (r + 1) true) (List.replicate i true)
          acc [] (empQM M)⟩ = _
    rw [hAll]; congr 2; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk]
      · rw [show i + (r + 1) = i + 1 + r by omega]
      · rw [List.range'_succ, List.map_cons]
        simp [bitEncode, bitEncode_list_cons, List.reverse_cons, List.append_assoc, bi, qArg]
    · rfl

private noncomputable def qTimePoly : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X + Polynomial.C 10 +
  Polynomial.X * M.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 3)

private lemma q_exists_steps (arg : (List Bool × List Bool) × List Bool) :
    ∃ t ≤ (qTimePoly M).eval (bitEncode arg).length,
      qIter M t (initList (qTM M) (List.map (Equiv.refl Bool).invFun (bitEncode arg))) =
      some (haltList (qTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (myInvFun test arg)))) := by
  rcases arg with ⟨p1, y⟩
  let ep1 := (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode p1
  set N := (delimit ep1 ++ bitEncode y).length
  have hEncIn : bitEncode (p1, y) = delimit ep1 ++ bitEncode y := rfl
  have hN_eq : N = 2 * ep1.length + 1 + 3 * y.length := by
    dsimp only [N, bitEncode]; rw [List.length_append, length_delimit, bitEncode_list_len]
  have hBase_len : (delimit ep1 ++ bitEncode (delimit y)).length =
      2 * ep1.length + 1 + 6 * y.length + 3 := by
    dsimp only [bitEncode]
    rw [List.length_append, length_delimit, bitEncode_list_len, length_delimit]; omega
  have hBase_le : (delimit (bitEncode p1) ++ bitEncode (delimit y)).length ≤ 2 * N + 3 := by
    change (delimit ep1 ++ bitEncode (delimit y)).length ≤ 2 * N + 3; omega
  have hY3 : 3 * y.length ≤ N := by omega
  have hInit : initList (qTM M) (List.map (Equiv.refl Bool).invFun (bitEncode (p1, y))) =
      ⟨some (.inl .copyDel), .inl none,
        mkQStk M (delimit ep1 ++ bitEncode y) [] [] [] [] [] [] (empQM M)⟩ := by
    dsimp only [initList, qTM]; congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkQStk, hEncIn]
    · simp [mkQStk, empQM]
  have s1 := run_copyDel M (bitEncode y) ep1 []
  simp only [List.append_nil] at s1
  have s2 := run_copyY M y (delimit ep1).reverse []
  simp only [List.append_nil] at s2
  have hBaseRev : (bitEncode (delimit y)).reverse ++ (delimit ep1).reverse =
      (delimit (bitEncode p1) ++ bitEncode (delimit y)).reverse := by
    rw [List.reverse_append]; rfl
  rw [hBaseRev] at s2
  obtain ⟨tLoop, htLoop_le, s3⟩ := run_loop M p1 y N hBase_le hY3 y.length 0 [] (by omega)
  simp only [Nat.zero_add, List.append_nil, ← List.range_eq_range'] at s3
  let outs := myInvFun test (p1, y)
  have hOuts_eq : (List.range y.length).map (fun j => test (p1, delimit y ++ List.replicate j false)) =
      outs := rfl
  rw [hOuts_eq] at s3
  have s4 := step_loopHead_nil M
    (delimit (bitEncode p1) ++ bitEncode (delimit y)).reverse
    (List.replicate y.length true) (bitEncode outs).reverse
  have s5 := run_drainBase M (List.replicate y.length true) (bitEncode outs).reverse
    (delimit (bitEncode p1) ++ bitEncode (delimit y)).reverse
  simp only [List.length_reverse] at s5
  have s6 := run_drainIdx M (bitEncode outs).reverse (List.replicate y.length true)
  simp only [List.length_replicate] at s6
  have s7 := run_qEmitOut M (bitEncode outs).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s7
  have cAll := qIter_trans M
    (qIter_trans M (qIter_trans M s1 s2) s3)
    (qIter_trans M (qIter_trans M s4 s5) (qIter_trans M s6 s7))
  rw [← hInit] at cAll
  have hOuts_len : (bitEncode outs).length = 3 * y.length := by
    dsimp only [bitEncode]
    rw [bitEncode_list_len]; simp [outs, myInvFun]
  have hLoop_le_N : tLoop ≤ N * (6 * N + 12 + M.time.eval (3 * N + 3)) :=
    htLoop_le.trans (Nat.mul_le_mul_right _ (by omega))
  have hPT : (qTimePoly M).eval N =
      6 * N ^ 2 + 18 * N + 10 + N * M.time.eval (3 * N + 3) := by
    simp only [qTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
  have hExp : N * (6 * N + 12 + M.time.eval (3 * N + 3)) =
      6 * N ^ 2 + 12 * N + N * M.time.eval (3 * N + 3) := by ring
  rw [hExp] at hLoop_le_N
  refine ⟨_, ?_, cAll⟩
  rw [hEncIn]; change _ ≤ (qTimePoly M).eval N; rw [hPT]; omega

private noncomputable def qComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding ((List Bool × List Bool) × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (myInvFun test) where
  tm := qTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := qTimePoly M
  outputsFun arg :=
    { steps := (q_exists_steps M arg).choose
      evals_in_steps := (q_exists_steps M arg).choose_spec.2
      steps_le_m := (q_exists_steps M arg).choose_spec.1 }

end QueryMachine

end OMA.PneNPR2R2H2R1H3R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1_H3_R1.H3 := by
  intro test ⟨M⟩
  exact ⟨OMA.PneNPR2R2H2R1H3R1H3.qComputable M⟩
