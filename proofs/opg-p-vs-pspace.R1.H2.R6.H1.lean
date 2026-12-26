import OMAReductions.R_opg_p_vs_pspace_R1_H2_R6
import Mathlib

/-!
# Polynomial-time referee for the parity protocol in the alternating bit game

We prove `OMA.R_opg_p_vs_pspace_R1_H2_R6.H1` by constructing an explicit polynomial-time
`FinTM2` pipeline (composed via `seqComp`):
1. `liftTM`, `sqrtRemTM`, and `unpairFinishTM` recover `Nat.unpair z = (x, r)`.
2. `parityExtractTM d` computes `m = (encodeNat x).length ^ d + d` iterations of the
   parity-protocol transition on `r`, tracking the parity bit `c % 2` in finite state
   and collecting the witness bits `w`, outputting `some cPar :: ebPair (x, w)`.
3. `passHeadTM pairBranchTM` and `passHeadTM mulAddTM` pair `(x, w)` into `Nat.pair x w`
   while preserving the leading `some cPar` flag.
4. `xorWithTM MW` runs the given polynomial-time machine `MW` on `Nat.pair x w` and
   checks whether `cPar` matches `W (Nat.pair x w)`.
-/

open OMA.S_opg_p_vs_pspace Computability Turing StateTransition Function Finset

namespace PSpaceParityH1

/-! ## Section 1: Pure bitlist, `encodeNat`, `bitsVal`, and arithmetic lemmas -/

private def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * toNat bs + (if b then 1 else 0)

private lemma toNat_append (l₁ l₂ : List Bool) :
    toNat (l₁ ++ l₂) = toNat l₁ + 2 ^ l₁.length * toNat l₂ := by
  induction l₁ with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [List.cons_append, toNat, ih, List.length_cons, pow_succ]
    ring

private lemma bitsVal_eq_toNat_reverse (c : List Bool) :
    bitsVal c = toNat c.reverse := by
  induction c with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsVal, List.reverse_cons, toNat_append, List.length_reverse, toNat, ih]
    cases b <;> simp

private lemma toNat_encodePosNum (p : PosNum) : toNat (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, toNat, ih, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, toNat, ih, ↓reduceIte]
    rw [PosNum.cast_bit1, two_mul]

private lemma toNat_encodeNum (m : Num) : toNat (encodeNum m) = (m : ℕ) := by
  cases m with
  | zero => rfl
  | pos p => exact toNat_encodePosNum p

private lemma toNat_encodeNat (n : ℕ) : toNat (encodeNat n) = n := by
  unfold encodeNat
  rw [toNat_encodeNum]
  simp

private lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_two_mul_add_one (m : ℕ) :
    encodeNat (2 * m + 1) = true :: encodeNat m := by
  have hm : ((2 * m + 1 : ℕ) : Num) = Num.pos (match (m : Num) with
      | Num.zero => PosNum.one
      | Num.pos p => PosNum.bit1 p) := by
    cases h : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by simpa [h] using (Num.to_of_nat m).symm
      subst hm0; rfl
    | pos p =>
      have hmp : m = (p : ℕ) := by simpa [h] using (Num.to_of_nat m).symm
      rw [hmp]
      have hcast : ((2 * (p : ℕ) + 1 : ℕ) : Num) = ((PosNum.bit1 p : ℕ) : Num) := by
        rw [PosNum.cast_bit1, two_mul]
      rw [hcast]
      change ((Num.pos (PosNum.bit1 p) : ℕ) : Num) = Num.pos (PosNum.bit1 p)
      exact Num.of_to_nat _
  unfold encodeNat
  rw [hm]
  cases h : (m : Num) with
  | zero => rfl
  | pos p => rfl

private lemma encodeNat_two_mul {m : ℕ} (hm : 0 < m) :
    encodeNat (2 * m) = false :: encodeNat m := by
  cases h : (m : Num) with
  | zero =>
    have hm0 : m = 0 := by simpa [h] using (Num.to_of_nat m).symm
    omega
  | pos p =>
    have hmp : m = (p : ℕ) := by simpa [h] using (Num.to_of_nat m).symm
    have hcast : ((2 * m : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      rw [hmp]
      have h1 : 2 * (p : ℕ) = (PosNum.bit0 p : ℕ) := by rw [PosNum.cast_bit0, two_mul]
      rw [h1]
      change ((Num.pos (PosNum.bit0 p) : ℕ) : Num) = Num.pos (PosNum.bit0 p)
      exact Num.of_to_nat _
    unfold encodeNat
    rw [hcast, h]
    rfl

private def stripFalse : List Bool → List Bool
  | false :: bs => stripFalse bs
  | bs => bs

private lemma toNat_stripFalse_reverse (l : List Bool) :
    toNat (stripFalse l).reverse = toNat l.reverse := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stripFalse, ih, List.reverse_cons, toNat_append, toNat]
      simp
    | true => rfl

private lemma stripFalse_head_or_nil (l : List Bool) :
    stripFalse l = [] ∨ (stripFalse l).head? = some true := by
  induction l with
  | nil => left; rfl
  | cons b bs ih =>
    cases b with
    | false => exact ih
    | true => right; rfl

private lemma encodeNat_toNat_of_last_true :
    ∀ bs : List Bool, (bs = [] ∨ bs.getLast? = some true) → encodeNat (toNat bs) = bs := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro h
    cases rest with
    | nil =>
      rcases h with h | h
      · cases h
      · simp at h
        subst h
        exact encodeNat_two_mul_add_one 0
    | cons b2 rest2 =>
      have hrest : (b2 :: rest2) = [] ∨ (b2 :: rest2).getLast? = some true := by
        rcases h with h | h
        · cases h
        · right; simpa using h
      have ih' := ih hrest
      have hpos : 0 < toNat (b2 :: rest2) := by
        by_contra h0
        have hz : toNat (b2 :: rest2) = 0 := by omega
        rw [hz, encodeNat_zero] at ih'
        cases ih'
      cases b with
      | false =>
        have hval : toNat (false :: b2 :: rest2) = 2 * toNat (b2 :: rest2) := by
          change 2 * toNat (b2 :: rest2) + (if false then 1 else 0) = _
          simp
        rw [hval, encodeNat_two_mul hpos, ih']
      | true =>
        have hval : toNat (true :: b2 :: rest2) = 2 * toNat (b2 :: rest2) + 1 := rfl
        rw [hval, encodeNat_two_mul_add_one, ih']

private lemma stripFalse_reverse_eq_encodeNat (l : List Bool) :
    (stripFalse l).reverse = encodeNat (toNat l.reverse) := by
  rw [← toNat_stripFalse_reverse l]
  have h := stripFalse_head_or_nil l
  have hlast : (stripFalse l).reverse = [] ∨ (stripFalse l).reverse.getLast? = some true := by
    rcases h with h | h
    · left; simp [h]
    · right; rw [List.getLast?_reverse]; exact h
  exact (encodeNat_toNat_of_last_true (stripFalse l).reverse hlast).symm

private lemma eq_replicate_false_append_stripFalse (c : List Bool) :
    ∃ m : ℕ, c = List.replicate m false ++ stripFalse c := by
  induction c with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      rcases ih with ⟨m, hm⟩
      exact ⟨m + 1, by change false :: bs = false :: (List.replicate m false ++ stripFalse bs); rw [← hm]⟩
    | true =>
      exact ⟨0, rfl⟩

private lemma bitsVal_replicate_false_append (m : ℕ) (bs : List Bool) :
    bitsVal (List.replicate m false ++ bs) = bitsVal bs := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, bitsVal, ih]

private lemma filter_map_fst_zipIdx_replicate_false (P : Bool × ℕ → Bool) (m k : ℕ) :
    ∃ m' : ℕ, ((List.replicate m false).zipIdx k |>.filter P).map Prod.fst = List.replicate m' false := by
  induction m generalizing k with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    simp only [List.replicate_succ, List.zipIdx_cons, List.filter_cons]
    rcases ih (k + 1) with ⟨m', hm'⟩
    cases P (false, k)
    · exact ⟨m', by simpa using hm'⟩
    · exact ⟨m' + 1, by simp [List.replicate_succ, hm']⟩

private lemma bitsVal_extract_eq_encodeNat (P : Bool × ℕ → Bool) (c : List Bool) :
    bitsVal ((c.reverse.zipIdx.filter P).map Prod.fst).reverse =
      bitsVal (((encodeNat (bitsVal c)).zipIdx.filter P).map Prod.fst).reverse := by
  obtain ⟨m, hm⟩ := eq_replicate_false_append_stripFalse c
  have hrev : c.reverse = encodeNat (bitsVal c) ++ List.replicate m false := by
    have h1 : c.reverse = (stripFalse c).reverse ++ List.replicate m false := by
      conv_lhs => rw [hm]
      simp [List.reverse_append, List.reverse_replicate]
    rw [h1, stripFalse_reverse_eq_encodeNat, bitsVal_eq_toNat_reverse]
  rw [hrev, List.zipIdx_append, List.filter_append, List.map_append, List.reverse_append]
  obtain ⟨m', hm'⟩ := filter_map_fst_zipIdx_replicate_false P m (encodeNat (bitsVal c)).length
  rw [Nat.zero_add, hm', List.reverse_replicate, bitsVal_replicate_false_append]

/-! ### Pure trial subtraction, binary addition, and `sqrtRem` arithmetic -/

private lemma toNat_lt_two_pow (l : List Bool) : toNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [toNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma sub_bit_eq (rb tb br : Bool) :
    (if (xor rb (xor tb br)) then 1 else 0) + (if tb then 1 else 0) + (if br then 1 else 0) =
      (if rb then 1 else 0) + 2 * (if ((!rb && (tb || br)) || (tb && br)) then 1 else 0) := by
  cases rb <;> cases tb <;> cases br <;> decide

private lemma add_bit_eq (xb bb cr : Bool) :
    (if (xor xb (xor bb cr)) then 1 else 0) + 2 * (if ((xb && bb) || (xb && cr) || (bb && cr)) then 1 else 0) =
      (if xb then 1 else 0) + (if bb then 1 else 0) + (if cr then 1 else 0) := by
  cases xb <;> cases bb <;> cases cr <;> decide

private lemma sqrt_step_true {s rem b1 b0 : ℕ}
    (hb1 : b1 ≤ 1) (hb0 : b0 ≤ 1)
    (hrem_lt : rem ≤ 2 * s)
    (hle : 4 * s + 1 ≤ 4 * rem + 2 * b1 + b0) :
    (2 * s + 1) * (2 * s + 1) + (4 * rem + 2 * b1 + b0 - (4 * s + 1)) =
      4 * (s * s + rem) + 2 * b1 + b0 ∧
    4 * rem + 2 * b1 + b0 - (4 * s + 1) ≤ 2 * (2 * s + 1) := by
  constructor
  · have h1 : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + (4 * s + 1) := by ring
    omega
  · omega

private lemma sqrt_step_false {s rem b1 b0 : ℕ}
    (hlt : 4 * rem + 2 * b1 + b0 < 4 * s + 1) :
    (2 * s) * (2 * s) + (4 * rem + 2 * b1 + b0) =
      4 * (s * s + rem) + 2 * b1 + b0 ∧
    4 * rem + 2 * b1 + b0 ≤ 2 * (2 * s) := by
  constructor
  · ring
  · omega

private lemma sqrt_unique {z s rem : ℕ} (heq : s * s + rem = z) (hle : rem ≤ 2 * s) :
    s = Nat.sqrt z ∧ rem = z - Nat.sqrt z * Nat.sqrt z := by
  have hs : s = Nat.sqrt z := by
    apply le_antisymm
    · exact Nat.le_sqrt.2 (by nlinarith)
    · exact Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by nlinarith))
  exact ⟨hs, by subst hs; omega⟩

private lemma unpair_eq_branch (z : ℕ) :
    let s := Nat.sqrt z
    let rem := z - s * s
    Nat.unpair z = if rem < s then (rem, s) else (s, rem - s) := by
  simp only [Nat.unpair]

private lemma pair_eq_mulAdd (x r : ℕ) :
    Nat.pair x r = if x < r then r * r + x else x * (x + 1) + r := by
  unfold Nat.pair
  split_ifs with h
  · rfl
  · ring



local instance instFinTM2KDec (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance instFinTM2KFin (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance instFinTM2ΛFin (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance instFinTM2σFin (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance instFinTM2Γk₀Fin (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

section StackBound

/-- Maximum number of `push` operations executed in one evaluation of a `TM2.Stmt`. -/
private def pushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

private def totalStkLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  ∑ k : tm.K, (S k).length

private lemma totalStkLen_update_cons (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (x : tm.Γ k) :
    totalStkLen tm (update S k (x :: S k)) = totalStkLen tm S + 1 := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (x :: S k) j).length) =
      update (fun j => (S j).length) k ((S k).length + 1) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  omega

private lemma totalStkLen_update_tail (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    totalStkLen tm (update S k (S k).tail) ≤ totalStkLen tm S := by
  unfold totalStkLen
  have hfn : (fun j => (update S k (S k).tail j).length) =
      update (fun j => (S j).length) k (S k).tail.length := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hfn, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have htail : (S k).tail.length ≤ (S k).length := by
    cases S k <;> simp
  omega

private lemma totalStkLen_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    totalStkLen tm (TM2.stepAux q v S).stk ≤ totalStkLen tm S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    rw [totalStkLen_update_cons] at h1
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail tm S k
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      have h := ih2 v S
      omega
    · simp only [Bool.cond_true]
      have h := ih1 v S
      omega
  | goto f =>
    simp [TM2.stepAux, pushCount]
  | halt =>
    simp [TM2.stepAux, pushCount]

/-- Uniform per-step stack growth bound of a `FinTM2`. -/
private def maxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => pushCount (tm.m l))

private lemma totalStkLen_iter (tm : FinTM2) (t : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[t] (some c) = some c') :
    totalStkLen tm c'.stk ≤ totalStkLen tm c.stk + maxPush tm * t := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have hstep : flip bind tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (tm.m lbl) v S) := rfl
      rw [hstep] at h
      have hrec := ih (TM2.stepAux (tm.m lbl) v S) h
      have h1 := totalStkLen_stepAux tm (tm.m lbl) v S
      have h2 : pushCount (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (Finset.mem_univ lbl)
      have hmul : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
      dsimp only
      omega

private lemma totalStkLen_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    totalStkLen tm (initList tm s).stk = s.length := by
  unfold totalStkLen initList
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₀) h

private lemma totalStkLen_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    totalStkLen tm (haltList tm s).stk = s.length := by
  unfold totalStkLen haltList
  rw [Finset.sum_eq_single tm.k₁]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ tm.k₁) h

private lemma output_len_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm l (some l') m) :
    l'.length ≤ l.length + maxPush tm * m := by
  have hiter := totalStkLen_iter tm h.steps (initList tm l) (haltList tm l') h.evals_in_steps
  rw [totalStkLen_initList, totalStkLen_haltList] at hiter
  have hle : maxPush tm * h.steps ≤ maxPush tm * m := Nat.mul_le_mul_left _ h.steps_le_m
  omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

end StackBound

section SeqMachine

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
variable {A : α → β} {B : β → γ}

/-- Stack index type for the sequential composition of `M₁` and `M₂`:
`none` is a `Bool` scratch stack; `some (inl k)` are `M₁`'s stacks; `some (inr k)` are `M₂`'s stacks. -/
private abbrev SeqK (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  Option (M₁.tm.K ⊕ M₂.tm.K)

private abbrev seqΓ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    SeqK M₁ M₂ → Type
  | none => βΓ
  | some (Sum.inl k) => M₁.tm.Γ k
  | some (Sum.inr k) => M₂.tm.Γ k

/-- Label type: `inl l` runs `M₁`, `inr (inl l)` runs `M₂`, `inr (inr 0/1)` are the two transfer loops. -/
private abbrev SeqΛ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.Λ ⊕ M₂.tm.Λ ⊕ Fin 2

/-- State type: `(M₁.σ, M₂.σ, transfer buffer)`. -/
private abbrev Seqσ (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :=
  M₁.tm.σ × M₂.tm.σ × Option βΓ

/-- Lift a statement of `M₁` into the composed machine, redirecting `halt` to `transfer1`. -/
private def liftStmt₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (liftStmt₁ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (liftStmt₁ M₁ M₂ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt₁ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt₁ M₁ M₂ q₁) (liftStmt₁ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr 0))

/-- Lift a statement of `M₂` into the composed machine, keeping `halt` as `halt`. -/
private def liftStmt₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ → TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt₂ M₁ M₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftStmt₂ M₁ M₂ q₁) (liftStmt₂ M₁ M₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

/-- Transfer loop 1: pop from `M₁`'s output stack, decode via `M₁.outputAlphabet`, push to scratch `none`. -/
private def transfer1Stmt [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop (some (Sum.inl M₁.tm.k₁)) (fun s o => (s.1, s.2.1, o.map M₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push none (fun s => s.2.2.getD default)
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 0)))))
      (.goto (fun _ => Sum.inr (Sum.inr 1))))

/-- Transfer loop 2: pop from scratch `none`, encode via `M₂.inputAlphabet.symm`, push to `M₂`'s input stack. -/
private def transfer2Stmt [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2.Stmt (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) :=
  .pop none (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (some (Sum.inr M₂.tm.k₀)) (fun s => M₂.inputAlphabet.symm (s.2.2.getD default))
        (.load (fun s => (s.1, s.2.1, none))
          (.goto (fun _ => Sum.inr (Sum.inr 1)))))
      (.goto (fun _ => Sum.inr (Sum.inl M₂.tm.main))))

/-- The sequentially composed `FinTM2`. -/
private def seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) : FinTM2 where
  K := SeqK M₁ M₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := some (Sum.inl M₁.tm.k₀)
  k₁ := some (Sum.inr M₂.tm.k₁)
  Γ := seqΓ M₁ M₂
  Λ := SeqΛ M₁ M₂
  main := Sum.inl M₁.tm.main
  ΛFin := inferInstance
  σ := Seqσ M₁ M₂
  initialState := (M₁.tm.initialState, M₂.tm.initialState, none)
  σFin := inferInstance
  Γk₀Fin := M₁.tm.Γk₀Fin
  m := fun l =>
    match l with
    | Sum.inl l₁ => liftStmt₁ M₁ M₂ (M₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftStmt₂ M₁ M₂ (M₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => transfer1Stmt M₁ M₂
    | Sum.inr (Sum.inr 1) => transfer2Stmt M₁ M₂

/-- Assemble a stack function for `seqTM` from a scratch stack, `M₁` stacks, and `M₂` stacks. -/
private def mkStk (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B)
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k)) :
    ∀ k : SeqK M₁ M₂, List (seqΓ M₁ M₂ k)
  | none => sc
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

private lemma mkStk_update₁ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₁.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inl k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inl k)) val =
      mkStk M₁ M₂ sc (update S₁ k val) S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · by_cases h : j₁ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  · simp [Function.update, mkStk]

private lemma mkStk_update₂ (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (k : M₂.tm.K) (val : List (seqΓ M₁ M₂ (some (Sum.inr k)))) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) (some (Sum.inr k)) val =
      mkStk M₁ M₂ sc S₁ (update S₂ k val) := by
  funext j
  rcases j with _ | (j₁ | j₂)
  · simp [Function.update, mkStk]
  · simp [Function.update, mkStk]
  · by_cases h : j₂ = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private lemma mkStk_update_sc (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (sc : List βΓ) (S₁ : ∀ k, List (M₁.tm.Γ k)) (S₂ : ∀ k, List (M₂.tm.Γ k))
    (val : List (seqΓ M₁ M₂ none)) :
    @update (SeqK M₁ M₂) (fun j => List (seqΓ M₁ M₂ j)) d
        (mkStk M₁ M₂ sc S₁ S₂) none val =
      mkStk M₁ M₂ val S₁ S₂ := by
  funext j
  rcases j with _ | (j₁ | j₂) <;> simp [Function.update, mkStk]

/-- Lift a configuration of `M₁` into Phase 1 of `seqTM` (with `none` redirected to `transfer1`). -/
private def liftCfg₁ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₁.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := match c.l with
       | some l₁ => some (Sum.inl l₁)
       | none => some (Sum.inr (Sum.inr 0))
  var := (c.var, M₂.tm.initialState, none)
  stk := mkStk M₁ M₂ [] c.stk (fun _ => [])

/-- Lift a configuration of `M₂` into Phase 3 of `seqTM`. -/
private def liftCfg₂ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (c : M₂.tm.Cfg) : (seqTM M₁ M₂).Cfg where
  l := c.l.map (fun l₂ => Sum.inr (Sum.inl l₂))
  var := (M₁.tm.initialState, c.var, none)
  stk := mkStk M₁ M₂ [] (fun _ => []) c.stk

private lemma stepAux_liftStmt₁ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₁.tm.Γ M₁.tm.Λ M₁.tm.σ) (v : M₁.tm.σ) (S : ∀ k, List (M₁.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₁ M₁ M₂ q) (v, M₂.tm.initialState, none) (mkStk M₁ M₂ [] S (fun _ => [])) =
      liftCfg₁ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux, mkStk]
    rw [mkStk_update₁ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₁, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₁, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase1_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₁.tm.Cfg)
    (h : (flip bind M₁.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₁ M₁ M₂ c)) = some (liftCfg₁ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₁ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₁.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₁.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₁.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₁.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₁ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₁ M₁ M₂ (TM2.stepAux (M₁.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₁ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₁.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₁.tm.m lbl) v S) h

private lemma stepAux_liftStmt₂ [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B)
    [d : DecidableEq (SeqK M₁ M₂)]
    (q : TM2.Stmt M₂.tm.Γ M₂.tm.Λ M₂.tm.σ) (v : M₂.tm.σ) (S : ∀ k, List (M₂.tm.Γ k)) :
    @TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂) d
        (liftStmt₂ M₁ M₂ q) (M₁.tm.initialState, v, none) (mkStk M₁ M₂ [] (fun _ => []) S) =
      liftCfg₂ M₁ M₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux, mkStk]
    rw [mkStk_update₂ (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt₂, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt₂, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma phase3_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (t : ℕ) (c c' : M₂.tm.Cfg)
    (h : (flip bind M₂.tm.step)^[t] (some c) = some c') :
    (flip bind (seqTM M₁ M₂).step)^[t] (some (liftCfg₂ M₁ M₂ c)) = some (liftCfg₂ M₁ M₂ c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg₂ M₁ M₂) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M₂.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M₂.tm.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have h1 : flip bind M₂.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M₂.tm.m lbl) v S) := rfl
      have h2 : flip bind (seqTM M₁ M₂).step (some (liftCfg₂ M₁ M₂ ⟨some lbl, v, S⟩)) =
          some (liftCfg₂ M₁ M₂ (TM2.stepAux (M₂.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt₂ M₁ M₂ (d := (seqTM M₁ M₂).kDecidableEq)
          (M₂.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M₂.tm.m lbl) v S) h

/-- Single-stack helper for `M₁`'s output stack. -/
private def singleStk₁ (M₁ : TM2ComputableInPolyTime ea eb A) (L : List (M₁.tm.Γ M₁.tm.k₁)) :
    ∀ k, List (M₁.tm.Γ k) :=
  fun k =>
    @dite (List (M₁.tm.Γ k)) (k = M₁.tm.k₁) (M₁.tm.kDecidableEq k M₁.tm.k₁)
      (fun h => by rw [h]; exact L) (fun _ => [])

/-- Single-stack helper for `M₂`'s input stack. -/
private def singleStk₂ (M₂ : TM2ComputableInPolyTime eb ec B) (L : List (M₂.tm.Γ M₂.tm.k₀)) :
    ∀ k, List (M₂.tm.Γ k) :=
  fun k =>
    @dite (List (M₂.tm.Γ k)) (k = M₂.tm.k₀) (M₂.tm.kDecidableEq k M₂.tm.k₀)
      (fun h => by rw [h]; exact L) (fun _ => [])

private lemma singleStk₁_update (M₁ : TM2ComputableInPolyTime ea eb A)
    (L L' : List (M₁.tm.Γ M₁.tm.k₁)) :
    update (singleStk₁ M₁ L) M₁.tm.k₁ L' = singleStk₁ M₁ L' := by
  funext k
  by_cases h : k = M₁.tm.k₁
  · subst h; simp [Function.update, singleStk₁]
  · simp [Function.update, singleStk₁, h]

private lemma singleStk₂_update (M₂ : TM2ComputableInPolyTime eb ec B)
    (L L' : List (M₂.tm.Γ M₂.tm.k₀)) :
    update (singleStk₂ M₂ L) M₂.tm.k₀ L' = singleStk₂ M₂ L' := by
  funext k
  by_cases h : k = M₂.tm.k₀
  · subst h; simp [Function.update, singleStk₂]
  · simp [Function.update, singleStk₂, h]

private lemma singleStk₁_nil (M₁ : TM2ComputableInPolyTime ea eb A) :
    singleStk₁ M₁ [] = fun _ => [] := by
  funext k
  unfold singleStk₁
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₂_nil (M₂ : TM2ComputableInPolyTime eb ec B) :
    singleStk₂ M₂ [] = fun _ => [] := by
  funext k
  unfold singleStk₂
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStk₁_self (M₁ : TM2ComputableInPolyTime ea eb A)
    (L : List (M₁.tm.Γ M₁.tm.k₁)) : singleStk₁ M₁ L M₁.tm.k₁ = L := by
  simp [singleStk₁]

private lemma singleStk₂_self (M₂ : TM2ComputableInPolyTime eb ec B)
    (L : List (M₂.tm.Γ M₂.tm.k₀)) : singleStk₂ M₂ L M₂.tm.k₀ = L := by
  simp [singleStk₂]

/-- Phase 2a (`transfer1`): pops `L` from `M₁`'s output stack and pushes `L.reverse` onto scratch `none`. -/
private lemma transfer1_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List βΓ) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 0)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ acc (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
    some ⟨some (Sum.inr (Sum.inr 1)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ (L.reverse ++ acc) (fun _ => []) (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (fun _ => []) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ []) (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false]
      rw [mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₁_update, singleStk₁_nil]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm)) (fun _ => [])⟩) =
        some ⟨some (Sum.inr (Sum.inr 0)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: acc) (singleStk₁ M₁ (L.map M₁.outputAlphabet.symm)) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer1Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ acc (singleStk₁ M₁ ((b :: L).map M₁.outputAlphabet.symm))
          (fun _ => []))) = _
      dsimp only [transfer1Stmt, TM2.stepAux, mkStk]
      rw [singleStk₁_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [Equiv.apply_symm_apply, mkStk_update₁ (d := (seqTM M₁ M₂).kDecidableEq),
        singleStk₁_update, mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

/-- Phase 2b (`transfer2`): pops `L` from scratch `none` and pushes `L.reverse` onto `M₂`'s input stack. -/
private lemma transfer2_iter [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (L acc : List βΓ) :
    (flip bind (seqTM M₁ M₂).step)^[L.length + 1]
      (some ⟨some (Sum.inr (Sum.inr 1)),
        (M₁.tm.initialState, M₂.tm.initialState, none),
        mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
    some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
      (M₁.tm.initialState, M₂.tm.initialState, none),
      mkStk M₁ M₂ [] (fun _ => [])
        (singleStk₂ M₂ ((L.reverse ++ acc).map M₂.inputAlphabet.symm))⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inl M₂.tm.main)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ [] (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (seqTM M₁ M₂).step
        (some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr (Sum.inr 1)),
          (M₁.tm.initialState, M₂.tm.initialState, none),
          mkStk M₁ M₂ L (fun _ => []) (singleStk₂ M₂ ((b :: acc).map M₂.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (SeqK M₁ M₂) (seqΓ M₁ M₂) (SeqΛ M₁ M₂) (Seqσ M₁ M₂)
        (seqTM M₁ M₂).kDecidableEq (transfer2Stmt M₁ M₂)
        (M₁.tm.initialState, M₂.tm.initialState, none)
        (mkStk M₁ M₂ (b :: L) (fun _ => []) (singleStk₂ M₂ (acc.map M₂.inputAlphabet.symm)))) = _
      dsimp only [transfer2Stmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [mkStk_update_sc (d := (seqTM M₁ M₂).kDecidableEq)]
      dsimp only [mkStk]
      rw [singleStk₂_self, mkStk_update₂ (d := (seqTM M₁ M₂).kDecidableEq), singleStk₂_update]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

private lemma initList_seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₀)) :
    initList (seqTM M₁ M₂) s = liftCfg₁ M₁ M₂ (initList M₁.tm s) := by
  unfold initList liftCfg₁
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · by_cases hk : k₁ = M₁.tm.k₀
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]
  · simp [mkStk, seqTM]

private lemma haltList_seqTM [Fintype βΓ] [Inhabited βΓ] (M₁ : TM2ComputableInPolyTime ea eb A)
    (M₂ : TM2ComputableInPolyTime eb ec B) (s : List ((seqTM M₁ M₂).Γ (seqTM M₁ M₂).k₁)) :
    liftCfg₂ M₁ M₂ (haltList M₂.tm s) = haltList (seqTM M₁ M₂) s := by
  unfold haltList liftCfg₂
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with _ | (k₁ | k₂)
  · simp [mkStk, seqTM]
  · simp [mkStk, seqTM]
  · by_cases hk : k₂ = M₂.tm.k₁
    · subst hk; simp [mkStk, seqTM]; rfl
    · simp [mkStk, seqTM, hk]

/-- Full sequential composition of two polynomial-time `FinTM2` computations (intermediate alphabet `Bool`). -/
private noncomputable def seqComp [Fintype βΓ] [Inhabited βΓ]
    (M₁ : TM2ComputableInPolyTime ea eb A) (M₂ : TM2ComputableInPolyTime eb ec B) :
    TM2ComputableInPolyTime ea ec (B ∘ A) :=
  let C : ℕ := maxPush M₁.tm
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * M₁.time
  { tm := seqTM M₁ M₂
    inputAlphabet := M₁.inputAlphabet
    outputAlphabet := M₂.outputAlphabet
    time := M₁.time + Polynomial.C 2 * Q + Polynomial.C 2 + M₂.time.comp Q
    outputsFun := fun a =>
      let h₁ := M₁.outputsFun a
      let h₂ := M₂.outputsFun (A a)
      let out₁ : List βΓ := eb (A a)
      let e1 : EvalsTo (seqTM M₁ M₂).step
          (initList (seqTM M₁ M₂) (List.map M₁.inputAlphabet.symm (ea a)))
          (some ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩) :=
        ⟨h₁.steps, by
          rw [initList_seqTM M₁ M₂ (List.map M₁.inputAlphabet.symm (ea a))]
          exact phase1_iter M₁ M₂ h₁.steps
            (initList M₁.tm (List.map M₁.inputAlphabet.symm (ea a)))
            (haltList M₁.tm (List.map M₁.outputAlphabet.symm out₁)) h₁.evals_in_steps⟩
      let e2 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 0)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ [] (singleStk₁ M₁ (out₁.map M₁.outputAlphabet.symm)) (fun _ => [])⟩
          (some ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List βΓ).map M₂.inputAlphabet.symm))⟩) :=
        ⟨out₁.length + 1, by
          have hp := transfer1_iter M₁ M₂ out₁ []
          simpa [singleStk₂_nil] using hp⟩
      let e3 : EvalsTo (seqTM M₁ M₂).step
          ⟨some (Sum.inr (Sum.inr 1)),
            (M₁.tm.initialState, M₂.tm.initialState, none),
            mkStk M₁ M₂ out₁.reverse (fun _ => [])
              (singleStk₂ M₂ (([] : List βΓ).map M₂.inputAlphabet.symm))⟩
          (some (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))) :=
        ⟨out₁.length + 1, by
          have hp := transfer2_iter M₁ M₂ out₁.reverse []
          rw [List.length_reverse] at hp
          have hgoal :
              (⟨some (Sum.inr (Sum.inl M₂.tm.main)),
                (M₁.tm.initialState, M₂.tm.initialState, none),
                mkStk M₁ M₂ [] (fun _ => [])
                  (singleStk₂ M₂ ((out₁.reverse.reverse ++ []).map M₂.inputAlphabet.symm))⟩ :
                (seqTM M₁ M₂).Cfg) =
              liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)) := by
            simp only [List.reverse_reverse, List.append_nil]
            rfl
          exact hp.trans (congrArg some hgoal)⟩
      let e4 : EvalsTo (seqTM M₁ M₂).step
          (liftCfg₂ M₁ M₂ (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁)))
          (some (haltList (seqTM M₁ M₂) (List.map M₂.outputAlphabet.symm (ec (B (A a)))))) :=
        ⟨h₂.steps, by
          have hp := phase3_iter M₁ M₂ h₂.steps
            (initList M₂.tm (List.map M₂.inputAlphabet.symm out₁))
            (haltList M₂.tm (List.map M₂.outputAlphabet.symm (ec (B (A a))))) h₂.evals_in_steps
          exact hp.trans
            (congrArg some (haltList_seqTM M₁ M₂ (List.map M₂.outputAlphabet.symm (ec (B (A a))))))⟩
      let e12 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e1 e2
      let e123 := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e12 e3
      let eAll := EvalsTo.trans (seqTM M₁ M₂).step _ _ _ e123 e4
      { toEvalsTo := eAll
        steps_le_m := by
          have hsteps : eAll.steps = h₂.steps + ((out₁.length + 1) + ((out₁.length + 1) + h₁.steps)) :=
            rfl
          rw [hsteps]
          have hout_len : out₁.length ≤ Q.eval (ea a).length := by
            have hbd := output_len_le M₁.tm
              (List.map M₁.inputAlphabet.symm (ea a))
              (List.map M₁.outputAlphabet.symm out₁)
              (M₁.time.eval (ea a).length) h₁
            simp only [List.length_map] at hbd
            simpa [Q, C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C] using hbd
          have h1le : h₁.steps ≤ M₁.time.eval (ea a).length := h₁.steps_le_m
          have h2le : h₂.steps ≤ M₂.time.eval (Q.eval (ea a).length) :=
            le_trans h₂.steps_le_m (poly_eval_mono M₂.time hout_len)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp]
          omega } }

end SeqMachine

/-! ## Section 3: Reachability helpers, `Option Bool` encodings, `liftTM` & `unliftTM` -/

private lemma cfg_eq {K Λ σ : Type*} {Γ : K → Type*} {l : Option Λ} {v : σ}
    {S₁ S₂ : ∀ k, List (Γ k)} (h : ∀ k, S₁ k = S₂ k) :
    (some (TM2.Cfg.mk l v S₁) : Option (TM2.Cfg Γ Λ σ)) = some (TM2.Cfg.mk l v S₂) := by
  congr 1; congr 1; funext k; exact h k

private def Reach (tm : FinTM2) (n : ℕ) (c₁ c₂ : tm.Cfg) : Prop :=
  (flip bind tm.step)^[n] (some c₁) = some c₂

private lemma reach_refl (tm : FinTM2) (c : tm.Cfg) : Reach tm 0 c c := rfl

private lemma reach_step {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    Reach tm 1 c₁ c₂ := h

private lemma reach_trans {tm : FinTM2} {m n : ℕ} {c₁ c₂ c₃ : tm.Cfg}
    (h₁ : Reach tm m c₁ c₂) (h₂ : Reach tm n c₂ c₃) : Reach tm (m + n) c₁ c₃ := by
  unfold Reach at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]
  exact h₂

private lemma reach_step_trans {tm : FinTM2} {n : ℕ} {c₁ c₂ c₃ : tm.Cfg}
    (h₁ : tm.step c₁ = some c₂) (h₂ : Reach tm n c₂ c₃) : Reach tm (1 + n) c₁ c₃ :=
  reach_trans (reach_step h₁) h₂

private lemma reach_cast {tm : FinTM2} {m n : ℕ} {c₁ c₂ : tm.Cfg}
    (h : Reach tm m c₁ c₂) (heq : m = n) : Reach tm n c₁ c₂ := heq ▸ h

private def reach_to_inTime {tm : FinTM2} {n bound : ℕ} {c₁ c₂ : tm.Cfg}
    (h : Reach tm n c₁ c₂) (hle : n ≤ bound) :
    EvalsToInTime tm.step c₁ (some c₂) bound where
  steps := n
  evals_in_steps := h
  steps_le_m := hle

private noncomputable def reach_exists_to_inTime {tm : FinTM2} {bound : ℕ} {c₁ c₂ : tm.Cfg}
    (h : ∃ n ≤ bound, Reach tm n c₁ c₂) :
    EvalsToInTime tm.step c₁ (some c₂) bound :=
  reach_to_inTime (Classical.choose_spec h).2 (Classical.choose_spec h).1

private def ebNat (n : ℕ) : List (Option Bool) := (encodeNat n).map some

private def ebPair (p : ℕ × ℕ) : List (Option Bool) :=
  ebNat p.1 ++ [none] ++ ebNat p.2

private def ebTriple (t : ℕ × ℕ × ℕ) : List (Option Bool) :=
  ebNat t.1 ++ [none] ++ ebNat t.2.1 ++ [none] ++ ebNat t.2.2

private def unoptB : List (Option Bool) → List Bool := List.map (fun o => o.getD false)

private lemma unoptB_map_some (l : List Bool) : unoptB (l.map some) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [unoptB]

private lemma map_some_reverse (l : List Bool) : (l.map some).reverse = l.reverse.map some :=
  List.map_reverse.symm

/-! ### `liftTM`: `encodeNat → ebNat` -/

private inductive LiftK | k0 | tmp | k1 deriving DecidableEq

private instance : Fintype LiftK :=
  ⟨⟨([.k0, .tmp, .k1] : List LiftK), by decide⟩, fun k => by cases k <;> simp⟩

private def liftΓ : LiftK → Type
  | .k0 => Bool
  | .tmp => Option Bool
  | .k1 => Option Bool

private inductive LiftΛ | p1 | p2 deriving DecidableEq

private instance : Fintype LiftΛ :=
  ⟨⟨([.p1, .p2] : List LiftΛ), by decide⟩, fun l => by cases l <;> simp⟩

private def mkLiftStk (a : List Bool) (b c : List (Option Bool)) : ∀ k : LiftK, List (liftΓ k)
  | .k0 => a | .tmp => b | .k1 => c

private def liftFinTM : FinTM2 where
  K := LiftK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .k0
  k₁ := .k1
  Γ := liftΓ
  Λ := LiftΛ
  main := .p1
  ΛFin := inferInstance
  σ := Option (Option Bool)
  initialState := none
  σFin := inferInstance
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .p1 =>
      .pop .k0 (fun _ o => o.map some)
        (.branch (fun s => s.isSome)
          (.push .tmp (fun s => s.getD none) (.load (fun _ => none) (.goto (fun _ => .p1))))
          (.goto (fun _ => .p2)))
    | .p2 =>
      .pop .tmp (fun _ o => o)
        (.branch (fun s => s.isSome)
          (.push .k1 (fun s => s.getD none) (.load (fun _ => none) (.goto (fun _ => .p2))))
          .halt)

private lemma lift_p1 (l : List Bool) (acc : List (Option Bool)) :
    Reach liftFinTM (l.length + 1)
      ⟨some .p1, none, mkLiftStk l acc []⟩
      ⟨some .p2, none, mkLiftStk [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (liftFinTM.m .p1) none (mkLiftStk [] acc [])) = _
    simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : liftFinTM.step ⟨some .p1, none, mkLiftStk (b :: bs) acc []⟩ =
        some ⟨some .p1, none, mkLiftStk bs (some b :: acc) []⟩ := by
      change some (TM2.stepAux (liftFinTM.m .p1) none (mkLiftStk (b :: bs) acc [])) = _
      simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (some b :: acc))
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

private lemma lift_p2 (l acc : List (Option Bool)) :
    Reach liftFinTM (l.length + 1)
      ⟨some .p2, none, mkLiftStk [] l acc⟩
      ⟨none, none, mkLiftStk [] [] (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (liftFinTM.m .p2) none (mkLiftStk [] [] acc)) = _
    simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : liftFinTM.step ⟨some .p2, none, mkLiftStk [] (x :: xs) acc⟩ =
        some ⟨some .p2, none, mkLiftStk [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (liftFinTM.m .p2) none (mkLiftStk [] (x :: xs) acc)) = _
      simp [liftFinTM, liftΓ, TM2.stepAux, mkLiftStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: acc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

private noncomputable def liftTM : TM2ComputableInPolyTime encodeNat ebNat id where
  tm := liftFinTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun n := by
    unfold TM2OutputsInTime
    have hinit : initList liftFinTM ((encodeNat n).map (Equiv.refl Bool).symm) =
        ⟨some .p1, none, mkLiftStk (encodeNat n) [] []⟩ :=
      (congrArg (initList liftFinTM) (List.map_id (encodeNat n))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList liftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, none, mkLiftStk [] [] (ebNat n)⟩ :=
      (congrArg (haltList liftFinTM) (List.map_id (ebNat n))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime liftFinTM.step
      (initList liftFinTM ((encodeNat n).map (Equiv.refl Bool).symm))
      (some (haltList liftFinTM ((ebNat n).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    have h1 := lift_p1 (encodeNat n) []
    have h2 := lift_p2 ((encodeNat n).reverse.map some) []
    simp only [List.append_nil] at h1 h2
    have hall := reach_trans h1 h2
    have hrev : ((encodeNat n).reverse.map some).reverse = ebNat n := by
      rw [← List.map_reverse, List.reverse_reverse]; rfl
    rw [hrev] at hall
    exact reach_to_inTime hall (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_map, List.length_reverse]
      omega)


/-! ## Section 4: `subBits`, `addBits`, and Stage 1 (`sqrtRemTM`) -/

private def optBit : Option (Option Bool) → Bool
  | some (some b) => b
  | _ => false

private def subBits : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], br => ([], br)
  | r :: rs, [], br =>
    let d := xor r br
    let br' := !r && br
    let p := subBits rs [] br'
    (d :: p.1, p.2)
  | [], t :: ts, br =>
    let d := xor t br
    let br' := t || br
    let p := subBits [] ts br'
    (d :: p.1, p.2)
  | r :: rs, t :: ts, br =>
    let d := xor r (xor t br)
    let br' := (!r && (t || br)) || (t && br)
    let p := subBits rs ts br'
    (d :: p.1, p.2)

private lemma subBits_spec (rem t : List Bool) (br : Bool) :
    (subBits rem t br).1.length = max rem.length t.length ∧
    toNat (subBits rem t br).1 + toNat t + (if br then 1 else 0) =
      toNat rem + (if (subBits rem t br).2 then 2 ^ max rem.length t.length else 0) := by
  induction rem generalizing t br with
  | nil =>
    induction t generalizing br with
    | nil =>
      simp only [subBits, List.length_nil, max_self, toNat, pow_zero, Nat.zero_add]
      cases br <;> simp
    | cons tb ts ih =>
      simp only [subBits, List.length_nil, List.length_cons, Nat.zero_max, toNat]
      have h := ih (tb || br)
      simp only [List.length_nil, Nat.zero_max] at h
      refine ⟨by omega, ?_⟩
      simp only [pow_succ, toNat, Nat.zero_add] at h ⊢
      rcases h with ⟨_, heq⟩
      cases tb <;> cases br <;>
        (cases h2 : (subBits [] ts _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)
  | cons rb rs ih =>
    cases t with
    | nil =>
      simp only [subBits, List.length_nil, List.length_cons, Nat.max_zero, toNat]
      have h := ih [] (!rb && br)
      simp only [List.length_nil, Nat.max_zero, toNat, Nat.add_zero] at h
      refine ⟨by omega, ?_⟩
      simp only [pow_succ]
      rcases h with ⟨_, heq⟩
      cases rb <;> cases br <;>
        (cases h2 : (subBits rs [] _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)
    | cons tb ts =>
      simp only [subBits, List.length_cons, Nat.succ_max_succ, toNat]
      have h := ih ts ((!rb && (tb || br)) || (tb && br))
      refine ⟨by omega, ?_⟩
      simp only [pow_succ]
      rcases h with ⟨_, heq⟩
      cases rb <;> cases tb <;> cases br <;>
        (cases h2 : (subBits rs ts _).2 <;> rw [h2] at heq <;> dsimp at heq ⊢ <;> linarith)

private lemma subBits_borrow_iff (rem t : List Bool) :
    (subBits rem t false).2 = true ↔ toNat rem < toNat t := by
  have ⟨hlen, heq⟩ := subBits_spec rem t false
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
  have h1 : toNat (subBits rem t false).1 < 2 ^ max rem.length t.length := by
    rw [← hlen]; exact toNat_lt_two_pow _
  have h2 : toNat rem < 2 ^ max rem.length t.length :=
    lt_of_lt_of_le (toNat_lt_two_pow rem) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h3 : toNat t < 2 ^ max rem.length t.length :=
    lt_of_lt_of_le (toNat_lt_two_pow t) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  cases hbr : (subBits rem t false).2 <;> simp [hbr] at heq ⊢ <;> omega

private lemma subBits_val_of_false (rem t : List Bool) (h : (subBits rem t false).2 = false) :
    toNat (subBits rem t false).1 = toNat rem - toNat t := by
  have ⟨_, heq⟩ := subBits_spec rem t false
  simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
  omega

private def addBits : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | x :: xs, [], cr => xor x cr :: addBits xs [] (x && cr)
  | [], y :: ys, cr => xor y cr :: addBits [] ys (y && cr)
  | x :: xs, y :: ys, cr =>
    xor x (xor y cr) :: addBits xs ys ((x && y) || (x && cr) || (y && cr))

private lemma addBits_spec (a b : List Bool) (cr : Bool) :
    toNat (addBits a b cr) = toNat a + toNat b + (if cr then 1 else 0) ∧
    (addBits a b cr).length ≤ max a.length b.length + 1 := by
  induction a generalizing b cr with
  | nil =>
    induction b generalizing cr with
    | nil => cases cr <;> simp [addBits, toNat]
    | cons y ys ih =>
      simp only [addBits, toNat, List.length_nil, List.length_cons, Nat.zero_max]
      have ⟨hv, hl⟩ := ih (y && cr)
      simp only [List.length_nil, Nat.zero_max] at hl
      simp only [toNat, Nat.zero_add] at hv
      have hbit := add_bit_eq false y cr
      simp only [Bool.false_xor, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at hbit
      refine ⟨by linarith, by omega⟩
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [addBits, toNat, List.length_nil, List.length_cons, Nat.max_zero]
      have ⟨hv, hl⟩ := ih [] (x && cr)
      simp only [List.length_nil, Nat.max_zero, toNat, Nat.add_zero] at hv hl
      refine ⟨?_, by omega⟩
      cases x <;> cases cr <;> simp at hv ⊢ <;> linarith
    | cons y ys =>
      simp only [addBits, toNat, List.length_cons, Nat.succ_max_succ]
      have ⟨hv, hl⟩ := ih ys ((x && y) || (x && cr) || (y && cr))
      have hbit := add_bit_eq x y cr
      refine ⟨by linarith, by omega⟩

private lemma encodeNat_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeNat n).length ≤ k := by
  by_contra hgt
  push Not at hgt
  have hne : encodeNat n ≠ [] := by
    intro heq; rw [heq] at hgt; simp at hgt
  have hlast : (encodeNat n).getLast hne = true := by
    have hsf := stripFalse_reverse_eq_encodeNat (encodeNat n).reverse
    rw [List.reverse_reverse, toNat_encodeNat] at hsf
    have hor := stripFalse_head_or_nil (encodeNat n).reverse
    rcases hor with h0 | h1
    · rw [h0] at hsf; simp at hsf; exact (hne hsf).elim
    · have h2 : (encodeNat n).getLast? = some true := by
        rw [← hsf, List.getLast?_reverse]; exact h1
      rw [List.getLast?_eq_some_getLast hne] at h2
      exact Option.some.inj h2
  have hsplit : encodeNat n = (encodeNat n).dropLast ++ [true] := by
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  have hval : n = toNat (encodeNat n) := (toNat_encodeNat n).symm
  rw [hsplit, toNat_append] at hval
  simp only [toNat, List.length_dropLast, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hval
  have hpow : 2 ^ k ≤ 2 ^ ((encodeNat n).length - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Stage 1: `sqrtRemTM` -/

private inductive SqrtK
  | inp | zRev | s | rem | sCopy | remCopy | diffRev | out
  deriving DecidableEq

private instance : Fintype SqrtK :=
  ⟨⟨([.inp, .zRev, .s, .rem, .sCopy, .remCopy, .diffRev, .out] : List SqrtK), by decide⟩,
    fun k => by cases k <;> simp⟩

private inductive SqrtΛ
  | rev | outer | subLoop | restoreS
  | drainRem | stripDiff | revDiff
  | drainDiff | stripRemCopy | revRemCopy
  | outRevRem | outStripRem | outEmitRem
  | outRevS | outStripS | outEmitS
  deriving DecidableEq

private instance : Fintype SqrtΛ :=
  ⟨⟨([.rev, .outer, .subLoop, .restoreS,
     .drainRem, .stripDiff, .revDiff,
     .drainDiff, .stripRemCopy, .revRemCopy,
     .outRevRem, .outStripRem, .outEmitRem,
     .outRevS, .outStripS, .outEmitS] : List SqrtΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

private abbrev Sqrtσ := Option (Option Bool) × Option (Option Bool) × Bool

private def mkSqrtStk (inp zRev s rem sCopy remCopy diffRev out : List (Option Bool)) :
    SqrtK → List (Option Bool)
  | .inp => inp | .zRev => zRev | .s => s | .rem => rem
  | .sCopy => sCopy | .remCopy => remCopy | .diffRev => diffRev | .out => out

private def sqrtFinTM : FinTM2 where
  K := SqrtK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := SqrtΛ
  main := .rev
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .rev =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .zRev (fun st => st.1.getD none)
            (.load (fun st => (none, none, !st.2.2)) (.goto (fun _ => .rev))))
          (.branch (fun st => st.2.2)
            (.push .zRev (fun _ => some false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer)))))
    | .outer =>
      .pop .zRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.pop .zRev (fun st o => (st.1, o, st.2.2))
            (.push .rem (fun st => st.1.getD none)
              (.push .rem (fun st => st.2.1.getD none)
                (.push .s (fun _ => some false)
                  (.push .s (fun _ => some true)
                    (.load (fun _ => (none, none, false)) (.goto (fun _ => .subLoop))))))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevRem))))
    | .subLoop =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.pop .s (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .restoreS)))
            (.branch (fun st => st.1.isSome)
              (.push .remCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .sCopy (fun st => st.2.1.getD none)
                    (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                      (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                        (.goto (fun _ => .subLoop)))))
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop))))))
              (.branch (fun st => st.2.1.isSome)
                (.push .sCopy (fun st => st.2.1.getD none)
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop)))))
                (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .subLoop))))))))
    | .restoreS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .s (fun st => st.1.getD none)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .restoreS))))
          (.pop .s (fun st _ => st)
            (.pop .s (fun st _ => st)
              (.branch (fun st => st.2.2)
                (.push .s (fun _ => some false)
                  (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainDiff))))
                (.push .s (fun _ => some true)
                  (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainRem))))))))
    | .drainRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .stripDiff))))
    | .stripDiff =>
      .peek .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .diffRev (fun _ _ => (none, none, false)) (.goto (fun _ => .stripDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revDiff))))
    | .revDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revDiff))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
    | .drainDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .stripRemCopy))))
    | .stripRemCopy =>
      .peek .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .remCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .stripRemCopy)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revRemCopy))))
    | .revRemCopy =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revRemCopy))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outer))))
    | .outRevRem =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .remCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevRem))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStripRem))))
    | .outStripRem =>
      .peek .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .remCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .outStripRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitRem))))
    | .outEmitRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitRem))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevS)))))
    | .outRevS =>
      .pop .s (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRevS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStripS))))
    | .outStripS =>
      .peek .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .sCopy (fun _ _ => (none, none, false)) (.goto (fun _ => .outStripS)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitS))))
    | .outEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmitS))))
          .halt)

private lemma sqrt_rev (l acc : List (Option Bool)) (p : Bool) :
    Reach sqrtFinTM (l.length + 1)
      ⟨some .rev, (none, none, p), mkSqrtStk l acc [] [] [] [] [] []⟩
      ⟨some .outer, (none, none, false),
        mkSqrtStk [] (if (xor (l.length % 2 == 1) p) then some false :: (l.reverse ++ acc) else l.reverse ++ acc)
          [] [] [] [] [] []⟩ := by
  induction l generalizing acc p with
  | nil =>
    apply reach_step
    cases p <;> {
      change some (TM2.stepAux (sqrtFinTM.m .rev) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .rev, (none, none, p), mkSqrtStk (x :: xs) acc [] [] [] [] [] []⟩ =
        some ⟨some .rev, (none, none, !p), mkSqrtStk xs (x :: acc) [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .rev) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: acc) (!p))
    have hpar : xor (xs.length % 2 == 1) (!p) = xor ((x :: xs).length % 2 == 1) p := by
      simp only [List.length_cons]
      have : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
      have hmod : (xs.length + 1) % 2 = 1 - xs.length % 2 := by omega
      rcases this with h0 | h0 <;> cases p <;> simp [h0, hmod]
    rw [hpar] at h
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

private lemma sqrt_subLoop (zRev : List (Option Bool)) (rem t : List Bool)
    (sAcc rAcc dAcc : List Bool) (br : Bool) :
    Reach sqrtFinTM (max rem.length t.length + 1)
      ⟨some .subLoop, (none, none, br),
        mkSqrtStk [] zRev (t.map some) (rem.map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩
      ⟨some .restoreS, (none, none, (subBits rem t br).2),
        mkSqrtStk [] zRev [] [] ((t.reverse ++ sAcc).map some) ((rem.reverse ++ rAcc).map some)
          (((subBits rem t br).1.reverse ++ dAcc).map some) []⟩ := by
  induction rem generalizing t sAcc rAcc dAcc br with
  | nil =>
    induction t generalizing sAcc rAcc dAcc br with
    | nil =>
      apply reach_step
      change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, subBits]; apply cfg_eq; intro k; cases k <;> rfl
    | cons tb ts ih =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev ((tb :: ts).map some) [] (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, tb || br),
            mkSqrtStk [] zRev (ts.map some) [] ((tb :: sAcc).map some) (rAcc.map some)
              ((xor tb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases tb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep (ih (tb :: sAcc) rAcc (xor tb br :: dAcc) (tb || br))
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h
  | cons rb rs ih =>
    cases t with
    | nil =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev [] ((rb :: rs).map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, !rb && br),
            mkSqrtStk [] zRev [] (rs.map some) (sAcc.map some) ((rb :: rAcc).map some)
              ((xor rb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep (ih [] sAcc (rb :: rAcc) (xor rb br :: dAcc) (!rb && br))
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h
    | cons tb ts =>
      have hstep : sqrtFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkSqrtStk [] zRev ((tb :: ts).map some) ((rb :: rs).map some)
              (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, (!rb && (tb || br)) || (tb && br)),
            mkSqrtStk [] zRev (ts.map some) (rs.map some)
              ((tb :: sAcc).map some) ((rb :: rAcc).map some)
              ((xor rb (xor tb br) :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .subLoop) _ _) = _
        cases rb <;> cases tb <;> cases br <;> {
          simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      have h := reach_step_trans hstep
        (ih ts (tb :: sAcc) (rb :: rAcc) (xor rb (xor tb br) :: dAcc) ((!rb && (tb || br)) || (tb && br)))
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using h

private lemma sqrt_restoreS (zRev sAcc rc dc : List (Option Bool)) (l : List (Option Bool))
    (br : Bool) :
    Reach sqrtFinTM (l.length + 1)
      ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev sAcc [] l rc dc []⟩
      ⟨some (if br then .drainDiff else .drainRem), (none, none, false),
        mkSqrtStk [] zRev (some (!br) :: (l.reverse ++ sAcc).tail.tail) [] [] rc dc []⟩ := by
  induction l generalizing sAcc with
  | nil =>
    apply reach_step
    cases br <;> {
      change some (TM2.stepAux (sqrtFinTM.m .restoreS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev sAcc [] (x :: xs) rc dc []⟩ =
        some ⟨some .restoreS, (none, none, br), mkSqrtStk [] zRev (x :: sAcc) [] xs rc dc []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .restoreS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: sAcc))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

private lemma sqrt_drainRem (zRev s rc dc : List (Option Bool)) :
    Reach sqrtFinTM (rc.length + 1)
      ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] rc dc []⟩
      ⟨some .stripDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] dc []⟩ := by
  induction rc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .drainRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] (x :: xs) dc []⟩ =
        some ⟨some .drainRem, (none, none, false), mkSqrtStk [] zRev s [] [] xs dc []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .drainRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma sqrt_stripDiff (zRev s : List (Option Bool)) (d : List Bool) :
    ∃ t ≤ d.length + 1,
      Reach sqrtFinTM t
        ⟨some .stripDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] (d.map some) []⟩
        ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s [] [] [] ((stripFalse d).map some) []⟩ := by
  induction d with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .stripDiff, (none, none, false),
          mkSqrtStk [] zRev s [] [] [] ((false :: bs).map some) []⟩ =
          some ⟨some .stripDiff, (none, none, false),
            mkSqrtStk [] zRev s [] [] [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .stripDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma sqrt_revDiff (zRev s d acc : List (Option Bool)) :
    Reach sqrtFinTM (d.length + 1)
      ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s acc [] [] d []⟩
      ⟨some .outer, (none, none, false), mkSqrtStk [] zRev s (d.reverse ++ acc) [] [] [] []⟩ := by
  induction d generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .revDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s acc [] [] (x :: xs) []⟩ =
        some ⟨some .revDiff, (none, none, false), mkSqrtStk [] zRev s (x :: acc) [] [] xs []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .revDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_drainDiff (zRev s rc dc : List (Option Bool)) :
    Reach sqrtFinTM (dc.length + 1)
      ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc dc []⟩
      ⟨some .stripRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] rc [] []⟩ := by
  induction dc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .drainDiff) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc (x :: xs) []⟩ =
        some ⟨some .drainDiff, (none, none, false), mkSqrtStk [] zRev s [] [] rc xs []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .drainDiff) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma sqrt_stripRemCopy (zRev s : List (Option Bool)) (r : List Bool) :
    ∃ t ≤ r.length + 1,
      Reach sqrtFinTM t
        ⟨some .stripRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] (r.map some) [] []⟩
        ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s [] [] ((stripFalse r).map some) [] []⟩ := by
  induction r with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .stripRemCopy, (none, none, false),
          mkSqrtStk [] zRev s [] [] ((false :: bs).map some) [] []⟩ =
          some ⟨some .stripRemCopy, (none, none, false),
            mkSqrtStk [] zRev s [] [] (bs.map some) [] []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .stripRemCopy) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma sqrt_revRemCopy (zRev s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s acc [] r [] []⟩
      ⟨some .outer, (none, none, false), mkSqrtStk [] zRev s (r.reverse ++ acc) [] [] [] []⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .revRemCopy) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s acc [] (x :: xs) [] []⟩ =
        some ⟨some .revRemCopy, (none, none, false), mkSqrtStk [] zRev s (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .revRemCopy) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_outRevRem (s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s r [] acc [] []⟩
      ⟨some .outStripRem, (none, none, false), mkSqrtStk [] [] s [] [] (r.reverse ++ acc) [] []⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outRevRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s (x :: xs) [] acc [] []⟩ =
        some ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] s xs [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outRevRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_outStripRem (s : List (Option Bool)) (r : List Bool) :
    ∃ t ≤ r.length + 1,
      Reach sqrtFinTM t
        ⟨some .outStripRem, (none, none, false), mkSqrtStk [] [] s [] [] (r.map some) [] []⟩
        ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] ((stripFalse r).map some) [] []⟩ := by
  induction r with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .outStripRem, (none, none, false),
          mkSqrtStk [] [] s [] [] ((false :: bs).map some) [] []⟩ =
          some ⟨some .outStripRem, (none, none, false),
            mkSqrtStk [] [] s [] [] (bs.map some) [] []⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .outStripRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma sqrt_outEmitRem (s r acc : List (Option Bool)) :
    Reach sqrtFinTM (r.length + 1)
      ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] r [] acc⟩
      ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] s [] [] [] [] (none :: (r.reverse ++ acc))⟩ := by
  induction r generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outEmitRem) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] (x :: xs) [] acc⟩ =
        some ⟨some .outEmitRem, (none, none, false), mkSqrtStk [] [] s [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outEmitRem) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_outRevS (s acc out : List (Option Bool)) :
    Reach sqrtFinTM (s.length + 1)
      ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] s [] acc [] [] out⟩
      ⟨some .outStripS, (none, none, false), mkSqrtStk [] [] [] [] (s.reverse ++ acc) [] [] out⟩ := by
  induction s generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outRevS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] (x :: xs) [] acc [] [] out⟩ =
        some ⟨some .outRevS, (none, none, false), mkSqrtStk [] [] xs [] (x :: acc) [] [] out⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outRevS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_outStripS (s : List Bool) (out : List (Option Bool)) :
    ∃ t ≤ s.length + 1,
      Reach sqrtFinTM t
        ⟨some .outStripS, (none, none, false), mkSqrtStk [] [] [] [] (s.map some) [] [] out⟩
        ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] ((stripFalse s).map some) [] [] out⟩ := by
  induction s with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : sqrtFinTM.step ⟨some .outStripS, (none, none, false),
          mkSqrtStk [] [] [] [] ((false :: bs).map some) [] [] out⟩ =
          some ⟨some .outStripS, (none, none, false),
            mkSqrtStk [] [] [] [] (bs.map some) [] [] out⟩ := by
        change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
        simp [sqrtFinTM, TM2.stepAux, mkSqrtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (sqrtFinTM.m .outStripS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma sqrt_outEmitS (s acc : List (Option Bool)) :
    Reach sqrtFinTM (s.length + 1)
      ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] s [] [] acc⟩
      ⟨none, (none, none, false), mkSqrtStk [] [] [] [] [] [] [] (s.reverse ++ acc)⟩ := by
  induction s generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (sqrtFinTM.m .outEmitS) _ _) = _
    simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : sqrtFinTM.step ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .outEmitS, (none, none, false), mkSqrtStk [] [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outEmitS) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma sqrt_outer_loop (pairs : List (Bool × Bool)) :
    ∀ (s rem : List Bool) (pref : ℕ),
      toNat s * toNat s + toNat rem = pref →
      toNat rem ≤ 2 * toNat s →
      rem.length ≤ s.length + 1 →
      let z := pairs.foldl (fun acc p => 4 * acc + (if p.1 then 2 else 0) + (if p.2 then 1 else 0)) pref
      let M := s.length + pairs.length
      ∃ (s' rem' : List Bool) (t : ℕ),
        toNat s' * toNat s' + toNat rem' = z ∧
        toNat rem' ≤ 2 * toNat s' ∧
        s'.length = M ∧
        rem'.length ≤ M + 1 ∧
        t ≤ pairs.length * (10 * M + 30) ∧
        Reach sqrtFinTM t
          ⟨some .outer, (none, none, false),
            mkSqrtStk [] ((pairs.flatMap fun p => [p.1, p.2]).map some) (s.map some) (rem.map some) [] [] [] []⟩
          ⟨some .outer, (none, none, false),
            mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ := by
  induction pairs with
  | nil =>
    intro s rem pref heq hle hlen
    exact ⟨s, rem, 0, heq, hle, by simp, by simpa using hlen, by simp, reach_refl _ _⟩
  | cons p ps ih =>
    intro s rem pref heq hle hlen
    rcases p with ⟨b1, b0⟩
    set rest := (ps.flatMap fun q => [q.1, q.2]).map some
    set rem1 := b0 :: b1 :: rem
    set t1 := true :: false :: s
    have houter : sqrtFinTM.step
        ⟨some .outer, (none, none, false),
          mkSqrtStk [] (some b1 :: some b0 :: rest) (s.map some) (rem.map some) [] [] [] []⟩ =
        some ⟨some .subLoop, (none, none, false),
          mkSqrtStk [] rest (t1.map some) (rem1.map some) [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outer) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update, t1, rem1]; apply cfg_eq; intro k; cases k <;> rfl
    have hsub := sqrt_subLoop rest rem1 t1 [] [] [] false
    simp only [List.append_nil] at hsub
    set sub := subBits rem1 t1 false
    have hrest := sqrt_restoreS rest [] (rem1.reverse.map some) (sub.1.reverse.map some) (t1.reverse.map some) sub.2
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrest
    have htail : (t1.map some).tail.tail = s.map some := rfl
    rw [htail] at hrest
    have hrem1_val : toNat rem1 = 4 * toNat rem + (if b1 then 2 else 0) + (if b0 then 1 else 0) := by
      cases b1 <;> cases b0 <;> simp [rem1, toNat] <;> ring
    have ht1_val : toNat t1 = 4 * toNat s + 1 := by
      simp [t1, toNat]; ring
    have hsub_len : sub.1.length = max rem1.length t1.length := (subBits_spec rem1 t1 false).1
    have hrem1_len : rem1.length = rem.length + 2 := rfl
    have ht1_len : t1.length = s.length + 2 := rfl
    set pref' := 4 * pref + (if b1 then 2 else 0) + (if b0 then 1 else 0)
    cases hbr : sub.2 with
    | false =>
      have hge : toNat t1 ≤ toNat rem1 := by
        by_contra hlt
        have h1 := (subBits_borrow_iff rem1 t1).2 (by omega)
        rw [h1] at hbr; cases hbr
      have hdiff_val : toNat sub.1 = toNat rem1 - toNat t1 := subBits_val_of_false rem1 t1 hbr
      have hdrain := sqrt_drainRem rest (some true :: s.map some) (rem1.reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, hstrip⟩ := sqrt_stripDiff rest (some true :: s.map some) sub.1.reverse
      have hrev := sqrt_revDiff rest (some true :: s.map some) ((stripFalse sub.1.reverse).map some) []
      simp only [List.append_nil] at hrev
      have hnew_rem : ((stripFalse sub.1.reverse).map some).reverse = (encodeNat (toNat sub.1)).map some := by
        rw [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse]
      rw [hnew_rem] at hrev
      have hs1_val : toNat (true :: s) = 2 * toNat s + 1 := by simp [toNat]
      have hstep_arith := sqrt_step_true (s := toNat s) (rem := toNat rem)
        (b1 := if b1 then 1 else 0) (b0 := if b0 then 1 else 0)
        (by cases b1 <;> decide) (by cases b0 <;> decide) hle
        (by rw [ht1_val, hrem1_val] at hge; cases b1 <;> cases b0 <;> simp at hge ⊢ <;> omega)
      have heq' : toNat (true :: s) * toNat (true :: s) + toNat (encodeNat (toNat sub.1)) = pref' := by
        rw [hs1_val, toNat_encodeNat, hdiff_val, hrem1_val, ht1_val]
        cases b1 <;> cases b0 <;> simp [pref'] at hstep_arith ⊢ <;> omega
      have hle' : toNat (encodeNat (toNat sub.1)) ≤ 2 * toNat (true :: s) := by
        rw [toNat_encodeNat, hs1_val, hdiff_val, hrem1_val, ht1_val]
        cases b1 <;> cases b0 <;> simp at hstep_arith ⊢ <;> omega
      have hrem_lt_pow : toNat sub.1 < 2 ^ ((true :: s).length + 1) := by
        have h1 : toNat (true :: s) < 2 ^ (true :: s).length := toNat_lt_two_pow _
        rw [pow_succ]
        rw [toNat_encodeNat] at hle'
        omega
      have hlen' : (encodeNat (toNat sub.1)).length ≤ (true :: s).length + 1 :=
        encodeNat_length_le_of_lt_two_pow hrem_lt_pow
      obtain ⟨s', rem', t_rest, heqf, hlef, hslenf, hremlenf, htle, hreach_rest⟩ :=
        ih (true :: s) (encodeNat (toNat sub.1)) pref' heq' hle' hlen'
      rw [hbr] at hsub hrest
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hrest
      have h1 := reach_step_trans houter hsub
      have h2 := reach_trans h1 hrest
      have h3 := reach_trans h2 hdrain
      have h4 := reach_trans h3 hstrip
      have h5 := reach_trans h4 hrev
      have h6 := reach_trans h5 hreach_rest
      have hM : (true :: s).length + ps.length = s.length + (ps.length + 1) := by simp; omega
      refine ⟨s', rem', _, heqf, hlef, by simp only [List.length_cons] at hslenf ⊢; omega,
        by simp only [List.length_cons] at hremlenf ⊢; omega, ?_, h6⟩
      have hstrip_len : (stripFalse sub.1.reverse).length ≤ sub.1.length := by
        have := (eq_replicate_false_append_stripFalse sub.1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [List.length_map, List.length_reverse, List.length_cons] at hts_le htle hM ⊢
      have hmul : ps.length * (10 * (s.length + 1 + ps.length) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) := by
        congr 2; omega
      rw [hmul] at htle
      have hdist : (ps.length + 1) * (10 * (s.length + (ps.length + 1)) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) +
            (10 * (s.length + (ps.length + 1)) + 30) := by ring
      omega
    | true =>
      have hlt : toNat rem1 < toNat t1 := (subBits_borrow_iff rem1 t1).1 hbr
      have hdrain := sqrt_drainDiff rest (some false :: s.map some) (rem1.reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, hstrip⟩ := sqrt_stripRemCopy rest (some false :: s.map some) rem1.reverse
      have hrev := sqrt_revRemCopy rest (some false :: s.map some) ((stripFalse rem1.reverse).map some) []
      simp only [List.append_nil] at hrev
      have hnew_rem : ((stripFalse rem1.reverse).map some).reverse = (encodeNat (toNat rem1)).map some := by
        rw [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse]
      rw [hnew_rem] at hrev
      have hs0_val : toNat (false :: s) = 2 * toNat s := by simp [toNat]
      have hstep_arith := sqrt_step_false (s := toNat s) (rem := toNat rem)
        (b1 := if b1 then 1 else 0) (b0 := if b0 then 1 else 0)
        (by rw [ht1_val, hrem1_val] at hlt; cases b1 <;> cases b0 <;> simp at hlt ⊢ <;> omega)
      have heq' : toNat (false :: s) * toNat (false :: s) + toNat (encodeNat (toNat rem1)) = pref' := by
        rw [hs0_val, toNat_encodeNat, hrem1_val]
        cases b1 <;> cases b0 <;> simp [pref'] at hstep_arith ⊢ <;> omega
      have hle' : toNat (encodeNat (toNat rem1)) ≤ 2 * toNat (false :: s) := by
        rw [toNat_encodeNat, hs0_val, hrem1_val]
        cases b1 <;> cases b0 <;> simp at hstep_arith ⊢ <;> omega
      have hrem_lt_pow : toNat rem1 < 2 ^ ((false :: s).length + 1) := by
        have h1 : toNat (false :: s) < 2 ^ (false :: s).length := toNat_lt_two_pow _
        rw [pow_succ]
        rw [toNat_encodeNat] at hle'
        omega
      have hlen' : (encodeNat (toNat rem1)).length ≤ (false :: s).length + 1 :=
        encodeNat_length_le_of_lt_two_pow hrem_lt_pow
      obtain ⟨s', rem', t_rest, heqf, hlef, hslenf, hremlenf, htle, hreach_rest⟩ :=
        ih (false :: s) (encodeNat (toNat rem1)) pref' heq' hle' hlen'
      rw [hbr] at hsub hrest
      simp only [↓reduceIte, Bool.not_true] at hrest
      have h1 := reach_step_trans houter hsub
      have h2 := reach_trans h1 hrest
      have h3 := reach_trans h2 hdrain
      have h4 := reach_trans h3 hstrip
      have h5 := reach_trans h4 hrev
      have h6 := reach_trans h5 hreach_rest
      have hstrip_len : (stripFalse rem1.reverse).length ≤ rem1.length := by
        have := (eq_replicate_false_append_stripFalse rem1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      refine ⟨s', rem', _, heqf, hlef, by simp only [List.length_cons] at hslenf ⊢; omega,
        by simp only [List.length_cons] at hremlenf ⊢; omega, ?_, h6⟩
      simp only [List.length_map, List.length_reverse, List.length_cons] at hts_le htle ⊢
      have hmul : ps.length * (10 * (s.length + 1 + ps.length) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) := by
        congr 2; omega
      rw [hmul] at htle
      have hdist : (ps.length + 1) * (10 * (s.length + (ps.length + 1)) + 30) =
          ps.length * (10 * (s.length + (ps.length + 1)) + 30) +
            (10 * (s.length + (ps.length + 1)) + 30) := by ring
      omega

private def toPairs : List Bool → List (Bool × Bool)
  | b1 :: b0 :: rest => (b1, b0) :: toPairs rest
  | _ => []

private lemma toPairs_flatMap (l : List Bool) (heven : l.length % 2 = 0) :
    (toPairs l).flatMap (fun p => [p.1, p.2]) = l ∧ 2 * (toPairs l).length = l.length := by
  match l with
  | [] => simp [toPairs]
  | [b] => simp at heven
  | b1 :: b0 :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    have ⟨h1, h2⟩ := toPairs_flatMap rest hrest
    refine ⟨by simp [toPairs, h1], by simp [toPairs]; omega⟩

private lemma toPairs_foldl (l : List Bool) (heven : l.length % 2 = 0) (pref : ℕ) :
    (toPairs l).foldl (fun acc p => 4 * acc + (if p.1 then 2 else 0) + (if p.2 then 1 else 0)) pref =
      2 ^ l.length * pref + toNat l.reverse := by
  match l with
  | [] => simp [toPairs, toNat]
  | [b] => simp at heven
  | b1 :: b0 :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    have ih := toPairs_foldl rest hrest (4 * pref + (if b1 then 2 else 0) + (if b0 then 1 else 0))
    simp only [toPairs, List.foldl_cons, ih]
    have hrev : (b1 :: b0 :: rest).reverse = rest.reverse ++ [b0, b1] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev, toNat_append]
    simp only [List.length_reverse, List.length_cons, pow_succ, toNat]
    cases b1 <;> cases b0 <;> simp <;> ring

private def sqrtRemFn (z : ℕ) : ℕ × ℕ :=
  (Nat.sqrt z, z - Nat.sqrt z * Nat.sqrt z)

private noncomputable def sqrtRemTM : TM2ComputableInPolyTime ebNat ebPair sqrtRemFn where
  tm := sqrtFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 60
  outputsFun z := by
    unfold TM2OutputsInTime
    have hinit : initList sqrtFinTM ((ebNat z).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .rev, (none, none, false), mkSqrtStk (ebNat z) [] [] [] [] [] [] []⟩ :=
      (congrArg (initList sqrtFinTM) (List.map_id (ebNat z))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList sqrtFinTM ((ebPair (sqrtRemFn z)).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkSqrtStk [] [] [] [] [] [] [] (ebPair (sqrtRemFn z))⟩ :=
      (congrArg (haltList sqrtFinTM) (List.map_id (ebPair (sqrtRemFn z)))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime sqrtFinTM.step
      (initList sqrtFinTM ((ebNat z).map (Equiv.refl (Option Bool)).symm))
      (some (haltList sqrtFinTM ((ebPair (sqrtRemFn z)).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have h1 := sqrt_rev (ebNat z) [] false
    simp only [List.append_nil, Bool.xor_false] at h1
    set l0 : List Bool := if (encodeNat z).length % 2 == 1 then false :: (encodeNat z).reverse else (encodeNat z).reverse
    have hl0_map : (if (ebNat z).length % 2 == 1 then some false :: (ebNat z).reverse else (ebNat z).reverse) =
        l0.map some := by
      simp only [ebNat, List.length_map, ← List.map_reverse, l0]
      split_ifs <;> rfl
    rw [hl0_map] at h1
    have hl0_even : l0.length % 2 = 0 := by
      simp only [l0]; split_ifs with h
      · simp at h ⊢; omega
      · simp at h ⊢; omega
    have hl0_len : l0.length ≤ (encodeNat z).length + 1 := by
      simp only [l0]; split_ifs <;> simp
    have hl0_val : toNat l0.reverse = z := by
      simp only [l0]; split_ifs
      · simp only [List.reverse_cons, List.reverse_reverse, toNat_append, toNat,
          Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero, toNat_encodeNat]
      · rw [List.reverse_reverse, toNat_encodeNat]
    have ⟨hflat, hplen⟩ := toPairs_flatMap l0 hl0_even
    have hfold := toPairs_foldl l0 hl0_even 0
    simp only [Nat.mul_zero, Nat.zero_add, hl0_val] at hfold
    obtain ⟨s', rem', t_loop, heq, hle, hslen, hremlen, ht_loop, hloop⟩ :=
      sqrt_outer_loop (toPairs l0) [] [] 0 (by simp [toNat]) (by simp [toNat]) (by simp)
    rw [hflat] at hloop; rw [hfold] at heq
    have ⟨hs_eq, hrem_eq⟩ := sqrt_unique heq hle
    have hdone : sqrtFinTM.step
        ⟨some .outer, (none, none, false), mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ =
        some ⟨some .outRevRem, (none, none, false), mkSqrtStk [] [] (s'.map some) (rem'.map some) [] [] [] []⟩ := by
      change some (TM2.stepAux (sqrtFinTM.m .outer) _ _) = _
      simp [sqrtFinTM, TM2.stepAux, mkSqrtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    have ho1 := sqrt_outRevRem (s'.map some) (rem'.map some) []
    simp only [List.append_nil, ← List.map_reverse] at ho1
    obtain ⟨t_sr, ht_sr, ho2⟩ := sqrt_outStripRem (s'.map some) rem'.reverse
    have ho3 := sqrt_outEmitRem (s'.map some) ((stripFalse rem'.reverse).map some) []
    simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat,
      List.reverse_reverse, hrem_eq] at ho3
    have ho4 := sqrt_outRevS (s'.map some) [] (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    simp only [List.append_nil, ← List.map_reverse] at ho4
    obtain ⟨t_ss, ht_ss, ho5⟩ := sqrt_outStripS s'.reverse (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    have ho6 := sqrt_outEmitS ((stripFalse s'.reverse).map some) (none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some)
    simp only [← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hs_eq] at ho6
    have hall := reach_trans h1 (reach_trans hloop (reach_step_trans hdone
      (reach_trans ho1 (reach_trans ho2 (reach_trans ho3 (reach_trans ho4 (reach_trans ho5 ho6)))))))
    have hpair_eq : (encodeNat (Nat.sqrt z)).map some ++ none :: (encodeNat (z - Nat.sqrt z * Nat.sqrt z)).map some =
        ebPair (sqrtRemFn z) := by
      simp [ebPair, ebNat, sqrtRemFn]
    rw [hpair_eq] at hall
    refine ⟨_, ?_, hall⟩
    · 
      have hsr_len : (stripFalse rem'.reverse).length ≤ rem'.length := by
        have := (eq_replicate_false_append_stripFalse rem'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      have hss_len : (stripFalse s'.reverse).length ≤ s'.length := by
        have := (eq_replicate_false_append_stripFalse s'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [List.length_nil, Nat.zero_add, List.length_map, List.length_reverse,
        ebNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at ht_loop hslen hremlen ht_sr ht_ss ⊢
      set L := (encodeNat z).length
      have hM : (toPairs l0).length ≤ L := by omega
      have hquad : (toPairs l0).length * (10 * (toPairs l0).length + 30) ≤ 10 * L ^ 2 + 30 * L := by
        nlinarith
      nlinarith

/-! ## Section 5: Stage 2 (`unpairFinishTM`) -/

private inductive UnpK
  | inp | s | rem | sCopy | remCopy | diffRev | out
  deriving DecidableEq

private instance : Fintype UnpK :=
  ⟨⟨([.inp, .s, .rem, .sCopy, .remCopy, .diffRev, .out] : List UnpK), by decide⟩,
    fun k => by cases k <;> simp⟩

private inductive UnpΛ
  | splitS | revS | splitR | revR | subLoop
  | ltDrainDiff | ltEmitS | ltEmitR
  | geDrainRem | geStripDiff | geEmitDiff | geEmitS
  deriving DecidableEq

private instance : Fintype UnpΛ :=
  ⟨⟨([.splitS, .revS, .splitR, .revR, .subLoop,
     .ltDrainDiff, .ltEmitS, .ltEmitR,
     .geDrainRem, .geStripDiff, .geEmitDiff, .geEmitS] : List UnpΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

private def mkUnpStk (inp s rem sCopy remCopy diffRev out : List (Option Bool)) :
    UnpK → List (Option Bool)
  | .inp => inp | .s => s | .rem => rem
  | .sCopy => sCopy | .remCopy => remCopy | .diffRev => diffRev | .out => out

private def unpFinTM : FinTM2 where
  K := UnpK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := UnpΛ
  main := .splitS
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitS =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revS))))
    | .revS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .s (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revS))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
    | .splitR =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .remCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
    | .revR =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rem (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .subLoop))))
    | .subLoop =>
      .pop .rem (fun st o => (o, st.2.1, st.2.2))
        (.pop .s (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltDrainDiff)))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geDrainRem))))
            (.branch (fun st => st.1.isSome)
              (.push .remCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .sCopy (fun st => st.2.1.getD none)
                    (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                      (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                        (.goto (fun _ => .subLoop)))))
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop))))))
              (.branch (fun st => st.2.1.isSome)
                (.push .sCopy (fun st => st.2.1.getD none)
                  (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .subLoop)))))
                (.push .diffRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .subLoop))))))))
    | .ltDrainDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltDrainDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitS))))
    | .ltEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitS))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR)))))
    | .ltEmitR =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR))))
          .halt)
    | .geDrainRem =>
      .pop .remCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geDrainRem)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geStripDiff))))
    | .geStripDiff =>
      .peek .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .diffRev (fun _ _ => (none, none, false)) (.goto (fun _ => .geStripDiff)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitDiff))))
    | .geEmitDiff =>
      .pop .diffRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitDiff))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitS)))))
    | .geEmitS =>
      .pop .sCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitS))))
          .halt)

private lemma unp_splitS (l : List Bool) (rest acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .splitS, (none, none, false), mkUnpStk (l.map some ++ none :: rest) [] [] acc [] [] []⟩
      ⟨some .revS, (none, none, false), mkUnpStk rest [] [] (l.reverse.map some ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .splitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : unpFinTM.step
        ⟨some .splitS, (none, none, false), mkUnpStk ((b :: bs).map some ++ none :: rest) [] [] acc [] [] []⟩ =
        some ⟨some .splitS, (none, none, false), mkUnpStk (bs.map some ++ none :: rest) [] [] (some b :: acc) [] [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .splitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

private lemma unp_revS (rest l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .revS, (none, none, false), mkUnpStk rest acc [] l [] [] []⟩
      ⟨some .splitR, (none, none, false), mkUnpStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .revS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .revS, (none, none, false), mkUnpStk rest acc [] (x :: xs) [] [] []⟩ =
        some ⟨some .revS, (none, none, false), mkUnpStk rest (x :: acc) [] xs [] [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .revS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_splitR (s l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .splitR, (none, none, false), mkUnpStk l s [] [] acc [] []⟩
      ⟨some .revR, (none, none, false), mkUnpStk [] s [] [] (l.reverse ++ acc) [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .splitR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .splitR, (none, none, false), mkUnpStk (x :: xs) s [] [] acc [] []⟩ =
        some ⟨some .splitR, (none, none, false), mkUnpStk xs s [] [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .splitR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_revR (s l acc : List (Option Bool)) :
    Reach unpFinTM (l.length + 1)
      ⟨some .revR, (none, none, false), mkUnpStk [] s acc [] l [] []⟩
      ⟨some .subLoop, (none, none, false), mkUnpStk [] s (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .revR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .revR, (none, none, false), mkUnpStk [] s acc [] (x :: xs) [] []⟩ =
        some ⟨some .revR, (none, none, false), mkUnpStk [] s (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .revR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_subLoop (rem t sAcc rAcc dAcc : List Bool) (br : Bool) :
    Reach unpFinTM (max rem.length t.length + 1)
      ⟨some .subLoop, (none, none, br),
        mkUnpStk [] (t.map some) (rem.map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩
      ⟨some (if (subBits rem t br).2 then .ltDrainDiff else .geDrainRem), (none, none, false),
        mkUnpStk [] [] [] ((t.reverse ++ sAcc).map some) ((rem.reverse ++ rAcc).map some)
          (((subBits rem t br).1.reverse ++ dAcc).map some) []⟩ := by
  induction rem generalizing t sAcc rAcc dAcc br with
  | nil =>
    induction t generalizing sAcc rAcc dAcc br with
    | nil =>
      apply reach_step
      cases br <;> {
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, subBits]; apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons tb ts ih =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] ((tb :: ts).map some) [] (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, tb || br),
            mkUnpStk [] (ts.map some) [] ((tb :: sAcc).map some) (rAcc.map some)
              ((xor tb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases tb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih (tb :: sAcc) rAcc (xor tb br :: dAcc) (tb || br))
  | cons rb rs ih =>
    cases t with
    | nil =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] [] ((rb :: rs).map some) (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, !rb && br),
            mkUnpStk [] [] (rs.map some) (sAcc.map some) ((rb :: rAcc).map some)
              ((xor rb br :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih [] sAcc (rb :: rAcc) (xor rb br :: dAcc) (!rb && br))
    | cons tb ts =>
      have hstep : unpFinTM.step
          ⟨some .subLoop, (none, none, br),
            mkUnpStk [] ((tb :: ts).map some) ((rb :: rs).map some)
              (sAcc.map some) (rAcc.map some) (dAcc.map some) []⟩ =
          some ⟨some .subLoop, (none, none, (!rb && (tb || br)) || (tb && br)),
            mkUnpStk [] (ts.map some) (rs.map some)
              ((tb :: sAcc).map some) ((rb :: rAcc).map some)
              ((xor rb (xor tb br) :: dAcc).map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .subLoop) _ _) = _
        cases rb <;> cases tb <;> cases br <;> {
          simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep
          (ih ts (tb :: sAcc) (rb :: rAcc) (xor rb (xor tb br) :: dAcc) ((!rb && (tb || br)) || (tb && br)))

private lemma unp_ltDrainDiff (sc rc dc : List (Option Bool)) :
    Reach unpFinTM (dc.length + 1)
      ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc dc []⟩
      ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] sc rc [] []⟩ := by
  induction dc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltDrainDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc (x :: xs) []⟩ =
        some ⟨some .ltDrainDiff, (none, none, false), mkUnpStk [] [] [] sc rc xs []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltDrainDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma unp_ltEmitS (sc rc acc : List (Option Bool)) :
    Reach unpFinTM (sc.length + 1)
      ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] sc rc [] acc⟩
      ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] rc [] (none :: (sc.reverse ++ acc))⟩ := by
  induction sc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltEmitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] (x :: xs) rc [] acc⟩ =
        some ⟨some .ltEmitS, (none, none, false), mkUnpStk [] [] [] xs rc [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltEmitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_ltEmitR (rc acc : List (Option Bool)) :
    Reach unpFinTM (rc.length + 1)
      ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] rc [] acc⟩
      ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (rc.reverse ++ acc)⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .ltEmitR) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] (x :: xs) [] acc⟩ =
        some ⟨some .ltEmitR, (none, none, false), mkUnpStk [] [] [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .ltEmitR) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_geDrainRem (sc rc dc : List (Option Bool)) :
    Reach unpFinTM (rc.length + 1)
      ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc rc dc []⟩
      ⟨some .geStripDiff, (none, none, false), mkUnpStk [] [] [] sc [] dc []⟩ := by
  induction rc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geDrainRem) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc (x :: xs) dc []⟩ =
        some ⟨some .geDrainRem, (none, none, false), mkUnpStk [] [] [] sc xs dc []⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geDrainRem) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma unp_geStripDiff (sc : List (Option Bool)) (d : List Bool) :
    ∃ t ≤ d.length + 1,
      Reach unpFinTM t
        ⟨some .geStripDiff, (none, none, false), mkUnpStk [] [] [] sc [] (d.map some) []⟩
        ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] ((stripFalse d).map some) []⟩ := by
  induction d with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : unpFinTM.step ⟨some .geStripDiff, (none, none, false),
          mkUnpStk [] [] [] sc [] ((false :: bs).map some) []⟩ =
          some ⟨some .geStripDiff, (none, none, false),
            mkUnpStk [] [] [] sc [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
        simp [unpFinTM, TM2.stepAux, mkUnpStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (unpFinTM.m .geStripDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma unp_geEmitDiff (sc dc acc : List (Option Bool)) :
    Reach unpFinTM (dc.length + 1)
      ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] dc acc⟩
      ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] sc [] [] (none :: (dc.reverse ++ acc))⟩ := by
  induction dc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geEmitDiff) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] (x :: xs) acc⟩ =
        some ⟨some .geEmitDiff, (none, none, false), mkUnpStk [] [] [] sc [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geEmitDiff) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma unp_geEmitS (sc acc : List (Option Bool)) :
    Reach unpFinTM (sc.length + 1)
      ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] sc [] [] acc⟩
      ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (sc.reverse ++ acc)⟩ := by
  induction sc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (unpFinTM.m .geEmitS) _ _) = _
    simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : unpFinTM.step ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .geEmitS, (none, none, false), mkUnpStk [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (unpFinTM.m .geEmitS) _ _) = _
      simp [unpFinTM, TM2.stepAux, mkUnpStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private def unpairFinishFn (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.2, p.1) else (p.1, p.2 - p.1)

private noncomputable def unpairFinishTM : TM2ComputableInPolyTime ebPair ebPair unpairFinishFn where
  tm := unpFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X + Polynomial.C 20
  outputsFun p := by
    rcases p with ⟨s, rem⟩
    unfold TM2OutputsInTime
    have hinit : initList unpFinTM ((ebPair (s, rem)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitS, (none, none, false), mkUnpStk (ebPair (s, rem)) [] [] [] [] [] []⟩ :=
      (congrArg (initList unpFinTM) (List.map_id (ebPair (s, rem)))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList unpFinTM ((ebPair (unpairFinishFn (s, rem))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkUnpStk [] [] [] [] [] [] (ebPair (unpairFinishFn (s, rem)))⟩ :=
      (congrArg (haltList unpFinTM) (List.map_id (ebPair (unpairFinishFn (s, rem))))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime unpFinTM.step
      (initList unpFinTM ((ebPair (s, rem)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList unpFinTM ((ebPair (unpairFinishFn (s, rem))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have hpair_in : ebPair (s, rem) = (encodeNat s).map some ++ none :: (encodeNat rem).map some := by
      simp [ebPair, ebNat]
    rw [hpair_in]
    have h1 := unp_splitS (encodeNat s) ((encodeNat rem).map some) []
    simp only [List.append_nil] at h1
    have h2 := unp_revS ((encodeNat rem).map some) ((encodeNat s).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := unp_splitR ((encodeNat s).map some) ((encodeNat rem).map some) []
    simp only [List.append_nil] at h3
    have h4 := unp_revR ((encodeNat s).map some) ((encodeNat rem).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h4
    have h5 := unp_subLoop (encodeNat rem) (encodeNat s) [] [] [] false
    simp only [List.append_nil] at h5
    set sub := subBits (encodeNat rem) (encodeNat s) false
    have hsub_len : sub.1.length = max (encodeNat rem).length (encodeNat s).length :=
      (subBits_spec (encodeNat rem) (encodeNat s) false).1
    have hlen_inp : (ebPair (s, rem)).length = (encodeNat s).length + 1 + (encodeNat rem).length := by
      simp [ebPair, ebNat]; omega
    cases hbr : sub.2 with
    | true =>
      have hlt : rem < s := by
        have := (subBits_borrow_iff (encodeNat rem) (encodeNat s)).1 hbr
        simpa [toNat_encodeNat] using this
      rw [hbr] at h5
      simp only [↓reduceIte] at h5
      have h6 := unp_ltDrainDiff ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) (sub.1.reverse.map some)
      have h7 := unp_ltEmitS ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := unp_ltEmitR ((encodeNat rem).reverse.map some) (none :: (encodeNat s).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h8
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 h8))))))
      have hout : (encodeNat rem).map some ++ none :: (encodeNat s).map some = ebPair (unpairFinishFn (s, rem)) := by
        simp [unpairFinishFn, hlt, ebPair, ebNat]
      rw [hout] at hall
      refine ⟨_, ?_, hall⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_append, List.length_cons, List.length_map, List.length_reverse]
      omega
    | false =>
      have hge : ¬ (rem < s) := by
        intro hlt
        have h1' := (subBits_borrow_iff (encodeNat rem) (encodeNat s)).2 (by simpa [toNat_encodeNat] using hlt)
        rw [h1'] at hbr; cases hbr
      have hval : toNat sub.1 = rem - s := by
        simpa [toNat_encodeNat] using subBits_val_of_false (encodeNat rem) (encodeNat s) hbr
      rw [hbr] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      have h6 := unp_geDrainRem ((encodeNat s).reverse.map some) ((encodeNat rem).reverse.map some) (sub.1.reverse.map some)
      obtain ⟨ts, hts_le, h7⟩ := unp_geStripDiff ((encodeNat s).reverse.map some) sub.1.reverse
      have h8 := unp_geEmitDiff ((encodeNat s).reverse.map some) ((stripFalse sub.1.reverse).map some) []
      simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hval] at h8
      have h9 := unp_geEmitS ((encodeNat s).reverse.map some) (none :: (encodeNat (rem - s)).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 h9)))))))
      have hout : (encodeNat s).map some ++ none :: (encodeNat (rem - s)).map some = ebPair (unpairFinishFn (s, rem)) := by
        simp [unpairFinishFn, hge, ebPair, ebNat]
      rw [hout] at hall
      refine ⟨_, ?_, hall⟩
      have hst_len : (stripFalse sub.1.reverse).length ≤ sub.1.length := by
        have := (eq_replicate_false_append_stripFalse sub.1.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        List.length_append, List.length_cons, List.length_map, List.length_reverse] at hts_le ⊢
      omega


/-! ## Section 7: Stage 4 (`pairBranchTM`) -/

private lemma addBits_nil_false (l : List Bool) : addBits l [] false = l := by
  induction l with
  | nil => simp [addBits]
  | cons b bs ih => simp [addBits, ih]

private lemma addBits_nil_true_last :
    ∀ (l : List Bool), (l = [] ∨ l.getLast? = some true) →
      (addBits l [] true).getLast? = some true := by
  intro l
  induction l with
  | nil => intro _; simp [addBits]
  | cons b bs ih =>
    intro h
    cases bs with
    | nil =>
      rcases h with h | h
      · cases h
      · simp at h; subst h; simp [addBits]
    | cons b2 bs2 =>
      have hrest : (b2 :: bs2) = [] ∨ (b2 :: bs2).getLast? = some true := by
        rcases h with h | h
        · cases h
        · right; simpa using h
      cases b with
      | false =>
        simp only [addBits, Bool.false_xor, Bool.false_and, addBits_nil_false]
        rcases hrest with h0 | h1
        · cases h0
        · simpa using h1
      | true =>
        have hstep : addBits (true :: b2 :: bs2) [] true = false :: addBits (b2 :: bs2) [] true := by
          rw [addBits]; rfl
        rw [hstep]
        have hih := ih hrest
        have hne : addBits (b2 :: bs2) [] true ≠ [] := by
          intro heq; rw [heq] at hih; cases hih
        rw [List.getLast?_cons_of_ne_nil hne]; exact hih

private lemma addBits_encodeNat_inc (n : ℕ) :
    addBits (encodeNat n) [] true = encodeNat (n + 1) := by
  have hsf := stripFalse_reverse_eq_encodeNat (encodeNat n).reverse
  rw [List.reverse_reverse, toNat_encodeNat] at hsf
  have hlast_n : encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
    rcases stripFalse_head_or_nil (encodeNat n).reverse with h0 | h1
    · left; rw [← hsf, h0]; rfl
    · right; rw [← hsf, List.getLast?_reverse]; exact h1
  have hlast := addBits_nil_true_last (encodeNat n) hlast_n
  have heq := encodeNat_toNat_of_last_true (addBits (encodeNat n) [] true) (Or.inr hlast)
  have hval := (addBits_spec (encodeNat n) [] true).1
  simp only [toNat_encodeNat, toNat, Nat.add_zero, ↓reduceIte] at hval
  rw [hval] at heq
  exact heq.symm

private inductive PBK
  | inp | xStk | rStk | xCopy | rCopy | tmp | out
  deriving DecidableEq

private instance : Fintype PBK :=
  ⟨⟨([.inp, .xStk, .rStk, .xCopy, .rCopy, .tmp, .out] : List PBK), by decide⟩,
    fun k => by cases k <;> simp⟩

private inductive PBΛ
  | splitX | revX | splitR | revR | cmpLoop
  | ltEmitX | ltCopyR | ltRevR | ltEmitR2
  | geEmitR | geRevX | geInc | geEmitInc | geEmitX
  deriving DecidableEq

private instance : Fintype PBΛ :=
  ⟨⟨([.splitX, .revX, .splitR, .revR, .cmpLoop,
      .ltEmitX, .ltCopyR, .ltRevR, .ltEmitR2,
      .geEmitR, .geRevX, .geInc, .geEmitInc, .geEmitX] : List PBΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

private def mkPBStk (inp xStk rStk xCopy rCopy tmp out : List (Option Bool)) :
    PBK → List (Option Bool)
  | .inp => inp | .xStk => xStk | .rStk => rStk
  | .xCopy => xCopy | .rCopy => rCopy | .tmp => tmp | .out => out

private def pbFinTM : FinTM2 where
  K := PBK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := PBΛ
  main := .splitX
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitX =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .xCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitX))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revX))))
    | .revX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revX))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
    | .splitR =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
    | .revR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .cmpLoop))))
    | .cmpLoop =>
      .pop .xStk (fun st o => (o, st.2.1, st.2.2))
        (.pop .rStk (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitX)))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitR))))
            (.branch (fun st => st.1.isSome)
              (.push .xCopy (fun st => st.1.getD none)
                (.branch (fun st => st.2.1.isSome)
                  (.push .rCopy (fun st => st.2.1.getD none)
                    (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                      (.goto (fun _ => .cmpLoop))))
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .cmpLoop)))))
              (.branch (fun st => st.2.1.isSome)
                (.push .rCopy (fun st => st.2.1.getD none)
                  (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                    (.goto (fun _ => .cmpLoop))))
                (.load (fun st => (none, none, ((!optBit st.1 && (optBit st.2.1 || st.2.2)) || (optBit st.2.1 && st.2.2))))
                  (.goto (fun _ => .cmpLoop)))))))
    | .ltEmitX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitX))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltCopyR)))))
    | .ltCopyR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.push .tmp (fun st => st.1.getD none)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltCopyR)))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltRevR)))))
    | .ltRevR =>
      .pop .tmp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rCopy (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltRevR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR2))))
    | .ltEmitR2 =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .ltEmitR2))))
          .halt)
    | .geEmitR =>
      .pop .rCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitR))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geRevX)))))
    | .geRevX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geRevX))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => .geInc))))
    | .geInc =>
      .pop .xStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xCopy (fun st => st.1.getD none)
            (.push .tmp (fun st => some (xor (optBit st.1) st.2.2))
              (.load (fun st => (none, none, optBit st.1 && st.2.2)) (.goto (fun _ => .geInc)))))
          (.branch (fun st => st.2.2)
            (.push .tmp (fun _ => some true)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc))))
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc)))))
    | .geEmitInc =>
      .pop .tmp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitInc))))
          (.push .out (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitX)))))
    | .geEmitX =>
      .pop .xCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .geEmitX))))
          .halt)

private lemma pb_splitX (l : List Bool) (rest acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .splitX, (none, none, false), mkPBStk (l.map some ++ none :: rest) [] [] acc [] [] []⟩
      ⟨some .revX, (none, none, false), mkPBStk rest [] [] (l.reverse.map some ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .splitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : pbFinTM.step
        ⟨some .splitX, (none, none, false), mkPBStk ((b :: bs).map some ++ none :: rest) [] [] acc [] [] []⟩ =
        some ⟨some .splitX, (none, none, false), mkPBStk (bs.map some ++ none :: rest) [] [] (some b :: acc) [] [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .splitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

private lemma pb_revX (rest l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .revX, (none, none, false), mkPBStk rest acc [] l [] [] []⟩
      ⟨some .splitR, (none, none, false), mkPBStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .revX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .revX, (none, none, false), mkPBStk rest acc [] (x :: xs) [] [] []⟩ =
        some ⟨some .revX, (none, none, false), mkPBStk rest (x :: acc) [] xs [] [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .revX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_splitR (xStk l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .splitR, (none, none, false), mkPBStk l xStk [] [] acc [] []⟩
      ⟨some .revR, (none, none, false), mkPBStk [] xStk [] [] (l.reverse ++ acc) [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .splitR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .splitR, (none, none, false), mkPBStk (x :: xs) xStk [] [] acc [] []⟩ =
        some ⟨some .splitR, (none, none, false), mkPBStk xs xStk [] [] (x :: acc) [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .splitR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_revR (xStk l acc : List (Option Bool)) :
    Reach pbFinTM (l.length + 1)
      ⟨some .revR, (none, none, false), mkPBStk [] xStk acc [] l [] []⟩
      ⟨some .cmpLoop, (none, none, false), mkPBStk [] xStk (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .revR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .revR, (none, none, false), mkPBStk [] xStk acc [] (x :: xs) [] []⟩ =
        some ⟨some .revR, (none, none, false), mkPBStk [] xStk (x :: acc) [] xs [] []⟩ := by
      change some (TM2.stepAux (pbFinTM.m .revR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_cmpLoop (x r xAcc rAcc : List Bool) (br : Bool) :
    Reach pbFinTM (max x.length r.length + 1)
      ⟨some .cmpLoop, (none, none, br),
        mkPBStk [] (x.map some) (r.map some) (xAcc.map some) (rAcc.map some) [] []⟩
      ⟨some (if (subBits x r br).2 then .ltEmitX else .geEmitR), (none, none, false),
        mkPBStk [] [] [] ((x.reverse ++ xAcc).map some) ((r.reverse ++ rAcc).map some) [] []⟩ := by
  induction x generalizing r xAcc rAcc br with
  | nil =>
    induction r generalizing xAcc rAcc br with
    | nil =>
      apply reach_step
      cases br <;> {
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, subBits]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons rb rs ih =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] [] ((rb :: rs).map some) (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, rb || br),
            mkPBStk [] [] (rs.map some) (xAcc.map some) ((rb :: rAcc).map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases rb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih xAcc (rb :: rAcc) (rb || br))
  | cons xb xs ih =>
    cases r with
    | nil =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] ((xb :: xs).map some) [] (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, !xb && br),
            mkPBStk [] (xs.map some) [] ((xb :: xAcc).map some) (rAcc.map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases xb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih [] (xb :: xAcc) rAcc (!xb && br))
    | cons rb rs =>
      have hstep : pbFinTM.step
          ⟨some .cmpLoop, (none, none, br),
            mkPBStk [] ((xb :: xs).map some) ((rb :: rs).map some) (xAcc.map some) (rAcc.map some) [] []⟩ =
          some ⟨some .cmpLoop, (none, none, (!xb && (rb || br)) || (rb && br)),
            mkPBStk [] (xs.map some) (rs.map some) ((xb :: xAcc).map some) ((rb :: rAcc).map some) [] []⟩ := by
        change some (TM2.stepAux (pbFinTM.m .cmpLoop) _ _) = _
        cases xb <;> cases rb <;> cases br <;> {
          simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [subBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih rs (xb :: xAcc) (rb :: rAcc) ((!xb && (rb || br)) || (rb && br)))

private lemma pb_ltEmitX (xc rc acc : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] xc rc [] acc⟩
      ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] rc [] (none :: (xc.reverse ++ acc))⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltEmitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] (x :: xs) rc [] acc⟩ =
        some ⟨some .ltEmitX, (none, none, false), mkPBStk [] [] [] xs rc [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltEmitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_ltCopyR (rc tmpAcc outAcc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] rc tmpAcc outAcc⟩
      ⟨some .ltRevR, (none, none, false),
        mkPBStk [] [] [] [] [] (rc.reverse ++ tmpAcc) (none :: (rc.reverse ++ outAcc))⟩ := by
  induction rc generalizing tmpAcc outAcc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltCopyR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] (x :: xs) tmpAcc outAcc⟩ =
        some ⟨some .ltCopyR, (none, none, false), mkPBStk [] [] [] [] xs (x :: tmpAcc) (x :: outAcc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltCopyR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: tmpAcc) (x :: outAcc))

private lemma pb_ltRevR (tmp rcAcc out : List (Option Bool)) :
    Reach pbFinTM (tmp.length + 1)
      ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] rcAcc tmp out⟩
      ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] (tmp.reverse ++ rcAcc) [] out⟩ := by
  induction tmp generalizing rcAcc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltRevR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] rcAcc (x :: xs) out⟩ =
        some ⟨some .ltRevR, (none, none, false), mkPBStk [] [] [] [] (x :: rcAcc) xs out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltRevR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: rcAcc))

private lemma pb_ltEmitR2 (rc acc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] rc [] acc⟩
      ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (rc.reverse ++ acc)⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .ltEmitR2) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] (x :: xs) [] acc⟩ =
        some ⟨some .ltEmitR2, (none, none, false), mkPBStk [] [] [] [] xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .ltEmitR2) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_geEmitR (xc rc acc : List (Option Bool)) :
    Reach pbFinTM (rc.length + 1)
      ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc rc [] acc⟩
      ⟨some .geRevX, (none, none, false), mkPBStk [] [] [] xc [] [] (none :: (rc.reverse ++ acc))⟩ := by
  induction rc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitR) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc (x :: xs) [] acc⟩ =
        some ⟨some .geEmitR, (none, none, false), mkPBStk [] [] [] xc xs [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitR) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_geRevX (xc acc out : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .geRevX, (none, none, false), mkPBStk [] acc [] xc [] [] out⟩
      ⟨some .geInc, (none, none, true), mkPBStk [] (xc.reverse ++ acc) [] [] [] [] out⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geRevX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geRevX, (none, none, false), mkPBStk [] acc [] (x :: xs) [] [] out⟩ =
        some ⟨some .geRevX, (none, none, false), mkPBStk [] (x :: acc) [] xs [] [] out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geRevX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_geInc (x xAcc tmpAcc : List Bool) (cr : Bool) (out : List (Option Bool)) :
    Reach pbFinTM (x.length + 1)
      ⟨some .geInc, (none, none, cr), mkPBStk [] (x.map some) [] (xAcc.map some) [] (tmpAcc.map some) out⟩
      ⟨some .geEmitInc, (none, none, false),
        mkPBStk [] [] [] ((x.reverse ++ xAcc).map some) [] (((addBits x [] cr).reverse ++ tmpAcc).map some) out⟩ := by
  induction x generalizing xAcc tmpAcc cr with
  | nil =>
    apply reach_step
    cases cr <;> {
      change some (TM2.stepAux (pbFinTM.m .geInc) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, addBits]
      apply cfg_eq; intro k; cases k <;> rfl
    }
  | cons b bs ih =>
    have hstep : pbFinTM.step
        ⟨some .geInc, (none, none, cr), mkPBStk [] ((b :: bs).map some) [] (xAcc.map some) [] (tmpAcc.map some) out⟩ =
        some ⟨some .geInc, (none, none, b && cr),
          mkPBStk [] (bs.map some) [] ((b :: xAcc).map some) [] ((xor b cr :: tmpAcc).map some) out⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geInc) _ _) = _
      cases b <;> cases cr <;> {
        simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update, optBit]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (b :: xAcc) (xor b cr :: tmpAcc) (b && cr))

private lemma pb_geEmitInc (xc tmp acc : List (Option Bool)) :
    Reach pbFinTM (tmp.length + 1)
      ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] tmp acc⟩
      ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xc [] [] (none :: (tmp.reverse ++ acc))⟩ := by
  induction tmp generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitInc) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] (x :: xs) acc⟩ =
        some ⟨some .geEmitInc, (none, none, false), mkPBStk [] [] [] xc [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitInc) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pb_geEmitX (xc acc : List (Option Bool)) :
    Reach pbFinTM (xc.length + 1)
      ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xc [] [] acc⟩
      ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (xc.reverse ++ acc)⟩ := by
  induction xc generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (pbFinTM.m .geEmitX) _ _) = _
    simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : pbFinTM.step ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] (x :: xs) [] [] acc⟩ =
        some ⟨some .geEmitX, (none, none, false), mkPBStk [] [] [] xs [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux (pbFinTM.m .geEmitX) _ _) = _
      simp [pbFinTM, TM2.stepAux, mkPBStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private def pairBranchFn (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.1 < p.2 then (p.2, p.2, p.1) else (p.1, p.1 + 1, p.2)

private noncomputable def pairBranchTM : TM2ComputableInPolyTime ebPair ebTriple pairBranchFn where
  tm := pbFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X + Polynomial.C 25
  outputsFun p := by
    rcases p with ⟨x, r⟩
    unfold TM2OutputsInTime
    have hinit : initList pbFinTM ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitX, (none, none, false), mkPBStk (ebPair (x, r)) [] [] [] [] [] []⟩ :=
      (congrArg (initList pbFinTM) (List.map_id (ebPair (x, r)))).trans
        (by unfold initList; congr 1; funext j; cases j <;> rfl)
    have hhalt : haltList pbFinTM ((ebTriple (pairBranchFn (x, r))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkPBStk [] [] [] [] [] [] (ebTriple (pairBranchFn (x, r)))⟩ :=
      (congrArg (haltList pbFinTM) (List.map_id (ebTriple (pairBranchFn (x, r))))).trans
        (by unfold haltList; congr 1; funext j; cases j <;> rfl)
    change EvalsToInTime pbFinTM.step
      (initList pbFinTM ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList pbFinTM ((ebTriple (pairBranchFn (x, r))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    have hpair_in : ebPair (x, r) = (encodeNat x).map some ++ none :: (encodeNat r).map some := by
      simp [ebPair, ebNat]
    rw [hpair_in]
    have h1 := pb_splitX (encodeNat x) ((encodeNat r).map some) []
    simp only [List.append_nil] at h1
    have h2 := pb_revX ((encodeNat r).map some) ((encodeNat x).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := pb_splitR ((encodeNat x).map some) ((encodeNat r).map some) []
    simp only [List.append_nil] at h3
    have h4 := pb_revR ((encodeNat x).map some) ((encodeNat r).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h4
    have h5 := pb_cmpLoop (encodeNat x) (encodeNat r) [] [] false
    simp only [List.append_nil] at h5
    have hlen_inp : (ebPair (x, r)).length = (encodeNat x).length + 1 + (encodeNat r).length := by
      simp [ebPair, ebNat]; omega
    cases hbr : (subBits (encodeNat x) (encodeNat r) false).2 with
    | true =>
      have hlt : x < r := by
        simpa [toNat_encodeNat] using (subBits_borrow_iff (encodeNat x) (encodeNat r)).1 hbr
      rw [hbr] at h5
      simp only [↓reduceIte] at h5
      have h6 := pb_ltEmitX ((encodeNat x).reverse.map some) ((encodeNat r).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h6
      have h7 := pb_ltCopyR ((encodeNat r).reverse.map some) [] (none :: (encodeNat x).map some)
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := pb_ltRevR ((encodeNat r).map some) [] (none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some))
      simp only [List.append_nil, ← List.map_reverse] at h8
      have h9 := pb_ltEmitR2 ((encodeNat r).reverse.map some) (none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some))
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 h9)))))))
      have hout : (encodeNat r).map some ++ none :: ((encodeNat r).map some ++ none :: (encodeNat x).map some) =
          ebTriple (pairBranchFn (x, r)) := by
        simp [pairBranchFn, hlt, ebTriple, ebNat, List.append_assoc]
      rw [hout] at hall
      exact reach_to_inTime hall (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_append, List.length_cons, List.length_map, List.length_reverse]
        omega)
    | false =>
      have hge : ¬ (x < r) := by
        intro hlt
        have h1' := (subBits_borrow_iff (encodeNat x) (encodeNat r)).2 (by simpa [toNat_encodeNat] using hlt)
        rw [h1'] at hbr; cases hbr
      rw [hbr] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      have h6 := pb_geEmitR ((encodeNat x).reverse.map some) ((encodeNat r).reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h6
      have h7 := pb_geRevX ((encodeNat x).reverse.map some) [] (none :: (encodeNat r).map some)
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h7
      have h8 := pb_geInc (encodeNat x) [] [] true (none :: (encodeNat r).map some)
      simp only [List.append_nil, addBits_encodeNat_inc] at h8
      have h9 := pb_geEmitInc ((encodeNat x).reverse.map some) ((encodeNat (x + 1)).reverse.map some) (none :: (encodeNat r).map some)
      simp only [← List.map_reverse, List.reverse_reverse] at h9
      have h10 := pb_geEmitX ((encodeNat x).reverse.map some) (none :: ((encodeNat (x + 1)).map some ++ none :: (encodeNat r).map some))
      simp only [← List.map_reverse, List.reverse_reverse] at h10
      have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
        (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 (reach_trans h9 h10))))))))
      have hout : (encodeNat x).map some ++ none :: ((encodeNat (x + 1)).map some ++ none :: (encodeNat r).map some) =
          ebTriple (pairBranchFn (x, r)) := by
        simp [pairBranchFn, hge, ebTriple, ebNat, List.append_assoc]
      rw [hout] at hall
      have hinc_len : (encodeNat (x + 1)).length ≤ (encodeNat x).length + 1 := by
        rw [← addBits_encodeNat_inc]
        have := (addBits_spec (encodeNat x) [] true).2
        simp at this; omega
      exact reach_to_inTime hall (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          List.length_append, List.length_cons, List.length_map, List.length_reverse]
        omega)

/-! ## Section 8: Stage 5 (`mulAddTM`) -/

private inductive MAK
  | inp | aStk | bStk | accStk | bCopy | sumRev | out
  deriving DecidableEq

private instance : Fintype MAK :=
  ⟨⟨([.inp, .aStk, .bStk, .accStk, .bCopy, .sumRev, .out] : List MAK), by decide⟩,
    fun k => by cases k <;> simp⟩

private inductive MAΛ
  | splitA | revA | splitB | revB | splitC | revC
  | mulLoop | addLoop | revSum | revB2
  | drainB | outRev | outStrip | outEmit
  deriving DecidableEq

private instance : Fintype MAΛ :=
  ⟨⟨([.splitA, .revA, .splitB, .revB, .splitC, .revC,
      .mulLoop, .addLoop, .revSum, .revB2,
      .drainB, .outRev, .outStrip, .outEmit] : List MAΛ), by decide⟩,
    fun l => by cases l <;> simp⟩

private def mkMAStk (inp aStk bStk accStk bCopy sumRev out : List (Option Bool)) :
    MAK → List (Option Bool)
  | .inp => inp | .aStk => aStk | .bStk => bStk | .accStk => accStk
  | .bCopy => bCopy | .sumRev => sumRev | .out => out

private def maFinTM : FinTM2 where
  K := MAK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := MAΛ
  main := .splitA
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitA =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitA))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revA))))
    | .revA =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .aStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revA))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitB))))
    | .splitB =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitB))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB))))
    | .revB =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .bStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitC))))
    | .splitC =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitC))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revC))))
    | .revC =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .accStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revC))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop))))
    | .mulLoop =>
      .pop .aStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.branch (fun st => optBit st.1)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .addLoop)))
            (.push .bStk (fun _ => some false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainB))))
    | .addLoop =>
      .pop .accStk (fun st o => (o, st.2.1, st.2.2))
        (.pop .bStk (fun st o => (st.1, o, st.2.2))
          (.branch (fun st => st.1.isNone && st.2.1.isNone)
            (.branch (fun st => st.2.2)
              (.push .sumRev (fun _ => some true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
            (.branch (fun st => st.2.1.isSome)
              (.push .bCopy (fun st => st.2.1.getD none)
                (.push .sumRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                  (.load (fun st => (none, none, (optBit st.1 && optBit st.2.1) || (optBit st.1 && st.2.2) || (optBit st.2.1 && st.2.2)))
                    (.goto (fun _ => .addLoop)))))
              (.push .sumRev (fun st => some (xor (optBit st.1) (xor (optBit st.2.1) st.2.2)))
                (.load (fun st => (none, none, (optBit st.1 && optBit st.2.1) || (optBit st.1 && st.2.2) || (optBit st.2.1 && st.2.2)))
                  (.goto (fun _ => .addLoop)))))))
    | .revSum =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .accStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revSum))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB2))))
    | .revB2 =>
      .pop .bCopy (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .bStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revB2))))
          (.push .bStk (fun _ => some false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulLoop)))))
    | .drainB =>
      .pop .bStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .drainB)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRev))))
    | .outRev =>
      .pop .accStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .sumRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outRev))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outStrip))))
    | .outStrip =>
      .peek .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .sumRev (fun _ _ => (none, none, false)) (.goto (fun _ => .outStrip)))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmit))))
    | .outEmit =>
      .pop .sumRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .outEmit))))
          .halt)

private lemma ma_splitA (l : List Bool) (rest acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitA, (none, none, false), mkMAStk (l.map some ++ none :: rest) [] [] [] [] acc []⟩
      ⟨some .revA, (none, none, false), mkMAStk rest [] [] [] [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitA) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : maFinTM.step
        ⟨some .splitA, (none, none, false), mkMAStk ((b :: bs).map some ++ none :: rest) [] [] [] [] acc []⟩ =
        some ⟨some .splitA, (none, none, false), mkMAStk (bs.map some ++ none :: rest) [] [] [] [] (some b :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitA) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

private lemma ma_revA (rest l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revA, (none, none, false), mkMAStk rest acc [] [] [] l []⟩
      ⟨some .splitB, (none, none, false), mkMAStk rest (l.reverse ++ acc) [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revA) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revA, (none, none, false), mkMAStk rest acc [] [] [] (x :: xs) []⟩ =
        some ⟨some .revA, (none, none, false), mkMAStk rest (x :: acc) [] [] [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revA) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_splitB (aStk : List (Option Bool)) (l : List Bool) (rest acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitB, (none, none, false), mkMAStk (l.map some ++ none :: rest) aStk [] [] [] acc []⟩
      ⟨some .revB, (none, none, false), mkMAStk rest aStk [] [] [] (l.reverse.map some ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : maFinTM.step
        ⟨some .splitB, (none, none, false), mkMAStk ((b :: bs).map some ++ none :: rest) aStk [] [] [] acc []⟩ =
        some ⟨some .splitB, (none, none, false), mkMAStk (bs.map some ++ none :: rest) aStk [] [] [] (some b :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

private lemma ma_revB (rest aStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revB, (none, none, false), mkMAStk rest aStk acc [] [] l []⟩
      ⟨some .splitC, (none, none, false), mkMAStk rest aStk (l.reverse ++ acc) [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revB, (none, none, false), mkMAStk rest aStk acc [] [] (x :: xs) []⟩ =
        some ⟨some .revB, (none, none, false), mkMAStk rest aStk (x :: acc) [] [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_splitC (aStk bStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .splitC, (none, none, false), mkMAStk l aStk bStk [] [] acc []⟩
      ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk [] [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .splitC) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .splitC, (none, none, false), mkMAStk (x :: xs) aStk bStk [] [] acc []⟩ =
        some ⟨some .splitC, (none, none, false), mkMAStk xs aStk bStk [] [] (x :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .splitC) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_revC (aStk bStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk acc [] l []⟩
      ⟨some .mulLoop, (none, none, false), mkMAStk [] aStk bStk (l.reverse ++ acc) [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revC) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk acc [] (x :: xs) []⟩ =
        some ⟨some .revC, (none, none, false), mkMAStk [] aStk bStk (x :: acc) [] xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revC) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_addLoop (aStk : List (Option Bool)) (acc b bAcc sAcc : List Bool) (cr : Bool) :
    Reach maFinTM (max acc.length b.length + 1)
      ⟨some .addLoop, (none, none, cr),
        mkMAStk [] aStk (b.map some) (acc.map some) (bAcc.map some) (sAcc.map some) []⟩
      ⟨some .revSum, (none, none, false),
        mkMAStk [] aStk [] [] ((b.reverse ++ bAcc).map some) (((addBits acc b cr).reverse ++ sAcc).map some) []⟩ := by
  induction acc generalizing b bAcc sAcc cr with
  | nil =>
    induction b generalizing bAcc sAcc cr with
    | nil =>
      apply reach_step
      cases cr <;> {
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, addBits]
        apply cfg_eq; intro k; cases k <;> rfl
      }
    | cons yb ys ih =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk ((yb :: ys).map some) [] (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, yb && cr),
            mkMAStk [] aStk (ys.map some) [] ((yb :: bAcc).map some) ((xor yb cr :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases yb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (yb :: bAcc) (xor yb cr :: sAcc) (yb && cr))
  | cons xb xs ih =>
    cases b with
    | nil =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk [] ((xb :: xs).map some) (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, xb && cr),
            mkMAStk [] aStk [] (xs.map some) (bAcc.map some) ((xor xb cr :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases xb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih [] bAcc (xor xb cr :: sAcc) (xb && cr))
    | cons yb ys =>
      have hstep : maFinTM.step
          ⟨some .addLoop, (none, none, cr),
            mkMAStk [] aStk ((yb :: ys).map some) ((xb :: xs).map some) (bAcc.map some) (sAcc.map some) []⟩ =
          some ⟨some .addLoop, (none, none, (xb && yb) || (xb && cr) || (yb && cr)),
            mkMAStk [] aStk (ys.map some) (xs.map some) ((yb :: bAcc).map some)
              ((xor xb (xor yb cr) :: sAcc).map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .addLoop) _ _) = _
        cases xb <;> cases yb <;> cases cr <;> {
          simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      simpa [addBits, List.length_cons, Nat.succ_max_succ, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        reach_step_trans hstep (ih ys (yb :: bAcc) (xor xb (xor yb cr) :: sAcc) ((xb && yb) || (xb && cr) || (yb && cr)))

private lemma ma_revSum (aStk bCopy l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] acc bCopy l []⟩
      ⟨some .revB2, (none, none, false), mkMAStk [] aStk [] (l.reverse ++ acc) bCopy [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revSum) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] acc bCopy (x :: xs) []⟩ =
        some ⟨some .revSum, (none, none, false), mkMAStk [] aStk [] (x :: acc) bCopy xs []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revSum) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_revB2 (aStk accStk l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .revB2, (none, none, false), mkMAStk [] aStk acc accStk l [] []⟩
      ⟨some .mulLoop, (none, none, false), mkMAStk [] aStk (some false :: (l.reverse ++ acc)) accStk [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .revB2) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .revB2, (none, none, false), mkMAStk [] aStk acc accStk (x :: xs) [] []⟩ =
        some ⟨some .revB2, (none, none, false), mkMAStk [] aStk (x :: acc) accStk xs [] []⟩ := by
      change some (TM2.stepAux (maFinTM.m .revB2) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_mulLoop (a : List Bool) :
    ∀ (b acc : List Bool),
      let M := max acc.length (b.length + a.length) + a.length
      ∃ (b' acc' : List Bool) (t : ℕ),
        toNat acc' = toNat a * toNat b + toNat acc ∧
        b'.length = b.length + a.length ∧
        acc'.length ≤ M ∧
        t ≤ a.length * (3 * M + 10) + 1 ∧
        Reach maFinTM t
          ⟨some .mulLoop, (none, none, false), mkMAStk [] (a.map some) (b.map some) (acc.map some) [] [] []⟩
          ⟨some .drainB, (none, none, false), mkMAStk [] [] (b'.map some) (acc'.map some) [] [] []⟩ := by
  induction a with
  | nil =>
    intro b acc
    refine ⟨b, acc, 1, by simp [toNat], by simp, by omega, by simp, reach_step ?_⟩
    change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons ab as ih =>
    intro b acc
    set M := max acc.length (b.length + (ab :: as).length) + (ab :: as).length
    cases ab with
    | false =>
      have hstep : maFinTM.step
          ⟨some .mulLoop, (none, none, false), mkMAStk [] ((false :: as).map some) (b.map some) (acc.map some) [] [] []⟩ =
          some ⟨some .mulLoop, (none, none, false), mkMAStk [] (as.map some) ((false :: b).map some) (acc.map some) [] [] []⟩ := by
        change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
      obtain ⟨b', acc', t_rest, hval, hblen, hacclen, htle, hreach⟩ := ih (false :: b) acc
      have hM' : max acc.length ((false :: b).length + as.length) + as.length ≤ M := by
        simp only [M, List.length_cons]; omega
      have hval' : toNat acc' = toNat (false :: as) * toNat b + toNat acc := by
        rw [hval]; simp [toNat]; ring
      refine ⟨b', acc', 1 + t_rest, hval', by simp [hblen]; omega, le_trans hacclen hM', ?_, reach_step_trans hstep hreach⟩
      have hmono : as.length * (3 * (max acc.length ((false :: b).length + as.length) + as.length) + 10) ≤
          as.length * (3 * M + 10) := Nat.mul_le_mul_left _ (by omega)
      have hdist : (as.length + 1) * (3 * M + 10) = as.length * (3 * M + 10) + (3 * M + 10) := by ring
      simp only [List.length_cons]; omega
    | true =>
      have hstep : maFinTM.step
          ⟨some .mulLoop, (none, none, false), mkMAStk [] ((true :: as).map some) (b.map some) (acc.map some) [] [] []⟩ =
          some ⟨some .addLoop, (none, none, false), mkMAStk [] (as.map some) (b.map some) (acc.map some) [] [] []⟩ := by
        change some (TM2.stepAux (maFinTM.m .mulLoop) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk, Function.update, optBit]; apply cfg_eq; intro k; cases k <;> rfl
      have hadd := ma_addLoop (as.map some) acc b [] [] false
      simp only [List.append_nil] at hadd
      set acc1 := addBits acc b false
      have ⟨hacc1_val, hacc1_len⟩ := addBits_spec acc b false
      change acc1.length ≤ max acc.length b.length + 1 at hacc1_len
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hacc1_val
      have hrev1 := ma_revSum (as.map some) (b.reverse.map some) (acc1.reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrev1
      have hrev2 := ma_revB2 (as.map some) (acc1.map some) (b.reverse.map some) []
      simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at hrev2
      obtain ⟨b', acc', t_rest, hval, hblen, hacclen, htle, hreach⟩ := ih (false :: b) acc1
      have hM' : max acc1.length ((false :: b).length + as.length) + as.length ≤ M := by
        simp only [M, List.length_cons]; omega
      have hval' : toNat acc' = toNat (true :: as) * toNat b + toNat acc := by
        rw [hval, hacc1_val]; simp [toNat]; ring
      have hall := reach_step_trans hstep (reach_trans hadd (reach_trans hrev1 (reach_trans hrev2 hreach)))
      refine ⟨b', acc', _, hval', by simp [hblen]; omega, le_trans hacclen hM', ?_, hall⟩
      have hmono : as.length * (3 * (max acc1.length ((false :: b).length + as.length) + as.length) + 10) ≤
          as.length * (3 * M + 10) := Nat.mul_le_mul_left _ (by omega)
      have hdist : (as.length + 1) * (3 * M + 10) = as.length * (3 * M + 10) + (3 * M + 10) := by ring
      simp only [List.length_map, List.length_reverse, List.length_cons] at htle hmono ⊢
      have hb_le : b.length ≤ M := by simp only [M, List.length_cons]; omega
      have hacc_le : acc.length ≤ M := by simp only [M, List.length_cons]; omega
      have hacc1_le : acc1.length ≤ M := by simp only [M, List.length_cons]; omega
      omega

private lemma ma_drainB (b acc : List (Option Bool)) :
    Reach maFinTM (b.length + 1)
      ⟨some .drainB, (none, none, false), mkMAStk [] [] b acc [] [] []⟩
      ⟨some .outRev, (none, none, false), mkMAStk [] [] [] acc [] [] []⟩ := by
  induction b with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .drainB) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .drainB, (none, none, false), mkMAStk [] [] (x :: xs) acc [] [] []⟩ =
        some ⟨some .drainB, (none, none, false), mkMAStk [] [] xs acc [] [] []⟩ := by
      change some (TM2.stepAux (maFinTM.m .drainB) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma ma_outRev (l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .outRev, (none, none, false), mkMAStk [] [] [] l [] acc []⟩
      ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .outRev) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .outRev, (none, none, false), mkMAStk [] [] [] (x :: xs) [] acc []⟩ =
        some ⟨some .outRev, (none, none, false), mkMAStk [] [] [] xs [] (x :: acc) []⟩ := by
      change some (TM2.stepAux (maFinTM.m .outRev) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ma_outStrip (l : List Bool) :
    ∃ t ≤ l.length + 1,
      Reach maFinTM t
        ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (l.map some) []⟩
        ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] ((stripFalse l).map some) []⟩ := by
  induction l with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : maFinTM.step ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] ((false :: bs).map some) []⟩ =
          some ⟨some .outStrip, (none, none, false), mkMAStk [] [] [] [] [] (bs.map some) []⟩ := by
        change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
        simp [maFinTM, TM2.stepAux, mkMAStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux (maFinTM.m .outStrip) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma ma_outEmit (l acc : List (Option Bool)) :
    Reach maFinTM (l.length + 1)
      ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] l acc⟩
      ⟨none, (none, none, false), mkMAStk [] [] [] [] [] [] (l.reverse ++ acc)⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux (maFinTM.m .outEmit) _ _) = _
    simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : maFinTM.step ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] (x :: xs) acc⟩ =
        some ⟨some .outEmit, (none, none, false), mkMAStk [] [] [] [] [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux (maFinTM.m .outEmit) _ _) = _
      simp [maFinTM, TM2.stepAux, mkMAStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private def mulAddFn (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 + t.2.2

private noncomputable def mulAddTM : TM2ComputableInPolyTime ebTriple ebNat mulAddFn where
  tm := maFinTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 40
  outputsFun t := by
    rcases t with ⟨a, b, c⟩
    unfold TM2OutputsInTime
    have hinit : initList maFinTM ((ebTriple (a, b, c)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitA, (none, none, false), mkMAStk (ebTriple (a, b, c)) [] [] [] [] [] []⟩ :=
      (congrArg (initList maFinTM) (List.map_id (ebTriple (a, b, c)))).trans
        (by unfold initList; congr 1; funext j; cases j <;> rfl)
    have hhalt : haltList maFinTM ((ebNat (mulAddFn (a, b, c))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkMAStk [] [] [] [] [] [] (ebNat (mulAddFn (a, b, c)))⟩ :=
      (congrArg (haltList maFinTM) (List.map_id (ebNat (mulAddFn (a, b, c))))).trans
        (by unfold haltList; congr 1; funext j; cases j <;> rfl)
    change EvalsToInTime maFinTM.step
      (initList maFinTM ((ebTriple (a, b, c)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList maFinTM ((ebNat (mulAddFn (a, b, c))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have htr : ebTriple (a, b, c) =
        (encodeNat a).map some ++ none :: ((encodeNat b).map some ++ none :: (encodeNat c).map some) := by
      simp [ebTriple, ebNat, List.append_assoc]
    rw [htr]
    have h1 := ma_splitA (encodeNat a) ((encodeNat b).map some ++ none :: (encodeNat c).map some) []
    simp only [List.append_nil] at h1
    have h2 := ma_revA ((encodeNat b).map some ++ none :: (encodeNat c).map some) ((encodeNat a).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h2
    have h3 := ma_splitB ((encodeNat a).map some) (encodeNat b) ((encodeNat c).map some) []
    simp only [List.append_nil] at h3
    have h4 := ma_revB ((encodeNat c).map some) ((encodeNat a).map some) ((encodeNat b).reverse.map some) []
    simp only [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h4
    have h5 := ma_splitC ((encodeNat a).map some) ((encodeNat b).map some) ((encodeNat c).map some) []
    simp only [List.append_nil] at h5
    have h6 := ma_revC ((encodeNat a).map some) ((encodeNat b).map some) ((encodeNat c).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h6
    obtain ⟨b', acc', tmul, hval, hblen, hacclen, htmul, h7⟩ :=
      ma_mulLoop (encodeNat a) (encodeNat b) (encodeNat c)
    simp only [toNat_encodeNat] at hval
    have h8 := ma_drainB (b'.map some) (acc'.map some)
    have h9 := ma_outRev (acc'.map some) []
    simp only [List.append_nil, ← List.map_reverse] at h9
    obtain ⟨tstrip, htstrip, h10⟩ := ma_outStrip acc'.reverse
    have h11 := ma_outEmit ((stripFalse acc'.reverse).map some) []
    simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat, List.reverse_reverse, hval] at h11
    have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
      (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8
        (reach_trans h9 (reach_trans h10 h11)))))))))
    have hout : (encodeNat (a * b + c)).map some = ebNat (mulAddFn (a, b, c)) := rfl
    rw [hout] at hall
    refine ⟨_, ?_, hall⟩
    · 
      set L := (ebTriple (a, b, c)).length
      have hL : L = (encodeNat a).length + 1 + (encodeNat b).length + 1 + (encodeNat c).length := by
        simp [L, ebTriple, ebNat]; omega
      have hst_len : (stripFalse acc'.reverse).length ≤ acc'.length := by
        have := (eq_replicate_false_append_stripFalse acc'.reverse).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate, List.length_reverse] at hlen_eq
        omega
      set M := max (encodeNat c).length ((encodeNat b).length + (encodeNat a).length) + (encodeNat a).length
      have hM_le : M ≤ 2 * L := by omega
      have hquad : (encodeNat a).length * (3 * M + 10) ≤ 6 * L ^ 2 + 10 * L := by
        have ha : (encodeNat a).length ≤ L := by omega
        nlinarith
      simp only [List.length_map, List.length_reverse,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at htmul htstrip ⊢
      have hL_eq : ((encodeNat a).map some ++ none :: ((encodeNat b).map some ++ none :: (encodeNat c).map some)).length = L := by
        simp [L, ebTriple, ebNat]
      rw [hL_eq]
      nlinarith

/-! ## Section 9: Stage 3 (`parityExtractTM d`) -/

private def ebFlag {α : Type} (e : α → List (Option Bool)) (p : Bool × α) : List (Option Bool) :=
  some p.1 :: e p.2

private def parityStep (z : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (z.1 / 4, if z.1 / 2 % 2 = 1 then z.2.1 + z.1 % 2 else z.1 % 2,
    z.2.2.1 + z.1 / 2 % 2 * z.2.2.2, 2 * z.2.2.2)

private def popTwo : List Bool → Bool × Bool × List Bool
  | [] => (false, false, [])
  | [p] => (p, false, [])
  | p :: b :: rest => (p, b, rest)

private lemma popTwo_spec (r : List Bool) :
    let (p, b, rest) := popTwo r
    toNat rest = toNat r / 4 ∧
    (if p then 1 else 0) = toNat r % 2 ∧
    (if b then 1 else 0) = toNat r / 2 % 2 ∧
    rest.length ≤ r.length := by
  match r with
  | [] => simp [popTwo, toNat]
  | [p] => cases p <;> simp [popTwo, toNat]
  | p :: b :: rest =>
    cases p <;> cases b <;> simp [popTwo, toNat] <;> omega

private def parityRun : ℕ → List Bool → Bool → List Bool → Bool × List Bool
  | 0, _, cPar, wRev => (cPar, wRev)
  | n + 1, r, cPar, wRev =>
    let (p, b, rest) := popTwo r
    parityRun n rest (if b then xor cPar p else p) (b :: wRev)

private lemma parityRun_spec (n : ℕ) :
    ∀ (r : List Bool) (cPar : Bool) (wRev : List Bool) (c : ℕ),
      (if cPar then 1 else 0) = c % 2 →
      let res := parityRun n r cPar wRev
      let z := parityStep^[n] (toNat r, c, toNat wRev.reverse, 2 ^ wRev.length)
      (if res.1 then 1 else 0) = z.2.1 % 2 ∧
      toNat res.2.reverse = z.2.2.1 ∧
      2 ^ res.2.length = z.2.2.2 ∧
      res.2.length = wRev.length + n := by
  induction n with
  | zero =>
    intro r cPar wRev c hc
    exact ⟨hc, rfl, rfl, rfl⟩
  | succ n ih =>
    intro r cPar wRev c hc
    have hpop := popTwo_spec r
    rcases h : popTwo r with ⟨p, b, rest⟩
    rw [h] at hpop
    rcases hpop with ⟨hrest, hp, hb, _⟩
    dsimp only [parityRun]
    rw [h]
    rw [Function.iterate_succ_apply]
    dsimp only [parityStep]
    have hc' : (if (if b then xor cPar p else p) then 1 else 0) =
        (if toNat r / 2 % 2 = 1 then c + toNat r % 2 else toNat r % 2) % 2 := by
      rw [← hp, ← hb]
      cases b <;> cases cPar <;> cases p <;> simp at hc ⊢ <;> omega
    have hw' : toNat (b :: wRev).reverse =
        toNat wRev.reverse + toNat r / 2 % 2 * 2 ^ wRev.length := by
      rw [List.reverse_cons, toNat_append, List.length_reverse, ← hb]
      cases b <;> simp [toNat]
    have he' : 2 ^ (b :: wRev).length = 2 * 2 ^ wRev.length := by
      rw [List.length_cons, pow_succ']
    have hrec := ih rest (if b then xor cPar p else p) (b :: wRev)
      (if toNat r / 2 % 2 = 1 then c + toNat r % 2 else toNat r % 2) hc'
    rw [hrest, hw', he'] at hrec
    rcases hrec with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simp at h4; omega⟩

private inductive PExtK
  | inp | xRev | xTmp | rStk | uStk | uBuf | outRev | out
  deriving DecidableEq

private instance : Fintype PExtK :=
  ⟨⟨([.inp, .xRev, .xTmp, .rStk, .uStk, .uBuf, .outRev, .out] : List PExtK), by decide⟩,
    fun k => by cases k <;> simp⟩

private inductive PExtΛ (d : ℕ)
  | splitX | splitR | revR
  | mulOuter (m : Fin (d + 1))
  | mulCopy (i : Fin d)
  | mulRestore (i : Fin d)
  | mulMove (i : Fin d)
  | addD (m : Fin (d + 1))
  | stepLoop | drainR | stripOut | emitOut | emitX
  deriving DecidableEq

private def pextΛEquiv (d : ℕ) :
    PExtΛ d ≃
      (Fin 8 ⊕ Fin (d + 1) ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕ Fin (d + 1)) where
  toFun
    | .splitX => Sum.inl 0
    | .splitR => Sum.inl 1
    | .revR => Sum.inl 2
    | .stepLoop => Sum.inl 3
    | .drainR => Sum.inl 4
    | .stripOut => Sum.inl 5
    | .emitOut => Sum.inl 6
    | .emitX => Sum.inl 7
    | .mulOuter m => Sum.inr (Sum.inl m)
    | .mulCopy i => Sum.inr (Sum.inr (Sum.inl i))
    | .mulRestore i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .mulMove i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .addD m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr m))))
  invFun
    | Sum.inl 0 => .splitX
    | Sum.inl 1 => .splitR
    | Sum.inl 2 => .revR
    | Sum.inl 3 => .stepLoop
    | Sum.inl 4 => .drainR
    | Sum.inl 5 => .stripOut
    | Sum.inl 6 => .emitOut
    | Sum.inl 7 => .emitX
    | Sum.inr (Sum.inl m) => .mulOuter m
    | Sum.inr (Sum.inr (Sum.inl i)) => .mulCopy i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .mulRestore i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .mulMove i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr m)))) => .addD m
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | (m | (i | (i | (i | m))))
    · fin_cases a <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private instance instFintypePExtΛ (d : ℕ) : Fintype (PExtΛ d) :=
  Fintype.ofEquiv _ (pextΛEquiv d).symm

private def mkPExtStk (inp xRev xTmp rStk uStk uBuf outRev out : List (Option Bool)) :
    PExtK → List (Option Bool)
  | .inp => inp | .xRev => xRev | .xTmp => xTmp | .rStk => rStk
  | .uStk => uStk | .uBuf => uBuf | .outRev => outRev | .out => out

private def pextFinTM (d : ℕ) : FinTM2 where
  K := PExtK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Option Bool
  Λ := PExtΛ d
  main := .splitX
  ΛFin := inferInstance
  σ := Sqrtσ
  initialState := (none, none, false)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .splitX =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => match st.1 with | some (some _) => true | _ => false)
          (.push .xRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitX))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
    | .splitR =>
      .pop .inp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .outRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .splitR))))
          (.push .uStk (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR)))))
    | .revR =>
      .pop .outRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .rStk (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .revR))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulOuter ⟨d, Nat.lt_succ_self d⟩))))
    | .mulOuter m =>
      match h : m.val with
      | 0 => .goto (fun _ => .addD ⟨d, Nat.lt_succ_self d⟩)
      | i + 1 =>
        .pop .uStk (fun st o => (o, st.2.1, st.2.2))
          (.branch (fun st => st.1.isSome)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulCopy ⟨i, by omega⟩)))
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulMove ⟨i, by omega⟩))))
    | .mulCopy i =>
      .pop .xRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xTmp (fun st => st.1.getD none)
            (.push .uBuf (fun _ => none)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulCopy i)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulRestore i))))
    | .mulRestore i =>
      .pop .xTmp (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .xRev (fun st => st.1.getD none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulRestore i))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulOuter ⟨i.val + 1, by omega⟩))))
    | .mulMove i =>
      .pop .uBuf (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .uStk (fun _ => none)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulMove i))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => .mulOuter ⟨i.val, by omega⟩))))
    | .addD m =>
      match h : m.val with
      | 0 => .load (fun _ => (none, none, true)) (.goto (fun _ => .stepLoop))
      | i + 1 =>
        .push .uStk (fun _ => none)
          (.goto (fun _ => .addD ⟨i, by omega⟩))
    | .stepLoop =>
      .pop .uStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.pop .rStk (fun st o => (o, st.2.1, st.2.2))
            (.pop .rStk (fun st o => (st.1, o, st.2.2))
              (.push .outRev (fun st => some (optBit st.2.1))
                (.load (fun st => (none, none,
                  if optBit st.2.1 then xor st.2.2 (optBit st.1) else optBit st.1))
                  (.goto (fun _ => .stepLoop))))))
          (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .drainR))))
    | .drainR =>
      .pop .rStk (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .drainR)))
          (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .stripOut))))
    | .stripOut =>
      .peek .outRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1 == some (some false))
          (.pop .outRev (fun st _ => (none, none, st.2.2)) (.goto (fun _ => .stripOut)))
          (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .emitOut))))
    | .emitOut =>
      .pop .outRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .emitOut))))
          (.push .out (fun _ => none)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .emitX)))))
    | .emitX =>
      .pop .xRev (fun st o => (o, st.2.1, st.2.2))
        (.branch (fun st => st.1.isSome)
          (.push .out (fun st => st.1.getD none)
            (.load (fun st => (none, none, st.2.2)) (.goto (fun _ => .emitX))))
          (.push .out (fun st => some st.2.2)
            (.load (fun _ => (none, none, false)) .halt)))

private lemma pext_splitX (d : ℕ) (l : List Bool) (rest acc : List (Option Bool)) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some .splitX, (none, none, false), mkPExtStk (l.map some ++ none :: rest) acc [] [] [] [] [] []⟩
      ⟨some .splitR, (none, none, false), mkPExtStk rest (l.reverse.map some ++ acc) [] [] [] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .splitX) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    have hstep : (pextFinTM d).step
        ⟨some .splitX, (none, none, false), mkPExtStk ((b :: bs).map some ++ none :: rest) acc [] [] [] [] [] []⟩ =
        some ⟨some .splitX, (none, none, false), mkPExtStk (bs.map some ++ none :: rest) (some b :: acc) [] [] [] [] [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .splitX) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.map_append, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (some b :: acc))

private lemma pext_splitR (d : ℕ) (xRev l acc : List (Option Bool)) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some .splitR, (none, none, false), mkPExtStk l xRev [] [] [] [] acc []⟩
      ⟨some .revR, (none, none, false), mkPExtStk [] xRev [] [] [none] [] (l.reverse ++ acc) []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .splitR) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step ⟨some .splitR, (none, none, false), mkPExtStk (x :: xs) xRev [] [] [] [] acc []⟩ =
        some ⟨some .splitR, (none, none, false), mkPExtStk xs xRev [] [] [] [] (x :: acc) []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .splitR) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pext_revR (d : ℕ) (xRev l acc : List (Option Bool)) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some .revR, (none, none, false), mkPExtStk [] xRev [] acc [none] [] l []⟩
      ⟨some (.mulOuter ⟨d, Nat.lt_succ_self d⟩), (none, none, false),
        mkPExtStk [] xRev [] (l.reverse ++ acc) [none] [] [] []⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .revR) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step ⟨some .revR, (none, none, false), mkPExtStk [] xRev [] acc [none] [] (x :: xs) []⟩ =
        some ⟨some .revR, (none, none, false), mkPExtStk [] xRev [] (x :: acc) [none] [] xs []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .revR) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pext_mulCopy (d : ℕ) (i : Fin d) (l xTmp rStk uStk : List (Option Bool)) (b : ℕ) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some (.mulCopy i), (none, none, false), mkPExtStk [] l xTmp rStk uStk (List.replicate b none) [] []⟩
      ⟨some (.mulRestore i), (none, none, false),
        mkPExtStk [] [] (l.reverse ++ xTmp) rStk uStk (List.replicate (b + l.length) none) [] []⟩ := by
  induction l generalizing xTmp b with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m (.mulCopy i)) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step
        ⟨some (.mulCopy i), (none, none, false), mkPExtStk [] (x :: xs) xTmp rStk uStk (List.replicate b none) [] []⟩ =
        some ⟨some (.mulCopy i), (none, none, false),
          mkPExtStk [] xs (x :: xTmp) rStk uStk (List.replicate (b + 1) none) [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m (.mulCopy i)) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, List.replicate_succ]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (x :: xTmp) (b + 1))
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private lemma pext_mulRestore (d : ℕ) (i : Fin d) (l xRev rStk uStk uBuf : List (Option Bool)) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some (.mulRestore i), (none, none, false), mkPExtStk [] xRev l rStk uStk uBuf [] []⟩
      ⟨some (.mulOuter ⟨i.val + 1, by omega⟩), (none, none, false),
        mkPExtStk [] (l.reverse ++ xRev) [] rStk uStk uBuf [] []⟩ := by
  induction l generalizing xRev with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m (.mulRestore i)) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step
        ⟨some (.mulRestore i), (none, none, false), mkPExtStk [] xRev (x :: xs) rStk uStk uBuf [] []⟩ =
        some ⟨some (.mulRestore i), (none, none, false), mkPExtStk [] (x :: xRev) xs rStk uStk uBuf [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m (.mulRestore i)) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: xRev))

private lemma pext_mulMove (d : ℕ) (i : Fin d) (xRev rStk : List (Option Bool)) (a b : ℕ) :
    Reach (pextFinTM d) (a + 1)
      ⟨some (.mulMove i), (none, none, false),
        mkPExtStk [] xRev [] rStk (List.replicate b none) (List.replicate a none) [] []⟩
      ⟨some (.mulOuter ⟨i.val, by omega⟩), (none, none, false),
        mkPExtStk [] xRev [] rStk (List.replicate (b + a) none) [] [] []⟩ := by
  induction a generalizing b with
  | zero =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m (.mulMove i)) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | succ a ih =>
    have hstep : (pextFinTM d).step
        ⟨some (.mulMove i), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate b none) (List.replicate (a + 1) none) [] []⟩ =
        some ⟨some (.mulMove i), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate (b + 1) none) (List.replicate a none) [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m (.mulMove i)) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, List.replicate_succ]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (b + 1))
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private lemma pext_mulOne (d : ℕ) (i : Fin d) (xRev rStk : List (Option Bool)) (u b : ℕ) :
    Reach (pextFinTM d) (u * (2 * xRev.length + 3) + 1)
      ⟨some (.mulOuter ⟨i.val + 1, by omega⟩), (none, none, false),
        mkPExtStk [] xRev [] rStk (List.replicate u none) (List.replicate b none) [] []⟩
      ⟨some (.mulMove i), (none, none, false),
        mkPExtStk [] xRev [] rStk [] (List.replicate (b + u * xRev.length) none) [] []⟩ := by
  induction u generalizing b with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m (.mulOuter ⟨i.val + 1, by omega⟩)) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | succ u ih =>
    have hstep : (pextFinTM d).step
        ⟨some (.mulOuter ⟨i.val + 1, by omega⟩), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate (u + 1) none) (List.replicate b none) [] []⟩ =
        some ⟨some (.mulCopy i), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate u none) (List.replicate b none) [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m (.mulOuter ⟨i.val + 1, by omega⟩)) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, List.replicate_succ]; apply cfg_eq; intro k; cases k <;> rfl
    have h1 := pext_mulCopy d i xRev [] rStk (List.replicate u none) b
    simp only [List.append_nil] at h1
    have h2 := pext_mulRestore d i xRev.reverse [] rStk (List.replicate u none) (List.replicate (b + xRev.length) none)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
    have h3 := ih (b + xRev.length)
    have hall := reach_step_trans hstep (reach_trans h1 (reach_trans h2 h3))
    have hrep : b + xRev.length + u * xRev.length = b + (u + 1) * xRev.length := by ring
    rw [hrep] at hall
    exact reach_cast hall (by ring)

private lemma pext_mulAll (d : ℕ) (xRev rStk : List (Option Bool)) :
    ∀ (m : ℕ) (hm : m ≤ d) (u : ℕ),
      ∃ t ≤ m * ((u * (xRev.length + 1) ^ m) * (2 * xRev.length + 4) + 2) + 1,
        Reach (pextFinTM d) t
          ⟨some (.mulOuter ⟨m, by omega⟩), (none, none, false),
            mkPExtStk [] xRev [] rStk (List.replicate u none) [] [] []⟩
          ⟨some (.addD ⟨d, Nat.lt_succ_self d⟩), (none, none, false),
            mkPExtStk [] xRev [] rStk (List.replicate (u * xRev.length ^ m) none) [] [] []⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ u
    refine ⟨1, by simp, reach_step ?_⟩
    change some (TM2.stepAux ((pextFinTM d).m (.mulOuter ⟨0, Nat.zero_lt_succ d⟩)) _ _) = _
    simp [pextFinTM, TM2.stepAux]; apply cfg_eq; intro k; cases k <;> rfl
  | succ m ih =>
    intro hm u
    have h1 := pext_mulOne d ⟨m, by omega⟩ xRev rStk u 0
    simp only [Nat.zero_add] at h1
    have h2 := pext_mulMove d ⟨m, by omega⟩ xRev rStk (u * xRev.length) 0
    simp only [Nat.zero_add] at h2
    obtain ⟨t_rest, ht_rest, h3⟩ := ih (by omega) (u * xRev.length)
    have hall := reach_trans h1 (reach_trans h2 h3)
    have hpow : u * xRev.length * xRev.length ^ m = u * xRev.length ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [hpow] at hall
    refine ⟨_, ?_, hall⟩
    have hstep1 : u * (2 * xRev.length + 3) + 1 + (u * xRev.length + 1) ≤
        u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) + 2 := by
      have h1 : u * (3 * xRev.length + 3) ≤ u * (2 * xRev.length + 4) * (xRev.length + 1) := by
        have : 3 * xRev.length + 3 ≤ (2 * xRev.length + 4) * (xRev.length + 1) := by nlinarith
        nlinarith
      have hpow_ge : xRev.length + 1 ≤ (xRev.length + 1) ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
      have h2 : u * (2 * xRev.length + 4) * (xRev.length + 1) ≤
          u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) := by
        have := Nat.mul_le_mul_left (u * (2 * xRev.length + 4)) hpow_ge
        linarith
      linarith
    have hmono : u * xRev.length * (xRev.length + 1) ^ m ≤ u * (xRev.length + 1) ^ (m + 1) := by
      rw [pow_succ']
      have h1 : xRev.length * (xRev.length + 1) ^ m ≤ (xRev.length + 1) * (xRev.length + 1) ^ m :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.mul_le_mul_left u h1
      linarith
    have hstep2 : m * (u * xRev.length * (xRev.length + 1) ^ m * (2 * xRev.length + 4) + 2) ≤
        m * (u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) + 2) := by
      apply Nat.mul_le_mul_left
      nlinarith
    have hdist : (m + 1) * (u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) + 2) =
        m * (u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) + 2) +
          (u * (xRev.length + 1) ^ (m + 1) * (2 * xRev.length + 4) + 2) := by ring
    linarith

private lemma pext_addD (d : ℕ) (xRev rStk : List (Option Bool)) :
    ∀ (m : ℕ) (hm : m ≤ d) (u : ℕ),
      Reach (pextFinTM d) (m + 1)
        ⟨some (.addD ⟨m, by omega⟩), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate u none) [] [] []⟩
        ⟨some .stepLoop, (none, none, true),
          mkPExtStk [] xRev [] rStk (List.replicate (u + m) none) [] [] []⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ u
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m (.addD ⟨0, Nat.zero_lt_succ d⟩)) _ _) = _
    simp [pextFinTM, TM2.stepAux]; apply cfg_eq; intro k; cases k <;> rfl
  | succ m ih =>
    intro hm u
    have hstep : (pextFinTM d).step
        ⟨some (.addD ⟨m + 1, by omega⟩), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate u none) [] [] []⟩ =
        some ⟨some (.addD ⟨m, by omega⟩), (none, none, false),
          mkPExtStk [] xRev [] rStk (List.replicate (u + 1) none) [] [] []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m (.addD ⟨m + 1, by omega⟩)) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, List.replicate_succ]; apply cfg_eq; intro k; cases k <;> rfl
    have h := reach_step_trans hstep (ih (by omega) (u + 1))
    have hadd : u + 1 + m = u + (m + 1) := by omega
    rw [hadd] at h
    exact reach_cast h (by omega)

private lemma pext_stepLoop (d : ℕ) (xRev : List (Option Bool)) :
    ∀ (s : ℕ) (r : List Bool) (cPar : Bool) (wRev : List Bool),
      ∃ r' : List Bool,
        r'.length ≤ r.length ∧
        Reach (pextFinTM d) (s + 1)
          ⟨some .stepLoop, (none, none, cPar),
            mkPExtStk [] xRev [] (r.map some) (List.replicate s none) [] (wRev.map some) []⟩
          ⟨some .drainR, (none, none, (parityRun s r cPar wRev).1),
            mkPExtStk [] xRev [] (r'.map some) [] [] ((parityRun s r cPar wRev).2.map some) []⟩ := by
  intro s
  induction s with
  | zero =>
    intro r cPar wRev
    refine ⟨r, le_rfl, reach_step ?_⟩
    change some (TM2.stepAux ((pextFinTM d).m .stepLoop) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, parityRun]
    apply cfg_eq; intro k; cases k <;> rfl
  | succ s ih =>
    intro r cPar wRev
    match r with
    | [] =>
      have hstep : (pextFinTM d).step
          ⟨some .stepLoop, (none, none, cPar),
            mkPExtStk [] xRev [] [] (List.replicate (s + 1) none) [] (wRev.map some) []⟩ =
          some ⟨some .stepLoop, (none, none, false),
            mkPExtStk [] xRev [] [] (List.replicate s none) [] ((false :: wRev).map some) []⟩ := by
        change some (TM2.stepAux ((pextFinTM d).m .stepLoop) _ _) = _
        simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, optBit, List.replicate_succ]
        apply cfg_eq; intro k; cases k <;> rfl
      obtain ⟨r', hr', hreach⟩ := ih [] false (false :: wRev)
      refine ⟨r', hr', reach_cast (reach_step_trans hstep hreach) (by omega)⟩
    | [p] =>
      have hstep : (pextFinTM d).step
          ⟨some .stepLoop, (none, none, cPar),
            mkPExtStk [] xRev [] ([p].map some) (List.replicate (s + 1) none) [] (wRev.map some) []⟩ =
          some ⟨some .stepLoop, (none, none, p),
            mkPExtStk [] xRev [] [] (List.replicate s none) [] ((false :: wRev).map some) []⟩ := by
        change some (TM2.stepAux ((pextFinTM d).m .stepLoop) _ _) = _
        cases p <;> {
          simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, optBit, List.replicate_succ]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      obtain ⟨r', hr', hreach⟩ := ih [] p (false :: wRev)
      refine ⟨r', by simp only [List.length_nil, List.length_cons] at hr' ⊢; omega,
        reach_cast (reach_step_trans hstep hreach) (by omega)⟩
    | p :: b :: rest =>
      have hstep : (pextFinTM d).step
          ⟨some .stepLoop, (none, none, cPar),
            mkPExtStk [] xRev [] ((p :: b :: rest).map some) (List.replicate (s + 1) none) [] (wRev.map some) []⟩ =
          some ⟨some .stepLoop, (none, none, if b then xor cPar p else p),
            mkPExtStk [] xRev [] (rest.map some) (List.replicate s none) [] ((b :: wRev).map some) []⟩ := by
        change some (TM2.stepAux ((pextFinTM d).m .stepLoop) _ _) = _
        cases p <;> cases b <;> cases cPar <;> {
          simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update, optBit, List.replicate_succ]
          apply cfg_eq; intro k; cases k <;> rfl
        }
      obtain ⟨r', hr', hreach⟩ := ih rest (if b then xor cPar p else p) (b :: wRev)
      refine ⟨r', by simp; omega, reach_cast (reach_step_trans hstep hreach) (by omega)⟩

private lemma pext_drainR (d : ℕ) (xRev r outRev : List (Option Bool)) (cPar : Bool) :
    Reach (pextFinTM d) (r.length + 1)
      ⟨some .drainR, (none, none, cPar), mkPExtStk [] xRev [] r [] [] outRev []⟩
      ⟨some .stripOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] outRev []⟩ := by
  induction r with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .drainR) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step
        ⟨some .drainR, (none, none, cPar), mkPExtStk [] xRev [] (x :: xs) [] [] outRev []⟩ =
        some ⟨some .drainR, (none, none, cPar), mkPExtStk [] xRev [] xs [] [] outRev []⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .drainR) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep ih

private lemma pext_stripOut (d : ℕ) (xRev : List (Option Bool)) (l : List Bool) (cPar : Bool) :
    ∃ t ≤ l.length + 1,
      Reach (pextFinTM d) t
        ⟨some .stripOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] (l.map some) []⟩
        ⟨some .emitOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] ((stripFalse l).map some) []⟩ := by
  induction l with
  | nil =>
    refine ⟨1, by omega, reach_step ?_⟩
    change some (TM2.stepAux ((pextFinTM d).m .stripOut) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hstep : (pextFinTM d).step
          ⟨some .stripOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] ((false :: bs).map some) []⟩ =
          some ⟨some .stripOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] (bs.map some) []⟩ := by
        change some (TM2.stepAux ((pextFinTM d).m .stripOut) _ _) = _
        simp [pextFinTM, TM2.stepAux, mkPExtStk]; apply cfg_eq; intro k; cases k <;> rfl
      rcases ih with ⟨t, ht, hr⟩
      exact ⟨1 + t, by simp; omega, reach_step_trans hstep hr⟩
    | true =>
      refine ⟨1, by simp, reach_step ?_⟩
      change some (TM2.stepAux ((pextFinTM d).m .stripOut) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, stripFalse]; apply cfg_eq; intro k; cases k <;> rfl

private lemma pext_emitOut (d : ℕ) (xRev l acc : List (Option Bool)) (cPar : Bool) :
    Reach (pextFinTM d) (l.length + 1)
      ⟨some .emitOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] l acc⟩
      ⟨some .emitX, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] [] (none :: (l.reverse ++ acc))⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .emitOut) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step
        ⟨some .emitOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] (x :: xs) acc⟩ =
        some ⟨some .emitOut, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] xs (x :: acc)⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .emitOut) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma pext_emitX (d : ℕ) (xRev acc : List (Option Bool)) (cPar : Bool) :
    Reach (pextFinTM d) (xRev.length + 1)
      ⟨some .emitX, (none, none, cPar), mkPExtStk [] xRev [] [] [] [] [] acc⟩
      ⟨none, (none, none, false), mkPExtStk [] [] [] [] [] [] [] (some cPar :: (xRev.reverse ++ acc))⟩ := by
  induction xRev generalizing acc with
  | nil =>
    apply reach_step
    change some (TM2.stepAux ((pextFinTM d).m .emitX) _ _) = _
    simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
  | cons x xs ih =>
    have hstep : (pextFinTM d).step
        ⟨some .emitX, (none, none, cPar), mkPExtStk [] (x :: xs) [] [] [] [] [] acc⟩ =
        some ⟨some .emitX, (none, none, cPar), mkPExtStk [] xs [] [] [] [] [] (x :: acc)⟩ := by
      change some (TM2.stepAux ((pextFinTM d).m .emitX) _ _) = _
      simp [pextFinTM, TM2.stepAux, mkPExtStk, Function.update]; apply cfg_eq; intro k; cases k <;> rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private def parityExtractFn (d : ℕ) (p : ℕ × ℕ) : Bool × (ℕ × ℕ) :=
  let res := parityRun ((encodeNat p.1).length ^ d + d) (encodeNat p.2) true []
  (res.1, (p.1, toNat res.2.reverse))

private noncomputable def parityExtractTM (d : ℕ) :
    TM2ComputableInPolyTime ebPair (ebFlag ebPair) (parityExtractFn d) where
  tm := pextFinTM d
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time :=
    Polynomial.C (d + 1) * (Polynomial.X + Polynomial.C 1) ^ d * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ d +
      Polynomial.C 6 * Polynomial.X + Polynomial.C (8 * d + 20)
  outputsFun p := by
    rcases p with ⟨x, r⟩
    unfold TM2OutputsInTime
    have hinit : initList (pextFinTM d) ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .splitX, (none, none, false), mkPExtStk (ebPair (x, r)) [] [] [] [] [] [] []⟩ :=
      (congrArg (initList (pextFinTM d)) (List.map_id (ebPair (x, r)))).trans
        (by unfold initList; congr 1; funext j; cases j <;> rfl)
    have hhalt : haltList (pextFinTM d)
        ((ebFlag ebPair (parityExtractFn d (x, r))).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (none, none, false), mkPExtStk [] [] [] [] [] [] [] (ebFlag ebPair (parityExtractFn d (x, r)))⟩ :=
      (congrArg (haltList (pextFinTM d)) (List.map_id (ebFlag ebPair (parityExtractFn d (x, r))))).trans
        (by unfold haltList; congr 1; funext j; cases j <;> rfl)
    change EvalsToInTime (pextFinTM d).step
      (initList (pextFinTM d) ((ebPair (x, r)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList (pextFinTM d)
        ((ebFlag ebPair (parityExtractFn d (x, r))).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    apply reach_exists_to_inTime
    have hpair_in : ebPair (x, r) = (encodeNat x).map some ++ none :: (encodeNat r).map some := by
      simp [ebPair, ebNat]
    rw [hpair_in]
    set xRev := (encodeNat x).reverse.map some
    set N := (encodeNat x).length ^ d + d
    have h1 := pext_splitX d (encodeNat x) ((encodeNat r).map some) []
    simp only [List.append_nil] at h1
    have h2 := pext_splitR d xRev ((encodeNat r).map some) []
    simp only [List.append_nil] at h2
    have h3 := pext_revR d xRev ((encodeNat r).map some).reverse []
    simp only [List.append_nil, List.reverse_reverse] at h3
    obtain ⟨tmul, htmul, h4⟩ := pext_mulAll d xRev ((encodeNat r).map some) d le_rfl 1
    have hxrev_len : xRev.length = (encodeNat x).length := by simp [xRev]
    simp only [Nat.one_mul, hxrev_len] at htmul h4
    have h5 := pext_addD d xRev ((encodeNat r).map some) d le_rfl ((encodeNat x).length ^ d)
    obtain ⟨r', hr'len, h6⟩ := pext_stepLoop d xRev N (encodeNat r) true []
    set res := parityRun N (encodeNat r) true []
    have hres_len : res.2.length = N := by
      have hsp := parityRun_spec N (encodeNat r) true [] 1 (by simp)
      simpa [res] using hsp.2.2.2
    have h7 := pext_drainR d xRev (r'.map some) (res.2.map some) res.1
    obtain ⟨tstrip, htstrip, h8⟩ := pext_stripOut d xRev res.2 res.1
    have h9 := pext_emitOut d xRev ((stripFalse res.2).map some) [] res.1
    simp only [List.append_nil, ← List.map_reverse, stripFalse_reverse_eq_encodeNat] at h9
    have h10 := pext_emitX d xRev (none :: (encodeNat (toNat res.2.reverse)).map some) res.1
    have hxrev_rev : xRev.reverse = (encodeNat x).map some := by
      simp [xRev, ← List.map_reverse]
    rw [hxrev_rev] at h10
    have hall := reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4
      (reach_trans h5 (reach_trans h6 (reach_trans h7 (reach_trans h8 (reach_trans h9 h10))))))))
    have hout : some res.1 :: ((encodeNat x).map some ++ none :: (encodeNat (toNat res.2.reverse)).map some) =
        ebFlag ebPair (parityExtractFn d (x, r)) := by
      simp [ebFlag, ebPair, ebNat, parityExtractFn, res, N]
    rw [hout] at hall
    refine ⟨_, ?_, hall⟩
    · set L := (ebPair (x, r)).length
      have hL : L = (encodeNat x).length + 1 + (encodeNat r).length := by
        simp [L, ebPair, ebNat]; omega
      have hst_len : (stripFalse res.2).length ≤ res.2.length := by
        have := (eq_replicate_false_append_stripFalse res.2).choose_spec
        have hlen_eq := congrArg List.length this
        simp only [List.length_append, List.length_replicate] at hlen_eq
        omega
      have hpow_le : (encodeNat x).length ^ d ≤ (L + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hpow1_le : ((encodeNat x).length + 1) ^ d ≤ (L + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hmul_bd : d * (((encodeNat x).length + 1) ^ d * (2 * (encodeNat x).length + 4) + 2) + 1 ≤
          (d + 1) * (L + 1) ^ d * (2 * L + 4) + 2 * d + 1 := by
        have hinner : ((encodeNat x).length + 1) ^ d * (2 * (encodeNat x).length + 4) ≤
            (L + 1) ^ d * (2 * L + 4) :=
          Nat.mul_le_mul hpow1_le (by omega)
        have h1' : d * (((encodeNat x).length + 1) ^ d * (2 * (encodeNat x).length + 4) + 2) ≤
            d * ((L + 1) ^ d * (2 * L + 4) + 2) := Nat.mul_le_mul_left d (by omega)
        have h2' : d * ((L + 1) ^ d * (2 * L + 4) + 2) =
            d * ((L + 1) ^ d * (2 * L + 4)) + 2 * d := by ring
        have h3' : d * ((L + 1) ^ d * (2 * L + 4)) ≤ (d + 1) * (L + 1) ^ d * (2 * L + 4) := by
          have : (d + 1) * (L + 1) ^ d * (2 * L + 4) =
              d * ((L + 1) ^ d * (2 * L + 4)) + (L + 1) ^ d * (2 * L + 4) := by ring
          omega
        omega
      have hN_le : N ≤ (L + 1) ^ d + d := by omega
      simp only [List.length_map, List.length_reverse,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at htmul htstrip ⊢
      have hL_eq : ((encodeNat x).map some ++ none :: (encodeNat r).map some).length = L := by
        simp [L, ebPair, ebNat]
      rw [hL_eq]
      omega

/-! ## Section 10: Flag-carrying wrappers (`passHeadTM` and `xorWithTM`) -/

section PassHead

variable {α β : Type} {ea : α → List (Option Bool)} {eb : β → List (Option Bool)} {A : α → β}

private inductive PHK (K : Type)
  | inp | tmp | out | inner (k : K)
  deriving DecidableEq

private def phKEquiv (K : Type) : PHK K ≃ (Fin 3 ⊕ K) where
  toFun
    | .inp => Sum.inl 0
    | .tmp => Sum.inl 1
    | .out => Sum.inl 2
    | .inner k => Sum.inr k
  invFun
    | Sum.inl 0 => .inp
    | Sum.inl 1 => .tmp
    | Sum.inl 2 => .out
    | Sum.inr k => .inner k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | k
    · fin_cases a <;> rfl
    · rfl

private instance instFintypePHK (K : Type) [Fintype K] : Fintype (PHK K) :=
  Fintype.ofEquiv _ (phKEquiv K).symm

private inductive PHΛ (Λ : Type)
  | popFlag | in1 | in2 | run (l : Λ) | out1 | out2
  deriving DecidableEq

private def phΛEquiv (Λ : Type) : PHΛ Λ ≃ (Fin 5 ⊕ Λ) where
  toFun
    | .popFlag => Sum.inl 0
    | .in1 => Sum.inl 1
    | .in2 => Sum.inl 2
    | .out1 => Sum.inl 3
    | .out2 => Sum.inl 4
    | .run l => Sum.inr l
  invFun
    | Sum.inl 0 => .popFlag
    | Sum.inl 1 => .in1
    | Sum.inl 2 => .in2
    | Sum.inl 3 => .out1
    | Sum.inl 4 => .out2
    | Sum.inr l => .run l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | l
    · fin_cases a <;> rfl
    · rfl

private instance instFintypePHΛ (Λ : Type) [Fintype Λ] : Fintype (PHΛ Λ) :=
  Fintype.ofEquiv _ (phΛEquiv Λ).symm

private abbrev phΓ (M : TM2ComputableInPolyTime ea eb A) : PHK M.tm.K → Type
  | .inp => Option Bool
  | .tmp => Option Bool
  | .out => Option Bool
  | .inner k => M.tm.Γ k

private abbrev PHσ (M : TM2ComputableInPolyTime ea eb A) :=
  M.tm.σ × Bool × Option (Option Bool)

private def liftPHStmt (M : TM2ComputableInPolyTime ea eb A) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (phΓ M) (PHΛ M.tm.Λ) (PHσ M)
  | .push k f q => .push (.inner k) (fun s => f s.1) (liftPHStmt M q)
  | .peek k f q => .peek (.inner k) (fun s o => (f s.1 o, s.2)) (liftPHStmt M q)
  | .pop k f q => .pop (.inner k) (fun s o => (f s.1 o, s.2)) (liftPHStmt M q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftPHStmt M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftPHStmt M q₁) (liftPHStmt M q₂)
  | .goto f => .goto (fun s => .run (f s.1))
  | .halt => .goto (fun _ => .out1)

private def phTM (M : TM2ComputableInPolyTime ea eb A) : FinTM2 where
  K := PHK M.tm.K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := phΓ M
  Λ := PHΛ M.tm.Λ
  main := .popFlag
  ΛFin := inferInstance
  σ := PHσ M
  initialState := (M.tm.initialState, false, none)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .popFlag =>
      .pop .inp (fun s o => (s.1, optBit o, none))
        (.goto (fun _ => .in1))
    | .in1 =>
      .pop .inp (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push .tmp (fun s => s.2.2.getD none)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .in1))))
          (.goto (fun _ => .in2)))
    | .in2 =>
      .pop .tmp (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inner M.tm.k₀) (fun s => M.inputAlphabet.symm (s.2.2.getD none))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .in2))))
          (.goto (fun _ => .run M.tm.main)))
    | .run l => liftPHStmt M (M.tm.m l)
    | .out1 =>
      .pop (.inner M.tm.k₁) (fun s o => (s.1, s.2.1, o.map M.outputAlphabet))
        (.branch (fun s => s.2.2.isSome)
          (.push .tmp (fun s => s.2.2.getD none)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .out1))))
          (.goto (fun _ => .out2)))
    | .out2 =>
      .pop .tmp (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push .out (fun s => s.2.2.getD none)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .out2))))
          (.push .out (fun s => some s.2.1)
            (.load (fun _ => (M.tm.initialState, false, none)) .halt)))

private def mkPHStk (M : TM2ComputableInPolyTime ea eb A)
    (inp tmp out : List (Option Bool)) (S : ∀ k, List (M.tm.Γ k)) :
    ∀ k : PHK M.tm.K, List (phΓ M k)
  | .inp => inp
  | .tmp => tmp
  | .out => out
  | .inner k => S k

private lemma mkPHStk_update_inner (M : TM2ComputableInPolyTime ea eb A)
    [d : DecidableEq (PHK M.tm.K)]
    (inp tmp out : List (Option Bool)) (S : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (val : List (phΓ M (.inner k))) :
    @update (PHK M.tm.K) (fun j => List (phΓ M j)) d
        (mkPHStk M inp tmp out S) (.inner k) val =
      mkPHStk M inp tmp out (update S k val) := by
  funext j
  cases j with
  | inp => simp [Function.update, mkPHStk]
  | tmp => simp [Function.update, mkPHStk]
  | out => simp [Function.update, mkPHStk]
  | inner j =>
    by_cases h : j = k
    · subst h; simp [Function.update, mkPHStk]
    · simp [Function.update, mkPHStk, h]

private lemma mkPHStk_update_inp (M : TM2ComputableInPolyTime ea eb A)
    [d : DecidableEq (PHK M.tm.K)]
    (inp tmp out : List (Option Bool)) (S : ∀ k, List (M.tm.Γ k))
    (val : List (Option Bool)) :
    @update (PHK M.tm.K) (fun j => List (phΓ M j)) d
        (mkPHStk M inp tmp out S) .inp val =
      mkPHStk M val tmp out S := by
  funext j; cases j <;> simp [Function.update, mkPHStk]

private lemma mkPHStk_update_tmp (M : TM2ComputableInPolyTime ea eb A)
    [d : DecidableEq (PHK M.tm.K)]
    (inp tmp out : List (Option Bool)) (S : ∀ k, List (M.tm.Γ k))
    (val : List (Option Bool)) :
    @update (PHK M.tm.K) (fun j => List (phΓ M j)) d
        (mkPHStk M inp tmp out S) .tmp val =
      mkPHStk M inp val out S := by
  funext j; cases j <;> simp [Function.update, mkPHStk]

private lemma mkPHStk_update_out (M : TM2ComputableInPolyTime ea eb A)
    [d : DecidableEq (PHK M.tm.K)]
    (inp tmp out : List (Option Bool)) (S : ∀ k, List (M.tm.Γ k))
    (val : List (Option Bool)) :
    @update (PHK M.tm.K) (fun j => List (phΓ M j)) d
        (mkPHStk M inp tmp out S) .out val =
      mkPHStk M inp tmp val S := by
  funext j; cases j <;> simp [Function.update, mkPHStk]

private def liftPHCfg (M : TM2ComputableInPolyTime ea eb A) (flag : Bool) (c : M.tm.Cfg) :
    (phTM M).Cfg where
  l := match c.l with
       | some l => some (.run l)
       | none => some .out1
  var := (c.var, flag, none)
  stk := mkPHStk M [] [] [] c.stk

private lemma stepAux_liftPHStmt (M : TM2ComputableInPolyTime ea eb A)
    [d : DecidableEq (PHK M.tm.K)] (flag : Bool)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    @TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) d
        (liftPHStmt M q) (v, flag, none) (mkPHStk M [] [] [] S) =
      liftPHCfg M flag (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftPHStmt, TM2.stepAux, mkPHStk]
    rw [mkPHStk_update_inner (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftPHStmt, TM2.stepAux, mkPHStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftPHStmt, TM2.stepAux, mkPHStk]
    rw [mkPHStk_update_inner (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftPHStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftPHStmt, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f => rfl
  | halt => rfl

private lemma ph_run_iter (M : TM2ComputableInPolyTime ea eb A) (flag : Bool)
    (t : ℕ) (c c' : M.tm.Cfg)
    (h : (flip bind M.tm.step)^[t] (some c) = some c') :
    Reach (phTM M) t (liftPHCfg M flag c) (liftPHCfg M flag c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; exact reach_refl _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M.tm.step)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h; cases h
    | some lbl =>
      have h1 : flip bind M.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M.tm.m lbl) v S) := rfl
      have h2 : (phTM M).step (liftPHCfg M flag ⟨some lbl, v, S⟩) =
          some (liftPHCfg M flag (TM2.stepAux (M.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftPHStmt M (d := (phTM M).kDecidableEq) flag (M.tm.m lbl) v S)
      rw [h1] at h
      exact reach_cast (reach_step_trans h2 (ih (TM2.stepAux (M.tm.m lbl) v S) h)) (by omega)

private lemma ph_in1 (M : TM2ComputableInPolyTime ea eb A) (flag : Bool)
    (l acc : List (Option Bool)) :
    Reach (phTM M) (l.length + 1)
      ⟨some .in1, (M.tm.initialState, flag, none), mkPHStk M l acc [] (fun _ => [])⟩
      ⟨some .in2, (M.tm.initialState, flag, none), mkPHStk M [] (l.reverse ++ acc) [] (fun _ => [])⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
      ((phTM M).m .in1) _ _) = _
    dsimp only [phTM, TM2.stepAux, mkPHStk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    rw [mkPHStk_update_inp (d := (phTM M).kDecidableEq)]
    rfl
  | cons x xs ih =>
    have hstep : (phTM M).step
        ⟨some .in1, (M.tm.initialState, flag, none), mkPHStk M (x :: xs) acc [] (fun _ => [])⟩ =
        some ⟨some .in1, (M.tm.initialState, flag, none), mkPHStk M xs (x :: acc) [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
        ((phTM M).m .in1) _ _) = _
      dsimp only [phTM, TM2.stepAux, mkPHStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [mkPHStk_update_inp (d := (phTM M).kDecidableEq),
        mkPHStk_update_tmp (d := (phTM M).kDecidableEq)]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ph_in2 (M : TM2ComputableInPolyTime ea eb A) (flag : Bool)
    (l acc : List (Option Bool)) :
    Reach (phTM M) (l.length + 1)
      ⟨some .in2, (M.tm.initialState, flag, none),
        mkPHStk M [] l [] (singleStk₂ M (acc.map M.inputAlphabet.symm))⟩
      ⟨some (.run M.tm.main), (M.tm.initialState, flag, none),
        mkPHStk M [] [] [] (singleStk₂ M ((l.reverse ++ acc).map M.inputAlphabet.symm))⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
      ((phTM M).m .in2) _ _) = _
    dsimp only [phTM, TM2.stepAux, mkPHStk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    rw [mkPHStk_update_tmp (d := (phTM M).kDecidableEq)]
    rfl
  | cons x xs ih =>
    have hstep : (phTM M).step
        ⟨some .in2, (M.tm.initialState, flag, none),
          mkPHStk M [] (x :: xs) [] (singleStk₂ M (acc.map M.inputAlphabet.symm))⟩ =
        some ⟨some .in2, (M.tm.initialState, flag, none),
          mkPHStk M [] xs [] (singleStk₂ M ((x :: acc).map M.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
        ((phTM M).m .in2) _ _) = _
      dsimp only [phTM, TM2.stepAux, mkPHStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [mkPHStk_update_tmp (d := (phTM M).kDecidableEq)]
      dsimp only [mkPHStk]
      rw [singleStk₂_self, mkPHStk_update_inner (d := (phTM M).kDecidableEq), singleStk₂_update]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ph_out1 (M : TM2ComputableInPolyTime ea eb A) (flag : Bool)
    (l acc : List (Option Bool)) :
    Reach (phTM M) (l.length + 1)
      ⟨some .out1, (M.tm.initialState, flag, none),
        mkPHStk M [] acc [] (singleStk₁ M (l.map M.outputAlphabet.symm))⟩
      ⟨some .out2, (M.tm.initialState, flag, none),
        mkPHStk M [] (l.reverse ++ acc) [] (fun _ => [])⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
      ((phTM M).m .out1) _ _) = _
    dsimp only [phTM, TM2.stepAux, mkPHStk]
    rw [singleStk₁_self]
    simp only [List.map_nil, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false]
    rw [mkPHStk_update_inner (d := (phTM M).kDecidableEq), singleStk₁_update, singleStk₁_nil]
    rfl
  | cons x xs ih =>
    have hstep : (phTM M).step
        ⟨some .out1, (M.tm.initialState, flag, none),
          mkPHStk M [] acc [] (singleStk₁ M ((x :: xs).map M.outputAlphabet.symm))⟩ =
        some ⟨some .out1, (M.tm.initialState, flag, none),
          mkPHStk M [] (x :: acc) [] (singleStk₁ M (xs.map M.outputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
        ((phTM M).m .out1) _ _) = _
      dsimp only [phTM, TM2.stepAux, mkPHStk]
      rw [singleStk₁_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some, Equiv.apply_symm_apply]
      rw [mkPHStk_update_inner (d := (phTM M).kDecidableEq), singleStk₁_update,
        mkPHStk_update_tmp (d := (phTM M).kDecidableEq)]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private lemma ph_out2 (M : TM2ComputableInPolyTime ea eb A) (flag : Bool)
    (l acc : List (Option Bool)) :
    Reach (phTM M) (l.length + 1)
      ⟨some .out2, (M.tm.initialState, flag, none), mkPHStk M [] l acc (fun _ => [])⟩
      ⟨none, (M.tm.initialState, false, none), mkPHStk M [] [] (some flag :: (l.reverse ++ acc)) (fun _ => [])⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
      ((phTM M).m .out2) _ _) = _
    dsimp only [phTM, TM2.stepAux, mkPHStk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    rw [mkPHStk_update_tmp (d := (phTM M).kDecidableEq),
      mkPHStk_update_out (d := (phTM M).kDecidableEq)]
    rfl
  | cons x xs ih =>
    have hstep : (phTM M).step
        ⟨some .out2, (M.tm.initialState, flag, none), mkPHStk M [] (x :: xs) acc (fun _ => [])⟩ =
        some ⟨some .out2, (M.tm.initialState, flag, none), mkPHStk M [] xs (x :: acc) (fun _ => [])⟩ := by
      change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
        ((phTM M).m .out2) _ _) = _
      dsimp only [phTM, TM2.stepAux, mkPHStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [mkPHStk_update_tmp (d := (phTM M).kDecidableEq),
        mkPHStk_update_out (d := (phTM M).kDecidableEq)]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (x :: acc))

private noncomputable def passHeadTM (M : TM2ComputableInPolyTime ea eb A) :
    TM2ComputableInPolyTime (ebFlag ea) (ebFlag eb) (fun p : Bool × α => (p.1, A p.2)) where
  tm := phTM M
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.C (2 * maxPush M.tm + 1) * M.time + Polynomial.C 4 * Polynomial.X + Polynomial.C 3
  outputsFun p := by
    rcases p with ⟨flag, a⟩
    unfold TM2OutputsInTime
    have hinit : initList (phTM M) ((ebFlag ea (flag, a)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .popFlag, (M.tm.initialState, false, none),
          mkPHStk M (some flag :: ea a) [] [] (fun _ => [])⟩ :=
      (congrArg (initList (phTM M)) (List.map_id (ebFlag ea (flag, a)))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList (phTM M) ((ebFlag eb (flag, A a)).map (Equiv.refl (Option Bool)).symm) =
        ⟨none, (M.tm.initialState, false, none),
          mkPHStk M [] [] (some flag :: eb (A a)) (fun _ => [])⟩ :=
      (congrArg (haltList (phTM M)) (List.map_id (ebFlag eb (flag, A a)))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime (phTM M).step
      (initList (phTM M) ((ebFlag ea (flag, a)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList (phTM M) ((ebFlag eb (flag, A a)).map (Equiv.refl (Option Bool)).symm))) _
    rw [hinit, hhalt]
    have hpop : (phTM M).step
        ⟨some .popFlag, (M.tm.initialState, false, none),
          mkPHStk M (some flag :: ea a) [] [] (fun _ => [])⟩ =
        some ⟨some .in1, (M.tm.initialState, flag, none),
          mkPHStk M (ea a) [] [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (PHK M.tm.K) (phΓ M) (PHΛ M.tm.Λ) (PHσ M) (phTM M).kDecidableEq
        ((phTM M).m .popFlag) _ _) = _
      dsimp only [phTM, TM2.stepAux, mkPHStk]
      simp only [List.head?_cons, List.tail_cons, optBit]
      rw [mkPHStk_update_inp (d := (phTM M).kDecidableEq)]
      rfl
    have h1 := ph_in1 M flag (ea a) []
    simp only [List.append_nil] at h1
    have h2 := ph_in2 M flag (ea a).reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.map_nil,
      singleStk₂_nil] at h2
    have hM := M.outputsFun a
    have h3 : Reach (phTM M) hM.steps
        ⟨some (.run M.tm.main), (M.tm.initialState, flag, none),
          mkPHStk M [] [] [] (singleStk₂ M ((ea a).map M.inputAlphabet.symm))⟩
        ⟨some .out1, (M.tm.initialState, flag, none),
          mkPHStk M [] [] [] (singleStk₁ M ((eb (A a)).map M.outputAlphabet.symm))⟩ :=
      ph_run_iter M flag hM.steps
        (initList M.tm ((ea a).map M.inputAlphabet.symm))
        (haltList M.tm ((eb (A a)).map M.outputAlphabet.symm))
        hM.evals_in_steps
    have h4 := ph_out1 M flag (eb (A a)) []
    simp only [List.append_nil] at h4
    have h5 := ph_out2 M flag (eb (A a)).reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5
    have hall := reach_step_trans hpop (reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_trans h4 h5))))
    refine reach_to_inTime hall ?_
    have hout_len : (eb (A a)).length ≤ (ea a).length + maxPush M.tm * M.time.eval (ea a).length := by
      have hbd := output_len_le M.tm ((ea a).map M.inputAlphabet.symm)
        ((eb (A a)).map M.outputAlphabet.symm) (M.time.eval (ea a).length) hM
      simpa [List.length_map] using hbd
    have hmono : M.time.eval (ea a).length ≤ M.time.eval (ebFlag ea (flag, a)).length :=
      poly_eval_mono M.time (by simp [ebFlag])
    have hsteps_le : hM.steps ≤ M.time.eval (ea a).length := hM.steps_le_m
    have hlen : (ebFlag ea (flag, a)).length = (ea a).length + 1 := rfl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmul_le : maxPush M.tm * M.time.eval (ea a).length ≤
        maxPush M.tm * M.time.eval (ebFlag ea (flag, a)).length :=
      Nat.mul_le_mul_left _ hmono
    have hdist : (2 * maxPush M.tm + 1) * M.time.eval (ebFlag ea (flag, a)).length =
        2 * (maxPush M.tm * M.time.eval (ebFlag ea (flag, a)).length) +
          M.time.eval (ebFlag ea (flag, a)).length := by ring
    omega

end PassHead

section XorWith

variable {W : ℕ → Bool}

private inductive XWK (K : Type)
  | inp | tmp | out | inner (k : K)
  deriving DecidableEq

private def xwKEquiv (K : Type) : XWK K ≃ (Fin 3 ⊕ K) where
  toFun
    | .inp => Sum.inl 0
    | .tmp => Sum.inl 1
    | .out => Sum.inl 2
    | .inner k => Sum.inr k
  invFun
    | Sum.inl 0 => .inp
    | Sum.inl 1 => .tmp
    | Sum.inl 2 => .out
    | Sum.inr k => .inner k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | k
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeXWK (K : Type) [Fintype K] : Fintype (XWK K) :=
  Fintype.ofEquiv _ (xwKEquiv K).symm

private inductive XWΛ (Λ : Type)
  | popFlag | in1 | in2 | run (l : Λ) | finish
  deriving DecidableEq

private def xwΛEquiv (Λ : Type) : XWΛ Λ ≃ (Fin 4 ⊕ Λ) where
  toFun
    | .popFlag => Sum.inl 0
    | .in1 => Sum.inl 1
    | .in2 => Sum.inl 2
    | .finish => Sum.inl 3
    | .run l => Sum.inr l
  invFun
    | Sum.inl 0 => .popFlag
    | Sum.inl 1 => .in1
    | Sum.inl 2 => .in2
    | Sum.inl 3 => .finish
    | Sum.inr l => .run l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | l
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeXWΛ (Λ : Type) [Fintype Λ] : Fintype (XWΛ Λ) :=
  Fintype.ofEquiv _ (xwΛEquiv Λ).symm

private abbrev xwΓ (MW : TM2ComputableInPolyTime encodeNat encodeBool W) : XWK MW.tm.K → Type
  | .inp => Option Bool
  | .tmp => Bool
  | .out => Bool
  | .inner k => MW.tm.Γ k

private abbrev XWσ (MW : TM2ComputableInPolyTime encodeNat encodeBool W) :=
  MW.tm.σ × Bool × Option Bool

private def liftXWStmt (MW : TM2ComputableInPolyTime encodeNat encodeBool W) :
    TM2.Stmt MW.tm.Γ MW.tm.Λ MW.tm.σ → TM2.Stmt (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW)
  | .push k f q => .push (.inner k) (fun s => f s.1) (liftXWStmt MW q)
  | .peek k f q => .peek (.inner k) (fun s o => (f s.1 o, s.2)) (liftXWStmt MW q)
  | .pop k f q => .pop (.inner k) (fun s o => (f s.1 o, s.2)) (liftXWStmt MW q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftXWStmt MW q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftXWStmt MW q₁) (liftXWStmt MW q₂)
  | .goto f => .goto (fun s => .run (f s.1))
  | .halt => .goto (fun _ => .finish)

private def xwTM (MW : TM2ComputableInPolyTime encodeNat encodeBool W) : FinTM2 where
  K := XWK MW.tm.K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := xwΓ MW
  Λ := XWΛ MW.tm.Λ
  main := .popFlag
  ΛFin := inferInstance
  σ := XWσ MW
  initialState := (MW.tm.initialState, false, none)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m
    | .popFlag =>
      .pop .inp (fun s o => (s.1, optBit o, none))
        (.goto (fun _ => .in1))
    | .in1 =>
      .pop .inp (fun s o => (s.1, s.2.1, o.map (fun x => x.getD false)))
        (.branch (fun s => s.2.2.isSome)
          (.push .tmp (fun s => s.2.2.getD false)
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .in1))))
          (.goto (fun _ => .in2)))
    | .in2 =>
      .pop .tmp (fun s o => (s.1, s.2.1, o))
        (.branch (fun s => s.2.2.isSome)
          (.push (.inner MW.tm.k₀) (fun s => MW.inputAlphabet.symm (s.2.2.getD false))
            (.load (fun s => (s.1, s.2.1, none)) (.goto (fun _ => .in2))))
          (.goto (fun _ => .run MW.tm.main)))
    | .run l => liftXWStmt MW (MW.tm.m l)
    | .finish =>
      .pop (.inner MW.tm.k₁) (fun s o => (s.1, s.2.1, o.map MW.outputAlphabet))
        (.push .out (fun s => s.2.1 == s.2.2.getD false)
          (.load (fun _ => (MW.tm.initialState, false, none)) .halt))

private def mkXWStk (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    (inp : List (Option Bool)) (tmp out : List Bool) (S : ∀ k, List (MW.tm.Γ k)) :
    ∀ k : XWK MW.tm.K, List (xwΓ MW k)
  | .inp => inp
  | .tmp => tmp
  | .out => out
  | .inner k => S k

private lemma mkXWStk_update_inner (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    [d : DecidableEq (XWK MW.tm.K)]
    (inp : List (Option Bool)) (tmp out : List Bool) (S : ∀ k, List (MW.tm.Γ k))
    (k : MW.tm.K) (val : List (xwΓ MW (.inner k))) :
    @update (XWK MW.tm.K) (fun j => List (xwΓ MW j)) d
        (mkXWStk MW inp tmp out S) (.inner k) val =
      mkXWStk MW inp tmp out (update S k val) := by
  funext j
  cases j with
  | inp => simp [Function.update, mkXWStk]
  | tmp => simp [Function.update, mkXWStk]
  | out => simp [Function.update, mkXWStk]
  | inner j =>
    by_cases h : j = k
    · subst h; simp [Function.update, mkXWStk]
    · simp [Function.update, mkXWStk, h]

private lemma mkXWStk_update_inp (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    [d : DecidableEq (XWK MW.tm.K)]
    (inp : List (Option Bool)) (tmp out : List Bool) (S : ∀ k, List (MW.tm.Γ k))
    (val : List (Option Bool)) :
    @update (XWK MW.tm.K) (fun j => List (xwΓ MW j)) d
        (mkXWStk MW inp tmp out S) .inp val =
      mkXWStk MW val tmp out S := by
  funext j; cases j <;> simp [Function.update, mkXWStk]

private lemma mkXWStk_update_tmp (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    [d : DecidableEq (XWK MW.tm.K)]
    (inp : List (Option Bool)) (tmp out : List Bool) (S : ∀ k, List (MW.tm.Γ k))
    (val : List Bool) :
    @update (XWK MW.tm.K) (fun j => List (xwΓ MW j)) d
        (mkXWStk MW inp tmp out S) .tmp val =
      mkXWStk MW inp val out S := by
  funext j; cases j <;> simp [Function.update, mkXWStk]

private lemma mkXWStk_update_out (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    [d : DecidableEq (XWK MW.tm.K)]
    (inp : List (Option Bool)) (tmp out : List Bool) (S : ∀ k, List (MW.tm.Γ k))
    (val : List Bool) :
    @update (XWK MW.tm.K) (fun j => List (xwΓ MW j)) d
        (mkXWStk MW inp tmp out S) .out val =
      mkXWStk MW inp tmp val S := by
  funext j; cases j <;> simp [Function.update, mkXWStk]

private def liftXWCfg (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    (flag : Bool) (c : MW.tm.Cfg) : (xwTM MW).Cfg where
  l := match c.l with
       | some l => some (.run l)
       | none => some .finish
  var := (c.var, flag, none)
  stk := mkXWStk MW [] [] [] c.stk

private lemma stepAux_liftXWStmt (MW : TM2ComputableInPolyTime encodeNat encodeBool W)
    [d : DecidableEq (XWK MW.tm.K)] (flag : Bool)
    (q : TM2.Stmt MW.tm.Γ MW.tm.Λ MW.tm.σ) (v : MW.tm.σ) (S : ∀ k, List (MW.tm.Γ k)) :
    @TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) d
        (liftXWStmt MW q) (v, flag, none) (mkXWStk MW [] [] [] S) =
      liftXWCfg MW flag (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftXWStmt, TM2.stepAux, mkXWStk]
    rw [mkXWStk_update_inner (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftXWStmt, TM2.stepAux, mkXWStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftXWStmt, TM2.stepAux, mkXWStk]
    rw [mkXWStk_update_inner (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftXWStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftXWStmt, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f => rfl
  | halt => rfl

private lemma xw_run_iter (MW : TM2ComputableInPolyTime encodeNat encodeBool W) (flag : Bool)
    (t : ℕ) (c c' : MW.tm.Cfg)
    (h : (flip bind MW.tm.step)^[t] (some c) = some c') :
    Reach (xwTM MW) t (liftXWCfg MW flag c) (liftXWCfg MW flag c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; exact reach_refl _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind MW.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind MW.tm.step)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h; cases h
    | some lbl =>
      have h1 : flip bind MW.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (MW.tm.m lbl) v S) := rfl
      have h2 : (xwTM MW).step (liftXWCfg MW flag ⟨some lbl, v, S⟩) =
          some (liftXWCfg MW flag (TM2.stepAux (MW.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftXWStmt MW (d := (xwTM MW).kDecidableEq) flag (MW.tm.m lbl) v S)
      rw [h1] at h
      exact reach_cast (reach_step_trans h2 (ih (TM2.stepAux (MW.tm.m lbl) v S) h)) (by omega)

private lemma xw_in1 (MW : TM2ComputableInPolyTime encodeNat encodeBool W) (flag : Bool)
    (l acc : List Bool) :
    Reach (xwTM MW) (l.length + 1)
      ⟨some .in1, (MW.tm.initialState, flag, none), mkXWStk MW (l.map some) acc [] (fun _ => [])⟩
      ⟨some .in2, (MW.tm.initialState, flag, none), mkXWStk MW [] (l.reverse ++ acc) [] (fun _ => [])⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
      ((xwTM MW).m .in1) _ _) = _
    dsimp only [xwTM, TM2.stepAux, mkXWStk]
    simp only [List.map_nil, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false]
    rw [mkXWStk_update_inp (d := (xwTM MW).kDecidableEq)]
    rfl
  | cons b bs ih =>
    have hstep : (xwTM MW).step
        ⟨some .in1, (MW.tm.initialState, flag, none), mkXWStk MW ((b :: bs).map some) acc [] (fun _ => [])⟩ =
        some ⟨some .in1, (MW.tm.initialState, flag, none), mkXWStk MW (bs.map some) (b :: acc) [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
        ((xwTM MW).m .in1) _ _) = _
      dsimp only [xwTM, TM2.stepAux, mkXWStk]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some, Option.getD_some,
        Option.isSome_some, Bool.cond_true]
      rw [mkXWStk_update_inp (d := (xwTM MW).kDecidableEq),
        mkXWStk_update_tmp (d := (xwTM MW).kDecidableEq)]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (b :: acc))

private lemma xw_in2 (MW : TM2ComputableInPolyTime encodeNat encodeBool W) (flag : Bool)
    (l acc : List Bool) :
    Reach (xwTM MW) (l.length + 1)
      ⟨some .in2, (MW.tm.initialState, flag, none),
        mkXWStk MW [] l [] (singleStk₂ MW (acc.map MW.inputAlphabet.symm))⟩
      ⟨some (.run MW.tm.main), (MW.tm.initialState, flag, none),
        mkXWStk MW [] [] [] (singleStk₂ MW ((l.reverse ++ acc).map MW.inputAlphabet.symm))⟩ := by
  induction l generalizing acc with
  | nil =>
    apply reach_step
    change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
      ((xwTM MW).m .in2) _ _) = _
    dsimp only [xwTM, TM2.stepAux, mkXWStk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    rw [mkXWStk_update_tmp (d := (xwTM MW).kDecidableEq)]
    rfl
  | cons b bs ih =>
    have hstep : (xwTM MW).step
        ⟨some .in2, (MW.tm.initialState, flag, none),
          mkXWStk MW [] (b :: bs) [] (singleStk₂ MW (acc.map MW.inputAlphabet.symm))⟩ =
        some ⟨some .in2, (MW.tm.initialState, flag, none),
          mkXWStk MW [] bs [] (singleStk₂ MW ((b :: acc).map MW.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
        ((xwTM MW).m .in2) _ _) = _
      dsimp only [xwTM, TM2.stepAux, mkXWStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [mkXWStk_update_tmp (d := (xwTM MW).kDecidableEq)]
      dsimp only [mkXWStk]
      rw [singleStk₂_self, mkXWStk_update_inner (d := (xwTM MW).kDecidableEq), singleStk₂_update]
      rfl
    simpa [List.length_cons, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm] using reach_step_trans hstep (ih (b :: acc))

private def xorMatchFn (W : ℕ → Bool) (p : Bool × ℕ) : Bool :=
  p.1 == W p.2

private noncomputable def xorWithTM (MW : TM2ComputableInPolyTime encodeNat encodeBool W) :
    TM2ComputableInPolyTime (ebFlag ebNat) encodeBool (xorMatchFn W) where
  tm := xwTM MW
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl Bool
  time := MW.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun p := by
    rcases p with ⟨flag, n⟩
    unfold TM2OutputsInTime
    have hinit : initList (xwTM MW) ((ebFlag ebNat (flag, n)).map (Equiv.refl (Option Bool)).symm) =
        ⟨some .popFlag, (MW.tm.initialState, false, none),
          mkXWStk MW (some flag :: (encodeNat n).map some) [] [] (fun _ => [])⟩ :=
      (congrArg (initList (xwTM MW)) (List.map_id (ebFlag ebNat (flag, n)))).trans
        (by unfold initList; congr 1; funext k; cases k <;> rfl)
    have hhalt : haltList (xwTM MW) ((encodeBool (xorMatchFn W (flag, n))).map (Equiv.refl Bool).symm) =
        ⟨none, (MW.tm.initialState, false, none),
          mkXWStk MW [] [] [flag == W n] (fun _ => [])⟩ :=
      (congrArg (haltList (xwTM MW)) (List.map_id (encodeBool (xorMatchFn W (flag, n))))).trans
        (by unfold haltList; congr 1; funext k; cases k <;> rfl)
    change EvalsToInTime (xwTM MW).step
      (initList (xwTM MW) ((ebFlag ebNat (flag, n)).map (Equiv.refl (Option Bool)).symm))
      (some (haltList (xwTM MW) ((encodeBool (xorMatchFn W (flag, n))).map (Equiv.refl Bool).symm))) _
    rw [hinit, hhalt]
    have hpop : (xwTM MW).step
        ⟨some .popFlag, (MW.tm.initialState, false, none),
          mkXWStk MW (some flag :: (encodeNat n).map some) [] [] (fun _ => [])⟩ =
        some ⟨some .in1, (MW.tm.initialState, flag, none),
          mkXWStk MW ((encodeNat n).map some) [] [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
        ((xwTM MW).m .popFlag) _ _) = _
      dsimp only [xwTM, TM2.stepAux, mkXWStk]
      simp only [List.head?_cons, List.tail_cons, optBit]
      rw [mkXWStk_update_inp (d := (xwTM MW).kDecidableEq)]
      rfl
    have h1 := xw_in1 MW flag (encodeNat n) []
    simp only [List.append_nil] at h1
    have h2 := xw_in2 MW flag (encodeNat n).reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.map_nil,
      singleStk₂_nil] at h2
    have hM := MW.outputsFun n
    have h3 : Reach (xwTM MW) hM.steps
        ⟨some (.run MW.tm.main), (MW.tm.initialState, flag, none),
          mkXWStk MW [] [] [] (singleStk₂ MW ((encodeNat n).map MW.inputAlphabet.symm))⟩
        ⟨some .finish, (MW.tm.initialState, flag, none),
          mkXWStk MW [] [] [] (singleStk₁ MW ((encodeBool (W n)).map MW.outputAlphabet.symm))⟩ :=
      xw_run_iter MW flag hM.steps
        (initList MW.tm ((encodeNat n).map MW.inputAlphabet.symm))
        (haltList MW.tm ((encodeBool (W n)).map MW.outputAlphabet.symm))
        hM.evals_in_steps
    have hfin : (xwTM MW).step
        ⟨some .finish, (MW.tm.initialState, flag, none),
          mkXWStk MW [] [] [] (singleStk₁ MW ((encodeBool (W n)).map MW.outputAlphabet.symm))⟩ =
        some ⟨none, (MW.tm.initialState, false, none),
          mkXWStk MW [] [] [flag == W n] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (XWK MW.tm.K) (xwΓ MW) (XWΛ MW.tm.Λ) (XWσ MW) (xwTM MW).kDecidableEq
        ((xwTM MW).m .finish) _ _) = _
      dsimp only [xwTM, TM2.stepAux, mkXWStk]
      rw [singleStk₁_self]
      have hcb : (encodeBool (W n)).map MW.outputAlphabet.symm = [MW.outputAlphabet.symm (W n)] := rfl
      rw [hcb]
      simp only [List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
        Option.getD_some]
      rw [mkXWStk_update_inner (d := (xwTM MW).kDecidableEq), singleStk₁_update, singleStk₁_nil,
        mkXWStk_update_out (d := (xwTM MW).kDecidableEq)]
      rfl
    have hall := reach_step_trans hpop (reach_trans h1 (reach_trans h2 (reach_trans h3 (reach_step hfin))))
    refine reach_to_inTime hall ?_
    have hmono : MW.time.eval (encodeNat n).length ≤ MW.time.eval (ebFlag ebNat (flag, n)).length :=
      poly_eval_mono MW.time (by simp [ebFlag, ebNat])
    have hsteps_le : hM.steps ≤ MW.time.eval (encodeNat n).length := hM.steps_le_m
    have hlen : (ebFlag ebNat (flag, n)).length = (encodeNat n).length + 1 := by
      simp [ebFlag, ebNat]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

end XorWith

/-! ## Section 11: Final Assembly -/

private noncomputable def fullParityTM (d : ℕ) {W : ℕ → Bool}
    (MW : TM2ComputableInPolyTime encodeNat encodeBool W) :=
  seqComp
    (seqComp
      (seqComp
        (seqComp
          (seqComp
            (seqComp liftTM sqrtRemTM)
            unpairFinishTM)
          (parityExtractTM d))
        (passHeadTM pairBranchTM))
      (passHeadTM mulAddTM))
    (xorWithTM MW)

private lemma fullParity_eq (d : ℕ) (W : ℕ → Bool) (x r : ℕ) :
    (xorMatchFn W ∘ (fun p : Bool × (ℕ × ℕ × ℕ) => (p.1, mulAddFn p.2)) ∘
      (fun p : Bool × (ℕ × ℕ) => (p.1, pairBranchFn p.2)) ∘
      parityExtractFn d ∘ unpairFinishFn ∘ sqrtRemFn ∘ id) (Nat.pair x r) =
      (fun z : ℕ × ℕ × ℕ × ℕ =>
          decide (z.2.1 % 2 = if W (Nat.pair x z.2.2.1) = true then 1 else 0))
        ((fun z : ℕ × ℕ × ℕ × ℕ =>
            (z.1 / 4, if z.1 / 2 % 2 = 1 then z.2.1 + z.1 % 2 else z.1 % 2,
              z.2.2.1 + z.1 / 2 % 2 * z.2.2.2, 2 * z.2.2.2))^[(encodeNat x).length ^ d + d]
          (r, 1, 0, 1)) := by
  simp only [Function.comp_apply, id_eq]
  have hunp : unpairFinishFn (sqrtRemFn (Nat.pair x r)) = (x, r) := by
    have h1 : unpairFinishFn (sqrtRemFn (Nat.pair x r)) = Nat.unpair (Nat.pair x r) :=
      (unpair_eq_branch (Nat.pair x r)).symm
    rw [h1, Nat.unpair_pair]
  rw [hunp]
  have hpair : ∀ a b : ℕ, mulAddFn (pairBranchFn (a, b)) = Nat.pair a b := by
    intro a b
    rw [pair_eq_mulAdd]
    unfold pairBranchFn mulAddFn
    split_ifs <;> rfl
  simp only [parityExtractFn, hpair, xorMatchFn]
  have hsp := parityRun_spec ((encodeNat x).length ^ d + d) (encodeNat r) true [] 1 (by simp)
  simp only [toNat_encodeNat, List.reverse_nil, toNat, List.length_nil, pow_zero] at hsp
  rcases hsp with ⟨hc, hw, _, _⟩
  change ((parityRun ((encodeNat x).length ^ d + d) (encodeNat r) true []).1 ==
      W (Nat.pair x (toNat (parityRun ((encodeNat x).length ^ d + d) (encodeNat r) true []).2.reverse))) =
    decide ((parityStep^[((encodeNat x).length ^ d + d)] (r, 1, 0, 1)).2.1 % 2 =
      if W (Nat.pair x (parityStep^[((encodeNat x).length ^ d + d)] (r, 1, 0, 1)).2.2.1) = true then 1 else 0)
  rw [← hc, hw]
  cases (parityRun ((encodeNat x).length ^ d + d) (encodeNat r) true []).1 <;>
    cases W (Nat.pair x (parityStep^[((encodeNat x).length ^ d + d)] (r, 1, 0, 1)).2.2.1) <;> rfl

end PSpaceParityH1

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1_H2_R6.H1 := by
  rintro d W ⟨MW⟩
  refine ⟨_, ⟨PSpaceParityH1.fullParityTM d MW⟩, ?_⟩
  intro x r
  exact PSpaceParityH1.fullParity_eq d W x r
