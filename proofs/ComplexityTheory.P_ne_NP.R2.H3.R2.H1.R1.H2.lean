import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H2`

We prove that for every polynomial `p : Polynomial ℕ` and polynomial-time predicates
`R test : List Bool × List Bool → Bool`, the Karp–Lipton greedy advice-driven `Σ₂ᴾ` verifier
is computable in polynomial time (`IsPolyTime`).

On input `(u, y)`:
1. Decode `bitEncode (u, y)` into `inp = u`, `yStk = y.reverse`.
2. Parse `undelimit u = some (x, a)` (putting `x.reverse` on `xStk`, `1^|x|` on `nStk`, and
   `a.reverse` on `aStk`).
3. Evaluate `p.eval |x|` via shared unary Horner (call 0) and check `|y| ≤ p.eval |x|`; if `>`,
   drain and accept vacuously (`true`).
4. Evaluate `M := Mpoly.eval |x|` via shared unary Horner (call 1), save `1^M` on `mStk`, and
   build `v := delimit x ++ y` onto `vStk = v.reverse` with `nStk = 1^|v|`.
5. Evaluate `K := p.eval |v|` via shared unary Horner (call 2) onto `pStk`.
6. Run `K` greedy iterations: in each step, emit `bitEncode (a, padQuery M v (pre ++ [true]))`
   onto `MT.tm.k₀` and execute lifted `MT.tm`; if `true`, push `true` onto `zStk`; else emit
   `bitEncode (a, padQuery M v (pre ++ [false]))` and execute lifted `MT.tm`, pushing `false` onto
   `zStk` if `true`.
7. Emit `bitEncode (v, z)` onto `MR.tm.k₀`, execute lifted `MR.tm`, drain all 12 working stacks,
   and halt with the output bit.
-/

namespace OMA.PneNPR2H3R2H1R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1 (eval_mono_nat undelimit_length_le)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_append :
    ∀ (a b : List Bool), bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_pair (a b : List Bool) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma bitEncode_pair_len (a b : List Bool) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private def delimitBitBody : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimitBitBody t

private lemma delimitBitBody_append_false :
    ∀ x : List Bool, delimitBitBody x ++ [false] = delimit (bitEncode x) := by
  intro x; induction x with
  | nil => rfl
  | cons b t ih => simp only [delimitBitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma delimitBitBody_append :
    ∀ a b : List Bool, delimitBitBody (a ++ b) = delimitBitBody a ++ delimitBitBody b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, delimitBitBody, ih]

private lemma delimit_eq_foldl_reverse :
    ∀ (x tail : List Bool),
      x.reverse.foldl (fun acc b => true :: b :: acc) (false :: tail) = delimit x ++ tail := by
  intro x; induction x with
  | nil => intro tail; rfl
  | cons b t ih =>
    intro tail
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      delimit, List.cons_append, ih]

private lemma delimit_append_cons (pre : List Bool) (bit : Bool) :
    delimit (pre ++ [bit]) =
    pre.reverse.foldl (fun acc b => true :: b :: acc) [true, bit, false] := by
  have h := delimit_eq_foldl_reverse (pre ++ [bit]) []
  simp only [List.append_nil, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.foldl_cons] at h
  exact h.symm

private def hornerAcc (poly : Polynomial ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc poly d n k * n + poly.coeff (d - k)

private lemma hornerAcc_eval (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    ∀ k, k ≤ d + 1 →
      hornerAcc poly d n k * n ^ (d + 1 - k) +
        ∑ i ∈ Finset.range (d + 1 - k), poly.coeff i * n ^ i = poly.eval n := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [hornerAcc, Nat.zero_mul, zero_add, Nat.sub_zero]
    exact (Polynomial.eval_eq_sum_range' (p := poly) (n := d + 1) (by omega) n).symm
  | succ k ih =>
    intro hk
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    have hsub1 : d + 1 - (k + 1) = d - k := by omega
    have hprev := ih (by omega)
    rw [hsub, Finset.sum_range_succ, pow_succ] at hprev
    rw [hornerAcc, hsub1]
    have : (hornerAcc poly d n k * n + poly.coeff (d - k)) * n ^ (d - k) +
        ∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i =
        hornerAcc poly d n k * (n ^ (d - k) * n) +
        (∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i +
          poly.coeff (d - k) * n ^ (d - k)) := by ring
    rw [this]; exact hprev

private lemma hornerAcc_full (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    hornerAcc poly d n (d + 1) = poly.eval n := by
  have h := hornerAcc_eval poly d n hd (d + 1) (le_refl _)
  simpa using h

private lemma hornerAcc_mono_n (poly : Polynomial ℕ) (d : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k, hornerAcc poly d n₁ k ≤ hornerAcc poly d n₂ k
  | 0 => le_refl 0
  | k + 1 => Nat.add_le_add_right (Nat.mul_le_mul (hornerAcc_mono_n poly d h k) h) _

private lemma hornerAcc_le_eval_succ (poly : Polynomial ℕ) (d n k : ℕ)
    (hd : poly.natDegree ≤ d) (hk : k ≤ d + 1) :
    hornerAcc poly d n k ≤ poly.eval (n + 1) := by
  have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → hornerAcc poly d (n + 1) j₁ ≤ hornerAcc poly d (n + 1) j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 : hornerAcc poly d (n + 1) m ≤ hornerAcc poly d (n + 1) m * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact ih.trans (h1.trans (Nat.le_add_right _ _))
  calc hornerAcc poly d n k ≤ hornerAcc poly d (n + 1) k := hornerAcc_mono_n poly d (Nat.le_succ n) k
    _ ≤ hornerAcc poly d (n + 1) (d + 1) := hmono k (d + 1) hk
    _ = poly.eval (n + 1) := hornerAcc_full poly d (n + 1) hd

private noncomputable def gVpoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p

private noncomputable def gPpoly (p : Polynomial ℕ) : Polynomial ℕ :=
  p.comp (gVpoly p)

private noncomputable def gMpoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * gVpoly p + Polynomial.C 2 * gPpoly p + Polynomial.C 4

private def gPadQuery (M : ℕ) (v pre : List Bool) : List Bool :=
  let core := delimit v ++ delimit pre
  core ++ List.replicate (M - core.length) false

private def gGreedyRun (test : List Bool × List Bool → Bool) (M steps : ℕ)
    (a v : List Bool) : List Bool :=
  Nat.rec ([] : List Bool) (fun _ pre =>
    if test (a, gPadQuery M v (pre ++ [true])) then pre ++ [true]
    else if test (a, gPadQuery M v (pre ++ [false])) then pre ++ [false]
    else pre) steps

private def gGreedyFrom (test : List Bool × List Bool → Bool) (M steps : ℕ)
    (a v pre : List Bool) : List Bool :=
  match steps with
  | 0 => pre
  | k + 1 =>
    let pre' :=
      if test (a, gPadQuery M v (pre ++ [true])) then pre ++ [true]
      else if test (a, gPadQuery M v (pre ++ [false])) then pre ++ [false]
      else pre
    gGreedyFrom test M k a v pre'

private lemma gGreedyFrom_eq_run (test : List Bool × List Bool → Bool) (M : ℕ)
    (a v : List Bool) :
    ∀ (steps : ℕ) (pre : List Bool),
      gGreedyFrom test M steps a v pre =
      Nat.rec (motive := fun _ => List Bool) pre (fun _ cur =>
        if test (a, gPadQuery M v (cur ++ [true])) then cur ++ [true]
        else if test (a, gPadQuery M v (cur ++ [false])) then cur ++ [false]
        else cur) steps := by
  intro steps
  induction steps with
  | zero => intro pre; rfl
  | succ k ih =>
    intro pre
    have hshift : ∀ (m : ℕ) (s : List Bool) (f : List Bool → List Bool),
        Nat.rec (motive := fun _ => List Bool) (f s) (fun _ cur => f cur) m =
        Nat.rec (motive := fun _ => List Bool) s (fun _ cur => f cur) (m + 1) := by
      intro m; induction m with
      | zero => intro s f; rfl
      | succ m ihm =>
        intro s f
        change f (Nat.rec (motive := fun _ => List Bool) (f s) (fun _ cur => f cur) m) =
          f (Nat.rec (motive := fun _ => List Bool) s (fun _ cur => f cur) (m + 1))
        rw [ihm s f]
    dsimp only [gGreedyFrom]
    rw [ih]
    exact hshift k pre (fun cur =>
      if test (a, gPadQuery M v (cur ++ [true])) then cur ++ [true]
      else if test (a, gPadQuery M v (cur ++ [false])) then cur ++ [false]
      else cur)

private lemma gGreedyFrom_len_le (test : List Bool × List Bool → Bool) (M : ℕ)
    (a v : List Bool) :
    ∀ (steps : ℕ) (pre : List Bool),
      (gGreedyFrom test M steps a v pre).length ≤ pre.length + steps := by
  intro steps; induction steps with
  | zero => intro pre; simp [gGreedyFrom]
  | succ k ih =>
    intro pre
    dsimp only [gGreedyFrom]
    split_ifs
    · have := ih (pre ++ [true]); simp at this; omega
    · have := ih (pre ++ [false]); simp at this; omega
    · have := ih pre; omega

private noncomputable def greedySpec (p : Polynomial ℕ) (R test : List Bool × List Bool → Bool)
    (uy : List Bool × List Bool) : Bool :=
  match undelimit uy.1 with
  | none => false
  | some (x, a) =>
    if uy.2.length ≤ p.eval x.length then
      let v := delimit x ++ uy.2
      let M := (gMpoly p).eval x.length
      let z := gGreedyRun test M (p.eval v.length) a v
      R (v, z)
    else true

private inductive GPK
  | inp | xStk | aStk | yStk | vStk | zStk | nStk | pStk | mStk | flagStk | tmp1 | tmp2 | out
  deriving DecidableEq

private instance : Fintype GPK :=
  Fintype.ofEquiv (Fin 13)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .xStk | 2 => .aStk | 3 => .yStk | 4 => .vStk
        | 5 => .zStk | 6 => .nStk | 7 => .pStk | 8 => .mStk | 9 => .flagStk
        | 10 => .tmp1 | 11 => .tmp2 | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .xStk => ⟨1, by decide⟩ | .aStk => ⟨2, by decide⟩
        | .yStk => ⟨3, by decide⟩ | .vStk => ⟨4, by decide⟩ | .zStk => ⟨5, by decide⟩
        | .nStk => ⟨6, by decide⟩ | .pStk => ⟨7, by decide⟩ | .mStk => ⟨8, by decide⟩
        | .flagStk => ⟨9, by decide⟩ | .tmp1 => ⟨10, by decide⟩ | .tmp2 => ⟨11, by decide⟩
        | .out => ⟨12, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure GPreStks where
  inp     : List Bool := []
  xStk    : List Bool := []
  aStk    : List Bool := []
  yStk    : List Bool := []
  vStk    : List Bool := []
  zStk    : List Bool := []
  nStk    : List Bool := []
  pStk    : List Bool := []
  mStk    : List Bool := []
  flagStk : List Bool := []
  tmp1    : List Bool := []
  tmp2    : List Bool := []
  out     : List Bool := []

private def GPreStks.get (st : GPreStks) : GPK → List Bool
  | .inp => st.inp | .xStk => st.xStk | .aStk => st.aStk | .yStk => st.yStk
  | .vStk => st.vStk | .zStk => st.zStk | .nStk => st.nStk | .pStk => st.pStk
  | .mStk => st.mStk | .flagStk => st.flagStk | .tmp1 => st.tmp1 | .tmp2 => st.tmp2
  | .out => st.out

private def GPreStks.set (st : GPreStks) (k : GPK) (v : List Bool) : GPreStks :=
  match k with
  | .inp => { st with inp := v } | .xStk => { st with xStk := v }
  | .aStk => { st with aStk := v } | .yStk => { st with yStk := v }
  | .vStk => { st with vStk := v } | .zStk => { st with zStk := v }
  | .nStk => { st with nStk := v } | .pStk => { st with pStk := v }
  | .mStk => { st with mStk := v } | .flagStk => { st with flagStk := v }
  | .tmp1 => { st with tmp1 := v } | .tmp2 => { st with tmp2 := v }
  | .out => { st with out := v }

@[simp] private lemma GPreStks.get_set_self (st : GPreStks) (k : GPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma GPreStks.get_set_ne (st : GPreStks) {k₁ k₂ : GPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma GPreStks.set_set_self (st : GPreStks) (k : GPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma GPreStks.set_get_self (st : GPreStks) (k : GPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def GPreStks.totalLen (st : GPreStks) : ℕ :=
  st.inp.length + st.xStk.length + st.aStk.length + st.yStk.length +
  st.vStk.length + st.zStk.length + st.nStk.length + st.pStk.length +
  st.mStk.length + st.flagStk.length + st.tmp1.length + st.tmp2.length

private def gpkOfFin : Fin 12 → GPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .xStk | ⟨2, _⟩ => .aStk | ⟨3, _⟩ => .yStk
  | ⟨4, _⟩ => .vStk | ⟨5, _⟩ => .zStk | ⟨6, _⟩ => .nStk | ⟨7, _⟩ => .pStk
  | ⟨8, _⟩ => .mStk | ⟨9, _⟩ => .flagStk | ⟨10, _⟩ => .tmp1 | ⟨11, _⟩ => .tmp2

private inductive GLab (d : ℕ)
  | decodeU | decodeY | revU
  | parseX | saveA
  | cmpY | drainP0 | restY
  | saveM | drainN0 | buildVY | buildVX | revV
  | greedyLoop
  | qCopyM (bit : Bool)
  | qRestM (bit : Bool)
  | qSubV (bit : Bool)
  | qRestVSub (bit : Bool)
  | qSubZ (bit : Bool)
  | qRestZSub (bit : Bool)
  | qEmitPad (bit : Bool)
  | qEmitZ (bit : Bool)
  | qRestZ (bit : Bool)
  | qEmitV (bit : Bool)
  | qRestV (bit : Bool)
  | qEmitA (bit : Bool)
  | qRestA (bit : Bool)
  | afterMT
  | emitMRZ | emitMRV | afterMR
  | hAdd (c : Fin 3) (j : Fin (d + 1))
  | hMulMove (c : Fin 3) (j : Fin d)
  | hMulOuter (c : Fin 3) (j : Fin d)
  | hMulCopy (c : Fin 3) (j : Fin d)
  | hMulRest (c : Fin 3) (j : Fin d)
  | drainAll (res : Bool) (idx : Fin 12)
  deriving DecidableEq

private def gLabEquiv (d : ℕ) :
    GLab d ≃ Fin 18 ⊕ (Fin 13 × Bool) ⊕ (Fin 3 × Fin (d + 1)) ⊕ (Fin 4 × Fin 3 × Fin d) ⊕
      (Bool × Fin 12) where
  toFun
    | .decodeU => .inl 0 | .decodeY => .inl 1 | .revU => .inl 2
    | .parseX => .inl 3 | .saveA => .inl 4 | .cmpY => .inl 5
    | .drainP0 => .inl 6 | .restY => .inl 7 | .saveM => .inl 8
    | .drainN0 => .inl 9 | .buildVY => .inl 10 | .buildVX => .inl 11
    | .revV => .inl 12 | .greedyLoop => .inl 13 | .afterMT => .inl 14
    | .emitMRZ => .inl 15 | .emitMRV => .inl 16 | .afterMR => .inl 17
    | .qCopyM b => .inr (.inl (0, b)) | .qRestM b => .inr (.inl (1, b))
    | .qSubV b => .inr (.inl (2, b)) | .qRestVSub b => .inr (.inl (3, b))
    | .qSubZ b => .inr (.inl (4, b)) | .qRestZSub b => .inr (.inl (5, b))
    | .qEmitPad b => .inr (.inl (6, b)) | .qEmitZ b => .inr (.inl (7, b))
    | .qRestZ b => .inr (.inl (8, b)) | .qEmitV b => .inr (.inl (9, b))
    | .qRestV b => .inr (.inl (10, b)) | .qEmitA b => .inr (.inl (11, b))
    | .qRestA b => .inr (.inl (12, b))
    | .hAdd c j => .inr (.inr (.inl (c, j)))
    | .hMulMove c j => .inr (.inr (.inr (.inl (0, c, j))))
    | .hMulOuter c j => .inr (.inr (.inr (.inl (1, c, j))))
    | .hMulCopy c j => .inr (.inr (.inr (.inl (2, c, j))))
    | .hMulRest c j => .inr (.inr (.inr (.inl (3, c, j))))
    | .drainAll b i => .inr (.inr (.inr (.inr (b, i))))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .decodeY | 2 => .revU
      | 3 => .parseX | 4 => .saveA | 5 => .cmpY
      | 6 => .drainP0 | 7 => .restY | 8 => .saveM
      | 9 => .drainN0 | 10 => .buildVY | 11 => .buildVX
      | 12 => .revV | 13 => .greedyLoop | 14 => .afterMT
      | 15 => .emitMRZ | 16 => .emitMRV | _ => .afterMR
    | .inr (.inl (i, b)) =>
      match i.val with
      | 0 => .qCopyM b | 1 => .qRestM b | 2 => .qSubV b | 3 => .qRestVSub b
      | 4 => .qSubZ b | 5 => .qRestZSub b | 6 => .qEmitPad b | 7 => .qEmitZ b
      | 8 => .qRestZ b | 9 => .qEmitV b | 10 => .qRestV b | 11 => .qEmitA b
      | _ => .qRestA b
    | .inr (.inr (.inl (c, j))) => .hAdd c j
    | .inr (.inr (.inr (.inl (i, c, j)))) =>
      match i.val with
      | 0 => .hMulMove c j | 1 => .hMulOuter c j | 2 => .hMulCopy c j | _ => .hMulRest c j
    | .inr (.inr (.inr (.inr (b, i)))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | ⟨i, b⟩ | ⟨c, j⟩ | ⟨i, c, j⟩ | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl

private instance (d : ℕ) : Fintype (GLab d) := Fintype.ofEquiv _ (gLabEquiv d).symm
private instance (d : ℕ) : Inhabited (GLab d) := ⟨.decodeU⟩

section GreedyMachine

variable (p : Polynomial ℕ) {R test : List Bool × List Bool → Bool}
variable (MR : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode R)
variable (MT : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode test)

local instance : DecidableEq MR.tm.K := MR.tm.kDecidableEq
local instance : Fintype MR.tm.K := MR.tm.kFin
local instance : Fintype MR.tm.Λ := MR.tm.ΛFin
local instance : Fintype MR.tm.σ := MR.tm.σFin
local instance : Fintype (MR.tm.Γ MR.tm.k₀) := MR.tm.Γk₀Fin

local instance : DecidableEq MT.tm.K := MT.tm.kDecidableEq
local instance : Fintype MT.tm.K := MT.tm.kFin
local instance : Fintype MT.tm.Λ := MT.tm.ΛFin
local instance : Fintype MT.tm.σ := MT.tm.σFin
local instance : Fintype (MT.tm.Γ MT.tm.k₀) := MT.tm.Γk₀Fin

private noncomputable abbrev gd := max p.natDegree (gMpoly p).natDegree
private abbrev GK := GPK ⊕ MR.tm.K ⊕ MT.tm.K
private abbrev GΓ : GK MR MT → Type
  | .inl _ => Bool
  | .inr (.inl k) => MR.tm.Γ k
  | .inr (.inr k) => MT.tm.Γ k
private abbrev GΛ := GLab (gd p) ⊕ MR.tm.Λ ⊕ MT.tm.Λ
private abbrev Gσ := Option Bool ⊕ MR.tm.σ ⊕ MT.tm.σ

private def gOpt : Gσ MR MT → Option Bool
  | .inl o => o
  | .inr _ => none

private noncomputable def gHornerPoly : Fin 3 → Polynomial ℕ
  | ⟨1, _⟩ => gMpoly p
  | _ => p

private lemma gHornerPoly_deg_le (c : Fin 3) : (gHornerPoly p c).natDegree ≤ gd p := by
  rcases c with ⟨c, hc⟩
  match c, hc with
  | 0, _ => exact le_max_left _ _
  | 1, _ => exact le_max_right _ _
  | 2, _ => exact le_max_left _ _

private def gHornerRetLab (d : ℕ) : Fin 3 → GLab d
  | ⟨0, _⟩ => .cmpY
  | ⟨1, _⟩ => .saveM
  | _ => .greedyLoop

private def liftMRStmt :
    TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ → TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT)
  | .push k f q =>
      .push (.inr (.inl k))
        (fun v => match v with | .inr (.inl s) => f s | _ => f MR.tm.initialState)
        (liftMRStmt q)
  | .peek k f q =>
      .peek (.inr (.inl k))
        (fun v o => match v with | .inr (.inl s) => .inr (.inl (f s o)) | _ => v)
        (liftMRStmt q)
  | .pop k f q =>
      .pop (.inr (.inl k))
        (fun v o => match v with | .inr (.inl s) => .inr (.inl (f s o)) | _ => v)
        (liftMRStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr (.inl s) => .inr (.inl (f s)) | _ => v)
        (liftMRStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr (.inl s) => f s | _ => false)
        (liftMRStmt q₁) (liftMRStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr (.inl s) => .inr (.inl (f s)) | _ => .inr (.inl MR.tm.main))
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMR)

private def liftMTStmt :
    TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ → TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT)
  | .push k f q =>
      .push (.inr (.inr k))
        (fun v => match v with | .inr (.inr s) => f s | _ => f MT.tm.initialState)
        (liftMTStmt q)
  | .peek k f q =>
      .peek (.inr (.inr k))
        (fun v o => match v with | .inr (.inr s) => .inr (.inr (f s o)) | _ => v)
        (liftMTStmt q)
  | .pop k f q =>
      .pop (.inr (.inr k))
        (fun v o => match v with | .inr (.inr s) => .inr (.inr (f s o)) | _ => v)
        (liftMTStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr (.inr s) => .inr (.inr (f s)) | _ => v)
        (liftMTStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr (.inr s) => f s | _ => false)
        (liftMTStmt q₁) (liftMTStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr (.inr s) => .inr (.inr (f s)) | _ => .inr (.inr MT.tm.main))
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMT)

private def pushTruesG (k : GPK) : ℕ →
    TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT) → TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT)
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushTruesG k n s)

open Turing.TM2.Stmt in
private noncomputable def greedyProg : GΛ p MR MT → TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT)
  | .inr (.inl l) => liftMRStmt p MR MT (MR.tm.m l)
  | .inr (.inr l) => liftMTStmt p MR MT (MT.tm.m l)
  -- Phase 0: decode `(u, y)`
  | .inl .decodeU =>
    peek (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (gOpt MR MT v).getD false) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeU)
      (pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeY)
  | .inl .decodeY =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .yStk) (fun v => (gOpt MR MT v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeY)
      (load (fun _ => .inl none) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .inp) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revU))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseX))
  -- Phase 1: parse `undelimit u = some (x, a)` and save `a.reverse` on `aStk`
  | .inl .parseX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (branch (fun v => (gOpt MR MT v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (gOpt MR MT v).isSome)
           (push (.inl .xStk) (fun v => (gOpt MR MT v).getD false) <|
            push (.inl .nStk) (fun _ => true) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseX))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .saveA)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .saveA =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .aStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .saveA))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 0 ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 2: compare `|y| ≤ p.eval |x|`, drain leftover `pStk`, restore `yStk`, call Horner 1 (`M`)
  | .inl .cmpY =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp1) (fun v => (gOpt MR MT v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt MR MT v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpY))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP0))
  | .inl .drainP0 =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainP0))
      (load (fun _ => .inl none) (goto fun _ => .inl .restY))
  | .inl .restY =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .yStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restY))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 1 ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 3: save `1^M` on `mStk`, drain `nStk`, build `v = delimit x ++ y` onto `vStk = v.reverse` & `nStk = 1^|v|`
  | .inl .saveM =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .mStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .saveM))
      (load (fun _ => .inl none) (goto fun _ => .inl .drainN0))
  | .inl .drainN0 =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl .drainN0))
      (load (fun _ => .inl none) (goto fun _ => .inl .buildVY))
  | .inl .buildVY =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp1) (fun v => (gOpt MR MT v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildVY))
      (push (.inl .tmp1) (fun _ => false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildVX))
  | .inl .buildVX =>
    pop (.inl .xStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp1) (fun v => (gOpt MR MT v).getD false) <|
       push (.inl .tmp1) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildVX))
      (load (fun _ => .inl none) (goto fun _ => .inl .revV))
  | .inl .revV =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .vStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revV))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd 2 ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 4: greedy loop (`pStk` holds remaining steps `K`)
  | .inl .greedyLoop =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .flagStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qCopyM true)))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitMRZ))
  -- Query builder for `bitEncode (a, padQuery M v (pre ++ [bit]))` onto `MT.tm.k₀`
  | .inl (.qCopyM bit) =>
    pop (.inl .mStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qCopyM bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestM bit)))
  | .inl (.qRestM bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .mStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestM bit)))
      (pop (.inl .tmp1) (fun _ _ => .inl none) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       goto fun _ => .inl (.qSubV bit))
  | .inl (.qSubV bit) =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt MR MT v).getD false) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       goto fun _ => .inl (.qSubV bit))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestVSub bit)))
  | .inl (.qRestVSub bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .vStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestVSub bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qSubZ bit)))
  | .inl (.qSubZ bit) =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt MR MT v).getD false) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       pop (.inl .tmp1) (fun _ _ => .inl none) <|
       goto fun _ => .inl (.qSubZ bit))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestZSub bit)))
  | .inl (.qRestZSub bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .zStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestZSub bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qEmitPad bit)))
  | .inl (.qEmitPad bit) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitPad bit)))
      (push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun bit) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitZ bit)))
  | .inl (.qEmitZ bit) =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt MR MT v).getD false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun v => MT.inputAlphabet.invFun ((gOpt MR MT v).getD false)) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitZ bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestZ bit)))
  | .inl (.qRestZ bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .zStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestZ bit)))
      (push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitV bit)))
  | .inl (.qEmitV bit) =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt MR MT v).getD false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun v => MT.inputAlphabet.invFun ((gOpt MR MT v).getD false)) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitV bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestV bit)))
  | .inl (.qRestV bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .vStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestV bit)))
      (push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitA bit)))
  | .inl (.qEmitA bit) =>
    pop (.inl .aStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp2) (fun v => (gOpt MR MT v).getD false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun false) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun v => MT.inputAlphabet.invFun ((gOpt MR MT v).getD false)) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       push (.inr (.inr MT.tm.k₀)) (fun _ => MT.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qEmitA bit)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.qRestA bit)))
  | .inl (.qRestA bit) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .aStk) (fun v => (gOpt MR MT v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.qRestA bit)))
      (load (fun _ => .inr (.inr MT.tm.initialState)) (goto fun _ => .inr (.inr MT.tm.main)))
  | .inl .afterMT =>
    pop (.inr (.inr MT.tm.k₁)) (fun _ o => .inl (o.map MT.outputAlphabet.toFun)) <|
    branch (fun v => (gOpt MR MT v).getD false)
      (pop (.inl .flagStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt MR MT v).getD false)
         (push (.inl .zStk) (fun _ => true) <|
          load (fun _ => .inl none) (goto fun _ => .inl .greedyLoop))
         (push (.inl .zStk) (fun _ => false) <|
          load (fun _ => .inl none) (goto fun _ => .inl .greedyLoop)))
      (pop (.inl .flagStk) (fun _ o => .inl o) <|
       branch (fun v => (gOpt MR MT v).getD false)
         (push (.inl .flagStk) (fun _ => false) <|
          load (fun _ => .inl none) (goto fun _ => .inl (.qCopyM false)))
         (load (fun _ => .inl none) (goto fun _ => .inl .greedyLoop)))
  -- Phase 5: emit `bitEncode (v, z)` onto `MR.tm.k₀`, run lifted `MR`, drain and halt
  | .inl .emitMRZ =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr (.inl MR.tm.k₀)) (fun v => MR.inputAlphabet.invFun ((gOpt MR MT v).getD false)) <|
       push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRZ))
      (push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRV))
  | .inl .emitMRV =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr (.inl MR.tm.k₀)) (fun v => MR.inputAlphabet.invFun ((gOpt MR MT v).getD false)) <|
       push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr (.inl MR.tm.k₀)) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRV))
      (load (fun _ => .inr (.inl MR.tm.initialState)) (goto fun _ => .inr (.inl MR.tm.main)))
  | .inl .afterMR =>
    pop (.inr (.inl MR.tm.k₁)) (fun _ o => .inl (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (gOpt MR MT v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  -- Shared unary Horner evaluator for `gHornerPoly p c`
  | .inl (.hAdd c j) =>
    pushTruesG p MR MT .pStk ((gHornerPoly p c).coeff (gd p - j.val)) <|
    if h : j.val < gd p then
      load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove c ⟨j.val, h⟩))
    else
      load (fun _ => .inl none) (goto fun _ => .inl (gHornerRetLab (gd p) c))
  | .inl (.hMulMove c j) =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter c j)))
  | .inl (.hMulOuter c j) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd c ⟨j.val + 1, by omega⟩)))
  | .inl (.hMulCopy c j) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .pStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest c j)))
  | .inl (.hMulRest c j) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest c j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter c j)))
  -- Drain all 12 working stacks and halt with `res`
  | .inl (.drainAll res idx) =>
    pop (.inl (gpkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (gOpt MR MT v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 11 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private noncomputable def greedyTM : FinTM2 where
  K := GK MR MT
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := GΓ MR MT
  Λ := GΛ p MR MT
  main := .inl .decodeU
  σ := Gσ MR MT
  initialState := .inl none
  m := greedyProg p MR MT

private abbrev GCfg := TM2.Cfg (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT)

private def mkGStk (st : GPreStks)
    (sr : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    ∀ k : GK MR MT, List (GΓ MR MT k)
  | .inl k => st.get k
  | .inr (.inl k) => sr k
  | .inr (.inr k) => sm k

private def empMR : ∀ k : MR.tm.K, List (MR.tm.Γ k) := fun _ => []
private def empMT : ∀ k : MT.tm.K, List (MT.tm.Γ k) := fun _ => []

private def mkGCfg (l : Option (GΛ p MR MT)) (v : Gσ MR MT) (st : GPreStks)
    (sr : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (sm : ∀ k : MT.tm.K, List (MT.tm.Γ k)) : GCfg p MR MT :=
  ⟨l, v, mkGStk MR MT st sr sm⟩

@[simp] private lemma mkGStk_inl (st : GPreStks) (sr) (sm) (k : GPK) :
    mkGStk MR MT st sr sm (.inl k) = st.get k := rfl

@[simp] private lemma mkGStk_mr (st : GPreStks) (sr) (sm) (k : MR.tm.K) :
    mkGStk MR MT st sr sm (.inr (.inl k)) = sr k := rfl

@[simp] private lemma mkGStk_mt (st : GPreStks) (sr) (sm) (k : MT.tm.K) :
    mkGStk MR MT st sr sm (.inr (.inr k)) = sm k := rfl

@[simp] private lemma update_mkGStk_inl (st : GPreStks) (sr) (sm) (k : GPK) (val : List Bool) :
    Function.update (mkGStk MR MT st sr sm) (.inl k) val = mkGStk MR MT (st.set k val) sr sm := by
  funext j; rcases j with j | j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]
  · simp [Function.update]

@[simp] private lemma update_mkGStk_mr (st : GPreStks) (sr) (sm) (k : MR.tm.K) (val : List (MR.tm.Γ k)) :
    Function.update (mkGStk MR MT st sr sm) (.inr (.inl k)) val =
    mkGStk MR MT st
      (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sr k val) sm := by
  funext j; rcases j with j | j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]
  · simp [Function.update]

@[simp] private lemma update_mkGStk_mt (st : GPreStks) (sr) (sm) (k : MT.tm.K) (val : List (MT.tm.Γ k)) :
    Function.update (mkGStk MR MT st sr sm) (.inr (.inr k)) val =
    mkGStk MR MT st sr
      (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq sm k val) := by
  funext j; rcases j with j | j | j
  · simp [Function.update]
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private noncomputable def gStepIter (t : ℕ) (cfg : GCfg p MR MT) : Option (GCfg p MR MT) :=
  (fun o => Option.bind o (TM2.step (greedyProg p MR MT)))^[t] (some cfg)

private lemma gStepIter_succ (t : ℕ) (cfg cfg' : GCfg p MR MT)
    (h : TM2.step (greedyProg p MR MT) cfg = some cfg') :
    gStepIter p MR MT (t + 1) cfg = gStepIter p MR MT t cfg' := by
  unfold gStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma gStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : GCfg p MR MT} {res : Option (GCfg p MR MT)}
    (h1 : gStepIter p MR MT t1 cfg = some cfg1) (h2 : gStepIter p MR MT t2 cfg1 = res) :
    gStepIter p MR MT (t1 + t2) cfg = res := by
  unfold gStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesG (k : GPK) (n : ℕ)
    (s : TM2.Stmt (GΓ MR MT) (GΛ p MR MT) (Gσ MR MT))
    (v : Gσ MR MT) (st : GPreStks) (sr) (sm) :
    TM2.stepAux (pushTruesG p MR MT k n s) v (mkGStk MR MT st sr sm) =
    TM2.stepAux s v (mkGStk MR MT (st.set k (List.replicate n true ++ st.get k)) sr sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesG, List.replicate_zero, List.nil_append, GPreStks.set_get_self]
  | succ n ih =>
    simp only [pushTruesG, TM2.stepAux, mkGStk_inl, update_mkGStk_inl]
    rw [ih]
    simp only [GPreStks.get_set_self, GPreStks.set_set_self, replicate_true_append_cons]

private def liftMRCfg (st : GPreStks) (cfg : MR.tm.Cfg) : GCfg p MR MT :=
  match cfg.l with
  | some l => mkGCfg p MR MT (some (.inr (.inl l))) (.inr (.inl cfg.var)) st cfg.stk (empMT MT)
  | none => mkGCfg p MR MT (some (.inl .afterMR)) (.inl none) st cfg.stk (empMT MT)

private def liftMTCfg (st : GPreStks) (cfg : MT.tm.Cfg) : GCfg p MR MT :=
  match cfg.l with
  | some l => mkGCfg p MR MT (some (.inr (.inr l))) (.inr (.inr cfg.var)) st (empMR MR) cfg.stk
  | none => mkGCfg p MR MT (some (.inl .afterMT)) (.inl none) st (empMR MR) cfg.stk

private lemma stepAux_liftMRStmt (st : GPreStks)
    (s : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt p MR MT s) (.inr (.inl v)) (mkGStk MR MT st S (empMT MT)) =
    liftMRCfg p MR MT st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkGStk_mr, update_mkGStk_mr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkGStk_mr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkGStk_mr, update_mkGStk_mr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (S k).tail =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMRStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMRStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkGCfg]
  | halt => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkGCfg]

private lemma stepAux_liftMTStmt (st : GPreStks)
    (s : TM2.Stmt MT.tm.Γ MT.tm.Λ MT.tm.σ)
    (v : MT.tm.σ) (S : ∀ k : MT.tm.K, List (MT.tm.Γ k)) :
    TM2.stepAux (liftMTStmt p MR MT s) (.inr (.inr v)) (mkGStk MR MT st (empMR MR) S) =
    liftMTCfg p MR MT st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkGStk_mt, update_mkGStk_mt]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkGStk_mt]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMTStmt, TM2.stepAux, mkGStk_mt, update_mkGStk_mt]
    have hfun : @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq S k (S k).tail =
        @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) (Classical.decEq MT.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMTStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftMTStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMTStmt, TM2.stepAux, liftMTCfg, mkGCfg]
  | halt => simp [liftMTStmt, TM2.stepAux, liftMTCfg, mkGCfg]

private lemma run_MR_iter (st : GPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MR.tm.Cfg),
      (fun o => Option.bind o MR.tm.step)^[t] (some cfg) = some cfg' →
      gStepIter p MR MT t (liftMRCfg p MR MT st cfg) = some (liftMRCfg p MR MT st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MR.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MR.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MR.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (greedyProg p MR MT) (liftMRCfg p MR MT st ⟨some l, v, S⟩) =
            some (liftMRCfg p MR MT st cfg1) := by
          simp only [liftMRCfg, TM2.step, greedyProg, mkGCfg]
          rw [stepAux_liftMRStmt]
          have hst' : some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [gStepIter_succ p MR MT t _ _ hstep]
        exact ih cfg1 cfg' h

private lemma run_MT_iter (st : GPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MT.tm.Cfg),
      (fun o => Option.bind o MT.tm.step)^[t] (some cfg) = some cfg' →
      gStepIter p MR MT t (liftMTCfg p MR MT st cfg) = some (liftMTCfg p MR MT st cfg') := by
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MT.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MT.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MT.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (greedyProg p MR MT) (liftMTCfg p MR MT st ⟨some l, v, S⟩) =
            some (liftMTCfg p MR MT st cfg1) := by
          simp only [liftMTCfg, TM2.step, greedyProg, mkGCfg]
          rw [stepAux_liftMTStmt]
          have hst' : some (TM2.stepAux (MT.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [gStepIter_succ p MR MT t _ _ hstep]
        exact ih cfg1 cfg' h


private lemma run_drainOne (res : Bool) (idx : Fin 12) :
    ∀ (l : List Bool) (st : GPreStks),
      st.get (gpkOfFin idx) = l →
      gStepIter p MR MT l.length
        (mkGCfg p MR MT (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (gpkOfFin idx) []) (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro st hget
    have hset : st.set (gpkOfFin idx) [] = st := by rw [← hget, GPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st hget
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (gpkOfFin idx) t) (empMR MR) (empMT MT)) := by
      simp only [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, mkGStk_inl, update_mkGStk_inl,
        hget, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
    rw [List.length_cons, gStepIter_succ p MR MT t.length _ _ hst]
    have hrec := ih (st.set (gpkOfFin idx) t) (GPreStks.get_set_self st _ t)
    simpa only [GPreStks.set_set_self] using hrec

private lemma step_drainNext (res : Bool) (idx : Fin 12) (h : idx.val < 11) (st : GPreStks)
    (hget : st.get (gpkOfFin idx) = []) :
    gStepIter p MR MT 1
      (mkGCfg p MR MT (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR) (empMT MT)) =
    some (mkGCfg p MR MT (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      st (empMR MR) (empMT MT)) := by
  refine gStepIter_succ p MR MT 0 _ _ ?_
  have hset : st.set (gpkOfFin idx) [] = st := by rw [← hget, GPreStks.set_get_self]
  simp only [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, mkGStk_inl, update_mkGStk_inl,
    hget, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, dif_pos h, hset]

private lemma run_drainAll (res : Bool) (st : GPreStks) (hout : st.out = []) :
    gStepIter p MR MT (st.totalLen + 12)
      (mkGCfg p MR MT (some (.inl (.drainAll res 0))) (.inl none) st (empMR MR) (empMT MT)) =
    some (haltList (greedyTM p MR MT) (List.map (Equiv.refl Bool).invFun [res])) := by
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, sout⟩
  dsimp only at hout; subst hout
  let st0 : GPreStks :=
    { inp := s0, xStk := s1, aStk := s2, yStk := s3, vStk := s4, zStk := s5,
      nStk := s6, pStk := s7, mStk := s8, flagStk := s9, tmp1 := s10, tmp2 := s11, out := [] }
  let st1 : GPreStks := { st0 with inp := [] }
  let st2 : GPreStks := { st1 with xStk := [] }
  let st3 : GPreStks := { st2 with aStk := [] }
  let st4 : GPreStks := { st3 with yStk := [] }
  let st5 : GPreStks := { st4 with vStk := [] }
  let st6 : GPreStks := { st5 with zStk := [] }
  let st7 : GPreStks := { st6 with nStk := [] }
  let st8 : GPreStks := { st7 with pStk := [] }
  let st9 : GPreStks := { st8 with mStk := [] }
  let st10 : GPreStks := { st9 with flagStk := [] }
  let st11 : GPreStks := { st10 with tmp1 := [] }
  have d0 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨0, by decide⟩ s0 st0 rfl)
    (step_drainNext p MR MT res ⟨0, by decide⟩ (by decide) st1 rfl)
  have d1 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨1, by decide⟩ s1 st1 rfl)
    (step_drainNext p MR MT res ⟨1, by decide⟩ (by decide) st2 rfl)
  have d2 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨2, by decide⟩ s2 st2 rfl)
    (step_drainNext p MR MT res ⟨2, by decide⟩ (by decide) st3 rfl)
  have d3 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨3, by decide⟩ s3 st3 rfl)
    (step_drainNext p MR MT res ⟨3, by decide⟩ (by decide) st4 rfl)
  have d4 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨4, by decide⟩ s4 st4 rfl)
    (step_drainNext p MR MT res ⟨4, by decide⟩ (by decide) st5 rfl)
  have d5 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨5, by decide⟩ s5 st5 rfl)
    (step_drainNext p MR MT res ⟨5, by decide⟩ (by decide) st6 rfl)
  have d6 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨6, by decide⟩ s6 st6 rfl)
    (step_drainNext p MR MT res ⟨6, by decide⟩ (by decide) st7 rfl)
  have d7 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨7, by decide⟩ s7 st7 rfl)
    (step_drainNext p MR MT res ⟨7, by decide⟩ (by decide) st8 rfl)
  have d8 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨8, by decide⟩ s8 st8 rfl)
    (step_drainNext p MR MT res ⟨8, by decide⟩ (by decide) st9 rfl)
  have d9 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨9, by decide⟩ s9 st9 rfl)
    (step_drainNext p MR MT res ⟨9, by decide⟩ (by decide) st10 rfl)
  have d10 := gStepIter_trans p MR MT
    (run_drainOne p MR MT res ⟨10, by decide⟩ s10 st10 rfl)
    (step_drainNext p MR MT res ⟨10, by decide⟩ (by decide) st11 rfl)
  have d11a := run_drainOne p MR MT res ⟨11, by decide⟩ s11 st11 rfl
  have d11b : gStepIter p MR MT 1
      (mkGCfg p MR MT (some (.inl (.drainAll res ⟨11, by decide⟩))) (.inl none)
        {} (empMR MR) (empMT MT)) =
      some (haltList (greedyTM p MR MT) (List.map (Equiv.refl Bool).invFun [res])) := by
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp only [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, mkGStk_inl, update_mkGStk_inl,
      gpkOfFin, GPreStks.get, GPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, greedyTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j | j
    · cases j <;> rfl
    · rfl
    · rfl
  have d11 := gStepIter_trans p MR MT d11a d11b
  have c1 := gStepIter_trans p MR MT d0 d1
  have c2 := gStepIter_trans p MR MT c1 d2
  have c3 := gStepIter_trans p MR MT c2 d3
  have c4 := gStepIter_trans p MR MT c3 d4
  have c5 := gStepIter_trans p MR MT c4 d5
  have c6 := gStepIter_trans p MR MT c5 d6
  have c7 := gStepIter_trans p MR MT c6 d7
  have c8 := gStepIter_trans p MR MT c7 d8
  have c9 := gStepIter_trans p MR MT c8 d9
  have c10 := gStepIter_trans p MR MT c9 d10
  have c11 := gStepIter_trans p MR MT c10 d11
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) + (s7.length + 1) +
        (s8.length + 1) + (s9.length + 1) + (s10.length + 1) + (s11.length + 1) =
      st0.totalLen + 12 := by
    dsimp only [st0, GPreStks.totalLen]; omega
  rw [← hsum]; exact c11

private lemma run_decodeU :
    ∀ (u y acc : List Bool),
      gStepIter p MR MT (u.length + 1)
        (mkGCfg p MR MT (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode u) ++ bitEncode y, tmp1 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .decodeY)) (.inl none)
        { inp := bitEncode y, tmp1 := u.reverse ++ acc } (empMR MR) (empMT MT)) := by
  intro u; induction u with
  | nil =>
    intro y acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, delimit_bitEncode_nil,
      GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro y acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode (b :: t)) ++ bitEncode y, tmp1 := acc }
          (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode t) ++ bitEncode y, tmp1 := b :: acc }
        (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, delimit_bitEncode_cons,
        GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih y (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeY :
    ∀ (y uAcc yAcc : List Bool),
      gStepIter p MR MT (y.length + 1)
        (mkGCfg p MR MT (some (.inl .decodeY)) (.inl none)
          { inp := bitEncode y, yStk := yAcc, tmp1 := uAcc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .revU)) (.inl none)
        { inp := [], yStk := y.reverse ++ yAcc, tmp1 := uAcc } (empMR MR) (empMT MT)) := by
  intro y; induction y with
  | nil =>
    intro uAcc yAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, bitEncode_list_nil,
      GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro uAcc yAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .decodeY)) (.inl none)
          { inp := bitEncode (b :: t), yStk := yAcc, tmp1 := uAcc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .decodeY)) (.inl none)
        { inp := bitEncode t, yStk := b :: yAcc, tmp1 := uAcc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, bitEncode_list_cons,
        GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih uAcc (b :: yAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revU :
    ∀ (l acc yStk : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .revU)) (.inl none)
          { inp := acc, yStk := yStk, tmp1 := l } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
        { inp := l.reverse ++ acc, yStk := yStk, tmp1 := [] } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc yStk
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc yStk
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .revU)) (.inl none)
          { inp := acc, yStk := yStk, tmp1 := b :: t } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .revU)) (.inl none)
        { inp := b :: acc, yStk := yStk, tmp1 := t } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) yStk]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseX :
    ∀ (u yStk xAcc nAcc : List Bool),
      match undelimit u with
      | none =>
        ∃ (t : ℕ) (st : GPreStks),
          t ≤ u.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ u.length + yStk.length + xAcc.length + nAcc.length ∧
          gStepIter p MR MT t
            (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
              { inp := u, xStk := xAcc, yStk := yStk, nStk := nAcc } (empMR MR) (empMT MT)) =
          some (mkGCfg p MR MT (some (.inl (.drainAll false 0))) (.inl none) st
            (empMR MR) (empMT MT))
      | some (x, a) =>
        gStepIter p MR MT (x.length + 1)
          (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
            { inp := u, xStk := xAcc, yStk := yStk, nStk := nAcc } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl .saveA)) (.inl none)
          { inp := a, xStk := x.reverse ++ xAcc, yStk := yStk,
            nStk := List.replicate x.length true ++ nAcc } (empMR MR) (empMT MT)) := by
  have haux : ∀ (n : ℕ) (u yStk xAcc nAcc : List Bool), u.length ≤ n →
      match undelimit u with
      | none =>
        ∃ (t : ℕ) (st : GPreStks),
          t ≤ u.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ u.length + yStk.length + xAcc.length + nAcc.length ∧
          gStepIter p MR MT t
            (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
              { inp := u, xStk := xAcc, yStk := yStk, nStk := nAcc } (empMR MR) (empMT MT)) =
          some (mkGCfg p MR MT (some (.inl (.drainAll false 0))) (.inl none) st
            (empMR MR) (empMT MT))
      | some (x, a) =>
        gStepIter p MR MT (x.length + 1)
          (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
            { inp := u, xStk := xAcc, yStk := yStk, nStk := nAcc } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl .saveA)) (.inl none)
          { inp := a, xStk := x.reverse ++ xAcc, yStk := yStk,
            nStk := List.replicate x.length true ++ nAcc } (empMR MR) (empMT MT)) := by
    intro n; induction n with
    | zero =>
      intro u yStk xAcc nAcc hu
      cases u with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], xStk := xAcc, yStk := yStk, nStk := nAcc }, by simp, rfl,
          by dsimp only [GPreStks.totalLen]; simp; omega, gStepIter_succ p MR MT 0 _ _ ?_⟩
        simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      | cons _ _ => simp at hu
    | succ n ih =>
      intro u yStk xAcc nAcc hu
      cases u with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], xStk := xAcc, yStk := yStk, nStk := nAcc }, by simp, rfl,
          by dsimp only [GPreStks.totalLen]; simp; omega, gStepIter_succ p MR MT 0 _ _ ?_⟩
        simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
            List.length_nil, List.replicate_zero, List.nil_append]
          refine gStepIter_succ p MR MT 0 _ _ ?_
          simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, { inp := [], xStk := xAcc, yStk := yStk, nStk := nAcc }, by simp, rfl,
              by dsimp only [GPreStks.totalLen]; simp; omega, gStepIter_succ p MR MT 0 _ _ ?_⟩
            simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
          | cons c rest =>
            have hst : TM2.step (greedyProg p MR MT)
                (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
                  { inp := true :: c :: rest, xStk := xAcc, yStk := yStk, nStk := nAcc }
                  (empMR MR) (empMT MT)) =
              some (mkGCfg p MR MT (some (.inl .parseX)) (.inl none)
                { inp := rest, xStk := c :: xAcc, yStk := yStk, nStk := true :: nAcc }
                (empMR MR) (empMT MT)) := by
              simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
            have hrec := ih rest yStk (c :: xAcc) (true :: nAcc) (by simp at hu; omega)
            have hu1 : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun pr => (c :: pr.1, pr.2)) := rfl
            rw [hu1]
            cases hr : undelimit rest with
            | none =>
              rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, st, ht, hout, hlen, hrun⟩
              refine ⟨t + 1, st, by simp; omega, hout, by simp at hlen ⊢; omega, ?_⟩
              rw [gStepIter_succ p MR MT t _ _ hst]; exact hrun
            | some pr =>
              rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, gStepIter_succ p MR MT (pr.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
                replicate_true_append_cons]
  exact fun u yStk xAcc nAcc => haux u.length u yStk xAcc nAcc (le_refl _)

private lemma run_saveA (st : GPreStks) :
    ∀ (a aAcc : List Bool),
      gStepIter p MR MT (a.length + 1)
        (mkGCfg p MR MT (some (.inl .saveA)) (.inl none)
          { st with
            inp := a
            aStk := aAcc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hAdd 0 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with
          inp := []
          aStk := a.reverse ++ aAcc } (empMR MR) (empMT MT)) := by
  intro a; induction a with
  | nil =>
    intro aAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro aAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .saveA)) (.inl none)
          { st with
            inp := b :: t
            aStk := aAcc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .saveA)) (.inl none)
        { st with
          inp := t
          aStk := b :: aAcc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: aAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_hMulMove (c : Fin 3) (j : Fin (gd p)) (st : GPreStks) :
    ∀ (k m : ℕ),
      gStepIter p MR MT (k + 1)
        (mkGCfg p MR MT (some (.inl (.hMulMove c j))) (.inl none)
          { st with
            pStk := List.replicate k true
            tmp1 := List.replicate m true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulOuter c j))) (.inl none)
        { st with
          pStk := []
          tmp1 := List.replicate (k + m) true } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    intro m; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro m
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.hMulMove c j))) (.inl none)
          { st with
            pStk := List.replicate (k + 1) true
            tmp1 := List.replicate m true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulMove c j))) (.inl none)
        { st with
          pStk := List.replicate k true
          tmp1 := List.replicate (m + 1) true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst, ih (m + 1)]
    rw [show k + (m + 1) = k + 1 + m by omega]

private lemma run_hMulCopy (c : Fin 3) (j : Fin (gd p)) (st : GPreStks) :
    ∀ (n a b : ℕ),
      gStepIter p MR MT (n + 1)
        (mkGCfg p MR MT (some (.inl (.hMulCopy c j))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate a true
            tmp2 := List.replicate b true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulRest c j))) (.inl none)
        { st with
          nStk := []
          pStk := List.replicate (n + a) true
          tmp2 := List.replicate (n + b) true } (empMR MR) (empMT MT)) := by
  intro n; induction n with
  | zero =>
    intro a b; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ n ih =>
    intro a b
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.hMulCopy c j))) (.inl none)
          { st with
            nStk := List.replicate (n + 1) true
            pStk := List.replicate a true
            tmp2 := List.replicate b true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulCopy c j))) (.inl none)
        { st with
          nStk := List.replicate n true
          pStk := List.replicate (a + 1) true
          tmp2 := List.replicate (b + 1) true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, gStepIter_succ p MR MT (n + 1) _ _ hst,
      ih (a + 1) (b + 1)]
    rw [show n + (a + 1) = n + 1 + a by omega, show n + (b + 1) = n + 1 + b by omega]

private lemma run_hMulRest (c : Fin 3) (j : Fin (gd p)) (st : GPreStks) :
    ∀ (n a : ℕ),
      gStepIter p MR MT (n + 1)
        (mkGCfg p MR MT (some (.inl (.hMulRest c j))) (.inl none)
          { st with
            nStk := List.replicate a true
            tmp2 := List.replicate n true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulOuter c j))) (.inl none)
        { st with
          nStk := List.replicate (n + a) true
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro n; induction n with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ n ih =>
    intro a
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.hMulRest c j))) (.inl none)
          { st with
            nStk := List.replicate a true
            tmp2 := List.replicate (n + 1) true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulRest c j))) (.inl none)
        { st with
          nStk := List.replicate (a + 1) true
          tmp2 := List.replicate n true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, gStepIter_succ p MR MT (n + 1) _ _ hst, ih (a + 1)]
    rw [show n + (a + 1) = n + 1 + a by omega]

private lemma run_hMulOuter (c : Fin 3) (j : Fin (gd p)) (st : GPreStks) (n : ℕ) :
    ∀ (k a : ℕ),
      gStepIter p MR MT (k * (2 * n + 3) + 1)
        (mkGCfg p MR MT (some (.inl (.hMulOuter c j))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate a true
            tmp1 := List.replicate k true
            tmp2 := [] } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hAdd c ⟨j.val + 1, by omega⟩))) (.inl none)
        { st with
          nStk := List.replicate n true
          pStk := List.replicate (k * n + a) true
          tmp1 := []
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    intro a; simp only [Nat.zero_mul, zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro a
    have hstep1 : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.hMulOuter c j))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate a true
            tmp1 := List.replicate (k + 1) true
            tmp2 := [] } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hMulCopy c j))) (.inl none)
        { st with
          nStk := List.replicate n true
          pStk := List.replicate a true
          tmp1 := List.replicate k true
          tmp2 := [] } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    have hcopy := run_hMulCopy p MR MT c j { st with tmp1 := List.replicate k true } n a 0
    simp only [add_zero, List.replicate_zero] at hcopy
    have hrest := run_hMulRest p MR MT c j
      { st with
        pStk := List.replicate (n + a) true
        tmp1 := List.replicate k true } n 0
    simp only [add_zero, List.replicate_zero] at hrest
    have h1 : gStepIter p MR MT 1 _ = some _ := gStepIter_succ p MR MT 0 _ _ hstep1
    have hiter := gStepIter_trans p MR MT (gStepIter_trans p MR MT h1 hcopy) hrest
    have hfull := gStepIter_trans p MR MT hiter (ih (n + a))
    have ht : 1 + (n + 1) + (n + 1) + (k * (2 * n + 3) + 1) = (k + 1) * (2 * n + 3) + 1 := by ring
    have ha : k * n + (n + a) = (k + 1) * n + a := by ring
    rw [ht, ha] at hfull
    exact hfull

private lemma run_horner_from (c : Fin 3) (st : GPreStks) (n : ℕ) :
    ∀ (rem j : ℕ) (_ : j + rem = gd p + 1) (hjle : j < gd p + 1),
      ∃ t ≤ rem * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3),
        gStepIter p MR MT t
          (mkGCfg p MR MT (some (.inl (.hAdd c ⟨j, hjle⟩))) (.inl none)
            { st with
              nStk := List.replicate n true
              pStk := List.replicate (hornerAcc (gHornerPoly p c) (gd p) n j * n) true
              tmp1 := []
              tmp2 := [] } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl (gHornerRetLab (gd p) c))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate ((gHornerPoly p c).eval n) true
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro rem; induction rem with
  | zero =>
    intro j hj hjle; omega
  | succ rem ih =>
    intro j _hj hjle
    set acc1 := hornerAcc (gHornerPoly p c) (gd p) n (j + 1)
    have hacc1_eq : (gHornerPoly p c).coeff (gd p - j) +
        hornerAcc (gHornerPoly p c) (gd p) n j * n = acc1 := by
      dsimp only [acc1, hornerAcc]; omega
    by_cases hlt : j < gd p
    · have hadd : TM2.step (greedyProg p MR MT)
          (mkGCfg p MR MT (some (.inl (.hAdd c ⟨j, hjle⟩))) (.inl none)
            { st with
              nStk := List.replicate n true
              pStk := List.replicate (hornerAcc (gHornerPoly p c) (gd p) n j * n) true
              tmp1 := []
              tmp2 := [] } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl (.hMulMove c ⟨j, hlt⟩))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate acc1 true
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) := by
        simp only [TM2.step, greedyProg, stepAux_pushTruesG, dif_pos hlt, TM2.stepAux, mkGCfg,
          GPreStks.get, GPreStks.set, List.replicate_append_replicate, hacc1_eq]
      have h1 : gStepIter p MR MT 1 _ = some _ := gStepIter_succ p MR MT 0 _ _ hadd
      have hmove := run_hMulMove p MR MT c ⟨j, hlt⟩
        { st with
          nStk := List.replicate n true
          tmp2 := [] } acc1 0
      simp only [add_zero, List.replicate_zero] at hmove
      have houter := run_hMulOuter p MR MT c ⟨j, hlt⟩ st n acc1 0
      simp only [add_zero, List.replicate_zero] at houter
      have hstep := gStepIter_trans p MR MT (gStepIter_trans p MR MT h1 hmove) houter
      obtain ⟨t_rem, ht_rem, hrun_rem⟩ := ih (j + 1) (by omega) (by omega)
      have hj_eq : (⟨(⟨j, hlt⟩ : Fin (gd p)).val + 1, by omega⟩ : Fin (gd p + 1)) =
          ⟨j + 1, by omega⟩ := rfl
      rw [hj_eq] at hstep
      have hfull := gStepIter_trans p MR MT hstep hrun_rem
      have hacc1_le : acc1 ≤ (gHornerPoly p c).eval (n + 1) :=
        hornerAcc_le_eval_succ (gHornerPoly p c) (gd p) n (j + 1)
          (gHornerPoly_deg_le p c) (by omega)
      refine ⟨1 + (acc1 + 1) + (acc1 * (2 * n + 3) + 1) + t_rem, ?_, hfull⟩
      have hmul : acc1 * (2 * n + 4) ≤ (gHornerPoly p c).eval (n + 1) * (2 * n + 4) :=
        Nat.mul_le_mul_right _ hacc1_le
      calc 1 + (acc1 + 1) + (acc1 * (2 * n + 3) + 1) + t_rem
          = (acc1 * (2 * n + 4) + 3) + t_rem := by ring
        _ ≤ ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3) +
              rem * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3) :=
            Nat.add_le_add (Nat.add_le_add_right hmul 3) ht_rem
        _ = (rem + 1) * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3) := by ring
    · have hj_eq : j = gd p := by omega
      have hfull_acc : acc1 = (gHornerPoly p c).eval n := by
        dsimp only [acc1]; rw [hj_eq]
        exact hornerAcc_full (gHornerPoly p c) (gd p) n (gHornerPoly_deg_le p c)
      have hadd : TM2.step (greedyProg p MR MT)
          (mkGCfg p MR MT (some (.inl (.hAdd c ⟨j, hjle⟩))) (.inl none)
            { st with
              nStk := List.replicate n true
              pStk := List.replicate (hornerAcc (gHornerPoly p c) (gd p) n j * n) true
              tmp1 := []
              tmp2 := [] } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl (gHornerRetLab (gd p) c))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := List.replicate ((gHornerPoly p c).eval n) true
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) := by
        simp only [TM2.step, greedyProg, stepAux_pushTruesG, dif_neg hlt, TM2.stepAux, mkGCfg,
          GPreStks.get, GPreStks.set, List.replicate_append_replicate, hacc1_eq, hfull_acc]
      refine ⟨1, ?_, gStepIter_succ p MR MT 0 _ _ hadd⟩
      have hge3 : 1 ≤ (gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3 := by omega
      have hmul : 1 * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3) ≤
          (rem + 1) * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

private lemma run_horner (c : Fin 3) (st : GPreStks) (n : ℕ) :
    ∃ t ≤ (gd p + 1) * ((gHornerPoly p c).eval (n + 1) * (2 * n + 4) + 3),
      gStepIter p MR MT t
        (mkGCfg p MR MT (some (.inl (.hAdd c ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { st with
            nStk := List.replicate n true
            pStk := []
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (gHornerRetLab (gd p) c))) (.inl none)
        { st with
          nStk := List.replicate n true
          pStk := List.replicate ((gHornerPoly p c).eval n) true
          tmp1 := []
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  have h := run_horner_from p MR MT c st n (gd p + 1) 0 (by omega) (Nat.zero_lt_succ _)
  simpa only [hornerAcc, Nat.zero_mul, List.replicate_zero] using h

private lemma run_cmpY_le (st : GPreStks) :
    ∀ (y yAcc : List Bool) (k : ℕ), y.length ≤ k →
      gStepIter p MR MT (y.length + 1)
        (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
          { st with
            yStk := y
            pStk := List.replicate k true
            tmp1 := yAcc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .drainP0)) (.inl none)
        { st with
          yStk := []
          pStk := List.replicate (k - y.length) true
          tmp1 := y.reverse ++ yAcc } (empMR MR) (empMT MT)) := by
  intro y; induction y with
  | nil =>
    intro yAcc k _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro yAcc k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons]
      have hst : TM2.step (greedyProg p MR MT)
          (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
            { st with
              yStk := b :: t
              pStk := List.replicate (k + 1) true
              tmp1 := yAcc } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
          { st with
            yStk := t
            pStk := List.replicate k true
            tmp1 := b :: yAcc } (empMR MR) (empMT MT)) := by
        simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: yAcc) k (by simp at hk; omega)]
      simp only [Nat.succ_sub_succ_eq_sub, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma run_cmpY_gt (st : GPreStks) :
    ∀ (k : ℕ) (y yAcc : List Bool), k < y.length →
      ∃ st' : GPreStks,
        st'.out = st.out ∧
        st'.totalLen ≤ st.totalLen + y.length + yAcc.length ∧
        gStepIter p MR MT (k + 1)
          (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
            { st with
              yStk := y
              pStk := List.replicate k true
              tmp1 := yAcc } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl (.drainAll true 0))) (.inl none) st'
          (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    intro y yAcc hk
    cases y with
    | nil => simp at hk
    | cons b t =>
      refine ⟨{ st with
                yStk := t
                pStk := []
                tmp1 := b :: yAcc }, rfl, ?_, gStepIter_succ p MR MT 0 _ _ ?_⟩
      · dsimp only [GPreStks.totalLen]; simp; omega
      · simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro y yAcc hk
    cases y with
    | nil => simp at hk
    | cons b t =>
      have hst : TM2.step (greedyProg p MR MT)
          (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
            { st with
              yStk := b :: t
              pStk := List.replicate (k + 1) true
              tmp1 := yAcc } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl .cmpY)) (.inl none)
          { st with
            yStk := t
            pStk := List.replicate k true
            tmp1 := b :: yAcc } (empMR MR) (empMT MT)) := by
        simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout', hlen', hrun'⟩ := ih t (b :: yAcc) (by simp at hk; omega)
      refine ⟨st', hout', by simp at hlen' ⊢; omega, ?_⟩
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst]
      exact hrun'

private lemma run_drainP0 (st : GPreStks) :
    ∀ k : ℕ,
      gStepIter p MR MT (k + 1)
        (mkGCfg p MR MT (some (.inl .drainP0)) (.inl none)
          { st with
            pStk := List.replicate k true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .restY)) (.inl none)
        { st with
          pStk := [] } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .drainP0)) (.inl none)
          { st with
            pStk := List.replicate (k + 1) true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .drainP0)) (.inl none)
        { st with
          pStk := List.replicate k true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst, ih]

private lemma run_restY (st : GPreStks) :
    ∀ (l acc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .restY)) (.inl none)
          { st with
            yStk := acc
            tmp1 := l } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hAdd 1 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with
          yStk := l.reverse ++ acc
          tmp1 := [] } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .restY)) (.inl none)
          { st with
            yStk := acc
            tmp1 := b :: t } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .restY)) (.inl none)
        { st with
          yStk := b :: acc
          tmp1 := t } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_saveM (st : GPreStks) :
    ∀ (k m : ℕ),
      gStepIter p MR MT (k + 1)
        (mkGCfg p MR MT (some (.inl .saveM)) (.inl none)
          { st with
            pStk := List.replicate k true
            mStk := List.replicate m true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .drainN0)) (.inl none)
        { st with
          pStk := []
          mStk := List.replicate (k + m) true } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    intro m; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    intro m
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .saveM)) (.inl none)
          { st with
            pStk := List.replicate (k + 1) true
            mStk := List.replicate m true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .saveM)) (.inl none)
        { st with
          pStk := List.replicate k true
          mStk := List.replicate (m + 1) true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst, ih (m + 1)]
    rw [show k + (m + 1) = k + 1 + m by omega]

private lemma run_drainN0 (st : GPreStks) :
    ∀ k : ℕ,
      gStepIter p MR MT (k + 1)
        (mkGCfg p MR MT (some (.inl .drainN0)) (.inl none)
          { st with
            nStk := List.replicate k true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .buildVY)) (.inl none)
        { st with
          nStk := [] } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ k ih =>
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .drainN0)) (.inl none)
          { st with
            nStk := List.replicate (k + 1) true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .drainN0)) (.inl none)
        { st with
          nStk := List.replicate k true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst, ih]

private lemma run_buildVY (st : GPreStks) :
    ∀ (l acc : List Bool) (n : ℕ),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .buildVY)) (.inl none)
          { st with
            yStk := l
            nStk := List.replicate n true
            tmp1 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .buildVX)) (.inl none)
        { st with
          yStk := []
          nStk := List.replicate (l.length + n + 1) true
          tmp1 := false :: (l.reverse ++ acc) } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc n
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, zero_add,
      List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      List.replicate_succ]
  | cons b t ih =>
    intro acc n
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .buildVY)) (.inl none)
          { st with
            yStk := b :: t
            nStk := List.replicate n true
            tmp1 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .buildVY)) (.inl none)
        { st with
          yStk := t
          nStk := List.replicate (n + 1) true
          tmp1 := b :: acc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) (n + 1)]
    rw [show t.length + (n + 1) + 1 = t.length + 1 + n + 1 by omega]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_buildVX (st : GPreStks) :
    ∀ (l acc : List Bool) (n : ℕ),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .buildVX)) (.inl none)
          { st with
            xStk := l
            nStk := List.replicate n true
            tmp1 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .revV)) (.inl none)
        { st with
          xStk := []
          nStk := List.replicate (2 * l.length + n) true
          tmp1 := l.foldl (fun a b => true :: b :: a) acc } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc n
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.mul_zero, zero_add,
      List.foldl_nil]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc n
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .buildVX)) (.inl none)
          { st with
            xStk := b :: t
            nStk := List.replicate n true
            tmp1 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .buildVX)) (.inl none)
        { st with
          xStk := t
          nStk := List.replicate (n + 2) true
          tmp1 := true :: b :: acc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (true :: b :: acc) (n + 2)]
    rw [show 2 * t.length + (n + 2) = 2 * (t.length + 1) + n by omega, List.foldl_cons]

private lemma run_revV (st : GPreStks) :
    ∀ (l acc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .revV)) (.inl none)
          { st with
            vStk := acc
            tmp1 := l } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.hAdd 2 ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with
          vStk := l.reverse ++ acc
          tmp1 := [] } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .revV)) (.inl none)
          { st with
            vStk := acc
            tmp1 := b :: t } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .revV)) (.inl none)
        { st with
          vStk := b :: acc
          tmp1 := t } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma replicate_false_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n false ++ false :: l = List.replicate (n + 1) false ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma foldl_delimit_append (l : List Bool) :
    ∀ (init tail : List Bool),
      l.foldl (fun a b => true :: b :: a) (init ++ tail) =
      l.foldl (fun a b => true :: b :: a) init ++ tail := by
  induction l with
  | nil => intro init tail; rfl
  | cons b t ih =>
    intro init tail
    simp only [List.foldl_cons]
    exact ih (true :: b :: init) tail

private def mtK0Stk (l : List (MT.tm.Γ MT.tm.k₀)) : ∀ k : MT.tm.K, List (MT.tm.Γ k) :=
  @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq (empMT MT) MT.tm.k₀ l

private def mrK0Stk (l : List (MR.tm.Γ MR.tm.k₀)) : ∀ k : MR.tm.K, List (MR.tm.Γ k) :=
  @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq (empMR MR) MR.tm.k₀ l

@[simp] private lemma mtK0Stk_nil : mtK0Stk MT [] = empMT MT := by
  funext k; dsimp only [mtK0Stk, Function.update, empMT]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mrK0Stk_nil : mrK0Stk MR [] = empMR MR := by
  funext k; dsimp only [mrK0Stk, Function.update, empMR]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma mtK0Stk_self (l : List (MT.tm.Γ MT.tm.k₀)) : mtK0Stk MT l MT.tm.k₀ = l := by
  dsimp only [mtK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma mrK0Stk_self (l : List (MR.tm.Γ MR.tm.k₀)) : mrK0Stk MR l MR.tm.k₀ = l := by
  dsimp only [mrK0Stk]; exact Function.update_self _ _ _

@[simp] private lemma update_mtK0Stk (l₁ l₂ : List (MT.tm.Γ MT.tm.k₀)) :
    @Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
      (mtK0Stk MT l₁) MT.tm.k₀ l₂ = mtK0Stk MT l₂ := by
  funext k; dsimp only [mtK0Stk, Function.update]; split_ifs <;> rfl

@[simp] private lemma update_mrK0Stk (l₁ l₂ : List (MR.tm.Γ MR.tm.k₀)) :
    @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
      (mrK0Stk MR l₁) MR.tm.k₀ l₂ = mrK0Stk MR l₂ := by
  funext k; dsimp only [mrK0Stk, Function.update]; split_ifs <;> rfl

private lemma run_qCopyM (bit : Bool) (st : GPreStks) :
    ∀ (m a b : ℕ),
      gStepIter p MR MT (m + 1)
        (mkGCfg p MR MT (some (.inl (.qCopyM bit))) (.inl none)
          { st with
            mStk := List.replicate m true
            tmp1 := List.replicate a true
            tmp2 := List.replicate b true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestM bit))) (.inl none)
        { st with
          mStk := []
          tmp1 := List.replicate (m + a) true
          tmp2 := List.replicate (m + b) true } (empMR MR) (empMT MT)) := by
  intro m; induction m with
  | zero =>
    intro a b; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | succ m ih =>
    intro a b
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qCopyM bit))) (.inl none)
          { st with
            mStk := List.replicate (m + 1) true
            tmp1 := List.replicate a true
            tmp2 := List.replicate b true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qCopyM bit))) (.inl none)
        { st with
          mStk := List.replicate m true
          tmp1 := List.replicate (a + 1) true
          tmp2 := List.replicate (b + 1) true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, gStepIter_succ p MR MT (m + 1) _ _ hst,
      ih (a + 1) (b + 1)]
    rw [show m + (a + 1) = m + 1 + a by omega, show m + (b + 1) = m + 1 + b by omega]

private lemma run_qRestM (bit : Bool) (st : GPreStks) (rem : ℕ) :
    ∀ (m a : ℕ),
      gStepIter p MR MT (m + 1)
        (mkGCfg p MR MT (some (.inl (.qRestM bit))) (.inl none)
          { st with
            mStk := List.replicate a true
            tmp1 := List.replicate (rem + 4) true
            tmp2 := List.replicate m true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qSubV bit))) (.inl none)
        { st with
          mStk := List.replicate (m + a) true
          tmp1 := List.replicate rem true
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro m; induction m with
  | zero =>
    intro a; simp only [zero_add, List.replicate_zero]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      List.replicate_succ]
  | succ m ih =>
    intro a
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestM bit))) (.inl none)
          { st with
            mStk := List.replicate a true
            tmp1 := List.replicate (rem + 4) true
            tmp2 := List.replicate (m + 1) true } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestM bit))) (.inl none)
        { st with
          mStk := List.replicate (a + 1) true
          tmp1 := List.replicate (rem + 4) true
          tmp2 := List.replicate m true } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, gStepIter_succ p MR MT (m + 1) _ _ hst, ih (a + 1)]
    rw [show m + (a + 1) = m + 1 + a by omega]

private lemma run_qSubV (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool) (rem : ℕ),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qSubV bit))) (.inl none)
          { st with
            vStk := l
            tmp1 := List.replicate (rem + 2 * l.length) true
            tmp2 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestVSub bit))) (.inl none)
        { st with
          vStk := []
          tmp1 := List.replicate rem true
          tmp2 := l.reverse ++ acc } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc rem
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.mul_zero, add_zero,
      List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc rem
    rw [List.length_cons, show rem + 2 * (t.length + 1) = (rem + 2 * t.length) + 2 by omega]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qSubV bit))) (.inl none)
          { st with
            vStk := b :: t
            tmp1 := List.replicate ((rem + 2 * t.length) + 2) true
            tmp2 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qSubV bit))) (.inl none)
        { st with
          vStk := t
          tmp1 := List.replicate (rem + 2 * t.length) true
          tmp2 := b :: acc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) rem]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qRestVSub (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qRestVSub bit))) (.inl none)
          { st with
            vStk := acc
            tmp2 := l } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qSubZ bit))) (.inl none)
        { st with
          vStk := l.reverse ++ acc
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestVSub bit))) (.inl none)
          { st with
            vStk := acc
            tmp2 := b :: t } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestVSub bit))) (.inl none)
        { st with
          vStk := b :: acc
          tmp2 := t } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qSubZ (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool) (rem : ℕ),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qSubZ bit))) (.inl none)
          { st with
            zStk := l
            tmp1 := List.replicate (rem + 2 * l.length) true
            tmp2 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestZSub bit))) (.inl none)
        { st with
          zStk := []
          tmp1 := List.replicate rem true
          tmp2 := l.reverse ++ acc } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc rem
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.mul_zero, add_zero,
      List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc rem
    rw [List.length_cons, show rem + 2 * (t.length + 1) = (rem + 2 * t.length) + 2 by omega]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qSubZ bit))) (.inl none)
          { st with
            zStk := b :: t
            tmp1 := List.replicate ((rem + 2 * t.length) + 2) true
            tmp2 := acc } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qSubZ bit))) (.inl none)
        { st with
          zStk := t
          tmp1 := List.replicate (rem + 2 * t.length) true
          tmp2 := b :: acc } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) rem]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qRestZSub (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qRestZSub bit))) (.inl none)
          { st with
            zStk := acc
            tmp2 := l } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qEmitPad bit))) (.inl none)
        { st with
          zStk := l.reverse ++ acc
          tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestZSub bit))) (.inl none)
          { st with
            zStk := acc
            tmp2 := b :: t } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qRestZSub bit))) (.inl none)
        { st with
          zStk := b :: acc
          tmp2 := t } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qEmitPad (bit : Bool) (st : GPreStks) :
    ∀ (k : ℕ) (acc : List Bool),
      gStepIter p MR MT (k + 1)
        (mkGCfg p MR MT (some (.inl (.qEmitPad bit))) (.inl none)
          { st with
            tmp1 := List.replicate k true }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkGCfg p MR MT (some (.inl (.qEmitZ bit))) (.inl none)
        { st with
          tmp1 := [] }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode ([true, bit, false] ++ (List.replicate k false ++ acc)))))) := by
  intro k; induction k with
  | zero =>
    intro acc
    simp only [zero_add, List.replicate_zero, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      bitEncode_list_cons]
  | succ k ih =>
    intro acc
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qEmitPad bit))) (.inl none)
          { st with
            tmp1 := List.replicate (k + 1) true }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkGCfg p MR MT (some (.inl (.qEmitPad bit))) (.inl none)
        { st with
          tmp1 := List.replicate k true }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode (false :: acc))))) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ, bitEncode_list_cons]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, gStepIter_succ p MR MT (k + 1) _ _ hst,
      ih (false :: acc), replicate_false_append_cons]

private lemma run_qEmitZ (bit : Bool) (st : GPreStks) :
    ∀ (l tmpAcc outAcc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qEmitZ bit))) (.inl none)
          { st with
            zStk := l
            tmp2 := tmpAcc }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qRestZ bit))) (.inl none)
        { st with
          zStk := []
          tmp2 := l.reverse ++ tmpAcc }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode (l.foldl (fun a b => true :: b :: a) outAcc))))) := by
  intro l; induction l with
  | nil =>
    intro tmpAcc outAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.foldl_nil]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro tmpAcc outAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qEmitZ bit))) (.inl none)
          { st with
            zStk := b :: t
            tmp2 := tmpAcc }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qEmitZ bit))) (.inl none)
        { st with
          zStk := t
          tmp2 := b :: tmpAcc }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode (true :: b :: outAcc))))) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        bitEncode_list_cons]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: tmpAcc) (true :: b :: outAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]

private lemma run_qRestZ (bit : Bool) (st : GPreStks) :
    ∀ (l acc outAcc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qRestZ bit))) (.inl none)
          { st with
            zStk := acc
            tmp2 := l }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qEmitV bit))) (.inl none)
        { st with
          zStk := l.reverse ++ acc
          tmp2 := [] }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode (false :: outAcc))))) := by
  intro l; induction l with
  | nil =>
    intro acc outAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      bitEncode_list_cons]
  | cons b t ih =>
    intro acc outAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestZ bit))) (.inl none)
          { st with
            zStk := acc
            tmp2 := b :: t }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qRestZ bit))) (.inl none)
        { st with
          zStk := b :: acc
          tmp2 := t }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) outAcc]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qEmitV (bit : Bool) (st : GPreStks) :
    ∀ (l tmpAcc outAcc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qEmitV bit))) (.inl none)
          { st with
            vStk := l
            tmp2 := tmpAcc }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qRestV bit))) (.inl none)
        { st with
          vStk := []
          tmp2 := l.reverse ++ tmpAcc }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode (l.foldl (fun a b => true :: b :: a) outAcc))))) := by
  intro l; induction l with
  | nil =>
    intro tmpAcc outAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.foldl_nil]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro tmpAcc outAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qEmitV bit))) (.inl none)
          { st with
            vStk := b :: t
            tmp2 := tmpAcc }
          (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun (bitEncode outAcc)))) =
      some (mkGCfg p MR MT (some (.inl (.qEmitV bit))) (.inl none)
        { st with
          vStk := t
          tmp2 := b :: tmpAcc }
        (empMR MR) (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode (true :: b :: outAcc))))) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        bitEncode_list_cons]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: tmpAcc) (true :: b :: outAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]

private lemma run_qRestV (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool) (mtAcc : List (MT.tm.Γ MT.tm.k₀)),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qRestV bit))) (.inl none)
          { st with
            vStk := acc
            tmp2 := l } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inl (.qEmitA bit))) (.inl none)
        { st with
          vStk := l.reverse ++ acc
          tmp2 := [] } (empMR MR) (mtK0Stk MT (MT.inputAlphabet.invFun false :: mtAcc))) := by
  intro l; induction l with
  | nil =>
    intro acc mtAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc mtAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestV bit))) (.inl none)
          { st with
            vStk := acc
            tmp2 := b :: t } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inl (.qRestV bit))) (.inl none)
        { st with
          vStk := b :: acc
          tmp2 := t } (empMR MR) (mtK0Stk MT mtAcc)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) mtAcc]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_qEmitA (bit : Bool) (st : GPreStks) :
    ∀ (l tmpAcc : List Bool) (mtAcc : List (MT.tm.Γ MT.tm.k₀)),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qEmitA bit))) (.inl none)
          { st with
            aStk := l
            tmp2 := tmpAcc } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inl (.qRestA bit))) (.inl none)
        { st with
          aStk := []
          tmp2 := l.reverse ++ tmpAcc }
        (empMR MR)
        (mtK0Stk MT (List.map MT.inputAlphabet.invFun (delimitBitBody l.reverse) ++ mtAcc))) := by
  intro l; induction l with
  | nil =>
    intro tmpAcc mtAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      delimitBitBody]
  | cons b t ih =>
    intro tmpAcc mtAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qEmitA bit))) (.inl none)
          { st with
            aStk := b :: t
            tmp2 := tmpAcc } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inl (.qEmitA bit))) (.inl none)
        { st with
          aStk := t
          tmp2 := b :: tmpAcc }
        (empMR MR)
        (mtK0Stk MT (List.map MT.inputAlphabet.invFun (delimitBitBody [b]) ++ mtAcc))) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        delimitBitBody]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: tmpAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
      delimitBitBody_append, List.map_append]

private lemma run_qRestA (bit : Bool) (st : GPreStks) :
    ∀ (l acc : List Bool) (mtAcc : List (MT.tm.Γ MT.tm.k₀)),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl (.qRestA bit))) (.inl none)
          { st with
            aStk := acc
            tmp2 := l } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inr (.inr MT.tm.main))) (.inr (.inr MT.tm.initialState))
        { st with
          aStk := l.reverse ++ acc
          tmp2 := [] } (empMR MR) (mtK0Stk MT mtAcc)) := by
  intro l; induction l with
  | nil =>
    intro acc mtAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc mtAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl (.qRestA bit))) (.inl none)
          { st with
            aStk := acc
            tmp2 := b :: t } (empMR MR) (mtK0Stk MT mtAcc)) =
      some (mkGCfg p MR MT (some (.inl (.qRestA bit))) (.inl none)
        { st with
          aStk := b :: acc
          tmp2 := t } (empMR MR) (mtK0Stk MT mtAcc)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc) mtAcc]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_queryMT (bit : Bool) (st : GPreStks) (M : ℕ) (a v pre : List Bool)
    (hM : 2 * v.length + 2 * pre.length + 4 ≤ M) :
    ∃ t ≤ 5 * M + 2 * a.length + 13 + MT.time.eval (6 * a.length + 1 + 3 * M),
      gStepIter p MR MT t
        (mkGCfg p MR MT (some (.inl (.qCopyM bit))) (.inl none)
          { st with
            aStk := a.reverse
            vStk := v.reverse
            zStk := pre.reverse
            mStk := List.replicate M true
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .afterMT)) (.inl none)
        { st with
          aStk := a.reverse
          vStk := v.reverse
          zStk := pre.reverse
          mStk := List.replicate M true
          tmp1 := []
          tmp2 := [] }
        (empMR MR)
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁
          [MT.outputAlphabet.invFun (test (a, gPadQuery M v (pre ++ [bit])))])) := by
  set st0 : GPreStks :=
    { st with
      aStk := a.reverse
      vStk := v.reverse
      zStk := pre.reverse
      mStk := List.replicate M true
      tmp1 := []
      tmp2 := [] }
  set padLen := M - (2 * v.length + 2 * pre.length + 4)
  have hM4 : M = (padLen + 2 * pre.length + 2 * v.length) + 4 := by omega
  have s1 := run_qCopyM p MR MT bit st0 M 0 0
  simp only [add_zero, List.replicate_zero] at s1
  have s2 := run_qRestM p MR MT bit st0 (padLen + 2 * pre.length + 2 * v.length) M 0
  simp only [add_zero, List.replicate_zero, ← hM4] at s2
  have s3 := run_qSubV p MR MT bit st0 v.reverse [] (padLen + 2 * pre.length)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s3
  have s4 := run_qRestVSub p MR MT bit
    { st0 with
      tmp1 := List.replicate (padLen + 2 * pre.length) true } v []
  simp only [List.append_nil] at s4
  have s5 := run_qSubZ p MR MT bit st0 pre.reverse [] padLen
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s5
  have s6 := run_qRestZSub p MR MT bit
    { st0 with
      tmp1 := List.replicate padLen true } pre []
  simp only [List.append_nil] at s6
  have s7 := run_qEmitPad p MR MT bit st0 padLen []
  simp only [bitEncode_list_nil, List.map_nil, mtK0Stk_nil, List.append_nil] at s7
  have s8 := run_qEmitZ p MR MT bit st0 pre.reverse [] ([true, bit, false] ++ List.replicate padLen false)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
    foldl_delimit_append, ← delimit_append_cons] at s8
  have s9 := run_qRestZ p MR MT bit st0 pre [] (delimit (pre ++ [bit]) ++ List.replicate padLen false)
  simp only [List.append_nil] at s9
  have s10 := run_qEmitV p MR MT bit st0 v.reverse []
    (false :: (delimit (pre ++ [bit]) ++ List.replicate padLen false))
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
    delimit_eq_foldl_reverse] at s10
  have hpadEq : delimit v ++ (delimit (pre ++ [bit]) ++ List.replicate padLen false) =
      gPadQuery M v (pre ++ [bit]) := by
    dsimp only [gPadQuery]
    have hcore : (delimit v ++ delimit (pre ++ [bit])).length =
        2 * v.length + 2 * pre.length + 4 := by
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    rw [hcore, List.append_assoc]
  rw [hpadEq] at s10
  have s11 := run_qRestV p MR MT bit st0 v []
    (List.map MT.inputAlphabet.invFun (bitEncode (gPadQuery M v (pre ++ [bit]))))
  simp only [List.append_nil] at s11
  have s12 := run_qEmitA p MR MT bit st0 a.reverse []
    (MT.inputAlphabet.invFun false ::
      List.map MT.inputAlphabet.invFun (bitEncode (gPadQuery M v (pre ++ [bit]))))
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s12
  have hBitEq :
      List.map MT.inputAlphabet.invFun (delimitBitBody a) ++
        MT.inputAlphabet.invFun false ::
          List.map MT.inputAlphabet.invFun (bitEncode (gPadQuery M v (pre ++ [bit]))) =
      List.map MT.inputAlphabet.invFun (bitEncode (a, gPadQuery M v (pre ++ [bit]))) := by
    simp only [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc,
      List.map_append, List.map_cons, List.singleton_append]
  rw [hBitEq] at s12
  have s13 := run_qRestA p MR MT bit st0 a []
    (List.map MT.inputAlphabet.invFun (bitEncode (a, gPadQuery M v (pre ++ [bit]))))
  simp only [List.append_nil] at s13
  have hmt := MT.outputsFun (a, gPadQuery M v (pre ++ [bit]))
  have hmt_init :
      mkGCfg p MR MT (some (.inr (.inr MT.tm.main))) (.inr (.inr MT.tm.initialState)) st0
        (empMR MR)
        (mtK0Stk MT (List.map MT.inputAlphabet.invFun
          (bitEncode (a, gPadQuery M v (pre ++ [bit]))))) =
      liftMTCfg p MR MT st0
        (initList MT.tm (List.map MT.inputAlphabet.invFun
          (bitEncode (a, gPadQuery M v (pre ++ [bit]))))) := by
    dsimp only [liftMTCfg, initList, mkGCfg]
    congr 1; funext j; rcases j with j | j | j
    · rfl
    · rfl
    · dsimp only [mkGStk, mtK0Stk, Function.update, empMT]; split_ifs with h
      · subst h; rfl
      · rfl
  have hmt_halt :
      liftMTCfg p MR MT st0
        (haltList MT.tm (List.map MT.outputAlphabet.invFun
          (bitEncode (test (a, gPadQuery M v (pre ++ [bit])))))) =
      mkGCfg p MR MT (some (.inl .afterMT)) (.inl none) st0 (empMR MR)
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁
          [MT.outputAlphabet.invFun (test (a, gPadQuery M v (pre ++ [bit])))]) := by
    dsimp only [liftMTCfg, haltList, mkGCfg, bitEncode_bool, List.map_cons, List.map_nil]
    congr 1; funext j; rcases j with j | j | j
    · rfl
    · rfl
    · dsimp only [mkGStk, Function.update, empMT]; split_ifs with h
      · subst h; rfl
      · rfl
  have sMT := run_MT_iter p MR MT st0 hmt.steps _ _ hmt.evals_in_steps
  dsimp only [bitEncode] at hmt_init hmt_halt
  rw [← hmt_init, hmt_halt] at sMT
  have hst0_eq :
      { st0 with
        mStk := List.replicate M true
        tmp1 := []
        tmp2 := [] } = st0 := rfl
  have hst0_v : { st0 with vStk := v.reverse, tmp2 := [] } = st0 := rfl
  have hst0_z : { st0 with zStk := pre.reverse, tmp2 := [] } = st0 := rfl
  have hst0_a : { st0 with aStk := a.reverse, tmp2 := [] } = st0 := rfl
  have hst0_t1 : { st0 with tmp1 := [] } = st0 := rfl
  have hst0_zsub :
      { st0 with
        zStk := pre.reverse
        tmp1 := List.replicate padLen true
        tmp2 := [] } = { st0 with tmp1 := List.replicate padLen true } := rfl
  have hst0_vsub :
      { st0 with
        vStk := v.reverse
        tmp1 := List.replicate (padLen + 2 * pre.length) true
        tmp2 := [] } = { st0 with tmp1 := List.replicate (padLen + 2 * pre.length) true } := rfl
  have hst0_m : { st0 with mStk := List.replicate M true, tmp1 := List.replicate (padLen + 2 * pre.length + 2 * v.length) true, tmp2 := [] } =
      { st0 with vStk := v.reverse, tmp1 := List.replicate (padLen + 2 * pre.length + 2 * v.length) true, tmp2 := [] } := rfl
  have cA := gStepIter_trans p MR MT (by simpa [hst0_eq] using s1) s2
  have cB := gStepIter_trans p MR MT (by simpa [hst0_m] using cA) s3
  have cC := gStepIter_trans p MR MT cB s4
  have cD := gStepIter_trans p MR MT (by simpa [hst0_vsub] using cC) s5
  have cE := gStepIter_trans p MR MT cD s6
  have cF := gStepIter_trans p MR MT (by simpa [hst0_zsub] using cE) s7
  have cG := gStepIter_trans p MR MT (by simpa [hst0_t1] using cF) s8
  have cH := gStepIter_trans p MR MT cG s9
  have cI := gStepIter_trans p MR MT (by simpa [hst0_z] using cH) s10
  have cJ := gStepIter_trans p MR MT cI s11
  have cK := gStepIter_trans p MR MT (by simpa [hst0_v] using cJ) s12
  have cL := gStepIter_trans p MR MT cK s13
  dsimp only [bitEncode] at cL
  have cM := gStepIter_trans p MR MT (by simpa [hst0_a] using cL) sMT
  have hqLen : (gPadQuery M v (pre ++ [bit])).length = M := by
    dsimp only [gPadQuery]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  have hmt_le : hmt.steps ≤ MT.time.eval (6 * a.length + 1 + 3 * M) := by
    have h0 := hmt.steps_le_m
    have hlen : (bitEncode (a, gPadQuery M v (pre ++ [bit]))).length = 6 * a.length + 1 + 3 * M := by
      rw [bitEncode_pair_len, hqLen]
    dsimp only [bitEncode] at hlen ⊢
    rw [← hlen]; exact h0
  refine ⟨_, ?_, cM⟩
  omega

private lemma step_afterMT (st : GPreStks) (res bit : Bool) :
    TM2.step (greedyProg p MR MT)
      (mkGCfg p MR MT (some (.inl .afterMT)) (.inl none)
        { st with
          flagStk := [bit] }
        (empMR MR)
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁ [MT.outputAlphabet.invFun res])) =
    some (match res, bit with
      | true, b =>
          mkGCfg p MR MT (some (.inl .greedyLoop)) (.inl none)
            { st with
              zStk := b :: st.zStk
              flagStk := [] } (empMR MR) (empMT MT)
      | false, true =>
          mkGCfg p MR MT (some (.inl (.qCopyM false))) (.inl none)
            { st with
              flagStk := [false] } (empMR MR) (empMT MT)
      | false, false =>
          mkGCfg p MR MT (some (.inl .greedyLoop)) (.inl none)
            { st with
              flagStk := [] } (empMR MR) (empMT MT)) := by
  have hclear :
      (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
        (@Function.update MT.tm.K (fun k => List (MT.tm.Γ k)) MT.tm.kDecidableEq
          (empMT MT) MT.tm.k₁ [MT.outputAlphabet.invFun res])
        MT.tm.k₁ []) = empMT MT := by
    funext k; dsimp only [Function.update, empMT]; split_ifs with h
    · subst h; rfl
    · rfl
  have hinv : MT.outputAlphabet.toFun (MT.outputAlphabet.invFun res) = res :=
    MT.outputAlphabet.right_inv res
  cases res <;> cases bit <;>
    simp only [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, mkGStk_mt, mkGStk_inl,
      Function.update_self, List.head?_cons, Option.map_some, update_mkGStk_mt,
      update_mkGStk_inl, List.tail_cons, Option.getD_some, hinv, cond_false, cond_true,
      hclear, GPreStks.get, GPreStks.set]

private lemma run_greedyLoop (st : GPreStks) (M : ℕ) (a v : List Bool) :
    ∀ (k : ℕ) (pre : List Bool),
      2 * v.length + 2 * (pre.length + k) + 4 ≤ M →
      ∃ t ≤ k * (10 * M + 4 * a.length + 30 +
            2 * MT.time.eval (6 * a.length + 1 + 3 * M)) + 1,
        gStepIter p MR MT t
          (mkGCfg p MR MT (some (.inl .greedyLoop)) (.inl none)
            { st with
              aStk := a.reverse
              vStk := v.reverse
              zStk := pre.reverse
              pStk := List.replicate k true
              mStk := List.replicate M true
              flagStk := []
              tmp1 := []
              tmp2 := [] } (empMR MR) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl .emitMRZ)) (.inl none)
          { st with
            aStk := a.reverse
            vStk := v.reverse
            zStk := (gGreedyFrom test M k a v pre).reverse
            pStk := []
            mStk := List.replicate M true
            flagStk := []
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) := by
  intro k; induction k with
  | zero =>
    intro pre _
    refine ⟨1, by omega, gStepIter_succ p MR MT 0 _ _ ?_⟩
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      gGreedyFrom]
  | succ k ih =>
    intro pre hM
    set stK : GPreStks :=
      { st with
        aStk := a.reverse
        vStk := v.reverse
        zStk := pre.reverse
        pStk := List.replicate k true
        mStk := List.replicate M true
        flagStk := []
        tmp1 := []
        tmp2 := [] }
    have hstep0 : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .greedyLoop)) (.inl none)
          { st with
            aStk := a.reverse
            vStk := v.reverse
            zStk := pre.reverse
            pStk := List.replicate (k + 1) true
            mStk := List.replicate M true
            flagStk := []
            tmp1 := []
            tmp2 := [] } (empMR MR) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl (.qCopyM true))) (.inl none)
        { stK with flagStk := [true] } (empMR MR) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        List.replicate_succ, stK]
    have s0 : gStepIter p MR MT 1 _ = some _ := gStepIter_succ p MR MT 0 _ _ hstep0
    obtain ⟨t1, ht1, sQ1⟩ := run_queryMT p MR MT true { stK with flagStk := [true] } M a v pre (by omega)
    have hAfter1 := step_afterMT p MR MT stK (test (a, gPadQuery M v (pre ++ [true]))) true
    have sA1 : gStepIter p MR MT 1 _ = some _ := gStepIter_succ p MR MT 0 _ _ hAfter1
    have hstep1 := gStepIter_trans p MR MT (gStepIter_trans p MR MT s0 sQ1) sA1
    dsimp only [gGreedyFrom]
    cases hT : test (a, gPadQuery M v (pre ++ [true])) with
    | true =>
      rw [hT] at hstep1; dsimp only [ite_true] at hstep1 ⊢
      obtain ⟨tRem, htRem, sRem⟩ := ih (pre ++ [true]) (by simp; omega)
      have hrev : (pre ++ [true]).reverse = true :: pre.reverse := by simp
      rw [hrev] at sRem
      have hfull := gStepIter_trans p MR MT hstep1 sRem
      refine ⟨1 + t1 + 1 + tRem, ?_, hfull⟩
      set B := 10 * M + 4 * a.length + 30 + 2 * MT.time.eval (6 * a.length + 1 + 3 * M)
      have : (k + 1) * B + 1 = B + (k * B + 1) := by ring
      omega
    | false =>
      rw [hT] at hstep1; dsimp only [Bool.false_eq_true, ite_false] at hstep1 ⊢
      obtain ⟨t2, ht2, sQ2⟩ := run_queryMT p MR MT false { stK with flagStk := [false] } M a v pre (by omega)
      have hAfter2 := step_afterMT p MR MT stK (test (a, gPadQuery M v (pre ++ [false]))) false
      have sA2 : gStepIter p MR MT 1 _ = some _ := gStepIter_succ p MR MT 0 _ _ hAfter2
      have hstep2 := gStepIter_trans p MR MT (gStepIter_trans p MR MT hstep1 sQ2) sA2
      cases hF : test (a, gPadQuery M v (pre ++ [false])) with
      | true =>
        rw [hF] at hstep2; dsimp only [ite_true] at hstep2 ⊢
        obtain ⟨tRem, htRem, sRem⟩ := ih (pre ++ [false]) (by simp; omega)
        have hrev : (pre ++ [false]).reverse = false :: pre.reverse := by simp
        rw [hrev] at sRem
        have hfull := gStepIter_trans p MR MT hstep2 sRem
        refine ⟨1 + t1 + 1 + t2 + 1 + tRem, ?_, hfull⟩
        set B := 10 * M + 4 * a.length + 30 + 2 * MT.time.eval (6 * a.length + 1 + 3 * M)
        have : (k + 1) * B + 1 = B + (k * B + 1) := by ring
        omega
      | false =>
        rw [hF] at hstep2; dsimp only [Bool.false_eq_true, ite_false] at hstep2 ⊢
        obtain ⟨tRem, htRem, sRem⟩ := ih pre (by omega)
        have hfull := gStepIter_trans p MR MT hstep2 sRem
        refine ⟨1 + t1 + 1 + t2 + 1 + tRem, ?_, hfull⟩
        set B := 10 * M + 4 * a.length + 30 + 2 * MT.time.eval (6 * a.length + 1 + 3 * M)
        have : (k + 1) * B + 1 = B + (k * B + 1) := by ring
        omega

private lemma run_emitMRZ (st : GPreStks) :
    ∀ (l acc : List Bool),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .emitMRZ)) (.inl none)
          { st with
            zStk := l }
          (mrK0Stk MR (List.map MR.inputAlphabet.invFun (bitEncode acc))) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .emitMRV)) (.inl none)
        { st with
          zStk := [] }
        (mrK0Stk MR (MR.inputAlphabet.invFun false ::
          List.map MR.inputAlphabet.invFun (bitEncode (l.reverse ++ acc)))) (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .emitMRZ)) (.inl none)
          { st with
            zStk := b :: t }
          (mrK0Stk MR (List.map MR.inputAlphabet.invFun (bitEncode acc))) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .emitMRZ)) (.inl none)
        { st with
          zStk := t }
        (mrK0Stk MR (List.map MR.inputAlphabet.invFun (bitEncode (b :: acc)))) (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        bitEncode_list_cons]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitMRV (st : GPreStks) :
    ∀ (l : List Bool) (mrAcc : List (MR.tm.Γ MR.tm.k₀)),
      gStepIter p MR MT (l.length + 1)
        (mkGCfg p MR MT (some (.inl .emitMRV)) (.inl none)
          { st with
            vStk := l } (mrK0Stk MR mrAcc) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inr (.inl MR.tm.main))) (.inr (.inl MR.tm.initialState))
        { st with
          vStk := [] }
        (mrK0Stk MR (List.map MR.inputAlphabet.invFun (delimitBitBody l.reverse) ++ mrAcc))
        (empMT MT)) := by
  intro l; induction l with
  | nil =>
    intro mrAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil]
    refine gStepIter_succ p MR MT 0 _ _ ?_
    simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
      delimitBitBody]
  | cons b t ih =>
    intro mrAcc
    rw [List.length_cons]
    have hst : TM2.step (greedyProg p MR MT)
        (mkGCfg p MR MT (some (.inl .emitMRV)) (.inl none)
          { st with
            vStk := b :: t } (mrK0Stk MR mrAcc) (empMT MT)) =
      some (mkGCfg p MR MT (some (.inl .emitMRV)) (.inl none)
        { st with
          vStk := t }
        (mrK0Stk MR (List.map MR.inputAlphabet.invFun (delimitBitBody [b]) ++ mrAcc))
        (empMT MT)) := by
      simp [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, GPreStks.get, GPreStks.set,
        delimitBitBody]
    rw [gStepIter_succ p MR MT (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, delimitBitBody_append, List.map_append, List.append_assoc]

private noncomputable def gQpoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * gMpoly p

private noncomputable def gRpoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 6 * gVpoly p + Polynomial.C 1 + Polynomial.C 3 * gPpoly p

private noncomputable def greedyTimePoly : Polynomial ℕ :=
  Polynomial.C 30 * Polynomial.X + Polynomial.C 20 * gVpoly p +
    Polynomial.C 20 * gPpoly p + Polynomial.C 20 * gMpoly p + Polynomial.C 100 +
  Polynomial.C (gd p + 1) *
    (p.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  Polynomial.C (gd p + 1) *
    ((gMpoly p).comp (Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 3) +
  Polynomial.C (gd p + 1) *
    (p.comp (gVpoly p + Polynomial.C 1) *
      (Polynomial.C 2 * gVpoly p + Polynomial.C 4) + Polynomial.C 3) +
  gPpoly p * (Polynomial.C 10 * gMpoly p + Polynomial.C 4 * Polynomial.X + Polynomial.C 30 +
    Polynomial.C 2 * MT.time.comp (gQpoly p)) +
  MR.time.comp (gRpoly p)

private lemma greedyTimePoly_eval (N : ℕ) :
    (greedyTimePoly p MR MT).eval N =
    30 * N + 20 * (gVpoly p).eval N + 20 * (gPpoly p).eval N + 20 * (gMpoly p).eval N + 100 +
    (gd p + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
    (gd p + 1) * ((gMpoly p).eval (N + 1) * (2 * N + 4) + 3) +
    (gd p + 1) * (p.eval ((gVpoly p).eval N + 1) * (2 * (gVpoly p).eval N + 4) + 3) +
    (gPpoly p).eval N * (10 * (gMpoly p).eval N + 4 * N + 30 +
      2 * MT.time.eval (6 * N + 1 + 3 * (gMpoly p).eval N)) +
    MR.time.eval (6 * (gVpoly p).eval N + 1 + 3 * (gPpoly p).eval N) := by
  simp only [greedyTimePoly, gQpoly, gRpoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]

private lemma greedy_exists_steps (uy : List Bool × List Bool) :
    ∃ t ≤ (greedyTimePoly p MR MT).eval (bitEncode uy).length,
      gStepIter p MR MT t
        (initList (greedyTM p MR MT) (List.map (Equiv.refl Bool).invFun (bitEncode uy))) =
      some (haltList (greedyTM p MR MT)
        (List.map (Equiv.refl Bool).invFun [greedySpec p R test uy])) := by
  rcases uy with ⟨u, y⟩
  set N := (bitEncode (u, y)).length
  have hN : N = 6 * u.length + 1 + 3 * y.length := bitEncode_pair_len u y
  have hu_le : u.length ≤ N := by omega
  have hy_le : y.length ≤ N := by omega
  set VN := (gVpoly p).eval N
  set KN := (gPpoly p).eval N
  set MN := (gMpoly p).eval N
  set H0 := (gd p + 1) * (p.eval (N + 1) * (2 * N + 4) + 3)
  set H1 := (gd p + 1) * ((gMpoly p).eval (N + 1) * (2 * N + 4) + 3)
  set H2 := (gd p + 1) * (p.eval (VN + 1) * (2 * VN + 4) + 3)
  set MT_N := MT.time.eval (6 * N + 1 + 3 * MN)
  set MR_N := MR.time.eval (6 * VN + 1 + 3 * KN)
  have hGT : (greedyTimePoly p MR MT).eval N =
      30 * N + 20 * VN + 20 * KN + 20 * MN + 100 +
      H0 + H1 + H2 + KN * (10 * MN + 4 * N + 30 + 2 * MT_N) + MR_N :=
    greedyTimePoly_eval p MR MT N
  have hVN_eval : VN = 2 * N + 1 + p.eval N := by
    dsimp only [VN, gVpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hKN_eval : KN = p.eval VN := by
    dsimp only [KN, VN, gPpoly]; simp only [Polynomial.eval_comp]
  have hMN_eval : MN = 2 * VN + 2 * KN + 4 := by
    dsimp only [MN, VN, KN, gMpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hinit : initList (greedyTM p MR MT) (List.map (Equiv.refl Bool).invFun (bitEncode (u, y))) =
      mkGCfg p MR MT (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode u) ++ bitEncode y } (empMR MR) (empMT MT) := by
    dsimp only [initList, mkGCfg, greedyTM]
    congr 1; funext j; rcases j with j | j | j
    · cases j <;> simp [mkGStk, GPreStks.get, bitEncode_pair]
    · simp [mkGStk, empMR]
    · simp [mkGStk, empMT]
  have s0a := run_decodeU p MR MT u y []
  simp only [List.append_nil] at s0a
  have s0b := run_decodeY p MR MT y u.reverse []
  simp only [List.append_nil] at s0b
  have s0c := run_revU p MR MT u.reverse [] y.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0c
  have c0 := gStepIter_trans p MR MT (gStepIter_trans p MR MT s0a s0b) s0c
  have hpx := run_parseX p MR MT u y.reverse [] []
  simp only [List.length_nil, add_zero, List.append_nil] at hpx
  dsimp only [greedySpec]
  cases hu_und : undelimit u with
  | none =>
    rw [hu_und] at hpx; dsimp only at hpx ⊢
    rcases hpx with ⟨tpx, stF, htpx, houtF, hlenF, hrunPx⟩
    have sDrain := run_drainAll p MR MT false stF houtF
    have cF := gStepIter_trans p MR MT (gStepIter_trans p MR MT c0 hrunPx) sDrain
    rw [← hinit] at cF
    refine ⟨_, ?_, cF⟩
    rw [List.length_reverse] at hlenF
    rw [hGT]; linarith [Nat.zero_le VN, Nat.zero_le KN, Nat.zero_le MN,
      Nat.zero_le H0, Nat.zero_le H1, Nat.zero_le H2,
      Nat.zero_le (KN * (10 * MN + 4 * N + 30 + 2 * MT_N)), Nat.zero_le MR_N]
  | some pr =>
    rcases pr with ⟨x, a⟩
    rw [hu_und] at hpx; dsimp only at hpx ⊢
    have hxa := undelimit_length_le u x a hu_und
    have sSaveA := run_saveA p MR MT
      { xStk := x.reverse, yStk := y.reverse, nStk := List.replicate x.length true } a []
    simp only [List.append_nil] at sSaveA
    obtain ⟨tH0, htH0, sH0⟩ := run_horner p MR MT 0
      { xStk := x.reverse, aStk := a.reverse, yStk := y.reverse } x.length
    have htH0_le : tH0 ≤ H0 := by
      dsimp only [gHornerPoly] at htH0
      have hp1 : p.eval (x.length + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
      have hmul : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
        Nat.mul_le_mul hp1 (by omega)
      exact htH0.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
    have hpx_le : p.eval x.length ≤ VN := by
      have := eval_mono_nat p (show x.length ≤ N by omega); omega
    have c1 := gStepIter_trans p MR MT
      (gStepIter_trans p MR MT (gStepIter_trans p MR MT c0 hpx) sSaveA) sH0
    by_cases hy_ok : y.length ≤ p.eval x.length
    · rw [if_pos hy_ok]
      set v := delimit x ++ y
      set M := (gMpoly p).eval x.length
      set K := p.eval v.length
      have hv_len : v.length = 2 * x.length + 1 + y.length := by
        dsimp only [v]; rw [List.length_append, length_delimit]
      have hv_le_Vx : v.length ≤ (gVpoly p).eval x.length := by
        dsimp only [gVpoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hv_le_VN : v.length ≤ VN :=
        hv_le_Vx.trans (eval_mono_nat (gVpoly p) (by omega))
      have hK_le_Px : K ≤ (gPpoly p).eval x.length := by
        dsimp only [K, gPpoly]; rw [Polynomial.eval_comp]
        exact eval_mono_nat p hv_le_Vx
      have hK_le_KN : K ≤ KN :=
        hK_le_Px.trans (eval_mono_nat (gPpoly p) (by omega))
      have hM_le_MN : M ≤ MN := eval_mono_nat (gMpoly p) (by omega)
      have hM_ge : 2 * v.length + 2 * K + 4 ≤ M := by
        dsimp only [M, gMpoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have sCmp := run_cmpY_le p MR MT
        { xStk := x.reverse, aStk := a.reverse, nStk := List.replicate x.length true }
        y.reverse [] (p.eval x.length) (by simp only [List.length_reverse]; exact hy_ok)
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sCmp
      have sDrainP0 := run_drainP0 p MR MT
        { xStk := x.reverse, aStk := a.reverse, nStk := List.replicate x.length true, tmp1 := y }
        (p.eval x.length - y.length)
      have sRestY := run_restY p MR MT
        { xStk := x.reverse, aStk := a.reverse, nStk := List.replicate x.length true } y []
      simp only [List.append_nil] at sRestY
      obtain ⟨tH1, htH1, sH1⟩ := run_horner p MR MT 1
        { xStk := x.reverse, aStk := a.reverse, yStk := y.reverse } x.length
      have htH1_le : tH1 ≤ H1 := by
        dsimp only [gHornerPoly] at htH1
        have hm1 : (gMpoly p).eval (x.length + 1) ≤ (gMpoly p).eval (N + 1) :=
          eval_mono_nat (gMpoly p) (by omega)
        have hmul : (gMpoly p).eval (x.length + 1) * (2 * x.length + 4) ≤
            (gMpoly p).eval (N + 1) * (2 * N + 4) := Nat.mul_le_mul hm1 (by omega)
        exact htH1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
      have sSaveM := run_saveM p MR MT
        { xStk := x.reverse, aStk := a.reverse, yStk := y.reverse,
          nStk := List.replicate x.length true } M 0
      simp only [add_zero, List.replicate_zero] at sSaveM
      have sDrainN0 := run_drainN0 p MR MT
        { xStk := x.reverse, aStk := a.reverse, yStk := y.reverse,
          mStk := List.replicate M true } x.length
      have sBuildVY := run_buildVY p MR MT
        { xStk := x.reverse, aStk := a.reverse, mStk := List.replicate M true } y.reverse [] 0
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil, add_zero,
        List.replicate_zero] at sBuildVY
      have sBuildVX := run_buildVX p MR MT
        { aStk := a.reverse, mStk := List.replicate M true }
        x.reverse (false :: y) (y.length + 1)
      simp only [List.length_reverse, delimit_eq_foldl_reverse] at sBuildVX
      have hv_len_eq : 2 * x.length + (y.length + 1) = v.length := by omega
      rw [hv_len_eq] at sBuildVX
      have sRevV := run_revV p MR MT
        { aStk := a.reverse, nStk := List.replicate v.length true, mStk := List.replicate M true }
        v []
      simp only [List.append_nil] at sRevV
      obtain ⟨tH2, htH2, sH2⟩ := run_horner p MR MT 2
        { aStk := a.reverse, vStk := v.reverse, mStk := List.replicate M true } v.length
      have htH2_le : tH2 ≤ H2 := by
        dsimp only [gHornerPoly] at htH2
        have hp2 : p.eval (v.length + 1) ≤ p.eval (VN + 1) := eval_mono_nat p (by omega)
        have hmul : p.eval (v.length + 1) * (2 * v.length + 4) ≤
            p.eval (VN + 1) * (2 * VN + 4) := Nat.mul_le_mul hp2 (by omega)
        exact htH2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
      obtain ⟨tLoop, htLoop, sLoop⟩ := run_greedyLoop p MR MT
        { nStk := List.replicate v.length true } M a v K [] (by simp; exact hM_ge)
      have hLoop_le : tLoop ≤ KN * (10 * MN + 4 * N + 30 + 2 * MT_N) + 1 := by
        have hMT_le : MT.time.eval (6 * a.length + 1 + 3 * M) ≤ MT_N :=
          eval_mono_nat MT.time (by omega)
        have hinner : 10 * M + 4 * a.length + 30 + 2 * MT.time.eval (6 * a.length + 1 + 3 * M) ≤
            10 * MN + 4 * N + 30 + 2 * MT_N := by omega
        have hmul := Nat.mul_le_mul hK_le_KN hinner
        omega
      set z := gGreedyRun test M K a v
      have hz_eq : gGreedyFrom test M K a v [] = z := gGreedyFrom_eq_run test M a v K []
      have hz_len : z.length ≤ K := by
        rw [← hz_eq]; simpa using gGreedyFrom_len_le test M a v K []
      rw [hz_eq] at sLoop
      set stHold : GPreStks :=
        { aStk := a.reverse, nStk := List.replicate v.length true, mStk := List.replicate M true }
      have sEmitZ := run_emitMRZ p MR MT { stHold with vStk := v.reverse } z.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil, bitEncode_list_nil,
        List.map_nil, mrK0Stk_nil] at sEmitZ
      have sEmitV := run_emitMRV p MR MT stHold v.reverse
        (MR.inputAlphabet.invFun false :: List.map MR.inputAlphabet.invFun (bitEncode z))
      simp only [List.length_reverse, List.reverse_reverse] at sEmitV
      have hBitMR :
          List.map MR.inputAlphabet.invFun (delimitBitBody v) ++
            MR.inputAlphabet.invFun false :: List.map MR.inputAlphabet.invFun (bitEncode z) =
          List.map MR.inputAlphabet.invFun (bitEncode (v, z)) := by
        simp only [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc,
          List.map_append, List.map_cons, List.singleton_append]
      rw [hBitMR] at sEmitV
      have hmr := MR.outputsFun (v, z)
      have hmr_init :
          mkGCfg p MR MT (some (.inr (.inl MR.tm.main))) (.inr (.inl MR.tm.initialState)) stHold
            (mrK0Stk MR (List.map MR.inputAlphabet.invFun (bitEncode (v, z)))) (empMT MT) =
          liftMRCfg p MR MT stHold
            (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (v, z)))) := by
        dsimp only [liftMRCfg, initList, mkGCfg]
        congr 1; funext j; rcases j with j | j | j
        · rfl
        · dsimp only [mkGStk, mrK0Stk, Function.update, empMR]; split_ifs with h
          · subst h; rfl
          · rfl
        · rfl
      have hmr_halt :
          liftMRCfg p MR MT stHold
            (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (v, z))))) =
          mkGCfg p MR MT (some (.inl .afterMR)) (.inl none) stHold
            (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
              (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (v, z))]) (empMT MT) := by
        dsimp only [liftMRCfg, haltList, mkGCfg, bitEncode_bool, List.map_cons, List.map_nil]
        congr 1; funext j; rcases j with j | j | j
        · rfl
        · dsimp only [mkGStk, Function.update, empMR]; split_ifs with h
          · subst h; rfl
          · rfl
        · rfl
      have sMR := run_MR_iter p MR MT stHold hmr.steps _ _ hmr.evals_in_steps
      dsimp only [bitEncode] at hmr_init hmr_halt
      rw [← hmr_init, hmr_halt] at sMR
      have hAfterMR : ∀ b : Bool, TM2.step (greedyProg p MR MT)
          (mkGCfg p MR MT (some (.inl .afterMR)) (.inl none) stHold
            (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
              (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b]) (empMT MT)) =
        some (mkGCfg p MR MT (some (.inl (.drainAll b 0))) (.inl none) stHold
          (empMR MR) (empMT MT)) := by
        intro b
        have hclear :
            (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b])
              MR.tm.k₁ []) = empMR MR := by
          funext k; dsimp only [Function.update, empMR]; split_ifs with h
          · subst h; rfl
          · rfl
        have hinv : MR.outputAlphabet.toFun (MR.outputAlphabet.invFun b) = b :=
          MR.outputAlphabet.right_inv b
        cases b <;>
          simp only [TM2.step, greedyProg, TM2.stepAux, mkGCfg, gOpt, mkGStk_mr,
            Function.update_self, List.head?_cons, Option.map_some, update_mkGStk_mr,
            List.tail_cons, Option.getD_some, hinv, cond_false, cond_true, hclear]
      have sAfterMR : gStepIter p MR MT 1 _ = some _ :=
        gStepIter_succ p MR MT 0 _ _ (hAfterMR (R (v, z)))
      have sDrain := run_drainAll p MR MT (R (v, z)) stHold rfl
      have c2 := gStepIter_trans p MR MT (gStepIter_trans p MR MT c1 sCmp)
        (gStepIter_trans p MR MT sDrainP0 (gStepIter_trans p MR MT sRestY sH1))
      have c3 := gStepIter_trans p MR MT (gStepIter_trans p MR MT c2 sSaveM)
        (gStepIter_trans p MR MT sDrainN0 (gStepIter_trans p MR MT sBuildVY
          (gStepIter_trans p MR MT sBuildVX (gStepIter_trans p MR MT sRevV sH2))))
      have c4 := gStepIter_trans p MR MT (gStepIter_trans p MR MT c3 sLoop)
        (gStepIter_trans p MR MT sEmitZ (gStepIter_trans p MR MT sEmitV
          (gStepIter_trans p MR MT sMR (gStepIter_trans p MR MT sAfterMR sDrain))))
      rw [← hinit] at c4
      refine ⟨_, ?_, c4⟩
      have hmr_le : hmr.steps ≤ MR_N := by
        have h0 := hmr.steps_le_m
        have hlen : (bitEncode (v, z)).length ≤ 6 * VN + 1 + 3 * KN := by
          rw [bitEncode_pair_len]; omega
        dsimp only [bitEncode] at hlen ⊢
        exact h0.trans (eval_mono_nat MR.time hlen)
      have hHoldLen : stHold.totalLen ≤ a.length + v.length + M := by
        dsimp only [stHold, GPreStks.totalLen]
        simp only [List.length_nil, List.length_reverse, List.length_replicate]; omega
      have hsub_le : p.eval x.length - y.length ≤ VN := by omega
      rw [hGT]; linarith
    · rw [if_neg hy_ok]
      obtain ⟨stF, houtF, hlenF, sCmp⟩ := run_cmpY_gt p MR MT
        { xStk := x.reverse, aStk := a.reverse, nStk := List.replicate x.length true }
        (p.eval x.length) y.reverse []
        (by simp only [List.length_reverse]; exact Nat.lt_of_not_ge hy_ok)
      have sDrain := run_drainAll p MR MT true stF houtF
      have cF := gStepIter_trans p MR MT (gStepIter_trans p MR MT c1 sCmp) sDrain
      rw [← hinit] at cF
      refine ⟨_, ?_, cF⟩
      have hstF : stF.totalLen ≤ x.length + a.length + x.length + y.length := by
        dsimp only [GPreStks.totalLen] at hlenF ⊢
        simp only [List.length_nil, List.length_reverse, List.length_replicate] at hlenF
        omega
      rw [hGT]; linarith [Nat.zero_le KN, Nat.zero_le MN, Nat.zero_le H1, Nat.zero_le H2,
        Nat.zero_le (KN * (10 * MN + 4 * N + 30 + 2 * MT_N)), Nat.zero_le MR_N]

private noncomputable def greedyComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (greedySpec p R test) where
  tm := greedyTM p MR MT
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := greedyTimePoly p MR MT
  outputsFun uy :=
    { steps := (greedy_exists_steps p MR MT uy).choose
      evals_in_steps := (greedy_exists_steps p MR MT uy).choose_spec.2
      steps_le_m := (greedy_exists_steps p MR MT uy).choose_spec.1 }

end GreedyMachine

end OMA.PneNPR2H3R2H1R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H2 := by
  intro p R test ⟨MR⟩ ⟨MT⟩
  exact ⟨OMA.PneNPR2H3R2H1R1H2.greedyComputable p MR MT⟩
