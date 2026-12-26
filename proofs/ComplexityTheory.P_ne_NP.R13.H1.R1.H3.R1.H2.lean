import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H2`

We prove that for every polynomial `p : Polynomial ℕ` and every polynomial-time verifier
`R : List Bool × List Bool → Bool`, the Karp–Lipton `Σ₂ᴾ` verifier `klSpec p R` is computable in
polynomial time (`IsPolyTime`).

On input `(u, y)`:
1. Decode `bitEncode (u, y)` into `u` and `y.reverse`, and scan `undelimit u` into `x.reverse` and
   `w` (returning `false` if `undelimit u = none`).
2. Compute `py := p.eval |x|` via unary Horner evaluation and compare `|y| ≤ py` (accepting
   vacuously with `true` if `|y| > py`, leaving `py - |y|` on `pStk`).
3. Validate `decCirc w = some g` without destroying `w` (returning `false` if malformed).
4. Compute `M := p.eval (2 * |x| + 1 + py)`, build `padStk = 1^(2 * (py - |y|) + 2 * M)` and
   `baseQ = (delimit x ++ delimit y).reverse`, and compute `lxy := p.eval (2 * |x| + 1 + |y|)`.
5. Run `buildLoop` for up to `lxy` steps, constructing `wires = false :: true :: query x y (pref ++ [b]) padLen`
   back-to-front and evaluating the NAND circuit `w` directly in place via unary wire indexing.
6. Finally build `(delimit x ++ y).reverse`, emit `bitEncode (delimit x ++ y, z)` onto `MR.tm.k₀`,
   run the lifted `MR.tm`, drain all 14 working stacks, and output the result.
-/

namespace OMA.PneNPR13H1R1H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1 (eval_mono_nat undelimit_length_le)

/- =========================================================================
   Section 1: Bitstring encoding, Horner, and circuit specifications
   ========================================================================= -/

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]; omega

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
  intro x
  induction x with
  | nil => rfl
  | cons b t ih =>
    simp only [delimitBitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma delimitBitBody_append :
    ∀ a b : List Bool, delimitBitBody (a ++ b) = delimitBitBody a ++ delimitBitBody b := by
  intro a
  induction a with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    simp only [List.cons_append, delimitBitBody, ih]

private lemma delimit_eq_foldl_reverse :
    ∀ (x tail : List Bool),
      x.reverse.foldl (fun acc b => true :: b :: acc) (false :: tail) = delimit x ++ tail := by
  intro x
  induction x with
  | nil => intro tail; rfl
  | cons b t ih =>
    intro tail
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      delimit, List.cons_append, ih]

private def hornerAcc (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc p n k * n + p.coeff (p.natDegree - k)

private lemma hornerAcc_eval (p : Polynomial ℕ) (n : ℕ) :
    ∀ k, k ≤ p.natDegree + 1 →
      hornerAcc p n k * n ^ (p.natDegree + 1 - k) +
        ∑ i ∈ Finset.range (p.natDegree + 1 - k), p.coeff i * n ^ i = p.eval n := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [hornerAcc, Nat.zero_mul, zero_add, Nat.sub_zero]
    rw [Polynomial.eval_eq_sum_range]
  | succ k ih =>
    intro hk
    have hlt : k ≤ p.natDegree := by omega
    have hsub : p.natDegree + 1 - k = (p.natDegree - k) + 1 := by omega
    have hsub1 : p.natDegree + 1 - (k + 1) = p.natDegree - k := by omega
    have hprev := ih (by omega)
    rw [hsub, Finset.sum_range_succ, pow_succ] at hprev
    rw [hornerAcc, hsub1]
    have : (hornerAcc p n k * n + p.coeff (p.natDegree - k)) * n ^ (p.natDegree - k) +
        ∑ i ∈ Finset.range (p.natDegree - k), p.coeff i * n ^ i =
        hornerAcc p n k * (n ^ (p.natDegree - k) * n) +
        (∑ i ∈ Finset.range (p.natDegree - k), p.coeff i * n ^ i +
          p.coeff (p.natDegree - k) * n ^ (p.natDegree - k)) := by ring
    rw [this]
    exact hprev

private lemma hornerAcc_full (p : Polynomial ℕ) (n : ℕ) :
    hornerAcc p n (p.natDegree + 1) = p.eval n := by
  have h := hornerAcc_eval p n (p.natDegree + 1) (le_refl _)
  simpa using h

private lemma hornerAcc_mono_n (p : Polynomial ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k, hornerAcc p n₁ k ≤ hornerAcc p n₂ k
  | 0 => le_refl 0
  | k + 1 =>
    Nat.add_le_add_right (Nat.mul_le_mul (hornerAcc_mono_n p h k) h) _

private lemma hornerAcc_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerAcc p n k ≤ p.eval (n + 1) := by
  have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → hornerAcc p (n + 1) j₁ ≤ hornerAcc p (n + 1) j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 : hornerAcc p (n + 1) m ≤ hornerAcc p (n + 1) m * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact ih.trans (h1.trans (Nat.le_add_right _ _))
  calc hornerAcc p n k ≤ hornerAcc p (n + 1) k := hornerAcc_mono_n p (Nat.le_succ n) k
    _ ≤ hornerAcc p (n + 1) (p.natDegree + 1) := hmono k (p.natDegree + 1) hk
    _ = p.eval (n + 1) := hornerAcc_full p (n + 1)

private def klUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def klGates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (a, bs) ← klUnary bs
      let (b, bs) ← klUnary bs
      let (gs, bs) ← prev bs
      some ((a, b) :: gs, bs))

private def klDecCirc (bs : List Bool) : Option (List (ℕ × ℕ) × ℕ) := do
  let (g, bs) ← klUnary bs
  let (gs, bs) ← klGates g bs
  let (o, _) ← klUnary bs
  some (gs, o)

private def klRun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) : Bool :=
  let w := g.1.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)])
    (false :: true :: x)
  w[g.2]?.getD false

private def klQuery (x y pref : List Bool) (padLen : ℕ) : List Bool :=
  let base := delimit x ++ delimit y ++ delimit pref
  base ++ List.replicate (padLen - base.length) true

private def klBuild (g : List (ℕ × ℕ) × ℕ) (x y : List Bool) (padLen : ℕ) :
    ℕ → List Bool → List Bool :=
  Nat.rec (motive := fun _ => List Bool → List Bool)
    (fun pref => pref)
    (fun _ ih pref =>
      if klRun g (klQuery x y (pref ++ [true]) padLen) then ih (pref ++ [true])
      else if klRun g (klQuery x y (pref ++ [false]) padLen) then ih (pref ++ [false])
      else pref)

private def klSpec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (uy : List Bool × List Bool) : Bool :=
  match undelimit uy.1 with
  | none => false
  | some (x, w) =>
    let py := p.eval x.length
    if uy.2.length ≤ py then
      match klDecCirc w with
      | none => false
      | some g =>
        let M := p.eval (2 * x.length + 1 + py)
        let padLen := 2 * x.length + 2 * py + 2 * M + 3
        let lxy := p.eval (delimit x ++ uy.2).length
        let z := klBuild g x uy.2 padLen lxy []
        R (delimit x ++ uy.2, z)
    else true

private lemma klUnary_eq_some_iff :
    ∀ (bs : List Bool) (k : ℕ) (rest : List Bool),
      klUnary bs = some (k, rest) ↔ bs = List.replicate k true ++ false :: rest := by
  intro bs
  induction bs with
  | nil =>
    intro k rest
    simp only [klUnary]
    constructor
    · intro h; cases h
    · intro h; cases k <;> simp at h
  | cons b r ih =>
    intro k rest
    cases b with
    | false =>
      change some (0, r) = some (k, rest) ↔ false :: r = List.replicate k true ++ false :: rest
      constructor
      · intro h; cases h; rfl
      · intro h; cases k with
        | zero => simp at h; rw [h]
        | succ k => simp [List.replicate_succ] at h
    | true =>
      change (klUnary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) ↔
        true :: r = List.replicate k true ++ false :: rest
      constructor
      · intro h
        cases hr : klUnary r with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [(ih p.1 p.2).mp hr]; rfl
      · intro h
        cases k with
        | zero => simp at h
        | succ k =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          rw [(ih k rest).mpr h]; rfl

private lemma klGates_length_le :
    ∀ (g : ℕ) (bs : List Bool) (gs : List (ℕ × ℕ)) (rest : List Bool),
      klGates g bs = some (gs, rest) → gs.length = g ∧ rest.length ≤ bs.length := by
  intro g
  induction g with
  | zero =>
    intro bs gs rest h
    change some ([], bs) = some (gs, rest) at h
    cases h; exact ⟨rfl, le_rfl⟩
  | succ g ih =>
    intro bs gs rest h
    change (do let (a, bs1) ← klUnary bs; let (b, bs2) ← klUnary bs1
               let (gs', bs3) ← klGates g bs2; some ((a, b) :: gs', bs3)) = some (gs, rest) at h
    cases h1 : klUnary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only [Bind.bind, Option.bind] at h
      cases h2 : klUnary p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; dsimp only [Bind.bind, Option.bind] at h
        cases h3 : klGates g p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; dsimp only [Bind.bind, Option.bind] at h
          cases h
          have heq1 := (klUnary_eq_some_iff bs p1.1 p1.2).mp h1
          have heq2 := (klUnary_eq_some_iff p1.2 p2.1 p2.2).mp h2
          have hrec := ih p2.2 p3.1 p3.2 h3
          have hl1 : bs.length = p1.1 + 1 + p1.2.length := by rw [heq1]; simp; omega
          have hl2 : p1.2.length = p2.1 + 1 + p2.2.length := by rw [heq2]; simp; omega
          exact ⟨by simp [hrec.1], by omega⟩

/- =========================================================================
   Section 2: `FinTM2` computing `klSpec p R`
   ========================================================================= -/

private inductive KPK
  | inp | wBak | xStk | yStk | baseQ | prefStk | kRem | padStk
  | nStk | pStk | hTmp1 | hTmp2 | wires | wTmp | out
  deriving DecidableEq

private instance : Fintype KPK where
  elems := {.inp, .wBak, .xStk, .yStk, .baseQ, .prefStk, .kRem, .padStk,
    .nStk, .pStk, .hTmp1, .hTmp2, .wires, .wTmp, .out}
  complete := by intro x; cases x <;> simp

private structure KPreStks where
  inp : List Bool := []
  wBak : List Bool := []
  xStk : List Bool := []
  yStk : List Bool := []
  baseQ : List Bool := []
  prefStk : List Bool := []
  kRem : List Bool := []
  padStk : List Bool := []
  nStk : List Bool := []
  pStk : List Bool := []
  hTmp1 : List Bool := []
  hTmp2 : List Bool := []
  wires : List Bool := []
  wTmp : List Bool := []
  out : List Bool := []

private def KPreStks.get (st : KPreStks) : KPK → List Bool
  | .inp => st.inp | .wBak => st.wBak | .xStk => st.xStk | .yStk => st.yStk
  | .baseQ => st.baseQ | .prefStk => st.prefStk | .kRem => st.kRem | .padStk => st.padStk
  | .nStk => st.nStk | .pStk => st.pStk | .hTmp1 => st.hTmp1 | .hTmp2 => st.hTmp2
  | .wires => st.wires | .wTmp => st.wTmp | .out => st.out

private def KPreStks.set (st : KPreStks) (k : KPK) (v : List Bool) : KPreStks :=
  match k with
  | .inp => { st with inp := v }
  | .wBak => { st with wBak := v }
  | .xStk => { st with xStk := v }
  | .yStk => { st with yStk := v }
  | .baseQ => { st with baseQ := v }
  | .prefStk => { st with prefStk := v }
  | .kRem => { st with kRem := v }
  | .padStk => { st with padStk := v }
  | .nStk => { st with nStk := v }
  | .pStk => { st with pStk := v }
  | .hTmp1 => { st with hTmp1 := v }
  | .hTmp2 => { st with hTmp2 := v }
  | .wires => { st with wires := v }
  | .wTmp => { st with wTmp := v }
  | .out => { st with out := v }

@[simp] private lemma KPreStks.get_set_self (st : KPreStks) (k : KPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma KPreStks.get_set_ne (st : KPreStks) {k₁ k₂ : KPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma KPreStks.set_set_self (st : KPreStks) (k : KPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private def KPreStks.totalLen (st : KPreStks) : ℕ :=
  st.inp.length + st.wBak.length + st.xStk.length + st.yStk.length +
  st.baseQ.length + st.prefStk.length + st.kRem.length + st.padStk.length +
  st.nStk.length + st.pStk.length + st.hTmp1.length + st.hTmp2.length +
  st.wires.length + st.wTmp.length

private def kpkOfFin : Fin 14 → KPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .wBak | ⟨2, _⟩ => .xStk | ⟨3, _⟩ => .yStk
  | ⟨4, _⟩ => .baseQ | ⟨5, _⟩ => .prefStk | ⟨6, _⟩ => .kRem | ⟨7, _⟩ => .padStk
  | ⟨8, _⟩ => .nStk | ⟨9, _⟩ => .pStk | ⟨10, _⟩ => .hTmp1 | ⟨11, _⟩ => .hTmp2
  | ⟨12, _⟩ => .wires | ⟨13, _⟩ => .wTmp

private inductive KLab (d : ℕ)
  -- Phase 0 & 1: decode `(u, y)` and parse `undelimit u = some (x, w)`
  | decodeU | decodeY | revU | parseX
  -- Reusable Horner subroutine (`hRet : Fin 3`)
  | hAdd (j : Fin (d + 1))
  | hMulMove (j : Fin d) | hMulOuter (j : Fin d) | hMulCopy (j : Fin d) | hMulRest (j : Fin d)
  -- Return 0: check `|y| ≤ py`, validate `decCirc w`, build `padStk` (first half) and `nStk = 2|x|+1+py`
  | cmpYPy | restY0
  | valReadG | valGateLoop | valGateA | valGateB | valOut | valRestW
  | prepMPad | prepMY | prepMYRest | prepMX | prepMXRest
  -- Return 1: add `2*M` to `padStk`, build `baseQ = (delimit x ++ delimit y).reverse` & `nStk = 2|x|+1+|y|`
  | addMPad | drainN1 | buildBaseY | restY1 | buildBaseX | restX1 | revBaseQ
  -- Return 2: move `lxy` to `kRem`, drain `nStk`, enter `buildLoop`
  | moveLxy | drainN2
  -- Phase 4: `buildLoop` + `initWires` + `evalCirc` + `afterEval`
  | buildLoop
  | initPadCopy | initPadRest | initPrefCopy | initPrefRest | initBaseCopy | initBaseRest
  | evalReadG | evalGateLoop | evalIdxA | evalRestA | evalIdxB | evalRestB
  | evalAppendMove | evalAppendRest | evalIdxO | evalCleanWires | evalCleanTmp | evalRestW
  | afterEval
  -- Phase 5: build `(delimit x ++ y).reverse`, emit `MR` input, run `MR`, drain
  | finBuildY | finBuildX | finRevZ | emitMRW | emitMRX | afterMR
  | drainAll (res : Bool) (idx : Fin 14)
  deriving DecidableEq

private def kLabEquiv (d : ℕ) :
    KLab d ≃ Fin 52 ⊕ Fin (d + 1) ⊕ (Fin 4 × Fin d) ⊕ (Bool × Fin 14) where
  toFun
    | .decodeU => .inl 0 | .decodeY => .inl 1 | .revU => .inl 2 | .parseX => .inl 3
    | .cmpYPy => .inl 4 | .restY0 => .inl 5
    | .valReadG => .inl 6 | .valGateLoop => .inl 7 | .valGateA => .inl 8
    | .valGateB => .inl 9 | .valOut => .inl 10 | .valRestW => .inl 11
    | .prepMPad => .inl 12 | .prepMY => .inl 13 | .prepMYRest => .inl 14
    | .prepMX => .inl 15 | .prepMXRest => .inl 16
    | .addMPad => .inl 17 | .drainN1 => .inl 18 | .buildBaseY => .inl 19
    | .restY1 => .inl 20 | .buildBaseX => .inl 21 | .restX1 => .inl 22 | .revBaseQ => .inl 23
    | .moveLxy => .inl 24 | .drainN2 => .inl 25
    | .buildLoop => .inl 26
    | .initPadCopy => .inl 27 | .initPadRest => .inl 28 | .initPrefCopy => .inl 29
    | .initPrefRest => .inl 30 | .initBaseCopy => .inl 31 | .initBaseRest => .inl 32
    | .evalReadG => .inl 33 | .evalGateLoop => .inl 34 | .evalIdxA => .inl 35
    | .evalRestA => .inl 36 | .evalIdxB => .inl 37 | .evalRestB => .inl 38
    | .evalAppendMove => .inl 39 | .evalAppendRest => .inl 40 | .evalIdxO => .inl 41
    | .evalCleanWires => .inl 42 | .evalCleanTmp => .inl 43 | .evalRestW => .inl 44
    | .afterEval => .inl 45
    | .finBuildY => .inl 46 | .finBuildX => .inl 47 | .finRevZ => .inl 48
    | .emitMRW => .inl 49 | .emitMRX => .inl 50 | .afterMR => .inl 51
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (.inl (0, j)))
    | .hMulOuter j => .inr (.inr (.inl (1, j)))
    | .hMulCopy j => .inr (.inr (.inl (2, j)))
    | .hMulRest j => .inr (.inr (.inl (3, j)))
    | .drainAll b i => .inr (.inr (.inr (b, i)))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .decodeY | 2 => .revU | 3 => .parseX
      | 4 => .cmpYPy | 5 => .restY0
      | 6 => .valReadG | 7 => .valGateLoop | 8 => .valGateA
      | 9 => .valGateB | 10 => .valOut | 11 => .valRestW
      | 12 => .prepMPad | 13 => .prepMY | 14 => .prepMYRest
      | 15 => .prepMX | 16 => .prepMXRest
      | 17 => .addMPad | 18 => .drainN1 | 19 => .buildBaseY
      | 20 => .restY1 | 21 => .buildBaseX | 22 => .restX1 | 23 => .revBaseQ
      | 24 => .moveLxy | 25 => .drainN2
      | 26 => .buildLoop
      | 27 => .initPadCopy | 28 => .initPadRest | 29 => .initPrefCopy
      | 30 => .initPrefRest | 31 => .initBaseCopy | 32 => .initBaseRest
      | 33 => .evalReadG | 34 => .evalGateLoop | 35 => .evalIdxA
      | 36 => .evalRestA | 37 => .evalIdxB | 38 => .evalRestB
      | 39 => .evalAppendMove | 40 => .evalAppendRest | 41 => .evalIdxO
      | 42 => .evalCleanWires | 43 => .evalCleanTmp | 44 => .evalRestW
      | 45 => .afterEval
      | 46 => .finBuildY | 47 => .finBuildX | 48 => .finRevZ
      | 49 => .emitMRW | 50 => .emitMRX | _ => .afterMR
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (.inl (i, j))) =>
      match i.val with
      | 0 => .hMulMove j | 1 => .hMulOuter j | 2 => .hMulCopy j | _ => .hMulRest j
    | .inr (.inr (.inr (b, i))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | j | ⟨a, j⟩ | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeKLab (d : ℕ) : Fintype (KLab d) :=
  Fintype.ofEquiv _ (kLabEquiv d).symm

section KLMachine

variable (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
variable (MR : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode R)

local instance : DecidableEq MR.tm.K := MR.tm.kDecidableEq
local instance : Fintype MR.tm.K := MR.tm.kFin
local instance : Fintype MR.tm.Λ := MR.tm.ΛFin
local instance : Fintype MR.tm.σ := MR.tm.σFin
local instance : Fintype (MR.tm.Γ MR.tm.k₀) := MR.tm.Γk₀Fin

private abbrev KK := KPK ⊕ MR.tm.K

private abbrev KΓ : KK MR → Type
  | .inl _ => Bool
  | .inr k => MR.tm.Γ k

private abbrev KΛ := KLab p.natDegree ⊕ MR.tm.Λ

private abbrev Kσ := (Fin 3 × Bool × Bool × Bool × Option Bool) ⊕ MR.tm.σ

private def kRet (v : Kσ MR) : Fin 3 :=
  match v with | .inl (r, _, _, _, _) => r | .inr _ => 0

private def kTry (v : Kσ MR) : Bool :=
  match v with | .inl (_, t, _, _, _) => t | .inr _ => false

private def kBit1 (v : Kσ MR) : Bool :=
  match v with | .inl (_, _, b1, _, _) => b1 | .inr _ => false

private def kBit2 (v : Kσ MR) : Bool :=
  match v with | .inl (_, _, _, b2, _) => b2 | .inr _ => false

private def kOpt (v : Kσ MR) : Option Bool :=
  match v with | .inl (_, _, _, _, o) => o | .inr _ => none

private def setOpt (v : Kσ MR) (o : Option Bool) : Kσ MR :=
  match v with | .inl (r, t, b1, b2, _) => .inl (r, t, b1, b2, o) | .inr _ => .inl (0, false, false, false, o)

private def setBit1 (v : Kσ MR) (b1 : Bool) : Kσ MR :=
  match v with | .inl (r, t, _, b2, o) => .inl (r, t, b1, b2, o) | .inr _ => .inl (0, false, b1, false, none)

private def setBit2 (v : Kσ MR) (b2 : Bool) : Kσ MR :=
  match v with | .inl (r, t, b1, _, o) => .inl (r, t, b1, b2, o) | .inr _ => .inl (0, false, false, b2, none)

private def setTry (v : Kσ MR) (t : Bool) : Kσ MR :=
  match v with | .inl (r, _, b1, b2, o) => .inl (r, t, b1, b2, o) | .inr _ => .inl (0, t, false, false, none)

private def hornerRetLab (d : ℕ) : Fin 3 → KLab d
  | ⟨0, _⟩ => .cmpYPy
  | ⟨1, _⟩ => .addMPad
  | ⟨2, _⟩ => .moveLxy

private def liftMRStmt :
    TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ → TM2.Stmt (KΓ MR) (KΛ p MR) (Kσ MR)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f MR.tm.initialState)
        (liftMRStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v) (liftMRStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMRStmt q₁) (liftMRStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr MR.tm.main)
  | .halt =>
      .load (fun _ => .inl (0, false, false, false, none)) (.goto fun _ => .inl .afterMR)

private def pushTruesK (k : KPK) : ℕ →
    TM2.Stmt (KΓ MR) (KΛ p MR) (Kσ MR) → TM2.Stmt (KΓ MR) (KΛ p MR) (Kσ MR)
  | 0, q => q
  | n + 1, q => .push (.inl k) (fun _ => true) (pushTruesK k n q)

private def st0 (r : Fin 3) : Kσ MR := .inl (r, false, false, false, none)

open Turing.TM2.Stmt in
private def klProg : KΛ p MR → TM2.Stmt (KΓ MR) (KΛ p MR) (Kσ MR)
  | .inr l => liftMRStmt p MR (MR.tm.m l)
  -- Phase 0: decode `bitEncode (u, y)`
  | .inl .decodeU =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v o => setOpt MR v o) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .decodeU))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .decodeY))
  | .inl .decodeY =>
    peek (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (pop (.inl .inp) (fun v _ => setOpt MR v none) <|
       pop (.inl .inp) (fun v o => setOpt MR v o) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .yStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .decodeY))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .wBak) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .inp) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .revU))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .parseX))
  -- Phase 1: `undelimit u = some (x, w)` -> `xStk = x.reverse`, `nStk = 1^|x|`, `inp = w`
  | .inl .parseX =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (branch (fun v => (kOpt MR v).getD false)
        (pop (.inl .inp) (fun v o => setOpt MR v o) <|
         branch (fun v => (kOpt MR v).isSome)
           (push (.inl .xStk) (fun v => (kOpt MR v).getD false) <|
            push (.inl .nStk) (fun _ => true) <|
            load (fun _ => st0 MR 0) (goto fun _ => .inl .parseX))
           (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => st0 MR 0) (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  -- Reusable Horner evaluation (`nStk → pStk = p.eval |nStk|`, preserving `nStk`, dispatching on `kRet`)
  | .inl (.hAdd j) =>
    pushTruesK p MR .pStk (p.coeff (p.natDegree - j.val)) <|
    if h : j.val < p.natDegree then
      goto fun _ => .inl (.hMulMove ⟨j.val, h⟩)
    else
      goto fun v => .inl (hornerRetLab p.natDegree (kRet MR v))
  | .inl (.hMulMove j) =>
    pop (.inl .pStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .hTmp1) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulMove j)))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulOuter j)))
  | .inl (.hMulOuter j) =>
    pop (.inl .hTmp1) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl (.hAdd ⟨j.val + 1, by omega⟩)))
  | .inl (.hMulCopy j) =>
    pop (.inl .nStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .hTmp2) (fun _ => true) <|
       push (.inl .pStk) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulRest j)))
  | .inl (.hMulRest j) =>
    pop (.inl .hTmp2) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulRest j)))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl (.hMulOuter j)))
  -- Return 0: check `|y| ≤ py` (if `|y| > py`, return `true`), else validate `decCirc w`
  | .inl .cmpYPy =>
    pop (.inl .yStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       pop (.inl .pStk) (fun v o => setOpt MR v o) <|
       branch (fun v => (kOpt MR v).isSome)
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .cmpYPy))
         (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll true 0))))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .restY0))
  | .inl .restY0 =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .yStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .restY0))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .valReadG))
  -- Validate `decCirc w` (preserving `w` via `wBak`)
  | .inl .valReadG =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
       branch (fun v => (kOpt MR v).getD false)
         (push (.inl .hTmp1) (fun _ => true) <|
          load (fun _ => st0 MR 0) (goto fun _ => .inl .valReadG))
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateLoop)))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .valGateLoop =>
    pop (.inl .hTmp1) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateA))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .valOut))
  | .inl .valGateA =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
       branch (fun v => (kOpt MR v).getD false)
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateA))
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateB)))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .valGateB =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
       branch (fun v => (kOpt MR v).getD false)
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateB))
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valGateLoop)))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .valOut =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
       branch (fun v => (kOpt MR v).getD false)
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valOut))
         (load (fun _ => st0 MR 0) (goto fun _ => .inl .valRestW)))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .valRestW =>
    pop (.inl .wBak) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .inp) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .valRestW))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMPad))
  -- Build `padStk = 2*(py - |y|)` and `nStk = 2*|x| + 1 + py`, then call Horner #1 (`hRet = 1`)
  | .inl .prepMPad =>
    pop (.inl .pStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .padStk) (fun _ => true) <|
       push (.inl .padStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMPad))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMY))
  | .inl .prepMY =>
    pop (.inl .yStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMY))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMYRest))
  | .inl .prepMYRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .yStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMYRest))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMX))
  | .inl .prepMX =>
    pop (.inl .xStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMX))
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMXRest))
  | .inl .prepMXRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .xStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .prepMXRest))
      (load (fun _ => st0 MR 1) (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  -- Return 1: add `2*M` to `padStk`, build `baseQ = (delimit x ++ delimit y).reverse` & `nStk = 2|x|+1+|y|`, call Horner #2
  | .inl .addMPad =>
    pop (.inl .pStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .padStk) (fun _ => true) <|
       push (.inl .padStk) (fun _ => true) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .addMPad))
      (load (fun _ => st0 MR 1) (goto fun _ => .inl .drainN1))
  | .inl .drainN1 =>
    pop (.inl .nStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun _ => st0 MR 1) (goto fun _ => .inl .drainN1))
      (push (.inl .wTmp) (fun _ => false) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .buildBaseY))
  | .inl .buildBaseY =>
    pop (.inl .yStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .hTmp1) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wTmp) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .buildBaseY))
      (push (.inl .wTmp) (fun _ => false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .restY1))
  | .inl .restY1 =>
    pop (.inl .hTmp1) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .yStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .restY1))
      (load (fun _ => st0 MR 1) (goto fun _ => .inl .buildBaseX))
  | .inl .buildBaseX =>
    pop (.inl .xStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .hTmp1) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wTmp) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .buildBaseX))
      (load (fun _ => st0 MR 1) (goto fun _ => .inl .restX1))
  | .inl .restX1 =>
    pop (.inl .hTmp1) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .xStk) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .restX1))
      (load (fun _ => st0 MR 1) (goto fun _ => .inl .revBaseQ))
  | .inl .revBaseQ =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .baseQ) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 1) (goto fun _ => .inl .revBaseQ))
      (load (fun _ => st0 MR 2) (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  -- Return 2: move `pStk` (`lxy`) to `kRem`, drain `nStk`, enter `buildLoop`
  | .inl .moveLxy =>
    pop (.inl .pStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .kRem) (fun _ => true) <|
       load (fun _ => st0 MR 2) (goto fun _ => .inl .moveLxy))
      (load (fun _ => st0 MR 2) (goto fun _ => .inl .drainN2))
  | .inl .drainN2 =>
    pop (.inl .nStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun _ => st0 MR 2) (goto fun _ => .inl .drainN2))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .buildLoop))
  -- Phase 4: greedy `buildLoop` + `initWires` + `evalCirc` + `afterEval`
  | .inl .buildLoop =>
    pop (.inl .kRem) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (pop (.inl .padStk) (fun v _ => v) <|
       pop (.inl .padStk) (fun v _ => v) <|
       load (fun _ => .inl (0, true, false, false, none)) (goto fun _ => .inl .initPadCopy))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .finBuildY))
  | .inl .initPadCopy =>
    pop (.inl .padStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun _ => true) <|
       push (.inl .wires) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initPadCopy))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .initPadRest))
  | .inl .initPadRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .padStk) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initPadRest))
      (push (.inl .wires) (fun _ => false) <|
       push (.inl .wires) (fun v => kTry MR v) <|
       push (.inl .wires) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initPrefCopy))
  | .inl .initPrefCopy =>
    pop (.inl .prefStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wires) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initPrefCopy))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .initPrefRest))
  | .inl .initPrefRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .prefStk) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initPrefRest))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .initBaseCopy))
  | .inl .initBaseCopy =>
    pop (.inl .baseQ) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initBaseCopy))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .initBaseRest))
  | .inl .initBaseRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .baseQ) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .initBaseRest))
      (push (.inl .wires) (fun _ => true) <|
       push (.inl .wires) (fun _ => false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalReadG))
  -- Evaluate NAND circuit `w` on `wires`
  | .inl .evalReadG =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
    branch (fun v => (kOpt MR v).getD false)
      (push (.inl .hTmp1) (fun _ => true) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalReadG))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalGateLoop))
  | .inl .evalGateLoop =>
    pop (.inl .hTmp1) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxA))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxO))
  | .inl .evalIdxA =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
    branch (fun v => (kOpt MR v).getD false)
      (pop (.inl .wires) (fun v o => setOpt MR v o) <|
       branch (fun v => (kOpt MR v).isSome)
         (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
          load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxA))
         (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxA)))
      (peek (.inl .wires) (fun v o => setBit1 MR (setOpt MR v none) (o.getD false)) <|
       goto fun _ => .inl .evalRestA)
  | .inl .evalRestA =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalRestA))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxB))
  | .inl .evalIdxB =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
    branch (fun v => (kOpt MR v).getD false)
      (pop (.inl .wires) (fun v o => setOpt MR v o) <|
       branch (fun v => (kOpt MR v).isSome)
         (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
          load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxB))
         (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxB)))
      (peek (.inl .wires) (fun v o => setBit2 MR (setOpt MR v none) (o.getD false)) <|
       goto fun _ => .inl .evalRestB)
  | .inl .evalRestB =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalRestB))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalAppendMove))
  | .inl .evalAppendMove =>
    pop (.inl .wires) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalAppendMove))
      (push (.inl .wires) (fun v => !(kBit1 MR v && kBit2 MR v)) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalAppendRest))
  | .inl .evalAppendRest =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalAppendRest))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalGateLoop))
  | .inl .evalIdxO =>
    pop (.inl .inp) (fun v o => setOpt MR v o) <|
    push (.inl .wBak) (fun v => (kOpt MR v).getD false) <|
    branch (fun v => (kOpt MR v).getD false)
      (pop (.inl .wires) (fun v o => setOpt MR v o) <|
       branch (fun v => (kOpt MR v).isSome)
         (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
          load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxO))
         (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalIdxO)))
      (peek (.inl .wires) (fun v o => setBit1 MR (setOpt MR v none) (o.getD false)) <|
       goto fun _ => .inl .evalCleanWires)
  | .inl .evalCleanWires =>
    pop (.inl .wires) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalCleanWires))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalCleanTmp))
  | .inl .evalCleanTmp =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalCleanTmp))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .evalRestW))
  | .inl .evalRestW =>
    pop (.inl .wBak) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .inp) (fun v => (kOpt MR v).getD false) <|
       load (fun v => setOpt MR v none) (goto fun _ => .inl .evalRestW))
      (load (fun v => setOpt MR v none) (goto fun _ => .inl .afterEval))
  | .inl .afterEval =>
    branch (fun v => kBit1 MR v)
      (push (.inl .prefStk) (fun v => kTry MR v) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .buildLoop))
      (branch (fun v => kTry MR v)
        (load (fun _ => .inl (0, false, false, false, none)) (goto fun _ => .inl .initPadCopy))
        (load (fun _ => st0 MR 0) (goto fun _ => .inl .finBuildY)))
  -- Phase 5: build `(delimit x ++ y).reverse`, emit `MR` input, run `MR`, drain
  | .inl .finBuildY =>
    pop (.inl .yStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .finBuildY))
      (push (.inl .wTmp) (fun _ => false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .finBuildX))
  | .inl .finBuildX =>
    pop (.inl .xStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wTmp) (fun v => (kOpt MR v).getD false) <|
       push (.inl .wTmp) (fun _ => true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .finBuildX))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .finRevZ))
  | .inl .finRevZ =>
    pop (.inl .wTmp) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inl .wires) (fun v => (kOpt MR v).getD false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .finRevZ))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl .emitMRW))
  | .inl .emitMRW =>
    pop (.inl .prefStk) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((kOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .emitMRW))
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .emitMRX))
  | .inl .emitMRX =>
    pop (.inl .wires) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((kOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => st0 MR 0) (goto fun _ => .inl .emitMRX))
      (load (fun _ => .inr MR.tm.initialState) (goto fun _ => .inr MR.tm.main))
  | .inl .afterMR =>
    pop (.inr MR.tm.k₁) (fun v o => setOpt MR v (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (kOpt MR v).getD false)
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll false 0)))
  | .inl (.drainAll res idx) =>
    pop (.inl (kpkOfFin idx)) (fun v o => setOpt MR v o) <|
    branch (fun v => (kOpt MR v).isSome)
      (load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 13 then
        load (fun _ => st0 MR 0) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => st0 MR 0) halt)

private def klTM : FinTM2 where
  K := KK MR
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := KΓ MR
  Λ := KΛ p MR
  main := .inl .decodeU
  σ := Kσ MR
  initialState := st0 MR 0
  m := klProg p MR

private abbrev KCfg := TM2.Cfg (KΓ MR) (KΛ p MR) (Kσ MR)

private def mkKStk (st : KPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    ∀ k : KK MR, List (KΓ MR k)
  | .inl k => st.get k
  | .inr k => sm k

private def empMR : ∀ k : MR.tm.K, List (MR.tm.Γ k) := fun _ => []

private def mkKCfg (l : Option (KΛ p MR)) (v : Kσ MR) (st : KPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) : KCfg p MR :=
  ⟨l, v, mkKStk MR st sm⟩

@[simp] private lemma mkKStk_inl (st : KPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : KPK) : mkKStk MR st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkKStk_inr (st : KPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : MR.tm.K) : mkKStk MR st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkKStk_inl (st : KPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : KPK) (val : List Bool) :
    Function.update (mkKStk MR st sm) (.inl k) val = mkKStk MR (st.set k val) sm := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkKStk_inr (st : KPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : MR.tm.K) (val : List (MR.tm.Γ k)) :
    Function.update (mkKStk MR st sm) (.inr k) val =
    mkKStk MR st (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sm k val) := by
  funext j
  rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def kStepIter (t : ℕ) (cfg : KCfg p MR) : Option (KCfg p MR) :=
  (fun o => Option.bind o (TM2.step (klProg p MR)))^[t] (some cfg)

private lemma kStepIter_succ (t : ℕ) (cfg cfg' : KCfg p MR)
    (h : TM2.step (klProg p MR) cfg = some cfg') :
    kStepIter p MR (t + 1) cfg = kStepIter p MR t cfg' := by
  unfold kStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma kStepIter_add (t1 t2 : ℕ) (cfg cfg1 : KCfg p MR)
    (h : kStepIter p MR t1 cfg = some cfg1) :
    kStepIter p MR (t1 + t2) cfg = kStepIter p MR t2 cfg1 := by
  unfold kStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma kStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : KCfg p MR} {res : Option (KCfg p MR)}
    (h1 : kStepIter p MR t1 cfg = some cfg1) (h2 : kStepIter p MR t2 cfg1 = res) :
    kStepIter p MR (t1 + t2) cfg = res := by
  rw [kStepIter_add p MR t1 t2 cfg cfg1 h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesK (k : KPK) (n : ℕ)
    (q : TM2.Stmt (KΓ MR) (KΛ p MR) (Kσ MR))
    (v : Kσ MR) (st : KPreStks) (sm : ∀ j : MR.tm.K, List (MR.tm.Γ j)) :
    TM2.stepAux (pushTruesK p MR k n q) v (mkKStk MR st sm) =
    TM2.stepAux q v (mkKStk MR (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesK, List.replicate_zero, List.nil_append]
    have hset : st.set k (st.get k) = st := by cases k <;> cases st <;> rfl
    rw [hset]
  | succ n ih =>
    simp only [pushTruesK, TM2.stepAux, mkKStk_inl, update_mkKStk_inl]
    rw [ih]
    simp only [KPreStks.get_set_self, KPreStks.set_set_self, replicate_true_append_cons]

private def liftMRCfg (st : KPreStks) (cfg : MR.tm.Cfg) : KCfg p MR :=
  match cfg.l with
  | some l => mkKCfg p MR (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkKCfg p MR (some (.inl .afterMR)) (st0 MR 0) st cfg.stk

private lemma stepAux_liftMRStmt (st : KPreStks)
    (q : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt p MR q) (.inr v) (mkKStk MR st S) =
    liftMRCfg p MR st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkKStk_inr, update_mkKStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkKStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkKStk_inr, update_mkKStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (S k).tail =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftMRStmt, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftMRStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkKCfg]
  | halt => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkKCfg, st0]

private lemma run_MR_iter (st : KPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MR.tm.Cfg),
      (fun o => Option.bind o MR.tm.step)^[t] (some cfg) = some cfg' →
      kStepIter p MR t (liftMRCfg p MR st cfg) = some (liftMRCfg p MR st cfg') := by
  intro t
  induction t with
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
        have hstep : TM2.step (klProg p MR) (liftMRCfg p MR st ⟨some l, v, S⟩) =
            some (liftMRCfg p MR st cfg1) := by
          simp only [liftMRCfg, TM2.step, klProg, mkKCfg]
          rw [stepAux_liftMRStmt]
          change some (liftMRCfg p MR st (TM2.stepAux (MR.tm.m l) v S)) = _
          change some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 at hst
          injection hst with hst
          rw [hst]; rfl
        rw [kStepIter_succ p MR t _ _ hstep]
        exact ih cfg1 cfg' h

/- =========================================================================
   Section 3: Phase-by-phase lemmas (drain, decode, parse, Horner, validate)
   ========================================================================= -/

private lemma run_drainAll_step (res : Bool) (idx : Fin 14) (st : KPreStks) :
    kStepIter p MR ((st.get (kpkOfFin idx)).length + 1)
      (mkKCfg p MR (some (.inl (.drainAll res idx))) (st0 MR 0) st (empMR MR)) =
    some (if h : idx.val < 13 then
        mkKCfg p MR (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (st0 MR 0)
          (st.set (kpkOfFin idx) []) (empMR MR)
      else
        mkKCfg p MR none (st0 MR 0)
          ((st.set (kpkOfFin idx) []).set .out (res :: (st.set (kpkOfFin idx) []).out))
          (empMR MR)) := by
  generalize hlen : (st.get (kpkOfFin idx)).length = k
  induction k generalizing st with
  | zero =>
    have hnil : st.get (kpkOfFin idx) = [] := List.eq_nil_of_length_eq_zero hlen
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, klProg, TM2.stepAux, kOpt, setOpt, st0, mkKCfg, mkKStk_inl, hnil,
      List.head?_nil, Option.isSome_none, cond_false, update_mkKStk_inl, List.tail_nil]
    split_ifs with hi
    · simp only [TM2.stepAux]
    · simp only [TM2.stepAux, mkKStk_inl, update_mkKStk_inl, KPreStks.get]
  | succ k ih =>
    cases hs : st.get (kpkOfFin idx) with
    | nil => simp [hs] at hlen
    | cons b t =>
      simp only [hs, List.length_cons, Nat.succ.injEq] at hlen
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl (.drainAll res idx)))
          (st0 MR 0) (st.set (kpkOfFin idx) t) (empMR MR))]
      · have hih := ih (st.set (kpkOfFin idx) t) (by simp [hlen])
        simpa only [KPreStks.set_set_self] using hih
      · simp only [TM2.step, klProg, TM2.stepAux, kOpt, setOpt, st0, mkKCfg, mkKStk_inl, hs,
          List.head?_cons, Option.isSome_some, cond_true, update_mkKStk_inl, List.tail_cons]

private lemma run_drainAll (res : Bool) (st : KPreStks) (hout : st.out = []) :
    kStepIter p MR (st.totalLen + 14)
      (mkKCfg p MR (some (.inl (.drainAll res 0))) (st0 MR 0) st (empMR MR)) =
    some (haltList (klTM p MR) (List.map (Equiv.refl Bool).invFun [res])) := by
  have stepAt : ∀ (i : Fin 14) (hi : i.val < 13) (s : KPreStks),
      kStepIter p MR ((s.get (kpkOfFin i)).length + 1)
        (mkKCfg p MR (some (.inl (.drainAll res i))) (st0 MR 0) s (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.drainAll res ⟨i.val + 1, by omega⟩))) (st0 MR 0)
        (s.set (kpkOfFin i) []) (empMR MR)) := by
    intro i hi s
    have h := run_drainAll_step p MR res i s
    simp only [hi, ↓reduceDIte] at h
    exact h
  set s0 := st
  set s1 := s0.set .inp []
  set s2 := s1.set .wBak []
  set s3 := s2.set .xStk []
  set s4 := s3.set .yStk []
  set s5 := s4.set .baseQ []
  set s6 := s5.set .prefStk []
  set s7 := s6.set .kRem []
  set s8 := s7.set .padStk []
  set s9 := s8.set .nStk []
  set s10 := s9.set .pStk []
  set s11 := s10.set .hTmp1 []
  set s12 := s11.set .hTmp2 []
  set s13 := s12.set .wires []
  have h0 := stepAt 0 (by decide) s0
  have h1 := stepAt 1 (by decide) s1
  have h2 := stepAt 2 (by decide) s2
  have h3 := stepAt 3 (by decide) s3
  have h4 := stepAt 4 (by decide) s4
  have h5 := stepAt 5 (by decide) s5
  have h6 := stepAt 6 (by decide) s6
  have h7 := stepAt 7 (by decide) s7
  have h8 := stepAt 8 (by decide) s8
  have h9 := stepAt 9 (by decide) s9
  have h10 := stepAt 10 (by decide) s10
  have h11 := stepAt 11 (by decide) s11
  have h12 := stepAt 12 (by decide) s12
  have h13 := run_drainAll_step p MR res 13 s13
  simp only [show ¬((13 : Fin 14).val < 13) by decide, ↓reduceDIte] at h13
  have a1 := kStepIter_trans p MR h0 h1
  have a2 := kStepIter_trans p MR a1 h2
  have a3 := kStepIter_trans p MR a2 h3
  have a4 := kStepIter_trans p MR a3 h4
  have a5 := kStepIter_trans p MR a4 h5
  have a6 := kStepIter_trans p MR a5 h6
  have a7 := kStepIter_trans p MR a6 h7
  have a8 := kStepIter_trans p MR a7 h8
  have a9 := kStepIter_trans p MR a8 h9
  have a10 := kStepIter_trans p MR a9 h10
  have a11 := kStepIter_trans p MR a10 h11
  have a12 := kStepIter_trans p MR a11 h12
  have a13 := kStepIter_trans p MR a12 h13
  have hsum :
      (s0.get (kpkOfFin 0)).length + 1 + ((s1.get (kpkOfFin 1)).length + 1) +
      ((s2.get (kpkOfFin 2)).length + 1) + ((s3.get (kpkOfFin 3)).length + 1) +
      ((s4.get (kpkOfFin 4)).length + 1) + ((s5.get (kpkOfFin 5)).length + 1) +
      ((s6.get (kpkOfFin 6)).length + 1) + ((s7.get (kpkOfFin 7)).length + 1) +
      ((s8.get (kpkOfFin 8)).length + 1) + ((s9.get (kpkOfFin 9)).length + 1) +
      ((s10.get (kpkOfFin 10)).length + 1) + ((s11.get (kpkOfFin 11)).length + 1) +
      ((s12.get (kpkOfFin 12)).length + 1) + ((s13.get (kpkOfFin 13)).length + 1) =
      st.totalLen + 14 := by
    simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, kpkOfFin,
      KPreStks.get, KPreStks.set, KPreStks.totalLen]
    omega
  rw [hsum] at a13
  rw [a13]
  congr 1
  dsimp only [mkKCfg, haltList, klTM, mkKStk]
  congr 1
  funext k
  rcases k with k | k
  · cases k <;> (simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, kpkOfFin,
      KPreStks.get, KPreStks.set, hout]; try rfl)
  · simp [empMR]

/- Phase 0 & 1: decode `(u, y)` and parse `undelimit u` -/

private lemma run_decodeU (u y : List Bool) :
    ∀ acc : List Bool,
      kStepIter p MR (u.length + 1)
        (mkKCfg p MR (some (.inl .decodeU)) (st0 MR 0)
          { inp := delimit (bitEncode u) ++ bitEncode y, wBak := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .decodeY)) (st0 MR 0)
        { inp := bitEncode y, wBak := u.reverse ++ acc } (empMR MR)) := by
  induction u with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      delimit_bitEncode_nil]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons, delimit_bitEncode_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .decodeU)) (st0 MR 0)
        { inp := delimit (bitEncode t) ++ bitEncode y, wBak := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]

private lemma run_decodeY (y uRev : List Bool) :
    ∀ acc : List Bool,
      kStepIter p MR (y.length + 1)
        (mkKCfg p MR (some (.inl .decodeY)) (st0 MR 0)
          { inp := bitEncode y, wBak := uRev, yStk := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .revU)) (st0 MR 0)
        { inp := [], wBak := uRev, yStk := y.reverse ++ acc } (empMR MR)) := by
  induction y with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons, bitEncode_list_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .decodeY)) (st0 MR 0)
        { inp := bitEncode t, wBak := uRev, yStk := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]

private lemma run_revU (yRev : List Bool) :
    ∀ l acc : List Bool,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .revU)) (st0 MR 0)
          { inp := acc, wBak := l, yStk := yRev } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .parseX)) (st0 MR 0)
        { inp := l.reverse ++ acc, yStk := yRev } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .revU)) (st0 MR 0)
        { inp := b :: acc, wBak := t, yStk := yRev } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]

private lemma run_parseX (yRev : List Bool) :
    ∀ (u acc : List Bool) (nAcc : ℕ),
      match undelimit u with
      | some (x, rest) =>
        kStepIter p MR (x.length + 1)
          (mkKCfg p MR (some (.inl .parseX)) (st0 MR 0)
            { inp := u, xStk := acc, yStk := yRev, nStk := List.replicate nAcc true } (empMR MR)) =
        some (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR 0)
          { inp := rest, xStk := x.reverse ++ acc, yStk := yRev,
            nStk := List.replicate (x.length + nAcc) true } (empMR MR))
      | none =>
        ∃ t ≤ u.length + 1, ∃ u' acc' : List Bool, ∃ n' : ℕ,
          u'.length + acc'.length + n' ≤ u.length + acc.length + nAcc + u.length ∧
          kStepIter p MR t
            (mkKCfg p MR (some (.inl .parseX)) (st0 MR 0)
              { inp := u, xStk := acc, yStk := yRev, nStk := List.replicate nAcc true } (empMR MR)) =
          some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0)
            { inp := u', xStk := acc', yStk := yRev, nStk := List.replicate n' true } (empMR MR))
  | [], acc, nAcc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, nAcc, by simp, kStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | false :: rest, acc, nAcc => by
    simp only [undelimit, List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | true :: [], acc, nAcc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, nAcc, by simp; omega, kStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | true :: b :: rest, acc, nAcc => by
    have hstep : TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl .parseX)) (st0 MR 0)
          { inp := true :: b :: rest, xStk := acc, yStk := yRev,
            nStk := List.replicate nAcc true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .parseX)) (st0 MR 0)
        { inp := rest, xStk := b :: acc, yStk := yRev,
          nStk := List.replicate (nAcc + 1) true } (empMR MR)) := by
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
        List.replicate_succ]
    have hrec := run_parseX yRev rest (b :: acc) (nAcc + 1)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hrec; dsimp only at hrec
      obtain ⟨t, ht, u', acc', n', hlen, hrun⟩ := hrec
      refine ⟨t + 1, by simp; omega, u', acc', n', by simp at hlen ⊢; omega, ?_⟩
      rw [kStepIter_succ p MR t _ _ hstep]; exact hrun
    | some pair =>
      rw [hu] at hrec; simp only [Option.map_some] at hrec ⊢
      rw [List.length_cons, kStepIter_succ p MR (pair.1.length + 1) _ _ hstep, hrec]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 2; congr 1; congr 1; omega

/- Reusable Horner evaluation (`hRet : Fin 3`) -/

private lemma run_hMul (r : Fin 3) (st : KPreStks) (n : ℕ) (j : Fin p.natDegree) (a : ℕ) :
    kStepIter p MR (a * (2 * n + 4) + 2)
      (mkKCfg p MR (some (.inl (.hMulMove j))) (st0 MR r)
        { st with
          nStk := List.replicate n true, pStk := List.replicate a true,
          hTmp1 := [], hTmp2 := [] } (empMR MR)) =
    some (mkKCfg p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩))) (st0 MR r)
      { st with
        nStk := List.replicate n true, pStk := List.replicate (a * n) true,
        hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
  have hMove : ∀ k s,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl (.hMulMove j))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            hTmp1 := List.replicate s true, hTmp2 := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hMulOuter j))) (st0 MR r)
        { st with
          nStk := List.replicate n true, pStk := [],
          hTmp1 := List.replicate (k + s) true, hTmp2 := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro s; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro s
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl (.hMulMove j))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            hTmp1 := List.replicate (s + 1) true, hTmp2 := [] } (empMR MR))]
      · rw [ih (s + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hCopy : ∀ m b t s,
      kStepIter p MR (m + 1)
        (mkKCfg p MR (some (.inl (.hMulCopy j))) (st0 MR r)
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            hTmp1 := List.replicate s true, hTmp2 := List.replicate t true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hMulRest j))) (st0 MR r)
        { st with
          nStk := [], pStk := List.replicate (m + b) true,
          hTmp1 := List.replicate s true, hTmp2 := List.replicate (m + t) true } (empMR MR)) := by
    intro m; induction m with
    | zero =>
      intro b t s; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ m ih =>
      intro b t s
      rw [kStepIter_succ p MR (m + 1) _ (mkKCfg p MR (some (.inl (.hMulCopy j))) (st0 MR r)
          { st with
            nStk := List.replicate m true, pStk := List.replicate (b + 1) true,
            hTmp1 := List.replicate s true, hTmp2 := List.replicate (t + 1) true } (empMR MR))]
      · rw [ih (b + 1) (t + 1) s]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hRest : ∀ t m b s,
      kStepIter p MR (t + 1)
        (mkKCfg p MR (some (.inl (.hMulRest j))) (st0 MR r)
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            hTmp1 := List.replicate s true, hTmp2 := List.replicate t true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hMulOuter j))) (st0 MR r)
        { st with
          nStk := List.replicate (t + m) true, pStk := List.replicate b true,
          hTmp1 := List.replicate s true, hTmp2 := [] } (empMR MR)) := by
    intro t; induction t with
    | zero =>
      intro m b s; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ t ih =>
      intro m b s
      rw [kStepIter_succ p MR (t + 1) _ (mkKCfg p MR (some (.inl (.hMulRest j))) (st0 MR r)
          { st with
            nStk := List.replicate (m + 1) true, pStk := List.replicate b true,
            hTmp1 := List.replicate s true, hTmp2 := List.replicate t true } (empMR MR))]
      · rw [ih (m + 1) b s]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hOuter : ∀ s b,
      kStepIter p MR (s * (2 * n + 3) + 1)
        (mkKCfg p MR (some (.inl (.hMulOuter j))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            hTmp1 := List.replicate s true, hTmp2 := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩))) (st0 MR r)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (s * n + b) true,
          hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
    intro s; induction s with
    | zero =>
      intro b; simp only [Nat.zero_mul, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ s ih =>
      intro b
      have hst0 : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl (.hMulOuter j))) (st0 MR r)
            { st with
              nStk := List.replicate n true, pStk := List.replicate b true,
              hTmp1 := List.replicate (s + 1) true, hTmp2 := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl (.hMulCopy j))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            hTmp1 := List.replicate s true, hTmp2 := [] } (empMR MR)) := by
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
      have sc := hCopy n b 0 s; simp only [List.replicate_zero, add_zero] at sc
      have sr := hRest n 0 (n + b) s; simp only [List.replicate_zero, add_zero] at sr
      have s1 := kStepIter_succ p MR (n + 1) _ _ hst0; rw [sc] at s1
      have s2 := kStepIter_trans p MR s1 sr
      have s3 := kStepIter_trans p MR s2 (ih (n + b))
      rw [show (s + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (s * (2 * n + 3) + 1) by ring]
      rw [show (s + 1) * n + b = s * n + (n + b) by ring]
      exact s3
  have s1 := hMove a 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hOuter a 0; simp only [List.replicate_zero, add_zero] at s2
  have s := kStepIter_trans p MR s1 s2
  rw [show a * (2 * n + 4) + 2 = a + 1 + (a * (2 * n + 3) + 1) by ring]; exact s

private lemma run_hornerFrom (r : Fin 3) (st : KPreStks) (n : ℕ) :
    ∀ rem, rem ≤ p.natDegree →
      let j := p.natDegree - rem
      ∃ t ≤ (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        kStepIter p MR t
          (mkKCfg p MR (some (.inl (.hAdd ⟨j, by omega⟩))) (st0 MR r)
            { st with
              nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
              hTmp1 := [], hTmp2 := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl (hornerRetLab p.natDegree r))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
            hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_add, one_mul]
    refine ⟨1, by omega, ?_⟩
    refine kStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, klProg, mkKCfg]
    rw [stepAux_pushTruesK]
    simp only [Nat.lt_irrefl, ↓reduceDIte, TM2.stepAux, kRet, st0, KPreStks.get, KPreStks.set,
      ← List.replicate_add]
    have heq : p.coeff (p.natDegree - p.natDegree) + hornerAcc p n p.natDegree * n = p.eval n := by
      have hf := hornerAcc_full p n
      rw [hornerAcc] at hf
      omega
    rw [heq]
  | succ rem ih =>
    intro hrem
    set j := p.natDegree - (rem + 1)
    have hlt : j < p.natDegree := by omega
    have hj1 : j + 1 = p.natDegree - rem := by omega
    have hstep0 : TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl (.hAdd ⟨j, by omega⟩))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
            hTmp1 := [], hTmp2 := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hMulMove ⟨j, hlt⟩))) (st0 MR r)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
          hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
      simp only [TM2.step, klProg, mkKCfg]
      rw [stepAux_pushTruesK]
      simp only [hlt, ↓reduceDIte, TM2.stepAux, KPreStks.get, KPreStks.set, ← List.replicate_add]
      have heq : p.coeff (p.natDegree - j) + hornerAcc p n j * n = hornerAcc p n (j + 1) := by
        rw [hornerAcc]; omega
      rw [heq]
    have hmul := run_hMul p MR r st n ⟨j, hlt⟩ (hornerAcc p n (j + 1))
    have hmul' : kStepIter p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2)
        (mkKCfg p MR (some (.inl (.hMulMove ⟨j, hlt⟩))) (st0 MR r)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
            hTmp1 := [], hTmp2 := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨p.natDegree - rem, by omega⟩))) (st0 MR r)
        { st with
          nStk := List.replicate n true,
          pStk := List.replicate (hornerAcc p n (p.natDegree - rem) * n) true,
          hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
      simpa only [hj1] using hmul
    obtain ⟨trest, htrest, hrestRun⟩ := ih (by omega)
    have s1 := kStepIter_succ p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2) _ _ hstep0
    rw [hmul'] at s1
    have s2 := kStepIter_trans p MR s1 hrestRun
    have hacc_le : hornerAcc p n (j + 1) ≤ p.eval (n + 1) := hornerAcc_le_eval_succ p n (j + 1) (by omega)
    have hprod_le : hornerAcc p n (j + 1) * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
      Nat.mul_le_mul_right _ hacc_le
    refine ⟨hornerAcc p n (j + 1) * (2 * n + 4) + 2 + 1 + trest, ?_, s2⟩
    have hring : (rem + 1 + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
        (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
    omega

private lemma run_horner (r : Fin 3) (st : KPreStks) (n : ℕ) :
    ∃ t ≤ (p.natDegree + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
      kStepIter p MR t
        (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR r)
          { st with nStk := List.replicate n true, pStk := [], hTmp1 := [], hTmp2 := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (hornerRetLab p.natDegree r))) (st0 MR r)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
          hTmp1 := [], hTmp2 := [] } (empMR MR)) := by
  have h := run_hornerFrom p MR r st n p.natDegree (le_refl _)
  simpa only [Nat.sub_self, hornerAcc, Nat.zero_mul, List.replicate_zero] using h

/- Return 0: compare `|y| ≤ py`, validate `decCirc w`, prepare Horner #1 (`M`) -/

private lemma run_cmpYPy_le (st : KPreStks) :
    ∀ (y acc : List Bool) (py : ℕ), y.length ≤ py →
      kStepIter p MR (y.length + 1)
        (mkKCfg p MR (some (.inl .cmpYPy)) (st0 MR 0)
          { st with yStk := y, pStk := List.replicate py true, wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .restY0)) (st0 MR 0)
        { st with
          yStk := [], pStk := List.replicate (py - y.length) true,
          wTmp := y.reverse ++ acc } (empMR MR)) := by
  intro y
  induction y with
  | nil =>
    intro acc py _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro acc py hle
    cases py with
    | zero => simp at hle
    | succ py =>
      simp only [List.length_cons] at hle ⊢
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .cmpYPy)) (st0 MR 0)
          { st with yStk := t, pStk := List.replicate py true, wTmp := b :: acc } (empMR MR))]
      · rw [ih (b :: acc) py (by omega)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.succ_sub_succ_eq_sub]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]

private lemma run_cmpYPy_gt (st : KPreStks) :
    ∀ (y acc : List Bool) (py : ℕ), py < y.length →
      ∃ y' acc' : List Bool,
        y'.length + acc'.length = y.length + acc.length ∧
        kStepIter p MR (py + 1)
          (mkKCfg p MR (some (.inl .cmpYPy)) (st0 MR 0)
            { st with yStk := y, pStk := List.replicate py true, wTmp := acc } (empMR MR)) =
        some (mkKCfg p MR (some (.inl (.drainAll true 0))) (st0 MR 0)
          { st with yStk := y', pStk := [], wTmp := acc' } (empMR MR)) := by
  intro y
  induction y with
  | nil => intro _ _ h; simp at h
  | cons b t ih =>
    intro acc py hgt
    cases py with
    | zero =>
      refine ⟨t, b :: acc, by simp; omega, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ py =>
      simp only [List.length_cons] at hgt
      obtain ⟨y', acc', hlen, hrec⟩ := ih (b :: acc) py (by omega)
      refine ⟨y', acc', by simp at hlen ⊢; omega, ?_⟩
      rw [kStepIter_succ p MR (py + 1) _ (mkKCfg p MR (some (.inl .cmpYPy)) (st0 MR 0)
          { st with yStk := t, pStk := List.replicate py true, wTmp := b :: acc } (empMR MR))]
      · exact hrec
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]

private lemma run_restY0 (st : KPreStks) :
    ∀ (l acc : List Bool),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .restY0)) (st0 MR 0)
          { st with yStk := acc, wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
        { st with yStk := l.reverse ++ acc, wTmp := [] } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .restY0)) (st0 MR 0)
        { st with yStk := b :: acc, wTmp := t } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]

/- Circuit validation: `valReadG`, `valGateA`, `valGateB`, `valGateLoop`, `valOut`, `valRestW` -/

private lemma run_valReadG (st : KPreStks) :
    ∀ (w bak : List Bool) (gAcc : ℕ),
      match klUnary w with
      | some (g, rest) =>
        ∃ pref : List Bool, pref ++ rest = w ∧ pref.length = g + 1 ∧
          kStepIter p MR (g + 1)
            (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
              { st with inp := w, wBak := bak, hTmp1 := List.replicate gAcc true } (empMR MR)) =
          some (mkKCfg p MR (some (.inl .valGateLoop)) (st0 MR 0)
            { st with
              inp := rest, wBak := pref.reverse ++ bak,
              hTmp1 := List.replicate (g + gAcc) true } (empMR MR))
      | none =>
        ∃ t ≤ w.length + 1, ∃ w' bak' : List Bool, ∃ g' : ℕ,
          w'.length + bak'.length + g' ≤ w.length + bak.length + gAcc + w.length ∧
          kStepIter p MR t
            (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
              { st with inp := w, wBak := bak, hTmp1 := List.replicate gAcc true } (empMR MR)) =
          some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0)
            { st with inp := w', wBak := bak', hTmp1 := List.replicate g' true } (empMR MR)) := by
  intro w
  induction w with
  | nil =>
    intro bak gAcc
    simp only [klUnary]
    refine ⟨1, by omega, [], bak, gAcc, by simp, kStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b r ih =>
    intro bak gAcc
    cases b with
    | false =>
      change ∃ pref : List Bool, pref ++ r = false :: r ∧ pref.length = 0 + 1 ∧ _
      refine ⟨[false], rfl, rfl, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | true =>
      have hstep : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
            { st with
              inp := true :: r, wBak := bak,
              hTmp1 := List.replicate gAcc true } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
          { st with
            inp := r, wBak := true :: bak,
            hTmp1 := List.replicate (gAcc + 1) true } (empMR MR)) := by
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
      have hrec := ih (true :: bak) (gAcc + 1)
      have hkl : klUnary (true :: r) = (klUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hkl]
      cases hr : klUnary r with
      | none =>
        rw [hr] at hrec; dsimp only at hrec ⊢
        obtain ⟨t, ht, w', bak', g', hlen, hrun⟩ := hrec
        refine ⟨t + 1, by simp; omega, w', bak', g', by simp at hlen ⊢; omega, ?_⟩
        rw [kStepIter_succ p MR t _ _ hstep]; exact hrun
      | some pair =>
        rw [hr] at hrec; simp only [Option.map_some] at hrec ⊢
        obtain ⟨pref, hpre, hplen, hrun⟩ := hrec
        refine ⟨true :: pref, by simp [hpre], by simp [hplen], ?_⟩
        rw [kStepIter_succ p MR (pair.1 + 1) _ _ hstep, hrun]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 2; congr 1; congr 1; omega

private lemma run_valUnary_aux (lab nextLab : KLab p.natDegree) (st : KPreStks)
    (hstep_nil : ∀ bak, TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := [], wBak := bak } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0) { st with inp := [], wBak := bak } (empMR MR)))
    (hstep_false : ∀ r bak, TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := false :: r, wBak := bak } (empMR MR)) =
      some (mkKCfg p MR (some (.inl nextLab)) (st0 MR 0) { st with inp := r, wBak := false :: bak } (empMR MR)))
    (hstep_true : ∀ r bak, TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := true :: r, wBak := bak } (empMR MR)) =
      some (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := r, wBak := true :: bak } (empMR MR))) :
    ∀ (w bak : List Bool),
      match klUnary w with
      | some (k, rest) =>
        ∃ pref : List Bool, pref ++ rest = w ∧ pref.length = k + 1 ∧
          kStepIter p MR (k + 1)
            (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := w, wBak := bak } (empMR MR)) =
          some (mkKCfg p MR (some (.inl nextLab)) (st0 MR 0)
            { st with inp := rest, wBak := pref.reverse ++ bak } (empMR MR))
      | none =>
        ∃ t ≤ w.length + 1, ∃ w' bak' : List Bool,
          w'.length + bak'.length ≤ w.length + bak.length ∧
          kStepIter p MR t
            (mkKCfg p MR (some (.inl lab)) (st0 MR 0) { st with inp := w, wBak := bak } (empMR MR)) =
          some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0)
            { st with inp := w', wBak := bak' } (empMR MR)) := by
  intro w
  induction w with
  | nil =>
    intro bak
    simp only [klUnary]
    exact ⟨1, by omega, [], bak, by simp, kStepIter_succ p MR 0 _ _ (hstep_nil bak)⟩
  | cons b r ih =>
    intro bak
    cases b with
    | false =>
      change ∃ pref : List Bool, pref ++ r = false :: r ∧ pref.length = 0 + 1 ∧ _
      refine ⟨[false], rfl, rfl, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      exact kStepIter_succ p MR 0 _ _ (hstep_false r bak)
    | true =>
      have hrec := ih (true :: bak)
      have hkl : klUnary (true :: r) = (klUnary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hkl]
      cases hr : klUnary r with
      | none =>
        rw [hr] at hrec; dsimp only at hrec ⊢
        obtain ⟨t, ht, w', bak', hlen, hrun⟩ := hrec
        refine ⟨t + 1, by simp; omega, w', bak', by simp at hlen ⊢; omega, ?_⟩
        rw [kStepIter_succ p MR t _ _ (hstep_true r bak)]; exact hrun
      | some pair =>
        rw [hr] at hrec; simp only [Option.map_some] at hrec ⊢
        obtain ⟨pref, hpre, hplen, hrun⟩ := hrec
        refine ⟨true :: pref, by simp [hpre], by simp [hplen], ?_⟩
        rw [kStepIter_succ p MR (pair.1 + 1) _ _ (hstep_true r bak), hrun]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_valGateLoop (st : KPreStks) :
    ∀ (g : ℕ) (w bak : List Bool),
      match klGates g w with
      | some (_, rest) =>
        ∃ pref : List Bool, pref ++ rest = w ∧
          ∃ t ≤ pref.length + g + 1,
            kStepIter p MR t
              (mkKCfg p MR (some (.inl .valGateLoop)) (st0 MR 0)
                { st with inp := w, wBak := bak, hTmp1 := List.replicate g true } (empMR MR)) =
            some (mkKCfg p MR (some (.inl .valOut)) (st0 MR 0)
              { st with inp := rest, wBak := pref.reverse ++ bak, hTmp1 := [] } (empMR MR))
      | none =>
        ∃ t ≤ 2 * w.length + g + 3, ∃ w' bak' : List Bool, ∃ g' : ℕ,
          w'.length + bak'.length + g' ≤ w.length + bak.length + g ∧
          kStepIter p MR t
            (mkKCfg p MR (some (.inl .valGateLoop)) (st0 MR 0)
              { st with inp := w, wBak := bak, hTmp1 := List.replicate g true } (empMR MR)) =
          some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0)
            { st with inp := w', wBak := bak', hTmp1 := List.replicate g' true } (empMR MR)) := by
  intro g
  induction g with
  | zero =>
    intro w bak
    change ∃ pref : List Bool, pref ++ w = w ∧ ∃ t ≤ pref.length + 0 + 1, _
    refine ⟨[], rfl, 1, by omega, kStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | succ g ih =>
    intro w bak
    have hst0 : TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl .valGateLoop)) (st0 MR 0)
          { st with inp := w, wBak := bak, hTmp1 := List.replicate (g + 1) true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .valGateA)) (st0 MR 0)
        { st with inp := w, wBak := bak, hTmp1 := List.replicate g true } (empMR MR)) := by
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
        List.replicate_succ]
    have hA := run_valUnary_aux p MR .valGateA .valGateB
      { st with hTmp1 := List.replicate g true }
      (fun b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
      (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
      (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
      w bak
    have hkg : klGates (g + 1) w = (do
        let (a, bs) ← klUnary w; let (b, bs) ← klUnary bs
        let (gs, bs) ← klGates g bs; some ((a, b) :: gs, bs)) := rfl
    rw [hkg]
    cases hu1 : klUnary w with
    | none =>
      rw [hu1] at hA; dsimp only [Bind.bind, Option.bind] at hA ⊢
      obtain ⟨ta, hta, w', bak', hlen, hrunA⟩ := hA
      refine ⟨ta + 1, by omega, w', bak', g, by omega, ?_⟩
      rw [kStepIter_succ p MR ta _ _ hst0]; exact hrunA
    | some p1 =>
      rw [hu1] at hA; dsimp only [Bind.bind, Option.bind] at hA ⊢
      obtain ⟨pref1, hpre1, hlen1, hrunA⟩ := hA
      have hB := run_valUnary_aux p MR .valGateB .valGateLoop
        { st with hTmp1 := List.replicate g true }
        (fun b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        p1.2 (pref1.reverse ++ bak)
      have hw1 : pref1.length + p1.2.length = w.length := by
        rw [← List.length_append, hpre1]
      cases hu2 : klUnary p1.2 with
      | none =>
        rw [hu2] at hB; dsimp only [Bind.bind, Option.bind] at hB ⊢
        obtain ⟨tb, htb, w', bak', hlen, hrunB⟩ := hB
        have s1 := kStepIter_succ p MR (p1.1 + 1) _ _ hst0; rw [hrunA] at s1
        have s2 := kStepIter_trans p MR s1 hrunB
        refine ⟨_, by omega, w', bak', g, ?_, s2⟩
        simp only [List.length_append, List.length_reverse] at hlen; omega
      | some p2 =>
        rw [hu2] at hB; dsimp only [Bind.bind, Option.bind] at hB ⊢
        obtain ⟨pref2, hpre2, hlen2, hrunB⟩ := hB
        have hw2 : pref2.length + p2.2.length = p1.2.length := by
          rw [← List.length_append, hpre2]
        have hrec := ih p2.2 (pref2.reverse ++ (pref1.reverse ++ bak))
        cases hg : klGates g p2.2 with
        | none =>
          rw [hg] at hrec; dsimp only [Bind.bind, Option.bind] at hrec ⊢
          obtain ⟨tr, htr, w', bak', g', hlen, hrunR⟩ := hrec
          have s1 := kStepIter_succ p MR (p1.1 + 1) _ _ hst0; rw [hrunA] at s1
          have s2 := kStepIter_trans p MR s1 hrunB
          have s3 := kStepIter_trans p MR s2 hrunR
          refine ⟨_, by omega, w', bak', g', ?_, s3⟩
          simp only [List.length_append, List.length_reverse] at hlen; omega
        | some p3 =>
          rw [hg] at hrec; dsimp only [Bind.bind, Option.bind] at hrec ⊢
          obtain ⟨pref3, hpre3, tr, htr, hrunR⟩ := hrec
          have s1 := kStepIter_succ p MR (p1.1 + 1) _ _ hst0; rw [hrunA] at s1
          have s2 := kStepIter_trans p MR s1 hrunB
          have s3 := kStepIter_trans p MR s2 hrunR
          refine ⟨pref1 ++ pref2 ++ pref3, ?_, p1.1 + 1 + 1 + (p2.1 + 1) + tr, ?_, ?_⟩
          · rw [List.append_assoc, List.append_assoc, hpre3, hpre2, hpre1]
          · simp only [List.length_append]; omega
          · simpa only [List.reverse_append, List.append_assoc] using s3

private lemma run_valRestW (st : KPreStks) :
    ∀ (l rest : List Bool),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .valRestW)) (st0 MR 0)
          { st with inp := rest, wBak := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .prepMPad)) (st0 MR 0)
        { st with inp := l.reverse ++ rest, wBak := [] } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro rest
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | cons b t ih =>
    intro rest
    rw [List.length_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .valRestW)) (st0 MR 0)
        { st with inp := b :: rest, wBak := t } (empMR MR))]
    · rw [ih (b :: rest)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]

private lemma run_valCirc (st : KPreStks) (w : List Bool) :
    match klDecCirc w with
    | some _ =>
      ∃ t ≤ 4 * w.length + 6,
        kStepIter p MR t
          (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
            { st with inp := w, wBak := [], hTmp1 := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .prepMPad)) (st0 MR 0)
          { st with inp := w, wBak := [], hTmp1 := [] } (empMR MR))
    | none =>
      ∃ t ≤ 4 * w.length + 6, ∃ w' bak' : List Bool, ∃ g' : ℕ,
        w'.length + bak'.length + g' ≤ 2 * w.length ∧
        kStepIter p MR t
          (mkKCfg p MR (some (.inl .valReadG)) (st0 MR 0)
            { st with inp := w, wBak := [], hTmp1 := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl (.drainAll false 0))) (st0 MR 0)
          { st with inp := w', wBak := bak', hTmp1 := List.replicate g' true } (empMR MR)) := by
  have hG := run_valReadG p MR st w [] 0
  simp only [List.replicate_zero, add_zero, List.append_nil, List.length_nil] at hG
  unfold klDecCirc
  cases hu1 : klUnary w with
  | none =>
    rw [hu1] at hG; dsimp only [Bind.bind, Option.bind] at hG ⊢
    obtain ⟨t, ht, w', bak', g', hlen, hrun⟩ := hG
    exact ⟨t, by omega, w', bak', g', by omega, hrun⟩
  | some p1 =>
    rw [hu1] at hG; dsimp only [Bind.bind, Option.bind] at hG ⊢
    obtain ⟨pref1, hpre1, hlen1, hrunG⟩ := hG
    have hw1 : pref1.length + p1.2.length = w.length := by rw [← List.length_append, hpre1]
    have hGL := run_valGateLoop p MR st p1.1 p1.2 pref1.reverse
    cases hg : klGates p1.1 p1.2 with
    | none =>
      rw [hg] at hGL; dsimp only [Bind.bind, Option.bind] at hGL ⊢
      obtain ⟨t2, ht2, w', bak', g', hlen, hrunGL⟩ := hGL
      have s1 := kStepIter_trans p MR hrunG hrunGL
      refine ⟨_, by omega, w', bak', g', ?_, s1⟩
      simp only [List.length_reverse] at hlen; omega
    | some p2 =>
      rw [hg] at hGL; dsimp only [Bind.bind, Option.bind] at hGL ⊢
      obtain ⟨pref2, hpre2, t2, ht2, hrunGL⟩ := hGL
      have hw2 : pref2.length + p2.2.length = p1.2.length := by rw [← List.length_append, hpre2]
      have hO := run_valUnary_aux p MR .valOut .valRestW { st with hTmp1 := [] }
        (fun b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        (fun r b => by simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set])
        p2.2 (pref2.reverse ++ pref1.reverse)
      cases hu3 : klUnary p2.2 with
      | none =>
        rw [hu3] at hO; dsimp only [Bind.bind, Option.bind] at hO ⊢
        obtain ⟨t3, ht3, w', bak', hlen, hrunO⟩ := hO
        have s1 := kStepIter_trans p MR hrunG hrunGL
        have s2 := kStepIter_trans p MR s1 hrunO
        refine ⟨p1.1 + 1 + t2 + t3, by omega, w', bak', 0, ?_, ?_⟩
        · simp only [List.length_append, List.length_reverse] at hlen; omega
        · simpa only [List.replicate_zero] using s2
      | some p3 =>
        rw [hu3] at hO; dsimp only [Bind.bind, Option.bind] at hO ⊢
        obtain ⟨pref3, hpre3, hlen3, hrunO⟩ := hO
        have hw3 : pref3.length + p3.2.length = p2.2.length := by rw [← List.length_append, hpre3]
        have hRW := run_valRestW p MR { st with hTmp1 := [] }
          (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)) p3.2
        have hrev_eq : (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)).reverse ++ p3.2 = w := by
          simp only [List.reverse_append, List.reverse_reverse, List.append_assoc, hpre3, hpre2, hpre1]
        rw [hrev_eq] at hRW
        have s1 := kStepIter_trans p MR hrunG hrunGL
        have s2 := kStepIter_trans p MR s1 hrunO
        have s3 := kStepIter_trans p MR s2 hRW
        refine ⟨_, ?_, s3⟩
        simp only [List.length_append, List.length_reverse]; omega

/- Prepare Horner #1 (`M`), add `2*M` to `padStk`, build `baseQ`, prepare Horner #2 (`lxy`) -/

private lemma run_prepM (st : KPreStks) (x y : List Bool) (d : ℕ) :
    ∃ t ≤ d + 2 * y.length + 2 * x.length + 5,
      kStepIter p MR t
        (mkKCfg p MR (some (.inl .prepMPad)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := y.reverse, padStk := [],
            nStk := List.replicate x.length true, pStk := List.replicate d true, wTmp := [] }
          (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR 1)
        { st with
          xStk := x.reverse, yStk := y.reverse, padStk := List.replicate (2 * d) true,
          nStk := List.replicate (2 * x.length + 1 + (y.length + d)) true,
          pStk := [], wTmp := [] } (empMR MR)) := by
  have hPad : ∀ k a b,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .prepMPad)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := y.reverse,
            padStk := List.replicate a true, nStk := List.replicate b true,
            pStk := List.replicate k true, wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .prepMY)) (st0 MR 0)
        { st with
          xStk := x.reverse, yStk := y.reverse,
          padStk := List.replicate (2 * k + a) true, nStk := List.replicate (k + b) true,
          pStk := [], wTmp := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a b; rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.mul_zero, zero_add, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a b
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .prepMPad)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := y.reverse,
            padStk := List.replicate (a + 2) true, nStk := List.replicate (b + 1) true,
            pStk := List.replicate k true, wTmp := [] } (empMR MR))]
      · rw [ih (a + 2) (b + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hY : ∀ (l acc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .prepMY)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := l, padStk := List.replicate (2 * d) true,
            nStk := List.replicate b true, pStk := [], wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .prepMYRest)) (st0 MR 0)
        { st with
          xStk := x.reverse, yStk := [], padStk := List.replicate (2 * d) true,
          nStk := List.replicate (l.length + b) true, pStk := [],
          wTmp := l.reverse ++ acc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, zero_add,
        List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .prepMY)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := t, padStk := List.replicate (2 * d) true,
            nStk := List.replicate (b + 1) true, pStk := [], wTmp := c :: acc } (empMR MR))]
      · rw [ih (c :: acc) (b + 1)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hYR : ∀ (l acc : List Bool),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .prepMYRest)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := acc, padStk := List.replicate (2 * d) true,
            nStk := List.replicate (y.length + (d + x.length)) true,
            pStk := [], wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .prepMX)) (st0 MR 0)
        { st with
          xStk := x.reverse, yStk := l.reverse ++ acc, padStk := List.replicate (2 * d) true,
          nStk := List.replicate (y.length + (d + x.length)) true,
          pStk := [], wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .prepMYRest)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := c :: acc, padStk := List.replicate (2 * d) true,
            nStk := List.replicate (y.length + (d + x.length)) true,
            pStk := [], wTmp := t } (empMR MR))]
      · rw [ih (c :: acc)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hX : ∀ (l acc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .prepMX)) (st0 MR 0)
          { st with
            xStk := l, yStk := y.reverse, padStk := List.replicate (2 * d) true,
            nStk := List.replicate b true, pStk := [], wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .prepMXRest)) (st0 MR 0)
        { st with
          xStk := [], yStk := y.reverse, padStk := List.replicate (2 * d) true,
          nStk := List.replicate (l.length + b + 1) true, pStk := [],
          wTmp := l.reverse ++ acc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, zero_add,
        List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
        List.replicate_succ]
    | cons c t ih =>
      intro acc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .prepMX)) (st0 MR 0)
          { st with
            xStk := t, yStk := y.reverse, padStk := List.replicate (2 * d) true,
            nStk := List.replicate (b + 1) true, pStk := [], wTmp := c :: acc } (empMR MR))]
      · rw [ih (c :: acc) (b + 1)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hXR : ∀ (l acc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .prepMXRest)) (st0 MR 0)
          { st with
            xStk := acc, yStk := y.reverse, padStk := List.replicate (2 * d) true,
            nStk := List.replicate b true, pStk := [], wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR 1)
        { st with
          xStk := l.reverse ++ acc, yStk := y.reverse, padStk := List.replicate (2 * d) true,
          nStk := List.replicate b true, pStk := [], wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .prepMXRest)) (st0 MR 0)
          { st with
            xStk := c :: acc, yStk := y.reverse, padStk := List.replicate (2 * d) true,
            nStk := List.replicate b true, pStk := [], wTmp := t } (empMR MR))]
      · rw [ih (c :: acc) b]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have s1 := hPad d 0 x.length; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hY y.reverse [] (d + x.length)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s2
  have s3 := hYR y []; simp only [List.append_nil] at s3
  have s4 := hX x.reverse [] (y.length + (d + x.length))
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s4
  have hneq : x.length + (y.length + (d + x.length)) + 1 = 2 * x.length + 1 + (y.length + d) := by omega
  rw [hneq] at s4
  have s5 := hXR x [] (2 * x.length + 1 + (y.length + d))
  simp only [List.append_nil] at s5
  have c1 := kStepIter_trans p MR s1 s2
  have c2 := kStepIter_trans p MR c1 s3
  have c3 := kStepIter_trans p MR c2 s4
  have c4 := kStepIter_trans p MR c3 s5
  exact ⟨_, by omega, c4⟩

private lemma run_prepLxy (st : KPreStks) (x y : List Bool) (a0 M nOld : ℕ) :
    ∃ t ≤ M + nOld + 4 * x.length + 4 * y.length + 10,
      kStepIter p MR t
        (mkKCfg p MR (some (.inl .addMPad)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := [],
            padStk := List.replicate a0 true, nStk := List.replicate nOld true,
            pStk := List.replicate M true, hTmp1 := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR 2)
        { st with
          xStk := x.reverse, yStk := y.reverse,
          baseQ := (delimit x ++ delimit y).reverse,
          padStk := List.replicate (2 * M + a0) true,
          nStk := List.replicate (2 * x.length + 1 + y.length) true,
          pStk := [], hTmp1 := [], wTmp := [] } (empMR MR)) := by
  have hAddM : ∀ k a,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .addMPad)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := [],
            padStk := List.replicate a true, nStk := List.replicate nOld true,
            pStk := List.replicate k true, hTmp1 := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .drainN1)) (st0 MR 1)
        { st with
          xStk := x.reverse, yStk := y.reverse, baseQ := [],
          padStk := List.replicate (2 * k + a) true, nStk := List.replicate nOld true,
          pStk := [], hTmp1 := [], wTmp := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a; rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.mul_zero, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .addMPad)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (a + 2) true, nStk := List.replicate nOld true,
            pStk := List.replicate k true, hTmp1 := [], wTmp := [] } (empMR MR))]
      · rw [ih (a + 2)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hDrN : ∀ k,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .drainN1)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate k true,
            pStk := [], hTmp1 := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .buildBaseY)) (st0 MR 1)
        { st with
          xStk := x.reverse, yStk := y.reverse, baseQ := [],
          padStk := List.replicate (2 * M + a0) true, nStk := [],
          pStk := [], hTmp1 := [], wTmp := [false] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .drainN1)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate k true,
            pStk := [], hTmp1 := [], wTmp := [] } (empMR MR))]
      · exact ih
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hBY : ∀ (l acc wAcc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .buildBaseY)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := l, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := acc, wTmp := wAcc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .restY1)) (st0 MR 1)
        { st with
          xStk := x.reverse, yStk := [], baseQ := [],
          padStk := List.replicate (2 * M + a0) true, nStk := List.replicate (l.length + b + 1) true,
          pStk := [], hTmp1 := l.reverse ++ acc,
          wTmp := false :: l.foldl (fun a c => true :: c :: a) wAcc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc b
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, zero_add,
        List.reverse_nil, List.nil_append, List.foldl_nil]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
        List.replicate_succ]
    | cons c t ih =>
      intro acc wAcc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .buildBaseY)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := t, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate (b + 1) true,
            pStk := [], hTmp1 := c :: acc, wTmp := true :: c :: wAcc } (empMR MR))]
      · rw [ih (c :: acc) (true :: c :: wAcc) (b + 1)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]
        congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hRY : ∀ (l acc wAcc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .restY1)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := acc, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := l, wTmp := wAcc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .buildBaseX)) (st0 MR 1)
        { st with
          xStk := x.reverse, yStk := l.reverse ++ acc, baseQ := [],
          padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
          pStk := [], hTmp1 := [], wTmp := wAcc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .restY1)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := c :: acc, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := t, wTmp := wAcc } (empMR MR))]
      · rw [ih (c :: acc) wAcc b]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hBX : ∀ (l acc wAcc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .buildBaseX)) (st0 MR 1)
          { st with
            xStk := l, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := acc, wTmp := wAcc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .restX1)) (st0 MR 1)
        { st with
          xStk := [], yStk := y.reverse, baseQ := [],
          padStk := List.replicate (2 * M + a0) true, nStk := List.replicate (2 * l.length + b) true,
          pStk := [], hTmp1 := l.reverse ++ acc,
          wTmp := l.foldl (fun a c => true :: c :: a) wAcc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc b
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.mul_zero, zero_add,
        List.reverse_nil, List.nil_append, List.foldl_nil]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .buildBaseX)) (st0 MR 1)
          { st with
            xStk := t, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate (b + 2) true,
            pStk := [], hTmp1 := c :: acc, wTmp := true :: c :: wAcc } (empMR MR))]
      · rw [ih (c :: acc) (true :: c :: wAcc) (b + 2)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]
        congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hRX : ∀ (l acc wAcc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .restX1)) (st0 MR 1)
          { st with
            xStk := acc, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := l, wTmp := wAcc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .revBaseQ)) (st0 MR 1)
        { st with
          xStk := l.reverse ++ acc, yStk := y.reverse, baseQ := [],
          padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
          pStk := [], hTmp1 := [], wTmp := wAcc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .restX1)) (st0 MR 1)
          { st with
            xStk := c :: acc, yStk := y.reverse, baseQ := [],
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := t, wTmp := wAcc } (empMR MR))]
      · rw [ih (c :: acc) wAcc b]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hRevB : ∀ (l acc : List Bool) (b : ℕ),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .revBaseQ)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := acc,
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := [], wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (st0 MR 2)
        { st with
          xStk := x.reverse, yStk := y.reverse, baseQ := l.reverse ++ acc,
          padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
          pStk := [], hTmp1 := [], wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc b; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc b; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .revBaseQ)) (st0 MR 1)
          { st with
            xStk := x.reverse, yStk := y.reverse, baseQ := c :: acc,
            padStk := List.replicate (2 * M + a0) true, nStk := List.replicate b true,
            pStk := [], hTmp1 := [], wTmp := t } (empMR MR))]
      · rw [ih (c :: acc) b]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have s1 := hAddM M a0
  have s2 := hDrN nOld
  have s3 := hBY y.reverse [] [false] 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, add_zero,
    List.replicate_zero, delimit_eq_foldl_reverse] at s3
  have s4 := hRY y [] (false :: delimit y) (y.length + 1)
  simp only [List.append_nil] at s4
  have s5 := hBX x.reverse [] (false :: delimit y) (y.length + 1)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
    delimit_eq_foldl_reverse] at s5
  have hneq : 2 * x.length + (y.length + 1) = 2 * x.length + 1 + y.length := by omega
  rw [hneq] at s5
  have s6 := hRX x [] (delimit x ++ delimit y) (2 * x.length + 1 + y.length)
  simp only [List.append_nil] at s6
  have s7 := hRevB (delimit x ++ delimit y) [] (2 * x.length + 1 + y.length)
  simp only [List.append_nil] at s7
  have c1 := kStepIter_trans p MR s1 s2
  have c2 := kStepIter_trans p MR c1 s3
  have c3 := kStepIter_trans p MR c2 s4
  have c4 := kStepIter_trans p MR c3 s5
  have c5 := kStepIter_trans p MR c4 s6
  have c6 := kStepIter_trans p MR c5 s7
  refine ⟨_, ?_, c6⟩
  simp only [List.length_append, length_delimit]; omega

private lemma run_moveLxy_drainN2 (st : KPreStks) (lxy nLen : ℕ) :
    kStepIter p MR (lxy + 1 + (nLen + 1))
      (mkKCfg p MR (some (.inl .moveLxy)) (st0 MR 2)
        { st with
          kRem := [], nStk := List.replicate nLen true,
          pStk := List.replicate lxy true } (empMR MR)) =
    some (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
      { st with kRem := List.replicate lxy true, nStk := [], pStk := [] } (empMR MR)) := by
  have hMov : ∀ k a,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .moveLxy)) (st0 MR 2)
          { st with
            kRem := List.replicate a true, nStk := List.replicate nLen true,
            pStk := List.replicate k true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .drainN2)) (st0 MR 2)
        { st with
          kRem := List.replicate (k + a) true, nStk := List.replicate nLen true,
          pStk := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .moveLxy)) (st0 MR 2)
          { st with
            kRem := List.replicate (a + 1) true, nStk := List.replicate nLen true,
            pStk := List.replicate k true } (empMR MR))]
      · rw [ih (a + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hDr : ∀ k,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .drainN2)) (st0 MR 2)
          { st with
            kRem := List.replicate lxy true, nStk := List.replicate k true,
            pStk := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
        { st with kRem := List.replicate lxy true, nStk := [], pStk := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | succ k ih =>
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .drainN2)) (st0 MR 2)
          { st with
            kRem := List.replicate lxy true, nStk := List.replicate k true,
            pStk := [] } (empMR MR))]
      · exact ih
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have s1 := hMov lxy 0; simp only [List.replicate_zero, add_zero] at s1
  exact kStepIter_trans p MR s1 (hDr nLen)

/- =========================================================================
   Section 4: `initWires`, `evalCirc`, `buildLoop`, `finishBuild`
   ========================================================================= -/

private lemma drop_head?_eq_getElem? :
    ∀ (ws : List Bool) (k : ℕ), (ws.drop k).head? = ws[k]? := by
  intro ws
  induction ws with
  | nil => intro k; simp
  | cons b t ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [ih k]

private lemma delimit_append_singleton_eq_foldl :
    ∀ (pref : List Bool) (b : Bool) (tail : List Bool),
      pref.reverse.foldl (fun acc c => true :: c :: acc) (true :: b :: false :: tail) =
      delimit (pref ++ [b]) ++ tail := by
  intro pref
  induction pref with
  | nil => intro b tail; rfl
  | cons h t ih =>
    intro b tail
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.cons_append, delimit, ih]

private lemma run_initWires (st : KPreStks) (tryBit : Bool)
    (x y pref : List Bool) (remPad : ℕ) :
    ∃ t ≤ 2 * remPad + 2 * pref.length + 2 * (delimit x ++ delimit y).length + 6,
      kStepIter p MR t
        (mkKCfg p MR (some (.inl .initPadCopy)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
            padStk := List.replicate remPad true, wires := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalReadG)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
          padStk := List.replicate remPad true,
          wires := false :: true :: (delimit x ++ delimit y ++ delimit (pref ++ [tryBit]) ++
            List.replicate remPad true),
          wTmp := [] } (empMR MR)) := by
  have hPC : ∀ k a,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .initPadCopy)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
            padStk := List.replicate k true, wires := List.replicate a true,
            wTmp := List.replicate a true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initPadRest)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
          padStk := [], wires := List.replicate (k + a) true,
          wTmp := List.replicate (k + a) true } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .initPadCopy))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
            padStk := List.replicate k true, wires := List.replicate (a + 1) true,
            wTmp := List.replicate (a + 1) true } (empMR MR))]
      · rw [ih (a + 1)]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hPR : ∀ k a,
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .initPadRest)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
            padStk := List.replicate a true, wires := List.replicate remPad true,
            wTmp := List.replicate k true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initPrefCopy)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
          padStk := List.replicate (k + a) true,
          wires := true :: tryBit :: false :: List.replicate remPad true,
          wTmp := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, kTry, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .initPadRest))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := pref.reverse,
            padStk := List.replicate (a + 1) true, wires := List.replicate remPad true,
            wTmp := List.replicate k true } (empMR MR))]
      · rw [ih (a + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hPrefC : ∀ l acc wAcc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .initPrefCopy)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := l,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initPrefRest)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := (delimit x ++ delimit y).reverse, prefStk := [],
          padStk := List.replicate remPad true,
          wires := l.foldl (fun a c => true :: c :: a) wAcc,
          wTmp := l.reverse ++ acc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
        List.foldl_nil]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .initPrefCopy))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := t,
            padStk := List.replicate remPad true, wires := true :: c :: wAcc,
            wTmp := c :: acc } (empMR MR))]
      · rw [ih (c :: acc) (true :: c :: wAcc)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
  have hPrefR : ∀ l acc wAcc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .initPrefRest)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := acc,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initBaseCopy)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := (delimit x ++ delimit y).reverse, prefStk := l.reverse ++ acc,
          padStk := List.replicate remPad true, wires := wAcc, wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .initPrefRest))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := (delimit x ++ delimit y).reverse, prefStk := c :: acc,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := t } (empMR MR))]
      · rw [ih (c :: acc) wAcc]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
  have hBaseC : ∀ l acc wAcc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .initBaseCopy)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := l, prefStk := pref.reverse,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initBaseRest)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := [], prefStk := pref.reverse,
          padStk := List.replicate remPad true,
          wires := l.reverse ++ wAcc, wTmp := l.reverse ++ acc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .initBaseCopy))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := t, prefStk := pref.reverse,
            padStk := List.replicate remPad true, wires := c :: wAcc, wTmp := c :: acc } (empMR MR))]
      · rw [ih (c :: acc) (c :: wAcc)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
  have hBaseR : ∀ l acc wAcc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .initBaseRest)) (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := acc, prefStk := pref.reverse,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalReadG)) (.inl (0, tryBit, false, false, none))
        { st with
          baseQ := l.reverse ++ acc, prefStk := pref.reverse,
          padStk := List.replicate remPad true, wires := false :: true :: wAcc,
          wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc wAcc
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc wAcc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .initBaseRest))
          (.inl (0, tryBit, false, false, none))
          { st with
            baseQ := c :: acc, prefStk := pref.reverse,
            padStk := List.replicate remPad true, wires := wAcc, wTmp := t } (empMR MR))]
      · rw [ih (c :: acc) wAcc]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
  have s1 := hPC remPad 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hPR remPad 0; simp only [List.replicate_zero, add_zero] at s2
  have s3 := hPrefC pref.reverse [] (true :: tryBit :: false :: List.replicate remPad true)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil,
    delimit_append_singleton_eq_foldl] at s3
  have s4 := hPrefR pref [] (delimit (pref ++ [tryBit]) ++ List.replicate remPad true)
  simp only [List.append_nil] at s4
  have s5 := hBaseC (delimit x ++ delimit y).reverse []
    (delimit (pref ++ [tryBit]) ++ List.replicate remPad true)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s5
  have s6 := hBaseR (delimit x ++ delimit y) []
    ((delimit x ++ delimit y) ++ (delimit (pref ++ [tryBit]) ++ List.replicate remPad true))
  simp only [List.append_nil] at s6
  have c1 := kStepIter_trans p MR s1 s2
  have c2 := kStepIter_trans p MR c1 s3
  have c3 := kStepIter_trans p MR c2 s4
  have c4 := kStepIter_trans p MR c3 s5
  have c5 := kStepIter_trans p MR c4 s6
  refine ⟨_, ?_, by simpa only [List.append_assoc] using c5⟩
  omega

/- Circuit evaluation: `evalIdx`, `evalRest`, `evalAppend`, `evalGateLoop`, `evalCirc` -/

private lemma run_evalIdx_aux (lab nextLab : KLab p.natDegree) (st : KPreStks)
    (v0 : Kσ MR) (vOut : Bool → Kσ MR)
    (hstep_false : ∀ r bak ws wtmp,
      TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) v0
          { st with inp := false :: r, wBak := bak, wires := ws, wTmp := wtmp } (empMR MR)) =
      some (mkKCfg p MR (some (.inl nextLab)) (vOut (ws.head?.getD false))
        { st with inp := r, wBak := false :: bak, wires := ws, wTmp := wtmp } (empMR MR)))
    (hstep_true_nil : ∀ r bak wtmp,
      TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) v0
          { st with inp := true :: r, wBak := bak, wires := [], wTmp := wtmp } (empMR MR)) =
      some (mkKCfg p MR (some (.inl lab)) v0
        { st with inp := r, wBak := true :: bak, wires := [], wTmp := wtmp } (empMR MR)))
    (hstep_true_cons : ∀ r bak b t wtmp,
      TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) v0
          { st with inp := true :: r, wBak := bak, wires := b :: t, wTmp := wtmp } (empMR MR)) =
      some (mkKCfg p MR (some (.inl lab)) v0
        { st with inp := r, wBak := true :: bak, wires := t, wTmp := b :: wtmp } (empMR MR)))
    (ws : List Bool) :
    ∀ (k d : ℕ) (rest bak : List Bool),
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl lab)) v0
          { st with
            inp := List.replicate k true ++ false :: rest, wBak := bak,
            wires := ws.drop d, wTmp := (ws.take d).reverse } (empMR MR)) =
      some (mkKCfg p MR (some (.inl nextLab)) (vOut (ws[d + k]?.getD false))
        { st with
          inp := rest, wBak := (List.replicate k true ++ [false]).reverse ++ bak,
          wires := ws.drop (d + k), wTmp := (ws.take (d + k)).reverse } (empMR MR)) := by
  intro k
  induction k with
  | zero =>
    intro d rest bak
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    simp only [add_zero, List.replicate_zero, List.nil_append,
      List.reverse_singleton, List.singleton_append]
    rw [← drop_head?_eq_getElem? ws d]
    exact kStepIter_succ p MR 0 _ _ (hstep_false rest bak (ws.drop d) (ws.take d).reverse)
  | succ k ih =>
    intro d rest bak
    simp only [List.replicate_succ, List.cons_append]
    cases hd : ws.drop d with
    | nil =>
      have hge : ws.length ≤ d := List.drop_eq_nil_iff.mp hd
      have ht1 : ws.take (d + 1) = ws.take d := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
      have hd1 : ws.drop (d + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hst := hstep_true_nil (List.replicate k true ++ false :: rest) bak (ws.take d).reverse
      have ih' := ih (d + 1) rest (true :: bak)
      rw [ht1, hd1] at ih'
      rw [kStepIter_succ p MR (k + 1) _ _ hst, ih']
      have heq : d + 1 + k = d + (k + 1) := by omega
      rw [heq]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons b t =>
      have hlt : d < ws.length := by
        by_contra h
        rw [List.drop_of_length_le (by omega)] at hd
        cases hd
      have hb : ws[d] = b := by
        have h1 := drop_head?_eq_getElem? ws d
        rw [hd, List.head?_cons, List.getElem?_eq_getElem hlt] at h1
        injection h1 with h1; exact h1.symm
      have ht1 : (ws.take (d + 1)).reverse = b :: (ws.take d).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
          List.reverse_singleton, List.singleton_append, hb]
      have hd1 : ws.drop (d + 1) = t := by
        have h := List.drop_add_one_eq_tail_drop (l := ws) (i := d)
        rw [h, hd, List.tail_cons]
      have hst := hstep_true_cons (List.replicate k true ++ false :: rest) bak b t (ws.take d).reverse
      have ih' := ih (d + 1) rest (true :: bak)
      rw [ht1, hd1] at ih'
      rw [kStepIter_succ p MR (k + 1) _ _ hst, ih']
      have heq : d + 1 + k = d + (k + 1) := by omega
      rw [heq]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_moveWTmpToWires (lab nextLab : KLab p.natDegree) (st : KPreStks) (v : Kσ MR)
    (hstep_nil : ∀ ws, TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) v { st with wires := ws, wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl nextLab)) v { st with wires := ws, wTmp := [] } (empMR MR)))
    (hstep_cons : ∀ c t ws, TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl lab)) v { st with wires := ws, wTmp := c :: t } (empMR MR)) =
      some (mkKCfg p MR (some (.inl lab)) v { st with wires := c :: ws, wTmp := t } (empMR MR))) :
    ∀ (l ws : List Bool),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl lab)) v { st with wires := ws, wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl nextLab)) v { st with wires := l.reverse ++ ws, wTmp := [] } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro ws
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    exact kStepIter_succ p MR 0 _ _ (hstep_nil ws)
  | cons c t ih =>
    intro ws
    rw [List.length_cons, kStepIter_succ p MR (t.length + 1) _ _ (hstep_cons c t ws), ih (c :: ws)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_evalAppendMove (st : KPreStks) (tryBit b1 b2 : Bool) :
    ∀ (l acc : List Bool),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .evalAppendMove)) (.inl (0, tryBit, b1, b2, none))
          { st with wires := l, wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalAppendRest)) (.inl (0, tryBit, b1, b2, none))
        { st with wires := [!(b1 && b2)], wTmp := l.reverse ++ acc } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, kBit1, kBit2,
      KPreStks.get, KPreStks.set]
  | cons c t ih =>
    intro acc
    rw [List.length_cons]
    rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .evalAppendMove))
        (.inl (0, tryBit, b1, b2, none))
        { st with wires := t, wTmp := c :: acc } (empMR MR))]
    · rw [ih (c :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]

private lemma run_evalGateLoop (st : KPreStks) (tryBit : Bool) :
    ∀ (g : ℕ) (w bak ws : List Bool) (b1 b2 : Bool) (gs : List (ℕ × ℕ)) (rest : List Bool),
      klGates g w = some (gs, rest) →
      ∃ pref : List Bool, pref ++ rest = w ∧
        ∃ (b1' b2' : Bool), ∃ t ≤ pref.length + g * (4 * (ws.length + g) + 8) + 1,
          kStepIter p MR t
            (mkKCfg p MR (some (.inl .evalGateLoop)) (.inl (0, tryBit, b1, b2, none))
              { st with
                inp := w, wBak := bak, hTmp1 := List.replicate g true,
                wires := ws, wTmp := [] } (empMR MR)) =
          some (mkKCfg p MR (some (.inl .evalIdxO)) (.inl (0, tryBit, b1', b2', none))
            { st with
              inp := rest, wBak := pref.reverse ++ bak, hTmp1 := [],
              wires := gs.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) ws,
              wTmp := [] } (empMR MR)) := by
  intro g
  induction g with
  | zero =>
    intro w bak ws b1 b2 gs rest hg
    change some ([], w) = some (gs, rest) at hg
    cases hg
    refine ⟨[], rfl, b1, b2, 1, by omega, kStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
  | succ g ih =>
    intro w bak ws b1 b2 gs rest hg
    change (do let (a, bs1) ← klUnary w; let (b, bs2) ← klUnary bs1
               let (gs', bs3) ← klGates g bs2; some ((a, b) :: gs', bs3)) = some (gs, rest) at hg
    cases hu1 : klUnary w with
    | none => rw [hu1] at hg; cases hg
    | some p1 =>
      rw [hu1] at hg; dsimp only [Bind.bind, Option.bind] at hg
      cases hu2 : klUnary p1.2 with
      | none => rw [hu2] at hg; cases hg
      | some p2 =>
        rw [hu2] at hg; dsimp only [Bind.bind, Option.bind] at hg
        cases hg' : klGates g p2.2 with
        | none => rw [hg'] at hg; cases hg
        | some p3 =>
          rw [hg'] at hg; dsimp only [Bind.bind, Option.bind] at hg
          cases hg
          have hw1 : w = List.replicate p1.1 true ++ false :: p1.2 :=
            (klUnary_eq_some_iff w p1.1 p1.2).mp hu1
          have hw2 : p1.2 = List.replicate p2.1 true ++ false :: p2.2 :=
            (klUnary_eq_some_iff p1.2 p2.1 p2.2).mp hu2
          set pref1 := List.replicate p1.1 true ++ [false]
          set pref2 := List.replicate p2.1 true ++ [false]
          have hpre1 : pref1 ++ p1.2 = w := by simp [pref1, hw1]
          have hpre2 : pref2 ++ p2.2 = p1.2 := by simp [pref2, hw2]
          set v0 : Kσ MR := .inl (0, tryBit, b1, b2, none)
          set aVal := ws[p1.1]?.getD false
          set bVal := ws[p2.1]?.getD false
          set v1 : Kσ MR := .inl (0, tryBit, aVal, b2, none)
          set v2 : Kσ MR := .inl (0, tryBit, aVal, bVal, none)
          set stG : KPreStks := { st with hTmp1 := List.replicate g true }
          have hst0 : TM2.step (klProg p MR)
              (mkKCfg p MR (some (.inl .evalGateLoop)) v0
                { st with
                  inp := w, wBak := bak, hTmp1 := List.replicate (g + 1) true,
                  wires := ws, wTmp := [] } (empMR MR)) =
            some (mkKCfg p MR (some (.inl .evalIdxA)) v0
              { stG with inp := w, wBak := bak, wires := ws, wTmp := [] } (empMR MR)) := by
            simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v0, stG,
              KPreStks.get, KPreStks.set, List.replicate_succ]
          have hIdxA := run_evalIdx_aux p MR .evalIdxA .evalRestA stG v0
            (fun x => .inl (0, tryBit, x, b2, none))
            (fun r b w1 w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, setBit1, v0,
                KPreStks.get, KPreStks.set])
            (fun r b w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v0,
                KPreStks.get, KPreStks.set])
            (fun r b c t w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v0,
                KPreStks.get, KPreStks.set])
            ws p1.1 0 p1.2 bak
          simp only [List.drop_zero, List.take_zero, List.reverse_nil, zero_add, ← hw1] at hIdxA
          have hRestA := run_moveWTmpToWires p MR .evalRestA .evalIdxB
            { stG with inp := p1.2, wBak := pref1.reverse ++ bak } v1
            (fun w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v1,
                KPreStks.get, KPreStks.set])
            (fun c t w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v1,
                KPreStks.get, KPreStks.set])
            (ws.take p1.1).reverse (ws.drop p1.1)
          simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at hRestA
          have hIdxB := run_evalIdx_aux p MR .evalIdxB .evalRestB stG v1
            (fun x => .inl (0, tryBit, aVal, x, none))
            (fun r b w1 w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, setBit2, v1,
                KPreStks.get, KPreStks.set])
            (fun r b w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v1,
                KPreStks.get, KPreStks.set])
            (fun r b c t w2 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v1,
                KPreStks.get, KPreStks.set])
            ws p2.1 0 p2.2 (pref1.reverse ++ bak)
          simp only [List.drop_zero, List.take_zero, List.reverse_nil, zero_add, ← hw2] at hIdxB
          have hRestB := run_moveWTmpToWires p MR .evalRestB .evalAppendMove
            { stG with inp := p2.2, wBak := pref2.reverse ++ (pref1.reverse ++ bak) } v2
            (fun w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v2,
                KPreStks.get, KPreStks.set])
            (fun c t w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v2,
                KPreStks.get, KPreStks.set])
            (ws.take p2.1).reverse (ws.drop p2.1)
          simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at hRestB
          have hAppM := run_evalAppendMove p MR
            { stG with inp := p2.2, wBak := pref2.reverse ++ (pref1.reverse ++ bak) }
            tryBit aVal bVal ws []
          simp only [List.append_nil] at hAppM
          have hAppR := run_moveWTmpToWires p MR .evalAppendRest .evalGateLoop
            { stG with inp := p2.2, wBak := pref2.reverse ++ (pref1.reverse ++ bak) } v2
            (fun w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v2,
                KPreStks.get, KPreStks.set])
            (fun c t w1 => by
              simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, v2,
                KPreStks.get, KPreStks.set])
            ws.reverse [!(aVal && bVal)]
          simp only [List.reverse_reverse, List.length_reverse] at hAppR
          set ws' := ws ++ [!(aVal && bVal)]
          obtain ⟨pref3, hpre3, b1', b2', trec, htrec, hrecRun⟩ :=
            ih p2.2 (pref2.reverse ++ (pref1.reverse ++ bak)) ws' aVal bVal p3.1 p3.2 hg'
          have s1 := kStepIter_succ p MR (p1.1 + 1) _ _ hst0; rw [hIdxA] at s1
          have s2 := kStepIter_trans p MR s1 hRestA
          have s3 := kStepIter_trans p MR s2 hIdxB
          have s4 := kStepIter_trans p MR s3 hRestB
          have s5 := kStepIter_trans p MR s4 hAppM
          have s6 := kStepIter_trans p MR s5 hAppR
          have s7 := kStepIter_trans p MR s6 hrecRun
          refine ⟨pref1 ++ pref2 ++ pref3, ?_, b1', b2', _, ?_,
            by simpa only [List.foldl_cons, List.reverse_append, List.append_assoc, ws', aVal, bVal] using s7⟩
          · rw [List.append_assoc, List.append_assoc, hpre3, hpre2, hpre1]
          · have htk1 : (ws.take p1.1).length ≤ ws.length := by simp
            have htk2 : (ws.take p2.1).length ≤ ws.length := by simp
            have hws'_len : ws'.length = ws.length + 1 := by simp [ws']
            have hpre_len : (pref1 ++ pref2 ++ pref3).length =
                (p1.1 + 1) + (p2.1 + 1) + pref3.length := by simp [pref1, pref2]; omega
            have hmul : (g + 1) * (4 * (ws.length + (g + 1)) + 8) =
                g * (4 * (ws.length + (g + 1)) + 8) + (4 * (ws.length + (g + 1)) + 8) :=
              Nat.succ_mul _ _
            have hg_eq : ws'.length + g = ws.length + (g + 1) := by omega
            rw [hg_eq] at htrec
            omega

private lemma run_evalCirc (st : KPreStks) (tryBit : Bool)
    (w inpWires : List Bool) (g : List (ℕ × ℕ) × ℕ) (hdec : klDecCirc w = some g) :
    ∃ b2' : Bool, ∃ t ≤ 6 * (w.length + 1) * (inpWires.length + w.length + 4),
      kStepIter p MR t
        (mkKCfg p MR (some (.inl .evalReadG)) (.inl (0, tryBit, false, false, none))
          { st with
            inp := w, wBak := [], hTmp1 := [],
            wires := false :: true :: inpWires, wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .afterEval))
        (.inl (0, tryBit, klRun g inpWires, b2', none))
        { st with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) := by
  have hReadG : ∀ (k a : ℕ) (rest bak : List Bool),
      kStepIter p MR (k + 1)
        (mkKCfg p MR (some (.inl .evalReadG)) (.inl (0, tryBit, false, false, none))
          { st with
            inp := List.replicate k true ++ false :: rest, wBak := bak,
            hTmp1 := List.replicate a true,
            wires := false :: true :: inpWires, wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalGateLoop)) (.inl (0, tryBit, false, false, none))
        { st with
          inp := rest, wBak := (List.replicate k true ++ [false]).reverse ++ bak,
          hTmp1 := List.replicate (k + a) true,
          wires := false :: true :: inpWires, wTmp := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro a rest bak
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      simp only [zero_add, List.replicate_zero, List.nil_append,
        List.reverse_singleton, List.singleton_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set]
    | succ k ih =>
      intro a rest bak
      simp only [List.replicate_succ, List.cons_append]
      rw [kStepIter_succ p MR (k + 1) _ (mkKCfg p MR (some (.inl .evalReadG))
          (.inl (0, tryBit, false, false, none))
          { st with
            inp := List.replicate k true ++ false :: rest, wBak := true :: bak,
            hTmp1 := List.replicate (a + 1) true,
            wires := false :: true :: inpWires, wTmp := [] } (empMR MR))]
      · rw [ih (a + 1) rest (true :: bak)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 2; congr 1; congr 1; omega
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set,
          List.replicate_succ]
  have hCleanW : ∀ (l wtmp rest bak : List Bool) (v : Kσ MR) (hv : kOpt MR v = none)
      (hset : setOpt MR v none = v),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .evalCleanWires)) v
          { st with inp := rest, wBak := bak, hTmp1 := [], wires := l, wTmp := wtmp } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalCleanTmp)) v
        { st with inp := rest, wBak := bak, hTmp1 := [], wires := [], wTmp := wtmp } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro wtmp rest bak v hv hset
      rw [show ([] : List Bool).length + 1 = 1 from rfl]
      refine kStepIter_succ p MR 0 _ _ ?_
      cases v with
      | inl s =>
        rcases s with ⟨r, tr, b1, b2, o⟩
        simp only [setOpt, kOpt] at hv hset
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
      | inr s => simp [setOpt] at hset
    | cons c t ih =>
      intro wtmp rest bak v hv hset
      rw [List.length_cons]
      have hst : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .evalCleanWires)) v
            { st with inp := rest, wBak := bak, hTmp1 := [], wires := c :: t, wTmp := wtmp } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .evalCleanWires)) v
          { st with inp := rest, wBak := bak, hTmp1 := [], wires := t, wTmp := wtmp } (empMR MR)) := by
        cases v with
        | inl s =>
          rcases s with ⟨r, tr, b1, b2, o⟩
          simp only [setOpt, kOpt] at hv hset
          simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
        | inr s => simp [setOpt] at hset
      rw [kStepIter_succ p MR (t.length + 1) _ _ hst]
      exact ih wtmp rest bak v hv hset
  have hCleanT : ∀ (l rest bak : List Bool) (v : Kσ MR) (hv : kOpt MR v = none)
      (hset : setOpt MR v none = v),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .evalCleanTmp)) v
          { st with inp := rest, wBak := bak, hTmp1 := [], wires := [], wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .evalRestW)) v
        { st with inp := rest, wBak := bak, hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro rest bak v hv hset
      rw [show ([] : List Bool).length + 1 = 1 from rfl]
      refine kStepIter_succ p MR 0 _ _ ?_
      cases v with
      | inl s =>
        rcases s with ⟨r, tr, b1, b2, o⟩
        simp only [setOpt, kOpt] at hv hset
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
      | inr s => simp [setOpt] at hset
    | cons c t ih =>
      intro rest bak v hv hset
      rw [List.length_cons]
      have hst : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .evalCleanTmp)) v
            { st with inp := rest, wBak := bak, hTmp1 := [], wires := [], wTmp := c :: t } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .evalCleanTmp)) v
          { st with inp := rest, wBak := bak, hTmp1 := [], wires := [], wTmp := t } (empMR MR)) := by
        cases v with
        | inl s =>
          rcases s with ⟨r, tr, b1, b2, o⟩
          simp only [setOpt, kOpt] at hv hset
          simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
        | inr s => simp [setOpt] at hset
      rw [kStepIter_succ p MR (t.length + 1) _ _ hst]
      exact ih rest bak v hv hset
  have hRestW : ∀ (l rest : List Bool) (v : Kσ MR) (hv : kOpt MR v = none)
      (hset : setOpt MR v none = v),
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .evalRestW)) v
          { st with inp := rest, wBak := l, hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .afterEval)) v
        { st with inp := l.reverse ++ rest, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro rest v hv hset
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      cases v with
      | inl s =>
        rcases s with ⟨r, tr, b1, b2, o⟩
        simp only [setOpt, kOpt] at hv hset
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
      | inr s => simp [setOpt] at hset
    | cons c t ih =>
      intro rest v hv hset
      rw [List.length_cons]
      have hst : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .evalRestW)) v
            { st with inp := rest, wBak := c :: t, hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .evalRestW)) v
          { st with inp := c :: rest, wBak := t, hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) := by
        cases v with
        | inl s =>
          rcases s with ⟨r, tr, b1, b2, o⟩
          simp only [setOpt, kOpt] at hv hset
          simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, KPreStks.get, KPreStks.set, hv]
        | inr s => simp [setOpt] at hset
      rw [kStepIter_succ p MR (t.length + 1) _ _ hst, ih (c :: rest) v hv hset]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  -- Unpack `klDecCirc w = some g`
  unfold klDecCirc at hdec
  cases hu1 : klUnary w with
  | none => rw [hu1] at hdec; cases hdec
  | some p1 =>
    rw [hu1] at hdec; dsimp only [Bind.bind, Option.bind] at hdec
    cases hg : klGates p1.1 p1.2 with
    | none => rw [hg] at hdec; cases hdec
    | some p2 =>
      rw [hg] at hdec; dsimp only [Bind.bind, Option.bind] at hdec
      cases hu3 : klUnary p2.2 with
      | none => rw [hu3] at hdec; cases hdec
      | some p3 =>
        rw [hu3] at hdec; dsimp only [Bind.bind, Option.bind] at hdec
        cases hdec
        have hw1 : w = List.replicate p1.1 true ++ false :: p1.2 :=
          (klUnary_eq_some_iff w p1.1 p1.2).mp hu1
        have hw3 : p2.2 = List.replicate p3.1 true ++ false :: p3.2 :=
          (klUnary_eq_some_iff p2.2 p3.1 p3.2).mp hu3
        set pref1 := List.replicate p1.1 true ++ [false]
        set pref3 := List.replicate p3.1 true ++ [false]
        have hpre1 : pref1 ++ p1.2 = w := by simp [pref1, hw1]
        have hpre3 : pref3 ++ p3.2 = p2.2 := by simp [pref3, hw3]
        have s1 := hReadG p1.1 0 p1.2 []
        simp only [List.replicate_zero, add_zero, List.append_nil, ← hw1] at s1
        obtain ⟨pref2, hpre2, b1', b2', tg, htg, s2⟩ :=
          run_evalGateLoop p MR st tryBit p1.1 p1.2 pref1.reverse (false :: true :: inpWires)
            false false p2.1 p2.2 hg
        set wsFinal := p2.1.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)])
          (false :: true :: inpWires)
        have hwsF_len : wsFinal.length = inpWires.length + 2 + p1.1 := by
          have hgl := (klGates_length_le p1.1 p1.2 p2.1 p2.2 hg).1
          have hfl : ∀ (l : List (ℕ × ℕ)) (init : List Bool),
              (l.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) init).length =
              init.length + l.length := by
            intro l; induction l with
            | nil => intro init; simp
            | cons _ t ih =>
              intro init
              rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
              omega
          rw [hfl, hgl]; simp only [List.length_cons]
        set vBeforeO : Kσ MR := .inl (0, tryBit, b1', b2', none)
        set vAfterO : Kσ MR := .inl (0, tryBit, wsFinal[p3.1]?.getD false, b2', none)
        have s3 := run_evalIdx_aux p MR .evalIdxO .evalCleanWires { st with hTmp1 := [] }
          vBeforeO (fun x => .inl (0, tryBit, x, b2', none))
          (fun r b w1 w2 => by
            simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, setBit1, vBeforeO,
              KPreStks.get, KPreStks.set])
          (fun r b w2 => by
            simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, vBeforeO,
              KPreStks.get, KPreStks.set])
          (fun r b c t w2 => by
            simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, vBeforeO,
              KPreStks.get, KPreStks.set])
          wsFinal p3.1 0 p3.2 (pref2.reverse ++ pref1.reverse)
        simp only [List.drop_zero, List.take_zero, List.reverse_nil, zero_add, ← hw3] at s3
        have s4 := hCleanW (wsFinal.drop p3.1) (wsFinal.take p3.1).reverse p3.2
          (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)) vAfterO rfl rfl
        have s5 := hCleanT (wsFinal.take p3.1).reverse p3.2
          (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)) vAfterO rfl rfl
        have s6 := hRestW (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)) p3.2 vAfterO rfl rfl
        have hrev_w : (pref3.reverse ++ (pref2.reverse ++ pref1.reverse)).reverse ++ p3.2 = w := by
          simp only [List.reverse_append, List.reverse_reverse, List.append_assoc, hpre3, hpre2, hpre1]
        rw [hrev_w] at s6
        have c1 := kStepIter_trans p MR s1 s2
        have c2 := kStepIter_trans p MR c1 s3
        have c3 := kStepIter_trans p MR c2 s4
        have c4 := kStepIter_trans p MR c3 s5
        have c5 := kStepIter_trans p MR c4 s6
        refine ⟨b2', _, ?_, c5⟩
        have hlen123 : pref1.length + pref2.length + pref3.length ≤ w.length := by
          have : (pref1 ++ pref2 ++ pref3) ++ p3.2 = w := by
            simp only [List.append_assoc, hpre3, hpre2, hpre1]
          have := congrArg List.length this
          simp only [List.length_append] at this
          omega
        have hp1_le : p1.1 + 1 = pref1.length := by simp [pref1]
        have hp3_le : p3.1 + 1 = pref3.length := by simp [pref3]
        have hdr : (wsFinal.drop p3.1).length ≤ wsFinal.length := by simp
        have htk : (wsFinal.take p3.1).length ≤ wsFinal.length := by simp
        have htg' : tg ≤ pref2.length + p1.1 * (4 * (inpWires.length + 2 + p1.1) + 8) + 1 := by
          have hlen2 : (false :: true :: inpWires).length = inpWires.length + 2 := by simp
          rw [hlen2] at htg
          exact htg
        have hmul1 : p1.1 * (4 * (inpWires.length + 2 + p1.1) + 8) ≤
            w.length * (4 * (inpWires.length + w.length + 4)) := by
          have h1 : p1.1 ≤ w.length := by omega
          have h2 : 4 * (inpWires.length + 2 + p1.1) + 8 ≤ 4 * (inpWires.length + w.length + 4) := by omega
          exact Nat.mul_le_mul h1 h2
        have hmul2 : 6 * (w.length + 1) * (inpWires.length + w.length + 4) =
            w.length * (4 * (inpWires.length + w.length + 4)) +
            2 * (w.length * (inpWires.length + w.length + 4)) +
            6 * (inpWires.length + w.length + 4) := by ring
        have hlin : w.length ≤ w.length * (inpWires.length + w.length + 4) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [List.length_append, List.length_reverse]
        omega

/- Greedy `buildLoop` matching `klBuild g x y padLen k pref` -/

private lemma run_buildLoop (w x y : List Bool) (g : List (ℕ × ℕ) × ℕ) (padLen : ℕ)
    (hdec : klDecCirc w = some g) :
    let qCost := 2 * padLen + 6 + 6 * (w.length + 1) * (padLen + w.length + 4)
    ∀ (k : ℕ) (pref : List Bool) (remPad : ℕ),
      remPad = padLen - (delimit x ++ delimit y ++ delimit pref).length →
      (delimit x ++ delimit y ++ delimit pref).length + 2 * k ≤ padLen →
      ∃ (kRem' remPad' : ℕ), kRem' ≤ k ∧ remPad' ≤ remPad ∧
        ∃ t ≤ k * (2 * qCost + 4) + 1,
          kStepIter p MR t
            (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
              { inp := w, xStk := x.reverse, yStk := y.reverse,
                baseQ := (delimit x ++ delimit y).reverse,
                prefStk := pref.reverse, kRem := List.replicate k true,
                padStk := List.replicate remPad true } (empMR MR)) =
          some (mkKCfg p MR (some (.inl .finBuildY)) (st0 MR 0)
            { inp := w, xStk := x.reverse, yStk := y.reverse,
              baseQ := (delimit x ++ delimit y).reverse,
              prefStk := (klBuild g x y padLen k pref).reverse,
              kRem := List.replicate kRem' true,
              padStk := List.replicate remPad' true } (empMR MR)) := by
  intro qCost k
  induction k with
  | zero =>
    intro pref remPad _ _
    refine ⟨0, remPad, le_refl 0, le_refl remPad, 1, by omega, ?_⟩
    simp only [klBuild, List.replicate_zero]
    refine kStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  | succ k ih =>
    intro pref remPad hrem hpad_le
    have hrem_ge2 : 2 ≤ remPad := by omega
    set remPad' := remPad - 2
    have hrem_eq : remPad = remPad' + 2 := by omega
    have hrem'_eq : ∀ b : Bool,
        remPad' = padLen - (delimit x ++ delimit y ++ delimit (pref ++ [b])).length := fun b => by
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hrem ⊢
      omega
    have hstep0 : TM2.step (klProg p MR)
        (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
          { inp := w, xStk := x.reverse, yStk := y.reverse,
            baseQ := (delimit x ++ delimit y).reverse,
            prefStk := pref.reverse, kRem := List.replicate (k + 1) true,
            padStk := List.replicate remPad true } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .initPadCopy)) (.inl (0, true, false, false, none))
        { inp := w, xStk := x.reverse, yStk := y.reverse,
          baseQ := (delimit x ++ delimit y).reverse,
          prefStk := pref.reverse, kRem := List.replicate k true,
          padStk := List.replicate remPad' true } (empMR MR)) := by
      rw [hrem_eq]
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set,
        List.replicate_succ]
    set stBase : KPreStks :=
      { inp := w, xStk := x.reverse, yStk := y.reverse,
        baseQ := (delimit x ++ delimit y).reverse,
        prefStk := pref.reverse, kRem := List.replicate k true,
        padStk := List.replicate remPad' true }
    -- Run query with `tryBit = true`
    obtain ⟨ti1, hti1, hi1⟩ := run_initWires p MR stBase true x y pref remPad'
    have hq1_eq : delimit x ++ delimit y ++ delimit (pref ++ [true]) ++
        List.replicate remPad' true = klQuery x y (pref ++ [true]) padLen := by
      unfold klQuery; rw [hrem'_eq true]
    have hq1_len : (klQuery x y (pref ++ [true]) padLen).length = padLen := by
      simp only [klQuery, List.length_append, List.length_replicate, length_delimit,
        List.length_cons, List.length_nil] at hpad_le ⊢
      omega
    rw [hq1_eq] at hi1
    obtain ⟨b2_1, te1, hte1, he1⟩ :=
      run_evalCirc p MR stBase true w (klQuery x y (pref ++ [true]) padLen) g hdec
    have hti1_le : ti1 ≤ 2 * padLen + 6 := by
      have : remPad' + pref.length + (delimit x ++ delimit y).length ≤ padLen := by
        simp only [List.length_append, length_delimit] at hrem hpad_le ⊢; omega
      omega
    have hte1_le : te1 ≤ 6 * (w.length + 1) * (padLen + w.length + 4) := by
      rw [hq1_len] at hte1; exact hte1
    have s1 := kStepIter_succ p MR ti1 _ _ hstep0; rw [hi1] at s1
    have s2 := kStepIter_trans p MR s1 he1
    have hbuild_unfold :
        klBuild g x y padLen (k + 1) pref =
        if klRun g (klQuery x y (pref ++ [true]) padLen) then
          klBuild g x y padLen k (pref ++ [true])
        else if klRun g (klQuery x y (pref ++ [false]) padLen) then
          klBuild g x y padLen k (pref ++ [false])
        else pref := rfl
    rw [hbuild_unfold]
    cases hrun1 : klRun g (klQuery x y (pref ++ [true]) padLen) with
    | true =>
      rw [if_pos rfl]
      have s2' := s2.trans (congrArg (fun b : Bool =>
        some (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, true, b, b2_1, none))
          { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR))) hrun1)
      have ha1 : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, true, true, b2_1, none))
            { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
          { inp := w, xStk := x.reverse, yStk := y.reverse,
            baseQ := (delimit x ++ delimit y).reverse,
            prefStk := (pref ++ [true]).reverse, kRem := List.replicate k true,
            padStk := List.replicate remPad' true } (empMR MR)) := by
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kBit1, kTry, st0, stBase,
          KPreStks.get, KPreStks.set]
      obtain ⟨kR', rP', hkR', hrP', trec, htrec, hrecRun⟩ :=
        ih (pref ++ [true]) remPad' (hrem'_eq true)
          (by simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hpad_le ⊢; omega)
      have s3 := kStepIter_succ p MR trec _ _ ha1; rw [hrecRun] at s3
      have s4 := kStepIter_trans p MR s2' s3
      refine ⟨kR', rP', by omega, by omega, _, ?_, s4⟩
      have hmul : (k + 1) * (2 * qCost + 4) = k * (2 * qCost + 4) + (2 * qCost + 4) := Nat.succ_mul _ _
      omega
    | false =>
      rw [if_neg Bool.false_ne_true]
      have s2' := s2.trans (congrArg (fun b : Bool =>
        some (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, true, b, b2_1, none))
          { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR))) hrun1)
      have ha1 : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, true, false, b2_1, none))
            { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
        some (mkKCfg p MR (some (.inl .initPadCopy)) (.inl (0, false, false, false, none))
          stBase (empMR MR)) := by
        simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kBit1, kTry, stBase, KPreStks.get, KPreStks.set]
      -- Run query with `tryBit = false`
      obtain ⟨ti2, hti2, hi2⟩ := run_initWires p MR stBase false x y pref remPad'
      have hq2_eq : delimit x ++ delimit y ++ delimit (pref ++ [false]) ++
          List.replicate remPad' true = klQuery x y (pref ++ [false]) padLen := by
        unfold klQuery; rw [hrem'_eq false]
      have hq2_len : (klQuery x y (pref ++ [false]) padLen).length = padLen := by
        simp only [klQuery, List.length_append, List.length_replicate, length_delimit,
          List.length_cons, List.length_nil] at hpad_le ⊢
        omega
      rw [hq2_eq] at hi2
      obtain ⟨b2_2, te2, hte2, he2⟩ :=
        run_evalCirc p MR stBase false w (klQuery x y (pref ++ [false]) padLen) g hdec
      have hti2_le : ti2 ≤ 2 * padLen + 6 := by
        have : remPad' + pref.length + (delimit x ++ delimit y).length ≤ padLen := by
          simp only [List.length_append, length_delimit] at hrem hpad_le ⊢; omega
        omega
      have hte2_le : te2 ≤ 6 * (w.length + 1) * (padLen + w.length + 4) := by
        rw [hq2_len] at hte2; exact hte2
      have s3 := kStepIter_succ p MR ti2 _ _ ha1; rw [hi2] at s3
      have s4 := kStepIter_trans p MR s2' s3
      have s5 := kStepIter_trans p MR s4 he2
      cases hrun2 : klRun g (klQuery x y (pref ++ [false]) padLen) with
      | true =>
        rw [if_pos rfl]
        have s5' := s5.trans (congrArg (fun b : Bool =>
          some (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, false, b, b2_2, none))
            { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR))) hrun2)
        have ha2 : TM2.step (klProg p MR)
            (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, false, true, b2_2, none))
              { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
          some (mkKCfg p MR (some (.inl .buildLoop)) (st0 MR 0)
            { inp := w, xStk := x.reverse, yStk := y.reverse,
              baseQ := (delimit x ++ delimit y).reverse,
              prefStk := (pref ++ [false]).reverse, kRem := List.replicate k true,
              padStk := List.replicate remPad' true } (empMR MR)) := by
          simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kBit1, kTry, st0, stBase,
            KPreStks.get, KPreStks.set]
        obtain ⟨kR', rP', hkR', hrP', trec, htrec, hrecRun⟩ :=
          ih (pref ++ [false]) remPad' (hrem'_eq false)
            (by simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hpad_le ⊢; omega)
        have s6 := kStepIter_succ p MR trec _ _ ha2; rw [hrecRun] at s6
        have s7 := kStepIter_trans p MR s5' s6
        refine ⟨kR', rP', by omega, by omega, _, ?_, s7⟩
        have hmul : (k + 1) * (2 * qCost + 4) = k * (2 * qCost + 4) + (2 * qCost + 4) := Nat.succ_mul _ _
        omega
      | false =>
        rw [if_neg Bool.false_ne_true]
        have s5' := s5.trans (congrArg (fun b : Bool =>
          some (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, false, b, b2_2, none))
            { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR))) hrun2)
        have ha2 : TM2.step (klProg p MR)
            (mkKCfg p MR (some (.inl .afterEval)) (.inl (0, false, false, b2_2, none))
              { stBase with inp := w, wBak := [], hTmp1 := [], wires := [], wTmp := [] } (empMR MR)) =
          some (mkKCfg p MR (some (.inl .finBuildY)) (st0 MR 0)
            { inp := w, xStk := x.reverse, yStk := y.reverse,
              baseQ := (delimit x ++ delimit y).reverse,
              prefStk := pref.reverse, kRem := List.replicate k true,
              padStk := List.replicate remPad' true } (empMR MR)) := by
          simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kBit1, kTry, st0, stBase,
            KPreStks.get, KPreStks.set]
        have s6 := kStepIter_succ p MR 0 _ _ ha2
        have s7 := kStepIter_trans p MR s5' s6
        refine ⟨k, remPad', by omega, by omega, _, ?_, s7⟩
        have hmul : (k + 1) * (2 * qCost + 4) = k * (2 * qCost + 4) + (2 * qCost + 4) := Nat.succ_mul _ _
        omega

/- Phase 5: build `(delimit x ++ y).reverse`, emit `bitEncode (delimit x ++ y, z)`, run `MR` -/

private lemma run_finBuild_emitMR (st : KPreStks) (x y z : List Bool) :
    ∃ t ≤ 5 * x.length + 3 * y.length + z.length + 7,
      kStepIter p MR t
        (mkKCfg p MR (some (.inl .finBuildY)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := y.reverse, prefStk := z.reverse,
            wires := [], wTmp := [] } (empMR MR)) =
      some (mkKCfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState)
        { st with xStk := [], yStk := [], prefStk := [], wires := [], wTmp := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode (delimit x ++ y, z))))) := by
  have hFY : ∀ l acc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .finBuildY)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := l, prefStk := z.reverse,
            wires := [], wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .finBuildX)) (st0 MR 0)
        { st with
          xStk := x.reverse, yStk := [], prefStk := z.reverse,
          wires := [], wTmp := false :: (l.reverse ++ acc) } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .finBuildY)) (st0 MR 0)
          { st with
            xStk := x.reverse, yStk := t, prefStk := z.reverse,
            wires := [], wTmp := c :: acc } (empMR MR))]
      · rw [ih (c :: acc)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hFX : ∀ l acc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .finBuildX)) (st0 MR 0)
          { st with
            xStk := l, yStk := [], prefStk := z.reverse,
            wires := [], wTmp := acc } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .finRevZ)) (st0 MR 0)
        { st with
          xStk := [], yStk := [], prefStk := z.reverse,
          wires := [], wTmp := l.foldl (fun a c => true :: c :: a) acc } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.foldl_nil]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .finBuildX)) (st0 MR 0)
          { st with
            xStk := t, yStk := [], prefStk := z.reverse,
            wires := [], wTmp := true :: c :: acc } (empMR MR))]
      · rw [ih (true :: c :: acc)]; simp only [List.foldl_cons]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hFR : ∀ l acc,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .finRevZ)) (st0 MR 0)
          { st with
            xStk := [], yStk := [], prefStk := z.reverse,
            wires := acc, wTmp := l } (empMR MR)) =
      some (mkKCfg p MR (some (.inl .emitMRW)) (st0 MR 0)
        { st with
          xStk := [], yStk := [], prefStk := z.reverse,
          wires := l.reverse ++ acc, wTmp := [] } (empMR MR)) := by
    intro l; induction l with
    | nil =>
      intro acc; rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons c t ih =>
      intro acc; rw [List.length_cons]
      rw [kStepIter_succ p MR (t.length + 1) _ (mkKCfg p MR (some (.inl .finRevZ)) (st0 MR 0)
          { st with
            xStk := [], yStk := [], prefStk := z.reverse,
            wires := c :: acc, wTmp := t } (empMR MR))]
      · rw [ih (c :: acc)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
  have hEmW : ∀ l tail,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .emitMRW)) (st0 MR 0)
          { st with
            xStk := [], yStk := [], prefStk := l,
            wires := (delimit x ++ y).reverse, wTmp := [] }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkKCfg p MR (some (.inl .emitMRX)) (st0 MR 0)
        { st with
          xStk := [], yStk := [], prefStk := [],
          wires := (delimit x ++ y).reverse, wTmp := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (false :: bitEncode l.reverse ++ tail)))) := by
    intro l; induction l with
    | nil =>
      intro tail
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
        List.cons_append, List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp only [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, mkKStk_inl, mkKStk_inr,
        KPreStks.get, KPreStks.set, List.head?_nil, Option.isSome_none, cond_false,
        update_mkKStk_inl, update_mkKStk_inr, List.tail_nil]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkKStk]
        by_cases h : j = MR.tm.k₀
        · subst h; simp [Function.update]
        · simp [Function.update, h]
    | cons b t ih =>
      intro tail; rw [List.length_cons]
      have hstep : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .emitMRW)) (st0 MR 0)
            { st with
              xStk := [], yStk := [], prefStk := b :: t,
              wires := (delimit x ++ y).reverse, wTmp := [] }
            (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
              (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
        some (mkKCfg p MR (some (.inl .emitMRW)) (st0 MR 0)
          { st with
            xStk := [], yStk := [], prefStk := t,
            wires := (delimit x ++ y).reverse, wTmp := [] }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (true :: b :: false :: tail)))) := by
        simp only [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, mkKStk_inl, mkKStk_inr,
          KPreStks.get, KPreStks.set, List.head?_cons, Option.isSome_some, cond_true,
          Option.getD_some, update_mkKStk_inl, update_mkKStk_inr, List.tail_cons]
        congr 2; funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkKStk]
          by_cases h : j = MR.tm.k₀
          · subst h; simp [Function.update]
          · simp [Function.update, h]
      rw [kStepIter_succ p MR (t.length + 1) _ _ hstep, ih (true :: b :: false :: tail)]
      have hbe : ∀ a : List Bool, bitEncode (a ++ [b]) = bitEncode a ++ [true, b, false] := by
        intro a; induction a with
        | nil => rfl
        | cons h r iha => simp only [List.cons_append, bitEncode_list_cons, iha]
      rw [List.reverse_cons, hbe t.reverse]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
  have hEmX : ∀ l tail,
      kStepIter p MR (l.length + 1)
        (mkKCfg p MR (some (.inl .emitMRX)) (st0 MR 0)
          { st with xStk := [], yStk := [], prefStk := [], wires := l, wTmp := [] }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkKCfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState)
        { st with xStk := [], yStk := [], prefStk := [], wires := [], wTmp := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (delimitBitBody l.reverse ++ tail)))) := by
    intro l; induction l with
    | nil =>
      intro tail
      rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, delimitBitBody,
        List.nil_append]
      refine kStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, KPreStks.get, KPreStks.set]
    | cons b t ih =>
      intro tail; rw [List.length_cons]
      have hstep : TM2.step (klProg p MR)
          (mkKCfg p MR (some (.inl .emitMRX)) (st0 MR 0)
            { st with xStk := [], yStk := [], prefStk := [], wires := b :: t, wTmp := [] }
            (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
              (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
        some (mkKCfg p MR (some (.inl .emitMRX)) (st0 MR 0)
          { st with xStk := [], yStk := [], prefStk := [], wires := t, wTmp := [] }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀
            (List.map MR.inputAlphabet.invFun
              (true :: true :: true :: b :: true :: false :: tail)))) := by
        simp only [TM2.step, klProg, TM2.stepAux, mkKCfg, kOpt, setOpt, st0, mkKStk_inl, mkKStk_inr,
          KPreStks.get, KPreStks.set, List.head?_cons, Option.isSome_some, cond_true,
          Option.getD_some, update_mkKStk_inl, update_mkKStk_inr, List.tail_cons]
        congr 2; funext j; rcases j with j | j
        · cases j <;> rfl
        · dsimp only [mkKStk]
          by_cases h : j = MR.tm.k₀
          · subst h; simp [Function.update]
          · simp [Function.update, h]
      rw [kStepIter_succ p MR (t.length + 1) _ _ hstep,
        ih (true :: true :: true :: b :: true :: false :: tail)]
      rw [List.reverse_cons, delimitBitBody_append]
      simp only [delimitBitBody, List.append_assoc, List.cons_append, List.nil_append]
  have hemp_upd :
      (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
        (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun [])) = empMR MR := by
    funext j; by_cases h : j = MR.tm.k₀
    · subst h; simp [Function.update, empMR]
    · simp [Function.update, h, empMR]
  have s1 := hFY y.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s1
  have s2 := hFX x.reverse (false :: y)
  simp only [List.length_reverse, delimit_eq_foldl_reverse] at s2
  have s3 := hFR (delimit x ++ y) []
  simp only [List.append_nil] at s3
  have s4 := hEmW z.reverse []
  simp only [hemp_upd, List.length_reverse, List.reverse_reverse, List.append_nil] at s4
  have s5 := hEmX (delimit x ++ y).reverse (false :: bitEncode z)
  simp only [List.length_reverse, List.reverse_reverse] at s5
  have hbe : delimitBitBody (delimit x ++ y) ++ (false :: bitEncode z) =
      bitEncode (delimit x ++ y, z) := by
    rw [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc, List.singleton_append]
  rw [hbe] at s5
  have c1 := kStepIter_trans p MR s1 s2
  have c2 := kStepIter_trans p MR c1 s3
  have c3 := kStepIter_trans p MR c2 s4
  have c4 := kStepIter_trans p MR c3 s5
  refine ⟨_, ?_, c4⟩
  simp only [List.length_append, length_delimit]; omega

/- =========================================================================
   Section 5: End-to-end correctness & polynomial time bound
   ========================================================================= -/

private noncomputable def klNMPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p

private noncomputable def klMMPoly : Polynomial ℕ :=
  p.comp (klNMPoly p)

private noncomputable def klPLPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 2 * klMMPoly p + Polynomial.C 3

private noncomputable def klQCostPoly : Polynomial ℕ :=
  Polynomial.C 2 * klPLPoly p + Polynomial.C 6 +
  Polynomial.C 6 * (Polynomial.X + Polynomial.C 1) * (klPLPoly p + Polynomial.X + Polynomial.C 4)

private noncomputable def klTimePoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.C (p.natDegree + 1) *
    (p.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  Polynomial.C (p.natDegree + 1) *
    (p.comp (klNMPoly p + Polynomial.C 1) * (Polynomial.C 2 * klNMPoly p + Polynomial.C 4) +
      Polynomial.C 3) +
  p * (Polynomial.C 2 * klQCostPoly p + Polynomial.C 4) +
  MR.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p) +
  Polynomial.C 10 * klMMPoly p + Polynomial.C 15 * p + Polynomial.C 60 * Polynomial.X + Polynomial.C 120

private lemma klTimePoly_eval (N : ℕ) :
    let PN := p.eval N
    let NM := 2 * N + 1 + PN
    let MM := p.eval NM
    let PL := 2 * N + 2 * PN + 2 * MM + 3
    let QC := 2 * PL + 6 + 6 * (N + 1) * (PL + N + 4)
    (klTimePoly p MR).eval N =
      2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
      (p.natDegree + 1) * (p.eval (NM + 1) * (2 * NM + 4) + 3) +
      PN * (2 * QC + 4) +
      MR.time.eval (6 * N + 1 + 3 * PN) +
      10 * MM + 15 * PN + 60 * N + 120 := by
  simp only [klTimePoly, klQCostPoly, klPLPoly, klMMPoly, klNMPoly,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]

private lemma klBuild_length_le_local (g : List (ℕ × ℕ) × ℕ) (x y : List Bool) (padLen : ℕ) :
    ∀ (k : ℕ) (pref : List Bool), (klBuild g x y padLen k pref).length ≤ pref.length + k := by
  intro k
  induction k with
  | zero => intro pref; simp [klBuild]
  | succ k ih =>
    intro pref
    change (if klRun g (klQuery x y (pref ++ [true]) padLen) then
        klBuild g x y padLen k (pref ++ [true])
      else if klRun g (klQuery x y (pref ++ [false]) padLen) then
        klBuild g x y padLen k (pref ++ [false])
      else pref).length ≤ pref.length + (k + 1)
    split_ifs
    · have h := ih (pref ++ [true]); simp at h; omega
    · have h := ih (pref ++ [false]); simp at h; omega
    · omega

private lemma kl_exists_steps (uy : List Bool × List Bool) :
    ∃ t ≤ (klTimePoly p MR).eval (bitEncode uy).length,
      kStepIter p MR t (initList (klTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode uy))) =
      some (haltList (klTM p MR) (List.map (Equiv.refl Bool).invFun [klSpec p R uy])) := by
  rcases uy with ⟨u, y⟩
  set N := (bitEncode (u, y)).length
  have hN_eq : N = 6 * u.length + 1 + 3 * y.length := bitEncode_pair_len u y
  have hres_eq : ∀ b1 b2 : Bool, b1 = b2 →
      some (haltList (klTM p MR) (List.map (Equiv.refl Bool).invFun [b1])) =
      some (haltList (klTM p MR) (List.map (Equiv.refl Bool).invFun [b2])) :=
    fun _ _ h => congrArg (fun b : Bool =>
      some (haltList (klTM p MR) (List.map (Equiv.refl Bool).invFun [b]))) h
  have hinit : initList (klTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode (u, y))) =
      mkKCfg p MR (some (.inl .decodeU)) (st0 MR 0)
        { inp := delimit (bitEncode u) ++ bitEncode y } (empMR MR) := by
    dsimp only [initList, mkKCfg, klTM]
    congr 1; funext k; rcases k with k | k
    · cases k <;> simp [KPreStks.get, bitEncode_pair]
    · simp [empMR]
  rw [hinit]
  have hdU := run_decodeU p MR u y []
  simp only [List.append_nil] at hdU
  have hdY := run_decodeY p MR y u.reverse []
  simp only [List.append_nil] at hdY
  have hrU := run_revU p MR y.reverse u.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrU
  have s1 := kStepIter_trans p MR hdU hdY
  have s2 := kStepIter_trans p MR s1 hrU
  have hpX := run_parseX p MR y.reverse u [] 0
  simp only [List.replicate_zero, add_zero, List.append_nil, List.length_nil] at hpX
  cases huX : undelimit u with
  | none =>
    rw [huX] at hpX; dsimp only at hpX
    obtain ⟨tx, htx, u', acc', n', hlen', hrunX⟩ := hpX
    set stF : KPreStks :=
      { inp := u', xStk := acc', yStk := y.reverse, nStk := List.replicate n' true }
    have hd := run_drainAll p MR false stF rfl
    have s3 := kStepIter_trans p MR s2 hrunX
    have s4 := kStepIter_trans p MR s3 hd
    refine ⟨_, ?_, s4.trans (hres_eq _ _ (by simp [klSpec, huX]))⟩
    rw [klTimePoly_eval]
    simp only [stF, KPreStks.totalLen, List.length_nil, List.length_reverse, List.length_replicate] at hlen' ⊢
    have hlin : u.length + 1 + (y.length + 1) + (u.length + 1) + tx +
        (u'.length + 0 + acc'.length + y.length + 0 + 0 + 0 + 0 + n' + 0 + 0 + 0 + 0 + 0 + 14) ≤
        60 * N + 120 := by linarith [hN_eq, htx, hlen']
    exact hlin.trans (by apply Nat.add_le_add_right; exact Nat.le_add_left _ _)
  | some pair =>
    rcases pair with ⟨x, w⟩
    rw [huX] at hpX; dsimp only at hpX
    have hlenX := undelimit_length_le u x w huX
    have s3 := kStepIter_trans p MR s2 hpX
    -- Horner Call #0: `py := p.eval x.length`
    obtain ⟨th0, hth0, hH0⟩ := run_horner p MR 0
      { inp := w, xStk := x.reverse, yStk := y.reverse } x.length
    dsimp only [hornerRetLab] at hH0
    have hth0_N : th0 ≤ (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
      have hp1 : p.eval (x.length + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
      have hm1 : p.eval (x.length + 1) * (2 * x.length + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
        Nat.mul_le_mul hp1 (by omega)
      exact hth0.trans (Nat.mul_le_mul_left _ (by omega))
    set py := p.eval x.length
    have hpy_le_PN : py ≤ p.eval N := eval_mono_nat p (by omega)
    have s4 := kStepIter_trans p MR s3 hH0
    -- Branch on `y.length ≤ py`
    by_cases hy : y.length ≤ py
    · have hcmp := run_cmpYPy_le p MR
        { inp := w, xStk := x.reverse, nStk := List.replicate x.length true }
        y.reverse [] py (by simpa using hy)
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hcmp
      have hry0 := run_restY0 p MR
        { inp := w, xStk := x.reverse, nStk := List.replicate x.length true,
          pStk := List.replicate (py - y.length) true } y []
      simp only [List.append_nil] at hry0
      have s5 := kStepIter_trans p MR s4 hcmp
      have s6 := kStepIter_trans p MR s5 hry0
      -- Validate `klDecCirc w`
      have hvc := run_valCirc p MR
        { xStk := x.reverse, yStk := y.reverse,
          nStk := List.replicate x.length true, pStk := List.replicate (py - y.length) true } w
      cases hdec : klDecCirc w with
      | none =>
        rw [hdec] at hvc; dsimp only at hvc
        obtain ⟨tv, htv, w', bak', g', hlen', hrunV⟩ := hvc
        set stF : KPreStks :=
          { inp := w', wBak := bak', xStk := x.reverse, yStk := y.reverse,
            nStk := List.replicate x.length true, pStk := List.replicate (py - y.length) true,
            hTmp1 := List.replicate g' true }
        have hd := run_drainAll p MR false stF rfl
        have s7 := kStepIter_trans p MR s6 hrunV
        have s8 := kStepIter_trans p MR s7 hd
        refine ⟨_, ?_, s8.trans (hres_eq _ _ ?_)⟩
        · rw [klTimePoly_eval]
          simp only [stF, KPreStks.totalLen, List.length_nil, List.length_reverse,
            List.length_replicate] at hlen' ⊢
          have hsub_le : py - y.length ≤ py := Nat.sub_le py y.length
          have h2h : 2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) =
              (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
              (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by ring
          refine le_trans (b := 2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
              15 * p.eval N + 60 * N + 120) ?_ ?_
          · linarith [hN_eq, hlenX, hth0_N, hpy_le_PN, htv, hlen', hsub_le, h2h]
          · have h8 : ∀ a b c d e f g h : ℕ, a + f + g + h ≤ a + b + c + d + e + f + g + h :=
              fun _ _ _ _ _ _ _ _ => by omega
            exact h8 _ _ _ _ _ _ _ _
        · dsimp only [klSpec]; rw [huX]; dsimp only; rw [if_pos hy, hdec]
      | some g =>
        rw [hdec] at hvc; dsimp only at hvc
        obtain ⟨tv, htv, hrunV⟩ := hvc
        have s7 := kStepIter_trans p MR s6 hrunV
        -- Prepare Horner #1: `M := p.eval (2 * x.length + 1 + py)`
        obtain ⟨tpm, htpm, hpmRun⟩ := run_prepM p MR { inp := w } x y (py - y.length)
        have hy_add : y.length + (py - y.length) = py := by omega
        rw [hy_add] at hpmRun
        have s8 := kStepIter_trans p MR s7 hpmRun
        set nM := 2 * x.length + 1 + py
        set NM := 2 * N + 1 + p.eval N
        have hnM_le : nM ≤ NM := by omega
        obtain ⟨th1, hth1, hH1⟩ := run_horner p MR 1
          { inp := w, xStk := x.reverse, yStk := y.reverse,
            padStk := List.replicate (2 * (py - y.length)) true } nM
        dsimp only [hornerRetLab] at hH1
        have hth1_N : th1 ≤ (p.natDegree + 1) * (p.eval (NM + 1) * (2 * NM + 4) + 3) := by
          have hp1 : p.eval (nM + 1) ≤ p.eval (NM + 1) := eval_mono_nat p (by omega)
          have hm1 : p.eval (nM + 1) * (2 * nM + 4) ≤ p.eval (NM + 1) * (2 * NM + 4) :=
            Nat.mul_le_mul hp1 (by omega)
          exact hth1.trans (Nat.mul_le_mul_left _ (by omega))
        set M := p.eval nM
        set MM := p.eval NM
        have hM_le_MM : M ≤ MM := eval_mono_nat p hnM_le
        have s9 := kStepIter_trans p MR s8 hH1
        -- Add `2*M` to `padStk`, build `baseQ`, prepare Horner #2 (`lxy`)
        obtain ⟨tpl, htpl, hplRun⟩ := run_prepLxy p MR { inp := w } x y (2 * (py - y.length)) M nM
        have s10 := kStepIter_trans p MR s9 hplRun
        set nLxy := 2 * x.length + 1 + y.length
        have hnLxy_eq : (delimit x ++ y).length = nLxy := by
          simp only [List.length_append, length_delimit]; omega
        have hnLxy_le_N : nLxy ≤ N := by omega
        obtain ⟨th2, hth2, hH2⟩ := run_horner p MR 2
          { inp := w, xStk := x.reverse, yStk := y.reverse,
            baseQ := (delimit x ++ delimit y).reverse,
            padStk := List.replicate (2 * M + 2 * (py - y.length)) true } nLxy
        dsimp only [hornerRetLab] at hH2
        have hth2_N : th2 ≤ (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
          have hp1 : p.eval (nLxy + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
          have hm1 : p.eval (nLxy + 1) * (2 * nLxy + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
            Nat.mul_le_mul hp1 (by omega)
          exact hth2.trans (Nat.mul_le_mul_left _ (by omega))
        set lxy := p.eval nLxy
        have hlxy_le_M : lxy ≤ M := eval_mono_nat p (by omega)
        have hlxy_le_PN : lxy ≤ p.eval N := eval_mono_nat p hnLxy_le_N
        have s11 := kStepIter_trans p MR s10 hH2
        have hml := run_moveLxy_drainN2 p MR
          { inp := w, xStk := x.reverse, yStk := y.reverse,
            baseQ := (delimit x ++ delimit y).reverse,
            padStk := List.replicate (2 * M + 2 * (py - y.length)) true } lxy nLxy
        have s12 := kStepIter_trans p MR s11 hml
        -- Phase 4: run `buildLoop`
        set padLen := 2 * x.length + 2 * py + 2 * M + 3
        set PL := 2 * N + 2 * p.eval N + 2 * MM + 3
        have hpad_le_PL : padLen ≤ PL := by omega
        have hrem0 : 2 * M + 2 * (py - y.length) =
            padLen - (delimit x ++ delimit y ++ delimit []).length := by
          simp only [List.length_append, length_delimit, List.length_nil]; omega
        have hpad_bound : (delimit x ++ delimit y ++ delimit []).length + 2 * lxy ≤ padLen := by
          simp only [List.length_append, length_delimit, List.length_nil]; omega
        obtain ⟨kRem', remPad', hkRem', hremPad', tb, htb, hbRun⟩ :=
          run_buildLoop p MR w x y g padLen hdec lxy [] (2 * M + 2 * (py - y.length))
            hrem0 hpad_bound
        set z := klBuild g x y padLen lxy []
        have hz_len : z.length ≤ lxy := by
          have := klBuild_length_le_local g x y padLen lxy []
          simpa using this
        have htb_N : tb ≤ p.eval N * (2 * (2 * PL + 6 + 6 * (N + 1) * (PL + N + 4)) + 4) + 1 := by
          have h1 : (w.length + 1) * (padLen + w.length + 4) ≤ (N + 1) * (PL + N + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h1' : 6 * (w.length + 1) * (padLen + w.length + 4) ≤
              6 * (N + 1) * (PL + N + 4) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
            exact Nat.mul_le_mul_left 6 h1
          have h2 : 2 * (2 * padLen + 6 + 6 * (w.length + 1) * (padLen + w.length + 4)) + 4 ≤
              2 * (2 * PL + 6 + 6 * (N + 1) * (PL + N + 4)) + 4 := by omega
          have h3 := Nat.mul_le_mul hlxy_le_PN h2
          omega
        have s13 := kStepIter_trans p MR s12 hbRun
        -- Phase 5: build `(delimit x ++ y).reverse`, emit `MR` input, run `MR`, drain
        set stMR : KPreStks :=
          { inp := w, baseQ := (delimit x ++ delimit y).reverse,
            kRem := List.replicate kRem' true, padStk := List.replicate remPad' true }
        obtain ⟨tf, htf, hfRun⟩ := run_finBuild_emitMR p MR stMR x y z
        have s14 := kStepIter_trans p MR s13 hfRun
        have hmr := MR.outputsFun (delimit x ++ y, z)
        have hmr_init :
            mkKCfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState) stMR
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₀
                (List.map MR.inputAlphabet.invFun (bitEncode (delimit x ++ y, z)))) =
            liftMRCfg p MR stMR (initList MR.tm
              (List.map MR.inputAlphabet.invFun (bitEncode (delimit x ++ y, z)))) := by
          dsimp only [liftMRCfg, initList, mkKCfg]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkKStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        have hmrRun := run_MR_iter p MR stMR hmr.steps _ _ hmr.evals_in_steps
        dsimp only [bitEncode] at hmr_init
        rw [← hmr_init] at hmrRun
        have hmr_halt :
            liftMRCfg p MR stMR (haltList MR.tm
              (List.map MR.outputAlphabet.invFun (bitEncode (R (delimit x ++ y, z))))) =
            mkKCfg p MR (some (.inl .afterMR)) (st0 MR 0) stMR
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (delimit x ++ y, z))]) := by
          dsimp only [liftMRCfg, haltList, mkKCfg, bitEncode_bool, List.map_cons, List.map_nil]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkKStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        dsimp only [bitEncode] at hmr_halt
        rw [hmr_halt] at hmrRun
        have s15 := kStepIter_trans p MR s14 hmrRun
        have hmr_le : hmr.steps ≤ MR.time.eval (6 * N + 1 + 3 * p.eval N) := by
          have h0 := hmr.steps_le_m
          have hl : ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
              (delimit x ++ y, z)).length = 6 * (delimit x ++ y).length + 1 + 3 * z.length :=
            bitEncode_pair_len (delimit x ++ y) z
          exact (le_trans h0 (le_of_eq (congrArg MR.time.eval hl))).trans
            (eval_mono_nat MR.time (by omega))
        have hafter : TM2.step (klProg p MR)
            (mkKCfg p MR (some (.inl .afterMR)) (st0 MR 0) stMR
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (delimit x ++ y, z))])) =
          some (mkKCfg p MR (some (.inl (.drainAll (R (delimit x ++ y, z)) 0))) (st0 MR 0)
            stMR (empMR MR)) := by
          cases hR : R (delimit x ++ y, z) with
          | false =>
            simp only [TM2.step, klProg, TM2.stepAux, kOpt, setOpt, st0, mkKCfg, mkKStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkKStk_inr,
              List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv false, cond_false]
            congr 2; funext j; rcases j with j | j
            · cases j <;> rfl
            · dsimp only [mkKStk]
              by_cases h : j = MR.tm.k₁
              · subst h; simp [Function.update, empMR]
              · simp [Function.update, h, empMR]
          | true =>
            simp only [TM2.step, klProg, TM2.stepAux, kOpt, setOpt, st0, mkKCfg, mkKStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkKStk_inr,
              List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv true, cond_true]
            congr 2; funext j; rcases j with j | j
            · cases j <;> rfl
            · dsimp only [mkKStk]
              by_cases h : j = MR.tm.k₁
              · subst h; simp [Function.update, empMR]
              · simp [Function.update, h, empMR]
        have hd := run_drainAll p MR (R (delimit x ++ y, z)) stMR rfl
        have s16 := kStepIter_succ p MR (stMR.totalLen + 14) _ _ hafter; rw [hd] at s16
        have s17 := kStepIter_trans p MR s15 s16
        refine ⟨_, ?_, s17.trans (hres_eq _ _ ?_)⟩
        · rw [klTimePoly_eval]
          simp only [stMR, KPreStks.totalLen, List.length_nil, List.length_reverse,
            List.length_append, length_delimit, List.length_replicate]
          dsimp only [PL, MM, NM] at hth1_N hM_le_MM htb_N
          have hsub_le : py - y.length ≤ py := Nat.sub_le py y.length
          have hnM_def : nM = 2 * x.length + 1 + py := rfl
          have hnLxy_def : nLxy = 2 * x.length + 1 + y.length := rfl
          have h2h : 2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) =
              (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
              (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by ring
          linarith [hN_eq, hlenX, hth0_N, hpy_le_PN, htv, htpm, hsub_le, hnM_def,
            hth1_N, hM_le_MM, htpl, hnLxy_def, hnLxy_eq, hnLxy_le_N, hth2_N, hlxy_le_PN,
            hkRem', hremPad', htb_N, hz_len, htf, hmr_le, h2h]
        · dsimp only [klSpec]; rw [huX]; dsimp only
          rw [if_pos hy, hdec]; dsimp only
          rw [hnLxy_eq]
    · -- `y.length > py`: accept vacuously with `true`!
      have hgt : py < y.reverse.length := by simp only [List.length_reverse]; omega
      obtain ⟨y', acc', hlen', hcmp⟩ := run_cmpYPy_gt p MR
        { inp := w, xStk := x.reverse, nStk := List.replicate x.length true }
        y.reverse [] py hgt
      simp only [List.length_nil, add_zero, List.length_reverse] at hlen'
      set stF : KPreStks :=
        { inp := w, xStk := x.reverse, yStk := y', nStk := List.replicate x.length true,
          wTmp := acc' }
      have hd := run_drainAll p MR true stF rfl
      have s5 := kStepIter_trans p MR s4 hcmp
      have s6 := kStepIter_trans p MR s5 hd
      refine ⟨_, ?_, s6.trans (hres_eq _ _ ?_)⟩
      · rw [klTimePoly_eval]
        simp only [stF, KPreStks.totalLen, List.length_nil, List.length_reverse,
          List.length_replicate]
        have h2h : 2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) =
            (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
            (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by ring
        refine le_trans (b := 2 * (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
            15 * p.eval N + 60 * N + 120) ?_ ?_
        · linarith [hN_eq, hlenX, hth0_N, hpy_le_PN, hlen', h2h]
        · have h8 : ∀ a b c d e f g h : ℕ, a + f + g + h ≤ a + b + c + d + e + f + g + h :=
            fun _ _ _ _ _ _ _ _ => by omega
          exact h8 _ _ _ _ _ _ _ _
      · dsimp only [klSpec]; rw [huX]; dsimp only; rw [if_neg hy]

private noncomputable def klComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (klSpec p R) where
  tm := klTM p MR
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := klTimePoly p MR
  outputsFun uy :=
    { steps := (kl_exists_steps p MR uy).choose
      evals_in_steps := (kl_exists_steps p MR uy).choose_spec.2
      steps_le_m := (kl_exists_steps p MR uy).choose_spec.1 }

end KLMachine

end OMA.PneNPR13H1R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1.H2 := by
  intro p R ⟨MR⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H2.klComputable p MR⟩
