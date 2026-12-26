import OMAReductions.R_mo_361935_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_361935
open Turing Turing.TM2 Turing.TM2.Stmt StateTransition

namespace OMA.P_mo_361935_R1_H2_R1_H2

private def isNotWordSep : Glyph → Bool
  | .wordSep => false
  | _ => true

private def isNotCoordSep : Glyph → Bool
  | .coordSep => false
  | _ => true

private def isOne : Glyph → Bool
  | .one => true
  | _ => false

private def natOfBits : List Glyph → ℕ :=
  List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0

private def natOfBitsB (a : ℕ) : List Bool → ℕ :=
  List.foldl (fun acc b => 2 * acc + if b then 1 else 0) a

private def intOfNat (m : ℕ) : ℤ :=
  if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)

private lemma natOfBits_eq_bool (xs : List Glyph) :
    natOfBits xs = natOfBitsB 0 (xs.map isOne) := by
  unfold natOfBits natOfBitsB
  rw [List.foldl_map]

private lemma natOfBitsB_ge (a : ℕ) (bs : List Bool) :
    a ≤ natOfBitsB a bs := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b t ih =>
      simp only [natOfBitsB, List.foldl_cons]
      exact le_trans (by cases b <;> omega) (ih _)

private lemma natAbs_intOfNat (m : ℕ) : (intOfNat m).natAbs = (m + 1) / 2 := by
  unfold intOfNat
  split_ifs with h
  · change m / 2 = (m + 1) / 2
    omega
  · simp only [Int.natAbs_negSucc]
    omega

private lemma dist_zero_eq (x y : ℤ) :
    S_mo_361935.dist (0, 0) (x, y) = max x.natAbs y.natAbs := by
  unfold S_mo_361935.dist
  simp [Int.natAbs_neg]

private lemma exit_cond_iff (n mx my : ℕ) :
    n < S_mo_361935.dist (0, 0) (intOfNat mx, intOfNat my) ↔
      2 * n < mx ∨ 2 * n < my := by
  rw [dist_zero_eq, natAbs_intOfNat, natAbs_intOfNat, lt_max_iff]
  omega

private lemma sqrt_div2_unique {G j : ℕ} (hlo : 4 * j * j ≤ G) (hhi : G < 4 * (j + 1) * (j + 1)) :
    j = Nat.sqrt G / 2 := by
  have h1 : 2 * j ≤ Nat.sqrt G := by
    rw [Nat.le_sqrt]
    nlinarith
  have h2 : Nat.sqrt G < 2 * j + 2 := by
    rw [Nat.sqrt_lt]
    nlinarith
  omega

private lemma two_mul_sqrt_div2_le (G : ℕ) : 2 * (Nat.sqrt G / 2) ≤ G := by
  have h := Nat.sqrt_le_self G
  omega

private lemma replicate_append_cons {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma head?_isSome_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    l.head?.isSome = true := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

-- Fintype instance for Glyph
private instance instFintypeGlyph : Fintype Glyph where
  elems := {.zero, .one, .coordSep, .wordSep}
  complete := by
    intro g
    cases g <;> simp

-- Stacks for the TM2
private inductive Stk where
  | main
  | gridRev
  | gridCopy
  | angRev
  | xBitsRev
  | yBitsRev
  | bits
  | twoN
  | twoNTmp
  | acc
  | accTmp
deriving DecidableEq

private instance instFintypeStk : Fintype Stk where
  elems := {.main, .gridRev, .gridCopy, .angRev, .xBitsRev, .yBitsRev,
            .bits, .twoN, .twoNTmp, .acc, .accTmp}
  complete := by
    intro k
    cases k <;> simp

private abbrev StkAlph : Stk → Type
  | .main => Glyph
  | .gridRev => Glyph
  | .gridCopy => Unit
  | .angRev => Glyph
  | .xBitsRev => Bool
  | .yBitsRev => Bool
  | .bits => Bool
  | .twoN => Unit
  | .twoNTmp => Unit
  | .acc => Unit
  | .accTmp => Unit

-- Labels for the TM2
private inductive Lbl where
  | readGrid
  | readX
  | readY
  | drainMain
  | sqrtStart
  | sqrtSub
  | sqrtRestoreCont
  | sqrtRestoreStop
  | revX
  | bitStep
  | doubleAcc
  | cmpAcc
  | restoreTwoNCont
  | drainAcc
  | revY
  | cleanStayTwoN
  | emitAngStay
  | emitGridStay
  | cleanExit
  | emitAngExit
deriving DecidableEq

private instance instFintypeLbl : Fintype Lbl where
  elems := {.readGrid, .readX, .readY, .drainMain,
            .sqrtStart, .sqrtSub, .sqrtRestoreCont, .sqrtRestoreStop,
            .revX, .bitStep, .doubleAcc, .cmpAcc, .restoreTwoNCont,
            .drainAcc, .revY, .cleanStayTwoN, .emitAngStay, .emitGridStay,
            .cleanExit, .emitAngExit}
  complete := by
    intro l
    cases l <;> simp

private abbrev St : Type := Bool × Option Glyph

private def encUnit : Option Unit → Option Glyph
  | none => none
  | some () => some .zero

private def encBool : Option Bool → Option Glyph
  | none => none
  | some false => some .zero
  | some true => some .one

private def pop4Grid (nextOk nextFail : Lbl) : Stmt StkAlph Lbl St :=
  load (fun _ => (true, none)) <|
  pop .gridCopy (fun s o => (s.1 && o.isSome, none)) <|
  pop .gridCopy (fun s o => (s.1 && o.isSome, none)) <|
  pop .gridCopy (fun s o => (s.1 && o.isSome, none)) <|
  pop .gridCopy (fun s o => (s.1 && o.isSome, none)) <|
  branch (fun s => s.1) (goto (fun _ => nextOk)) (goto (fun _ => nextFail))

private def prog : Lbl → Stmt StkAlph Lbl St
  | .readGrid =>
      pop .main (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .sqrtStart))
        (branch (fun s => match s.2 with | some .wordSep => true | _ => false)
          (goto (fun _ => .readX))
          (push .gridRev (fun s => s.2.getD .zero) <|
           push .gridCopy (fun _ => ()) <|
           goto (fun _ => .readGrid)))
  | .readX =>
      pop .main (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .sqrtStart))
        (branch (fun s => match s.2 with | some .wordSep => true | _ => false)
          (goto (fun _ => .drainMain))
          (branch (fun s => match s.2 with | some .coordSep => true | _ => false)
            (push .angRev (fun _ => .coordSep) <| goto (fun _ => .readY))
            (push .angRev (fun s => s.2.getD .zero) <|
             push .xBitsRev (fun s => match s.2 with | some .one => true | _ => false) <|
             goto (fun _ => .readX))))
  | .readY =>
      pop .main (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .sqrtStart))
        (branch (fun s => match s.2 with | some .wordSep => true | _ => false)
          (goto (fun _ => .drainMain))
          (push .angRev (fun s => s.2.getD .zero) <|
           push .yBitsRev (fun s => match s.2 with | some .one => true | _ => false) <|
           goto (fun _ => .readY)))
  | .drainMain =>
      pop .main (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .sqrtStart))
        (goto (fun _ => .drainMain))
  | .sqrtStart =>
      pop4Grid .sqrtSub .revX
  | .sqrtSub =>
      pop .twoN (fun _ o => (false, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (push .twoN (fun _ => ()) <|
         push .twoN (fun _ => ()) <|
         goto (fun _ => .sqrtRestoreCont))
        (push .twoNTmp (fun _ => ()) <|
         pop4Grid .sqrtSub .sqrtRestoreStop)
  | .sqrtRestoreCont =>
      pop .twoNTmp (fun _ o => (false, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .sqrtStart))
        (push .twoN (fun _ => ()) <| goto (fun _ => .sqrtRestoreCont))
  | .sqrtRestoreStop =>
      pop .twoNTmp (fun _ o => (false, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .revX))
        (push .twoN (fun _ => ()) <| goto (fun _ => .sqrtRestoreStop))
  | .revX =>
      pop .xBitsRev (fun _ o => (false, encBool o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .bitStep))
        (push .bits (fun s => match s.2 with | some .one => true | _ => false) <|
         goto (fun _ => .revX))
  | .bitStep =>
      pop .bits (fun s o => (s.1, encBool o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .drainAcc))
        (branch (fun s => match s.2 with | some .one => true | _ => false)
          (push .accTmp (fun _ => ()) <| goto (fun _ => .doubleAcc))
          (goto (fun _ => .doubleAcc)))
  | .doubleAcc =>
      pop .acc (fun s o => (s.1, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .cmpAcc))
        (push .accTmp (fun _ => ()) <|
         push .accTmp (fun _ => ()) <|
         goto (fun _ => .doubleAcc))
  | .cmpAcc =>
      pop .accTmp (fun s o => (s.1, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .restoreTwoNCont))
        (pop .twoN (fun s o => (s.1, encUnit o)) <|
         branch (fun s => s.2.isNone)
           (goto (fun _ => .cleanExit))
           (push .acc (fun _ => ()) <|
            push .twoNTmp (fun _ => ()) <|
            goto (fun _ => .cmpAcc)))
  | .restoreTwoNCont =>
      pop .twoNTmp (fun s o => (s.1, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .bitStep))
        (push .twoN (fun _ => ()) <| goto (fun _ => .restoreTwoNCont))
  | .drainAcc =>
      pop .acc (fun s o => (s.1, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (branch (fun s => s.1)
          (goto (fun _ => .cleanStayTwoN))
          (goto (fun _ => .revY)))
        (goto (fun _ => .drainAcc))
  | .revY =>
      pop .yBitsRev (fun _ o => (true, encBool o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .bitStep))
        (push .bits (fun s => match s.2 with | some .one => true | _ => false) <|
         goto (fun _ => .revY))
  | .cleanStayTwoN =>
      pop .twoN (fun _ o => (false, encUnit o)) <|
      branch (fun s => s.2.isNone)
        (goto (fun _ => .emitAngStay))
        (goto (fun _ => .cleanStayTwoN))
  | .emitAngStay =>
      pop .angRev (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (push .main (fun _ => .wordSep) <| goto (fun _ => .emitGridStay))
        (push .main (fun s => s.2.getD .zero) <| goto (fun _ => .emitAngStay))
  | .emitGridStay =>
      pop .gridRev (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (load (fun _ => (false, none)) halt)
        (push .main (fun s => s.2.getD .zero) <| goto (fun _ => .emitGridStay))
  | .cleanExit =>
      load (fun _ => (false, none)) <|
      pop .bits (fun s o => (s.1 || o.isSome, none)) <|
      pop .yBitsRev (fun s o => (s.1 || o.isSome, none)) <|
      pop .twoN (fun s o => (s.1 || o.isSome, none)) <|
      pop .twoNTmp (fun s o => (s.1 || o.isSome, none)) <|
      pop .acc (fun s o => (s.1 || o.isSome, none)) <|
      pop .accTmp (fun s o => (s.1 || o.isSome, none)) <|
      pop .gridRev (fun s o => (s.1 || o.isSome, none)) <|
      branch (fun s => s.1)
        (goto (fun _ => .cleanExit))
        (goto (fun _ => .emitAngExit))
  | .emitAngExit =>
      pop .angRev (fun _ o => (false, o)) <|
      branch (fun s => s.2.isNone)
        (push .main (fun _ => .coordSep) <| load (fun _ => (false, none)) halt)
        (push .main (fun s => s.2.getD .zero) <| goto (fun _ => .emitAngExit))

private def tm : FinTM2 where
  K := Stk
  kDecidableEq := inferInstance
  kFin := instFintypeStk
  k₀ := .main
  k₁ := .main
  Γ := StkAlph
  Λ := Lbl
  main := .readGrid
  ΛFin := instFintypeLbl
  σ := St
  initialState := (false, none)
  σFin := inferInstance
  Γk₀Fin := instFintypeGlyph
  m := prog

-- Explicit stack tuple and configuration constructors
private def mkStk
    (sMain : List Glyph)
    (sGridRev : List Glyph)
    (sGridCopy : List Unit)
    (sAngRev : List Glyph)
    (sXBitsRev : List Bool)
    (sYBitsRev : List Bool)
    (sBits : List Bool)
    (sTwoN : List Unit)
    (sTwoNTmp : List Unit)
    (sAcc : List Unit)
    (sAccTmp : List Unit) : (k : Stk) → List (StkAlph k)
  | .main => sMain
  | .gridRev => sGridRev
  | .gridCopy => sGridCopy
  | .angRev => sAngRev
  | .xBitsRev => sXBitsRev
  | .yBitsRev => sYBitsRev
  | .bits => sBits
  | .twoN => sTwoN
  | .twoNTmp => sTwoNTmp
  | .acc => sAcc
  | .accTmp => sAccTmp

private def mkCfg (l : Option Lbl) (st : St)
    (sMain sGridRev : List Glyph) (sGridCopy : List Unit) (sAngRev : List Glyph)
    (sX sY sB : List Bool) (sTwoN sTwoNTmp sAcc sAccTmp : List Unit) : tm.Cfg :=
  ⟨l, st, mkStk sMain sGridRev sGridCopy sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp⟩

private lemma tm_step_mkCfg (l : Lbl) (st : St)
    (sMain sGridRev : List Glyph) (sGridCopy : List Unit) (sAngRev : List Glyph)
    (sX sY sB : List Bool) (sTwoN sTwoNTmp sAcc sAccTmp : List Unit) :
    tm.step (mkCfg (some l) st sMain sGridRev sGridCopy sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp) =
      some (stepAux (prog l) st (mkStk sMain sGridRev sGridCopy sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp)) :=
  rfl

@[simp] private lemma upd_main a b c d e f g h i j k a' :
    Function.update (mkStk a b c d e f g h i j k) .main a' = mkStk a' b c d e f g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_gridRev a b c d e f g h i j k b' :
    Function.update (mkStk a b c d e f g h i j k) .gridRev b' = mkStk a b' c d e f g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_gridCopy a b c d e f g h i j k c' :
    Function.update (mkStk a b c d e f g h i j k) .gridCopy c' = mkStk a b c' d e f g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_angRev a b c d e f g h i j k d' :
    Function.update (mkStk a b c d e f g h i j k) .angRev d' = mkStk a b c d' e f g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_xBitsRev a b c d e f g h i j k e' :
    Function.update (mkStk a b c d e f g h i j k) .xBitsRev e' = mkStk a b c d e' f g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_yBitsRev a b c d e f g h i j k f' :
    Function.update (mkStk a b c d e f g h i j k) .yBitsRev f' = mkStk a b c d e f' g h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_bits a b c d e f g h i j k g' :
    Function.update (mkStk a b c d e f g h i j k) .bits g' = mkStk a b c d e f g' h i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_twoN a b c d e f g h i j k h' :
    Function.update (mkStk a b c d e f g h i j k) .twoN h' = mkStk a b c d e f g h' i j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_twoNTmp a b c d e f g h i j k i' :
    Function.update (mkStk a b c d e f g h i j k) .twoNTmp i' = mkStk a b c d e f g h i' j k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_acc a b c d e f g h i j k j' :
    Function.update (mkStk a b c d e f g h i j k) .acc j' = mkStk a b c d e f g h i j' k := by
  funext x; cases x <;> rfl

@[simp] private lemma upd_accTmp a b c d e f g h i j k k' :
    Function.update (mkStk a b c d e f g h i j k) .accTmp k' = mkStk a b c d e f g h i j k' := by
  funext x; cases x <;> rfl

private def inEq : tm.Γ tm.k₀ ≃ Glyph := Equiv.refl Glyph
private def outEq : tm.Γ tm.k₁ ≃ Glyph := Equiv.refl Glyph

private lemma initList_eq (v : List Glyph) :
    initList tm (List.map inEq.invFun v) =
      mkCfg (some .readGrid) (false, none) v [] [] [] [] [] [] [] [] [] [] := by
  unfold initList mkCfg inEq
  congr 1
  funext x
  cases x
  · simp [tm, mkStk]; rfl
  all_goals simp [tm, mkStk]

private lemma haltList_eq (out : List Glyph) :
    haltList tm (List.map outEq.invFun out) =
      mkCfg none (false, none) out [] [] [] [] [] [] [] [] [] [] := by
  unfold haltList mkCfg outEq
  congr 1
  funext x
  cases x
  · simp [tm, mkStk]; rfl
  all_goals simp [tm, mkStk]

noncomputable section

-- Helper combinators for EvalsToInTime
private def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private def evalsOne {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evalsStep {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hab : f a = some b) (hbc : EvalsToInTime f b c m) : EvalsToInTime f a c (m + 1) :=
  EvalsToInTime.trans f 1 m a b c (evalsOne hab) hbc

private def evalsTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h1 : EvalsToInTime f a (some b) m₁) (h2 : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h1 h2) (by omega)

-- Phase 1 lemmas: drainMain, readY, readX, readGrid

private def runDrainMain (sMain sGridRev : List Glyph) (sGridCopy : List Unit)
    (sAngRev : List Glyph) (sXBitsRev sYBitsRev : List Bool) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .drainMain) st sMain sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] [])
      (some (mkCfg (some .sqrtStart) (false, none)
        [] sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []))
      (sMain.length + 1) := by
  induction sMain generalizing st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      refine evalsStep ?_ (ih (false, some g)); rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl

private def runReadY (sMain sGridRev : List Glyph) (sGridCopy : List Unit)
    (sAngRev : List Glyph) (sXBitsRev sYBitsRev : List Bool) (st : St) :
    Σ st' : St, EvalsToInTime tm.step
      (mkCfg (some .readY) st sMain sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] [])
      (some (mkCfg (some .sqrtStart) st'
        [] sGridRev sGridCopy
        ((sMain.takeWhile isNotWordSep).reverse ++ sAngRev)
        sXBitsRev
        (((sMain.takeWhile isNotWordSep).map isOne).reverse ++ sYBitsRev)
        [] [] [] [] []))
      (sMain.length + 2) := by
  induction sMain generalizing sAngRev sYBitsRev st with
  | nil =>
      refine ⟨(false, none), evalsMono (evalsOne ?_) (by omega)⟩; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      cases g with
      | wordSep =>
          refine ⟨(false, none), ?_⟩
          have h1 : tm.step (mkCfg (some .readY) st
              (.wordSep :: t) sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []) =
            some (mkCfg (some .drainMain) (false, some .wordSep)
              t sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h2 := runDrainMain t sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev (false, some .wordSep)
          have h3 := evalsMono (m₂ := t.length + 1 + 2) (evalsStep h1 h2) (by omega)
          simpa [List.takeWhile_cons, isNotWordSep] using h3
      | zero =>
          rcases ih (.zero :: sAngRev) (false :: sYBitsRev) (false, some .zero) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readY) st
              (.zero :: t) sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []) =
            some (mkCfg (some .readY) (false, some .zero)
              t sGridRev sGridCopy (.zero :: sAngRev) sXBitsRev (false :: sYBitsRev) [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 2) (evalsStep h1 hih) (by omega)
          simpa [List.takeWhile_cons, isNotWordSep, isOne, List.reverse_cons, List.map_cons, List.append_assoc] using h3
      | one =>
          rcases ih (.one :: sAngRev) (true :: sYBitsRev) (false, some .one) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readY) st
              (.one :: t) sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []) =
            some (mkCfg (some .readY) (false, some .one)
              t sGridRev sGridCopy (.one :: sAngRev) sXBitsRev (true :: sYBitsRev) [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 2) (evalsStep h1 hih) (by omega)
          simpa [List.takeWhile_cons, isNotWordSep, isOne, List.reverse_cons, List.map_cons, List.append_assoc] using h3
      | coordSep =>
          rcases ih (.coordSep :: sAngRev) (false :: sYBitsRev) (false, some .coordSep) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readY) st
              (.coordSep :: t) sGridRev sGridCopy sAngRev sXBitsRev sYBitsRev [] [] [] [] []) =
            some (mkCfg (some .readY) (false, some .coordSep)
              t sGridRev sGridCopy (.coordSep :: sAngRev) sXBitsRev (false :: sYBitsRev) [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 2) (evalsStep h1 hih) (by omega)
          simpa [List.takeWhile_cons, isNotWordSep, isOne, List.reverse_cons, List.map_cons, List.append_assoc] using h3

private def runReadX (sMain sGridRev : List Glyph) (sGridCopy : List Unit)
    (sAngRev : List Glyph) (sXBitsRev : List Bool) (st : St) :
    Σ st' : St, EvalsToInTime tm.step
      (mkCfg (some .readX) st sMain sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] [])
      (some (mkCfg (some .sqrtStart) st'
        [] sGridRev sGridCopy
        ((sMain.takeWhile isNotWordSep).reverse ++ sAngRev)
        ((((sMain.takeWhile isNotWordSep).takeWhile isNotCoordSep).map isOne).reverse ++ sXBitsRev)
        (((((sMain.takeWhile isNotWordSep).dropWhile isNotCoordSep).drop 1).map isOne).reverse)
        [] [] [] [] []))
      (sMain.length + 3) := by
  induction sMain generalizing sAngRev sXBitsRev st with
  | nil =>
      refine ⟨(false, none), evalsMono (evalsOne ?_) (by omega)⟩; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      cases g with
      | wordSep =>
          refine ⟨(false, none), ?_⟩
          have h1 : tm.step (mkCfg (some .readX) st
              (.wordSep :: t) sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] []) =
            some (mkCfg (some .drainMain) (false, some .wordSep)
              t sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h2 := runDrainMain t sGridRev sGridCopy sAngRev sXBitsRev [] (false, some .wordSep)
          have h3 := evalsMono (m₂ := t.length + 1 + 3) (evalsStep h1 h2) (by omega)
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep] using h3
      | coordSep =>
          rcases runReadY t sGridRev sGridCopy (.coordSep :: sAngRev) sXBitsRev [] (false, some .coordSep) with ⟨st', hY⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readX) st
              (.coordSep :: t) sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] []) =
            some (mkCfg (some .readY) (false, some .coordSep)
              t sGridRev sGridCopy (.coordSep :: sAngRev) sXBitsRev [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 3) (evalsStep h1 hY) (by omega)
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, isNotCoordSep, List.reverse_cons, List.append_assoc] using h3
      | zero =>
          rcases ih (.zero :: sAngRev) (false :: sXBitsRev) (false, some .zero) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readX) st
              (.zero :: t) sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] []) =
            some (mkCfg (some .readX) (false, some .zero)
              t sGridRev sGridCopy (.zero :: sAngRev) (false :: sXBitsRev) [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 3) (evalsStep h1 hih) (by omega)
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, isNotCoordSep, isOne, List.reverse_cons, List.map_cons, List.append_assoc] using h3
      | one =>
          rcases ih (.one :: sAngRev) (true :: sXBitsRev) (false, some .one) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readX) st
              (.one :: t) sGridRev sGridCopy sAngRev sXBitsRev [] [] [] [] [] []) =
            some (mkCfg (some .readX) (false, some .one)
              t sGridRev sGridCopy (.one :: sAngRev) (true :: sXBitsRev) [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 3) (evalsStep h1 hih) (by omega)
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, isNotCoordSep, isOne, List.reverse_cons, List.map_cons, List.append_assoc] using h3

private def runReadGrid (sMain sGridRev : List Glyph) (sGridCopy : List Unit) (st : St) :
    Σ st' : St, EvalsToInTime tm.step
      (mkCfg (some .readGrid) st sMain sGridRev sGridCopy [] [] [] [] [] [] [] [])
      (some (mkCfg (some .sqrtStart) st'
        []
        ((sMain.takeWhile isNotWordSep).reverse ++ sGridRev)
        (List.replicate (sMain.takeWhile isNotWordSep).length () ++ sGridCopy)
        ((((sMain.dropWhile isNotWordSep).drop 1).takeWhile isNotWordSep).reverse)
        ((((((sMain.dropWhile isNotWordSep).drop 1).takeWhile isNotWordSep).takeWhile isNotCoordSep).map isOne).reverse)
        (((((((sMain.dropWhile isNotWordSep).drop 1).takeWhile isNotWordSep).dropWhile isNotCoordSep).drop 1).map isOne).reverse)
        [] [] [] [] []))
      (sMain.length + 4) := by
  induction sMain generalizing sGridRev sGridCopy st with
  | nil =>
      refine ⟨(false, none), evalsMono (evalsOne ?_) (by omega)⟩; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      cases g with
      | wordSep =>
          rcases runReadX t sGridRev sGridCopy [] [] (false, some .wordSep) with ⟨st', hX⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readGrid) st
              (.wordSep :: t) sGridRev sGridCopy [] [] [] [] [] [] [] []) =
            some (mkCfg (some .readX) (false, some .wordSep)
              t sGridRev sGridCopy [] [] [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 4) (evalsStep h1 hX) (by omega)
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep] using h3
      | zero =>
          rcases ih (.zero :: sGridRev) (() :: sGridCopy) (false, some .zero) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readGrid) st
              (.zero :: t) sGridRev sGridCopy [] [] [] [] [] [] [] []) =
            some (mkCfg (some .readGrid) (false, some .zero)
              t (.zero :: sGridRev) (() :: sGridCopy) [] [] [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 4) (evalsStep h1 hih) (by omega)
          rw [replicate_append_cons] at h3
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, List.reverse_cons, List.length_cons, List.append_assoc] using h3
      | one =>
          rcases ih (.one :: sGridRev) (() :: sGridCopy) (false, some .one) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readGrid) st
              (.one :: t) sGridRev sGridCopy [] [] [] [] [] [] [] []) =
            some (mkCfg (some .readGrid) (false, some .one)
              t (.one :: sGridRev) (() :: sGridCopy) [] [] [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 4) (evalsStep h1 hih) (by omega)
          rw [replicate_append_cons] at h3
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, List.reverse_cons, List.length_cons, List.append_assoc] using h3
      | coordSep =>
          rcases ih (.coordSep :: sGridRev) (() :: sGridCopy) (false, some .coordSep) with ⟨st', hih⟩
          refine ⟨st', ?_⟩
          have h1 : tm.step (mkCfg (some .readGrid) st
              (.coordSep :: t) sGridRev sGridCopy [] [] [] [] [] [] [] []) =
            some (mkCfg (some .readGrid) (false, some .coordSep)
              t (.coordSep :: sGridRev) (() :: sGridCopy) [] [] [] [] [] [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
          have h3 := evalsMono (m₂ := t.length + 1 + 4) (evalsStep h1 hih) (by omega)
          rw [replicate_append_cons] at h3
          simpa [List.takeWhile_cons, List.dropWhile_cons, isNotWordSep, List.reverse_cons, List.length_cons, List.append_assoc] using h3

-- Phase 2 lemmas: pop4Grid, sqrtRestoreCont, sqrtRestoreStop, sqrtSub, sqrtStart

private lemma stepAux_pop4Grid_ge (nextOk nextFail : Lbl) (st : St)
    (sMain sGridRev : List Glyph) (g : ℕ) (sAngRev : List Glyph)
    (sX sY sB : List Bool) (sTwoN sTwoNTmp sAcc sAccTmp : List Unit) :
    stepAux (pop4Grid nextOk nextFail) st
      (mkStk sMain sGridRev (List.replicate (g + 4) ()) sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp) =
    mkCfg (some nextOk) (true, none)
      sMain sGridRev (List.replicate g ()) sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp := by
  simp [pop4Grid, mkCfg, mkStk, List.replicate_succ]; rfl

private lemma stepAux_pop4Grid_lt (nextOk nextFail : Lbl) (st : St)
    (sMain sGridRev : List Glyph) (g : ℕ) (hg : g < 4) (sAngRev : List Glyph)
    (sX sY sB : List Bool) (sTwoN sTwoNTmp sAcc sAccTmp : List Unit) :
    stepAux (pop4Grid nextOk nextFail) st
      (mkStk sMain sGridRev (List.replicate g ()) sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp) =
    mkCfg (some nextFail) (false, none)
      sMain sGridRev [] sAngRev sX sY sB sTwoN sTwoNTmp sAcc sAccTmp := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> (simp [pop4Grid, mkCfg, mkStk]; rfl)

private def runSqrtRestoreCont (sGridRev : List Glyph) (sGridCopy : List Unit)
    (sAngRev : List Glyph) (sX sY : List Bool) (a b : ℕ) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrtRestoreCont) st
        [] sGridRev sGridCopy sAngRev sX sY [] (List.replicate a ()) (List.replicate b ()) [] [])
      (some (mkCfg (some .sqrtStart) (false, none)
        [] sGridRev sGridCopy sAngRev sX sY [] (List.replicate (a + b) ()) [] [] []))
      (b + 1) := by
  induction b generalizing a st with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ b ih =>
      have h1 : tm.step (mkCfg (some .sqrtRestoreCont) st
          [] sGridRev sGridCopy sAngRev sX sY [] (List.replicate a ()) (List.replicate (b + 1) ()) [] []) =
        some (mkCfg (some .sqrtRestoreCont) (false, some .zero)
          [] sGridRev sGridCopy sAngRev sX sY [] (List.replicate (a + 1) ()) (List.replicate b ()) [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (a + 1) (false, some .zero)
      have heq : a + 1 + b = a + (b + 1) := by omega
      rw [heq] at h2
      exact evalsStep h1 h2

private def runSqrtRestoreStop (sGridRev : List Glyph)
    (sAngRev : List Glyph) (sX sY : List Bool) (a b : ℕ) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrtRestoreStop) st
        [] sGridRev [] sAngRev sX sY [] (List.replicate a ()) (List.replicate b ()) [] [])
      (some (mkCfg (some .revX) (false, none)
        [] sGridRev [] sAngRev sX sY [] (List.replicate (a + b) ()) [] [] []))
      (b + 1) := by
  induction b generalizing a st with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ b ih =>
      have h1 : tm.step (mkCfg (some .sqrtRestoreStop) st
          [] sGridRev [] sAngRev sX sY [] (List.replicate a ()) (List.replicate (b + 1) ()) [] []) =
        some (mkCfg (some .sqrtRestoreStop) (false, some .zero)
          [] sGridRev [] sAngRev sX sY [] (List.replicate (a + 1) ()) (List.replicate b ()) [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (a + 1) (false, some .zero)
      have heq : a + 1 + b = a + (b + 1) := by omega
      rw [heq] at h2
      exact evalsStep h1 h2

private def runSqrtSubGe (sGridRev : List Glyph) (sAngRev : List Glyph) (sX sY : List Bool)
    (r t g : ℕ) (hg : 4 * r ≤ g) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrtSub) st
        [] sGridRev (List.replicate g ()) sAngRev sX sY []
          (List.replicate r ()) (List.replicate t ()) [] [])
      (some (mkCfg (some .sqrtRestoreCont) (false, none)
        [] sGridRev (List.replicate (g - 4 * r) ()) sAngRev sX sY []
          (List.replicate 2 ()) (List.replicate (t + r) ()) [] []))
      (r + 1) := by
  induction r generalizing t g st with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
  | succ r ih =>
      have hg4 : g = (g - 4) + 4 := by omega
      have h1 : tm.step (mkCfg (some .sqrtSub) st
          [] sGridRev (List.replicate g ()) sAngRev sX sY []
            (List.replicate (r + 1) ()) (List.replicate t ()) [] []) =
        some (mkCfg (some .sqrtSub) (true, none)
          [] sGridRev (List.replicate (g - 4) ()) sAngRev sX sY []
            (List.replicate r ()) (List.replicate (t + 1) ()) [] []) := by
        conv_lhs => rw [hg4]
        rw [tm_step_mkCfg]
        simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
          List.head?_cons, List.tail_cons, encUnit, Option.isNone_some, Bool.cond_false,
          upd_twoN, upd_twoNTmp]
        exact congrArg some (stepAux_pop4Grid_ge .sqrtSub .sqrtRestoreStop (false, some .zero)
          [] sGridRev (g - 4) sAngRev sX sY [] (List.replicate r ()) (() :: List.replicate t ()) [] [])
      have h2 := ih (t + 1) (g - 4) (by omega) (true, none)
      have heq1 : g - 4 - 4 * r = g - 4 * (r + 1) := by omega
      have heq2 : t + 1 + r = t + (r + 1) := by omega
      rw [heq1, heq2] at h2
      exact evalsStep h1 h2

private def runSqrtSubLt (sGridRev : List Glyph) (sAngRev : List Glyph) (sX sY : List Bool)
    (r t g : ℕ) (hg : g < 4 * r) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrtSub) st
        [] sGridRev (List.replicate g ()) sAngRev sX sY []
          (List.replicate r ()) (List.replicate t ()) [] [])
      (some (mkCfg (some .revX) (false, none)
        [] sGridRev [] sAngRev sX sY []
          (List.replicate (r + t) ()) [] [] []))
      (g + t + 3) := by
  induction r generalizing t g st with
  | zero => omega
  | succ r ih =>
      by_cases h4 : g < 4
      · have h1 : tm.step (mkCfg (some .sqrtSub) st
            [] sGridRev (List.replicate g ()) sAngRev sX sY []
              (List.replicate (r + 1) ()) (List.replicate t ()) [] []) =
          some (mkCfg (some .sqrtRestoreStop) (false, none)
            [] sGridRev [] sAngRev sX sY []
              (List.replicate r ()) (List.replicate (t + 1) ()) [] []) := by
          rw [tm_step_mkCfg]
          simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
            List.head?_cons, List.tail_cons, encUnit, Option.isNone_some, Bool.cond_false,
            upd_twoN, upd_twoNTmp]
          exact congrArg some (stepAux_pop4Grid_lt .sqrtSub .sqrtRestoreStop (false, some .zero)
            [] sGridRev g h4 sAngRev sX sY [] (List.replicate r ()) (() :: List.replicate t ()) [] [])
        have h2 := runSqrtRestoreStop sGridRev sAngRev sX sY r (t + 1) (false, none)
        have heq : r + (t + 1) = r + 1 + t := by omega
        rw [heq] at h2
        exact evalsMono (evalsStep h1 h2) (by omega)
      · have hg4 : g = (g - 4) + 4 := by omega
        have h1 : tm.step (mkCfg (some .sqrtSub) st
            [] sGridRev (List.replicate g ()) sAngRev sX sY []
              (List.replicate (r + 1) ()) (List.replicate t ()) [] []) =
          some (mkCfg (some .sqrtSub) (true, none)
            [] sGridRev (List.replicate (g - 4) ()) sAngRev sX sY []
              (List.replicate r ()) (List.replicate (t + 1) ()) [] []) := by
          conv_lhs => rw [hg4]
          rw [tm_step_mkCfg]
          simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
            List.head?_cons, List.tail_cons, encUnit, Option.isNone_some, Bool.cond_false,
            upd_twoN, upd_twoNTmp]
          exact congrArg some (stepAux_pop4Grid_ge .sqrtSub .sqrtRestoreStop (false, some .zero)
            [] sGridRev (g - 4) sAngRev sX sY [] (List.replicate r ()) (() :: List.replicate t ()) [] [])
        have h2 := ih (t + 1) (g - 4) (by omega) (true, none)
        have heq : r + (t + 1) = r + 1 + t := by omega
        rw [heq] at h2
        exact evalsMono (evalsStep h1 h2) (by omega)

private def runSqrtLoop (sGridRev : List Glyph) (sAngRev : List Glyph) (sX sY : List Bool)
    (G : ℕ) (g : ℕ) : ∀ (j : ℕ), 4 * j * j + g = G → ∀ (st : St),
    EvalsToInTime tm.step
      (mkCfg (some .sqrtStart) st
        [] sGridRev (List.replicate g ()) sAngRev sX sY []
          (List.replicate (2 * j) ()) [] [] [])
      (some (mkCfg (some .revX) (false, none)
        [] sGridRev [] sAngRev sX sY []
          (List.replicate (2 * (Nat.sqrt G / 2)) ()) [] [] []))
      (g + 4) :=
  Nat.strongRecOn g fun g ih j hinv st => by
      by_cases h4 : g < 4
      · have hj : j = Nat.sqrt G / 2 := sqrt_div2_unique (by nlinarith) (by nlinarith)
        have h1 : tm.step (mkCfg (some .sqrtStart) st
            [] sGridRev (List.replicate g ()) sAngRev sX sY []
              (List.replicate (2 * j) ()) [] [] []) =
          some (mkCfg (some .revX) (false, none)
            [] sGridRev [] sAngRev sX sY []
              (List.replicate (2 * j) ()) [] [] []) := by
          rw [tm_step_mkCfg]; simp only [prog]
          exact congrArg some (stepAux_pop4Grid_lt .sqrtSub .revX st
            [] sGridRev g h4 sAngRev sX sY [] (List.replicate (2 * j) ()) [] [] [])
        rw [← hj]
        exact evalsMono (evalsOne h1) (by omega)
      · have hg4 : g = (g - 4) + 4 := by omega
        have h1 : tm.step (mkCfg (some .sqrtStart) st
            [] sGridRev (List.replicate g ()) sAngRev sX sY []
              (List.replicate (2 * j) ()) [] [] []) =
          some (mkCfg (some .sqrtSub) (true, none)
            [] sGridRev (List.replicate (g - 4) ()) sAngRev sX sY []
              (List.replicate (2 * j) ()) [] [] []) := by
          conv_lhs => rw [hg4]
          rw [tm_step_mkCfg]; simp only [prog]
          exact congrArg some (stepAux_pop4Grid_ge .sqrtSub .revX st
            [] sGridRev (g - 4) sAngRev sX sY [] (List.replicate (2 * j) ()) [] [] [])
        by_cases hfull : 4 * (2 * j) ≤ g - 4
        · have h2 := runSqrtSubGe sGridRev sAngRev sX sY (2 * j) 0 (g - 4) hfull (true, none)
          have h3 := runSqrtRestoreCont sGridRev (List.replicate (g - 4 - 4 * (2 * j)) ())
            sAngRev sX sY 2 (0 + 2 * j) (false, none)
          have h4' := ih (g - 4 - 4 * (2 * j)) (by omega) (j + 1)
            (by have hsub : g - 4 - 4 * (2 * j) + (4 * (2 * j) + 4) = g := by omega
                nlinarith) (false, none)
          have heq : 2 + (0 + 2 * j) = 2 * (j + 1) := by omega
          rw [heq] at h3
          exact evalsMono (evalsStep h1 (evalsTrans h2 (evalsTrans h3 h4'))) (by omega)
        · have hj : j = Nat.sqrt G / 2 := sqrt_div2_unique (by nlinarith) (by nlinarith)
          have h2 := runSqrtSubLt sGridRev sAngRev sX sY (2 * j) 0 (g - 4) (by omega) (true, none)
          rw [Nat.add_zero] at h2
          rw [← hj]
          exact evalsMono (evalsStep h1 h2) (by omega)

-- Phase 4 helpers: emitAngExit, cleanExit, emitGridStay, emitAngStay, cleanStayTwoN

private def runEmitAngExit (sAngRev sOut : List Glyph) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .emitAngExit) st sOut [] [] sAngRev [] [] [] [] [] [] [])
      (some (mkCfg none (false, none) (.coordSep :: (sAngRev.reverse ++ sOut)) [] [] [] [] [] [] [] [] [] []))
      (sAngRev.length + 1) := by
  induction sAngRev generalizing sOut st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      have h1 : tm.step (mkCfg (some .emitAngExit) st
          sOut [] [] (g :: t) [] [] [] [] [] [] []) =
        some (mkCfg (some .emitAngExit) (false, some g)
          (g :: sOut) [] [] t [] [] [] [] [] [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
      have h2 := ih (g :: sOut) (false, some g)
      simpa [List.append_assoc] using evalsStep h1 h2

private def runCleanExit (sGridRev sAngRev : List Glyph) (sY sB : List Bool)
    (sTwoN sTwoNTmp sAcc sAccTmp : List Unit) (st : St) :
    ∀ (M : ℕ),
      sB.length ≤ M → sY.length ≤ M → sTwoN.length ≤ M → sTwoNTmp.length ≤ M →
      sAcc.length ≤ M → sAccTmp.length ≤ M → sGridRev.length ≤ M →
      EvalsToInTime tm.step
        (mkCfg (some .cleanExit) st [] sGridRev [] sAngRev [] sY sB sTwoN sTwoNTmp sAcc sAccTmp)
        (some (mkCfg (some .emitAngExit) (false, none)
          [] [] [] sAngRev [] [] [] [] [] [] []))
        (M + 1) := by
  intro M
  induction M generalizing sGridRev sY sB sTwoN sTwoNTmp sAcc sAccTmp st with
  | zero =>
      intro hB hY hT hTT hA hAT hG
      have hB0 : sB = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hB)
      have hY0 : sY = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hY)
      have hT0 : sTwoN = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hT)
      have hTT0 : sTwoNTmp = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hTT)
      have hA0 : sAcc = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hA)
      have hAT0 : sAccTmp = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hAT)
      have hG0 : sGridRev = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hG)
      subst hB0; subst hY0; subst hT0; subst hTT0; subst hA0; subst hAT0; subst hG0
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | succ M ih =>
      intro hB hY hT hTT hA hAT hG
      by_cases hall : sB = [] ∧ sY = [] ∧ sTwoN = [] ∧ sTwoNTmp = [] ∧
          sAcc = [] ∧ sAccTmp = [] ∧ sGridRev = []
      · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine evalsMono (evalsOne ?_) (by omega); rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
      · have hflag :
            (((((((false || sB.head?.isSome) || sY.head?.isSome) || sTwoN.head?.isSome) ||
              sTwoNTmp.head?.isSome) || sAcc.head?.isSome) || sAccTmp.head?.isSome) ||
              sGridRev.head?.isSome) = true := by
          by_cases h1 : sB = []
          · by_cases h2 : sY = []
            · by_cases h3 : sTwoN = []
              · by_cases h4 : sTwoNTmp = []
                · by_cases h5 : sAcc = []
                  · by_cases h6 : sAccTmp = []
                    · have h7 : sGridRev ≠ [] := fun h => hall ⟨h1, h2, h3, h4, h5, h6, h⟩
                      simp [head?_isSome_of_ne_nil h7]
                    · simp [head?_isSome_of_ne_nil h6]
                  · simp [head?_isSome_of_ne_nil h5]
                · simp [head?_isSome_of_ne_nil h4]
              · simp [head?_isSome_of_ne_nil h3]
            · simp [head?_isSome_of_ne_nil h2]
          · simp [head?_isSome_of_ne_nil h1]
        have h1 : tm.step (mkCfg (some .cleanExit) st
            [] sGridRev [] sAngRev [] sY sB sTwoN sTwoNTmp sAcc sAccTmp) =
          some (mkCfg (some .cleanExit) (true, none)
            [] sGridRev.tail [] sAngRev [] sY.tail sB.tail
              sTwoN.tail sTwoNTmp.tail sAcc.tail sAccTmp.tail) := by
          rw [tm_step_mkCfg]
          simp only [prog, TM2.stepAux, mkCfg, mkStk,
            upd_bits, upd_yBitsRev, upd_twoN, upd_twoNTmp, upd_acc, upd_accTmp, upd_gridRev]
          rw [hflag]
          rfl
        have h2 := ih sGridRev.tail sY.tail sB.tail sTwoN.tail sTwoNTmp.tail
          sAcc.tail sAccTmp.tail (true, none)
          (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (by simp; omega)
        exact evalsStep h1 h2

private def runEmitGridStay (sGridRev sOut : List Glyph) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .emitGridStay) st sOut sGridRev [] [] [] [] [] [] [] [] [])
      (some (mkCfg none (false, none) (sGridRev.reverse ++ sOut) [] [] [] [] [] [] [] [] [] []))
      (sGridRev.length + 1) := by
  induction sGridRev generalizing sOut st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      have h1 : tm.step (mkCfg (some .emitGridStay) st
          sOut (g :: t) [] [] [] [] [] [] [] [] []) =
        some (mkCfg (some .emitGridStay) (false, some g)
          (g :: sOut) t [] [] [] [] [] [] [] [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
      have h2 := ih (g :: sOut) (false, some g)
      simpa [List.append_assoc] using evalsStep h1 h2

private def runEmitAngStay (sGridRev sAngRev sOut : List Glyph) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .emitAngStay) st sOut sGridRev [] sAngRev [] [] [] [] [] [] [])
      (some (mkCfg (some .emitGridStay) (false, none)
        (.wordSep :: (sAngRev.reverse ++ sOut)) sGridRev [] [] [] [] [] [] [] [] []))
      (sAngRev.length + 1) := by
  induction sAngRev generalizing sOut st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
  | cons g t ih =>
      have h1 : tm.step (mkCfg (some .emitAngStay) st
          sOut sGridRev [] (g :: t) [] [] [] [] [] [] []) =
        some (mkCfg (some .emitAngStay) (false, some g)
          (g :: sOut) sGridRev [] t [] [] [] [] [] [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk]; rfl
      have h2 := ih (g :: sOut) (false, some g)
      simpa [List.append_assoc] using evalsStep h1 h2

private def runCleanStayTwoN (sGridRev sAngRev : List Glyph) (k : ℕ) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .cleanStayTwoN) st
        [] sGridRev [] sAngRev [] [] [] (List.replicate k ()) [] [] [])
      (some (mkCfg (some .emitAngStay) (false, none)
        [] sGridRev [] sAngRev [] [] [] [] [] [] []))
      (k + 1) := by
  induction k generalizing st with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ k ih =>
      have h1 : tm.step (mkCfg (some .cleanStayTwoN) st
          [] sGridRev [] sAngRev [] [] [] (List.replicate (k + 1) ()) [] [] []) =
        some (mkCfg (some .cleanStayTwoN) (false, some .zero)
          [] sGridRev [] sAngRev [] [] [] (List.replicate k ()) [] [] []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      exact evalsStep h1 (ih (false, some .zero))

-- Phase 3 lemmas: revX, revY, doubleAcc, cmpAcc, restoreTwoNCont, drainAcc, bitStep

private def runRevX (sGridRev sAngRev : List Glyph) (sX sY sB : List Bool) (k : ℕ) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .revX) st
        [] sGridRev [] sAngRev sX sY sB (List.replicate k ()) [] [] [])
      (some (mkCfg (some .bitStep) (false, none)
        [] sGridRev [] sAngRev [] sY (sX.reverse ++ sB) (List.replicate k ()) [] [] []))
      (sX.length + 1) := by
  induction sX generalizing sB st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
  | cons b t ih =>
      cases b with
      | false =>
          have h1 : tm.step (mkCfg (some .revX) st
              [] sGridRev [] sAngRev (false :: t) sY sB (List.replicate k ()) [] [] []) =
            some (mkCfg (some .revX) (false, some .zero)
              [] sGridRev [] sAngRev t sY (false :: sB) (List.replicate k ()) [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
          simpa [List.append_assoc] using evalsStep h1 (ih (false :: sB) (false, some .zero))
      | true =>
          have h1 : tm.step (mkCfg (some .revX) st
              [] sGridRev [] sAngRev (true :: t) sY sB (List.replicate k ()) [] [] []) =
            some (mkCfg (some .revX) (false, some .one)
              [] sGridRev [] sAngRev t sY (true :: sB) (List.replicate k ()) [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
          simpa [List.append_assoc] using evalsStep h1 (ih (true :: sB) (false, some .one))

private def runRevY (sGridRev sAngRev : List Glyph) (sY sB : List Bool) (k : ℕ) (st : St) :
    EvalsToInTime tm.step
      (mkCfg (some .revY) st
        [] sGridRev [] sAngRev [] sY sB (List.replicate k ()) [] [] [])
      (some (mkCfg (some .bitStep) (true, none)
        [] sGridRev [] sAngRev [] [] (sY.reverse ++ sB) (List.replicate k ()) [] [] []))
      (sY.length + 1) := by
  induction sY generalizing sB st with
  | nil =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
  | cons b t ih =>
      cases b with
      | false =>
          have h1 : tm.step (mkCfg (some .revY) st
              [] sGridRev [] sAngRev [] (false :: t) sB (List.replicate k ()) [] [] []) =
            some (mkCfg (some .revY) (true, some .zero)
              [] sGridRev [] sAngRev [] t (false :: sB) (List.replicate k ()) [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
          simpa [List.append_assoc] using evalsStep h1 (ih (false :: sB) (true, some .zero))
      | true =>
          have h1 : tm.step (mkCfg (some .revY) st
              [] sGridRev [] sAngRev [] (true :: t) sB (List.replicate k ()) [] [] []) =
            some (mkCfg (some .revY) (true, some .one)
              [] sGridRev [] sAngRev [] t (true :: sB) (List.replicate k ()) [] [] []) := by
            rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool]; rfl
          simpa [List.append_assoc] using evalsStep h1 (ih (true :: sB) (true, some .one))

private def runDoubleAcc (sGridRev sAngRev : List Glyph) (sY sB : List Bool)
    (k a c : ℕ) (phase : Bool) (og : Option Glyph) :
    EvalsToInTime tm.step
      (mkCfg (some .doubleAcc) (phase, og)
        [] sGridRev [] sAngRev [] sY sB (List.replicate k ()) []
          (List.replicate a ()) (List.replicate c ()))
      (some (mkCfg (some .cmpAcc) (phase, none)
        [] sGridRev [] sAngRev [] sY sB (List.replicate k ()) []
          [] (List.replicate (2 * a + c) ())))
      (a + 1) := by
  induction a generalizing c og with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ a ih =>
      have h1 : tm.step (mkCfg (some .doubleAcc) (phase, og)
          [] sGridRev [] sAngRev [] sY sB (List.replicate k ()) []
            (List.replicate (a + 1) ()) (List.replicate c ())) =
        some (mkCfg (some .doubleAcc) (phase, some .zero)
          [] sGridRev [] sAngRev [] sY sB (List.replicate k ()) []
            (List.replicate a ()) (List.replicate (c + 2) ())) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (c + 2) (some .zero)
      have heq : 2 * a + (c + 2) = 2 * (a + 1) + c := by omega
      rw [heq] at h2
      exact evalsStep h1 h2

private def runRestoreTwoNCont (sGridRev sAngRev : List Glyph) (sY sB : List Bool)
    (a b c : ℕ) (phase : Bool) (og : Option Glyph) :
    EvalsToInTime tm.step
      (mkCfg (some .restoreTwoNCont) (phase, og)
        [] sGridRev [] sAngRev [] sY sB
          (List.replicate a ()) (List.replicate b ()) (List.replicate c ()) [])
      (some (mkCfg (some .bitStep) (phase, none)
        [] sGridRev [] sAngRev [] sY sB
          (List.replicate (a + b) ()) [] (List.replicate c ()) []))
      (b + 1) := by
  induction b generalizing a og with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ b ih =>
      have h1 : tm.step (mkCfg (some .restoreTwoNCont) (phase, og)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate a ()) (List.replicate (b + 1) ()) (List.replicate c ()) []) =
        some (mkCfg (some .restoreTwoNCont) (phase, some .zero)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate (a + 1) ()) (List.replicate b ()) (List.replicate c ()) []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (a + 1) (some .zero)
      have heq : a + 1 + b = a + (b + 1) := by omega
      rw [heq] at h2
      exact evalsStep h1 h2

private def runCmpAccLe (sGridRev sAngRev : List Glyph) (sY sB : List Bool)
    (m k t : ℕ) (hmk : m ≤ k) (phase : Bool) (og : Option Glyph) :
    EvalsToInTime tm.step
      (mkCfg (some .cmpAcc) (phase, og)
        [] sGridRev [] sAngRev [] sY sB
          (List.replicate k ()) (List.replicate t ()) (List.replicate t ()) (List.replicate m ()))
      (some (mkCfg (some .restoreTwoNCont) (phase, none)
        [] sGridRev [] sAngRev [] sY sB
          (List.replicate (k - m) ()) (List.replicate (t + m) ()) (List.replicate (t + m) ()) []))
      (m + 1) := by
  induction m generalizing k t og with
  | zero =>
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl
  | succ m ih =>
      have hk : k = (k - 1) + 1 := by omega
      have h1 : tm.step (mkCfg (some .cmpAcc) (phase, og)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate k ()) (List.replicate t ()) (List.replicate t ()) (List.replicate (m + 1) ())) =
        some (mkCfg (some .cmpAcc) (phase, some .zero)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate (k - 1) ()) (List.replicate (t + 1) ()) (List.replicate (t + 1) ()) (List.replicate m ())) := by
        rw [hk]
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (k - 1) (t + 1) (by omega) (some .zero)
      have heq1 : k - 1 - m = k - (m + 1) := by omega
      have heq2 : t + 1 + m = t + (m + 1) := by omega
      rw [heq1, heq2] at h2
      exact evalsStep h1 h2

private def runCmpAccGt (sGridRev sAngRev : List Glyph) (sY sB : List Bool)
    (m k t : ℕ) (hkm : k < m) (phase : Bool) (og : Option Glyph) :
    EvalsToInTime tm.step
      (mkCfg (some .cmpAcc) (phase, og)
        [] sGridRev [] sAngRev [] sY sB
          (List.replicate k ()) (List.replicate t ()) (List.replicate t ()) (List.replicate m ()))
      (some (mkCfg (some .cleanExit) (phase, none)
        [] sGridRev [] sAngRev [] sY sB
          [] (List.replicate (t + k) ()) (List.replicate (t + k) ()) (List.replicate (m - k - 1) ())))
      (k + 1) := by
  induction k generalizing m t og with
  | zero =>
      have hm : m = (m - 1) + 1 := by omega
      have h1 : tm.step (mkCfg (some .cmpAcc) (phase, og)
          [] sGridRev [] sAngRev [] sY sB
            [] (List.replicate t ()) (List.replicate t ()) (List.replicate m ())) =
        some (mkCfg (some .cleanExit) (phase, none)
          [] sGridRev [] sAngRev [] sY sB
            [] (List.replicate t ()) (List.replicate t ()) (List.replicate (m - 1) ())) := by
        rw [hm]
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      exact evalsOne h1
  | succ k ih =>
      have hm : m = (m - 1) + 1 := by omega
      have h1 : tm.step (mkCfg (some .cmpAcc) (phase, og)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate (k + 1) ()) (List.replicate t ()) (List.replicate t ()) (List.replicate m ())) =
        some (mkCfg (some .cmpAcc) (phase, some .zero)
          [] sGridRev [] sAngRev [] sY sB
            (List.replicate k ()) (List.replicate (t + 1) ()) (List.replicate (t + 1) ()) (List.replicate (m - 1) ())) := by
        rw [hm]
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      have h2 := ih (m - 1) (t + 1) (by omega) (some .zero)
      have heq1 : t + 1 + k = t + (k + 1) := by omega
      have heq2 : m - 1 - k - 1 = m - (k + 1) - 1 := by omega
      rw [heq1, heq2] at h2
      exact evalsStep h1 h2

private def runDrainAcc (sGridRev sAngRev : List Glyph) (sY : List Bool)
    (k a : ℕ) (phase : Bool) (og : Option Glyph) :
    EvalsToInTime tm.step
      (mkCfg (some .drainAcc) (phase, og)
        [] sGridRev [] sAngRev [] sY [] (List.replicate k ()) [] (List.replicate a ()) [])
      (some (mkCfg (some (if phase then .cleanStayTwoN else .revY)) (phase, none)
        [] sGridRev [] sAngRev [] sY [] (List.replicate k ()) [] [] []))
      (a + 1) := by
  induction a generalizing og with
  | zero =>
      cases phase <;> (refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit]; rfl)
  | succ a ih =>
      have h1 : tm.step (mkCfg (some .drainAcc) (phase, og)
          [] sGridRev [] sAngRev [] sY [] (List.replicate k ()) [] (List.replicate (a + 1) ()) []) =
        some (mkCfg (some .drainAcc) (phase, some .zero)
          [] sGridRev [] sAngRev [] sY [] (List.replicate k ()) [] (List.replicate a ()) []) := by
        rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encUnit, List.replicate_succ]; rfl
      exact evalsStep h1 (ih (some .zero))

private def runBitStepLe (sGridRev sAngRev : List Glyph) (sY : List Bool)
    (k : ℕ) (phase : Bool) : ∀ (bs : List Bool) (a : ℕ), a ≤ k → natOfBitsB a bs ≤ k →
    ∀ (og : Option Glyph),
    EvalsToInTime tm.step
      (mkCfg (some .bitStep) (phase, og)
        [] sGridRev [] sAngRev [] sY bs (List.replicate k ()) [] (List.replicate a ()) [])
      (some (mkCfg (some .drainAcc) (phase, none)
        [] sGridRev [] sAngRev [] sY [] (List.replicate k ()) []
          (List.replicate (natOfBitsB a bs) ()) []))
      (bs.length * (3 * k + 4) + 1) := by
  intro bs
  induction bs with
  | nil =>
      intro a _ _ og
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      refine evalsOne ?_; rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool, natOfBitsB]; rfl
  | cons b t ih =>
      intro a ha hfin og
      let bitVal : ℕ := if b then 1 else 0
      let m : ℕ := 2 * a + bitVal
      have hmk : m ≤ k := by
        have hge : m ≤ natOfBitsB m t := natOfBitsB_ge m t
        have hfin' : natOfBitsB m t ≤ k := by
          simpa [natOfBitsB, m, bitVal] using hfin
        omega
      have h1 : tm.step (mkCfg (some .bitStep) (phase, og)
          [] sGridRev [] sAngRev [] sY (b :: t) (List.replicate k ()) [] (List.replicate a ()) []) =
        some (mkCfg (some .doubleAcc) (phase, if b then some .one else some .zero)
          [] sGridRev [] sAngRev [] sY t (List.replicate k ()) []
            (List.replicate a ()) (List.replicate bitVal ())) := by
        cases b <;> (rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool, bitVal]; rfl)
      have h2 := runDoubleAcc sGridRev sAngRev sY t k a bitVal phase (if b then some .one else some .zero)
      have h3 := runCmpAccLe sGridRev sAngRev sY t m k 0 hmk phase none
      have h4 := runRestoreTwoNCont sGridRev sAngRev sY t (k - m) (0 + m) (0 + m) phase none
      have heq1 : k - m + (0 + m) = k := by omega
      have heq2 : 0 + m = m := by omega
      rw [heq2] at h3
      rw [heq1, heq2] at h4
      have h5 := ih m hmk (by simpa [natOfBitsB, m, bitVal] using hfin) none
      have hcomb := evalsStep h1 (evalsTrans h2 (evalsTrans h3 (evalsTrans h4 h5)))
      have hnat : natOfBitsB m t = natOfBitsB a (b :: t) := rfl
      rw [hnat] at hcomb
      exact evalsMono hcomb (by simp [List.length_cons]; nlinarith)

private def runBitStepGt (sGridRev sAngRev : List Glyph) (sY : List Bool)
    (k L : ℕ) (hkL : k ≤ L) (hG : sGridRev.length ≤ L) (hY : sY.length ≤ L) (phase : Bool) :
    ∀ (bs : List Bool), bs.length ≤ L → ∀ (a : ℕ), a ≤ k → k < natOfBitsB a bs →
    ∀ (og : Option Glyph),
    EvalsToInTime tm.step
      (mkCfg (some .bitStep) (phase, og)
        [] sGridRev [] sAngRev [] sY bs (List.replicate k ()) [] (List.replicate a ()) [])
      (some (mkCfg none (false, none) (.coordSep :: sAngRev.reverse) [] [] [] [] [] [] [] [] [] []))
      (bs.length * (3 * k + 4) + L + sAngRev.length + 3) := by
  intro bs
  induction bs with
  | nil =>
      intro _ a ha hfin _
      simp [natOfBitsB] at hfin
      omega
  | cons b t ih =>
      intro hbsL a ha hfin og
      let bitVal : ℕ := if b then 1 else 0
      let m : ℕ := 2 * a + bitVal
      have h1 : tm.step (mkCfg (some .bitStep) (phase, og)
          [] sGridRev [] sAngRev [] sY (b :: t) (List.replicate k ()) [] (List.replicate a ()) []) =
        some (mkCfg (some .doubleAcc) (phase, if b then some .one else some .zero)
          [] sGridRev [] sAngRev [] sY t (List.replicate k ()) []
            (List.replicate a ()) (List.replicate bitVal ())) := by
        cases b <;> (rw [tm_step_mkCfg]; simp [prog, mkCfg, mkStk, encBool, bitVal]; rfl)
      have h2 := runDoubleAcc sGridRev sAngRev sY t k a bitVal phase (if b then some .one else some .zero)
      by_cases hmk : m ≤ k
      · have h3 := runCmpAccLe sGridRev sAngRev sY t m k 0 hmk phase none
        have h4 := runRestoreTwoNCont sGridRev sAngRev sY t (k - m) (0 + m) (0 + m) phase none
        have heq1 : k - m + (0 + m) = k := by omega
        have heq2 : 0 + m = m := by omega
        rw [heq2] at h3
        rw [heq1, heq2] at h4
        have h5 := ih (by simp at hbsL; omega) m hmk (by simpa [natOfBitsB, m, bitVal] using hfin) none
        have hcomb := evalsStep h1 (evalsTrans h2 (evalsTrans h3 (evalsTrans h4 h5)))
        exact evalsMono hcomb (by simp [List.length_cons]; nlinarith)
      · have hkm : k < m := by omega
        have h3 := runCmpAccGt sGridRev sAngRev sY t m k 0 hkm phase none
        have h4 := runCleanExit sGridRev sAngRev sY t [] (List.replicate (0 + k) ())
          (List.replicate (0 + k) ()) (List.replicate (m - k - 1) ()) (phase, none) L
          (by simp at hbsL; omega) hY (by simp) (by simp; omega)
          (by simp; omega) (by cases b <;> simp [m, bitVal] <;> omega) hG
        have h5 := runEmitAngExit sAngRev [] (false, none)
        simp only [List.append_nil] at h5
        have hcomb := evalsStep h1 (evalsTrans h2 (evalsTrans h3 (evalsTrans h4 h5)))
        exact evalsMono hcomb (by simp [List.length_cons]; nlinarith)

-- Master correctness and poly-time theorem for tm
private def targetFn (v : List Glyph) : List Glyph :=
  let grid := v.takeWhile isNotWordSep
  let rest := (v.dropWhile isNotWordSep).drop 1
  let nextAngelEnc := rest.takeWhile isNotWordSep
  let s := Nat.sqrt grid.length
  let n := s / 2
  let xBits := nextAngelEnc.takeWhile isNotCoordSep
  let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
  let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
  if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc
  else grid ++ Glyph.wordSep :: nextAngelEnc

private def timePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 30

private lemma timePoly_eval (L : ℕ) :
    timePoly.eval L = 4 * L ^ 2 + 20 * L + 30 := by
  simp [timePoly]

private lemma length_takeWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.takeWhile_cons]
      split_ifs
      · simp; omega
      · simp

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.dropWhile_cons]
      split_ifs
      · simp; omega
      · simp

private lemma length_takeWhile_add_dropWhile {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length + (l.dropWhile p).length = l.length := by
  rw [← List.length_append, List.takeWhile_append_dropWhile]

private def runFull (v : List Glyph) :
    TM2OutputsInTime tm (List.map inEq.invFun v)
      (some (List.map outEq.invFun (targetFn v))) (timePoly.eval v.length) := by
  unfold TM2OutputsInTime
  simp only [Option.map_some, initList_eq, haltList_eq, timePoly_eval]
  set L := v.length
  set grid := v.takeWhile isNotWordSep
  set rest := (v.dropWhile isNotWordSep).drop 1
  set nextAngelEnc := rest.takeWhile isNotWordSep
  set xBits := nextAngelEnc.takeWhile isNotCoordSep
  set yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
  set n := Nat.sqrt grid.length / 2
  set k := 2 * n
  set xB := xBits.map isOne
  set yB := yBits.map isOne
  have hgridL : grid.length ≤ L := length_takeWhile_le _ _
  have hrestL : rest.length ≤ L := by
    have h1 := length_dropWhile_le isNotWordSep v
    simp only [rest, List.length_drop]
    omega
  have hangL : nextAngelEnc.length ≤ L := le_trans (length_takeWhile_le _ _) hrestL
  have hxyL : xBits.length + yBits.length ≤ L := by
    have h1 : xBits.length + (nextAngelEnc.dropWhile isNotCoordSep).length = nextAngelEnc.length :=
      length_takeWhile_add_dropWhile isNotCoordSep nextAngelEnc
    have h2 : yBits.length ≤ (nextAngelEnc.dropWhile isNotCoordSep).length := by
      simp [yBits]
    omega
  have hxBL : xB.length ≤ L := by simp [xB]; omega
  have hyBL : yB.length ≤ L := by simp [yB]; omega
  have hkL : k ≤ L := le_trans (two_mul_sqrt_div2_le grid.length) hgridL
  -- Phase 1: parse v
  rcases runReadGrid v [] [] (false, none) with ⟨st1, hP1⟩
  simp only [List.append_nil] at hP1
  -- Phase 2: compute twoN = 2 * n
  have hP2 := runSqrtLoop grid.reverse nextAngelEnc.reverse xB.reverse yB.reverse
    grid.length grid.length 0 (by simp) st1
  -- Phase 3a: revX
  have hRevX := runRevX grid.reverse nextAngelEnc.reverse xB.reverse yB.reverse [] k (false, none)
  simp only [List.reverse_reverse, List.append_nil] at hRevX
  have hPrefix := evalsTrans hP1 (evalsTrans hP2 hRevX)
  -- Check whether exit condition holds
  have hexit_iff :
      n < S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits)) ↔
        k < natOfBitsB 0 xB ∨ k < natOfBitsB 0 yB := by
    rw [natOfBits_eq_bool, natOfBits_eq_bool]
    exact exit_cond_iff n (natOfBitsB 0 xB) (natOfBitsB 0 yB)
  by_cases hXgt : k < natOfBitsB 0 xB
  · have hExitTrue :
        n < S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits)) :=
      hexit_iff.mpr (Or.inl hXgt)
    have hTarget : targetFn v = Glyph.coordSep :: nextAngelEnc := by
      unfold targetFn
      exact if_pos hExitTrue
    rw [hTarget]
    have hP3 := runBitStepGt grid.reverse nextAngelEnc.reverse yB.reverse k L hkL
      (by simp; omega) (by simp; omega) false xB hxBL 0 (Nat.zero_le _) hXgt none
    simp only [List.reverse_reverse, List.length_reverse] at hP3
    exact evalsMono (evalsTrans hPrefix hP3) (by
      have hlen1 : xB.reverse.length = xB.length := List.length_reverse
      rw [hlen1]
      nlinarith)
  · have hXle : natOfBitsB 0 xB ≤ k := Nat.le_of_not_lt hXgt
    have hP3x := runBitStepLe grid.reverse nextAngelEnc.reverse yB.reverse k false
      xB 0 (Nat.zero_le _) hXle none
    have hDrainX := runDrainAcc grid.reverse nextAngelEnc.reverse yB.reverse k (natOfBitsB 0 xB) false none
    simp only [Bool.false_eq_true, ↓reduceIte] at hDrainX
    have hRevY := runRevY grid.reverse nextAngelEnc.reverse yB.reverse [] k (false, none)
    simp only [List.reverse_reverse, List.append_nil] at hRevY
    have hMid := evalsTrans hPrefix (evalsTrans hP3x (evalsTrans hDrainX hRevY))
    by_cases hYgt : k < natOfBitsB 0 yB
    · have hExitTrue :
          n < S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits)) :=
        hexit_iff.mpr (Or.inr hYgt)
      have hTarget : targetFn v = Glyph.coordSep :: nextAngelEnc := by
        unfold targetFn
        exact if_pos hExitTrue
      rw [hTarget]
      have hP3y := runBitStepGt grid.reverse nextAngelEnc.reverse [] k L hkL
        (by simp; omega) (by simp) true yB hyBL 0 (Nat.zero_le _) hYgt none
      simp only [List.reverse_reverse, List.length_reverse] at hP3y
      exact evalsMono (evalsTrans hMid hP3y) (by
        have hlen1 : xB.reverse.length = xB.length := List.length_reverse
        have hlen2 : yB.reverse.length = yB.length := List.length_reverse
        have hxyB : xB.length + yB.length ≤ L := by simp [xB, yB]; omega
        rw [hlen1, hlen2]
        nlinarith)
    · have hYle : natOfBitsB 0 yB ≤ k := Nat.le_of_not_lt hYgt
      have hExitFalse :
          ¬ (n < S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))) := by
        rw [hexit_iff]
        omega
      have hTarget : targetFn v = grid ++ Glyph.wordSep :: nextAngelEnc := by
        unfold targetFn
        exact if_neg hExitFalse
      rw [hTarget]
      have hP3y := runBitStepLe grid.reverse nextAngelEnc.reverse [] k true
        yB 0 (Nat.zero_le _) hYle none
      have hDrainY := runDrainAcc grid.reverse nextAngelEnc.reverse [] k (natOfBitsB 0 yB) true none
      simp only [↓reduceIte] at hDrainY
      have hCleanTwoN := runCleanStayTwoN grid.reverse nextAngelEnc.reverse k (true, none)
      have hEmitAng := runEmitAngStay grid.reverse nextAngelEnc.reverse [] (false, none)
      simp only [List.reverse_reverse, List.append_nil] at hEmitAng
      have hEmitGrid := runEmitGridStay grid.reverse (Glyph.wordSep :: nextAngelEnc) (false, none)
      simp only [List.reverse_reverse] at hEmitGrid
      have hEnd := evalsTrans hMid (evalsTrans hP3y (evalsTrans hDrainY
        (evalsTrans hCleanTwoN (evalsTrans hEmitAng hEmitGrid))))
      exact evalsMono hEnd (by
        have hlen1 : xB.reverse.length = xB.length := List.length_reverse
        have hlen2 : yB.reverse.length = yB.length := List.length_reverse
        have hlen3 : nextAngelEnc.reverse.length = nextAngelEnc.length := List.length_reverse
        have hlen4 : grid.reverse.length = grid.length := List.length_reverse
        have hxyB : xB.length + yB.length ≤ L := by simp [xB, yB]; omega
        rw [hlen1, hlen2, hlen3, hlen4]
        nlinarith)

private lemma targetFn_congr (pW pC pO : Glyph → Bool)
    (hW : ∀ g, pW g = isNotWordSep g)
    (hC : ∀ g, pC g = isNotCoordSep g)
    (hO : ∀ g, pO g = isOne g) (v : List Glyph) :
    (if Nat.sqrt (v.takeWhile pW).length / 2 <
        S_mo_361935.dist (0, 0)
          ((if List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                (((v.dropWhile pW).drop 1).takeWhile pW |>.takeWhile pC) % 2 = 0
            then Int.ofNat (List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                (((v.dropWhile pW).drop 1).takeWhile pW |>.takeWhile pC) / 2)
            else Int.negSucc (List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                (((v.dropWhile pW).drop 1).takeWhile pW |>.takeWhile pC) / 2)),
           (if List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                ((((v.dropWhile pW).drop 1).takeWhile pW |>.dropWhile pC).drop 1) % 2 = 0
            then Int.ofNat (List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                ((((v.dropWhile pW).drop 1).takeWhile pW |>.dropWhile pC).drop 1) / 2)
            else Int.negSucc (List.foldl (fun acc g => 2 * acc + if pO g = true then 1 else 0) 0
                ((((v.dropWhile pW).drop 1).takeWhile pW |>.dropWhile pC).drop 1) / 2)))
      then Glyph.coordSep :: ((v.dropWhile pW).drop 1).takeWhile pW
      else v.takeWhile pW ++ Glyph.wordSep :: ((v.dropWhile pW).drop 1).takeWhile pW) =
    targetFn v := by
  have eW : pW = isNotWordSep := funext hW
  have eC : pC = isNotCoordSep := funext hC
  have eO : pO = isOne := funext hO
  subst eW; subst eC; subst eO
  rfl

end

end OMA.P_mo_361935_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_361935_R1_H2_R1.H2 := by
  unfold OMA.R_mo_361935_R1_H2_R1.H2 OMA.S_mo_361935.TuringInFP
  refine ⟨{
    tm := OMA.P_mo_361935_R1_H2_R1_H2.tm
    inputAlphabet := OMA.P_mo_361935_R1_H2_R1_H2.inEq
    outputAlphabet := OMA.P_mo_361935_R1_H2_R1_H2.outEq
    time := OMA.P_mo_361935_R1_H2_R1_H2.timePoly
    outputsFun := fun v => by
      convert OMA.P_mo_361935_R1_H2_R1_H2.runFull v using 3
      dsimp only
      exact OMA.P_mo_361935_R1_H2_R1_H2.targetFn_congr _ _ _
        (fun g => by cases g <;> rfl)
        (fun g => by cases g <;> rfl)
        (fun g => by cases g <;> rfl)
        v
  }⟩
