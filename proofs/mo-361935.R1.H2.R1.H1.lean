import OMAReductions.R_mo_361935_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Polynomial-time TM2 implementation of OMA.R_mo_361935_R1_H2_R1.H1.
Uses unary stacks for grid length, integer square root (via odd-number subtraction),
box half-side, running grid coordinates (xShift, yShift), and signed coordinate encoding.
-/

open OMA.S_mo_361935 Turing StateTransition

namespace OMA.P_mo_361935_R1_H2_R1_H1

private def glyphFintype : Fintype Glyph :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with | 0 => .zero | 1 => .one | 2 => .coordSep | _ => .wordSep
      invFun := fun g => match g with | .zero => 0 | .one => 1 | .coordSep => 2 | .wordSep => 3
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun g => by cases g <;> rfl }

private inductive Stk where
  | inp | out | outRev | gridRev | gridFwd | bitStk
  | rem | sStk | sTmp | nStk | xStk | yStk | aTmp | numStk | halfStk
deriving DecidableEq

private def stkFintype : Fintype Stk :=
  Fintype.ofEquiv (Fin 15)
    { toFun := fun i =>
        match i.1 with
        | 0 => .inp | 1 => .out | 2 => .outRev | 3 => .gridRev | 4 => .gridFwd | 5 => .bitStk
        | 6 => .rem | 7 => .sStk | 8 => .sTmp | 9 => .nStk | 10 => .xStk | 11 => .yStk
        | 12 => .aTmp | 13 => .numStk | _ => .halfStk
      invFun := fun k =>
        match k with
        | .inp => 0 | .out => 1 | .outRev => 2 | .gridRev => 3 | .gridFwd => 4 | .bitStk => 5
        | .rem => 6 | .sStk => 7 | .sTmp => 8 | .nStk => 9 | .xStk => 10 | .yStk => 11
        | .aTmp => 12 | .numStk => 13 | .halfStk => 14
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private def stkΓ : Stk → Type
  | .inp => Glyph
  | .out => Glyph
  | .outRev => Glyph
  | .gridRev => Glyph
  | .gridFwd => Glyph
  | .bitStk => Glyph
  | .rem => Unit
  | .sStk => Unit
  | .sTmp => Unit
  | .nStk => Unit
  | .xStk => Unit
  | .yStk => Unit
  | .aTmp => Unit
  | .numStk => Unit
  | .halfStk => Unit

private inductive Lbl where
  | splitGrid | pushSep | copyAngel | revGrid
  | sqrtOuter | sqrtSub | sqrtRestoreNext | sqrtRestoreDone
  | div2 | restoreS | mainLoop
  | coordSub | coordPos | coordNeg | coordRestoreA | coordRestoreN
  | bitsCheck | halveLoop | moveHalf | flushBits
  | incCoord | wrapX | drainS | drainX | drainY | drainN | revOut
deriving DecidableEq

private def lblFintype : Fintype Lbl :=
  Fintype.ofEquiv (Fin 27)
    { toFun := fun i =>
        match i.1 with
        | 0 => .splitGrid | 1 => .pushSep | 2 => .copyAngel | 3 => .revGrid
        | 4 => .sqrtOuter | 5 => .sqrtSub | 6 => .sqrtRestoreNext | 7 => .sqrtRestoreDone
        | 8 => .div2 | 9 => .restoreS | 10 => .mainLoop | 11 => .coordSub
        | 12 => .coordPos | 13 => .coordNeg | 14 => .coordRestoreA | 15 => .coordRestoreN
        | 16 => .bitsCheck | 17 => .halveLoop | 18 => .moveHalf | 19 => .flushBits
        | 20 => .incCoord | 21 => .wrapX | 22 => .drainS | 23 => .drainX
        | 24 => .drainY | 25 => .drainN | _ => .revOut
      invFun := fun l =>
        match l with
        | .splitGrid => 0 | .pushSep => 1 | .copyAngel => 2 | .revGrid => 3
        | .sqrtOuter => 4 | .sqrtSub => 5 | .sqrtRestoreNext => 6 | .sqrtRestoreDone => 7
        | .div2 => 8 | .restoreS => 9 | .mainLoop => 10 | .coordSub => 11
        | .coordPos => 12 | .coordNeg => 13 | .coordRestoreA => 14 | .coordRestoreN => 15
        | .bitsCheck => 16 | .halveLoop => 17 | .moveHalf => 18 | .flushBits => 19
        | .incCoord => 20 | .wrapX => 21 | .drainS => 22 | .drainX => 23
        | .drainY => 24 | .drainN => 25 | .revOut => 26
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private structure St where
  g : Option Glyph
  f : Bool
  doingY : Bool
deriving DecidableEq

private def st0 : St := ⟨none, false, false⟩
private def stY (b : Bool) : St := ⟨none, false, b⟩

private def stFintype : Fintype St :=
  letI := glyphFintype
  Fintype.ofEquiv (Option Glyph × Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun s => (s.g, s.f, s.doingY)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private structure Stacks where
  inp : List Glyph := []
  out : List Glyph := []
  outRev : List Glyph := []
  gridRev : List Glyph := []
  gridFwd : List Glyph := []
  bitStk : List Glyph := []
  rem : List Unit := []
  sStk : List Unit := []
  sTmp : List Unit := []
  nStk : List Unit := []
  xStk : List Unit := []
  yStk : List Unit := []
  aTmp : List Unit := []
  numStk : List Unit := []
  halfStk : List Unit := []

private def Stacks.toFn (s : Stacks) : ∀ k : Stk, List (stkΓ k)
  | .inp => s.inp
  | .out => s.out
  | .outRev => s.outRev
  | .gridRev => s.gridRev
  | .gridFwd => s.gridFwd
  | .bitStk => s.bitStk
  | .rem => s.rem
  | .sStk => s.sStk
  | .sTmp => s.sTmp
  | .nStk => s.nStk
  | .xStk => s.xStk
  | .yStk => s.yStk
  | .aTmp => s.aTmp
  | .numStk => s.numStk
  | .halfStk => s.halfStk

private def isNotWordSep : Glyph → Bool
  | .wordSep => false
  | _ => true

private def isOne : Glyph → Bool
  | .one => true
  | _ => false

private def prog : Lbl → TM2.Stmt stkΓ Lbl St
  | .splitGrid =>
      .pop .inp (fun v o => { v with g := o })
        (.branch (fun v => match v.g with | some c => isNotWordSep c | none => false)
          (.push .outRev (fun v => v.g.getD .zero)
            (.push .gridRev (fun v => v.g.getD .zero)
              (.push .rem (fun _ => ())
                (.load (fun v => { v with g := none }) (.goto (fun _ => .splitGrid))))))
          (.load (fun v => { v with g := none }) (.goto (fun _ => .pushSep))))
  | .pushSep =>
      .push .outRev (fun _ => .wordSep) (.goto (fun _ => .copyAngel))
  | .copyAngel =>
      .pop .inp (fun v o => { v with g := o })
        (.branch (fun v => v.g.isSome)
          (.push .outRev (fun v => v.g.getD .zero)
            (.load (fun v => { v with g := none }) (.goto (fun _ => .copyAngel))))
          (.goto (fun _ => .revGrid)))
  | .revGrid =>
      .pop .gridRev (fun v o => { v with g := o })
        (.branch (fun v => v.g.isSome)
          (.push .gridFwd (fun v => v.g.getD .zero)
            (.load (fun v => { v with g := none }) (.goto (fun _ => .revGrid))))
          (.goto (fun _ => .sqrtOuter)))
  | .sqrtOuter =>
      .pop .rem (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .sqrtSub)))
          (.goto (fun _ => .div2)))
  | .sqrtSub =>
      .pop .sStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sTmp (fun _ => ())
            (.pop .rem (fun v o => { v with f := o.isSome })
              (.branch (fun v => v.f)
                (.pop .rem (fun v o => { v with f := o.isSome })
                  (.branch (fun v => v.f)
                    (.load (fun v => { v with f := false }) (.goto (fun _ => .sqrtSub)))
                    (.goto (fun _ => .sqrtRestoreDone))))
                (.goto (fun _ => .sqrtRestoreDone)))))
          (.push .sStk (fun _ => ()) (.goto (fun _ => .sqrtRestoreNext))))
  | .sqrtRestoreNext =>
      .pop .sTmp (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .sqrtRestoreNext))))
          (.goto (fun _ => .sqrtOuter)))
  | .sqrtRestoreDone =>
      .pop .sTmp (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .sqrtRestoreDone))))
          (.goto (fun _ => .div2)))
  | .div2 =>
      .pop .sStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sTmp (fun _ => ())
            (.pop .sStk (fun v o => { v with f := o.isSome })
              (.branch (fun v => v.f)
                (.push .sTmp (fun _ => ())
                  (.push .nStk (fun _ => ())
                    (.load (fun v => { v with f := false }) (.goto (fun _ => .div2)))))
                (.goto (fun _ => .restoreS)))))
          (.goto (fun _ => .restoreS)))
  | .restoreS =>
      .pop .sTmp (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .restoreS))))
          (.goto (fun _ => .mainLoop)))
  | .mainLoop =>
      .pop .gridFwd (fun v o => { v with g := o })
        (.branch (fun v => v.g.isSome)
          (.branch (fun v => match v.g with | some .one => true | _ => false)
            (.push .outRev (fun _ => .wordSep)
              (.load (fun v => { v with g := none, doingY := false }) (.goto (fun _ => .coordSub))))
            (.load (fun v => { v with g := none }) (.goto (fun _ => .incCoord))))
          (.goto (fun _ => .drainS)))
  | .coordSub =>
      .peek .nStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.branch (fun v => v.doingY)
            (.peek .yStk (fun v o => { v with f := o.isSome })
              (.branch (fun v => v.f)
                (.pop .yStk (fun v _ => v)
                  (.push .aTmp (fun _ => ())
                    (.pop .nStk (fun v _ => v)
                      (.push .sTmp (fun _ => ())
                        (.load (fun v => { v with f := false }) (.goto (fun _ => .coordSub)))))))
                (.pop .nStk (fun v _ => v)
                  (.push .sTmp (fun _ => ())
                    (.push .numStk (fun _ => ()) (.goto (fun _ => .coordNeg)))))))
            (.peek .xStk (fun v o => { v with f := o.isSome })
              (.branch (fun v => v.f)
                (.pop .xStk (fun v _ => v)
                  (.push .aTmp (fun _ => ())
                    (.pop .nStk (fun v _ => v)
                      (.push .sTmp (fun _ => ())
                        (.load (fun v => { v with f := false }) (.goto (fun _ => .coordSub)))))))
                (.pop .nStk (fun v _ => v)
                  (.push .sTmp (fun _ => ())
                    (.push .numStk (fun _ => ()) (.goto (fun _ => .coordNeg))))))))
          (.goto (fun _ => .coordPos)))
  | .coordPos =>
      .branch (fun v => v.doingY)
        (.pop .yStk (fun v o => { v with f := o.isSome })
          (.branch (fun v => v.f)
            (.push .aTmp (fun _ => ())
              (.push .numStk (fun _ => ())
                (.push .numStk (fun _ => ())
                  (.load (fun v => { v with f := false }) (.goto (fun _ => .coordPos))))))
            (.goto (fun _ => .coordRestoreA))))
        (.pop .xStk (fun v o => { v with f := o.isSome })
          (.branch (fun v => v.f)
            (.push .aTmp (fun _ => ())
              (.push .numStk (fun _ => ())
                (.push .numStk (fun _ => ())
                  (.load (fun v => { v with f := false }) (.goto (fun _ => .coordPos))))))
            (.goto (fun _ => .coordRestoreA))))
  | .coordNeg =>
      .pop .nStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sTmp (fun _ => ())
            (.push .numStk (fun _ => ())
              (.push .numStk (fun _ => ())
                (.load (fun v => { v with f := false }) (.goto (fun _ => .coordNeg))))))
          (.goto (fun _ => .coordRestoreA)))
  | .coordRestoreA =>
      .pop .aTmp (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.branch (fun v => v.doingY)
            (.push .yStk (fun _ => ())
              (.load (fun v => { v with f := false }) (.goto (fun _ => .coordRestoreA))))
            (.push .xStk (fun _ => ())
              (.load (fun v => { v with f := false }) (.goto (fun _ => .coordRestoreA)))))
          (.goto (fun _ => .coordRestoreN)))
  | .coordRestoreN =>
      .pop .sTmp (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .nStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .coordRestoreN))))
          (.goto (fun _ => .bitsCheck)))
  | .bitsCheck =>
      .peek .numStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .halveLoop)))
          (.goto (fun _ => .flushBits)))
  | .halveLoop =>
      .pop .numStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.pop .numStk (fun v o => { v with f := o.isSome })
            (.branch (fun v => v.f)
              (.push .halfStk (fun _ => ())
                (.load (fun v => { v with f := false }) (.goto (fun _ => .halveLoop))))
              (.push .bitStk (fun _ => .one) (.goto (fun _ => .moveHalf)))))
          (.push .bitStk (fun _ => .zero) (.goto (fun _ => .moveHalf))))
  | .moveHalf =>
      .pop .halfStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .numStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .moveHalf))))
          (.goto (fun _ => .bitsCheck)))
  | .flushBits =>
      .pop .bitStk (fun v o => { v with g := o })
        (.branch (fun v => v.g.isSome)
          (.push .outRev (fun v => v.g.getD .zero)
            (.load (fun v => { v with g := none }) (.goto (fun _ => .flushBits))))
          (.branch (fun v => v.doingY)
            (.load (fun v => { v with doingY := false }) (.goto (fun _ => .incCoord)))
            (.push .outRev (fun _ => .coordSep)
              (.load (fun v => { v with doingY := true }) (.goto (fun _ => .coordSub))))))
  | .incCoord =>
      .pop .sStk (fun v _ => v)
        (.push .xStk (fun _ => ())
          (.peek .sStk (fun v o => { v with f := o.isSome })
            (.branch (fun v => v.f)
              (.load (fun v => { v with f := false }) (.goto (fun _ => .mainLoop)))
              (.push .yStk (fun _ => ()) (.goto (fun _ => .wrapX))))))
  | .wrapX =>
      .pop .xStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.push .sStk (fun _ => ())
            (.load (fun v => { v with f := false }) (.goto (fun _ => .wrapX))))
          (.goto (fun _ => .mainLoop)))
  | .drainS =>
      .pop .sStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .drainS)))
          (.goto (fun _ => .drainX)))
  | .drainX =>
      .pop .xStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .drainX)))
          (.goto (fun _ => .drainY)))
  | .drainY =>
      .pop .yStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .drainY)))
          (.goto (fun _ => .drainN)))
  | .drainN =>
      .pop .nStk (fun v o => { v with f := o.isSome })
        (.branch (fun v => v.f)
          (.load (fun v => { v with f := false }) (.goto (fun _ => .drainN)))
          (.goto (fun _ => .revOut)))
  | .revOut =>
      .pop .outRev (fun v o => { v with g := o })
        (.branch (fun v => v.g.isSome)
          (.push .out (fun v => v.g.getD .zero)
            (.load (fun v => { v with g := none }) (.goto (fun _ => .revOut))))
          .halt)

private def M : FinTM2 where
  K := Stk
  kDecidableEq := inferInstance
  kFin := stkFintype
  k₀ := .inp
  k₁ := .out
  Γ := stkΓ
  Λ := Lbl
  main := .splitGrid
  ΛFin := lblFintype
  σ := St
  initialState := st0
  σFin := stFintype
  Γk₀Fin := glyphFintype
  m := prog

private def mkCfg (l : Option Lbl) (v : St) (s : Stacks) : M.Cfg :=
  ⟨l, v, s.toFn⟩

private lemma mkCfg_some_eq {l : Option Lbl} {v : St} {S1 S2 : ∀ k : Stk, List (stkΓ k)}
    (h : ∀ k, S1 k = S2 k) :
    (some ⟨l, v, S1⟩ : Option M.Cfg) = some ⟨l, v, S2⟩ :=
  congrArg (fun S => (some ⟨l, v, S⟩ : Option M.Cfg)) (funext h)

private def Runs (t : ℕ) (c₁ c₂ : M.Cfg) : Prop :=
  (flip bind M.step)^[t] (some c₁) = some c₂

private lemma Runs.one {c₁ c₂ : M.Cfg} (h : M.step c₁ = some c₂) : Runs 1 c₁ c₂ := h

private lemma Runs.trans {t₁ t₂ : ℕ} {c₁ c₂ c₃ : M.Cfg}
    (h₁ : Runs t₁ c₁ c₂) (h₂ : Runs t₂ c₂ c₃) : Runs (t₁ + t₂) c₁ c₃ := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private def RunsLe (B : ℕ) (c₁ c₂ : M.Cfg) : Prop :=
  ∃ t ≤ B, Runs t c₁ c₂

private lemma RunsLe.of_runs {t B : ℕ} {c₁ c₂ : M.Cfg} (ht : t ≤ B) (h : Runs t c₁ c₂) :
    RunsLe B c₁ c₂ := ⟨t, ht, h⟩

private lemma RunsLe.of_step {c₁ c₂ : M.Cfg} (h : M.step c₁ = some c₂) :
    RunsLe 1 c₁ c₂ := ⟨1, le_refl 1, h⟩

private lemma RunsLe.trans {B₁ B₂ : ℕ} {c₁ c₂ c₃ : M.Cfg}
    (h₁ : RunsLe B₁ c₁ c₂) (h₂ : RunsLe B₂ c₂ c₃) : RunsLe (B₁ + B₂) c₁ c₃ := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂⟩
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, hr₁.trans hr₂⟩

private lemma RunsLe.mono {B₁ B₂ : ℕ} {c₁ c₂ : M.Cfg}
    (hB : B₁ ≤ B₂) (h : RunsLe B₁ c₁ c₂) : RunsLe B₂ c₁ c₂ := by
  rcases h with ⟨t, ht, hr⟩
  exact ⟨t, le_trans ht hB, hr⟩

private abbrev rep (k : ℕ) : List Unit := List.replicate k ()

-- Stage 1: splitGrid
private lemma splitGrid_runs (w : List Glyph) (s : Stacks) (k : ℕ)
    (hi : s.inp = w) (hr : s.rem = rep k) :
    Runs ((w.takeWhile isNotWordSep).length + 1)
      (mkCfg (some .splitGrid) st0 s)
      (mkCfg (some .pushSep) st0
        { s with
          inp := (w.dropWhile isNotWordSep).drop 1
          outRev := (w.takeWhile isNotWordSep).reverse ++ s.outRev
          gridRev := (w.takeWhile isNotWordSep).reverse ++ s.gridRev
          rem := rep (k + (w.takeWhile isNotWordSep).length) }) := by
  induction w generalizing s k with
  | nil =>
      simp only [List.takeWhile_nil, List.dropWhile_nil, List.drop_nil, List.length_nil,
        Nat.zero_add, List.reverse_nil, List.nil_append, Nat.add_zero]
      apply Runs.one
      cases s; dsimp only at hi hr; subst hi; subst hr
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons c cs ih =>
      by_cases hc : c = .wordSep
      · subst hc
        simp only [List.takeWhile_cons, isNotWordSep, Bool.false_eq_true, ↓reduceIte,
          List.dropWhile_cons, List.drop_succ_cons, List.drop_zero, List.length_nil,
          Nat.zero_add, List.reverse_nil, List.nil_append, Nat.add_zero]
        apply Runs.one
        cases s; dsimp only at hi hr; subst hi; subst hr
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · have hnot : isNotWordSep c = true := by cases c <;> simp_all [isNotWordSep]
        let s1 : Stacks :=
          { s with
            inp := cs
            outRev := c :: s.outRev
            gridRev := c :: s.gridRev
            rem := rep (k + 1) }
        have hstep : M.step (mkCfg (some .splitGrid) st0 s) =
            some (mkCfg (some .splitGrid) st0 s1) := by
          cases s; dsimp only at hi hr; subst hi; subst hr
          cases c
          · exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          · exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          · exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          · exact absurd rfl hc
        have hrec := ih s1 (k + 1) rfl rfl
        have hcomb := (Runs.one hstep).trans hrec
        simp only [s1, List.takeWhile_cons, hnot, ↓reduceIte, List.dropWhile_cons,
          List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hcomb ⊢
        have hlen : 1 + ((cs.takeWhile isNotWordSep).length + 1) =
            (cs.takeWhile isNotWordSep).length + 1 + 1 := by omega
        have hadd : k + 1 + (cs.takeWhile isNotWordSep).length =
            k + ((cs.takeWhile isNotWordSep).length + 1) := by omega
        rw [← hlen, ← hadd]
        exact hcomb

-- Stage 2: pushSep + copyAngel
private lemma pushSep_step (s : Stacks) :
    M.step (mkCfg (some .pushSep) st0 s) =
      some (mkCfg (some .copyAngel) st0 { s with outRev := .wordSep :: s.outRev }) := by
  cases s
  exact mkCfg_some_eq (fun k => by cases k <;> rfl)

private lemma copyAngel_runs (xs : List Glyph) (s : Stacks) (hi : s.inp = xs) :
    Runs (xs.length + 1)
      (mkCfg (some .copyAngel) st0 s)
      (mkCfg (some .revGrid) st0 { s with inp := [], outRev := xs.reverse ++ s.outRev }) := by
  induction xs generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append]
      apply Runs.one
      cases s; dsimp only at hi; subst hi
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons x xs ih =>
      have hstep : M.step (mkCfg (some .copyAngel) st0 s) =
          some (mkCfg (some .copyAngel) st0 { s with inp := xs, outRev := x :: s.outRev }) := by
        cases s; dsimp only at hi; subst hi
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with inp := xs, outRev := x :: s.outRev } rfl)
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hlen : 1 + (xs.length + 1) = xs.length + 1 + 1 := by omega
      rw [← hlen]
      exact hcomb

-- Stage 3: revGrid
private lemma revGrid_runs (xs : List Glyph) (s : Stacks) (hg : s.gridRev = xs) :
    Runs (xs.length + 1)
      (mkCfg (some .revGrid) st0 s)
      (mkCfg (some .sqrtOuter) st0 { s with gridRev := [], gridFwd := xs.reverse ++ s.gridFwd }) := by
  induction xs generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append]
      apply Runs.one
      cases s; dsimp only at hg; subst hg
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons x xs ih =>
      have hstep : M.step (mkCfg (some .revGrid) st0 s) =
          some (mkCfg (some .revGrid) st0 { s with gridRev := xs, gridFwd := x :: s.gridFwd }) := by
        cases s; dsimp only at hg; subst hg
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with gridRev := xs, gridFwd := x :: s.gridFwd } rfl)
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hlen : 1 + (xs.length + 1) = xs.length + 1 + 1 := by omega
      rw [← hlen]
      exact hcomb

-- Stage 4: sqrt
private lemma sqrtRestoreNext_runs (a b : ℕ) (s : Stacks)
    (ht : s.sTmp = rep a) (hs : s.sStk = rep b) :
    Runs (a + 1)
      (mkCfg (some .sqrtRestoreNext) st0 s)
      (mkCfg (some .sqrtOuter) st0 { s with sTmp := [], sStk := rep (a + b) }) := by
  induction a generalizing b s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hs; subst ht; subst hs
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .sqrtRestoreNext) st0 s) =
          some (mkCfg (some .sqrtRestoreNext) st0 { s with sTmp := rep a, sStk := rep (b + 1) }) := by
        cases s; dsimp only at ht hs; subst ht; subst hs
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (b + 1) { s with sTmp := rep a, sStk := rep (b + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (b + 1) = a + 1 + b := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma sqrtRestoreDone_runs (a b : ℕ) (s : Stacks)
    (ht : s.sTmp = rep a) (hs : s.sStk = rep b) :
    Runs (a + 1)
      (mkCfg (some .sqrtRestoreDone) st0 s)
      (mkCfg (some .div2) st0 { s with sTmp := [], sStk := rep (a + b) }) := by
  induction a generalizing b s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hs; subst ht; subst hs
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .sqrtRestoreDone) st0 s) =
          some (mkCfg (some .sqrtRestoreDone) st0 { s with sTmp := rep a, sStk := rep (b + 1) }) := by
        cases s; dsimp only at ht hs; subst ht; subst hs
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (b + 1) { s with sTmp := rep a, sStk := rep (b + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (b + 1) = a + 1 + b := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma sqrtSub_ge (k t r : ℕ) (s : Stacks)
    (hs : s.sStk = rep k) (ht : s.sTmp = rep t) (hr : s.rem = rep (2 * k + r)) :
    Runs (k + 1)
      (mkCfg (some .sqrtSub) st0 s)
      (mkCfg (some .sqrtRestoreNext) st0 { s with sStk := rep 1, sTmp := rep (k + t), rem := rep r }) := by
  induction k generalizing t s with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_zero] at hr ⊢
      apply Runs.one
      cases s; dsimp only at hs ht hr; subst hs; subst ht; subst hr
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ k ih =>
      have hr2 : 2 * (k + 1) + r = (2 * k + r) + 1 + 1 := by omega
      rw [hr2] at hr
      let s1 : Stacks := { s with sStk := rep k, sTmp := rep (t + 1), rem := rep (2 * k + r) }
      have hstep : M.step (mkCfg (some .sqrtSub) st0 s) =
          some (mkCfg (some .sqrtSub) st0 s1) := by
        cases s; dsimp only at hs ht hr; subst hs; subst ht; subst hr
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih (t + 1) s1 rfl rfl rfl)
      have h1 : 1 + (k + 1) = k + 1 + 1 := by omega
      have h2 : k + (t + 1) = k + 1 + t := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma sqrtSub_lt (k t r : ℕ) (hkr : r < 2 * k) (s : Stacks)
    (hs : s.sStk = rep k) (ht : s.sTmp = rep t) (hr : s.rem = rep r) :
    ∃ a b, a + b = k + t ∧
      Runs (r / 2 + 1)
        (mkCfg (some .sqrtSub) st0 s)
        (mkCfg (some .sqrtRestoreDone) st0 { s with sStk := rep b, sTmp := rep a, rem := [] }) := by
  induction k generalizing t r s with
  | zero => omega
  | succ k ih =>
      rcases r with _ | r1
      · refine ⟨t + 1, k, by omega, Runs.one ?_⟩
        cases s; dsimp only at hs ht hr; subst hs; subst ht; subst hr
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · rcases r1 with _ | r2
        · refine ⟨t + 1, k, by omega, Runs.one ?_⟩
          cases s; dsimp only at hs ht hr; subst hs; subst ht; subst hr
          exact mkCfg_some_eq (fun k => by cases k <;> rfl)
        · let s1 : Stacks := { s with sStk := rep k, sTmp := rep (t + 1), rem := rep r2 }
          have hstep : M.step (mkCfg (some .sqrtSub) st0 s) =
              some (mkCfg (some .sqrtSub) st0 s1) := by
            cases s; dsimp only at hs ht hr; subst hs; subst ht; subst hr
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          rcases ih (t + 1) r2 (by omega) s1 rfl rfl rfl with ⟨a, b, hab, hrec⟩
          refine ⟨a, b, by omega, ?_⟩
          have hcomb := (Runs.one hstep).trans hrec
          have hlen : 1 + (r2 / 2 + 1) = (r2 + 1 + 1) / 2 + 1 := by omega
          rw [← hlen]; exact hcomb

private lemma nat_sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt n < k + 1 := Nat.sqrt_lt'.mpr (by rw [sq]; exact h2)
  omega

private lemma sqrtOuter_runs (r k : ℕ) (s : Stacks)
    (hr : s.rem = rep r) (hs : s.sStk = rep k) (ht : s.sTmp = []) :
    RunsLe (5 * r + 2 * k + 2)
      (mkCfg (some .sqrtOuter) st0 s)
      (mkCfg (some .div2) st0 { s with rem := [], sStk := rep (Nat.sqrt (k * k + r)), sTmp := [] }) := by
  induction r using Nat.strong_induction_on generalizing k s with
  | _ r ih =>
      rcases r with _ | r1
      · have hsq : Nat.sqrt (k * k + 0) = k :=
          nat_sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
        rw [hsq]
        refine RunsLe.of_runs (by omega) (Runs.one ?_)
        cases s; dsimp only at hr hs ht; subst hr; subst hs; subst ht
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · have hstep0 : M.step (mkCfg (some .sqrtOuter) st0 s) =
            some (mkCfg (some .sqrtSub) st0 { s with rem := rep r1 }) := by
          cases s; dsimp only at hr; subst hr
          exact mkCfg_some_eq (fun k => by cases k <;> rfl)
        by_cases hcmp : r1 < 2 * k
        · have hsq : Nat.sqrt (k * k + (r1 + 1)) = k :=
            nat_sqrt_eq_of_bounds (by nlinarith) (by nlinarith)
          rw [hsq]
          rcases sqrtSub_lt k 0 r1 hcmp { s with rem := rep r1 } hs (by simpa [rep] using ht) rfl with
            ⟨a, b, hab, hsub⟩
          have hrest := sqrtRestoreDone_runs a b
            { s with rem := [], sStk := rep b, sTmp := rep a } rfl rfl
          have hcomb := ((Runs.one hstep0).trans hsub).trans hrest
          have hsum : a + b = k := by omega
          rw [hsum] at hcomb
          exact RunsLe.of_runs (by omega) hcomb
        · let r' := r1 - 2 * k
          have hr1 : r1 = 2 * k + r' := by omega
          have hlt' : r' < r1 + 1 := by omega
          have hsqeq : (k + 1) * (k + 1) + r' = k * k + (r1 + 1) := by nlinarith
          have hsub := sqrtSub_ge k 0 r' { s with rem := rep r1 } hs (by simpa [rep] using ht)
            (by simp [hr1])
          have hrest := sqrtRestoreNext_runs k 1
            { s with rem := rep r', sStk := rep 1, sTmp := rep (k + 0) } (by simp) rfl
          have hrec := ih r' hlt' (k + 1)
            { s with rem := rep r', sStk := rep (k + 1), sTmp := [] } rfl rfl rfl
          rw [hsqeq] at hrec
          have h12 : Runs (1 + (k + 1) + (k + 1))
              (mkCfg (some .sqrtOuter) st0 s)
              (mkCfg (some .sqrtOuter) st0 { s with rem := rep r', sStk := rep (k + 1), sTmp := [] }) :=
            ((Runs.one hstep0).trans hsub).trans hrest
          exact (RunsLe.of_runs (le_refl _) h12 |>.trans hrec).mono (by omega)

-- Stage 5: div2 + restoreS
private lemma restoreS_runs (a b : ℕ) (s : Stacks)
    (ht : s.sTmp = rep a) (hs : s.sStk = rep b) :
    Runs (a + 1)
      (mkCfg (some .restoreS) st0 s)
      (mkCfg (some .mainLoop) st0 { s with sTmp := [], sStk := rep (a + b) }) := by
  induction a generalizing b s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hs; subst ht; subst hs
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .restoreS) st0 s) =
          some (mkCfg (some .restoreS) st0 { s with sTmp := rep a, sStk := rep (b + 1) }) := by
        cases s; dsimp only at ht hs; subst ht; subst hs
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (b + 1) { s with sTmp := rep a, sStk := rep (b + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (b + 1) = a + 1 + b := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma div2_runs (a t q : ℕ) (s : Stacks)
    (hs : s.sStk = rep a) (ht : s.sTmp = rep t) (hn : s.nStk = rep q) :
    Runs (a / 2 + 1)
      (mkCfg (some .div2) st0 s)
      (mkCfg (some .restoreS) st0 { s with sStk := [], sTmp := rep (a + t), nStk := rep (a / 2 + q) }) := by
  induction a using Nat.strong_induction_on generalizing t q s with
  | _ a ih =>
      rcases a with _ | a1
      · simp only [Nat.zero_div, Nat.zero_add]
        apply Runs.one
        cases s; dsimp only at hs ht hn; subst hs; subst ht; subst hn
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · rcases a1 with _ | a2
        · simp only [Nat.reduceDiv, Nat.zero_add]
          have h1t : 1 + t = t + 1 := by omega
          rw [h1t]
          apply Runs.one
          cases s; dsimp only at hs ht hn; subst hs; subst ht; subst hn
          exact mkCfg_some_eq (fun k => by cases k <;> rfl)
        · let s1 : Stacks := { s with sStk := rep a2, sTmp := rep (t + 2), nStk := rep (q + 1) }
          have hstep : M.step (mkCfg (some .div2) st0 s) =
              some (mkCfg (some .div2) st0 s1) := by
            cases s; dsimp only at hs ht hn; subst hs; subst ht; subst hn
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hcomb := (Runs.one hstep).trans (ih a2 (by omega) (t + 2) (q + 1) s1 rfl rfl rfl)
          have h1 : 1 + (a2 / 2 + 1) = (a2 + 1 + 1) / 2 + 1 := by omega
          have h2 : a2 + (t + 2) = a2 + 1 + 1 + t := by omega
          have h3 : a2 / 2 + (q + 1) = (a2 + 1 + 1) / 2 + q := by omega
          rw [← h1, ← h2, ← h3]; exact hcomb

-- Stage 6 helpers: coordinate arithmetic & bit emission
private lemma natOfInt_sub_ge {a n : ℕ} (h : n ≤ a) :
    natOfInt ((a : ℤ) - (n : ℤ)) = 2 * (a - n) := by
  have heq : (a : ℤ) - (n : ℤ) = ((a - n : ℕ) : ℤ) := by omega
  rw [heq]; rfl

private lemma natOfInt_sub_lt {a n : ℕ} (h : a < n) :
    natOfInt ((a : ℤ) - (n : ℤ)) = 2 * (n - a - 1) + 1 := by
  have heq : (a : ℤ) - (n : ℤ) = Int.negSucc (n - a - 1) := by omega
  rw [heq]; rfl

private lemma coordRestoreN_runs (b : Bool) (a q : ℕ) (s : Stacks)
    (ht : s.sTmp = rep a) (hn : s.nStk = rep q) :
    Runs (a + 1)
      (mkCfg (some .coordRestoreN) (stY b) s)
      (mkCfg (some .bitsCheck) (stY b) { s with sTmp := [], nStk := rep (a + q) }) := by
  induction a generalizing q s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hn; subst ht; subst hn
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .coordRestoreN) (stY b) s) =
          some (mkCfg (some .coordRestoreN) (stY b) { s with sTmp := rep a, nStk := rep (q + 1) }) := by
        cases s; dsimp only at ht hn; subst ht; subst hn
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (q + 1) { s with sTmp := rep a, nStk := rep (q + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (q + 1) = a + 1 + q := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma coordRestoreAX_runs (a q : ℕ) (s : Stacks)
    (ht : s.aTmp = rep a) (hx : s.xStk = rep q) :
    Runs (a + 1)
      (mkCfg (some .coordRestoreA) (stY false) s)
      (mkCfg (some .coordRestoreN) (stY false) { s with aTmp := [], xStk := rep (a + q) }) := by
  induction a generalizing q s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hx; subst ht; subst hx
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .coordRestoreA) (stY false) s) =
          some (mkCfg (some .coordRestoreA) (stY false) { s with aTmp := rep a, xStk := rep (q + 1) }) := by
        cases s; dsimp only at ht hx; subst ht; subst hx
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (q + 1) { s with aTmp := rep a, xStk := rep (q + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (q + 1) = a + 1 + q := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma coordRestoreAY_runs (a q : ℕ) (s : Stacks)
    (ht : s.aTmp = rep a) (hy : s.yStk = rep q) :
    Runs (a + 1)
      (mkCfg (some .coordRestoreA) (stY true) s)
      (mkCfg (some .coordRestoreN) (stY true) { s with aTmp := [], yStk := rep (a + q) }) := by
  induction a generalizing q s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at ht hy; subst ht; subst hy
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .coordRestoreA) (stY true) s) =
          some (mkCfg (some .coordRestoreA) (stY true) { s with aTmp := rep a, yStk := rep (q + 1) }) := by
        cases s; dsimp only at ht hy; subst ht; subst hy
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (q + 1) { s with aTmp := rep a, yStk := rep (q + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (q + 1) = a + 1 + q := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma coordPosX_runs (a t m : ℕ) (s : Stacks)
    (hx : s.xStk = rep a) (ht : s.aTmp = rep t) (hm : s.numStk = rep m) :
    Runs (a + 1)
      (mkCfg (some .coordPos) (stY false) s)
      (mkCfg (some .coordRestoreA) (stY false)
        { s with xStk := [], aTmp := rep (a + t), numStk := rep (2 * a + m) }) := by
  induction a generalizing t m s with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_zero]
      apply Runs.one
      cases s; dsimp only at hx ht hm; subst hx; subst ht; subst hm
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      let s1 : Stacks := { s with xStk := rep a, aTmp := rep (t + 1), numStk := rep (m + 2) }
      have hstep : M.step (mkCfg (some .coordPos) (stY false) s) =
          some (mkCfg (some .coordPos) (stY false) s1) := by
        cases s; dsimp only at hx ht hm; subst hx; subst ht; subst hm
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih (t + 1) (m + 2) s1 rfl rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (t + 1) = a + 1 + t := by omega
      have h3 : 2 * a + (m + 2) = 2 * (a + 1) + m := by omega
      rw [← h1, ← h2, ← h3]; exact hcomb

private lemma coordPosY_runs (a t m : ℕ) (s : Stacks)
    (hy : s.yStk = rep a) (ht : s.aTmp = rep t) (hm : s.numStk = rep m) :
    Runs (a + 1)
      (mkCfg (some .coordPos) (stY true) s)
      (mkCfg (some .coordRestoreA) (stY true)
        { s with yStk := [], aTmp := rep (a + t), numStk := rep (2 * a + m) }) := by
  induction a generalizing t m s with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_zero]
      apply Runs.one
      cases s; dsimp only at hy ht hm; subst hy; subst ht; subst hm
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      let s1 : Stacks := { s with yStk := rep a, aTmp := rep (t + 1), numStk := rep (m + 2) }
      have hstep : M.step (mkCfg (some .coordPos) (stY true) s) =
          some (mkCfg (some .coordPos) (stY true) s1) := by
        cases s; dsimp only at hy ht hm; subst hy; subst ht; subst hm
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih (t + 1) (m + 2) s1 rfl rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (t + 1) = a + 1 + t := by omega
      have h3 : 2 * a + (m + 2) = 2 * (a + 1) + m := by omega
      rw [← h1, ← h2, ← h3]; exact hcomb

private lemma coordNeg_runs (b : Bool) (a t m : ℕ) (s : Stacks)
    (hn : s.nStk = rep a) (ht : s.sTmp = rep t) (hm : s.numStk = rep m) :
    Runs (a + 1)
      (mkCfg (some .coordNeg) (stY b) s)
      (mkCfg (some .coordRestoreA) (stY b)
        { s with nStk := [], sTmp := rep (a + t), numStk := rep (2 * a + m) }) := by
  induction a generalizing t m s with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_zero]
      apply Runs.one
      cases s; dsimp only at hn ht hm; subst hn; subst ht; subst hm
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      let s1 : Stacks := { s with nStk := rep a, sTmp := rep (t + 1), numStk := rep (m + 2) }
      have hstep : M.step (mkCfg (some .coordNeg) (stY b) s) =
          some (mkCfg (some .coordNeg) (stY b) s1) := by
        cases s; dsimp only at hn ht hm; subst hn; subst ht; subst hm
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih (t + 1) (m + 2) s1 rfl rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (t + 1) = a + 1 + t := by omega
      have h3 : 2 * a + (m + 2) = 2 * (a + 1) + m := by omega
      rw [← h1, ← h2, ← h3]; exact hcomb

private lemma coordSubX_runs (a n tA tN : ℕ) (s : Stacks)
    (hx : s.xStk = rep a) (hn : s.nStk = rep n) (hA : s.aTmp = rep tA)
    (hN : s.sTmp = rep tN) (hm : s.numStk = []) :
    RunsLe (a + n + 2)
      (mkCfg (some .coordSub) (stY false) s)
      (mkCfg (some .coordRestoreA) (stY false)
        { s with
          xStk := []
          nStk := []
          aTmp := rep (a + tA)
          sTmp := rep (n + tN)
          numStk := rep (natOfInt ((a : ℤ) - (n : ℤ))) }) := by
  induction n generalizing a tA tN s with
  | zero =>
      have hstep : M.step (mkCfg (some .coordSub) (stY false) s) =
          some (mkCfg (some .coordPos) (stY false) s) := by
        cases s; dsimp only at hn; subst hn
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hpos := coordPosX_runs a tA 0 s hx hA (by simpa [rep] using hm)
      have hcomb := (Runs.one hstep).trans hpos
      rw [natOfInt_sub_ge (Nat.zero_le a)]
      simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hcomb ⊢
      have hEq : ({ s with xStk := [], aTmp := rep (a + tA), numStk := rep (2 * a) } : Stacks) =
          { s with
            xStk := []
            nStk := []
            aTmp := rep (a + tA)
            sTmp := rep tN
            numStk := rep (2 * a) } := by
        cases s; simp_all [rep]
      rw [hEq] at hcomb
      exact RunsLe.of_runs (by omega) hcomb
  | succ n ih =>
      cases a with
      | zero =>
          let s1 : Stacks := { s with nStk := rep n, sTmp := rep (tN + 1), numStk := rep 1 }
          have hstep : M.step (mkCfg (some .coordSub) (stY false) s) =
              some (mkCfg (some .coordNeg) (stY false) s1) := by
            cases s; dsimp only at hx hn hN hm; subst hx; subst hn; subst hN; subst hm
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hcomb := (Runs.one hstep).trans (coordNeg_runs false n (tN + 1) 1 s1 rfl rfl rfl)
          rw [natOfInt_sub_lt (Nat.zero_lt_succ n)]
          have hsub : n + 1 - 0 - 1 = n := by omega
          rw [hsub]
          have hEq : ({ s1 with nStk := [], sTmp := rep (n + (tN + 1)), numStk := rep (2 * n + 1) } : Stacks) =
              { s with
                xStk := []
                nStk := []
                aTmp := rep (0 + tA)
                sTmp := rep (n + 1 + tN)
                numStk := rep (2 * n + 1) } := by
            have h1 : n + (tN + 1) = n + 1 + tN := by omega
            cases s; simp_all [s1, rep]
          rw [hEq] at hcomb
          exact RunsLe.of_runs (by omega) hcomb
      | succ a =>
          let s1 : Stacks :=
            { s with
              xStk := rep a
              nStk := rep n
              aTmp := rep (tA + 1)
              sTmp := rep (tN + 1) }
          have hstep : M.step (mkCfg (some .coordSub) (stY false) s) =
              some (mkCfg (some .coordSub) (stY false) s1) := by
            cases s; dsimp only at hx hn hA hN; subst hx; subst hn; subst hA; subst hN
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hrec := ih a (tA + 1) (tN + 1) s1 rfl rfl rfl rfl hm
          have hdiff : ((a : ℤ) - (n : ℤ)) = ((a + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
          have ha1 : a + (tA + 1) = a + 1 + tA := by omega
          have hn1 : n + (tN + 1) = n + 1 + tN := by omega
          rw [hdiff, ha1, hn1] at hrec
          exact (RunsLe.of_step hstep |>.trans hrec).mono (by omega)

private lemma coordSubY_runs (a n tA tN : ℕ) (s : Stacks)
    (hy : s.yStk = rep a) (hn : s.nStk = rep n) (hA : s.aTmp = rep tA)
    (hN : s.sTmp = rep tN) (hm : s.numStk = []) :
    RunsLe (a + n + 2)
      (mkCfg (some .coordSub) (stY true) s)
      (mkCfg (some .coordRestoreA) (stY true)
        { s with
          yStk := []
          nStk := []
          aTmp := rep (a + tA)
          sTmp := rep (n + tN)
          numStk := rep (natOfInt ((a : ℤ) - (n : ℤ))) }) := by
  induction n generalizing a tA tN s with
  | zero =>
      have hstep : M.step (mkCfg (some .coordSub) (stY true) s) =
          some (mkCfg (some .coordPos) (stY true) s) := by
        cases s; dsimp only at hn; subst hn
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hpos := coordPosY_runs a tA 0 s hy hA (by simpa [rep] using hm)
      have hcomb := (Runs.one hstep).trans hpos
      rw [natOfInt_sub_ge (Nat.zero_le a)]
      simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hcomb ⊢
      have hEq : ({ s with yStk := [], aTmp := rep (a + tA), numStk := rep (2 * a) } : Stacks) =
          { s with
            yStk := []
            nStk := []
            aTmp := rep (a + tA)
            sTmp := rep tN
            numStk := rep (2 * a) } := by
        cases s; simp_all [rep]
      rw [hEq] at hcomb
      exact RunsLe.of_runs (by omega) hcomb
  | succ n ih =>
      cases a with
      | zero =>
          let s1 : Stacks := { s with nStk := rep n, sTmp := rep (tN + 1), numStk := rep 1 }
          have hstep : M.step (mkCfg (some .coordSub) (stY true) s) =
              some (mkCfg (some .coordNeg) (stY true) s1) := by
            cases s; dsimp only at hy hn hN hm; subst hy; subst hn; subst hN; subst hm
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hcomb := (Runs.one hstep).trans (coordNeg_runs true n (tN + 1) 1 s1 rfl rfl rfl)
          rw [natOfInt_sub_lt (Nat.zero_lt_succ n)]
          have hsub : n + 1 - 0 - 1 = n := by omega
          rw [hsub]
          have hEq : ({ s1 with nStk := [], sTmp := rep (n + (tN + 1)), numStk := rep (2 * n + 1) } : Stacks) =
              { s with
                yStk := []
                nStk := []
                aTmp := rep (0 + tA)
                sTmp := rep (n + 1 + tN)
                numStk := rep (2 * n + 1) } := by
            have h1 : n + (tN + 1) = n + 1 + tN := by omega
            cases s; simp_all [s1, rep]
          rw [hEq] at hcomb
          exact RunsLe.of_runs (by omega) hcomb
      | succ a =>
          let s1 : Stacks :=
            { s with
              yStk := rep a
              nStk := rep n
              aTmp := rep (tA + 1)
              sTmp := rep (tN + 1) }
          have hstep : M.step (mkCfg (some .coordSub) (stY true) s) =
              some (mkCfg (some .coordSub) (stY true) s1) := by
            cases s; dsimp only at hy hn hA hN; subst hy; subst hn; subst hA; subst hN
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hrec := ih a (tA + 1) (tN + 1) s1 rfl rfl rfl rfl hm
          have hdiff : ((a : ℤ) - (n : ℤ)) = ((a + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
          have ha1 : a + (tA + 1) = a + 1 + tA := by omega
          have hn1 : n + (tN + 1) = n + 1 + tN := by omega
          rw [hdiff, ha1, hn1] at hrec
          exact (RunsLe.of_step hstep |>.trans hrec).mono (by omega)

private lemma moveHalf_runs (b : Bool) (a q : ℕ) (s : Stacks)
    (hh : s.halfStk = rep a) (hm : s.numStk = rep q) :
    Runs (a + 1)
      (mkCfg (some .moveHalf) (stY b) s)
      (mkCfg (some .bitsCheck) (stY b) { s with halfStk := [], numStk := rep (a + q) }) := by
  induction a generalizing q s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at hh hm; subst hh; subst hm
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .moveHalf) (stY b) s) =
          some (mkCfg (some .moveHalf) (stY b) { s with halfStk := rep a, numStk := rep (q + 1) }) := by
        cases s; dsimp only at hh hm; subst hh; subst hm
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (q + 1) { s with halfStk := rep a, numStk := rep (q + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (q + 1) = a + 1 + q := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma halveLoop_runs (b : Bool) (m q : ℕ) (s : Stacks)
    (hm : s.numStk = rep m) (hh : s.halfStk = rep q) :
    Runs (m / 2 + 1)
      (mkCfg (some .halveLoop) (stY b) s)
      (mkCfg (some .moveHalf) (stY b)
        { s with
          numStk := []
          halfStk := rep (m / 2 + q)
          bitStk := (if m % 2 = 0 then Glyph.zero else Glyph.one) :: s.bitStk }) := by
  induction m using Nat.strong_induction_on generalizing q s with
  | _ m ih =>
      rcases m with _ | m1
      · simp only [Nat.zero_div, Nat.zero_add, Nat.zero_mod, ↓reduceIte]
        apply Runs.one
        cases s; dsimp only at hm hh; subst hm; subst hh
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · rcases m1 with _ | m2
        · simp only [Nat.reduceDiv, Nat.zero_add, Nat.reduceMod, one_ne_zero, ↓reduceIte]
          apply Runs.one
          cases s; dsimp only at hm hh; subst hm; subst hh
          exact mkCfg_some_eq (fun k => by cases k <;> rfl)
        · let s1 : Stacks := { s with numStk := rep m2, halfStk := rep (q + 1) }
          have hstep : M.step (mkCfg (some .halveLoop) (stY b) s) =
              some (mkCfg (some .halveLoop) (stY b) s1) := by
            cases s; dsimp only at hm hh; subst hm; subst hh
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hcomb := (Runs.one hstep).trans (ih m2 (by omega) (q + 1) s1 rfl rfl)
          have h1 : 1 + (m2 / 2 + 1) = (m2 + 1 + 1) / 2 + 1 := by omega
          have h2 : m2 / 2 + (q + 1) = (m2 + 1 + 1) / 2 + q := by omega
          have h3 : (m2 + 1 + 1) % 2 = m2 % 2 := by omega
          rw [← h1, ← h2, h3]; exact hcomb

private lemma bitsCheck_runs (b : Bool) (m : ℕ) (s : Stacks)
    (hm : s.numStk = rep m) (hh : s.halfStk = []) :
    RunsLe (6 * m + 1)
      (mkCfg (some .bitsCheck) (stY b) s)
      (mkCfg (some .flushBits) (stY b)
        { s with numStk := [], halfStk := [], bitStk := bitsAux m s.bitStk }) := by
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
      rcases m with _ | m1
      · have hba : bitsAux 0 s.bitStk = s.bitStk := by unfold bitsAux; simp
        rw [hba]
        refine RunsLe.of_runs (by omega) (Runs.one ?_)
        cases s; dsimp only at hm hh; subst hm; subst hh
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      · have hstep0 : M.step (mkCfg (some .bitsCheck) (stY b) s) =
            some (mkCfg (some .halveLoop) (stY b) s) := by
          cases s; dsimp only at hm; subst hm
          exact mkCfg_some_eq (fun k => by cases k <;> rfl)
        have hhalve := halveLoop_runs b (m1 + 1) 0 s hm (by simpa [rep] using hh)
        let sMid : Stacks :=
          { s with
            numStk := []
            halfStk := rep ((m1 + 1) / 2 + 0)
            bitStk := (if (m1 + 1) % 2 = 0 then Glyph.zero else Glyph.one) :: s.bitStk }
        have hmove := moveHalf_runs b ((m1 + 1) / 2) 0 sMid (by simp [sMid]) (by simp [sMid, rep])
        let sNext : Stacks :=
          { s with
            numStk := rep ((m1 + 1) / 2 + 0)
            halfStk := []
            bitStk := (if (m1 + 1) % 2 = 0 then Glyph.zero else Glyph.one) :: s.bitStk }
        have hlt : (m1 + 1) / 2 < m1 + 1 := Nat.div_lt_self (Nat.succ_pos m1) (by decide)
        have hrec := ih ((m1 + 1) / 2) hlt sNext (by simp [sNext]) rfl
        have hba : bitsAux (m1 + 1) s.bitStk =
            bitsAux ((m1 + 1) / 2) ((if (m1 + 1) % 2 = 0 then Glyph.zero else Glyph.one) :: s.bitStk) := by
          conv_lhs => unfold bitsAux
          simp
        rw [hba]
        have h123 : Runs (1 + ((m1 + 1) / 2 + 1) + ((m1 + 1) / 2 + 1))
            (mkCfg (some .bitsCheck) (stY b) s)
            (mkCfg (some .bitsCheck) (stY b) sNext) :=
          ((Runs.one hstep0).trans hhalve).trans hmove
        exact (RunsLe.of_runs (le_refl _) h123 |>.trans hrec).mono (by omega)

private lemma bits_eq_bitsAux (m : ℕ) : bits m = bitsAux m [] := by
  unfold bits
  split_ifs with h
  · subst h; unfold bitsAux; simp
  · rfl

private lemma bitsAux_length_le (m : ℕ) (acc : List Glyph) :
    (bitsAux m acc).length ≤ m + acc.length := by
  induction m using Nat.strong_induction_on generalizing acc with
  | _ m ih =>
      by_cases h : m = 0
      · subst h; unfold bitsAux; simp
      · conv_lhs => unfold bitsAux
        simp only [h, ↓reduceDIte]
        have hlt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
        have hrec := ih (m / 2) hlt ((if m % 2 = 0 then Glyph.zero else Glyph.one) :: acc)
        simp only [List.length_cons] at hrec
        omega

private lemma bits_length_le (m : ℕ) : (bits m).length ≤ m := by
  rw [bits_eq_bitsAux]
  simpa using bitsAux_length_le m []

private lemma flushBitsX_runs (bs : List Glyph) (s : Stacks) (hb : s.bitStk = bs) :
    Runs (bs.length + 1)
      (mkCfg (some .flushBits) (stY false) s)
      (mkCfg (some .coordSub) (stY true)
        { s with bitStk := [], outRev := .coordSep :: (bs.reverse ++ s.outRev) }) := by
  induction bs generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append]
      apply Runs.one
      cases s; dsimp only at hb; subst hb
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons c cs ih =>
      have hstep : M.step (mkCfg (some .flushBits) (stY false) s) =
          some (mkCfg (some .flushBits) (stY false)
            { s with bitStk := cs, outRev := c :: s.outRev }) := by
        cases s; dsimp only at hb; subst hb
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with bitStk := cs, outRev := c :: s.outRev } rfl)
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : 1 + (cs.length + 1) = cs.length + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma flushBitsY_runs (bs : List Glyph) (s : Stacks) (hb : s.bitStk = bs) :
    Runs (bs.length + 1)
      (mkCfg (some .flushBits) (stY true) s)
      (mkCfg (some .incCoord) st0
        { s with bitStk := [], outRev := bs.reverse ++ s.outRev }) := by
  induction bs generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append]
      apply Runs.one
      cases s; dsimp only at hb; subst hb
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons c cs ih =>
      have hstep : M.step (mkCfg (some .flushBits) (stY true) s) =
          some (mkCfg (some .flushBits) (stY true)
            { s with bitStk := cs, outRev := c :: s.outRev }) := by
        cases s; dsimp only at hb; subst hb
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with bitStk := cs, outRev := c :: s.outRev } rfl)
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : 1 + (cs.length + 1) = cs.length + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma natOfInt_sub_le (a n : ℕ) : natOfInt ((a : ℤ) - (n : ℤ)) ≤ 2 * (a + n) := by
  by_cases h : n ≤ a
  · rw [natOfInt_sub_ge h]; omega
  · rw [natOfInt_sub_lt (by omega)]; omega

private lemma emitSquare_runs (x y n : ℕ) (s : Stacks)
    (hx : s.xStk = rep x) (hy : s.yStk = rep y) (hn : s.nStk = rep n)
    (hA : s.aTmp = []) (hN : s.sTmp = []) (hm : s.numStk = [])
    (hh : s.halfStk = []) (hb : s.bitStk = []) :
    RunsLe (17 * (x + y + 2 * n) + 20)
      (mkCfg (some .coordSub) st0 s)
      (mkCfg (some .incCoord) st0
        { s with outRev := (encodeSquare (cell n x y)).reverse ++ s.outRev }) := by
  let mx := natOfInt ((x : ℤ) - (n : ℤ))
  let my := natOfInt ((y : ℤ) - (n : ℤ))
  have hmx : mx ≤ 2 * (x + n) := natOfInt_sub_le x n
  have hmy : my ≤ 2 * (y + n) := natOfInt_sub_le y n
  -- X coordinate
  have hsubX := coordSubX_runs x n 0 0 s hx hn (by simpa [rep] using hA) (by simpa [rep] using hN) hm
  let sX1 : Stacks :=
    { s with xStk := [], nStk := [], aTmp := rep (x + 0), sTmp := rep (n + 0), numStk := rep mx }
  let sX2 : Stacks :=
    { s with xStk := rep x, nStk := [], aTmp := [], sTmp := rep n, numStk := rep mx }
  let sX3 : Stacks :=
    { s with xStk := rep x, nStk := rep n, aTmp := [], sTmp := [], numStk := rep mx }
  let sX4 : Stacks :=
    { s with
      xStk := rep x
      nStk := rep n
      aTmp := []
      sTmp := []
      numStk := []
      halfStk := []
      bitStk := bits mx }
  have hrestAX := coordRestoreAX_runs x 0 sX1 (by simp [sX1]) (by simp [sX1, rep])
  have hrestNX := coordRestoreN_runs false n 0 sX2 rfl (by simp [sX2, rep])
  have hbitsX := bitsCheck_runs false mx sX3 rfl hh
  have hflushX := flushBitsX_runs (bits mx) sX4 rfl
  have hXeq1 : ({ sX1 with aTmp := [], xStk := rep (x + 0) } : Stacks) = sX2 := by simp [sX1, sX2]
  have hXeq2 : ({ sX2 with sTmp := [], nStk := rep (n + 0) } : Stacks) = sX3 := by simp [sX2, sX3]
  have hXeq3 : ({ sX3 with numStk := [], halfStk := [], bitStk := bitsAux mx sX3.bitStk } : Stacks) = sX4 := by
    simp only [sX3, sX4]
    rw [hb, ← bits_eq_bitsAux]
  rw [hXeq1] at hrestAX
  rw [hXeq2] at hrestNX
  rw [hXeq3] at hbitsX
  let sMid : Stacks := { s with outRev := .coordSep :: ((bits mx).reverse ++ s.outRev) }
  have hMidEq : ({ sX4 with bitStk := [], outRev := .coordSep :: ((bits mx).reverse ++ sX4.outRev) } : Stacks) = sMid := by
    cases s; simp_all [sX4, sMid]
  rw [hMidEq] at hflushX
  have hX : RunsLe (2 * x + 2 * n + 7 * mx + 7)
      (mkCfg (some .coordSub) st0 s)
      (mkCfg (some .coordSub) (stY true) sMid) := by
    have hbl := bits_length_le mx
    exact (((hsubX.trans (RunsLe.of_runs (le_refl _) hrestAX))
      |>.trans (RunsLe.of_runs (le_refl _) hrestNX))
      |>.trans hbitsX
      |>.trans (RunsLe.of_runs (le_refl _) hflushX)).mono (by omega)
  -- Y coordinate
  have hsubY := coordSubY_runs y n 0 0 sMid hy hn (by simpa [rep] using hA) (by simpa [rep] using hN) hm
  let sY1 : Stacks :=
    { sMid with yStk := [], nStk := [], aTmp := rep (y + 0), sTmp := rep (n + 0), numStk := rep my }
  let sY2 : Stacks :=
    { sMid with yStk := rep y, nStk := [], aTmp := [], sTmp := rep n, numStk := rep my }
  let sY3 : Stacks :=
    { sMid with yStk := rep y, nStk := rep n, aTmp := [], sTmp := [], numStk := rep my }
  let sY4 : Stacks :=
    { sMid with
      yStk := rep y
      nStk := rep n
      aTmp := []
      sTmp := []
      numStk := []
      halfStk := []
      bitStk := bits my }
  have hrestAY := coordRestoreAY_runs y 0 sY1 (by simp [sY1]) (by simp [sY1, rep])
  have hrestNY := coordRestoreN_runs true n 0 sY2 rfl (by simp [sY2, rep])
  have hbitsY := bitsCheck_runs true my sY3 rfl hh
  have hflushY := flushBitsY_runs (bits my) sY4 rfl
  have hYeq1 : ({ sY1 with aTmp := [], yStk := rep (y + 0) } : Stacks) = sY2 := by simp [sY1, sY2]
  have hYeq2 : ({ sY2 with sTmp := [], nStk := rep (n + 0) } : Stacks) = sY3 := by simp [sY2, sY3]
  have hYeq3 : ({ sY3 with numStk := [], halfStk := [], bitStk := bitsAux my sY3.bitStk } : Stacks) = sY4 := by
    simp only [sY3, sY4, sMid]
    rw [hb, ← bits_eq_bitsAux]
  rw [hYeq1] at hrestAY
  rw [hYeq2] at hrestNY
  rw [hYeq3] at hbitsY
  have hEndEq : ({ sY4 with bitStk := [], outRev := (bits my).reverse ++ sY4.outRev } : Stacks) =
      { s with outRev := (encodeSquare (cell n x y)).reverse ++ s.outRev } := by
    have hout : (bits my).reverse ++ sMid.outRev =
        (encodeSquare (cell n x y)).reverse ++ s.outRev := by
      simp [sMid, encodeSquare, cell, mx, my, List.append_assoc]
    cases s; simp_all [sY4, sMid]
  rw [hEndEq] at hflushY
  have hY : RunsLe (2 * y + 2 * n + 7 * my + 7)
      (mkCfg (some .coordSub) (stY true) sMid)
      (mkCfg (some .incCoord) st0
        { s with outRev := (encodeSquare (cell n x y)).reverse ++ s.outRev }) := by
    have hbl := bits_length_le my
    exact (((hsubY.trans (RunsLe.of_runs (le_refl _) hrestAY))
      |>.trans (RunsLe.of_runs (le_refl _) hrestNY))
      |>.trans hbitsY
      |>.trans (RunsLe.of_runs (le_refl _) hflushY)).mono (by omega)
  exact (hX.trans hY).mono (by omega)

-- incCoord + wrapX
private lemma wrapX_runs (a b : ℕ) (s : Stacks)
    (hx : s.xStk = rep a) (hs : s.sStk = rep b) :
    Runs (a + 1)
      (mkCfg (some .wrapX) st0 s)
      (mkCfg (some .mainLoop) st0 { s with xStk := [], sStk := rep (a + b) }) := by
  induction a generalizing b s with
  | zero =>
      simp only [Nat.zero_add]
      apply Runs.one
      cases s; dsimp only at hx hs; subst hx; subst hs
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .wrapX) st0 s) =
          some (mkCfg (some .wrapX) st0 { s with xStk := rep a, sStk := rep (b + 1) }) := by
        cases s; dsimp only at hx hs; subst hx; subst hs
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans
        (ih (b + 1) { s with xStk := rep a, sStk := rep (b + 1) } rfl rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      have h2 : a + (b + 1) = a + 1 + b := by omega
      rw [← h1, ← h2]; exact hcomb

private lemma incCoord_runs (sideVal idx : ℕ) (hspos : 0 < sideVal) (s : Stacks)
    (hx : s.xStk = rep (idx % sideVal))
    (hs : s.sStk = rep (sideVal - idx % sideVal))
    (hy : s.yStk = rep (idx / sideVal)) :
    RunsLe (sideVal + 2)
      (mkCfg (some .incCoord) st0 s)
      (mkCfg (some .mainLoop) st0
        { s with
          xStk := rep ((idx + 1) % sideVal)
          sStk := rep (sideVal - (idx + 1) % sideVal)
          yStk := rep ((idx + 1) / sideVal) }) := by
  have hmodlt : idx % sideVal < sideVal := Nat.mod_lt idx hspos
  by_cases hwrap : idx % sideVal + 1 = sideVal
  · have hrem : sideVal - idx % sideVal = 1 := by omega
    rw [hrem] at hs
    let s1 : Stacks := { s with sStk := [], xStk := rep sideVal, yStk := rep (idx / sideVal + 1) }
    have hstep : M.step (mkCfg (some .incCoord) st0 s) =
        some (mkCfg (some .wrapX) st0 s1) := by
      dsimp only [s1]
      have hxe : rep sideVal = rep (idx % sideVal + 1) := congrArg rep hwrap.symm
      rw [hxe]
      cases s; dsimp only at hx hs hy; subst hx; subst hs; subst hy
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
    have hcomb := (Runs.one hstep).trans (wrapX_runs sideVal 0 s1 rfl rfl)
    have hdivmod : idx = sideVal * (idx / sideVal) + idx % sideVal := (Nat.div_add_mod idx sideVal).symm
    have hnext : idx + 1 = sideVal * (idx / sideVal + 1) + 0 := by nlinarith
    have hmod' : (idx + 1) % sideVal = 0 := by
      rw [hnext, Nat.add_zero, Nat.mul_mod_right]
    have hdiv' : (idx + 1) / sideVal = idx / sideVal + 1 := by
      rw [hnext, Nat.add_zero, Nat.mul_div_cancel_left _ hspos]
    rw [hmod', hdiv']
    simp only [s1, Nat.sub_zero, Nat.add_zero] at hcomb ⊢
    exact RunsLe.of_runs (by omega) hcomb
  · have hlt2 : idx % sideVal + 1 < sideVal := by omega
    have hrem : sideVal - idx % sideVal = (sideVal - (idx % sideVal + 1) - 1) + 1 + 1 := by omega
    have hdivmod : idx = sideVal * (idx / sideVal) + idx % sideVal := (Nat.div_add_mod idx sideVal).symm
    have hnext : idx + 1 = sideVal * (idx / sideVal) + (idx % sideVal + 1) := by omega
    have hmod' : (idx + 1) % sideVal = idx % sideVal + 1 := by
      rw [hnext, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    have hdiv' : (idx + 1) / sideVal = idx / sideVal := by
      rw [hnext, Nat.mul_add_div hspos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    refine RunsLe.of_runs (by omega) (Runs.one ?_)
    rw [hmod', hdiv']
    have hrem1 : sideVal - (idx % sideVal + 1) = (sideVal - (idx % sideVal + 1) - 1) + 1 := by omega
    rw [hrem] at hs
    rw [hrem1]
    cases s; dsimp only at hx hs hy; subst hx; subst hs; subst hy
    exact mkCfg_some_eq (fun k => by cases k <;> rfl)

-- Stage 6 main loop
private def eatenFrom (sideVal n : ℕ) (gs : List Glyph) (idx : ℕ) : List Glyph :=
  ((gs.zipIdx idx).filter (fun p => isOne p.1)).flatMap
    (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % sideVal) (p.2 / sideVal)))

private lemma eatenFrom_nil (sideVal n idx : ℕ) : eatenFrom sideVal n [] idx = [] := rfl

private lemma eatenFrom_cons_one (sideVal n idx : ℕ) (gs : List Glyph) :
    eatenFrom sideVal n (.one :: gs) idx =
      (Glyph.wordSep :: encodeSquare (cell n (idx % sideVal) (idx / sideVal))) ++
        eatenFrom sideVal n gs (idx + 1) := by
  simp [eatenFrom, List.zipIdx_cons, isOne]

private lemma eatenFrom_cons_ne (sideVal n idx : ℕ) (g : Glyph) (hg : g ≠ .one) (gs : List Glyph) :
    eatenFrom sideVal n (g :: gs) idx = eatenFrom sideVal n gs (idx + 1) := by
  cases g <;> simp_all [eatenFrom, List.zipIdx_cons, isOne]

private lemma mainLoop_runs (W sideVal n : ℕ) (hspos : 0 < sideVal)
    (hsW : sideVal ≤ W) (hnW : n ≤ W)
    (gs : List Glyph) (idx : ℕ) (hidx : idx + gs.length ≤ W) (s : Stacks)
    (hg : s.gridFwd = gs)
    (hx : s.xStk = rep (idx % sideVal))
    (hs : s.sStk = rep (sideVal - idx % sideVal))
    (hy : s.yStk = rep (idx / sideVal))
    (hn : s.nStk = rep n)
    (hA : s.aTmp = []) (hN : s.sTmp = []) (hm : s.numStk = [])
    (hh : s.halfStk = []) (hb : s.bitStk = []) :
    RunsLe (gs.length * (69 * W + 23) + 1)
      (mkCfg (some .mainLoop) st0 s)
      (mkCfg (some .drainS) st0
        { s with
          gridFwd := []
          xStk := rep ((idx + gs.length) % sideVal)
          sStk := rep (sideVal - (idx + gs.length) % sideVal)
          yStk := rep ((idx + gs.length) / sideVal)
          outRev := (eatenFrom sideVal n gs idx).reverse ++ s.outRev }) := by
  induction gs generalizing idx s with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, eatenFrom_nil,
        List.reverse_nil, List.nil_append]
      refine RunsLe.of_runs (le_refl 1) (Runs.one ?_)
      cases s; dsimp only at hg hx hs hy; subst hg; subst hx; subst hs; subst hy
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons g gs ih =>
      simp only [List.length_cons] at hidx ⊢
      have hidxW : idx ≤ W := by omega
      have hxW : idx % sideVal ≤ W := le_trans (Nat.le_of_lt (Nat.mod_lt idx hspos)) hsW
      have hyW : idx / sideVal ≤ W := le_trans (Nat.div_le_self idx sideVal) hidxW
      cases g with
      | one =>
          let s1 : Stacks := { s with gridFwd := gs, outRev := .wordSep :: s.outRev }
          have hstep0 : M.step (mkCfg (some .mainLoop) st0 s) =
              some (mkCfg (some .coordSub) st0 s1) := by
            cases s; dsimp only at hg; subst hg
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hemit := emitSquare_runs (idx % sideVal) (idx / sideVal) n s1 hx hy hn hA hN hm hh hb
          let s2 : Stacks :=
            { s with
              gridFwd := gs
              outRev := (encodeSquare (cell n (idx % sideVal) (idx / sideVal))).reverse ++
                (.wordSep :: s.outRev) }
          have hinc := incCoord_runs sideVal idx hspos s2 hx hs hy
          let s3 : Stacks :=
            { s with
              gridFwd := gs
              xStk := rep ((idx + 1) % sideVal)
              sStk := rep (sideVal - (idx + 1) % sideVal)
              yStk := rep ((idx + 1) / sideVal)
              outRev := (encodeSquare (cell n (idx % sideVal) (idx / sideVal))).reverse ++
                (.wordSep :: s.outRev) }
          have hrec := ih (idx + 1) (by omega) s3 rfl rfl rfl rfl hn hA hN hm hh hb
          have hcomb := ((RunsLe.of_step hstep0 |>.trans hemit).trans hinc).trans hrec
          have hidx' : idx + 1 + gs.length = idx + (gs.length + 1) := by omega
          have hout' : (eatenFrom sideVal n gs (idx + 1)).reverse ++
              ((encodeSquare (cell n (idx % sideVal) (idx / sideVal))).reverse ++
                (.wordSep :: s.outRev)) =
              (eatenFrom sideVal n (.one :: gs) idx).reverse ++ s.outRev := by
            rw [eatenFrom_cons_one]
            simp [List.append_assoc]
          dsimp only [s3] at hcomb
          rw [hidx', hout'] at hcomb
          have hbound : 1 + (17 * (idx % sideVal + idx / sideVal + 2 * n) + 20) +
              (sideVal + 2) + (gs.length * (69 * W + 23) + 1) ≤
              (gs.length + 1) * (69 * W + 23) + 1 := by nlinarith
          exact hcomb.mono hbound
      | zero | coordSep | wordSep =>
          let s1 : Stacks := { s with gridFwd := gs }
          have hstep0 : M.step (mkCfg (some .mainLoop) st0 s) =
              some (mkCfg (some .incCoord) st0 s1) := by
            cases s; dsimp only at hg; subst hg
            exact mkCfg_some_eq (fun k => by cases k <;> rfl)
          have hinc := incCoord_runs sideVal idx hspos s1 hx hs hy
          let s2 : Stacks :=
            { s with
              gridFwd := gs
              xStk := rep ((idx + 1) % sideVal)
              sStk := rep (sideVal - (idx + 1) % sideVal)
              yStk := rep ((idx + 1) / sideVal) }
          have hrec := ih (idx + 1) (by omega) s2 rfl rfl rfl rfl hn hA hN hm hh hb
          have hcomb := ((RunsLe.of_step hstep0).trans hinc).trans hrec
          have hidx' : idx + 1 + gs.length = idx + (gs.length + 1) := by omega
          dsimp only [s2] at hcomb
          rw [hidx'] at hcomb
          rw [eatenFrom_cons_ne sideVal n idx _ (by decide) gs]
          have hbound : 1 + (sideVal + 2) + (gs.length * (69 * W + 23) + 1) ≤
              (gs.length + 1) * (69 * W + 23) + 1 := by nlinarith
          exact hcomb.mono hbound

-- Stage 7: drainS, drainX, drainY, drainN, revOut
private lemma drainS_runs (a : ℕ) (s : Stacks) (hs : s.sStk = rep a) :
    Runs (a + 1) (mkCfg (some .drainS) st0 s) (mkCfg (some .drainX) st0 { s with sStk := [] }) := by
  induction a generalizing s with
  | zero =>
      apply Runs.one
      cases s; dsimp only at hs; subst hs
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .drainS) st0 s) =
          some (mkCfg (some .drainS) st0 { s with sStk := rep a }) := by
        cases s; dsimp only at hs; subst hs
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with sStk := rep a } rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma drainX_runs (a : ℕ) (s : Stacks) (hx : s.xStk = rep a) :
    Runs (a + 1) (mkCfg (some .drainX) st0 s) (mkCfg (some .drainY) st0 { s with xStk := [] }) := by
  induction a generalizing s with
  | zero =>
      apply Runs.one
      cases s; dsimp only at hx; subst hx
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .drainX) st0 s) =
          some (mkCfg (some .drainX) st0 { s with xStk := rep a }) := by
        cases s; dsimp only at hx; subst hx
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with xStk := rep a } rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma drainY_runs (a : ℕ) (s : Stacks) (hy : s.yStk = rep a) :
    Runs (a + 1) (mkCfg (some .drainY) st0 s) (mkCfg (some .drainN) st0 { s with yStk := [] }) := by
  induction a generalizing s with
  | zero =>
      apply Runs.one
      cases s; dsimp only at hy; subst hy
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .drainY) st0 s) =
          some (mkCfg (some .drainY) st0 { s with yStk := rep a }) := by
        cases s; dsimp only at hy; subst hy
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with yStk := rep a } rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma drainN_runs (a : ℕ) (s : Stacks) (hn : s.nStk = rep a) :
    Runs (a + 1) (mkCfg (some .drainN) st0 s) (mkCfg (some .revOut) st0 { s with nStk := [] }) := by
  induction a generalizing s with
  | zero =>
      apply Runs.one
      cases s; dsimp only at hn; subst hn
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | succ a ih =>
      have hstep : M.step (mkCfg (some .drainN) st0 s) =
          some (mkCfg (some .drainN) st0 { s with nStk := rep a }) := by
        cases s; dsimp only at hn; subst hn
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with nStk := rep a } rfl)
      have h1 : 1 + (a + 1) = a + 1 + 1 := by omega
      rw [← h1]; exact hcomb

private lemma revOut_runs (xs : List Glyph) (s : Stacks) (ho : s.outRev = xs) :
    Runs (xs.length + 1)
      (mkCfg (some .revOut) st0 s)
      (mkCfg none st0 { s with outRev := [], out := xs.reverse ++ s.out }) := by
  induction xs generalizing s with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append]
      apply Runs.one
      cases s; dsimp only at ho; subst ho
      exact mkCfg_some_eq (fun k => by cases k <;> rfl)
  | cons x xs ih =>
      have hstep : M.step (mkCfg (some .revOut) st0 s) =
          some (mkCfg (some .revOut) st0 { s with outRev := xs, out := x :: s.out }) := by
        cases s; dsimp only at ho; subst ho
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have hcomb := (Runs.one hstep).trans (ih { s with outRev := xs, out := x :: s.out } rfl)
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : 1 + (xs.length + 1) = xs.length + 1 + 1 := by omega
      rw [← h1]; exact hcomb

-- Length bound on eatenFrom
private lemma eatenFrom_length_le (W sideVal n : ℕ) (hspos : 0 < sideVal)
    (hsW : sideVal ≤ W) (hnW : n ≤ W)
    (gs : List Glyph) (idx : ℕ) (hidx : idx + gs.length ≤ W) :
    (eatenFrom sideVal n gs idx).length ≤ gs.length * (8 * W + 2) := by
  induction gs generalizing idx with
  | nil => simp [eatenFrom_nil]
  | cons g gs ih =>
      simp only [List.length_cons] at hidx ⊢
      have hrec := ih (idx + 1) (by omega)
      cases g with
      | one =>
          rw [eatenFrom_cons_one, List.length_append, List.length_cons]
          have hsq : (encodeSquare (cell n (idx % sideVal) (idx / sideVal))).length ≤ 8 * W + 1 := by
            simp only [encodeSquare, cell, List.length_append, List.length_singleton]
            have h1 := bits_length_le (natOfInt (((idx % sideVal : ℕ) : ℤ) - (n : ℤ)))
            have h2 := bits_length_le (natOfInt (((idx / sideVal : ℕ) : ℤ) - (n : ℤ)))
            have h3 := natOfInt_sub_le (idx % sideVal) n
            have h4 := natOfInt_sub_le (idx / sideVal) n
            have hxW : idx % sideVal ≤ W := le_trans (Nat.le_of_lt (Nat.mod_lt idx hspos)) hsW
            have hyW : idx / sideVal ≤ W := le_trans (Nat.div_le_self idx sideVal) (by omega)
            omega
          nlinarith
      | zero | coordSep | wordSep =>
          rw [eatenFrom_cons_ne sideVal n idx _ (by decide) gs]
          nlinarith

private lemma initList_eq (w : List Glyph) :
    initList M w = mkCfg (some .splitGrid) st0 { inp := w } := by
  simp only [initList, M, mkCfg, st0]
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_eq (out : List Glyph) :
    haltList M out = mkCfg none st0 { out := out } := by
  simp only [haltList, M, mkCfg, st0]
  congr 1
  funext k
  cases k <;> rfl

private theorem main_H1 : OMA.R_mo_361935_R1_H2_R1.H1 := by
  let T : Polynomial ℕ := Polynomial.C 80 * Polynomial.X ^ 2 + Polynomial.C 45 * Polynomial.X + Polynomial.C 25
  let eIn : M.Γ M.k₀ ≃ Glyph := Equiv.refl Glyph
  let eOut : M.Γ M.k₁ ≃ Glyph := Equiv.refl Glyph
  refine ⟨⟨⟨M, eIn, eOut⟩, T, ?_⟩⟩
  intro w
  let grid := w.takeWhile isNotWordSep
  let angelEnc := (w.dropWhile isNotWordSep).drop 1
  let s := Nat.sqrt grid.length
  let n := s / 2
  let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
    (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
  let out := grid ++ Glyph.wordSep :: (angelEnc ++ eatenWords)
  let W := w.length
  have hgridW : grid.length ≤ W := by
    have htw : ∀ l : List Glyph, (l.takeWhile isNotWordSep).length ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.takeWhile_cons, List.length_cons]
          split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    exact htw w
  have hangelW : angelEnc.length ≤ W := by
    have h1 : angelEnc.length ≤ (w.dropWhile isNotWordSep).length := by simp [angelEnc]
    have h2 : (w.dropWhile isNotWordSep).length ≤ W := List.length_dropWhile_le isNotWordSep w
    omega
  have hsW : s ≤ W := le_trans (Nat.sqrt_le_self grid.length) hgridW
  have hnW : n ≤ W := le_trans (Nat.div_le_self s 2) hsW
  -- Stage 1
  have h1 := splitGrid_runs w ({ inp := w } : Stacks) 0 rfl rfl
  simp only [List.append_nil, Nat.zero_add] at h1
  -- Stage 2
  have h2a := pushSep_step { inp := angelEnc, outRev := grid.reverse, gridRev := grid.reverse, rem := rep grid.length }
  have h2b := copyAngel_runs angelEnc
    { inp := angelEnc, outRev := .wordSep :: grid.reverse, gridRev := grid.reverse, rem := rep grid.length } rfl
  -- Stage 3
  have h3 := revGrid_runs grid.reverse
    { outRev := angelEnc.reverse ++ .wordSep :: grid.reverse, gridRev := grid.reverse, rem := rep grid.length } rfl
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
  -- Stage 4
  have h4 := sqrtOuter_runs grid.length 0
    { outRev := angelEnc.reverse ++ .wordSep :: grid.reverse, gridFwd := grid, rem := rep grid.length }
    rfl rfl rfl
  simp only [Nat.mul_zero, Nat.zero_add] at h4
  -- Stage 5
  have h5a := div2_runs s 0 0
    { outRev := angelEnc.reverse ++ .wordSep :: grid.reverse, gridFwd := grid, sStk := rep s }
    rfl rfl rfl
  simp only [Nat.add_zero] at h5a
  have h5b := restoreS_runs s 0
    { outRev := angelEnc.reverse ++ .wordSep :: grid.reverse, gridFwd := grid, sTmp := rep s, nStk := rep n }
    rfl rfl
  simp only [Nat.add_zero] at h5b
  -- Combine Stages 1-5
  let sAfter5 : Stacks :=
    { outRev := angelEnc.reverse ++ .wordSep :: grid.reverse
      gridFwd := grid
      sStk := rep s
      nStk := rep n }
  have h15 : RunsLe (11 * W + 10) (initList M w) (mkCfg (some .mainLoop) st0 sAfter5) := by
    rw [initList_eq]
    have h13 := (((Runs.trans h1 (Runs.one h2a)).trans h2b).trans h3)
    have h5 := h5a.trans h5b
    have htwW : (w.takeWhile isNotWordSep).length ≤ W := hgridW
    have hsqW : grid.length.sqrt ≤ W := hsW
    exact ((RunsLe.of_runs (le_refl _) h13).trans h4 |>.trans (RunsLe.of_runs (le_refl _) h5)).mono (by omega)
  -- Stage 6 + Stage 7
  have h67 : RunsLe (77 * W * W + 34 * W + 15)
      (mkCfg (some .mainLoop) st0 sAfter5) (haltList M out) := by
    by_cases hgl : grid.length = 0
    · have hgnil : grid = [] := List.eq_nil_of_length_eq_zero hgl
      have hs0 : s = 0 := by simp [s, hgl]
      have hn0 : n = 0 := by simp [n, hs0]
      have he0 : eatenWords = [] := by simp [eatenWords, hgnil]
      have hstep6 : M.step (mkCfg (some .mainLoop) st0 sAfter5) =
          some (mkCfg (some .drainS) st0 sAfter5) := by
        dsimp only [sAfter5]
        rw [hgnil]
        exact mkCfg_some_eq (fun k => by cases k <;> rfl)
      have h7a := drainS_runs 0 sAfter5 (by simp [sAfter5, hs0, rep])
      have h7b := drainX_runs 0 { sAfter5 with sStk := [] } rfl
      have h7c := drainY_runs 0 { sAfter5 with sStk := [], xStk := [] } rfl
      have h7d := drainN_runs 0 { sAfter5 with sStk := [], xStk := [], yStk := [] }
        (by simp [sAfter5, hn0, rep])
      have h7e := revOut_runs (angelEnc.reverse ++ .wordSep :: grid.reverse)
        { sAfter5 with sStk := [], xStk := [], yStk := [], nStk := [] } rfl
      let sEnd0 : Stacks :=
        { sAfter5 with
          sStk := []
          xStk := []
          yStk := []
          nStk := []
          outRev := []
          out := (angelEnc.reverse ++ .wordSep :: grid.reverse).reverse ++ [] }
      have hfin : mkCfg none st0 sEnd0 = haltList M out := by
        rw [haltList_eq]
        congr 1
        have houtEq : (angelEnc.reverse ++ .wordSep :: grid.reverse).reverse ++ [] = out := by
          simp [out, he0, hgnil]
        dsimp only [sEnd0, sAfter5]
        rw [houtEq, hgnil]
      change Runs _ _ (mkCfg none st0 sEnd0) at h7e
      rw [hfin] at h7e
      have hall := ((((Runs.one hstep6).trans h7a).trans h7b).trans h7c).trans h7d |>.trans h7e
      refine RunsLe.of_runs ?_ hall
      simp only [List.length_append, List.length_reverse, List.length_cons, hgl]
      nlinarith
    · have hspos : 0 < s := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hgl)
      have h6 := mainLoop_runs W s n hspos hsW hnW grid 0 (by omega) sAfter5
        rfl (by simp [sAfter5, rep]) (by simp [sAfter5, rep]) (by simp [sAfter5, rep])
        rfl rfl rfl rfl rfl rfl
      simp only [Nat.zero_add] at h6
      have heeq : eatenFrom s n grid 0 = eatenWords := rfl
      rw [heeq] at h6
      let sAfter6 : Stacks :=
        { sAfter5 with
          gridFwd := []
          xStk := rep (grid.length % s)
          sStk := rep (s - grid.length % s)
          yStk := rep (grid.length / s)
          outRev := eatenWords.reverse ++ (angelEnc.reverse ++ .wordSep :: grid.reverse) }
      have h7a := drainS_runs (s - grid.length % s) sAfter6 rfl
      have h7b := drainX_runs (grid.length % s) { sAfter6 with sStk := [] } rfl
      have h7c := drainY_runs (grid.length / s) { sAfter6 with sStk := [], xStk := [] } rfl
      have h7d := drainN_runs n { sAfter6 with sStk := [], xStk := [], yStk := [] } rfl
      have h7e := revOut_runs (eatenWords.reverse ++ (angelEnc.reverse ++ .wordSep :: grid.reverse))
        { sAfter6 with sStk := [], xStk := [], yStk := [], nStk := [] } rfl
      let sEnd1 : Stacks :=
        { sAfter6 with
          sStk := []
          xStk := []
          yStk := []
          nStk := []
          outRev := []
          out := (eatenWords.reverse ++ (angelEnc.reverse ++ .wordSep :: grid.reverse)).reverse ++ [] }
      have hfin : mkCfg none st0 sEnd1 = haltList M out := by
        rw [haltList_eq]
        congr 1
        have houtEq : (eatenWords.reverse ++ (angelEnc.reverse ++ .wordSep :: grid.reverse)).reverse ++ [] = out := by
          simp [out, List.append_assoc]
        dsimp only [sEnd1, sAfter6, sAfter5]
        rw [houtEq]
      change Runs _ _ (mkCfg none st0 sEnd1) at h7e
      rw [hfin] at h7e
      have h7 := (((h7a.trans h7b).trans h7c).trans h7d).trans h7e
      have helen : eatenWords.length ≤ grid.length * (8 * W + 2) := by
        simpa [heeq] using eatenFrom_length_le W s n hspos hsW hnW grid 0 (by omega)
      have hyend : grid.length / s ≤ W := le_trans (Nat.div_le_self grid.length s) hgridW
      have hmodlt : grid.length % s ≤ s := Nat.le_of_lt (Nat.mod_lt grid.length hspos)
      have hsub : s - grid.length % s + 1 + (grid.length % s + 1) = s + 2 := by omega
      have hmul1 : grid.length * (69 * W + 23) ≤ W * (69 * W + 23) := Nat.mul_le_mul_right _ hgridW
      have hmul2 : grid.length * (8 * W + 2) ≤ W * (8 * W + 2) := Nat.mul_le_mul_right _ hgridW
      refine (h6.trans (RunsLe.of_runs (le_refl _) h7)).mono ?_
      simp only [List.length_append, List.length_reverse, List.length_cons]
      nlinarith
  have htotal : RunsLe (T.eval W) (initList M w) (haltList M out) := by
    have heval : T.eval W = 80 * W * W + 45 * W + 25 := by
      simp [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [heval]
    exact (h15.trans h67).mono (by nlinarith)
  let steps : ℕ := Classical.choose htotal
  have hspec : steps ≤ T.eval W ∧ Runs steps (initList M w) (haltList M out) :=
    Classical.choose_spec htotal
  have hle : steps ≤ T.eval W := hspec.1
  have hrun : Runs steps (initList M w) (haltList M out) := hspec.2
  have h_map_refl : ∀ l : List Glyph, List.map (Equiv.refl Glyph).invFun l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  have h_in : List.map eIn.invFun w = (w : List (M.Γ M.k₀)) := h_map_refl w
  have h_out :
      List.map eOut.invFun
        (let isNotWordSep' : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
         let isOne' : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
         let grid' := w.takeWhile isNotWordSep'
         let angelEnc' := (w.dropWhile isNotWordSep').drop 1
         let s' := Nat.sqrt grid'.length
         let n' := s' / 2
         let eatenWords' := (grid'.zipIdx.filter (fun p => isOne' p.1)).flatMap
           (fun p => Glyph.wordSep :: encodeSquare (cell n' (p.2 % s') (p.2 / s')))
         grid' ++ Glyph.wordSep :: (angelEnc' ++ eatenWords')) =
      (out : List (M.Γ M.k₁)) := by
    have hm := h_map_refl
      (let isNotWordSep' : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
       let isOne' : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
       let grid' := w.takeWhile isNotWordSep'
       let angelEnc' := (w.dropWhile isNotWordSep').drop 1
       let s' := Nat.sqrt grid'.length
       let n' := s' / 2
       let eatenWords' := (grid'.zipIdx.filter (fun p => isOne' p.1)).flatMap
         (fun p => Glyph.wordSep :: encodeSquare (cell n' (p.2 % s') (p.2 / s')))
       grid' ++ Glyph.wordSep :: (angelEnc' ++ eatenWords'))
    have hnot : (fun g : Glyph => match g with | Glyph.wordSep => false | _ => true) = isNotWordSep := by
      funext g; cases g <;> rfl
    have hone : (fun p : Glyph × ℕ => match p.1 with | Glyph.one => true | _ => false) = fun p => isOne p.1 := by
      funext p; cases p.1 <;> rfl
    refine hm.trans ?_
    dsimp only
    rw [hnot, hone]
  refine ⟨⟨steps, ?_⟩, hle⟩
  have hL : (flip bind M.step)^[steps] (some (initList M (List.map eIn.invFun w))) =
      (flip bind M.step)^[steps] (some (initList M (w : List (M.Γ M.k₀)))) :=
    congrArg (fun l : List (M.Γ M.k₀) => (flip bind M.step)^[steps] (some (initList M l))) h_in
  have hR : (some (haltList M (out : List (M.Γ M.k₁))) : Option M.Cfg) =
      some (haltList M (List.map eOut.invFun
        (let isNotWordSep' : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
         let isOne' : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
         let grid' := w.takeWhile isNotWordSep'
         let angelEnc' := (w.dropWhile isNotWordSep').drop 1
         let s' := Nat.sqrt grid'.length
         let n' := s' / 2
         let eatenWords' := (grid'.zipIdx.filter (fun p => isOne' p.1)).flatMap
           (fun p => Glyph.wordSep :: encodeSquare (cell n' (p.2 % s') (p.2 / s')))
         grid' ++ Glyph.wordSep :: (angelEnc' ++ eatenWords')))) :=
    congrArg (fun l : List (M.Γ M.k₁) => (some (haltList M l) : Option M.Cfg)) h_out.symm
  exact (hL.trans hrun).trans hR

end OMA.P_mo_361935_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_361935_R1_H2_R1.H1 :=
  OMA.P_mo_361935_R1_H2_R1_H1.main_H1
