import OMAReductions.R_mo_361935_R1
import Mathlib

/-!
# Pipeline Decomposition of the Grid-to-List Polynomial-Time Wrapper

Credit: @bigdegenenergy

Factors `OMA.R_mo_361935_R1.H2` into four independent polynomial-time TM2 lemmas on `List Glyph`:
1. `H1`: preprocessing `pre` converts `encodeFin` into `grid ++ wordSep :: (angelEnc ++ eatenWords)`.
2. `H2`: postprocessing `post` decodes the moved angel, tests box exit, and formats `encodeOutcome`.
3. `H3`: composition closure of `TuringInFP` (`g ∘ f`).
4. `H4`: suffix-application closure of `TuringInFP` (`u ↦ pref ++ wordSep :: f suff`), preserving
   the `wordSep`-free prefix `grid` across the call to `f`.
-/

open OMA.S_mo_361935

namespace OMA.R_mo_361935_R1_H2_R1

private lemma takeWhile_append_of_forall {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) :
    (l1 ++ l2).takeWhile p = l1 ++ l2.takeWhile p := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      have ha : p a = true := h1 a (by simp)
      simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte]
      rw [ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))]

private lemma dropWhile_append_of_forall {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) :
    (l1 ++ l2).dropWhile p = l2.dropWhile p := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      have ha : p a = true := h1 a (by simp)
      simp only [List.cons_append, List.dropWhile_cons, ha, ↓reduceIte]
      exact ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))

def H1 : Prop :=
  TuringInFP (fun w : List Glyph =>
    let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
    let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
    let grid := w.takeWhile isNotWordSep
    let angelEnc := (w.dropWhile isNotWordSep).drop 1
    let s := Nat.sqrt grid.length
    let n := s / 2
    let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
      (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
    grid ++ Glyph.wordSep :: (angelEnc ++ eatenWords))

def H2 : Prop :=
  TuringInFP (fun v : List Glyph =>
    let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
    let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
    let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
    let grid := v.takeWhile isNotWordSep
    let rest := (v.dropWhile isNotWordSep).drop 1
    let nextAngelEnc := rest.takeWhile isNotWordSep
    let s := Nat.sqrt grid.length
    let n := s / 2
    let xBits := nextAngelEnc.takeWhile isNotCoordSep
    let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
    let natOfBits : List Glyph → ℕ :=
      List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
    let intOfNat : ℕ → ℤ := fun m =>
      if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
    let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
    if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc)

def H3 : Prop :=
  ∀ f g : List Glyph → List Glyph, TuringInFP f → TuringInFP g → TuringInFP (g ∘ f)

def H4 : Prop :=
  ∀ f : List Glyph → List Glyph, TuringInFP f →
    TuringInFP (fun u : List Glyph =>
      let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
      u.takeWhile isNotWordSep ++ Glyph.wordSep :: f ((u.dropWhile isNotWordSep).drop 1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_361935_R1.H2 := by
  intro hPre hPost hComp hLift f hf
  have h1 : TuringInFP (
      (fun v : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
        let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
        let grid := v.takeWhile isNotWordSep
        let rest := (v.dropWhile isNotWordSep).drop 1
        let nextAngelEnc := rest.takeWhile isNotWordSep
        let s := Nat.sqrt grid.length
        let n := s / 2
        let xBits := nextAngelEnc.takeWhile isNotCoordSep
        let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
        let natOfBits : List Glyph → ℕ :=
          List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
        let intOfNat : ℕ → ℤ := fun m =>
          if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
        let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
        if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc) ∘
      ((fun u : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        u.takeWhile isNotWordSep ++ Glyph.wordSep :: f ((u.dropWhile isNotWordSep).drop 1)) ∘
      (fun w : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
        let grid := w.takeWhile isNotWordSep
        let angelEnc := (w.dropWhile isNotWordSep).drop 1
        let s := Nat.sqrt grid.length
        let n := s / 2
        let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
        grid ++ Glyph.wordSep :: (angelEnc ++ eatenWords)))) :=
    hComp _ _ (hComp _ _ hPre (hLift f hf)) hPost
  have hEq :
      ((fun v : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
        let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
        let grid := v.takeWhile isNotWordSep
        let rest := (v.dropWhile isNotWordSep).drop 1
        let nextAngelEnc := rest.takeWhile isNotWordSep
        let s := Nat.sqrt grid.length
        let n := s / 2
        let xBits := nextAngelEnc.takeWhile isNotCoordSep
        let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
        let natOfBits : List Glyph → ℕ :=
          List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
        let intOfNat : ℕ → ℤ := fun m =>
          if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
        let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
        if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc) ∘
      ((fun u : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        u.takeWhile isNotWordSep ++ Glyph.wordSep :: f ((u.dropWhile isNotWordSep).drop 1)) ∘
      (fun w : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
        let grid := w.takeWhile isNotWordSep
        let angelEnc := (w.dropWhile isNotWordSep).drop 1
        let s := Nat.sqrt grid.length
        let n := s / 2
        let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
        grid ++ Glyph.wordSep :: (angelEnc ++ eatenWords)))) =
      (fun w : List Glyph =>
        let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
        let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
        let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
        let grid := w.takeWhile isNotWordSep
        let angelEnc := (w.dropWhile isNotWordSep).drop 1
        let s := Nat.sqrt grid.length
        let n := s / 2
        let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
        let nextAngelEnc := (f (angelEnc ++ eatenWords)).takeWhile isNotWordSep
        let xBits := nextAngelEnc.takeWhile isNotCoordSep
        let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
        let natOfBits : List Glyph → ℕ :=
          List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
        let intOfNat : ℕ → ℤ := fun m =>
          if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
        let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
        if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc) := by
    funext w
    simp only [Function.comp_apply]
    let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
    have hgrid : ∀ g ∈ w.takeWhile isNotWordSep, isNotWordSep g = true :=
      fun g hg => List.mem_takeWhile_imp hg
    have htw : ∀ rest : List Glyph,
        (w.takeWhile isNotWordSep ++ Glyph.wordSep :: rest).takeWhile isNotWordSep =
          w.takeWhile isNotWordSep := by
      intro rest
      rw [takeWhile_append_of_forall _ _ _ hgrid]
      simp [isNotWordSep]
    have hdw : ∀ rest : List Glyph,
        ((w.takeWhile isNotWordSep ++ Glyph.wordSep :: rest).dropWhile isNotWordSep).drop 1 = rest := by
      intro rest
      rw [dropWhile_append_of_forall _ _ _ hgrid]
      simp [isNotWordSep]
    rw [htw, hdw, htw, hdw]
  rwa [hEq] at h1

end OMA.R_mo_361935_R1_H2_R1
