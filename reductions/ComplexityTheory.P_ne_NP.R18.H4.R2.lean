import OMAReductions.R_ComplexityTheory_P_ne_NP_R18
import Mathlib

-- Credit: @Zauberio

/-!
# Exact Circuit Optimization (`Max-Circuit-Value ∉ FP`) implies `TFΣ₂ ⊄ FP`

This reduction formalizes exact `NP` circuit optimization (`Max-Circuit-Value`, Krentel 1988)
as a total `Σ₂` search problem (`∈ TFΣ₂`), proving totality directly inside `main` via
`Finset.exists_max_image`.

An instance `x : List Bool` encodes a bit-length `n` (in unary) followed by a multi-output
NAND circuit `C : {0,1}^n → {0,1}^n` (gate count `g`, `g` pairs of wire indices, and `n`
output wire indices, all in unary). Interpreting each `n`-bit string as a binary natural
number (`val`), a candidate answer `w ∈ {0,1}^n` is refuted by any `y ∈ {0,1}^n` achieving
strictly larger objective value `val (C w) < val (C y)` (wrong-length candidates are refuted
by the empty challenge).

Because `{0,1}^n` is finite and nonempty, `val ∘ C` attains a global maximum `w* ∈ {0,1}^n`,
which no `y` can refute and which satisfies `|w*| = n ≤ |x| ^ 1 + 1`.

* `H1` (provable): the `Max-Circuit-Value` refutation relation `R (delimit x ++ w, y)` is
  polynomial-time.
* `H2` (open core, `Max-Circuit-Value ∉ FP`): no polynomial-time function finds a global
  maximizer for every NAND circuit `C : {0,1}^n → {0,1}^n`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2

open ComplexityTheory BitstringEncoding

/-- The `Max-Circuit-Value` refutation relation is polynomial-time: parse `delimit x ++ w`,
parse `x` as a NAND circuit `C : {0,1}^n → {0,1}^n`, refute wrong-length `w`, and otherwise
refute `w` iff `y ∈ {0,1}^n` satisfies `val (C w) < val (C y)`. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  let R : List Bool × List Bool → Bool := fun zy =>
    match undelimit zy.1 with
    | none => false
    | some (x, w) =>
      match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
      | none => !w.isEmpty
      | some (n, c) =>
        if n = 0 then !w.isEmpty
        else if w.length = n then decide (zy.2.length = n) && decide (val (eval c w) < val (eval c zy.2))
        else true
  IsPolyTime R

/-- `Max-Circuit-Value ∉ FP`: no polynomial-time function finds a global maximizer of
`val ∘ C` for every NAND circuit `C : {0,1}^n → {0,1}^n`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool,
    match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
    | none => f x ≠ []
    | some (n, c) =>
      if n = 0 then f x ≠ []
      else (f x).length ≠ n ∨ ∃ y : List Bool, y.length = n ∧ val (eval c (f x)) < val (eval c y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R18.H4 := by
  intro hPoly hHard
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs; some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  let val : List Bool → ℕ := List.foldr (fun b acc => b.toNat + 2 * acc) 0
  let R : List Bool × List Bool → Bool := fun zy =>
    match undelimit zy.1 with
    | none => false
    | some (x, w) =>
      match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
      | none => !w.isEmpty
      | some (n, c) =>
        if n = 0 then !w.isEmpty
        else if w.length = n then decide (zy.2.length = n) && decide (val (eval c w) < val (eval c zy.2))
        else true
  have hunary_len : ∀ bs k rest, unary bs = some (k, rest) → k + 1 + rest.length = bs.length := by
    intro bs
    induction bs with
    | nil => intro k rest h; cases h
    | cons b r ih =>
      intro k rest h
      cases b with
      | false =>
        change some (0, r) = some (k, rest) at h
        cases h; simp only [List.length_cons]; omega
      | true =>
        change (unary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) at h
        cases hr : unary r with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h; cases h
          have hk := ih p.1 p.2 hr
          simp only [List.length_cons]; omega
  refine ⟨1, R, hPoly, ?_, ?_⟩
  · -- Totality via `Finset.exists_max_image` on `Fin n → Bool`.
    intro x
    cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c)) with
    | none =>
      refine ⟨[], by simp, fun y _ => ?_⟩
      simp only [R, undelimit_delimit, hparse, List.isEmpty_nil, Bool.not_true]
    | some pair =>
      rcases pair with ⟨n, c⟩
      by_cases hn0 : n = 0
      · refine ⟨[], by simp, fun y _ => ?_⟩
        simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, List.isEmpty_nil, Bool.not_true]
      · have hparse_eq := hparse
        cases hu : unary x with
        | none => rw [hu] at hparse_eq; cases hparse_eq
        | some p1 =>
          rw [hu] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
          cases hc : circ p1.1 p1.2 with
          | none => rw [hc] at hparse_eq; cases hparse_eq
          | some p2 =>
            rw [hc] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hparse_eq
            have hulen := hunary_len x p1.1 p1.2 hu
            let ofL : List Bool → (Fin p1.1 → Bool) := fun l i => l[i.val]?.getD false
            have hto_of : ∀ l : List Bool, l.length = p1.1 → List.ofFn (ofL l) = l := by
              intro l hl
              apply List.ext_getElem (by simp [hl])
              intro i h1 h2
              simp [ofL, List.getElem_ofFn, List.getElem?_eq_getElem h2]
            obtain ⟨u, _, hmax⟩ := Finset.exists_max_image Finset.univ
              (fun u : Fin p1.1 → Bool => val (eval p2.1 (List.ofFn u))) Finset.univ_nonempty
            refine ⟨List.ofFn u, by simp; omega, fun y _ => ?_⟩
            simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, List.length_ofFn]
            by_cases hyl : y.length = p1.1
            · simp only [hyl, decide_true, Bool.true_and, decide_eq_false_iff_not]
              have hge := hmax (ofL y) (Finset.mem_univ _)
              rw [hto_of y hyl] at hge
              omega
            · simp [hyl]
  · -- Hardness reduction from `Max-Circuit-Value ∉ FP` to `TFΣ₂ ⊄ FP`.
    intro f hf
    obtain ⟨x, hx⟩ := hHard f hf
    refine ⟨x, fun ⟨_, hall⟩ => ?_⟩
    cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c)) with
    | none =>
      rw [hparse] at hx
      have h0 := hall [] (by simp)
      simp only [R, undelimit_delimit, hparse, Bool.not_eq_false', List.isEmpty_iff] at h0
      exact hx h0
    | some pair =>
      rcases pair with ⟨n, c⟩
      rw [hparse] at hx
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte] at hx
        have h0 := hall [] (by simp)
        simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, Bool.not_eq_false', List.isEmpty_iff] at h0
        exact hx h0
      · simp only [hn0, ↓reduceIte] at hx
        rcases hx with hlen | ⟨y, hyl, hlt⟩
        · have h0 := hall [] (by simp)
          simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, hlen] at h0
          exact Bool.noConfusion h0
        · have hparse_eq := hparse
          cases hu : unary x with
          | none => rw [hu] at hparse_eq; cases hparse_eq
          | some p1 =>
            rw [hu] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hc : circ p1.1 p1.2 with
            | none => rw [hc] at hparse_eq; cases hparse_eq
            | some p2 =>
              rw [hc] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
              cases hparse_eq
              have hulen := hunary_len x p1.1 p1.2 hu
              have hybd : y.length ≤ (delimit x ++ f x).length ^ 1 + 1 := by
                simp only [pow_one, List.length_append, length_delimit]; omega
              have h0 := hall y hybd
              simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte] at h0
              by_cases hfl : (f x).length = p1.1
              · simp only [hfl, ↓reduceIte, decide_eq_true hyl, Bool.true_and, decide_eq_false_iff_not] at h0
                exact h0 hlt
              · simp only [hfl, ↓reduceIte] at h0
                exact Bool.noConfusion h0

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2
