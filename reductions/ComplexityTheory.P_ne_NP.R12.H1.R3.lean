import OMAReductions.R_ComplexityTheory_P_ne_NP_R12
import Mathlib

-- Credit: @Zauberio

/-!
# PLS (`Local-Opt`) implies `TFNP ⊄ FP`

This reduction formalizes Johnson–Papadimitriou–Yannakakis's canonical `PLS` total search
problem `Local-Opt` (1988) and proves its totality (`PLS ⊆ TFNP`) directly inside `main`.

An instance `x : List Bool` encodes a bit-length `n` (in unary) followed by two multi-output
NAND circuits `C, N : {0,1}^n → {0,1}^n` (cost and neighbor circuits, each encoded as a gate
count `g`, `g` pairs of wire indices, and `n` output wire indices, all in unary). Interpreting
each `n`-bit string as a natural number in binary (`val`), a witness `w ∈ {0,1}^n` is a local
minimum: `val (C w) ≤ val (C (N w))`.

Because `{0,1}^n` is finite and nonempty, `val ∘ C` attains a global minimum `w* ∈ {0,1}^n`,
which satisfies `val (C w*) ≤ val (C (N w*))`. Thus the relation is total with witness length
`≤ |x| ^ 1 + 1`.

* `H1` (provable): the `Local-Opt` NAND-circuit verifier is polynomial-time.
* `H2` (open core, `PLS ⊄ FP`): no polynomial-time function solves `Local-Opt`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3

open ComplexityTheory

/-- The `Local-Opt` (`PLS`) verifier on unary-encoded pairs of NAND circuits is
polynomial-time. -/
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
    | none => xw.2.isEmpty
    | some (n, cC, cN) =>
      if n = 0 then xw.2.isEmpty
      else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
  IsPolyTime R

/-- `PLS ⊄ FP`: no polynomial-time function finds a local minimum for every pair of NAND
circuits. -/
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
    | none => xw.2.isEmpty
    | some (n, cC, cN) =>
      if n = 0 then xw.2.isEmpty
      else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
  ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool, R (x, f x) = false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12.H1 := by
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN) with
    | none => xw.2.isEmpty
    | some (n, cC, cN) =>
      if n = 0 then xw.2.isEmpty
      else decide (xw.2.length = n) && decide (val (eval cC xw.2) ≤ val (eval cC (eval cN xw.2)))
  have hunary_le : ∀ bs k rest, unary bs = some (k, rest) → k < bs.length := by
    intro bs
    induction bs with
    | nil => intro k rest h; cases h
    | cons b r ih =>
      intro k rest h
      cases b with
      | false =>
        change some (0, r) = some (k, rest) at h
        cases h; simp
      | true =>
        change (unary r).map (fun p => (p.1 + 1, p.2)) = some (k, rest) at h
        cases hr : unary r with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          cases h
          have hk := ih p.1 p.2 hr
          simp only [List.length_cons]
          omega
  have hnats_len : ∀ k bs os rest, nats k bs = some (os, rest) → os.length = k := by
    intro k
    induction k with
    | zero =>
      intro bs os rest h
      change some ([], bs) = some (os, rest) at h
      cases h; rfl
    | succ k ih =>
      intro bs os rest h
      change (do let (a, bs1) ← unary bs; let (as, bs2) ← nats k bs1; some (a :: as, bs2)) = some (os, rest) at h
      cases hu : unary bs with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only [Bind.bind, Option.bind] at h
        cases hn : nats k p.2 with
        | none => rw [hn] at h; cases h
        | some q =>
          rw [hn] at h; dsimp only [Bind.bind, Option.bind] at h
          cases h
          rw [List.length_cons, ih p.2 q.1 q.2 hn]
  have hcirc_len : ∀ n bs c rest, circ n bs = some (c, rest) → c.2.length = n := by
    intro n bs c rest h
    change (do let (g, bs1) ← unary bs; let (gs, bs2) ← gates g bs1; let (os, bs3) ← nats n bs2; some ((gs, os), bs3)) = some (c, rest) at h
    cases hu : unary bs with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h; dsimp only [Bind.bind, Option.bind] at h
      cases hg : gates p.1 p.2 with
      | none => rw [hg] at h; cases h
      | some q =>
        rw [hg] at h; dsimp only [Bind.bind, Option.bind] at h
        cases hn : nats n q.2 with
        | none => rw [hn] at h; cases h
        | some r =>
          rw [hn] at h; dsimp only [Bind.bind, Option.bind] at h
          cases h
          exact hnats_len n q.2 r.1 r.2 hn
  refine ⟨1, R, hPoly, ?_, hHard⟩
  intro x
  dsimp only [R]
  cases hparse : (do let (n, bs) ← unary x; let (cC, bs) ← circ n bs; let (cN, _) ← circ n bs; some (n, cC, cN)) with
  | none =>
    exact ⟨[], by simp, rfl⟩
  | some triple =>
    rcases triple with ⟨n, cC, cN⟩
    by_cases hn0 : n = 0
    · exact ⟨[], by simp, by simp [hn0]⟩
    · have hparse_eq := hparse
      cases hu : unary x with
      | none => rw [hu] at hparse_eq; cases hparse_eq
      | some p1 =>
        rw [hu] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
        cases hcC : circ p1.1 p1.2 with
        | none => rw [hcC] at hparse_eq; cases hparse_eq
        | some p2 =>
          rw [hcC] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
          cases hcN : circ p1.1 p2.2 with
          | none => rw [hcN] at hparse_eq; cases hparse_eq
          | some p3 =>
            rw [hcN] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hparse_eq
            have hn_lt : p1.1 < x.length := hunary_le x p1.1 p1.2 hu
            have hNlen : ∀ u, (eval p3.1 u).length = p1.1 := fun u => by
              simp only [eval, List.length_map]
              exact hcirc_len p1.1 p2.2 p3.1 p3.2 hcN
            let ofL : List Bool → (Fin p1.1 → Bool) := fun l i => l[i.val]?.getD false
            have hto_of : ∀ l : List Bool, l.length = p1.1 → List.ofFn (ofL l) = l := by
              intro l hl
              apply List.ext_getElem (by simp [hl])
              intro i h1 h2
              simp [ofL, List.getElem_ofFn, List.getElem?_eq_getElem h2]
            obtain ⟨u, _, hmin⟩ := Finset.exists_min_image Finset.univ
              (fun u : Fin p1.1 → Bool => val (eval p2.1 (List.ofFn u))) Finset.univ_nonempty
            have hle : val (eval p2.1 (List.ofFn u)) ≤ val (eval p2.1 (eval p3.1 (List.ofFn u))) := by
              have h := hmin (ofL (eval p3.1 (List.ofFn u))) (Finset.mem_univ _)
              rwa [hto_of _ (hNlen _)] at h
            refine ⟨List.ofFn u, by simp; omega, ?_⟩
            simp only [hn0, ↓reduceIte, List.length_ofFn, decide_true, Bool.true_and, hle]

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R3
