import OMAReductions.R_ComplexityTheory_P_ne_NP_R18
import Mathlib

-- Credit: @Zauberio

/-!
# Range Avoidance (`AVOID ∉ FP`) implies `TFΣ₂ ⊄ FP`

This reduction formalizes Korten's Range Avoidance problem (`AVOID`, FOCS 2021) as a total
`Σ₂` search problem (`AVOID ∈ TFΣ₂`), proving totality directly inside `main` via the
pigeonhole principle.

An instance `x : List Bool` encodes a bit-length `n` (in unary) followed by a stretching
multi-output NAND circuit `C : {0,1}^n → {0,1}^{n+1}` (gate count `g`, `g` pairs of wire
indices, and `n + 1` output wire indices, all in unary). A candidate answer `w ∈ {0,1}^{n+1}`
is refuted by any preimage `y ∈ {0,1}^n` satisfying `C y = w` (wrong-length candidates are
refuted by the empty challenge).

Because `|{0,1}^n| = 2^n < 2^{n+1} = |{0,1}^{n+1}|`, the image of `C` cannot cover
`{0,1}^{n+1}`, so every valid instance admits an avoided string `w ∈ {0,1}^{n+1} \ im C`
with `|w| = n + 1 ≤ |x| ^ 1 + 1`.

* `H1` (provable): the `AVOID` refutation relation `R (delimit x ++ w, y)` is polynomial-time.
* `H2` (open core, `AVOID ∉ FP`): no polynomial-time function solves Range Avoidance on all
  stretching NAND circuits.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1

open ComplexityTheory BitstringEncoding

/-- The Range Avoidance refutation relation is polynomial-time: parse `delimit x ++ w`,
parse `x` as a stretching NAND circuit `C : {0,1}^n → {0,1}^{n+1}`, refute wrong-length `w`,
and otherwise refute `w` iff `y ∈ {0,1}^n` satisfies `C y = w`. -/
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
  let R : List Bool × List Bool → Bool := fun zy =>
    match undelimit zy.1 with
    | none => false
    | some (x, w) =>
      match do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c) with
      | none => !w.isEmpty
      | some (n, c) =>
        if n = 0 then !w.isEmpty
        else if w.length = n + 1 then decide (zy.2.length = n) && decide (eval c zy.2 = w)
        else true
  IsPolyTime R

/-- `AVOID ∉ FP`: no polynomial-time function finds a non-output in `{0,1}^{n+1}` for every
stretching NAND circuit `C : {0,1}^n → {0,1}^{n+1}`. -/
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
  ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool,
    match do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c) with
    | none => f x ≠ []
    | some (n, c) =>
      if n = 0 then f x ≠ []
      else (f x).length ≠ n + 1 ∨ ∃ y : List Bool, y.length = n ∧ eval c y = f x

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
  let R : List Bool × List Bool → Bool := fun zy =>
    match undelimit zy.1 with
    | none => false
    | some (x, w) =>
      match do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c) with
      | none => !w.isEmpty
      | some (n, c) =>
        if n = 0 then !w.isEmpty
        else if w.length = n + 1 then decide (zy.2.length = n) && decide (eval c zy.2 = w)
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
  have hcirc_len : ∀ k bs c rest, circ k bs = some (c, rest) → c.2.length = k := by
    intro k bs c rest h
    change (do let (g, bs1) ← unary bs; let (gs, bs2) ← gates g bs1; let (os, bs3) ← nats k bs2; some ((gs, os), bs3)) = some (c, rest) at h
    cases hu : unary bs with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h; dsimp only [Bind.bind, Option.bind] at h
      cases hg : gates p.1 p.2 with
      | none => rw [hg] at h; cases h
      | some q =>
        rw [hg] at h; dsimp only [Bind.bind, Option.bind] at h
        cases hn : nats k q.2 with
        | none => rw [hn] at h; cases h
        | some r =>
          rw [hn] at h; dsimp only [Bind.bind, Option.bind] at h
          cases h
          exact hnats_len k q.2 r.1 r.2 hn
  refine ⟨1, R, hPoly, ?_, ?_⟩
  · -- Totality via pigeonhole principle (`|im C| ≤ 2^n < 2^(n+1)`).
    intro x
    cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c)) with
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
          cases hc : circ (p1.1 + 1) p1.2 with
          | none => rw [hc] at hparse_eq; cases hparse_eq
          | some p2 =>
            rw [hc] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hparse_eq
            have hulen := hunary_len x p1.1 p1.2 hu
            have hclen : ∀ u, (eval p2.1 u).length = p1.1 + 1 := fun u => by
              simp only [eval, List.length_map]; exact hcirc_len (p1.1 + 1) p1.2 p2.1 p2.2 hc
            let ofL : ∀ m, List Bool → (Fin m → Bool) := fun _ l i => l[i.val]?.getD false
            have hto_of : ∀ m (l : List Bool), l.length = m → List.ofFn (ofL m l) = l := by
              intro m l hl
              apply List.ext_getElem (by simp [hl])
              intro i h1 h2
              simp [ofL, List.getElem_ofFn, List.getElem?_eq_getElem h2]
            have hof_to : ∀ m (u : Fin m → Bool), ofL m (List.ofFn u) = u := by
              intro m u; funext i; simp [ofL]
            let g : (Fin p1.1 → Bool) → (Fin (p1.1 + 1) → Bool) :=
              fun u => ofL (p1.1 + 1) (eval p2.1 (List.ofFn u))
            have hcard_lt : (Finset.univ.image g).card < (Finset.univ : Finset (Fin (p1.1 + 1) → Bool)).card := by
              have h1 : (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin p1.1 → Bool)).card :=
                Finset.card_image_le
              simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1 ⊢
              have hpos : 0 < 2 ^ p1.1 := Nat.pos_of_ne_zero (by positivity)
              rw [pow_succ]; omega
            have hssub : Finset.univ.image g ⊂ (Finset.univ : Finset (Fin (p1.1 + 1) → Bool)) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by rw [heq] at hcard_lt; exact lt_irrefl _ hcard_lt⟩
            obtain ⟨v, _, hv_not⟩ := Finset.exists_of_ssubset hssub
            refine ⟨List.ofFn v, by simp; omega, fun y _ => ?_⟩
            simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, List.length_ofFn]
            by_cases hyl : y.length = p1.1
            · simp only [hyl, decide_true, Bool.true_and, decide_eq_false_iff_not]
              intro hev
              apply hv_not
              refine Finset.mem_image.mpr ⟨ofL p1.1 y, Finset.mem_univ _, ?_⟩
              dsimp only [g]
              rw [hto_of p1.1 y hyl, hev, hof_to]
            · simp [hyl]
  · -- Hardness reduction from textbook `AVOID ∉ FP` to `TFΣ₂ ⊄ FP`.
    intro f hf
    obtain ⟨x, hx⟩ := hHard f hf
    refine ⟨x, fun ⟨_, hall⟩ => ?_⟩
    cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c)) with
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
        rcases hx with hlen | ⟨y, hyl, hev⟩
        · have h0 := hall [] (by simp)
          simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte, hlen] at h0
          exact Bool.noConfusion h0
        · have hparse_eq := hparse
          cases hu : unary x with
          | none => rw [hu] at hparse_eq; cases hparse_eq
          | some p1 =>
            rw [hu] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hc : circ (p1.1 + 1) p1.2 with
            | none => rw [hc] at hparse_eq; cases hparse_eq
            | some p2 =>
              rw [hc] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
              cases hparse_eq
              have hulen := hunary_len x p1.1 p1.2 hu
              have hybd : y.length ≤ (delimit x ++ f x).length ^ 1 + 1 := by
                simp only [pow_one, List.length_append, length_delimit]; omega
              have h0 := hall y hybd
              simp only [R, undelimit_delimit, hparse, hn0, ↓reduceIte] at h0
              by_cases hfl : (f x).length = p1.1 + 1
              · simp only [hfl, ↓reduceIte, decide_eq_true hyl, Bool.true_and, decide_eq_false_iff_not] at h0
                exact h0 hev
              · simp only [hfl, ↓reduceIte] at h0
                exact Bool.noConfusion h0

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1
