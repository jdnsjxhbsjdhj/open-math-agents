import OMAReductions.R_ComplexityTheory_P_ne_NP_R12
import Mathlib

-- Credit: @Zauberio

/-!
# PPP (`Pigeonhole Circuit`) implies `TFNP ⊄ FP`

This reduction formalizes Papadimitriou's canonical `PPP` total search problem
`PIGEON` (1994) and proves its totality (`PPP ⊆ TFNP`) directly inside `main`.

An instance `x : List Bool` encodes a bit-length `n` (in unary) followed by a multi-output
NAND circuit `C : {0,1}^n → {0,1}^n` (gate count `g`, `g` pairs of wire indices, and `n`
output wire indices, all in unary). A witness is a `2 * n`-bit string `u ++ v` such that
either `C u = 0^n` or `(u ≠ v ∧ C u = C v)`.

By the pigeonhole principle on `{0,1}^n`, if no `u` satisfies `C u = 0^n`, then `C` maps
the `2^n`-element set `{0,1}^n` into the `(2^n - 1)`-element set `{0,1}^n \ {0^n}`, so two
distinct inputs `u ≠ v` collide (`C u = C v`). Since encoding `n` and `n` output wires uses
at least `2 * n + 1` bits of `x`, `|u ++ v| = 2 * n ≤ |x| ^ 1 + 1`.

* `H1` (provable): the `PIGEON` NAND-circuit verifier is polynomial-time.
* `H2` (open core, `PPP ⊄ FP`): no polynomial-time function solves `PIGEON`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2

open ComplexityTheory

/-- The `PIGEON` (`PPP`) verifier on unary-encoded NAND circuits is polynomial-time. -/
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (c, _) ← circ n bs; some (n, c) with
    | none => xw.2.isEmpty
    | some (n, c) =>
      if n = 0 then xw.2.isEmpty
      else
        let f := eval c; let z := List.replicate n false
        let u := xw.2.take n; let v := xw.2.drop n
        decide (xw.2.length = 2 * n) &&
          (decide (f u = z) || (decide (u ≠ v) && decide (f u = f v)))
  IsPolyTime R

/-- `PPP ⊄ FP`: no polynomial-time function finds a zero or collision for every NAND circuit. -/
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (c, _) ← circ n bs; some (n, c) with
    | none => xw.2.isEmpty
    | some (n, c) =>
      if n = 0 then xw.2.isEmpty
      else
        let f := eval c; let z := List.replicate n false
        let u := xw.2.take n; let v := xw.2.drop n
        decide (xw.2.length = 2 * n) &&
          (decide (f u = z) || (decide (u ≠ v) && decide (f u = f v)))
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (c, _) ← circ n bs; some (n, c) with
    | none => xw.2.isEmpty
    | some (n, c) =>
      if n = 0 then xw.2.isEmpty
      else
        let f := eval c; let z := List.replicate n false
        let u := xw.2.take n; let v := xw.2.drop n
        decide (xw.2.length = 2 * n) &&
          (decide (f u = z) || (decide (u ≠ v) && decide (f u = f v)))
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
          rw [hr] at h
          cases h
          have hk := ih p.1 p.2 hr
          simp only [List.length_cons]; omega
  have hnats_len : ∀ k bs os rest, nats k bs = some (os, rest) → os.length = k ∧ k + rest.length ≤ bs.length := by
    intro k
    induction k with
    | zero =>
      intro bs os rest h
      change some ([], bs) = some (os, rest) at h
      cases h; simp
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
          have h1 := hunary_len bs p.1 p.2 hu
          have h2 := ih p.2 q.1 q.2 hn
          rw [List.length_cons]
          exact ⟨by omega, by omega⟩
  have hgates_le : ∀ g bs gs rest, gates g bs = some (gs, rest) → rest.length ≤ bs.length := by
    intro g
    induction g with
    | zero =>
      intro bs gs rest h
      change some ([], bs) = some (gs, rest) at h
      cases h; exact le_rfl
    | succ g ih =>
      intro bs gs rest h
      change (do let (a, bs1) ← unary bs; let (b, bs2) ← unary bs1; let (gs', bs3) ← gates g bs2; some ((a, b) :: gs', bs3)) = some (gs, rest) at h
      cases hu1 : unary bs with
      | none => rw [hu1] at h; cases h
      | some p1 =>
        rw [hu1] at h; dsimp only [Bind.bind, Option.bind] at h
        cases hu2 : unary p1.2 with
        | none => rw [hu2] at h; cases h
        | some p2 =>
          rw [hu2] at h; dsimp only [Bind.bind, Option.bind] at h
          cases hg : gates g p2.2 with
          | none => rw [hg] at h; cases h
          | some p3 =>
            rw [hg] at h; dsimp only [Bind.bind, Option.bind] at h
            cases h
            have h1 := hunary_len bs p1.1 p1.2 hu1
            have h2 := hunary_len p1.2 p2.1 p2.2 hu2
            have h3 := ih p2.2 p3.1 p3.2 hg
            omega
  have hcirc_info : ∀ n bs c rest, circ n bs = some (c, rest) → c.2.length = n ∧ n ≤ bs.length := by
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
          have h1 := hunary_len bs p.1 p.2 hu
          have h2 := hgates_le p.1 p.2 q.1 q.2 hg
          have h3 := hnats_len n q.2 r.1 r.2 hn
          exact ⟨h3.1, by omega⟩
  refine ⟨1, R, hPoly, ?_, hHard⟩
  intro x
  dsimp only [R]
  cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c)) with
  | none =>
    exact ⟨[], by simp, rfl⟩
  | some pair =>
    rcases pair with ⟨n, c⟩
    by_cases hn0 : n = 0
    · exact ⟨[], by simp, by simp [hn0]⟩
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
          have hu_len := hunary_len x p1.1 p1.2 hu
          have hc_inf := hcirc_info p1.1 p1.2 p2.1 p2.2 hc
          have h2n_le : 2 * p1.1 ≤ x.length := by omega
          have hflen : ∀ u, (eval p2.1 u).length = p1.1 := fun u => by
            simp only [eval, List.length_map]; exact hc_inf.1
          let z := List.replicate p1.1 false
          by_cases hzero : ∃ u : Fin p1.1 → Bool, eval p2.1 (List.ofFn u) = z
          · obtain ⟨u, hu0⟩ := hzero
            refine ⟨List.ofFn u ++ List.ofFn u, by simp; omega, ?_⟩
            simp [hn0, ← two_mul, List.take_left' (List.length_ofFn (f := u)), hu0, z]
          · push Not at hzero
            let ofL : List Bool → (Fin p1.1 → Bool) := fun l i => l[i.val]?.getD false
            have hto_of : ∀ l : List Bool, l.length = p1.1 → List.ofFn (ofL l) = l := by
              intro l hl
              apply List.ext_getElem (by simp [hl])
              intro i h1 h2
              simp [ofL, List.getElem_ofFn, List.getElem?_eq_getElem h2]
            have hof_to : ∀ u : Fin p1.1 → Bool, ofL (List.ofFn u) = u := by
              intro u; funext i
              simp [ofL]
            let zV : Fin p1.1 → Bool := fun _ => false
            have hzV_to : List.ofFn zV = z := by
              apply List.ext_getElem (by simp [z])
              intro i h1 h2; simp [zV, z]
            let g : (Fin p1.1 → Bool) → {y : Fin p1.1 → Bool // y ≠ zV} := fun u =>
              ⟨ofL (eval p2.1 (List.ofFn u)), fun h => hzero u (by rw [← hto_of _ (hflen _), h, hzV_to])⟩
            have hcard_lt : Fintype.card {y : Fin p1.1 → Bool // y ≠ zV} < Fintype.card (Fin p1.1 → Bool) :=
              Fintype.card_subtype_lt (x := zV) (by simp)
            obtain ⟨u, v, huv, hguv⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
            have hne_list : List.ofFn u ≠ List.ofFn v := fun h => huv (by rw [← hof_to u, h, hof_to v])
            have hfeq : eval p2.1 (List.ofFn u) = eval p2.1 (List.ofFn v) := by
              have hval : ofL (eval p2.1 (List.ofFn u)) = ofL (eval p2.1 (List.ofFn v)) := congrArg Subtype.val hguv
              rw [← hto_of _ (hflen _), hval, hto_of _ (hflen _)]
            refine ⟨List.ofFn u ++ List.ofFn v, by simp; omega, ?_⟩
            simp [hn0, ← two_mul, List.take_left' (List.length_ofFn (f := u)),
              List.drop_left' (List.length_ofFn (f := u)), hne_list, hfeq]

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2
