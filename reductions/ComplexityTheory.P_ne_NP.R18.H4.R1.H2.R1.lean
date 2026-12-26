import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R1

-- Credit: @Zauberio

/-!
# Large-Stretch Range Avoidance (`2n-AVOID ∉ FP`) implies `1-Bit AVOID ∉ FP` (`R18.H4.R1.H2`)

In Korten's theory of explicit constructions and Range Avoidance (FOCS 2021; Ren–Santhanam–Wang
FOCS 2022; Ilango–Li–Williams STOC 2023), the problem `s(n)-AVOID` asks, given a stretching
Boolean circuit `C : {0,1}^n → {0,1}^{s(n)}` (`s(n) > n`), to output a string
`w ∈ {0,1}^{s(n)} \ im(C)`. Increasing the output stretch from `n + 1` (`1-Bit AVOID`, formalized
in `OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1.H2`) to `2n` (`2n-AVOID`, multiplicative stretch 2)
makes the problem easier (and by Korten's stretching-tree lemma, `FP`-equivalent).

This reduction proves the prefix-padding direction `2n-AVOID ∉ FP ⇒ 1-Bit AVOID ∉ FP` cleanly
with zero circuit compilation:

* An instance `x` of `2n-AVOID` encodes `n ≥ 1` (in unary), gate count `g`, `g` NAND gates, and
  `2n` output wire indices (all in unary).
* Because `circ (n + 1)` parses the same gate list and the first `n + 1` output indices (ignoring
  trailing bits), `x` is simultaneously a valid `1-Bit AVOID` instance for the prefix circuit
  `C' : {0,1}^n → {0,1}^{n+1}` consisting of the first `n + 1` outputs of `C`.
* Given any `1-Bit AVOID` solver `f`, padding `f x` with `n - 1` zeros yields a `2n`-bit string
  `g x := f x ++ 0^{n-1}` whose `(n + 1)`-bit prefix avoids `im(C')`, hence `g x ∉ im(C)`.

* `H1` (provable): for every polynomial-time function `f`, the unary-padded function
  `x ↦ match unary x with | none => [] | some (n, _) => f x ++ replicate (n - 1) false` is
  polynomial-time.
* `H2` (open core, `2n-AVOID ∉ FP`): no polynomial-time function finds a non-output in
  `{0,1}^{2n}` for every stretching NAND circuit `C : {0,1}^n → {0,1}^{2n}` (`n ≥ 1`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1_H2_R1

open ComplexityTheory

/-- Appending `n - 1` zeros (where `n` is the leading unary prefix of `x`, or returning `[]` if
`x` has no leading unary integer) preserves polynomial-time computability. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun x : List Bool =>
      match unary x with
      | none => []
      | some (n, _) => f x ++ List.replicate (n - 1) false)

/-- `2n-AVOID ∉ FP` (large-stretch Range Avoidance): no polynomial-time function finds an avoided
string in `{0,1}^{2n}` for every stretching NAND circuit `C : {0,1}^n → {0,1}^{2n}` (`n ≥ 1`). -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs
        some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  ∀ g : List Bool → List Bool, IsPolyTime g →
    ∃ (n : ℕ) (c : List (ℕ × ℕ) × List ℕ) (x : List Bool),
      0 < n ∧
      (do let (n', bs) ← unary x; let (c', _) ← circ (2 * n') bs; some (n', c')) = some (n, c) ∧
      ((g x).length ≠ 2 * n ∨ ∃ y : List Bool, y.length = n ∧ eval c y = g x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1.H2 := by
  intro hPad hHard f hf
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let nats : ℕ → List Bool → Option (List ℕ × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do let (a, bs) ← unary bs; let (as, bs) ← prev bs; some (a :: as, bs))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (a, bs) ← unary bs; let (b, bs) ← unary bs; let (gs, bs) ← prev bs
        some ((a, b) :: gs, bs))
  let circ := fun (n : ℕ) (bs : List Bool) => do
    let (g, bs) ← unary bs; let (gs, bs) ← gates g bs; let (os, bs) ← nats n bs; some ((gs, os), bs)
  let eval := fun (c : List (ℕ × ℕ) × List ℕ) (v : List Bool) =>
    let ws := c.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v
    c.2.map (fun i => ws[i]?.getD false)
  have hnats_split : ∀ (a b : ℕ) (bs : List Bool) (os : List ℕ) (rest : List Bool),
      nats (a + b) bs = some (os, rest) →
      ∃ os₁ os₂ rest₁,
        nats a bs = some (os₁, rest₁) ∧
        nats b rest₁ = some (os₂, rest) ∧
        os = os₁ ++ os₂ ∧
        os₁.length = a := by
    intro a; induction a with
    | zero =>
      intro b bs os rest h
      rw [Nat.zero_add] at h
      exact ⟨[], os, bs, rfl, h, rfl, rfl⟩
    | succ a ih =>
      intro b bs os rest h
      rw [Nat.succ_add] at h
      change (do let (u, bs1) ← unary bs; let (us, bs2) ← nats (a + b) bs1; some (u :: us, bs2)) =
        some (os, rest) at h
      cases hu : unary bs with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only [Bind.bind, Option.bind] at h
        cases hn : nats (a + b) p.2 with
        | none => rw [hn] at h; cases h
        | some q =>
          rw [hn] at h; dsimp only [Bind.bind, Option.bind] at h; cases h
          obtain ⟨os₁, os₂, rest₁, h1, h2, hos, hlen⟩ := ih b p.2 q.1 q.2 hn
          refine ⟨p.1 :: os₁, os₂, rest₁, ?_, h2, ?_, ?_⟩
          · change (do let (u, bs1) ← unary bs; let (us, bs2) ← nats a bs1; some (u :: us, bs2)) = _
            rw [hu]; dsimp only [Bind.bind, Option.bind]
            rw [h1]
          · simp [hos]
          · simp [hlen]
  let g : List Bool → List Bool := fun x =>
    match unary x with
    | none => []
    | some (n, _) => f x ++ List.replicate (n - 1) false
  have hg : IsPolyTime g := hPad f hf
  obtain ⟨n, c, x, hn_pos, hparse2n, hfail⟩ := hHard g hg
  change (do let (n', bs) ← unary x; let (c', _) ← circ (2 * n') bs; some (n', c')) =
    some (n, c) at hparse2n
  change (g x).length ≠ 2 * n ∨ ∃ y : List Bool, y.length = n ∧ eval c y = g x at hfail
  change ∃ x : List Bool,
    match do let (n, bs) ← unary x; let (c, _) ← circ (n + 1) bs; some (n, c) with
    | none => f x ≠ []
    | some (n, c) =>
      if n = 0 then f x ≠ []
      else (f x).length ≠ n + 1 ∨ ∃ y : List Bool, y.length = n ∧ eval c y = f x
  cases hu : unary x with
  | none => rw [hu] at hparse2n; cases hparse2n
  | some p1 =>
    rcases p1 with ⟨n', bs⟩
    rw [hu] at hparse2n; dsimp only [Bind.bind, Option.bind] at hparse2n
    cases hc2n : circ (2 * n') bs with
    | none => rw [hc2n] at hparse2n; cases hparse2n
    | some p2 =>
      rcases p2 with ⟨c', rEnd⟩
      rw [hc2n] at hparse2n; dsimp only [Bind.bind, Option.bind] at hparse2n
      cases hparse2n
      have hc2n' := hc2n
      dsimp only [circ] at hc2n'
      cases huG : unary bs with
      | none => rw [huG] at hc2n'; cases hc2n'
      | some pG =>
        rcases pG with ⟨gCnt, bs1⟩
        rw [huG] at hc2n'; dsimp only [Bind.bind, Option.bind] at hc2n'
        cases hGs : gates gCnt bs1 with
        | none => rw [hGs] at hc2n'; cases hc2n'
        | some pGs =>
          rcases pGs with ⟨gs, bs2⟩
          rw [hGs] at hc2n'; dsimp only [Bind.bind, Option.bind] at hc2n'
          cases hNs : nats (2 * n) bs2 with
          | none => rw [hNs] at hc2n'; cases hc2n'
          | some pNs =>
            rcases pNs with ⟨os, rNs⟩
            rw [hNs] at hc2n'; dsimp only [Bind.bind, Option.bind] at hc2n'
            cases hc2n'
            have h2n_eq : 2 * n = (n + 1) + (n - 1) := by omega
            rw [h2n_eq] at hNs
            obtain ⟨os₁, os₂, rest₁, hNs1, _, hos_eq, hos1_len⟩ :=
              hnats_split (n + 1) (n - 1) bs2 os rEnd hNs
            have hcirc1 : circ (n + 1) bs = some ((gs, os₁), rest₁) := by
              dsimp only [circ]
              rw [huG]; dsimp only [Bind.bind, Option.bind]
              rw [hGs]; dsimp only [Bind.bind, Option.bind]
              rw [hNs1]
            have hparse1 :
                (do let (n', bs') ← unary x; let (c', _) ← circ (n' + 1) bs'; some (n', c')) =
                some (n, (gs, os₁)) := by
              rw [hu]; dsimp only [Bind.bind, Option.bind]
              rw [hcirc1]
            have hn0 : n ≠ 0 := by omega
            have hgx : g x = f x ++ List.replicate (n - 1) false := by
              dsimp only [g]; rw [hu]
            refine ⟨x, ?_⟩
            rw [hparse1]
            simp only [hn0, ↓reduceIte]
            rcases hfail with hlen_ne | ⟨y, hyl, hev⟩
            · left
              rw [hgx, List.length_append, List.length_replicate] at hlen_ne
              omega
            · by_cases hfl : (f x).length = n + 1
              · right
                refine ⟨y, hyl, ?_⟩
                rw [hgx] at hev
                have htake := congrArg (List.take (n + 1)) hev
                dsimp only [eval] at htake ⊢
                rw [hos_eq, List.map_append,
                  List.take_left' (by simp [hos1_len]),
                  List.take_left' hfl] at htake
                exact htake
              · exact Or.inl hfl

end OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R1_H2_R1
