import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1

-- Credit: @Zauberio

/-!
# Karp–Lipton Theorem (1980): `Π₂ᴾ ⊄ Σ₂ᴾ` implies `NP ⊄ P/poly`

This reduction formalizes the classical Karp–Lipton collapse theorem (1980) for the NAND-circuit
model of `P/poly` used in `OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H3`: if every language in
`NP` admits polynomial-size NAND circuits (`NP ⊆ P/poly`), then `Π₂ᴾ ⊆ Σ₂ᴾ` (the polynomial
hierarchy collapses to the second level). Contrapositively, `Π₂ᴾ ⊄ Σ₂ᴾ` (`H3`) implies
`NP ⊄ P/poly`.

## Proof of `main` (direct self-reducibility without Cook–Levin)

Let `L ∈ Π₂ᴾ` via polynomial `p` and polynomial-time verifier `R`:
`L x = true ↔ ∀ y (|y| ≤ p |x|), ∃ z (|z| ≤ p |delimit x ++ y|), R (delimit x ++ y, z) = true`.

1. **Prefix-extension language `EXT_R ∈ NP`**: On any bitstring `u`, parse three self-delimiting
   blocks `(x, y, pref)` via `BitstringEncoding.undelimit`, and accept iff `pref` extends to a
   valid witness `pref ++ suf` of length `≤ p |delimit x ++ y|` accepted by `R (delimit x ++ y, ·)`.
   By `H1`, the corresponding verifier is polynomial-time, so `EXT_R ∈ NP`.
2. **Normalized polynomial-size NAND circuits**: Assuming `NP ⊆ P/poly`, `EXT_R` admits a family
   of NAND circuits `g` of size `≤ N ^ d + d` on inputs of length `N`. Because wire `0` holds the
   constant `false` and out-of-bounds wire lookups default to `false`, clamping every wire index
   `≥ 2 + N + g.1.length` to `0` preserves circuit semantics (`run g' = run g`) while bounding
   all wire indices by `2 + N + g.1.length`. Thus `g'` encodes into a bitstring `w` of polynomial
   length `≤ q |x|` using unary wire indices.
3. **Greedy witness construction in `Σ₂ᴾ`**: For any input `x` of length `n`, define
   `py := p.eval n`, `M := p.eval (2 * n + 1 + py)`, and
   `padLen := 2 * n + 2 * py + 2 * M + 3`. Every triple `(x, y, pref)` with `|y| ≤ py` and
   `|pref| ≤ M` pads to exact length `padLen` via
   `query x y pref padLen = delimit x ++ delimit y ++ delimit pref ++ 1^(padLen - ·)`.
   Given a candidate circuit encoding `w` (decoding to `g`) and a universal string `y`:
   - if `|y| > py`, accept vacuously;
   - otherwise, greedily build `z` of length `≤ L_xy := p.eval (delimit x ++ y).length` bit-by-bit
     by querying `run g` on `pref ++ [true]` and `pref ++ [false]`, and finally check
     `R (delimit x ++ y, z)`.
   By `H2`, this `Σ₂ᴾ` verifier `S` is polynomial-time.
   - **Soundness**: for *any* circuit `g`, greedy construction returns a string `z` with
     `|z| ≤ L_xy`, so `R (delimit x ++ y, z) = true` directly witnesses the inner existential
     quantifier of `Π₂ᴾ`.
   - **Completeness**: if `L x = true`, choosing `w` to encode the normalized `EXT_R` circuit at
     length `padLen` guarantees by induction on `k` (with `|pref| + k = L_xy`) that greedy
     construction produces a valid witness `z` for every `y` with `|y| ≤ py`.
4. Hence `L ∈ Σ₂ᴾ`, contradicting `H3` (`Π₂ᴾ ⊄ Σ₂ᴾ`).

* `H1` (true, TM verifier): the prefix-extension verifier for `EXT_R` is polynomial-time.
* `H2` (true, TM verifier): the Karp–Lipton greedy circuit-evaluation verifier is polynomial-time.
* `H3` (open core): `Π₂ᴾ ⊄ Σ₂ᴾ` (the polynomial hierarchy does not collapse to level 2).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Prefix-extension verifier for `EXT_R`: parses three self-delimiting blocks `(x, y, pref)`
from the first coordinate and checks whether `pref ++ suf` is a valid `R`-witness of length at
most `p.eval (delimit x ++ y).length`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun us : List Bool × List Bool =>
      match undelimit us.1 with
      | none => false
      | some (x, r1) =>
        match undelimit r1 with
        | none => false
        | some (y, r2) =>
          match undelimit r2 with
          | none => false
          | some (pref, _) =>
            decide ((pref ++ us.2).length ≤ p.eval (delimit x ++ y).length) &&
            R (delimit x ++ y, pref ++ us.2))

/-- Karp–Lipton `Σ₂ᴾ` verifier: parses `delimit x ++ w` from the first coordinate, accepts
vacuously if `|y| > p.eval |x|`, otherwise decodes a NAND circuit `g` from `w`, greedily builds a
candidate witness `z` of length at most `p.eval (delimit x ++ y).length` by querying `g` on
padded prefix extensions, and checks `R (delimit x ++ y, z)`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (a, bs) ← unary bs
        let (b, bs) ← unary bs
        let (gs, bs) ← prev bs
        some ((a, b) :: gs, bs))
  let decCirc : List Bool → Option (List (ℕ × ℕ) × ℕ) := fun bs => do
    let (g, bs) ← unary bs
    let (gs, bs) ← gates g bs
    let (o, _) ← unary bs
    some (gs, o)
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let query := fun (x y pref : List Bool) (padLen : ℕ) =>
    let base := delimit x ++ delimit y ++ delimit pref
    base ++ List.replicate (padLen - base.length) true
  let build := fun (g : List (ℕ × ℕ) × ℕ) (x y : List Bool) (padLen : ℕ) =>
    Nat.rec (motive := fun _ => List Bool → List Bool)
      (fun pref => pref)
      (fun _ ih pref =>
        if run g (query x y (pref ++ [true]) padLen) then ih (pref ++ [true])
        else if run g (query x y (pref ++ [false]) padLen) then ih (pref ++ [false])
        else pref)
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, w) =>
        let py := p.eval x.length
        if uy.2.length ≤ py then
          match decCirc w with
          | none => false
          | some g =>
            let M := p.eval (2 * x.length + 1 + py)
            let padLen := 2 * x.length + 2 * py + 2 * M + 3
            let lxy := p.eval (delimit x ++ uy.2).length
            let z := build g x uy.2 padLen lxy []
            R (delimit x ++ uy.2, z)
        else true)

/-- `Π₂ᴾ ⊄ Σ₂ᴾ`: some language in `Π₂ᴾ` does not lie in `Σ₂ᴾ` (the polynomial hierarchy does
not collapse to the second level). -/
def H3 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∀ y : List Bool, y.length ≤ p.eval x.length →
        ∃ z : List Bool, z.length ≤ p.eval (delimit x ++ y).length ∧
          R (delimit x ++ y, z) = true) ∧
    ¬ ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTime S ∧
      (∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ w).length →
            S (delimit x ++ w, y) = true)

lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma clamp_wire_get (w : List Bool) (h0 : w[0]? = some false) (B k : ℕ)
    (hB : w.length ≤ B) :
    w[if k < B then k else 0]?.getD false = w[k]?.getD false := by
  split_ifs with hk
  · rfl
  · rw [h0, List.getElem?_eq_none (by omega)]
    rfl

lemma foldl_wires_clamp (gs : List (ℕ × ℕ)) (B : ℕ) :
    ∀ (w : List Bool), w[0]? = some false → w.length + gs.length ≤ B →
      let gs' := gs.map fun p => (if p.1 < B then p.1 else 0, if p.2 < B then p.2 else 0)
      gs'.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) w =
      gs.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) w := by
  induction gs with
  | nil => intro w _ _; rfl
  | cons p gs ih =>
    intro w h0 hlen
    simp only [List.map_cons, List.foldl_cons, List.length_cons] at hlen ⊢
    have hwB : w.length ≤ B := by omega
    rw [clamp_wire_get w h0 B p.1 hwB, clamp_wire_get w h0 B p.2 hwB]
    have h0' : (w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])[0]? = some false := by
      cases w with
      | nil => simp at h0
      | cons b bs => simpa using h0
    exact ih (w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) h0' (by simp; omega)

lemma foldl_wires_length (gs : List (ℕ × ℕ)) :
    ∀ (w : List Bool),
      (gs.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) w).length =
      w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons p gs ih =>
    intro w
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma foldl_wires_head0 (gs : List (ℕ × ℕ)) :
    ∀ (w : List Bool), w[0]? = some false →
      (gs.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)]) w)[0]? =
        some false := by
  induction gs with
  | nil => intro w h0; exact h0
  | cons p gs ih =>
    intro w h0
    simp only [List.foldl_cons]
    apply ih
    cases w with
    | nil => simp at h0
    | cons b bs => simpa using h0

lemma undelimit_length_le :
    ∀ (u x r : List Bool), undelimit u = some (x, r) → 2 * x.length + 1 + r.length = u.length
  | [], _, _, hu => by simp [undelimit] at hu
  | false :: u1, x, r, hu => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩
    simp; omega
  | true :: [], _, _, hu => by simp [undelimit] at hu
  | true :: b2 :: u2, x, r, hu => by
    simp only [undelimit] at hu
    cases h2 : undelimit u2 with
    | none => rw [h2] at hu; simp at hu
    | some p =>
      rw [h2] at hu
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have hrec := undelimit_length_le u2 p.1 p.2 h2
      simp only [List.length_cons]
      omega

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H3 := by
  intro hExtPoly hKLPoly hSep
  unfold OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1.H3
  dsimp only
  by_contra hAllCirc
  push Not at hAllCirc
  rcases hSep with ⟨L, p, R, hRPoly, hL, hNotSigma2⟩
  -- Circuit encoding/decoding & greedy witness construction matching `H2`
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let gates : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool) :=
    Nat.rec (fun bs => some ([], bs))
      (fun _ prev bs => do
        let (a, bs) ← unary bs
        let (b, bs) ← unary bs
        let (gs, bs) ← prev bs
        some ((a, b) :: gs, bs))
  let decCirc : List Bool → Option (List (ℕ × ℕ) × ℕ) := fun bs => do
    let (g, bs) ← unary bs
    let (gs, bs) ← gates g bs
    let (o, _) ← unary bs
    some (gs, o)
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap fun q => encUnary q.1 ++ encUnary q.2
  let encCirc : List (ℕ × ℕ) × ℕ → List Bool := fun g =>
    encUnary g.1.length ++ encGates g.1 ++ encUnary g.2
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let query := fun (x y pref : List Bool) (padLen : ℕ) =>
    let base := delimit x ++ delimit y ++ delimit pref
    base ++ List.replicate (padLen - base.length) true
  let build := fun (g : List (ℕ × ℕ) × ℕ) (x y : List Bool) (padLen : ℕ) =>
    Nat.rec (motive := fun _ => List Bool → List Bool)
      (fun pref => pref)
      (fun _ ih pref =>
        if run g (query x y (pref ++ [true]) padLen) then ih (pref ++ [true])
        else if run g (query x y (pref ++ [false]) padLen) then ih (pref ++ [false])
        else pref)
  -- Encoding round-trip and size bounds
  have hunary_enc : ∀ k rest, unary (encUnary k ++ rest) = some (k, rest) := by
    intro k rest
    induction k with
    | zero => rfl
    | succ k ih =>
      change (unary (encUnary k ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest)
      rw [ih]; rfl
  have hgates_enc : ∀ gs rest, gates gs.length (encGates gs ++ rest) = some (gs, rest) := by
    intro gs rest
    induction gs with
    | nil => rfl
    | cons pq gs ih =>
      rcases pq with ⟨a, b⟩
      simp only [List.length_cons, encGates, List.flatMap_cons, List.append_assoc]
      change (do
        let (a', bs) ← unary (encUnary a ++ (encUnary b ++ (encGates gs ++ rest)))
        let (b', bs) ← unary bs
        let (gs', bs) ← gates gs.length bs
        some ((a', b') :: gs', bs)) = some ((a, b) :: gs, rest)
      rw [hunary_enc]; dsimp only [Bind.bind, Option.bind]
      rw [hunary_enc]; dsimp only [Bind.bind, Option.bind]
      rw [ih]
  have hdec_enc : ∀ g, decCirc (encCirc g) = some g := by
    rintro ⟨gs, o⟩
    dsimp only [decCirc, encCirc]
    simp only [List.append_assoc]
    rw [hunary_enc]; dsimp only [Bind.bind, Option.bind]
    rw [hgates_enc]; dsimp only [Bind.bind, Option.bind]
    have ho : encUnary o = encUnary o ++ [] := (List.append_nil _).symm
    rw [ho, hunary_enc]
  have hencGates_len : ∀ (gs : List (ℕ × ℕ)) (B : ℕ),
      (∀ q ∈ gs, q.1 ≤ B ∧ q.2 ≤ B) → (encGates gs).length ≤ gs.length * (2 * B + 2) := by
    intro gs B hB
    induction gs with
    | nil => simp [encGates]
    | cons pq gs ih =>
      rcases pq with ⟨a, b⟩
      have hp := hB (a, b) List.mem_cons_self
      have hgs := ih fun q hq => hB q (List.mem_cons_of_mem _ hq)
      simp only [encGates, encUnary, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at hgs ⊢
      have hmul : (gs.length + 1) * (2 * B + 2) = gs.length * (2 * B + 2) + (2 * B + 2) :=
        Nat.succ_mul _ _
      omega
  have hencCirc_len : ∀ (g : List (ℕ × ℕ) × ℕ) (B : ℕ),
      (∀ q ∈ g.1, q.1 ≤ B ∧ q.2 ≤ B) → g.2 ≤ B →
      (encCirc g).length ≤ (g.1.length + 1) * (2 * B + 3) := by
    intro g B hG hO
    have hg := hencGates_len g.1 B hG
    simp only [encCirc, encUnary, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    have h1 : (g.1.length + 1) * (2 * B + 3) =
        g.1.length * (2 * B + 2) + g.1.length + (2 * B + 3) := by ring
    omega
  have hclamp : ∀ (N : ℕ) (g : List (ℕ × ℕ) × ℕ),
      let B := 2 + N + g.1.length
      ∃ g' : List (ℕ × ℕ) × ℕ,
        g'.1.length = g.1.length ∧
        (∀ q ∈ g'.1, q.1 ≤ B ∧ q.2 ≤ B) ∧
        g'.2 ≤ B ∧
        ∀ x : List Bool, x.length = N → run g' x = run g x := by
    intro N g B
    refine ⟨(g.1.map fun q => (if q.1 < B then q.1 else 0, if q.2 < B then q.2 else 0),
      if g.2 < B then g.2 else 0), List.length_map _, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨q0, -, rfl⟩
      constructor <;> split_ifs <;> omega
    · split_ifs <;> omega
    · intro x hx
      dsimp only [run]
      have hlen : (false :: true :: x).length + g.1.length ≤ B := by simp [B, hx]; omega
      have hfold := foldl_wires_clamp g.1 B (false :: true :: x) rfl hlen
      dsimp only at hfold ⊢
      rw [hfold]
      have h0' := foldl_wires_head0 g.1 (false :: true :: x) rfl
      have hlen' : (g.1.foldl (fun w q => w ++ [!(w[q.1]?.getD false && w[q.2]?.getD false)])
          (false :: true :: x)).length ≤ B := by
        rw [foldl_wires_length]; simp [B, hx]; omega
      exact clamp_wire_get _ h0' B g.2 hlen'
  have hbuild_len : ∀ g x y padLen k pref,
      (build g x y padLen k pref).length ≤ pref.length + k := by
    intro g x y padLen k
    induction k with
    | zero => intro pref; simp [build]
    | succ k ih =>
      intro pref
      change (if run g (query x y (pref ++ [true]) padLen) then
          build g x y padLen k (pref ++ [true])
        else if run g (query x y (pref ++ [false]) padLen) then
          build g x y padLen k (pref ++ [false])
        else pref).length ≤ pref.length + (k + 1)
      split_ifs
      · have h := ih (pref ++ [true]); simp at h; omega
      · have h := ih (pref ++ [false]); simp at h; omega
      · omega
  -- Define the prefix-extension language `EXT_R`
  let extVer : List Bool × List Bool → Bool := fun us =>
    match undelimit us.1 with
    | none => false
    | some (x, r1) =>
      match undelimit r1 with
      | none => false
      | some (y, r2) =>
        match undelimit r2 with
        | none => false
        | some (pref, _) =>
          decide ((pref ++ us.2).length ≤ p.eval (delimit x ++ y).length) &&
          R (delimit x ++ y, pref ++ us.2)
  let extLang : DecisionProblem := fun u =>
    @decide (∃ suf : List Bool, suf.length ≤ p.eval u.length ∧ extVer (u, suf) = true)
      (Classical.propDecidable _)
  have hExtNP : extLang ∈ NP := by
    refine ⟨p, extVer, hExtPoly p R hRPoly, fun u => ?_⟩
    simp [extLang]
  -- Obtain a polynomial-size NAND circuit family for `extLang`
  obtain ⟨d, hCirc⟩ := hAllCirc extLang hExtNP
  -- Polynomial bound for `padLen(n)` and encoded normalized circuit length
  let padPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p +
    Polynomial.C 2 * p.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p) + Polynomial.C 3
  have hpad_eval : ∀ n : ℕ,
      padPoly.eval n = 2 * n + 2 * p.eval n + 2 * p.eval (2 * n + 1 + p.eval n) + 3 := by
    intro n
    simp only [padPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  let sizePoly : Polynomial ℕ := padPoly ^ d + Polynomial.C d
  let boundPoly : Polynomial ℕ := Polynomial.C 2 + padPoly + sizePoly
  let q : Polynomial ℕ :=
    (sizePoly + Polynomial.C 1) * (Polynomial.C 2 * boundPoly + Polynomial.C 3) + p
  -- Apply `H2` to get the polynomial-time `Σ₂ᴾ` verifier `S`
  let S : List Bool × List Bool → Bool := fun uy =>
    match undelimit uy.1 with
    | none => false
    | some (x, w) =>
      let py := p.eval x.length
      if uy.2.length ≤ py then
        match decCirc w with
        | none => false
        | some g =>
          let M := p.eval (2 * x.length + 1 + py)
          let padLen := 2 * x.length + 2 * py + 2 * M + 3
          let lxy := p.eval (delimit x ++ uy.2).length
          let z := build g x uy.2 padLen lxy []
          R (delimit x ++ uy.2, z)
      else true
  have hSPoly : IsPolyTime S := hKLPoly p R hRPoly
  -- Contradict `hNotSigma2` by showing `L ∈ Σ₂ᴾ` via `q` and `S`
  apply hNotSigma2
  refine ⟨q, S, hSPoly, fun x => ?_⟩
  set n := x.length
  set py := p.eval n
  set M := p.eval (2 * n + 1 + py)
  set padLen := 2 * n + 2 * py + 2 * M + 3
  have hpadLen_eq : padPoly.eval n = padLen := hpad_eval n
  constructor
  · -- Completeness
    intro hLx
    have hAllY := (hL x).mp hLx
    obtain ⟨g, hgSize, hgCorr⟩ := hCirc padLen
    obtain ⟨g', hg'Len, hg'G, hg'O, hg'Run⟩ := hclamp padLen g
    let w := encCirc g'
    have hwLen : w.length ≤ q.eval n := by
      have h1 := hencCirc_len g' (2 + padLen + g.1.length)
        (by simpa [hg'Len] using hg'G) (by simpa [hg'Len] using hg'O)
      have h2 : g'.1.length ≤ sizePoly.eval n := by
        rw [hg'Len]
        simp only [sizePoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, hpadLen_eq]
        exact hgSize
      have h3 : 2 + padLen + g.1.length ≤ boundPoly.eval n := by
        simp only [boundPoly, sizePoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
          hpadLen_eq]
        omega
      have h4 : (g'.1.length + 1) * (2 * (2 + padLen + g.1.length) + 3) ≤
          (sizePoly.eval n + 1) * (2 * boundPoly.eval n + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hq_eval : q.eval n = (sizePoly.eval n + 1) * (2 * boundPoly.eval n + 3) + p.eval n := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [w]
      omega
    refine ⟨w, hwLen, fun y _ => ?_⟩
    dsimp only [S]
    rw [undelimit_delimit]
    dsimp only
    by_cases hy : y.length ≤ py
    · rw [if_pos hy, hdec_enc]
      dsimp only
      set lxy := p.eval (delimit x ++ y).length
      have hlxy_le_M : lxy ≤ M := by
        apply eval_mono_nat p
        simp only [List.length_append, length_delimit]
        omega
      have hpad_ge : 2 * x.length + 1 + (2 * y.length + 1) + (2 * lxy + 1) ≤ padLen := by omega
      have hg'Spec : ∀ u : List Bool, u.length = padLen →
          (run g' u = true ↔
            ∃ x' y' pref' r1 r2 r3,
              undelimit u = some (x', r1) ∧ undelimit r1 = some (y', r2) ∧
              undelimit r2 = some (pref', r3) ∧
              ∃ suf : List Bool,
                (pref' ++ suf).length ≤ p.eval (delimit x' ++ y').length ∧
                R (delimit x' ++ y', pref' ++ suf) = true) := by
        intro u hu
        rw [hg'Run u hu]
        dsimp only [run]
        rw [hgCorr u hu]
        simp only [extLang, decide_eq_true_eq]
        constructor
        · rintro ⟨suf, -, hEv⟩
          dsimp only [extVer] at hEv
          cases h1 : undelimit u with
          | none => rw [h1] at hEv; cases hEv
          | some p1 =>
            rw [h1] at hEv; dsimp only at hEv
            cases h2 : undelimit p1.2 with
            | none => rw [h2] at hEv; cases hEv
            | some p2 =>
              rw [h2] at hEv; dsimp only at hEv
              cases h3 : undelimit p2.2 with
              | none => rw [h3] at hEv; cases hEv
              | some p3 =>
                rw [h3] at hEv; dsimp only at hEv
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hEv
                exact ⟨p1.1, p2.1, p3.1, p1.2, p2.2, p3.2, rfl, h2, h3, suf, hEv.1, hEv.2⟩
        · rintro ⟨x', y', pref', r1, r2, r3, h1, h2, h3, suf, hsufLen, hsufR⟩
          have hlen1 := undelimit_length_le u x' r1 h1
          have hlen2 := undelimit_length_le r1 y' r2 h2
          have hxy_le_u : (delimit x' ++ y').length ≤ u.length := by
            simp only [List.length_append, length_delimit]; omega
          have hsuf_le : suf.length ≤ p.eval u.length := by
            have h1' : suf.length ≤ p.eval (delimit x' ++ y').length :=
              le_trans (by rw [List.length_append]; omega) hsufLen
            exact h1'.trans (eval_mono_nat p hxy_le_u)
          refine ⟨suf, hsuf_le, ?_⟩
          dsimp only [extVer]
          rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hsufLen, hsufR⟩
      have hbuild_ok : ∀ (k : ℕ) (pref : List Bool),
          pref.length + k = lxy →
          (∃ suf : List Bool, (pref ++ suf).length ≤ lxy ∧
            R (delimit x ++ y, pref ++ suf) = true) →
          R (delimit x ++ y, build g' x y padLen k pref) = true := by
        intro k
        induction k with
        | zero =>
          intro pref hlen ⟨suf, hsufLen, hsufR⟩
          have hsuf0 : suf = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [List.length_append] at hsufLen; omega
          subst hsuf0
          simpa [build] using hsufR
        | succ k ih =>
          intro pref hlen ⟨suf, hsufLen, hsufR⟩
          have hqLen : ∀ b : Bool, (query x y (pref ++ [b]) padLen).length = padLen := fun b => by
            simp only [query, List.length_append, List.length_replicate, length_delimit,
              List.length_cons, List.length_nil]
            omega
          have hqUnd : ∀ b : Bool,
              undelimit (query x y (pref ++ [b]) padLen) =
                some (x, delimit y ++ delimit (pref ++ [b]) ++
                  List.replicate (padLen - (delimit x ++ delimit y ++ delimit (pref ++ [b])).length)
                    true) := fun b => by
            dsimp only [query]
            simp only [List.append_assoc, undelimit_delimit]
          have hqRun : ∀ b : Bool,
              run g' (query x y (pref ++ [b]) padLen) = true ↔
              ∃ suf' : List Bool, ((pref ++ [b]) ++ suf').length ≤ lxy ∧
                R (delimit x ++ y, (pref ++ [b]) ++ suf') = true := fun b => by
            rw [hg'Spec _ (hqLen b)]
            constructor
            · rintro ⟨x', y', pref', r1, r2, r3, h1, h2, h3, suf', hlen', hR'⟩
              rw [hqUnd b] at h1; cases h1
              rw [List.append_assoc, undelimit_delimit] at h2; cases h2
              rw [undelimit_delimit] at h3; cases h3
              exact ⟨suf', hlen', hR'⟩
            · rintro ⟨suf', hlen', hR'⟩
              refine ⟨x, y, pref ++ [b], _, _, _, hqUnd b,
                by rw [List.append_assoc, undelimit_delimit], undelimit_delimit _ _,
                suf', hlen', hR'⟩
          change R (delimit x ++ y,
            if run g' (query x y (pref ++ [true]) padLen) then
              build g' x y padLen k (pref ++ [true])
            else if run g' (query x y (pref ++ [false]) padLen) then
              build g' x y padLen k (pref ++ [false])
            else pref) = true
          by_cases ht : run g' (query x y (pref ++ [true]) padLen) = true
          · rw [if_pos ht]
            exact ih (pref ++ [true]) (by simp; omega) ((hqRun true).mp ht)
          · rw [if_neg ht]
            by_cases hf : run g' (query x y (pref ++ [false]) padLen) = true
            · rw [if_pos hf]
              exact ih (pref ++ [false]) (by simp; omega) ((hqRun false).mp hf)
            · rw [if_neg hf]
              cases suf with
              | nil => simpa using hsufR
              | cons b rest =>
                have hex : ∃ suf' : List Bool, ((pref ++ [b]) ++ suf').length ≤ lxy ∧
                    R (delimit x ++ y, (pref ++ [b]) ++ suf') = true :=
                  ⟨rest, by simpa [List.append_assoc] using hsufLen,
                    by simpa [List.append_assoc] using hsufR⟩
                have hrun := (hqRun b).mpr hex
                cases b
                · exact absurd hrun hf
                · exact absurd hrun ht
      exact hbuild_ok lxy [] (by simp) (by simpa only [List.nil_append] using hAllY y hy)
    · rw [if_neg hy]
  · -- Soundness
    rintro ⟨w, -, hAllY⟩
    rw [hL x]
    intro y hy
    have hy_le_q : y.length ≤ q.eval (delimit x ++ w).length := by
      have h1 : p.eval n ≤ q.eval n := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have h2 : n ≤ (delimit x ++ w).length := by
        simp only [List.length_append, length_delimit, n]
        omega
      exact hy.trans (h1.trans (eval_mono_nat q h2))
    have hSy := hAllY y hy_le_q
    dsimp only [S] at hSy
    rw [undelimit_delimit] at hSy
    dsimp only at hSy
    rw [if_pos hy] at hSy
    cases hdec : decCirc w with
    | none => rw [hdec] at hSy; cases hSy
    | some g =>
      rw [hdec] at hSy
      dsimp only at hSy
      refine ⟨build g x y padLen (p.eval (delimit x ++ y).length) [], ?_, hSy⟩
      have hbl := hbuild_len g x y padLen (p.eval (delimit x ++ y).length) []
      simpa using hbl

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1
