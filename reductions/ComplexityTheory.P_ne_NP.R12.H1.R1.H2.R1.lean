import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R1
import Mathlib

-- Credit: @Zauberio

/-!
# `EOPL ∉ FP` (`CLS = PPAD ∩ PLS`) implies `End-of-the-Line ∉ FP` (`PPAD ⊄ FP`)

This reduction formalizes the containment `EOPL ⊆ PPAD` (Hubáček–Yogev 2017; Fearnley–Gordon–
Mehta–Savani 2020; Fearnley–Goldberg–Hollender–Savani, STOC 2021: `CLS = PPAD ∩ PLS`), reducing
Papadimitriou's canonical `PPAD`-complete problem `End-of-the-Line`
(`OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1.H2`) to the canonical `CLS`-complete problem
`End-of-Potential-Line` (`EOPL`).

An instance `x : List Bool` of `EOPL` encodes a bit-length `n ≥ 1` (in unary) followed by three
`n`-input, `n`-output NAND circuits `S, P, V : {0,1}^n → {0,1}^n` (successor, predecessor, and
potential). Define raw matching edges `u → v` iff `u ≠ v ∧ S u = v ∧ P v = u`, and potential-
monotone edges `u →_V v` iff `u → v ∧ val (V u) < val (V v)`. A witness `w ∈ {0,1}^n` is a valid
`EOPL` solution iff:
* `w = 0^n` and `0^n` is not a strict source of `→_V` (`!(outV 0^n && !incV 0^n)`), or
* `w ≠ 0^n` and either `w` is an end of a potential line (`outV w != incV w`) or `(w, S w)` is a
  raw edge violating strict potential increase (`out w ∧ val (V (S w)) ≤ val (V w)`).

## Proof of `main`

Because the `End-of-the-Line` parser in `R12.H1.R1` ignores trailing bits after `(n, S, P)`, any
valid `EOPL` instance `x = (n, S, P, V)` is simultaneously a valid `End-of-the-Line` instance for
`(n, S, P)`. Suppose `f ∈ FP` solves `End-of-the-Line` on all inputs. Given `x = (n, S, P, V)`:
1. Compute `w := f x` (so `|w| = n` and `w` is an `End-of-the-Line` solution for `(S, P)`).
2. If `w` has an incoming raw edge from `pw := P w` that violates potential monotonicity
   (`pw ≠ w ∧ S pw = w ∧ val (V w) ≤ val (V pw)`), output `pw`; then `out pw = true`, `S pw = w`,
   and `val (V (S pw)) ≤ val (V pw)`, so `pw` is a valid `EOPL` solution (whether `pw = 0^n` or
   `pw ≠ 0^n`).
3. Otherwise `inc w = incV w`. Every remaining `End-of-the-Line` witness `w` is directly a valid
   `EOPL` solution (bad origin `0^n`, non-origin `→_V` endpoint, or potential violation `(w, S w)`).
4. Applying `H1` places `EOPL ∈ FP`, contradicting `H2` (`EOPL ∉ FP`).

* `H1` (true, TM closure): running `f x` and evaluating `cP`, `cS`, `cV` on `w` and `P w` to
  choose between `P w` and `w` preserves `IsPolyTime`.
* `H2` (open core, `EOPL ∉ FP` / `CLS ⊄ FP`): no polynomial-time function solves
  `End-of-Potential-Line` on all instances.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1

open ComplexityTheory

/-- Polynomial-time post-processing closure for `EOPL ≤_m^p End-of-the-Line`: given any
polynomial-time function `f`, parsing `(n, cS, cP, cV)` from `x`, computing `w := f x`, and
returning `pw := eval cP w` whenever `w` has a non-increasing incoming edge from `pw` (else `w`)
preserves `IsPolyTime`. -/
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
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun x =>
      match do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, bs) ← circ n bs
               let (cV, _) ← circ n bs; some (n, cS, cP, cV) with
      | none => []
      | some (n, cS, cP, cV) =>
        if n = 0 then []
        else
          let w := f x
          if w.length = n then
            let pw := eval cP w
            if decide (pw ≠ w) && decide (eval cS pw = w) &&
               decide (val (eval cV w) ≤ val (eval cV pw)) then pw
            else w
          else [])

/-- `EOPL ∉ FP` (`CLS = PPAD ∩ PLS ⊄ FP`): no polynomial-time function solves
`End-of-Potential-Line` on all `(n, S, P, V)` NAND-circuit instances. -/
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
    match do let (n, bs) ← unary xw.1; let (cS, bs) ← circ n bs; let (cP, bs) ← circ n bs
             let (cV, _) ← circ n bs; some (n, cS, cP, cV) with
    | none => xw.2.isEmpty
    | some (n, cS, cP, cV) =>
      if n = 0 then xw.2.isEmpty
      else
        let S := eval cS; let P := eval cP; let V := eval cV; let z := List.replicate n false
        let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
        let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
        let outV := fun u => out u && decide (val (V u) < val (V (S u)))
        let incV := fun u => inc u && decide (val (V (P u)) < val (V u))
        decide (xw.2.length = n) &&
          if xw.2 = z then !(outV z && !incV z)
          else (outV xw.2 != incV xw.2) || (out xw.2 && decide (val (V (S xw.2)) ≤ val (V xw.2)))
  ∀ g : List Bool → List Bool, IsPolyTime g → ∃ x : List Bool, R (x, g x) = false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1.H2 := by
  intro hPost hEOPL f hf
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
  have hnats_len : ∀ (n : ℕ) (bs : List Bool) (os : List ℕ) (rest : List Bool),
      nats n bs = some (os, rest) → os.length = n := by
    intro n; induction n with
    | zero =>
      intro bs os rest h
      change some ([], bs) = some (os, rest) at h
      cases h; rfl
    | succ k ih =>
      intro bs os rest h
      change (do let (a, bs1) ← unary bs; let (as, bs2) ← nats k bs1; some (a :: as, bs2)) =
        some (os, rest) at h
      cases h1 : unary bs with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
        cases h2 : nats k p1.2 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2] at h; simp only [Option.bind_some] at h
          cases h; simp only [List.length_cons, ih p1.2 p2.1 p2.2 h2]
  have hcirc_out_len : ∀ (n : ℕ) (bs : List Bool) (c : List (ℕ × ℕ) × List ℕ) (rest : List Bool),
      circ n bs = some (c, rest) → c.2.length = n := by
    intro n bs c rest h
    dsimp only [circ] at h
    cases h1 : unary bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : gates p1.1 p1.2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : nats n p2.2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h; exact hnats_len n p2.2 p3.1 p3.2 h3
  by_contra hAll
  push Not at hAll
  have hPPAD : ∀ x : List Bool,
      (match do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, _) ← circ n bs; some (n, cS, cP) with
       | none => (f x).isEmpty
       | some (n, cS, cP) =>
         if n = 0 then (f x).isEmpty
         else
           let S := eval cS; let P := eval cP; let z := List.replicate n false
           let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
           let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
           decide ((f x).length = n) &&
             if f x = z then !(out z && !inc z) else out (f x) != inc (f x)) = true := by
    intro x
    exact Bool.eq_true_of_not_eq_false (hAll x)
  let g : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, bs) ← circ n bs
             let (cV, _) ← circ n bs; some (n, cS, cP, cV) with
    | none => []
    | some (n, cS, cP, cV) =>
      if n = 0 then []
      else
        let w := f x
        if w.length = n then
          let pw := eval cP w
          if decide (pw ≠ w) && decide (eval cS pw = w) &&
             decide (val (eval cV w) ≤ val (eval cV pw)) then pw
          else w
        else []
  obtain ⟨x, hx⟩ := hEOPL g (hPost f hf)
  change (match do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, bs) ← circ n bs
                   let (cV, _) ← circ n bs; some (n, cS, cP, cV) with
          | none => (g x).isEmpty
          | some (n, cS, cP, cV) =>
            if n = 0 then (g x).isEmpty
            else
              let S := eval cS; let P := eval cP; let V := eval cV; let z := List.replicate n false
              let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
              let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
              let outV := fun u => out u && decide (val (V u) < val (V (S u)))
              let incV := fun u => inc u && decide (val (V (P u)) < val (V u))
              decide ((g x).length = n) &&
                if g x = z then !(outV z && !incV z)
                else (outV (g x) != incV (g x)) ||
                     (out (g x) && decide (val (V (S (g x))) ≤ val (V (g x))))) = false at hx
  have hpp := hPPAD x
  cases huN : unary x with
  | none =>
    simp [g, huN] at hx
  | some pN =>
    rcases pN with ⟨n, bs1⟩
    simp only [huN, Option.bind_eq_bind, Option.bind_some] at hx hpp
    cases hcS : circ n bs1 with
    | none =>
      simp [g, huN, hcS] at hx
    | some pS =>
      rcases pS with ⟨cS, bs2⟩
      simp only [hcS, Option.bind_some] at hx hpp
      cases hcP : circ n bs2 with
      | none =>
        simp [g, huN, hcS, hcP] at hx
      | some pP =>
        rcases pP with ⟨cP, bs3⟩
        simp only [hcP, Option.bind_some] at hx hpp
        cases hcV : circ n bs3 with
        | none =>
          simp [g, huN, hcS, hcP, hcV] at hx
        | some pV =>
          rcases pV with ⟨cV, bs4⟩
          simp only [hcV, Option.bind_some] at hx
          by_cases hn0 : n = 0
          · simp only [hn0, ite_true] at hx
            have hgx0 : g x = [] := by
              dsimp only [g]
              rw [huN]; simp only [Option.bind_eq_bind, Option.bind_some]
              rw [hcS]; simp only [Option.bind_some]
              rw [hcP]; simp only [Option.bind_some]
              rw [hcV]; simp only [Option.bind_some, hn0, ite_true]
            rw [hgx0] at hx; cases hx
          · simp only [hn0, ite_false] at hx hpp
            rw [Bool.and_eq_true, decide_eq_true_eq] at hpp
            rcases hpp with ⟨hw_len, hw_cond⟩
            set w := f x
            set S := eval cS
            set P := eval cP
            set V := eval cV
            set z := List.replicate n false
            have hpw_len : (P w).length = n := by
              dsimp only [P, eval]
              rw [List.length_map]
              exact hcirc_out_len n bs2 cP bs3 hcP
            have hgx : g x =
                if decide (P w ≠ w) && decide (S (P w) = w) && decide (val (V w) ≤ val (V (P w))) then
                  P w
                else w := by
              dsimp only [g]
              simp only [huN, hcS, hcP, hcV, Option.bind_eq_bind, Option.bind_some, hn0, ite_false,
                hw_len, ite_true, w, P, S, V]
            rw [hgx] at hx
            by_cases hbad :
                (decide (P w ≠ w) && decide (S (P w) = w) && decide (val (V w) ≤ val (V (P w)))) = true
            · rw [if_pos hbad] at hx
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
              rcases hbad with ⟨⟨hPne, hSP⟩, hVle⟩
              have hout_pw : (decide (S (P w) ≠ P w) && decide (P (S (P w)) = P w)) = true := by
                rw [hSP, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨Ne.symm hPne, rfl⟩
              have hnotlt_pw : decide (val (V (P w)) < val (V (S (P w)))) = false := by
                rw [hSP, decide_eq_false_iff_not]; omega
              have hle_pw : decide (val (V (S (P w))) ≤ val (V (P w))) = true := by
                rw [hSP, decide_eq_true_eq]; exact hVle
              simp only [hpw_len, decide_true, Bool.true_and] at hx
              by_cases hpwz : P w = z
              · rw [if_pos hpwz] at hx
                rw [hpwz] at hnotlt_pw
                rw [hnotlt_pw] at hx; simp at hx
              · rw [if_neg hpwz] at hx
                rw [hout_pw, hle_pw] at hx; simp at hx
            · rw [if_neg hbad] at hx
              simp only [hw_len, decide_true, Bool.true_and] at hx
              have hincV_eq :
                  ((decide (P w ≠ w) && decide (S (P w) = w)) && decide (val (V (P w)) < val (V w))) =
                  (decide (P w ≠ w) && decide (S (P w) = w)) := by
                cases hinc : (decide (P w ≠ w) && decide (S (P w) = w)) with
                | false => rfl
                | true =>
                  simp only [Bool.true_and, decide_eq_true_eq]
                  by_contra hnotlt
                  apply hbad
                  rw [hinc, Bool.true_and, decide_eq_true_eq]
                  omega
              by_cases hwz : w = z
              · rw [if_pos hwz] at hx hw_cond
                rw [hwz] at hincV_eq
                rw [hincV_eq] at hx
                cases houtz : (decide (S z ≠ z) && decide (P (S z) = z)) <;>
                cases hincz : (decide (P z ≠ z) && decide (S (P z) = z)) <;>
                  (rw [houtz, hincz] at hx hw_cond; simp at hx hw_cond)
              · rw [if_neg hwz] at hx hw_cond
                rw [hincV_eq] at hx
                cases houtw : (decide (S w ≠ w) && decide (P (S w) = w)) with
                | false =>
                  cases hincw : (decide (P w ≠ w) && decide (S (P w) = w)) with
                  | false =>
                    rw [houtw, hincw] at hw_cond; simp at hw_cond
                  | true =>
                    rw [houtw, hincw] at hx; simp at hx
                | true =>
                  cases hincw : (decide (P w ≠ w) && decide (S (P w) = w)) with
                  | false =>
                    cases hlt : decide (val (V w) < val (V (S w))) with
                    | true =>
                      rw [houtw, hincw, hlt] at hx; simp at hx
                    | false =>
                      have hle : decide (val (V (S w)) ≤ val (V w)) = true := by
                        rw [decide_eq_false_iff_not] at hlt
                        rw [decide_eq_true_eq]; omega
                      rw [houtw, hincw, hlt, hle] at hx; simp at hx
                  | true =>
                    rw [houtw, hincw] at hw_cond; simp at hw_cond

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1_H2_R1
