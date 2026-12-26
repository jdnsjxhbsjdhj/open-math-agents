import OMAReductions.R_ComplexityTheory_P_ne_NP_R12
import Mathlib

-- Credit: @Zauberio

/-!
# PPAD (`End-of-the-Line`) implies `TFNP ⊄ FP`

This reduction formalizes Papadimitriou's canonical `PPAD` total search problem
`End-of-the-Line` (1994) and proves its totality (`PPAD ⊆ TFNP`) directly inside `main`.

An instance `x : List Bool` encodes a bit-length `n` (in unary) followed by two multi-output
NAND circuits `S, P : {0,1}^n → {0,1}^n` (each encoded as a gate count `g`, `g` pairs of
wire indices, and `n` output wire indices, all in unary). These define a directed matching
graph on `{0,1}^n` where `u → v` iff `u ≠ v ∧ S u = v ∧ P v = u`. Every vertex has
in-degree and out-degree in `{0, 1}`. If `0^n` is not a strict source, `0^n` is accepted;
otherwise any `w ≠ 0^n` with unequal in-degree and out-degree is accepted.

By a bijection between vertices with an outgoing edge and vertices with an incoming edge
(`u ↦ S u` with inverse `v ↦ P v`), both sets have equal cardinality. If `0^n` has an
outgoing edge and no incoming edge, some `w ≠ 0^n` must also have unequal degrees.
Thus the relation is total with witness length `≤ |x| ^ 1 + 1`.

* `H1` (provable): the `End-of-the-Line` NAND-circuit verifier is polynomial-time.
* `H2` (open core, `PPAD ⊄ FP`): no polynomial-time function solves `End-of-the-Line`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1

open ComplexityTheory

/-- The `End-of-the-Line` (`PPAD`) verifier on unary-encoded pairs of NAND circuits is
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
  let R : List Bool × List Bool → Bool := fun xw =>
    match do let (n, bs) ← unary xw.1; let (cS, bs) ← circ n bs; let (cP, _) ← circ n bs; some (n, cS, cP) with
    | none => xw.2.isEmpty
    | some (n, cS, cP) =>
      if n = 0 then xw.2.isEmpty
      else
        let S := eval cS; let P := eval cP; let z := List.replicate n false
        let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
        let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
        decide (xw.2.length = n) &&
          if xw.2 = z then !(out z && !inc z) else out xw.2 != inc xw.2
  IsPolyTime R

/-- `PPAD ⊄ FP`: no polynomial-time function solves `End-of-the-Line` on all NAND-circuit
instances. -/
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
    match do let (n, bs) ← unary xw.1; let (cS, bs) ← circ n bs; let (cP, _) ← circ n bs; some (n, cS, cP) with
    | none => xw.2.isEmpty
    | some (n, cS, cP) =>
      if n = 0 then xw.2.isEmpty
      else
        let S := eval cS; let P := eval cP; let z := List.replicate n false
        let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
        let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
        decide (xw.2.length = n) &&
          if xw.2 = z then !(out z && !inc z) else out xw.2 != inc xw.2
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
    match do let (n, bs) ← unary xw.1; let (cS, bs) ← circ n bs; let (cP, _) ← circ n bs; some (n, cS, cP) with
    | none => xw.2.isEmpty
    | some (n, cS, cP) =>
      if n = 0 then xw.2.isEmpty
      else
        let S := eval cS; let P := eval cP; let z := List.replicate n false
        let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
        let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
        decide (xw.2.length = n) &&
          if xw.2 = z then !(out z && !inc z) else out xw.2 != inc xw.2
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
  cases hparse : (do let (n, bs) ← unary x; let (cS, bs) ← circ n bs; let (cP, _) ← circ n bs; some (n, cS, cP)) with
  | none =>
    exact ⟨[], by simp, rfl⟩
  | some triple =>
    rcases triple with ⟨n, cS, cP⟩
    by_cases hn0 : n = 0
    · exact ⟨[], by simp, by simp [hn0]⟩
    · have hparse_eq := hparse
      cases hu : unary x with
      | none => rw [hu] at hparse_eq; cases hparse_eq
      | some p1 =>
        rw [hu] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
        cases hcS : circ p1.1 p1.2 with
        | none => rw [hcS] at hparse_eq; cases hparse_eq
        | some p2 =>
          rw [hcS] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
          cases hcP : circ p1.1 p2.2 with
          | none => rw [hcP] at hparse_eq; cases hparse_eq
          | some p3 =>
            rw [hcP] at hparse_eq; dsimp only [Bind.bind, Option.bind] at hparse_eq
            cases hparse_eq
            have hn_lt : p1.1 < x.length := hunary_le x p1.1 p1.2 hu
            have hSlen : ∀ u, (eval p2.1 u).length = p1.1 := fun u => by
              simp only [eval, List.length_map]
              exact hcirc_len p1.1 p1.2 p2.1 p2.2 hcS
            have hPlen : ∀ u, (eval p3.1 u).length = p1.1 := fun u => by
              simp only [eval, List.length_map]
              exact hcirc_len p1.1 p2.2 p3.1 p3.2 hcP
            let S := eval p2.1
            let P := eval p3.1
            let z := List.replicate p1.1 false
            let out := fun u => decide (S u ≠ u) && decide (P (S u) = u)
            let inc := fun u => decide (P u ≠ u) && decide (S (P u) = u)
            by_cases hsrc : out z = true ∧ inc z = false
            · -- `0^n` is a strict source; find another unbalanced vertex by bijection.
              let ofL : List Bool → (Fin p1.1 → Bool) := fun l i => l[i.val]?.getD false
              have hto_of : ∀ l : List Bool, l.length = p1.1 → List.ofFn (ofL l) = l := by
                intro l hl
                apply List.ext_getElem (by simp [hl])
                intro i h1 h2
                simp [ofL, List.getElem_ofFn, List.getElem?_eq_getElem h2]
              have hof_to : ∀ u : Fin p1.1 → Bool, ofL (List.ofFn u) = u := by
                intro u; funext i
                simp [ofL]
              let A : Finset (Fin p1.1 → Bool) := Finset.univ.filter (fun u => out (List.ofFn u) = true)
              let B : Finset (Fin p1.1 → Bool) := Finset.univ.filter (fun u => inc (List.ofFn u) = true)
              have hAB : A.card = B.card := by
                refine Finset.card_bij (fun u _ => ofL (S (List.ofFn u))) ?_ ?_ ?_
                · intro u hu
                  have hout : out (List.ofFn u) = true := (Finset.mem_filter.mp hu).2
                  have h1 : S (List.ofFn u) ≠ List.ofFn u := by
                    simp only [out, Bool.and_eq_true, decide_eq_true_eq] at hout; exact hout.1
                  have h2 : P (S (List.ofFn u)) = List.ofFn u := by
                    simp only [out, Bool.and_eq_true, decide_eq_true_eq] at hout; exact hout.2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [hto_of _ (hSlen _)]
                  simp only [inc, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by rw [h2]; exact h1.symm, by rw [h2]⟩
                · intro u1 hu1 u2 hu2 heq
                  have h2_1 : P (S (List.ofFn u1)) = List.ofFn u1 := by
                    have h := (Finset.mem_filter.mp hu1).2
                    simp only [out, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
                  have h2_2 : P (S (List.ofFn u2)) = List.ofFn u2 := by
                    have h := (Finset.mem_filter.mp hu2).2
                    simp only [out, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
                  have hSeq : S (List.ofFn u1) = S (List.ofFn u2) := by
                    rw [← hto_of (S (List.ofFn u1)) (hSlen _), heq, hto_of (S (List.ofFn u2)) (hSlen _)]
                  have hLeq : List.ofFn u1 = List.ofFn u2 := by
                    rw [← h2_1, hSeq, h2_2]
                  rw [← hof_to u1, hLeq, hof_to u2]
                · intro v hv
                  have hinc : inc (List.ofFn v) = true := (Finset.mem_filter.mp hv).2
                  have h1 : P (List.ofFn v) ≠ List.ofFn v := by
                    simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at hinc; exact hinc.1
                  have h2 : S (P (List.ofFn v)) = List.ofFn v := by
                    simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at hinc; exact hinc.2
                  refine ⟨ofL (P (List.ofFn v)), ?_, ?_⟩
                  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [hto_of _ (hPlen _)]
                    simp only [out, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨by rw [h2]; exact h1.symm, by rw [h2]⟩
                  · rw [hto_of _ (hPlen _), h2, hof_to]
              let zV : Fin p1.1 → Bool := fun _ => false
              have hzV_to : List.ofFn zV = z := by
                apply List.ext_getElem (by simp [z])
                intro i h1 h2; simp [zV, z]
              have hzA : zV ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzV_to]; exact hsrc.1⟩
              have hzB : zV ∉ B := by
                intro h
                have := (Finset.mem_filter.mp h).2
                rw [hzV_to, hsrc.2] at this
                exact Bool.noConfusion this
              have hex : ∃ u : Fin p1.1 → Bool, u ≠ zV ∧ out (List.ofFn u) ≠ inc (List.ofFn u) := by
                by_contra hall
                push Not at hall
                have heqAB : A.erase zV = B := by
                  ext u
                  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
                  constructor
                  · rintro ⟨hne, hout⟩
                    rw [← hall u hne]; exact hout
                  · intro hinc
                    have hne : u ≠ zV := fun h => hzB (by subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
                    exact ⟨hne, by rw [hall u hne]; exact hinc⟩
                have hcard := Finset.card_erase_add_one hzA
                rw [heqAB, hAB] at hcard
                omega
              obtain ⟨u, hne, hdiff⟩ := hex
              refine ⟨List.ofFn u, by simp; omega, ?_⟩
              have hne_z : List.ofFn u ≠ List.replicate p1.1 false :=
                fun h => hne (by rw [← hof_to u, show List.ofFn u = z from h, ← hzV_to, hof_to])
              simp only [hn0, ↓reduceIte, List.length_ofFn, decide_true, Bool.true_and]
              rw [if_neg hne_z]
              exact bne_iff_ne.mpr hdiff
            · -- `0^n` is not a strict source, so `0^n` itself is a witness.
              refine ⟨z, by simp [z]; omega, ?_⟩
              simp only [hn0, ↓reduceIte, z, List.length_replicate, decide_true, Bool.true_and]
              change (!(out z && !inc z)) = true
              cases ho : out z <;> cases hi : inc z
              · rfl
              · rfl
              · exact False.elim (hsrc ⟨ho, hi⟩)
              · rfl

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R1
