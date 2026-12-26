import OMAReductions.R_ComplexityTheory_P_ne_NP_R12_H1_R2
import Mathlib

-- Credit: @Zauberio

/-!
# Weak Pigeonhole / Collision-Finding (`PWPP ⊄ FP`) implies `PPP ⊄ FP`

This reduction formalizes the classical Papadimitriou (1994) / Jeřábek (2016) reduction from the
Weak Pigeonhole Principle / Collision-Finding search problem `PWPP` (`COLLISION` on shrinking
circuits `C : {0,1}^{2n} → {0,1}^n`) to `PPP` (`PIGEON`, `OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2.H2`).

Unlike `PIGEON` (`PPP`), where a circuit `C' : {0,1}^m → {0,1}^m` may be solved either by a zero
preimage `C'(u) = 0^m` or by a collision, `PWPP` takes a shrinking NAND circuit
`C : {0,1}^{2n} → {0,1}^n` (`n ≥ 1`) and requires two **distinct** `2n`-bit inputs `u ≠ v`
with `C(u) = C(v)` (no zero-preimage escape clause — the exact total search problem capturing
collision-resistant hash functions and integer factoring).

## Proof of `main`

Given an instance `x` encoding `(n, (gs, os))` with `n ≥ 1`, `g := gs.length`, and `L := 2n + g`:
1. Append a single constant-`true` NAND gate `(L, L)` to `gs`. On any `2n`-bit input `t`, the
   original wire table `ws` has length `L`, so `ws[L]? = none` (`false`) and the new wire `L`
   evaluates to `!(false && false) = true`.
2. Remap every output index `i ∈ os` equal to `L` to `L + 1` (still out-of-bounds `false`), so
   every original output wire evaluates identically on `ws' = ws ++ [true]`.
3. Form the `2n`-output circuit `C' = (gs ++ [(L, L)], L :: os_bumped ++ replicate (n - 1) L)`.
   For every `2n`-bit input `t`, `eval C' t = true :: eval C t ++ replicate (n - 1) true`.
4. Hence `eval C' u` is never `0^{2n}` (its first bit is `true`), so any `PPP` witness `(u, v)`
   for `C'` must satisfy `u ≠ v` and `eval C u = eval C v`, solving `PWPP` on `x`.

* `H1` (true, TM closure): composing a polynomial-time `PPP` solver `f` with the circuit-padding
  map `pwppToPpp` preserves `IsPolyTime`.
* `H2` (open core, `PWPP ⊄ FP`): no polynomial-time algorithm finds a collision `u ≠ v` with
  `C(u) = C(v)` for every shrinking NAND circuit `C : {0,1}^{2n} → {0,1}^n`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2_H2_R1

open ComplexityTheory

/-- Polynomial-time closure of the `PWPP → PPP` circuit-padding reduction: for every
polynomial-time solver `f : List Bool → List Bool`, composing `f` with the explicit map
`pwppToPpp` (appending a constant-`true` NAND gate `(2n + g, 2n + g)`, bumping output indices
equal to `2n + g` to `2n + g + 1`, and padding outputs to length `2n` with wire `2n + g`)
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
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encNats : List ℕ → List Bool := fun ns => ns.flatMap encUnary
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let encCirc : List (ℕ × ℕ) × List ℕ → List Bool :=
    fun c => encUnary c.1.length ++ encGates c.1 ++ encNats c.2
  let pwppToPpp : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
    | none => []
    | some (n, (gs, os)) =>
      if n = 0 then []
      else
        let L := 2 * n + gs.length
        let gs' := gs ++ [(L, L)]
        let os' := L :: os.map (fun i => if i = L then L + 1 else i) ++ List.replicate (n - 1) L
        encUnary (2 * n) ++ encCirc (gs', os')
  ∀ f : List Bool → List Bool, IsPolyTime f → IsPolyTime (fun x => f (pwppToPpp x))

/-- `PWPP ⊄ FP` (Weak Pigeonhole / Collision-Finding): no polynomial-time algorithm finds two
distinct `2n`-bit colliding inputs `u ≠ v` (`C u = C v`) for every shrinking NAND circuit
`C : {0,1}^{2n} → {0,1}^n`. -/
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
        let f := eval c
        let u := xw.2.take (2 * n); let v := xw.2.drop (2 * n)
        decide (xw.2.length = 4 * n) && decide (u ≠ v) && decide (f u = f v)
  ∀ g : List Bool → List Bool, IsPolyTime g → ∃ x : List Bool, R (x, g x) = false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2.H2 := by
  intro hComp hPWPP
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
  let encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]
  let encNats : List ℕ → List Bool := fun ns => ns.flatMap encUnary
  let encGates : List (ℕ × ℕ) → List Bool :=
    fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)
  let encCirc : List (ℕ × ℕ) × List ℕ → List Bool :=
    fun c => encUnary c.1.length ++ encGates c.1 ++ encNats c.2
  let pwppToPpp : List Bool → List Bool := fun x =>
    match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
    | none => []
    | some (n, (gs, os)) =>
      if n = 0 then []
      else
        let L := 2 * n + gs.length
        let gs' := gs ++ [(L, L)]
        let os' := L :: os.map (fun i => if i = L then L + 1 else i) ++ List.replicate (n - 1) L
        encUnary (2 * n) ++ encCirc (gs', os')
  have hunary_enc : ∀ k rest, unary (encUnary k ++ rest) = some (k, rest) := by
    intro k; induction k with
    | zero => intro rest; rfl
    | succ k ih =>
      intro rest
      change (unary (encUnary k ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest)
      rw [ih rest]; rfl
  have hnats_enc : ∀ ns rest, nats ns.length (encNats ns ++ rest) = some (ns, rest) := by
    intro ns; induction ns with
    | nil => intro rest; rfl
    | cons a as ih =>
      intro rest
      have hflat : encNats (a :: as) ++ rest = encUnary a ++ (encNats as ++ rest) := by
        dsimp only [encNats]; rw [List.flatMap_cons, List.append_assoc]
      rw [hflat]
      change (do let (a', bs) ← unary (encUnary a ++ (encNats as ++ rest))
                 let (as', bs) ← nats as.length bs
                 some (a' :: as', bs)) = some (a :: as, rest)
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some, ih rest]
  have hgates_enc : ∀ gs rest, gates gs.length (encGates gs ++ rest) = some (gs, rest) := by
    intro gs; induction gs with
    | nil => intro rest; rfl
    | cons p ps ih =>
      intro rest
      have hflat : encGates (p :: ps) ++ rest =
          encUnary p.1 ++ (encUnary p.2 ++ (encGates ps ++ rest)) := by
        dsimp only [encGates]; rw [List.flatMap_cons, List.append_assoc, List.append_assoc]
      rw [hflat]
      change (do let (a', bs) ← unary (encUnary p.1 ++ (encUnary p.2 ++ (encGates ps ++ rest)))
                 let (b', bs) ← unary bs
                 let (gs', bs) ← gates ps.length bs
                 some ((a', b') :: gs', bs)) = some (p :: ps, rest)
      rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hunary_enc]; simp only [Option.bind_some, ih rest]
  have hcirc_enc : ∀ gs os rest,
      circ os.length (encCirc (gs, os) ++ rest) = some ((gs, os), rest) := by
    intro gs os rest
    have hflat : encCirc (gs, os) ++ rest =
        encUnary gs.length ++ (encGates gs ++ (encNats os ++ rest)) := by
      dsimp only [encCirc]; rw [List.append_assoc, List.append_assoc]
    rw [hflat]
    change (do let (g, bs) ← unary (encUnary gs.length ++ (encGates gs ++ (encNats os ++ rest)))
               let (gs', bs) ← gates g bs
               let (os', bs) ← nats os.length bs
               some ((gs', os'), bs)) = some ((gs, os), rest)
    rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hgates_enc]; simp only [Option.bind_some]
    rw [hnats_enc]; rfl
  have hnats_len : ∀ k bs os rest, nats k bs = some (os, rest) → os.length = k := by
    intro k; induction k with
    | zero =>
      intro bs os rest h
      change some ([], bs) = some (os, rest) at h
      cases h; rfl
    | succ k ih =>
      intro bs os rest h
      change (do let (a, bs1) ← unary bs
                 let (as, bs2) ← nats k bs1
                 some (a :: as, bs2)) = some (os, rest) at h
      cases hu : unary bs with
      | none => rw [hu] at h; cases h
      | some p1 =>
        rw [hu] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
        cases hn : nats k p1.2 with
        | none => rw [hn] at h; cases h
        | some p2 =>
          rw [hn] at h; simp only [Option.bind_some] at h
          cases h
          simp only [List.length_cons, ih p1.2 p2.1 p2.2 hn]
  have hcirc_os_len : ∀ n bs gs os rest, circ n bs = some ((gs, os), rest) → os.length = n := by
    intro n bs gs os rest h
    change (do let (g, bs1) ← unary bs
               let (gs1, bs2) ← gates g bs1
               let (os1, bs3) ← nats n bs2
               some ((gs1, os1), bs3)) = some ((gs, os), rest) at h
    cases hu : unary bs with
    | none => rw [hu] at h; cases h
    | some p1 =>
      rw [hu] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hg : gates p1.1 p1.2 with
      | none => rw [hg] at h; cases h
      | some p2 =>
        rw [hg] at h; simp only [Option.bind_some] at h
        cases hn : nats n p2.2 with
        | none => rw [hn] at h; cases h
        | some p3 =>
          rw [hn] at h; simp only [Option.bind_some] at h
          cases h
          exact hnats_len n p2.2 p3.1 p3.2 hn
  have hfold_len : ∀ (gs : List (ℕ × ℕ)) (v : List Bool),
      (gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) v).length =
      v.length + gs.length := by
    intro gs; induction gs with
    | nil => intro v; simp
    | cons p ps ih =>
      intro v
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  have heval_pad : ∀ (n : ℕ) (gs : List (ℕ × ℕ)) (os : List ℕ) (t : List Bool),
      t.length = 2 * n →
      let L := 2 * n + gs.length
      let gs' := gs ++ [(L, L)]
      let os' := L :: os.map (fun i => if i = L then L + 1 else i) ++ List.replicate (n - 1) L
      eval (gs', os') t = true :: eval (gs, os) t ++ List.replicate (n - 1) true := by
    intro n gs os t ht
    dsimp only [eval]
    set ws := gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) t
    have hws_len : ws.length = 2 * n + gs.length := by
      dsimp only [ws]; rw [hfold_len, ht]
    set L := 2 * n + gs.length
    have hws_none : ws[L]? = none := List.getElem?_eq_none (by omega)
    have hws' : (gs ++ [(L, L)]).foldl
        (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) t = ws ++ [true] := by
      rw [List.foldl_append]; dsimp only [List.foldl_cons, List.foldl_nil]
      rw [hws_none]; rfl
    rw [hws']
    have hgetL : (ws ++ [true])[L]?.getD false = true := by
      rw [← hws_len, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hgetBump : ∀ i : ℕ,
        (ws ++ [true])[if i = L then L + 1 else i]?.getD false = ws[i]?.getD false := by
      intro i
      by_cases hlt : i < L
      · have hne : i ≠ L := by omega
        rw [if_neg hne, List.getElem?_append_left (by omega)]
      · by_cases heq : i = L
        · subst heq
          rw [if_pos rfl, List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by omega)]
        · rw [if_neg heq, List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by omega)]
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
      List.map_replicate, hgetL]
    congr 2
    apply List.map_congr_left
    intro i _
    exact hgetBump i
  intro f hf
  by_contra hAll
  push Not at hAll
  have hAllTrue : ∀ y : List Bool,
      (match do let (n, bs) ← unary y; let (c, _) ← circ n bs; some (n, c) with
       | none => (f y).isEmpty
       | some (n, c) =>
         if n = 0 then (f y).isEmpty
         else
           let u := (f y).take n; let v := (f y).drop n
           decide ((f y).length = 2 * n) &&
             (decide (eval c u = List.replicate n false) ||
               (decide (u ≠ v) && decide (eval c u = eval c v)))) = true := by
    intro y
    have hy := hAll y
    cases h : (match do let (n, bs) ← unary y; let (c, _) ← circ n bs; some (n, c) with
      | none => (f y).isEmpty
      | some (n, c) =>
        if n = 0 then (f y).isEmpty
        else
          let u := (f y).take n; let v := (f y).drop n
          decide ((f y).length = 2 * n) &&
            (decide (eval c u = List.replicate n false) ||
              (decide (u ≠ v) && decide (eval c u = eval c v))))
    · exact absurd h hy
    · rfl
  obtain ⟨x, hx⟩ := hPWPP (fun x => f (pwppToPpp x)) (hComp f hf)
  change (match do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c) with
    | none => (f (pwppToPpp x)).isEmpty
    | some (n, c) =>
      if n = 0 then (f (pwppToPpp x)).isEmpty
      else
        let u := (f (pwppToPpp x)).take (2 * n); let v := (f (pwppToPpp x)).drop (2 * n)
        decide ((f (pwppToPpp x)).length = 4 * n) && decide (u ≠ v) &&
          decide (eval c u = eval c v)) = false at hx
  cases hparse : (do let (n, bs) ← unary x; let (c, _) ← circ n bs; some (n, c)) with
  | none =>
    have hp : pwppToPpp x = [] := by dsimp only [pwppToPpp]; rw [hparse]
    have hy := hAllTrue []
    have hnone : (do let (n, bs) ← unary []; let (c, _) ← circ n bs; some (n, c)) = none := rfl
    rw [hnone] at hy; dsimp only at hy
    rw [hparse] at hx
    dsimp only at hx
    rw [hp, hy] at hx
    cases hx
  | some nc =>
    rcases nc with ⟨n, gs, os⟩
    rw [hparse] at hx
    dsimp only at hx
    by_cases hn0 : n = 0
    · rw [if_pos hn0] at hx
      have hp : pwppToPpp x = [] := by dsimp only [pwppToPpp]; rw [hparse]; simp [hn0]
      have hy := hAllTrue []
      have hnone : (do let (n, bs) ← unary []; let (c, _) ← circ n bs; some (n, c)) = none := rfl
      rw [hnone] at hy; dsimp only at hy
      rw [hp, hy] at hx
      cases hx
    · rw [if_neg hn0] at hx
      have hos_len : os.length = n := by
        cases hu : unary x with
        | none => rw [hu] at hparse; cases hparse
        | some p1 =>
          rw [hu] at hparse; simp only [Option.bind_eq_bind, Option.bind_some] at hparse
          cases hc : circ p1.1 p1.2 with
          | none => rw [hc] at hparse; cases hparse
          | some p2 =>
            rcases p2 with ⟨⟨gs2, os2⟩, rest2⟩
            rw [hc] at hparse; simp only [Option.bind_some] at hparse
            cases hparse
            exact hcirc_os_len p1.1 p1.2 gs os rest2 hc
      set L := 2 * n + gs.length
      set gs' := gs ++ [(L, L)]
      set os' := L :: os.map (fun i => if i = L then L + 1 else i) ++ List.replicate (n - 1) L
      have hp : pwppToPpp x = encUnary (2 * n) ++ encCirc (gs', os') := by
        dsimp only [pwppToPpp]; rw [hparse]; simp [hn0, L, gs', os']
      have hos'_len : os'.length = 2 * n := by
        dsimp only [os']; simp only [List.cons_append, List.length_cons, List.length_append,
          List.length_map, List.length_replicate, hos_len]; omega
      have hparse' :
          (do let (m, bs) ← unary (encUnary (2 * n) ++ encCirc (gs', os'))
              let (c', _) ← circ m bs
              some (m, c')) = some (2 * n, (gs', os')) := by
        rw [hunary_enc]; simp only [Option.bind_eq_bind, Option.bind_some]
        have hc' := hcirc_enc gs' os' []
        rw [List.append_nil, hos'_len] at hc'
        rw [hc']; rfl
      have hy := hAllTrue (pwppToPpp x)
      rw [hp, hparse'] at hy
      dsimp only at hy
      have h2n0 : 2 * n ≠ 0 := by omega
      rw [if_neg h2n0] at hy
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hy
      rcases hy with ⟨hlen, hzero | ⟨hne, heq'⟩⟩
      · have hu_len : ((f (encUnary (2 * n) ++ encCirc (gs', os'))).take (2 * n)).length = 2 * n := by
          rw [List.length_take]; omega
        have heval_u := heval_pad n gs os _ hu_len
        rw [heval_u] at hzero
        have hrep : List.replicate (2 * n) false = false :: List.replicate (2 * n - 1) false := by
          cases h2 : 2 * n with
          | zero => omega
          | succ m => simp [List.replicate_succ]
        rw [hrep] at hzero
        cases hzero
      · have hu_len : ((f (encUnary (2 * n) ++ encCirc (gs', os'))).take (2 * n)).length = 2 * n := by
          rw [List.length_take]; omega
        have hv_len : ((f (encUnary (2 * n) ++ encCirc (gs', os'))).drop (2 * n)).length = 2 * n := by
          rw [List.length_drop]; omega
        have heval_u := heval_pad n gs os _ hu_len
        have heval_v := heval_pad n gs os _ hv_len
        rw [heval_u, heval_v] at heq'
        have heq_app : eval (gs, os) ((f (encUnary (2 * n) ++ encCirc (gs', os'))).take (2 * n)) ++
            List.replicate (n - 1) true =
            eval (gs, os) ((f (encUnary (2 * n) ++ encCirc (gs', os'))).drop (2 * n)) ++
            List.replicate (n - 1) true := List.cons.inj heq' |>.2
        have heq_c := List.append_cancel_right heq_app
        have hlen4 : (f (encUnary (2 * n) ++ encCirc (gs', os'))).length = 4 * n := by omega
        rw [hp] at hx
        rw [decide_eq_true hlen4, decide_eq_true hne, decide_eq_true heq_c] at hx
        cases hx

end OMA.R_ComplexityTheory_P_ne_NP_R12_H1_R2_H2_R1
