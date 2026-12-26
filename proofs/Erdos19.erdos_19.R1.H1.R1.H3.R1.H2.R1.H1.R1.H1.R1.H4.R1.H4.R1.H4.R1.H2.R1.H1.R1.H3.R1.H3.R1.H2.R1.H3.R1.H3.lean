import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
# Proof of `H2.R1.H3.R1.H3` (`|P| = 6`, `S 6` meets every big color, `(S 6 ∩ P).Nonempty`)

Closes all configurations with `|L_3| = 13`, `Δ_3 = 4`, `n_0 ≤ 2`, `[6,6,6,6,6,6,3]` `7`-coloring,
`|P| = 6`, `∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty`, and `(S 6 ∩ P).Nonempty`.
Uses a pure-GMP greedy witness generator with compact fallback `WTree` tables verified by
`decide +kernel` across Subcase A (`∑_{v ∈ P \ {v_0}} hit(v, 6) ≥ 2`) and
Subcase B (`∑_{v ∈ P \ {v_0}} hit(v, 6) ≤ 1`).
-/

namespace E19H2R1H3R1H3

open Finset
open E19BatchAEngine E19H1Infra E19H1Closers1

-- ============================================================================
-- Pure-GMP greedy + tiny WTree kernel checker for H3 (|P|=6, hall, |S6 cap P|=1)
-- ============================================================================

private inductive WTree
  | L (v : ℕ)
  | N (k : ℕ) (l r : WTree)

open WTree

private def WTree.get : WTree → ℕ → ℕ
  | L v, _ => v
  | N k l r, x => if Nat.blt x k then l.get x else r.get x

private def pow2 (t : ℕ) : ℕ :=
  match t with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32

private def bitAt (m t : ℕ) : Bool := Nat.beq ((m / pow2 t) % 2) 1

private def pop6 (a : ℕ) : ℕ :=
  (a % 2) + ((a / 2) % 2) + ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)

private def fut6 (a t : ℕ) : ℕ :=
  match t with
  | 0 => ((a / 2) % 2) + ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 1 => ((a / 4) % 2) + ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 2 => ((a / 8) % 2) + ((a / 16) % 2) + ((a / 32) % 2)
  | 3 => ((a / 16) % 2) + ((a / 32) % 2)
  | 4 => (a / 32) % 2
  | _ => 0

private def u0Of (k : ℕ) : ℕ := match k with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 16 | _ => 32
private def d0Of (k : ℕ) : ℕ := if Nat.beq k 0 then 1 else 2

private def uROf (k : ℕ) : ℕ :=
  match k with
  | 0 => 32 | 1 => 16 | 2 => 8 | 3 => 4 | 4 => 2 | 5 => 1 | 6 => 48
  | 7 => 40 | 8 => 36 | 9 => 34 | 10 => 33 | 11 => 24 | 12 => 20 | 13 => 18
  | 14 => 17 | 15 => 12 | 16 => 10 | 17 => 9 | 18 => 6 | 19 => 5
  | _ => 3

private def dROf (k : ℕ) : ℕ := if Nat.blt k 6 then 1 else 2

private def cw0Of (k : ℕ) : ℕ := match k with | 0 => 0 | 1 => 1 | 2 => 16 | 3 => 256 | 4 => 4096 | 5 => 65536 | _ => 1048576

private def cwROf (k : ℕ) : ℕ :=
  match k with
  | 0 => 1048576 | 1 => 65536 | 2 => 4096 | 3 => 256 | 4 => 16
  | 5 => 1 | 6 => 1114112 | 7 => 1052672 | 8 => 1048832 | 9 => 1048592
  | 10 => 1048577 | 11 => 69632 | 12 => 65792 | 13 => 65552 | 14 => 65537
  | 15 => 4352 | 16 => 4112 | 17 => 4097 | 18 => 272 | 19 => 257
  | _ => 17

private def cwValidH3 (cw u0 : ℕ) : Bool :=
  let c0 := cw % 16
  let c1 := (cw / 16) % 16
  let c2 := (cw / 256) % 16
  let c3 := (cw / 4096) % 16
  let c4 := (cw / 65536) % 16
  let c5 := cw / 1048576
  Nat.ble c0 c1 && Nat.ble c1 c2 && Nat.ble c2 c3 && Nat.ble c3 c4 && Nat.ble c4 c5 &&
  (bitAt u0 0 || Nat.blt c0 6) && (bitAt u0 1 || Nat.blt c1 6) &&
  (bitAt u0 2 || Nat.blt c2 6) && (bitAt u0 3 || Nat.blt c3 6) &&
  (bitAt u0 4 || Nat.blt c4 6) && (bitAt u0 5 || Nat.blt c5 6)

private def has5PairAux (u0 u1 u2 u3 u4 u5 c1 c2 : ℕ) : Bool :=
  let hit (u : ℕ) : ℕ := if bitAt u c1 && bitAt u c2 then 1 else 0
  Nat.ble 5 (hit u0 + hit u1 + hit u2 + hit u3 + hit u4 + hit u5)

private def has5Pair (u0 u1 u2 u3 u4 u5 : ℕ) : Bool :=
  has5PairAux u0 u1 u2 u3 u4 u5 0 1 || has5PairAux u0 u1 u2 u3 u4 u5 0 2 ||
  has5PairAux u0 u1 u2 u3 u4 u5 0 3 || has5PairAux u0 u1 u2 u3 u4 u5 0 4 ||
  has5PairAux u0 u1 u2 u3 u4 u5 0 5 || has5PairAux u0 u1 u2 u3 u4 u5 1 2 ||
  has5PairAux u0 u1 u2 u3 u4 u5 1 3 || has5PairAux u0 u1 u2 u3 u4 u5 1 4 ||
  has5PairAux u0 u1 u2 u3 u4 u5 1 5 || has5PairAux u0 u1 u2 u3 u4 u5 2 3 ||
  has5PairAux u0 u1 u2 u3 u4 u5 2 4 || has5PairAux u0 u1 u2 u3 u4 u5 2 5 ||
  has5PairAux u0 u1 u2 u3 u4 u5 3 4 || has5PairAux u0 u1 u2 u3 u4 u5 3 5 ||
  has5PairAux u0 u1 u2 u3 u4 u5 4 5

private def idx6 (k0 k1 k2 k3 k4 k5 : ℕ) : ℕ :=
  ((((k0 * 21 + k1) * 21 + k2) * 21 + k3) * 21 + k4) * 21 + k5

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

private def skipIf (b : Bool) (c : Bool) : Bool := if b then true else c

private def perm18 (pid t : ℕ) : ℕ :=
  match pid with
  | 0 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
  | 1 => match t with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0
  | 2 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
  | 3 => match t with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0
  | 4 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | _ => 3
  | 5 => match t with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 2 | 4 => 1 | _ => 0
  | 6 => match t with | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
  | 7 => match t with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 5
  | 8 => match t with | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 4
  | 9 => match t with | 0 => 5 | 1 => 4 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3
  | 10 => match t with | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3
  | 11 => match t with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
  | 12 => match t with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0
  | 13 => match t with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 5 | _ => 0
  | 14 => match t with | 0 => 5 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 0
  | 15 => match t with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | _ => 0
  | 16 => match t with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 0 | _ => 1
  | _ => match t with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | _ => 1

-- Pure-GMP schedule checker for k = 7 (6 big rounds t = 0..5)
private def stairOk6 (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let cnt (k : ℕ) : ℕ :=
    (if b0 && Nat.ble s0 k then 1 else 0) + (if b1 && Nat.ble s1 k then 1 else 0) +
    (if b2 && Nat.ble s2 k then 1 else 0) + (if b3 && Nat.ble s3 k then 1 else 0) +
    (if b4 && Nat.ble s4 k then 1 else 0) + (if b5 && Nat.ble s5 k then 1 else 0)
  Nat.beq (cnt 0) 0 && Nat.ble (cnt 1) 1 && Nat.ble (cnt 2) 2 &&
  Nat.ble (cnt 3) 3 && Nat.ble (cnt 4) 4 && Nat.ble (cnt 5) 5

private def dScH3 (s : ℕ) : ℕ :=
  match s with | 0 => 65536 | 1 => 4681 | 2 => 4680 | 3 => 4672 | 4 => 4608 | 5 => 4096 | _ => 0

private def stairOk6Fast (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let acc := (if b0 then dScH3 s0 else 0) + (if b1 then dScH3 s1 else 0) + (if b2 then dScH3 s2 else 0) +
             (if b3 then dScH3 s3 else 0) + (if b4 then dScH3 s4 else 0) + (if b5 then dScH3 s5 else 0)
  Nat.blt acc 65536 && Nat.ble (acc % 8) 1 && Nat.ble ((acc / 8) % 8) 2 &&
  Nat.ble ((acc / 64) % 8) 3 && Nat.ble ((acc / 512) % 8) 4 && Nat.ble (acc / 4096) 5

private def roundOkH3 (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (perm : ℕ → ℕ) (bon : ℕ → ℕ → ℕ) (t : ℕ) : Bool :=
  let c := perm t
  let b0 := bitAt a0 t; let b1 := bitAt a1 t; let b2 := bitAt a2 t
  let b3 := bitAt a3 t; let b4 := bitAt a4 t; let b5 := bitAt a5 t
  (!b0 || !bitAt u0 c) && (!b1 || !bitAt u1 c) && (!b2 || !bitAt u2 c) &&
  (!b3 || !bitAt u3 c) && (!b4 || !bitAt u4 c) && (!b5 || !bitAt u5 c) &&
  stairOk6Fast b0 b1 b2 b3 b4 b5
    (bs0 + fut6 a0 t + bon 0 c) (bs1 + fut6 a1 t + bon 1 c)
    (bs2 + fut6 a2 t + bon 2 c) (bs3 + fut6 a3 t + bon 3 c)
    (bs4 + fut6 a4 t + bon 4 c) (bs5 + fut6 a5 t + bon 5 c)

private def checkSchedH3 (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (wit : ℕ) : Bool :=
  let a0 := wit % 64; let a1 := (wit / 64) % 64; let a2 := (wit / 4096) % 64
  let a3 := (wit / 262144) % 64; let a4 := (wit / 16777216) % 64; let a5 := (wit / 1073741824) % 64
  let pid := wit / 68719476736
  let perm := perm18 pid
  Nat.beq (pop6 a0) n0 && Nat.beq (pop6 a1) n1 && Nat.beq (pop6 a2) n2 &&
  Nat.beq (pop6 a3) n3 && Nat.beq (pop6 a4) n4 && Nat.beq (pop6 a5) n5 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 0 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 1 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 2 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 3 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 4 &&
  roundOkH3 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 5

-- ============================================================================
-- Pure-GMP fixnum greedy witness generator (zero backtracking, zero lists!)
-- ============================================================================
private def deltaSc (sc : ℕ) : ℕ :=
  match sc with
  | 1 => 4681 | 2 => 4680 | 3 => 4672 | 4 => 4608 | 5 => 4096 | _ => 0

private def canAddSc (r sc : ℕ) : Bool :=
  match sc with
  | 0 => false
  | 1 => Nat.beq (r % 8) 0 && Nat.blt ((r / 8) % 8) 2 && Nat.blt ((r / 64) % 8) 3 &&
         Nat.blt ((r / 512) % 8) 4 && Nat.blt (r / 4096) 5
  | 2 => Nat.blt ((r / 8) % 8) 2 && Nat.blt ((r / 64) % 8) 3 &&
         Nat.blt ((r / 512) % 8) 4 && Nat.blt (r / 4096) 5
  | 3 => Nat.blt ((r / 64) % 8) 3 && Nat.blt ((r / 512) % 8) 4 && Nat.blt (r / 4096) 5
  | 4 => Nat.blt ((r / 512) % 8) 4 && Nat.blt (r / 4096) 5
  | 5 => Nat.blt (r / 4096) 5
  | _ => true

private def getR (r0 r1 r2 r3 r4 r5 t : ℕ) : ℕ :=
  match t with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | _ => r5

private def maskOk (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 m : ℕ) : Bool :=
  let okT (t : ℕ) : Bool :=
    if bitAt m t then
      !bitAt u (perm t) && canAddSc (getR r0 r1 r2 r3 r4 r5 t) (bs + fut6 m t + boni (perm t))
    else true
  okT 0 && okT 1 && okT 2 && okT 3 && okT 4 && okT 5

-- Pre-enumerated sorted masks of popcount 1, 2, 3, 4, 5 (in lex order of round indices!)
private def pick1 (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 1 then 1
  else if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 2 then 2
  else if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 4 then 4
  else if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 8 then 8
  else if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 16 then 16
  else if maskOk u bs perm boni r0 r1 r2 r3 r4 r5 32 then 32
  else 0

private def pick2 (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  let chk (m : ℕ) := maskOk u bs perm boni r0 r1 r2 r3 r4 r5 m
  if chk 3 then 3 else if chk 5 then 5 else if chk 9 then 9 else if chk 17 then 17 else if chk 33 then 33
  else if chk 6 then 6 else if chk 10 then 10 else if chk 18 then 18 else if chk 34 then 34
  else if chk 12 then 12 else if chk 20 then 20 else if chk 36 then 36
  else if chk 24 then 24 else if chk 40 then 40 else if chk 48 then 48 else 0

private def pick3 (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  let chk (m : ℕ) := maskOk u bs perm boni r0 r1 r2 r3 r4 r5 m
  if chk 7 then 7 else if chk 11 then 11 else if chk 19 then 19 else if chk 35 then 35
  else if chk 13 then 13 else if chk 21 then 21 else if chk 37 then 37
  else if chk 25 then 25 else if chk 41 then 41 else if chk 49 then 49
  else if chk 14 then 14 else if chk 22 then 22 else if chk 38 then 38
  else if chk 26 then 26 else if chk 42 then 42 else if chk 50 then 50
  else if chk 28 then 28 else if chk 44 then 44 else if chk 52 then 52
  else if chk 56 then 56 else 0

private def pick4 (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  let chk (m : ℕ) := maskOk u bs perm boni r0 r1 r2 r3 r4 r5 m
  if chk 15 then 15 else if chk 23 then 23 else if chk 39 then 39
  else if chk 27 then 27 else if chk 43 then 43 else if chk 51 then 51
  else if chk 29 then 29 else if chk 45 then 45 else if chk 53 then 53 else if chk 57 then 57
  else if chk 30 then 30 else if chk 46 then 46 else if chk 54 then 54 else if chk 58 then 58
  else if chk 60 then 60 else 0

private def pick5 (u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  let chk (m : ℕ) := maskOk u bs perm boni r0 r1 r2 r3 r4 r5 m
  if chk 31 then 31 else if chk 47 then 47 else if chk 55 then 55
  else if chk 59 then 59 else if chk 61 then 61 else if chk 62 then 62 else 0

private def pickNeed (need u bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 : ℕ) : ℕ :=
  match need with
  | 1 => pick1 u bs perm boni r0 r1 r2 r3 r4 r5
  | 2 => pick2 u bs perm boni r0 r1 r2 r3 r4 r5
  | 3 => pick3 u bs perm boni r0 r1 r2 r3 r4 r5
  | 4 => pick4 u bs perm boni r0 r1 r2 r3 r4 r5
  | 5 => pick5 u bs perm boni r0 r1 r2 r3 r4 r5
  | _ => 0

private def updR (r bs : ℕ) (perm : ℕ → ℕ) (boni : ℕ → ℕ) (m t : ℕ) : ℕ :=
  if bitAt m t then r + deltaSc (bs + fut6 m t + boni (perm t)) else r

private def get6 (x0 x1 x2 x3 x4 x5 i : ℕ) : ℕ :=
  match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

private def put6 (w i m : ℕ) : ℕ :=
  match i with
  | 0 => w + m
  | 1 => w + m * 64
  | 2 => w + m * 4096
  | 3 => w + m * 262144
  | 4 => w + m * 16777216
  | _ => w + m * 1073741824

private def greedyRunOrd (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (o0 o1 o2 o3 o4 o5 pid : ℕ) : ℕ :=
  let perm := perm18 pid
  let step (i r0 r1 r2 r3 r4 r5 acc : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
    let ui := get6 u0 u1 u2 u3 u4 u5 i
    let ni := get6 n0 n1 n2 n3 n4 n5 i
    let bsi := get6 bs0 bs1 bs2 bs3 bs4 bs5 i
    let m := pickNeed ni ui bsi perm (bon i) r0 r1 r2 r3 r4 r5
    if Nat.beq m 0 then 0
    else k (updR r0 bsi perm (bon i) m 0) (updR r1 bsi perm (bon i) m 1)
           (updR r2 bsi perm (bon i) m 2) (updR r3 bsi perm (bon i) m 3)
           (updR r4 bsi perm (bon i) m 4) (updR r5 bsi perm (bon i) m 5) (put6 acc i m)
  step o0 0 0 0 0 0 0 0 fun r0 r1 r2 r3 r4 r5 a =>
  step o1 r0 r1 r2 r3 r4 r5 a fun r0 r1 r2 r3 r4 r5 a =>
  step o2 r0 r1 r2 r3 r4 r5 a fun r0 r1 r2 r3 r4 r5 a =>
  step o3 r0 r1 r2 r3 r4 r5 a fun r0 r1 r2 r3 r4 r5 a =>
  step o4 r0 r1 r2 r3 r4 r5 a fun r0 r1 r2 r3 r4 r5 a =>
  step o5 r0 r1 r2 r3 r4 r5 a fun _ _ _ _ _ _ a => a + pid * 68719476736

private def greedyTryPids (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (o0 o1 o2 o3 o4 o5 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let pid := 15 - k
    let w := greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon o0 o1 o2 o3 o4 o5 pid
    if Nat.beq w 0 then greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon o0 o1 o2 o3 o4 o5 k
    else w

private def greedyRunA (u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs : ℕ) (bon : ℕ → ℕ → ℕ) (pid : ℕ) : ℕ :=
  let n0 := 7 - 2 * d0
  let n1 := 6 - 2 * d1 - (if Nat.beq 1 vs then 1 else 0)
  let n2 := 6 - 2 * d2 - (if Nat.beq 2 vs then 1 else 0)
  let n3 := 6 - 2 * d3 - (if Nat.beq 3 vs then 1 else 0)
  let n4 := 6 - 2 * d4 - (if Nat.beq 4 vs then 1 else 0)
  let n5 := 6 - 2 * d5 - (if Nat.beq 5 vs then 1 else 0)
  let bs1 := 1 + (if Nat.beq 1 vs then 1 else 0)
  let bs2 := 1 + (if Nat.beq 2 vs then 1 else 0)
  let bs3 := 1 + (if Nat.beq 3 vs then 1 else 0)
  let bs4 := 1 + (if Nat.beq 4 vs then 1 else 0)
  let bs5 := 1 + (if Nat.beq 5 vs then 1 else 0)
  match vs with
  | 1 => greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 3 2 0 1 pid
  | 2 => greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 3 1 0 2 pid
  | 3 => greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 2 1 0 3 pid
  | 4 => greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 3 2 1 0 4 pid
  | _ => greedyRunOrd u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 4 3 2 1 0 5 pid

private def greedyWitA (u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs : ℕ) (bon : ℕ → ℕ → ℕ) : ℕ :=
  let n0 := 7 - 2 * d0
  let n1 := 6 - 2 * d1 - (if Nat.beq 1 vs then 1 else 0)
  let n2 := 6 - 2 * d2 - (if Nat.beq 2 vs then 1 else 0)
  let n3 := 6 - 2 * d3 - (if Nat.beq 3 vs then 1 else 0)
  let n4 := 6 - 2 * d4 - (if Nat.beq 4 vs then 1 else 0)
  let n5 := 6 - 2 * d5 - (if Nat.beq 5 vs then 1 else 0)
  let bs1 := 1 + (if Nat.beq 1 vs then 1 else 0)
  let bs2 := 1 + (if Nat.beq 2 vs then 1 else 0)
  let bs3 := 1 + (if Nat.beq 3 vs then 1 else 0)
  let bs4 := 1 + (if Nat.beq 4 vs then 1 else 0)
  let bs5 := 1 + (if Nat.beq 5 vs then 1 else 0)
  match vs with
  | 1 => greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 3 2 0 1 16
  | 2 => greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 3 1 0 2 16
  | 3 => greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 4 2 1 0 3 16
  | 4 => greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 5 3 2 1 0 4 16
  | _ => greedyTryPids u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon 4 3 2 1 0 5 16

private def greedyWitB (u0 u1 u2 u3 u4 u5 : ℕ) (bon : ℕ → ℕ → ℕ) : ℕ :=
  greedyTryPids u0 u1 u2 u3 u4 u5 3 2 2 2 2 2 1 1 1 1 1 1 bon 5 4 3 2 1 0 16

private def witOrFbA (u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs : ℕ) (bon : ℕ → ℕ → ℕ) (fb : ℕ) : ℕ :=
  if Nat.blt fb 18 then
    if Nat.beq fb 0 then
      greedyWitA u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs bon
    else if Nat.beq fb 17 then 0
    else greedyRunA u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs bon (fb - 1)
  else fb

private def witOrFbB (u0 u1 u2 u3 u4 u5 : ℕ) (bon : ℕ → ℕ → ℕ) (fb : ℕ) : ℕ :=
  if Nat.blt fb 18 then
    if Nat.beq fb 0 then
      greedyWitB u0 u1 u2 u3 u4 u5 bon
    else if Nat.beq fb 17 then 0
    else greedyRunOrd u0 u1 u2 u3 u4 u5 3 2 2 2 2 2 1 1 1 1 1 1 bon 5 4 3 2 1 0 (fb - 1)
  else fb

private def pidAt5 (pk idx : ℕ) : ℕ :=
  (pk / match idx with
    | 0 => 1 | 1 => 32 | 2 => 1024 | 3 => 32768 | 4 => 1048576
    | 5 => 33554432 | 6 => 1073741824 | 7 => 34359738368
    | 8 => 1099511627776 | _ => 35184372088832) % 32

private def triIdx (c0 c1 c2 c3 : ℕ) : ℕ :=
  let i1 := if Nat.blt c1 c0 then c1 else c1 - 1
  let i2 := if Nat.blt c2 c0 then c2 else c2 - 1
  let i3 := if Nat.blt c3 c0 then c3 else c3 - 1
  match i1 * 25 + i2 * 5 + i3 with
  | 7 => 0 | 8 => 1 | 9 => 2 | 13 => 3 | 14 => 4
  | 19 => 5 | 38 => 6 | 39 => 7 | 44 => 8 | _ => 9

private def checkAOne (u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs : ℕ) (bon : ℕ → ℕ → ℕ) (fb : ℕ) : Bool :=
  let n0 := 7 - 2 * d0
  let n1 := 6 - 2 * d1 - (if Nat.beq 1 vs then 1 else 0)
  let n2 := 6 - 2 * d2 - (if Nat.beq 2 vs then 1 else 0)
  let n3 := 6 - 2 * d3 - (if Nat.beq 3 vs then 1 else 0)
  let n4 := 6 - 2 * d4 - (if Nat.beq 4 vs then 1 else 0)
  let n5 := 6 - 2 * d5 - (if Nat.beq 5 vs then 1 else 0)
  let bs1 := 1 + (if Nat.beq 1 vs then 1 else 0)
  let bs2 := 1 + (if Nat.beq 2 vs then 1 else 0)
  let bs3 := 1 + (if Nat.beq 3 vs then 1 else 0)
  let bs4 := 1 + (if Nat.beq 4 vs then 1 else 0)
  let bs5 := 1 + (if Nat.beq 5 vs then 1 else 0)
  checkSchedH3 u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 1 bs1 bs2 bs3 bs4 bs5 bon
    (witOrFbA u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs bon fb)

private def checkAGe4 (u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 : ℕ) (bon : ℕ → ℕ → ℕ) (fbFn : ℕ → ℕ) : Bool :=
  let c :=
    (if checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 1 bon (fbFn 0) then 1 else 0) +
    (if checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 2 bon (fbFn 1) then 1 else 0) +
    (if checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 3 bon (fbFn 2) then 1 else 0) +
    (if checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 4 bon (fbFn 3) then 1 else 0) +
    (if checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 5 bon (fbFn 4) then 1 else 0)
  Nat.ble 4 c

-- ============================================================================
-- Compact Direct-Witness (Subcase A) & Packed-PID (Subcase B) WTrees
-- ============================================================================
set_option maxRecDepth 200000 in
private def T_A_W0 : WTree := N 1236372 (N 1226646 (N 1225740 (N 1225433 (N 1225260 (N 1225252 (N 1225239 (L 0x1420a143dc0a1440a1ee050a1480f702850a191bc) (L 0x3098031a47d848700d23ec2431a091f61218d240fc)) (N 1225256 (L 0x1c3046318dce18a814a5e70c529052f386294a217c) (N 1225257 (L 0x183806318dd819300d23ec0c91a091f60648d240fc) (L 0x183806318dc052840a1ee02941480f7014a0a191bc)))) (N 1225282 (N 1225263 (L 0x183806318dce18a814a5e70c529052f386294a217c) (N 1225277 (L 0x183806318dc848700d23e42431a091f21218d240fc) (L 0x183806318dc819300d23e40c91a091f20648d240fc))) (N 1225428 (L 0x183806318dc218d018c6e10c6320637086318c41bc) (N 1225429 (L 0x183046318dc819300d23e40c91a091f20648d240fc) (L 0x183046318dcc18a814a5e60c529052f306294a217c))))) (N 1225704 (N 1225473 (N 1225453 (L 0x10c4031627c860700b13e430316089f21818b140fc) (L 0x10a4031647c850b00723e42850e091f214287240fc)) (N 1225694 (L 0x1094031a47c848d00723e42460e091f212307240fc) (N 1225697 (L 0x3438052a47da18b01523e40c52a091f206295240fc) (L 0x183806318dcc18d018c6e40c52a091f206295240fc)))) (N 1225720 (N 1225716 (L 0x183806318dcc18d018c6e42431a091f21218d240fc) (N 1225718 (L 0x1c3405294bd831300723e41432a091f20a195240fc) (L 0x183806318dcc18d018c6e40c91a091f20648d240fc))) (N 1225722 (L 0x183806318dcc18d018c6e41432a091f20a195240fc) (N 1225727 (L 0x183806318dc218d018c6e10c6620337086330641bc) (L 0x10c8031627c218d018c6e10c6620337086330641bc)))))) (N 1225872 (N 1225788 (N 1225747 (N 1225743 (L 0x183806318dce306098c6e40c52a091f206295240fc) (L 0x183806318dc218d018c6e10c6620337086330641bc)) (N 1225767 (L 0x10a8031647c218d018c6e10c6620337086330641bc) (N 1225785 (L 0x1098031a47c218d018c6e10c6620337086330641bc) (L 0x183046318dcc18b014a5e40c52a091f206295240fc)))) (N 1225827 (N 1225806 (L 0x1094031a47cc18b014a5e42431a091f21218d240fc) (N 1225811 (L 0x183046318dc218a118c6e10c529052f086294a217c) (L 0x10c4031627c218a118c6e10c529052f086294a217c))) (N 1225831 (L 0x183046318dc218a118c6e10c529052f086294a217c) (N 1225851 (L 0x10a4031647c218a118c6e10c529052f086294a217c) (L 0x1094031a47c218a118c6e10c529052f086294a217c))))) (N 1226206 (N 1225914 (N 1225874 (L 0x1094031a47ca18c212c6e42431a091f21218d240fc) (N 1225894 (L 0x10c4031627ca18c212c6e430316089f21818b140fc) (L 0x10a4031647ca18c212c6e42850e091f214287240fc))) (N 1226180 (L 0x1094031a47ca18c212c6e42460e091f212307240fc) (N 1226186 (L 0x1038091a47ce306098c6e40c52a091f206295240fc) (L 0x43806318dc218d018c6e41890e091f20c487240fc)))) (N 1226270 (N 1226226 (L 0x183806318dc218d018c6e414a0e091f20a507240fc) (N 1226231 (L 0x43046318dcc18a814a5e10c919052f08648ca217c) (L 0x43046318dc860700b13e10c919052f08648ca217c))) (N 1226311 (L 0x43046318dc218a118c6e10c549032f0862a46217c) (N 1226333 (L 0x43046318dcc18a814a5e10d119032f08688c6217c) (L 0x43046318dc032280665e10c919052f08648ca217c))))))) (N 1235112 (N 1229422 (N 1226753 (N 1226671 (N 1226667 (L 0x1c3409194bc218d018c6e10c6320637086318c41bc) (L 0x43046318dcc18a814a5e10c919052f08648ca217c)) (N 1226690 (L 0x43046318dc850700b23e10c919052f08648ca217c) (N 1226751 (L 0x43046318dc218a118c6e10c529052f086294a217c) (L 0x43046318dc01a280c65e10d119032f08688c6217c)))) (N 1227193 (N 1227111 (L 0x43046318dcc286814a5e10d119032f08688c6217c) (N 1227130 (L 0x43046318dc848700d23e10c919052f08648ca217c) (L 0x43046318dc218a118c6e10c529052f086294a217c))) (N 1229402 (L 0x43046318dcc18a814a5e10d119032f08688c6217c) (N 1229421 (L 0x10c4031627c860680b13e43034601af2181a23417c) (L 0x1094031a47ca18c212c6e50c651026f2863284a17c))))) (N 1235043 (N 1234980 (N 1229442 (L 0x10a4031647c850a80723e42850e091f214287240fc) (L 0x1094031a47c848c80723e42460e091f212307240fc)) (N 1234981 (L 0x340548cbca18b018c6e50c5320637286298c41bc) (N 1235001 (L 0x540348cbc028682465e014349032f286298c41bc) (L 0x340548cbc018a82465e00c549032f286298c41bc)))) (N 1235070 (N 1235064 (L 0x380548cbc018a82465e00c549032f306295220fc) (N 1235065 (L 0x380548cbcc18b014a5e60c52a052f20688c6417c) (L 0x580348cbc028682465e014349032f306295220fc))) (N 1235072 (L 0x1094031a47c218a814a5e10c529052f086294c09bc) (N 1235092 (L 0x10c4031627c218a814a5e10c529052f086294c09bc) (L 0x10a4031647c218a814a5e10c529052f086294c09bc)))))) (N 1235509 (N 1235464 (N 1235440 (N 1235420 (L 0x1094031a47c218a814a5e10c529052f086294c09bc) (L 0x1038091a47c819300d23ec0c532089f38c1a26217c)) (N 1235441 (L 0x640344cbc831300723ec0c626091f38a1a46217c) (N 1235444 (L 0x1038091a47c018a82465ec0c626091f38c1a26217c) (L 0x640344cbc831300723eb1432a063758a194c41bc)))) (N 1235485 (N 1235483 (L 0x540348cbc829500723e60cc1a063758a194c41bc) (N 1235484 (L 0x1034091a47c018a82465e60c54a032f3062a46217c) (L 0x1034091a47c018a82465e50ca14463728650aa217c))) (N 1235490 (L 0x580348cbc028682465e50ca14463728650aa217c) (N 1235492 (L 0x4304660cdc848700d23e10c919052f08648cc09bc) (L 0x4304660cdc860700b13e03034501af08648cc09bc))))) (N 1235925 (N 1235531 (N 1235528 (L 0x580348cbc028682465e10c549032f28c1a26217c) (N 1235529 (L 0x680344cbcc286814a5e61434a032f20c8866417c) (L 0x4304660cdc018a82465e10c549032f28c1a26217c))) (N 1235551 (L 0x680344cbc218a814a5e10c549032f20c8866417c) (N 1235904 (L 0x580348cbc218a814a5e10c549032f20a9066417c) (L 0x340548cbc018c82265e50c5320637286298c41bc)))) (N 1235949 (N 1235932 (L 0x380548cbc018a82465e50ca14463728650aa217c) (N 1235948 (L 0x4304660cdc850700b23e10c919052f08648cc09bc) (L 0x1064090e47c030682265e61432a052f30a195220fc))) (N 1235951 (L 0x380548cbc218b014a5e00c95101af086294c09bc) (N 1235991 (L 0x4304660cdc030682265e10c529052f086294c09bc) (L 0x380548cbc018c82265e10c529052f086294c09bc)))))))) (N 1430869 (N 1246160 (N 1237780 (N 1236961 (N 1236391 (N 1236388 (L 0x4304660cdc848700d23e10c919052f08648cc09bc) (L 0x10540a0e47c028682465e60c53204af306299120fc)) (N 1236411 (L 0x4304660cdc028682465e10c529052f086294c09bc) (N 1236960 (L 0x380644cbc018a82465e10c529052f086294c09bc) (L 0x1094031a47c218a814a5e10c56023370862b0509bc)))) (N 1237360 (N 1237340 (L 0x10a4031647c218a814a5e10c56023370862b0509bc) (N 1237359 (L 0x43405294bc860680b13e030385019f2181a23417c) (L 0x43805294bca18c8188de30c919052f18648cc09bc))) (N 1237380 (L 0x43805294bc850a80723e30c919052f18648cc09bc) (N 1237779 (L 0x43405294bc848c80723e30c919052f18648cc09bc) (L 0x43405294bc848680d23e024391019f2121a83417c))))) (N 1245185 (N 1244744 (N 1238220 (L 0x43405294bc850680b23e30d119032f286312a217c) (L 0x43405294bc848680d23e30d119032f286312a217c)) (N 1244749 (L 0x1c680344cbc818b01523e40c52a091f006294c09bc) (N 1245164 (L 0x1054032a47c219280ca5e10c919052f00a194c09bc) (L 0x1038052a47c818d01323e40c626091f006312c09bc)))) (N 1245191 (N 1245188 (L 0x1034052a47c818b01523e40c532089f206299140fc) (N 1245189 (L 0x1064090e47c830701323e418326091f00c192c09bc) (L 0x1034052a47c219300ca5e10c919052f08648ca217c))) (N 1245628 (L 0x1064090e47c219300ca5e10c919052f00c192c09bc) (N 1245631 (L 0x10540a0e47c828701523e41432a091f00a194c09bc) (L 0x10540a0e47c219280ca5e10c919052f00a194c09bc)))))) (N 1255419 (N 1246619 (N 1246180 (N 1246179 (L 0xc403446bc060702235e430316089f21818b140fc) (L 0x43809194bc219280ca5e50c66042770864b0309bc)) (N 1246200 (L 0x43809194bc219280ca5e42850e091f014286c09bc) (N 1246618 (L 0x43409194bc219280ca5e42460e091f012306c09bc) (L 0x4380548cbc219280ca5e30c919052f0864a83217c)))) (N 1247479 (N 1247038 (L 0x4380548cbc032300665e01910d032f0864a83217c) (N 1247039 (L 0x4340548cbc21a300c65e30d119032f0868983217c) (L 0x4340548cbc21a300c65e30d119032f00c192c09bc))) (N 1254888 (L 0x4340548cbc21a280c65e30d119032f00a194c09bc) (N 1254891 (L 0x1034062647c818b01913e40c52a091f206295240fc) (L 0x43046318dc219280ca5e10c91a052f08648d220fc))))) (N 1265119 (N 1256298 (N 1255420 (L 0x9403506bc048702835e42431a091f21218d240fc) (N 1255858 (L 0x43409194bc21a280c65e428316091f21418b240fc) (L 0x43405294bc21a280c65e30d11a032f18688c6217c))) (N 1256739 (L 0x43405294bc01a301835e00d13101af0868983217c) (N 1264680 (L 0x43405294bc01a301835e00d119032f0868983217c) (L 0x43409194bc21a280c65e42431a091f21218d240fc)))) (N 1430009 (N 1265559 (L 0x43405294bc21a280c65e30d119032f18688c6217c) (N 1429987 (L 0x43405294bc01a300c65e00d13101af0868983217c) (L 0x143085318dcc18a81523e014329052f00a194a217c))) (N 1430427 (L 0x143085318dc0312806a5e01890d052f00c486a217c) (N 1430429 (L 0x143085318dc019280ca5e00c95101af0064a83217c) (L 0x68090d4bcc28681523e018325052f00c192a217c))))))) (N 1450277 (N 1440598 (N 1439227 (N 1431777 (N 1431758 (L 0x580a0d4bcc18a81523e014329052f00a194a217c) (L 0xc803152bc060700a95e030385019f0181c2320fc)) (N 1431778 (L 0x9803194bc218a214c6e10c55102af0862a85217c) (N 1431798 (L 0xa803154bc050b006a5e02850d052f014286a217c) (L 0x9803194bc048d006a5e02460d052f012306a217c)))) (N 1440109 (N 1439667 (L 0x5803294bc0286814a5e014329052f00a194c09bc) (N 1439669 (L 0x3805294bc018a814a5e00c53104af0062989217c) (L 0x68090d4bc0306812a5e018325052f00c192c09bc))) (N 1440578 (L 0x580a0d4bc0286814a5e014329052f00a194c09bc) (N 1440597 (L 0xc803446bc060702235e03031504af01818a9217c) (L 0x43109198dd218a814a5e10c56042b730648ca417c))))) (N 1441476 (N 1441036 (N 1440618 (L 0x43109198dc050b006a5e02850d052f014286c09bc) (L 0x43109198dc048d006a5e02460d052f012306c09bc)) (N 1441037 (L 0x5803294bca30682265e10c55102af30648ca417c) (N 1441057 (L 0x6803254bc0313006a5e01890d052f00c486c09bc) (L 0x5803294bc0295006a5e014a0d052f00a506c09bc)))) (N 1449837 (N 1441497 (L 0x3805294bc018b014a5e00c53104af0062989217c) (N 1449369 (L 0x3805294bc018d012a5e00c625052f006312c09bc) (L 0x3806254bc018a81895e00c529052f006294a217c))) (N 1449838 (L 0x9803506bc048702835e024319052f01218ca217c) (N 1450276 (L 0xa803154bc050700aa5e028315052f01418aa217c) (L 0x5803312bc028701895e014329052f00a194a217c)))))) (N 1643849 (N 1459557 (N 1450317 (N 1450296 (L 0x6803254bc0307012a5e018325052f00c192a217c) (L 0x3809506bc018b01895e00c529052f006294a217c)) (N 1459098 (L 0x3809506bc018d012a5e00c625052f006312a217c) (N 1459537 (L 0x9803194bc048700ca5e024319052f01218ca217c) (L 0x5803294bc0287014a5e014329052f00a194a217c)))) (N 1635076 (N 1634147 (L 0x3809194bc018b014a5e00c529052f006294a217c) (N 1635038 (L 0x3105298dc018a214c6e00c53104af0062989217c) (L 0x43409194bc219280ca5e03031504af01818a9217c))) (N 1635077 (L 0x5103298dce19500aa5e60c919052f30648ca217c) (N 1635097 (L 0x6103258dc0312206c6e614329052f30a194a217c) (L 0x5103298dc0294206c6e60c529052f306294a217c))))) (N 1644357 (N 1644316 (N 1644297 (L 0x3106258dc018a81895e00c5284637006294a217c) (N 1644298 (L 0x43409194bc219280ca5e024318463701218ca217c) (L 0xa103158dc050620ac6e028314463701418aa217c))) (N 1644317 (L 0x5803312bc028701895e60c529052f00a1c4620fc) (N 1644336 (L 0x6803258dc0306212c6e614329052f00c1c2620fc) (L 0x3805312bc018b01895e60c919052f0062c4620fc)))) (N 1653597 (N 1653558 (L 0x3805312bc018c212c6e60c529052f006342620fc) (N 1653577 (L 0x9103198dc048620cc6e024318463701218ca217c) (L 0x5803298dc0286214c6e60c529052f00a1c4620fc))) (N 1838796 (L 0x3105298dc018a214c6e60c919052f0062c4620fc) (N 1848057 (L 0x3085318dc218a81523e00c919052f00648ca217c) (L 0x3805294bc019300ca5e00c919052f00648ca217c))))))))
set_option maxRecDepth 200000 in
private def T_A_W1 : WTree := N 4726485 (N 4346677 (N 4152700 (N 4143003 (N 4142581 (N 4142517 (N 4142497 (L 0x9403197b0619282968e30c9510b4721218d24ad4) (L 0x5403297b082870447b841438a03dc306318c4d8c)) (N 4142562 (L 0x3405297b0818b0447b840c58a03dc38648ca274c) (L 0x9803197b0219282970e10c9510b8721218d24ad4))) (N 4142644 (N 4142601 (L 0x5803297b082870447b841438a03dc306294a2d4c) (L 0x3805297b0818b0447b840c58a03dc30648ca2d4c)) (N 4142931 (L 0x5403297b021a281970e10d1310b87306294a2d4c) (N 4142955 (L 0x5403297b00286814bd841432a09dc00a1a462b54) (L 0x3405297b0018a814bd840c52a09dc0062a462b54))))) (N 4143879 (N 4143042 (N 4143019 (L 0x9803197b0048680cbd842431a09dc21218d24ad4) (L 0x5803297b00286814bd841432a09dc00a1a462b54)) (N 4143395 (L 0x3805297b0018a814bd840c52a09dc0062a462b54) (N 4143439 (L 0x3409197b0018a814bd840c52a09dc20629524ad4) (L 0x5803297b00286814bd841432a09dc20a19524ad4)))) (N 4145290 (N 4144851 (L 0x3805297b0018a814bd860c52907a520629914ad4) (L 0x9403197b0048700cbd842431a09dc0868d062c3c)) (N 4145730 (L 0x5403297b00287014bd830d1190b4d3062a462d4c) (N 4152280 (L 0x3405297b001a300c7d810d1310b8700689832b54) (L 0x580348fb002868247d801434903ec30629522ccc)))))) (N 4336959 (N 4162400 (N 4154049 (N 4153140 (L 0x580348fb002868247d801432905ec00a194a2b54) (L 0x380548fb0018a8247d860c52a07a500629892b54)) (N 4154488 (L 0x9803197b0048700cbd802431905ec01218ca2b54) (N 4154508 (L 0x580348fb002870247d801432905ec00a194a2b54) (L 0x3809197b0018b0247d800c52905ec006294a2b54)))) (N 4163308 (N 4163289 (L 0x3805297b0018a814bd860c52907a500629892b54) (L 0x1c380644fa4e18d0227d202431905ec01218cc2b34)) (N 4163328 (L 0x5803297b00287014bd801438903dc00a1c4c2a74) (N 4172568 (L 0x3805297b0018b014bd800c58903dc0062c4c2a74) (L 0x380531bc8e18d012bd200c91905ec00648ca2b54))))) (N 4337436 (N 4336998 (N 4336978 (L 0x94031a770619282970e30c9510b8721218d22ad4) (L 0x54032a770e18a814f4a70c52907a5386294a2d4c)) (N 4337400 (L 0x34052a770e19280cf4a70c91907a538648ca2d4c) (N 4337412 (L 0x94031a770048680d3b830c9604d871864b122c3c) (L 0x54032a77002868153b841432a05ec00a1a464b54)))) (N 4337876 (N 4337568 (L 0x34052a770018a8153b840c52a05ec0062a464b54) (L 0x94031a770048680d3b842431a05ec1868d062c3c)) (N 4338007 (L 0x34091a770018a8153b840c52a05ec20629522ad4) (N 4338447 (L 0x54032a77002868153b810d1190b4d20a19522ad4) (L 0x34052a77001a280c7d810d1190b4d00689834b54))))))) (N 4531986 (N 4356885 (N 4347186 (N 4346766 (N 4346697 (L 0x540348fb002868247d801434903ec58a194c2b2c) (L 0x340548fb0018a8247d800c54903ec58a194c2b2c)) (N 4347137 (L 0x98031a770048680d3b802431909dc01218ca4b54) (L 0x34091a770018a8247d800c52909dc006294a4b54))) (N 4347225 (N 4347205 (L 0x98031a770048680d3b860c54a03e93062a46274c) (L 0x580348fb002868247d801432909dc00a194a4b54)) (N 4347645 (L 0x38091a770018a8247d800c52909dc006294a4b54) (N 4356445 (L 0x380548fb0019280d3b860c52a05e90064a834b54) (L 0x58032a77002868153b801432909dc00a194c4b34))))) (N 4531476 (N 4531440 (N 4531419 (L 0x38052a770018a8153b820c53206f200629894b54) (L 0x109803197b0848700cbd842431a05ec21218d22ad4)) (N 4531452 (L 0x9403197b0619282958e30c9510ac721218d22ad4) (N 4531456 (L 0x5403297b082870447b841438a03dc386294a474c) (L 0x5403297b082870447b841438a03dc306318c478c)))) (N 4531608 (N 4531479 (L 0x3405297b0818b0447b840c58a03dc38c198c478c) (L 0x3405297b0818b0447b840c58a03dc38648ca474c)) (N 4531897 (L 0x9403197b021a281958e10d1310ac721218d22ad4) (N 4531917 (L 0x5403297b00286814bd841432a05ec00a1a462b54) (L 0x3405297b0018a814bd840c52a05ec0062a462b54)))))) (N 4725898 (N 4532865 (N 4532406 (N 4532357 (L 0x9803197b0048680cbd842431a05ec21218d22ad4) (L 0x3409197b0018a814bd840c52a05ec20629522ad4)) (N 4532425 (L 0x9803197b0048680cbd860c54903e93062a46474c) (N 4532445 (L 0x5803297b00286814bd810c5490acd20a19522ad4) (L 0x3809197b0018a814bd810c5490acd20629522ad4)))) (N 4542123 (N 4541683 (L 0x3805297b0019280cbd860c52909d90064a832b54) (L 0x105403297b08287014bd801432905ec00a194a2b54)) (N 4550923 (L 0x103405297b0019280cbd850d1310b870064a832b54) (N 4551363 (L 0x5803297b00286814bd801432905ec00a194c2b34) (L 0x3805297b0018a814bd820c5320cda00629892b54))))) (N 4726087 (N 4725916 (N 4725912 (L 0x510329bd00286214de801432846f4306318c478c) (L 0x510329bd00286214de801432846f4386294a274c)) (N 4725919 (L 0x510329bd00286214de801432846f42866234263c) (N 4725956 (L 0x510329bd00286214de801432846f4306318c478c) (L 0x310529bd0018a214de800c52846f438c198c478c)))) (N 4726397 (N 4726357 (L 0x580329bd00286214de801432846f4306294a274c) (L 0x510329bd00286214de841432846f400a1a463354)) (N 4726446 (L 0x310529bd0018a214de840c52846f40062a463354) (N 4726465 (L 0x910319bd0048620cde802431846f421218d232d4) (L 0x580329bd00286214de841432846f400a1a463354)))))))) (N 5319082 (N 4939883 (N 4920396 (N 4736143 (N 4727325 (N 4726885 (L 0x310529bd0018a214de840c52846f40062a463354) (L 0x510329bd04287014de801432846f420a195232d4)) (N 4735723 (L 0x310529bd0018a214de840c53206f2206299132d4) (L 0x10580329bd08286214de841432846f4306295226cc))) (N 4745843 (N 4736583 (L 0x10510329bd08287014de801432846f400a194a3354) (L 0x10310529bd0818a214de820c53206f200629893354)) (N 4920378 (L 0x310529bd0018a214de820c53206f200629893354) (N 4920392 (L 0x10380589d38818b044e9c40c58a074e306318c478c) (L 0x340529d98818b044e9c40c58a074e386294a274c))))) (N 4920857 (N 4920416 (N 4920399 (L 0x340529d98818b044e9c40c58a074e2866234463c) (L 0x340529d98818b044e9c40c58a074e306318c478c)) (N 4920567 (L 0x340529d98819300cecc40c91a076620648d22ad4) (N 4920837 (L 0x340529d98819300cecc40c91a076600688c62b54) (L 0x340529d98018a814ecc40c52a07660062a462b54)))) (N 4921365 (N 4920945 (L 0x340529d98019280cecc40c91a076620648d22ad4) (L 0x380529d98019280cecc10c52909d9306294a274c)) (N 4930203 (L 0x380919d98018a814ecc10c91909d920629522ad4) (N 4930623 (L 0x38054ad38019280cecc00c919076600648ca2b54) (L 0x380919d98018a82569c00c5290766006294a2b54)))))) (N 5309844 (N 5309805 (N 5309383 (N 5309364 (L 0x1c680346b34018a814ecc00c5290766006294c2b34) (L 0x1431096301c848700d23442431a091a21218d240d4)) (N 5309403 (L 0x183806318c4e18a814a5270c5290529386294a214c) (N 5309530 (L 0x183806318c4e19280ca5270c919052938648ca214c) (L 0x183046318c4c18a814a5260c5290529306294a214c)))) (N 5309821 (N 5309817 (L 0x14340c4681ca19882340e30c96109071864b12203c) (L 0x1c3405294a5619303180e41432a091a20a195240d4)) (N 5309824 (L 0x14340c4681cc18d018c6241432a091a20a195240d4) (N 5309841 (L 0x183806318c4c18d018c6241432a091a20a195240d4) (L 0x14380c4681ce306098c6240c52a091a206295240d4))))) (N 5310281 (N 5309908 (N 5309889 (L 0x183806318c5418a818c4640c52a091a206295240d4) (L 0x1094031a468c18b014a5242431a091a21218d240d4)) (N 5309928 (L 0x183046318c4c18b014a5241432a091a20a195240d4) (N 5309973 (L 0x183046318c4c19300ca5240c52a091a206295240d4) (L 0x1094031a468c18b014a5230d1a103071868d06203c)))) (N 5310768 (N 5310328 (L 0x1038091a468e306098c6240c52a091a206295240d4) (L 0x183046318c4c18a814a5241432a091a20a195240d4)) (N 5310852 (L 0x1c3809194a4c18a814a5240c532089a206299140d4) (N 5313522 (L 0x1c3809194a401a280c65440c992019a2064c8340d4) (L 0x1094031a468c19300ca5260c919052930648ca214c))))))) (N 5339520 (N 5320050 (N 5319586 (N 5319166 (N 5319102 (L 0x540348ca80286824654014349032a58a194c212c) (L 0x340548ca8018a82465400c549032a58a194c212c)) (N 5319171 (L 0x580348ca80286824654014349032a306295220cc) (N 5319542 (L 0xc34096241ca1a281940e50d1310a07306295220cc) (L 0x1038091a468018a824654b303450a0738c1a26214c)))) (N 5319610 (N 5319591 (L 0x580348ca8028682465460c54a03293062a46214c) (L 0x1094031a468848700d23460c54a03293062a46214c)) (N 5319630 (L 0x580348ca802868246545183450a0d0862a54206c) (N 5320026 (L 0x1034091a468018a8246545183450a0d0862a54206c) (L 0x380548ca8018a82465460c52a0529306295220cc))))) (N 5329286 (N 5321460 (N 5321061 (L 0x380548ca8c18a814a5200c95101aa20689834154) (L 0x1094031a468e1a300c65260d11a032930688c6214c)) (N 5321880 (L 0x1094031a468619283120e50c6450a0d30648d220cc) (N 5328850 (L 0x1434095281c61a305060e024391019a18688d4206c) (L 0xc34055282c828701523441432a091a20a195440b4)))) (N 5330280 (N 5329290 (L 0x1034052a468818b01523440c532089a206299140d4) (L 0xc34055282c818b01523440c532089a206299140d4)) (N 5330719 (L 0x18380548ca4a18c82341a10c96109072863310a06c) (N 5331139 (L 0x1054032a468c19280ca5260c919052930648ca214c) (L 0x14640346834828681523460c529052920a1a854154)))))) (N 5525577 (N 5515878 (N 5340399 (N 5339959 (L 0x9403506a8048702835410d1a203070868d03206c) (L 0x10540332268828681913460c549032920a1a464154)) (N 5514088 (L 0x1034053226801a301835400d13101aa306294c212c) (N 5514528 (L 0x2c540329894c18a815232014329052a00a194a2154) (L 0x2c540329894019280ca5400c95101aa0064a832154)))) (N 5523768 (N 5523328 (L 0x9803194a8c19280d23260c91a091930648d240cc) (L 0x5803294a80286814a54014329052a00a194c2134)) (N 5524698 (L 0x3805294a8018a814a5400c53104aa00629892154) (N 5525137 (L 0x18340548ca4218a82541a60c91909190862b11206c) (L 0x5803294a8218a82541a60c919091930648ca414c))))) (N 5719177 (N 5534377 (N 5533938 (L 0x3805294a8018b014a5400c53104aa00629892154) (L 0x9803506a80487028354024319052a01218ca2154)) (N 5534397 (L 0x5803312a80287018954014329052a00a194a2154) (N 5718248 (L 0x3809506a8018b01895400c529052a006294a2154) (L 0x380529898018a814c4c00c53104aa00629892154)))) (N 5728417 (N 5728398 (L 0x580329898e19500aa5210c561088d0862b11206c) (L 0x1c3806254a4e18d012a52024319062601218ca2154)) (N 5728437 (L 0x5803312a80287018954014389060e00a1c4620d4) (N 5922897 (L 0x3805312a8018b01895400c589060e0062c4620d4) (L 0x3085318c8218a81523200c919052a00648ca2154))))))))
set_option maxRecDepth 200000 in
private def T_A_W2 : WTree := N 8810548 (N 8422109 (N 8236380 (N 8227098 (N 8226664 (N 8226580 (N 8226573 (N 8226569 (L 0x10380588f64818b0447b240c58a03d9306318c4d8c) (L 0x3405297a4818b0447b240c58a03d9386294a274c)) (N 8226576 (L 0x3405297a4818b0447b240c58a03d928662342a3c) (L 0x3405297a4619282968e30c9510b47306318c4d8c))) (N 8226599 (N 8226593 (L 0xa403157a4619282968e30c9510b4721418b246cc) (L 0x3405297a4819300d3b240c91a09d920648d246cc)) (N 8226639 (L 0x6403257a4618a818ec630c5310763186298c2b1c) (N 8226660 (L 0x3405297a4618a818ec630c5310763186298c2b1c) (L 0x3805297a4219282970e10c9510b87306294a2d4c))))) (N 8227014 (N 8226723 (N 8226683 (L 0xa803157a4219282970e10c9510b8721418b246cc) (L 0x6803257a4218a818f4610c53107a3086298c2d1c)) (N 8226744 (L 0x3805297a4218a818f4610c53107a3086298c2d1c) (N 8226746 (L 0x3405297a421a281970e10d1310b8700688c6274c) (L 0x6403257a421a281970e10d1310b8730a194a2d4c)))) (N 8227034 (N 8227033 (L 0x3405297a4018a814bd240c52a09d90062a46274c) (L 0x6403257a40306812bd241832609d900c1a26274c)) (N 8227037 (L 0x3405297a4019280cbd240c91a09d920648d246cc) (N 8227077 (L 0x6403257a40306812bd241832609d900c1a26274c) (L 0x3405297a4018c812bd240c62609d90063226274c)))))) (N 8227542 (N 8227124 (N 8227121 (N 8227105 (L 0x3805297a4018a814bd240c52a09d90062a46274c) (L 0xa803157a4050680abd242831609d921418b246cc)) (N 8227122 (L 0x6803257a40306812bd241832609d900c1a26274c) (L 0x3805297a4019280cbd210c52907a5086294a2d4c))) (N 8227517 (N 8227164 (L 0x6803257a40306812bd210c52907a500c1a26274c) (L 0x3805297a4018c812bd210c52907a50063226274c)) (N 8227538 (L 0x3409197a4018c812bd240c62609d9206313246cc) (N 8227541 (L 0x3809197a4018a814bd240c52a09d9206295246cc) (L 0x6803257a40306812bd241832609d920c193246cc))))) (N 8228953 (N 8228421 (N 8227544 (L 0x3809197a4018a814bd210c91907a508648ca2d4c) (L 0x6803257a40306812bd210c91907a508648ca2d4c)) (N 8228424 (L 0x3806257a4018a814bd240c52a09d9206295246cc) (N 8228952 (L 0x3806257a4018a814bd210c91907a508648ca2d4c) (L 0x9403197a4048700cbd242431a09d90868d062c3c)))) (N 8229392 (N 8229391 (L 0xa403157a4050700abd242831609d90868d062c3c) (L 0x5403297a40287014bd230d1190b4d18688c62b4c)) (N 8229831 (L 0x6403257a40307012bd230d1190b4d18688c62b4c) (N 8230272 (L 0x3405297a401a300c7d210d1310b870068983274c) (L 0x3406257a401a300c7d210d1310b8700688c6274c))))))) (N 8256669 (N 8238609 (N 8237682 (N 8236800 (N 8236382 (L 0x380548fa4019280cbd200c91905e900648ca274c) (L 0x680344fa403068227d201834503e930a19522ccc)) (N 8236802 (L 0x3809197a4018a8247d200c52905e9006294a274c) (L 0x680344fa403068227d201832505e900c192a274c))) (N 8238151 (N 8238150 (L 0x380644fa4018a8247d200c52905e9006294a274c) (L 0x9803197a4048700cbd202431905e901218ca274c)) (N 8238589 (L 0xa803157a4050700abd202831505e901418aa274c) (N 8238590 (L 0x580348fa402870247d201432905e900a194a274c) (L 0x680344fa403070227d201832505e900c192a274c))))) (N 8247391 (N 8246060 (N 8238630 (L 0x3809197a4018b0247d200c52905e9006294a274c) (L 0x3809197a4018d0227d200c62505e9006312a274c)) (N 8246942 (L 0x1c680344fa4018a814bd200c52905e9006294c272c) (N 8247390 (L 0x3806257a4018a814bd200c52905e9006294c272c) (L 0x4340919e94219280cf4a02431905e901218cc272c)))) (N 8247410 (N 8247409 (L 0x4340919e94219280cf4a02831505e901418ac272c) (L 0x5803297a40287014bd201438903d900a1c4c266c)) (N 8247429 (L 0x6803257a40307012bd201838503d900c1c2c266c) (N 8247450 (L 0x3805297a4018b014bd200c58903d90062c4c266c) (L 0x3805297a4018d012bd200c68503d9006342c266c)))))) (N 8421514 (N 8421061 (N 8421050 (N 8265930 (L 0x308531bc4218a814f4a00c91905e900648ca274c) (L 0x3805297a4019300cbd200c91905e900648ca274c)) (N 8421057 (L 0x34052a764e18a214f6270c52847b1386294a2d4c) (L 0x34052a764619282970e30c9510b87386294a2d4c))) (N 8421120 (N 8421080 (L 0xa40316764619282970e30c9510b8721418b226cc) (L 0x640326764618a818f4630c53107a3186298c2d1c)) (N 8421491 (L 0x34052a764618a818f4630c53107a3186298c2d1c) (N 8421502 (L 0x34052a764018a8153b240c52a05e90062a46474c) (L 0xa40316764050680b3b230c9604d871864b122c3c))))) (N 8421558 (N 8421518 (N 8421515 (L 0x64032676403068133b241832605e900c1a26474c) (L 0x34052a764019280d3b240c91a05e920648d226cc)) (N 8421519 (L 0x64032676403068133b241832605e900c1a26474c) (N 8421521 (L 0x34052a764019280d3b240c91a05e91862b062d1c) (L 0x64032676403068133b241832605e900c1a26474c)))) (N 8421670 (N 8421669 (L 0x34052a764018c8133b240c62605e90063226474c) (L 0x94031a764048680d3b242431a05e91868d062c3c)) (N 8421998 (L 0xa40316764050680b3b242831605e91868d062c3c) (N 8422108 (L 0x34091a764018c8133b240c62605e9206313226cc) (L 0x54032a76402868153b210d1190b4d08688c62b4c)))))))) (N 8615999 (N 8440547 (N 8431259 (N 8430779 (N 8422989 (N 8422548 (L 0x64032676403068133b210d1190b4d08688c62b4c) (L 0x34052a76401a280c7d210d1190b4d0068983474c)) (N 8430777 (L 0x34062676401a280c7d210d1190b4d00688c6474c) (L 0x340548fa4019280d3b200c91909d900648ca474c))) (N 8430867 (N 8430819 (L 0x640344fa403068227d201834503e9286298c271c) (L 0x340548fa4018c8227d200c64503e9286298c271c)) (N 8430868 (L 0x98031a764048680d3b202431909d901218ca474c) (N 8431217 (L 0xa80316764050680b3b202831509d901418aa474c) (L 0x34091a764019280d3b2b303450b4738c1a262d4c))))) (N 8431326 (N 8431288 (N 8431287 (L 0x34091a764018c8227d200c62509d9006312a474c) (L 0x98031a764048680d3b210c919076508648cc2b2c)) (N 8431306 (L 0xa80316764050680b3b210c919076508648cc2b2c) (N 8431307 (L 0x580348fa402868247d201432909d900a194a474c) (L 0x680344fa403068227d201832509d900c192a474c)))) (N 8431746 (N 8431347 (L 0x38091a764018a8247d200c52909d9006294a474c) (L 0x38091a764018c8227d200c62509d9006312a474c)) (N 8432187 (L 0x380548fa4019280d3b210c52907650064a83474c) (N 8440546 (L 0x380644fa4019280d3b200c91909d900648ca474c) (L 0x58032a76402868153b201432909d900a194c472c)))))) (N 8615554 (N 8615517 (N 8441427 (N 8440986 (L 0x68032676403068133b201832509d900c192c472c) (L 0x38052a764018a8153b210c91907650062989474c)) (N 8615510 (L 0x380626764018a8153b200c52909d9006294c472c) (L 0x10380588f64818b0447b240c58a03d9386318c478c))) (N 8615531 (N 8615521 (L 0x10380588f64818b0447b240c58a03d9306318c478c) (L 0x10a803157a4850700abd242831605e921418b226cc)) (N 8615535 (L 0x3405297a4818b0447b240c58a03d9386294a474c) (N 8615542 (L 0x3405297a4818b0447b240c58a03d928662342c3c) (L 0xa403157a4619282958e30c9510ac721418b226cc))))) (N 8615598 (N 8615558 (N 8615555 (L 0x6403257a483070427b241838603d938a194a474c) (L 0x3405297a4819300cbd240c91a05e920648d226cc)) (N 8615559 (L 0x6403257a483070427b241838603d939818cc478c) (N 8615561 (L 0x3405297a4618a818dc630c53106e3186298c271c) (L 0x6403257a4618a818dc630c53106e3186298c271c)))) (N 8615709 (N 8615601 (L 0x3405297a4818d0427b240c68603d930660cc478c) (L 0x3405297a4618a818dc630c53106e3186298c271c)) (N 8615710 (L 0x9403197a421a281958e10d1310ac721218d226cc) (N 8615997 (L 0xa403157a421a281958e10d1310ac721418b226cc) (L 0x3405297a4019280cbd240c91a05e920648d226cc))))))) (N 8635025 (N 8616527 (N 8616437 (N 8616087 (N 8616039 (L 0x6403257a40306812bd241832605e900c1a26274c) (L 0x3405297a4018c812bd240c62605e90063226274c)) (N 8616088 (L 0x9803197a4048680cbd210c52906e5086294a274c) (L 0xa803157a4050680abd210c52906e5086294a274c))) (N 8616507 (N 8616479 (L 0x3409197a4019280cbd271834503e938c1a26474c) (L 0x3409197a4018c812bd240c62605e9206313226cc)) (N 8616508 (L 0x9803197a4048680cbd210c91906e508648ca274c) (N 8616526 (L 0xa803157a4050680abd210c91906e508648ca274c) (L 0x5803297a40286814bd210c5490acd0862a46274c))))) (N 8625784 (N 8616567 (N 8616546 (L 0x6803257a40306812bd210c5490acd0862a46274c) (L 0x3809197a4018a814bd210c5490acd0862a46274c)) (N 8616966 (L 0x3809197a4018c812bd210c5490acd0862a46274c) (N 8617407 (L 0x3805297a4019280cbd210c52906e50064a83274c) (L 0x3806257a4019280cbd210c52906e5086294a274c)))) (N 8626224 (N 8625785 (L 0x105403297a48287014bd201432905e900a194a274c) (L 0x106403257a48307012bd201832505e900c192a274c)) (N 8626665 (L 0x103405297a4019280cbd250d1310b870064a83274c) (N 8635024 (L 0x103406257a4019280cbd200c91905e900648ca274c) (L 0x5803297a40286814bd201432905e900a194c272c)))))) (N 8810019 (N 8810000 (N 8635905 (N 8635464 (L 0x6803257a40306812bd201832505e900c192c272c) (L 0x3805297a4018a814bd200c5302cd90062989274c)) (N 8809990 (L 0x3806257a4018a814bd200c52905e9006294c272c) (L 0x10380589b34818b044d9a40c58a06cd386318c478c))) (N 8810014 (N 8810011 (L 0x10680385b348307042d9a41838606cd02850a1a74c) (L 0x340529b94818b044d9a40c58a06cd386294a274c)) (N 8810015 (L 0x640325b948307042d9a41838606cd38a194a274c) (N 8810018 (L 0x340529b94818b044d9a40c58a06cd306318c478c) (L 0x640325b948307042d9a41838606cd2866234263c))))) (N 8810457 (N 8810078 (N 8810021 (L 0x340529b94818b044d9a40c58a06cd306318c478c) (L 0x640325b948307042d9a41838606cd38a194a274c)) (N 8810188 (L 0x340529b94818d042d9a40c68606cd30660cc478c) (N 8810189 (L 0x540329b948287044d9a41438a06cd306294a274c) (L 0x640325b948307042d9a41838606cd30a194a274c)))) (N 8810477 (N 8810459 (L 0x340529b94018a814dca40c52a06e50062a46274c) (L 0x640325b940306812dca41832606e500c1a26274c)) (N 8810519 (L 0x340529b94019280cdca40c91a06e520648d226cc) (N 8810547 (L 0x340529b94018c812dca40c62606e50063226274c) (L 0x980319b94048680cdca42431a06e521218d226cc))))))))) (N 9403224 (N 9393459 (N 9005466 (N 8819824 (N 8810607 (N 8810567 (N 8810566 (L 0xa80315b94050680adca42831606e521418b226cc) (L 0x580329b940286814dca10c52905e900a1a46274c)) (N 8810586 (L 0x680325b940306812dca10c52905e900c1a26274c) (L 0x380529b94018a814dca10c52905e90062a46274c))) (N 8810987 (N 8810986 (L 0x380529b94018c812dca10c52905e90063226274c) (L 0x580329b940286814dca10c91905e908648ca274c)) (N 8811426 (L 0x680325b940306812dca10c91905e908648ca274c) (N 8811867 (L 0x380529b94018a814dca00c53026f108648ca274c) (L 0x380625b94018a814dca10c91905e908648ca274c))))) (N 8821125 (N 8820244 (N 8819825 (L 0x58034ab34028682559a0143490acd306295226cc) (L 0x680346b34030682359a0183450acd30a195226cc)) (N 8820245 (L 0x58034ab34028682559a01432906e500a194a274c) (N 8820684 (L 0x680346b34030682359a01832506e500c192a274c) (L 0x38054ab34018a82559a00c53026f10062989274c)))) (N 8830385 (N 8829944 (L 0x380646b34018a82559a00c52906e5006294a274c) (L 0x380529b94018a814dca00c53026f10062989274c)) (N 9004668 (L 0x380625b94018a814dca00c52906e5006294c272c) (N 9005046 (L 0x340529d94819300ceca40c91a076500688c62b4c) (L 0x380529d94019280ceca40d11a0b4d086294a474c)))))) (N 9199149 (N 9198960 (N 9014724 (N 9014304 (L 0x380919d94018a814eca40c52a076508648ca474c) (L 0x38054ad34019280ceca00c919076500648ca2b4c)) (N 9023984 (L 0x380919d94018a82569a00c5290765006294a2b4c) (L 0x30308531ec8018a814eca00c5290765006294c2b2c))) (N 9198978 (N 9198974 (L 0x10380589e34818b044f1a40c58a078d306318c4b8c) (L 0x340529e94818b044f1a40c58a078d386294a2b4c)) (N 9198981 (L 0x340529e94818b044f1a40c58a078d2866234263c) (N 9198998 (L 0x340529e94818b044f1a40c58a078d306318c4b8c) (L 0x340529e94819300cf4a40c91a07a520648d22ccc))))) (N 9208785 (N 9199439 (N 9199419 (L 0x340529e94819300cf4a40c91a07a500688c62d4c) (L 0x340529e94018a814f4a40c52a07a50062a462d4c)) (N 9199527 (L 0x340529e94019280cf4a40c91a07a520648d22ccc) (N 9199947 (L 0x380529e94019280cf4a10c52905e9086294a274c) (L 0x380919e94018a814f4a10c91905e908648ca274c)))) (N 9218465 (N 9209205 (L 0x38054ae34019280cf4a00c91907a500648ca2d4c) (L 0x380919e94018a82571a00c52907a5006294a2d4c)) (N 9393441 (L 0x30380531bc8018a814f4a00c52907a5006294c2d2c) (N 9393455 (L 0x2034053188d018a818c4680c5310623406298c211c) (L 0x1c3046318c4e18a814a5270c5290529386294a214c))))))) (N 9393991 (N 9393900 (N 9393485 (N 9393466 (N 9393462 (L 0x1431096301ca19882340e50cc450a072866234203c) (L 0x183806318c4e18a814a5270c5290529386294a214c)) (N 9393479 (L 0x1431096301c850700b232428316091921418b240cc) (L 0x183806318c4819300d23240c91a091920648d240cc))) (N 9393630 (N 9393525 (L 0x3004c18364618a818c4630c5310623186298c211c) (L 0x183806318c4618a818c4630c5310623186298c211c)) (N 9393632 (L 0x183046318c4819300d23240c91a091920648d240cc) (N 9393896 (L 0x3004c18364c286814a52614329052930a194a214c) (L 0x18046303c40c0c0981e240c52a0919206295240cc))))) (N 9393924 (N 9393919 (N 9393907 (L 0x14340c4681ca19882340e40c52a0919206295240cc) (L 0x14340c4681ca19882340e30c96109071864b12203c)) (N 9393920 (L 0x1c5403294a5619303180e418326091920c193240cc) (N 9393923 (L 0x183806318c4c18d018c6240c91a091920648d240cc) (L 0x14340c4681ce60608cc62418326091920c193240cc)))) (N 9393963 (N 9393926 (L 0x183806318c4618a818c4630c56103231862b06211c) (L 0x1c5403294a4618a818c4630c56103231862b06211c)) (N 9393966 (L 0x14340c4681cc19900cc6240c6260919206313240cc) (N 9393987 (L 0x183806318c4618a818c4630c56103231862b06211c) (L 0x183046318c4c18b014a5240c52a0919206295240cc)))))) (N 9394513 (N 9394074 (N 9394010 (N 9394008 (L 0x10a40316464c287014a52428316091921418b240cc) (L 0x183046318c4218a818c4610c5290529086294a214c)) (N 9394050 (L 0x1c5403294a4218a818c4610c5290529086294a214c) (L 0x183046318c4218a818c4610c5290529086294a214c))) (N 9394403 (N 9394075 (L 0x1094031a464a18c812c4a30d1a103071868d06203c) (L 0x10a40316464a18c812c4a30d1a103071868d06203c)) (N 9394428 (L 0x1038091a464c19900cc6240c6260919206313240cc) (N 9394430 (L 0xc34053188cc18a814a5210c919052908648ca214c) (L 0xc34053188cc286814a5210c919052908648ca214c))))) (N 9397604 (N 9394953 (N 9394514 (L 0xc34053188cc18a814a5210d119032908688c6214c) (L 0xc34053188cc286814a5210d119032908688c6214c)) (N 9395310 (L 0xc34053188c01a280c65210d119032908688c6214c) (N 9395394 (L 0xc34053188cc18a814a5210c919052908648ca214c) (L 0xc34053188c01a280c65210d119032908688c6214c)))) (N 9397644 (N 9397624 (L 0x10c40316264860680b13243034601a92181a23414c) (L 0x10a40316464850a80723242850e0919214287240cc)) (N 9403182 (L 0x1094031a464848c80723242460e0919212307240cc) (N 9403184 (L 0x340548ca4a18a818c4650c5310623286298c211c) (L 0x640344ca403068226520183450329286298c211c)))))))) (N 9424941 (N 9405163 (N 9403688 (N 9403272 (N 9403266 (N 9403245 (L 0x340548ca4018c82265200c6450329286298c211c) (L 0x380548ca4018a82465200c5490329306295220cc)) (N 9403268 (L 0x380548ca4a1a281940e50d1310a0720688c6414c) (L 0x680344ca40306822652018345032930a195220cc))) (N 9403664 (N 9403622 (L 0xc34096241c218a814a5210c5290529086294c212c) (L 0x1038091a464819300d232b303450a0738c1a26214c)) (N 9403685 (L 0x1038091a464018c82265260cc1a063140660b4209c) (N 9403686 (L 0x1034091a464018a82465260c54a03293062a46214c) (L 0x1034091a464018a82465250ca15062528650aa214c))))) (N 9403731 (N 9403693 (N 9403692 (L 0x680344ca4030682265250ca15062528650aa214c) (L 0xc340560c8c848700d23210c919052908648cc212c)) (N 9403711 (L 0xc340560c8c850700b23210c919052908648cc212c) (N 9403712 (L 0x580348ca4028682465210c54903290862a54206c) (L 0x680344ca4030682265210c54903290862a54206c)))) (N 9404151 (N 9403752 (L 0xc380560c8c018a82465210c54903290862a54206c) (L 0xc340560c8c018c82265210c54903290862a54206c)) (N 9404568 (L 0x380548ca4218b014a5200c95101a9086294c212c) (N 9404592 (L 0x380644ca4018a82465250ca15062528650aa214c) (L 0x380644ca4218a814a5210c5290529086294c212c)))))) (N 9413828 (N 9405982 (N 9405562 (N 9405542 (L 0x10a40316464218a814a5210c56103230862b05212c) (L 0x43405294a461a285060e030385019918688d4206c)) (N 9405582 (L 0x43805294a4619283120e30c919052918648cc212c) (L 0x43405294a4619283120e30c919052918648cc212c))) (N 9412946 (N 9406422 (L 0x43405294a461a305060e30d119032918688d4206c) (L 0x43405294a461a285060e30d119032918688d4206c)) (N 9412951 (L 0x1c680344ca4818b01523240c52a0919206295440ac) (N 9413391 (L 0xc34055282c219280ca5210c919052908648ca214c) (L 0xc34055282c219300ca5210c919052908648ca214c))))) (N 9414821 (N 9414362 (N 9413832 (L 0x10340626464818b01523240c52a0919206295440ac) (L 0xc34055282c219280ca5210c919052908648ca214c)) (N 9414382 (L 0xc403446a4060702235210d1a103070868d03206c) (N 9414402 (L 0x43809194a4219280ca5210c96109070864b03212c) (L 0x43409194a4219280ca5210c96109070864b03212c)))) (N 9415681 (N 9415241 (L 0x4380548ca4032300665201910d03290864a83214c) (L 0x4340548ca421a300c65230d11903290868983214c)) (N 9423622 (L 0x4340548ca421a280c65230d11903290868983214c) (N 9424061 (L 0x43409194a421a280c65210d1a203070868d03206c) (L 0x43405294a421a280c65230d11a032918688c6214c))))))) (N 9609259 (N 9599980 (N 9598189 (N 9433321 (N 9432882 (L 0x43405294a401a301835200d11903290868983214c) (L 0x43409194a421a280c65210d1a103070868d03206c)) (N 9433761 (L 0x43405294a421a280c65230d119032918688c6214c) (L 0x43405294a401a300c65200d13101a90868983214c))) (N 9598629 (N 9598190 (L 0x1434053188cc18a815232014329052900a194a214c) (L 0x1434053188cc286815232018325052900c192a214c)) (N 9599070 (L 0x1434053188c019280ca5200c95101a90064a83214c) (N 9599960 (L 0x1434053188c019280ca5200c919052900648ca214c) (L 0xc803152a4060700a95203038501990181c2320cc))))) (N 9608310 (N 9607429 (N 9600000 (L 0xa803154a4050b006a5202850d0529014286a214c) (L 0x9803194a4048d006a5202460d0529012306a214c)) (N 9607430 (L 0x5803294a40286814a52014329052900a194c212c) (N 9607869 (L 0x6803254a40306812a52018325052900c192c212c) (L 0x3805294a4018a814a5200c53104a90062989214c)))) (N 9608800 (N 9608780 (L 0x3806254a4018a814a5200c5290529006294c212c) (L 0xc803446a4060702235203031504a901818a9214c)) (N 9608820 (L 0x4380919894050b006a5202850d0529014286c212c) (N 9609239 (L 0x4340919894048d006a5202460d0529012306c212c) (L 0x6803254a40313006a5201890d052900c486c212c)))))) (N 9803240 (N 9627300 (N 9618040 (N 9609699 (L 0x5803294a40295006a52014a0d052900a506c212c) (L 0x3805294a4018d012a5200c6250529006312c212c)) (N 9618479 (L 0xa803154a4050700aa52028315052901418aa214c) (N 9618519 (L 0x6803254a40307012a52018325052900c192a214c) (L 0x3809506a4018d012a5200c6250529006312a214c)))) (N 9627759 (N 9627739 (L 0x9803194a4048700ca52024319052901218ca214c) (L 0x5803294a40287014a52014329052900a194a214c)) (N 9802349 (L 0x3809194a4018b014a5200c5290529006294a214c) (N 9802790 (L 0x380529894018a814c4a00c53104a90062989214c) (L 0x380625894018a814c4a00c5290625006294c212c))))) (N 9812559 (N 9803299 (N 9803279 (L 0x43409194a4219280ca5203031504a901818a9214c) (L 0x6803258940313006c4a01890d062500c486c212c)) (N 9812500 (L 0x5803298940295006c4a014a0d062500a506c212c) (N 9812519 (L 0xa80315894050700ac4a028315062501418aa214c) (L 0x6803258940307012c4a018385060d00c1c2620cc)))) (N 9821779 (N 9821760 (L 0x3805312a4018d012c4a00c685060d006342620cc) (L 0x980319894048700cc4a024319062501218ca214c)) (N 9821799 (L 0x5803298940287014c4a014389060d00a1c4620cc) (N 10016259 (L 0x380529894018b014c4a00c589060d0062c4620cc) (L 0x3805294a4019300ca5200c919052900648ca214c)))))))))
set_option maxRecDepth 200000 in
private def T_A_W3 : WTree := N 12894311 (N 12505643 (N 12313934 (N 12311179 (N 12310761 (N 12310675 (N 12310669 (N 12310652 (L 0x10380588f64818b0447b240c58a03d902850a1a74c) (N 12310657 (L 0x10380588f64818b0447b240c58a03d9306318c4d8c) (L 0x10580388f6482870447b241438a03d9306318c4d8c))) (N 12310671 (L 0x3405297a4818b0447b240c58a03d9386294a178c) (N 12310673 (L 0x5403297a482870447b241438a03d9386294a178c) (L 0x3405297a4818b0447b240c58a03d9306318c4d8c)))) (N 12310682 (N 12310677 (L 0x5403297a482870447b241438a03d928662342a3c) (N 12310678 (L 0x3405297a4619282968e30c9510b47306318c4d8c) (L 0x5403297a4619282968e30c9510b47306318c4d8c))) (N 12310721 (N 12310715 (L 0xc40315b8c619282968e30c9510b4721818b146cc) (L 0x3405297a4818b0447b240c58a03d95981a34263c)) (N 12310741 (L 0x6403257a4218d018f6210c63207b1086318c4d8c) (L 0x5403297a4218d018f6210c63207b1086318c4d8c))))) (N 12310868 (N 12310805 (N 12310762 (L 0x3805297a4219282970e10c9510b87306294a1d8c) (N 12310766 (L 0x5803297a4219282970e10c9510b87306294a1d8c) (L 0xc80315b8c219282970e10c9510b8721818b146cc))) (N 12310825 (L 0x6803257a4218a818f4610c53107a3086298c2d1c) (N 12310846 (L 0x5803297a4218a818f4610c53107a3086298c2d1c) (L 0x5403297a421a281970e10d1310b87306294a1d8c)))) (N 12311135 (N 12311115 (L 0x6403257a4219282970e10c9510b8700c8866274c) (N 12311116 (L 0x3405297a4018a814bd240c52a09d90062a46274c) (L 0x5403297a40286814bd241432a09d900a1a46274c))) (N 12311156 (N 12311155 (L 0x3405297a4019280cbd240c91a09d920648d246cc) (L 0x6403257a40312806bd241890e09d920c487246cc)) (N 12311159 (L 0x3405297a4018a814bd240c52a09d90062a46274c) (L 0x6403257a40312806bd241890e09d920c487246cc)))))) (N 12312080 (N 12311243 (N 12311205 (N 12311198 (L 0x5403297a40294806bd2414a0e09d920a507246cc) (N 12311200 (L 0x3805297a4018a814bd240c52a09d90062a46274c) (L 0x5803297a40286814bd241432a09d900a1a46274c))) (N 12311207 (L 0x9803197a4048680cbd242431a09d921218d246cc) (N 12311224 (L 0xc80315b8c060680adc64303160ad321818b146cc) (L 0x5803297a40286814bd210c52907a500a1a46274c)))) (N 12311266 (N 12311244 (L 0x6803257a40312806bd241910e03e92864a942a3c) (N 12311246 (L 0x3805297a4018a814bd210c52907a50062a46274c) (L 0x6803257a40312806bd210c52907a5086294a1d8c))) (N 12311644 (N 12311639 (L 0x5803297a40294806bd210c52907a5086294a1d8c) (L 0x3809197a4018a814bd240c52a09d9206295246cc)) (N 12312059 (L 0x5803297a40286814bd210c91907a508648ca1d8c) (L 0x3405297a4018c812bd240c62609d9206313246cc))))) (N 12313055 (N 12312086 (N 12312083 (L 0x3805297a4018a814bd240c5320ad3206299146cc) (N 12312084 (L 0x68090d7a40306812bd241832609d920c193246cc) (L 0x3805297a4018a814bd210c91907a508648ca1d8c))) (N 12312523 (L 0x68090d7a40306812bd210c91907a508648ca1d8c) (N 12312526 (L 0x580a0d7a40286814bd241432a09d920a195246cc) (L 0x580a0d7a40286814bd210c91907a508648ca1d8c)))) (N 12313095 (N 12313074 (L 0xc40315b8c060700adc64303160ad30868d062c3c) (N 12313075 (L 0x9403197a4219282970e10c9604d870864b122c3c) (L 0xa403157a4050b006bd210c9604d870864b122c3c))) (N 12313514 (N 12313513 (L 0x9403197a4048d006bd210c9604d870864b122c3c) (L 0x5403297a4219282970e10c9510b8718648ca1b8c)) (N 12313933 (L 0x6403257a403230067d210c9510b8700c8866274c) (L 0x4340531e8c0287014bd210d1310b8718688c61b8c))))))) (N 12340772 (N 12322712 (N 12321344 (N 12320504 (N 12314374 (L 0x64090d7a40307012bd210d1310b8718688c61b8c) (N 12320482 (L 0x540a0d7a40287014bd210d1310b8718688c61b8c) (L 0x580348fa402868247d201434903e940629942a9c))) (N 12320902 (L 0x680344fa40312806bd201890d05e900c486a274c) (N 12321342 (L 0x580348fa402868247d201432905e900a194a274c) (L 0x380548fa4018a8247d200c53106e30062989274c)))) (N 12322272 (N 12321784 (L 0x68090d7a403068227d201832505e900c192a274c) (N 12322253 (L 0x580a0d7a402868247d201432905e900a194a274c) (L 0xc80315b8c060700adc603031506e301818a9274c))) (N 12322293 (N 12322273 (L 0x9803197a4218a814f4a60c91a07a50862b052d2c) (L 0xa803157a4050b006bd202850d05e9014286a274c)) (N 12322711 (L 0x9803197a4048d006bd202460d05e9012306a274c) (L 0x580348fa4218a814f4a60c91a07a50862a851d8c))))) (N 12331531 (N 12323172 (N 12322732 (L 0x680344fa40313006bd201890d05e900c486a274c) (N 12323151 (L 0x580348fa40295006bd2014a0d05e900a506a274c) (L 0x380548fa4018b0247d200c53106e30062989274c))) (N 12330602 (L 0x380548fa4018d0227d200c62505e9006312a274c) (N 12331493 (L 0x3805297a4018a814bd200c53106e30062989274c) (L 0x4340919e94219280cf4a03031506e301818a9274c)))) (N 12340304 (N 12331532 (L 0x5803297a4e19440abe260c91907a530648ca1d8c) (N 12331552 (L 0x6803257a40313006bd201890d05e900c486c0f8c) (L 0x5803297a40295006bd2014a0d05e900a506c0f8c))) (N 12340753 (N 12340752 (L 0x3806257a4018a818dc600c52905e9006294a274c) (L 0x4340919e94219280cf4a02431905e901218ca274c)) (N 12340771 (L 0xa803157a4050700abd202831505e901418aa274c) (L 0x580331b8c0287018dc601438903d900a1c4626cc)))))) (N 12505222 (N 12505129 (N 12350013 (N 12340791 (L 0x6803257a40307012bd201838503d900c1c2626cc) (N 12340812 (L 0x380531b8c018b018dc600c58903d90062c4626cc) (L 0x380531b8c018d012bd200c68503d9006342626cc))) (N 12350032 (L 0x9803197a4048700cbd202431905e901218ca274c) (N 12350052 (L 0x5803297a40287014bd201438903d900a1c4626cc) (L 0x3805297a4018b014bd200c58903d90062c4626cc)))) (N 12505158 (N 12505150 (L 0x122050cfc4090a4067e204850c83f1386318c4d8c) (N 12505152 (L 0x34052a764e18a814f4a70c52907a5386294a1d8c) (L 0x54032a764e18a814f4a70c52907a5386294a1d8c))) (N 12505163 (N 12505159 (L 0x34052a764619282970e30c9510b87386294a1d8c) (L 0x54032a764619282970e30c9510b87386294a1d8c)) (N 12505202 (L 0xc40316b4c619282970e30c9510b8721818b126cc) (L 0x640326764218d018ee210c6320771086318c4b8c))))) (N 12505604 (N 12505595 (N 12505592 (L 0x54032a764218d018ee210c6320771086318c4b8c) (N 12505593 (L 0x34052a764018a8153b240c52a05e90062a46474c) (L 0x54032a76402868153b241432a05e900a1a46474c))) (N 12505597 (L 0x34052a764018a8153b240c52a05e90062a46474c) (N 12505602 (L 0x54032a76402868153b241432a05e900a1a46474c) (L 0x94031a764048680d3b230c9604d871864b122c3c)))) (N 12505636 (N 12505616 (L 0xc40316b4c060680b5a630c9604d871864b122c3c) (N 12505621 (L 0x34052a764019280d3b240c91a05e920648d226cc) (L 0x54032a76402868153b241432a05e900a1a46474c))) (N 12505640 (N 12505637 (L 0x64032676403128073b241890e05e920c487226cc) (L 0x34052a764018a8153b240c52a05e90062a46474c)) (N 12505641 (L 0x64032676403128073b241890e05e920c487226cc) (L 0x34052a764018a8153b240c52a05e90062a46474c)))))))) (N 12699642 (N 12515801 (N 12514879 (N 12505812 (N 12505772 (N 12505660 (L 0x64032676403128073b241890e05e908633064b8c) (N 12505663 (L 0x54032a76402948073b2414a0e05e920a507226cc) (L 0x54032a76402948073b2414a0e05e908633064b8c))) (N 12505791 (L 0xc40316b4c060680b5a64303160cd31868d062c3c) (N 12505792 (L 0x94031a764219282968e30c9604d871864b122c3c) (L 0xa40316764050a8073b230c9604d871864b122c3c)))) (N 12506540 (N 12506230 (L 0x94031a764048c8073b230c9604d871864b122c3c) (N 12506231 (L 0x54032a764219282968e10c919076508648ca1b8c) (L 0x64032676403228067d210c919076500c8866474c))) (N 12506651 (N 12506650 (L 0x34052a764018c8133b240c62605e9206313226cc) (L 0x4304631dc402868153b230d1310b8708688c61b8c)) (N 12507091 (L 0x64090e76403068133b230d1310b8708688c61b8c) (L 0x540a0e76402868153b230d1310b8708688c61b8c))))) (N 12514990 (N 12514921 (N 12514899 (L 0x540348fa402868247d201434903e9286298c271c) (N 12514901 (L 0x340548fa4018a8247d200c54903e9286298c271c) (L 0x640344fa403128073b201890d09d900c486a474c))) (N 12514970 (L 0x540348fa402948073b2014a0d09d900a506a474c) (N 12514989 (L 0xc80316b4c060680b5a60303150ad301818a9474c) (L 0x98031a764218a814eca10c5290765086294c2b2c)))) (N 12515390 (N 12515010 (L 0xa80316764050a8073b202850d09d9014286a474c) (N 12515339 (L 0x98031a764048c8073b202460d09d9012306a474c) (L 0x34091a764018a8247d200c52909d9006294a474c))) (N 12515429 (N 12515428 (L 0xc80316b4c060680b5a610c91907650181a23474c) (L 0x580348fa4218a814eca60c91885f128c1a26178c)) (N 12515449 (L 0x680344fa403128073b201890d09d900c486a474c) (L 0x580348fa402948073b2014a0d09d900a506a474c)))))) (N 12534348 (N 12515889 (N 12515848 (N 12515829 (L 0x340548fa4018c8227d200c62509d9006312a474c) (N 12515830 (L 0x14340531b8c048680d3b210c91907650121a83474c) (L 0xa8050e764050680b3b202831509d901418aa474c))) (N 12515849 (L 0x1c340919e9402868247d20143310ad300a1989474c) (N 12515868 (L 0x68090e76403068227d201832509d900c192a474c) (L 0x380548fa4018a8247d200c5310ad30062989474c)))) (N 12516309 (N 12516270 (L 0x380548fa4018c8227d200c62509d9006312a474c) (N 12516289 (L 0x98060e764048680d3b202431909d901218ca474c) (L 0x580a0e76402868247d201432909d900a194a474c))) (N 12525089 (N 12525088 (L 0x380644fa4018a8247d200c52909d9006294a474c) (L 0x1c380919e9402868153b20143310ad300a1989474c)) (N 12525529 (L 0x68090e76403068133b201832509d900c192c0f8c) (L 0x580a0e76402868153b201432909d900a194c0f8c))))) (N 12699619 (N 12699610 (N 12534789 (L 0x380532b4c018a8195a600c5310ad3006298c471c) (N 12699609 (L 0x380626764018a8195a600c52909d9006294a474c) (L 0x1200c588f6481c02c47b240c58223d92062c501ec8))) (N 12699612 (L 0x10380588f64818b0447b240c58a03d9386318c478c) (N 12699618 (L 0x10580388f6482870447b241438a03d9386318c478c) (L 0x10380588f64818b0447b240c58a03d9306318c478c)))) (N 12699633 (N 12699623 (L 0x10580388f6482870447b241438a03d9306318c478c) (N 12699632 (L 0xc2031734c060640b9a60303148cd321818b126cc) (L 0x3405297a4818b0447b240c58a03d9386294a178c))) (N 12699636 (N 12699635 (L 0x5403297a482870447b241438a03d9386294a178c) (L 0x3405297a4818b0447b240c58a03d9306318c478c)) (N 12699637 (L 0x3405297a4818b0447b240c58a03d928662342c3c) (L 0x5403297a482870447b241438a03d928662342c3c))))))) (N 12700649 (N 12699832 (N 12699680 (N 12699661 (N 12699644 (L 0x9403197a4619282958e30c9510ac721218d226cc) (N 12699656 (L 0x8c8031734c060640b9a60303148cd321818b126cc) (L 0x3405297a4819300cbd240c91a05e920648d226cc))) (N 12699676 (L 0x5403297a4218d018de210c63206f1086318c478c) (N 12699677 (L 0x6403257a48313006bd241890e05e920c487226cc) (L 0x3405297a4818b0447b240c58a03d938c198c478c)))) (N 12699700 (N 12699681 (L 0x6403257a48313006bd241890e05e920c487226cc) (N 12699683 (L 0x3405297a4218d018de210c63206f1086318c478c) (L 0x6403257a4218d018de210c63206f1086318c478c))) (N 12699812 (N 12699703 (L 0x5403297a48295006bd2414a0e05e920a507226cc) (L 0x5403297a4218d018de210c63206f1086318c478c)) (N 12699831 (L 0xc8031734c060640b9a60303148cd321818b126cc) (L 0x9403197a4219282958e10c9510ac7286312c2d2c))))) (N 12700190 (N 12700119 (N 12699852 (L 0xa403157a4219282958e10c9510ac7214287226cc) (N 12700099 (L 0x9403197a4219282958e10c9510ac7212307226cc) (L 0x5403297a40286814bd241432a05e900a1a46274c))) (N 12700121 (L 0x3405297a4018a814bd240c52a05e90062a46274c) (N 12700141 (L 0x6403257a40312806bd241890e05e920c487226cc) (L 0x5403297a40294806bd2414a0e05e920a507226cc)))) (N 12700230 (N 12700209 (L 0xc2031734c218a818dc60303148cd3086294a178c) (N 12700210 (L 0x9803197a4218a818dc610c52906e5086294a178c) (L 0xa803157a4050a806bd210c52906e5086294a178c))) (N 12700610 (N 12700559 (L 0x9803197a4048c806bd210c52906e5086294a178c) (L 0x3409197a4018a814bd240c52a05e9206295226cc)) (N 12700648 (L 0xc8031734c060640b9a610c91906e50181a23274c) (L 0x5803297a4218a818dc690c52905e90862a46178c)))))) (N 12709907 (N 12701069 (N 12701049 (N 12700669 (L 0x6803257a40312806bd241910e03e90862a46178c) (N 12701021 (L 0x5803297a40294806bd241520e03e90862a46178c) (L 0x3405297a4018c812bd240c62605e9206313226cc))) (N 12701050 (L 0x4304631bc4048680cbd210c91906e50121a83274c) (N 12701068 (L 0xa8050d7a4050680abd210c91906e508648ca178c) (L 0x4304631bc40286814bd20143308cd3086294a178c)))) (N 12701490 (N 12701088 (L 0x68090d7a40306812bd210c52906e5086294a178c) (N 12701109 (L 0x3805297a4018a814bd200c5308cd3086294a178c) (L 0x3805297a4018c812bd210c52906e5086294a178c))) (N 12701529 (N 12701509 (L 0x98060d7a4048680cbd210c91906e508648ca178c) (L 0x580a0d7a40286814bd210c52906e5086294a178c)) (N 12709906 (L 0x3806257a4018a814bd210c52906e5086294a178c) (L 0x105403297a4a19282970e50c9510b870482941a6cc))))) (N 12720007 (N 12710767 (N 12710326 (L 0x106403257a40312806bd201890d05e900c486a274c) (N 12710327 (L 0x14340531e8c8287014bd22143320cd300a1989274c) (L 0x68090d7a48307012bd201832505e900c192a274c))) (N 12719566 (L 0x580a0d7a48287014bd201432905e900a194a274c) (N 12719567 (L 0x34610325dc40286814bd20143308cd300a1989274c) (L 0x68090d7a40306812bd201832505e900c192c0f8c)))) (N 12894112 (N 12728826 (L 0x580a0d7a40286814bd201432905e900a194c0f8c) (N 12729267 (L 0x38053334c018a4199a600c5308cd3006298c271c) (L 0x3806257a4018a4199a600c52905e9006294a274c))) (N 12894121 (N 12894116 (L 0x310529bc4018a214de200c52846f1386294a478c) (L 0x310529bc4018a214de200c52846f1306318c478c)) (N 12894310 (L 0x510329bc40286214de201432846f1306318c478c) (L 0x510329bc4c19240cbe260c91885f130648ca478c))))))))) (N 13478217 (N 13283080 (N 13088770 (N 12904787 (N 12894709 (N 12894650 (N 12894559 (L 0x610325bc48312206de241890c46f100c8866274c) (N 12894599 (L 0x510329bc40286214de241432846f100a1a46274c) (L 0x310529bc4018a214de240c52846f10062a46274c))) (N 12894688 (L 0xc80315b8c060680adc643031606e321818b126cc) (N 12894689 (L 0x510329bc4218a4199a610c52885f1086294a478c) (L 0x610325bc40312206de201890c46f1086294a478c)))) (N 12895969 (N 12895528 (L 0x510329bc40294206de2014a0c46f1086294a478c) (N 12895529 (L 0xc32053334c0286214de210c91885f108648ca478c) (L 0x61090dbc40306212de201832446f108648ca478c))) (N 12903947 (N 12903946 (L 0x510a0dbc40286214de201432846f108648ca478c) (L 0x10510329bc4c19240cbe260c91885f105060a1a69c)) (N 12904786 (L 0x10610325bc40312206de201890c46f100c486a274c) (L 0x1432053334c8286214de201433106e300a1989274c))))) (N 13088593 (N 12923747 (N 12905227 (L 0x61090dbc48306212de201832446f100c192a274c) (N 12923306 (L 0x510a0dbc48286214de201432846f100a194a274c) (L 0x380531b8c018a818dc600c53106e3006298c271c))) (N 13088572 (L 0x310625bc4018a818dc600c52846f1006294a274c) (N 13088582 (L 0x310529dc4018a214ee200c5284771386318c478c) (L 0x610325dc40306212ee2018324477102850a1ab4c)))) (N 13088600 (N 13088596 (L 0x310529dc4018a214ee200c5284771386294a178c) (N 13088597 (L 0x610325dc40306212ee2018324477138a194a178c) (L 0x310529dc4018a214ee200c5284771306318c478c))) (N 13088603 (N 13088601 (L 0x610325dc40306212ee201832447712866234463c) (L 0x310529dc4018a214ee200c5284771306318c478c)) (N 13088660 (L 0x610325dc40306212ee2018324477138a194a178c) (L 0x310529dc4018c212ee200c624477130660cc478c)))))) (N 13089569 (N 13089129 (N 13089041 (N 13088771 (L 0x580329dc40286214ee20143284771306294a178c) (N 13089039 (L 0x680325dc40306212ee2018324477130a194a178c) (L 0x310529dc4018a214ee240c52847710062a462b4c))) (N 13089059 (L 0x610325dc40306212ee2418324477100c1a262b4c) (N 13089101 (L 0x8380529dc4019220cee200c918477120648d22acc) (L 0x310529dc4018c212ee240c624477100632262b4c)))) (N 13089149 (N 13089130 (L 0x910319dc4048620cee2024318477121218d22acc) (N 13089148 (L 0xa10315dc4050620aee2028314477121418b22acc) (L 0x580329dc40286214ee2414328477100a1a462b4c))) (N 13089189 (N 13089168 (L 0x680325dc40306212ee2418324477100c1a262b4c) (L 0x310529dc4018a214ee240c52847710062a462b4c)) (N 13089568 (L 0x310529dc4018c212ee240c624477100632262b4c) (L 0x510329dc44287014ee2014328477108648ca178c))))) (N 13098827 (N 13098406 (N 13090008 (L 0x610325dc44307012ee2018324477108648ca178c) (N 13090449 (L 0x310529dc4018a214ee240c532076308648ca178c) (L 0x310625dc4018a214ee200c528477108648ca178c))) (N 13098407 (L 0x10580329dc48286214ee241432847714062994269c) (N 13098826 (L 0x10680325dc48306212ee2418324477160629542cac) (L 0x10510329dc48287014ee2014328477100a194a2b4c)))) (N 13108526 (N 13099266 (L 0x10610325dc48307012ee2018324477100c192a2b4c) (N 13099707 (L 0x10310529dc4818a214ee200c531076300629892b4c) (L 0x10310625dc4818a214ee200c5284771006294a2b4c))) (N 13283062 (N 13108967 (L 0x310529dc4018a214ee200c531076300629892b4c) (L 0x310625dc4018a214ee220c52a0771006294c4b8c)) (N 13283076 (L 0x510329ec40286214f6201432847b1306318c4b8c) (L 0x510329ec40286214f6201432847b1386294a1b8c))))))) (N 13477754 (N 13293747 (N 13283610 (N 13283251 (N 13283083 (L 0x510329ec40286214f6201432847b12866234263c) (N 13283120 (L 0x510329ec40286214f6201432847b1306318c4b8c) (L 0x310529ec4018a214f6200c52847b138c198c4b8c))) (N 13283521 (L 0x580329ec40286214f6201432847b1306294a1b8c) (N 13283561 (L 0x510329ec40286214f6241432847b100a1a462d4c) (L 0x310529ec4018a214f6240c52847b10062a462d4c)))) (N 13284049 (N 13283629 (L 0x910319ec4048620cf6202431847b121218d22ccc) (N 13283649 (L 0x580329ec40286214f6210c52885f100a1a462d4c) (L 0x310529ec4018a214f6210c52885f10062a462d4c))) (N 13292887 (N 13284489 (L 0x510329ec44287014f6201432847b108648ca178c) (L 0x310529ec4018a214f6210c91885f108648ca178c)) (N 13293307 (L 0x10580329ec48286214f6241432847b140629942c9c) (L 0x10510329ec48287014f6201432847b100a194a2d4c))))) (N 13477561 (N 13477543 (N 13303007 (L 0x10310529ec4818a214f6200c53107a300629892d4c) (N 13477534 (L 0x310529ec4018a214f6200c53107a300629892d4c) (L 0x1420a143c40a1440a1e2050a1480f102850a1918c))) (N 13477555 (L 0x2034053188d018a818c4680c5310623406298c211c) (N 13477559 (L 0x1c3046318c4e18a414a6270c5288531386294a118c) (L 0x183806318c5018a818c4680c5310623406298c211c)))) (N 13477601 (N 13477563 (L 0x1431096301ca19882340e50cc450a072866234203c) (N 13477568 (L 0x183806318c4e18a414a6270c5288531386294a118c) (L 0x1431096301c860700b132430316089921818b140cc))) (N 13477627 (N 13477607 (L 0x183806318c5660682340eb303450a075981a34203c) (L 0x3004c18364218d018c6210c6320631086318c418c)) (N 13477732 (L 0x183806318c4218d018c6210c6320631086318c418c) (L 0x183046318c4c18a414a6260c5288531306294a118c)))))) (N 13478048 (N 13478007 (N 13478000 (N 13477997 (L 0x3004c18364831300723241890e091920c487240cc) (N 13477998 (L 0x1c3205294c4e18a414a6240c52a0919206295240cc) (L 0x1c3205294c4e18a414a6241432a091920a195240cc))) (N 13478001 (L 0x183806318c4c18d018c6240c52a0919206295240cc) (N 13478002 (L 0x14340c4681ca19882340e40c52a0919206295240cc) (L 0x14340c4681ca19882340e41432a091920a195240cc)))) (N 13478041 (N 13478021 (L 0x14340c4681ca19882340e30c96109071864b12203c) (N 13478026 (L 0x183806318c4c18d018c6240c91a091920648d240cc) (L 0x183806318c4218d018c6210c66203310863306418c))) (N 13478045 (N 13478042 (L 0x1c5203294c4e286414a6241890e091920c487240cc) (L 0x183806318c4e306098c6240c52a0919206295240cc)) (N 13478046 (L 0x14380c4681ce60608cc6241890e091920c487240cc) (L 0x183806318c4218d018c6210c66203310863306418c))))) (N 13478093 (N 13478088 (N 13478065 (L 0x1c5203294c4218d018c6210c66203310863306418c) (N 13478068 (L 0x14340c4681cc19900cc62414a0e091920a507240cc) (L 0x183806318c4218d018c6210c66203310863306418c))) (N 13478089 (L 0x183046318c4c18a414a6240c52a0919206295240cc) (N 13478091 (L 0x183046318c4c18a414a6241432a091920a195240cc) (L 0x1094031a464c18a414a6242431a091921218d240cc)))) (N 13478152 (N 13478110 (L 0x10c40316264c48640ca62430316089921818b140cc) (N 13478132 (L 0x183046318c4218a818c4610c5288531086294a118c) (L 0x1c5203294c4218a818c4610c5288531086294a118c))) (N 13478196 (N 13478177 (L 0x183046318c4218a818c4610c5288531086294a118c) (L 0x10c40316264a18c812c4a30d1a103071868d06203c)) (N 13478197 (L 0x1094031a464a18c812c4a30c96109071864b12203c) (L 0x10a40316464a18c812c4a30c96109071864b12203c)))))))) (N 13497494 (N 13487788 (N 13482186 (N 13478972 (N 13478636 (N 13478530 (L 0x1094031a464a18c812c4a30c96109071864b12203c) (N 13478635 (L 0x43046318c4c18b014a6210c918853108648ca118c) (L 0x43046318c4c19300ca6210c918853108648ca118c))) (N 13478945 (L 0x43046318c4032280665210c918853108648ca118c) (N 13478970 (L 0x1c6043318c4c19900cc6240c6260919206313240cc) (L 0x43046318c4c18a414a6210c918853108648ca118c)))) (N 13479412 (N 13479055 (L 0x43046318c4c286414a6210c918853108648ca118c) (N 13479056 (L 0x43046318c4c18a414a6210d118833108688c6118c) (L 0x43046318c4c286414a6210d118833108688c6118c))) (N 13481726 (N 13479496 (L 0x43046318c4c18a414a6210c918853108648ca118c) (L 0x43046318c4c18a414a6210d118833108688c6118c)) (N 13482166 (L 0x10c40316264860a80713243050e0899218287140cc) (L 0x10a4050e464850a80723250c63084712863188918c))))) (N 13487347 (N 13487306 (N 13487284 (L 0x14340625894848c80723250c63084712863188918c) (N 13487304 (L 0x540348ca402868246520143490329286298c211c) (L 0x340548ca4018a82465200c5490329286298c211c))) (N 13487326 (L 0x640344ca4a18a818c4650c5310623286298c211c) (N 13487346 (L 0x540348ca4a18a818c4650c5310623286298c211c) (L 0x380548ca4018a82465200c54903294062994209c)))) (N 13487394 (N 13487375 (L 0x580348ca4028682465201434903294062994209c) (N 13487390 (L 0xc34096241c218a414a6210c5288531086294c212c) (L 0x680344ca4a19282940e50c9510a0720c8866414c))) (N 13487744 (N 13487415 (L 0xc38096241c218a414a6210c5288531086294c212c) (L 0xc34096241c218a414a6210c5288531086294c212c)) (N 13487786 (L 0x1038091a464018a824652718344833138c1a26118c) (L 0x1034091a464018a82465260c54883313062a46118c)))))) (N 13488273 (N 13488227 (N 13487834 (N 13487795 (L 0x580348ca4028682465250ca15062528650aa118c) (N 13487833 (L 0x4304660cc4860700b13203034501a908648cc212c) (L 0x580348ca4218b014a6210c548833128c1a26118c))) (N 13487854 (L 0x680344ca4218b014a6210c548833120c8866414c) (N 13488206 (L 0x580348ca4218b014a6210c548833120a9066414c) (L 0x340548ca4018c82265271890c8531606295440ac)))) (N 13488234 (N 13488228 (L 0x380548ca4018a82465260c52885314062b06211c) (N 13488230 (L 0x380548ca4018a82465250ca15062528650aa118c) (L 0x1064090e464030682265250ca15062528650aa118c))) (N 13488253 (N 13488235 (L 0x4304660cc4848700d23202435101a908648cc212c) (L 0x4304660cc4850700b23210c918853108648cc212c)) (N 13488254 (L 0x4304660cc4028682465210c5288531086294c212c) (L 0x4304660cc4030682265210c5288531086294c212c))))) (N 13489265 (N 13488675 (N 13488294 (L 0x380548ca4018a82465210c5288531086294c212c) (N 13488670 (L 0x380548ca4018c82265210c5288531086294c212c) (L 0x10540a0e464028682465250ca15062528650aa118c))) (N 13488694 (L 0x4304660cc4848700d23210c918853108648cc212c) (N 13488714 (L 0x4304660cc4028682465210c5288531086294c212c) (L 0x380644ca4018a82465210c5288531086294c212c)))) (N 13490104 (N 13489664 (L 0x10c40316264062300635203110d01a90862b05212c) (N 13490084 (L 0x43205294c4619283120e30c918853118648cc212c) (L 0x43805294c461a305060e30d1188331286312a118c))) (N 13497488 (N 13490544 (L 0x43205294c4619303120e30c918853118648cc212c) (L 0x43205294c4619283120e30c918853118648cc212c)) (N 13497493 (L 0x1034052a464818b01523240c5320899206299140cc) (L 0x1c3209194c4219240ca6210c91a053108648ca118c))))))) (N 13692412 (N 13517004 (N 13507190 (N 13499363 (N 13497934 (L 0x1064090e464219240ca6210c91a053100c192c098c) (N 13498484 (L 0x10540a0e464219240ca6210c91a053100a194c098c) (L 0xc403446a4219240ca6210c96109070864b03212c))) (N 13499803 (L 0x4320548cc4032300665230c91a053118648ca118c) (N 13506753 (L 0x4320548cc4219240ca6230c91a05310864a83118c) (L 0x43046318c4219240ca6210c91885312062994409c)))) (N 13507744 (N 13507194 (L 0x10340626464818b01913240c52a0919206295240cc) (N 13507724 (L 0x43046318c4219240ca6210c9188531206295240cc) (L 0x43809194c421a240c66210d1a2030721818b4409c))) (N 13508183 (N 13507764 (L 0x43209194c4219240ca6210c96209070864b03212c) (L 0x9403506a4219240ca6210c96209070864b03212c)) (N 13508603 (L 0x43205294c4219300ca6201910d03290864a83118c) (L 0x43805294c421a240c66230d11883310868983118c))))) (N 13682732 (N 13682311 (N 13517443 (L 0x43209194c4219240ca6210c96109070864b03212c) (N 13517863 (L 0x43205294c4219300ca6230c91885310864a83118c) (L 0x43805294c421a240c66230d11883310868983118c))) (N 13682312 (L 0x1438053188c060a4241e203056020f10182b01858c) (N 13682731 (L 0x1438053188c0312806a5201890d052900c486a214c) (L 0x1434053188d018a81942601433104a900a1989214c)))) (N 13684522 (N 13683172 (L 0x68090d4a5818b01542a018325052900c192a214c) (N 13684082 (L 0x580a0d4a5018a819426014329052900a194a214c) (L 0xc803152a4060b00695203050d04a90182869214c))) (N 13691971 (N 13684542 (L 0xa8050d4a4050b006a5210c53084b10862989118c) (L 0x4340529894048d006a5210c53084b10862989118c)) (N 13691972 (L 0x346403264640286814a5201433104a900a1989214c) (L 0x68090d4a40306812a52018325052900c192c098c)))))) (N 13711861 (N 13702142 (N 13693801 (N 13692902 (L 0x580a0d4a40286814a52014329052900a194c098c) (N 13693781 (L 0xc803446a4060b00695203050d04a90182869214c) (L 0x68090d4a40313006a5210c53204b10862989118c))) (N 13701231 (L 0x14620344cc40295006a5210c53204b10862989118c) (N 13701672 (L 0x3805312a4018a81895200c53104a9006298c211c) (L 0x3806254a4018a81895200c5290529006294a214c)))) (N 13702601 (N 13702162 (L 0xc803152a4060700a95203031504a901818ac211c) (N 13702182 (L 0xa803154a4218a814c4a02850d0529014286a214c) (L 0x9803506a4218a814c4a02460d0529012306a214c))) (N 13703061 (N 13702621 (L 0x6803254a4218a814c4a01890d052900c486a214c) (L 0x5803312a4218a814c4a014a0d052900a506a214c)) (N 13711422 (L 0x3805312a4018d012a5200c6250529006312a214c) (L 0x9803194a4218a814c4a10c56102a50862b05212c))))) (N 13905901 (N 13896152 (N 13712301 (L 0x5803294a4218a814c4a10c55082b10862a85118c) (N 13895711 (L 0x3805294a4018b014a5200c53104a90062989214c) (L 0x3805312a4018a81895200c53104a9006298c211c))) (N 13896641 (N 13896602 (L 0x3106258c4018a81895200c5284631006294a214c) (L 0xc803152a4060700a95203031504a901818ac211c)) (N 13896661 (L 0x6103258c4218a414a6201890c463100c486a214c) (L 0x5803312a4218a414a62014a0c463100a506a214c)))) (N 14091141 (N 14091082 (L 0x5103298c4218a414a6260c91885310862b05212c) (N 14091101 (L 0xa803154a4050700aa52028315052901418aa214c) (L 0x6803254a40307012a52018385031900c1c2620cc))) (N 14100361 (N 14100342 (L 0x38053188c018d012a5200c6850319006342620cc) (L 0x9803194a4048700ca52024319052901218ca214c)) (N 14100381 (L 0x5803294a40287014a52014389031900a1c4620cc) (L 0x3805294a4018b014a5200c58903190062c4620cc)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
private def T_A_W4 : WTree := N 16979603 (N 16589746 (N 16396645 (N 16395238 (N 16394820 (N 16394781 (N 16394753 (N 16394749 (L 0x80c5297c40190294be200c520a5f100629442f88) (N 16394750 (L 0x3205297c4018a414be200c52885f102850a1978c) (L 0x3205297c4018a414be200c52885f103050a1a72c))) (N 16394771 (N 16394760 (L 0x3205297c4018a414be200c52885f1406298c2b1c) (L 0x9203197c4048640cbe202431885f121218d246cc)) (N 16394774 (L 0x30580388f64018a414be200c52885f1386294a274c) (L 0x20380531d8c018a414be200c52885f1406298c2b1c)))) (N 16394799 (N 16394795 (N 16394793 (L 0x20380531d8c048640cbe202431885f121218d246cc) (L 0x5203297c40286414be201432885f1386294a274c)) (N 16394797 (L 0x3205297c4019240cbe200c91885f120648d246cc) (L 0x5203297c40286414be201432885f1406298c2b1c))) (N 16394804 (N 16394800 (L 0x3205297c4019240cbe200c91885f1086318c4d8c) (L 0x5203297c40286414be201432885f1086318c4d8c)) (N 16394817 (L 0xc40315b8c218d018f6210c63207b1086318c4d8c) (L 0x3205297c4018a414be200c52885f160a507246cc))))) (N 16394904 (N 16394865 (N 16394844 (N 16394824 (L 0x3205297c4018a414be200c52885f1086318c4d8c) (L 0xa203157c4050a406be202850c85f1086318c4d8c)) (N 16394862 (L 0x9203197c4048c406be202460c85f1086318c4d8c) (L 0x3805297c4018a414be200c52885f1306294a2d4c))) (N 16394884 (N 16394883 (L 0x9803197c4048640cbe202431885f121218d246cc) (L 0x3205297c4019240cbe200c91885f1086298c2d1c)) (N 16394888 (L 0x5203297c40286414be201432885f1086298c2d1c) (L 0xc80315b8c218a818f4610c53107a3086298c2d1c)))) (N 16394951 (N 16394928 (N 16394908 (L 0x3205297c4018a414be200c52885f1086298c2d1c) (L 0xa203157c4050a406be202850c85f1086298c2d1c)) (N 16394949 (L 0x9203197c4048c406be202460c85f1086298c2d1c) (L 0x9803197c4048640cbe202431885f121218d246cc))) (N 16394991 (N 16394971 (L 0xc40315b8c860700b5a64303160ad321818b146cc) (L 0xa803157c4050a406be202850c85f1214287246cc)) (N 16395237 (L 0x9803197c4048c406be202460c85f1212307246cc) (L 0x3205297c5018b018ec600c91885f120648d246cc)))))) (N 16395742 (N 16395349 (N 16395321 (N 16395258 (L 0x5203297c5018b018ec601434883f100a1a46178c) (N 16395300 (L 0x3205297c5019302968e00c54883f10062a46178c) (L 0x3805297c4c18b014f4a00c54883f10062a46178c))) (N 16395327 (N 16395322 (L 0x3205297c4c18b014f4a00c91885f1306294a2d4c) (L 0x5203297c4c18b014f4a01434883f100a1a46178c)) (N 16395329 (L 0x9203197c4218a818f4602431885f1086294a2d4c) (L 0xc80315b8c060680adc610c52847b1086294a2d4c)))) (N 16395698 (N 16395677 (N 16395369 (L 0xa203157c4218a818f4602850c85f1086294a2d4c) (L 0x9203197c4218a818f4602460c85f1086294a2d4c)) (N 16395697 (L 0x3209197c4019240cbe271834503e938c1a26274c) (L 0x6203257c40312406be201890c85f120c487246cc))) (N 16395721 (N 16395701 (L 0x3209197c4018a414be200c52885f1206295246cc) (L 0x6203257c40312406be201890c85f120c487246cc)) (N 16395740 (L 0x5203297c40294406be2014a0c85f120a507246cc) (L 0x3809197c4018a414be200c52885f1206295246cc))))) (N 16396161 (N 16395785 (N 16395749 (N 16395747 (L 0x5803297c40286414be201432885f120a195246cc) (L 0x9803197c4048640cbe210c91847b108648ca2d4c)) (N 16395766 (L 0xc80315b8c060680adc610c91847b10181a23178c) (L 0x5203297c40286414be201432885f10862a462d4c))) (N 16395788 (N 16395786 (L 0x6203257c40312406be201890c85f130a1a462d4c) (L 0x3209197c4018a414be200c52885f10862a462d4c)) (N 16395808 (L 0x6203257c40312406be201890c85f10862a462d4c) (L 0x5203297c40294406be2014a0c85f10862a462d4c)))) (N 16396206 (N 16396189 (N 16396182 (L 0x3205297c4018c412be200c62485f1206313246cc) (L 0x3805297c4018a414be240c5320ad3206299146cc)) (N 16396205 (L 0xa8050d7c4050640abe202831485f108648ca2d4c) (L 0x62090d7c40306412be201832485f120c193246cc))) (N 16396248 (N 16396208 (L 0x3205297c4019240cbe210c52847b10064a83178c) (L 0x62090d7c40306412be201832485f1086294a2d4c)) (N 16396629 (L 0x3205297c4018c412be200c62485f1086294a2d4c) (L 0x98060d7c4048640cbe202431885f108648ca2d4c))))))) (N 16416094 (N 16405466 (N 16397617 (N 16397217 (N 16396648 (L 0x520a0d7c40286414be201432885f120a195246cc) (N 16396668 (L 0x520a0d7c40286414be201432885f1086294a2d4c) (L 0x3206257c4018a414be200c52885f1086294a2d4c))) (N 16397597 (N 16397218 (L 0x9203197c4218a818f4630c52847710862b062d1c) (L 0xa203157c4218a818f4630c52847710862b062d1c)) (N 16397616 (L 0xc40315b8c060700adc650c6450b4e1181a23178c) (L 0x9803197c4a18c812ecc30c918477118648ca2b4c)))) (N 16398477 (N 16398036 (N 16397637 (L 0xa803157c4050a406be202850c85f118648ca2b4c) (L 0x9803197c4048c406be202460c85f118648ca2b4c)) (N 16398037 (L 0x4340531e8c048640cbe250c62507661121a83178c) (L 0xa8050d7c4050640abe202831485f118688c62b4c))) (N 16405046 (N 16405024 (L 0x98060d7c4048640cbe202431885f118688c62b4c) (L 0x520348fc402864247e260c54a0b8d00a194a178c)) (N 16405464 (L 0x620344fc40312406be261434a0b8d00c486a178c) (L 0x320548fc4019240cbe260c52a07a50064a83178c))))) (N 16414706 (N 16406815 (N 16406795 (N 16405906 (L 0x62090d7c403064227e261432a07a500c192a178c) (L 0x520a0d7c402864247e260c53207a300a194a178c)) (N 16406814 (L 0xc80315b8c060700adc610c5510b8b0862a852d4c) (L 0x9203197c4218a214f6210c5510b8b0862a852d4c))) (N 16414264 (N 16406835 (L 0xa203157c4050a406be210c5510b8b014286a178c) (L 0x9203197c4048c406be210c5510b8b012306a178c)) (N 16414704 (L 0x5803297c40286414be201432885f100a194c272c) (L 0x3805297c4018a414be200c53106e30062989178c)))) (N 16415635 (N 16415615 (N 16415146 (L 0x68090d7c40306412be201832485f100c192c272c) (L 0x580a0d7c40286414be201432885f100a194c272c)) (N 16415634 (L 0x4310919ec4e48d006bd203031506e301818a9178c) (L 0x4310919ec4e19500abd260c91907a530648ca2d4c))) (N 16416073 (N 16415655 (L 0x4310919ec4050b006be202850c85f1014286c272c) (L 0x4310919ec4048d006be202460c85f1012306c272c)) (N 16416074 (L 0x5203297c4a30682369c10c5510b8b30648ca2d4c) (L 0x6203257c40312406be201890c85f100c486c272c)))))) (N 16589262 (N 16425333 (N 16424874 (N 16416534 (N 16416513 (L 0x5203297c40294406be2014a0c85f100a506c272c) (L 0x3205297c4018a414be200c53106e30062989178c)) (N 16424406 (L 0x3205297c4018c412be200c62485f1006312c272c) (L 0x3806257c4018a818dc600c52885f1006294a178c))) (N 16425313 (N 16424875 (L 0x4310919ec4218b014f6202431885f101218ca178c) (L 0xa203157c4050700abe202831485f101418aa178c)) (N 16425314 (L 0x580331b8c0287018dc601432885f100a194a178c) (L 0x6203257c40306412be201832485f100c192a178c)))) (N 16434594 (N 16434135 (N 16425354 (L 0x4310529ec4018b018dc600c52885f1006294a178c) (L 0x4310529ec4018c412be200c62485f1006312a178c)) (N 16434574 (L 0x9203197c4048700cbe202431885f101218ca178c) (L 0x5203297c40286414be201432885f100a194a178c))) (N 16589231 (N 16589230 (L 0x3209197c4018a414be200c52885f1006294a178c) (L 0x83205297c4418a414be220c52885f102850a1978c)) (N 16589251 (L 0x83205297c4418a414be220c52885f103050a1c72c) (L 0x83805297c4418a414be220c52885f1386294a2d4c))))) (N 16589697 (N 16589285 (N 16589280 (N 16589274 (L 0x89803197c4448640cbe222431885f121218d226cc) (L 0x85203297c44286414be221432885f1386294a2d4c)) (N 16589281 (L 0x83205297c4218d018ee210c6320771086318c4b8c) (L 0x85203297c4218d018ee210c6320771086318c4b8c))) (N 16589305 (N 16589301 (L 0xc40316b4c218d018ee210c6320771086318c4b8c) (L 0x83205297c4218d018ee210c6320771086318c4b8c)) (N 16589325 (L 0x8a203157c4218d018ee210c6320771086318c4b8c) (L 0x89203197c4218d018ee210c6320771086318c4b8c)))) (N 16589719 (N 16589715 (N 16589714 (L 0x83805297c4418b014be200c54883f10062a46178c) (L 0x83205297c4419300cbe220c91885f120648d226cc)) (N 16589717 (L 0x85203297c44287014be201434883f100a1a46178c) (L 0x83205297c4419300cbe220c91885f120648d226cc))) (N 16589726 (N 16589724 (L 0x85203297c44287014be201434883f100a1a46178c) (L 0x89203197c4218d018ee222431885f108633064b8c)) (N 16589739 (L 0xc40316b4c060680b5a64303160cd308633064b8c) (L 0x83205297c4418b014be200c54883f10062a46178c)))))))) (N 16783766 (N 16599951 (N 16590334 (N 16590179 (N 16589935 (N 16589766 (L 0x8a203157c4218d018ee222850c85f108633064b8c) (N 16589934 (L 0x89203197c4218d018ee222460c85f108633064b8c) (L 0x89203197c4218a818ec610c5284771086294a2b4c))) (N 16590163 (N 16590158 (L 0x8a203157c4218a818ec610c5284771086294a2b4c) (L 0x83209197c4419240cbe27183450b8d38c1a262d4c)) (N 16590178 (L 0x4380631dc4218d018ee221432885f11862a942c5c) (L 0x86203257c44312406be221890c85f120c487226cc)))) (N 16590202 (N 16590183 (N 16590182 (L 0x83209197c4418a414be220c52885f1206295226cc) (L 0x86203257c44312406be221890c85f120c487226cc)) (N 16590185 (L 0x4380631dc4218d018ee220c52885f11862a942c5c) (L 0x4380631dc4218d018ee221890c85f11862a942c5c))) (N 16590314 (N 16590205 (L 0x85203297c44294406be2214a0c85f120a507226cc) (L 0x85203297c4218d018ee2214a0c85f11862a942c5c)) (N 16590333 (L 0xc40316b4c060680b5a662431905e90181a23178c) (L 0x4304631dc4a18c212de810c918477108648ca2b4c))))) (N 16599441 (N 16590753 (N 16590642 (N 16590354 (L 0x4304631dc4450a406be210c918477108648ca2b4c) (L 0x4304631dc4448c406be210c918477108648ca2b4c)) (N 16590645 (L 0x83205297c4418c412be220c62485f1206313226cc) (L 0x83205297c4218d018ee210c6320771086318c4b8c))) (N 16591194 (N 16590754 (L 0x4304631dc4448640cbe250c62606f40121a83178c) (L 0x4304631dc4450640abe222831485f108688c62b4c)) (N 16599421 (L 0x4304631dc4448640cbe222431885f108688c62b4c) (L 0x520348fc402864247e221432a05f100a194a178c)))) (N 16599531 (N 16599463 (N 16599443 (L 0x83209197c4018a4247e220c52a05f1006294a178c) (L 0x620344fc44312406be221890e05f100c486a178c)) (N 16599512 (L 0x520348fc44294406be2214a0e05f100a506a178c) (L 0xc80316b4c060680b5a662431a05e90181a23178c))) (N 16599552 (N 16599532 (L 0x89203197c4218a214ee260c91a05e9586294c2b34) (L 0x8a203157c4218a214ee222850e05f1014286a178c)) (N 16599903 (L 0x89203197c4218a214ee222460e05f1012306a178c) (L 0x320548fc4018c4227e220c62605f1006312a178c)))))) (N 16609632 (N 16608811 (N 16608701 (N 16599952 (L 0x14380531bc8218a214ee210c52a07710121a83178c) (N 16600392 (L 0x8a2050d7c4218a214ee210c52a077101418aa178c) (L 0x892060d7c4218a214ee210c52a077101218ca178c))) (N 16608790 (N 16608752 (L 0x1c640346e34418a414be220c52885f1006294c472c) (L 0xc340552e2c219220cee210c918477108648ca2b4c)) (N 16608791 (L 0x85203297c4c19280cbd260c91905e930648ca274c) (L 0x86203257c44312406be221890c85f100c486c472c)))) (N 16609210 (N 16609191 (N 16609163 (L 0x85203297c44294406be2214a0c85f100a506c472c) (L 0x83205297c4418c412be220c62485f1006312c472c)) (N 16609192 (L 0xc340552e2c219220cee210c918477108648ca2b4c) (L 0xc340552e2c219220cee210c918477101418ac472c))) (N 16609230 (N 16609211 (L 0xc340552e2c4286414be20143310ad300a1989178c) (L 0x862090d7c44306412be210c528477100c192c472c)) (N 16609251 (L 0x83205297c4418a414be200c5310ad30062989178c) (L 0x83205297c4418c412be210c5284771006312c472c))))) (N 16783719 (N 16618911 (N 16609671 (N 16609651 (L 0xc340552e2c219220cee210c918477101218cc472c) (L 0x8520a0d7c44286414be210c528477100a194c472c)) (N 16618470 (L 0x83206257c4418a414be210c5284771006294c472c) (L 0x380532b4c218a214ee210c528477108629522acc))) (N 16783711 (N 16783710 (L 0x4304631dc4218a214ee210c528477100648ca178c) (L 0x80c5297c40190294be200c520a5f100629442f88)) (N 16783712 (L 0x3205297c4018a414be200c52885f102850a1c78c) (L 0x3205297c4018a414be200c52885f103050a1a72c)))) (N 16783755 (N 16783737 (N 16783722 (L 0x3205297c4018a414be200c52885f1406298c471c) (L 0x9203197c4048640cbe202431885f121218d226cc)) (N 16783754 (L 0x83805297c4018a414be200c52885f1406298c471c) (L 0x3205297c4019240cbe200c91885f120648d226cc))) (N 16783759 (N 16783757 (L 0x5203297c40286414be201432885f1386294a474c) (L 0x3205297c4019240cbe200c91885f120648d226cc)) (N 16783764 (L 0x5203297c40286414be201432885f1406298c471c) (L 0x9203197c4048640cbe202431885f1086318c478c))))))) (N 16978214 (N 16785171 (N 16784661 (N 16783806 (N 16783779 (L 0xc2031734c060640b9a60303148cd3086318c478c) (N 16783786 (L 0x3205297c4018a414be200c52885f160a507226cc) (L 0xa203157c4050a406be202850c85f1086318c478c))) (N 16783975 (N 16783974 (L 0x9203197c4048c406be202460c85f1086318c478c) (L 0x9203197c4218a818dc610c53106e3086298c271c)) (N 16784641 (L 0xa203157c4218a818dc610c53106e3086298c271c) (L 0x5203297c40286414be201432885f120a195226cc)))) (N 16784751 (N 16784683 (N 16784663 (L 0x3209197c4018a414be200c52885f1206295226cc) (L 0x6203257c40312406be201890c85f120c487226cc)) (N 16784732 (L 0x5203297c40294406be2014a0c85f120a507226cc) (L 0xc2031734c060640b9a6b0c52907a60181a23478c))) (N 16784772 (N 16784752 (L 0x9203197c4218a818dc6b0c52907a60862a46274c) (L 0xa203157c4050a406be202850c85f10862a46274c)) (N 16785123 (L 0x9203197c4048c406be202460c85f10862a46274c) (L 0x3205297c4018c412be200c62485f1206313226cc))))) (N 16812948 (N 16803269 (N 16785612 (N 16785172 (L 0x4304631bc4048640cbe210c52846f10121a83478c) (L 0xa2050d7c4050640abe202831485f1086294a274c)) (N 16803268 (L 0x92060d7c4048640cbe202431885f1086294a274c) (L 0x5203297c4060a4079a603050c8cd330648ca474c))) (N 16803689 (N 16803688 (L 0x6203257c40312406be201890c85f100c486c272c) (L 0x2c540329e980286414be20143308cd300a1989478c)) (N 16804129 (L 0x62090d7c40306412be201832485f100c192c272c) (L 0x520a0d7c40286414be201432885f100a194c272c)))) (N 16978194 (N 16978191 (N 16813389 (L 0x32053334d018a8307c680c56103e3306294c472c) (L 0x3206257c5018a8307c600c91885f100648ca478c)) (N 16978192 (L 0x1200c589b3481c02c4d9a40c58226cd2062c503668) (L 0x10380589b34818b044d9a40c58a06cd02850a1978c))) (N 16978201 (N 16978200 (L 0x10580389b348287044d9a41438a06cd02850a1978c) (L 0x10380589b34818b044d9a40c58a06cd406298c271c)) (N 16978205 (L 0x10580389b348287044d9a41438a06cd406298c271c) (L 0x34380631bc5a18d018de2d0c63206f121818b126cc)))))) (N 16978413 (N 16978258 (N 16978224 (N 16978217 (N 16978215 (L 0x340529b94818b044d9a40c58a06cd386294a274c) (L 0x540329b948287044d9a41438a06cd386294a274c)) (N 16978219 (L 0x340529b94818b044d9a40c58a06cd406298c271c) (L 0x540329b948287044d9a41438a06cd406298c271c))) (N 16978238 (N 16978226 (L 0x940319b94e18a814bd270c52905e921218d226cc) (L 0xc40315b8ce48680cbd272431905e921818b126cc)) (N 16978243 (L 0x340529b95a60700cde2d3031a06f120648d226cc) (L 0x540329b94218d0199b210c6320cd9086318c478c)))) (N 16978265 (N 16978262 (N 16978259 (L 0x640325b94e286814bd271432905e920c487226cc) (L 0x340529b94818b044d9a40c58a06cd00ca121978c)) (N 16978263 (L 0x640325b9562870307e4b1436203f220c487226cc) (L 0x340529b94218d0199b210c6320cd9086318c478c))) (N 16978285 (N 16978282 (L 0x640325b94218d0199b210c6320cd9086318c478c) (L 0x540329b9562870307e4b1436203f220a507226cc)) (N 16978394 (L 0x540329b94218d0199b210c6320cd9086318c478c) (L 0xc40315b8ca18c812bd850c62505ec21818b126cc))))) (N 16978791 (N 16978701 (N 16978434 (N 16978414 (L 0x940319b94a18c812bd850c62505ec286312c2b34) (L 0xa40315b94a18c812bd850c62505ec214287226cc)) (N 16978681 (L 0x940319b94a18c812bd850c62505ec212307226cc) (L 0x540329b940286814dca50c5320cda00a1a46178c))) (N 16978723 (N 16978703 (L 0x340529b94018a814dca50c5320cda0062a46178c) (L 0x640325b940312806dca50c5320cda20c487226cc)) (N 16978772 (L 0x540329b940294806dca50c5320cda20a507226cc) (L 0xc80315b8c060680adc610c52905e9086294a274c)))) (N 16979192 (N 16978812 (N 16978792 (L 0x980319b94218a4199a610c52905e9086294a274c) (L 0xa80315b94050a806dca10c52905e9086294a274c)) (N 16979141 (L 0x980319b94048c806dca10c52905e9086294a274c) (L 0x340919b94018a814dcac0c6244771206295226cc))) (N 16979231 (N 16979230 (L 0xc80315b8c060680adc610c91905e90181a23178c) (L 0x580329b94218b0199a660c91905e90862a46274c)) (N 16979251 (L 0x680325b940312806dca41910e0acd0862a46274c) (L 0x580329b940294806dca41520e0acd0862a46274c))))))))) (N 17562587 (N 17367205 (N 17172762 (N 16998148 (N 16980072 (N 16979650 (N 16979631 (L 0x340529b94018c812dca71890d05e9206313226cc) (N 16979632 (L 0x4304633364048680cdca10c91905e90121a83178c) (L 0xa8050db94050680adca10c91905e908648ca274c))) (N 16979670 (N 16979651 (L 0x43046333640286814dca10c52905e9086294a274c) (L 0x68090db940306812dca10c52905e9086294a274c)) (N 16979691 (L 0x380529b94018a814dca10c52905e9086294a274c) (L 0x380529b94018c812dca10c52905e9086294a274c)))) (N 16988489 (N 16980111 (N 16980091 (L 0x98060db94048680cdca10c91905e908648ca274c) (L 0x580a0db940286814dca10c52905e9086294a274c)) (N 16988488 (L 0x380625b94018a814dca10c52905e9086294a274c) (L 0x14380533368c19280cbd260c91a05e90506221a63c))) (N 16988909 (N 16988908 (L 0x143805333680312806dca01890d06e500c486a178c) (L 0x14380533368c18a814bd201433106e300a1989178c)) (N 16989349 (L 0x68090db94c286814bd201832506e500c192a178c) (L 0x580a0db94c18a814bd201432906e500a194a178c))))) (N 17172695 (N 17007849 (N 16998589 (N 16998149 (L 0x1ca803157a40286814dca01433106e300a1989178c) (L 0x68090db940306812dca01832506e500c192c272c)) (N 17007408 (L 0x580a0db940286814dca01432906e500a194c272c) (L 0x380531b8c018a818dc600c53106e3006298c271c))) (N 17172681 (N 17172674 (L 0x380625b94018a818dc600c52906e5006294a178c) (L 0x10380589d34818b044e9a40c58a074d03050a1ab2c)) (N 17172685 (L 0x10380589d34818b044e9a40c58a074d406298c271c) (L 0x34380633365a18d0199b2d0c6320cd921418b22acc)))) (N 17172719 (N 17172706 (N 17172699 (L 0x340529d94818b044e9a40c58a074d386294a274c) (L 0x340529d94818b044e9a40c58a074d406298c271c)) (N 17172718 (L 0xa40315d94e286814dca71432906e521418b22acc) (L 0x640325d948307042e9a418386074d38a194a274c))) (N 17172723 (N 17172722 (L 0x340529d95018a818dc680c53106e320648d22acc) (L 0x640325d948307042e9a418386074d05050a1aaac)) (N 17172725 (L 0x340529d94618a8195a630c5310ad3086318c478c) (L 0x640325d94618a8195a630c5310ad3086318c478c)))))) (N 17173710 (N 17173251 (N 17172874 (N 17172765 (L 0x340529d94818d042e9a40c686074d40660ac271c) (N 17172873 (L 0x340529d94618a8195a630c5310ad3086318c478c) (L 0x940319d94a18c8133b850c62509dc21218d22acc))) (N 17173163 (N 17173161 (L 0xa40315d94a18c8133b850c62509dc21418b22acc) (L 0x340529d94019280ceca71832506e520648d22acc)) (N 17173203 (L 0x640325d940306812eca73031506e300c1a261b8c) (L 0x340529d94018c812eca71890d06e500632261b8c)))) (N 17173671 (N 17173601 (N 17173252 (L 0x980319d94048680ceca10c52909d9086294a474c) (L 0xa80315d94050680aeca10c52909d9086294a474c)) (N 17173643 (L 0x340919d94019280ceca7183450acd38c1a26274c) (L 0x340919d94018c812eca71890d06e520631322acc))) (N 17173690 (N 17173672 (L 0x980319d94048680ceca10c91909d908648ca474c) (L 0xa80315d94050680aeca10c91909d908648ca474c)) (N 17173691 (L 0x580329d940286814eca10c54903e90862a46474c) (L 0x680325d940306812eca10c54903e90862a46474c))))) (N 17192188 (N 17182948 (N 17174130 (N 17173731 (L 0x380919d94018a814eca10c54903e90862a46474c) (L 0x380919d94018c812eca10c54903e90862a46474c)) (N 17174571 (L 0x380529d94019280ceca10c52909d90064a831b8c) (L 0x380625d94019280ceca10c52909d9086294a474c))) (N 17183388 (N 17182949 (L 0x1ca40315b94c18a814dca014329076500a194a1b8c) (L 0x1cc40315b8cc286814dca018325076500c192a1b8c)) (N 17183829 (L 0x1c640325b94019280ceca00c9510b470064a831b8c) (L 0x1c64090db94019280ceca00c919076500648ca1b8c)))) (N 17367165 (N 17192628 (N 17192189 (L 0x580329d940286814eca014329076500a194c2b2c) (L 0x680325d940306812eca018325076500c192c2b2c)) (N 17193069 (L 0x380529d94018a814eca00c531076300629891b8c) (L 0x380625d94018a814eca00c5290765006294c2b2c))) (N 17367198 (N 17367186 (L 0x20340531e8d018a818f4680c53107a321218d22ccc) (L 0x940319e94e18a814eca70c529076521218d22ccc)) (N 17367202 (L 0x540329e948287044f1a41438a078d386294a2b4c) (L 0x540329e948287044f1a41438a078d406298c2d1c))))))) (N 17561706 (N 17387109 (N 17368103 (N 17367354 (N 17367222 (L 0x540329e94218d018de210c63206f1186298c271c) (N 17367225 (L 0x340529e94818b044f1a40c58a078d60a507226cc) (L 0x340529e94218d018de210c63206f1186298c271c))) (N 17367663 (N 17367643 (L 0x940319e94a18c812bd850c62505ec21218d22ccc) (L 0x540329e940286814f4a50c53206f200a1a461d8c)) (N 17367732 (L 0x340529e94018a814f4a50c53206f20062a461d8c) (L 0x980319e94048680cf4a10c52905e9086294a274c)))) (N 17368611 (N 17368171 (N 17368152 (L 0x340919e94018a814f4a7183450b4d20629522ccc) (L 0x980319e94048680cf4a10c91905e908648ca274c)) (N 17368191 (L 0x580329e940286814f4a10c54903e90862a46274c) (L 0x380919e94018a814f4a10c54903e90862a46274c))) (N 17377869 (N 17377429 (L 0x380529e94019280cf4a10c52905e90064a831d8c) (L 0x14380531bc8c18a814eca01432907a500a194a1d8c)) (N 17386669 (L 0x14380531bc8019280cf4a00c9510b870064a831d8c) (L 0x580329e940286814f4a01432907a500a194c2d2c))))) (N 17561664 (N 17561646 (N 17561636 (N 17561635 (L 0x380529e94018a814f4a00c53107a300629891d8c) (L 0x1420a143c40a1440a1e2050a1480f102850a1918c)) (N 17561643 (L 0x1804c183c40c1808c1e2060c1810f103060c1838c) (L 0x2034053188d018a818c4680c5310623406298c211c))) (N 17561657 (N 17561656 (L 0x1098031a464848700d23242431a091921218d240cc) (L 0x30a82414364e18a814a5270c5290529386294a214c)) (N 17561660 (L 0x1804c183c4e18a814a5270c5290529386294a214c) (L 0x2038053188d018a818c4680c5310623406298c211c)))) (N 17561683 (N 17561679 (N 17561667 (L 0x2038053188ce18a814a5270c5290529386294a214c) (L 0x2038053188c848700d23242431a091921218d240cc)) (N 17561681 (L 0x1804c183c4e18a814a5270c5290529386294a214c) (L 0x2034053188c819300d23240c91a091920648d240cc))) (N 17561690 (N 17561685 (L 0x2034053188d018a818c4680c5310623406298c211c) (L 0x2034053188c218d018c6210c6320631086318c418c)) (N 17561703 (L 0x10c80316264218d018c6210c6320631086318c418c) (L 0x2034053188d8295007232c14a0e091960a507240cc)))))) (N 17562144 (N 17561877 (N 17561833 (N 17561730 (N 17561710 (L 0x2034053188c218d018c6210c6320631086318c418c) (L 0x10a80316464218d018c6210c6320631086318c418c)) (N 17561832 (L 0x1098031a464218d018c6210c6320631086318c418c) (L 0x2038053188c01a240c66200d118833100688c6118c))) (N 17561837 (N 17561835 (L 0x2038053188cc18a814a5260c5290529306294a214c) (L 0x1094031a464848700d23242431a091921218d240cc)) (N 17561857 (L 0x10c40316264860700b132430316089921818b140cc) (L 0x10a40316464850b00723242850e0919214287240cc)))) (N 17562122 (N 17562119 (N 17562102 (L 0x1094031a464848d00723242460e0919212307240cc) (L 0x2038053188d018b018c4600c54883310062a46118c)) (N 17562120 (L 0x1c3405294a5a19300d23240c91a091920648d240cc) (L 0x1c3405294a58313007232014348833100a1a46118c))) (N 17562129 (N 17562124 (L 0x2034053188d018b018c4640c91a091920648d240cc) (L 0x2034053188d018b018c46014348833100a1a46118c)) (N 17562131 (L 0x1098031a464218d018c6210c66203310863306418c) (L 0x10c80316264218d018c6210c66203310863306418c))))) (N 17562231 (N 17562210 (N 17562171 (N 17562151 (L 0x2034053188d829500723200c54883310062a46118c) (L 0x10a80316464218d018c6210c66203310863306418c)) (N 17562192 (L 0x1098031a464218d018c6210c66203310863306418c) (L 0x1094031a464c18b014a5242431a091921218d240cc))) (N 17562213 (N 17562211 (L 0x1c3405294a4218a818c4610c5290529086294a214c) (L 0x1c3405294a4218a818c46014348833100a1a46118c)) (N 17562215 (L 0x1094031a464218a818c4610c5290529086294a214c) (L 0x10c40316264218a818c4610c5290529086294a214c)))) (N 17562563 (N 17562255 (N 17562235 (L 0x1c3405294a4218a818c4600c54883310062a46118c) (L 0x10a40316464218a818c4610c5290529086294a214c)) (N 17562340 (L 0x1094031a464218a818c4610c5290529086294a214c) (L 0x10a40316464218a818c4610c5290529086294a214c))) (N 17562583 (N 17562568 (L 0x1038091a464819300d232718345032938c1a26214c) (L 0x43806318c4218d018c6230c5510a0b1862a94205c)) (N 17562584 (L 0x1c5403294a4831300723241890e091920c487240cc) (L 0x1038091a46403300981e240c52a0919206295240cc)))))))) (N 17581615 (N 17571868 (N 17563075 (N 17562652 (N 17562610 (N 17562588 (L 0xc058183c4831300723241890e091920c487240cc) (N 17562607 (L 0x43806318c4218d018c6230c5510a0b1862a94205c) (L 0x2034053188c8295007232414a0e091920a507240cc))) (N 17562633 (N 17562630 (L 0xc34053188c218d018c6230c5510a0b1862a94205c) (L 0x43046318c4c18a814a5210c919052908648ca214c)) (N 17562635 (L 0x43046318c4848700d23210c919052908648ca214c) (L 0x43046318c4860700b13203034481b10181a23118c)))) (N 17562759 (N 17562738 (N 17562719 (L 0x43046318c4218a818c4610c54903290862a46214c) (L 0x43046318c4860700b13203034481b10181a23118c)) (N 17562739 (L 0x43046318c4a18c812c4c10c919052908648ca214c) (L 0x43046318c4850b00723210c919052908648ca214c))) (N 17563050 (N 17563047 (L 0x43046318c4848d00723210c919052908648ca214c) (L 0x3098305c5019880ac4640c6260919206313240cc)) (N 17563071 (L 0xc34053188c218d018c6210c6320631086318c418c) (L 0x43046318c4c18a814a5210c919052908648ca214c))))) (N 17565869 (N 17563159 (N 17563094 (N 17563092 (L 0x43046318c4850700b23210c919052908648ca214c) (L 0x43046318c4218b018c4600c95081b10064a83118c)) (N 17563158 (L 0x43046318c4218b018c4610c5290529086294a214c) (L 0x43046318c4848700d23202435081b10121a83118c))) (N 17563534 (N 17563515 (L 0x43046318c4850700b23210d119032908688c6214c) (L 0x43046318c4848700d23210c919052908648ca214c)) (N 17563599 (L 0x43046318c4218a818c4610c5290529086294a214c) (L 0x43046318c4848700d23210d119032908688c6214c)))) (N 17571469 (N 17566749 (N 17566309 (L 0x10c40316264062300636203110c81b10188863118c) (L 0x10a4050e464218b018c4610c5290529086294a214c)) (N 17571468 (L 0x1094060e464218a818c4610c5290529086294a214c) (L 0x320548cc4c18b014a5260c52a052900648ca118c))) (N 17571846 (N 17571826 (L 0x520348cc4c18b014a5260c52a052900a5281918c) (L 0x520348cc40286424662b14329062600a194a118c)) (N 17571848 (L 0x1038091a464018a424662b143290626006294a118c) (L 0x620344cc48313007232b14329062600c486a118c)))))) (N 17572797 (N 17571957 (N 17571917 (N 17571889 (N 17571888 (L 0x520348cc4829500723280cc16062300a506a118c) (L 0x1034091a464018a42466250ca150626006294a118c)) (N 17571910 (L 0x580348cc4028642466250ca15062600a194a118c) (L 0x520348cc4028642466260c54a032900a194a118c))) (N 17571936 (N 17571932 (L 0x4304660cc4218a814a5210c54903290181a23118c) (L 0x620344cc4c286814a5261434a032900c486a118c)) (N 17571937 (L 0x4304660cc4218a814a5210c5490329586294c2134) (L 0x4304660cc4218a814a5210c5490329014286a118c)))) (N 17572352 (N 17572329 (N 17572308 (L 0x4304660cc4218a814a5210c5490329012306a118c) (L 0x320548cc4018c42266250c5320632006312a118c)) (N 17572350 (L 0x380548cc4018a42466250ca1506260062989118c) (L 0x320548cc4c18a814a5260c52a05290064a83118c))) (N 17572357 (N 17572356 (L 0x1064090e464030642266261432a052900c192a118c) (L 0x4304660cc4218b014a5210c52905290121a83118c)) (N 17572792 (L 0x4304660cc4218b014a5210c529052901418aa118c) (L 0x10540a0e464028642466260c53204a900a194a118c))))) (N 17581195 (N 17581106 (N 17574247 (N 17573807 (L 0x4304660cc4218a814a5210c529052901218ca118c) (L 0x43805294a4062240636210c5510a0b0188863118c)) (N 17574687 (L 0x43805294a4218b014a5210c53106230862989214c) (L 0x43805294a4218a814a5210c53106230862989214c))) (N 17581150 (N 17581148 (L 0x1c640344ca4818b01523240c52a0919206295440ac) (L 0x1c680344ca4818b01523240c52a0919206295440ac)) (N 17581157 (L 0x1054032a464828701523241432a091920a195440ac) (L 0xc803446c4060642236203034481b108648ca214c)))) (N 17581589 (N 17581216 (N 17581196 (L 0xc38055282c218a82465210c549032930648ca214c) (L 0xc38055282c218a82465210c549032920c8874406c)) (N 17581568 (L 0xc34055282c218a82465210c549032920a9074406c) (L 0x1038052a464818d01323240c6260919206313440ac))) (N 17581596 (N 17581592 (L 0x1034052a464818b01523240c53208990062989118c) (L 0x1064090e4648307013232418326091920c193440ac)) (N 17581597 (L 0xc34055282c219300ca5202435081b108648ca214c) (L 0xc34055282c219300ca5210c919052908648ca214c))))))) (N 17777444 (N 17591292 (N 17582076 (N 17581656 (N 17581616 (L 0xc34055282c218b02465210c529052900a1989118c) (N 17581635 (L 0xc34055282c218b02465210c5290529086294a214c) (L 0xc38055282c218b02465210c52905290062989118c))) (N 17582037 (N 17582032 (L 0xc34055282c218b02465210c5290529086294a214c) (L 0x10540a0e464828701523241432a091920a195440ac)) (N 17582056 (L 0xc34055282c219280ca5210c919052908648ca214c) (L 0xc34055282c218a82465210c5290529086294a214c)))) (N 17583466 (N 17583026 (N 17582627 (L 0xc38055282c218a82465210c5290529086294a214c) (L 0xc203446c4062300636203110c81b1186294a214c)) (N 17583446 (L 0xc803446c4219280ca5230c91905290182869118c) (L 0x4340548ca4060642236230d119032901818a9118c))) (N 17583906 (N 17583486 (L 0x4380548ca4219300ca5230c91905290864c8320cc) (L 0x4340548ca4219300ca5230c91905290864c8320cc)) (N 17590875 (L 0x4380548ca4219280ca5230c91905290864a83214c) (L 0x43046318c4019242836200c95081b1086295220cc))))) (N 17601147 (N 17592286 (N 17591887 (N 17591316 (L 0x10340626464818b01913240c52a0919006294a118c) (L 0x43046318c4019242836210c52a052900648ca118c)) (N 17592266 (L 0x43809194a4218a814a5210c56203230862b05098c) (L 0x43405294a421a280c65223034481b118688c6214c))) (N 17592706 (N 17592306 (L 0x43805294a4219280ca5230c91a0529014286a118c) (L 0x9803506c4219280ca5230c91a0529012306a118c)) (N 17593146 (L 0x43405294a421a300c65230d11a032901418aa118c) (L 0x43405294a4048642836230d11a032901218ca118c)))) (N 17775674 (N 17601966 (N 17601546 (L 0x43809194a4218a814a5210c56103230862b05098c) (L 0x43805294a4219280ca5230c91905290864a83214c)) (N 17775673 (L 0x43405294a421a300c65222435081b10868983214c) (L 0x5203294c4060a1301e203056020f130648ca414c))) (N 17776094 (N 17776093 (L 0x6203254c40312406a6201890c853100c486c212c) (L 0x2c5403298980286414a6201433084b1306294a414c)) (N 17776534 (L 0x62090d4c40306412a62018324853100c192c212c) (L 0x520a0d4c40286414a62014328853100a194c212c)))))) (N 17980254 (N 17795964 (N 17785794 (N 17777904 (N 17777884 (L 0xc203446c4060a40696203050c84b131218ca414c) (L 0xa2050d4c4050a406a6210c53104a90862989214c)) (N 17785353 (L 0x2c340529898048c406a6210c53104a90862989214c) (L 0x3205312c4019242836200c95081b1306294c412c))) (N 17786704 (N 17786684 (L 0x3206254c4019242836200c91885313062989414c) (L 0xc203152c4060640a96210c55202a90862a85214c)) (N 17786724 (L 0xa203154c4218a214c6202850c85310862a85214c) (L 0x9203506c4218a214c6202460c85310862a85214c)))) (N 17971484 (N 17970554 (N 17970553 (L 0x9203194c4218a214c6210c55102a90862a85214c) (L 0x1ca803154a40286814c4a01433084b100a1989118c)) (N 17970994 (L 0x68090d8940306812c4a018325062500c192c212c) (L 0x580a0d8940286814c4a014329062500a194c212c))) (N 17972383 (N 17972363 (L 0x43809194a4060b00696203050c84b10182869118c) (L 0x68090d8940313006c4a10c53104a90862989214c)) (N 17979813 (L 0x183409194a40295006c4a10c53104a90862989214c) (L 0x3805312c4018a41896200c53084b1006298c211c))))) (N 17990443 (N 17981183 (N 17980744 (N 17980724 (L 0x380625894018a41896200c5290625006294a118c) (L 0xc203152c4060700a96203031484b101818ac211c)) (N 17980764 (L 0xa80315894218a814a5202850d0625014286a118c) (L 0x43409194a4218a814a5202460d0625012306a118c))) (N 17981643 (N 17981203 (L 0x680325894218a814a5201890d062500c486a118c) (L 0x5203312c4218a814a52014a0d062500a506a118c)) (N 17990004 (L 0x3205312c4018d012c4a00c6250625006312a118c) (L 0x980319894218a814a5260c91905290862b05098c)))) (N 18175683 (N 18175204 (N 17990883 (L 0x580329894218a814a5260c91905290862a85214c) (L 0x380529894018b014c4a00c53084b10062989118c)) (N 18175643 (L 0xa203154c4050700aa62028314853101418aa118c) (L 0x6203254c40306412a62018324853100c192a118c))) (N 18184903 (N 18184464 (L 0x434052a464018c412a6200c6248531006312a118c) (L 0x9203194c4048700ca62024318853101218ca118c)) (N 18184923 (L 0x5203294c40286414a62014328853100a194a118c) (L 0x3209194c4018a414a6200c5288531006294a118c)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
private def T_A_W5 : WTree := N 21063394 (N 20673823 (N 20488684 (N 20479450 (N 20479316 (N 20478896 (N 20478875 (N 20478858 (N 20478850 (L 7) (L 0x10a8050eb54850b0075aa42850e0ad502850a1a74c)) (N 20478871 (L 0x300460db34180c086d9a0c060c16cd02460a1a74c) (L 0x3405297a4e18a814bd870c52905ec386294a2b54))) (N 20478879 (N 20478876 (L 0x3405297a4890b0067e244850e03f100ca121a74c) (L 0x3405297a4890b0067e244850e03f105090a1a66c)) (N 20478882 (L 0x3405297a4e18a814bd870c52905ec386294a2b54) (L 0x9403197a4e18a814bd870c52905ec386294a2b54)))) (N 20479048 (N 20478921 (N 20478901 (L 0x3405297a482d10067a641680e03d3044c0a1a66c) (L 0x5403297a4218d018f6210c63207b1086318c4d8c)) (N 20479047 (L 0x3405297a4218d018f6210c63207b1086318c4d8c) (L 0x3405297a4e18a814bd870c52905ec00688c6274c))) (N 20479072 (N 20479052 (L 0x5403297a4e18a814bd870c52905ec386294a2b54) (L 0xc40315b8c860700b5a64303160ad3286312c4b8c)) (N 20479092 (L 0xa403157a4a18d012ee250c6260771286312c4b8c) (N 20479313 (L 0x9403197a4a18d012ee250c6260771286312c4b8c) (L 0x3405297a4018a814bd270c52905ec0062a46274c)))))) (N 20479362 (N 20479339 (N 20479335 (N 20479323 (L 0x3405297a4018a814bd271832505ec0062a46274c) (L 0x9403197a4048680cbd270c52905ec386294a2b54)) (N 20479337 (L 0x5403297a40286814bd270c52905ec00a1a46274c) (L 0x3405297a4019280cbd271832505ec38c192a2b54))) (N 20479342 (N 20479341 (L 0x5403297a40286814bd250c531076300a1a46274c) (L 0x3405297a4019280cbd270c52905ec08633064d8c)) (N 20479346 (L 0x5403297a40286814bd270c52905ec00a1a46274c) (N 20479359 (L 0xc40315b8c060680adc64303160ad308633064d8c) (L 0x3405297a4018a814bd250c53107630062a46274c))))) (N 20479407 (N 20479386 (N 20479366 (L 0x3405297a4018a814bd270c91905ec0062a46274c) (L 0xa403157a4050a806bd250c531076308633064d8c)) (N 20479404 (L 0x9403197a4048c806bd250c531076308633064d8c) (L 0x3805297a4018a814bd270c62505ec0062a46274c))) (N 20479426 (N 20479425 (L 0x9803197a4048680cbd270c62505ec386312a2b54) (L 0x3805297a4019280cbd210c52907a5086294a2d4c)) (N 20479430 (L 0x5803297a40286814bd210c52907a500a1a46274c) (N 20479446 (L 0xc80315b8c060680adc610c52907a5086294a2d4c) (L 0x3805297a4018a814bd210c52907a50062a46274c))))))) (N 20480290 (N 20479845 (N 20479513 (N 20479491 (N 20479470 (L 0xa803157a4050a806bd210c52907a5086294a2d4c) (L 0x9803197a4048c806bd210c52907a5086294a2d4c)) (N 20479493 (L 0x9403197a4048680cbd250c63017712863188ab4c) (L 0xc40315b8c060680adc64303160ad32863188ab4c))) (N 20479799 (N 20479533 (L 0xa403157a4050a806bd250c63017712863188ab4c) (L 0x9403197a4048c806bd250c63017712863188ab4c)) (N 20479805 (L 0x3409197a4018a814bd271834503ec38c1a262b54) (N 20479825 (L 0x6403257a40312806bd271434903ec38a1a462b54) (L 0x5403297a40294806bd270c54903ec3862a462b54))))) (N 20479909 (N 20479850 (N 20479846 (L 0x3809197a4018a814bd210c91907a508648ca2d4c) (L 0x5803297a40286814bd210c91907a508648ca2d4c)) (N 20479889 (L 0xc80315b8c060680adc610c91907a50181a23274c) (L 0x6803257a40312806bd210c5490b8d0862a462d4c))) (N 20479952 (N 20479930 (L 0x5803297a40294806bd210c5490b8d0862a462d4c) (L 0x5403297a40286814bd210d1190b8d08688c62d4c)) (N 20480265 (L 0x6403257a403228067d210c91907a500c8866274c) (N 20480286 (L 0x3405297a4018c812bd210c63207b1086318c4d8c) (L 0x3805297a4018a814bd210c91907a508648ca2d4c)))))) (N 20483021 (N 20480372 (N 20480349 (N 20480309 (L 0xa8050d7a4050680abd210c91907a508648ca2d4c) (L 0x68090d7a40306812bd210c52907a5086294a2d4c)) (N 20480370 (L 0x3805297a4018c812bd210c52907a5086294a2d4c) (L 0x3405297a401a280c7d210d1190b8d0068983274c))) (N 20480749 (N 20480730 (L 0x64090d7a40306812bd210d1190b8d08688c62d4c) (L 0x98060d7a4048680cbd210c91907a508648ca2d4c)) (N 20480769 (L 0x580a0d7a40286814bd210c52907a5086294a2d4c) (N 20480812 (L 0x3806257a4018a814bd210c52907a5086294a2d4c) (L 0x540a0d7a40286814bd210d1190b8d08688c62d4c))))) (N 20488599 (N 20483041 (N 20483040 (L 0xc40315b8c060680adc672431905ec0181a23274c) (L 0x9403197a4a18c212ee270c91905ec2863284ab4c)) (N 20483061 (L 0xa403157a4050a806bd2614389078d2863284ab4c) (L 0x9403197a4048c806bd260c589078d2863284ab4c))) (N 20488620 (N 20488600 (L 0x340548fa4019280cbd200c91905e900648ca274c) (L 0x540348fa402868247d201434903e9286298c2b1c)) (N 20488662 (L 0x340548fa4018a8247d200c54903e9286298c2b1c) (N 20488683 (L 0x380548fa4018a8247d200c54903e930629522ccc) (L 0x380548fa4019280cbd200c91905e900648ca274c)))))))) (N 20491399 (N 20489170 (N 20489083 (N 20488731 (N 20488691 (N 20488689 (L 0x580348fa402868247d201434903e930629522ccc) (L 0x9803197a4048680cbd202431905e901218ca274c)) (N 20488711 (L 0xc80315b8c060680adc603031506e301818a9274c) (L 0xa803157a4050a806bd202850d05e9014286a274c))) (N 20489059 (N 20489039 (L 0x9803197a4048c806bd202460d05e9012306a274c) (L 0x3409197a4019280cbd280c5520b4b38c1a262b54)) (N 20489060 (L 0x640344fa40312806bd201890d05e900c486a274c) (N 20489063 (L 0x3409197a4018a8247d200c52905e9006294a274c) (L 0x640344fa40312806bd201890d05e900c486a274c))))) (N 20489111 (N 20489104 (N 20489102 (L 0x540348fa40294806bd2014a0d05e900a506a274c) (L 0x3809197a4018a8247d200c52905e9006294a274c)) (N 20489109 (L 0x580348fa402868247d201432905e900a194a274c) (L 0x9803197a4048680cbd210c91907a508648cc2d2c))) (N 20489147 (N 20489128 (L 0xc80315b8c060680adc610c91907a50181a23274c) (L 0x580348fa402868247d201432905e900a194a274c)) (N 20489148 (L 0x680344fa40312806bd201890d05e900c486a274c) (N 20489150 (L 0x3809197a4018a8247d200c52905e9006294a274c) (L 0x680344fa40312806bd201890d05e900c486a274c)))))) (N 20490007 (N 20489567 (N 20489544 (N 20489523 (L 0x580348fa40294806bd2014a0d05e900a506a274c) (L 0x340548fa4018c8227d200c62505e9006312a274c)) (N 20489551 (L 0x380548fa4018a8247d200c53106e30062989274c) (L 0xa8050d7a4050680abd202831505e901418aa274c))) (N 20489570 (N 20489568 (L 0x68090d7a403068227d201832505e900c192a274c) (L 0x380548fa4019280cbd210c52907a50064a83274c)) (N 20489610 (L 0x68090d7a403068227d201832505e900c192a274c) (N 20489991 (L 0x380548fa4018c8227d200c62505e9006312a274c) (L 0x98060d7a4048680cbd202431905e901218ca274c))))) (N 20490959 (N 20490579 (N 20490030 (L 0x580a0d7a402868247d201432905e900a194a274c) (L 0x380644fa4018a8247d200c52905e9006294a274c)) (N 20490580 (L 0x9403197a4218a814f4a30c52907660862b052d2c) (L 0xa403157a4218a814f4a30c52907660862b052d2c))) (N 20490979 (N 20490978 (L 0xc40315b8c060700adc630d1190b4e18688d42a74) (L 0x9403197a4a18c098ee230c919076618648cc2b34)) (N 20490999 (L 0xa403157a4050b006bd202850d05e9014286a274c) (N 20491398 (L 0x9403197a4048d006bd202460d05e9012306a274c) (L 0x4340529e94048700cbd230d1190b4e18688d42a74))))))) (N 20501098 (N 20499247 (N 20498783 (N 20498363 (N 20491839 (L 0xa4050d7a4050700abd202831505e901418aa274c) (L 0x94060d7a4048700cbd202431905e901218ca274c)) (N 20498368 (L 0x1c680344fb0018a814bd200c52905e9006294c272c) (L 0x5803297a40286814bd201432905e900a194c272c))) (N 20498807 (N 20498804 (L 0x3405297a4018c812bd200c62505e9006312c272c) (L 0x3805297a4018a814bd200c53106e30062989274c)) (N 20498808 (L 0x68090d7a40306812bd201832505e900c192c272c) (N 20498810 (L 0x3805297a4018a814bd200c53106e30062989274c) (L 0x68090d7a40306812bd201832505e900c192c272c))))) (N 20499819 (N 20499798 (N 20499779 (L 0x580a0d7a40286814bd201432905e900a194c272c) (L 0x4340919e9421a280d71a03031506e301818a9274c)) (N 20499799 (L 0x4380919e94219280cf4a70c91905ec0864b032d2c) (L 0x4380919e94050b006bd202850d05e9014286c272c))) (N 20500238 (N 20500237 (L 0x4340919e94048d006bd202460d05e9012306c272c) (L 0x5403297a4219280cf4a30c91907660864a832d4c)) (N 20500657 (L 0x6403257a403230067d201910d03e90864a832d4c) (N 20500658 (L 0x434054ae340287014bd201433106e300a1989274c) (L 0x64090d7a40307012bd201832505e900c192c272c)))))) (N 20518738 (N 20509477 (N 20509038 (N 20508507 (L 0x540a0d7a40287014bd201432905e900a194c272c) (L 0x3806257a4018a818dc600c52905e9006294a274c)) (N 20509039 (L 0x4340919e9421a280d71a02431905e901218ca274c) (L 0xa403157a4050700abd202831505e901418aa274c))) (N 20509917 (N 20509478 (L 0x540331b8c0287018dc601432905e900a194a274c) (L 0x6403257a40307012bd201832505e900c192a274c)) (N 20510358 (L 0x340531b8c21a300d71a30d11a0b4e08689832d4c) (N 20518299 (L 0x3406257a421a280d71a00d11903e900688c6274c) (L 0x9403197a4048700cbd202431905e901218ca274c))))) (N 20673794 (N 20673352 (N 20519178 (L 0x5403297a40287014bd201432905e900a194a274c) (L 0x3405297a401a300c7d230d1190b4e0068983274c)) (N 20673793 (L 0x1c304631ec8e18a814f4c70c52907a6386294a2d54) (L 0x303209197c5819240cbe240c52a05f10062a46474c))) (N 20673804 (N 20673801 (L 0x34380529e99a18b014f4c40c52a05f10062a46474c) (L 0x309203197c5848640cbe240c52a05f10062a46474c)) (N 20673816 (L 0x109203197c4848640cbe242431a05f1386294a2d54) (N 20673822 (L 0x1c340529e998312406be241432a05f100a1a46474c) (L 0x1c340529e98218d018ee240c91a05f108633064b8c))))))))) (N 20868760 (N 20684116 (N 20683128 (N 20683059 (N 20673867 (N 20673843 (N 20673827 (L 0x1c340529e98218d018ee241432a05f100a1a46474c) (L 0x10c2031734c218d018ee24303160cd308633064b8c)) (N 20673847 (L 0x1c340529e98218d018ee240c52a05f10062a46474c) (L 0x10a203157c4218d018ee242850e05f108633064b8c))) (N 20674306 (N 20674286 (L 0x109203197c4218d018ee242460e05f108633064b8c) (L 0x4380631dc4218d018ee241890e05f138a1a462d54)) (N 20674746 (L 0x1c340529e98218d018ee2414a0e05f13862a462d54) (L 0x1c340919e98218d018ee210c6320771086318c4b8c)))) (N 20683081 (N 20683077 (N 20683076 (L 0x340548fa4018a8247d200c54903e94062994269c) (L 0x340548fa4819240cbe240c91885f100648ca474c)) (N 20683079 (L 0x540348fa402868247d201434903e960c487426ac) (L 0x340548fa4819240cbe240c91885f100648ca474c))) (N 20683088 (N 20683086 (L 0x540348fa402868247d201434903e9286298c271c) (L 0x109203197c4848640cbe242431885f101218ca474c)) (N 20683101 (L 0x10c2031734c860640b9a64303148cd301818a9474c) (N 20683108 (L 0x340548fa4018a8247d200c54903e9286298c271c) (L 0x10a203157c4850a406be242850c85f1014286a474c)))))) (N 20683547 (N 20683525 (N 20683297 (N 20683296 (L 0x109203197c4848c406be242460c85f1012306a474c) (L 0x109203197c4218a814eca10c5290765086294c2b2c)) (N 20683520 (L 0x10a203157c4218a814eca10c5290765086294c2b2c) (L 0x103209197c4819240cbe2c0c5308cd338c1a262d54))) (N 20683541 (N 20683540 (L 0x540348fa402868247d241432885f100a194a474c) (L 0x640344fa48312406be241890c85f100c486a474c)) (N 20683544 (L 0x103209197c4018a8247d240c52885f1006294a474c) (N 20683545 (L 0x640344fa48312406be241890c85f100c486a474c) (L 0x103209197c4018a8247d240c52885f1006294a474c))))) (N 20683696 (N 20683676 (N 20683564 (L 0x640344fa48312406be241890c85f100c486a474c) (L 0x540348fa48294406be2414a0c85f100a506a474c)) (N 20683695 (L 0x10c2031734c860640b9a610d1190b4d0181a23474c) (L 0x109203197c4a18c098de210c919076508648cc2b2c))) (N 20684004 (N 20683716 (L 0x10a203157c4850a406be210c9190765014286a474c) (L 0x109203197c4848c406be210c9190765012306a474c)) (N 20684007 (L 0x340548fa4018c8227d240c62485f1006312a474c) (N 20684115 (L 0x340548fa4018c8227d210c6320771006312a474c) (L 0x14340531b8c848640cbe210d1190b4d0121a83474c))))))) (N 20867883 (N 20703075 (N 20693264 (N 20692954 (N 20684556 (L 0x10a2050d7c4850640abe210d1190b4d01418aa474c) (L 0x1092060d7c4848640cbe210d1190b4d01218ca474c)) (N 20692955 (L 0x105203297c4219280ceca10c919076508648ca2b4c) (L 0x106203257c403228067d201910d03e908648ca2b4c))) (N 20693375 (N 20693374 (L 0x103205297c4818c412be240c62485f1006312c472c) (L 0x1c380919e9821a300d69a10d1190b4d00a1989474c)) (N 20693815 (L 0x1062090d7c421a300d69a10d1190b4d00c192c472c) (N 20702634 (L 0x10520a0d7c421a280d69a10d1190b4d00a194c472c) (L 0x4304631dc421a300d69a10d11a0b4d08688c62b4c))))) (N 20867844 (N 20867813 (N 20867812 (L 0x4304631dc421a280d69a00d11903e900688c6474c) (L 0x122050f334090a40799a04850c8ccd386318c4b94)) (N 20867833 (L 0x34380631dc9a18d018ee4d0c6320772386318c4b94) (L 0x3405297a4e18a8153b870c52909dc386294a4b54))) (N 20867862 (N 20867856 (L 0x9403197a4848700cbe242431a05f1386294a4b54) (L 0x5403297a4e18a8153b870c52909dc386294a4b54)) (N 20867863 (L 0x3405297a4218d018de210c63206f1086318c478c) (N 20867867 (L 0x5403297a4218d018de210c63206f1086318c478c) (L 0x8c2031734c218d018de210c63206f1086318c478c)))))) (N 20868306 (N 20868296 (N 20867907 (N 20867887 (L 0x3405297a4218d018de210c63206f1086318c478c) (L 0xa403157a4218d018de210c63206f1086318c478c)) (N 20868279 (L 0x9403197a4218d018de210c63206f1086318c478c) (L 0x3405297a4018a814bd240c52a05f10062a46274c))) (N 20868299 (N 20868297 (L 0x3405297a4019280cbd240c91a05f1386294a4b54) (L 0x5403297a40286814bd241432a05f100a1a46274c)) (N 20868300 (L 0x3405297a4019280cbd240c91a05f138c192a4b54) (N 20868301 (L 0x3405297a4019280cbd240c91a05f1286298c2d1c) (L 0x5403297a40286814bd241432a05f100a1a46274c))))) (N 20868348 (N 20868321 (N 20868308 (L 0x9403197a4048680cbd242431a05f10863306478c) (L 0x8c2031734c218d018de22303148cd30863306478c)) (N 20868328 (L 0x3405297a4018a814bd240c52a05f10062a46274c) (L 0xa403157a4050a806bd242850e05f10863306478c))) (N 20868517 (N 20868516 (L 0x9403197a4048c806bd242460e05f10863306478c) (L 0x9403197a4218a118de210c52906e5086294a274c)) (N 20868740 (L 0xa403157a4218a118de210c52906e5086294a274c) (N 20868745 (L 0x3409197a4019280cbd271834503ec38c1a264b54) (L 0x5403297a40286814bd241432a05f13862a464b54)))))))) (N 20887792 (N 20878025 (N 20868916 (N 20868767 (N 20868764 (N 20868761 (L 0x6403257a40312806bd241890e05f138a1a464b54) (L 0x3409197a4018a814bd240c52a05f138c1a264b54)) (N 20868765 (L 0x6403257a40312806bd241890e05f12862a942c5c) (L 0x3409197a4018a814bd240c52a05f138648ca4b54))) (N 20868787 (N 20868784 (L 0x6403257a40312806bd241890e05f138a1a464b54) (L 0x5403297a40294806bd2414a0e05f12862a942c5c)) (N 20868896 (L 0x5403297a40294806bd2414a0e05f13862a464b54) (N 20868915 (L 0x4304631bc4460640b9a610d1190acd0181a23274c) (L 0x9403197a4a18c212f6210c91906e508648ca274c))))) (N 20869335 (N 20869224 (N 20868936 (L 0xa403157a4050a806bd210c91906e508648ca274c) (L 0x9403197a4048c806bd210c91906e508648ca274c)) (N 20869227 (L 0x3405297a4018c812bd240c62605f1286298c2d1c) (L 0x3405297a4018c812bd210c63206f1086318c478c))) (N 20869776 (N 20869336 (L 0x4304631bc4048680cbd210d1190acd0121a83274c) (L 0xa4050d7a4050680abd210d1190acd08688c6274c)) (N 20878003 (L 0x94060d7a4048680cbd210d1190acd08688c6274c) (N 20878023 (L 0x105203297c48286414be201432905e900a194a274c) (L 0x3409197a4818a414be200c52905e9006294a274c)))))) (N 20878974 (N 20878114 (N 20878094 (N 20878045 (L 0x106203257c40312806bd201890d05e900c486a274c) (L 0x105203297c40294806bd2014a0d05e900a506a274c)) (N 20878113 (L 0x8c2031734c218a814dca10c5490acd0181a23274c) (L 0x9803197a4218a814dca10c5490acd0862a54266c))) (N 20878485 (N 20878134 (L 0xa803157a4050a806bd202850d05e9014286a274c) (L 0x9803197a4048c806bd202460d05e9012306a274c)) (N 20878533 (L 0x103205297c4818c412be200c62505e9006312a274c) (N 20878534 (L 0x14340531e8c048680cbd210c52906e50121a83274c) (L 0xa8050d7a4050680abd202831505e901418aa274c))))) (N 20887373 (N 20887334 (N 20887283 (L 0x98060d7a4048680cbd202431905e901218ca274c) (L 0x1c640344fb0018a814bd200c52905e9006294c272c)) (N 20887372 (L 0x14340552e2c219280cdca10c91906e508648ca274c) (L 0x5803297a4218a82559a10c5490acd38650aa4b54))) (N 20887745 (N 20887393 (L 0x6803257a40312806bd201890d05e900c486c272c) (L 0x5803297a40294806bd2014a0d05e900a506c272c)) (N 20887773 (L 0x3405297a4018c812bd200c62505e9006312c272c) (N 20887774 (L 0x14340552e2c219300cdca10c91906e508648ca274c) (L 0xa8050d7a4219300cdca02831505e901418ac272c))))))) (N 21062757 (N 21062293 (N 20888214 (N 20887812 (N 20887793 (L 0x1c34091a7700286814bd210c52906e500a1989274c) (L 0x68090d7a40306812bd201832505e900c192c272c)) (N 20887833 (L 0x3805297a4018a814bd210c52906e50062989274c) (L 0x3805297a4018c812bd200c62505e9006312c272c))) (N 20888253 (N 20888233 (L 0x98060d7a4219280cdca02431905e901218cc272c) (L 0x580a0d7a40286814bd201432905e900a194c272c)) (N 20897052 (L 0x3806257a4018a814bd200c52905e9006294c272c) (N 20897493 (L 0x4304631bc4218b014dca10c52a06e5086295226cc) (L 0x3806257a4218a814dca00c91905e900648ca274c))))) (N 21062323 (N 21062316 (N 21062314 (L 0x122050f334090a40799a04850c8ccd386318c4b94) (L 0x340529b94e18a814bd870c52905ec386294a2b54)) (N 21062322 (L 0x540329b94e18a814bd870c52905ec386294a2b54) (L 0x340529b94e18a814bd870c52905ec386294a2b54))) (N 21062366 (N 21062327 (L 0x540329b94e18a814bd870c52905ec386294a2b54) (L 0xc40315b8c860700adc643031606e339218ca2b54)) (N 21062386 (L 0x640325b94218d0199b210c6320cd9086318c478c) (N 21062756 (L 0x540329b94218d0199b210c6320cd9086318c478c) (L 0x340529b94018a814dca40c52a06e50062a46274c)))))) (N 21062804 (N 21062768 (N 21062761 (N 21062759 (L 0x540329b940286814dca41432a06e500a1a46274c) (L 0x340529b94018a814dca40c52a06e50062a46274c)) (N 21062766 (L 0x540329b940286814dca41432a06e500a1a46274c) (L 0x940319b94048680cdca42431a06e5386294a2b54))) (N 21062785 (N 21062780 (L 0xc40315b8c060680adc643031606e339218ca2b54) (L 0x340529b94019280cdca40c91a06e538c192a2b54)) (N 21062800 (L 0x540329b940286814dca41432a06e500a1a46274c) (N 21062801 (L 0x640325b940312806dca41890e06e538a194a2b54) (L 0x340529b94018a814dca40c52a06e50062a46274c))))) (N 21062827 (N 21062807 (N 21062805 (L 0x640325b940312806dca41890e06e5286298c271c) (L 0x340529b94018a814dca40c52a06e50062a46274c)) (N 21062824 (L 0x640325b940312806dca41890e06e50863306478c) (L 0x540329b940294806dca414a0e06e5286298c271c))) (N 21062955 (N 21062936 (L 0x540329b940294806dca414a0e06e50863306478c) (L 0xc40315b8c060680adc643031606e32863188a74c)) (N 21062956 (L 0x940319b94a18c812bd250c6301cd92863188a74c) (N 21062976 (L 0xa40315b94050a806dca42850e06e52863188a74c) (L 0x940319b94048c806dca42460e06e52863188a74c)))))))))) (N 21655593 (N 21276732 (N 21256807 (N 21072593 (N 21072065 (N 21063815 (N 21063704 (N 21063395 (L 0x540329b94e19280cbd810c91905e908648ca274c) (L 0x640325b94032280759a10c91905e900c8866274c)) (N 21063814 (L 0x340529b94018c812dca40c62606e538c486a2b54) (L 0x43046333640286814dca41433206e308688c6274c))) (N 21072043 (N 21064255 (L 0x64090db940306812dca41832606e508688c6274c) (L 0x540a0db940286814dca41432a06e508688c6274c)) (N 21072063 (L 0x54034ab34028682559a0143490acd286298c271c) (L 0x34054ab34018a82559a00c5490acd286298c271c)))) (N 21072154 (N 21072134 (N 21072085 (L 0x640346b340312806dca01890d06e500c486a274c) (L 0x54034ab340294806dca014a0d06e500a506a274c)) (N 21072153 (L 0xc80315b8c060680adc603031506e301818a9274c) (L 0x980319b94218a814bd210c52905e9086294c272c))) (N 21072503 (N 21072174 (L 0xa80315b94050a806dca02850d06e5014286a274c) (L 0x980319b94048c806dca02460d06e5012306a274c)) (N 21072554 (L 0x340919b94018a82559a00c52906e5006294a274c) (N 21072592 (L 0xc80315b8c060680adc60303450ac70181a23274c) (L 0x58034ab34218a814bd290c52909d90862a54266c)))))) (N 21073434 (N 21072994 (N 21072965 (N 21072613 (L 0x680346b340312806dca01890d06e500c486a274c) (L 0x58034ab340294806dca014a0d06e500a506a274c)) (N 21072993 (L 0x34054ab34018c82359a00c62506e5006312a274c) (L 0x1432053334c048680cdca0243510ac70121a83274c))) (N 21073013 (N 21073012 (L 0xa8050db94050680adca02831506e501418aa274c) (L 0x1c3409197b0028682559a01433106e300a1989274c)) (N 21073032 (L 0x68090db94030682359a01832506e500c192a274c) (N 21073053 (L 0x38054ab34018a82559a00c53106e30062989274c) (L 0x38054ab34018c82359a00c62506e5006312a274c))))) (N 21082253 (N 21073473 (N 21073453 (L 0x98060db94048680cdca02431906e501218ca274c) (L 0x580a0db94028682559a01432906e500a194a274c)) (N 21082252 (L 0x380646b34018a82559a00c52906e5006294a274c) (L 0x1c3809197b00286814dca01433106e300a1989274c))) (N 21091512 (N 21082693 (L 0x68090db940306812dca01832506e500c192c272c) (L 0x580a0db940286814dca01432906e500a194c272c)) (N 21091953 (L 0x380531b8c018a818dc600c53106e3006298c271c) (N 21256796 (L 0x380625b94018a818dc600c52906e5006294a274c) (L 0x340529d94e18a214de870c52846f4386294a3354))))))) (N 21258735 (N 21257267 (N 21257248 (N 21256866 (N 21256826 (L 0xa40315d94850700aeca428316076538a194a3354) (L 0x640325d94e286214de871432846f4086318c478c)) (N 21257237 (L 0x340529d94e18a214de870c52846f4086318c478c) (L 0x340529d94018a814eca40c52a07650062a462b4c))) (N 21257261 (N 21257260 (L 0xa40315d94050680aeca428316076538a194a3354) (L 0x640325d940306812eca418326076500c1a262b4c)) (N 21257264 (L 0x340529d94019280ceca40c91a076538c192a3354) (N 21257265 (L 0x640325d940306812eca418326076500c1a262b4c) (L 0x340529d94019280ceca10c66203f10863306478c))))) (N 21257416 (N 21257307 (N 21257304 (L 0x640325d940306812eca10c66203f100c1a262b4c) (L 0x340529d94018c812eca40c626076500632262b4c)) (N 21257415 (L 0x340529d94018c812eca10c66203f100632262b4c) (L 0x940319d94048680ceca42431a07652863188c74c))) (N 21257854 (N 21257744 (L 0xa40315d94050680aeca42831607652863188c74c) (L 0x340919d94018c812eca40c626076538c486a3354)) (N 21257855 (L 0x540329d940286814eca10d11903e908688c6474c) (N 21258294 (L 0x640325d940306812eca10d11903e908688c6474c) (L 0x340529d9401a280d69a10d11903e900689832b4c)))))) (N 21267034 (N 21266613 (N 21266525 (N 21266523 (L 0x340625d9401a280d69a10d11903e900688c62b4c) (L 0x34054ad34019280ceca00c919076500648ca2b4c)) (N 21266565 (L 0x640346d34030682369a0183450b4d286298c471c) (L 0x34054ad34018c82369a00c6450b4d286298c471c))) (N 21266963 (N 21266614 (L 0x980319d94048680ceca024319076501218ca2b4c) (L 0xa80315d94050680aeca028315076501418aa2b4c)) (N 21267005 (L 0x340919d94019280ceca80c5520acb38c1a263354) (N 21267033 (L 0x340919d94018c82369a00c6250765006312a2b4c) (L 0x980319d94048680ceca10c91909d908648cc472c))))) (N 21267093 (N 21267053 (N 21267052 (L 0xa80315d94050680aeca10c91909d908648cc472c) (L 0x58034ad34028682569a014329076500a194a2b4c)) (N 21267072 (L 0x680346d34030682369a018325076500c192a2b4c) (L 0x380919d94018a82569a00c5290765006294a2b4c))) (N 21267933 (N 21267492 (L 0x380919d94018c82369a00c6250765006312a2b4c) (L 0x38054ad34019280ceca00c9510b470064a832b4c)) (N 21276292 (L 0x380646d34019280ceca00c919076500648ca2b4c) (N 21276293 (L 0x580329d940286814eca014329076500a194c2b2c) (L 0x680325d940306812eca018325076500c192c2b2c)))))))) (N 21646232 (N 21461514 (N 21451767 (N 21451326 (N 21451287 (N 21277173 (L 0x380529d94018a814eca00c531076300629892b4c) (L 0x380625d94018a814eca00c5290765006294c2b2c)) (N 21451306 (L 0x940319e94848700cf4a42431a07a5386294a2b54) (L 0x540329e94218d018de210c63206f1386294a2b54))) (N 21451740 (N 21451728 (L 0x340529e94218d018de210c63206f138648ca2b54) (L 0x940319e94048680cf4a42431a07a5386294a2b54)) (N 21451747 (L 0x540329e940286814f4a41432a07a500a1a462d4c) (N 21451764 (L 0x540329e940286814f4a10c66203f100a1a462d4c) (L 0x340529e94018a814f4a40c52a07a50062a462d4c))))) (N 21452775 (N 21452204 (N 21451896 (L 0x340529e94018a814f4a10c66203f10062a462d4c) (L 0x940319e94048680cf4a42431a07a52863188a74c)) (N 21452335 (L 0x340919e94018a814f4a40c52a07a538c1a262b54) (L 0x540329e940286814f4a10d11903e908688c6274c))) (N 21461025 (N 21461005 (L 0x340529e9401a280d71a10d11903e900689832d4c) (L 0x54034ae34028682571a0143490b8d286298c271c)) (N 21461094 (L 0x34054ae34018a82571a00c5490b8d286298c271c) (N 21461465 (L 0x980319e94048680cf4a02431907a501218ca2d4c) (L 0x340919e94018a82571a00c52907a5006294a2d4c)))))) (N 21646198 (N 21470773 (N 21461553 (N 21461533 (L 0x980319e94048680cf4a10c91905e908648cc272c) (L 0x58034ae34028682571a01432907a500a194a2d4c)) (N 21461973 (L 0x380919e94018a82571a00c52907a5006294a2d4c) (L 0x38054ae34019280cf4a00c9510b870064a832d4c))) (N 21645736 (N 21471213 (L 0x580329e940286814f4a01432907a500a194c2d2c) (L 0x380529e94018a814f4a00c53107a300629892d4c)) (N 21645757 (L 7) (N 21645787 (L 0x1c3046318c8e18a814a5470c529052a386294a2154) (L 0x1c3046318c8218d018c6210c6320631086318c418c))))) (N 21646209 (N 21646202 (N 21646199 (L 0x14406243a40a0c8121d270c529052a386294a2154) (L 0x3438052a469a18b01523470c529052a386294a2154)) (N 21646206 (L 0x1c6043318c8e306098c64718325052a38c192a2154) (L 0x12405303a4090a8181d270c529052a386294a2154))) (N 21646223 (N 21646221 (L 0x3438052a469a18b01523470c529052a386294a2154) (L 0x1c3405294a9a19300d23470c529052a386294a2154)) (N 21646225 (L 0x1c6043318c8e306098c64718325052a38c192a2154) (N 21646227 (L 0xc412143a4062480a1d250c5310623286298c211c) (L 0x1c3405294a8218d018c6210c66203310863306418c))))))) (N 21647258 (N 21646399 (N 21646272 (N 21646248 (N 21646245 (L 0x1c9403194a8218d018c6210c66203310863306418c) (L 0x1c6043318c8e306098c6450c5310623286298c211c)) (N 21646252 (L 0x1c3405294a8218d018c6210c66203310863306418c) (L 0x1c5403294a8218d018c6210c66203310863306418c))) (N 21646375 (N 21646374 (L 0x1c3405294a8218d018c6210c66203310863306418c) (L 0x1c3805294a801a280c65270c529052a386294a2154)) (N 21646377 (L 0x1c3805294a9218a118c6270c529052a386294a2154) (N 21646379 (L 0x1c3805294a8a18c212c6250c63104692863188a14c) (L 0x1c9803194a8a18c212c6250c63104692863188a14c))))) (N 21646711 (N 21646685 (N 21646419 (L 0x1c5803294a8a18c212c6250c63104692863188a14c) (L 0x1c3805294a8a18c212c6250c63104692863188a14c)) (N 21646691 (L 0x1c6043318c8e306098c64718345032a38c1a262154) (L 0x43806318c4218d018c62714349032a38a1a462154))) (N 21646838 (N 21646816 (L 0x1c3405294a8218d018c6270c549032a3862a462154) (L 0x43046318c4e18a814a5410d119032908688c6214c)) (N 21647151 (L 0x43046318c4032280665210c919052908648ca214c) (N 21647256 (L 0x1c3409194a8218d018c6210c6320631086318c418c) (L 0x43046318c401a280c65210d119032908688c6214c)))))) (N 21655493 (N 21655482 (N 21655464 (N 21647698 (L 0x43046318c4e286814a5410d119032908688c6214c) (L 0x43046318c4e18a814a5410d119032908688c6214c)) (N 21655481 (L 0x340548ca4018a82465200c54903294062994209c) (L 0x340548ca5a193048334d0c992019a25050a1c0ac))) (N 21655485 (N 21655484 (L 0x540348ca40286824652014349032960c487440ac) (L 0x340548ca5a60700b134d30316089a4062994209c)) (N 21655486 (L 0x340548ca4a18a818c4650c5310623286298c211c) (N 21655491 (L 0x540348ca402868246520143490329286298c211c) (L 0x1c3405294a8218d03066210c6620331286298c211c))))) (N 21655554 (N 21655513 (N 21655506 (L 0x1c9403194a8218d03066210c6620331286298c211c) (L 0x340548ca4018a82465200c5490329286298c211c)) (N 21655533 (L 0x1c5403294a8218d03066210c6620331286298c211c) (L 0x1c3405294a8218d03066210c6620331286298c211c))) (N 21655573 (N 21655572 (L 0x1c3805294a9218a814a5290c5290529306295220cc) (L 0x380548ca4218a814a5210c5290529086294c212c)) (N 21655575 (L 0x580348ca402868246520143490329086294c212c) (N 21655577 (L 0x1c3405294a8218a814a5210c5290529086294c212c) (L 0x1c9403194a8218a814a5210c5290529086294c212c))))))))) (N 21850911 (N 21659231 (N 21656034 (N 21655950 (N 21655925 (N 21655617 (N 21655597 (L 0x380548ca4018a82465200c5490329086294c212c) (L 0x1c5403294a8218a814a5210c5290529086294c212c)) (N 21655702 (L 0x1c3405294a8218a814a5210c5290529086294c212c) (L 0x1c5403294a8218a814a5210c5290529086294c212c))) (N 21655945 (N 21655930 (L 0x1c6403254a8e306812a54d30386019a38c1a262154) (L 0x540348ca40286824652b1832506253862a462154)) (N 21655946 (L 0x640344ca4e286814a54d0c52a091a38a1a462154) (N 21655949 (L 0x1c6403254a8018a824652d30386019a38c1a262154) (L 0x640344ca4a18a818c4650c5510a0b2862a94205c))))) (N 21655992 (N 21655969 (N 21655952 (L 0x4380660cc4018a824652b183250625486318c418c) (L 0x640344ca4218d030662b18325062538a1a462154)) (N 21655972 (L 0x540348ca4a18a818c4650c5510a0b2862a94205c) (L 0x540348ca4218d030662b1832506253862a462154))) (N 21655995 (N 21655993 (L 0x4304660cc4018a82465210c919052908648cc212c) (L 0x580348ca4028682465210c919052908648cc212c)) (N 21655997 (L 0x4304660cc4e18c812a5410c919052908648cc212c) (N 21656014 (L 0x4304660cc4e48c806a5403034501a908648cc212c) (L 0x580348ca4028682465210c54903290862a54206c)))))) (N 21656454 (N 21656100 (N 21656056 (N 21656036 (L 0x4304660cc4018a82465210c54903290862a54206c) (L 0x680344ca4218a814a5210c54903290862a54206c)) (N 21656081 (L 0x580348ca4218a814a5210c54903290862a54206c) (L 0x4304660cc4a18c8188d203034501a908688d4206c))) (N 21656412 (N 21656409 (L 0x4304660cc4a18c8188d210c919052908648cc212c) (L 0x340548ca4018c82265250c5310623286298c211c)) (N 21656433 (L 0x340548ca4018c82265210c6320631086318c418c) (N 21656437 (L 0x380548ca4018a82465210c919052908648cc212c) (L 0x4304660cc4e294806a5410c919052908648cc212c))))) (N 21656521 (N 21656496 (N 21656456 (L 0x380548ca4218b014a5200c95101a9086294c212c) (L 0x4304660cc4030682265210c5290529086294c212c)) (N 21656520 (L 0x380548ca4018c82265210c5290529086294c212c) (L 0x4304660cc4a18d0188d202435101a908688d4206c))) (N 21656896 (N 21656877 (L 0x4304660cc4a18d0188d210d119032908688d4206c) (L 0x4304660cc4e18c812a5410c919052908648cc212c)) (N 21656916 (L 0x4304660cc4028682465210c5290529086294c212c) (N 21656961 (L 0x380644ca4018a82465210c5290529086294c212c) (L 0x4304660cc4a18c8188d210d119032908688d4206c))))))) (N 21677690 (N 21665780 (N 21665360 (N 21660111 (N 21659671 (L 0x143806311a4062280635203110d01a90862a54206c) (L 0x143806311a4218b014a5210c5290529086294c212c)) (N 21665254 (L 0x143806311a4218a814a5210c5290529086294c212c) (L 0x1c380548ca8219280ca5210c919052908648ca214c))) (N 21665694 (N 21665669 (L 0x1c580348ca8032280665201910d032908648ca214c) (L 0x1c640344ca8e312806a5471890d052a206313440ac)) (N 21665696 (L 0x1c3809194a8219300ca5210c919052908648ca214c) (N 21665779 (L 0x1c580348ca8219300ca5210c919052908648ca214c) (L 0x1c3809194a821a300c65210d1190329386294a2154))))) (N 21668890 (N 21666220 (N 21666136 (L 0x1c580348ca821a300c65210d119032920c193440ac) (L 0x1c380548ca8219280ca5210c919052908648ca214c)) (N 21668450 (L 0x1c380548ca821a280c65210d119032920a195440ac) (L 0xc403446a4219280ca5250c651026939218ca2154))) (N 21675039 (N 21668910 (L 0x43809194a4219300ca5250c63104692863188a14c) (L 0x43409194a4219300ca5250c63104692863188a14c)) (N 21675396 (L 0x43046318c401a281835200d13101a908688c6214c) (N 21675480 (L 0x43046318c4219280ca5210c91a052908648d220cc) (L 0x43046318c401a281835200d119032908688c6214c)))))) (N 21850450 (N 21850050 (N 21677730 (N 21677710 (L 0x4341118ca421a280c65203034501a92863284a14c) (L 0x4381118ca4219280ca5250c65202692863284a14c)) (N 21686970 (L 0x9403506a4219280ca5250c65202692863284a14c) (L 0x4381118ca4219280ca5250c65102692863284a14c))) (N 21850408 (N 21850051 (L 0x2034053284c019280ca5200c919052900648ca214c) (L 0x2034053284cc18b01523260c52a0919306295240cc)) (N 21850428 (L 0x1434053188ca18a818c46014329052900a194a214c) (N 21850430 (L 0x3409194a4a18a818c4600c5290529006294a214c) (L 0x1438053188c0312806a5201890d052900c486a214c))))) (N 21850514 (N 21850471 (N 21850470 (L 0x1434053188c0294806a52014a0d052900a506a214c) (L 0x3809194a4c18a81523200c5290529006294a214c)) (N 21850499 (L 0x1434053188cc18a815232014329052900a194a214c) (L 0xc803152a4060680a95203034501a90181a23214c))) (N 21850519 (N 21850518 (L 0x1438053188c0312806a5201890d052900c486a214c) (L 0x9803194a4218a814c4a10c5490a0d0862a54206c)) (N 21850539 (L 0xa803154a4050a806a5202850d0529014286a214c) (N 21850890 (L 0x9803194a4048c806a5202460d0529012306a214c) (L 0x1434053188ca18b018c4600c6250529006312a214c)))))))) (N 21869457 (N 21860171 (N 21853269 (N 21850939 (N 21850934 (N 21850932 (L 0x1434053188cc18a81523200c53104a90062989214c) (L 0x1434053188c019280ca5200c95101a90064a83214c)) (N 21850938 (L 0x68090d4a4c286815232018325052900c192a214c) (L 0x1434053188c048680ca5202435101a90121a83214c))) (N 21851379 (N 21851374 (L 0xa8050d4a4050680aa52028315052901418aa214c) (L 0x580a0d4a4c18a815232014329052900a194a214c)) (N 21852389 (L 0x98060d4a4048680ca52024319052901218ca214c) (N 21852829 (L 0xc403152a4062300635203110d01a90188863214c) (L 0xa4050d4a4218b014c4a10c53104a90862989214c))))) (N 21859739 (N 21859730 (N 21859688 (L 0x94060d4a4218a814c4a10c53104a90862989214c) (L 0x1c640344ca8018a814a5200c5290529006294c212c)) (N 21859732 (L 0x1c680344ca8018a814a5200c5290529006294c212c) (L 0x5803294a40286814a52014329052900a194c212c))) (N 21859778 (N 21859777 (L 0xc803446a4060682235203034501a908648ca214c) (L 0x5803294a4218a82541a10c5490a0d486295220cc)) (N 21859798 (L 0x6803254a40312806a5201890d052900c486c212c) (N 21860150 (L 0x5803294a40294806a52014a0d052900a506c212c) (L 0x3405294a4018c812a5200c6250529006312c212c)))))) (N 21860619 (N 21860197 (N 21860178 (N 21860174 (L 0x3805294a4018a814a5200c53104a90062989214c) (L 0x68090d4a40306812a52018325052900c192c212c)) (N 21860179 (L 0x1434055282c219300cc4a02435101a908648ca214c) (L 0xa8050d4a4219300cc4a028315052901418ac212c))) (N 21860217 (N 21860198 (L 0x243046318c40286814a5201433104a900a1989214c) (L 0x68090d4a40306812a52018325052900c192c212c)) (N 21860238 (L 0x3805294a4018a814a5200c53104a90062989214c) (N 21860614 (L 0x3805294a4018c812a5200c6250529006312c212c) (L 0x580a0d4a40286814a52014329052900a194c212c))))) (N 21861608 (N 21860658 (N 21860638 (L 0x98060d4a4219280cc4a024319052901218cc212c) (L 0x580a0d4a40286814a52014329052900a194c212c)) (N 21861209 (L 0x3806254a4018a814a5200c5290529006294c212c) (L 0xc403446a4062300635203110d01a90862b11206c))) (N 21862048 (N 21862028 (L 0xc403446a4060b00695203050d04a90182869214c) (L 0xc4050d2a4060702235203031504a901818a9214c)) (N 21862068 (L 0xa4050d4a4050b006a5230c91906260864c8320cc) (N 21862488 (L 0x434054a834048d006a5230c91906260864c8320cc) (L 0x94060d4a4219280cc4a30c91906260864a83214c))))))) (N 22056967 (N 21879729 (N 21870848 (N 21869898 (N 21869874 (L 0x3805312a4019282835200c95101a9086295220cc) (L 0x3806254a4018a81895200c5290529006294a214c)) (N 21870469 (L 0x3806254a4019282835200c919052900648ca214c) (L 0xa403154a4218a814c4a10c56202a50862b05212c))) (N 21870888 (N 21870868 (L 0xc403152a4060700a95230d11a0a0e18688c62154) (L 0xa403154a4219280cc4a02850d0529014286a214c)) (N 21871288 (L 0x9403506a4219280cc4a02460d0529012306a214c) (N 21871728 (L 0x4340529894050700aa52028315052901418aa214c) (L 0x43405298940487028352024319052901218ca214c))))) (N 22054657 (N 21880548 (N 21880128 (L 0x9403194a4218a814c4a10c56102a50862b05212c) (L 0x9403194a4219280cc4a30c91906260864a83214c)) (N 22054652 (L 0x4340529894048700ca5230d1190a0e0868983214c) (L 0x380529894018a814c4a00c53104a90062989214c))) (N 22055098 (N 22054658 (L 0x1c3809194a80286814c4a01433104a900a1989214c) (L 0x68090d8940306812c4a018325062500c192c212c)) (N 22055648 (L 0x580a0d8940286814c4a014329062500a194c212c) (N 22056527 (L 0x43809194a4060b00695203050d04a90182869214c) (L 0x64090d894219300ca5210c99101990864c8320cc)))))) (N 22074168 (N 22064908 (N 22064354 (N 22063917 (L 0x540a0d894219280ca5210c95101a90864a83214c) (L 0x3805312a4018a81895200c53104a9006298c211c)) (N 22064888 (L 0x380625894018a81895200c5290625006294a214c) (L 0xc403152a4060700a95203031504a901818ac211c))) (N 22065347 (N 22064928 (L 0xa40315894219280ca5202850d0625014286a214c) (L 0x43409194a4219280ca5202460d0625012306a214c)) (N 22065767 (L 0x640325894219280ca5210c95201a900c8866214c) (N 22066207 (L 0x43405294a40307012c4a018325062500c192a214c) (L 0x43405294a40287018952014329062500a194a214c))))) (N 22259807 (N 22075027 (N 22074607 (L 0x940319894219280ca5210c96101a50864b03212c) (L 0x540329894219280ca5210c95101a90864a83214c)) (N 22259368 (L 0x43405294a40287014c4a01433104a900a1989214c) (L 0xa403154a4050700aa52028315052901418aa214c))) (N 22268628 (N 22260687 (L 0x6403254a40307012a52018325052900c192a214c) (L 0x3406254a421a280c65200d119032900688c6214c)) (N 22269067 (L 0x9403194a4048700ca52024319052901218ca214c) (N 22269507 (L 0x5403294a40287014a52014329052900a194a214c) (L 0x3405294a401a300c65210d13101a90068983214c))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
private def T_A_W6 : WTree := N 25146953 (N 24767273 (N 24593049 (N 24565335 (N 24563547 (N 24563173 (N 24563002 (N 24562976 (N 24562955 (L 7) (N 24562972 (L 0x38380631ec9c18d018f64e0c63207b2306318c4d94) (L 7))) (N 24562980 (L 0x18380631ec9c18d018f64e0c63207b2306318c4d94) (N 24562997 (L 0x18380631ec9218d018f6490c63207b2306318c4d94) (L 0x18380631ec888d100678e44680e03c7306318c4d94)))) (N 24563148 (N 24563060 (L 0x18380631ec8218d018f6410c63207b2086318c4d94) (N 24563086 (L 0x18304631ec8c18a814f4c60c52907a6306294a2d54) (L 0x18304631ec8218b018f6410c53207b2086298c4d94))) (N 24563149 (L 0x18304631ec8c18a814f4c60c52907a610688c6474c) (N 24563153 (L 0x18304631ec8c18a814f4c60c52907a6306294a2d54) (L 0x300460cf64a18c812eca50c6250765286312c2b2c))))) (N 24563447 (N 24563436 (N 24563193 (L 0x38304631ec8a18c812eca50c6250765286312c2b2c) (N 24563418 (L 0x18304631ec8a18c812eca50c6250765286312c2b2c) (L 0x18380631ec8c18d018f6444850e03e9306318c4d94))) (N 24563438 (L 7) (N 24563440 (L 0x18380631ec8c18d018f6444680e03c7306318c4d94) (L 0x18380631ec8c18d018f6450c5320771286298c4b8c)))) (N 24563487 (N 24563460 (L 0x24380631ec8218d018f6450c532077108633064d94) (N 24563467 (L 0x18380631ec9c19900cf6450c5320771286298c4b8c) (L 0x24380631ec8218d018f6450c532077108633064d94))) (N 24563526 (N 24563501 (L 0x18380631ec8218d018f6450c532077108633064d94) (L 0x18304631ec8c18b014f4c60c52907a6306294a2d54)) (N 24563531 (L 0x18304631ec8218a118f6410c52907a6086294a2d54) (L 0x24304631ec8218a118f6410c52907a6086294a2d54)))))) (N 24564384 (N 24563942 (N 24563900 (N 24563551 (L 0x18304631ec8218a118f6410c52907a6086294a2d54) (N 24563571 (L 0x24304631ec8218a118f6410c52907a6086294a2d54) (L 0x18304631ec8218a118f6410c52907a6086294a2d54))) (N 24563906 (L 0x18380631ec9c19900cf6444850e03e9048c121a63c) (N 24563926 (L 0x4380631ec8218d018f6490c63207b2486318c4d94) (L 0x18380631ec8218d018f64b1832606f130660cc4d94)))) (N 24563951 (N 24563944 (L 0x18304631ec8c18a814f4c60c5490b8e3062a462d54) (N 24563946 (L 0x18304631ec8c18a814f4c50ca15076528650ac2b2c) (L 0x4304631ec8c18a814f4c10c91907a608648ca2d54))) (N 24563990 (L 0x4304631ec8c48680cf4c10c91907a608648ca2d54) (N 24564366 (L 0x4304631ec8218a118f6410c5490b8e0862a462d54) (L 0x24380631ec8218d018f6410c63207b2086318c4d94))))) (N 24565269 (N 24564410 (N 24564387 (L 0x38304c19ec8c18a814f4c50ca15076528650ac2b2c) (N 24564391 (L 0x4304631ec8c18a814f4c10c91907a608648ca2d54) (L 0x4304631ec8c286814f4c10c91907a608648ca2d54))) (N 24564831 (L 0x4304631ec8218a118f6410c52907a6086294a2d54) (N 24564850 (L 0x4304631ec8c18a814f4c10c91907a608648ca2d54) (L 0x4304631ec8218a118f6410c52907a6086294a2d54)))) (N 24565291 (N 24565272 (L 0x20308531dc5018a118ee240c54a03e90062c4626cc) (N 24565290 (L 0x20308531dc5018a118ee260c52907a6306294a2d54) (L 0x18340529e98218b018f6440d11a03e90862b064d94))) (N 24565311 (N 24565295 (L 0x18340529e98218b018f6441434a03e900a1c4626cc) (L 0x18940319e98218b018f6462431907a60862b064d94)) (N 24565315 (L 0x18340529e98218b018f6440c54a03e90062c4626cc) (L 0x18540329e98218b018f6461432907a60862b064d94))))))) (N 24574549 (N 24566677 (N 24565774 (N 24565378 (N 24565356 (L 0x18340529e98218b018f6460c52907a60862b064d94) (N 24565358 (L 0x18380529e98a18c812eca60c52907a62863304ab2c) (L 0x18980319e98a18c812eca62431907a62863304ab2c))) (N 24565398 (L 0x18580329e98a18c812eca61432907a62863304ab2c) (N 24565754 (L 0x18380529e98a18c812eca60c52907a62863304ab2c) (L 0x4380531ec8218b018f6441910e03e928c1a342a6c)))) (N 24566214 (N 24565795 (L 0x14640325d94218b018f6441520e03e928c1a342a6c) (N 24565817 (L 0x4308531ec8c18a814f4c30d1190b4d18688c62b4c) (L 0x4308531ec843228067d230c919076510c8866474c))) (N 24566235 (L 0x14640325d94218b018f6410c53207b2086298c4d94) (N 24566237 (L 0x4308531ec841a280c7d230d1190b4d1068983474c) (L 0x4308531ec8c286814f4c30d1190b4d18688c62b4c))))) (N 24573248 (N 24573164 (N 24572784 (L 0x4308531ec8c18a814f4c30d1190b4d18688c62b4c) (N 24572785 (L 0x18304631ec8c18b014f4c60c52a07a620688c6474c) (L 0x18304631ec8c18b014f4c60c52a07a630629522cd4))) (N 24573184 (L 0x14380531dc4a18b018ee2b1432a06f158a194c478c) (N 24573204 (L 0x18380631ec8a18b018ee260cc1a07b258a194c478c) (L 0x14308531dc4c18a814f4c50ca15076528650aa2b4c)))) (N 24573668 (N 24573624 (L 0x14308531dc483230067d261434a0b8e20c8866474c) (N 24573645 (L 0x2c580329bc4a18b018ee250c5320771286298c4b8c) (L 0x14308531dc4c18a814f4c50ca15076528650aa2b4c))) (N 24574527 (N 24574108 (L 0x14308531dc4c286814f4c61432a07a630a19522cd4) (L 0x14308531dc4c18a814f4c60c53027b230629912cd4)) (N 24574548 (L 0x20308531dc5018a118ee200c58903d92062a46474c) (L 0x18340529e9881a280c7d260c52a07a620688c6474c)))))) (N 24582908 (N 24575012 (N 24574576 (N 24574554 (L 0x18340529e99018a118ee201438903d920a1a46474c) (N 24574556 (L 0x18340529e98218a814f4c60c52a07a60862b052d34) (L 0x18940319e98218a814f4c62431a07a60862b052d34))) (N 24574596 (L 0x18540329e98218a814f4c61432a07a60862b052d34) (N 24574993 (L 0x18340529e98218a814f4c60c52a07a60862b052d34) (L 0x4340529e98218a814f4c5183450b4d0862a852d54)))) (N 24575475 (N 24575013 (L 0x18540329e9883228067d261434a0b8e20c8866474c) (N 24575035 (L 0x4380529e98218a814f4c5183450b4d0862a852d54) (L 0x4340529e98218a814f4c5183450b4d0862a852d54))) (N 24582884 (N 24582464 (L 0x4340529e98218b014f4c10c53027b208629892d54) (L 0x218180cf1cc18a82571c60c5490b8e706294c2d34)) (N 24582905 (L 0x224050cf64c19900cf64e0c63207b2706318c4d94) (L 0x228050cf64c18a82571c60c52907a6306294a2d54))))) (N 24583796 (N 24583788 (N 24583348 (L 0x2c510329bc4a19500aeca50ca15076528650aa2b4c) (N 24583787 (L 0x18304c19ec8a19480aeca50ca15076528650aa2b4c) (L 0x38380529e99c18b014f4c00c58903d90062c4c266c))) (N 24583789 (L 0x14340a15d94a19480aeca00c58903d90062c4c266c) (N 24583794 (L 0x14340a15d94a19480aeca01438903d900a1c4c266c) (L 0x4340919e98219280cf4c60c52907a60864b032d34)))) (N 24583833 (N 24583813 (L 0x4340919e98219280cf4c62431907a60864b032d34) (N 24583832 (L 0x4340919e98218a82571c01438903d900a1c4c266c) (L 0x14380a15d9483228067d241910e03e920c8874466c))) (N 24583855 (N 24583835 (L 0x4380919e98218a82571c00c58903d90062c4c266c) (L 0x4380919e98218a82571c41910e03e90862b112c74)) (N 24592608 (L 0x4340919e98218a82571c41520e03e90862b112c74) (L 0x14308531dc4a19480aeca50ca16076528650b22acc)))))))) (N 24757923 (N 24631503 (N 24612104 (N 24602316 (N 24593073 (N 24593056 (L 0x14340a15d94a19480aeca00c58903d90062c4626cc) (N 24593072 (L 0x4340919e98219280cf4c61432907a60864b032d34) (L 0x14340a15d94110700a7b201838503d900c1c2626cc))) (N 24593075 (L 0x4340919e98218a814f4c40d11a03e90862b052d34) (N 24593115 (L 0x4340919e98218a814f4c01838503d900c1c2626cc) (L 0x4340919e98218a814f4c00c68503d9006342626cc)))) (N 24602355 (N 24602332 (L 0x4340919e98219280cf4c60c52907a60864b032d34) (N 24602335 (L 0x14340a15d94c18a118f6401438903d900a1c4626cc) (L 0x4340919e98218a814f4c01438903d900a1c4626cc))) (N 24611724 (L 0x4380919e98218a814f4c00c58903d90062c4626cc) (N 24611725 (L 0x18340529e98618a814eca30c5290765186294c2b2c) (L 0x18540329e98618a814eca30c5290765186294c2b2c))))) (N 24612984 (N 24612144 (N 24612123 (L 0x18980319e98c48680cf4c30d1190b4d0181c2326cc) (N 24612124 (L 0x18380529e98c19280cf4c30c919076518648cc2b2c) (L 0x18580329e98c286814f4c30c9190765014287226cc))) (N 24612543 (L 0x18380529e98c18a814f4c30c9190765012307226cc) (N 24612544 (L 0x18380919e98c18a814f4c30d1190b4d0121c8326cc) (L 0x18580329e98c286814f4c30d1190b4d01418b226cc)))) (N 24621802 (N 24621382 (L 0x18380529e98c18a814f4c30d1190b4d01218d226cc) (N 24621383 (L 0x10540348fa4619280ceca30c919076518648ca2b4c) (L 0x10640344fa443228067d221910d03e900c8874266c))) (N 24622243 (N 24621803 (L 0x14640346d3461a300d69a30d1190b4d00a199126cc) (L 0x1064110cfa461a300d69a30d1190b4d00c193426ac)) (N 24631062 (L 0x1054120cfa461a280d69a30d1190b4d00a195426ac) (L 0x4308531ec861a300d69a30d11a0b4d18688c62b4c)))))) (N 24757503 (N 24757457 (N 24757440 (N 24757431 (L 0x4308531ec861a280d69a20d11903e910688c6474c) (N 24757432 (L 7) (L 0x100c52a7648540286bd242858035e921428702f48))) (N 24757453 (L 0x309803197a5848700cbd2c2431a05e906050a196ac) (N 24757454 (L 0x100c52a76401a02953b2c0c98065e960648d02f48) (L 0x100c52a76401a02953b2d0c580a7a568629503d28)))) (N 24757464 (N 24757458 (L 0x34052a765819300cbd2c0c91a05e90483121c6cc) (N 24757461 (L 0x34052a764980b006b964c050e05cb05090a1c66c) (L 0x34052a765218d018ee490c6320772486318c4b94))) (N 24757478 (L 0x94031a764848700cbd242431a05e9486318c4b94) (N 24757483 (L 0x34052a764819300cbd240c91a05e904850a1c6cc) (L 0x54032a764218d018ee410c6320772086318c4b94))))) (N 24757895 (N 24757634 (N 24757629 (L 0x34052a764218d018ee410c6320772086318c4b94) (N 24757630 (L 0x34052a764819300cbd240c91a05e910688c6274c) (L 0x54032a764c18a814bd860c52905ec306294a2b54))) (N 24757654 (L 0xc40316b4ca18c812dca50c62506e5286312c272c) (N 24757674 (L 0xa40316764850b006bd242850e05e9286312c272c) (L 0x94031a764848d006bd242460e05e9286312c272c)))) (N 24757905 (N 24757898 (L 0x100c52a76401a02953b200c540a9d920629502f48) (N 24757899 (L 0x34052a764018a8153b240c52a05e90483064c6cc) (L 0x34052a764018a8153b240c52a05e905090a1c66c))) (N 24757919 (N 24757917 (L 0x94031a764048680d3b242431a05e9486318c4b94) (L 0x100c52a76402a01953b2014340a9d920a19502f48)) (N 24757921 (L 0x34052a764019280d3b240c91a05e904850a1c6cc) (L 0x54032a76402868153b241432a05e9286298c478c))))))) (N 24758471 (N 24758028 (N 24757968 (N 24757941 (N 24757924 (L 0x34052a764019280d3b240c91a05e908633064b94) (N 24757928 (L 0x54032a76402868153b241432a05e908633064b94) (L 0xc40316b4c060680b5a650c53206f108633064b94))) (N 24757944 (L 0x34052a764018a8153b240c52a05e9286298c478c) (N 24757948 (L 0x34052a764018a8153b240c52a05e908633064b94) (L 0xa40316764050a8073b242850e05e908633064b94)))) (N 24758007 (N 24757986 (L 0x94031a764048c8073b242460e05e908633064b94) (N 24757989 (L 0x38052a764018a8153b240c52a05e9306294a2b54) (L 0x98031a764048680d3b242431a05e9306294a2b54))) (N 24758008 (L 0x38052a764019280d3b210c5290766086294a2b54) (N 24758012 (L 0x58032a76402868153b210c5290766086294a2b54) (L 0xc80316b4c060680b5a610c5290766086294a2b54))))) (N 24758115 (N 24758073 (N 24758032 (L 0x38052a764018a8153b210c5290766086294a2b54) (N 24758052 (L 0xa80316764050a8073b210c5290766086294a2b54) (L 0x98031a764048c8073b210c5290766086294a2b54))) (N 24758075 (L 0x94031a764048680d3b242431a05e92863188a74c) (N 24758095 (L 0xc40316b4c060680b5a650c63016f12863188a74c) (L 0xa40316764050a8073b242850e05e92863188a74c)))) (N 24758407 (N 24758381 (L 0x94031a764048c8073b242460e05e92863188a74c) (N 24758387 (L 0x34091a764018a8153b240c52a05e9048c121c63c) (L 0x64032676403128073b241890e05e9486318c4b94))) (N 24758428 (N 24758427 (L 0x54032a76402948073b2414a0e05e958c192c4b8c) (L 0x38091a764018a8153b210c919076608648ca2b54)) (N 24758432 (L 0x58032a76402868153b210c919076608648ca2b54) (L 0xc80316b4c060680b5a610c919076608648ca2b54)))))) (N 24759351 (N 24758872 (N 24758534 (N 24758491 (L 0x68032676403128073b210c5490b4e0862a462b54) (N 24758512 (L 0x58032a76402948073b210c5490b4e0862a462b54) (L 0x54032a76402868153b210d1190b4e08688c62b54))) (N 24758847 (L 0x64032676443230067d210c919076608648ca2b54) (N 24758868 (L 0x34052a764018c8133b210c6320772086318c4b94) (L 0x38052a764018a8153b210c919076608648ca2b54)))) (N 24758952 (N 24758891 (L 0xa8050e764050680b3b210c919076608648ca2b54) (N 24758931 (L 0x68090e76403068133b210c5290766086294a2b54) (L 0x38052a764018c8133b210c5290766086294a2b54))) (N 24759312 (N 24758954 (L 0x34052a76441a300c7d210d1190b4e08688c62b54) (L 0x64090e76403068133b210d1190b4e08688c62b54)) (N 24759331 (L 0x98060e764048680d3b210c919076608648ca2b54) (L 0x580a0e76402868153b210c5290766086294a2b54))))) (N 24767181 (N 24761622 (N 24759394 (L 0x380626764018a8153b210c5290766086294a2b54) (N 24761603 (L 0x540a0e76402868153b210d1190b4e08688c62b54) (L 0xc40316b4c060680b5a662431905ec1181a23274c))) (N 24761623 (L 0x94031a764a18c812dca60c91905ec2863284a74c) (N 24761643 (L 0xa40316764050a8073b242850e05e92863284a74c) (L 0x94031a764048c8073b242460e05e92863284a74c)))) (N 24767244 (N 24767182 (L 0x103805297a4019280d3b200c91909d9286298c478c) (N 24767202 (L 0x105803297a4a18b018de250c53206f1286298c478c) (L 0x103805297a4a18b018de250c53206f1286298c478c))) (N 24767266 (N 24767265 (L 0x103405297a4c18b014bd860c52a05ec30629522ad4) (L 0x103405297a4019280d3b200c91909d920688c6274c)) (N 24767271 (L 0x105403297a4c18b014bd860c52a05ec30629522ad4) (L 0x98031a764048680d3b202431909d9086294c2b34))))))))) (N 24952402 (N 24778401 (N 24768573 (N 24767693 (N 24767645 (N 24767621 (N 24767293 (L 0xc80316b4c060680b5a60303150ad3086294c2b34) (N 24767313 (L 0xa80316764050a8073b202850d09d9086294c2b34) (L 0x98031a764048c8073b202460d09d9086294c2b34))) (N 24767641 (L 0x34091a764019280d3b2d303860787048c121c63c) (N 24767642 (L 0x120143297a48340192bd201894039d900c48684ec8) (L 0x34091a764818b014bd200c52909d9048c121c63c)))) (N 24767685 (N 24767665 (L 0x106803257a403128073b201890d09d958a194c4b8c) (N 24767684 (L 0x105803297a402948073b2014a0d09d958a194c4b8c) (L 0x38091a764818b014bd200c52909d93062a462b54))) (N 24767686 (L 0x38091a764818b014bd200c52909d928650aa274c) (N 24767691 (L 0x105403297a48287014bd201432909d928650aa274c) (L 0x98031a764048680d3b210c919076608648cc2b34))))) (N 24768105 (N 24767730 (N 24767710 (L 0xc80316b4c060680b5a610c919076608648cc2b34) (N 24767729 (L 0x105403297a4218a814ecc01432909d90862a542a74) (L 0x106403257a403128073b201890d09d920c8866274c))) (N 24767732 (L 0x38091a764218a814ecc00c52909d90862a542a74) (N 24767752 (L 0x106403257a403128073b201890d09d90862a542a74) (L 0x105403297a402948073b2014a0d09d90862a542a74)))) (N 24768149 (N 24768126 (L 0x103805297a4818d012bd200c62509d9286298c478c) (N 24768133 (L 0x103405297a4818b014bd200c5310ad328650aa274c) (L 0xa8050e764050680b3b202831509d908648cc2b34))) (N 24768152 (N 24768150 (L 0x68090e7648307012bd201832509d930a19522ad4) (L 0x103405297a4019280d3b210c5290766086294c2b34)) (N 24768192 (L 0x68090e764218b014ecc01832509d9086294c2b34) (L 0x103405297a4218b014ecc00c62509d9086294c2b34)))))) (N 24770421 (N 24769541 (N 24768612 (N 24768589 (L 0x98060e764048680d3b202431909d908648cc2b34) (N 24768592 (L 0x580a0e7648287014bd201432909d930629912ad4) (L 0x580a0e764218a814ecc01432909d9086294c2b34))) (N 24769161 (L 0x103406257a4218a814ecc00c52909d9086294c2b34) (N 24769162 (L 0x94031a764218a814ecc30c52907a50862b052b34) (L 0xa40316764218a814ecc30c52907a50862b052b34)))) (N 24769581 (N 24769560 (L 0xc40316b4c060700b5a630d1190b8d0181c2346cc) (N 24769561 (L 0x94031a764a18c098de230c91907a518648cc2d2c) (L 0xa40316764050b0073b202850d09d918648cc2d2c))) (N 24769980 (L 0x94031a764048d0073b202460d09d918648cc2d2c) (N 24769981 (L 0x4340529d98048700d3b230d1190b8d0121c8346cc) (L 0xa4050e764050700b3b202831509d918688d42c6c))))) (N 24777390 (N 24777365 (N 24776945 (L 0x94060e764048700d3b202431909d918688d42c6c) (N 24776950 (L 0x1c680346e34018a8153b200c52909d9706294c4b34) (L 0x58032a76402868153b201432909d908648ca2b54))) (N 24777386 (L 0x34052a764018c8133b200c62509d9706318c4b94) (N 24777389 (L 0x38052a764018a8153b200c5310ad3306294a2b54) (L 0x68090e76403068133b201832509d928650aa274c)))) (N 24777832 (N 24777392 (L 0x38052a764018a8153b200c5310ad308648ca2b54) (N 24777829 (L 0x68090e76403068133b201832509d908648ca2b54) (L 0x580a0e76402868153b201432909d928650aa274c))) (N 24778380 (N 24778361 (L 0x580a0e76402868153b201432909d908648ca2b54) (L 0x4340919d9821a280d69c0303150ad30868d032a74)) (N 24778381 (L 0x4380919d98219280cecc60c91905ec0864b032b34) (L 0x4380919d98050b0073b202850d09d90864b032b34))))))) (N 24951938 (N 24788499 (N 24787089 (N 24779239 (N 24778819 (L 0x4340919d98048d0073b202460d09d90864b032b34) (N 24778820 (L 0x54032a764219280cecc30c91907a50864a832b54) (L 0x640326764219280cecc21910e03e90864a832b54))) (N 24779240 (L 0x434054ad3802870153b20143310ad308689832b54) (N 24779680 (L 0x64090e76403070133b201832509d908689832b54) (L 0x540a0e76402870153b201432909d908689832b54)))) (N 24787621 (N 24787092 (L 0x380626764018a8195a600c52909d928650b226cc) (N 24787620 (L 0x380626764018a8195a600c52909d908648d22ad4) (L 0x4340919d9821a280d69c02431909d90868d032a74))) (N 24788059 (L 0xa40316764050700b3b202831509d90868d032a74) (N 24788060 (L 0x540332b4c02870195a601432909d918688c62d4c) (L 0x64032676403070133b201832509d918688c62d4c))))) (N 24951913 (N 24797320 (N 24788940 (L 0x340532b4c21a300d69c30d11a0b8d08689832b54) (N 24796881 (L 0x34062676421a280d69c20d11a03e908689832b54) (L 0x94031a764048700d3b202431909d90868d032a74))) (N 24797760 (L 0x54032a76402870153b201432909d918688c62d4c) (N 24951912 (L 0x34052a76421a300d69c30d1190b8d08689832b54) (L 0x3200c589b3581c02c4d9ac0c58226cd6062c503668)))) (N 24951918 (N 24951914 (L 0xa00c5297a581c02c4d9ac0c58226cd6062c503668) (N 24951917 (L 0xa00c5297a582c01c4d9ac1438226cd60a1c503668) (L 0x30380589b35818b044d9ac0c58a06cd306318c4b94))) (N 24951924 (N 24951921 (L 0x30580389b358287044d9ac1438a06cd306318c4b94) (L 0x30980319b95848700cdcac2431a06e5306318c4b94)) (N 24951935 (L 0x109803197a4848700cbd242431a05e9306318c4b94) (L 0xa00c5297a441c0294bd270c540a9d938629484ec8)))))) (N 24952026 (N 24951963 (N 24951957 (N 24951939 (L 0x83805297a5819300cdcac0c91a06e5306318c4b94) (N 24951945 (L 0x83805297a58287044d9ac1438a06cd306318c4b94) (L 0x89803197a4848700cbd242431a05e9306318c4b94))) (N 24951959 (L 0xa00c5297a442c0194bd270c540a9d938629484ec8) (N 24951961 (L 0x83805297a4819300cbd240c91a05e9306318c4b94) (L 0x85803297a58313006dcac1890e06e5306318c4b94)))) (N 24951981 (N 24951964 (L 0x83805297a4218d018de810c63206f4086318c5394) (N 24951968 (L 0x85803297a4218d018de810c63206f4086318c5394) (L 0xc2031734c060640b9a60303148cd3086318c5394))) (N 24951988 (N 24951984 (L 0x83805297a58295006dcac14a0e06e504460a1a6cc) (L 0x83805297a4218d018de810c63206f4086318c5394)) (N 24952008 (L 0x8a803157a4218d018de810c63206f4086318c5394) (L 0x89803197a4218d018de810c63206f4086318c5394))))) (N 24952072 (N 24952048 (N 24952029 (L 0x83405297a4c18a8153b860c52909dc306294a4b54) (N 24952047 (L 0x89403197a4848700cbd242431a05e9306294a4b54) (L 0x83405297a4218b018de410c53206f2086298c4794))) (N 24952052 (L 0x85403297a4218b018de410c53206f2086298c4794) (N 24952068 (L 0xc2031734c060640b9a60303148cd3086298c4794) (L 0x83405297a4218b018de410c53206f2086298c4794)))) (N 24952115 (N 24952092 (L 0x8a403157a4218b018de410c53206f2086298c4794) (N 24952113 (L 0x89403197a4218b018de410c53206f2086298c4794) (L 0x89403197a4848700cbd242431a05e9286312c2d2c))) (N 24952155 (N 24952135 (L 0xc8031734c060640b9a60303148cd3286312c2d2c) (L 0x8a403157a4850b006bd242850e05e9286312c2d2c)) (N 24952401 (L 0x89403197a4848d006bd242460e05e9286312c2d2c) (L 0x83805297a4419300cbd240c91a05e9286298c4d8c)))))))) (N 24971870 (N 24953369 (N 24952865 (N 24952493 (N 24952485 (N 24952422 (L 0x85803297a44287014bd241432a05e9286298c4d8c) (N 24952464 (L 0x83805297a4418b014bd240c52a05e9286298c4d8c) (L 0x83405297a4418b014bd240c52a05e9306294a4b54))) (N 24952486 (L 0x83405297a4419300cbd240d11a03e9306294a4b54) (N 24952491 (L 0x85403297a44287014bd241432a05e9306294a4b54) (L 0x89403197a4218b018de410c52846f4086294a3354)))) (N 24952841 (N 24952513 (L 0xc2031734c218b018de40303148cd3086294a3354) (N 24952533 (L 0x8a403157a4218b018de410c52846f4086294a3354) (L 0x89403197a4218b018de410c52846f4086294a3354))) (N 24952861 (L 0x83809197a4419300cbd2c0c53206e3048c121a63c) (N 24952862 (L 0xa0143297a44340192bd221898035e920c48702f48) (L 0x83809197a4418b014bd240c52a05e9048c121a63c))))) (N 24952913 (N 24952905 (N 24952885 (L 0x86803257a44313006bd241890e05e958a194c4d8c) (N 24952904 (L 0x85803297a44295006bd2414a0e05e930660cc4b94) (L 0x83409197a4418b014bd240c52a05e93062a464b54))) (N 24952906 (L 0x83409197a4418b014bd240c52a05e928650ac2d2c) (N 24952911 (L 0x85403297a44287014bd241432a05e928650ac2d2c) (L 0x4304631bd0448700cbd210c91846f408648ca3354)))) (N 24952950 (N 24952930 (L 0xc8031734c060640b9a610c91846f408648ca3354) (N 24952949 (L 0x4304631bd0218b018de430c6450acd0862a463354) (L 0x86403257a44313006bd241910e03e930a1a464b54))) (N 24953346 (N 24953325 (L 0x4304631bd0218b018de430c6450acd0862a463354) (L 0x83805297a4418d012bd240c62605e9286298c4d8c)) (N 24953353 (L 0x83405297a4418b014bd200c5308cd328650ac2d2c) (L 0x4304631bd0450700abd210c91846f408648ca3354)))))) (N 24955201 (N 24954381 (N 24953809 (N 24953370 (L 0x864090d7a44307012bd241832605e930a194a4b54) (N 24953793 (L 0x4304631bd0218b018de410c52846f4086294a3354) (L 0x4304631bd0448700cbd210c91846f408648ca3354))) (N 24953812 (L 0x8540a0d7a44287014bd241432a05e930629894b54) (N 24953832 (L 0x4304631bd04287014bd210c52846f4086294a3354) (L 0x4304631bd0418b014bd210c52846f4086294a3354)))) (N 24954780 (N 24954382 (L 0x89403197a4218b018de430c52906e50862b064794) (N 24954761 (L 0x8a403157a4218b018de430c52906e50862b064794) (L 0xc8031734c060640b9a630d1190acd0181c2326cc))) (N 24954801 (N 24954781 (L 0x4380531bc8a18c812f4a30c91906e518648ca274c) (L 0x4380531bc8450a806bd230c91906e518648ca274c)) (N 24955200 (L 0x89403197a4448c806bd230c91906e518648ca274c) (L 0x4380531bc8448680cbd230d1190acd0121c8326cc))))) (N 24963070 (N 24962210 (N 24955641 (L 0x4380531bc8450680abd230d1190acd18688c6274c) (N 24962188 (L 0x4380531bc8448680cbd230d1190acd18688c6274c) (L 0x105403297a48287014bd221432a05e93062a464b54))) (N 24962628 (L 0x106403257a44313006bd221890e05e920c8866274c) (N 24962630 (L 0x103405297a4419300cbd260c52a09dc2068983274c) (L 0x864090d7a48307012bd221832605e930a19524ad4)))) (N 24963979 (N 24963959 (L 0x8540a0d7a48287014bd221432a05e930629914ad4) (N 24963978 (L 0xc2031734c060640b9a662431a09dc0181c2326cc) (L 0x4310529bd0218a214de860c91a09dc0862a853354))) (N 24971428 (N 24963999 (L 0x4310529bd0218a214de822850e05e90862a853354) (L 0x4310529bd0218a214de822460e05e90862a853354)) (N 24971868 (L 0x85403297a44287014bd221432a05e928650aa2d4c) (L 0x83405297a4418b014bd200c5308cd328650aa2d4c))))))) (N 25146417 (N 24982038 (N 24973237 (N 24972798 (N 24972310 (L 0x864090d7a44307012bd221832605e928650aa2d4c) (N 24972779 (L 0x8540a0d7a44287014bd221432a05e928650aa2d4c) (L 0x4310919bd0618c82359a0303148cd30862b113274))) (N 24972799 (L 0x4310919bd0618c82359a60c91909dc0862b113274) (N 24972819 (L 0x4310919bd0450a806bd222850e05e90862b113274) (L 0x4310919bd0448c806bd222460e05e90862b113274)))) (N 24973677 (N 24973238 (L 0x85403297a4618c82359a5183450b8d30648ca4b54) (N 24973258 (L 0x86403257a44312806bd221890e05e920c8874266c) (L 0x85403297a44294806bd2214a0e05e920a9074266c))) (N 24973698 (L 0x83405297a4418a814bd200c5308cd308629893354) (N 24981570 (L 0x83405297a4418c812bd210c53206f208629893354) (L 0x83406257a4018a4199a620c52a05e928650b22ccc))))) (N 24991299 (N 24982478 (N 24982039 (L 0x4310919bd0218b014de822431a05e90862b053334) (N 24982477 (L 0x4310919bd0218b014de822831605e90862b053334) (L 0x52033334c02864199a621432a05e90862a853354))) (N 24982497 (L 0x4310529bd0218a214de821832605e90862a853354) (N 24982518 (L 0x4310529bd0018a4199a620c52a05e90862a853354) (L 0x4310529bd0218a214de820c62605e90862a853354)))) (N 25146394 (N 24991738 (L 0x4310919bd0218b014de822431a05e90862b053334) (N 24991758 (L 0x4310529bd0218a214de821432a05e90862a853354) (L 0x4310529bd0218a214de820c52a05e90862a853354))) (N 25146403 (N 25146398 (L 0xa00c529b9481c02c4d9a40c58226cd2062c503668) (L 0x10380589b34818b044d9a40c58a06cd306318c4b94)) (N 25146415 (L 0x10580389b348287044d9a41438a06cd306318c4b94) (L 0xa00c529b9441c0294dca40c58226cd2062c503668)))))) (N 25146571 (N 25146461 (N 25146423 (N 25146419 (L 0xa00c529b9442c0194dca41438226cd20a1c503668) (N 25146421 (L 0x8380529b94818b044d9a40c58a06cd306318c4b94) (L 0x8580329b948287044d9a41438a06cd306318c4b94))) (N 25146424 (L 0x8380529b94818b044d9a40c58a06cd306318c4b94) (N 25146428 (L 0x8580329b948287044d9a41438a06cd306318c4b94) (L 0x8c80315b8c860700adc643031606e3486318c4b94)))) (N 25146507 (N 25146467 (L 0x8380529b94818b044d9a40c58a06cd04460a1a6cc) (N 25146487 (L 0x8680325b94218d0199b810c6320cdc086318c4b94) (L 0x8580329b94218d0199b810c6320cdc086318c4b94))) (N 25146512 (N 25146508 (L 0x8340529b94818b044d9a40c58a06cd306294a2b54) (L 0x8540329b948287044d9a41438a06cd306294a2b54)) (N 25146551 (L 0x8c40315b8c860700adc643031606e331218ca2b54) (L 0x8640325b94218b0199b410c5320cda086298c4794))))) (N 25146901 (N 25146861 (N 25146592 (L 0x8540329b94218b0199b410c5320cda086298c4794) (N 25146614 (L 0x8540329b948287044d9a41438a06cd306294a2b54) (L 0x8640325b948313006dca41890e06e510c8866274c))) (N 25146862 (L 0x8380529b94418b014dca40c52a06e5306318c4b94) (N 25146881 (L 0x8580329b944287014dca41432a06e5306318c4b94) (L 0x8380529b94419300cdca40c91a06e5306318c4b94)))) (N 25146925 (N 25146902 (L 0xa014329b944340192dca21898036e520c48703728) (N 25146905 (L 0x8380529b94418b014dca40c52a06e504460a1a6cc) (L 0x8680325b944313006dca41890e06e5286298c478c))) (N 25146946 (N 25146944 (L 0x8580329b944295006dca414a0e06e5286298c478c) (L 0x8340529b94418b014dca40c52a06e5306294a2b54)) (N 25146951 (L 0x8540329b944287014dca41432a06e5306294a2b54) (L 0x8940319b94448700cdca42431a06e5306294a2b54)))))))))) (N 25732244 (N 25352958 (N 25176558 (N 25156250 (N 25147832 (N 25147385 (N 25146990 (N 25146970 (L 0x8c40315b8c460700adc643031606e331218ca2b54) (N 25146989 (L 0x8540329b94218b0199b410c52905ec086294a2b54) (L 0x8640325b944313006dca41910e0acd30a194a2b54))) (N 25146992 (L 0x8340529b94218b0199b410c52905ec086294a2b54) (N 25147012 (L 0x8640325b94218b0199b410c52905ec086294a2b54) (L 0x8540329b94218b0199b410c52905ec086294a2b54)))) (N 25147826 (N 25147390 (L 0x8340919b94418b014dca40c52a06e53062a462b54) (N 25147805 (L 0x43046333704287014dca10c91905ec08648ca2b54) (L 0x8380529b94418d012dca40c62606e504850a1a6cc))) (N 25147829 (L 0x8340529b94418b014dca40c53206e3306294a2b54) (N 25147830 (L 0x864090db944307012dca41832606e528650ac272c) (L 0x4304633370418b014dca10c91905ec08648ca2b54))))) (N 25148841 (N 25148801 (N 25148269 (L 0x43046333704307012dca10c91905ec08648ca2b54) (N 25148272 (L 0x8540a0db944287014dca41432a06e528650ac272c) (L 0x43046333704287014dca10c91905ec08648ca2b54))) (N 25148820 (L 0x8c40315b8c460680adc643031606e32863304a72c) (N 25148821 (L 0x8940319b94a18c812bd260c91905ec2863304a72c) (L 0x8a40315b94450a806dca42850e06e52863304a72c)))) (N 25149679 (N 25149259 (L 0x8940319b94448c806dca42460e06e52863304a72c) (N 25149260 (L 0x4380533368c19280cbd830c91905e918648ca274c) (L 0x4380533368032300759a30c91905e910c8866274c))) (N 25150120 (N 25149680 (L 0x43805333684286814dca4143520acb18688c6274c) (L 0x43805333684306812dca4183460acd18688c6274c)) (N 25156228 (L 0x43805333684286814dca41434a0acd18688c6274c) (L 0x58034ab34028682559a0143490acd30629522ad4)))))) (N 25158897 (N 25158018 (N 25157090 (N 25156648 (L 0x680346b344313006dca21890e06e520c8866274c) (N 25157088 (L 0x58034ab34028682559a21432a06e528650aa274c) (L 0x38054ab34018a82559a20c53206e328650aa274c))) (N 25157530 (L 0x864090db94030682359a21832606e528650aa274c) (N 25157999 (L 0x8540a0db94028682559a21432a06e528650aa274c) (L 0x8c40315b8c218a814bd823031606e30862b052b34)))) (N 25158457 (N 25158019 (L 0x8940319b94218a814bd860c91a05ec0862b052b34) (N 25158039 (L 0x8a40315b94218a814bd822850e06e50862b052b34) (L 0x8940319b94218a814bd822460e06e50862b052b34))) (N 25158458 (L 0x58034ab34218a814bd860c91a05ec0862a852b54) (N 25158478 (L 0x680346b34218a814bd821890e06e50862a852b54) (L 0x58034ab34218a814bd8214a0e06e50862a852b54))))) (N 25167298 (N 25167239 (N 25158918 (L 0x38054ab34018b02559a10c5320cda08629892b54) (N 25166348 (L 0x38054ab34018d02359a10c5320cda08629892b54) (L 0x8340529b94418b014dca20c53206e3306294a2b54))) (N 25167277 (L 0xc80346b1c060702358e23031606e30864b032b34) (N 25167278 (L 0x43809197b1218a8153b860c91905ec0862b112a74) (L 0x43809197b04312806dca21890e06e50862b112a74)))) (N 25176499 (N 25176050 (L 0x43409197b04294806dca214a0e06e50862b112a74) (N 25176498 (L 0x8340625b94418b018dc620c52a06e530629892b54) (L 0x980352b1c048702958e22431a06e50864b032b34))) (N 25176518 (N 25176517 (L 0x43409197b0219280cbd822831606e50864b032b34) (L 0x43409197b0218a814bd801438906cd00a1c4626cc)) (N 25176537 (L 0x43409197b0218a814bd801838506cd00c1c2626cc) (L 0x43809197b0218a814bd800c58906cd0062c4626cc))))))) (N 25341450 (N 25340992 (N 25340901 (N 25185798 (N 25185759 (L 0x43409197b0218a814bd800c68506cd006342626cc) (N 25185778 (L 0x43409197b0219280cbd822431a06e50864b032b34) (L 0x43409197b0218a814bd801438906cd00a1c4626cc))) (N 25340883 (L 0x43809197b0218a814bd800c58906cd0062c4626cc) (N 25340897 (L 0x10380589d34818b044e9a40c58a074d306318c5394) (L 0xa00c529d9441c0294eca40c582274d2062c503a68)))) (N 25340927 (N 25340908 (L 0x8380529d94818b044e9a40c58a074d306318c5394) (N 25340921 (L 0x8a80315d94850700aeca4283160765486318c4b94) (L 0x8380529d94819300ceca40c91a0765306318c5394))) (N 25340967 (L 0x8680325d948307042e9a418386074d086318c4b94) (N 25340988 (L 0x8380529d94818d042e9a40c686074d086318c4b94) (L 0x8340529d94818b044e9a40c58a074d306294a3354))))) (N 25341361 (N 25341072 (N 25341011 (L 0x8a40315d94850700aeca428316076530a194a3354) (N 25341051 (L 0x8640325d948307042e9a418386074d086298c4794) (L 0x8340529d94818d042e9a40c686074d086298c4794))) (N 25341074 (L 0x8340529d94819300ceca40c91a076510688c62b4c) (N 25341342 (L 0x8640325d948307042e9a418386074d30a194a3354) (L 0x8380529d94418b014eca40c52a0765306318c5394)))) (N 25341405 (N 25341362 (L 0xa00c529d944340192eca218380976520c19303b28) (N 25341365 (L 0x8380529d94419300ceca40c91a0765306318c5394) (L 0x8680325d944307012eca4183260765286298c478c))) (N 25341433 (N 25341426 (L 0x8380529d94418d012eca40c6260765286298c478c) (L 0x8340529d94418b014eca40c52a0765306294a3354)) (N 25341449 (L 0x8a40315d94450700aeca428316076530a194a3354) (L 0x8640325d944307012eca418326076530a194a3354)))))) (N 25343720 (N 25341870 (N 25341845 (N 25341452 (L 0x8340529d94419300ceca10c52909dc086294a4b54) (N 25341492 (L 0x8640325d944307012eca10c52909dc086294a4b54) (L 0x8340529d94418d012eca10c52909dc086294a4b54))) (N 25341866 (L 0x8380919d94418d012eca40c626076530660cc5394) (N 25341869 (L 0x8340919d94418b014eca40c52a07653062a463354) (L 0x8640325d944307012eca418326076528650ac472c)))) (N 25342752 (N 25341872 (L 0x8340919d94418b014eca10c91909dc08648ca4b54) (N 25342749 (L 0x8640325d944307012eca10c91909dc08648ca4b54) (L 0x8340625d94418b014eca40c52a076528650ac472c))) (N 25343281 (N 25343280 (L 0x8340625d94418b014eca10c91909dc08648ca4b54) (L 0x8940319d94448680ceca42431a07652863304c72c)) (N 25343719 (L 0x8a40315d94450680aeca42831607652863304c72c) (L 0x8540329d944286814eca30d11903e918688c6474c))))) (N 25351130 (N 25350708 (N 25344159 (L 0x8640325d944306812eca30d11903e918688c6474c) (N 25344600 (L 0x8340529d9401a300d69a30d11903e910689832b4c) (L 0x8340625d9401a300d69a30d11903e910688c62b4c))) (N 25350710 (L 0x38054ad34419300ceca20c91a076520688c62b4c) (N 25351128 (L 0x680346d34030682369a0183450b4d30a195232d4) (L 0x8340919d94018a82569a20c52a076528650aa474c)))) (N 25352479 (N 25352010 (L 0x680346d34030682369a218326076528650aa474c) (N 25352478 (L 0x380646d34018a82569a20c52a076528650aa474c) (L 0x8940319d94218a8153b810c56203f20862b054b34))) (N 25352918 (N 25352917 (L 0x8a40315d94218a8153b810c56203f20862b054b34) (L 0x58034ad34028702569a21432a07650862a854b54)) (N 25352937 (L 0x680346d34030702369a21832607650862a854b54) (L 0x438052a770018b02569a20c52a07650862a854b54)))))))) (N 25729888 (N 25536305 (N 25535407 (N 25361738 (N 25361718 (N 25360388 (L 0x434052a770018d02369a20c62607650862a854b54) (N 25361270 (L 0x1c680346b34418b014eca20c52a0765706294c2b34) (L 0x8340625d94418b014eca20c52a076530629893354))) (N 25361719 (L 0x434091a770219280d3b822431a07650864b034b34) (N 25361737 (L 0x434091a770219280d3b822831607650864b034b34) (L 0x434091a770218a8247d8014389074d00a1c4c2a6c)))) (N 25370997 (N 25361757 (L 0x434091a770218a8247d8018385074d00c1c2c2a6c) (N 25361778 (L 0x438091a770218a8247d800c589074d0062c4c2a6c) (L 0x434091a770218a8247d800c685074d006342c2a6c))) (N 25380258 (L 0x434091a770019302968e10c56203f20862b054b34) (N 25535388 (L 0x434091a770218a8153b820c91a07650862b054b34) (L 0x8980319e94848700cf4a42431a07a5306318c4b94))))) (N 25535841 (N 25535491 (N 25535427 (L 0x8580329e94218d018de810c63206f4306318c4b94) (N 25535472 (L 0x8380529e94218d018de810c63206f4486318c5394) (L 0x8940319e94848700cf4a42431a07a5306294a2b54))) (N 25535511 (L 0x8540329e94218b018de410c53206f228c192c272c) (N 25535554 (L 0x8340529e94218b018de410c53206f228c192c272c) (L 0x8540329e948287044f1a41438a078d306294a2b54)))) (N 25535913 (N 25535845 (L 0xa00c529e9442c0194f4a214380a7a520a19503d28) (N 25535865 (L 0x8580329e944287014f4a41432a07a5306318c4b94) (L 0x8380529e94418b014f4a40c52a07a558a194c0f8c))) (N 25535932 (N 25535929 (L 0x8940319e94448700cf4a42431a07a5306294a2b54) (L 0x8540329e944287014f4a41432a07a5306294a2b54)) (N 25535952 (L 0x8540329e94218b018de410c52905ec086294a2b54) (L 0x8340529e94218b018de410c52905ec086294a2b54)))))) (N 25547418 (N 25538200 (N 25536789 (N 25536349 (L 0x8380919e94418b014f4a40c52a07a5048c121ac3c) (N 25536352 (L 0x8540329e944287014f4a41432a07a528650ac272c) (L 0x4304631bd04287014f4a10c91905ec08648ca2b54))) (N 25536792 (L 0x8340529e94418b014f4a40c53207a328650ac272c) (N 25537761 (L 0x4304631bd0418b014f4a10c91905ec08648ca2b54) (L 0x8940319e94448680cf4a42431a07a52863304a72c)))) (N 25545610 (N 25538640 (L 0x4380531bc84286814f4a30d11903e918688c6274c) (N 25545190 (L 0x4380531bc801a300d71a30d11903e910689832d4c) (L 0x58034ae34028682571a0143490b8d30629522ad4))) (N 25546959 (N 25546050 (L 0x58034ae34028682571a21432a07a528650aa274c) (L 0x38054ae34018a82571a20c53207a328650aa274c)) (N 25547398 (L 0x8940319e94218a814bd810c56203f20862b052b34) (L 0x58034ae34028702571a21432a07a50862a852b54))))) (N 25729841 (N 25556218 (N 25555310 (L 0x43805297b0018b02571a20c52a07a50862a852b54) (N 25556199 (L 0x8340529e94418b014f4a20c53207a3306294a2b54) (L 0x43409197b0219280cbd822431a07a50864b032b34))) (N 25556238 (L 0x43409197b0218a8247d8014389078d00a1c4c2c6c) (N 25565478 (L 0x43809197b0218a8247d800c589078d0062c4c2c6c) (L 0x43409197b0019302970e10c56203f20862b052b34)))) (N 25729862 (N 25729845 (L 7) (N 25729858 (L 0x3004c18364181808c1b20c0c1810d906060c182cc) (L 7))) (N 25729866 (N 25729863 (L 0x183806318c88a1500a1d2450a1600e922850a1c14c) (L 0x183806318c8891900a1d2448c1600e922460a1c14c)) (N 25729883 (L 0x183806318c9218d018c6490c6320632486318c4194) (L 0x183806318c88a1500a1d2450a1600e922850a1c14c))))))) (N 25730478 (N 25730326 (N 25730300 (N 25730034 (N 25729950 (L 0x183806318c8218d018c6410c6320632086318c4194) (N 25729972 (L 0x183046318c8c18a814a5460c529052a306294a2154) (L 0x183046318c8218b018c6410c5320632086298c4194))) (N 25730039 (L 0x183046318c8c18a814a5460c529052a306294a2154) (N 25730079 (L 0x3004c18364a18c812c4a50c6250625286312c212c) (L 0x183046318c8a18c812c4a50c6250625286312c212c)))) (N 25730310 (N 25730303 (L 7) (N 25730304 (L 0x183806318c8c18d018c64450a1600e922850a1c14c) (L 0x183806318c8c18d018c64448c1600e922460a1c14c))) (N 25730322 (L 0x183806318c8c18d018c6490c6320632486318c4194) (N 25730324 (L 7) (L 0x183806318c8c18d018c64450a1600e922850a1c14c))))) (N 25730373 (N 25730346 (N 25730328 (L 0x183806318c8c18d018c6450c5320631286298c418c) (N 25730333 (L 0x183806318c8218d018c6410c662033208633064194) (L 0x243806318c8218d018c6410c662033208633064194))) (N 25730349 (L 0x183806318c8111880a1b250c5320631286298c418c) (N 25730353 (L 0x183806318c8218d018c6410c662033208633064194) (L 0x243806318c8218d018c6410c662033208633064194)))) (N 25730417 (N 25730387 (L 0x183806318c8218d018c6410c662033208633064194) (N 25730412 (L 0x183046318c8c18b014a5460c529052a306294a2154) (L 0x183046318c8218a118c6410c529052a086294a2154))) (N 25730437 (N 25730433 (L 0x243046318c8218a118c6410c529052a086294a2154) (L 0x183046318c8218a118c6410c529052a086294a2154)) (N 25730457 (L 0x243046318c8218a118c6410c529052a086294a2154) (L 0x183046318c8218a118c6410c529052a086294a2154)))))) (N 25731252 (N 25730828 (N 25730786 (N 25730480 (L 0x183046318c8a18c812c4a50c63104692863188a14c) (N 25730520 (L 0x243046318c8a18c812c4a50c63104692863188a14c) (L 0x183046318c8a18c812c4a50c63104692863188a14c))) (N 25730792 (L 0x183806318c8111880a1b245282600c72294121c03c) (N 25730812 (L 0x43806318c8218d018c6490c6320632486318c4194) (L 0x183806318c8218d018c64b18326063158c192c418c)))) (N 25730837 (N 25730830 (L 0x183046318c8c18a814a5460c549032a3062a462154) (N 25730832 (L 0x183046318c8c18a814a5450ca15062528650ac212c) (L 0x43046318c8c18a814a5410c919052a08648ca2154))) (N 25730917 (N 25730876 (L 0x43046318c8c48680ca5410c919052a08648ca2154) (L 0x43046318c8218a118c6410c549032a0862a462154)) (N 25730939 (L 0x43046318c8c18a814a5410d119032a08688c62154) (L 0x43046318c8432300665210c919052a08648ca2154))))) (N 25731359 (N 25731277 (N 25731270 (L 0x243806318c8218d018c6410c6320632086318c4194) (N 25731273 (L 0x2280c14364c18a814a5450ca15062528650ac212c) (L 0x43046318c8c18a814a5410c919052a08648ca2154))) (N 25731296 (L 0x43046318c8c286814a5410c919052a08648ca2154) (N 25731357 (L 0x43046318c8218a118c6410c529052a086294a2154) (L 0x43046318c841a300c65210d119032a08688c62154)))) (N 25731799 (N 25731717 (L 0x43046318c8c286814a5410d119032a08688c62154) (N 25731736 (L 0x43046318c8c18a814a5410c919052a08648ca2154) (L 0x43046318c8218a118c6410c529052a086294a2154))) (N 25732240 (N 25732239 (L 0x43046318c8c18a814a5410d119032a08688c62154) (L 0x183805294a841a280c65260c529052a306294a2154)) (N 25732242 (L 0x183805294a9018a118c6260c529052a306294a2154) (L 0x183805294a8a18c812c4a50c66102652863304a12c))))))))) (N 25798835 (N 25741965 (N 25740098 (N 25739649 (N 25733123 (N 25732681 (N 25732264 (L 0x189803194a8a18c812c4a50c66102652863304a12c) (N 25732284 (L 0x185803294a8a18c812c4a50c66102652863304a12c) (L 0x183805294a8a18c812c4a50c66102652863304a12c))) (N 25732703 (L 0x43085318c8c18a814a5430d119032918688c6214c) (N 25733121 (L 0x43085318c8432280665230c919052918648ca214c) (L 0x43085318c841a280c65230d119032918688c6214c)))) (N 25734027 (N 25733563 (L 0x43085318c8c286814a5430d119032918688c6214c) (N 25734008 (L 0x43085318c8c18a814a5430d119032918688c6214c) (L 0x14340625894a18c812c4a43034601a92181a23414c))) (N 25734048 (L 0x14380625894a18c812c4a50c65102692863284a14c) (N 25739586 (L 0x14340625894a18c812c4a50c65102692863284a14c) (L 0x183806318c8a18b018c6250c5320631286298c418c))))) (N 25740026 (N 25739676 (N 25739670 (L 0x183046318c8c18b014a5460c52a052a306295220d4) (N 25739671 (L 0x183046318c8c18b014a5460c52a052a20688c6414c) (L 0x183046318c8c18b014a5460c52a052a306295220d4))) (N 25739678 (L 0x183046318c8218a814a5410c529052a086294c2134) (N 25739718 (L 0x243046318c8218a814a5410c529052a086294c2134) (L 0x183046318c8218a814a5410c529052a086294c2134)))) (N 25740070 (N 25740047 (L 0x183806318c8c18d018c6409182500c72294121c03c) (N 25740050 (L 0x183806318c8111880a1b209182500c72294121c03c) (L 0x143805318c4a18b018c62b1432a063158a194c418c))) (N 25740090 (N 25740089 (L 0x183806318c8a18b018c6260cc1a063258a194c418c) (L 0x183046318c8c18a814a5460c54a032a3062a462154)) (N 25740096 (L 0x143085318c4c18a814a5450ca15062528650aa214c) (L 0x4304660cc8c18a814a5410c919052a08648cc2134)))))) (N 25741419 (N 25740538 (N 25740135 (N 25740115 (L 0x4304660cc8c48680ca5410c919052a08648cc2134) (N 25740134 (L 0x4304660cc8218a814a5410c549032a0862a542074) (L 0x143085318c4c286814a5461434a032a20c8866414c))) (N 25740510 (L 0x4304660cc8218a814a5410c549032a0862a542074) (N 25740531 (L 0x2c5803298c4a18b018c6250c5320631286298c418c) (L 0x143085318c4c18a814a5450ca15062528650aa214c)))) (N 25740978 (N 25740554 (L 0x4304660cc8c286814a5410c919052a08648cc2134) (N 25740555 (L 0x143085318c4c286814a5461432a052a30a195220d4) (L 0x4304660cc8218b014a5410c529052a086294c2134))) (N 25740994 (L 0x4304660cc8c18a814a5410c919052a08648cc2134) (N 25740997 (L 0x143085318c4c18a814a5460c53204aa306299120d4) (L 0x4304660cc8218a814a5410c529052a086294c2134))))) (N 25741462 (N 25741440 (N 25741437 (L 0x203085318c5018a118c6260c52a052a306295220d4) (N 25741438 (L 0x183405294a8218a814a5410c56023320862b052134) (L 0x183405294a8218a814a5401438903190862b052134))) (N 25741442 (L 0x183405294a8218a814a5410c56023320862b052134) (N 25741458 (L 0x189403194a8218a814a5410c56023320862b052134) (L 0x183405294a8218a814a5400c58903190862b052134)))) (N 25741879 (N 25741482 (L 0x185403294a8218a814a5410c56023320862b052134) (N 25741567 (L 0x183405294a8218a814a5410c56023320862b052134) (L 0x185403294a8218a814a5410c56023320862b052134))) (N 25741921 (N 25741899 (L 0x43405294a8218a814a545183450a0d0862a852154) (L 0x43805294a8218a814a545183450a0d0862a852154)) (N 25741946 (L 0x43405294a8218a814a545183450a0d0862a852154) (L 0x43405294a8a18c8188d2030385019918688d4206c))))))) (N 25751224 (N 25750234 (N 25749350 (N 25742385 (N 25741986 (L 0x43805294a8a18c8188d230c919052918648cc212c) (N 25742361 (L 0x43405294a8a18c8188d230c919052918648cc212c) (L 0x43405294a8218b014a5410c530263208629892154))) (N 25742386 (L 0x43405294a8a18d0188d2024391019918688d4206c) (N 25742826 (L 0x43405294a8a18d0188d230d119032918688d4206c) (L 0x43405294a8a18c8188d230d119032918688d4206c)))) (N 25749791 (N 25749355 (L 0x248182431cc18a82465460c549032a706294c4134) (N 25749770 (L 0x243046318c8219280ca5410c919052a08648ca2154) (L 0x244182431cc19900cc64090a1500d9706318c4194))) (N 25749794 (L 0x248182431cc18a82465460c529052a306294a2154) (N 25749795 (L 0x2c5103298c4a19500ac4a50ca15062528650aa214c) (L 0x243046318c8219300ca5410c919052a08648ca2154))))) (N 25750699 (N 25750678 (N 25750237 (L 0x18304c198c8a19480ac4a50ca15062528650aa214c) (N 25750677 (L 0x18304c198c8219280ca5410c919052a08648ca2154) (L 0x43409194a8219280ca5400c58903190864b032134))) (N 25750680 (L 0x43409194a8219280ca5401438903190864b032134) (N 25750682 (L 0x43409194a8219280ca5460c529052a0864b032134) (L 0x43409194a8219280ca54624319052a0864b032134)))) (N 25750741 (N 25750719 (L 0x43409194a8218a82465401438903190862b112074) (N 25750721 (L 0x43809194a8218a82465400c58903190862b112074) (L 0x43809194a8218a82465410c56023320862b112074))) (N 25750785 (N 25750766 (L 0x43409194a8218a82465410c56023320862b112074) (L 0x43409194a821a280c65450c66102650868d032074)) (N 25750806 (L 0x43809194a8219280ca5450c66102650864b032134) (L 0x43409194a8219280ca5450c66102650864b032134)))))) (N 25760904 (N 25759938 (N 25752085 (N 25751225 (L 0x4380548ca8219280ca5430c91905290864a832154) (N 25751644 (L 0x4380548ca8219280ca5421910e03290864a832154) (L 0x4340548ca821a300c65430d119032908689832154))) (N 25759494 (L 0x4340548ca821a280c65430d119032908689832154) (N 25759497 (L 0x143085318c4a19480ac4a50ca16062528650b220cc) (L 0x43046318c8219280ca5410c91a052a08648d220d4)))) (N 25759961 (N 25759942 (L 0x43409194a8219280ca5400c58903190864b032134) (N 25759959 (L 0x43409194a8219280ca54614329052a0864b032134) (L 0x43409194a8218a814a5410c56023320862b052134))) (N 25760025 (N 25760001 (L 0x43409194a8218a814a5401838503190862b052134) (L 0x43409194a8218a814a5400c68503190862b052134)) (N 25760464 (L 0x43409194a821a280c65450c66202650868d032074) (L 0x43405294a821a280c65430d11a032918688c6214c))))) (N 25769725 (N 25769221 (N 25761345 (L 0x43405294a821a300c65420d13201a908689832154) (N 25769202 (L 0x43405294a821a280c65420d11a032908689832154) (L 0x43409194a8219280ca5460c529052a0864b032134))) (N 25769241 (L 0x43409194a8218a814a5401438903190862b052134) (N 25769286 (L 0x43809194a8218a814a5400c58903190862b052134) (L 0x43409194a821a280c65450c66102650868d032074)))) (N 25780816 (N 25770165 (L 0x43405294a821a280c65430d119032918688c6214c) (N 25780376 (L 0x43405294a821a300c65420d13201a908689832154) (L 0x14380660994218a13066410c549032a0862a542074))) (N 25790035 (N 25789595 (L 0x14380660994218a13066410c529052a086294c2134) (L 0xc40384664619280ca5250c65102692182869414c)) (N 25790055 (L 0xc3809194a4619300ca5250c63104692863188a14c) (L 0xc3409194a4619300ca5250c63104692863188a14c)))))))) (N 25992433 (N 25945224 (N 25936364 (N 25935033 (N 25808115 (N 25798855 (L 0xc341118ca461a280c65223034501a92863284a14c) (N 25798875 (L 0xc381118ca4619280ca5250c6520269214286a414c) (L 0x940390664619280ca5250c6520269212306a414c))) (N 25934593 (L 0xc381118ca4619280ca5250c65102692863284a14c) (N 25934615 (L 0x143085318c4c18a81523460c54a032a3062a464154) (L 0x143085318c4832300665261434a032a30a1a464154)))) (N 25935915 (N 25935035 (L 0x143085318c481a300c65260c52a091a306295240d4) (N 25935475 (L 0x143085318c4c28681523461432a091a30a195240d4) (L 0x143085318c4c18a81523460c532089a306299140d4))) (N 25935916 (L 0x1834052a46881a280c65260c52a091a306295240d4) (N 25936357 (L 0x1834052a469832280741a60c52a091a306295240d4) (L 0x1834052a468c18a81523460c54a032a3062a464154))))) (N 25944715 (N 25936404 (N 25936379 (L 0x4340529898218a814c4c03038501990181c2320cc) (N 25936383 (L 0x1854032a468832280665261434a032a30a1a464154) (L 0x4380529898218a814c4c10c55102aa0862a852154))) (N 25943833 (L 0x4340529898218a814c4c10c55102aa0862a852154) (N 25944273 (L 0x2c5103298c4a19480aa5250ca15052928650aa214c) (L 0x2c5103298c4a19500aa5250ca15052928650aa214c)))) (N 25945177 (N 25945155 (L 0x2c5103298c4a19480aa5250ca15052928650aa214c) (N 25945156 (L 0x14340a154a4a19480aa5240c54a03290062c4c206c) (L 0x14340a154a4a19480aa5241434a032900a1c4c206c))) (N 25945199 (N 25945184 (L 0x14340a154a5c287014a5441434a032900a1c4c206c) (L 0x4340919898218a82541c10c56102a60862b112074)) (N 25945203 (L 0x14380a154a4832280665241910e032930a194a4154) (L 0x4380919898218a82541c10c56102a60862b112074)))))) (N 25954923 (N 25953975 (N 25945663 (N 25945642 (L 0x4340919898218a82541c10c56102a60862b112074) (N 25945643 (L 0x438054a838218a82541c10c55102aa30648ca4154) (L 0x438054a838218a82541c10c55102aa486299120d4))) (N 25946082 (L 0x434054a838218a82541c10c55102aa4864c8320d4) (N 25946103 (L 0x438054a838218b02541c10c53104aa08629892154) (L 0x434054a838218b02541c10c53104aa08629892154)))) (N 25954439 (N 25954416 (L 0x143085318c4a19480aa5250ca16052928650b220cc) (N 25954437 (L 0x14340a154a4a19480aa5240c54a03290062c4620cc) (L 0x14340a154a481a281835240d11a0329306294c4134))) (N 25954882 (N 25954443 (L 0x14340a154a5c193028354418346032900c1c2620cc) (L 0x4340919898218a814c4c10c56202a60862b052134)) (N 25954902 (L 0x4340529898218a814c4c10c55202aa0862a852154) (L 0x4380529898218a814c4c10c55202aa0862a852154))))) (N 25973974 (N 25964143 (N 25963699 (L 0x4340529898218a814c4c10c55202aa0862a852154) (N 25963704 (L 0x14340a154a5832280741a41434a032900a1c4620cc) (L 0x4340919898218a814c4c10c56102a60862b052134))) (N 25964163 (L 0x4340529898218a814c4c10c55102aa0862a852154) (N 25973534 (L 0x4380529898218a814c4c10c55102aa0862a852154) (L 0x4380560a98218a83054c10c55102aa1188863414c)))) (N 25983173 (N 25974414 (L 0x4380560a98218b03054c10c53104aa086298c0594) (N 25982753 (L 0x4380560a98218a83054c10c53104aa086298c0594) (L 0xc40384664619280cc4a30c9190625018287120cc))) (N 25983213 (N 25983193 (L 0x4340550aa8060704233230d1190a0d01818b120cc) (L 0x4380550aa8619300cc4a30c919062518648ca214c)) (N 25983633 (L 0x4340550aa8619300cc4a30c919062518648ca214c) (L 0x4380550aa8619280cc4a30c919062518648ca214c))))))) (N 26168413 (N 26148899 (N 26139682 (N 26139635 (N 25992873 (L 0x43405312a861a300d41a30d11a0a0d01418b220cc) (N 26138753 (L 0x43405312a8048704833230d11a0a0d01218d220cc) (L 0x248182431dc18a814c4c60c529052a306294a2154))) (N 26139637 (L 0x38380529899c18b014c4c00c589060d0062c4c206c) (N 26139644 (L 0x14340a154a4a19480aa52014389060d00a1c4c206c) (L 0x43409194a8219280ca5410c96101a60864b032134)))) (N 26148455 (N 26139683 (L 0x43809194a9218a81523410c561088e0862b112074) (N 26139703 (L 0x43809194a8832280741a10c561088e0862b112074) (L 0x43409194a882a480741a10c561088e0862b112074))) (N 26148896 (L 0x383046318c8c18a814a5460c53104aa30629892154) (N 26148897 (L 0x30341118ca581a280c65200c589060d0062c4620cc) (L 0x14340a154a4a19480aa5200c589060d0062c4620cc))))) (N 26158159 (N 26148923 (N 26148903 (L 0x14340a154a4a19480aa52018385060d00c1c2620cc) (N 26148922 (L 0x43409194a8219280ca5410c96201a60864b032134) (L 0x43409194a8218a814a54014389060d00a1c4620cc))) (N 26148942 (L 0x43409194a8218a814a54018385060d00c1c2620cc) (N 26148963 (L 0x43809194a8218a814a5400c589060d0062c4620cc) (L 0x43409194a8218a814a5400c685060d006342620cc)))) (N 26158203 (N 26158164 (L 0x14340a154a4a19480aa52014389060d00a1c4620cc) (N 26158183 (L 0x43409194a8219280ca5410c96101a60864b032134) (L 0x43409194a8218a814a54014389060d00a1c4620cc))) (N 26167973 (N 26167574 (L 0x43809194a8218a814a5400c589060d0062c4620cc) (L 0x4380960698218a83111c10c561088e1188863414c)) (N 26168393 (L 0x4380562238219283034c10c95101aa018287120cc) (L 0x434056223821a305031c10d13101aa01818b120cc)))))) (N 26362473 (N 26187352 (N 26177672 (N 26168433 (L 0x4380562238219303034c10c991019a18648cc212c) (N 26168853 (L 0x4340562238219303034c10c991019a18648cc212c) (L 0x4380562238219283034c10c95101aa18648cc212c))) (N 26178112 (L 0x1064110e834219302835410c991019a18648ca214c) (N 26186912 (L 0x1054120e834219282835410c95101aa18648ca214c) (L 0x43405312a821a301835410d13201aa00c193220cc)))) (N 26352663 (N 26343402 (L 0x43405312a821a281835410d13201aa00a195220cc) (N 26352639 (L 0x434091a468218a81523410c56202a60862b054134) (L 0x14340a16464a19480b23200c58903190062c4620cc))) (N 26362433 (N 26362054 (L 0x434091a468218a81523410c56102a60862b054134) (L 0x4380960698218a83054c10c56102a6186294c412c)) (N 26362453 (L 0x4340560a9821a285031c30d11903290181c2320cc) (L 0x4380560a98219283034c10c95101aa014287220cc))))) (N 26381832 (N 26371712 (N 26362873 (L 0x4340560a98219283034c10c95101aa012307220cc) (N 26363313 (L 0x4340560a9821a305031c10d13101aa01418b220cc) (L 0x4340560a9821a285031c10d13101aa01218d220cc))) (N 26372132 (L 0x4380550aa8219282835410c95101aa00c8874206c) (N 26372572 (L 0x4340550aa861a300c65210d13101aa00c193420ac) (L 0x4340550aa861a280c65210d13101aa00a195420ac)))) (N 26557353 (N 26556534 (L 0x434053226821a281835410d13201aa10688c6414c) (N 26556933 (L 0x4380960698218a83054c10c56102a6186294c212c) (L 0x4380560a98219283034c10c95101aa18648cc212c))) (N 26566612 (N 26566192 (L 0x4340560a9821a305031c02439201990121c8320cc) (L 0x4380550aa8219282835410c95101aa18648ca214c)) (N 26575872 (L 0x4340550aa861a300c65210d13101aa00a199120cc) (L 0x43405312a821a301835410d13201aa18688c6214c))))))))))
set_option maxRecDepth 200000 in
private def T_B_W1 : WTree := N 5321061 (N 5310768 (N 5309844 (N 5309805 (N 5309383 (L 0x99c87cda781882590e5146cd1e9d90dc13cc6481e7dd18daadbecf528f3a1a972b7909) (N 5309530 (L 0x99c87ce52f68b202f36997fc68c4e1e224bcbe4c2fea2daabc51515afbcdefc292d749) (L 0x99b511bc034b890377984e728408d1a6aa22ab391a50800e5d0223fb5dd53740dcb08a))) (N 5309824 (N 5309821 (L 0x99c87cda77f28b253eb5f657bf67f986135bdeeeffe3d244e3f7cd4e23dbd161c06189) (L 0xbce5ec40b2f1671ec5b71cc0cc8d74c19872703de89c7b93868b2d1495e5601a853dc7)) (N 5309841 (L 0x99c87ce52fda979e623b895c8665a7e4260e4f04e7d6016c19a657683de8cb62d41dc9) (L 0xbce5ec40b2f1671ec5b71cc0cc8d74c1987271469f4b05928f803ea68a40f91865cdc7)))) (N 5309973 (N 5309889 (L 0x99c87ce52fda979e623b895c8665a7e4260e4f04e7d6016c19a657683de8cb62d41dc9) (N 5309908 (L 0x99b3aecb50dbcfe167b9c272cf996f17a4d4b7a6b4daac17a52f3e50aeb9fe7e9e9d33) (L 0x99b3aecb50dbcfe167b9c272cf9974acab40fa25f6399bf5881b47ebd5b7eec4d74ed1))) (N 5310328 (N 5310281 (L 0x99b3aecb50dbcfe167b9c272cf99b4370ddfe56d9561088e2b2000eb013b277fa5b103) (L 0xe5b5990e543cef40612eba2e620b2b4493bc3535807e0b65735639c6eff2e3c3e2b64)) (N 5310412 (L 0x99b3aecb50dbcfe167b9c272cf9974ce5df67ee27decc6b56a49d4ec72ea40b1e0bb81) (L 0x99b3aecb50dbcfe167b9c272cf99750448b286768a3ea4b53a945020a1a12a2d230301))))) (N 5319542 (N 5319082 (N 5310852 (L 0x99b74ebc7641285425437480d0685c27632670cbb01643240888cacee1fdcde0c0bb81) (N 5313522 (L 0x99b74ebc7641285425437480d0685c5d4de2785fbc682123d8d3460310b4b75c030301) (L 0x99b3aecb50dbcfe167b9c272cf99b43a6c8ba5e6d626266e2824a89e4426961759d57b))) (N 5319166 (N 5319102 (L 0xbce5ec40b2f1671ec5b71cc0cc8d74c19872703de89c7b93868b2d1495e5601a853dc7) (L 0xbce5ec40b2f1671ec5b71cc0cc8d74c1987271469f4b05928f803ea68a40f91865cdc7)) (N 5319171 (L 0x6680913ff911bf561241903a76ada41d26584687807e676a0683e4c3b75e231c297995) (L 0x6680913ff911bf561241903a76ad54c7cfa9ed87d5ac060ace7aa1a921a278ac9fd829)))) (N 5319610 (N 5319586 (L 0xe5b5990e543cef40612eba2e620b2b4493bc3535807e0b65735639c6eff2e3c3e2b64) (N 5319591 (L 0xf01945a8c17238801473e92347b2f765b221a755866f3eddcdc2f61ebe7c7f062f0563) (L 0x99b3aecb50dbcfe167b9c272cf9974ce71222273689bd2c014e389017fc7a98d6d44d9))) (N 5320026 (N 5319630 (L 0x99b3aecb50dbcfe167b9c272cf9974b0a349d7268c771a2ad9ed90477f8ea438efbe09) (L 0x66a4d0ab6f0733d179a284c67ec25e45e8669a1376d95487a428d0c8155f4919ebbe09)) (N 5320050 (L 0x6680913ff911bf561241903a76ad947192b58eff91542818ab11191c5b8850be730563) (L 0x6680913ff911bf561241903a76ad54c7cfa9ed87d5ac060ace7aa1a921a278ac9fd829)))))) (N 5515878 (N 5330719 (N 5328850 (N 5321460 (L 0x99b4e41bb2a842b2519253222533c1d0089ad9ceb2e9adefb7d1bacc77243f023014f1) (N 5321880 (L 0x66a4d0ab6f0733d179a284c67ec27e1f5b5264573fd994d1a757a307b21b132b2873f9) (L 0x6680913ff911bf561241903a76ad74db986071c5c155eac9f3606ff6e41c56d2827ce1))) (N 5329290 (N 5329286 (L 0x99b4014726abee7f83f382a19117efc5369a0bdac6a6821ff582a0d310b31a0b60bb81) (L 0xef0a9f564d54b4a806d1a46cea3e4cf9a355c3707f31a906c8458b1df0b708068b749c)) (N 5330280 (L 0x99b74ebc7641285425437480d0685c27632670cbb01643240888cacee1fdcde0c0bb81) (L 0x99b53697887861506dcc1350e6b23cead311167f03d9fd5a233c2e2b3411b4033199f1)))) (N 5339959 (N 5331139 (L 0x99b53697887861506dcc1350e6b23ce9a056dd7058e93caf79a0ecda663b264a690471) (N 5339520 (L 0x99b8840cd80d9b250f1c05302602a97e58f3897c0de5bdd35fecea5723515503572779) (L 0x55888f422b19576b525dad5e1a27668b6bc457d8f3cf68dc7580166e77cd1d56bbd379))) (N 5514088 (N 5340399 (L 0x668483acf4473666ec05027738fad72adcd6d41fe6c0c24dc80a91178a0d767e7e3221) (L 0x107c5cc50d9302ab612848793dfe07d2a3c76b470538805cb30606df7ab84f86572779)) (N 5514528 (L 0x6683deb548a6f92ab3918219b5fe108264e1ddadfff716236c27b79c36f42c038712ad) (L 0xf22b65fee09d072caa90d63fcb6c378cfe2f56faa6f6c10517b4a621c266a5aff1d0d))))) (N 5534397 (N 5524698 (N 5523328 (L 0xd2acd1e729e85d3414df4021203ed1a05e50f5b368886505a818951d8991464e3f7f71) (N 5523768 (L 0xf0195a47b6e4fc2e69d838dab15befda7902abcc6e163e4966ad12b7451169462f0563) (L 0x66803ec42341a0b7f607d00bb52f197aba120207489a6cae1fd84d35bdbf7764f30563))) (N 5533938 (N 5525577 (L 0x66a47e2f993715335d68c497bd4432c1e79b23240a5a82e6e99c95e4341ead891ce0a5) (L 0x1050dd774d1ecba1aa6731e8888f0db4ada44d5babb153ef403784f0939b75016b5af9)) (N 5534377 (L 0x1130a44b8f5add25dd77ba72170b6a3b508dd9eec5906553a6c441e9620dd8d41ceecd) (L 0x668483acf4473666ec05027738fab71c188c1ecf66e70459495ee44c258609ce637f71)))) (N 5728398 (N 5718248 (L 0x66a492ce8eab1cdae47734a36da3820d4c1d694fab175c4265f2246e79168417a37f71) (N 5719177 (L 0x66804004a55be3368543e5ce7b9912bbe3a69cd158601e9c2a3aa74752141e82dc98ce) (L 0x66a47f701b5157c36d4634df6aae6783827e4226db46a38a4ca5efb9b47504c19eb57e))) (N 5728437 (N 5728417 (L 0x6680536318b5a85f7d164017658e78b83ccadefa689fd49ac149725f0f4e29a32d99f1) (L 0x13200912d9d1edd8c0945b96e543aa3090cc8a88f6663f5a518de00993895ebecd741)) (N 5922897 (L 0x2224eb38ec354004b21b9f31b67291c7af85d0e37f2eee2849b3257384d2be949381) (L 0x44bc31b03e184f8f5246eaba9691feb7c27d4f7fefa285f65db378f83c0e16c44014f1))))))
set_option maxRecDepth 200000 in
private def T_B_W2 : WTree := N 9413391 (N 9403182 (N 9393987 (N 9393907 (N 9393525 (N 9393466 (L 0x99c87cda89f8bf2293cbbc52867485b031ea374107cff719fe04333b47f12760c81507) (N 9393485 (L 0x99c87cda78188130da06aece9187a5a82a8899a4593081f98244669491e30f4df9a7af) (L 0x99c87ce52f68b202f36997fc68c44140db9b5d2d8b47eda656593108cd096a9c985167))) (N 9393630 (L 0xbe07e79c629d0afa00bec1210d3520ff8400a666caaabe3fed2e594d7ad5c1c1b85167) (N 9393900 (L 0x99b511ca148c2d4cc6b97262131c4eafe40e1ce26ef7a6f145113881af3f362aab2c42) (L 0xf68ca833be1cf407fa3dfdac49f7a7a785f8d8b62e79b3b3205bca95e9c2ca995a291)))) (N 9393924 (N 9393920 (L 0x99c87cda77f289fd0a6b5e5932520e522a18141171373b63b87d64902684c6188e902f) (N 9393923 (L 0xe58eedd4730e5a2f84cb5c08801b26937024ab3b7006633b53691ce38e8697933fc8b) (L 0xbce5ec40b2f1671ec5b71cc0cc8d149321b884591d82e0772c7ee6a13f09f1a4cb710a))) (N 9393963 (L 0x99c87ce52fda979e623b895c866507409dcfc354a55c8f5a860d23a5bbbd0681888207) (N 9393966 (L 0xbce5ec40b2f1671ec5b71cc0cc8d149321b884591d82e0772c7ee6a13f09f1a4cb710a) (L 0xbe0f277ead67bbdf7bd2253d0ed2efb60c9ae0303004899d25b27a015ce16f94688207))))) (N 9394513 (N 9394074 (N 9394008 (L 0x99b3aecb50dbcfe167b9c272cf9a42f3bbb8e91c3656a24a2a9dff7b1463cf6c2d58b1) (N 9394050 (L 0x99b3aecb50dbcfe167b9c272cf9974acabaa240da37b881a54e7b7aa751472d82c9ae7) (L 0x99d7ee36c6d1445ccf1ab6fed7ae7e26df899729991a646c835d5282cbd7f6acec9ae7))) (N 9394403 (L 0x99b3aecb50dbcfe167b9c272cf99b4370e490f5542a2f4b2f7ec70a9a097ab92fafd19) (N 9394428 (L 0xe5b597e0ac9cb44cbfdd71f33364ca6ceea16f558f4cd12c763a5875a3d1152ebf40b) (L 0x99b3aecb50dbcfe167b9c272cf9974ce5e5fa8ca2b2eb2da371644ab1246c4c5360797)))) (N 9395394 (N 9394953 (L 0x99b3aecb50dbcfe167b9c272cf997504491bb05e378090da0760bfdf40fdae40784f17) (N 9395310 (L 0x99b74ebc7641285425437480d0685c5d4e4ba24769aa0d48a59fb5c1b0113b6f584f17) (L 0x99b3aecb50dbcfe167b9c272cf9974ce5e5fa8ca2b2eb2da371644ab1246c4c5360797))) (N 9397624 (N 9397604 (L 0x99b3aecb50dbcfe167b9c272cf997504491bb05e378090da0760bfdf40fdae40784f17) (L 0x99b3aecb50dbcfe167b9c272cf99b43a6cf4cfce83681292f4f1185ce3831a2aaf2191)) (N 9397644 (L 0x6798e2189a59cca9fe84af200a837739ba0333669f5e5cb2b3bbafc15b22e15feb2191) (L 0x66890672a5a8e30c772d8505cde5b02534f75414ed36e84a5749a66ad06884a44b2191)))))) (N 9403731 (N 9403622 (N 9403268 (N 9403245 (L 0xbce5ec40b2f1671ec5b71cc0cc8d149321b884591d82e0772c7ee6a13f09f1a4cb710a) (N 9403266 (L 0x6680913ff911bf561241903a76ada41d2646bf8b8e48c00e8f80fdbe4d1f5023103a3c) (L 0x6680913ff911bf561241903a76ada41d2646bf8b8e48c00e9bd6453afb818786876a3c))) (N 9403272 (L 0x67906ce5edc2a8f39998ba54b34b6c2e67a402633a2ff51618967b93d0111fc667ef64) (N 9403273 (L 0x6680913ff911bf561241903a76ad54c7d013176f82edf22f9b471167c0fefcbff5243f) (L 0x67906ce5edc2a8f39998ba54b34b1bdc551ef6c135156697f7b91abe4bb9597b95243f)))) (N 9403688 (N 9403685 (L 0xe5b597e0ac9cb44cbfdd71f33364ca6ceea16f558f4cd12c763a5875a3d1152ebf40b) (N 9403686 (L 0xef096a05eb8841d71de79887742bb585604067ef60a2d33b7067b23b48c086a3e439cb) (L 0xe30784e723f6c0bfbbbe5c8f287721c5052050e5802355bc301e53a5df0abef1845179))) (N 9403692 (L 0xef096a02dd7071284efcf6194d0f6bdbc200f5a5310fcf7da4206707189cc159845179) (N 9403711 (L 0x99b3aecb50dbcfe167b9c272cf9974ce718b4c5b15ddbee4e1aff8c01f242da0c290ef) (L 0x99b3aecb50dbcfe167b9c272cf9974b0a3b3010e39b9064fa6ba00061eeb284c450a1f))))) (N 9405542 (N 9404568 (N 9403752 (L 0x66a4d0ab6f0733d179a284c67ec25e45e8cfc3fb241b40ac70f54086b4bbcd2d410a1f) (N 9404151 (L 0x99d7ee36c6d1445ccf1ab6fed7ae7e2ad792742a2f57e2a1d52f9ade75aeac21050a1f) (L 0x6680913ff911bf561241903a76ad54c7d013176f82edf22f9b471167c0fefcbff5243f))) (N 9404592 (L 0x6681c6905ade3226fc1a20e9cc47e18f3f84098a4f4e930d01f2857bca9603e1685179) (N 9405163 (L 0x6681c6905ade3226fc1a20e9cc47a1e57c78681293a670ff255c0e0890b02bcf95243f) (L 0x67906ce5edc2a8f39998ba54b34b1be1f2e7e235f65dedb7f2c0dce9109711cdc16107)))) (N 9405982 (N 9405562 (L 0x69d4639d4d19f0aa0fa80315349bd3935bccacbe7aad107a03f896917a6b74ed77c8f7) (N 9405582 (L 0x99b4e41bb2a842b2519253222533e1a7c3041bf51371c56933fdcee68b58216d21c00f) (L 0x99e455d66e9ddf240dca1e06f1341c23df16f1c4e846d271c869174ccd1f262801c00f))) (N 9412946 (N 9406422 (L 0x67906ce5edc2a8f39998ba54b34b3bf01dd57aff20bf4b571c9ee90c0e3337a177c8f7) (L 0x6681c6905ade3226fc1a20e9cc47c1f9452eec507f5055be4a41dc56532a09f577c8f7)) (N 9412951 (L 0xef097ea4e0fc497ea51dcc670f95610520b3d87e4ecad087c1b7bd2c808e7097d0c323) (L 0x99b4014726abee7f83f382a19117efc5370335c273e86e44c24f1091b00f9e1eb60797))))))) (N 9608310 (N 9432882 (N 9414821 (N 9414362 (N 9413828 (L 0x99b74ebc7641285425437480d0685c27638f9ab35d582f48d5553a8d815a51f4160797) (N 9413832 (L 0x88a453622e9b43945166cc127f7c66655e3b42104ba0b224819414a4bdc00ed8b8d0bb) (L 0x88a453622e9b441b293cb5c325b4e2b2d4cdf700c3e768d27223b5996024e3b20e0797))) (N 9414382 (L 0x99b53697887861506dcc1350e6b23d25c2a216e8293dee49668d3aa060179307911f8f) (N 9414402 (L 0x99b53697887861506dcc1350e6b23cead37a4066b11be97ef0089de9d36e381686e607) (L 0x99df2e19119bf5424a2e1b1ad94c4d028cb0b9b9b19b847445ae5bff9adecddfe6e607)))) (N 9423622 (N 9415241 (L 0x24de825190f1a0547f5531774b937081427f79f855b9e52a61eca433260e42812a5087) (N 9415681 (L 0x99b8840cd80d9b250f1c05302602a97e595cb363bb27a9f82cb95a15c2add916ac738f) (L 0x99b9cdfc2f4e159d800305eb2bfc9559bbeae744de0e97a2599c89b039d13e7cac738f))) (N 9424061 (L 0x55888f422b19576b525dad5e1a27668b6c2d81c0a1115501424c862d1729a16a111f8f) (N 9424941 (L 0x67945f52e8f82004735c2c9175989e3f624bdd59462a22daf1490a2cb424574d737e37) (L 0x99ba5e54e57a4b323168163cfe99ec89b7091df75d539f9ccd3fee83cdf0bad94c738f))))) (N 9599070 (N 9598189 (N 9433321 (L 0x55888f422b19576b525dad5e1a27668b6c2d81c0a1115501424c862d1729a16a111f8f) (N 9433761 (L 0x99b4e41bb2a842b2519253222533e1dd9a947ff83514975e59ae9605ad31a20cd77e37) (L 0x99b8840cd80d9b250f1c05302602a97e595cb363bb27a9f82cb95a15c2add916ac738f))) (N 9598190 (L 0x6683deb548a6f92ab3918219b5fe108264d056b20dc16ec801870e32c3d7ed70892e54) (N 9598629 (L 0x6793ba5b3d57e2c83ae8ac33f29bd893a62d9989b9a8a3cf717085fff0f458ead9607c) (L 0xf22b64d138fccc390940b0dec82e234c472d21390ddad51172e49ab96b78b7236c0e6)))) (N 9600000 (N 9599960 (L 0xf22b64d138fccc389969ecd2ded32852bd10f4c34c413bbd6a2d9cd6de2f6d50e77f6) (N 9599980 (L 0xde38629105ed24209056c0d3e9c24c1fdf8cd1dde7d6ca644e67b773f77d232994cb87) (L 0x6793ba5b3d57e2c83ae8ac33f29b8842ecba0e1834dcee115c2bc594140b37ea58cb87))) (N 9607430 (N 9607429 (L 0x6683deb548a6f92ab3918219b5fdc12e67ae2ec682b579a8ffb9bc3d8950db2eb8cb87) (L 0xf0195a47b6e4fc2e69d838dab15befda796bd5b41b582a6e33798275e46ded59845179)) (N 9607869 (L 0xef097ea1d2e334d6a46145d0b6b8645088e1fa1c18b6cee93d0a839f9f31ab99845179) (L 0x66803ec42341a0b7f607d00bb52f197aba7b2beef5dc58d2eca4bcf45d1bfb78485179)))))) (N 9627759 (N 9609699 (N 9608820 (N 9608780 (L 0x66817414850e1388dfe060bb0ac9669866e07c920694d7a276b9b9952ccd2a87e85179) (N 9608800 (L 0x69d411217749d20bf36e42e6731d8af5aba164af1bda7aa1e865d0f88dbbf714cd6684) (L 0x67901a6a17f28a557d5efa25f1ccf1374251e72746ba0980de433ae5b7344be1dd5b84))) (N 9609239 (L 0x66803ec42341a0b7f607d00bb52f292600f4a44f9ad2d4796363b341b2b71c7f8531dc) (N 9609259 (L 0x4700cd4c6e95d0d2c6b49f54e7f55842607faececb011b8118003ddefcc107759acf0b) (L 0x45f0f1a679e4e7353f5d753aab5790311f226bf71f19e6799b311303d820f37cd6ede3)))) (N 9618519 (N 9618040 (L 0x447457be2353a02581e36d7c567a7b9f00c88e364a86e579250c0baf5e8097ffd4a70f) (N 9618479 (L 0x1130a44ba009ff6a993896066e181b3a4975e1c9b6b9dd9e63eeb800d0815ff509c66f) (L 0x67945f52e8f82004735c2c9175987e309e012808c65064e6729d5d614f9cea9d58cb87))) (N 9627300 (L 0x668483acf4473666ec05027738fab71c18f548b71428f07e162b540ac4e28de1b8cb87) (N 9627739 (L 0x1130a44b8f59992cabe17c07c711da24c55a43fc164d75cabaa703accef8237509c66f) (L 0x6683deb548a6f92ab3918219b5fdc12e67ae2ec682b579a8ffb9bc3d8950db2eb8cb87))))) (N 9812500 (N 9803240 (N 9802349 (L 0x66a47e2f993715335d68c497bd43e34f965daff9462ad98c8ff061337100d1d498cb87) (N 9802790 (L 0x66804004a55be33685440a29c102407e69094f5aaa17dee4f6085ddc1bb71820688175) (L 0x66817555072856076df25e23b3d12dee77955c4a439be2dcac206494befd393ef60d9d))) (N 9803279 (L 0x69d41261f96414496caaba40fb16631b418b466fd21324266645db0460bd2f662ae607) (N 9803299 (L 0x67901baa9a0ccc92f69b718079c61ba03b334bf5260542116fa80ec47ee66f800ab09d) (L 0x66804004a55be2f46924ebfa68693afa818d594a28e5a2ac51bb0e33bda252e4ac9175)))) (N 9821760 (N 9812519 (L 0x67902f090d6691fd046d6a31a22c3fccc23fe833c8093527ea87eb7439650a7222e607) (N 9812559 (L 0x253fbda02cebf098cfbd595fc122174c362db0e7ae388e29a685eb324252710d6a3ef) (L 0x34448e196cebce7e4d816182d6915240a8555f23151ed3a0ca08fcd8bda0b6261c6f))) (N 9821799 (N 9821779 (L 0x66804004a55be2f457ab5d599e7e5091ed2ca7c632190647aa3dd37bd9ccf14e8ae607) (L 0x132007e53231b2e51f43135bb69d4958ebb1c4a9053505215471feb847679029a9fef)) (N 10016259 (L 0x2224d85e723190ca9d071b7ecc0c844d5dd972e46c1b4a9877f5105ec2b5d5425c2f) (L 0x44bc319d639e4be01831d636e3a798aa48a65405900705d312259296e137e946d16107)))))))
set_option maxRecDepth 200000 in
private def T_B_W3 : WTree := N 13488694 (N 13481726 (N 13478068 (N 13478002 (N 13477627 (N 13477568 (L 0x99c87cda89f8bdfa5f80edcb1140d5d880899d1789c2665aa5aeff73ae15fad3f9e3af) (N 13477607 (L 0x99c87cda78188008a5bbe0471c53f5d07927ff7adb22f13a29ef32ccf807e2c12b7657) (L 0x99c87ce52f68b202f369617380a67c9d136d06e5a89deddd8e8e591536922c2ea0c827))) (N 13477754 (N 13477732 (L 0xbe07e79c629d0a52bdaa8bc8e8664254b5d6b89de783227c0d2bd33de68aabbcbcc827) (L 0x99b511bc034b86b30f031e7569dcfb3ed7ac9c79f267155509bb4351e67f37b656cdda)) (N 13478001 (L 0x99b511bc6766544f758843ef742b0302005cced398ac3248117594f9001a3f8fb5c45a) (L 0xf68ca833be1ce184b5935ae94d3dacc7ed53d34bb7043f9e271b8eba4870545048c40)))) (N 13478042 (N 13478021 (N 13478007 (L 0xf68ca833be1ce184b5935ae94d3dacc7ed53d34bb7043f9e271b8eba487054513fe28) (L 0x99c87cda77f288d4d6208fd1bd1e5e7a78b779e7f329aaa4602830c88ca9998bc05ed7)) (N 13478026 (L 0xe58eedd4730e47ac4020b94583612bb3d77fa5d0f890ef265a28e107ed34214c1cb32) (L 0x99c87ce52fda979e623b52d39e47429cd5a16d0cc2b28f91be424bb22545c81390f8c7))) (N 13478046 (N 13478045 (L 0xe58eedd4730e47ac4020b94583612bb3d77fa5d0f890ef265a28e107ed34214c1cb32) (L 0xbce5ec40b2f166774cf754eda8afc5845c8b814a711dbd7f72a345d05c99321cc3710a)) (N 13478065 (L 0x99c87ce52fda979e623b52d39e47429cd5a16d0cc2b28f91be424bb22545c81390f8c7) (L 0xbce5ec40b2f166774cf754eda8afc5845c8b814a711dbd7f72a345d05c99321cc3710a))))) (N 13478177 (N 13478091 (N 13478088 (L 0xbe0f277ead67bb37fd53d7be960bbbeff679c2d60b1a50446e5ddff8df29c26a8cf8c7) (N 13478089 (L 0x99b3aed08dc4dfd4a0be4cceb73174a79934d7d6f147e0cc4e703389b9bfe5d1b70ed7) (L 0x99b3aed09e7402195c7f28630e3e75f2caa78ae5e253659f7a64967ae8af11cb46e297))) (N 13478110 (N 13478093 (L 0x99b3aec2916bffddf4b43341675942bbe1946f43569d0507c4ad5d085cfb8ef0a0f557) (L 0x99b3aed09e7402195c7f28630e3e75f2caa78ae5e253659f7a64967ae8af11cb46e297)) (N 13478152 (L 0x99b3aec2efc20721bfaf9c0965e111ae80f108b80014a772e72fd39463afe78ff0d711) (L 0x99d7ee2e637dff93da03bc7120e5cef4187ae1bb33a1a295b2b617b0f573ac0ff0d711)))) (N 13478970 (N 13478530 (N 13478217 (L 0x99b3aec72191a0ba0c2a6d07e9186e3eed679ecf23424acee6d1555aa0c25ef1a9d50c) (L 0x99d7ee32954d992c267e8d6fa41d2b8484f177d256cf45f1b257997732862371a9d50c)) (N 13478945 (L 0x99b3aec2f1fb832b0cbc702db2f15e04cffc278d49d9b3622c4db750c5e1f8d1ba43c1) (L 0xd395e225b1e26415cab8892c2c26019a0b807dac6ed3d40f2ae630200793be02e5d32))) (N 13479412 (N 13479055 (L 0x99b74eb41727e8d00f5e736b45a50a8bc589f0740234994c0d74be206e0f2611ba43c1) (L 0x99b74eb41ab715abbdd960722758b7e2aa68882fab6fdf97af3e2a810b2c0e7afc8b41)) (N 13479496 (L 0x99b3aec2f1fb832b0cbc702db2f15e04cffc278d49d9b3622c4db750c5e1f8d1ba43c1) (L 0x99b3aec2f58ab006bb375d3494a50b5bb4dabf48f314f9adce1723b162fee13afc8b41)))))) (N 13487795 (N 13487375 (N 13487284 (N 13482166 (L 0x99b3aec721ca9387c7121bd85733a9145bb5884addd5ff33a0edec20aa942d783df984) (N 13482186 (L 0x99b74eb846be065f0ecc70457bcc1ac5e2f567b5db9d30b8c7f85c2a48ef8c31a9d50c) (L 0x99d7ee32954d992c267e8d6fa41d2b8484f177d256cf45f1b257997732862371a9d50c))) (N 13487346 (N 13487304 (L 0xbce5ec40b2f166773b7dc64bcc398e5e3851dcb64eb752ea425df4a5451ee78a63710a) (L 0xbce5ec40b2f166774cf754eda8afc5845c8b814a711dbd7f72a345d05c99321cc3710a)) (N 13487368 (L 0x6680913ff911bd05a9ac3be2171664c133321ede3f5a118bf058f643e27715562567fc) (L 0x6680913ff911bd05a9ac3be2171664c133321ede3f5a118befe4755432267cf6b06ffc)))) (N 13487415 (N 13487394 (N 13487390 (L 0x69d46397dc1f1a024856d16ceecd45de1a5c4ffed0eb390f4255652973ad8f71dd6069) (L 0x67906ce5edc2a6a3310365fc53b42cd2748f61b5eb4146936d1c4fbf8fd76ca2c24524)) (N 13487395 (L 0x66a4d0a63019c3faf7f1f84efee2a34048bebd36c90726805f0868a6a3f8ca31dd6069) (L 0x67906ce0a05f92e0a314caf13e817184a1bebfcb981b86e289f1236057714771dd6069))) (N 13487786 (N 13487744 (L 0x6680913abc5dcb88dd9dd7e743dde5fab134e433957a2b5d9382248a123505b1dd6069) (L 0xe5b597e0ac9ca1c97b32cf3036aacf8d55fc69eb17d75d177cfa1c9a027e9ee79c2b2)) (N 13487788 (L 0xef096a05eb8840aee99cee5b446015d766b61798b92b7bfa20d3ae7d8eab5f3f720872) (L 0xf01945a265a3411624c7e2f141830c87f497af6c96711095d76df299ef918ff1bb296c))))) (N 13488234 (N 13488206 (N 13487834 (N 13487833 (L 0x69d46397de58960b9563a5913bdd923469676ed41ab044fe877348e5d5dfa0b3a6cd19) (L 0x66a4d0a6305b92990e80896d5bfc6a14c835371b18183b39089588a7ede58b55e94649)) (N 13487854 (L 0x99b3aec2f00519b907e84d7c09b17ecc02db04f4645c37a5453abe0bdb575da5e94649) (L 0x99d7ee2e63c1122b223c6de3c4b63c119a64ddf797e932c810c102286d1b2225e94649))) (N 13488228 (N 13488227 (L 0xd395e225b1e26415cab8892c2c26019a0b807dac6ed3d40f2ae630200793be02e5d32) (L 0x6680913ff911bd05a9ac3be2171664c133321ede3f5a118bfcac504cc861b8f84b95fc)) (N 13488230 (L 0x6680913ef03fa5fd738b92d584076c0a20b9d07570d3e6ebfd0605bd27dda509bb296c) (L 0x67906ce4d4416d55390285df7eaaf7941143ac0d73754270f37504936d19e6c9bb296c)))) (N 13488273 (N 13488253 (N 13488235 (L 0x6680913abe9747922aaaac0b90ee325100400308df3f374cd8a00846746716f3a6cd19) (L 0x67906ce0a2990ee9f0219f158b91bddaf0c9dea0e1e092d1cf0f071cb9a358b3a6cd19)) (N 13488254 (L 0x6680913abc5dcb88dd9dd7e743dde5fab134e433957a2b5d9382248a123505b1dd6069) (L 0x67906ce0a05f92e0a314caf13e817184a1bebfcb981b86e289f1236057714771dd6069))) (N 13488670 (N 13488294 (L 0x99b74eb414efb0bff3fbbf9b3f4b647e78f253f6cda608d67cd4a4da3997c9c1dd6069) (L 0x6680913abc5dcb88dd9dd7e743dde5fab134e433957a2b5d9382248a123505b1dd6069)) (N 13488675 (L 0x6681c68f51f91d34746c3e94b4edfae1c7e9136d039cde39f2bdb2ad0a975ec9bb296c) (L 0x6681c68b2050bec92b8b57cac1d4c128a76f460072082e9ace57b5365720d0b3a6cd19))))))) (N 13684082 (N 13507190 (N 13490544 (N 13489664 (N 13488714 (L 0x6681c68b1e1742bfde7e83a674c474d25864272b284322ab8939d179f4eebf71dd6069) (N 13489265 (L 0x99b3aec2efc34b1af159bc5dac97b7f783648b10154b22ec9bad9e0a916a9c81dd6069) (L 0x69d46397dc7e0403d52e4a1da64ffd41d2337fcd07e165b7232fb5c8d9609252299d31))) (N 13490104 (N 13490084 (L 0x69d46399f69f083b7f65eb007427b27bac8d38790041762a0322980ea01b2decf6efd1) (L 0x99b8840694c11edc360d5442c63e9949a859a78ccd7de3dec4937a4b25f6fd03b0f8b9)) (N 13490124 (L 0x67906ce2badf8119da23e484c3dbde2233efa845c771c3fd4abe564583dee5ecf6efd1) (L 0x6680913cd6ddb9c214acf17ac93852984365ccadc4d06878544f576f3ea2a42cf6efd1)))) (N 13498484 (N 13497493 (N 13497488 (L 0x88c71abed23f522e46e12c09202fff6c73b8cdd08c20098dcc30505de9c4f7ccf6efd1) (L 0xef0a9f564d54b37fd286e81317be166a67f08339e266a0ff9279610b0a5ff2a04e149a)) (N 13497934 (L 0x99b74eb41727e8d00f5e736b45a50a8bc589f0740234994c0d74be206e0f2611ba43c1) (L 0x88a4535adbc20ca4901dab5321fb186bc148e61ccbdac316541432f4d1aa2bd1ba43c1))) (N 13499803 (N 13499363 (L 0x99b5368f2a062e49f39fbdafd21ca8ea968374d943cdc8c341c3ab91b23e47bdab2231) (L 0x99b8840479a443eef09691dd006ba14ee6359c6857c3d7d096d83627d319b95a04e2b1)) (N 13506753 (L 0x99b9cdf3d07f8087dc537841ed51965ab7654dd18494f01d06076224cdbb20dee28cb1) (L 0xe1e4543096e9fc0e44ae2192fa457704ca8fdd9f61c12db914267479d5a4fec96c6921))))) (N 13517004 (N 13507744 (N 13507194 (L 0xef096a05eb8840aee9d8941924ef28fa59647638a31b3f94a6afe45153e8cf62720872) (N 13507724 (L 0x99b3aec2f200930fd364f17ecdcbf728d9ca30ed9eb3a148fe44e1297ccccc996c6921) (L 0x55888f3dff9ff9d4a5ffe64ea578e1f7ad5c059a73e8e600e404c683f0fce607d55bb9))) (N 13508603 (N 13508183 (L 0x55888f3dfbbc02c0f7fe833941f7af85244250d13d6b4edb054f5d355c02a24dab2231) (L 0x67945f4d9e0124ea8c7a1e7d5a691b96dc040a0298c863b9d399e364620d170ee28cb1)) (N 13509043 (L 0x107c5ca38c821ae2e8e0b70e31895ef587b5e1152b53496522c6eb9a80a5588990afb9) (L 0x99ba5e4c89f9145a25a4e47c4488d40d9e1d1b51c8cd7df51c1affeb0f18a28190afb9)))) (N 13682312 (N 13517863 (N 13517443 (L 0x55888f3dfbbc02c0f7fe833941f7af85244250d13d6b4edb054f5d355c02a24dab2231) (L 0x99b4e4135426dffd836c798dc00e628753c73d7c51ca1379963e91ccbc3f4f9ee28cb1)) (N 13682311 (L 0x99b884047ca97fb079a1bb01c65a818fbfe5b4a2f8cc8b4a5f126e36f7b796c190afb9) (L 0xf34d602ce8a850103f8e83b33e8e6a03cdd95b1a169a03ddba890df57eaec797e51ce))) (N 13682732 (N 13682731 (L 0x6793ba5b3d57e077d25357db93049937b318f8dc6ab9f54cdf10488edc9b1ff5f8b73c) (L 0xf22b64d138fcb9c39a26f8ea53b533f56eaef10a33baadb6e2f1c68e998c62915953d)) (N 13683172 (L 0xf22b64d138fcb9b5c4960e1bcb74286cae881bce966560fc79a45eddca2640dc48f8d) (L 0x6b5f8d3290338f5d0f0a98aca324f75db2c392125bc122cdca5c783a232337c398915)))))) (N 13703061 (N 13693801 (N 13691972 (N 13684522 (L 0xde11b87a5596ee2d635d44a4d5528cc4d020632f33afa7296c4dc82c9b39b3336107b1) (N 13691971 (L 0xde106e8afe31c07a52309a5dcca7caa2f3c23244feabfc0b238f67de281940accce339) (L 0x66803ec31a7497441dfa53f7dd638a370535be99d237e93d995d935b0d89fc09bb296c))) (N 13692902 (N 13692412 (L 0x67901a68fe765e9be3714701d80715c0f5bf9a31d4d944c28fcc923152c63dc9bb296c) (L 0x668174137c2e0e7b1edaffb70e4a190eac6501916500e08b8f15404af043b5c9bb296c)) (N 13693781 (L 0x69d411217749cfbb8ad8ee8e13864b99b88cc401ccebcc1f4b1e782dc39bc1dc7cd484) (L 0x67901a64caa63bc804d150af75daa7afa88bcec1227a49dc0529c374bd5383accce339)))) (N 13702162 (N 13701672 (N 13701231 (L 0x66803ebee6a474703f5a5da57b371c25b801f3291fd8ee570ebac49e781741eccce339) (L 0x668053620fec6ad73a07250061e71bcfd5e4cc710eb8d690043ed9cc4b09ba116d4ecc)) (N 13702142 (L 0x668174137c331e5fe58381082924b232b6330af1b9dace72610c6a23a72e89916d4ecc) (L 0x1130a44bc3a1bdacd23ed412962a2357b536690e54437c01692546ba767cc5b309c66f))) (N 13702601 (N 13702182 (L 0x1130a44ba009fd1a30a3660953ec44d277115a067ff2bbb142da006115ca22b309c66f) (L 0x1130a44b8f5adad574e28a74fcdf448401effafad46ce18bb0e6b7673076664b09c66f)) (N 13702621 (L 0x67945f4d9ba1b1ad6d7d8078c3f152b2436fa4dad2a0df8767be45cea3f9d1736107b1) (L 0x668483a7b79fea55a8068d6ec94dc72852e5c942cfff8402714f46f85ebd8fb36107b1))))) (N 13896661 (N 13895711 (N 13711861 (N 13711422 (L 0x6680535ddc1c48035b672eadffbaadbe88b101005c59dba9799c0b0fb596fff47f0899) (L 0x1130a44b919312e56d6602eb4109e1a546d80d295ccb5fe29bf70072aa4c106309c66f)) (N 13712301 (L 0x66a47e2a5a995fb014962cdda4571440bdd9b5a80df99dde945d9f8113acd4f36107b1) (L 0x7d6bedf097f53c6e7a8ff320ca6934dc6b300e019c196e4ada5d247a390ebd4cce339))) (N 13896602 (N 13896152 (L 0x6680536318b5a60f1480ebbf05f78887d7348a7148c1a0dc1299098953c09b189e6574) (L 0x6681758d96965b4c16bc5aff804ad892495c5781c4af6a2225d7377b8d4964f00f527b)) (N 13896641 (L 0x69d425bafe852c35f3fdf8fbffccdcc81624d7901713eba6c44cfd9503b5192dab2231) (L 0x47002851758baba76d1f99228dcee0358ed857b93abd06c3826f7eb06af0b8fa299d31)))) (N 14091141 (N 14091082 (N 13905901 (L 0x45f04cab9189e44fa7a8a618932b54ab9e4e7c21381bab3e8c007fda25b4773a299d31) (L 0x66a47fa36c35d1cfa30880f84e28f846f346800d4d5afa018bb8b6a5afd07df2299d31)) (N 14091101 (L 0x67903197a173fd8a19687c773cb6277d366367ebbb3919677f05ff5ef84b6e75ab2231) (L 0x253fbda02cebde158b12b69cc4681c6c9d88ab7d36c31a14ad45af56a0fffac647291))) (N 14100361 (N 14100342 (L 0x34448e196ceaa64a02d735530af1a4471e05087b9dc7925136053f1ea87951b3eb11) (L 0x66803ebee9511a0e33e0afbeeb34846fe61c674df3fbde897c8fa05d1ba7a52dab2231)) (N 14100381 (L 0x132007e53231a061da987098b9e34e79530cbf3e8dbf910c5b31c2dca61519e286e91) (L 0x2224d85e72306896525cef4f006cd653d3891c3cf4c40948e3f152a4ad8e70d02ad1)))))))
set_option maxRecDepth 200000 in
private def T_B_W4 : WTree := N 17581148 (N 17563047 (N 17562192 (N 17561835 (N 17561706 (N 17561686 (N 17561685 (L 0xf6b34fe4a86aeac1375825e39cae84b15515f5f9071c3acd887aa0563b6f6fba9a67a) (L 0xbe07e873fc164a017697fdb8b553f4df8d84d086d5183b069a0bb4e8d5024b1762e829)) (N 17561690 (L 0xbe07e873d855d50f3ccd72a819fdba24890fb6b67811b8a5905683f22729242962e829) (L 0xe5b595855d5c50e8c1e5843fd2d22e9be46e30ffa070d7335bd64de603224bcb2e829))) (N 17561832 (N 17561710 (L 0xbe07e873fae53545b2535bc065f7996c3c026e4f244586df58c378d6fb7c4feb62e829) (L 0xf6b34fe4a86aeac1375825e39cae9fe4352c261ac2e81db922f6e34eaec817852e829)) (N 17561833 (L 0xef67a85e02df374a4d86f66a1ca9533ad119b9673495b7794b2bc09d10a89b9290b0a2) (L 0xa2f564fc5b1b31a797cd52f82615579e4ac52f67372217fb6768144be917f0a3eb0a2)))) (N 17562122 (N 17561857 (N 17561837 (L 0xbbe83127e0a70ff834a716c736f1a5400621772afd031bb656a3fd6fa32ac0176fada0) (L 0xbbe83127cec6d8f7b4a1993a9088497e3f7db5e7a0aa8d6983687863e45108836fada0)) (N 17562102 (L 0xbbe83128210168a26161b130a5e96c5bc07497a0a51fb636b8a28254554803996fada0) (L 0xf68ca5d86edc90a3fc460ff8e964e0d7d69931dee7d5ccdc65a964c42624f1db66539))) (N 17562129 (N 17562123 (L 0xe58eeb7923cdf6cb86d36e551f885fc3c0c5046429627c6498b6b711cae8bf47b9e52) (L 0xbce5ed1846b23bafba20f31fa939e1789359e74f4a794bd75ee5648d9d170bfc581afe)) (N 17562144 (L 0xf22b6275e9bc5b544b3994629a0d70e59ce3220c1f79bb7314a6d73414a0d43c318c9) (N 17562151 (L 0xbce5ed1847cef9b44f2dce8ff34bd06cbd4b0fc7891bd1d9e017bec0681ca114581afe) (L 0xf34d5dd19967ff2f864138c2dab5bcb73bdebaebcc709e048853adf6cabcf2e2318c9)))))) (N 17562588 (N 17562563 (N 17562255 (N 17562210 (L 0x99b3ae51728ff0b3d1f54822845e61a27b412640a74da9c2f62e059d4340af6bc1d151) (L 0x99b3ae51d0e5f7f79cf1425798919934022243f8e39d90ee75cf03ca8e2497f60af713)) (N 17562339 (L 0x99d7edbd44a1f069b74562bf5396567999ac1cfc172a8c11415547e71fe85c760af713) (L 0x99b3ae51d0e5f7f79cf1425798919934022243f8e39d90ee75cf03ca8e2497f60af713))) (N 17562584 (N 17562568 (L 0xe5b595855d5c50e8c1e5843fd2d2039d3f41c87e48a8ea55bb87f2a3e0333ce3b4692) (L 0xbe07e873d855d50f3ccd72a819fe98460c94693b04de16e5623c11bbd7f14cfdebca88)) (N 17562587 (L 0xe5b595855d5c50e8c1e5843fd2d2039d3f41c87e48a8ea55bb87f2a3e0333ce3b4692) (L 0xbce5ed184b2533c20e5460e0d1815c30d050873265ad2f87d3212550bb3decf14740d8)))) (N 17562652 (N 17562610 (N 17562607 (L 0xbe07e873fae53545b2535bc065f8778dbf8720d3b111e51f2aa906a0ac4478bfebca88) (L 0xbce5ed184b2533c20e5460e0d1815c30d050873265ad2f87d3212550bb3decf14740d8)) (N 17562630 (L 0xbe07e873fae53545b2535bc065f8778dbf8720d3b111e51f2aa906a0ac4478bfebca88) (L 0x99b3ae51d31f7400e9fe167be5a1e58a512d62ce2d629cddbaece786f056a937d463c3))) (N 17562719 (N 17562694 (L 0x99b3ae51d11eeac557d8f12806acd40970702d749e3145532feb9a9097f6667c9f1b8b) (L 0x99d7edbd44dae337722d118fc1b1914f07fa0677d1be4075fb71dead29ba2afc9f1b8b)) (N 17562738 (L 0x99b3ae51d6aea0dc98790382c75592e1360bfa89d69de3295cb653e78d7391a116ab43) (N 17562759 (L 0x99b3ae51d31f7400e9fe167be5a1e58a512d62ce2d629cddbaece786f056a937d463c3) (L 0x99d7edbd46db6c73045236e3a0a6a2cfe8b73bd160ef980086732ba3821a6db7d463c3))))))) (N 17571910 (N 17563599 (N 17563134 (N 17563071 (N 17563050 (L 0xbce5ed184a0875bd79478570876fae55112d60b80660dddee27c7325fe27cb44581afe) (L 0xbe07e873f9c877411d4680501be5aa78121145d6e5a300dcd7911ea43076bad362e829)) (N 17563092 (L 0x99b74e42f84bd9a5eca019b97855921146bb2bb4e5bd82c79c13ee569883d677d463c3) (L 0x99b74e42f6125d9c9f9345952b4545baf7b00cdf9bf876d856f60a9a3651c5360af713))) (N 17563515 (N 17563158 (L 0x99d7edbd44a1f069b74562bf5396567999ac1cfc172a8c11415547e71fe85c760af713) (L 0x99b74e42fbdb06819b1b06c05a093f682b99c3708ef8c9133ddd5ab735a0bee116ab43)) (N 17563534 (L 0x99b3ae51d31f7400e9fe167be5a1e58a512d62ce2d629cddbaece786f056a937d463c3) (L 0x99b3ae51d0e5f7f79cf1425798919934022243f8e39d90ee75cf03ca8e2497f60af713)))) (N 17571468 (N 17566309 (N 17565869 (L 0x99b3ae51d6aea0dc98790382c75592e1360bfa89d69de3295cb653e78d7391a116ab43) (L 0x99b3ae51d11eeac557d8f12806acd40970702d749e3145532feb9a9097f6667c9f1b8b)) (N 17566749 (L 0x99b74e42f6125d9c9f9345952b4545baf7b00cdf9bf876d856f60a9a3651c5360af713) (L 0x99b3ae51d0e5f7f79cf1425798919934022243f8e39d90ee75cf03ca8e2497f60af713))) (N 17571826 (N 17571469 (L 0x6680910769a3b51c5b64b856a78462f7d3c29ba8ec1403aa959dab9faf6c190e0ba532) (L 0x6680910769a3b5143be36b98cb7639912a9c6b2a3239240eadac356e670c5f4accc2c1)) (N 17571846 (L 0xbce5ed183a76117d5293854c7a745ae59eddd42374a1aab4a72cc25f8c4ec0f7b76d18) (N 17571888 (L 0xbce5ed184b2533c20e5460e0d1815c30d050873265ad2f87d3212550bb3decf14740d8) (L 0xbd41a968850816e860f8cabbd87849e3d343fba0b25e654c840aa9eff60914a6ffebbc)))))) (N 17572352 (N 17571937 (N 17571932 (N 17571917 (L 0xf01945862b4525367cdac213a297cbfab64dfea67531ba1c1a4cbdefb7ef58526bab9a) (L 0x69d4635f4cf2e10b4d8647e007f3e7569d25844633b77657d4d4ac8ac4eddb4403664b)) (N 17571936 (L 0xef0969e036943ba22c9dcec3e0b1e121af6536862925cb94e3fa7bc49127ad6c04fc72) (L 0x66a4d06da0ed8b03fd216ec2180944b8cb87f17e2bd363c8f187b007f539160403664b))) (N 17572308 (N 17571957 (L 0x99b3ae51d1290a8ee529f3ca3c620651840c403547e52120d3d9ee4205cc0e0c03664b) (L 0x99d7edbd44e50300ff7e1431f766c3971b9619387b721c439f60325e978fd28c03664b)) (N 17572329 (L 0xbce5ed184a0875bd79478570876fae55112d60b80660dddee27c7325fe27cb44581afe) (N 17572350 (L 0x6680910660d1a0b8cac1cc829faa687149a649cb4cb89bad9162acf7e57c085effebbc) (L 0x6680910769a3b51c5b64b856a78462f7d3c29c12cec0345dd7c6d5be1714d1999b83a2))))) (N 17572797 (N 17572357 (N 17572356 (L 0x67906cad5e549eb8dc9c87050f6312749cd9faa8bbc7b114e2d5c9834693c2866f1d62) (L 0x668091022cefc3f3cc3ebd3bffeac09eb4879e96a93553ed7c744bea1988905ff7806b)) (N 17572792 (L 0x67906ca810f18b4b91b5b045fa8e4c28a5117a2eabd6af7272e34ac05ec4d21ff7806b) (L 0x6681c657cb7027e52491bf92be4527013935c8eb007dd43763aee22d0e996c6013742a))) (N 17574247 (N 17573807 (L 0x6681c6528ea93b2acd1f68fb30d14f765bb6e18e3bfe4b3b722bf8d9fc424a1ff7806b) (L 0x69d4635f4cfbbcdba92d2a2df6f27355ae4e14aec834d6abc44535c60508cde17b27b3)) (N 17574687 (L 0x67906ca8110342ec490374e1d88b6426c7629affd4d1701a51c45d36defab75ae7033b) (N 17581106 (L 0x99b9cd82af0b0b52dfb0d1bb1b6f1a2631b43a6ee762a1016eae5dff304abd22e7033b) (L 0xdc6bbb9589a9aae3110d405dc0a126dd5c48ac37c53d80e7de44230bc2ce100895152)))))))) (N 17776093 (N 17583446 (N 17581596 (N 17581216 (N 17581157 (N 17581150 (L 0xef097e7f2c084348653e4d8bd98c349825bdde10da60921a560c96cf6454930bf185ca) (L 0xbd41a968850816e860f8cabbd87849e3d343fba0b25e654c840aa9eff60914a6ffebbc)) (N 17581195 (L 0x99b400cda8ea82ba3f8f55598c45c75d6cb174a9cbfe9a8c1e9559e90aaa5237d463c3) (L 0x99b400da51131e034c3a63ec1a39ed736ec6fd84577ea4822acf1f179806e7389c2ca9))) (N 17581589 (N 17581568 (L 0x99d84046c8e74b464715872f61f7160c0289120a9908694b76417b409dd82bf2be6421) (L 0xdda10bf7561c7bcce99defb35aee45a9502ecd08bf70f070f4cdff9c6d21fce415c92)) (N 17581590 (L 0xef0a9f309860ae71c6f21364118089ab6684d9231573b9d376623e6ba83b3c78e1089a) (L 0xbd41a968850816e860f8cabbd87849e3d343fba0b25e654c840aa9eff60914a6ffebbc)))) (N 17582037 (N 17581656 (N 17581615 (L 0x99b74e42f84bd9a5eca019b97855921146bb2bb4e5bd82c79c13ee569883d677d463c3) (L 0x99b74e42f6125d9c9f9345952b4545baf7b00cdf9bf876d856f60a9a3651c5360af713)) (N 17582032 (L 0x99d840391a6cff230cd6a19cfa3a384cb5302ed7b5c689bfa4fdba493a3c05760af713) (L 0x88a4535f0d6bb159733e2b2500ca47f38f442e597ebce2051ba799464d58ac76ffebbc))) (N 17582076 (N 17582056 (L 0x88a4535adbc20ca4901dcfae6764462e46bd1fa20fc82aba9759517eb5dc90c7d463c3) (L 0x88a4535ad988909b4310fb8a1a53f9d7f7b200ccc6031ecb523b6dc253aa7f860af713)) (N 17582627 (L 0x99b400cda6b106b0f28281353f357b071da655d482398e9cd977762ca87840f60af713) (N 17583026 (L 0x99b5361e08d387b30d8ba8475d53f38a9048db5af5ac8e6053f7c76d5ebaa525bb7e9b) (L 0x99b5361e0b15df8cb63f5eb99962cbdff07c8a98d3eefaa3888634650107a904fcacb3)))))) (N 17592286 (N 17590875 (N 17583486 (N 17583466 (L 0x99b883935dcd708656e3614ff90b09154116efe3dc5574c5edb19e6d222c4727aacfbb) (L 0x99b883935ac834c4cdd8382b331c28d46766d7a93b4cc14c2577665dfd8e69c01f02b3)) (N 17583906 (L 0x99df2d9f91f71ba4e9edb0114fee03c94d4f369b946bab0adc6d045a54c5a1c01f02b3) (L 0x99b9cd82b1a3715db9951e9020021de038968912681dd99894a6925af82fd144fcacb3))) (N 17591316 (N 17591292 (L 0x8f9ef6554169dcb8d469a3c4b05883293430196d8bc56a4efe066cb6e562bf5bd1c73) (L 0xbd41fbe45ad835867d328aea99f6c4daf89616dca5d450e1b9aa462ac747916eb2111c)) (N 17591887 (L 0x99b3ae51d0eb07dc6399c3a8b36c32580bf04d5938777ed547c62da3450f6bbdbd1c73) (N 17592266 (L 0x99b4e3a232ff9d295c53871bc7b185b8639c3916c293305e00decbd0044c098843bd33) (L 0x99b4e3a450ae8a43835bd055eb1f4f6f3628ad05e16b860e5030e09ee75872552799fb))))) (N 17601147 (N 17592706 (N 17592306 (L 0x67945f150e931d557b1b03d21675f63adf56c465ac838c49bc8c0ac46960a1bcfcacb3) (L 0x6684836f2a9155fdb5a410c81bd26ab0eecce8cda9e230c4c61d0bee24245ffcfcacb3)) (N 17593146 (L 0x100460e89e51592518b101bf85a0998240aecbccf33174550e59af0d61ff167e7aacfbb) (L 0x99ba5ddb6b1d053002e68aca77395b931f4e5692ac566770aaba3021398d52e7aacfbb))) (N 17601966 (N 17601546 (L 0x99b4e3a232ff9d295c53871bc7b185b8639c3916c293305e00decbd0044c098843bd33) (L 0x99b4e3a2354ad0d360ae1fdbf2beea0cd4f878bd3552fcf524ddc202e6b40004fcacb3)) (N 17775673 (L 0x99b883935dcd708656e3614ff90b09154116efe3dc5574c5edb19e6d222c4727aacfbb) (N 17775674 (L 0x66a47df709c90af834640b0b0b8e30113c36b85425a9fa84c8be93fbb513ae8b7872ce) (L 0x4700cd26b9a1ca9c86d52a6b1ea8f2b5fb6ba5f9f32afdbc99935e42c0d287cf89204a))))))) (N 17972383 (N 17786684 (N 17777884 (N 17776534 (N 17776094 (L 0x66803e8b93d39671be16d4bf3d02e9cb75efb294c1815545336e265fa111f32570c0e6) (L 0x67901a318884800f5811ca2fa656acc88dbcf53a57cb8c929850868f6e9d2bc4b6f174)) (N 17777444 (L 0x668173dbf5a00a08aaeaaf2b4d5926c14f60bfc1a9e7fb8aab87d3b84bfd8870491f9a) (L 0x69d410e8e7dbc854a3aed765633fcd56451c4a8f0c720e695b7aa6bac2977f2f09dba9))) (N 17785353 (N 17777904 (L 0x67901a2c3b383432f372360431e78253abde89243635726bee1bead4c4a70e5ae7033b) (L 0x66803e8657366cdb2dfb42fa3743f6c9bb54ad8c339416e6f7acebfe7f6acc9ae7033b)) (N 17785794 (L 0x6680532a89479e25c6750df176f499e16a669d8c642fb75b53f1a83cc51d37b820f7f4) (L 0x668173dbf5a0094f2828d3c9aee8eef4ab3a60e13ef8369054b3be51498eac56591b06)))) (N 17970553 (N 17786724 (N 17786704 (L 0x69d425826ca371d0a9003b07b9f789f759ab074a113fd868f986dffc714a0f217b27b3) (L 0x67945f150c33aa185c1e65cd7ffe2d5646c25f3de65c081750b06d2eab4d5c217b27b3)) (N 17795964 (L 0x6684836f2831e2c096a772c3855aa1cc563883a5e3baac925a416e5866111a617b27b3) (L 0x66a47df1cb2b581b033712326063eee4c12c700b21b4c66e7d4fc6e11b005fa17b27b3))) (N 17970994 (N 17970554 (L 0x55a578ece782dcc0c4a01d7ea5a589bac44da8c2ac03c381107796efdf959bbdc6dc86) (L 0x55a578ecf831ff068680547ed171a29db1b4dc8d623033b4e3236b8b8be721f4c6dc86)) (N 17971484 (L 0x55a578ece795d85aad98026eb80bb513625f2f3f9734e2b90bb6ee5a60eb4dd4c6dc86) (N 17972363 (L 0x69d41261f96411d7031f13489c58d41a93c496d862c1a744240351b422a61e4831e475) (L 0x112bb904eca1ffb54935f62c427fe229731af59272e75e0aa390c505003f17232df405)))))) (N 17990004 (N 17980744 (N 17980254 (N 17979813 (L 0x112bb904dbf2dd708d751a97eb72e1dafdf99686c76183e5119d7c0b1aeb5abb2df405) (L 0x6680532a89479ecda970d3afde6eb65ad0153c1be9023ce795bd56ef61fe29f4fbc264)) (N 17980724 (L 0x6681755507285353ef91311d3404bf69b50bbc99b2b4348b228947ae635ad29b461cb5) (L 0x69d425826cb7b163c3a2404c2561ee8780e32ccb64a790044163875f4cf55e4043bd33))) (N 17981183 (N 17980764 (L 0x67902ecb30f82a421e6039d075161a2e08459c982bd7ddd788ff459630b9164043bd33) (L 0x668053254cf662ea58e946c67a728ea417bbc10029368252929046bfeb7cd48043bd33)) (N 17981203 (L 0x112f58f412391b405157c58c3f30c3529232539a11ec858e5996dcab6e8ba4a6c2187d) (N 17981643 (L 0x112f58f40189f8fb9596e9f7e823c3041d10f48e6666ab68c7a393b18937e83ec2187d) (L 0x4473b2a0c2bf5cb309907047674dc1bd084b581ea9aa7ecb47a6067a02d11ad4737681))))) (N 18175643 (N 17990883 (N 17990443 (L 0x66a47f6adcc7ca3a91a9664d0a35d2eaf6993a706116229174aade05b72408a043bd33) (L 0x112f58f60358bf1ebdaf8ad67195442213ba91c1ab0e429e956eef2f6d8dfc79c2187d)) (N 18175204 (L 0x112bb902c3f83a8ba828fd2e48358153a1227d4bf789c1b089d55edd014822082df405) (L 0x679031979f148a4cfa6c02cdeba78c5b23433c4938fefcd9566f80531e6a8dd043bd33))) (N 18184464 (N 18175683 (L 0x469369e9654f7daff7ec82533081e4d8250b369cc5cf9b5689b884bb2aed45217b27b3) (L 0x4473b29d9d4bef006cfe9c3f3b3acdc443f77f6cc08ce44c9cda870ea074c1a17b27b3)) (N 18184903 (L 0x66803e8657839f3c0384f70f10c9962f50dabc89418f82e6f9a62a2764e7ea4043bd33) (N 18184923 (L 0x45716e8dc76fba1f254b7f15585bfaab68bc6e832967c2402d8663d69ccf21217b27b3) (L 0x446192e7e36df2c75fd48c0b5db86f21783292eb26c666bb371765005792df617b27b3))))))))
set_option maxRecDepth 200000 in
private def T_B_W5 : WTree := N 21677710 (N 21655949 (N 21646838 (N 21646248 (N 21646209 (N 21645787 (N 21645768 (L 0x99c87d5414c8c68954444c98933cc5e0111b05552059996d588aa8d9c584d08518f242) (L 0x99c87d5414c8c6883b6bd85be626e265903dd9ea1cfc2f604c6149423db9ef3ff88542)) (N 21646203 (L 0x99c87d5414c8c7309757d412296ed1631bd556c217b4fc7483b1e0053953356ae53d41) (N 21646206 (L 0xf68cacea5c9df259c4276210c23c6d855988942900048d44589f2e0d9aad009678c8b) (L 0x99c87d5414c8c68951efd32dcda60682964b52f2b16d3a7db28d8089ee90dc4de8584a)))) (N 21646227 (N 21646223 (L 0x99c87d5414c8c68839175ef120902308156e2787ae0fd070a66420f266c5fb048d6783) (N 21646225 (L 0xe58ef28b118f58814eb48b3a3461dc91f031969b0717d2ac4a5034dd543d1a89799e2) (L 0xbce5ed056c384019ee160691d1e8e9d679568f2096c2ca77e2a6dd47deddb88d2f710a))) (N 21646232 (L 0x99c87d5414c8c7309e5540527a330f800a7ec37682d4bb102f8663c55a6aecf9d56de1) (N 21646245 (L 0x99c87d5414c8c687f5859dd8be7bf68715db358b705b06faca8f4d2e390b84f5f56de1) (L 0xbce5ed056d54fe1e8322e2021bfad8caa347b798d565507a63d9377aa9e34da52f710a))))) (N 21646377 (N 21646272 (N 21646252 (L 0x99c87d5414c8c7309e5540527a330f800a7ec37682d4bb102f8663c55a6aecf9d56de1) (L 0x99c87d5414c8c68806ff2c79886691c42ef0ee64f999554002131239020b5f36f56de1)) (N 21646374 (L 0xf34d64e3872960e54e221a1cb3a2d0494de610f331685f8277acdb8d7c65c70456de1) (N 21646375 (L 0x99b3af3c6fb7e9756116f4d81fc1e98a875fd457b65d1d2b93525df752e14b91f05a99) (L 0x99b3af3c6fb7e9756116f4d81fc1e98a875fd457b65d1d2b935c564e33a412daf47699)))) (N 21646691 (N 21646419 (L 0x99b3af38406dafe42ee8eb14fbd34fad8ce67c785a07ab0760cff2d6eba212e5c1d70b) (N 21646685 (L 0x99d7eea3b429a856493d0b7cb6d80cf32470557b8d94a62a2c5636f37d65d765c1d70b) (L 0xe5b59c974b1db29e89c6a1229df922be8a1d74e2ce9114c1fd86579e0dbdd51871ea2))) (N 21646711 (L 0x99c87d5414c8c7309757d412296f5051b025640b2a3d58b09b30300bf8586115a132df) (N 21646816 (L 0xbe07e861206b2854d5e987484a5eb7e0fbc66360b926db5f7ae8bc1d095caface6239f) (L 0x99b3af341466c0591240979b79dde827f573b1a28f1d2a456b6b0cfad076333bf9005b)))))) (N 21655554 (N 21655484 (N 21647256 (N 21647151 (L 0x99b3af3410d7937d63c5aa94982a3ad1109519e6e5e1e3f9c9a1a09a33594ad2b6b8db) (L 0xbe07e8611f4e6a5040dcabd8004beacb4e508863eecb55ac7dfc6006a6050c921d3d41)) (N 21647698 (L 0x99b74f25399325fe14e29ad90c9194aeeb017a894778102f4c9213ca78a3607bf9005b) (N 21655464 (L 0x99b3af341466c0591240979b79dde827f573b1a28f1d2a456b6b0cfad076333bf9005b) (L 0xf688cf1c56dc82f0717260054941cf77bd40b8c09fc1aa5b1b430b8bb0f38aea8f07b)))) (N 21655506 (N 21655485 (L 0xe58b14bd0bcde917fbff89095d05ef27140066c70cbee5aa1ecacafd41b03b14d36ca) (N 21655491 (L 0xbce5ed056c384019ee160691d1e8e9d679568f2096c2ca77e2a6dd47deddb88d2f710a) (L 0x99c87d5414c8c687f5859dd8be7c35e7d442cf6a7bda3358d5b0226bcb744dd517710a))) (N 21655513 (L 0xbce5ed056d54fe1e8322e2021bfad8caa347b798d565507a63d9377aa9e34da52f710a) (N 21655533 (L 0x99c87d5414c8c68806ff2c798866d124ed5888440518819e0d33e7769474281617710a) (L 0xf34d64e3872960e54e221a1cb3a6c655345faee3e95b256329ba2f66a2f254f67710a))))) (N 21655617 (N 21655577 (N 21655572 (L 0x668090964ac79f86998bfa3508abf8f5734de816a6932fcb659f387f59e8722dcc6191) (L 0x668090910e13b5f1ddcad72d7a49232e67265ae24087208f6d373a022f52144ad9d583)) (N 21655593 (L 0x69d462ee2dd5046b4883d0b325388311d04dc6ad7bf82e411c0a7aa190ca9e0ad9d583) (N 21655597 (L 0x66a4cffc81cfae63f81ef795354de073feb033e574141bb238bd7e1ec115d8cad9d583) (L 0x67906c36f2157d49a341ca3774ecaeb857b0367a43287c1463a638d8748e560ad9d583)))) (N 21655925 (N 21655701 (L 0x668090910e13b5f1ddcad72d7a49232e67265ae24087208f6d373a022f52144ad9d583) (N 21655702 (L 0x99b3af340e9f5b6d4862f6c491d094c3c3fd7d69b153538439018753fee1ee82d9d583) (L 0x67906c36f2157d49a341ca3774ecaeb857b0367a43287c1463a638d8748e560ad9d583))) (N 21655930 (L 0xe5b59c974b1db29e89c6a1229df922be8a1d74e2ce9114c1fd86579e0dbdd517ea902) (N 21655946 (L 0x99c87d5414c8c7309757d412296f5051b025640b2a3d58b09b30300bf8586115a132df) (L 0xe5b59c974b1db29e89c6a1229df922be8a1d74e2ce9114c1fd86579e0dbdd517ea902))))))) (N 21656521 (N 21656100 (N 21655997 (N 21655969 (N 21655950 (L 0xbce5ed0570ab382c42497452fa30648eb63ba807c40e8109d2b397dca0b3b16d70c527) (L 0x99c87d5414c8c7309757d412296f5051b025640b2a3d58b09b30300bf8586115a132df)) (N 21655972 (L 0xbce5ed0570ab382c42497452fa30648eb63ba807c40e8109d2b397dca0b3b16d70c527) (N 21655992 (L 0xbe07e861206b2854d5e987484a5eb7e0fbc66360b926db5f7ae8bc1d095caface6239f) (L 0x99b3af3410d8d776956fcae8dee0e11a13089c3efb185f737e1f6b106113ffc4a34233)))) (N 21656036 (N 21656014 (L 0x69d462ee300e80749590a4d77248cf681f58e582c5bd3a3061285e5df2fcaf4ca34233) (N 21656034 (L 0x99b3af340ee12a0b5ef187e2eeea5b984373f74e0064683ce28ea75548ceafa6e5bb63) (L 0x66a4cffc82117d020ead88b39267a7487e26adc9c325306ae24a9e200b0299eee5bb63))) (N 21656056 (L 0x99b3af340ee12a0b5ef187e2eeea5b984373f74e0064683ce28ea75548ceafa6e5bb63) (N 21656081 (L 0x99d7ee9f829d227d7945a84aa9ef18dddafdd05133f1635fae14eb71da927426e5bb63) (L 0x69d462ee33a689209fb2742c42fb08be15600da70375e0cff26253f9d0348a535d4b1b))))) (N 21656433 (N 21656121 (N 21656101 (L 0x66a4cffc84092a6d452bcbb9825e2cca4dbb52babdd927a17ddb61db2347ea0ca34233) (L 0x99b3af3410d8d776956fcae8dee0e11a13089c3efb185f737e1f6b106113ffc4a34233)) (N 21656409 (L 0x99d7ee9f8494cfe8afc3eb5099e59e5faa9275422ea55a9649a5af2cf2d7c444a34233) (N 21656412 (L 0xbce5ed056f8e7a27ad3c98e2b01eb6b2f72a088952aa5c7f663debe03fee77d52f710a) (L 0xbe07e8611f4e6a5040dcabd8004beacb4e508863eecb55ac7dfc6006a6050c921d3d41)))) (N 21656456 (N 21656437 (L 0x66809091104d31fb2ad7ab51c7596f84b63179b78a4c2c7eb2551dbe9184258ca34233) (N 21656454 (L 0x67906c36f44ef952f04e9e5bc1fcfb0ea6bb554f8ced8803a8c41c94d6c0674ca34233) (L 0x668090910e13b5f1ddcad72d7a49232e67265ae24087208f6d373a022f52144ad9d583))) (N 21656496 (L 0x67906c36f2157d49a341ca3774ecaeb857b0367a43287c1463a638d8748e560ad9d583) (N 21656520 (L 0x668090910e13b5f1ddcad72d7a49232e67265ae24087208f6d373a022f52144ad9d583) (L 0x6680909113e53aa734f97aa6980ba8daac38a1dbc804d31e438f135a6ebc00935d4b1b)))))) (N 21665694 (N 21659231 (N 21656896 (N 21656877 (L 0x67906c36f7e701fefa706db092af34649cc27d73caa62ea339fe1230b3f842535d4b1b) (L 0x6681c5e17206a9322bb85710f83ffe5c5d60bcaf1d1523cca80ccaae743ddf4ca34233)) (N 21656916 (L 0x6681c5e16fcd2d28deab82ecab2fb2060e559dd9d35017dd62eee6f2120bce0ad9d583) (N 21656961 (L 0x99b3af340e9f5b6d4862f6c491d094c3c3fd7d69b153538439018753fee1ee82d9d583) (L 0x6681c5e1759eb1de35da2665c8f237b25367e4d35acdca6c3946c04a5175ba535d4b1b)))) (N 21665254 (N 21659671 (L 0x69d462ee2e16d3095f1261d1825249e64fc44091cb0942f9c5979aa2dab75f2ee5bb63) (N 21660111 (L 0x67906c36f2157d49a341ca3774ecaeb857b0367a43287c1463a638d8748e560ad9d583) (L 0x99b3af340e9f5b6d4862f6c491d094c3c3fd7d69b153538439018753fee1ee82d9d583))) (N 21665360 (L 0x99b401afe6a2a236b956e9723ece1ca42c192bc2847de1a82d4a12fc4dacf3d2b6b8db) (N 21665669 (L 0x24de822aa8a954f47226236734cc004cf43c0d7591d94c0b3b00f0d101fccd6ab6b8db) (L 0xdda1130943dddd82b17f0c51832e6a87d20f8ac6fb4df726229f7c0dd907b99290ba2))))) (N 21668890 (N 21666136 (N 21665779 (L 0x99b74f253603f9226667add22adde7580622e2cd9e3cc9e3aac8a769db867812b6b8db) (N 21665780 (L 0x99b74f2d951d41e81ea0a6e62090d0e6eb3b86ba294bb77a2e9f9ecfef362a1f198911) (L 0x99b74f2d951d41e81ea0a6e62090d0e6eb3b86ba294bb77a2f82f5ea3435171a2c52d1))) (N 21666220 (L 0x99b401afe6a2a236b956e9723ece1ca42c192bc2847de1a82d4a12fc4dacf3d2b6b8db) (N 21668450 (L 0x99b401b8458808137d50b506e1406481acb1ef93a9d308c0c8fbbc15d7d011de887bf9) (L 0x99b401b8458808137d50b506e1406481acb1ef93a9d308c0c61cdadb8822cd878761b9)))) (N 21675396 (N 21668910 (L 0x99b74f29659a1589318aee528e86fc348274455f126290f141f6f9a693cf4025c1d70b) (N 21675039 (L 0x99d8411f89f4b70f9ece4a5a5d7beec63ff467572c30a3d88ffea95597b98065c1d70b) (L 0x1003eceba74fdd7e904f96902d6bcd36ce91ad12164ea24e9d75f7b3fdeec1573f9005b))) (N 21675480 (L 0x99b3af3410dca3622a6e2be5b304d3f51a6323473abbd1e09b98ca72ea441e9a68de3b) (N 21677690 (L 0x99b3af341466c0591240979b79dde827f573b1a28f1d2a456b6b0cfad076333bf9005b) (L 0x99b3af3840a6a2b1e9d099e569ee8a82fb3465f4149b5f6c1aec899cf573e16c55fb83)))))))) (N 21860638 (N 21852389 (N 21850514 (N 21850408 (N 21686970 (N 21677730 (L 0x679933e9a5fa15c8a0655e7049fc6e303cb605a5488b48cc613f6812b888063455fb83) (L 0x66895843c1f84e70daee6b664f58e2a64c2c2a0d45e9ed476ad0693c734bc47455fb83)) (N 21850050 (L 0x99b3c3d7361966603f34e99cd39782f7c2156a6afc425ed7b3d6a6357c08cbac55fb83) (N 21850051 (L 0xef2daa8c2ea3eec03af73f249e99daf5fbc98d234f22a7efb6a05748d48f304113bcce) (L 0x6b5f91e92eb49221a28d4fd6e7d2f815fba5a5b23396aece907f44ae997291efd617b)))) (N 21850470 (N 21850428 (L 0xbce5ed055ffc15e7868898bea323634384c8f4f8d302fc36a6bf34eb72af7ac68e9b27) (N 21850430 (L 0xbce5ed0570ab382c42497452fa30648eb63ba807c40e8109d2b397dc9f3bc282c14f27) (L 0xbce5ed0570ab382c42497452fa30648eb63ba807c40e8109d2b397dca0b3b16d70c527))) (N 21850492 (L 0x6683de0a9156e629ec7e9a21d40478940f9ae97ed05cf3fa30e463d5b03c99d5d32b6b) (N 21850499 (L 0x6683de0b9a5cd8cd7d8620fb5735c564d1ac3d6ebe3bcc2c43c1d1b8b703520856fd2e) (L 0xbbd6116d56960cb4a7aaeb68013becb6cf07901710c0d836312a1f31b83dfa2e4c0087))))) (N 21850911 (N 21850519 (N 21850518 (L 0x6793b9b18f0dc2722fb8cb08650d39855cf2327a4c3ed713238d7717ef3988fb978186) (L 0xbbd6115f49ece7c087afb77bb86c7c5042018c825229d47398756a0fe597fe3b9b5437)) (N 21850539 (L 0x6793b9b18f0dc318a2592d2892acacc2be6ca2a3675844bfe9ce1f1c01a995d6b2c82f) (N 21850890 (L 0x6683de0b9a5cd97c21215e7a2acdfd45f555440d7a50c808dfaf862b182a66a1d806af) (L 0xbce5ed056f8e7a27ad3c98e2b01eb6b2f72a088952aa5c7f663debe03fee77d52f710a)))) (N 21850939 (N 21850932 (L 0xbd41a955aa8e1210f298e7b0b05c6f3042bc0d8217423e7f91ed6850a30e3855d32b6b) (N 21850938 (L 0xef34ea6e796e9fa5af0d37004f736b965311db2acae6f0713d5943a31b5a03b43c05be) (L 0xbbd6116d7a9fb2e2b8184ad16119c1f6f840af22084fe8951f46f0ee656be01de67abf))) (N 21851374 (L 0xbbd6116d48924c1484d5b8145bf2c10b98dc91ff05be5a24696d1600b570aae5e67abf) (N 21851379 (L 0xf01946c6ad5f63d9583fe9cab62a8dea675e87f7b9977a3482d9c0bb62609428b0ff46) (L 0xf25d3d7e0cb6ab91da8de962e0f887763cf867b2191d5fb382e7e3a87b1f6d411e7abf)))))) (N 21860171 (N 21859732 (N 21853269 (N 21852829 (L 0xbbd72f1ef19f2ebdfbe2187b4099d29a198dc61d8137f900f17dd309885f3dcc5d7ccb) (L 0xbbd72f1ef1663bf040fa69aad27e97c4ab3fdca1c6a4449c37613c437e8d6f45c95853)) (N 21859688 (L 0x66e21c8424091740869db46a2a958b9553e79a2d3c7c2333a78d91fd51f81645c95853) (N 21859730 (L 0xdc6bc2a7776b0c98d8ee5cfbe8e14bbbde2969f6011a879d0c159f7d2eb3ccb710062) (L 0xdda1130943dddd82b17f0c51833b801052abab94527287cdfdcae842c005db40a045a)))) (N 21859778 (N 21859739 (L 0xbd41a955aa8e1210f298e7b0b05c6f3042bc0d8217423e7f91ed6850a30e3855d32b6b) (N 21859777 (L 0x69d410725a422dc20e5545a584ee474c0161514f11eac10849022185aaee515ab6b8db) (L 0x66a47d85eaecf563c25f20a067958427dee0f7f7df3b29e3d42afce7a95aa3452c91f1))) (N 21859798 (L 0x4700cd26b9a1ca9c86d52079b1ec2bd56627733cc71d193898c2073e25919a91f6ba41) (N 21860150 (L 0x45f0f180c4f0e0feff7df65f754e63c424ca30651b35e4311bf2dc62ffddd764a062b1) (L 0xdda1130943dddd82b17f0c51833b81449741df08fa68bc7797af43e63182dc8913182))))) (N 21860197 (N 21860174 (N 21860172 (L 0x66803e1a74f7811a368c7913bbf3f6a4d09018e5e420b7fec2fefa4f8b2f3370c18c4a) (L 0x66803e196c2a8084e9dc96e44150cc0d1a0d209818020e104fbd5d06080f6c95d32b6b)) (N 21860178 (L 0x679019bf502c47dcaf5389ee3bf457970a96fc301aa36995462c5bdc4d4bae55d32b6b) (N 21860179 (L 0x66803e153a80df48a39c4c1fd9fee7689839e583d679b3569a2ee0e64975c79ab6b8db) (L 0x679019bb1e82a6a069133f29d4a272f288c3c11bd91b0edb909ddfbc8eb2095ab6b8db)))) (N 21860238 (N 21860198 (L 0x66803e153847633f568f77fb8cee9b12492ec6ae8cb4a7675510fd29e743b658ed4c2b) (N 21860217 (L 0x679019bb1c492a971c066b058792269c39b8a2468f5602ec4b7ffc002c7ff818ed4c2b) (L 0xbe3e47825798717a53bced42ceacd3a5d2bdadf621a106f72a1c3468a368c5d8ed4c2b))) (N 21860614 (L 0x66803e153847633f568f77fb8cee9b12492ec6ae8cb4a7675510fd29e743b658ed4c2b) (N 21860619 (L 0x66817369cde3f7bbeabd42a372375ae4c13c638faacb055e457509f5eac92655d32b6b) (L 0x668173659c3a567fa47cf7df0ae576403f69287b6942aaa48fe68dd62c2f815ab6b8db))))))) (N 22054658 (N 21870469 (N 21862048 (N 21861209 (N 21860658 (L 0x668173659a00da76577023babdd529e9f05e09a61f7d9eb54ac8aa19c9fd7018ed4c2b) (L 0x66abbd62f65c26fb76279ede6d5ab165cbd4317f30f76e5de2e54ee5c961d558ed4c2b)) (N 21861608 (L 0x69d41074704f2510df95734a42a73433643400817e2a27ab85953060f9bb6ccb48a61c) (N 21862028 (L 0x69d410725ab4135d8424a3466124bcf6ddfd2446871229d1bd3b4f11be91ee67df01cb) (L 0xbbe8311567fc89d257c0468eddbdd52c3092d14dfc9eddd8acf8b774476b63ca8d24d3)))) (N 21869457 (N 21862068 (L 0x679019bb1f458a88496ab1dc5e827ade02402a189be156122449aad41102e2e30157cb) (N 21862488 (L 0x66803e153b43c33083f3bed263deef5411b64e80993ffa8d2ddaabfdcbc6a1230157cb) (L 0x66abbd62f90788a03903d0a396a17366f77b234befe3e3169c3c602e3f3783a7df01cb))) (N 21869874 (L 0x668052b42dbf36d2729c490411722cab19ddd485c93594b9bff2439b24c374609f718b) (N 21869898 (L 0x66817369cde907a0b165c3f48d11f408cb0a6cefffa4f345176c33cea1b3fa1d8550cb) (L 0x668173659a05ea5b1e18a50bd8afc30dfa2c130674578c9c1cbfd3f280e843e09f718b))))) (N 21871728 (N 21870868 (N 21870848 (L 0x67902e5c2a07718256603dd716ded1bc7e239052792da15e120e4edf6a3f986ffeb787) (L 0x69d425136b8a91a43081842cdb1426555efebb8958d1795205669d167f9f50b6545a4c)) (N 21870888 (L 0x67945ea3efb70f538ca71dc390d458ca91f580b143d558ebad4ef8dc7f2a25a7df01cb) (N 21871288 (L 0x668482fe0bb547fbc7302ab99630cd40a16ba5194133fd66b6dffa0639ede3e7df01cb) (L 0x67902e5a17bd89f827da2ab88e1a5393a2d146ca249108f7856dff7bbc35aa8a8d24d3)))) (N 21880548 (N 21879729 (L 0x66817365a00276290ddf93b65ab45e6c9295a9b2cd11a554ebcc90fcd31e384a8d24d3) (N 21880128 (L 0x66de7c9517102959b950ce057df73a4ef9ff9c959e02e272391b8b032f8fd4967eb787) (L 0x66a47d80aeaebd5633bfca28713a1a590c5f917e7f2e1742d9ee528eeedd2927df01cb))) (N 22054652 (L 0x66803e153e48fef20cfee7f729cdcf94eb6666bb3a48ae06f614e40cf0647e8a8d24d3) (N 22054657 (L 0xcd455d504ac105e10d5a2100dc54ff6f4dec665d0ebdf869abf9a0aa9c21e88345d085) (L 0x114ec335ed11ea748212cce9ef51cc7cfbf35a88cf7bfc98501d4b39bd06114cdda9a5)))))) (N 22065347 (N 22063917 (N 22055648 (N 22055098 (L 0x114ec335ed11ea7588322855c410e51174392f47da2292a690d5d6db8403db1bdda9a5) (L 0x114ec32d7b5965b8d60b5f946c4e6cb4fbd13e4f932ca6bcc05dd7b64a4389dfdda9a5)) (N 22056527 (L 0x8d1857ceb0b1f8321fd692d291c820f56cc4dd295702832671c92a40bbefff16a7974b) (N 22056967 (L 0x33710e418cfca6e4d327532dca44013b9bbf79daf5769f4538f295c53fef8a66d90396) (L 0x115603183791f0ebb278ebc71652e3cf8229ba4d56b326a0953752b632af37d405f295)))) (N 22064888 (N 22064354 (L 0x668052b96a6b88b365b5da3fdbec57f08e91390a4ea3f9fa80a928637d4e5027509d7b) (N 22064358 (L 0xcd455d504ac105e10e845db6516df20b7278c6bcd8f291405a74fc9514635e156c50ed) (L 0x99b3af3c6fb7e9440435d0881589599f6f1548f8948625bef445cb1b373bab37dddc4d))) (N 22064908 (L 0x69d425157f984038046689f22bc5f402da19c7547bb2f3817b13ce83cf4921531e9103) (N 22064928 (L 0x67902e5a147b8f7d4ee8f1c685ec45a25378be0b89512eabe59dd1440495dfc6a7974b) (L 0x668052b43079c8258971febc8b48ba1862eee27386afd326ef2ed26dbf599e06a7974b))))) (N 22259368 (N 22074168 (N 22065767 (L 0x115603110b9b928a70a681ec559cdb7266a0bf58e4f576ff1802a6acd2a18b2a45f295) (N 22066207 (L 0x118c62344acf85499b008bbc76c4f731465c111f0be68f4d4ab731f8660b84dcf4159d) (L 0x118c62343903a4ff3299eaab36fc541d15edfc028dd94ad1bf553e1f25b48f4cf4159d))) (N 22074607 (L 0x88c6c98166ccde99fcd0b676c9b7942aded88247b2b69781324a0cd95e1d15d6a7974b) (N 22075027 (L 0x115603183744be8adaaea031b72a36488019af5891aa7809564b6f6c5cbc8e0205f295) (L 0x118c62343916a0991b91cf9b49627f75b3ff827f790a6a09ba949589a70a4163f4159d)))) (N 22268628 (N 22259807 (L 0x99b4e5c4f91551ee058a2c1e293e02add0c52fe2337ef845af50045f7df5b410d1d0d3) (N 22260687 (L 0x469369eb8312acada22c4985645727732ea1e9206dc5ba684a3e3028f3003b46545a4c) (L 0x2299e67bc51bd0098b243b078707507997c2dac27fa099321731cd6a5807ea5a8d24d3))) (N 22269067 (L 0x66803e153eeafb8ae20f121a8520f416252792c5d5866ae134fa1f23cdbef780d1d0d3) (N 22269507 (L 0x45716e8fe532e91ccf8b46478c313d4672532106d15de151ee0c0f4464e21746545a4c) (L 0x229d866cea4835ae8dc63e4519bafd008d50a3a937fb7f1bf858d43a0035179a8d24d3))))))))
set_option maxRecDepth 200000 in
private def T_B_W6 : WTree := N 25760904 (N 25740531 (N 25731717 (N 25730457 (N 25730079 (N 25729992 (N 25729953 (L 0x99b51248cb7f4bf2dc32f190c0059e95544092702ce7ddddb2c8d56efbe8fbfde85414) (N 25729972 (L 0x99b51248cb7f4bccc17f0376a7272726480412e3fd50ee1aa8f60a19cbe0c596492b94) (L 0x99b51248cb7f4bcbbb5fa80ad2678fa33b786424a33f0e2a40cfb325196651d01dd5ce))) (N 25730035 (N 25730034 (L 0x99b51248cb7f4bcaa3c6bdfe33bddbd1aa1cd68c0f5a29d6c89362788968adc01dd5ce) (L 0x99b51248cb7f4ca8d1046e7491cb4c1275fca3ecf368c7fbfdfd787810b1a8dddee1e4)) (N 25730039 (L 0x99b51248cb7f4becb776cd09c38b0b1a829d38e5b3a98bfb08478aeb36ac0e78e72432) (L 0x99b51248cb7f4c7729aa10e8c174793a01217a88ff44332665bab36dac5d590ef97647)))) (N 25730391 (N 25730387 (L 0xbbe831026c0d639455ccb8265a47283d6ffaebd25318fe671c2f655e8e5c3b6fb17647) (N 25730388 (L 0xef0d09e436739c1491b2001d6358653a7619a7be4721bb00cd22c1537c57cea65b819c) (L 0xef0d09e436739c1491b1fede606804f2c24ca9fb1e58984659005557c8edb828bb819c))) (N 25730410 (N 25730394 (L 0x99b3af4f4a31ed249b2c095bd2ac4f9801b180b5b57030cf231f1fe7304e7bfb117172) (L 0x99b3af4f4a31ed249b2c095bd2ac4f9801b180b5b57030cf1695d08e1485d4ec4c4032)) (N 25730412 (L 0xf01ce58a2b2485b21909288801c2da6e71ee3d49f8cc3080ce6d06f2be6969f5c230c4) (L 0x99b3af46e9181b2350cdeaf3fe0454883bdba76f9b2febae14557af2e5e9567a3f8384))))) (N 25730896 (N 25730828 (N 25730478 (L 0x99d7eeb25cd413956b220b5bb90911cdd3658072cebce6d0dfdbbf0f77ad1afa3f8384) (N 25730520 (L 0x99b3af4b1ae7b39368fdff98aebc9822399a3923edea4da30df55957b7d330665b394b) (L 0x99d7eeb68ea3ac058352200069c15567d1241227217748c5d97b9d744996f4e65b394b))) (N 25730832 (N 25730830 (L 0xdda10bf7561c7bcce99775b991c041bb2e98e916a340e8cee9605261d75814bda7737) (L 0xbd41d6e71532c1069fff30abf7f15fe56e20ba116ba683c374a03d6f97f329d4d2e2f7)) (N 25730876 (L 0x99b3af46eb51972c9ddabf184b14a0de8ae6c644e4f4f79d59735eaf481b67bc08f034) (L 0x99b3af46e9510df10bb599c46c1f8f5daa2990eb55c3a012ce7211b8efbb2500d3a7fc)))) (N 25731273 (N 25730939 (N 25730917 (L 0x99d7eeb25d0d06632609ba2c27244ca341b369ee89509b3599f855d5817ee980d3a7fc) (L 0x99b3af46eee0c4084c55ac1f2cc84e356fc55e008e303de8fb3ccb0fe53850254b37b4)) (N 25731270 (L 0x99b3af46eb51972c9ddabf184b14a0de8ae6c644e4f4f79d59735eaf481b67bc08f034) (L 0xbd41d6e704839ec1e43e5517a0e45f96f8ff5b05c020a99de2acf475b29f6d6cd2e2f7))) (N 25731336 (N 25731296 (L 0x99b74f38107dfcd1a07cc255ddc84d6580748f2b9d4fdd873a9a657ef04894fc08f034) (L 0x99b74f380e4480c8536fee3190b8010f31697056538ad197f57c81c28e1683ba3f8384)) (N 25731357 (L 0x99d7eeb25cd413956b220b5bb90911cdd3658072cebce6d0dfdbbf0f77ad1afa3f8384) (L 0x99b74f38140d29ad4ef7af5cbf7bfabc655326e7468b23d2dc63d1df8d657d654b37b4)))))) (N 25739670 (N 25732681 (N 25732239 (N 25731736 (L 0x99b3af46eb51972c9ddabf184b14a0de8ae6c644e4f4f79d59735eaf481b67bc08f034) (N 25731799 (L 0x99b3af46e9181b2350cdeaf3fe0454883bdba76f9b2febae14557af2e5e9567a3f8384) (L 0x99b3af46eee0c4084c55ac1f2cc84e356fc55e008e303de8fb3ccb0fe53850254b37b4))) (N 25732242 (N 25732240 (L 0x99b51248cb7f4c66a36ac32589676affcf3c669be3516d1e97652dd1ce11790d87d97d) (L 0x99b51248cb7f4c66a36ac32589676affcf3c669be3516d1e8ca9b2805fb84606ffa6bd)) (N 25732284 (L 0x99b51248cb7f4c66a36ac32589672b9ee79c6712a8fd2193e05ad66023db6758c1bf37) (L 0xaae91425547f762fec27a052f6078e9377f215f8a0817fc1b7fd5b4aa1d9901a25bf37)))) (N 25734008 (N 25733121 (N 25732703 (L 0x99b51242885ecb49092791409769463a8dfab7f436de96fe24de1baa313f1b150222f3) (L 0x99b5124284cf9e6d5aaca439b5b598e3a91c20388da350b28314af49942232abbfdb73)) (N 25733563 (L 0xaac874a3b48877552d937d9648414c42f3eb03928e155547120ae36d24ed0a7d0222f3) (L 0x99b9e7840f44a8250caa403d5b0381992ab7c3d282027435fbbccf69bc2602150222f3))) (N 25734048 (N 25734028 (L 0x99b3af4b1b20a66123e5ae691cd7d2f7a7e8229fa87e0207c811f01dc1a4feecef5dc3) (L 0x6798e180aaa90abe84e934165641d4d1cde5b0753dd1edb9aabc5c316a657ab4ef5dc3)) (N 25739649 (L 0x668905dac6a74366bf72410c5b9e4947dd5bd4dd3b309234b44d5d5b252938f4ef5dc3) (L 0x668090a92541a30475e4706cafa3d78340b78d037f51098ed990373bd70079a887f119))))) (N 25740090 (N 25739678 (N 25739671 (L 0x668090a92541a30475e4706cafa3d78340b78d037f51098ed990373bd70079ae03e554) (N 25739676 (L 0x668090a92541a30475e4706cafa3d78340b78d037f51098ed990373bd70079a88b2ae1) (L 0x668090a3e88db9a117dfebb12d33893be17807403f9a3432fd08f817441431342c0cdc))) (N 25739718 (N 25739698 (L 0x69d46301084f081a8298e536d822e91f4a9f730b7b0b41e4abdc38b6a58cbaf42c0cdc) (L 0x67906c49cc8f80f8dd56debb27d714c5d201e2d8423b8fb7f377f6ed895072f42c0cdc)) (N 25740089 (L 0x668090a3e88db9a117dfebb12d33893be17807403f9a3432fd08f817441431342c0cdc) (L 0xef0969f3110e43a1d4284c62faaa4faaf90c262a08aa40f0cc8a75b9382cb728b75d24)))) (N 25740134 (N 25740098 (N 25740096 (L 0xbd41a942d01410b2211927855d082ae5ee042016e058b70dad862a0adc0019a66c8dab) (L 0x99b3af46eb52db25cf84df6c91cb47278d5a489cfa2b73170df1292575d61cadf5798c)) (N 25740115 (L 0x69d463010a888423cfa5b95b2533357599aa91e0c4d04dd3f0fa1c7307becc35f5798c) (L 0x99b3af46e95b2dba99069c66a1d4c1a5bdc5a3abff777be07260656a5d90cc9037f2bc))) (N 25740137 (N 25740135 (L 0xef0969f3110e43a1d4284cd09681d65e93de8d2463a536d48916a09559d4060c075d24) (L 0x66a4d00f5c8b80b148c29d3745520d55f8785a27c238440e721c5c351fc4b6d837f2bc)) (N 25740157 (L 0x99b3af46e95b2dba99069c66a1d4c1a5bdc5a3abff777be07260656a5d90cc9037f2bc) (L 0x99d7eeb25d17262cb35abcce5cd97eeb554f7caf330477033de6a986ef54911037f2bc))))))) (N 25742826 (N 25741462 (N 25740994 (N 25740555 (N 25740538 (L 0x668090a81c6f92ed7982ea459addf654e244ef1f4a80ae5a608b35e8ee9433166c8dab) (N 25740554 (L 0x67906c49cec8fd022a63b2df74e7611c210d01ad8c009ba73895daa9eb828435f5798c) (L 0x67906c4f19f28ca1fd3b9a86ec419f948214cfdb2b383e96565f6216fcb43cdb5c8b84))) (N 25740597 (N 25740557 (L 0x668090a3e88db9a117dfebb12d33893be17807403f9a3432fd08f817441431342c0cdc) (L 0x67906c49cc8f80f8dd56debb27d714c5d201e2d8423b8fb7f377f6ed895072f42c0cdc)) (N 25740978 (L 0x668090a3e88db9a117dfebb12d33893be17807403f9a3432fd08f817441431342c0cdc) (L 0x6681c5f44c80ace165cd6b94ab2a6469d7b2690d1c28377037de88c388fffc35f5798c)))) (N 25741419 (N 25740997 (L 0x6681c5f9870e15d55fbd011c053e24a20cab7324504b3cfe62a6c11867aacd9aec604c) (N 25741017 (L 0x6681c5f44a4730d818c097705e1a181388a74a37d2632b80f2c0a50726cdeaf42c0cdc) (L 0x99b3af46e9195f1c82780b4844bafad13e4f29c7b0666727c8d3456913a40b6c2c0cdc))) (N 25741442 (N 25741437 (L 0x668090a92541a30475e4706cafa3d78340b78d037f51098ed990373bd70079a97b52aa) (L 0x668090a3e8eca3a2a4b76461e4b6409f994f370e769060dadde348b6a9c734147849a4)) (N 25741458 (L 0x69d4630108adf21c0f705de78fa5a0830276a2d9b2016e8c8cb689560b3fbdd47849a4) (L 0x66a4d00f5ca89c14bf0b84c99fbafde530d91011aa1d5bfda9698cd33b8af8947849a4))))) (N 25741921 (N 25741567 (N 25741482 (L 0x67906c49ccee6afa6a2e576bdf59cc2989d912a67931bc5fd452478cef0375d47849a4) (N 25741566 (L 0x668090a3e8eca3a2a4b76461e4b6409f994f370e769060dadde348b6a9c734147849a4) (L 0x99b4e4974b31c05510302fb82d24410c9d559c8d7a258b1d9f6542f85c10c80c7849a4))) (N 25741899 (N 25741879 (L 0x67906c49ccee6afa6a2e576bdf59cc2989d912a67931bc5fd452478cef0375d47849a4) (L 0x99b4e4974b1d80c1f58e2a73c1b9dc7c761d770c26bdd38257889b95806578edafb424)) (N 25741901 (L 0x66a4d00f5c945c81a4697f853450995509a0ea9056b5a462618ce5705fdfa975afb424) (L 0x99b4e4974b1d80c1f58e2a73c1b9dc7c761d770c26bdd38257889b95806578edafb424)))) (N 25741986 (N 25741965 (N 25741946 (L 0x99e456520429b8dc6d599371db7d812a09d4bc9f21f77e112a2c668325046e2dafb424) (L 0x69d463032666fdd78f7f3620a11768ad4e57d967853369cc75ce2d42ffb0d64c666db3)) (N 25741966 (L 0x66a4d01176c99f2434f88dade07a8cb986b31e7b3f96b09e01473b2452c43605ac64cb) (L 0x99b4e4996552c364861d389c6de3cfe0f32faaf70f9edfbdf742f149734a057dac64cb))) (N 25742385 (N 25742361 (L 0x99e456541e5efb7efde8a19a87a7748e86e6f08a0ad88a4cc9e6bc3717e8fabdac64cb) (L 0x668090a3e89f7141cf2db04d0b30a13a03c928116894f4dadbea0a8dc44a166f1b8fac)) (N 25742386 (L 0x668090a606a5af5e24c63c9af62808c9e5306d9c49c25c1ac6faeca39e384c8c666db3) (L 0x67906c4beaa776b5ea3d2fa4f0cb9453d5ba49344c63b79fbd69eb79e3748e4c666db3)))))) (N 25750766 (N 25750237 (N 25749791 (N 25749350 (L 0x6681c5f6685f269525a6e85a270e97a18c5fb093dc8b5368bcb2999380f2064c666db3) (N 25749355 (L 0xef097e9206824b495b36bc6ea9d18f47dda281d3c88c1b48a956c3b22993afbd43e67c) (L 0x99b401c2c11ca5e5f36bfdf5f1b882b1a66ad8208390f54bbd1bd111626f10bc08f034))) (N 25749795 (N 25749794 (L 0xef0a9f4372dab672be00dd123df709dc5ddb851c46e60c16bc83074f5d3547dcf3694c) (L 0xbd41a942d01410b2211927855d082ae5ee042016e058b70dad862a0adc0019a66c8dab)) (N 25750234 (L 0x99b74f38107dfcd1a07cc255ddc84d6580748f2b9d4fdd873a9a657ef04894fc08f034) (L 0x88a453979cd9b7c650529ba414f408d32d917c08a7b59ce83102b551a36dc7ee6c8dab)))) (N 25750699 (N 25750678 (N 25750677 (L 0x88a453936b30168a0a1250dfada341c7795c30a6d15db3365e2090c62d65225c08f034) (L 0x22772e7f4e49f8a6f6dc61df9eb346301a6e99d99faa40154144357bcb299b4a7c64)) (N 25750680 (L 0x13252d473ff33962e4e066c060e58afca5ce1828c2c42e8a955e890941c49552b2664) (L 0x99b53713235c424b84be0c9a6a3febc4516e1390dee90cfe6ee952f03477b6a7f9cea4))) (N 25750721 (N 25750719 (L 0x13252d473ff33962e4e0669c4e694e926ff29b4df407b6cb139570ace76000f4668cc) (L 0x22772e7f4e49f8a6f6dc5f9e76ef7f8cbcb6cc2cb3e2c41d24b2afb624e05565becc)) (N 25750741 (L 0x99b537132105aadec16850e3c2c6aedeca023ed1ad3ee91ff27e3e95b67f63a9f00b0c) (L 0x99df2e94a795e8aa8a8e8d29cba8548789f454cf201cbb1a26f270ff9b901fe9f00b0c))))) (N 25759494 (N 25751224 (N 25750785 (L 0x99b537132740395f32bf6fafcdc11e36da87c85a1566a4244d9ebc3ec971fa6224082c) (N 25750806 (L 0x99b53713235c424b84be0c9a6a3febc4516e1390dee90cfe6ee952f03477b6a7f9cea4) (L 0x99df2e94a9ec80174de448e07321916d1160298e51c6def8a35d855a198872e7f9cea4))) (N 25751644 (N 25751225 (L 0x99b53713234802b86a1c0755fed587342a35ee0f8b815563270cab8d58cc6789313924) (L 0x24de829bc7f74ae23efea9415386bbe2ceb6b6040112319a2aeb78629a809dd9313924)) (N 25752085 (L 0x99b8848875ff93b20ac009ec5e7dc4697ad0535a93e7cf858c38159579f105abdf5c2c) (L 0x99b9ce77cd2bce9761050562f90d4bb5e8e09ac90e57c63f1ad9df1de33fa9abdf5c2c)))) (N 25760001 (N 25759938 (N 25759497 (L 0xbd41fbbea5e42f503d52e7b41e86a5dd13563b52d3cea2a2e325c645ad3e966e1eb30b) (L 0x99b3af46eb56a7116483406965ef3a0294b4cfa539cee5842b6a8887ff063b83bb1594)) (N 25759959 (L 0x99b4e4974d9133922f2ccdbcc39c09f135ea01b5404d0f500b40e08e1a240da7f9cea4) (L 0x99b4e4974b31c05510302fb82d24410c9d559c8d7a258b1d9f6542f85c10c80c7849a4))) (N 25760464 (N 25760025 (L 0x99df2e94a78d0cda2ee7aadbdca9c88878cbc4668b9f5ac63781e7c45b752d4c7849a4) (L 0x99b4e49751752aa5dd2e30d2271d3c63bf03b67e76caa675e9f649dcaf1e516224082c)) (N 25760465 (L 0x66848313019303f2efa87c13f9ca64dbe2a6359df70563e567dc1223f2e37b3d0222f3) (L 0x67945eb8e594cb4ab51f6f1df46df065d3301135f9a6bf6a5e4b10fa381fbcfd0222f3)))))))) (N 25964143 (N 25936404 (N 25798835 (N 25770165 (N 25769221 (N 25761345 (L 0x100460eaf9a0999afff3a32d21d29cd5dbcd5f8c88f46b8c5e39bddba4dda5b63df5c2c) (N 25769202 (L 0x99ba5ed0834f285bb6c33366dcac16e75907ba0963e8c2304940a7499152116bdf5c2c) (L 0x99b4e4974d9133922f2ccdbcc39c09f135ea01b5404d0f500b40e08e1a240da7f9cea4))) (N 25769286 (N 25769241 (L 0x99b4e4974b31c05510302fb82d24410c9d559c8d7a258b1d9f6542f85c10c80c7849a4) (L 0x77d55fa2d1b3944afec116fd74b8d770fb979a7f57663603e01e1389bf35341c7849a4)) (N 25769725 (L 0x99b4e49751752aa5dd2e30d2271d3c63bf03b67e76caa675e9f649dcaf1e516224082c) (L 0x99b4e49968e0ac4702ee054f08e0d6eed59ac05aa3a3aa8fe48e9333e2ac38f50222f3)))) (N 25781256 (N 25780376 (L 0x99b8848875ff93b20ac009ec5e7dc4697ad0535a93e7cf858c38159579f105abdf5c2c) (N 25780816 (L 0x7ae5886a90c5b358c20b971e12d007989a07aa388efc12b897764f116c46da2037f2bc) (L 0x78a191b354c45d99063aff84056a6c6aa1f3a021071b4bd33584ed47061dd0fc2c0cdc))) (N 25790035 (N 25789595 (L 0x99b3af46e9195f1c82780b4844bafad13e4f29c7b0666727c8d3456913a40b6c2c0cdc) (L 0x99b401cb20020bc2b765c98a942aca8f27039bf1a8e61c6455ee98ee89e0c2ba13f492)) (N 25790055 (L 0x99b74f3c401419386ba002d6417044a92f28020aa645338cef1c602760005da65b394b) (L 0x99d84132646ebabed8e35ede1065373aeca82402c01346743d240fd663ea9de65b394b))))) (N 25935475 (N 25808115 (N 25798855 (L 0x99b3af4b1b20a66123e5ae691cd7d2f7a7e8229fa87e0207c811f01dc1a4feecef5dc3) (N 25798875 (L 0x679933fc80741977da7a72f3fce5b6a4e969c250dc6deb680e64ce9384b923b4ef5dc3) (L 0x668958569c72522015037fea02422b1af8dfe6b8d9cc8fe317f5cfbd3f7ce1f4ef5dc3))) (N 25934615 (N 25934593 (L 0x99b3c3ea10936a0f7949fe208680cb6c6ec927169025017360fc0cb64839e92cef5dc3) (L 0x6683de1e74d6dcd91734624beef443e87f412429fec9b8483f343896b7c0f8acf236e0)) (N 25935033 (L 0x6793b9c46987c6769e8b8c662b920bf9c09e6701aab0ed4fbc036371dd74bbda3c0f38) (L 0xef34ea73938cc7e818c1a446443a8334b9ec13e998d3069e7e2f4dcc75aac5e60328f8)))) (N 25936364 (N 25935916 (N 25935915 (L 0xf01946cb351d775a5625228a9753359e71d9f2e654c4464b59670661f89f7e6a782280) (L 0xef2daa9148af1b68b4b65b3a30368923542328a7c7c4b2c94c68bb3690571c41dae008)) (N 25936357 (L 0x6afee1b8b10f4f22c6f867ac7eab3f38d2e053d4f41d635bf2d664aedb7bec4515e79) (L 0x6683de1e74d6dcd91734624beef443e87f412429fec9b8483f343896b7c0f8acf236e0))) (N 25936383 (N 25936379 (L 0xbbd72f0c17252d5f2a62584fed46abe89273c864b57ee296efc2ec5809e21e85afb424) (L 0x6793b9c46987c6769e8b8c662b920bf9c09e6701aab0ed4fbc036371dd74bbda3c0f38)) (N 25936384 (L 0xbbd72f0c17252d5f2a62584fed46abe89273c864b57ee296efc2ec5809e21e85afb424) (L 0x6793b9bf1c3b8252fc9d16875fff324d3caaa4303f88ed0009f43497a131aaf5afb424)))))) (N 25945663 (N 25945177 (N 25944275 (N 25943833 (L 0x6683de193839bafb3726237d655ba6c34c20c8983ce7917b138535c15bf56935afb424) (N 25944273 (L 0xbd41a942d01410b2211927855d082ae5ee042016e058b70dad862a0adc0019a66c8dab) (L 0x66803e2c46a4843423f1ab67f43a1481c6c0dd43abe4b0abfce2c386d4408a166c8dab))) (N 25945155 (N 25944715 (L 0x679019d22aa64b8be9689e71eedda00bb74ab8dbae860c30f351c25d197ccbd66c8dab) (L 0x6681737ca85dfb6b24d257272520a3596df0203b3eada7f9f29a7076b6fa43d66c8dab)) (N 25945156 (L 0x44623853d240f5dd99351222d9b5920ea4ab6c2e9017e7ed753ca30e930cedcabae9d3) (L 0x457213f9c6f1df7a1a6ce0d14194418b6dc2cac47d1f64a4804b96d3c28bdeb78e8393)))) (N 25945204 (N 25945199 (N 25945184 (L 0x457213f9c6f1df8a5149bc276f2ce0539bbfb34a77bd8a46d82cf304ccdacb50737d9a) (L 0x69d4108aa379b5ba57112318ac13be5bc61232270ce2c4222b02436b6ad31c2b9981ca)) (N 25945203 (L 0x4700cd97d87de0d7482157c642aa0b5ad48e44681aca5fe804cfe4f7b3636552946dba) (L 0x66a47d98c566f8e1c10ba4c9f63a662801fa69a0092d250bb494c2d9f9b7d2a390b68a))) (N 25945642 (N 25945224 (L 0x679019d344226e03e101da582ac3249d5cc2b49f37c2530120bfc5dc2b75c00f2179ca) (L 0x66803e2d4f71846659aab03dee255c8c1b6571c78bdb1df9a3f09b0105c1fce398ae03)) (N 25945643 (L 0x66a47d98c566f8e1c10ba4c9f63a662801fa69a0092d250bb494c2d9f9b7d2a390b68a) (L 0x4700cd97d87de107a187e6ab88d10cfca3e63ba135f6e9285b53068a448c447379ceea))))) (N 25954443 (N 25953975 (N 25946082 (L 0x45f0f1f1e3ccf76b4dbf579f2dedf11eb5a0f38abbf0a7b276f883d76f58115e2b7002) (N 25946103 (L 0xef0aa076572af8e246cdb15249d1ddf99f5867799febb2f088325ed310724b971b8fac) (L 0x4474580667852b1fe88d2b61ea02a54cc17249cf34f8f2d4cb290b7e1fb1b0f71b8fac))) (N 25954437 (N 25954416 (L 0x6681737ca8630b4feb7ad8783ffb3c7d77be299b938795e0c4919a4f6de5179e1eb30b) (L 0x668052cb3cb068aaf2bf42f4ca37a578b63a7d5c9a4c0c9de54191faf814faaf397843)) (N 25954439 (L 0x668052cc44e58c0de0b920499e84fb49e4b9f89688b898def158820fba119c183e4ca8) (L 0x67902e72399675ab68104a63db22c35b26173b6e349fcde66e27aceadfc55f43c55902)))) (N 25954902 (N 25954882 (N 25954444 (L 0x668052cc44e58c0de0b920499e84abfa68379b1417bbdd84a9ad491d505d4bdffceee0) (L 0x67902e72399675ab68104a63db22730eed437a65c9e351ed061f5273db17a89b9ceee0)) (N 25954883 (L 0x66848310e3cfd86de248a138b2a36a698328ec4f7a1f8cd7dad61a85909cbb35afb424) (L 0x67945eb6c7d19fc5a7bf9442ad46f5f373b2c7e77cc0e85cd145195bd5d8fcf5afb424))) (N 25963699 (N 25954923 (L 0x66a492327c3c1176a43c905ef755aff6b4fddd2b9fc0a61f96ce8fa6cc20eab5afb424) (L 0x66848310e3cfd86de248a138b2a36a698328ec4f7a1f8cd7dad61a85909cbb35afb424)) (N 25963704 (L 0x66803e2d4f71846659aab03dee255c8c1b6571c78bdb1df9a3f09b0105c1fce4a41e7a) (L 0x66803e2d4f71846659aab03dee250d3cb20eb7d6058d6eaa06df1623a8eb15899ceee0))))))) (N 26158203 (N 26139683 (N 25983193 (N 25973974 (N 25964163 (L 0x6683de193839bafb3726237d655ba6c34c20c8983ce7917b138535c15bf56935afb424) (N 25973534 (L 0x66a47d9386c94dc84ed840a78dacb781ee1cd8b4b819a6b3fde4730e458c0075afb424) (L 0xbbd7584a0216187e94261ab53d0475633645666b43b738b57a0343b0b29c4f8700883c))) (N 25982753 (N 25974414 (L 0xbbd7584a01d449e07d978996dfeaae8eb6ceec86f4a623fcd07623af68af8e62f4a25c) (L 0x66e21c96fe85a2e2240709966aed3e34d3204b3b65fc2dcaa05ae4fec22f9d12f4a25c)) (N 25983173 (L 0x558592f33d51db39c61f34a12a3ec9d149b7a3263086efd3b4c51d1b658b0883bfdb73) (L 0x5581b52b7ebe6162a79f4c1af91d7400dcb452874a687773edc8994292ed194067ec3d)))) (N 26139635 (N 25992873 (N 25992433 (L 0x5581b52537cd2a89c350423d5a9033ebff86ccdac1370ba708dfc082299f1c83bfdb73) (L 0x67902e6f0a450be15cbf3ddc7e1b78ad6d7b290eebbadd8f4ebd41fee1e027fd0222f3)) (N 26138753 (L 0x6681737a9289f81242c4a6da4ab583865d3f8bf7943b79ecb51bd37ff8c8b5bd0222f3) (L 0x668040177fd5e4323fcdb4f19154d858639e17cac1787c8359c50a85af3a10c2b0e487))) (N 26139644 (N 26139637 (L 0x668040177fd5e4323fcdb4f19154d858639e17cac105faf2af7ff3bd6e8d76c6574b6f) (L 0x6680401677a1e6b333e9c020b1aed2b701d11c0dff032fe2b07bd377ebb61edf397843)) (N 26139682 (L 0x69d4126f65a698566f6a89f1d099ad4791fe994e25eb17c0f90e129f293568dff9cea4) (L 0x66a47f82f5cb58ada72ea97d9969e1f44a330fa33edac90c55ac2bcf5ab04e575354bf))))) (N 26148904 (N 26148896 (N 26139703 (L 0x67901bbd7486cdcfc724df0bcdf2a069a4fb5aa26d5e7cdff2f446be0e8738ce5bd0ef) (N 26148455 (L 0x668040177fd5e4323fcdb4f19154d858639e17cac14a69ee548b2e9bd5eae843d631bf) (L 0x66817567e1a2570329a645a0e6ef25772f91fdeb9272aedda07cb3e220a7d9cfc4deef))) (N 26148899 (N 26148897 (L 0x2224b2a97e2b5a8abd1f384e9e61b2c7bfa432e792d95e6503dc26abeebc18754cbc) (L 0x2224b2a97e2b5a8abd1f384e9e61b2c7bfa432e792d95e6503dc26abeebc10528c93)) (N 26148903 (L 0x253fbb44ddab8d34d1bedb2cbe476a33dc4a5ce7e0a46f666f445c971512d4be6d453) (L 0x668052c70af3cbd4c38713403e332025dd408ed185c2e6ca7f009082d41bbaeff9cea4)))) (N 26148963 (N 26148923 (N 26148922 (L 0x67902e6ceef5932c88fe064a38d6abafcdca6a698864424f756f8f591957fcaff9cea4) (L 0x13200589e2f14f81214463affbefc8f53728d0934d7adf7b61a5c41e17173a9190964)) (N 26148942 (L 0x253fbb44ddab8d34d1bea8a17ad8addd5db90238ce51d9a763060e750b6ead5c46964) (L 0x2224b2a97e2b5a8abd1c30d94f5725b9301a20824b154f2205b7e6c92053ef385f64))) (N 26158164 (N 26158159 (L 0x3444686478e5983e6d9675cace400aa156aa5227cbec494e0718312014ab62031564) (L 0x13200589e2f14f8121449528b3c29c4091ce70a937a0e65e1d30701d1a27f3daad053)) (N 26158183 (L 0x6680401245e549dd04b1906c25aa4d6428d72d82ea7a0a0f4a3ad1ffc7bcdf1ff9cea4) (L 0x13200589e2f14f81214463affbefc8f53728d0934d7adf7b61a5c41e17173a9190964)))))) (N 26362433 (N 26177672 (N 26168393 (N 26167574 (L 0x2224b2a97e2b5a8abd1c30d94f5725b9301a20824b154f2205b7e6c92053ef385f64) (N 26167973 (L 0x28476fa983a1b701d2214d2a7add7e9a6b4820cad799a937405077f1888915dae4fb9b) (L 0x5c4cd9acd0dadbd36cfeda300c4438e553afe0eec0a8fd4a1f5ce825588832e10a7ac))) (N 26168433 (N 26168413 (L 0x5b2ade51212f37f831f736146e82e648e80310d12023e870ae6891e67a7e60593f2b4) (L 0xaac874a1997e992a055f381f343a38f4db0b45d9b973412cffc3b02b2f81bf29cb508c)) (N 26168853 (L 0xaae9141be80e2bf71d1155495c8b49b37d0755f634a55665ea22ed7819185669cb508c) (L 0x66abbf6003f3b9bb2bf715a9a485244a9f3b0c9b24ac67a5519a2f6cc53575665b1fec)))) (N 26343402 (N 26186912 (N 26178112 (L 0x33710e2b9e7c43204a796bd8ba95d995e681056165dd2b41c72afb5caa2dea8046cc3d) (L 0x33710e2b9078827f4b75669b2527d9293390bb27c2991eed496771bb2de96f8546cc3d)) (N 26187352 (L 0x24b8681a143951ce82ff7c989a0e46624d001a9e443b543f14f6782e1e03f7b14ef7d) (L 0x1298b25f197f141ad28537a71b25617a266fe8f8c3645a1313962dd729ac84e698f7d))) (N 26352663 (N 26352639 (L 0x44bc31e5a3b430f2479ca28aec49fb974f03e71b6cd659bd9cdded1bf40f059c7849a4) (L 0x2224b2a97e2b5a8abd1f384e9e61b2c7bfa432e792d95e6503dc26abeebc10528c93)) (N 26362054 (L 0x44bc31e5a3b430f2479ca28aec49fb974f03e71b6cd659bd9cdded1bf40f059c7849a4) (L 0x78a191b56d0acea0bbf2acf4b09c664c6099bf8389c5c12c291f087b20d8000be2f81b))))) (N 26372572 (N 26362873 (N 26362453 (L 0x5bd8db88242fcd7bbbc8b8f7c1bd7211a992ec024676c4cb584aecbb2d6f01c3313b3) (N 26362473 (L 0x4a19ceebb95971111efb8a4a588fb0e6e029c0255c15621344618c6e077062cf15dac) (L 0x391c148c6e4ad738a988e9a7f1955a4d3c02919a334bd78a031746bc825e67310b3ac))) (N 26371712 (N 26363313 (L 0x48f7d39009adcd35e3f3e62ebace5e4a747cf007bb904d39d36d362f296690474a8b4) (L 0x36d81dd50ef38f823379a13d3be579624decbe623ab9530dd20cebd8350f1d7c948b4)) (N 26372132 (L 0x2bc3730fe59699ff81647a04a7f03225828aabcdd984319b65087c79ea4083204a773) (L 0x24b9b2096b79cc46f3e68f3af0446fe7bb5a7180eeb15040e9d7e4e9d1b6c32e4aff6)))) (N 26557353 (N 26556534 (N 26381832 (L 0x1299fc4e70bf8e93436c4936e5bfa1f470de854245adc73897c3f86fd6cbe23c110ba) (L 0x2299e6edefe22b46ed716596cbb8edb2392ff97bddab971e6a9f8fc33bee2163c1b273)) (N 26556933 (L 0x66de7cab1bbc800d99a6c5aa0328dbee3fb58fc73816c9f568ce9c3519a78f0ccfe85a) (L 0x77b5f578e73698140e99a1f1b234df018d1da6c9cb1432ead0dd2c7391c6137e5b1fec))) (N 26566612 (N 26566192 (L 0x379970122ebb52145ad40ec74bd9d8414f8815c920179d7a521b999bd492c24506cb4) (L 0x66a47d98c566f8e1c10ba4c9f63a662801fa69a0092d250bb494c2d9f9b7d2a390b8ba)) (N 26575872 (L 0x12ac076536464129700e72bbc688b8c4b5536f57c65579aa615eaafab90fdaa2e64ba) (L 0x668052cc44e58c0de0b920499e84fb49e4b9f89688b898def158820fba119c13b5f623))))))))
private def T_A_C0 : WTree := N 614085922 (N 614073797 (N 541143409 (N 511971240 (N 511971231 (N 511971228 (N 511971226 (L 17) (N 511971227 (L 861225749205) (L 861233232597))) (N 511971229 (L 861679139541) (N 511971230 (L 859565210325) (L 17)))) (N 511971236 (N 511971232 (L 10822096364) (N 511971235 (L 13) (L 17))) (N 511971238 (N 511971237 (L 13) (L 10821580268)) (N 511971239 (L 10755519980) (L 1242838508))))) (N 511971246 (N 511971243 (N 511971241 (L 17) (N 511971242 (L 10822096364) (L 10821580268))) (N 511971244 (L 10755519980) (N 511971245 (L 1226323436) (L 17)))) (N 511971249 (N 511971247 (L 9765131756) (N 511971248 (L 9764615660) (L 9682040300))) (N 541143404 (N 541143400 (L 1242838508) (L 8)) (N 541143405 (L 17) (L 8)))))) (N 614073782 (N 541143424 (N 541143415 (N 541143410 (L 17) (N 541143414 (L 8) (L 17))) (N 541143419 (L 8) (N 541143420 (L 17) (L 8)))) (N 614073778 (N 614073776 (L 17) (N 614073777 (L 835455945193) (L 835463428585))) (N 614073780 (N 614073779 (L 835909335529) (L 859565210317)) (N 614073781 (L 867684980941) (L 17))))) (N 614073790 (N 614073787 (N 614073785 (L 13) (N 614073786 (L 867692722381) (L 13))) (N 614073788 (L 17) (N 614073789 (L 868128928711) (L 859102786537)))) (N 614073793 (N 614073791 (L 868155144397) (N 614073792 (L 868137960391) (L 868145443783))) (N 614073795 (N 614073794 (L 17) (L 859565208553)) (N 614073796 (L 868155144397) (L 861225747433))))))) (N 614074332 (N 614074313 (N 614074305 (N 614074301 (N 614073798 (L 861233230825) (N 614073799 (L 861679137769) (L 17))) (N 614074303 (L 13) (N 614074304 (L 835909335529) (L 859162556905)))) (N 614074308 (N 614074306 (L 13) (N 614074307 (L 17) (L 867642250183))) (N 614074311 (N 614074310 (L 13) (L 867743840455)) (N 614074312 (L 867642508231) (L 17))))) (N 614074323 (N 614074318 (N 614074314 (L 868128928711) (N 614074315 (L 859673211847) (L 8))) (N 614074319 (L 17) (N 614074320 (L 859565208553) (L 8)))) (N 614074328 (N 614074324 (L 861679137769) (N 614074326 (L 17) (L 2))) (N 614074330 (N 614074329 (L 6) (L 859162556905)) (N 614074331 (L 2) (L 17)))))) (N 614085902 (N 614074340 (N 614074337 (N 614074333 (L 12) (N 614074335 (L 13) (L 12))) (N 614074338 (L 17) (N 614074339 (L 349515585381) (L 859673211847)))) (N 614074345 (N 614074343 (L 8) (N 614074344 (L 17) (L 859565208553))) (N 614074349 (N 614074348 (L 8) (L 868121588707)) (N 614085901 (L 17) (L 6))))) (N 614085910 (N 614085907 (N 614085905 (L 2) (N 614085906 (L 6) (L 17))) (N 614085908 (L 79566096306) (N 614085909 (L 13) (L 12)))) (N 614085913 (N 614085911 (L 2) (N 614085912 (L 12) (L 17))) (N 614085918 (N 614085917 (L 8) (L 75740792754)) (N 614085919 (L 17) (L 8)))))))) (N 643246473 (N 643246029 (N 618935788 (N 618935779 (N 618935776 (N 614085923 (L 105335801778) (N 614085924 (L 8) (L 17))) (N 618935777 (L 861225749709) (N 618935778 (L 861233233101) (L 861679140045)))) (N 618935782 (N 618935780 (L 859565210829) (N 618935781 (L 17) (L 10822097372))) (N 618935786 (N 618935785 (L 13) (L 17)) (N 618935787 (L 13) (L 10821581276))))) (N 618935794 (N 618935791 (N 618935789 (L 10755520988) (N 618935790 (L 1242839516) (L 17))) (N 618935792 (L 10822097372) (N 618935793 (L 10821581276) (L 10755520988)))) (N 618935797 (N 618935795 (L 1226324444) (N 618935796 (L 17) (L 9765132764))) (N 618935799 (N 618935798 (L 9764616668) (L 9682041308)) (N 643246025 (L 1242839516) (L 7)))))) (N 643246456 (N 643246044 (N 643246035 (N 643246030 (L 17) (N 643246034 (L 7) (L 17))) (N 643246039 (L 7) (N 643246040 (L 17) (L 7)))) (N 643246451 (N 643246045 (L 17) (N 643246049 (L 7) (L 17))) (N 643246454 (N 643246453 (L 13) (L 868121851981)) (N 643246455 (L 859666135117) (L 13))))) (N 643246462 (N 643246459 (N 643246457 (L 17) (N 643246458 (L 867742924999) (L 868121972941))) (N 643246460 (L 859666256077) (N 643246461 (L 867743840263) (L 867743957191)))) (N 643246465 (N 643246463 (L 17) (N 643246464 (L 868129198285) (L 859673481421))) (N 643246469 (N 643246468 (L 8) (L 17)) (N 643246470 (L 859673481421) (L 8))))))) (N 643257510 (N 643246489 (N 643246481 (N 643246478 (N 643246474 (L 868129198285) (N 643246476 (L 17) (L 2))) (N 643246479 (L 6) (N 643246480 (L 859666135117) (L 2)))) (N 643246484 (N 643246482 (L 17) (N 643246483 (L 12) (L 349515711061))) (N 643246487 (N 643246485 (L 859666256077) (L 12)) (N 643246488 (L 17) (L 349515645541))))) (N 643246499 (N 643246494 (N 643246490 (L 859673481421) (N 643246493 (L 8) (L 17))) (N 643246495 (L 859673481421) (N 643246498 (L 8) (L 868129198285)))) (N 643257505 (N 643257501 (L 17) (N 643257504 (L 2) (L 13))) (N 643257507 (N 643257506 (L 2) (L 17)) (N 643257509 (L 12) (L 859667054791)))))) (N 643258055 (N 643257518 (N 643257513 (N 643257511 (L 75573545010) (N 643257512 (L 75573625650) (L 17))) (N 643257514 (L 12) (N 643257517 (L 8) (L 12)))) (N 643257523 (N 643257519 (L 17) (N 643257522 (L 8) (L 863464607977))) (N 643258051 (N 643257524 (L 863827939561) (L 17)) (N 643258052 (L 6) (L 2))))) (N 643258063 (N 643258058 (N 643258056 (L 6) (N 643258057 (L 17) (L 75472470834))) (N 643258060 (N 643258059 (L 75703681842) (L 12)) (N 643258062 (L 2) (L 17)))) (N 643258069 (N 643258067 (L 8) (N 643258068 (L 75740840754) (L 17))) (N 643258073 (N 643258072 (L 8) (L 105335849778)) (N 643258074 (L 8) (L 17))))))))
private def T_A_W01 : WTree := N 134 (N 84 (N 58 (N 40 (N 35 (N 31 (L 1) (N 32 (L 17) (L 5))) (N 37 (N 36 (L 6) (L 6493575053)) (N 38 (L 13) (L 5)))) (N 45 (N 43 (N 41 (L 1) (L 5)) (N 44 (L 13) (L 5))) (N 49 (N 46 (L 1) (L 5)) (N 57 (L 13) (L 6493058957))))) (N 69 (N 63 (N 61 (N 60 (L 5) (L 1)) (N 62 (L 5) (L 17))) (N 66 (N 65 (L 5) (L 1)) (N 68 (L 5) (L 831101613036)))) (N 80 (N 71 (N 70 (L 5) (L 1)) (N 74 (L 5) (L 825816789996))) (N 82 (N 81 (L 10822103957) (L 831630611436)) (N 83 (L 5) (L 6460028813)))))) (N 109 (N 93 (N 87 (N 85 (L 5) (N 86 (L 1) (L 5))) (N 90 (N 88 (L 831630095340) (L 5)) (N 91 (L 1) (L 5)))) (N 99 (N 95 (N 94 (L 17) (L 5)) (N 96 (L 1) (L 5))) (N 106 (N 105 (L 826279212012) (L 9765139349)) (N 107 (L 861225620460) (L 5))))) (N 119 (N 113 (N 111 (N 110 (L 1175205773) (L 1)) (N 112 (L 5) (L 861225104364))) (N 116 (N 115 (L 5) (L 1)) (N 118 (L 5) (L 861159044076)))) (N 126 (N 121 (N 120 (L 5) (L 1)) (N 124 (L 5) (L 17))) (N 131 (N 130 (L 1) (L 6644576345)) (N 132 (L 867684849741) (L 2))))))) (N 187 (N 160 (N 149 (N 137 (N 135 (L 6) (N 136 (L 6644576345) (L 2))) (N 143 (N 138 (L 867684333645) (L 1)) (N 144 (L 867601758285) (L 1)))) (N 154 (N 151 (N 150 (L 17) (L 867684978765)) (N 152 (L 6644568281) (L 2))) (N 156 (N 155 (L 13) (L 1)) (N 157 (L 17) (L 1))))) (N 176 (N 168 (N 162 (N 161 (L 2) (L 6644568281)) (N 163 (L 867684454605) (L 1))) (N 174 (N 169 (L 867601879245) (L 1)) (N 175 (L 17) (L 867692720205)))) (N 180 (N 178 (N 177 (L 2) (L 6644052185)) (N 179 (L 12) (L 1275879641))) (N 182 (N 181 (L 2) (L 867692712141)) (N 183 (L 6644052185) (L 1)))))) (N 218 (N 204 (N 199 (N 193 (N 188 (L 17) (L 1)) (N 194 (L 867609104589) (L 1))) (N 201 (N 200 (L 17) (L 868155142221)) (N 203 (L 12) (L 6462386393)))) (N 208 (N 206 (N 205 (L 1127243993) (L 12)) (N 207 (L 868155134157) (L 1))) (N 212 (N 209 (L 6462386393) (L 1)) (N 213 (L 868154101965) (L 1))))) (N 232 (N 226 (N 224 (N 219 (L 17) (L 1)) (N 225 (L 17) (L 868155142221))) (N 230 (N 229 (L 12) (L 1276653785)) (N 231 (L 12) (L 868155134157)))) (N 238 (N 235 (N 234 (L 1) (L 1276653785)) (N 237 (L 1) (L 868154101965))) (N 244 (N 243 (L 1) (L 867609104589)) (N 249 (L 1) (L 17)))))))
private def T_B_C0 : WTree := N 18966597265 (N 14556240297 (N 14556240114 (N 14556240054 (N 14556240049 (N 14556240047 (L 15) (L 8)) (N 14556240050 (L 10) (N 14556240052 (L 15) (L 8)))) (N 14556240059 (N 14556240055 (L 35770634451) (N 14556240057 (L 15) (L 8))) (N 14556240110 (L 35770634467) (N 14556240112 (L 15) (L 8))))) (N 14556240147 (N 14556240117 (N 14556240115 (L 10) (L 15)) (N 14556240119 (L 8) (N 14556240145 (L 11) (L 15)))) (N 14556240292 (N 14556240149 (L 8) (N 14556240290 (L 35770634457) (L 15))) (N 14556240294 (L 8) (N 14556240295 (L 10) (L 38958043339)))))) (N 18966597170 (N 14556240685 (N 14556240325 (N 14556240299 (L 8) (L 10)) (N 14556240327 (L 15) (N 14556240329 (L 8) (L 35770634451)))) (N 18966597160 (N 14556240687 (L 15) (N 14556240689 (L 8) (L 10))) (N 18966597162 (L 2) (N 18966597163 (L 10) (L 8))))) (N 18966597200 (N 18966597175 (N 18966597172 (L 2) (N 18966597173 (L 12) (L 8))) (N 18966597177 (L 2) (N 18966597178 (L 12) (L 8)))) (N 18966597205 (N 18966597202 (L 2) (N 18966597203 (L 10) (L 8))) (N 18966597207 (L 2) (N 18966597208 (L 10) (L 8))))))) (N 23377898217 (N 18966597447 (N 18966597382 (N 18966597268 (N 18966597267 (L 2) (L 51843977445)) (N 18966597269 (L 51827462373) (N 18966597380 (L 35771666673) (L 2)))) (N 18966597387 (N 18966597383 (L 10) (N 18966597385 (L 8) (L 2))) (N 18966597388 (L 10) (N 18966597445 (L 8) (L 2))))) (N 23377898202 (N 18966597625 (N 18966597448 (L 12) (L 8)) (N 18966597628 (L 10) (N 23377898200 (L 8) (L 15)))) (N 23377898207 (N 23377898204 (L 8) (N 23377898205 (L 10) (L 15))) (N 23377898209 (L 8) (N 23377898215 (L 10) (L 15)))))) (N 23377898415 (N 23377898245 (N 23377898235 (N 23377898219 (L 8) (L 35770634467)) (N 23377898237 (L 15) (N 23377898239 (L 8) (L 10)))) (N 23377898275 (N 23377898247 (L 15) (N 23377898249 (L 8) (L 35770634469))) (N 23377898277 (L 15) (N 23377898279 (L 8) (L 10))))) (N 23377898455 (N 23377898425 (N 23377898417 (L 38958043339) (N 23377898419 (L 8) (L 10))) (N 23377898427 (L 38958043363) (N 23377898429 (L 8) (L 10)))) (N 23377898635 (N 23377898457 (L 38958043339) (N 23377898459 (L 8) (L 10))) (N 23377898637 (L 38958043341) (N 23377898639 (L 8) (L 10)))))))

-- ============================================================================
-- Top-level kernel predicates & split decide +kernel theorems
-- ============================================================================
private def isW01 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  (Nat.beq k0 6 && Nat.beq k1 0 && Nat.beq k2 6 && Nat.beq k3 6 && Nat.beq k4 6 && Nat.beq k5 6) ||
  (Nat.beq k0 6 && Nat.beq k1 6 && Nat.beq k2 6 && Nat.beq k3 6 && Nat.beq k4 6 && Nat.beq k5 7)

private def is1116 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  Nat.beq k0 6 && Nat.beq k1 6 && Nat.beq k2 7 && Nat.beq k3 8 && Nat.beq k4 9 && Nat.beq k5 10

private def getAWit (k0 bidx : ℕ) : ℕ :=
  match k0 with
  | 0 => T_A_W0.get bidx | 1 => T_A_W1.get bidx | 2 => T_A_W2.get bidx
  | 3 => T_A_W3.get bidx | 4 => T_A_W4.get bidx | 5 => T_A_W5.get bidx
  | _ => T_A_W6.get bidx

private def unpackWit4 (pk v : ℕ) : ℕ :=
  let sk := pk % 8
  if Nat.beq sk 7 || Nat.beq v sk then 17
  else
    let slot := if Nat.blt v sk then v else v - 1
    let q := pk / 8
    (match slot with
     | 0 => q
     | 1 => q / 2199023255552
     | 2 => q / 4835703278458516698824704
     | _ => q / 10633823966279326983230456482242756608) % 2199023255552

private def okAMain (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let pk := getAWit k0 (idx6 k0 k1 k2 k3 k4 k5)
  checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
    (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5)
    (fun _ _ => 0) (fun v => unpackWit4 pk v)

private def okAC0 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let bidx := idx6 k0 k1 k2 k3 k4 k5
  allLt 5 fun w0m =>
    let w0 := w0m + 1
    let bon := fun i c => if Nat.beq i w0 && Nat.beq c 0 then 2 else 0
    checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
      (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5)
      bon (fun v => T_A_C0.get ((bidx * 5 + w0m) * 5 + v))

private def okAW01 (kind : ℕ) : Bool :=
  let k1 := if Nat.beq kind 0 then 0 else 6
  let k5 := if Nat.beq kind 0 then 6 else 7
  let lo := if Nat.beq kind 0 then 1 else 0
  allLt (5 - lo) fun dw0 =>
    let w0m := lo + dw0
    let w0 := w0m + 1
    allLt (5 - lo) fun dw1 =>
      let w1m := lo + dw1
      let w1 := w1m + 1
      let bon := fun i c =>
        (if Nat.beq i w0 && Nat.beq c 0 then 2 else 0) +
        (if Nat.beq i w1 && Nat.beq c 1 then 2 else 0)
      checkAGe4 32 (uROf k1) 48 48 48 (uROf k5) 2 (dROf k1) 2 2 2 2
        bon (fun v => T_A_W01.get (((kind * 5 + w0m) * 5 + w1m) * 5 + v))

private def okA1116 : Bool :=
  allLt 5 fun cx =>
    allLt (4 - cx) fun dcy =>
      let cy := cx + 1 + dcy
      let bon := fun i c => if Nat.beq i 0 && (Nat.beq c cx || Nat.beq c cy) then 1 else 0
      checkAGe4 32 48 40 36 34 33 2 2 2 2 2 2 bon (fun _ => 0)

private def chkAAt (k0 : ℕ) : Bool :=
  let u0 := u0Of k0
  let cw0 := cw0Of k0
  let lo1 := if Nat.beq k0 0 then 6 else 0
  allLt (21 - lo1) fun d1 =>
    let k1 := lo1 + d1
    let cw1 := cw0 + cwROf k1
    let lo2 := if Nat.blt k1 6 then 6 else k1
    allLt (21 - lo2) fun d2 =>
      let k2 := lo2 + d2
      let cw2 := cw1 + cwROf k2
      allLt (21 - k2) fun d3 =>
        let k3 := k2 + d3
        let cw3 := cw2 + cwROf k3
        allLt (21 - k3) fun d4 =>
          let k4 := k3 + d4
          let cw4 := cw3 + cwROf k4
          allLt (21 - k4) fun d5 =>
            let k5 := k4 + d5
            let cw := cw4 + cwROf k5
            skipIf (!cwValidH3 cw u0 || has5Pair u0 (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) ||
              isW01 k0 k1 k2 k3 k4 k5 || is1116 k0 k1 k2 k3 k4 k5) (
              if okAMain k0 k1 k2 k3 k4 k5 then true
              else Nat.beq (cw % 16) 0 && okAC0 k0 k1 k2 k3 k4 k5)

private def isBC0 (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  (Nat.beq k0 3 && Nat.beq k1 6 && Nat.beq k2 6 && Nat.beq k3 7 && Nat.beq k4 7 && Nat.beq k5 11) ||
  (Nat.beq k0 4 && Nat.beq k1 6 && Nat.beq k2 6 && Nat.beq k3 6 && Nat.beq k4 7 && Nat.beq k5 15) ||
  (Nat.beq k0 5 && Nat.beq k1 6 && Nat.beq k2 6 && Nat.beq k3 7 && Nat.beq k4 7 && Nat.beq k5 11)

private def m2Asc (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 9 | 4 => 10
  | 5 => 12 | 6 => 17 | 7 => 18 | 8 => 20 | 9 => 24
  | 10 => 33 | 11 => 34 | 12 => 36 | 13 => 40 | _ => 48

private def m3Asc (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 14 | 4 => 19
  | 5 => 21 | 6 => 22 | 7 => 25 | 8 => 26 | 9 => 28
  | 10 => 35 | 11 => 37 | 12 => 38 | 13 => 41 | 14 => 42
  | 15 => 44 | 16 => 49 | 17 => 50 | 18 => 52 | _ => 56

private def unpackWitB (code : ℕ) : ℕ :=
  let a0 := m3Asc (code % 20); let c1 := code / 20
  let a1 := m2Asc (c1 % 15); let c2 := c1 / 15
  let a2 := m2Asc (c2 % 15); let c3 := c2 / 15
  let a3 := m2Asc (c3 % 15); let c4 := c3 / 15
  let a4 := m2Asc (c4 % 15); let c5 := c4 / 15
  let a5 := m2Asc (c5 % 15); let pid := c5 / 15
  a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736

private def powBaseB (t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 273375000
  | 2 => 74733890625000000
  | 3 => 20430377349609375000000000
  | 4 => 5585154407949462890625000000000000
  | 5 => 1526841586273184417724609375000000000000000
  | 6 => 417400318647431790195465087890625000000000000000000
  | 7 => 114106812110241665644685268402099609375000000000000000000000
  | 8 => 31193949760637315345615835249423980712890625000000000000000000000000
  | _ => 8527646015814226082607728961311280727386474609375000000000000000000000000000

private def getBWit (k0 bidx : ℕ) : ℕ :=
  match k0 with
  | 1 => T_B_W1.get bidx | 2 => T_B_W2.get bidx | 3 => T_B_W3.get bidx
  | 4 => T_B_W4.get bidx | 5 => T_B_W5.get bidx | _ => T_B_W6.get bidx

private def okBOne (k0 k1 k2 k3 k4 k5 c1 c2 c3 : ℕ) : Bool :=
  let bidx := idx6 k0 k1 k2 k3 k4 k5
  let code := (getBWit k0 bidx / powBaseB (triIdx (k0 - 1) c1 c2 c3)) % 273375000
  let bon := fun i c => if Nat.beq i 0 && (Nat.beq c c1 || Nat.beq c c2 || Nat.beq c c3) then 1 else 0
  checkSchedH3 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
    3 2 2 2 2 2 1 1 1 1 1 1 bon (unpackWitB code)

private def okBC0One (k0 k1 k2 k3 k4 k5 c1 c2 c3 w0m : ℕ) : Bool :=
  let bidx := idx6 k0 k1 k2 k3 k4 k5
  let w0 := w0m + 1
  let bon := fun i c =>
    (if Nat.beq i 0 && (Nat.beq c c1 || Nat.beq c c2 || Nat.beq c c3) then 1 else 0) +
    (if Nat.beq i w0 && Nat.beq c 0 then 2 else 0)
  checkSchedH3 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
    3 2 2 2 2 2 1 1 1 1 1 1 bon
    (witOrFbB (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) bon
      (T_B_C0.get ((((bidx * 6 + c1) * 6 + c2) * 6 + c3) * 5 + w0m)))

private def cwValidB (cw k0 : ℕ) : Bool :=
  let c0 := k0 - 1
  let col (c : ℕ) : ℕ :=
    match c with
    | 0 => cw % 16 | 1 => (cw / 16) % 16 | 2 => (cw / 256) % 16
    | 3 => (cw / 4096) % 16 | 4 => (cw / 65536) % 16 | _ => cw / 1048576
  let cnt4 :=
    (if !Nat.beq 0 c0 && Nat.beq (col 0) 4 then 1 else 0) +
    (if !Nat.beq 1 c0 && Nat.beq (col 1) 4 then 1 else 0) +
    (if !Nat.beq 2 c0 && Nat.beq (col 2) 4 then 1 else 0) +
    (if !Nat.beq 3 c0 && Nat.beq (col 3) 4 then 1 else 0) +
    (if !Nat.beq 4 c0 && Nat.beq (col 4) 4 then 1 else 0) +
    (if !Nat.beq 5 c0 && Nat.beq (col 5) 4 then 1 else 0)
  cwValidH3 cw (u0Of k0) && Nat.ble (col 5) 4 && Nat.ble cnt4 1

private def chkBAt (k0 : ℕ) : Bool :=
  let u0 := u0Of k0
  let cw0 := cw0Of k0
  let c0 := k0 - 1
  allLt 15 fun d1 =>
    let k1 := 6 + d1
    let cw1 := cw0 + cwROf k1
    allLt (21 - k1) fun d2 =>
      let k2 := k1 + d2
      let cw2 := cw1 + cwROf k2
      allLt (21 - k2) fun d3 =>
        let k3 := k2 + d3
        let cw3 := cw2 + cwROf k3
        allLt (21 - k3) fun d4 =>
          let k4 := k3 + d4
          let cw4 := cw3 + cwROf k4
          allLt (21 - k4) fun d5 =>
            let k5 := k4 + d5
            let cw := cw4 + cwROf k5
            skipIf (!cwValidB cw k0 || has5Pair u0 (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)) (
              allLt 6 fun c1 =>
                skipIf (Nat.beq c1 c0) (
                  allLt (5 - c1) fun dc2 =>
                    let c2 := c1 + 1 + dc2
                    skipIf (Nat.beq c2 c0) (
                      allLt (5 - c2) fun dc3 =>
                        let c3 := c2 + 1 + dc3
                        skipIf (Nat.beq c3 c0) (
                          if isBC0 k0 k1 k2 k3 k4 k5 then
                            allLt 5 fun w0m => okBC0One k0 k1 k2 k3 k4 k5 c1 c2 c3 w0m
                          else okBOne k0 k1 k2 k3 k4 k5 c1 c2 c3))))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_0_ok : chkAAt 0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_1_ok : chkAAt 1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_2_ok : chkAAt 2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_3_ok : chkAAt 3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_4_ok : chkAAt 4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_5_ok : chkAAt 5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_6_ok : chkAAt 6 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_w01_0_ok : okAW01 0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_w01_1_ok : okAW01 1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem a_1116_ok : okA1116 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_1_ok : chkBAt 1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_2_ok : chkBAt 2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_3_ok : chkBAt 3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_4_ok : chkBAt 4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_5_ok : chkBAt 5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1600000 in
private theorem b_6_ok : chkBAt 6 = true := by decide +kernel

open scoped Classical

-- ============================================================================
-- Bridge lemmas from `checkSchedH3` to `close_of_k7_exact_sched`
-- ============================================================================

private lemma allLt_spec : ∀ n (p : ℕ → Bool), allLt n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => by omega
  | n + 1, p, h, k, hk => by
      simp only [allLt, Bool.and_eq_true] at h
      by_cases heq : k = n
      · subst heq; exact h.1
      · exact allLt_spec n p h.2 k (by omega)

private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab; rw [hab] at h; exact Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr rfl))
  · intro hne; cases hb : Nat.beq a b; rfl; exact absurd (Nat.beq_eq.mp hb) hne

private lemma perm18_lt (pid : ℕ) (t : Fin 6) : perm18 pid t.1 < 6 := by
  have h18 : ∀ (p : Fin 18) (r : Fin 6), perm18 p.1 r.1 < 6 := by decide
  by_cases h : pid < 18
  · exact h18 ⟨pid, h⟩ t
  · have heq : perm18 pid t.1 = perm18 17 t.1 := by
      have : ∀ k, 17 ≤ k → perm18 k t.1 = perm18 17 t.1 := by
        intro k hk
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | omega | rfl
      exact this pid (by omega)
    rw [heq]; exact h18 17 t

private lemma perm18_inj (pid : ℕ) :
    ∀ t1 t2 : Fin 6, perm18 pid t1.1 = perm18 pid t2.1 → t1 = t2 := by
  have h18 : ∀ (p : Fin 18) (t1 t2 : Fin 6), perm18 p.1 t1.1 = perm18 p.1 t2.1 → t1 = t2 := by decide
  by_cases h : pid < 18
  · exact h18 ⟨pid, h⟩
  · have heq : ∀ r : Fin 6, perm18 pid r.1 = perm18 17 r.1 := fun r => by
      have : ∀ k, 17 ≤ k → perm18 k r.1 = perm18 17 r.1 := by
        intro k hk
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | omega | rfl
      exact this pid (by omega)
    intro t1 t2 ht; rw [heq t1, heq t2] at ht; exact h18 17 t1 t2 ht

private lemma pop6_eq_card (a : ℕ) (ha : a < 64) :
    pop6 a = (univ.filter fun t : Fin 6 => bitAt a t.1 = true).card := by
  have h : ∀ x : Fin 64, pop6 x.1 = (univ.filter fun t : Fin 6 => bitAt x.1 t.1 = true).card := by decide
  exact h ⟨a, ha⟩

private lemma fut6_eq_card (a : ℕ) (ha : a < 64) (t : Fin 6) :
    fut6 a t.1 = (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card := by
  have h : ∀ (x : Fin 64) (r : Fin 6),
      fut6 x.1 r.1 = (univ.filter fun t' : Fin 6 => r.1 < t'.1 ∧ bitAt x.1 t'.1 = true).card := by decide
  exact h ⟨a, ha⟩ t

private def mkMask6 (p : Fin 6 → Prop) [DecidablePred p] : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
  (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0)

private lemma bitAt_mkMask6 (p : Fin 6 → Prop) [DecidablePred p] (c : Fin 6) :
    bitAt (mkMask6 p) c.1 = decide (p c) := by
  have h01 : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ r : Fin 6,
      bitAt ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) r.1 =
      match r.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by decide
  have h := h01 (decide (p 0)) (decide (p 1)) (decide (p 2)) (decide (p 3)) (decide (p 4)) (decide (p 5)) c
  have heq : mkMask6 p = (if decide (p 0) then 1 else 0) + (if decide (p 1) then 2 else 0) +
      (if decide (p 2) then 4 else 0) + (if decide (p 3) then 8 else 0) +
      (if decide (p 4) then 16 else 0) + (if decide (p 5) then 32 else 0) := by
    unfold mkMask6; simp only [decide_eq_true_eq]
  rw [heq, h]; fin_cases c <;> rfl

private lemma cw0Of_nibble (k : ℕ) (hk : k < 7) :
    cw0Of k = (if bitAt (u0Of k) 0 then 1 else 0) + 16 * (if bitAt (u0Of k) 1 then 1 else 0) +
      256 * (if bitAt (u0Of k) 2 then 1 else 0) + 4096 * (if bitAt (u0Of k) 3 then 1 else 0) +
      65536 * (if bitAt (u0Of k) 4 then 1 else 0) + 1048576 * (if bitAt (u0Of k) 5 then 1 else 0) := by
  have h : ∀ x : Fin 7, cw0Of x.1 = (if bitAt (u0Of x.1) 0 then 1 else 0) +
      16 * (if bitAt (u0Of x.1) 1 then 1 else 0) + 256 * (if bitAt (u0Of x.1) 2 then 1 else 0) +
      4096 * (if bitAt (u0Of x.1) 3 then 1 else 0) + 65536 * (if bitAt (u0Of x.1) 4 then 1 else 0) +
      1048576 * (if bitAt (u0Of x.1) 5 then 1 else 0) := by decide
  exact h ⟨k, hk⟩

private lemma cwROf_nibble (k : ℕ) (hk : k < 21) :
    cwROf k = (if bitAt (uROf k) 0 then 1 else 0) + 16 * (if bitAt (uROf k) 1 then 1 else 0) +
      256 * (if bitAt (uROf k) 2 then 1 else 0) + 4096 * (if bitAt (uROf k) 3 then 1 else 0) +
      65536 * (if bitAt (uROf k) 4 then 1 else 0) + 1048576 * (if bitAt (uROf k) 5 then 1 else 0) := by
  have h : ∀ x : Fin 21, cwROf x.1 = (if bitAt (uROf x.1) 0 then 1 else 0) +
      16 * (if bitAt (uROf x.1) 1 then 1 else 0) + 256 * (if bitAt (uROf x.1) 2 then 1 else 0) +
      4096 * (if bitAt (uROf x.1) 3 then 1 else 0) + 65536 * (if bitAt (uROf x.1) 4 then 1 else 0) +
      1048576 * (if bitAt (uROf x.1) 5 then 1 else 0) := by decide
  exact h ⟨k, hk⟩

private lemma u0Of_match (d : ℕ) (u : ℕ) (hd : d = 1 ∨ d = 2)
    (hpop : pop6 u = d - 1) (hu : u < 64) :
    ∃ k < 7, d0Of k = d ∧ u0Of k = u := by
  have h : ∀ u' : Fin 64, (pop6 u'.1 = 0 → ∃ k : Fin 7, d0Of k.1 = 1 ∧ u0Of k.1 = u'.1) ∧
      (pop6 u'.1 = 1 → ∃ k : Fin 7, d0Of k.1 = 2 ∧ u0Of k.1 = u'.1) := by decide
  rcases hd with rfl | rfl
  · obtain ⟨k, hk⟩ := (h ⟨u, hu⟩).1 hpop; exact ⟨k.1, k.2, hk⟩
  · obtain ⟨k, hk⟩ := (h ⟨u, hu⟩).2 hpop; exact ⟨k.1, k.2, hk⟩

private lemma uROf_match (d : ℕ) (u : ℕ) (hd : d = 1 ∨ d = 2)
    (hpop : pop6 u = d) (hu : u < 64) :
    ∃ k < 21, dROf k = d ∧ uROf k = u := by
  have h : ∀ u' : Fin 64, (pop6 u'.1 = 1 → ∃ k : Fin 21, dROf k.1 = 1 ∧ uROf k.1 = u'.1) ∧
      (pop6 u'.1 = 2 → ∃ k : Fin 21, dROf k.1 = 2 ∧ uROf k.1 = u'.1) := by decide
  rcases hd with rfl | rfl
  · obtain ⟨k, hk⟩ := (h ⟨u, hu⟩).1 hpop; exact ⟨k.1, k.2, hk⟩
  · obtain ⟨k, hk⟩ := (h ⟨u, hu⟩).2 hpop; exact ⟨k.1, k.2, hk⟩

private lemma uROf_key_anti (k1 k2 : ℕ) (h1 : k1 < 21) (h2 : k2 < 21)
    (hkey : 128 * (4 - dROf k2) + uROf k2 ≤ 128 * (4 - dROf k1) + uROf k1) : k1 ≤ k2 := by
  have h : ∀ a b : Fin 21, 128 * (4 - dROf b.1) + uROf b.1 ≤ 128 * (4 - dROf a.1) + uROf a.1 → a.1 ≤ b.1 := by decide
  exact h ⟨k1, h1⟩ ⟨k2, h2⟩ hkey

private lemma cwValidH3_pack (c0 c1 c2 c3 c4 c5 u0 : ℕ)
    (h0 : c0 < 16) (h1 : c1 < 16) (h2 : c2 < 16) (h3 : c3 < 16) (h4 : c4 < 16) (h5 : c5 < 16)
    (s01 : c0 ≤ c1) (s12 : c1 ≤ c2) (s23 : c2 ≤ c3) (s34 : c3 ≤ c4) (s45 : c4 ≤ c5)
    (b0 : bitAt u0 0 = true ∨ c0 < 6) (b1 : bitAt u0 1 = true ∨ c1 < 6)
    (b2 : bitAt u0 2 = true ∨ c2 < 6) (b3 : bitAt u0 3 = true ∨ c3 < 6)
    (b4 : bitAt u0 4 = true ∨ c4 < 6) (b5 : bitAt u0 5 = true ∨ c5 < 6) :
    cwValidH3 (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) u0 = true := by
  unfold cwValidH3
  have e0 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) % 16 = c0 := by omega
  have e1 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 16 % 16 = c1 := by omega
  have e2 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 256 % 16 = c2 := by omega
  have e3 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 4096 % 16 = c3 := by omega
  have e4 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 65536 % 16 = c4 := by omega
  have e5 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 1048576 = c5 := by omega
  dsimp only; rw [e0, e1, e2, e3, e4, e5]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s01, s12⟩, s23⟩, s34⟩, s45⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩

private lemma exists_monotone_perm (n : ℕ) (f : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → f (σ i) ≤ f (σ j) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨Equiv.refl _, fun i => i.elim0⟩
  let g : Fin n → ℕ := fun i => f i * n + i.1
  have hg_inj : Function.Injective g := fun a b h => by
    dsimp only [g] at h
    have ha := a.2; have hb := b.2
    have hmod : (f a * n + a.1) % n = (f b * n + b.1) % n := congrArg (· % n) h
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact Fin.ext hmod
  let S : Finset ℕ := univ.image g
  have hScard : S.card = n := by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin]
  let e : Fin n ≃o S := S.orderIsoOfFin hScard
  have hbij : ∀ i : Fin n, ∃ j : Fin n, g j = (e i).1 := fun i => by obtain ⟨j, _, hj⟩ := mem_image.mp (e i).2; exact ⟨j, hj⟩
  let σ_fun : Fin n → Fin n := fun i => (hbij i).choose
  have hσ_spec : ∀ i : Fin n, g (σ_fun i) = (e i).1 := fun i => (hbij i).choose_spec
  have hσ_inj : Function.Injective σ_fun := fun a b h => e.injective (Subtype.ext ((hσ_spec a).symm.trans ((congrArg g h).trans (hσ_spec b))))
  refine ⟨Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj), fun i j hij => ?_⟩
  have hle : (e i).1 ≤ (e j).1 := e.monotone hij
  rw [← hσ_spec i, ← hσ_spec j] at hle
  dsimp only [g] at hle
  have hi := (σ_fun i).2; have hj := (σ_fun j).2
  change f (σ_fun i) ≤ f (σ_fun j); by_contra hgt
  have h1 : f (σ_fun j) + 1 ≤ f (σ_fun i) := by omega
  have h2 : (f (σ_fun j) + 1) * n ≤ f (σ_fun i) * n := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private lemma exists_antitone_perm (n : ℕ) (f : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → f (σ j) ≤ f (σ i) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i : Fin n, f i ≤ M := ⟨univ.sup f, fun i => le_sup (mem_univ i)⟩
  obtain ⟨σ, hσ⟩ := exists_monotone_perm n (fun i => M - f i)
  exact ⟨σ, fun i j hij => by have := hσ i j hij; have := hM (σ i); have := hM (σ j); omega⟩

private lemma pf_eq_need_sub_one_sub_fut (A : Fin 7 → Finset (Fin 13))
    (need : Fin 13 → ℕ) (v : Fin 13)
    (hcnt : (univ.filter fun t : Fin 7 => v ∈ A t).card = need v)
    (t : Fin 7) (hvt : v ∈ A t) :
    (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card =
      need v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card := by
  let S_all := univ.filter fun t' : Fin 7 => v ∈ A t'
  let S_lt := univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t'
  let S_gt := univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t'
  have hpart : S_all = S_lt ∪ ({t} ∪ S_gt) := by
    ext t'; simp only [S_all, S_lt, S_gt, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro h
      rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr (Or.inl (Fin.ext heq))
      · exact Or.inr (Or.inr ⟨hgt, h⟩)
    · rintro (⟨_, h⟩ | rfl | ⟨_, h⟩) <;> assumption
  have hd1 : Disjoint S_lt ({t} ∪ S_gt) := disjoint_left.mpr fun t' h1 h2 => by
    have hlt := (mem_filter.mp h1).2.1
    simp only [mem_union, mem_singleton, S_gt, mem_filter, mem_univ, true_and] at h2
    rcases h2 with rfl | ⟨hgt, _⟩ <;> omega
  have hd2 : Disjoint ({t} : Finset (Fin 7)) S_gt := disjoint_singleton_left.mpr fun h => by
    have := (mem_filter.mp h).2.1; omega
  have hcard : S_all.card = S_lt.card + (1 + S_gt.card) := by
    rw [hpart, card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_singleton]
  have hEq : S_all.card = need v := hcnt
  dsimp only [S_all, S_lt, S_gt] at hcard hEq; omega

private lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v : Fin 13) (hv : v ∉ Sc) :
    12 + ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ Sc).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card +
      Sc.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T3 := L3.filter fun b => v ∈ b
  let N3 := T3.biUnion fun b => b.erase v
  let G2 := (univ.erase v) \ (Sc ∪ N3)
  have hN3_card : N3.card ≤ 2 * T3.card := by
    refine (card_biUnion_le).trans ?_
    calc ∑ b ∈ T3, (b.erase v).card ≤ ∑ _b ∈ T3, 2 := sum_le_sum fun b hb => by
            have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
            have hb3' := hb3 b hbL
            have hvb := (mem_filter.mp hb).2
            rw [card_erase_of_mem hvb]; omega
      _ = 2 * T3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hv_notN3 : v ∉ N3 := by
    intro h; obtain ⟨b, _, hvb⟩ := mem_biUnion.mp h; exact (mem_erase.mp hvb).1 rfl
  have hSc_sub : Sc ⊆ univ.erase v := fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx), mem_univ x⟩
  have hN3_sub : N3 ⊆ univ.erase v := fun x hx => mem_erase.mpr ⟨fun h => hv_notN3 (h ▸ hx), mem_univ x⟩
  have hG2_card : 12 + (N3 ∩ Sc).card ≤ G2.card + Sc.card + 2 * T3.card := by
    have hunion_sub : Sc ∪ N3 ⊆ univ.erase v := union_subset hSc_sub hN3_sub
    have hdiff := card_sdiff_of_subset hunion_sub
    have hu_card := card_union_add_card_inter Sc N3
    have her : (univ.erase v : Finset (Fin 13)).card = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hle12 : (Sc ∪ N3).card ≤ 12 := (card_le_card hunion_sub).trans (le_of_eq her)
    rw [inter_comm] at hu_card
    dsimp only [G2, T3, N3] at *; omega
  have hG2_le : G2.card ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
    refine card_le_card_of_injOn (fun x => ({v, x} : Finset (Fin 13))) ?_ ?_
    · intro x hx
      have hxv : x ≠ v := (mem_erase.mp (mem_sdiff.mp hx).1).1
      have hxnot : x ∉ Sc ∪ N3 := (mem_sdiff.mp hx).2
      have hxnotS : x ∉ Sc := fun h => hxnot (mem_union_left _ h)
      have hxnotN : x ∉ N3 := fun h => hxnot (mem_union_right _ h)
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
      have he2 : e.card = 2 := by
        have hge2 := hsize e heL; have hle3 := hb3 e heL
        by_contra hne2
        have hge3 : 3 ≤ e.card := by omega
        exact hxnotN (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, hge3⟩, hve⟩, mem_erase.mpr ⟨hxv, hxe⟩⟩)
      have heeq : ({v, x} : Finset (Fin 13)) = e := eq_of_subset_of_card_le
        (insert_subset hve (singleton_subset_iff.mpr hxe)) (by rw [card_pair hxv.symm, he2])
      change ({v, x} : Finset (Fin 13)) ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc
      rw [heeq]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, disjoint_right.mpr fun y hyS hye => ?_⟩
      rw [← heeq] at hye; simp only [mem_insert, mem_singleton] at hye
      rcases hye with rfl | rfl; exact hv hyS; exact hxnotS hyS
    · intro x1 hx1 x2 hx2 hEq
      have h1v : x1 ≠ v := (mem_erase.mp (mem_sdiff.mp hx1).1).1
      have hEq' : ({v, x1} : Finset (Fin 13)) = {v, x2} := hEq
      have hmem : x1 ∈ ({v, x2} : Finset (Fin 13)) := hEq' ▸ mem_insert_of_mem (mem_singleton_self x1)
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h; exact absurd h h1v; exact h
  dsimp only [T3, N3, L3] at hG2_card hG2_le; omega

set_option maxHeartbeats 1600000 in
private lemma close_of_k7_checkSched (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Equiv.Perm (Fin 6))
    (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun x : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card ≤ 2) ↔ ∃ i : Fin 6, slotV i = v)
    (A6 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ univ.filter (fun x : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card ≤ 2))
    (hdisj6 : Disjoint (S 6) A6)
    (vs : Fin 13)
    (hA6_stair : ∀ b : Fin A6.card,
      (A6.filter fun v => 3 + (if v = vs then 1 else 0) +
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card ≤ b.1).card ≤ b.1)
    (u need base : Fin 6 → ℕ)
    (hu_bit : ∀ (i : Fin 6) (c : Fin 6), bitAt (u i) c.1 = decide (slotV i ∈ S (σ c).castSucc))
    (hneed : ∀ i : Fin 6, need i + (if slotV i ∈ A6 then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card - (if slotV i = vs then 1 else 0))
    (hbase : ∀ i : Fin 6, base i =
      (if slotV i = vs then 1 else 0) + (if slotV i ∈ A6 then 1 else 0) + (if i = 0 then 1 else 0))
    (bon : ℕ → ℕ → ℕ) (wit : ℕ)
    (hbon : ∀ (i : Fin 6) (c : Fin 6), slotV i ∉ S (σ c).castSucc →
      (if i = 0 then 1 else 0) + bon i.1 c.1 ≤
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion fun b => b.erase (slotV i)) ∩
          S (σ c).castSucc).card)
    (hchk : checkSchedH3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
      (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) bon wit = true) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let a : Fin 6 → ℕ := fun i => match i.1 with
    | 0 => wit % 64 | 1 => (wit / 64) % 64 | 2 => (wit / 4096) % 64
    | 3 => (wit / 262144) % 64 | 4 => (wit / 16777216) % 64 | _ => (wit / 1073741824) % 64
  let pid := wit / 68719476736
  let perm := perm18 pid
  have ha_lt : ∀ i : Fin 6, a i < 64 := fun i => by fin_cases i <;> exact Nat.mod_lt _ (by omega)
  unfold checkSchedH3 at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩ := hchk
  have hpop : ∀ i : Fin 6, pop6 (a i) = need i := fun i => by
    fin_cases i <;> assumption
  have hround : ∀ t : Fin 6, roundOkH3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) perm bon t.1 = true := fun t => by
    fin_cases t <;> assumption
  have ha_disj : ∀ (i t : Fin 6), bitAt (a i) t.1 = true → bitAt (u i) (perm t.1) = false := by
    intro i t hbit
    have hrt := hround t; unfold roundOkH3 at hrt
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrt
    obtain ⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, _⟩ := hrt
    fin_cases i
    · rcases hd0 with h | h; exact absurd hbit (by simp [h]); exact h
    · rcases hd1 with h | h; exact absurd hbit (by simp [h]); exact h
    · rcases hd2 with h | h; exact absurd hbit (by simp [h]); exact h
    · rcases hd3 with h | h; exact absurd hbit (by simp [h]); exact h
    · rcases hd4 with h | h; exact absurd hbit (by simp [h]); exact h
    · rcases hd5 with h | h; exact absurd hbit (by simp [h]); exact h
  have hstair_big : ∀ (t : Fin 6) (b : Fin 6),
      (univ.filter fun i : Fin 6 => bitAt (a i) t.1 = true ∧
        base i + fut6 (a i) t.1 + bon i.1 (perm t.1) ≤ b.1).card ≤ b.1 := by
    intro t b
    have hrt := hround t; unfold roundOkH3 at hrt
    simp only [Bool.and_eq_true] at hrt
    have hsf := hrt.2
    have hs : stairOk6 (bitAt (a 0) t.1) (bitAt (a 1) t.1) (bitAt (a 2) t.1)
        (bitAt (a 3) t.1) (bitAt (a 4) t.1) (bitAt (a 5) t.1)
        (base 0 + fut6 (a 0) t.1 + bon 0 (perm t.1)) (base 1 + fut6 (a 1) t.1 + bon 1 (perm t.1))
        (base 2 + fut6 (a 2) t.1 + bon 2 (perm t.1)) (base 3 + fut6 (a 3) t.1 + bon 3 (perm t.1))
        (base 4 + fut6 (a 4) t.1 + bon 4 (perm t.1)) (base 5 + fut6 (a 5) t.1 + bon 5 (perm t.1)) = true := by
      have himp : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ),
          stairOk6Fast b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true →
          stairOk6 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true := by
        intro b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 h
        have hd_pos : ∀ (bb : Bool) (s : ℕ), 1 ≤ s →
            (if bb then dScH3 s else 0) =
            (if bb && Nat.ble s 1 then 1 else 0) + 8 * (if bb && Nat.ble s 2 then 1 else 0) +
            64 * (if bb && Nat.ble s 3 then 1 else 0) + 512 * (if bb && Nat.ble s 4 then 1 else 0) +
            4096 * (if bb && Nat.ble s 5 then 1 else 0) := by
          intro bb s hsp; cases bb
          · rfl
          · match s with
            | 0 => omega
            | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
            | n + 6 =>
              have q1 : Nat.ble (n + 6) 1 = false := rfl
              have q2 : Nat.ble (n + 6) 2 = false := rfl
              have q3 : Nat.ble (n + 6) 3 = false := rfl
              have q4 : Nat.ble (n + 6) 4 = false := rfl
              have q5 : Nat.ble (n + 6) 5 = false := rfl
              simp [dScH3, q1, q2, q3, q4, q5]
        unfold stairOk6Fast at h; dsimp only at h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
        rcases h with ⟨⟨⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
        have hnz : ∀ (bb : Bool) (s : ℕ), (if bb then dScH3 s else 0) < 65536 → bb = true → 1 ≤ s := by
          intro bb s hlt' hb; subst hb; by_contra h0; have : s = 0 := by omega
          subst this; simp [dScH3] at hlt'
        have hp0 : b0 = true → 1 ≤ s0 := hnz b0 s0 (by omega)
        have hp1 : b1 = true → 1 ≤ s1 := hnz b1 s1 (by omega)
        have hp2 : b2 = true → 1 ≤ s2 := hnz b2 s2 (by omega)
        have hp3 : b3 = true → 1 ≤ s3 := hnz b3 s3 (by omega)
        have hp4 : b4 = true → 1 ≤ s4 := hnz b4 s4 (by omega)
        have hp5 : b5 = true → 1 ≤ s5 := hnz b5 s5 (by omega)
        have heq_t : ∀ (bb : Bool) (s : ℕ), (bb = true → 1 ≤ s) →
            (if bb then dScH3 s else 0) =
            (if bb && Nat.ble s 1 then 1 else 0) + 8 * (if bb && Nat.ble s 2 then 1 else 0) +
            64 * (if bb && Nat.ble s 3 then 1 else 0) + 512 * (if bb && Nat.ble s 4 then 1 else 0) +
            4096 * (if bb && Nat.ble s 5 then 1 else 0) := by
          intro bb s hp; cases bb; rfl; exact hd_pos true s (hp rfl)
        have h0_eq : ∀ (bb : Bool) (s : ℕ), (bb = true → 1 ≤ s) → (if bb = true ∧ s ≤ 0 then 1 else 0) = 0 := by
          intro bb s hp; split_ifs with h0
          · have := hp h0.1; omega
          · rfl
        rw [heq_t b0 s0 hp0, heq_t b1 s1 hp1, heq_t b2 s2 hp2,
            heq_t b3 s3 hp3, heq_t b4 s4 hp4, heq_t b5 s5 hp5] at h1 h2 h3 h4 h5
        simp only [Bool.and_eq_true, Nat.ble_eq] at h1 h2 h3 h4 h5
        have hite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
        have hadd6 : ∀ a0 a1 a2 a3 a4 a5 : ℕ, a0 ≤ 1 → a1 ≤ 1 → a2 ≤ 1 → a3 ≤ 1 → a4 ≤ 1 → a5 ≤ 1 →
            a0 + a1 + a2 + a3 + a4 + a5 ≤ 6 := by omega
        have hdec5 : ∀ c1 c2 c3 c4 c5 : ℕ, c1 ≤ 6 → c2 ≤ 6 → c3 ≤ 6 → c4 ≤ 6 → c5 ≤ 6 →
            (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) % 8 ≤ 1 →
            ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 8) % 8 ≤ 2 →
            ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 64) % 8 ≤ 3 →
            ((c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 512) % 8 ≤ 4 →
            (c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5) / 4096 ≤ 5 →
            c1 ≤ 1 ∧ c2 ≤ 2 ∧ c3 ≤ 3 ∧ c4 ≤ 4 ∧ c5 ≤ 5 := by omega
        let c1 := (if b0 = true ∧ s0 ≤ 1 then 1 else 0) + (if b1 = true ∧ s1 ≤ 1 then 1 else 0) +
                  (if b2 = true ∧ s2 ≤ 1 then 1 else 0) + (if b3 = true ∧ s3 ≤ 1 then 1 else 0) +
                  (if b4 = true ∧ s4 ≤ 1 then 1 else 0) + (if b5 = true ∧ s5 ≤ 1 then 1 else 0)
        let c2 := (if b0 = true ∧ s0 ≤ 2 then 1 else 0) + (if b1 = true ∧ s1 ≤ 2 then 1 else 0) +
                  (if b2 = true ∧ s2 ≤ 2 then 1 else 0) + (if b3 = true ∧ s3 ≤ 2 then 1 else 0) +
                  (if b4 = true ∧ s4 ≤ 2 then 1 else 0) + (if b5 = true ∧ s5 ≤ 2 then 1 else 0)
        let c3 := (if b0 = true ∧ s0 ≤ 3 then 1 else 0) + (if b1 = true ∧ s1 ≤ 3 then 1 else 0) +
                  (if b2 = true ∧ s2 ≤ 3 then 1 else 0) + (if b3 = true ∧ s3 ≤ 3 then 1 else 0) +
                  (if b4 = true ∧ s4 ≤ 3 then 1 else 0) + (if b5 = true ∧ s5 ≤ 3 then 1 else 0)
        let c4 := (if b0 = true ∧ s0 ≤ 4 then 1 else 0) + (if b1 = true ∧ s1 ≤ 4 then 1 else 0) +
                  (if b2 = true ∧ s2 ≤ 4 then 1 else 0) + (if b3 = true ∧ s3 ≤ 4 then 1 else 0) +
                  (if b4 = true ∧ s4 ≤ 4 then 1 else 0) + (if b5 = true ∧ s5 ≤ 4 then 1 else 0)
        let c5 := (if b0 = true ∧ s0 ≤ 5 then 1 else 0) + (if b1 = true ∧ s1 ≤ 5 then 1 else 0) +
                  (if b2 = true ∧ s2 ≤ 5 then 1 else 0) + (if b3 = true ∧ s3 ≤ 5 then 1 else 0) +
                  (if b4 = true ∧ s4 ≤ 5 then 1 else 0) + (if b5 = true ∧ s5 ≤ 5 then 1 else 0)
        have hc1 : c1 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
        have hc2 : c2 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
        have hc3 : c3 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
        have hc4 : c4 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
        have hc5 : c5 ≤ 6 := hadd6 _ _ _ _ _ _ (hite _) (hite _) (hite _) (hite _) (hite _) (hite _)
        have hsum :
            (((((if b0 = true ∧ s0 ≤ 1 then 1 else 0) + 8 * if b0 = true ∧ s0 ≤ 2 then 1 else 0) +
                  64 * if b0 = true ∧ s0 ≤ 3 then 1 else 0) + 512 * if b0 = true ∧ s0 ≤ 4 then 1 else 0) +
                4096 * if b0 = true ∧ s0 ≤ 5 then 1 else 0) +
            (((((if b1 = true ∧ s1 ≤ 1 then 1 else 0) + 8 * if b1 = true ∧ s1 ≤ 2 then 1 else 0) +
                  64 * if b1 = true ∧ s1 ≤ 3 then 1 else 0) + 512 * if b1 = true ∧ s1 ≤ 4 then 1 else 0) +
                4096 * if b1 = true ∧ s1 ≤ 5 then 1 else 0) +
            (((((if b2 = true ∧ s2 ≤ 1 then 1 else 0) + 8 * if b2 = true ∧ s2 ≤ 2 then 1 else 0) +
                  64 * if b2 = true ∧ s2 ≤ 3 then 1 else 0) + 512 * if b2 = true ∧ s2 ≤ 4 then 1 else 0) +
                4096 * if b2 = true ∧ s2 ≤ 5 then 1 else 0) +
            (((((if b3 = true ∧ s3 ≤ 1 then 1 else 0) + 8 * if b3 = true ∧ s3 ≤ 2 then 1 else 0) +
                  64 * if b3 = true ∧ s3 ≤ 3 then 1 else 0) + 512 * if b3 = true ∧ s3 ≤ 4 then 1 else 0) +
                4096 * if b3 = true ∧ s3 ≤ 5 then 1 else 0) +
            (((((if b4 = true ∧ s4 ≤ 1 then 1 else 0) + 8 * if b4 = true ∧ s4 ≤ 2 then 1 else 0) +
                  64 * if b4 = true ∧ s4 ≤ 3 then 1 else 0) + 512 * if b4 = true ∧ s4 ≤ 4 then 1 else 0) +
                4096 * if b4 = true ∧ s4 ≤ 5 then 1 else 0) +
            (((((if b5 = true ∧ s5 ≤ 1 then 1 else 0) + 8 * if b5 = true ∧ s5 ≤ 2 then 1 else 0) +
                  64 * if b5 = true ∧ s5 ≤ 3 then 1 else 0) + 512 * if b5 = true ∧ s5 ≤ 4 then 1 else 0) +
                4096 * if b5 = true ∧ s5 ≤ 5 then 1 else 0) =
            c1 + 8 * c2 + 64 * c3 + 512 * c4 + 4096 * c5 := by dsimp only [c1, c2, c3, c4, c5]; ring
        rw [hsum] at h1 h2 h3 h4 h5
        obtain ⟨o1, o2, o3, o4, o5⟩ := hdec5 c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 h1 h2 h3 h4 h5
        unfold stairOk6; dsimp only
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
        rw [h0_eq b0 s0 hp0, h0_eq b1 s1 hp1, h0_eq b2 s2 hp2,
            h0_eq b3 s3 hp3, h0_eq b4 s4 hp4, h0_eq b5 s5 hp5]
        exact ⟨⟨⟨⟨⟨by omega, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩
      exact himp _ _ _ _ _ _ _ _ _ _ _ _ hsf
    unfold stairOk6 at hs
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
    obtain ⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hs
    rw [card_filter, Fin.sum_univ_six]
    fin_cases b
    · simpa [Fin.val_zero] using le_of_eq hc0
    · simpa using hc1
    · simpa using hc2
    · simpa using hc3
    · simpa using hc4
    · simpa using hc5
  let cols : Fin 7 → Fin 7 := fun t =>
    if h : t.1 < 6 then (σ ⟨perm t.1, perm18_lt pid ⟨t.1, h⟩⟩).castSucc else 6
  have hcols_inj : Function.Injective cols := by
    intro t1 t2 heq
    by_cases h1 : t1.1 < 6 <;> by_cases h2 : t2.1 < 6
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have hσ := σ.injective (Fin.castSucc_injective 6 heq)
      have hp := perm18_inj pid ⟨t1.1, h1⟩ ⟨t2.1, h2⟩ (Fin.mk.inj hσ)
      exact Fin.ext (Fin.mk.inj hp)
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; have := (σ ⟨perm t1.1, perm18_lt pid ⟨t1.1, h1⟩⟩).2; omega)
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; have := (σ ⟨perm t2.1, perm18_lt pid ⟨t2.1, h2⟩⟩).2; omega)
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if h : t.1 < 6 then univ.filter fun v : Fin 13 => ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true
    else A6
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if h : t.1 < 6 then
      if hex : ∃ i : Fin 6, slotV i = v then
        base hex.choose + fut6 (a hex.choose) t.1 + bon hex.choose.1 (perm t.1)
      else 0
    else
      3 + (if v = vs then 1 else 0) +
        (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card
  have hmemA_big : ∀ (t : Fin 7) (ht : t.1 < 6) (i : Fin 6), slotV i ∈ A t ↔ bitAt (a i) t.1 = true := by
    intro t ht i
    simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hb⟩ => (hslot_inj hj) ▸ hb, fun hb => ⟨i, rfl, hb⟩⟩
  have hneed_eq : ∀ v : Fin 13,
      (univ.filter fun t : Fin 7 => v ∈ A t).card =
        if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = vs then 1 else 0) else 0 := by
    intro v
    by_cases hvP : v ∈ P
    · have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      obtain ⟨i, rfl⟩ := (hslot_mem v).mp hvP
      have hsplit : (univ.filter fun t : Fin 7 => slotV i ∈ A t) =
          (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t) ∪
          (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; by_cases ht : t.1 < 6
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr ⟨Fin.ext (by omega), h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hdisj : Disjoint (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t)
          (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) := disjoint_left.mpr fun t h1 h2 => by
        have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
      have hbig : (univ.filter fun t : Fin 7 => t.1 < 6 ∧ slotV i ∈ A t).card = need i := by
        rw [← hpop i, pop6_eq_card (a i) (ha_lt i)]
        refine card_bij (fun t ht => ⟨t.1, (mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
        · intro t ht; exact mem_filter.mpr ⟨mem_univ _, (hmemA_big t (mem_filter.mp ht).2.1 i).mp (mem_filter.mp ht).2.2⟩
        · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro t ht; exact ⟨t.castSucc, mem_filter.mpr ⟨mem_univ _, t.2, (hmemA_big t.castSucc t.2 i).mpr (mem_filter.mp ht).2⟩, Fin.ext rfl⟩
      have hlast : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t).card = if slotV i ∈ A6 then 1 else 0 := by
        by_cases h6 : slotV i ∈ A6
        · rw [if_pos h6]
          have : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) = {6} := by
            ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp [A, h6]⟩⟩
          rw [this, card_singleton]
        · rw [if_neg h6]
          have : (univ.filter fun t : Fin 7 => t = 6 ∧ slotV i ∈ A t) = ∅ := by
            ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            rintro ⟨rfl, h⟩; exact h6 (by simpa [A] using h)
          rw [this, card_empty]
      rw [hsplit, card_union_of_disjoint hdisj, hbig, hlast, if_pos hd3v, hneed i]
    · have hgt : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [if_neg hgt, card_eq_zero, filter_eq_empty_iff]
      intro t _ hvt
      by_cases ht : t.1 < 6
      · simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt
        obtain ⟨i, hiv, _⟩ := hvt; exact hvP ((hslot_mem v).mpr ⟨i, hiv⟩)
      · simp only [A, ht, ↓reduceDIte] at hvt; exact hvP (hA6_sub hvt)
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun B v hv => (hS (c3 B) v).mpr ⟨B, rfl, hv⟩) cols hcols_inj vs A hneed_eq score ?_ ?_
  · intro t v hvt
    by_cases ht : t.1 < 6
    · simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt
      obtain ⟨i, rfl, hbit⟩ := hvt
      have hvP : slotV i ∈ P := (hslot_mem (slotV i)).mpr ⟨i, rfl⟩
      have hd3v : d3 (slotV i) ≤ 2 := (mem_filter.mp hvP).2
      have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
      have hch : hhex.choose = i := hslot_inj hhex.choose_spec
      have hsc_eq : score t (slotV i) = base i + fut6 (a i) t.1 + bon i.1 (perm t.1) := by
        simp only [score, ht, ↓reduceDIte, hhex, hch]
      have hvt' : slotV i ∈ A t := (hmemA_big t ht i).mpr hbit
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) (slotV i) (hneed_eq (slotV i)) t hvt'
      rw [if_pos hd3v] at hpf
      have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card <
          7 - 2 * d3 (slotV i) - (if slotV i = vs then 1 else 0) := by
        have hEq := hneed_eq (slotV i); rw [if_pos hd3v] at hEq; rw [← hEq]
        refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, hvt'⟩, ?_⟩)
        · intro t' ht'; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩
        · intro ht'; have := (mem_filter.mp ht').2.1; omega
      have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t').card =
          fut6 (a i) t.1 + if slotV i ∈ A6 then 1 else 0 := by
        rw [fut6_eq_card (a i) (ha_lt i) ⟨t.1, ht⟩]
        have hu : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ slotV i ∈ A t') =
            (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') ∪
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') := by
          ext t'; simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro h; by_cases ht' : t'.1 < 6
            · exact Or.inl ⟨ht', h⟩
            · exact Or.inr ⟨Fin.ext (by omega), h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hdisj : Disjoint (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t')
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') := disjoint_left.mpr fun t' h1 h2 => by
          have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
        rw [hu, card_union_of_disjoint hdisj]; congr 1
        · refine card_bij (fun t' ht' => ⟨t'.1, (mem_filter.mp ht').2.1⟩) ?_ ?_ ?_
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact mem_filter.mpr ⟨mem_univ _, h.2.1, (hmemA_big t' h.1 i).mp h.2.2⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact ⟨t'.castSucc, mem_filter.mpr ⟨mem_univ _, t'.2, h.1, (hmemA_big t'.castSucc t'.2 i).mpr h.2⟩, Fin.ext rfl⟩
        · by_cases h6 : slotV i ∈ A6
          · rw [if_pos h6]
            have h1 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') = {6} := by
              ext t'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp; omega, by subst h; simp [A, h6]⟩⟩
            rw [h1, card_singleton]
          · rw [if_neg h6]
            have h0 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ slotV i ∈ A t') = ∅ := by
              ext t'; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨rfl, _, h⟩; exact h6 (by simpa [A] using h)
            rw [h0, card_empty]
      let c_idx : Fin 6 := ⟨perm t.1, perm18_lt pid ⟨t.1, ht⟩⟩
      have hcols_t : cols t = (σ c_idx).castSucc := by simp only [cols, ht, ↓reduceDIte, c_idx]
      have hvnotS : slotV i ∉ S (σ c_idx).castSucc := by
        have hfb := ha_disj i ⟨t.1, ht⟩ hbit
        have hbu := hu_bit i c_idx
        change bitAt (u i) (perm t.1) = decide (slotV i ∈ S (σ c_idx).castSucc) at hbu
        rw [hbu] at hfb; exact of_decide_eq_false hfb
      have hSc6 : (S (σ c_idx).castSucc).card = 6 := by rw [hScard]; exact if_pos (σ c_idx).2
      have hlb := avail_lb_hit L hsize hlin hcov hb3 (S (σ c_idx).castSucc) (slotV i) hvnotS
      have hbon_i := hbon i c_idx hvnotS
      have hbase_i := hbase i
      rw [hcols_t, hsc_eq, hpf, hfut_eq, hbase_i]; rw [hSc6] at hlb
      rw [hfut_eq] at hfut_lt
      dsimp only [d3, L3, c_idx] at *
      by_cases hvs : slotV i = vs
      · rw [if_pos hvs] at hfut_lt ⊢
        by_cases ha6 : slotV i ∈ A6
        · rw [if_pos ha6] at hfut_lt ⊢
          by_cases hi0 : i = 0
          · rw [if_pos hi0] at hbon_i ⊢; omega
          · rw [if_neg hi0] at hbon_i ⊢; omega
        · rw [if_neg ha6] at hfut_lt ⊢
          by_cases hi0 : i = 0
          · rw [if_pos hi0] at hbon_i ⊢; omega
          · rw [if_neg hi0] at hbon_i ⊢; omega
      · rw [if_neg hvs] at hfut_lt ⊢
        by_cases ha6 : slotV i ∈ A6
        · rw [if_pos ha6] at hfut_lt ⊢
          by_cases hi0 : i = 0
          · rw [if_pos hi0] at hbon_i ⊢; omega
          · rw [if_neg hi0] at hbon_i ⊢; omega
        · rw [if_neg ha6] at hfut_lt ⊢
          by_cases hi0 : i = 0
          · rw [if_pos hi0] at hbon_i ⊢; omega
          · rw [if_neg hi0] at hbon_i ⊢; omega
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      have hvA6 : v ∈ A6 := by simpa [A] using hvt
      have hvP : v ∈ P := hA6_sub hvA6
      have hvnot6 : v ∉ S 6 := disjoint_right.mp hdisj6 hvA6
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hcols6 : cols 6 = 6 := by simp [cols]
      have hS6c : (S 6).card = 3 := by rw [hScard]; simp
      have hlb := avail_lb_hit L hsize hlin hcov hb3 (S 6) v hvnot6
      rw [hS6c] at hlb
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) v (hneed_eq v) 6 hvt
      rw [if_pos hd3v] at hpf
      have hfut0 : (univ.filter fun t' : Fin 7 => (6 : Fin 7).1 < t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h; have := t'.2; simp at h; omega
      rw [hfut0, Nat.sub_zero] at hpf
      have hsc6 : score 6 v = 3 + (if v = vs then 1 else 0) +
          (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card := by simp [score]
      rw [hcols6, hsc6, hpf]; dsimp only [d3, L3] at *
      by_cases hvs : v = vs
      · rw [if_pos hvs]; omega
      · rw [if_neg hvs]; omega
  · intro t b
    by_cases ht : t.1 < 6
    · by_cases hb : b < 6
      · have hbij : ((A t).filter fun v => score t v ≤ b).card =
            (univ.filter fun i : Fin 6 => bitAt (a i) t.1 = true ∧
              base i + fut6 (a i) t.1 + bon i.1 (perm t.1) ≤ b).card := by
          refine (card_bij (fun i _ => slotV i) ?_ ?_ ?_).symm
          · intro i hi
            obtain ⟨hbit, hsc⟩ := (mem_filter.mp hi).2
            have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
            have hch : hhex.choose = i := hslot_inj hhex.choose_spec
            refine mem_filter.mpr ⟨(hmemA_big t ht i).mpr hbit, ?_⟩
            simp only [score, ht, ↓reduceDIte, hhex, hch]; exact hsc
          · intro i1 _ i2 _ h; exact hslot_inj h
          · intro v hv
            have hvA := (mem_filter.mp hv).1
            have hsc := (mem_filter.mp hv).2
            simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvA
            obtain ⟨i, rfl, hbit⟩ := hvA
            have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
            have hch : hhex.choose = i := hslot_inj hhex.choose_spec
            simp only [score, ht, ↓reduceDIte, hhex, hch] at hsc
            exact ⟨i, mem_filter.mpr ⟨mem_univ _, hbit, hsc⟩, rfl⟩
        rw [hbij]; exact hstair_big ⟨t.1, ht⟩ ⟨b, hb⟩
      · have hcardA : (A t).card ≤ 6 := by
          have hsub : A t ⊆ univ.image slotV := fun v hv => by
            simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hv
            obtain ⟨i, rfl, _⟩ := hv; exact mem_image_of_mem slotV (mem_univ i)
          exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
        exact (card_le_card (filter_subset _ _)).trans (hcardA.trans (by omega))
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      have hAt : A 6 = A6 := by simp [A]
      have hsc : ∀ v, score 6 v = 3 + (if v = vs then 1 else 0) +
          (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card := fun v => by simp [score]
      simp only [hAt, hsc]
      by_cases hb : b < A6.card
      · exact hA6_stair ⟨b, hb⟩
      · exact (card_le_card (filter_subset _ _)).trans (by omega)

-- ============================================================================
-- Combinatorial structural lemmas for H3
-- ============================================================================

private lemma colors_of_v_card7 {L : Finset (Finset (Fin 13))}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (v : Fin 13) :
    (univ.filter fun c : Fin 7 => v ∈ S c).card =
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  refine (card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_).symm
  · intro b hb; exact mem_filter.mpr ⟨mem_univ _, (hS _ v).mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩
  · intro b1 hb1 b2 hb2 heq
    by_contra hne
    exact hc3 ⟨b1, (mem_filter.mp hb1).1⟩ ⟨b2, (mem_filter.mp hb2).1⟩
      (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ heq
  · intro c hc
    obtain ⟨A, hAc, hvA⟩ := (hS c v).mp (mem_filter.mp hc).2
    exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, hAc⟩

private lemma color_class_triples_disj7 {L3 : Finset (Finset (Fin 13))}
    (hL3_3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) :
    (∀ c : Fin 6, ∃ A B : ↑L3,
      c3 A = c.castSucc ∧ c3 B = c.castSucc ∧ Disjoint A.1 B.1 ∧ S c.castSucc = A.1 ∪ B.1) ∧
    (∃ A : ↑L3, c3 A = 6 ∧ S 6 = A.1) := by
  have hbiU : ∀ c : Fin 7, S c = (L3.attach.filter fun A => c3 A = c).biUnion (fun A => A.1) := fun c => by
    ext v; simp only [hS, mem_biUnion, mem_filter, mem_attach, true_and]
  have hdisj : ∀ c : Fin 7, Set.PairwiseDisjoint (↑(L3.attach.filter fun A => c3 A = c) : Set ↑L3) (fun A => A.1) := by
    intro c A hA B hB hne
    change Disjoint A.1 B.1
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    intro v hv; exact hc3 A B hne ⟨v, hv⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hcnt : ∀ c : Fin 7, (L3.attach.filter fun A => c3 A = c).card = if c.1 < 6 then 2 else 1 := fun c => by
    have h1 : (S c).card = ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := by
      rw [hbiU c, card_biUnion (hdisj c)]
    have h2 : ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card =
        3 * (L3.attach.filter fun A => c3 A = c).card := by
      calc ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card
          = ∑ _A ∈ L3.attach.filter (fun A => c3 A = c), 3 := sum_congr rfl fun A _ => hL3_3 A.1 A.2
        _ = 3 * (L3.attach.filter fun A => c3 A = c).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hScard c, h2] at h1; split_ifs at h1 ⊢ <;> omega
  constructor
  · intro c
    have hc2 : (L3.attach.filter fun A => c3 A = c.castSucc).card = 2 := by rw [hcnt c.castSucc]; exact if_pos c.2
    obtain ⟨A, B, hne, heq⟩ := card_eq_two.mp hc2
    have hAm : A ∈ L3.attach.filter fun X => c3 X = c.castSucc := by rw [heq]; exact mem_insert_self A {B}
    have hBm : B ∈ L3.attach.filter fun X => c3 X = c.castSucc := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self B)
    refine ⟨A, B, (mem_filter.mp hAm).2, (mem_filter.mp hBm).2, hdisj c.castSucc hAm hBm hne, ?_⟩
    rw [hbiU c.castSucc, heq, biUnion_insert, singleton_biUnion]
  · have hc1 : (L3.attach.filter fun A => c3 A = 6).card = 1 := by rw [hcnt 6]; simp
    obtain ⟨A, heq⟩ := card_eq_one.mp hc1
    have hAm : A ∈ L3.attach.filter fun X => c3 X = 6 := by rw [heq]; exact mem_singleton_self A
    exact ⟨A, (mem_filter.mp hAm).2, by rw [hbiU 6, heq, singleton_biUnion]⟩

private lemma inter_big_colors_le4 {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (c1 c2 : Fin 6) (hne : c1 ≠ c2) : (S c1.castSucc ∩ S c2.castSucc).card ≤ 4 := by
  have ht := (color_class_triples_disj7
    (fun b hb => le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2) c3 hc3 S hS hScard).1
  obtain ⟨A1, B1, hA1, hB1, _, hS1⟩ := ht c1
  obtain ⟨A2, B2, hA2, hB2, _, hS2⟩ := ht c2
  have hne_c : c1.castSucc ≠ c2.castSucc := fun h => hne (Fin.castSucc_injective 6 h)
  have h1 : (A1.1 ∩ A2.1).card ≤ 1 := hlin A1.1 (mem_filter.mp A1.2).1 A2.1 (mem_filter.mp A2.2).1
    (fun h => hne_c (hA1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA2)))
  have h2 : (A1.1 ∩ B2.1).card ≤ 1 := hlin A1.1 (mem_filter.mp A1.2).1 B2.1 (mem_filter.mp B2.2).1
    (fun h => hne_c (hA1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hB2)))
  have h3 : (B1.1 ∩ A2.1).card ≤ 1 := hlin B1.1 (mem_filter.mp B1.2).1 A2.1 (mem_filter.mp A2.2).1
    (fun h => hne_c (hB1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA2)))
  have h4 : (B1.1 ∩ B2.1).card ≤ 1 := hlin B1.1 (mem_filter.mp B1.2).1 B2.1 (mem_filter.mp B2.2).1
    (fun h => hne_c (hB1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hB2)))
  have hsub : S c1.castSucc ∩ S c2.castSucc ⊆ (A1.1 ∩ A2.1) ∪ (A1.1 ∩ B2.1) ∪ ((B1.1 ∩ A2.1) ∪ (B1.1 ∩ B2.1)) := by
    rw [hS1, hS2]; intro x hx; simp only [mem_inter, mem_union] at hx ⊢
    rcases hx with ⟨hA | hB, hC | hD⟩
    · exact Or.inl (Or.inl ⟨hA, hC⟩)
    · exact Or.inl (Or.inr ⟨hA, hD⟩)
    · exact Or.inr (Or.inl ⟨hB, hC⟩)
    · exact Or.inr (Or.inr ⟨hB, hD⟩)
  calc (S c1.castSucc ∩ S c2.castSucc).card
      ≤ ((A1.1 ∩ A2.1) ∪ (A1.1 ∩ B2.1) ∪ ((B1.1 ∩ A2.1) ∪ (B1.1 ∩ B2.1))).card := card_le_card hsub
    _ ≤ ((A1.1 ∩ A2.1) ∪ (A1.1 ∩ B2.1)).card + ((B1.1 ∩ A2.1) ∪ (B1.1 ∩ B2.1)).card := card_union_le _ _
    _ ≤ (A1.1 ∩ A2.1).card + (A1.1 ∩ B2.1).card + ((B1.1 ∩ A2.1).card + (B1.1 ∩ B2.1).card) :=
        Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ 4 := by omega

private lemma triple_nb_card {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (x : Fin 13) :
    (((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).biUnion fun b => b.erase x).card =
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  rw [card_biUnion]
  · calc ∑ b ∈ L3.filter fun b => x ∈ b, (b.erase x).card
        = ∑ _b ∈ L3.filter fun b => x ∈ b, 2 := sum_congr rfl fun b hb => by
            have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
            have hb3' : b.card = 3 := le_antisymm (hb3 b hbL) (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2, hb3']
      _ = 2 * (L3.filter fun b => x ∈ b).card := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro b1 hb1 b2 hb2 hne
    change Disjoint (b1.erase x) (b2.erase x)
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := mem_erase.mp (mem_inter.mp hy).1
    have h2 := mem_erase.mp (mem_inter.mp hy).2
    have hpair : ({x, y} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1.2, h2.2⟩))
    have hle := hlin b1 (mem_filter.mp (mem_filter.mp hb1).1).1 b2 (mem_filter.mp (mem_filter.mp hb2).1).1 hne
    have hge := card_le_card hpair; rw [card_pair h1.1.symm] at hge; omega

private lemma hit_symm_sum {L : Finset (Finset (Fin 13))} (A B : Finset (Fin 13)) :
    ∑ v ∈ A, ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ B).card =
    ∑ x ∈ B, ((((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).biUnion fun b => b.erase x) ∩ A).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let adj : Fin 13 → Fin 13 → Prop := fun u w => w ∈ ((L3.filter fun b => u ∈ b).biUnion fun b => b.erase u)
  have hadj_symm : ∀ u w, adj u w ↔ adj w u := fun u w => by
    simp only [adj, mem_biUnion, mem_filter, mem_erase]
    constructor
    · rintro ⟨b, ⟨hbL3, hub⟩, hwu, hwb⟩; exact ⟨b, ⟨hbL3, hwb⟩, hwu.symm, hub⟩
    · rintro ⟨b, ⟨hbL3, hwb⟩, huw, hub⟩; exact ⟨b, ⟨hbL3, hub⟩, huw.symm, hwb⟩
  have hL : ∀ v, ((((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ B).card) =
      ∑ x ∈ B, if adj v x then 1 else 0 := fun v => by
    rw [← card_filter]; congr 1; ext x; simp only [mem_inter, mem_filter, and_comm]; rfl
  have hR : ∀ x, ((((L3.filter fun b => x ∈ b).biUnion fun b => b.erase x) ∩ A).card) =
      ∑ v ∈ A, if adj v x then 1 else 0 := fun x => by
    rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter, and_comm]; exact and_congr_right fun _ => hadj_symm x v
  change ∑ v ∈ A, (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ B).card =
    ∑ x ∈ B, (((L3.filter fun b => x ∈ b).biUnion fun b => b.erase x) ∩ A).card
  simp only [hL, hR]; exact sum_comm

private lemma disjoint_S_hit_sum {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (P Sc : Finset (Fin 13)) (hP6 : P.card = 6) (hSc6 : Sc.card = 6) (hdisj : Disjoint Sc P)
    (hP_def : P = univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2)
    (hn3_le1 : ((univ \ P).filter fun x : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card = 3).card ≤ 1) :
    10 ≤ ∑ v ∈ P, ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ Sc).card ∧
    (((univ \ P).filter fun x : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card = 3).card = 0 →
      12 ≤ ∑ v ∈ P, ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ Sc).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let N : Fin 13 → Finset (Fin 13) := fun x => (L3.filter fun b => x ∈ b).biUnion fun b => b.erase x
  have hSc_sub_H : Sc ⊆ univ \ P := fun x hx => mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp hdisj hx⟩
  have hH_card : (univ \ P).card = 7 := by rw [card_sdiff_of_subset (subset_univ P), hP6, card_univ, Fintype.card_fin]
  have hx_lb : ∀ x ∈ Sc, d3 x = 4 → 2 ≤ (N x ∩ P).card := fun x hx hdx4 => by
    have hNx : (N x).card = 8 := by rw [triple_nb_card hlin hb3 x]; dsimp only [d3, L3] at hdx4; omega
    have hx_notN : x ∉ N x := fun h => by obtain ⟨_, _, he⟩ := mem_biUnion.mp h; exact (mem_erase.mp he).1 rfl
    have hsub : N x ⊆ (N x ∩ P) ∪ ((univ \ P).erase x) := fun y hy => by
      by_cases hyP : y ∈ P
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyP⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun heq => hx_notN (heq ▸ hy), mem_sdiff.mpr ⟨mem_univ y, hyP⟩⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [hNx, card_erase_of_mem (hSc_sub_H hx), hH_card] at hle; omega
  rw [hit_symm_sum]
  have hSc_d3 : ∀ x ∈ Sc, d3 x = 3 ∨ d3 x = 4 := fun x hx => by
    have hxnotP : x ∉ P := disjoint_left.mp hdisj hx
    have hge3 : 3 ≤ d3 x := by rw [hP_def] at hxnotP; have := mt (fun h => mem_filter.mpr ⟨mem_univ x, h⟩) hxnotP; dsimp only [d3, L3] at *; omega
    have hle4 := hd4 x; dsimp only [d3, L3] at *; omega
  let S3 := Sc.filter fun x => d3 x = 3
  let S4 := Sc.filter fun x => d3 x = 4
  have hS3_le : S3.card ≤ ((univ \ P).filter fun x => d3 x = 3).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨hSc_sub_H (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have hS4_card : S4.card = 6 - S3.card := by
    have hsp : Sc = S3 ∪ S4 := by
      ext x; simp only [S3, S4, mem_union, mem_filter]
      exact ⟨fun hx => by rcases hSc_d3 x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩,
        fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    have hd : Disjoint S3 S4 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have := congrArg Finset.card hsp; rw [hSc6, card_union_of_disjoint hd] at this; omega
  have hge_2S4 : 2 * S4.card ≤ ∑ x ∈ Sc, (N x ∩ P).card := by
    calc 2 * S4.card = ∑ _x ∈ S4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S4, (N x ∩ P).card := sum_le_sum fun x hx => hx_lb x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ Sc, (N x ∩ P).card := sum_le_sum_of_subset (filter_subset _ _)
  dsimp only [N, d3, L3] at hge_2S4 hS3_le ⊢
  constructor
  · omega
  · intro h0; omega

private lemma checkAGe4_pick_two {u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 : ℕ}
    {bon : ℕ → ℕ → ℕ} {fbFn : ℕ → ℕ}
    (h : checkAGe4 u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 bon fbFn = true)
    (i1 i2 : Fin 6) (h1 : 1 ≤ i1.1) (h2 : 1 ≤ i2.1) (hne : i1 ≠ i2) :
    checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 i1.1 bon (fbFn (i1.1 - 1)) = true ∨
    checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 i2.1 bon (fbFn (i2.1 - 1)) = true := by
  unfold checkAGe4 at h; simp only [Nat.ble_eq] at h
  by_contra hboth; push_neg at hboth
  have hf1 : checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 i1.1 bon (fbFn (i1.1 - 1)) = false :=
    Bool.eq_false_iff.mpr hboth.1
  have hf2 : checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 i2.1 bon (fbFn (i2.1 - 1)) = false :=
    Bool.eq_false_iff.mpr hboth.2
  have hb : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have b1 := hb (checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 1 bon (fbFn 0))
  have b2 := hb (checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 2 bon (fbFn 1))
  have b3 := hb (checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 3 bon (fbFn 2))
  have b4 := hb (checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 4 bon (fbFn 3))
  have b5 := hb (checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 5 bon (fbFn 4))
  fin_cases i1 <;> fin_cases i2 <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1 h2 hf1 hf2 hne <;>
    try (first | omega | exact (hne rfl).elim)
  all_goals (try rw [hf1] at h; try rw [hf2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; omega)

private lemma checkAGe4_pick_other {u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 : ℕ}
    {bon : ℕ → ℕ → ℕ} {fbFn : ℕ → ℕ}
    (h : checkAGe4 u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 bon fbFn = true)
    (excl : Fin 6) (hexcl : 1 ≤ excl.1) :
    ∃ vs : Fin 6, 1 ≤ vs.1 ∧ vs ≠ excl ∧
      checkAOne u0 u1 u2 u3 u4 u5 d0 d1 d2 d3 d4 d5 vs.1 bon (fbFn (vs.1 - 1)) = true := by
  let a : Fin 6 := if excl = 1 then 2 else 1
  let b : Fin 6 := if excl = 3 then 4 else 3
  have ha1 : 1 ≤ a.1 := by dsimp only [a]; split_ifs <;> decide
  have hb1 : 1 ≤ b.1 := by dsimp only [b]; split_ifs <;> decide
  have hae : a ≠ excl := by dsimp only [a]; split_ifs with he; subst he; decide; exact Ne.symm he
  have hbe : b ≠ excl := by dsimp only [b]; split_ifs with he; subst he; decide; exact Ne.symm he
  have hab : a ≠ b := by dsimp only [a, b]; split_ifs <;> decide
  rcases checkAGe4_pick_two h a b ha1 hb1 hab with ha | hb
  · exact ⟨a, ha1, hae, ha⟩
  · exact ⟨b, hb1, hbe, hb⟩

-- Extract kernel specs from chkAAt / chkBAt
private lemma chkA_spec {k0 k1 k2 k3 k4 k5 : ℕ}
    (hk0 : k0 < 7) (h01 : (if Nat.beq k0 0 then 6 else 0) ≤ k1)
    (h12 : (if Nat.blt k1 6 then 6 else k1) ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (hk5 : k5 < 21)
    (hcw : cwValidH3 (cw0Of k0 + cwROf k1 + cwROf k2 + cwROf k3 + cwROf k4 + cwROf k5) (u0Of k0) = true)
    (h5p : has5Pair (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) = false)
    (hnw : isW01 k0 k1 k2 k3 k4 k5 = false) (hn1 : is1116 k0 k1 k2 k3 k4 k5 = false) :
    (if okAMain k0 k1 k2 k3 k4 k5 then true
     else Nat.beq ((cw0Of k0 + cwROf k1 + cwROf k2 + cwROf k3 + cwROf k4 + cwROf k5) % 16) 0 &&
          okAC0 k0 k1 k2 k3 k4 k5) = true := by
  have hA : chkAAt k0 = true := by
    rcases (show k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a_0_ok
    · exact a_1_ok
    · exact a_2_ok
    · exact a_3_ok
    · exact a_4_ok
    · exact a_5_ok
    · exact a_6_ok
  unfold chkAAt at hA
  let lo1 := if Nat.beq k0 0 then 6 else 0
  have hk1_lt : k1 < 21 := by
    have : k1 ≤ k2 := by cases hb : Nat.blt k1 6; rw [hb] at h12; simp at h12; omega; have := Nat.blt_eq.mp hb; rw [hb] at h12; simp at h12; omega
    omega
  have h1 := allLt_spec (21 - lo1) _ hA (k1 - lo1) (by dsimp only [lo1]; omega)
  rw [show lo1 + (k1 - lo1) = k1 by dsimp only [lo1]; omega] at h1
  let lo2 := if Nat.blt k1 6 then 6 else k1
  have h2 := allLt_spec (21 - lo2) _ h1 (k2 - lo2) (by dsimp only [lo2]; cases hb : Nat.blt k1 6 <;> rw [hb] at h12 <;> simp at h12 ⊢ <;> omega)
  rw [show lo2 + (k2 - lo2) = k2 by dsimp only [lo2]; omega] at h2
  have h3 := allLt_spec (21 - k2) _ h2 (k3 - k2) (by omega)
  rw [show k2 + (k3 - k2) = k3 by omega] at h3
  have h4 := allLt_spec (21 - k3) _ h3 (k4 - k3) (by omega)
  rw [show k3 + (k4 - k3) = k4 by omega] at h4
  have h5 := allLt_spec (21 - k4) _ h4 (k5 - k4) (by omega)
  rw [show k4 + (k5 - k4) = k5 by omega] at h5
  unfold skipIf at h5; dsimp only at h5
  rw [hcw, h5p, hnw, hn1] at h5
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h5
  exact h5

private lemma chkB_spec {k0 k1 k2 k3 k4 k5 c1 c2 c3 : ℕ}
    (hk0_lo : 1 ≤ k0) (hk0_hi : k0 < 7) (hk1_lo : 6 ≤ k1)
    (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (hk5 : k5 < 21)
    (hcw : cwValidB (cw0Of k0 + cwROf k1 + cwROf k2 + cwROf k3 + cwROf k4 + cwROf k5) k0 = true)
    (h5p : has5Pair (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) = false)
    (hc12 : c1 < c2) (hc23 : c2 < c3) (hc3_lt : c3 < 6)
    (hne1 : c1 ≠ k0 - 1) (hne2 : c2 ≠ k0 - 1) (hne3 : c3 ≠ k0 - 1) :
    (if isBC0 k0 k1 k2 k3 k4 k5 then allLt 5 fun w0m => okBC0One k0 k1 k2 k3 k4 k5 c1 c2 c3 w0m
     else okBOne k0 k1 k2 k3 k4 k5 c1 c2 c3) = true := by
  have hB : chkBAt k0 = true := by
    rcases (show k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact b_1_ok
    · exact b_2_ok
    · exact b_3_ok
    · exact b_4_ok
    · exact b_5_ok
    · exact b_6_ok
  unfold chkBAt at hB
  have h1 := allLt_spec 15 _ hB (k1 - 6) (by omega)
  rw [show 6 + (k1 - 6) = k1 by omega] at h1
  have h2 := allLt_spec (21 - k1) _ h1 (k2 - k1) (by omega)
  rw [show k1 + (k2 - k1) = k2 by omega] at h2
  have h3 := allLt_spec (21 - k2) _ h2 (k3 - k2) (by omega)
  rw [show k2 + (k3 - k2) = k3 by omega] at h3
  have h4 := allLt_spec (21 - k3) _ h3 (k4 - k3) (by omega)
  rw [show k3 + (k4 - k3) = k4 by omega] at h4
  have h5 := allLt_spec (21 - k4) _ h4 (k5 - k4) (by omega)
  rw [show k4 + (k5 - k4) = k5 by omega] at h5
  unfold skipIf at h5; dsimp only at h5
  rw [hcw, h5p] at h5; simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h5
  have q1 := allLt_spec 6 _ h5 c1 (by omega)
  rw [(nat_beq_eq_false c1 (k0 - 1)).mpr hne1] at q1; simp only [Bool.false_eq_true, ↓reduceIte] at q1
  have q2 := allLt_spec (5 - c1) _ q1 (c2 - c1 - 1) (by omega)
  rw [show c1 + 1 + (c2 - c1 - 1) = c2 by omega] at q2
  rw [(nat_beq_eq_false c2 (k0 - 1)).mpr hne2] at q2; simp only [Bool.false_eq_true, ↓reduceIte] at q2
  have q3 := allLt_spec (5 - c2) _ q2 (c3 - c2 - 1) (by omega)
  rw [show c2 + 1 + (c3 - c2 - 1) = c3 by omega] at q3
  rw [(nat_beq_eq_false c3 (k0 - 1)).mpr hne3] at q3; simp only [Bool.false_eq_true, ↓reduceIte] at q3
  exact q3

-- ============================================================================
-- Main theorem for H2.R1.H3.R1.H3
-- ============================================================================

set_option maxHeartbeats 1600000 in
theorem h3_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro L
  dsimp only
  intro hsize hlin hcov hb3 hMcore hL3card _ hd4 _ ⟨c3, S, hc3, hS, hScard, hP6, hhall, hS6P_ne⟩
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N3 : Fin 13 → Finset (Fin 13) := fun v => (L3.filter fun b => v ∈ b).biUnion fun b => b.erase v
  -- 1. Degree deficit sum: ∑ (4 - d3 v) = 13 => every v ∈ P has d3 v ∈ {1, 2}, ≤ 1 in P has d3 = 1, ≤ 1 in H has d3 = 3
  have hsum_deg : ∑ v : Fin 13, d3 v = 39 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      simp only [d3, card_filter]; rw [sum_comm]
      exact sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext v; simp
    rw [h1]
    calc ∑ b ∈ L3, b.card = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2
      _ = 3 * L3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 39 := by rw [hL3card]
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 13 := by
    have h1 : ∑ v : Fin 13, (d3 v + (4 - d3 v)) = 52 := by
      calc ∑ v : Fin 13, (d3 v + (4 - d3 v)) = ∑ _v : Fin 13, 4 := sum_congr rfl fun v _ => by have := hd4 v; dsimp only [d3, L3] at *; omega
        _ = 52 := by rw [sum_const, card_univ, Fintype.card_fin]; rfl
    rw [sum_add_distrib, hsum_deg] at h1; omega
  have hdef_split : (∑ v ∈ P, (4 - d3 v)) + (∑ v ∈ univ \ P, (4 - d3 v)) = 13 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ P), hsum_def]
  have hdef_P_ge : 12 ≤ ∑ v ∈ P, (4 - d3 v) := by
    calc 12 = ∑ _v ∈ P, 2 := by rw [sum_const, smul_eq_mul, hP6]
      _ ≤ ∑ v ∈ P, (4 - d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
  have hd12_P : ∀ v ∈ P, d3 v = 1 ∨ d3 v = 2 := fun v hv => by
    have hle2 : d3 v ≤ 2 := (mem_filter.mp hv).2
    by_contra h0
    have hd0 : d3 v = 0 := by omega
    have hsp := add_sum_erase P (fun x => 4 - d3 x) hv
    have hrest : 10 ≤ ∑ x ∈ P.erase v, (4 - d3 x) := by
      calc 10 = ∑ _x ∈ P.erase v, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hP6]
        _ ≤ ∑ x ∈ P.erase v, (4 - d3 x) := sum_le_sum fun x hx => by have := (mem_filter.mp (mem_erase.mp hx).2).2; omega
    omega
  have hn1_P_le1 : (P.filter fun v => d3 v = 1).card ≤ 1 := by
    let P1 := P.filter fun v => d3 v = 1
    let P2 := P.filter fun v => d3 v = 2
    have hsp : P = P1 ∪ P2 := by
      ext v; simp only [P1, P2, mem_union, mem_filter]
      exact ⟨fun hv => by rcases hd12_P v hv with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩,
        fun h => by rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv⟩
    have hd : Disjoint P1 P2 := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsumP : ∑ v ∈ P, (4 - d3 v) = 3 * P1.card + 2 * P2.card := by
      rw [hsp, sum_union hd]
      have s1 : ∑ v ∈ P1, (4 - d3 v) = 3 * P1.card := by
        calc ∑ v ∈ P1, (4 - d3 v) = ∑ _v ∈ P1, 3 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
          _ = 3 * P1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have s2 : ∑ v ∈ P2, (4 - d3 v) = 2 * P2.card := by
        calc ∑ v ∈ P2, (4 - d3 v) = ∑ _v ∈ P2, 2 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
          _ = 2 * P2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [s1, s2]
    have hcardP : P1.card + P2.card = 6 := by rw [← card_union_of_disjoint hd, ← hsp, hP6]
    change P1.card ≤ 1; omega
  have hn3_H_le1 : ((univ \ P).filter fun x => d3 x = 3).card ≤ 1 := by
    calc ((univ \ P).filter fun x => d3 x = 3).card
        = ∑ _x ∈ (univ \ P).filter fun x => d3 x = 3, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ (univ \ P).filter fun x => d3 x = 3, (4 - d3 x) := sum_congr rfl fun x hx => by have := (mem_filter.mp hx).2; omega
      _ ≤ ∑ x ∈ univ \ P, (4 - d3 x) := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ 1 := by omega
  have hH_d34 : ∀ x ∈ univ \ P, d3 x = 3 ∨ d3 x = 4 := fun x hx => by
    have hnotP := (mem_sdiff.mp hx).2
    have hge3 : 3 ≤ d3 x := by have := mt (fun h => mem_filter.mpr ⟨mem_univ x, h⟩) hnotP; omega
    have hle4 := hd4 x; dsimp only [d3, L3] at *; omega
  -- 2. Structure of S 6 = {v0, q1, q2} with v0 ∈ P and q1, q2 ∈ H = univ \ P
  obtain ⟨T6, hT6c, hS6_eq⟩ := (color_class_triples_disj7
    (fun b hb => le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2) c3 hc3 S hS hScard).2
  obtain ⟨v0, hv0_inter⟩ := hS6P_ne
  have hv0S6 : v0 ∈ S 6 := (mem_inter.mp hv0_inter).1
  have hv0P : v0 ∈ P := (mem_inter.mp hv0_inter).2
  have hS6_card : (S 6).card = 3 := by rw [hScard 6]; simp
  have hS6_er_card : ((S 6).erase v0).card = 2 := by rw [card_erase_of_mem hv0S6, hS6_card]
  obtain ⟨q1, q2, hq12_ne, hS6_er_eq⟩ := card_eq_two.mp hS6_er_card
  have hq1S6 : q1 ∈ S 6 := (mem_erase.mp (hS6_er_eq ▸ mem_insert_self q1 {q2})).2
  have hq2S6 : q2 ∈ S 6 := (mem_erase.mp (hS6_er_eq ▸ mem_insert_of_mem (mem_singleton_self q2))).2
  have hv0q1 : v0 ≠ q1 := (mem_erase.mp (hS6_er_eq ▸ mem_insert_self q1 {q2})).1.symm
  have hv0q2 : v0 ≠ q2 := (mem_erase.mp (hS6_er_eq ▸ mem_insert_of_mem (mem_singleton_self q2))).1.symm
  have hS6_triple : S 6 = {v0, q1, q2} := by rw [← hS6_er_eq, insert_erase hv0S6]
  have hsum_S6_big : 6 ≤ ∑ x ∈ S 6, (d3 x - 1) := by
    have h1 : ∀ x ∈ S 6, (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).card = d3 x - 1 := fun x hx => by
      have htot := colors_of_v_card7 c3 hc3 S hS x
      have hsp : (univ.filter fun c : Fin 7 => x ∈ S c) =
          insert 6 ((univ.filter fun c : Fin 6 => x ∈ S c.castSucc).image Fin.castSucc) := by
        ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        cases c using Fin.lastCases with
        | last => exact ⟨fun _ => Or.inl rfl, fun _ => hx⟩
        | cast j => exact ⟨fun h => Or.inr ⟨j, h, rfl⟩, by rintro (h | ⟨j', hj', heq⟩); exact absurd h (Fin.castSucc_ne_last j); exact (Fin.castSucc_injective 6 heq) ▸ hj'⟩
      have hnot6 : (6 : Fin 7) ∉ (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).image Fin.castSucc := by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro j _ h; exact Fin.castSucc_ne_last j h
      have hcard := congrArg Finset.card hsp
      rw [htot, card_insert_of_notMem hnot6, card_image_of_injective _ (Fin.castSucc_injective 6)] at hcard
      dsimp only [d3, L3] at *; omega
    have hcov6 : (univ : Finset (Fin 6)) ⊆ (S 6).biUnion (fun x => univ.filter fun c : Fin 6 => x ∈ S c.castSucc) := by
      intro c _; obtain ⟨x, hx⟩ := hhall c
      exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).2⟩⟩
    calc 6 = (univ : Finset (Fin 6)).card := by rw [card_univ, Fintype.card_fin]
      _ ≤ ((S 6).biUnion fun x => univ.filter fun c : Fin 6 => x ∈ S c.castSucc).card := card_le_card hcov6
      _ ≤ ∑ x ∈ S 6, (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).card := card_biUnion_le
      _ = ∑ x ∈ S 6, (d3 x - 1) := sum_congr rfl h1
  have hS6_dsum : 9 ≤ d3 v0 + d3 q1 + d3 q2 := by
    have h1 : ∑ x ∈ S 6, (d3 x - 1) = (d3 v0 - 1) + (d3 q1 - 1) + (d3 q2 - 1) := by
      rw [hS6_triple, sum_insert (by simp [hv0q1, hv0q2]), sum_pair hq12_ne]; omega
    have hdv0_pos : 1 ≤ d3 v0 := by rcases hd12_P v0 hv0P with h | h <;> omega
    have hq1_pos : 1 ≤ d3 q1 := by
      have := colors_of_v_card7 c3 hc3 S hS q1
      have : 0 < (univ.filter fun c : Fin 7 => q1 ∈ S c).card := card_pos.mpr ⟨6, mem_filter.mpr ⟨mem_univ _, hq1S6⟩⟩
      dsimp only [d3, L3] at *; omega
    have hq2_pos : 1 ≤ d3 q2 := by
      have := colors_of_v_card7 c3 hc3 S hS q2
      have : 0 < (univ.filter fun c : Fin 7 => q2 ∈ S c).card := card_pos.mpr ⟨6, mem_filter.mpr ⟨mem_univ _, hq2S6⟩⟩
      dsimp only [d3, L3] at *; omega
    omega
  have hq1_notP : q1 ∉ P := fun h => by
    have := (mem_filter.mp hv0P).2; have := (mem_filter.mp h).2; have := hd4 q2; dsimp only [d3, L3] at *; omega
  have hq2_notP : q2 ∉ P := fun h => by
    have := (mem_filter.mp hv0P).2; have := (mem_filter.mp h).2; have := hd4 q1; dsimp only [d3, L3] at *; omega
  have hdisj_S6_Pev0 : Disjoint (S 6) (P.erase v0) := disjoint_left.mpr fun x hxS hxP => by
    rw [hS6_triple] at hxS; simp only [mem_insert, mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact (mem_erase.mp hxP).1 rfl
    · exact hq1_notP (mem_erase.mp hxP).2
    · exact hq2_notP (mem_erase.mp hxP).2
  -- Hall hit on v0: for every c : Fin 6 with v0 ∉ S c.castSucc, 1 ≤ (N3 v0 ∩ S c.castSucc).card
  have hhall_v0 : ∀ c : Fin 6, v0 ∉ S c.castSucc → 1 ≤ (N3 v0 ∩ S c.castSucc).card := fun c hvnot => by
    obtain ⟨q, hq⟩ := hhall c
    have hqS6 := (mem_inter.mp hq).1; have hqSc := (mem_inter.mp hq).2
    have hq_ne_v0 : q ≠ v0 := fun h => hvnot (h ▸ hqSc)
    exact card_pos.mpr ⟨q, mem_inter.mpr ⟨mem_biUnion.mpr ⟨T6.1, mem_filter.mpr ⟨T6.2, hS6_eq ▸ hv0S6⟩,
      mem_erase.mpr ⟨hq_ne_v0, hS6_eq ▸ hqS6⟩⟩, hqSc⟩⟩
  -- 3. Sort big colors Fin 6 by |P ∩ S c.castSucc| ascending via σ : Equiv.Perm (Fin 6)
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm 6 (fun c : Fin 6 => (P ∩ S c.castSucc).card)
  -- Sort P.erase v0 (size 5) into slots 1..5 by key = 128*(4 - d3 v) + u_v descending; slot 0 = v0!
  let u_of_v : Fin 13 → ℕ := fun v => mkMask6 (fun c : Fin 6 => v ∈ S (σ c).castSucc)
  let key_v : Fin 13 → ℕ := fun v => 128 * (4 - d3 v) + u_of_v v
  have hPev0_card : (P.erase v0).card = 5 := by rw [card_erase_of_mem hv0P, hP6]
  let eR := (P.erase v0).equivFinOfCardEq hPev0_card
  obtain ⟨π, hπ_anti⟩ := exists_antitone_perm 5 (fun i : Fin 5 => key_v (eR.symm i).1)
  let slotV : Fin 6 → Fin 13 := fun i =>
    if h : i.1 = 0 then v0 else (eR.symm (π ⟨i.1 - 1, by omega⟩)).1
  have hslot0 : slotV 0 = v0 := by simp [slotV]
  have hslot_ne0 : ∀ i : Fin 6, 1 ≤ i.1 → slotV i ∈ P.erase v0 := fun i hi => by
    simp only [slotV, show i.1 ≠ 0 by omega, ↓reduceDIte]; exact (eR.symm _).2
  have hslot_inj : Function.Injective slotV := fun a b hab => by
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; have h1 : slotV a = v0 := by simp only [slotV, ha, ↓reduceDIte]
      exact (mem_erase.mp (hslot_ne0 b (by omega))).1 (hab.symm.trans h1)
    · exfalso; have h1 : slotV b = v0 := by simp only [slotV, hb, ↓reduceDIte]
      exact (mem_erase.mp (hslot_ne0 a (by omega))).1 (hab.trans h1)
    · simp only [slotV, ha, hb, ↓reduceDIte] at hab
      have hmk := π.injective (eR.symm.injective (Subtype.ext hab))
      exact Fin.ext (by have := congrArg Fin.val hmk; dsimp only at this; omega)
  have hslot_mem : ∀ v, v ∈ P ↔ ∃ i : Fin 6, slotV i = v := fun v => by
    constructor
    · intro hv
      by_cases hv0' : v = v0
      · exact ⟨0, by rw [hslot0, hv0']⟩
      · let j := π.symm (eR ⟨v, mem_erase.mpr ⟨hv0', hv⟩⟩)
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        simp only [slotV, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        change (eR.symm (π j)).1 = v; simp [j]
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · have : i = 0 := Fin.ext hi; subst this; rw [hslot0]; exact hv0P
      · exact (mem_erase.mp (hslot_ne0 i (by omega))).2
  -- Extract canonical state indices k0 < 7, k1..k5 < 21
  have hu_lt64 : ∀ v, u_of_v v < 64 := fun v => by unfold u_of_v mkMask6; split_ifs <;> omega
  have hpop_v0 : pop6 (u_of_v v0) = d3 v0 - 1 := by
    rw [pop6_eq_card _ (hu_lt64 v0)]
    have h1 : (univ.filter fun c : Fin 6 => bitAt (u_of_v v0) c.1 = true).card =
        (univ.filter fun c : Fin 6 => v0 ∈ S c.castSucc).card := by
      refine card_bij (fun c _ => σ c) ?_ ?_ ?_
      · intro c hc; have hb := (mem_filter.mp hc).2
        rw [show bitAt (u_of_v v0) c.1 = decide (v0 ∈ S (σ c).castSucc) from bitAt_mkMask6 _ c] at hb
        exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hb⟩
      · intro a _ b _ h; exact σ.injective h
      · intro c hc; refine ⟨σ.symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply σ c⟩
        rw [show bitAt (u_of_v v0) (σ.symm c).1 = decide (v0 ∈ S (σ (σ.symm c)).castSucc) from bitAt_mkMask6 _ (σ.symm c),
          Equiv.apply_symm_apply]; exact decide_eq_true (mem_filter.mp hc).2
    rw [h1]
    have htot := colors_of_v_card7 c3 hc3 S hS v0
    have hsp : (univ.filter fun c : Fin 7 => v0 ∈ S c) =
        insert 6 ((univ.filter fun c : Fin 6 => v0 ∈ S c.castSucc).image Fin.castSucc) := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      cases c using Fin.lastCases with
      | last => exact ⟨fun _ => Or.inl rfl, fun _ => hv0S6⟩
      | cast j => exact ⟨fun h => Or.inr ⟨j, h, rfl⟩, by rintro (h | ⟨j', hj', heq⟩); exact absurd h (Fin.castSucc_ne_last j); exact (Fin.castSucc_injective 6 heq) ▸ hj'⟩
    have hnot6 : (6 : Fin 7) ∉ (univ.filter fun c : Fin 6 => v0 ∈ S c.castSucc).image Fin.castSucc := by
      simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]; intro j _ h; exact Fin.castSucc_ne_last j h
    have hcard := congrArg Finset.card hsp
    rw [htot, card_insert_of_notMem hnot6, card_image_of_injective _ (Fin.castSucc_injective 6)] at hcard
    dsimp only [d3, L3] at *; omega
  have hpop_rest : ∀ i : Fin 6, 1 ≤ i.1 → pop6 (u_of_v (slotV i)) = d3 (slotV i) := fun i hi => by
    rw [pop6_eq_card _ (hu_lt64 _)]
    have hnot6 : slotV i ∉ S 6 := disjoint_right.mp hdisj_S6_Pev0 (hslot_ne0 i hi)
    have htot := colors_of_v_card7 c3 hc3 S hS (slotV i)
    dsimp only [d3, L3]; rw [← htot]
    refine card_bij (fun c _ => (σ c).castSucc) ?_ ?_ ?_
    · intro c hc; have hb := (mem_filter.mp hc).2
      rw [show bitAt (u_of_v (slotV i)) c.1 = decide (slotV i ∈ S (σ c).castSucc) from bitAt_mkMask6 _ c] at hb
      exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hb⟩
    · intro a _ b _ h; exact σ.injective (Fin.castSucc_injective 6 h)
    · intro c hc
      cases c using Fin.lastCases with
      | last => exact absurd (mem_filter.mp hc).2 hnot6
      | cast j =>
        refine ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        rw [show bitAt (u_of_v (slotV i)) (σ.symm j).1 = decide (slotV i ∈ S (σ (σ.symm j)).castSucc) from bitAt_mkMask6 _ (σ.symm j),
          Equiv.apply_symm_apply]; exact decide_eq_true (mem_filter.mp hc).2
  obtain ⟨k0, hk0_lt, hk0_d, hk0_u⟩ := u0Of_match (d3 v0) (u_of_v v0) (hd12_P v0 hv0P) hpop_v0 (hu_lt64 v0)
  have hexR : ∀ i : Fin 5, ∃ k < 21, dROf k = d3 (slotV i.succ) ∧ uROf k = u_of_v (slotV i.succ) := fun i =>
    uROf_match (d3 (slotV i.succ)) (u_of_v (slotV i.succ))
      (hd12_P _ (mem_erase.mp (hslot_ne0 i.succ (by simp))).2)
      (hpop_rest i.succ (by simp)) (hu_lt64 _)
  let kR : Fin 5 → ℕ := fun i => (hexR i).choose
  have hkR_spec : ∀ i : Fin 5, kR i < 21 ∧ dROf (kR i) = d3 (slotV i.succ) ∧ uROf (kR i) = u_of_v (slotV i.succ) :=
    fun i => (hexR i).choose_spec
  let k1 := kR 0; let k2 := kR 1; let k3 := kR 2; let k4 := kR 3; let k5 := kR 4
  have hkR_mono : ∀ i j : Fin 5, i ≤ j → kR i ≤ kR j := fun i j hij => by
    refine uROf_key_anti (kR i) (kR j) (hkR_spec i).1 (hkR_spec j).1 ?_
    rw [(hkR_spec i).2.1, (hkR_spec i).2.2, (hkR_spec j).2.1, (hkR_spec j).2.2]
    have h1 := hπ_anti i j hij
    have heq_s : ∀ m : Fin 5, slotV m.succ = (eR.symm (π m)).1 := fun m => by
      simp only [slotV, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [heq_s i, heq_s j]; exact h1
  have hk01 : (if Nat.beq k0 0 then 6 else 0) ≤ k1 := by
    by_cases h0 : k0 = 0
    · rw [show Nat.beq k0 0 = true from Nat.beq_eq.mpr h0]; simp only [↓reduceIte]
      by_contra hlt6
      have hd0' : d3 v0 = 1 := by rw [← hk0_d, h0]; rfl
      have hd1' : d3 (slotV 1) = 1 := by
        have hspec := (hkR_spec 0).2.1; change dROf k1 = d3 (slotV 1) at hspec
        rw [← hspec]; unfold dROf
        rw [show Nat.blt k1 6 = true from Nat.blt_eq.mpr (by omega)]; rfl
      have hne01 : v0 ≠ slotV 1 := (mem_erase.mp (hslot_ne0 1 (by decide))).1.symm
      have hsub : ({v0, slotV 1} : Finset (Fin 13)) ⊆ P.filter fun v => d3 v = 1 :=
        insert_subset (mem_filter.mpr ⟨hv0P, hd0'⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_erase.mp (hslot_ne0 1 (by decide))).2, hd1'⟩))
      have := card_le_card hsub; rw [card_pair hne01] at this; omega
    · rw [(nat_beq_eq_false k0 0).mpr h0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  have hk12 : (if Nat.blt k1 6 then 6 else k1) ≤ k2 := by
    by_cases h1 : k1 < 6
    · rw [show Nat.blt k1 6 = true from Nat.blt_eq.mpr h1]; simp only [↓reduceIte]
      by_contra hlt6
      have hd1' : d3 (slotV 1) = 1 := by
        have hspec := (hkR_spec 0).2.1; change dROf k1 = d3 (slotV 1) at hspec
        rw [← hspec]; unfold dROf; rw [Nat.blt_eq.mpr h1]; rfl
      have hd2' : d3 (slotV 2) = 1 := by
        have hspec := (hkR_spec 1).2.1; change dROf k2 = d3 (slotV 2) at hspec
        rw [← hspec]; unfold dROf; rw [Nat.blt_eq.mpr (by omega)]; rfl
      have hne12 : slotV 1 ≠ slotV 2 := fun h => by have := congrArg Fin.val (hslot_inj h); omega
      have hsub : ({slotV 1, slotV 2} : Finset (Fin 13)) ⊆ P.filter fun v => d3 v = 1 :=
        insert_subset (mem_filter.mpr ⟨(mem_erase.mp (hslot_ne0 1 (by decide))).2, hd1'⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_erase.mp (hslot_ne0 2 (by decide))).2, hd2'⟩))
      have := card_le_card hsub; rw [card_pair hne12] at this; omega
    · have hf : Nat.blt k1 6 = false := by cases hb : Nat.blt k1 6; rfl; have := Nat.blt_eq.mp hb; omega
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hkR_mono 0 1 (by decide)
  have hk23 : k2 ≤ k3 := hkR_mono 1 2 (by decide)
  have hk34 : k3 ≤ k4 := hkR_mono 2 3 (by decide)
  have hk45 : k4 ≤ k5 := hkR_mono 3 4 (by decide)
  let uArr : Fin 6 → ℕ := fun i => match i.1 with
    | 0 => u0Of k0 | 1 => uROf k1 | 2 => uROf k2 | 3 => uROf k3 | 4 => uROf k4 | _ => uROf k5
  let dArr : Fin 6 → ℕ := fun i => match i.1 with
    | 0 => d0Of k0 | 1 => dROf k1 | 2 => dROf k2 | 3 => dROf k3 | 4 => dROf k4 | _ => dROf k5
  have huArr_eq : ∀ i : Fin 6, uArr i = u_of_v (slotV i) := fun i => by
    fin_cases i
    · change u0Of k0 = u_of_v (slotV 0); rw [hslot0, hk0_u]
    · exact (hkR_spec 0).2.2
    · exact (hkR_spec 1).2.2
    · exact (hkR_spec 2).2.2
    · exact (hkR_spec 3).2.2
    · exact (hkR_spec 4).2.2
  have hdArr_eq : ∀ i : Fin 6, dArr i = d3 (slotV i) := fun i => by
    fin_cases i
    · change d0Of k0 = d3 (slotV 0); rw [hslot0, hk0_d]
    · exact (hkR_spec 0).2.1
    · exact (hkR_spec 1).2.1
    · exact (hkR_spec 2).2.1
    · exact (hkR_spec 3).2.1
    · exact (hkR_spec 4).2.1
  have hu_bit : ∀ (i c : Fin 6), bitAt (uArr i) c.1 = decide (slotV i ∈ S (σ c).castSucc) := fun i c => by
    rw [huArr_eq i]; exact bitAt_mkMask6 _ c
  -- Column counts & cw packing
  have hcol_cnt : ∀ c : Fin 6,
      (∑ i : Fin 6, if bitAt (uArr i) c.1 = true then 1 else 0) = (P ∩ S (σ c).castSucc).card := fun c => by
    rw [← card_filter]
    refine card_bij (fun i _ => slotV i) ?_ ?_ ?_
    · intro i hi
      have hb := (mem_filter.mp hi).2; rw [hu_bit i c] at hb
      exact mem_inter.mpr ⟨(hslot_mem _).mpr ⟨i, rfl⟩, of_decide_eq_true hb⟩
    · intro i1 _ i2 _ h; exact hslot_inj h
    · intro v hv
      obtain ⟨i, rfl⟩ := (hslot_mem v).mp (mem_inter.mp hv).1
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hu_bit i c]; exact decide_eq_true (mem_inter.mp hv).2⟩, rfl⟩
  let cw := cw0Of k0 + cwROf k1 + cwROf k2 + cwROf k3 + cwROf k4 + cwROf k5
  have hcw_eq : cw = (P ∩ S (σ 0).castSucc).card + 16 * (P ∩ S (σ 1).castSucc).card +
      256 * (P ∩ S (σ 2).castSucc).card + 4096 * (P ∩ S (σ 3).castSucc).card +
      65536 * (P ∩ S (σ 4).castSucc).card + 1048576 * (P ∩ S (σ 5).castSucc).card := by
    have c0' := hcol_cnt 0; have c1' := hcol_cnt 1; have c2' := hcol_cnt 2
    have c3' := hcol_cnt 3; have c4' := hcol_cnt 4; have c5' := hcol_cnt 5
    simp only [Fin.sum_univ_six] at c0' c1' c2' c3' c4' c5'
    change (if bitAt (u0Of k0) 0 = true then 1 else 0) + (if bitAt (uROf k1) 0 = true then 1 else 0) +
      (if bitAt (uROf k2) 0 = true then 1 else 0) + (if bitAt (uROf k3) 0 = true then 1 else 0) +
      (if bitAt (uROf k4) 0 = true then 1 else 0) + (if bitAt (uROf k5) 0 = true then 1 else 0) = _ at c0'
    change (if bitAt (u0Of k0) 1 = true then 1 else 0) + (if bitAt (uROf k1) 1 = true then 1 else 0) +
      (if bitAt (uROf k2) 1 = true then 1 else 0) + (if bitAt (uROf k3) 1 = true then 1 else 0) +
      (if bitAt (uROf k4) 1 = true then 1 else 0) + (if bitAt (uROf k5) 1 = true then 1 else 0) = _ at c1'
    change (if bitAt (u0Of k0) 2 = true then 1 else 0) + (if bitAt (uROf k1) 2 = true then 1 else 0) +
      (if bitAt (uROf k2) 2 = true then 1 else 0) + (if bitAt (uROf k3) 2 = true then 1 else 0) +
      (if bitAt (uROf k4) 2 = true then 1 else 0) + (if bitAt (uROf k5) 2 = true then 1 else 0) = _ at c2'
    change (if bitAt (u0Of k0) 3 = true then 1 else 0) + (if bitAt (uROf k1) 3 = true then 1 else 0) +
      (if bitAt (uROf k2) 3 = true then 1 else 0) + (if bitAt (uROf k3) 3 = true then 1 else 0) +
      (if bitAt (uROf k4) 3 = true then 1 else 0) + (if bitAt (uROf k5) 3 = true then 1 else 0) = _ at c3'
    change (if bitAt (u0Of k0) 4 = true then 1 else 0) + (if bitAt (uROf k1) 4 = true then 1 else 0) +
      (if bitAt (uROf k2) 4 = true then 1 else 0) + (if bitAt (uROf k3) 4 = true then 1 else 0) +
      (if bitAt (uROf k4) 4 = true then 1 else 0) + (if bitAt (uROf k5) 4 = true then 1 else 0) = _ at c4'
    change (if bitAt (u0Of k0) 5 = true then 1 else 0) + (if bitAt (uROf k1) 5 = true then 1 else 0) +
      (if bitAt (uROf k2) 5 = true then 1 else 0) + (if bitAt (uROf k3) 5 = true then 1 else 0) +
      (if bitAt (uROf k4) 5 = true then 1 else 0) + (if bitAt (uROf k5) 5 = true then 1 else 0) = _ at c5'
    have e0 := cw0Of_nibble k0 hk0_lt
    have e1 := cwROf_nibble k1 (hkR_spec 0).1; have e2 := cwROf_nibble k2 (hkR_spec 1).1
    have e3 := cwROf_nibble k3 (hkR_spec 2).1; have e4 := cwROf_nibble k4 (hkR_spec 3).1
    have e5 := cwROf_nibble k5 (hkR_spec 4).1
    dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; linarith
  have hcol_le6 : ∀ c : Fin 6, (P ∩ S (σ c).castSucc).card ≤ 6 := fun c =>
    (card_le_card (inter_subset_left (s₁ := P) (s₂ := S (σ c).castSucc))).trans (le_of_eq hP6)
  have hcol_lt6_if : ∀ c : Fin 6, bitAt (u0Of k0) c.1 = true ∨ (P ∩ S (σ c).castSucc).card < 6 := fun c => by
    by_cases h : v0 ∈ S (σ c).castSucc
    · left; have hb := hu_bit 0 c; rw [hslot0] at hb; change bitAt (u0Of k0) c.1 = _ at hb; rw [hb]; exact decide_eq_true h
    · right
      have hsub : P ∩ S (σ c).castSucc ⊆ P.erase v0 := fun x hx =>
        mem_erase.mpr ⟨fun heq => h (heq ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
      have := card_le_card hsub; rw [hPev0_card] at this; omega
  have hcw_val : cwValidH3 cw (u0Of k0) = true := by
    rw [hcw_eq]
    exact cwValidH3_pack _ _ _ _ _ _ _ (by have := hcol_le6 0; omega) (by have := hcol_le6 1; omega)
      (by have := hcol_le6 2; omega) (by have := hcol_le6 3; omega) (by have := hcol_le6 4; omega) (by have := hcol_le6 5; omega)
      (hσ_mono 0 1 (by decide)) (hσ_mono 1 2 (by decide)) (hσ_mono 2 3 (by decide))
      (hσ_mono 3 4 (by decide)) (hσ_mono 4 5 (by decide))
      (hcol_lt6_if 0) (hcol_lt6_if 1) (hcol_lt6_if 2) (hcol_lt6_if 3) (hcol_lt6_if 4) (hcol_lt6_if 5)
  have h5p_f : has5Pair (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) = false := by
    have haux : ∀ c1 c2 : Fin 6, c1 ≠ c2 →
        has5PairAux (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) c1.1 c2.1 = false := fun c1 c2 hne => by
      have hle4 := inter_big_colors_le4 hlin hb3 c3 hc3 S hS hScard (σ c1) (σ c2) (fun h => hne (σ.injective h))
      have hcnt : (∑ i : Fin 6, if (bitAt (uArr i) c1.1 && bitAt (uArr i) c2.1) = true then 1 else 0) ≤ 4 := by
        rw [← card_filter]
        refine (card_le_card_of_injOn slotV (fun i hi => ?_) (fun a _ b _ h => hslot_inj h)).trans hle4
        have hb := (mem_filter.mp hi).2; simp only [Bool.and_eq_true] at hb
        rw [hu_bit i c1] at hb; rw [hu_bit i c2] at hb
        exact mem_inter.mpr ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩
      rw [Fin.sum_univ_six] at hcnt
      change (if (bitAt (u0Of k0) c1.1 && bitAt (u0Of k0) c2.1) = true then 1 else 0) +
        (if (bitAt (uROf k1) c1.1 && bitAt (uROf k1) c2.1) = true then 1 else 0) +
        (if (bitAt (uROf k2) c1.1 && bitAt (uROf k2) c2.1) = true then 1 else 0) +
        (if (bitAt (uROf k3) c1.1 && bitAt (uROf k3) c2.1) = true then 1 else 0) +
        (if (bitAt (uROf k4) c1.1 && bitAt (uROf k4) c2.1) = true then 1 else 0) +
        (if (bitAt (uROf k5) c1.1 && bitAt (uROf k5) c2.1) = true then 1 else 0) ≤ 4 at hcnt
      unfold has5PairAux; cases hb : Nat.ble 5 _
      · rfl
      · have h5 := Nat.ble_eq.mp hb; dsimp only at h5; omega
    have hauxN : ∀ a b : ℕ, (ha : a < 6) → (hb : b < 6) → a ≠ b →
        has5PairAux (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5) a b = false :=
      fun a b ha hb hne => haux ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Fin.val h))
    unfold has5Pair
    rw [hauxN 0 1 (by decide) (by decide) (by decide), hauxN 0 2 (by decide) (by decide) (by decide),
      hauxN 0 3 (by decide) (by decide) (by decide), hauxN 0 4 (by decide) (by decide) (by decide),
      hauxN 0 5 (by decide) (by decide) (by decide), hauxN 1 2 (by decide) (by decide) (by decide),
      hauxN 1 3 (by decide) (by decide) (by decide), hauxN 1 4 (by decide) (by decide) (by decide),
      hauxN 1 5 (by decide) (by decide) (by decide), hauxN 2 3 (by decide) (by decide) (by decide),
      hauxN 2 4 (by decide) (by decide) (by decide), hauxN 2 5 (by decide) (by decide) (by decide),
      hauxN 3 4 (by decide) (by decide) (by decide), hauxN 3 5 (by decide) (by decide) (by decide),
      hauxN 4 5 (by decide) (by decide) (by decide)]; rfl
  -- Helper to close Subcase A given checkAGe4 and a Round-6-valid vs!
  have closeA_of_checkAGe4 : ∀ (bon : ℕ → ℕ → ℕ) (fbFn : ℕ → ℕ),
      (∀ (i c : Fin 6), slotV i ∉ S (σ c).castSucc → (if i = 0 then 1 else 0) + bon i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card) →
      checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
        (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5) bon fbFn = true →
      2 ≤ ∑ v ∈ P.erase v0, (N3 v ∩ S 6).card → False := fun bon fbFn hbon_ok hge4 hsum2 => by
    -- Find vs ∈ P.erase v0 (as Fin 6, 1 ≤ vs.1) passing BOTH Round 6 AND checkAOne!
    have hex_vs : ∃ vs_i : Fin 6, 1 ≤ vs_i.1 ∧
        checkAOne (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
          (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5) vs_i.1 bon (fbFn (vs_i.1 - 1)) = true ∧
        (∀ b : Fin (P.erase v0).card,
          ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1).card ≤ b.1) := by
      by_cases hge2 : ∃ u ∈ P.erase v0, 2 ≤ (N3 u ∩ S 6).card
      · obtain ⟨u, huP, hu2⟩ := hge2
        obtain ⟨iu, rfl⟩ := (hslot_mem u).mp (mem_erase.mp huP).2
        have hiu1 : 1 ≤ iu.1 := by by_contra h0; have : iu = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp huP).1 hslot0
        obtain ⟨vs_i, hvs1, hvs_ne, hchk_vs⟩ := checkAGe4_pick_other hge4 iu hiu1
        refine ⟨vs_i, hvs1, hchk_vs, fun b => ?_⟩
        have hb5 : b.1 < 5 := hPev0_card ▸ b.2
        rcases (show b.1 < 3 ∨ b.1 = 3 ∨ b.1 = 4 by omega) with hb3' | hb3' | hb4'
        · have hem : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v _ h; omega
          rw [hem, card_empty]; omega
        · have hsub : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) ⊆
              ((P.erase v0).erase (slotV iu)).erase (slotV vs_i) := fun v hv => by
            have h1 := (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2
            refine mem_erase.mpr ⟨fun heq => by subst heq; simp at h2; omega,
              mem_erase.mpr ⟨fun heq => by subst heq; omega, h1⟩⟩
          have hvs_mem : slotV vs_i ∈ (P.erase v0).erase (slotV iu) :=
            mem_erase.mpr ⟨fun h => hvs_ne (hslot_inj h), hslot_ne0 vs_i hvs1⟩
          have hcard := card_le_card hsub; rw [card_erase_of_mem hvs_mem, card_erase_of_mem huP] at hcard; omega
        · have hsub : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) ⊆
              (P.erase v0).erase (slotV iu) := fun v hv =>
            mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hv).2; subst heq; omega, (mem_filter.mp hv).1⟩
          have hcard := card_le_card hsub; rw [card_erase_of_mem huP] at hcard; omega
      · push_neg at hge2
        have hpos_ge2 : 2 ≤ ((P.erase v0).filter fun v => 1 ≤ (N3 v ∩ S 6).card).card := by
          have hle : ∑ v ∈ P.erase v0, (N3 v ∩ S 6).card ≤ ((P.erase v0).filter fun v => 1 ≤ (N3 v ∩ S 6).card).card := by
            calc ∑ v ∈ P.erase v0, (N3 v ∩ S 6).card
                ≤ ∑ v ∈ P.erase v0, if 1 ≤ (N3 v ∩ S 6).card then 1 else 0 := sum_le_sum fun v hv => by
                  have := hge2 v hv; split_ifs <;> omega
              _ = ((P.erase v0).filter fun v => 1 ≤ (N3 v ∩ S 6).card).card := by rw [card_filter]
          omega
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (show 1 < ((P.erase v0).filter fun v => 1 ≤ (N3 v ∩ S 6).card).card by omega)
        obtain ⟨i1, hi1⟩ := (hslot_mem u1).mp (mem_erase.mp (mem_filter.mp hu1).1).2
        obtain ⟨i2, hi2⟩ := (hslot_mem u2).mp (mem_erase.mp (mem_filter.mp hu2).1).2
        have h1_pos : 1 ≤ i1.1 := by by_contra h0; have : i1 = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp (mem_filter.mp hu1).1).1 (hi1.symm.trans hslot0)
        have h2_pos : 1 ≤ i2.1 := by by_contra h0; have : i2 = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp (mem_filter.mp hu2).1).1 (hi2.symm.trans hslot0)
        have hi12 : i1 ≠ i2 := fun h => hu12 (hi1.symm.trans ((congrArg slotV h).trans hi2))
        have hstair_of : ∀ (vs_i oth_i : Fin 6), vs_i ≠ oth_i → slotV vs_i ∈ P.erase v0 → slotV oth_i ∈ P.erase v0 →
            1 ≤ (N3 (slotV vs_i) ∩ S 6).card → 1 ≤ (N3 (slotV oth_i) ∩ S 6).card →
            ∀ b : Fin (P.erase v0).card,
              ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1).card ≤ b.1 :=
          fun vs_i oth_i hne hvsm hothm hvs1 hoth1 b => by
            have hb5 : b.1 < 5 := hPev0_card ▸ b.2
            rcases (show b.1 < 3 ∨ b.1 = 3 ∨ b.1 = 4 by omega) with hb3' | hb3' | hb4'
            · have hem : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v _ h; omega
              rw [hem, card_empty]; omega
            · have hsub : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) ⊆
                  ((P.erase v0).erase (slotV vs_i)).erase (slotV oth_i) := fun v hv => by
                have h1 := (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2
                refine mem_erase.mpr ⟨fun heq => by subst heq; omega,
                  mem_erase.mpr ⟨fun heq => by subst heq; simp at h2; omega, h1⟩⟩
              have hoth_er : slotV oth_i ∈ (P.erase v0).erase (slotV vs_i) :=
                mem_erase.mpr ⟨fun h => hne (hslot_inj h.symm), hothm⟩
              have hcard := card_le_card hsub; rw [card_erase_of_mem hoth_er, card_erase_of_mem hvsm] at hcard; omega
            · have hsub : ((P.erase v0).filter fun v => 3 + (if v = slotV vs_i then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) ⊆
                  (P.erase v0).erase (slotV vs_i) := fun v hv =>
                mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hv).2; subst heq; simp at this; omega, (mem_filter.mp hv).1⟩
              have hcard := card_le_card hsub; rw [card_erase_of_mem hvsm] at hcard; omega
        rcases checkAGe4_pick_two hge4 i1 i2 h1_pos h2_pos hi12 with h1 | h2
        · exact ⟨i1, h1_pos, h1, hstair_of i1 i2 hi12 (hi1 ▸ (mem_filter.mp hu1).1) (hi2 ▸ (mem_filter.mp hu2).1)
            (hi1 ▸ (mem_filter.mp hu1).2) (hi2 ▸ (mem_filter.mp hu2).2)⟩
        · exact ⟨i2, h2_pos, h2, hstair_of i2 i1 hi12.symm (hi2 ▸ (mem_filter.mp hu2).1) (hi1 ▸ (mem_filter.mp hu1).1)
            (hi2 ▸ (mem_filter.mp hu2).2) (hi1 ▸ (mem_filter.mp hu1).2)⟩
    obtain ⟨vs_i, hvs1, hchk_vs, hstair_vs⟩ := hex_vs
    unfold checkAOne at hchk_vs
    let needArr : Fin 6 → ℕ := fun i =>
      if i.1 = 0 then 7 - 2 * d0Of k0 else 6 - 2 * dArr i - (if Nat.beq i.1 vs_i.1 then 1 else 0)
    let baseArr : Fin 6 → ℕ := fun i =>
      if i.1 = 0 then 1 else 1 + (if Nat.beq i.1 vs_i.1 then 1 else 0)
    exact close_of_k7_checkSched L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard σ slotV hslot_inj hslot_mem
      (P.erase v0) (erase_subset v0 P) hdisj_S6_Pev0 (slotV vs_i) hstair_vs uArr needArr baseArr hu_bit
      (fun i => by
        by_cases hi0 : i.1 = 0
        · have hi' : i = 0 := Fin.ext hi0; subst hi'
          have hvnot : slotV 0 ∉ P.erase v0 := by rw [hslot0]; exact notMem_erase v0 P
          have hne_vs : slotV 0 ≠ slotV vs_i := fun h => by have := congrArg Fin.val (hslot_inj h); omega
          have hd0' := hdArr_eq 0; change d0Of k0 = ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV 0 ∈ b).card at hd0'
          simp only [needArr, Fin.val_zero, ↓reduceIte, hvnot, hne_vs, Nat.add_zero, Nat.sub_zero]; rw [hd0']
        · have hmem' : slotV i ∈ P.erase v0 := hslot_ne0 i (by omega)
          have heq_vs : (slotV i = slotV vs_i) ↔ Nat.beq i.1 vs_i.1 = true := by
            rw [Nat.beq_eq]; exact ⟨fun h => congrArg Fin.val (hslot_inj h), fun h => congrArg slotV (Fin.ext h)⟩
          have hdi : dArr i = ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card := hdArr_eq i
          have hd12 := hd12_P (slotV i) (mem_erase.mp hmem').2
          dsimp only [d3, L3] at hd12
          simp only [needArr, hi0, ↓reduceIte, hmem', heq_vs]; rw [hdi]
          by_cases hvs' : Nat.beq i.1 vs_i.1 = true <;> rcases hd12 with hd | hd <;>
            simp only [hvs', hd, Bool.false_eq_true, ↓reduceIte])
      (fun i => by
        by_cases hi0 : i.1 = 0
        · have hi' : i = 0 := Fin.ext hi0; subst hi'
          have hvnot : slotV 0 ∉ P.erase v0 := by rw [hslot0]; exact notMem_erase v0 P
          have hne_vs : slotV 0 ≠ slotV vs_i := fun h => by have := congrArg Fin.val (hslot_inj h); omega
          simp [baseArr, hvnot, hne_vs]
        · have hmem' : slotV i ∈ P.erase v0 := hslot_ne0 i (by omega)
          have hne0 : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
          have heq_vs : (slotV i = slotV vs_i) ↔ Nat.beq i.1 vs_i.1 = true := by
            rw [Nat.beq_eq]; exact ⟨fun h => congrArg Fin.val (hslot_inj h), fun h => congrArg slotV (Fin.ext h)⟩
          simp only [baseArr, hi0, ↓reduceIte, hmem', hne0, heq_vs, Nat.add_zero]; omega)
      bon (witOrFbA (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
            (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5) vs_i.1 bon (fbFn (vs_i.1 - 1)))
      hbon_ok hchk_vs
  -- ==========================================================================
  -- Branch on Subcase A (2 ≤ ∑_{v ∈ P \ {v0}} hit(v, 6)) vs Subcase B (≤ 1)
  -- ==========================================================================
  by_cases hSubA : 2 ≤ ∑ v ∈ P.erase v0, (N3 v ∩ S 6).card
  · -- Subcase A!
    by_cases hW01 : isW01 k0 k1 k2 k3 k4 k5 = true
    · -- Only 2 tuples: (6, 0, 6, 6, 6, 6) [kind=0] and (6, 6, 6, 6, 6, 7) [kind=1], both with cols[0]=cols[1]=cols[2]=0!
      unfold isW01 at hW01; simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hW01
      have hcols01 : (P ∩ S (σ 0).castSucc).card = 0 ∧ (P ∩ S (σ 1).castSucc).card = 0 := by
        have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
        have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
        rcases hW01 with ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ | ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩
        · have hcw_v : cw = 65536 * 4 + 1048576 * 6 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
          rw [hcw_eq] at hcw_v; omega
        · have hcw_v : cw = 4096 * 1 + 65536 * 4 + 1048576 * 6 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
          rw [hcw_eq] at hcw_v; omega
      have hdisj0 : Disjoint (S (σ 0).castSucc) P :=
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [inter_comm]; exact hcols01.1))
      have hdisj1 : Disjoint (S (σ 1).castSucc) P :=
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [inter_comm]; exact hcols01.2))
      have hsum0 := disjoint_S_hit_sum hlin hb3 hd4 P (S (σ 0).castSucc) hP6 (by rw [hScard]; exact if_pos (σ 0).2) hdisj0 rfl hn3_H_le1
      have hsum1 := disjoint_S_hit_sum hlin hb3 hd4 P (S (σ 1).castSucc) hP6 (by rw [hScard]; exact if_pos (σ 1).2) hdisj1 rfl hn3_H_le1
      have hv0_hit_le4 : ∀ c : Fin 6, (N3 v0 ∩ S (σ c).castSucc).card ≤ 4 := fun c => by
        have hN := triple_nb_card hlin hb3 v0
        have := card_le_card (inter_subset_left (s₁ := N3 v0) (s₂ := S (σ c).castSucc))
        have := (mem_filter.mp hv0P).2; dsimp only [N3, d3, L3] at *; omega
      rcases hW01 with ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ | ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩
      · -- kind = 0: k = (6, 0, 6, 6, 6, 6): slotV 1 has d3 = 1, S (σ 5) = P => N3 (slotV 1) ⊆ P => hit(slotV 1, 0/1) = 0!
        have hS5_eq_P : S (σ 5).castSucc = P := by
          have hc5_6 : (P ∩ S (σ 5).castSucc).card = 6 := by
            have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
            have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
            have hcw_v : cw = 65536 * 4 + 1048576 * 6 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
            rw [hcw_eq] at hcw_v; omega
          have hS5c : (S (σ 5).castSucc).card = 6 := by rw [hScard]; exact if_pos (σ 5).2
          have hsub : P ∩ S (σ 5).castSucc = P := eq_of_subset_of_card_le inter_subset_left (by rw [hP6, hc5_6])
          exact (eq_of_subset_of_card_le (by rw [← hsub]; exact inter_subset_right) (by rw [hS5c, hP6])).symm
        have hd1_1 : d3 (slotV 1) = 1 := by
          have hspec := (hkR_spec 0).2.1; change dROf k1 = d3 (slotV 1) at hspec
          rw [← hspec, e1]; rfl
        have hslot1_hit0 : ∀ c : Fin 6, Disjoint (S (σ c).castSucc) P → (N3 (slotV 1) ∩ S (σ c).castSucc).card = 0 := fun c hdj => by
          have hv1S5 : slotV 1 ∈ S (σ 5).castSucc := hS5_eq_P.symm ▸ (mem_erase.mp (hslot_ne0 1 (by decide))).2
          obtain ⟨A, hAc, hv1A⟩ := (hS (σ 5).castSucc (slotV 1)).mp hv1S5
          have hT_eq : L3.filter (fun b => slotV 1 ∈ b) = {A.1} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨A.2, hv1A⟩)) (by rw [card_singleton]; exact le_of_eq hd1_1)).symm
          have hN_sub : N3 (slotV 1) ⊆ P := by
            intro y hy; dsimp only [N3] at hy; rw [hT_eq, singleton_biUnion] at hy
            exact hS5_eq_P ▸ (hS _ y).mpr ⟨A, hAc, (mem_erase.mp hy).2⟩
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro y hy; exact disjoint_left.mp hdj (mem_inter.mp hy).2 (hN_sub (mem_inter.mp hy).1)
        have hn3_0 : ((univ \ P).filter fun x => d3 x = 3).card = 0 := by
          have hsp := add_sum_erase P (fun x => 4 - d3 x) (mem_erase.mp (hslot_ne0 1 (by decide))).2
          have hrest : 10 ≤ ∑ x ∈ P.erase (slotV 1), (4 - d3 x) := by
            calc 10 = ∑ _x ∈ P.erase (slotV 1), 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mp (hslot_ne0 1 (by decide))).2, hP6]
              _ ≤ ∑ x ∈ P.erase (slotV 1), (4 - d3 x) := sum_le_sum fun x hx => by have := (mem_filter.mp (mem_erase.mp hx).2).2; omega
          have hsumH0 : ∑ x ∈ univ \ P, (4 - d3 x) = 0 := by omega
          rw [card_eq_zero, filter_eq_empty_iff]; intro x hx h3
          have := single_le_sum (f := fun y => 4 - d3 y) (fun _ _ => Nat.zero_le _) hx; omega
        have hex_w : ∀ c : Fin 6, Disjoint (S (σ c).castSucc) P →
            (12 ≤ ∑ v ∈ P, (N3 v ∩ S (σ c).castSucc).card) →
            ∃ w : Fin 6, 2 ≤ w.1 ∧ 2 ≤ (N3 (slotV w) ∩ S (σ c).castSucc).card := fun c hdj h12 => by
          have hsp0 := add_sum_erase P (fun v => (N3 v ∩ S (σ c).castSucc).card) hv0P
          have hsp1 := add_sum_erase (P.erase v0) (fun v => (N3 v ∩ S (σ c).castSucc).card) (hslot_ne0 1 (by decide))
          have hsum4 : 8 ≤ ∑ v ∈ (P.erase v0).erase (slotV 1), (N3 v ∩ S (σ c).castSucc).card := by
            have := hv0_hit_le4 c; have := hslot1_hit0 c hdj; omega
          have hcard4 : ((P.erase v0).erase (slotV 1)).card = 4 := by rw [card_erase_of_mem (hslot_ne0 1 (by decide)), hPev0_card]
          by_contra hno; push_neg at hno
          have hle4 : ∑ v ∈ (P.erase v0).erase (slotV 1), (N3 v ∩ S (σ c).castSucc).card ≤ 4 := by
            calc ∑ v ∈ (P.erase v0).erase (slotV 1), (N3 v ∩ S (σ c).castSucc).card
                ≤ ∑ _v ∈ (P.erase v0).erase (slotV 1), 1 := sum_le_sum fun v hv => by
                  obtain ⟨iw, rfl⟩ := (hslot_mem v).mp (mem_erase.mp (mem_erase.mp hv).2).2
                  have hiw2 : 2 ≤ iw.1 := by
                    by_contra hlt2
                    rcases (show iw.1 = 0 ∨ iw.1 = 1 by omega) with h0 | h1
                    · have : iw = 0 := Fin.ext h0; subst this; exact (mem_erase.mp (mem_erase.mp hv).2).1 hslot0
                    · have : iw = 1 := Fin.ext h1; subst this; exact (mem_erase.mp hv).1 rfl
                  have := hno iw hiw2; omega
              _ = 4 := by rw [sum_const, smul_eq_mul, hcard4]
          omega
        obtain ⟨w0, hw0_ge2, hw0_hit⟩ := hex_w 0 hdisj0 (hsum0.2 hn3_0)
        obtain ⟨w1, hw1_ge2, hw1_hit⟩ := hex_w 1 hdisj1 (hsum1.2 hn3_0)
        have hok := a_w01_0_ok; unfold okAW01 at hok; dsimp only at hok
        have h1 := allLt_spec 4 _ hok (w0.1 - 2) (by omega)
        have h2 := allLt_spec 4 _ h1 (w1.1 - 2) (by omega)
        simp only [show Nat.beq 0 0 = true by decide, ↓reduceIte] at h2
        rw [show 1 + (w0.1 - 2) + 1 = w0.1 by omega, show 1 + (w1.1 - 2) + 1 = w1.1 by omega] at h2
        have h2' : checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
            (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5)
            (fun i c => (if (Nat.beq i w0.1 && Nat.beq c 0) = true then 2 else 0) +
              (if (Nat.beq i w1.1 && Nat.beq c 1) = true then 2 else 0))
            (fun d => T_A_W01.get (((0 * 5 + (1 + (w0.1 - 2))) * 5 + (1 + (w1.1 - 2))) * 5 + d)) = true := by
          rw [e0, e1, e2, e3, e4, e5]; exact h2
        exact closeA_of_checkAGe4 _ _ (fun i c hnot => by
          by_cases hi0 : i = 0
          · subst hi0
            have hw0f : Nat.beq 0 w0.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
            have hw1f : Nat.beq 0 w1.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
            simp only [Fin.val_zero, hw0f, hw1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hslot0] at hnot ⊢; exact hhall_v0 (σ c) hnot
          · simp only [hi0, ↓reduceIte, Nat.zero_add]
            by_cases hA : (Nat.beq i.1 w0.1 && Nat.beq c.1 0) = true
            · rw [if_pos hA]; simp only [Bool.and_eq_true, Nat.beq_eq] at hA
              have hB : (Nat.beq i.1 w1.1 && Nat.beq c.1 1) = false := by
                rw [show Nat.beq c.1 1 = false from (nat_beq_eq_false _ _).mpr (by omega)]; simp
              rw [hB]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hiw : i = w0 := Fin.ext hA.1; have hc0 : c = 0 := Fin.ext hA.2; rw [hiw, hc0]; exact hw0_hit
            · rw [if_neg hA, Nat.zero_add]
              by_cases hB : (Nat.beq i.1 w1.1 && Nat.beq c.1 1) = true
              · rw [if_pos hB]; simp only [Bool.and_eq_true, Nat.beq_eq] at hB
                have hiw : i = w1 := Fin.ext hB.1; have hc1 : c = 1 := Fin.ext hB.2; rw [hiw, hc1]; exact hw1_hit
              · rw [if_neg hB]; exact Nat.zero_le _) h2' hSubA
      · -- kind = 1: k = (6, 6, 6, 6, 6, 7), w0, w1 ∈ 1..5!
        have hex_w : ∀ c : Fin 6, 10 ≤ ∑ v ∈ P, (N3 v ∩ S (σ c).castSucc).card →
            ∃ w : Fin 6, 1 ≤ w.1 ∧ 2 ≤ (N3 (slotV w) ∩ S (σ c).castSucc).card := fun c h10 => by
          have hsp0 := add_sum_erase P (fun v => (N3 v ∩ S (σ c).castSucc).card) hv0P
          have hsum5 : 6 ≤ ∑ v ∈ P.erase v0, (N3 v ∩ S (σ c).castSucc).card := by have := hv0_hit_le4 c; omega
          by_contra hno; push_neg at hno
          have hle5 : ∑ v ∈ P.erase v0, (N3 v ∩ S (σ c).castSucc).card ≤ 5 := by
            calc ∑ v ∈ P.erase v0, (N3 v ∩ S (σ c).castSucc).card
                ≤ ∑ _v ∈ P.erase v0, 1 := sum_le_sum fun v hv => by
                  obtain ⟨iw, rfl⟩ := (hslot_mem v).mp (mem_erase.mp hv).2
                  have hiw1 : 1 ≤ iw.1 := by by_contra h0; have : iw = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp hv).1 hslot0
                  have := hno iw hiw1; omega
              _ = 5 := by rw [sum_const, smul_eq_mul, hPev0_card]
          omega
        obtain ⟨w0, hw0_ge1, hw0_hit⟩ := hex_w 0 hsum0.1
        obtain ⟨w1, hw1_ge1, hw1_hit⟩ := hex_w 1 hsum1.1
        have hok := a_w01_1_ok; unfold okAW01 at hok; dsimp only at hok
        have h1 := allLt_spec 5 _ hok (w0.1 - 1) (by omega)
        have h2 := allLt_spec 5 _ h1 (w1.1 - 1) (by omega)
        simp only [show Nat.beq 1 0 = false by decide, Bool.false_eq_true, ↓reduceIte] at h2
        rw [show 0 + (w0.1 - 1) + 1 = w0.1 by omega, show 0 + (w1.1 - 1) + 1 = w1.1 by omega] at h2
        have h2' : checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
            (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5)
            (fun i c => (if (Nat.beq i w0.1 && Nat.beq c 0) = true then 2 else 0) +
              (if (Nat.beq i w1.1 && Nat.beq c 1) = true then 2 else 0))
            (fun d => T_A_W01.get (((1 * 5 + (0 + (w0.1 - 1))) * 5 + (0 + (w1.1 - 1))) * 5 + d)) = true := by
          rw [e0, e1, e2, e3, e4, e5]; exact h2
        exact closeA_of_checkAGe4 _ _ (fun i c hnot => by
          by_cases hi0 : i = 0
          · subst hi0
            have hw0f : Nat.beq 0 w0.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
            have hw1f : Nat.beq 0 w1.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
            simp only [Fin.val_zero, hw0f, hw1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hslot0] at hnot ⊢; exact hhall_v0 (σ c) hnot
          · simp only [hi0, ↓reduceIte, Nat.zero_add]
            by_cases hA : (Nat.beq i.1 w0.1 && Nat.beq c.1 0) = true
            · rw [if_pos hA]; simp only [Bool.and_eq_true, Nat.beq_eq] at hA
              have hB : (Nat.beq i.1 w1.1 && Nat.beq c.1 1) = false := by
                rw [show Nat.beq c.1 1 = false from (nat_beq_eq_false _ _).mpr (by omega)]; simp
              rw [hB]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hiw : i = w0 := Fin.ext hA.1; have hc0 : c = 0 := Fin.ext hA.2; rw [hiw, hc0]; exact hw0_hit
            · rw [if_neg hA, Nat.zero_add]
              by_cases hB : (Nat.beq i.1 w1.1 && Nat.beq c.1 1) = true
              · rw [if_pos hB]; simp only [Bool.and_eq_true, Nat.beq_eq] at hB
                have hiw : i = w1 := Fin.ext hB.1; have hc1 : c = 1 := Fin.ext hB.2; rw [hiw, hc1]; exact hw1_hit
              · rw [if_neg hB]; exact Nat.zero_le _) h2' hSubA
    · have hnw : isW01 k0 k1 k2 k3 k4 k5 = false := Bool.eq_false_iff.mpr hW01
      by_cases h1116 : is1116 k0 k1 k2 k3 k4 k5 = true
      · -- Only 1 tuple: (6, 6, 7, 8, 9, 10) = (1, 1, 1, 1, 1, 6), S (σ 5) = P!
        unfold is1116 at h1116; simp only [Bool.and_eq_true, Nat.beq_eq] at h1116
        obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ := h1116
        have hS5_eq_P : S (σ 5).castSucc = P := by
          have hc5_6 : (P ∩ S (σ 5).castSucc).card = 6 := by
            have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
            have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
            have hcw_v : cw = 1 + 16 + 256 + 4096 + 65536 + 1048576 * 6 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
            rw [hcw_eq] at hcw_v; omega
          have hS5c : (S (σ 5).castSucc).card = 6 := by rw [hScard]; exact if_pos (σ 5).2
          have hsub : P ∩ S (σ 5).castSucc = P := eq_of_subset_of_card_le inter_subset_left (by rw [hP6, hc5_6])
          exact (eq_of_subset_of_card_le (by rw [← hsub]; exact inter_subset_right) (by rw [hS5c, hP6])).symm
        obtain ⟨T0, hT0c, hv0T0⟩ := (hS (σ 5).castSucc v0).mp (hS5_eq_P.symm ▸ hv0P)
        have hT0_card : T0.1.card = 3 := le_antisymm (hb3 T0.1 (mem_filter.mp T0.2).1) (mem_filter.mp T0.2).2
        have hT0_er : (T0.1.erase v0).card = 2 := by rw [card_erase_of_mem hv0T0, hT0_card]
        obtain ⟨x1, x2, hx12, hT0_er_eq⟩ := card_eq_two.mp hT0_er
        have hx1T : x1 ∈ T0.1 := (mem_erase.mp (hT0_er_eq ▸ mem_insert_self x1 {x2})).2
        have hx2T : x2 ∈ T0.1 := (mem_erase.mp (hT0_er_eq ▸ mem_insert_of_mem (mem_singleton_self x2))).2
        have hx1_ne_v0 : x1 ≠ v0 := (mem_erase.mp (hT0_er_eq ▸ mem_insert_self x1 {x2})).1
        have hx2_ne_v0 : x2 ≠ v0 := (mem_erase.mp (hT0_er_eq ▸ mem_insert_of_mem (mem_singleton_self x2))).1
        have hx1P : x1 ∈ P.erase v0 := mem_erase.mpr ⟨hx1_ne_v0, hS5_eq_P ▸ (hS _ x1).mpr ⟨T0, hT0c, hx1T⟩⟩
        have hx2P : x2 ∈ P.erase v0 := mem_erase.mpr ⟨hx2_ne_v0, hS5_eq_P ▸ (hS _ x2).mpr ⟨T0, hT0c, hx2T⟩⟩
        -- Each of x1, x2 has a unique color in Fin 5 (since cols = (1,1,1,1,1,6)), and they are DISTINCT!
        have huniq_c : ∀ x ∈ P.erase v0, ∃ c : Fin 5, x ∈ S (σ c.castSucc).castSucc ∧
            ∀ y ∈ P.erase v0, y ∈ S (σ c.castSucc).castSucc → y = x := fun x hx => by
          obtain ⟨ix, rfl⟩ := (hslot_mem x).mp (mem_erase.mp hx).2
          have hix1 : 1 ≤ ix.1 := by by_contra h0; have : ix = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp hx).1 hslot0
          have hcol1 : ∀ c : Fin 5, (P ∩ S (σ c.castSucc).castSucc).card = 1 := fun c => by
            have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
            have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
            have hcw_v : cw = 1 + 16 + 256 + 4096 + 65536 + 1048576 * 6 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
            rw [hcw_eq] at hcw_v
            fin_cases c
            · change (P ∩ S (σ 0).castSucc).card = 1; omega
            · change (P ∩ S (σ 1).castSucc).card = 1; omega
            · change (P ∩ S (σ 2).castSucc).card = 1; omega
            · change (P ∩ S (σ 3).castSucc).card = 1; omega
            · change (P ∩ S (σ 4).castSucc).card = 1; omega
          have hex : ∃ c : Fin 5, slotV ix ∈ S (σ c.castSucc).castSucc := by
            have hbit : ∃ c : Fin 5, bitAt (uArr ix) c.1 = true := by
              fin_cases ix
              · simp at hix1
              · refine ⟨4, ?_⟩; change bitAt (uROf k1) 4 = true; rw [e1]; rfl
              · refine ⟨3, ?_⟩; change bitAt (uROf k2) 3 = true; rw [e2]; rfl
              · refine ⟨2, ?_⟩; change bitAt (uROf k3) 2 = true; rw [e3]; rfl
              · refine ⟨1, ?_⟩; change bitAt (uROf k4) 1 = true; rw [e4]; rfl
              · refine ⟨0, ?_⟩; change bitAt (uROf k5) 0 = true; rw [e5]; rfl
            obtain ⟨c, hc⟩ := hbit
            have hb := hu_bit ix c.castSucc; rw [Fin.val_castSucc, hc] at hb
            exact ⟨c, of_decide_eq_true hb.symm⟩
          obtain ⟨c, hxc⟩ := hex
          refine ⟨c, hxc, fun y hy hyc => ?_⟩
          have hc1 := hcol1 c
          obtain ⟨z, hz⟩ := card_eq_one.mp hc1
          have h1 : slotV ix = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨(mem_erase.mp hx).2, hxc⟩)
          have h2 : y = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨(mem_erase.mp hy).2, hyc⟩)
          exact h2.trans h1.symm
        obtain ⟨ca, hca1, hca_u⟩ := huniq_c x1 hx1P
        obtain ⟨cb, hcb1, hcb_u⟩ := huniq_c x2 hx2P
        have hcab_ne : ca ≠ cb := fun h => hx12 (hca_u x2 hx2P (h ▸ hcb1)).symm
        let cx : Fin 5 := if ca < cb then ca else cb
        let cy : Fin 5 := if ca < cb then cb else ca
        have hxy_lt : cx < cy := by dsimp only [cx, cy]; split_ifs with h; exact h; exact lt_of_le_of_ne (not_lt.mp h) hcab_ne.symm
        have hhit_v0_2 : ∀ (x : Fin 13) (c : Fin 5), x ∈ T0.1 → x ≠ v0 → x ∈ S (σ c.castSucc).castSucc →
            2 ≤ (N3 v0 ∩ S (σ c.castSucc).castSucc).card := fun x c hxT hxne hxc => by
          have hv0_not_c : v0 ∉ S (σ c.castSucc).castSucc := by
            have hb := hu_bit 0 c.castSucc; rw [hslot0] at hb
            have hf : bitAt (u0Of k0) c.1 = false := by rw [e0]; fin_cases c <;> decide
            change bitAt (u0Of k0) c.1 = _ at hb; rw [hf] at hb; exact of_decide_eq_false hb.symm
          obtain ⟨q, hq⟩ := hhall (σ c.castSucc)
          have hqS6 := (mem_inter.mp hq).1; have hqSc := (mem_inter.mp hq).2
          have hq_ne_v0 : q ≠ v0 := fun h => hv0_not_c (h ▸ hqSc)
          have hq_notP : q ∉ P := by
            rw [hS6_triple] at hqS6; simp only [mem_insert, mem_singleton] at hqS6
            rcases hqS6 with rfl | rfl | rfl; exact absurd rfl hq_ne_v0; exact hq1_notP; exact hq2_notP
          have hxP' : x ∈ P := hS5_eq_P ▸ (hS _ x).mpr ⟨T0, hT0c, hxT⟩
          have hxq : x ≠ q := fun h => hq_notP (h ▸ hxP')
          have hsub : ({x, q} : Finset (Fin 13)) ⊆ N3 v0 ∩ S (σ c.castSucc).castSucc :=
            insert_subset (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T0.1, mem_filter.mpr ⟨T0.2, hv0T0⟩, mem_erase.mpr ⟨hxne, hxT⟩⟩, hxc⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T6.1, mem_filter.mpr ⟨T6.2, hS6_eq ▸ hv0S6⟩,
                mem_erase.mpr ⟨hq_ne_v0, hS6_eq ▸ hqS6⟩⟩, hqSc⟩))
          have := card_le_card hsub; rw [card_pair hxq] at this; exact this
        have hcx_hit : 2 ≤ (N3 v0 ∩ S (σ cx.castSucc).castSucc).card := by
          dsimp only [cx]; split_ifs
          · exact hhit_v0_2 x1 ca hx1T hx1_ne_v0 hca1
          · exact hhit_v0_2 x2 cb hx2T hx2_ne_v0 hcb1
        have hcy_hit : 2 ≤ (N3 v0 ∩ S (σ cy.castSucc).castSucc).card := by
          dsimp only [cy]; split_ifs
          · exact hhit_v0_2 x2 cb hx2T hx2_ne_v0 hcb1
          · exact hhit_v0_2 x1 ca hx1T hx1_ne_v0 hca1
        have hok := a_1116_ok; unfold okA1116 at hok
        have h1 := allLt_spec 5 _ hok cx.1 cx.2
        have h2 := allLt_spec (4 - cx.1) _ h1 (cy.1 - cx.1 - 1) (by omega)
        dsimp only at h2
        rw [show cx.1 + 1 + (cy.1 - cx.1 - 1) = cy.1 by omega] at h2
        have h2' : checkAGe4 (u0Of k0) (uROf k1) (uROf k2) (uROf k3) (uROf k4) (uROf k5)
            (d0Of k0) (dROf k1) (dROf k2) (dROf k3) (dROf k4) (dROf k5)
            (fun i c => if (Nat.beq i 0 && (Nat.beq c cx.1 || Nat.beq c cy.1)) = true then 1 else 0)
            (fun _ => 0) = true := by
          rw [e0, e1, e2, e3, e4, e5]; exact h2
        exact closeA_of_checkAGe4 _ _ (fun i c hnot => by
          by_cases hi0 : i = 0
          · subst hi0; rw [hslot0] at hnot ⊢
            simp only [Fin.val_zero, ↓reduceIte]
            by_cases hxy : (Nat.beq 0 0 && (Nat.beq c.1 cx.1 || Nat.beq c.1 cy.1)) = true
            · rw [if_pos hxy]; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hxy
              rcases hxy.2 with hx | hy
              · have hc' : c = cx.castSucc := Fin.ext hx; rw [hc']; exact hcx_hit
              · have hc' : c = cy.castSucc := Fin.ext hy; rw [hc']; exact hcy_hit
            · rw [if_neg hxy, Nat.add_zero]; exact hhall_v0 (σ c) hnot
          · have h0f : Nat.beq i.1 0 = false := (nat_beq_eq_false _ _).mpr (fun h => hi0 (Fin.ext h))
            simp only [hi0, h0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _) h2' hSubA
      · have hn1 : is1116 k0 k1 k2 k3 k4 k5 = false := Bool.eq_false_iff.mpr h1116
        have hchk := chkA_spec hk0_lt hk01 hk12 hk23 hk34 hk45 (hkR_spec 4).1 hcw_val h5p_f hnw hn1
        by_cases hm : okAMain k0 k1 k2 k3 k4 k5 = true
        · unfold okAMain at hm
          exact closeA_of_checkAGe4 _ _ (fun i c hnot => by
            by_cases hi0 : i = 0
            · subst hi0; simp only [↓reduceIte, Nat.add_zero]; rw [hslot0] at hnot ⊢; exact hhall_v0 (σ c) hnot
            · simp only [hi0, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _) hm hSubA
        · rw [if_neg hm] at hchk; have hchk_p := Bool.and_eq_true_iff.mp hchk
          have hc0_0 : (P ∩ S (σ 0).castSucc).card = 0 := by
            have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
            have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
            have hcw0 := Nat.beq_eq.mp hchk_p.1; dsimp only [cw] at hcw_eq; rw [hcw_eq] at hcw0; omega
          have hdisj0 : Disjoint (S (σ 0).castSucc) P :=
            disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [inter_comm]; exact hc0_0))
          have hsum0 := (disjoint_S_hit_sum hlin hb3 hd4 P (S (σ 0).castSucc) hP6 (by rw [hScard]; exact if_pos (σ 0).2) hdisj0 rfl hn3_H_le1).1
          have hv0_le4 : (N3 v0 ∩ S (σ 0).castSucc).card ≤ 4 := by
            have hN := triple_nb_card hlin hb3 v0
            have := card_le_card (inter_subset_left (s₁ := N3 v0) (s₂ := S (σ 0).castSucc))
            have := (mem_filter.mp hv0P).2; dsimp only [N3, d3, L3] at *; omega
          have hex_w : ∃ w : Fin 6, 1 ≤ w.1 ∧ 2 ≤ (N3 (slotV w) ∩ S (σ 0).castSucc).card := by
            have hsp0 := add_sum_erase P (fun v => (N3 v ∩ S (σ 0).castSucc).card) hv0P
            have hsum5 : 6 ≤ ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card := by dsimp only [N3, L3] at hsp0 hv0_le4 ⊢; omega
            by_contra hno; push_neg at hno
            have hle5 : ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card ≤ 5 := by
              calc ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card
                  ≤ ∑ _v ∈ P.erase v0, 1 := sum_le_sum fun v hv => by
                    obtain ⟨iw, rfl⟩ := (hslot_mem v).mp (mem_erase.mp hv).2
                    have hiw1 : 1 ≤ iw.1 := by by_contra h0; have : iw = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp hv).1 hslot0
                    have := hno iw hiw1; omega
                _ = 5 := by rw [sum_const, smul_eq_mul, hPev0_card]
            omega
          obtain ⟨w0, hw0_ge1, hw0_hit⟩ := hex_w
          have hok_c0 := hchk_p.2; unfold okAC0 at hok_c0
          have hw_ok := allLt_spec 5 _ hok_c0 (w0.1 - 1) (by omega)
          rw [show w0.1 - 1 + 1 = w0.1 by omega] at hw_ok
          exact closeA_of_checkAGe4 _ _ (fun i c hnot => by
            by_cases hi0 : i = 0
            · subst hi0
              have hw0f : Nat.beq 0 w0.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
              simp only [Fin.val_zero, hw0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              rw [hslot0] at hnot ⊢; exact hhall_v0 (σ c) hnot
            · simp only [hi0, ↓reduceIte, Nat.zero_add]
              by_cases hA : (Nat.beq i.1 w0.1 && Nat.beq c.1 0) = true
              · rw [if_pos hA]; simp only [Bool.and_eq_true, Nat.beq_eq] at hA
                have hiw : i = w0 := Fin.ext hA.1; have hc0 : c = 0 := Fin.ext hA.2; rw [hiw, hc0]; exact hw0_hit
              · rw [if_neg hA]; exact Nat.zero_le _) hw_ok hSubA
  · -- ========================================================================
    -- Subcase B: ∑_{v ∈ P \ {v0}} hit(v, 6) ≤ 1!
    -- ========================================================================
    have hsum_le1 : ∑ v ∈ P.erase v0, (N3 v ∩ S 6).card ≤ 1 := by omega
    have hsum_symm : ∑ x ∈ S 6, (N3 x ∩ P.erase v0).card ≤ 1 := by
      have := hit_symm_sum (L := L) (P.erase v0) (S 6); dsimp only [N3, L3] at *; omega
    have hsum_3 : (N3 v0 ∩ P.erase v0).card + (N3 q1 ∩ P.erase v0).card + (N3 q2 ∩ P.erase v0).card ≤ 1 := by
      rw [hS6_triple, sum_insert (by simp [hv0q1, hv0q2]), sum_pair hq12_ne] at hsum_symm; omega
    -- For q ∈ {q1, q2} with d3 q = 4: |N3 q ∩ (P.erase v0)| ≥ 1 (since |N3 q \ S 6| = 6 and |H \ {q1, q2}| = 5!)
    have hq_d4_ge1 : ∀ q ∈ ({q1, q2} : Finset (Fin 13)), d3 q = 4 → 1 ≤ (N3 q ∩ P.erase v0).card := fun q hq hq4 => by
      have hqS6 : q ∈ S 6 := by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl; exact hq1S6; exact hq2S6
      have hNq : (N3 q).card = 8 := by rw [triple_nb_card hlin hb3 q]; dsimp only [d3, L3] at hq4; omega
      have hsub : N3 q ⊆ (N3 q ∩ P.erase v0) ∪ (S 6).erase q ∪ ((univ \ P) \ {q1, q2}) := fun y hy => by
        by_cases hyP : y ∈ P.erase v0
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hy, hyP⟩))
        · by_cases hyS6 : y ∈ S 6
          · have hyq : y ≠ q := fun h => by
              obtain ⟨_, _, he⟩ := mem_biUnion.mp (h ▸ hy); exact (mem_erase.mp he).1 rfl
            exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hyq, hyS6⟩))
          · have hynotP : y ∉ P := fun h => by
              by_cases hyv0 : y = v0
              · exact hyS6 (hyv0 ▸ hv0S6)
              · exact hyP (mem_erase.mpr ⟨hyv0, h⟩)
            have hynot12 : y ∉ ({q1, q2} : Finset (Fin 13)) := fun h => by
              simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hyS6 hq1S6; exact hyS6 hq2S6
            exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hynotP⟩, hynot12⟩)
      have hH5 : ((univ \ P) \ {q1, q2}).card = 5 := by
        have hsub12 : ({q1, q2} : Finset (Fin 13)) ⊆ univ \ P :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ q1, hq1_notP⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ q2, hq2_notP⟩))
        rw [card_sdiff_of_subset hsub12, card_sdiff_of_subset (subset_univ P), hP6, card_univ, Fintype.card_fin, card_pair hq12_ne]
      have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [hNq, card_erase_of_mem hqS6, hS6_card, hH5] at hle; omega
    -- Therefore NOT both d3 q1 = 4 and d3 q2 = 4; since d3 v0 + d3 q1 + d3 q2 ≥ 9 and d3 v0 ≤ 2:
    -- d3 v0 = 2, and one of {q1, q2} has d3 = 4 (call it qa) and the other has d3 = 3 (call it qb)!
    have hq1_34 := hH_d34 q1 (mem_sdiff.mpr ⟨mem_univ q1, hq1_notP⟩)
    have hq2_34 := hH_d34 q2 (mem_sdiff.mpr ⟨mem_univ q2, hq2_notP⟩)
    have hnot_both4 : ¬ (d3 q1 = 4 ∧ d3 q2 = 4) := fun ⟨h1, h2⟩ => by
      have := hq_d4_ge1 q1 (mem_insert_self _ _) h1
      have := hq_d4_ge1 q2 (mem_insert_of_mem (mem_singleton_self _)) h2; omega
    have hdv0_2 : d3 v0 = 2 := by have := (mem_filter.mp hv0P).2; rcases hq1_34 with h1 | h1 <;> rcases hq2_34 with h2 | h2 <;> omega
    -- WLOG order {q1, q2} as (qa, qb) with d3 qa = 4 and d3 qb = 3!
    let qa : Fin 13 := if d3 q1 = 4 then q1 else q2
    let qb : Fin 13 := if d3 q1 = 4 then q2 else q1
    have hqa4 : d3 qa = 4 := by dsimp only [qa]; split_ifs with h; exact h; rcases hq1_34 with h1 | h1 <;> rcases hq2_34 with h2 | h2 <;> omega
    have hqb3 : d3 qb = 3 := by dsimp only [qb]; split_ifs with h; rcases hq2_34 with h2 | h2; exact h2; exact absurd ⟨h, h2⟩ hnot_both4; rcases hq1_34 with h1 | h1; exact h1; exact absurd h1 h
    have hqab_ne : qa ≠ qb := by dsimp only [qa, qb]; split_ifs; exact hq12_ne; exact hq12_ne.symm
    have hS6_ab : S 6 = {v0, qa, qb} := by
      dsimp only [qa, qb]; split_ifs; exact hS6_triple
      rw [hS6_triple]; ext x; simp [or_comm, or_left_comm]
    have hqa_mem12 : qa ∈ ({q1, q2} : Finset (Fin 13)) := by dsimp only [qa]; split_ifs <;> simp
    have hqb_mem12 : qb ∈ ({q1, q2} : Finset (Fin 13)) := by dsimp only [qb]; split_ifs <;> simp
    have hqa_notP : qa ∉ P := by dsimp only [qa]; split_ifs; exact hq1_notP; exact hq2_notP
    have hqb_notP : qb ∉ P := by dsimp only [qb]; split_ifs; exact hq2_notP; exact hq1_notP
    have hqa_ge1 : 1 ≤ (N3 qa ∩ P.erase v0).card := hq_d4_ge1 qa hqa_mem12 hqa4
    have hv0_nbP_0 : (N3 v0 ∩ P.erase v0).card = 0 := by
      have : (N3 qa ∩ P.erase v0).card + (N3 qb ∩ P.erase v0).card = (N3 q1 ∩ P.erase v0).card + (N3 q2 ∩ P.erase v0).card := by
        dsimp only [qa, qb]; split_ifs <;> omega
      omega
    have hqa_eq1 : (N3 qa ∩ P.erase v0).card = 1 := by
      have : (N3 qa ∩ P.erase v0).card + (N3 qb ∩ P.erase v0).card = (N3 q1 ∩ P.erase v0).card + (N3 q2 ∩ P.erase v0).card := by
        dsimp only [qa, qb]; split_ifs <;> omega
      omega
    have hqb_eq0 : (N3 qb ∩ P.erase v0).card = 0 := by
      have : (N3 qa ∩ P.erase v0).card + (N3 qb ∩ P.erase v0).card = (N3 q1 ∩ P.erase v0).card + (N3 q2 ∩ P.erase v0).card := by
        dsimp only [qa, qb]; split_ifs <;> omega
      omega
    -- Because qb ∈ H has d3 qb = 3, qb uses the ENTIRE remaining deficit 1 => every v ∈ P has d3 v = 2 AND every x ∈ H \ {qb} has d3 x = 4!
    have hqb_H : qb ∈ univ \ P := mem_sdiff.mpr ⟨mem_univ qb, hqb_notP⟩
    have hdef_H_ge1 : 1 ≤ ∑ x ∈ univ \ P, (4 - d3 x) := by
      have := single_le_sum (f := fun x => 4 - d3 x) (fun _ _ => Nat.zero_le _) hqb_H; omega
    have hdef_P_eq12 : ∑ v ∈ P, (4 - d3 v) = 12 := by omega
    have hdef_H_eq1 : ∑ x ∈ univ \ P, (4 - d3 x) = 1 := by omega
    have hall_P_d2 : ∀ v ∈ P, d3 v = 2 := fun v hv => by
      have hsp := add_sum_erase P (fun x => 4 - d3 x) hv
      have hrest : 10 ≤ ∑ x ∈ P.erase v, (4 - d3 x) := by
        calc 10 = ∑ _x ∈ P.erase v, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hP6]
          _ ≤ ∑ x ∈ P.erase v, (4 - d3 x) := sum_le_sum fun x hx => by have := (mem_filter.mp (mem_erase.mp hx).2).2; omega
      have := (mem_filter.mp hv).2; omega
    have hall_H_ne_qb_d4 : ∀ x ∈ univ \ P, x ≠ qb → d3 x = 4 := fun x hx hne => by
      have hsp := add_sum_erase (univ \ P) (fun y => 4 - d3 y) hqb_H
      have hx_er : x ∈ (univ \ P).erase qb := mem_erase.mpr ⟨hne, hx⟩
      have hle := single_le_sum (f := fun y => 4 - d3 y) (fun _ _ => Nat.zero_le _) hx_er
      have := hd4 x; dsimp only [d3, L3] at *; omega
    -- State bounds for Subcase B: 1 ≤ k0 < 7, 6 ≤ k1 ≤ ... ≤ k5 < 21!
    have hk0_ge1 : 1 ≤ k0 := by
      by_contra h0
      have hk0_0 : k0 = 0 := by omega
      have h1 : d3 v0 = 1 := by rw [← hk0_d, hk0_0]; rfl
      omega
    have hk1_ge6 : 6 ≤ k1 := by
      by_contra hlt6
      have hspec := (hkR_spec 0).2.1; change dROf k1 = d3 (slotV 1) at hspec
      have hd1' : d3 (slotV 1) = 1 := by rw [← hspec]; unfold dROf; rw [Nat.blt_eq.mpr (by omega)]; rfl
      have := hall_P_d2 (slotV 1) (mem_erase.mp (hslot_ne0 1 (by decide))).2; omega
    have hk12_B : k1 ≤ k2 := hkR_mono 0 1 (by decide)
    -- v0's unique big color c0 = k0 - 1 (in sorted order σ c0)!
    let c0_f : Fin 6 := ⟨k0 - 1, by omega⟩
    have hv0_in_c0 : v0 ∈ S (σ c0_f).castSucc := by
      have hb := hu_bit 0 c0_f; rw [hslot0] at hb
      have h1 : bitAt (u0Of k0) (k0 - 1) = true := by
        rcases (show k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change bitAt (u0Of k0) c0_f.1 = _ at hb; dsimp only [c0_f] at hb; rw [h1] at hb; exact of_decide_eq_true hb.symm
    -- Because ∑ x ∈ S 6, (d3 x - 1) = 1 + 3 + 2 = 6 and hhall covers all 6 big colors, v0, qa, qb PARTITION Fin 6!
    have hpart_S6 : ∀ c : Fin 6, (c = c0_f ∧ qa ∉ S (σ c).castSucc ∧ qb ∉ S (σ c).castSucc) ∨
        (c ≠ c0_f ∧ ((qa ∈ S (σ c).castSucc ∧ qb ∉ S (σ c).castSucc) ∨ (qa ∉ S (σ c).castSucc ∧ qb ∈ S (σ c).castSucc))) := by
      have hcard_x : ∀ x ∈ S 6, (univ.filter fun c : Fin 6 => x ∈ S (σ c).castSucc).card = d3 x - 1 := fun x hx => by
        have h1 : (univ.filter fun c : Fin 6 => x ∈ S (σ c).castSucc).card = (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).card := by
          refine card_bij (fun c _ => σ c) (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
            (fun a _ b _ h => σ.injective h) (fun c hc => ⟨σ.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, by simp⟩)
        rw [h1]
        have htot := colors_of_v_card7 c3 hc3 S hS x
        have hsp : (univ.filter fun c : Fin 7 => x ∈ S c) =
            insert 6 ((univ.filter fun c : Fin 6 => x ∈ S c.castSucc).image Fin.castSucc) := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
          cases c using Fin.lastCases with
          | last => exact ⟨fun _ => Or.inl rfl, fun _ => hx⟩
          | cast j => exact ⟨fun h => Or.inr ⟨j, h, rfl⟩, by rintro (h | ⟨j', hj', heq⟩); exact absurd h (Fin.castSucc_ne_last j); exact (Fin.castSucc_injective 6 heq) ▸ hj'⟩
        have hnot6 : (6 : Fin 7) ∉ (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).image Fin.castSucc := by
          simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]; intro j _ h; exact Fin.castSucc_ne_last j h
        have hc := congrArg Finset.card hsp
        rw [htot, card_insert_of_notMem hnot6, card_image_of_injective _ (Fin.castSucc_injective 6)] at hc
        dsimp only [d3, L3] at *; omega
      let Cv0 := univ.filter fun c : Fin 6 => v0 ∈ S (σ c).castSucc
      let Cqa := univ.filter fun c : Fin 6 => qa ∈ S (σ c).castSucc
      let Cqb := univ.filter fun c : Fin 6 => qb ∈ S (σ c).castSucc
      have hCv0 : Cv0.card = 1 := by rw [hcard_x v0 hv0S6, hdv0_2]
      have hCqa : Cqa.card = 3 := by rw [hcard_x qa (hS6_ab ▸ by simp), hqa4]
      have hCqb : Cqb.card = 2 := by rw [hcard_x qb (hS6_ab ▸ by simp), hqb3]
      have hunion : Cv0 ∪ Cqa ∪ Cqb = univ := by
        ext c; simp only [Cv0, Cqa, Cqb, mem_union, mem_filter, mem_univ, true_and, iff_true]
        obtain ⟨x, hx⟩ := hhall (σ c)
        have hxS6 := (mem_inter.mp hx).1; have hxSc := (mem_inter.mp hx).2
        rw [hS6_ab] at hxS6; simp only [mem_insert, mem_singleton] at hxS6
        rcases hxS6 with rfl | rfl | rfl
        · exact Or.inl (Or.inl hxSc)
        · exact Or.inl (Or.inr hxSc)
        · exact Or.inr hxSc
      have hu1 := card_union_add_card_inter Cv0 Cqa
      have hu2 := card_union_add_card_inter (Cv0 ∪ Cqa) Cqb
      have hu_card : (Cv0 ∪ Cqa ∪ Cqb).card = 6 := by rw [hunion, card_univ, Fintype.card_fin]
      have hd1 : (Cv0 ∩ Cqa).card = 0 := by omega
      have hd2 : ((Cv0 ∪ Cqa) ∩ Cqb).card = 0 := by omega
      have hCv0_eq : Cv0 = {c0_f} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c0_f, hv0_in_c0⟩)) (by rw [card_singleton, hCv0])).symm
      intro c
      have hmem : c ∈ Cv0 ∪ Cqa ∪ Cqb := hunion.symm ▸ mem_univ c
      simp only [mem_union] at hmem
      rcases hmem with (h0 | ha) | hb
      · have hc0' : c = c0_f := mem_singleton.mp (hCv0_eq ▸ h0)
        refine Or.inl ⟨hc0', fun h => ?_, fun h => ?_⟩
        · have : 0 < (Cv0 ∩ Cqa).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨h0, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩; omega
        · have : 0 < ((Cv0 ∪ Cqa) ∩ Cqb).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_union_left _ h0, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩; omega
      · have hcne : c ≠ c0_f := fun h => by
          have : 0 < (Cv0 ∩ Cqa).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hCv0_eq.symm ▸ mem_singleton.mpr h, ha⟩⟩; omega
        refine Or.inr ⟨hcne, Or.inl ⟨(mem_filter.mp ha).2, fun h => ?_⟩⟩
        have : 0 < ((Cv0 ∪ Cqa) ∩ Cqb).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_union_right _ ha, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩; omega
      · have hcne : c ≠ c0_f := fun h => by
          have : 0 < ((Cv0 ∪ Cqa) ∩ Cqb).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_union_left _ (hCv0_eq.symm ▸ mem_singleton.mpr h), hb⟩⟩; omega
        refine Or.inr ⟨hcne, Or.inr ⟨fun h => ?_, (mem_filter.mp hb).2⟩⟩
        have : 0 < ((Cv0 ∪ Cqa) ∩ Cqb).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩), hb⟩⟩; omega
    -- Bound |P ∩ S (σ c).castSucc| ≤ 4 for ALL c : Fin 6, and at most ONE c ≠ c0_f has = 4!
    have hcol_c0_le4 : (P ∩ S (σ c0_f).castSucc).card ≤ 4 := by
      obtain ⟨T0, hT0c, hv0T0⟩ := (hS (σ c0_f).castSucc v0).mp hv0_in_c0
      have hT0_card : T0.1.card = 3 := le_antisymm (hb3 T0.1 (mem_filter.mp T0.2).1) (mem_filter.mp T0.2).2
      have hT0_er_disj : Disjoint (T0.1.erase v0) P := disjoint_left.mpr fun y hyT hyP => by
        have hyv0 : y ≠ v0 := (mem_erase.mp hyT).1
        have : 0 < (N3 v0 ∩ P.erase v0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨T0.1, mem_filter.mpr ⟨T0.2, hv0T0⟩, hyT⟩, mem_erase.mpr ⟨hyv0, hyP⟩⟩⟩
        omega
      have hsub : T0.1.erase v0 ⊆ S (σ c0_f).castSucc \ P := fun y hy =>
        mem_sdiff.mpr ⟨(hS _ y).mpr ⟨T0, hT0c, (mem_erase.mp hy).2⟩, disjoint_left.mp hT0_er_disj hy⟩
      have hge2 : 2 ≤ (S (σ c0_f).castSucc \ P).card := by
        have := card_le_card hsub; rw [card_erase_of_mem hv0T0, hT0_card] at this; omega
      have hsp := card_sdiff_add_card_inter (S (σ c0_f).castSucc) P
      rw [hScard, Fin.val_castSucc, if_pos (σ c0_f).2, inter_comm] at hsp; omega
    -- Extract the unique u_hit ∈ N3 qa ∩ P.erase v0!
    obtain ⟨u_hit, hu_hit_eq⟩ := card_eq_one.mp hqa_eq1
    have hu_hit_mem : u_hit ∈ N3 qa ∩ P.erase v0 := hu_hit_eq ▸ mem_singleton_self u_hit
    have hu_hit_P : u_hit ∈ P.erase v0 := (mem_inter.mp hu_hit_mem).2
    have hu_hit_Nqa : u_hit ∈ N3 qa := (mem_inter.mp hu_hit_mem).1
    obtain ⟨T_hit, hT_hit_f, hu_hit_er⟩ := mem_biUnion.mp hu_hit_Nqa
    have hT_hit_L3 : T_hit ∈ L3 := (mem_filter.mp hT_hit_f).1
    have hqa_Thit : qa ∈ T_hit := (mem_filter.mp hT_hit_f).2
    have hu_hit_Thit : u_hit ∈ T_hit := (mem_erase.mp hu_hit_er).2
    let c_hit_raw := c3 ⟨T_hit, hT_hit_L3⟩
    have hc_hit_ne6 : c_hit_raw ≠ 6 := fun h => by
      have : u_hit ∈ S 6 := (hS 6 u_hit).mpr ⟨⟨T_hit, hT_hit_L3⟩, h, hu_hit_Thit⟩
      exact disjoint_left.mp hdisj_S6_Pev0 this hu_hit_P
    let c_hit : Fin 6 := σ.symm ⟨c_hit_raw.1, by have := c_hit_raw.2; have : c_hit_raw.1 ≠ 6 := fun h => hc_hit_ne6 (Fin.ext h); omega⟩
    have hcol_oth_le : ∀ c : Fin 6, c ≠ c0_f → (P ∩ S (σ c).castSucc).card ≤ if c = c_hit then 4 else 3 := fun c hcne => by
      rcases hpart_S6 c with ⟨rfl, _⟩ | ⟨_, ⟨hqa_c, _⟩ | ⟨_, hqb_c⟩⟩
      · exact absurd rfl hcne
      · obtain ⟨Tq, hTqc, hqaTq⟩ := (hS (σ c).castSucc qa).mp hqa_c
        have hTq_card : Tq.1.card = 3 := le_antisymm (hb3 Tq.1 (mem_filter.mp Tq.2).1) (mem_filter.mp Tq.2).2
        have hTq_sub_S : Tq.1 ⊆ S (σ c).castSucc := fun y hy => (hS _ y).mpr ⟨Tq, hTqc, hy⟩
        have hTq_P : Tq.1 ∩ P ⊆ if c = c_hit then {u_hit} else ∅ := fun y hy => by
          have hyTq := (mem_inter.mp hy).1; have hyP := (mem_inter.mp hy).2
          have hy_ne_qa : y ≠ qa := fun h => hqa_notP (h ▸ hyP)
          have hy_ne_v0 : y ≠ v0 := fun h => by
            have hv0_c : v0 ∈ S (σ c).castSucc := h ▸ hTq_sub_S hyTq
            have hT0 := colors_of_v_card7 c3 hc3 S hS v0
            have h3 : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)) ⊆ univ.filter fun d => v0 ∈ S d :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hv0S6⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ _, hv0_in_c0⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv0_c⟩)))
            have hc3' : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)).card = 3 := by
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩),
                card_pair (fun heq => hcne (σ.injective (Fin.castSucc_injective 6 heq)).symm)]
            have := card_le_card h3; rw [hc3', hT0] at this; dsimp only [d3, L3] at *; omega
          have hy_in_1 : y ∈ N3 qa ∩ P.erase v0 := mem_inter.mpr ⟨mem_biUnion.mpr ⟨Tq.1, mem_filter.mpr ⟨Tq.2, hqaTq⟩, mem_erase.mpr ⟨hy_ne_qa, hyTq⟩⟩, mem_erase.mpr ⟨hy_ne_v0, hyP⟩⟩
          have hy_eq : y = u_hit := mem_singleton.mp (hu_hit_eq ▸ hy_in_1)
          have hu_hit_Tq : u_hit ∈ Tq.1 := hy_eq ▸ hyTq
          have hqa_ne_uhit : qa ≠ u_hit := fun h => hy_ne_qa (hy_eq.trans h.symm)
          have hTq_eq_Thit : Tq.1 = T_hit := by
            by_contra hne
            have hpair : ({qa, u_hit} : Finset (Fin 13)) ⊆ Tq.1 ∩ T_hit :=
              insert_subset (mem_inter.mpr ⟨hqaTq, hqa_Thit⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu_hit_Tq, hu_hit_Thit⟩))
            have := hlin Tq.1 (mem_filter.mp Tq.2).1 T_hit (mem_filter.mp hT_hit_L3).1 hne
            have := card_le_card hpair; rw [card_pair hqa_ne_uhit] at this; omega
          have hcc : c = c_hit := by
            have h1 : (σ c).castSucc = c_hit_raw := hTqc.symm.trans (congrArg c3 (Subtype.ext hTq_eq_Thit))
            apply σ.injective; apply Fin.ext
            have h2 := congrArg Fin.val h1; simp only [Fin.val_castSucc] at h2
            dsimp only [c_hit]; rw [Equiv.apply_symm_apply]; exact h2
          rw [if_pos hcc, hy_eq]; exact mem_singleton_self _
        have hTq_notP : (if c = c_hit then 2 else 3) ≤ (Tq.1 \ P).card := by
          have hsp := card_sdiff_add_card_inter Tq.1 P
          have hle := card_le_card hTq_P
          by_cases hch : c = c_hit
          · rw [if_pos hch] at hle ⊢; rw [card_singleton] at hle; omega
          · rw [if_neg hch] at hle ⊢; rw [card_empty] at hle; omega
        have hS_notP : (if c = c_hit then 2 else 3) ≤ (S (σ c).castSucc \ P).card :=
          hTq_notP.trans (card_le_card (sdiff_subset_sdiff hTq_sub_S (Subset.refl P)))
        have hsp := card_sdiff_add_card_inter (S (σ c).castSucc) P
        rw [hScard, Fin.val_castSucc, if_pos (σ c).2, inter_comm] at hsp; split_ifs at hS_notP ⊢ <;> omega
      · obtain ⟨Tq, hTqc, hqbTq⟩ := (hS (σ c).castSucc qb).mp hqb_c
        have hTq_card : Tq.1.card = 3 := le_antisymm (hb3 Tq.1 (mem_filter.mp Tq.2).1) (mem_filter.mp Tq.2).2
        have hTq_sub_S : Tq.1 ⊆ S (σ c).castSucc := fun y hy => (hS _ y).mpr ⟨Tq, hTqc, hy⟩
        have hTq_disj : Disjoint Tq.1 P := disjoint_left.mpr fun y hyTq hyP => by
          have hy_ne_qb : y ≠ qb := fun h => hqb_notP (h ▸ hyP)
          have hy_ne_v0 : y ≠ v0 := fun h => by
            have hv0_c : v0 ∈ S (σ c).castSucc := h ▸ hTq_sub_S hyTq
            have hT0 := colors_of_v_card7 c3 hc3 S hS v0
            have h3 : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)) ⊆ univ.filter fun d => v0 ∈ S d :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hv0S6⟩)
                (insert_subset (mem_filter.mpr ⟨mem_univ _, hv0_in_c0⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv0_c⟩)))
            have hc3' : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)).card = 3 := by
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩),
                card_pair (fun heq => hcne (σ.injective (Fin.castSucc_injective 6 heq)).symm)]
            have := card_le_card h3; rw [hc3', hT0] at this; dsimp only [d3, L3] at *; omega
          have : 0 < (N3 qb ∩ P.erase v0).card := card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨Tq.1, mem_filter.mpr ⟨Tq.2, hqbTq⟩, mem_erase.mpr ⟨hy_ne_qb, hyTq⟩⟩, mem_erase.mpr ⟨hy_ne_v0, hyP⟩⟩⟩
          omega
        have hS_notP : 3 ≤ (S (σ c).castSucc \ P).card := by
          have hsub : Tq.1 ⊆ S (σ c).castSucc \ P := fun y hy => mem_sdiff.mpr ⟨hTq_sub_S hy, disjoint_left.mp hTq_disj hy⟩
          exact hTq_card ▸ card_le_card hsub
        have hsp := card_sdiff_add_card_inter (S (σ c).castSucc) P
        rw [hScard, Fin.val_castSucc, if_pos (σ c).2, inter_comm] at hsp; split_ifs <;> omega
    have hcwB_val : cwValidB cw k0 = true := by
      unfold cwValidB
      have hc0_eq : k0 - 1 = c0_f.1 := rfl
      have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
      have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
      have g0 : cw % 16 = (P ∩ S (σ 0).castSucc).card := by rw [hcw_eq]; omega
      have g1 : (cw / 16) % 16 = (P ∩ S (σ 1).castSucc).card := by rw [hcw_eq]; omega
      have g2 : (cw / 256) % 16 = (P ∩ S (σ 2).castSucc).card := by rw [hcw_eq]; omega
      have g3 : (cw / 4096) % 16 = (P ∩ S (σ 3).castSucc).card := by rw [hcw_eq]; omega
      have g4 : (cw / 65536) % 16 = (P ∩ S (σ 4).castSucc).card := by rw [hcw_eq]; omega
      have g5 : cw / 1048576 = (P ∩ S (σ 5).castSucc).card := by rw [hcw_eq]; omega
      have hc5_le4 : (P ∩ S (σ 5).castSucc).card ≤ 4 := by
        by_cases h50 : (5 : Fin 6) = c0_f
        · rw [h50]; exact hcol_c0_le4
        · have := hcol_oth_le 5 h50; split_ifs at this <;> omega
      have hcnt4_le1 : (∑ c : Fin 6, if (!Nat.beq c.1 (k0 - 1) && Nat.beq (P ∩ S (σ c).castSucc).card 4) = true then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        have hsub : (univ.filter fun c : Fin 6 => (!Nat.beq c.1 (k0 - 1) && Nat.beq (P ∩ S (σ c).castSucc).card 4) = true) ⊆ {c_hit} := fun c hc => by
          have h := (mem_filter.mp hc).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false, Nat.beq_eq] at h
          have hcne : c ≠ c0_f := fun heq => h.1 (congrArg Fin.val heq)
          have hle := hcol_oth_le c hcne
          by_cases hch : c = c_hit
          · exact mem_singleton.mpr hch
          · rw [if_neg hch] at hle; omega
        exact (card_le_card hsub).trans (by rw [card_singleton])
      rw [Fin.sum_univ_six] at hcnt4_le1
      change (if (!Nat.beq 0 (k0 - 1) && Nat.beq (P ∩ S (σ 0).castSucc).card 4) = true then 1 else 0) +
        (if (!Nat.beq 1 (k0 - 1) && Nat.beq (P ∩ S (σ 1).castSucc).card 4) = true then 1 else 0) +
        (if (!Nat.beq 2 (k0 - 1) && Nat.beq (P ∩ S (σ 2).castSucc).card 4) = true then 1 else 0) +
        (if (!Nat.beq 3 (k0 - 1) && Nat.beq (P ∩ S (σ 3).castSucc).card 4) = true then 1 else 0) +
        (if (!Nat.beq 4 (k0 - 1) && Nat.beq (P ∩ S (σ 4).castSucc).card 4) = true then 1 else 0) +
        (if (!Nat.beq 5 (k0 - 1) && Nat.beq (P ∩ S (σ 5).castSucc).card 4) = true then 1 else 0) ≤ 1 at hcnt4_le1
      dsimp only
      rw [g0, g1, g2, g3, g4, g5, hcw_val]
      simp only [Bool.true_and, Bool.and_eq_true, Nat.ble_eq]
      simp only [Bool.and_eq_true] at hcnt4_le1
      exact ⟨hc5_le4, hcnt4_le1⟩
    -- Extract 3 distinct colors c1 < c2 < c3 ≠ c0_f where hit(v0, σ c) ≥ 2 (from x ∈ T_0 \ {v0} ⊆ H \ {qa, qb} having d3 x = 4)!
    obtain ⟨T0, hT0c, hv0T0⟩ := (hS (σ c0_f).castSucc v0).mp hv0_in_c0
    have hT0_card : T0.1.card = 3 := le_antisymm (hb3 T0.1 (mem_filter.mp T0.2).1) (mem_filter.mp T0.2).2
    have hT0_er_pos : 0 < (T0.1.erase v0).card := by rw [card_erase_of_mem hv0T0, hT0_card]; omega
    obtain ⟨x0, hx0_er⟩ := card_pos.mp hT0_er_pos
    have hx0_ne_v0 : x0 ≠ v0 := (mem_erase.mp hx0_er).1
    have hx0_T0 : x0 ∈ T0.1 := (mem_erase.mp hx0_er).2
    have hx0_notP : x0 ∉ P := fun hxP => by
      have : 0 < (N3 v0 ∩ P.erase v0).card := card_pos.mpr ⟨x0, mem_inter.mpr ⟨mem_biUnion.mpr ⟨T0.1, mem_filter.mpr ⟨T0.2, hv0T0⟩, hx0_er⟩, mem_erase.mpr ⟨hx0_ne_v0, hxP⟩⟩⟩
      omega
    have hx0_notS6 : x0 ∉ S 6 := fun hxS6 => by
      have hne_T : T0.1 ≠ T6.1 := fun h => by
        have := congrArg c3 (Subtype.ext h); rw [hT0c, hT6c] at this; exact Fin.castSucc_ne_last (σ c0_f) this
      have hpair : ({v0, x0} : Finset (Fin 13)) ⊆ T0.1 ∩ T6.1 :=
        insert_subset (mem_inter.mpr ⟨hv0T0, hS6_eq ▸ hv0S6⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx0_T0, hS6_eq ▸ hxS6⟩))
      have := hlin T0.1 (mem_filter.mp T0.2).1 T6.1 (mem_filter.mp T6.2).1 hne_T
      have := card_le_card hpair; rw [card_pair hx0_ne_v0.symm] at this; omega
    have hx0_ne_qb : x0 ≠ qb := fun h => hx0_notS6 (h ▸ (hS6_ab ▸ by simp))
    have hx0_d4 : d3 x0 = 4 := hall_H_ne_qb_d4 x0 (mem_sdiff.mpr ⟨mem_univ x0, hx0_notP⟩) hx0_ne_qb
    let Xc := (univ.filter fun c : Fin 6 => x0 ∈ S (σ c).castSucc).erase c0_f
    have hXc_card : Xc.card = 3 := by
      have h1 : (univ.filter fun c : Fin 6 => x0 ∈ S (σ c).castSucc).card = (univ.filter fun c : Fin 7 => x0 ∈ S c).card := by
        refine card_bij (fun c _ => (σ c).castSucc) (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
          (fun a _ b _ h => σ.injective (Fin.castSucc_injective 6 h)) (fun c hc => ?_)
        cases c using Fin.lastCases with
        | last => exact absurd (mem_filter.mp hc).2 hx0_notS6
        | cast j => exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, by simp⟩
      have hxc0 : c0_f ∈ univ.filter fun c : Fin 6 => x0 ∈ S (σ c).castSucc :=
        mem_filter.mpr ⟨mem_univ _, (hS _ x0).mpr ⟨T0, hT0c, hx0_T0⟩⟩
      rw [card_erase_of_mem hxc0, h1, colors_of_v_card7 c3 hc3 S hS x0]; dsimp only [d3, L3] at hx0_d4 ⊢; omega
    -- Extract sorted c1 < c2 < c3 from Xc (size 3)
    obtain ⟨ca, hca⟩ := card_pos.mp (by omega : 0 < Xc.card)
    have hX2_card : (Xc.erase ca).card = 2 := by rw [card_erase_of_mem hca, hXc_card]
    obtain ⟨cb, cc, hbc_ne, hX2_eq⟩ := card_eq_two.mp hX2_card
    have hcb : cb ∈ Xc := (mem_erase.mp (hX2_eq ▸ mem_insert_self cb {cc})).2
    have hcc : cc ∈ Xc := (mem_erase.mp (hX2_eq ▸ mem_insert_of_mem (mem_singleton_self cc))).2
    have hab_ne : ca ≠ cb := (mem_erase.mp (hX2_eq ▸ mem_insert_self cb {cc})).1.symm
    have hac_ne : ca ≠ cc := (mem_erase.mp (hX2_eq ▸ mem_insert_of_mem (mem_singleton_self cc))).1.symm
    let e3 : Fin 3 → Fin 6 := fun i => match i.1 with | 0 => ca | 1 => cb | _ => cc
    obtain ⟨τ, hτ_mono⟩ := exists_monotone_perm 3 (fun i : Fin 3 => (e3 i).1)
    let c1 : Fin 6 := e3 (τ 0); let c2 : Fin 6 := e3 (τ 1); let c3_f : Fin 6 := e3 (τ 2)
    have he3_inj : Function.Injective e3 := fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hab_ne | exact absurd h hac_ne | exact absurd h hbc_ne | exact absurd h.symm hab_ne | exact absurd h.symm hac_ne | exact absurd h.symm hbc_ne
    have hc12 : c1.1 < c2.1 := lt_of_le_of_ne (hτ_mono 0 1 (by decide)) (fun h => by have := τ.injective (he3_inj (Fin.ext h)); revert this; decide)
    have hc23 : c2.1 < c3_f.1 := lt_of_le_of_ne (hτ_mono 1 2 (by decide)) (fun h => by have := τ.injective (he3_inj (Fin.ext h)); revert this; decide)
    have hc_in_Xc : ∀ i : Fin 3, e3 (τ i) ∈ Xc := fun i => by generalize τ i = m; fin_cases m <;> [exact hca; exact hcb; exact hcc]
    have hc1_ne : c1.1 ≠ k0 - 1 := fun h => (mem_erase.mp (hc_in_Xc 0)).1 (Fin.ext h)
    have hc2_ne : c2.1 ≠ k0 - 1 := fun h => (mem_erase.mp (hc_in_Xc 1)).1 (Fin.ext h)
    have hc3_ne : c3_f.1 ≠ k0 - 1 := fun h => (mem_erase.mp (hc_in_Xc 2)).1 (Fin.ext h)
    have hv0_hit2_of_Xc : ∀ c : Fin 6, c ∈ Xc → 2 ≤ (N3 v0 ∩ S (σ c).castSucc).card := fun c hc => by
      have hcne : c ≠ c0_f := (mem_erase.mp hc).1
      have hx0_c : x0 ∈ S (σ c).castSucc := (mem_filter.mp (mem_erase.mp hc).2).2
      have hv0_not_c : v0 ∉ S (σ c).castSucc := fun hv => by
        have hT0' := colors_of_v_card7 c3 hc3 S hS v0
        have h3 : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)) ⊆ univ.filter fun d => v0 ∈ S d :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hv0S6⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ _, hv0_in_c0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv⟩)))
        have hc3' : ({6, (σ c0_f).castSucc, (σ c).castSucc} : Finset (Fin 7)).card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩),
            card_pair (fun heq => hcne (σ.injective (Fin.castSucc_injective 6 heq)).symm)]
        have := card_le_card h3; rw [hc3', hT0'] at this; dsimp only [d3, L3] at *; omega
      obtain ⟨q, hq⟩ := hhall (σ c)
      have hqS6 := (mem_inter.mp hq).1; have hqSc := (mem_inter.mp hq).2
      have hq_ne_v0 : q ≠ v0 := fun h => hv0_not_c (h ▸ hqSc)
      have hx0_ne_q : x0 ≠ q := fun h => hx0_notS6 (h ▸ hqS6)
      have hsub : ({x0, q} : Finset (Fin 13)) ⊆ N3 v0 ∩ S (σ c).castSucc :=
        insert_subset (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T0.1, mem_filter.mpr ⟨T0.2, hv0T0⟩, hx0_er⟩, hx0_c⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T6.1, mem_filter.mpr ⟨T6.2, hS6_eq ▸ hv0S6⟩,
            mem_erase.mpr ⟨hq_ne_v0, hS6_eq ▸ hqS6⟩⟩, hqSc⟩))
      have := card_le_card hsub; rw [card_pair hx0_ne_q] at this; exact this
    -- Pick vs ∈ (P.erase v0).erase u_hit so A6 = (P.erase v0).erase vs (size 4) CONTAINS u_hit (giving Round 6 scores [3,3,3,4])!
    have hrem4 : 0 < ((P.erase v0).erase u_hit).card := by rw [card_erase_of_mem hu_hit_P, hPev0_card]; omega
    obtain ⟨vs, hvs_mem⟩ := card_pos.mp hrem4
    have hvs_ne_uhit : vs ≠ u_hit := (mem_erase.mp hvs_mem).1
    have hvs_Pev0 : vs ∈ P.erase v0 := (mem_erase.mp hvs_mem).2
    let A6 := (P.erase v0).erase vs
    have hA6_card : A6.card = 4 := by rw [card_erase_of_mem hvs_Pev0, hPev0_card]
    have huhit_A6 : u_hit ∈ A6 := mem_erase.mpr ⟨hvs_ne_uhit.symm, hu_hit_P⟩
    have huhit_hit1 : 1 ≤ (N3 u_hit ∩ S 6).card := card_pos.mpr ⟨qa, mem_inter.mpr ⟨mem_biUnion.mpr ⟨T_hit,
      mem_filter.mpr ⟨hT_hit_L3, hu_hit_Thit⟩, mem_erase.mpr ⟨fun h => hqa_notP (h ▸ (mem_erase.mp hu_hit_P).2), hqa_Thit⟩⟩, hS6_ab ▸ by simp⟩⟩
    have hA6_stair : ∀ b : Fin A6.card,
        (A6.filter fun v => 3 + (if v = vs then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1).card ≤ b.1 := fun b => by
      have hb4 : b.1 < 4 := hA6_card ▸ b.2
      by_cases hb3' : b.1 < 3
      · have hem : (A6.filter fun v => 3 + (if v = vs then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v _ h; omega
        rw [hem, card_empty]; omega
      · have hb_eq3 : b.1 = 3 := by omega
        have hsub : (A6.filter fun v => 3 + (if v = vs then 1 else 0) + (N3 v ∩ S 6).card ≤ b.1) ⊆ A6.erase u_hit := fun v hv =>
          mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hv).2; subst heq; omega, (mem_filter.mp hv).1⟩
        have hcard := card_le_card hsub; rw [card_erase_of_mem huhit_A6] at hcard; omega
    have hA6_sub : A6 ⊆ P := (erase_subset vs (P.erase v0)).trans (erase_subset v0 P)
    have hdisj_A6 : Disjoint (S 6) A6 := disjoint_of_subset_right (erase_subset vs (P.erase v0)) hdisj_S6_Pev0
    let needB : Fin 6 → ℕ := fun i => if i.1 = 0 then 3 else 2
    let baseB : Fin 6 → ℕ := fun _ => 1
    have hneedB_ok : ∀ i : Fin 6, needB i + (if slotV i ∈ A6 then 1 else 0) = 7 - 2 * d3 (slotV i) - (if slotV i = vs then 1 else 0) := fun i => by
      have hdi : d3 (slotV i) = 2 := hall_P_d2 (slotV i) ((hslot_mem _).mpr ⟨i, rfl⟩)
      by_cases hi0 : i.1 = 0
      · have hi' : i = 0 := Fin.ext hi0; subst hi'
        have hnotA : slotV 0 ∉ A6 := fun h => (mem_erase.mp (mem_erase.mp h).2).1 hslot0
        have hne_vs : slotV 0 ≠ vs := fun h => (mem_erase.mp hvs_Pev0).1 (h.symm.trans hslot0)
        simp only [needB, Fin.val_zero, ↓reduceIte, hdi, hnotA, hne_vs]
      · have hmem' := hslot_ne0 i (by omega)
        by_cases hvs' : slotV i = vs
        · have hnotA : slotV i ∉ A6 := by rw [hvs']; exact notMem_erase vs _
          rw [if_neg hnotA, if_pos hvs', hdi]; simp only [needB, hi0, ↓reduceIte]
        · have hinA : slotV i ∈ A6 := mem_erase.mpr ⟨hvs', hmem'⟩
          rw [if_pos hinA, if_neg hvs', hdi]; simp only [needB, hi0, ↓reduceIte]
    have hbaseB_ok : ∀ i : Fin 6, baseB i = (if slotV i = vs then 1 else 0) + (if slotV i ∈ A6 then 1 else 0) + (if i = 0 then 1 else 0) := fun i => by
      by_cases hi0 : i.1 = 0
      · have hi' : i = 0 := Fin.ext hi0; subst hi'
        have hnotA : slotV 0 ∉ A6 := fun h => (mem_erase.mp (mem_erase.mp h).2).1 hslot0
        have hne_vs : slotV 0 ≠ vs := fun h => (mem_erase.mp hvs_Pev0).1 (h.symm.trans hslot0)
        simp only [baseB, hnotA, hne_vs, ↓reduceIte]
      · have hmem' := hslot_ne0 i (by omega)
        have hne0 : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
        by_cases hvs' : slotV i = vs
        · have hnotA : slotV i ∉ A6 := by rw [hvs']; exact notMem_erase vs _
          rw [if_pos hvs', if_neg hnotA, if_neg hne0]
        · have hinA : slotV i ∈ A6 := mem_erase.mpr ⟨hvs', hmem'⟩
          rw [if_neg hvs', if_pos hinA, if_neg hne0]
    have hchkB := chkB_spec hk0_ge1 hk0_lt hk1_ge6 hk12_B hk23 hk34 hk45 (hkR_spec 4).1 hcwB_val h5p_f
      hc12 hc23 c3_f.2 hc1_ne hc2_ne hc3_ne
    by_cases hbc0 : isBC0 k0 k1 k2 k3 k4 k5 = true
    · rw [if_pos hbc0] at hchkB
      -- All 3 isBC0 tuples have cols[0] = 0!
      have hc0_0 : (P ∩ S (σ 0).castSucc).card = 0 := by
        unfold isBC0 at hbc0; simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hbc0
        have h0 := hcol_le6 0; have h1 := hcol_le6 1; have h2 := hcol_le6 2
        have h3 := hcol_le6 3; have h4 := hcol_le6 4; have h5 := hcol_le6 5
        rcases hbc0 with (⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ | ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩) | ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩
        · have hv : cw % 16 = 0 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
          rw [hcw_eq] at hv; omega
        · have hv : cw % 16 = 0 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
          rw [hcw_eq] at hv; omega
        · have hv : cw % 16 = 0 := by dsimp only [cw]; rw [e0, e1, e2, e3, e4, e5]; decide
          rw [hcw_eq] at hv; omega
      have hdisj0 : Disjoint (S (σ 0).castSucc) P :=
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [inter_comm]; exact hc0_0))
      have hsum0 := (disjoint_S_hit_sum hlin hb3 hd4 P (S (σ 0).castSucc) hP6 (by rw [hScard]; exact if_pos (σ 0).2) hdisj0 rfl hn3_H_le1).1
      have hv0_le4 : (N3 v0 ∩ S (σ 0).castSucc).card ≤ 4 := by
        have hN := triple_nb_card hlin hb3 v0
        have := card_le_card (inter_subset_left (s₁ := N3 v0) (s₂ := S (σ 0).castSucc))
        dsimp only [N3, d3, L3] at *; omega
      have hex_w : ∃ w : Fin 6, 1 ≤ w.1 ∧ 2 ≤ (N3 (slotV w) ∩ S (σ 0).castSucc).card := by
        have hsp0 := add_sum_erase P (fun v => (N3 v ∩ S (σ 0).castSucc).card) hv0P
        have hsum5 : 6 ≤ ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card := by dsimp only [N3, L3] at hsp0 hv0_le4 ⊢; omega
        by_contra hno; push_neg at hno
        have hle5 : ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card ≤ 5 := by
          calc ∑ v ∈ P.erase v0, (N3 v ∩ S (σ 0).castSucc).card
              ≤ ∑ _v ∈ P.erase v0, 1 := sum_le_sum fun v hv => by
                obtain ⟨iw, rfl⟩ := (hslot_mem v).mp (mem_erase.mp hv).2
                have hiw1 : 1 ≤ iw.1 := by by_contra h0; have : iw = 0 := Fin.ext (by omega); subst this; exact (mem_erase.mp hv).1 hslot0
                have := hno iw hiw1; omega
            _ = 5 := by rw [sum_const, smul_eq_mul, hPev0_card]
        omega
      obtain ⟨w0, hw0_ge1, hw0_hit⟩ := hex_w
      have hw_ok := allLt_spec 5 _ hchkB (w0.1 - 1) (by omega)
      unfold okBC0One at hw_ok; dsimp only at hw_ok
      rw [show w0.1 - 1 + 1 = w0.1 by omega] at hw_ok
      exact close_of_k7_checkSched L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard σ slotV hslot_inj hslot_mem
        A6 hA6_sub hdisj_A6 vs hA6_stair uArr needB baseB hu_bit hneedB_ok hbaseB_ok
        (fun i c => (if Nat.beq i 0 && (Nat.beq c c1.1 || Nat.beq c c2.1 || Nat.beq c c3_f.1) then 1 else 0) +
          (if Nat.beq i w0.1 && Nat.beq c 0 then 2 else 0)) _
        (fun i c hnot => by
          by_cases hi0 : i = 0
          · subst hi0; rw [hslot0] at hnot ⊢
            have hw0f : Nat.beq 0 w0.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
            simp only [Fin.val_zero, hw0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases h123 : (Nat.beq 0 0 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1 || Nat.beq c.1 c3_f.1)) = true
            · rw [if_pos h123]; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h123
              rcases h123.2 with (h1 | h2) | h3
              · have hc' : c = c1 := Fin.ext h1; rw [hc']; exact hv0_hit2_of_Xc c1 (hc_in_Xc 0)
              · have hc' : c = c2 := Fin.ext h2; rw [hc']; exact hv0_hit2_of_Xc c2 (hc_in_Xc 1)
              · have hc' : c = c3_f := Fin.ext h3; rw [hc']; exact hv0_hit2_of_Xc c3_f (hc_in_Xc 2)
            · rw [if_neg h123, Nat.add_zero]; exact hhall_v0 (σ c) hnot
          · have h0f : Nat.beq i.1 0 = false := (nat_beq_eq_false _ _).mpr (fun h => hi0 (Fin.ext h))
            simp only [hi0, h0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            by_cases hA : (Nat.beq i.1 w0.1 && Nat.beq c.1 0) = true
            · rw [if_pos hA]; simp only [Bool.and_eq_true, Nat.beq_eq] at hA
              have hiw : i = w0 := Fin.ext hA.1; have hc0 : c = 0 := Fin.ext hA.2; rw [hiw, hc0]; exact hw0_hit
            · rw [if_neg hA]; exact Nat.zero_le _) hw_ok
    · rw [if_neg hbc0] at hchkB
      unfold okBOne at hchkB; dsimp only at hchkB
      exact close_of_k7_checkSched L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard σ slotV hslot_inj hslot_mem
        A6 hA6_sub hdisj_A6 vs hA6_stair uArr needB baseB hu_bit hneedB_ok hbaseB_ok
        (fun i c => if Nat.beq i 0 && (Nat.beq c c1.1 || Nat.beq c c2.1 || Nat.beq c c3_f.1) then 1 else 0) _
        (fun i c hnot => by
          by_cases hi0 : i = 0
          · subst hi0; rw [hslot0] at hnot ⊢
            simp only [Fin.val_zero, ↓reduceIte]
            by_cases h123 : (Nat.beq 0 0 && (Nat.beq c.1 c1.1 || Nat.beq c.1 c2.1 || Nat.beq c.1 c3_f.1)) = true
            · rw [if_pos h123]; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h123
              rcases h123.2 with (h1 | h2) | h3
              · have hc' : c = c1 := Fin.ext h1; rw [hc']; exact hv0_hit2_of_Xc c1 (hc_in_Xc 0)
              · have hc' : c = c2 := Fin.ext h2; rw [hc']; exact hv0_hit2_of_Xc c2 (hc_in_Xc 1)
              · have hc' : c = c3_f := Fin.ext h3; rw [hc']; exact hv0_hit2_of_Xc c3_f (hc_in_Xc 2)
            · rw [if_neg h123, Nat.add_zero]; exact hhall_v0 (σ c) hnot
          · have h0f : Nat.beq i.1 0 = false := (nat_beq_eq_false _ _).mpr (fun h => hi0 (Fin.ext h))
            simp only [hi0, h0f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.zero_le _) hchkB

end E19H2R1H3R1H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  exact E19H2R1H3R1H3.h3_solution
