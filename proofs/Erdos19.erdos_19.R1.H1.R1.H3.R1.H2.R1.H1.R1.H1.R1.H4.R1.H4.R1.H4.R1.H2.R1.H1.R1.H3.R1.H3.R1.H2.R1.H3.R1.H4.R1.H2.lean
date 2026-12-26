import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H2`

Closes the `A1` (`max h = 2`) branch of `H2.R1.H3.R1.H4.R1` via packed direct schedule witnesses.
-/

namespace E19H4R1H2
open Finset E19BatchAEngine E19H1Infra E19H1Closers1

-- ============================================================================
-- Pure-GMP kernel primitives + Lehmer perm720 + checkSchedH4
-- ============================================================================

private inductive WTree
  | L (v : ℕ)
  | N (k : ℕ) (l r : WTree)

open WTree

private def nl (k a b : ℕ) : WTree := N k (L a) (L b)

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

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

private def skipIf (b : Bool) (c : Bool) : Bool := if b then true else c

private def u1Of (k : ℕ) : ℕ := pow2 k

private def u2Of (k : ℕ) : ℕ :=
  match k with
  | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 9 | 4 => 10
  | 5 => 12 | 6 => 17 | 7 => 18 | 8 => 20 | 9 => 24
  | 10 => 33 | 11 => 34 | 12 => 36 | 13 => 40 | _ => 48

private def cw1Of (k : ℕ) : ℕ :=
  match k with | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | _ => 1048576

private def cw2Of (k : ℕ) : ℕ :=
  match k with
  | 0 => 17 | 1 => 257 | 2 => 272 | 3 => 4097 | 4 => 4112
  | 5 => 4352 | 6 => 65537 | 7 => 65552 | 8 => 65792 | 9 => 69632
  | 10 => 1048577 | 11 => 1048592 | 12 => 1048832 | 13 => 1052672 | _ => 1114112

private def eppLb (k : ℕ) : ℕ :=
  if Nat.ble k 2 then 0 else if Nat.beq k 3 then 1 else if Nat.beq k 4 then 2 else 4

private def cwValidH4 (cw maxEpp : ℕ) : Bool :=
  let c0 := cw % 16
  let c1 := (cw / 16) % 16
  let c2 := (cw / 256) % 16
  let c3 := (cw / 4096) % 16
  let c4 := (cw / 65536) % 16
  let c5 := cw / 1048576
  Nat.ble c0 c1 && Nat.ble c1 c2 && Nat.ble c2 c3 && Nat.ble c3 c4 && Nat.ble c4 c5 &&
  Nat.ble c5 5 &&
  Nat.ble (eppLb c0 + eppLb c1 + eppLb c2 + eppLb c3 + eppLb c4 + eppLb c5) maxEpp

private def pick6 (d a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  match d with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def rm6 (d a0 a1 a2 a3 a4 a5 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match d with
  | 0 => (a1, a2, a3, a4, a5)
  | 1 => (a0, a2, a3, a4, a5)
  | 2 => (a0, a1, a3, a4, a5)
  | 3 => (a0, a1, a2, a4, a5)
  | 4 => (a0, a1, a2, a3, a5)
  | _ => (a0, a1, a2, a3, a4)

private def perm720 (pid t : ℕ) : ℕ :=
  let d0 := pid / 120; let r0 := pid % 120
  let p0 := pick6 d0 0 1 2 3 4 5
  if Nat.beq t 0 then p0 else
  let (b0, b1, b2, b3, b4) := rm6 d0 0 1 2 3 4 5
  let d1 := r0 / 24; let r1 := r0 % 24
  let p1 := pick6 d1 b0 b1 b2 b3 b4 0
  if Nat.beq t 1 then p1 else
  let (c0, c1, c2, c3, _) := rm6 d1 b0 b1 b2 b3 b4 0
  let d2 := r1 / 6; let r2 := r1 % 6
  let p2 := pick6 d2 c0 c1 c2 c3 0 0
  if Nat.beq t 2 then p2 else
  let (e0, e1, e2, _, _) := rm6 d2 c0 c1 c2 c3 0 0
  let d3 := r2 / 2; let r3 := r2 % 2
  let p3 := pick6 d3 e0 e1 e2 0 0 0
  if Nat.beq t 3 then p3 else
  let (f0, f1, _, _, _) := rm6 d3 e0 e1 e2 0 0 0
  if Nat.beq t 4 then (if Nat.beq r3 0 then f0 else f1)
  else (if Nat.beq r3 0 then f1 else f0)

private def perm720OkOne (pid : ℕ) : Bool :=
  let p0 := perm720 pid 0; let p1 := perm720 pid 1; let p2 := perm720 pid 2
  let p3 := perm720 pid 3; let p4 := perm720 pid 4; let p5 := perm720 pid 5
  Nat.blt p0 6 && Nat.blt p1 6 && Nat.blt p2 6 && Nat.blt p3 6 && Nat.blt p4 6 && Nat.blt p5 6 &&
  !Nat.beq p0 p1 && !Nat.beq p0 p2 && !Nat.beq p0 p3 && !Nat.beq p0 p4 && !Nat.beq p0 p5 &&
  !Nat.beq p1 p2 && !Nat.beq p1 p3 && !Nat.beq p1 p4 && !Nat.beq p1 p5 &&
  !Nat.beq p2 p3 && !Nat.beq p2 p4 && !Nat.beq p2 p5 &&
  !Nat.beq p3 p4 && !Nat.beq p3 p5 && !Nat.beq p4 p5

private theorem perm720_ok : allLt 720 perm720OkOne = true := by decide +kernel

private def stairOk6 (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let cnt (k : ℕ) : ℕ :=
    (if b0 && Nat.ble s0 k then 1 else 0) + (if b1 && Nat.ble s1 k then 1 else 0) +
    (if b2 && Nat.ble s2 k then 1 else 0) + (if b3 && Nat.ble s3 k then 1 else 0) +
    (if b4 && Nat.ble s4 k then 1 else 0) + (if b5 && Nat.ble s5 k then 1 else 0)
  Nat.beq (cnt 0) 0 && Nat.ble (cnt 1) 1 && Nat.ble (cnt 2) 2 &&
  Nat.ble (cnt 3) 3 && Nat.ble (cnt 4) 4 && Nat.ble (cnt 5) 5

private def roundOkH4 (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (perm : ℕ → ℕ) (bon : ℕ → ℕ → ℕ) (t : ℕ) : Bool :=
  let c := perm t
  let b0 := bitAt a0 t; let b1 := bitAt a1 t; let b2 := bitAt a2 t
  let b3 := bitAt a3 t; let b4 := bitAt a4 t; let b5 := bitAt a5 t
  (!b0 || !bitAt u0 c) && (!b1 || !bitAt u1 c) && (!b2 || !bitAt u2 c) &&
  (!b3 || !bitAt u3 c) && (!b4 || !bitAt u4 c) && (!b5 || !bitAt u5 c) &&
  stairOk6 b0 b1 b2 b3 b4 b5
    (bs0 + fut6 a0 t + bon 0 c) (bs1 + fut6 a1 t + bon 1 c)
    (bs2 + fut6 a2 t + bon 2 c) (bs3 + fut6 a3 t + bon 3 c)
    (bs4 + fut6 a4 t + bon 4 c) (bs5 + fut6 a5 t + bon 5 c)

private def radOf (n : ℕ) : ℕ :=
  match n with | 1 => 6 | 2 => 15 | 3 => 20 | _ => 15

private def maskOf (n idx : ℕ) : ℕ :=
  match n with
  | 1 => pow2 idx
  | 2 => u2Of idx
  | 3 => match idx with
    | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 14 | 4 => 19
    | 5 => 21 | 6 => 22 | 7 => 25 | 8 => 26 | 9 => 28
    | 10 => 35 | 11 => 37 | 12 => 38 | 13 => 41 | 14 => 42
    | 15 => 44 | 16 => 49 | 17 => 50 | 18 => 52 | _ => 56
  | _ => 63 - u2Of idx

private def unpackWit (n0 n1 n2 n3 n4 n5 code : ℕ) : ℕ :=
  let r0 := radOf n0; let a0 := maskOf n0 (code % r0); let c1 := code / r0
  let r1 := radOf n1; let a1 := maskOf n1 (c1 % r1); let c2 := c1 / r1
  let r2 := radOf n2; let a2 := maskOf n2 (c2 % r2); let c3 := c2 / r2
  let r3 := radOf n3; let a3 := maskOf n3 (c3 % r3); let c4 := c3 / r3
  let r4 := radOf n4; let a4 := maskOf n4 (c4 % r4); let c5 := c4 / r4
  let r5 := radOf n5; let a5 := maskOf n5 (c5 % r5); let pid := c5 / r5
  a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736

private def checkSchedH4 (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (wit : ℕ) : Bool :=
  let a0 := wit % 64; let a1 := (wit / 64) % 64; let a2 := (wit / 4096) % 64
  let a3 := (wit / 262144) % 64; let a4 := (wit / 16777216) % 64; let a5 := (wit / 1073741824) % 64
  let pid := wit / 68719476736
  let perm := perm720 pid
  Nat.blt pid 720 &&
  Nat.beq (pop6 a0) n0 && Nat.beq (pop6 a1) n1 && Nat.beq (pop6 a2) n2 &&
  Nat.beq (pop6 a3) n3 && Nat.beq (pop6 a4) n4 && Nat.beq (pop6 a5) n5 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 0 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 1 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 2 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 3 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 4 &&
  roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon 5

private def dSc (s : ℕ) : ℕ :=
  match s with | 0 => 65536 | 1 => 4681 | 2 => 4680 | 3 => 4672 | 4 => 4608 | 5 => 4096 | _ => 0

private def stairOk6Fast (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let acc := (if b0 then dSc s0 else 0) + (if b1 then dSc s1 else 0) + (if b2 then dSc s2 else 0) +
             (if b3 then dSc s3 else 0) + (if b4 then dSc s4 else 0) + (if b5 then dSc s5 else 0)
  Nat.blt acc 65536 && Nat.ble (acc % 8) 1 && Nat.ble ((acc / 8) % 8) 2 &&
  Nat.ble ((acc / 64) % 8) 3 && Nat.ble ((acc / 512) % 8) 4 && Nat.ble (acc / 4096) 5

private def roundOkH4Fast (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (t c : ℕ) : Bool :=
  let b0 := bitAt a0 t; let b1 := bitAt a1 t; let b2 := bitAt a2 t
  let b3 := bitAt a3 t; let b4 := bitAt a4 t; let b5 := bitAt a5 t
  (!b0 || !bitAt u0 c) && (!b1 || !bitAt u1 c) && (!b2 || !bitAt u2 c) &&
  (!b3 || !bitAt u3 c) && (!b4 || !bitAt u4 c) && (!b5 || !bitAt u5 c) &&
  stairOk6Fast b0 b1 b2 b3 b4 b5
    (bs0 + fut6 a0 t + bon 0 c) (bs1 + fut6 a1 t + bon 1 c)
    (bs2 + fut6 a2 t + bon 2 c) (bs3 + fut6 a3 t + bon 3 c)
    (bs4 + fut6 a4 t + bon 4 c) (bs5 + fut6 a5 t + bon 5 c)

private def checkSchedH4Code (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (bon : ℕ → ℕ → ℕ) (code : ℕ) : Bool :=
  let r0 := radOf n0; let a0 := maskOf n0 (code % r0); let c1 := code / r0
  let r1 := radOf n1; let a1 := maskOf n1 (c1 % r1); let c2 := c1 / r1
  let r2 := radOf n2; let a2 := maskOf n2 (c2 % r2); let c3 := c2 / r2
  let r3 := radOf n3; let a3 := maskOf n3 (c3 % r3); let c4 := c3 / r3
  let r4 := radOf n4; let a4 := maskOf n4 (c4 % r4); let c5 := c4 / r4
  let r5 := radOf n5; let a5 := maskOf n5 (c5 % r5); let pid := c5 / r5
  let d0 := pid / 120; let q0 := pid % 120
  let p0 := pick6 d0 0 1 2 3 4 5
  let (w0, w1, w2, w3, w4) := rm6 d0 0 1 2 3 4 5
  let d1 := q0 / 24; let q1 := q0 % 24
  let p1 := pick6 d1 w0 w1 w2 w3 w4 0
  let (x0, x1, x2, x3, _) := rm6 d1 w0 w1 w2 w3 w4 0
  let d2 := q1 / 6; let q2 := q1 % 6
  let p2 := pick6 d2 x0 x1 x2 x3 0 0
  let (y0, y1, y2, _, _) := rm6 d2 x0 x1 x2 x3 0 0
  let d3 := q2 / 2; let q3 := q2 % 2
  let p3 := pick6 d3 y0 y1 y2 0 0 0
  let (z0, z1, _, _, _) := rm6 d3 y0 y1 y2 0 0 0
  let p4 := if Nat.beq q3 0 then z0 else z1
  let p5 := if Nat.beq q3 0 then z1 else z0
  Nat.blt pid 720 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 0 p0 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 1 p1 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 2 p2 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 3 p3 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 4 p4 &&
  roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon 5 p5

private def nonBits4 (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match k with
  | 0 => (2, 3, 4, 5) | 1 => (1, 3, 4, 5) | 2 => (0, 3, 4, 5)
  | 3 => (1, 2, 4, 5) | 4 => (0, 2, 4, 5) | 5 => (0, 1, 4, 5)
  | 6 => (1, 2, 3, 5) | 7 => (0, 2, 3, 5) | 8 => (0, 1, 3, 5)
  | 9 => (0, 1, 2, 5) | 10 => (1, 2, 3, 4) | 11 => (0, 2, 3, 4)
  | 12 => (0, 1, 3, 4) | 13 => (0, 1, 2, 4) | _ => (0, 1, 2, 3)

private def bon0 (_ _ : ℕ) : ℕ := 0

private def bon23 (c2 c3 i c : ℕ) : ℕ :=
  (if Nat.beq i 2 && Nat.beq c c2 then 1 else 0) +
  (if Nat.beq i 3 && Nat.beq c c3 then 1 else 0)

private def bonS1 (w ca cb i c : ℕ) : ℕ :=
  if Nat.beq i w then
    if Nat.beq ca cb then (if Nat.beq c ca then 2 else 0)
    else (if Nat.beq c ca || Nat.beq c cb then 1 else 0)
  else 0

private def bonS2 (w ca cb vB cB i c : ℕ) : ℕ :=
  bonS1 w ca cb i c + (if Nat.beq i vB && Nat.beq c cB then 1 else 0)

private def bonS3 (w cw vB cB vC cC i c : ℕ) : ℕ :=
  (if Nat.beq i w && Nat.beq c cw then 1 else 0) +
  (if Nat.beq i vB && Nat.beq c cB then 1 else 0) +
  (if Nat.beq i vC && Nat.beq c cC then 1 else 0)

private def chkR1One (u0 u1 u2 u3 u4 u5 d0 vs : ℕ) (bon : ℕ → ℕ → ℕ) (code : ℕ) : Bool :=
  let n0 := 6 - 2 * d0 - (if Nat.beq vs 0 then 1 else 0)
  let n1 := 2 - (if Nat.beq vs 1 then 1 else 0)
  let n2 := 2 - (if Nat.beq vs 2 then 1 else 0)
  let n3 := 2 - (if Nat.beq vs 3 then 1 else 0)
  let n4 := 2 - (if Nat.beq vs 4 then 1 else 0)
  let n5 := 2 - (if Nat.beq vs 5 then 1 else 0)
  let b0 := 1 + (if Nat.beq vs 0 then 1 else 0)
  let b1 := 1 + (if Nat.beq vs 1 then 1 else 0)
  let b2 := 1 + (if Nat.beq vs 2 then 1 else 0)
  let b3 := 1 + (if Nat.beq vs 3 then 1 else 0)
  let b4 := 1 + (if Nat.beq vs 4 then 1 else 0)
  let b5 := 1 + (if Nat.beq vs 5 then 1 else 0)
  checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 b0 b1 b2 b3 b4 b5 bon code

private def chkR1Entry (u0 u1 u2 u3 u4 u5 d0 baseR1 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ) : Bool :=
  let skip := raw % 6
  let r0 := raw / 6
  let (r1, ok0) := if Nat.beq skip 0 then (r0, true) else (r0 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 0 bon (r0 % baseR1))
  let (r2, ok1) := if Nat.beq skip 1 then (r1, true) else (r1 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 1 bon (r1 % baseR1))
  let (r3, ok2) := if Nat.beq skip 2 then (r2, true) else (r2 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 2 bon (r2 % baseR1))
  let (r4, ok3) := if Nat.beq skip 3 then (r3, true) else (r3 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 3 bon (r3 % baseR1))
  let (r5, ok4) := if Nat.beq skip 4 then (r4, true) else (r4 / baseR1, chkR1One u0 u1 u2 u3 u4 u5 d0 4 bon (r4 % baseR1))
  let ok5 := if Nat.beq skip 5 then true else chkR1One u0 u1 u2 u3 u4 u5 d0 5 bon (r5 % baseR1)
  Nat.blt skip 6 && ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private def chkR2One (u0 u1 u2 u3 u4 u5 d0 w : ℕ) (bon : ℕ → ℕ → ℕ) (enc : ℕ) : Bool :=
  let vs := enc % 6
  let code := enc / 6
  let n0 := 7 - 2 * d0 - (if Nat.beq w 0 then 0 else if Nat.beq vs 0 then 2 else 1)
  let n1 := 3 - (if Nat.beq w 1 then 0 else if Nat.beq vs 1 then 2 else 1)
  let n2 := 3 - (if Nat.beq w 2 then 0 else if Nat.beq vs 2 then 2 else 1)
  let n3 := 3 - (if Nat.beq w 3 then 0 else if Nat.beq vs 3 then 2 else 1)
  let n4 := 3 - (if Nat.beq w 4 then 0 else if Nat.beq vs 4 then 2 else 1)
  let n5 := 3 - (if Nat.beq w 5 then 0 else if Nat.beq vs 5 then 2 else 1)
  let b0 := if Nat.beq w 0 then 0 else if Nat.beq vs 0 then 2 else 1
  let b1 := if Nat.beq w 1 then 0 else if Nat.beq vs 1 then 2 else 1
  let b2 := if Nat.beq w 2 then 0 else if Nat.beq vs 2 then 2 else 1
  let b3 := if Nat.beq w 3 then 0 else if Nat.beq vs 3 then 2 else 1
  let b4 := if Nat.beq w 4 then 0 else if Nat.beq vs 4 then 2 else 1
  let b5 := if Nat.beq w 5 then 0 else if Nat.beq vs 5 then 2 else 1
  Nat.blt vs 6 && !Nat.beq vs w &&
  checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 b0 b1 b2 b3 b4 b5 bon code

private def chkR2Three (u0 u1 u2 u3 u4 u5 d0 w baseR2 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ) : Bool :=
  let e0 := raw % baseR2; let r1 := raw / baseR2
  let e1 := r1 % baseR2; let e2 := r1 / baseR2
  let v0 := e0 % 6; let v1 := e1 % 6; let v2 := e2 % 6
  !Nat.beq v0 v1 && !Nat.beq v0 v2 && !Nat.beq v1 v2 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e0 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e1 &&
  chkR2One u0 u1 u2 u3 u4 u5 d0 w bon e2

private def chkPairs5 (c0 c1 c2 c3 : ℕ) (f : ℕ → ℕ → ℕ → Bool) (baseU raw : ℕ) : Bool :=
  let e0 := raw % baseU; let r1 := raw / baseU
  let e1 := r1 % baseU; let r2 := r1 / baseU
  let e2 := r2 % baseU; let r3 := r2 / baseU
  let e3 := r3 % baseU; let e4 := r3 / baseU
  f c0 c0 e0 && f c0 c1 e1 && f c0 c2 e2 && f c0 c3 e3 && f c1 c1 e4

private def chkPairs5Hi (_c0 c1 c2 c3 : ℕ) (f : ℕ → ℕ → ℕ → Bool) (baseU raw : ℕ) : Bool :=
  let e0 := raw % baseU; let r1 := raw / baseU
  let e1 := r1 % baseU; let r2 := r1 / baseU
  let e2 := r2 % baseU; let r3 := r2 / baseU
  let e3 := r3 % baseU; let e4 := r3 / baseU
  f c1 c2 e0 && f c1 c3 e1 && f c2 c2 e2 && f c2 c3 e3 && f c3 c3 e4

private def chkS3Row (uC baseU : ℕ) (f : ℕ → ℕ → Bool) (raw : ℕ) : Bool :=
  let (r1, ok0) := if bitAt uC 0 then (raw, true) else (raw / baseU, f 0 (raw % baseU))
  let (r2, ok1) := if bitAt uC 1 then (r1, true) else (r1 / baseU, f 1 (r1 % baseU))
  let (r3, ok2) := if bitAt uC 2 then (r2, true) else (r2 / baseU, f 2 (r2 % baseU))
  let (r4, ok3) := if bitAt uC 3 then (r3, true) else (r3 / baseU, f 3 (r3 % baseU))
  let (r5, ok4) := if bitAt uC 4 then (r4, true) else (r4 / baseU, f 4 (r4 % baseU))
  let ok5 := if bitAt uC 5 then true else f 5 (r5 % baseU)
  ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private def chkR2Slot1 (u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 d0 minW baseR2 baseR2_5 tid hdr : ℕ)
    (tS1 tS2 tS3 : WTree) : Bool :=
  let w := hdr % 6; let r1 := hdr / 6
  let mode := r1 % 3; let r2 := r1 / 3
  let vB := r2 % 6; let vC := r2 / 6
  let kw := pick6 w k0 k1 k2 k3 k4 k5
  let uw := pick6 w u0 u1 u2 u3 u4 u5
  let uB := pick6 vB u0 u1 u2 u3 u4 u5
  let uC := pick6 vC u0 u1 u2 u3 u4 u5
  let (c0, c1, c2, c3) := nonBits4 kw
  Nat.ble minW w && Nat.blt w 6 &&
  if Nat.beq mode 0 then
    let raw := tS1.get (tid * 6 + w)
    chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS1 w ca cb) e) baseR2 (raw % baseR2_5) &&
    chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS1 w ca cb) e) baseR2 (raw / baseR2_5)
  else if Nat.beq mode 1 then
    Nat.blt vB 6 && !Nat.beq vB w &&
    allLt 6 fun cB => skipIf (bitAt uB cB) (
      let raw := tS2.get ((tid * 6 + w) * 6 + cB)
      chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS2 w ca cb vB cB) e) baseR2 (raw % baseR2_5) &&
      chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS2 w ca cb vB cB) e) baseR2 (raw / baseR2_5))
  else
    Nat.beq mode 2 && Nat.blt vB 6 && Nat.blt vC 6 && !Nat.beq vB w && !Nat.beq vC w && !Nat.beq vB vC &&
    allLt 6 fun cw => skipIf (bitAt uw cw) (
      allLt 6 fun cB => skipIf (bitAt uB cB) (
        chkS3Row uC baseR2 (fun cC e => chkR2One u0 u1 u2 u3 u4 u5 d0 w (bonS3 w cw vB cB vC cC) e)
          (tS3.get (((tid * 6 + w) * 6 + cw) * 6 + cB))))

private def chkR2Slot3 (u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 d0 baseR2 baseR2_3 tid hdr : ℕ)
    (tS1 tS2 tS3 : WTree) : Bool :=
  let w := hdr % 6; let r1 := hdr / 6
  let mode := r1 % 3; let r2 := r1 / 3
  let vB := r2 % 6; let vC := r2 / 6
  let kw := pick6 w k0 k1 k2 k3 k4 k5
  let uw := pick6 w u0 u1 u2 u3 u4 u5
  let uB := pick6 vB u0 u1 u2 u3 u4 u5
  let uC := pick6 vC u0 u1 u2 u3 u4 u5
  let (c0, c1, c2, c3) := nonBits4 kw
  Nat.blt w 6 &&
  if Nat.beq mode 0 then
    chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS1 w ca cb) e)
      baseR2_3 (tS1.get ((tid * 6 + w) * 2)) &&
    chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS1 w ca cb) e)
      baseR2_3 (tS1.get ((tid * 6 + w) * 2 + 1))
  else if Nat.beq mode 1 then
    Nat.blt vB 6 && !Nat.beq vB w &&
    allLt 6 fun cB => skipIf (bitAt uB cB) (
      chkPairs5 c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS2 w ca cb vB cB) e)
        baseR2_3 (tS2.get (((tid * 6 + w) * 6 + cB) * 2)) &&
      chkPairs5Hi c0 c1 c2 c3 (fun ca cb e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS2 w ca cb vB cB) e)
        baseR2_3 (tS2.get (((tid * 6 + w) * 6 + cB) * 2 + 1)))
  else
    Nat.beq mode 2 && Nat.blt vB 6 && Nat.blt vC 6 && !Nat.beq vB w && !Nat.beq vC w && !Nat.beq vB vC &&
    allLt 6 fun cw => skipIf (bitAt uw cw) (
      allLt 6 fun cB => skipIf (bitAt uB cB) (
        chkS3Row uC baseR2_3 (fun cC e => chkR2Three u0 u1 u2 u3 u4 u5 d0 w baseR2 (bonS3 w cw vB cB vC cC) e)
          (tS3.get (((tid * 6 + w) * 6 + cw) * 6 + cB))))

set_option maxRecDepth 200000 in
private def T_R1 : WTree := N 2564324 (N 1146793 (N 452024 (N 220919 (N 113384 (N 66134 (N 29218 (N 19094 (nl 18884 0x28cfeec03e19a664d7f92ced7cb69544b17672 0x26105f9e1e828fcc5d22a7fb3d391b2d75af92) (nl 29008 0x26105f9e1e828fcc0aef6b95d2b1c3afd0f972 0x2cd039b112debcd629fbf0a4e3934b2e922426)) (N 59609 (nl 32592 0x8e31d870515b4c1c771478374373a922f8a442 0xaacc9a85bb6a0855a14f01c476662a6ceff0c2) (nl 65474 0x26105f9e1e828fcc5d22a7fb67b3c8120e0612 0x26105f9e1e828fcbf97a51d1d1c35bddeafbf2))) (N 76258 (N 69284 (nl 66344 0x26105f9e1e828fcc5d22a7fb67b3c8120e0612 0x26105f9e1e828fcc0aef6b95b933f4e9d41192) (nl 69704 0x26ec9942e351a198feee1d5a8c73894c99a222 0x26105f9e2d210a1f2acdf80551c9573b6e1192)) (N 79828 (nl 76468 0x25f153db4597988f01bd9dd2e0adb6f22cdf36 0x25f153db4597988f14ba58a4ea077bc541d6c2) (N 83202 (L 0x2c397672780135379580839a3710708864ebc2) (nl 112724 0xaacc9a84eb3c25489efd3a8bd11ba5dbf107f2 0x2fb39dd765a86d8d5ba9ef613d27f7d893662))))) (N 133812 (N 121274 (N 119684 (nl 113594 0x26105f9e1e828fcc5aff0aeb547d8c08073a92 0x26105f9e1e828fcbea83136e4accfdd73e1612) (nl 120314 0xa02ce4b07b94029ccd10bf74e75a209db9a2 0x164a16781e3128690316950063865666540612)) (N 123718 (nl 123508 0x26105f9e1e828fcc5d22a7fb6a88423624ea92 0x25f153db4597988f01bd9dd2e0809a46a6f226) (N 130438 (L 0x25f153db22d71957334dcb725f231456b6a332) (nl 131384 0x2c397672780135379580839a5eb6a348e65dc2 0x5f14e5593100676015d55aeb3958d3edbbaad6)))) (N 170729 (N 167369 (nl 134534 0xadbe6abc9762bbe756045429a58aa79bfbcbc2 0x27c3e8fcb03b39159166fbedf03896ff7d44f2) (nl 170519 0x5ed8973fe2c1ae94a3e839f818d1b16d514d92 0x14018708cf5433699c8ce7235a4b783b2d092)) (N 177717 (nl 177493 0x5ed8973fe2c1ae94a3e839f818d1b16d514d92 0x25f153db4597988f14ba58a4ea077bc4d38ee2) (N 180853 (L 0x8121229d8a8b9aa8daa7a701d0fdbecefa32) (nl 181077 0x2cd039b0a35870eaa09bb28d1b7e046fca6b72 0xaacc9a85c39fe5f882c3aebb8a29e75f8707f2)))))) (N 279659 (N 271529 (N 224967 (N 222299 (nl 221339 0x5f14e558c12ac1a8d22b92535f869593de0612 0x62000237b23d2eda69191aabfdd38dafed4212) (nl 224743 0x27c3e8fcb03b39159166fbed6b49b6cbbb7ea2 0x25f153db22d71957334dcb725f2314567fba52)) (N 231687 (nl 231463 0xaa68185c492fe088ef1e1ead0cb6436152cfb2 0x2cd039b0a35870eaa09bb28d1b7e046fca6b72) (N 232409 (L 0xadbe6abc9762bbe756045429a58aa79bfbcbc2) (nl 235769 0x27c3e8fcb03b39159166fbedf03896ff7d44f2 0x27c3e8fc71726140d91c7fa97deff23e469472)))) (N 275143 (N 272699 (nl 271739 0x5f43ccc186b8c2683e6043d0e8c146777e6212 0x62359cf877eef0f1f3be7c0db4ff98f3e67112) (nl 273374 0x27f2d0655d3e6ffda3c237da26e0a7ec673392 0x5f43ccc1de039e48283096d7e6c1afbea23d46)) (N 275577 (nl 275353 0x117e45ff8a95d4aee5b4f858641acac271052 0x25f153db22d71957334dcb725f2314567fba52) (N 278713 (L 0xaa68185b7901fd7cff5fc48de16a28997acbb2) (nl 278937 0x162b0ab54546312c0ce1820f9459dd411be562 0xad8c29a6ff50a517ab93dafb872ba54580ccb2))))) (N 303749 (N 286169 (N 282809 (nl 282311 0x25f153db4597988f028eb5307b03e1f1179df2 0xadbe6abc9762bbe756045429a58aa79bfbcbc2) (nl 283274 0x27c3e8fcb03b39159166fbedf03896ff7d44f2 0x5f14e5593100676015d55aeaa72fde0e052a26)) (N 286649 (nl 286424 0x27c3e8fc71726140c6f0dc347db560e82a5672 0x27c3e8fcb03b39159166fbedf03896ff7d44f2) (N 296774 (L 0x5f14e5593100676015d55aeb2b2000ef0c6e26) (nl 300374 0x25ff9f41e0b84554e8dd804b709dd8d37daf62 0x5f14e5593100676015d55aeb2b1341f9e885c6)))) (N 435134 (N 387643 (nl 384283 1 0x27c1e6628a5b2b7ae762c4ac2f6362cb07e0ba) (nl 434683 0x27c1e66203a1c8f512d3507d3a1615d205fd3a 0x2e1ac955eefaf0372187b28c6c954bc3f1071a)) (N 438284 (nl 438043 0x33ec52553683b670d93a5b10117a05af897dca 0x8f099a85063fbc2e5d838cc366e8098b6ced5a) (N 438509 (L 0x6091b612b4d70acbf07740ae28c4a736892eca) (nl 448634 0x33c0c49895dc2806adbe919d7d201c6a152a9a 0x5f31ee819c1ac65150c74b28bdd08ace3ea1da))))))) (N 937077 (N 872534 (N 654524 (N 488909 (N 488667 (nl 452249 0x699967cba28831730b1df9374c105927a906ea 0x689e22645253e401e046bf542119cd86d3688a) (nl 488894 0xab721b85bdc79f5954a7e80d4e2cbd6b7e408a 0x6091b612b756315e6c20ac921283e5db71133a)) (N 499274 (nl 499034 0x6091b612b4d70acbf07740ae28c4a736892eca 0x608b02ba9337c66deeaff6d53ca4e3df2f076a) (nl 499499 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x5f31ee819c1ac65145dba95ddffc2ac8ac81da))) (N 825704 (N 824624 (nl 654749 0x103459b80fd950ec545d29bdea9847143f4ecc 0x103459b80fd950ec545d29bdea9847143dec6c) (nl 825284 0x946ef4e2884f64ace9947fc6299c04840aa2e 0x43bf5ab952835aab4885cfe12e9d8218b405e)) (N 835828 (nl 835408 0x1971ba9d5bc5d7ced59200e318aeaa4a06e44e 0x43bf5abad3b1ae86de73840fba8d149f28036) (N 842576 (L 0x25f153db1c7d1ba81e0ea4b91562480e8180de) (nl 871874 0x5f14e5592f9fee56dae64ab9965d77bbb69a6e 0x6b9a14124694776335f10610e84812e6f1ede))))) (N 893186 (N 877274 (N 875684 (nl 872954 0x117e46065b54b22ef16d7e95df14bcaa626de 0x5eb0632f47d9ff7a45ba223e3c208787a082ce) (nl 876314 0x43bf5abf7c85508838cfd866c8d8af82b3ade 0x61d4747ad9ed095fdc35212118548824a6e48e)) (N 883078 (nl 882658 0x61d4747b4d94c0667ef6e8593cddc60cde88ce 0x117e4601b69dc82bce9e5b09c3288cc94e226) (N 886438 (L 0x25f153db1c3b5027f9dbe528487707757fe75e) (nl 887384 0x162b0ab54546312c043a8d2e271005e1b3d75e 0x25f153db4597988f66ed950aa9796f5d5fbdc6)))) (N 926519 (N 894149 (nl 893684 0x6206b59009b491df4d5d45ae3f71a16d87c0ee 0x26ec994330b8f3c0e942c983322b7d2de5232e) (nl 907649 0x5f14e5593100676015d55aeb2c216dad7f3726 0x5f14e5593100676015d55aeb2c216dad7f3726)) (N 929879 (nl 926729 0x1401870fa01310e0bbfa4426bb6d3d57b4f9e 0x5ed8973fdc25e5656a7653ae956a85b800589e) (N 936643 (L 0x140187086597a073b8bfb46c68c25c20efbae) (nl 936853 0x43bf5abad3b1ae86de7383febc6624d32361e 0x25f153db22e1a04d0e3d2ac93c2c68c33580de)))))) (N 994919 (N 983893 (N 978299 (N 976919 (nl 940451 0x812121cd5ca88d9de1eb8cfa540099639d5e 0x5f14e5599913b12696c3c4ff52bb8ef95f9a6e) (nl 977339 0x4678368986fe3724b73fe4ff62bfd28b0f94e 0x620002377a9497c9a41c21eaa1f2fa5630304e)) (N 980489 (nl 980279 0x62000237ee3c4ed046dde922c67c383d790ade 0x5f14e558ba8ef87998b9ac093d869edc187f4e) (N 981449 (L 0x46783689b399b50ecde58afdd8f397260f54e) (nl 982124 0x26ec994330b8f3c0e942c982ac7b6b56ea0ede 0x5f14e5593100676015d55aeb2b2abe9dfa3d46)))) (N 987687 (N 984327 (nl 984103 0x117e4601b69dc82bce9e5af62350519871e5e 0x25f153db1c3b5027f9dbe528487707757fe75e) (nl 987463 0x812121c6b65868a9ce3a4934835b31feadde 0x162b0ab54546312c043a8d2e271005e1b3d75e)) (N 991061 (nl 988409 0x372f1589a83b54c2bbf59331f161b3f3401de 0x25f153db4597988f66ed950a17f2fc331afc2e) (N 991559 (L 0x6206b59009b491df4d5d45ae3f71a16d87c0ee) (nl 992024 0x26ec994330b8f3c0e942c983322b7d2de5232e 0x5f14e5593100676015d55aea7d1549a97c9da6))))) (N 1038311 (N 1009124 (N 995399 (nl 995174 0x26ec99432d746aae701f146ba65e3f758634ae 0x5eb0632fbec63f9363c33b9e0e9a84de40a32e) (nl 1005524 0x5f14e5593100676015d55aeb2b2000ef0c6e26 0x5f14e5593100676015d55aeb2b1acfeb8b4d9e)) (N 1034503 (nl 1012499 0x5f14e5593100676015d55aeb2b1341f9e885c6 1) (N 1034951 (L 0x117e45ff20d941bb4e9693b6f959fcaefde5e) (nl 1037863 0x5eb0633026e24f2627992f3b29b87f6e61adde 0x43bf5ab7ef804e589d50bfa7114d45e11b61e)))) (N 1045574 (N 1039274 (nl 1038809 0x61d4747bb3ccbff00498371178dc319c0ac1de 0x27d2a6be3291a6cc8440dd6e73e6afbcff7c2e) (nl 1045529 0x25f153db4597988f66ed9509ed6301c49f76b6 0x26ec9942eb5452bd017403390f8d6e778ea4ae)) (N 1140283 (nl 1052774 0x26ec994330b8f3c0e942c983322b7d2de5232e 0x25f153db4597988f66ed950a9b688806b54d9e) (N 1143433 (L 0x51ea97b6d0691299504f174623798159169ba) (nl 1143884 0x27c1e6628a5b2b7ae762c4ac2f6362cad081ba 0xe7c58c94d282b6217dccc33c4bb43fc55eeca)))))))) (N 1797959 (N 1690199 (N 1631024 (N 1204634 (N 1160774 (N 1147259 (nl 1147034 0x27c1e66203a1c8f500a7ad08b8c185baf7654a 0x27c1e6624b7f9c9bde691db943c97f46e5b8da) (nl 1157384 0x213e7f2a357fa4c69c161274025d19b4129a9a 0x25fd9ca772e7ad092d75dba832cb99f1d551da)) (N 1197403 (nl 1160999 0x69960e1f7d71ca1306768d92c8e8e244b2f6ea 0x6836468ed0798aa48b0f281c8fc70778ab588a) (nl 1197434 0x2e10bc51407f2dbcd1211418442cf7a22ced5a 0x6091b612b4d70acbf07740ae28c4a736892eca))) (N 1255034 (N 1248044 (nl 1248027 0x5f31ee819c1ac65150c74b28bdd08ace3ea1da 0xab721b85bee64ce1791e5ff12274b45c28af8a) (nl 1248059 0x6091b612b756315e0b80f3598dd7ad3b72ed5a 0x6091b612b4d70acbf07740ae28c4a736892eca)) (N 1255499 (nl 1255274 0x27d2a6be8047a24be38f74ffc615cd82f4e13a 0x5f31ee819c1ac65146af0ccb923390e07be1da) (N 1363274 (L 0x5f31ee819c1ac65145dba95ddffc2ac8ac81da) (nl 1363499 0x103459b80fd950ec545d29bdea9847143f4ecc 0x103459b80fd950ec545d29bdea9847143dec6c))))) (N 1653524 (N 1641808 (N 1632314 (nl 1631684 0x94a8227e810f106dfd9f0b3404baf8bda62da 0x117e4601c1f7492237e21d2ee5ffe2815061a) (nl 1633274 0x2c5fa7e8662719837323753bba9fae4c478dfa 0x5eb0632fbb81b680e87be976d79c5db0908dfa)) (N 1643384 (nl 1642438 0x117e46002e7d878305e1782dbe888b43e6426 0x162b0ab54a2cfec79983c4a93d526e69f7859a) (N 1652560 (L 0x5eb0632fbb81b680e87be976e2cb8b9c6d3cc6) (nl 1652834 0x6206b59009b491df4d5d45ae3f71a16d88002a 0x5f14e5592f9fee56d900353d5072d5786ad85a)))) (N 1685669 (N 1682519 (nl 1667024 0x5f14e5593100676015d55aeb2c216dad7f3726 0x5f14e5593100676015d55aeb2c216dad7f3726) (nl 1682729 0x1401870fa01310e6c899d903448155b05930a 0x5ed8973fdc25e565c32ce7e507e498e5bb9c0a)) (N 1687049 (nl 1686089 0x1401870fa0e59c1a09cdc6ede88bea578030a 0x61d4747ad9dfe0aca840a60b64000117d3840a) (N 1689029 (L 0x5ed897404fcd9c6c68124c2d42788cfb22269a) (nl 1689239 0x1401870fbb09e4a45c30f84b86695cbb3510a 0x6206b58f92fcf4925fc5cfdf0ef0a7f7bbc90a)))))) (N 1740599 (N 1700309 (N 1693077 (N 1692643 (nl 1690874 0x1401870fa01310e0bbfa4426bb6d3d671389a 0x5ed897404fcd9c6c68124c2d42788cfb23a3d6) (nl 1692853 0x117e4601b69dc82bce9e5af617de2ffb5824a 0x25f153db1c3b5027f9dbe5281dfc5a911f2f1a)) (N 1696437 (nl 1696213 0x812121c6b65868a9ce3a49293980e4e5318a 0x162b0ab54546312c043a8d2dfc9558fd531f1a) (N 1697159 (L 0x372f1589a83b54c2bbf59332788cbfc7e8e8a) (nl 1699811 0x25f153db4597988f66ed950a975845314e23aa 0x6206b59009b491df4d5d45ae3f41d5564689aa)))) (N 1704149 (N 1703669 (nl 1700774 0x26ec994330b8f3c0e942c9832f570309d1f3da 0x5f14e5593100676015d55aeaa79076dfa1d126) (nl 1703924 0x26ec99432d746aae701f146c250f15c5a3806a 0x5eb0632fbec63f9363c33b9e0bc60aba2d73da)) (N 1717874 (nl 1714274 0x5f14e5593100676015d55aeb2b2000ef0c6e26 0x5f14e5593100676015d55aeb284655c7781e4a) (N 1721249 (L 0x5f14e5593100676015d55aeb2b1341f9e885c6) (nl 1739639 1 0x467836824c82c6b11468fa17d311c916da16a))))) (N 1754069 (N 1743687 (N 1743043 (nl 1741499 0x5f14e5592e36af80d2e71ab7b6817f756de1da 0x5f14e5593100676015d55aeb2b2abe9dfa3d46) (nl 1743463 0x117e46002e7d878305e1781f680c69c4e0eca 0x162b0ab54a2cfec79983c4a93d526e69f7859a)) (N 1750435 (nl 1744409 0x372f1589f6a82e7e156250b962a9d4f8d760a 0x5eb0632fbb81b680e87be976d37edb951d065a) (N 1750709 (L 0x6206b59009b491df4d5d45ae3f71a16d88002a) (nl 1751399 0x5f14e5592f9fee56d900353d5072d5786ad85a 0x5f14e5593100676015d55aeaa79076dfa1d126)))) (N 1793863 (N 1764899 (nl 1754549 0x5f14e5592dfda9cd9c6e5ab1d33ce8fd3313ea 0x5eb0632fbec63f9363c33b9e0e9a84de44585a) (nl 1793653 0x5f14e5593100676015d55aeb2b1acfeb8f02ca 0x117e45febc64d76be55015f3927ffa4bdceca)) (N 1794809 (nl 1794311 0x372f1589f6a82e7e156250a241b6e48f0ceca 0x162b0ab629354e737b62d1a61fb32a224f760a) (N 1795274 (L 0x117e46065b54b22ef16d7e9ddfdc830e9465a) (nl 1797685 0x5eb0632fbb81b680e87be976540215f230bf26 0x61d4747bb3ccbff00498371178dc319bffb30a))))))) (N 2011034 (N 1869749 (N 1819124 (N 1804949 (N 1804679 (nl 1798649 0x8121223a9fdaefe7e0d429507d90448ab22a 0x25f153db4597988f66ed950a17de2efac4aa36) (nl 1804724 0x5f14e5592f9fee5641948dc7d4c0f2e3efd3ea 0x5f14e5592f9fee56d900353d5072d5786ad85a)) (N 1808774 (nl 1805399 0x26ec994330b8f3c0e942c983322b7d2de8d85a 0x5f14e5593100676015d55aeb2b2000ef0c6e26) (nl 1812149 0x5eb0632fbb81b680e87be976d78c6efe2552ca 0x25f153db4597988f66ed950a9b688806b902ca))) (N 1855543 (N 1852183 (nl 1849033 0x5f14e5593100676015d55aeb2b1341f9e885c6 0x1f73e83e79d79d04a51f17edf4a8b9c5ad43a) (nl 1852634 0x27c1e6628a56c89480bbf0fa7e6ba2287ba1ba 0xe7c91f6e794ae152bbb30aaf1121f623b29da)) (N 1856009 (nl 1855784 0x27c1e66203a1c8f4d2a5ad9263aa19337ebada 0x608b02ba9a7d75461aaa3970844c8ca296c06a) (N 1866134 (L 0x342c6c7558eb2f489e3fd612dbe35b3fb08a9a) (nl 1869524 0x5ec6b9000de4c4758e5b235841113fe61da86a 0x6960735ed0c5ede20a05a62ffbe0c79c90e6ea))))) (N 1957259 (N 1906409 (N 1903259 (nl 1902583 0x6832ece2c41de22642c4aa31b920fe6087088a 0x27c1e6628a5b2b7ae762c4ac2f6362cb07e0ba) (nl 1905943 0x342c6c7558eb2f48fd5ca25b2e81b85d61eeca 0x27c1e661eb1fc4ea45ac59951e07fcc4d7254a)) (N 1956553 (nl 1916759 0x27c1e6624b7f9c9bde691db943c97f46e5b8da 0x25fd9ca772e7ad092d75dba832cb99f1d551da) (N 1956584 (L 0x2e10bc51407f2dbcd1211418442cf7a22ced5a) (nl 1956809 0x6091b612b4d70acbf07740ae28c4a736892eca 0x6091b612b4d70acbf07740ae28c4a736892eca)))) (N 2007177 (N 1964009 (nl 1960634 0x342c6c7558eb2f489e3fd612dbe35b3fb08a9a 0x5f31ee819c1ac65150c74b28bdd08ace3ea1da) (nl 1970774 0x5f31ee819c1ac65150c74b28bdd08ace3ea1da 0x699967cba2918cf82aa984b98ced6ac210e6ea)) (N 2007209 (nl 2007194 0xab721b85bf28186297d49d6cbb7e18ce1c169a 0x6091b612b797fcde703017db7452c54805aa5a) (N 2007419 (L 0x6091b612b4d70acbf07740ae28c4a736892eca) (nl 2007659 0x6091b612b756315e0b80f3598dd7ad3b72ed5a 0x6091b612b4d70acbf07740ae28c4a736892eca)))))) (N 2506212 (N 2173274 (N 2018024 (N 2011499 (nl 2011274 0x6091b612abe6519db42728a822f814db53b56a 0x5f31ee819c1ac65146af0ccb923390e07be1da) (nl 2014409 0x5f31ee819c1ac65145dba95ddffc2ac8ac81da 0x27d2a6be8047a24be38f74ffc615cd82f4e13a)) (N 2021624 (nl 2021399 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x699967cbf0129ace8f75a89713dfc76ae02512) (N 2072024 (L 0x689e22645253e40202e1ced4cd993ecd94dfb6) (nl 2072249 0x103459b80fd950ec545d29bdea9847143f4ecc 0x103459b80fd950ec545d29bdea9847143dec6c)))) (N 2455602 (N 2227499 (nl 2224124 0x103459b80fd950ec545d29bdea9847143f4ecc 0x9e404e4b588798eb1d73f119150f3a380cd614) (nl 2455392 1 0xa8b3df6cbdfffadf3864d0b3c746f02a3f9ae)) (N 2500874 (nl 2458976 0xaa72d0e86d5a7f11297489b7a9518d7d5b2d5e 0xb151b6be94ad7149764e259c0a64779801d4f2) (N 2502642 (L 0x685068666411467d9ca0525a387a62f67277de) (nl 2502852 0x9c239a3e76bb0148f6334788d47f83434b1ee 0xaa72d0e86d5a7f112975afbf3651b0d8de0dde))))) (N 2553252 (N 2510549 (N 2509586 (nl 2507144 0xad978dbcce7064fb812e98d0de916b778591de 0x1f9eca66c8424345971380baccd0de34acf9e) (nl 2510294 0xb151b6be94ad7149764e259c0d0925a4dab8e2 0x608db0dddbb500c63e15e4b2d22caef4a184ae)) (N 2513924 (nl 2510774 0x608db0ddcf50da30260e1fe80f5612ca7ab32e 0x6963218258475ca496d92844c862a595580cba) (N 2524049 (L 0x608db0ddcf50da30260e1fe80f5612ca7ab32e) (nl 2524499 0x608db0ddcd0097f3ac4d7829693be01af8b32e 0x5ec967234afae4da8bec0578d7393bb8759d9e)))) (N 2557544 (N 2556612 (nl 2553476 0xab721b84e687cfad91bdfc105ef3552b268e5e 0xaa72d0e945b8fc46275ec5bec856f7b3bacdde) (nl 2556836 0xae962cd078590e1207827c50fc02162ef1861e 0xb0baf3806474ab759712650e1e37c8b78191de)) (N 2558024 (nl 2557799 0x1f9eca66c842433b7ed5238db33509289169e 0x1f9eca6da50c6c934eebed40f60cd97450c2e) (N 2560904 (L 0xb33df74d723b593945dc109fb45ea279f379a) (nl 2560949 0x608db0dddbb500c63e15e4b2d22caef4a184ae 0x608db0ddcf50da30260e1fe80f5612ca7ab32e))))))))) (N 4191284 (N 3471959 (N 3312612 (N 2716184 (N 2665769 (N 2662168 (N 2571749 (nl 2571299 0x608db0ddcf50da30260e1fe80f5612ca7ab32e 0x1f9eca6d9a2c915f7bff1a0f8fd49bce90c2e) (nl 2659018 0x5ec967234afae4da8bec0578d7393bb8759d9e 0x51ea97acddcb632ce84fddec48db926f4703a)) (N 2662634 (nl 2662409 0x27c1e66203a1c8f500a7ad08b8c185baf7654a 0x27c1e6624b7f9c9bde691db943c97f46e5b8da) (nl 2665542 0xe7ccb24820130c843ec4b8dcb64ee82bdeeca 0x1ed317fda88ed60d28691f47affc2e1a1c4da))) (N 2676374 (N 2675909 (nl 2665784 0x27c1e66203a1c8f512d3507db8fc1712973c4a 0x27c1e6624b7f9c9bde691db943c97f46e5b8da) (nl 2676149 0x27c1e661f4ed6021df86fe2117b5404bccf76a 0x25fd9ca772e7ad091f53eabf5c2308d82b11da)) (N 2712809 (nl 2712778 0x25fd9ca772e7ad092086249c881a664b88b1da 0x2e1ac95565922737b07dc581da16747250ed5a) (N 2716152 (L 0x2e1ac9556431ae2eca791e8f47b18a36252eca) (nl 2716169 0xab721b85bee64ce293ef7237aa0b7c53fa5f8a 0x6091b612b756315e0b80f3598dd7ad3b72ed5a))))) (N 3261792 (N 2766794 (N 2723399 (nl 2723159 0x6091b612b4d70acbf07740ae28c4a736892eca 0x27d2a6be8047a24be38f74ffc615cd82f4e13a) (nl 2723624 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x5f31ee819c1ac65143b3122d11a728e09ab1da)) (N 2773799 (nl 2773769 0x6091b612b756315e0b80f3598dd7ad3b72ed5a 0x27d2a6be416c136ce86ebb1540ed504b5084aa) (N 2878649 (L 0x27d2a6be8047a24be38f74ffc615cd82f4e13a) (nl 2878874 0x6710a5bcecb0a47fc704e2bb3ad472b0446f8 0x6710a5bcecb0a47fc704e2bb3ad472b0446f8)))) (N 3269444 (N 3263144 (nl 3262212 0xa8ed0d072e9f65f57cecf6d15907bd19dc25a 0xad9a750da635b4281e4e0682732002f454f60a) (nl 3268960 0x52190cba55f594b4e4ab4d6f600cc591e89ca 0xb1878aacf4d47be1339fb7a4752da99298b8e2)) (N 3283424 (nl 3269924 0x63b55503149035dd32ef617e1ad91767e463ea 0x63b55503098c885053b30fd50a543e24ae685a) (N 3310874 (L 0x63b5550305dbcd0aa126f4f43307a6263a685a) (nl 3312402 0x6850a193fe7dc930b4d1cf3f99f6a88731e95e 0xab721b84e6ce48ef0a5eeb4849c044adeb4eca)))))) (N 3337874 (N 3320099 (N 3314024 (N 3313544 (nl 3312836 0xadcd287e6c433bada595d40650381241654eca 0xad9a750e7e4db81a8d183371c5120209cef60a) (nl 3313799 0x6091b612b756315dcaa77f04fe7b7265454eca 0x6091b612a94f30862419c37527e65116a4c65a)) (N 3316694 (nl 3316210 0xb37724e7de77dde8e57cc1b05987463157b1a 0xad9a750e7966ea7ed53f06bef76ddf3322d30a) (N 3317174 (L 0x27d2a6be1025aa1f79e59ef6e606e8ecd2a79a) (nl 3320054 0x27d2a6be33651294a4afd01d8b0e1fd752e22a 0x53ef0bdd4281e47d7459726b5336ea5ddd83ea)))) (N 3323924 (N 3320774 (nl 3320324 0x63b55503098c885057fb0dfa3f12a27623085a 0x63b55503098c885057fb0dfa3f12a27623085a) (nl 3323474 0x6998f570b82838d5e9dc42fc61c0565b557b1a 0x6091b612ac93b998a18576b181b5a88323085a)) (N 3327749 (nl 3327299 0x6091b612ac93b998a18576b181b5a88323085a 0x6091b612abe6519db202c793044466b7fcc65a) (N 3330674 (L 0x5f31ee819c1ac65145d7113fac065b095502ca) (nl 3334499 0x27d2a6be8047a24be38f74ffc615cd82f4e22a 0x5f31ee819c1ac65145d7113fac065b095502ca))))) (N 3384659 (N 3371159 (N 3367768 (nl 3341249 0x68392ddfa7fc2dbe9259a6f9f2d90d540f9dde 1) (nl 3370918 0x1f73e832f6e03ceefb960e918e3db241bdaba 0x27c1e66203a1c8f4d2a5ad9263aa19337ebada)) (N 3374292 (nl 3371384 0x608b02ba9a7d75461aaa3970844c8ca296c06a 0xe7d04521c6db37b57cab004f7bbc9e8a329da) (N 3374519 (L 0xab6b682d9df67c8491f6bdb0db6e7fd6f89c6a) (nl 3374534 0x608b02ba9e9ee061d738364bae9038904363da 0x608b02ba9a7d75461aaa3970844c8ca296c06a)))) (N 3421784 (N 3385124 (nl 3384899 0x608b02ba8fea778ea3ebe3ef0a7797111a4dfa 0x5ec6b9000de4c475823e0bb53fee7a6267286a) (nl 3421318 0x5ec6b9000de4c47585be84bac8b07bf503c86a 0x27c1e661eb1fc4ea45ac59951e07fcc4d7254a)) (N 3425144 (nl 3424692 0x27c1e6624b7f9c9bde691db943c97f46e5b8da 0xaaca97eb4ddb3b89decc3a0205693f6ae274da) (N 3435284 (L 0x27c1e66203a1c8f512d3507db8fc1712973c4a) (nl 3471928 0x27c1e661f4ed6021df86fe2117b5404bccf76a 0x2e1ac95565922737b07dc581da16747250ed5a))))))) (N 4076099 (N 3529769 (N 3479159 (N 3475319 (N 3472634 (nl 3472184 0x2e1ac9556431ae2eca791e8f47b18a36252eca 0x2e1ac9556431ae2eca791e8f47b18a36252eca) (nl 3475302 0x6cebee25024dd997747721ff579fc901b97dca 0xab721b85bf28186297d49d6cbb7e18ce1c169a)) (N 3475544 (nl 3475334 0x6091b612b797fcde703017db7452c54805aa5a 0x6091b612b4d70acbf07740ae28c4a736892eca) (nl 3475784 0x6091b612b756315e0b80f3598dd7ad3b72ed5a 0x6091b612b4d70acbf07740ae28c4a736892eca))) (N 3486149 (N 3479624 (nl 3479399 0x6091b612abe6519db42728a822f814db53b56a 0x5f31ee819c1ac65146af0ccb923390e07be1da) (nl 3482534 0x5f31ee819c1ac65145dccf656cf99eb88261da 0x27d2a6be8047a24be38f74ffc615cd82f4e13a)) (N 3489749 (nl 3489524 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x699967cbece6571d5c146e18358a408476c6ea) (N 3525944 (L 0x689e22645253e40202e2f4dc5a95a6ffeb088a) (nl 3526394 0x6091b612b797fcde703017db7452c54805aa5a 0x6091b612b756315e6c20ac921283e5db71133a))))) (N 3692249 (N 3536774 (N 3533144 (nl 3529799 0x6091b612b756315e6c266ab7d377298b4468da 0x6091b612abe6519db42728a822f814db53b56a) (nl 3536549 0x27d2a6be416c136ce86ebb1540ed504b5084aa 0x608b02ba9337c66deeaff6d53ca4e3df2f076a)) (N 3587399 (nl 3536999 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x5f31ee819c1ac6532c8976dc4029d67be6e1da) (N 3587624 (L 0xfe74b42f39d2d939fccd27c87d64cf1288274) (nl 3688649 0xfe74b42f39d2d939fccd27c87d64cf1288274 0x105280c47f123d5cf2a6ed4e74e21ead4256f8)))) (N 4071986 (N 4070249 (nl 3695624 0x103459b80fd950ec545d29bdea9847143dec6c 1) (nl 4071776 0x68bc104327204dbf8af7d9973ec02669c9e95e 0xab753c042a8e2c08d1cce1f64d8b1dd87b4a3a)) (N 4072949 (nl 4072904 0xadd048fcde326179f4ce05a13dc7e89660121a 0x6094d69129455729a0bcc4406cbb65303d3eca) (N 4075360 (L 0x6094d6911b3a3e471d03368eea8ecde18c765a) (nl 4076054 0xae994d4fbdbfe3779d4cec91884c6cb5e9cb3a 0x27d5c73cfde87357d1e69ebc17b83e30c9679a)))))) (N 4133684 (N 4097249 (N 4083074 (N 4076774 (nl 4076324 0x27d5c73ca55020559b74e2222f02ee7ee3a22a 0x27d5c73ca55020559b74e2222f02ee7ee3a22a) (nl 4080149 0x699c884a623950002e515d139dc4b2cbc21a9a 0x310fba0aefb7b494b49f1c02394ad43b021a9a)) (N 4086449 (nl 4083299 0x6094d6911e7ec759984a88b625aa772ab3c85a 0x6094d6911e7ec759984a88b625aa772ab3c85a) (N 4089824 (L 0x6094d6911dd57768e89900418e3a863cbc765a) (nl 4090499 0x27d5c73cf236c81718014c9931583ee45da22a 0x5f350f000e09ec1c7a438cb5daaa04b62d02ca)))) (N 4127384 (N 4126918 (nl 4100624 0x68a142e2c44309cf1e0b762e65aa0c469b9dde 1) (nl 4127159 0x1f73e832f6e03ceaf8bbdfe42fc851c6a28da 0x1f73e832e9121c60da55c0dc29a6f00a1a06a)) (N 4130309 (nl 4130278 0x6cb68c91d59f5b5ca821df31319705250f77da 0x27c1e66203a1c8f4d2a5ad9263aa19337ebada) (N 4133652 (L 0x608b02ba9a7d75461aaa3970844c8ca296c06a) (nl 4133669 0xab6b682da62efbe4e435e9ac30bd52beae02da 0x608b02ba9e9ee06135b45078f4edb65e883ada))))) (N 4181384 (N 4177318 (N 4140899 (nl 4140659 0x608b02ba9a7d75461aaa3970844c8ca296c06a 0x1f73e839c8ca8b0ef5e5d671c72c3d5fb7cfa) (nl 4141124 0x5ec6b9000de4c475823e0bb53fee7a6267286a 0x5ec6b9000de4c47585be84bac8b07bf503c86a)) (N 4180678 (nl 4177784 0x51ea97acddcb6328de9d523bf3e84cdceb03a 0x51ea97acb1bc4204ac27425c8aaa7d0bc28ca) (N 4180709 (L 0x27c1e661eb1fc4ea45ac59951e07fcc4d7254a) (nl 4180934 0x27c1e6624b7f9c9bde691db943c97f46e5b8da 0x27c1e6624b7f9c9bde691db943c97f46e5b8da)))) (N 4184294 (N 4184069 (nl 4184052 0x6cec27529cba5c4a8a5a5fbc597c6ffd95eeca 0xaaca97eb56181dd097b239af0bdcefa0a98d4a) (nl 4184084 0x27c1e6624e408eae21907eb789a9c1c4c3c54a 0x27c1e6624b7f9c9bde691db943c97f46e5b8da)) (N 4187909 (nl 4184534 0x27c1e66203a1c8f500a7ad08b8c185baf7654a 0x27c1e6624b7f9c9bde691db943c97f46e5b8da) (N 4188149 (L 0x1ed317f2d2e40965f10c95ee8d5a21676a56a) (nl 4188374 0x25fd9ca772e7ad091f53eabf5c2308d82b11da 0x25fd9ca772e7ad0922afe1d4e36cdc237061da)))))))) (N 5767649 (N 4940533 (N 4285769 (N 4234934 (N 4232009 (N 4198274 (nl 4194899 0x25fd9ca772e7ad08be3571458b45579152d13a 0x25fd9ca772e7ad091f53eabf5c2308d82b11da) (nl 4198499 0x69960e1fe3d8485a853a340a9f70ffda5e36ea 0x6836468ed0798aa48d38e554eb197d5093088a)) (N 4234679 (nl 4234676 0x3458a5bac8d845cc077f641bc396d89ef17dca 0xab721b85bf28186297d49d6cbb7e18ce1c169a) (nl 4234904 0x6091b612b797fcde703017db7452c54805aa5a 0x6091b612b756315e0b80f3598dd7ad3b72ed5a))) (N 4242149 (N 4238309 (nl 4235159 0x6091b612b4d70acbf07740ae28c4a736892eca 0x6091b612b4d70acbf07740ae28c4a736892eca) (nl 4241684 0x6091b612abe6519db42728a822f814db53b56a 0x27d2a6be8047a24be38f74ffc615cd82f4e13a)) (N 4249124 (nl 4248899 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x699967cbf02f8df269079b7c2071be27de36ea) (N 4285304 (L 0x689e22645253e40202e2f4dc5a95a6ffeb088a) (nl 4285544 0x6091b612b797fcde703017db7452c54805aa5a 0x6091b612b756315e0b80f3598dd7ad3b72ed5a))))) (N 4299749 (N 4292549 (N 4288949 (nl 4288919 0x6091b612b756315e6c20ac921283e5db71133a 0x6091b612b756315e6c4aeca70178f3ced47dda) (nl 4292294 0x6091b612abe6519db42728a822f814db53b56a 0x27d2a6be416c136c87cf01dd22fd6248ab213a)) (N 4292999 (nl 4292774 0x27d2a6be8047a24be38f74ffc615cd82f4e13a 0x5f31ee819c1ac65146af0ccb923390e07be1da) (N 4296149 (L 0x5f31ee819c1ac6532c8976dc4029d67be6e1da) (nl 4296374 0x5f31ee819c1ac65146af0ccb923390e07be1da 0x5f31ee819c1ac6532c8976dc4029d67be6e1da)))) (N 4400999 (N 4343624 (nl 4343399 0x689e22645253e403e99beaa4146284b4df1d36 0xfe74b42f39d2d939fccd27c87d64cf1288274) (nl 4397399 0xfe74b42f39d2d939fccd27c87d64cf1288274 0x6710a5bcecb0a47fc704e2bb3ad472b0446f8)) (N 4451624 (nl 4404374 0x103459b80fd950ec545d29bdea9847143dec6c 1) (N 4502249 (L 0x103459b80fd950ec545d29bdea9847143dec6c) (nl 4505624 0x9e404e4b588798eb1d73f293edd3899040f05c 1)))))) (N 5156759 (N 4994308 (N 4954033 (N 4943893 (nl 4940758 0xa43d960a912167cff3a2459f0b28979659b446 0xa43d960a912167cff55d56ffd75923e3a4c926) (nl 4943908 0xeaf0c393cc089373c1d7fe475638a7f7cbcc6 0xeaf0c39f597a8bda876cd367c5aae77442256)) (N 4954274 (nl 4954259 0xe90e52d84ed4d6288e7ec224ff1c308e054e6 0x6b671301c4b5ae6a11f0e98e62b32164af2ee6) (N 4990933 (L 0xa8bf038b71e907531ed282066efb1daeb238aee6) (nl 4994293 0xa4de664ce17e744aaa25aae73b4c461e60df26 0xeaf0c393cc089373c6683c478ae2065a633e6)))) (N 5044917 (N 5001509 (nl 5001283 0xeaf0c39f597a8bda876cd367c5aae77442256 0xe9798859d9bd8925082bb05277e71e84c6c46) (nl 5001524 0x6b671301c4b5ae6a11f0e98e62b32164af2ee6 0xa8bf038b71e907531ed282066efb1daeb238aee6)) (N 5051893 (nl 5044918 0xb82d42e7d54ff1b6e7d83f986914e6570d4b16 0x219c4dfb90e68b9fdc06900c6a0c7e867833e6) (N 5051909 (L 0xe979884e63eedc332e9bac5ce1e43397f7fb6) (nl 5051924 0xe979885535d92a573055e0e80ee70616aa446 0xa8bf038b71e907531ed2ef8c3efe4a70d6eaa446))))) (N 5753458 (N 5713408 (N 5699908 (nl 5156774 0xa970f0b215f0fa0e81220b600d5b77ccc935e2ec 0xa95670610492ed8b108f261d8614dd853ab7e2ec) (nl 5703268 0xeabebbb6977a763c9112e1fc0f5a9d155f7c6 0xeabebbacad1636c07d5e860ccbcd77d670046)) (N 5750308 (nl 5750083 0xe9478072bb57893e988cae50b0bc17e1444e6 0xa5143a3b415f507bfd28c59ed4a9f6e453acb6) (N 5750758 (L 0x925c20de969cd49c44fb25ffe536818e8442a6) (nl 5753443 0xa43dcf382b8dea830d8ed3e538d56974643aa6 0xeaf4566d72d0bea526ea574005aa160bf7566)))) (N 5757509 (N 5753908 (nl 5753668 0xeaf456791aad2e061dc1f1370a5caaa4345d6 0xeaf4566d72d0bea526ea574005aa160bf7566) (nl 5757283 0xeaf456791aad2e061dc1f1370a5caaa4345d6 0xe97d1b3380cbe2bcd5632568c12df46258fc6)) (N 5760658 (nl 5757524 0x6b674c2f5f22311d2a226673c42f66f56ea066 0xa89927b0dbd3c18391781890ab4064829b046066) (N 5764259 (L 0xe97d1b31f48eea13d03fcbfc1da5742b78fc6) (nl 5767634 0x6b674c2f5f22311d2a226673c42f66f56ea066 0x6cc0606861a64b2dac76578c45c7c1c066b226))))))) (N 6570418 (N 6510133 (N 5811268 (N 5804518 (N 5804068 (nl 5804067 0xa89f6fd372f75b3a8fcbecde19c0deef7335fe76 0xb830d5c17dba617184e676f6b27095175516a6) (nl 5804292 0x348a3b46b4521621bdbe3d5de9c10828cb7566 0xb830d5c17dba617184e676f6b2709517588c96)) (N 5807909 (nl 5807893 0x348a3b46b4521621bd99bb6de81bbd35edfd46 0xe97d1b280ab707649165e6581baeff4cca336) (nl 5807924 0xe97d1b2edca1558890d7fbe089af15d2ab3f6 0xa89927b0dbd3c183917861948b3f474bc0aab3f6))) (N 5865509 (N 5814884 (nl 5814659 0xe97d1b280ab707649165e6581baeff4cca336 0x6d2b95e9e127e4363d9b0645f9718f50a855f6) (nl 5814899 0x6b674c2f5f22311d2a42504591b1c57d6e7066 0xa89927b0dbd3c183917c422d08b8f2784eebb066)) (N 5966759 (nl 5865524 0xa8b3a554a6446d743ac17a7cf3bba068f82df998 0xa89f73d98443bc7bbfac2ca103598906fdeff998) (N 5970149 (L 0xa8e2f7f2d495b0d2794ffcccd3b31477b4441998) (nl 5970374 0xa89f63192805f231483c06806b451d1edfb30f74 0xa89d9ecf6d819c57cf8d92d64e30603b7c707d14))))) (N 6527024 (N 6513283 (N 6513028 (nl 6512803 0xa4a93de754306f11e3b4de3cdd9ee756fc3aa6 0x348ae6cf83979e3b40ba0b0280b0fde92c7ae6) (nl 6513058 0x348ae6cf83979e3b40ba0b0280b0fde92c7ae6 0x348ae6d00c84b572fc856bd4b4d843751eb5d6)) (N 6519808 (nl 6516433 0x348ae6d00c84b572fc856bd4b4d843751eb5d6 0x3473731bb48d930a34323b71fa9de57166ffc6) (N 6520259 (L 0x3473731bb62fd79370c415fd8a5494468cffc6) (nl 6527009 0x6bd2bade87c4b5ac006d54bdeec58f19fa9066 0x6cc3f342086e765f0d17364f00e1c0359aa226)))) (N 6563668 (N 6563428 (nl 6563427 0xa89f73664ca167eed3a9bb247f4671e2be9d6e76 0xb8310eef19c928ade1e1b56f05f2bafb43a426) (nl 6563652 0x348a3b46b4521621fea2cbfb76b27e1f907ae6 0xb8310eef19c928ade1bd337f044d7008666716)) (N 6567043 (nl 6563893 0x348a3b46b4521621fea2cbfb76b27e1f907ae6 0x348a3b46b4521621fe59c81b7367e839d600c6) (N 6567059 (L 0x3473731b2d1602c7378645e35a87e47d047c66) (nl 6567074 0x6d32826f979040f8660209beacd19a62b573f6 0xa8bf006af37a6a29f578e8c982a24da0127573f6)))))) (N 7326417 (N 6675509 (N 6574259 (N 6570884 (nl 6570659 0x3473731b2d1602c7378645e396cc31a1ef2fc6 0x3473731b6bf191a69346b90639e49cdc38efc6) (nl 6570899 0x6bd2bade87c4b5ac00685a9d367b4360067066 0xa8bf006af37a6a29f578764991e9a85ceb83b066)) (N 6577649 (nl 6574274 0x6bd2bade87c4b5ac00685a9d367b4360067066 0xa8bf006af37a6a29f578764991e9a85ceb83b066) (N 6621509 (L 0xa89f73664ca16421a5950372e6b0841422318512) (nl 6621524 0xa8b3a554a6446d743ac17a7cf3bba068f82df998 0xa89f73d98443bc7bbfac2ca103598906fdeff998)))) (N 6780149 (N 6679124 (nl 6678899 0xa8b3a554a5fa14dce77b391e323c90d812860998 0xa89f63192805f231483c06806b451d1edfb30f74) (nl 6729524 0xa89d9ecf6d819c57cf8d92d64e30603b7c707d14 0xa89f63192805f231483c06806b451d1edfb30f74)) (N 7322802 (nl 6780374 0xa8fe126288d4b56373cc495bbb5c52c4dd8b9f74 0xa8fc440bca2b4c90803f0f7611d63fefd90de614) (N 7323042 (L 0xb8310eef19c928ade1e1b56f05f2bafb43a426) (nl 7323267 0xb8310eef1826e424a301fdbd9ac6fc9d968616 0xb7fecdda5f09d03e49d40a2485bedf68540396))))) (N 7337024 (N 7330034 (N 7329792 (nl 7326419 0xb812e7e2a742ed5dfb0640696963f7f5dd4ff6 0x6d32826fa30020b8bb38375facb681a28e7c66) (nl 7330019 0xb80f8e369c8dec4f53cab3837816b8c03aaa86 0x3473731b2d1602c7373d4203aba5f386e09336)) (N 7333409 (nl 7330049 0x3473731b6bf191a69346b90639e49cdc38efc6 0xa8bf038b71ec5537b66fa87f638a3bae9a38efc6) (N 7333424 (L 0x346cbfc353430676cbabea23bceeae1d3315f6) (nl 7333649 0xa8bf038b71ec5537b66fa87f640f473c763315f6 0xa8bf038b71ec5538d7cbdbd972d7c9ca75937066)))) (N 7434899 (N 7380674 (nl 7380659 0xa8c54baee613bb6389e71c13c2adc7fdce05627e 0xa8b4a74d65812a7cb596a130d9e46acc76cf3e78) (nl 7434659 0xa89f73d98443bc7bbfac2ca103558e3f86633e78 0xa8992502b85e0f85eea96b80109ceb4c9c327b28)) (N 7485524 (nl 7435124 0xa899250394d5db0ee2742787d5724370d3420998 0xa89d9ecf6d819c57cf8d92d64e30603b7c708998) (N 7488899 (L 0xa89d9ecf6d819c56aef8ef002fb39f8f71f61998) (nl 7489124 0xa89f63192805f231483c06806b451d20ce5f4490 0xa89d9ecf6d819c57cf8d92d64e30603d6c70fbdc)))))))))

set_option maxRecDepth 200000 in
private def T_R1_FB : WTree := N 120284976 (N 61964970 (N 36449966 (N 10934977 (N 10934970 (N 10934966 (nl 10934965 0x25f88bef857b0c5482349efec9b9031b1453d9 0x2612fd6b30074d0c7e22307dc5bd711206dc1f) (nl 10934967 0x1375d0107ab8f7439a4be103c8d59a56e34c9f 0x13406c728a2cf8300b0c31b6e683a6185a11a1)) (N 10934972 (nl 10934971 0x25e0bc56761ad0053014cfeac55926fb74cc1f 0x261377f17a2069b46e3e8323a4e1cbc13c124b) (N 10934973 (L 0x8b9440a8c4981e77f23b6339912ff9f295bb) (nl 10934976 0x70fe031af2c5ca29b943a5d3cec5ed6dcbbd 0x12f82d5c925f66660d97c3ac7bae2bace7b617)))) (N 10934983 (N 10934979 (nl 10934978 0x4032a17a578448394b7e9eecfb28120efc43 0x13764a96ac109deeb113ef7b0921746dbe5567) (nl 10934982 0x1363dd6468309f2b6ea18f20a5580b97224149 0x12f50ad35aec60822aab015decbaf8ce95d609)) (N 10934985 (nl 10934984 0x3ebcee637f03162fffa911f2073c997c8c35 0x137cfdeedf29f04db38eb151106a352c5d9c59) (N 36449964 (L 0x2fc048a5b1876b1b1ac5013d5c9fe6ff5a386d) (nl 36449965 0x2f6f82951730d195834980ce367c23e0e34bd9 0x2f89f410c1bd124d7f37124d328091d7d5d41f))))) (N 36449979 (N 36449972 (N 36449970 (nl 36449967 0x9ff12989c37e726a6382a2c5eec1374def49f 0x9ff49bb7120419153f373e78e1e3255c8d8bf) (nl 36449971 0x2f57b2fc07d095463129b1ba321c47c143c41f 0x2f8a6e970bd62ef56f5364f311a4ec870b0a4b)) (N 36449976 (nl 36449973 0x8bb0d7825ef2b07e723a5b5d7c3e86675dbb 0x8be7fa57474d1b5ede1fd48a2bf91eb892db) (N 36449977 (L 0x9816fe49b1623d842fd19d9f06943cb7cae17) (nl 36449978 0x404f38478d52ab27e404f0f6e2bb2807f443 0x137814037f720f1d815987db491d3471bd1d67)))) (N 36449985 (N 36449983 (nl 36449982 0x137ec75b98209a4d7ba550feb7459118ffa967 0x981a7076ffec672aa8492ae936e8fdd529d27) (nl 36449984 0x40865b43450074389ffd6d60dedc85875353 0x137ec75bbeefedababf56401f4d5a2df769967)) (N 61964965 (nl 61964964 0x2fdb329ceddbf26c4fe9dd6c12fd1a3089306d 0x2f8a6c8c47f49365ff69d1eb8e2cf3964a23d9) (N 61964966 (L 0x2f8a10a78fc6a75edbd77a4396ac723297241f) (nl 61964967 0x1376093e225ce6e6fd6cde762e6e47a389ec9f 0x13764060f7454151ab2828315c3629726a3915)))))) (N 80189972 (N 61964983 (N 61964976 (N 61964972 (nl 61964971 0x2f57cf92d506d69fbd42702ce16fed4ed19c1f 0x2f8a16c7deaf8ad01fc6e813382a0b3141824b) (nl 61964973 0x26170acb2d47b2d302330dc4dc057e092e5dbb 0x2fc37f9aaad777005c2832436ef23bc158ef39)) (N 61964978 (nl 61964977 0x12f8668a2ccbe91934ed9e1d9bc0edaca78617 0x26170acb0822239dddd66efcd5527f71576c43) (N 61964979 (L 0x1379dd7052d3cdd4e9c7145c1672ef45bd1d67) (nl 61964982 0x137ee3f26556b638f23e9bbff1c3eb75094545 0x12f89dad01b48bb39c7516f23d5bfcac73dd7d)))) (N 80189965 (N 61964985 (nl 61964984 0x2f913e85f3667e2456d095c62101a5de98eb29 0x137ee3f28c2860786a4cadb139be9760263d45) (nl 80189964 0x2fc3db7f64b17e11d3b5c4fa29048625e3286d 0x2f8985cb18bea880f8c900d4e18b081ca1a7e5)) (N 80189967 (nl 80189966 0x2f899e4c5aed0993eea59a29abad385e650fe3 0x137596e2ed83491c103afe5c436f0dcf70140f) (N 80189970 (L 0x2fda62523b497bd86dc2a4d61bd3aadb4e924d) (nl 80189971 0x2f575d37a02dd13991316548b2714f68746113 0x2f89a46ca9d68569f3b6a4b428d76b57e3fc81))))) (N 80189985 (N 80189978 (N 80189976 (nl 80189973 0x26162409fe126052bcb4a0ee2abbe680c0e66f 0x2fc30d3f75fe719a30172adf570e875c1f2971) (nl 80189977 0x12f7f42ef7f2e3b308dc93396cc24fc66286b7 0x26162409d8ecd11d985802262408e7e8ea6b17)) (N 80189982 (nl 80189979 0x1378f6af239e7b54a448a78565295a2ba5b065 0x137e7197307db0d2c62d945bef05a7767aef7d) (N 80189983 (L 0x2f75e028c918b23d49d5fe42187973694336b5) (nl 80189984 0x2f90cc2abe8ce305d8cc362d3e5c1f476d8c61 0x137e7197574ec559ec484e186c550f8569277d)))) (N 120284967 (N 120284965 (nl 120284964 0x2fc2f6c8faff73457b953e3c0a5f4138109921 0x2f8a6c8c47f49365ff69d1eb8e2cf3964a23d9) (nl 120284966 0x2f8a10a78fc6a75edbd77a4396ac891c94dde5 0x2f8a6c8c47f49365ff69ce6bd4f952391d3665)) (N 120284971 (nl 120284970 0x2fc03a5a57498c766975a43a34e08bc5a39b55 0x2f57cf92d506d69fbd42702ce1700438cf55e5) (N 120284972 (L 0x261377f17a2069b46e3e8323a4e1e2ab39cc11) (nl 120284973 0x26170acb20e3e7231ede7d412bc76b70304f81 0x2fc37f9a9e73ab5078d33c3d237477e1dbaa79))))))) (N 147622482 (N 133042478 (N 133042465 (N 120284982 (N 120284978 (nl 120284977 0x2f582b778ed77f7fa660bec545d79d58da3fdd 0x26170acb0822712665c557f6b5c21d580cb609) (nl 120284979 0x1379dd7052d41b5d81ef087ca3cd00ffbc0f2d 0x137ee3f2655703c18a662a5df903bc4f347085)) (N 120284984 (nl 120284983 0x2f5bb830e371c5ddbeca0a809d2adc84844fbd 0x2f913e85f3667e244697f0220f700a294f5d69) (N 120284985 (L 0x137ee3f28c2860786a4d1333ea536e3a94a085) (nl 133042464 0x2fc3db7f64b17e11d3b5c4fa29048625e3286d 0x2f89db8f80616c8d99d5335c2d0901ef93c53d)))) (N 133042471 (N 133042467 (nl 133042466 0x2f899e4c5aed79de2c1caf550a2c366f756ff1 0x2f89db8f80616c8d99d52fdc73d4dae789e071) (nl 133042470 0x2fda62523b49ec22ab39ba017a52d7b85c924d 0x2f575d37a02dd1399131f84c78efda9460fff1)) (N 133042473 (nl 133042472 0x2612e6f4b28d42dc08a9e49443bd6b59a6761d 0x261679ce5950c04ab949deb1caa2f41e9cf98d) (N 133042476 (L 0x2fc30d3f699a7dcfc917ad498e4b71fd7c2971) (nl 133042477 0x2f579a7ac74458a740cc2035e4b3260746e9e9 0x261679ce408f4a4e0030b967549da606796015))))) (N 147622467 (N 133042484 (N 133042482 (nl 133042479 0x13794c738b40f4851c5a69ed42a889ae28b939 0x137e7197307dd640daaa9b6a63dab66ad4ef7d) (nl 133042483 0x2f75e028c918b23d49d69145def82d612e26b5 0x2f90cc2abe8ce305c8935c07d39be971723461)) (N 147622464 (nl 133042485 0x137e7197574ec559ec487f19ae7f4d82b7777d 0x2fc2f6c8faff73457b953e3c0a5f415f2be3c1) (N 147622465 (L 0x2f8a6c8c47f49365ff69d1eb8e2cf3964a23d9) (nl 147622466 0x2f8a10a78fc6a75edbd77a4396ac891c94dde5 0x2f8a6c8c47f49365ff69ce6bd4f952391d3665)))) (N 147622473 (N 147622471 (nl 147622470 0x2fc203c72aab4b2dd3fa7bfa1aa26750915355 0x2f57cf92d506d69fbd42702ce1700438cf55e5) (nl 147622472 0x2f8a6e970bd62ef56f5364f311a5037108c411 0x26170acb2d4825c9e1544d59c3e65bc3b47781)) (N 147622477 (nl 147622476 0x2fc3cf3ec1eea574ae68ff41b07d2a8bd2aa79 0x2f582b778ed77f7fa660bec545d79d58da3fdd) (N 147622478 (L 0x26170acb2f0da6f46591e327581d018c7eae09) (nl 147622479 0x1379dd7079e290795ce2d49c7b57453a12cf2d 0x137f33967cb43881c369aae7ccc563c3487085)))))) (N 158557484 (N 158557471 (N 158557464 (N 147622484 (nl 147622483 0x2f76a2281506a9f2d81e6a478f0dc8b88a4fbd 0x2f918e2a0a7d39a1fc6d639bd9203b5c875569) (nl 147622485 0x137f3396a33f1bf60fef6aae0a36ad46fea085 0x2fc3db7f64b17e11d3b5c4fa29048625e3286d)) (N 158557466 (nl 158557465 0x2f89db8f80616c8d99d5335c2d0901ef93c53d 0x2612c43da2d20f2f318863019ed5e29b8bc7f1) (N 158557467 (L 0x137596e2ed83b9664db21387a1ee0be0683871) (nl 158557470 0x2fbf94f1d88fbf638cce7e75724ce54c5c924d 0x25e08328dbae4d522b5a327b7cebd640c3fff1)))) (N 158557477 (N 158557473 (nl 158557472 0x2f89dd9a4443081d09bec663b0808c1f756e1d 0x261679ce65b4fef149433ce351e8edd62b418d) (nl 158557476 0x264c3330bde351c76eb5f7cf824cc544332971 0x12f7f42ef7f2e3b308dd263d3340daf236e9e9)) (N 158557479 (nl 158557478 0x261679ce408f278c6b1a6f01d735a561e25815 0x13794c738b40d1c3770ab5deab049da9310139) (N 158557482 (L 0x1363a436cdc386c016efd950ef581189a5ef7d) (nl 158557483 0x2f5b12c8665e857e2b6b55b9d6f23af52e26b5 0x2619f21c06717856ee7157030444bb416a2c61))))) (N 162202473 (N 162202466 (N 162202464 (nl 158557485 0x137cc4c15123228dfa619ddfc2d7b4cc2ebf7d 0x2fc2f6c8faff73457b953e3c0a5f4138109921) (nl 162202465 0x2f8987d5de428899a7494b2d6f87ef95b23fe5 0x2f899e4c5aed0c405dd31aaab405abc78dc9a3)) (N 162202470 (nl 162202467 0x137596e2ed834bc87f687edd4bc7813898cdcf 0x2fda62523b497e84dcf02557242c075a79924d) (N 162202471 (L 0x2f575d37a02dd139913168c8c9746abff7b2d3) (nl 162202472 0x2f89a6776f5a6582a236ef0cb6d469baf24e41 0x8b3e7c4d857d0014eae55106ad8ab9cf382f)))) (N 162202479 (N 162202477 (nl 162202476 0x2fc30d3f75fe74469f44ab605f66e3db4a2971 0x12f7f42ef7f2e3b308dc96b983c56b1de5d877) (nl 162202478 0x3fdcdd12b44ff16b00af0f2969d25238bcd7 0x1378f8b9e9225b6d52c8f1ddf326588eb40225)) (N 162202483 (nl 162202482 0x137e7197307db37f355b14dcf75e03f5a5ef7d 0x2f75e028c918b23d49d601c22f7c77d6c8ceb5) (N 162202484 (L 0x2f90cc2abe8ce305d8cc39ad555f23b4f32461) (nl 162202485 0x137e7197574ec559ec485198835813f2eebf7d 0x2fc2f6c8faff73457b953e3c0a5f4138109921)))))))

set_option maxRecDepth 200000 in
private def T_R2_HDR : WTree := N 2564324 (N 1146793 (N 452024 (N 220919 (N 113384 (N 66134 (N 29218 (N 19094 (nl 18884 840456 840456) (nl 29008 840456 840456)) (N 59609 (nl 32592 840456 840456) (nl 65474 840456 840456))) (N 76258 (N 69284 (nl 66344 840456 840456) (nl 69704 840456 840456)) (N 79828 (nl 76468 840456 840456) (N 83202 (L 840456) (nl 112724 840456 840456))))) (N 133812 (N 121274 (N 119684 (nl 113594 840456 840456) (nl 120314 840456 840456)) (N 123718 (nl 123508 840456 840456) (N 130438 (L 840456) (nl 131384 840456 840456)))) (N 170729 (N 167369 (nl 134534 840456 840456) (nl 170519 840456 840456)) (N 177717 (nl 177493 840456 840456) (N 180853 (L 840456) (nl 181077 840456 840456)))))) (N 279659 (N 271529 (N 224967 (N 222299 (nl 221339 840456 840456) (nl 224743 840456 840456)) (N 231687 (nl 231463 840456 840456) (N 232409 (L 840456) (nl 235769 840456 840456)))) (N 275143 (N 272699 (nl 271739 840456 840456) (nl 273374 840456 840456)) (N 275577 (nl 275353 840456 840456) (N 278713 (L 840456) (nl 278937 840456 840456))))) (N 303749 (N 286169 (N 282809 (nl 282311 840456 840456) (nl 283274 840456 840456)) (N 286649 (nl 286424 840456 840456) (N 296774 (L 840456) (nl 300374 840456 840456)))) (N 435134 (N 387643 (nl 384283 41213544 840456) (nl 434683 840456 840456)) (N 438284 (nl 438043 840456 840456) (N 438509 (L 840456) (nl 448634 840456 840456))))))) (N 937077 (N 872534 (N 654524 (N 488909 (N 488667 (nl 452249 840456 1261009) (nl 488894 840456 840456)) (N 499274 (nl 499034 840456 840456) (nl 499499 840456 1681561))) (N 825704 (N 824624 (nl 654749 41213982 41213982) (nl 825284 840456 840456)) (N 835828 (nl 835408 840456 840456) (N 842576 (L 840456) (nl 871874 840456 840456))))) (N 893186 (N 877274 (N 875684 (nl 872954 840456 840456) (nl 876314 840456 840456)) (N 883078 (nl 882658 840456 840456) (N 886438 (L 840456) (nl 887384 840456 840456)))) (N 926519 (N 894149 (nl 893684 840456 840456) (nl 907649 840456 840456)) (N 929879 (nl 926729 840456 840456) (N 936643 (L 840456) (nl 936853 840456 840456)))))) (N 994919 (N 983893 (N 978299 (N 976919 (nl 940451 840456 840456) (nl 977339 840456 840456)) (N 980489 (nl 980279 840456 840456) (N 981449 (L 840456) (nl 982124 840456 840456)))) (N 987687 (N 984327 (nl 984103 840456 840456) (nl 987463 840456 840456)) (N 991061 (nl 988409 840456 840456) (N 991559 (L 840456) (nl 992024 840456 840456))))) (N 1038311 (N 1009124 (N 995399 (nl 995174 840456 840456) (nl 1005524 840456 840456)) (N 1034503 (nl 1012499 840456 41213544) (N 1034951 (L 840456) (nl 1037863 840456 840456)))) (N 1045574 (N 1039274 (nl 1038809 840456 840456) (nl 1045529 840456 840456)) (N 1140283 (nl 1052774 840456 840456) (N 1143433 (L 840456) (nl 1143884 840456 840456)))))))) (N 1797959 (N 1690199 (N 1631024 (N 1204634 (N 1160774 (N 1147259 (nl 1147034 840456 840456) (nl 1157384 840456 840456)) (N 1197403 (nl 1160999 840456 1261009) (nl 1197434 840456 840456))) (N 1255034 (N 1248044 (nl 1248027 840456 840456) (nl 1248059 840456 840456)) (N 1255499 (nl 1255274 840456 840456) (N 1363274 (L 1681561) (nl 1363499 41213982 41213982))))) (N 1653524 (N 1641808 (N 1632314 (nl 1631684 840456 840456) (nl 1633274 840456 840456)) (N 1643384 (nl 1642438 840456 840456) (N 1652560 (L 840456) (nl 1652834 840456 840456)))) (N 1685669 (N 1682519 (nl 1667024 840456 840456) (nl 1682729 840456 840456)) (N 1687049 (nl 1686089 840456 840456) (N 1689029 (L 840456) (nl 1689239 840456 840456)))))) (N 1740599 (N 1700309 (N 1693077 (N 1692643 (nl 1690874 840456 840456) (nl 1692853 840456 840456)) (N 1696437 (nl 1696213 840456 840456) (N 1697159 (L 840456) (nl 1699811 840456 840456)))) (N 1704149 (N 1703669 (nl 1700774 840456 840456) (nl 1703924 840456 840456)) (N 1717874 (nl 1714274 840456 840456) (N 1721249 (L 840456) (nl 1739639 41213544 840456))))) (N 1754069 (N 1743687 (N 1743043 (nl 1741499 840456 840456) (nl 1743463 840456 840456)) (N 1750435 (nl 1744409 840456 840456) (N 1750709 (L 840456) (nl 1751399 840456 840456)))) (N 1793863 (N 1764899 (nl 1754549 840456 840456) (nl 1793653 840456 840456)) (N 1794809 (nl 1794311 840456 840456) (N 1795274 (L 840456) (nl 1797685 840456 840456))))))) (N 2011034 (N 1869749 (N 1819124 (N 1804949 (N 1804679 (nl 1798649 840456 840456) (nl 1804724 840456 840456)) (N 1808774 (nl 1805399 840456 840456) (nl 1812149 840456 840456))) (N 1855543 (N 1852183 (nl 1849033 840456 840456) (nl 1852634 840456 840456)) (N 1856009 (nl 1855784 840456 840456) (N 1866134 (L 840456) (nl 1869524 840456 840456))))) (N 1957259 (N 1906409 (N 1903259 (nl 1902583 1261009 840456) (nl 1905943 840456 840456)) (N 1956553 (nl 1916759 840456 840456) (N 1956584 (L 840456) (nl 1956809 840456 840456)))) (N 2007177 (N 1964009 (nl 1960634 840456 840456) (nl 1970774 840456 840456)) (N 2007209 (nl 2007194 840456 840456) (N 2007419 (L 840456) (nl 2007659 840456 840456)))))) (N 2506212 (N 2173274 (N 2018024 (N 2011499 (nl 2011274 840456 840456) (nl 2014409 1681561 840456)) (N 2021624 (nl 2021399 840456 1261008) (N 2072024 (L 2102115) (nl 2072249 41213982 41213982)))) (N 2455602 (N 2227499 (nl 2224124 41213982 41213982) (nl 2455392 41497806 840456)) (N 2500874 (nl 2458976 840456 840456) (N 2502642 (L 840456) (nl 2502852 840456 840456))))) (N 2553252 (N 2510549 (N 2509586 (nl 2507144 840456 840456) (nl 2510294 840456 840456)) (N 2513924 (nl 2510774 840456 840456) (N 2524049 (L 840456) (nl 2524499 840456 1260360)))) (N 2557544 (N 2556612 (nl 2553476 840456 840456) (nl 2556836 840456 840456)) (N 2558024 (nl 2557799 840456 840456) (N 2560904 (L 840456) (nl 2560949 840456 840456))))))))) (N 4191284 (N 3471959 (N 3312612 (N 2716184 (N 2665769 (N 2662168 (N 2571749 (nl 2571299 840456 840456) (nl 2659018 1260360 840456)) (N 2662634 (nl 2662409 840456 840456) (nl 2665542 840456 840456))) (N 2676374 (N 2675909 (nl 2665784 840456 840456) (nl 2676149 840456 840456)) (N 2712809 (nl 2712778 1261009 840456) (N 2716152 (L 840456) (nl 2716169 840456 840456))))) (N 3261792 (N 2766794 (N 2723399 (nl 2723159 840456 840456) (nl 2723624 840456 1681561)) (N 2773799 (nl 2773769 840456 840456) (N 2878649 (L 840456) (nl 2878874 41213982 41213982)))) (N 3269444 (N 3263144 (nl 3262212 840456 840456) (nl 3268960 840456 840456)) (N 3283424 (nl 3269924 840456 840456) (N 3310874 (L 840456) (nl 3312402 840456 840456)))))) (N 3337874 (N 3320099 (N 3314024 (N 3313544 (nl 3312836 840456 840456) (nl 3313799 840456 840456)) (N 3316694 (nl 3316210 840456 840456) (N 3317174 (L 840456) (nl 3320054 840456 840456)))) (N 3323924 (N 3320774 (nl 3320324 840456 840456) (nl 3323474 840456 840456)) (N 3327749 (nl 3327299 840456 840456) (N 3330674 (L 1260360) (nl 3334499 840456 1260360))))) (N 3384659 (N 3371159 (N 3367768 (nl 3341249 1260360 41213544) (nl 3370918 840456 840456)) (N 3374292 (nl 3371384 840456 840456) (N 3374519 (L 840456) (nl 3374534 840456 840456)))) (N 3421784 (N 3385124 (nl 3384899 840456 840456) (nl 3421318 1261009 840456)) (N 3425144 (nl 3424692 840456 840456) (N 3435284 (L 840456) (nl 3471928 840456 840456))))))) (N 4076099 (N 3529769 (N 3479159 (N 3475319 (N 3472634 (nl 3472184 840456 840456) (nl 3475302 840456 840456)) (N 3475544 (nl 3475334 840456 840456) (nl 3475784 840456 840456))) (N 3486149 (N 3479624 (nl 3479399 840456 840456) (nl 3482534 1681561 840456)) (N 3489749 (nl 3489524 840456 840456) (N 3525944 (L 1261009) (nl 3526394 840456 840456))))) (N 3692249 (N 3536774 (N 3533144 (nl 3529799 840456 840456) (nl 3536549 840456 840456)) (N 3587399 (nl 3536999 840456 1681561) (N 3587624 (L 41213982) (nl 3688649 41213982 41213982)))) (N 4071986 (N 4070249 (nl 3695624 41213982 41497806) (nl 4071776 41213544 840456)) (N 4072949 (nl 4072904 840456 840456) (N 4075360 (L 840456) (nl 4076054 840456 840456)))))) (N 4133684 (N 4097249 (N 4083074 (N 4076774 (nl 4076324 840456 840456) (nl 4080149 840456 840456)) (N 4086449 (nl 4083299 840456 840456) (N 4089824 (L 840456) (nl 4090499 840456 1260360)))) (N 4127384 (N 4126918 (nl 4100624 1260360 41213544) (nl 4127159 840456 840456)) (N 4130309 (nl 4130278 840456 840456) (N 4133652 (L 840456) (nl 4133669 840456 840456))))) (N 4181384 (N 4177318 (N 4140899 (nl 4140659 840456 840456) (nl 4141124 840456 1261009)) (N 4180678 (nl 4177784 840456 840456) (N 4180709 (L 840456) (nl 4180934 840456 840456)))) (N 4184294 (N 4184069 (nl 4184052 840456 840456) (nl 4184084 840456 840456)) (N 4187909 (nl 4184534 840456 840456) (N 4188149 (L 840456) (nl 4188374 840456 1681561)))))))) (N 5767649 (N 4940533 (N 4285769 (N 4234934 (N 4232009 (N 4198274 (nl 4194899 840456 840456) (nl 4198499 840456 1261009)) (N 4234679 (nl 4234676 840456 840456) (nl 4234904 840456 840456))) (N 4242149 (N 4238309 (nl 4235159 840456 840456) (nl 4241684 840456 840456)) (N 4249124 (nl 4248899 840456 840456) (N 4285304 (L 1261009) (nl 4285544 840456 840456))))) (N 4299749 (N 4292549 (N 4288949 (nl 4288919 840456 840456) (nl 4292294 840456 840456)) (N 4292999 (nl 4292774 840456 840456) (N 4296149 (L 1681561) (nl 4296374 840456 1681561)))) (N 4400999 (N 4343624 (nl 4343399 2102115 41213982) (nl 4397399 41213982 41213982)) (N 4451624 (nl 4404374 41213982 41497806) (N 4502249 (L 41213982) (nl 4505624 41213982 41497806)))))) (N 5156759 (N 4994308 (N 4954033 (N 4943893 (nl 4940758 840456 840456) (nl 4943908 840456 840456)) (N 4954274 (nl 4954259 41151240 840456) (N 4990933 (L 840456) (nl 4994293 840456 840456)))) (N 5044917 (N 5001509 (nl 5001283 840456 840456) (nl 5001524 840456 840456)) (N 5051893 (nl 5044918 840456 840456) (N 5051909 (L 840456) (nl 5051924 840456 840456))))) (N 5753458 (N 5713408 (N 5699908 (nl 5156774 41213982 41213982) (nl 5703268 840456 840456)) (N 5750308 (nl 5750083 41151240 840456) (N 5750758 (L 840456) (nl 5753443 840456 840456)))) (N 5757509 (N 5753908 (nl 5753668 840456 840456) (nl 5757283 840456 840456)) (N 5760658 (nl 5757524 840456 840456) (N 5764259 (L 840456) (nl 5767634 840456 840456))))))) (N 6570418 (N 6510133 (N 5811268 (N 5804518 (N 5804068 (nl 5804067 840456 840456) (nl 5804292 840456 840456)) (N 5807909 (nl 5807893 840456 840456) (nl 5807924 840456 840456))) (N 5865509 (N 5814884 (nl 5814659 840456 840456) (nl 5814899 840456 840456)) (N 5966759 (nl 5865524 41213982 41213982) (N 5970149 (L 41213982) (nl 5970374 41213982 41213982))))) (N 6527024 (N 6513283 (N 6513028 (nl 6512803 41213544 840456) (nl 6513058 840456 840456)) (N 6519808 (nl 6516433 41213544 840456) (N 6520259 (L 41151240) (nl 6527009 840456 840456)))) (N 6563668 (N 6563428 (nl 6563427 840456 840456) (nl 6563652 840456 840456)) (N 6567043 (nl 6563893 840456 41213544) (N 6567059 (L 840456) (nl 6567074 840456 840456)))))) (N 7326417 (N 6675509 (N 6574259 (N 6570884 (nl 6570659 840456 840456) (nl 6570899 840456 840456)) (N 6577649 (nl 6574274 840456 840456) (N 6621509 (L 1261104) (nl 6621524 41213982 41213982)))) (N 6780149 (N 6679124 (nl 6678899 41213982 41213982) (nl 6729524 41213982 41213982)) (N 7322802 (nl 6780374 41213874 41213982) (N 7323042 (L 840456) (nl 7323267 840456 41213544))))) (N 7337024 (N 7330034 (N 7329792 (nl 7326419 840456 840456) (nl 7330019 41213544 840456)) (N 7333409 (nl 7330049 840456 840456) (N 7333424 (L 840456) (nl 7333649 840456 41151240)))) (N 7434899 (N 7380674 (nl 7380659 41213544 41213982) (nl 7434659 41213982 41213982)) (N 7485524 (nl 7435124 41213982 41213982) (N 7488899 (L 41213982) (nl 7489124 41213982 41213982)))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_0 : WTree := N 2995645 (N 1348458 (N 718104 (N 398065 (N 175310 (N 114565 (N 113304 (N 109345 (L 0x362c68e8c80c1b07a658a6ef9027d25c267e091564edd0123a3b966770b86626df6512e9895b17f80d1b) (nl 109346 0x6c5e38dce27819579d7d86921f54620676e61608a526e736ce63d6bf8f877e5a129f89df07145d236414 0x6c6c282efa39f3addc8099d3d802106f1f56e938e4fdc0896e9a4d25c39a83a00c22cc765ea4620e72ee)) (N 113306 (nl 113305 0x3f19b9800564b8069c5e5ced6d40b9678b8b5c8e014b4fa9570222b4a6902eedb4a678aa89ec9e2e829b 0x6ad80be23b3eb2026c2596f8760c5c0fb460dc969830a94133fb77ed8f395d907d45a5d658ba3559d994) (nl 114564 0x42e65fc69273d60f0da269c5ca99085804c0fb727c53f3a352c46a5458d0df79775025e0f1fb40a9ccee 0x3f19b9800e3b4edb6bd46b8a0fc61cdeb0efe69a3a572b123268d693262d298e2e59621d7c332de2fbf3))) (N 174049 (N 114566 (L 0x39daaf4664a8d113241ca5bf945c34543e9103fa66e645093290bdc7cf10ac0d04fe6d9133ac3c29df78) (nl 174048 0x78e7b741ce4c548b19bdc1aa9549323e9bb6e54f5fb24204fb0524e98641e10dafe4498939d4673cd18e 0xbafbc6ade01dee347a026e724481d887ce4de4c3f95225e9ccf8e2836dff0ccf07b88ee77d6b61c70b1b)) (N 175308 (nl 174050 0xbafbc1b97ea95bcdceab761123715a02273144a16b3543f18cc958a995868c88e4c963b45af8f8f26214 0xd5de759ab19326649ede39ae5781542098b8bbb4aa734b6709660dfe732612eba94e77d1b6cf07133f34) (nl 175309 0x456882047ce17aa49b7210d41d3f421d11934ec2de170a0968a018d5cf84aa9fc95710ed8023ca428533 0x45687d101b6ce4c4525df7c7862ea8e1e43eadf2035a269e0d76c5d9f5cd3129280b257a14712b13d638)))) (N 392844 (N 195554 (N 195552 (L 0x44512945c69944393d584360a62a0f7f13348b0faf2f17cf145b81dd987974f92717ff975bf7885b307e) (nl 195553 0xed7f5044605eb48477ecb08009a01c38eb149ae42aa58ff25351df9659a07771e001add0a6345347bbf3 0xed7f4b4ffeea1ea42ed89773728f82fdbdbffa1736244e635456a2ab7800be919ed04d445dad61d3d638)) (N 357655 (nl 357654 0xf3611ec98b24d0c18daa71fe04de721a784a955b6f23a4d6f4a063f993e65a551f8904e95a8d5322b012 0x3f19b9800beeefb84629050f1e1ff68746457e8472957a6caaa94a327cea652933e494f1aa62e7bdef43) (nl 357656 0x6ad80be246146a2c7745e28a9a841e0d482cbcfb17391bce49db5ee87ef9423d94df80d85809e7d15d12 0x6ad80be2465e905bd12ef9e3a33fe86c66c2f088fe41fcf2aa90b9d9a36198571ef5f877ebe1467f200e))) (N 396804 (N 392845 (L 0x362c68e8c77eb6c5a737669e6be918971fe1b6a0538c13d7d497dc0419037d130a0229a45c4d1eacf063) (nl 392846 0x6aa04e99e67d09b2426c23032eeacc14080113266bcf823b864e3b68b207b4f6b6510ec73f00beeef112 0x6aadbe847df228f4f67631f98850f2741097485b6b7316f3c6e06ca1eba48f91f3de3eccb0aaec4c0bee)) (N 396806 (nl 396805 0x3f19b98011efad5d3d97aacec05efc152e51a8c928284ba25dbcfb7cb6ca3670b5c0d411690266eb80f3 0x6ad80be247c9a7590befcffc947d6760900cdc65312255a950c9615a9cc6ee2a80620980457d87d15d12) (nl 398064 0x8f8a23e248732bcd4eb4c4ee49046d806aa6d565cc855fbb4c3451e06a956d51d86094f905115fbd1bee 0x2a1a3114c5b4acc2cd2d4e918a8312c4b8f4c8c2a5949233823510ce26c2778942ce7736b206e7bdef43))))) (N 478968 (N 418226 (N 415705 (N 398066 (L 0x2a1b08f5f28e378aea235bde61f5e7ddc7cb6c3c8e3fd7173d258a517b133fdfd2b152c75ea2cd08c1b2) (nl 415704 0x78cb5936281411800ae96cf9b4b2b655f241c8060b512a7bd799fe00e05e907a91f8948b3cf684f1ef3e 0xc7a514566d0f804a73aa33d25caf70cdabf8b639afb13fffb3df94e6ad34c19d93ea723176a87bdef43)) (N 418224 (nl 415706 0x693600437c17664aee04c24cbafda68ddef172f7c4959afd83bdd5c69b971a71279f69e8df1567055bb8 0x8fa681edeba761eef219f031396a87bf9d4e1c72396ab6fc2e5045eefdf12d7de16cdcfaa972818c50ee) (nl 418225 0x2a1a3114c5b93c61d40d1804e7bf761ffaa3c35dda384ad21f9d98dd1e6c41d976a4a2e7a29bccf553e3 0x2a1b08f5f292c729f3ae22318fe2f0a6cf9bc9946349a788ad0400b3dab9bbba8431b4e2d2cde7d15d12))) (N 457550 (N 457548 (L 0x78e7b741cd272fdc0c88401554d3a9d23f3640092df351e113d5d0e63ae8df248d138fe54dc8154ef23e) (nl 457549 0xb93ddc6ae422de8f1ef10ae3541842955f6980895fd4948e2649ab522d2f99caecc12f1c7695b71e251b 0xd37c542a5775758fb2cef6da5f56e61a42c1fdd97b9e1ba187ed1c1c17173adbe391c5ad1f6f6d9943b8)) (N 458809 (nl 458808 0xd27e005169948afe92ade3194d7d9859448c4e85d50e1154ac10aeaee606b07a54f02ee0160e069db220 0x110b2f86d6508a499f8eed625376a7c2448010838cf0d30089ab24f4c3992d55785b578d8023ca428533) (nl 458810 0x1128ed5989eb2d82b2d4b5b0da3bee959c7d749e63d0f8c0105631a6004765d0152cc73da9f78d128f02 0x44512945d0f1fb39ee5c730018d7dd392f8fb1ffeca5ccd8e74438114acd4130eb4414855344829d0c00)))) (N 676345 (N 499212 (N 478969 (L 0x456882047ce17aa49b7210d41d3f421d118a02f08047128f8375b766f6049c0ab4518853eaf08cf54f33) (nl 478970 0x2b6585ea8db258ba4271b886b89c55d7a5a4e1c5614d33f03c5d98b370e0b911a41c53b6dc8aca5d4f02 0x44512945c5741f8a3022c1cb65b67d8dd682b1a8710343bb8c27d48832f782c9e0b14e560205e323627e)) (N 499214 (nl 499213 0xef3d3a8747c13a08a91ddef2dbbd586feff049673250adf485414162f5ac8dd252716e014c4412f54f33 0xef5af85a13fb31c82a3e87f75f86ac5386e556bad6fff3d596a9fbeb35ff99c1ebf2ad8d44b6c5d46de2) (nl 676344 0x78e7b743de96ae39b7d254240f18a335c6e4c7d70d277c14d51b6c7362d50c2376a97b5d957622f3a892 0x1befd057dc56419e062b72c0b88075eb0399eb516b1c253611284d0c29224d6f0232882dbefa9a39a41b))) (N 680306 (N 680304 (nl 676346 0x5063b608fb54948aa1602f257b822967ebb947d783605d830e6dd9e4391ced024fd492c2e9ecde126292 0x5070a68c11ab154c9d6e05d7940f518c26ff99ad00c374b343999d1039c03c1de916e3271ae2cd289a6e) (nl 680305 0x3f19b98011a6b36cba9d898a41de975640d46f2274ecacb9e146f34651990b2dcd310c5ceb8c06eb80f3 0x6ad80be24780ad6888f5b04fbd211a26a962854a8e20e4ee6313d42d663d77d501ddd2bd79c9a6f4ce92)) (N 681565 (nl 681564 0x8dcbba37cbe2524a31e595bd352f5c1777e30411e76e1a5f8ad3b9c0eecbe3cdf50447336f494099aa6e 0x4458725404b9c6071cded0c707c1cdf61a0d231aebfe31e53e2c75d3e3baeaf59946f42afd2eae9d02fb) (nl 681566 0x445985a9c755b02d684938144c5d118be2ecb58324a76955a28840a10c8ffcc450c6506f098eec2c3332 0x5e8e413dbc1168292e07956e3ed4e0abe78c38f9a894551c113a9144460cbde35217832821a265ce7dbe)))))) (N 1004215 (N 742310 (N 727645 (N 721884 (N 718105 (L 0xad845a69ad5bd0606557448cdcad17b3c097b7638d074e0f1b3eb101094050f9394c893c736e7e302fb) (nl 718106 0x4f154656c065f12710e697ff2997766675da1acacc8b5767b099f2ce882cd6078ff4519d07618628cd38 0x8e04764f2cc48088f18cf00ce1cd3636ae14ebf0cfb31db98f4be87f9faa907fde6fd744a69879ddd238)) (N 721886 (nl 721885 0x4458725409098a5ce337a7c69bc3fb10253415fa370bd35fb8b3d34816697df093d1df21271d24ddcc3b 0x445985a9c75ecf6b7966ecce33da7cb07d2c31757472841475c9bd82930107be0b9d93c8db1a06f4ce92) (nl 727644 0x78e7b741d92de02ec1bf77aec4a9647344d091a1a21d665ad936f161e79a72c9756678c02fe2d37efaee 0x354d73c74a554555f9cfaba867aa43c252056a020523d6ff8b9d69ea0ff2d9ed98282ea9769be80f183b))) (N 741049 (N 727646 (L 0x6ad80be246782360ad0b67bc0caee15ebba66c4e96d8db798dc1bb99713e7044699d2527ab2f3e303558) (nl 741048 0x877c47d3fe7212775094900c161d2db3a42f18cf364ba2072e1352882eeea809a46d376126a1cab45858 0x9f0143d9f8fa69677de51705a0af9fe9431ce8eeec2362d2d41c9b41bb83bf45cc2ba9eb5005ffbdfdbb)) (N 742308 (nl 741050 0xd37e384d411429cf50f7e754d83d6578b0f8f7eedeee60e2534c53f342c79d8ffb54531830cf8cbcb538 0xd261a245b8ba82289c04a2a2f368a76555ed1099b1b0030bae6d5b2901d82bf2d677ab1a8045e77a40a0) (nl 742309 0x10ef50e2a24e7adcaa620ff175b38f985ba428711e90c78af4f000a5fbc7ad793a9b483673f86fa7af33 0x112ad17c77d9f553584b4b521cf7a3b7b9b3190fc6c47f65c2d2a0c1b710eb31adf7b7be78b7ac360082)))) (N 802872 (N 782630 (N 782628 (L 0x2a14114d64ef51e3117a9b74a2f812a44e8bd766e0b896f3c01696c0dd3bcb180f6394ae37f063799a80) (nl 782629 0x456882047ce17aa49b7210d41d3f421d118a4fb538fb3351619070cf548d2ccdd32d0ca8c49bc4ddc533 0x45a4029e667bbce7bd66676de39fa35fa0d0f83371adc51d1a486a84eb1edc4660c7fc48c3eae980c082)) (N 788305 (nl 788304 0x44512945d17acfdce559f964d5845e425ce1d3c516de7cc2b8b51f0db766e4891392783cbcf1d13ab27e 0x3f1810d1b9c7d489cff4d548fcdaaeaa0820de4a09a5a5a7deff77fbdef66083dacfb3ba222e0b10d65b) (nl 788306 0x4297a8a9227520a72945c66e263303bc60fbb93455918c56164b7ee40c3a57e228f698687deb011ae138 0x8fa681ee6dd768fc81fce81686bdf48e3c68cc11e8e8a10f0f7b17729dba5ed5b287720250cd2555fc22))) (N 807204 (N 802873 (L 0xf0df462627833094fa0df4c7c53326d0e51d4313bcac751badb77bee54d312bb7fd2f577381e8addc533) (nl 802874 0xf11ac6bff910ffe4747246a44dad52240af3ef697aeb4607cee746273e1855df029e931a25a2e4f7df62 0xf3611ec98043451de70f05e08e24476b506cd7296aa825e59420e2b7ad43e6234e137e0232e211956612)) (N 807206 (nl 807205 0x359f67057cc73ff0d5951efc70d4ae9cad19709e97c7fe9dea1b8ce2aba0028c150520e19ffbae10d65b 0x35a32a56f32dfeeb9bae66a3608b5e4507edd8aa2062b6b1328f6e9f71cc6218c743a405920e2d417582) (nl 1004214 0x6bd75a4d73fd9cfa888b6eb4f0efab185d9c44dae757edb280d6c8f1d3ea90d847852aec0e9c80cf1a6a 0x2a1a3114c5b4acc2cc7bbe8a7ce230d9bcf71512aa9d6751326fd34c3b3a45f63765ff85a5f202f910f3))))) (N 1085118 (N 1024376 (N 1023115 (N 1004216 (L 0x5e98025d9c1c8a5967bc64f2cfb9d193e56d9091f8e4e7402d5a7dc4c5fb32d53ca7481d8faa2c612062) (nl 1023114 0x78cb59362a9de655586246c66e5887264119a59dd1b02f198c74747c8e7a6706b3a78492524cbacb034a 0xff977280a4c318f7257b3e9c29d6c9c6baf17c67e16d9e0b9d5ede25ffeaba5f79694a24543b9153f43)) (N 1024374 (nl 1023116 0x1035d49769d9f98148da82fae222284800699ee6e0cbf0d8c57a89a4504e08f1883c025730748480b922 0x78e7b741c5cda6ea82f7f7a3143560ed1a602e8634a7aced4fa79b4ba910c03937a3f23a48bdf6d4064a) (nl 1024375 0x2a1a3114bd2bf23265a8b88cf4f47426f02fc9abe95a785632b06c5051745ac12f79144d5083eac90c9b 0x5e98025d8f484bd70086b59111a9822c0c0d2b7da8d87be96a641bacfca6dcb560361e892f92d6720f22))) (N 1064960 (N 1064958 (L 0x44a643686454cabc5388e88ed163e70a14b23ff3e12815faf3e0c657e1d522a11277fda1c2333f74064a) (nl 1064959 0x110b2f86cdcc5f58419ebb13d23c702d9c8d093d9e99938efdaf1866040574a60c63bf1b4606e5589a33 0xd3801c700f2cb5bcc3127eea7ac74b2c6a3aef8acded42985316ba73466070e79b7dee1b84278b606f02)) (N 1066303 (nl 1066302 0x10487183bdc3ae81f6cc7a5b4e13649725a788897d3271c4c9b07182d9c1bf19064d08b8f5952e9d0c00 0xed7f5044605a24e56fb1cf75297d0df8c193b61f9a98f20da1fbeb9b6cb38bebb656f1aee6256de8cbf3) (nl 1066304 0xeda0d65cea672c6f88afb45e445fd02b895d4ffbd17295306d9dc8f0581d2f74242967fa28c4c9f04de2 0xf344c0bc68ab377861d3a7a18c07ebef77eb091e3736b706bb6cb6a82325ab455ef441995e056ca5889e)))) (N 1325515 (N 1086462 (N 1085119 (L 0x456882047cef2981b422b3f4bd65f672a5f3c1070130375dc654d48876896bf8bebc49db8d9021e36b1b) (nl 1085120 0xd8b9db3905ce4c3f6f5c7e2297c49a03b3249a3728b4e7840fb8ab09756a28142c8841a21213b3606f02 0x44a64368e52ebe327b6ecad21a2a9d2cd8b07589c5bc7db99872a457c88c3d720b9e1d4934559723627e)) (N 1086464 (nl 1086463 0xef3d3a8747c13a08a91ddef2dbbd586fefce8ac1bddf4193af00be9b7bedad76858c1595b8f22fb4bf33 0xf61eac63758ab1a67b48b39192ac305bac9ae26d571649504196e09db2a802fa636973d20b3c9205d7e2) (nl 1325514 0x78e7b7426c11bef035a8dd5239389084d9c9b49c4f8aaf6baea7e56d54e8de9af02c0967ae1f397ae052 0x1016fe7a8de8cfa068991ae809a034cbdc65861e981c291632c6564989ba0e0f6029d032a3ca193a52fb))) (N 1328036 (N 1328034 (nl 1325516 0x1053975e8338f6f06d9045913d349eae4343082822025eeca2c3efa3e73a5e16d03cea0b58c0a3a42aa2 0x5ec6fd550a60d679adcf30d19f8406e1d948dcff3f23621f741c556a37523779137157b039447ef909a2) (nl 1328035 0x44587254007c402d74d412c4d05382df54e1c5f878ca68709e87fb28d65dac0b6a524a5b6b33b4ef0c9b 0x78d67f11640f753e3f13a74517838a5ee41dc78940ce4722f37294ffdb584faa686c296f37def59580a2)) (N 1333795 (nl 1333794 0x44a643686455051de0171ac4cfa9b6c5c67cefad571a6589a9941bc9e5e1aa3b79cf51a58a9a80341fa2 0x35a609bedd78e1bab19dd9a1f1b905958898b82a001e1fcb8cad124585d660101d9ca46acc081ab47abb) (nl 1333796 0x6a24167c45a0e3e9405502e68aa30151bd206c7022913dbbcc59cf00f92a6895b8e8f45534bf2cfaf582 0x6bd75a4b7b10d87c1df9bdd201a713e5be3ae465fb5a77caee33ee5908ecadc7ed1a44b44138ec419882))))))) (N 1717014 (N 1640245 (N 1394456 (N 1388779 (N 1349802 (N 1348459 (L 0x10ef50e29e10f50303a4d7d5153962c8731cc115b94f2bad6649fbb7844e066666cf140a576e60c03a33) (nl 1348460 0xd3820092fd1b7d8d6889148bbd83004e876c14755e539a560fc182965f7c195ae9cc471df2e7aa83e082 0x102c13780d32eed7c3763371defc8eef09de40f3d38eebc3dd1db2d685110b56702c05e524410f799a80)) (N 1349804 (nl 1349803 0xed6371a0305a503eb644bc934a897c3352fc0d660d9c00e8e5d60ce5a4cefdda66b4509a35c75663ba93 0xeda2ba7fd40f4f2876f34fcd665b5923e9ea17a92a980011901a24f5c600ed7d3857f5653a24e913bf62) (nl 1388778 0xf1865711ec5ec846c12b9914c52eee47894831d6b9d99c81e80f08062b1f366b3241bad642b14d82171e 0x456882047cef2981b422b3f4bdb86b56ba630674bdc2ae6c127d41fd7b69e46ca15f8be7a2b1a26bb9bb))) (N 1390123 (N 1388780 (L 0xda79a99eeadf3b8171b072e5bcf92534b05443a49712520db465cdce8aa24a78c628272ef2ffd283e082) (nl 1390122 0x44a64368d84c325c7d8e8bda368b70c8cba08e1316351bfc29e411e87b0d38bd5792e8952520553ab27e 0xf0df462627833094fa0df4c7c53326d0e50050b9d37c4bd466341b87bda6356d852376bd4f7a9f7ed533)) (N 1394454 (nl 1390124 0xf63c6f2a8ee9af159f4b5134916a887be0e0210a7731337d3f3302d22762ae64d53fc303f29cb1294962 0xf3611ec819c5062718cdad6da9e558b1e59bfada204f07e38171e83e114c2fce01921591519dd9f5355e) (nl 1394455 0x359f67057cc73ff0d5951efc70d4ae9cad19709e97c7fe9dea1b8ce2aba0028c15052dd38b383eba665b 0x845cbc4f87e03742b2e9422696d0ef2f75a18a6330a8dc6fee965a00eb2df61634ab793db1b2241eb582)))) (N 1630434 (N 1414616 (N 1414614 (L 0x6bd75a4bef0805bab97f7d844fd973cf3c2356071553380fec26504d2dee93c15a97fe555e03f54f1a6a) (nl 1414615 0x4451cf9a9fca9e639aaf9a47817ebc1859571caaf5af972ba9207158492debed1147deb223f6b08f8455 0x930f24e4b32356555a80c01d07448fbe023c5267f567ac5a111b338bdefbc58c903c5a46a2e587a554a2)) (N 1629175 (nl 1629174 0x44a6436a59b4e80fe74d71b7cb5e48e84fa11262febe8a187247617d7feb71ee23395010e2031964a776 0x1016fe7a8de8cfa0673d38da5f5f1f6478725afd94e44276e5fa53696ab90cbdc7be72cd98cd9caa63e3) (nl 1629176 0x5ed387ebceda35fc70db0e9c9fcf070a1de918f7b728cc82fc8ec4dd3ceff35ce71955bec12f4a7562a2 0x5ec6fd551fcb934345a7680dfc93645959263885008c9ea1baa3aa88b784bfd55162361d8426fee5b9a2))) (N 1636194 (N 1630435 (L 0xff977280a4c318f71bbbe0af92cbf98a394107c00d42104e7a6e11690593774702753387ba00ffa7c3b) (nl 1630436 0x78f441d87d735187acf9190db165e48a24efa4fdf703984da0cd138b4d1b5c3fa333795adfe46f9b6c80 0x78e7b741ce64aece81c5727f0e2a41d9602cc48b40676a63f2733945692af345e4d3ff6e9512751cb30c)) (N 1636196 (nl 1636195 0x35a609bedd78e1bab19dd9a1f1b90595887b54db4b2e64cf02639f3b6254cabc6cdef1073631616dca3b 0x6be3e4e22ab1d32b406d25d453bc13dc803767b7df6622841c405af81f860b070c57671cf87718cff182) (nl 1640244 0x6bd75a4b7ba330721539b8993193bfe0afc1739495b5eb58d92c7a2216b9415d25fb61ec347eea304882 0x86d4eeb69af3e3b020e9506a3a2660c96f86fdf6b95d03e7a029b2f0c136446d4e953bd2a848d5fbdcbb))))) (N 1673622 (N 1652120 (N 1650859 (N 1640246 (L 0x86d64228410dd623fffe6daa06356299b24f97e9f056ef9415e63449540ebdb0e020e5681491f757186c) (nl 1650858 0x86d213f606b3ba4f5c242e6f72bbfaf46662daa072f19d0bdd67b5a8947cd0e646de3b9824ed8084e7f8 0x10ef50e29e10f50303a4d7d515636648bdca0430567b280e462239e7fdbd36a25859f6920844a6e0c033)) (N 1652118 (nl 1650860 0xd8bda37ed0882843cd07fe87035f6a1e89fef784f1216525fa0d8ef0ce016ff7b7326a9c338abfa47282 0x102c13780d37cdb20b55fd5ba8f7b28eec2d942a19d066527c88097df61f6f4206b98c312f3f0ff0835a) (nl 1652119 0x10ef50e29e10f50303a4d7d5153962c87318418ee6c1405162c227b446d247274783b889d81863805a93 0xd8bda37ed907c39622bd4fcaa36e72165a39f2bf326fbe0dc6e9e035c0e43d87d5eda778f6e76a349082))) (N 1653464 (N 1653462 (L 0x102c137800509d63517c340bd40bf14a5231d5991a98ef815a2b6f566e24d6b41eb57ca8b47fe5416ca0) (nl 1653463 0x10ef50e2c2f244ef8fbc85c57056a9718f1fe084696c208e6a678641d82f460ee90ed1f1b1febb01e833 0xf62274a948ccf8ffff7a5e7077430bd65505748ed055baa20ef23e72390b2b22f9da57d8491294235be2)) (N 1672279 (nl 1672278 0xf1865711edcd36219204d88ad4339474d1b9c3db1e4c80890e084cc0040d7c8ba85a05014ee365416ca0 0x110b2f86cdcc5f58419ebb13d23c702d9c840a2ff97dbcd6f69f705f890df6d41639b49f1cfa1c50e933) (nl 1672280 0xda7b8dc1d4756ef97ead73087066c67e6060e0ab79367e4db5a4f3b12f225a074b7a516c93e6d589e0a2 0x10487183b0e1976f1160ad2b4160bcc1a0881b2eb06ca945e8113136fb27cffed5aaf76631d40464de20)))) (N 1693867 (N 1677954 (N 1673623 (L 0x110b2f86f2f21996492998a74f4a3b36fdb30498f56986c600b535264e7e1c7491c7901d0fa0b17e7633) (nl 1673624 0xf63e534d77a8e5e4aa2f2e9a4d78eaa50540f31763c39522f0e53293b7d0059bc253cf5a45eb1402f222 0xf344c0bc6a19a55332adb32569893e7f2b0f64650fc9fcc79f5420540745f3f4fd74480182d78464de20)) (N 1677956 (nl 1677955 0x359f67057c7e460051e70e4e6e6cd202076bd74e5e0b81d8d9812291684171bcc478641ab2421ab1875b 0x87da74f85aeb3fe2cb87a714aa92f8e15cb7a10133c6f3c72016560a06ecbea76750ed764daa5755b582) (nl 1693866 0x6a18f0a1742ea8dca2b811c54509c4650bddc2b4c4a8b1d43131a9095f611454b41387b0cac91275b556 0xf0df462627833094fa0df4c7c53326d0e526dbaad32efb4ecb330172a6590779ed312cc0541592c8c8bb))) (N 1696856 (N 1696854 (nl 1693868 0xf1207328b5facb80679dbb348c1bd08305f1d76bfc3aac43632f68fe21b119bb0cefa1476f8686ef5362 0xf3611ec81aaa9f5ef262fedebe00b0f5971e90a2202dbab14da781262dd9ad6f52a2d1719630f6906b5e) (nl 1696855 0x359f67057cc73ff0d5951efc70d4ae9cacfc0d4fe2d843a15fd2e39b72410ba1228ad95dae69a3e5c93b 0x87da74f8685ed1e8112d5a27b24000d5e22723673c02e4d9d81c9dc03479d03d690635052033155e6582)) (N 1699645 (nl 1699644 0x6bd75a4bf07673958a1e5d44e6be51f63c0dc77d39fea78796bf1bd55734cbb9507222d2527856c3ca6a 0x354bcb18f228dce3816157a0df146d420071b5d5e7bbcb70dc853ca723438cc5548aef1ddb6e3d87993b) (nl 1699646 0x8786d974049857305c78b16f238743caadbe9d0a8e918a8579c803fd8945e9a1bce2384851cf6634b158 0x877c485a7384157fa248a8634cd1e7a419d5c6ed809bb6576e5f8d16452e67329e702171d5cddd9d0642)))))) (N 2628260 (N 1802246 (N 1719895 (N 1718544 (N 1717015 (L 0x359f67057eea927cb12e9c15813fb283dc3a88950fa10910a28ebc890927e2b63d9e9996663e0f3d193b) (nl 1717016 0x44e69889bd225f202e0937acbd13b821a56804f9e36b19ae0057004aa4f10e4c83ac22cdb8d70e3bca22 0x78e7b743d0bad36132f38515746e4f38a5f0a555846ce52a9a284d1aa6b958f4a8bf1381637a52057f8a)) (N 1718546 (nl 1718545 0x359f67057cc73ff0d5951efc7182a056b211d2fdbda0aa89f1b6de16ea83f701b319a0c14cf268dd5975 0x87da74f8685ed1e8112d5a27b23c75ef5ae79f316f1f74698fe821274a7e548470069b459570dc55f182) (nl 1719894 0x6bd75ad7fac0c757030d6b9d6ae7a0cbae91ac1b9dc51f88aed832ed2f28d21d134e0209e876fca3566a 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e8cc8ce58a77c2de332b37568cca68dee93b))) (N 1780645 (N 1719896 (L 0x8817c376fa88e00dd0128655a8038c9d5d46b5d8dac614dbeec77870cc15c42ce188a6eaef470634b158) (nl 1780644 0x877c47d5f490b7332b1414e4ac46470bf43d92f3f14edbc16dd8cbea0577ee1aded3f25e4a6a2194b034 0x35442a45bd9220cc69bc4dbb02f6fc33cbd702c6649ea7fedf29ad95ba5f5e0dcc2ab7c314a89f6090dd)) (N 1802244 (nl 1780646 0x877d903f837ba85b9b25bd5b1fb4430e2b4403afd63ee71a143b607d89dd09299f48160bc61d9f7c3d88 0x2119e3a8552c2b3d98fcfc29eca60d13f998c8bad3a5c01b9618f8e03791ef1b8e078d6f0dc3d8f916ce0) (nl 1802245 0x86bdb5e2fb048b780d11d7708e0182b1a5be5ddc7b15462629c4a96239611c602b8dc56d889b4de818f3 0x86d0db1cd8840a86441fa0ffaa09f323e21d841efa03849814a7891373452131835de24c0e496403c064)))) (N 2608098 (N 2305700 (N 2305698 (L 0x2108c82eef2320d5259c50e10425853f6ce45b1f411139ce9564b6eb54e9914d7426a00723f6ac2a5b9f8) (nl 2305699 0x366e5c2a4539b48ceba1cab9af30d3b2c8d2a06900ae352a46e4469a2d92f39367a049c1a31416287bb263b 0xd2872ccddb9395c396796048f8d749a405cb7f1780db9ac1d5b3fa894fbcb222fe93bf91ccf9c2a9893a)) (N 2325859 (nl 2325858 0xd5de605ec65d9ee240a7ce7d0cf415080bc96625cad579010d3bd209f923642039dadaa9541749e12a42 0x3668a32924485dd516b87edce361b3a5c6183f8d4ec6894873e154494848e9d8ed140214cae5764617fc37b) (nl 2325860 0x104fa4a15b2538f960c9c8a3c0dbdb82e3eb895d31b4acd00fae60f69543a6e7654ff7f007bbc7a79466 0x44a618f2a227b39d93ed3e5dab1f2f2d43719e18dd3588759b3e39a908a1051c2f71718f6a997de11976))) (N 2610805 (N 2608100 (nl 2608099 0x36754cdba81b7d83cb83ebf048c5c7a2d8f44867bce3cf24a36ede2ffb826a24fae78654f8087866f01bedb 0xd5e906d28c5b55b2bcb771f17c4ea3d3e5d59a3b32a65c64204c5cc1bcabf5da637395a1ba152b0ef53a) (nl 2610804 0xd5de605ec6eff6d837e7c9443d9c569f26d6fc6a7dcb6629d01f09544d15c9ee162b9a4b061fcc6f4a42 0x36754cdba81c693e0c2f7ffb2f91df433ef7742bf1a3d4f2745e396cc7c2f562fac6b160d3707ec9dcad65b)) (N 2628258 (nl 2610806 0x8fb113ac325f6797cf9fd0e454f08a7dbbe459220f3b51104600ec8d911e8c41ba63324c2bfd1096571a 0x8fa66d386cf1b46b287042153092cc60ddc9061be7b850376c7864dc1cada782c1ff36f57807b1f6ac22) (nl 2628259 0x366f2d30149fb74bfddbd9860a5ad3520d302a46ea0fec98faf551ea66c330ee6a86264fb7d4829f54da17b 0x44e6988a3dfc529655eb1daafe09bbe1de9cfbdc475078abfe6673657ca12f88782dbdccf7e94e476e72))))) (N 2713496 (N 2691804 (N 2629706 (N 2629704 (L 0x44e19e80d4183525e5629a00f4f5a2c4511e1780c3139eee8f6812cb1e700c39716ab207ccd61227bf8a) (nl 2629705 0x366e5c2a453a42832181f35621b10f9171a2988ca9cc5a7787eee874cec8785fa6e43027d8f12536db9d65b 0x87da74f8dd32150b83d8088c81fc0321679c829decb5d9d3eb20bc3e403383a080b54a01893891a37952)) (N 2631055 (nl 2631054 0x87d57aef5850057557ffdef20fe58a7a5053c8666f307aa35c19e941aff71c519b212c35e6f3be43ca6a 0x36754cdba81c693e0c2fa27d96df28773d6804722e7666ba3a0274602f6083ed471473cc255fe3eef09d65b) (nl 2631056 0x8817c39548130d3d0f673744d6accb1ed5de5a3b206a71d32df5e62708d309ba233505b3b7457096571a 0x8fa66cb406bb82394e0139b1898c0c0c7c688bf1b867eb6f4514a74d4629fac6fd6ca84ba4d60fc3d120))) (N 2712144 (N 2691805 (L 0x3f151519e124294f023f9bf59d714723456e9283662a0e5ee1b203a563493ae67d77bce0528127daf51d) (nl 2691806 0x8fa7ca59f2e0fee0cc8e1565905509e8c37e03b741918aa7b5ed0bd47a7af7c137767b5050264694f5a8 0x22050730a913488422b5afc63052c15a0a5385c541d783630727d2abddc351702e3090053611555235f0c)) (N 2712146 (nl 2712145 0x3548cf611f8a7eecb53e6afcd9d08e100b1a40aec082f725558cd1095a2f39510f7a2171a404ad4b42dd 0x87828691d21e517ea5be590fd9e92f58b8ef8c072d6f471d7fb4c1ea9e25451d9d26afa2c0d76bc23830) (nl 2713495 0x2119e0a76ea54e5a29104247106136b3a4a68ccec4fa79bd74d7be2acb37c518687c42995a0330af796c4 0x87b94979d04911ac01e9ac5ac4a78831c76f69056872493d99736740783145079029bb061d3b689e88f8)))) (N 2933366 (N 2932003 (N 2713497 (L 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b) (nl 2932002 0x5dc54d536d2973f6f5da566033e1afaf2d4206f2cba5c6b569c89a4788223f7e575870870c53b46bdb68b 0x367530e2790834c04ab7c6cb4756bfce1332ca96a0b00f693aab5e0946fa54871bdf74936029f1e9bd1283b)) (N 2933364 (nl 2932004 0xf369b6a2917ab6f818c6302ace2b6cf1b17a265fcde978ce1115885be87798f92f8e734218b236a95d90 0xf360f451b5b29bfc3a5a4c0b72ef116823ac1a8ac1a4ef91934d849cd0b68a78520d369dfe1eb409b838) (nl 2933365 0x366a4534c31414a5c3dea4cb9e1b5674d8f2f999889887d913b2e9e283be72fa6f1200178a02f63fc247493 0x44aedbcdd1742cba4b5b0ee110577beb3c05f2ae538ae598eaa2b55953479b18126e63d79f8060a50466))) (N 2994204 (N 2933455 (nl 2933454 0x44a6197cf5a9bd6c4a8f449fcf6faf798f1b31a3d49e51bde37f7d5636abd3c489d1273384ecde055776 0x366a4534c3147b453e17c87a3272b7687bd340edb8127f029e0366a698462e9851dd85c0edbdb0f968a665b) (nl 2933456 0x87da74fa60d198b3e9088921852f57f5da92357ccf9fe9ea210b2503a88975ef99244e2a01ec60e37952 0x87d57aef5850057557642e1df0dee1c556ca84e44f9a67450fe3f7c0820551d2889e41838660de43ca6a)) (N 2994206 (nl 2994205 0x35a16558b2ae1b516db8f66e5501dcd54b6e617dc88568a63583e3ee61e81206462986ff20ece28af51d 0x87c836e6fbe5d7dda91a400b36765c6ab9d11cdf09019637bf2df95d99a3654a2977a6f42e3fd29ab188) (nl 2995644 0x211f752cab3d566feae00649fd0363a179157b9f264894b4595e292a6eb30e2c83caca4e9bd6ac1538918 0x86d04a506b95415475170492b45bde40ab8d2c5f3f66211139fdedb3d9f1d34c9c2ab260864ead4b42dd)))))))) (N 5905964 (N 5362105 (N 5235206 (N 5012448 (N 4947746 (N 2996997 (N 2995646 (L 0x877d90417998f0c63cefb0dd4173eaaf3f7beec92a45d378fdb69fe10d8086e1ef6cc1d9c0d1df423d88) (nl 2996995 0x2119e39e19ed9a7fafd1bfcdbf553d55b24e95614e9b517c9aa5c9278906635c5a6fe23ae997fe280c9b4 0x86e843abecfb83b7e67c66f8286686817cf6b3d966708242e6e719b9aaf0c235d6563c9e55d678f728b5)) (N 4947744 (nl 2996998 0x5dc54d48a07d70dfb7c13143243d014231cc26a6677252e9aac0fa2709956f3f016149f37b8ba5270c28b 0x5e54126524e2b6c8c4683f66acf957d6b4e2a5a646f14ed3a5704f216394503b91270f4b5075887663ee3) (nl 4947745 0x1bf1c9b6ac86753ce9f0e138dff1d00ede1c274763929d7e7b6c419a8ce7129505f3736bd21eb7cbf09b 0x84dee089a1cc933ab6c7c343497eac63abc946a5cfb5803ed2f00d2b804312fd54ca17e743f9fcf74794))) (N 4951706 (N 4951704 (L 0x84ec507438af94e8fe9828d415f318763aa7d0437d1559434131d0d22cb32ceb49ddb2d5c4e47bf20718) (nl 4951705 0xe3a34e7214b2369f9a1c2d950d939337f7e6b8baf9db182e495db3720978b51e26f532267f03e02661b 0x837492332647cbd57f6f0b4e7e29cdcb4580215a5346f8f39a3952c9ebdee834e0248487575dd52dbd14)) (N 4954225 (nl 4954224 0xce6824291f531c7470ece4a6179bd1e4b4bd33d701edd96f6b19a3ae51c04da1d71b56b80c01a8d6118 0x285aeed3f2ac00fdb177d34c2a58769bb9fdab0997aaa7fa1c865735cd0fd0095624b1b96996cdb6df73) (nl 4954226 0x85169dd207f26850c045026ce774a92912beb3bea8c5db975367c4faeff9a7f3eefdfbf51531dbfdc2f8 0x9309eb25dc2c64707623583db4b434eebffec875dc752e25b6707c55d5791c503b7c184b3b142f1dca58)))) (N 5055457 (N 5014968 (N 5012449 (L 0xd37c6e5a9f726817934cab236eac22e50331af47633c48601f08db6da2adca6a7c24f6bf5b6f019aee9b) (nl 5012450 0xd37c542a532ed077fb9bfca83e7989f359eb85926fcadf253560eb900da8ff9355913f36efbc98c64594 0xb85d4664a94ebd800d964568c8252331f91cb588f7cfc97a938bb08f9192620a8dfd1339f96240acad20)) (N 5014970 (nl 5014969 0x11290789d62ecc1585ffa582f66ebcf2522f20291df3b9c6a2c4fa67ebbc85be8283def45d876a1668b3 0x1128ed5989eb2d82b2d4b5b0da3bee959c78f51791460caa23f60dd76ab235710e15d8794df4cae7b9b8) (nl 5055456 0x2a158b44ad0e446e15277e4c3d51f7b8147b3350fa3033b4cdc168821f2aee0a43d806ee86a7fc39b294 0xef5b128a603ed05afd6977c97bb97ab03ca04e10227b44b365b76cab40c670d408a3c6f0d0f7f31b9f73))) (N 5231245 (N 5055458 (L 0xef5af85a13fb31c82a3e87f75f86ac5386ea2306624136ef25677ad24496f1392be0172c7c9301a7b9b8) (nl 5231244 0xf521026b6d0eb087c3440c95c70cc55ccbe55572b10c2e6a3d10bcbace9f4fe7a90b2b88ff3736c9a7dc 0x1bf1c9b6b0c88ab598e8fa6020ac1df59d7681f73c28daa737193bdfaf029475ee81ea32001e3a0d879b)) (N 5235204 (nl 5231246 0x8374923339c58d72ab0cbfc854562765866891fcf7d386ff2f93839e351723cf4035acc2e9ecde3776bc 0x84ed8ab7d025f890b40ae8cabab1faef3e753c66935e05327f41d63ed1033b4d358cffef1da98c9eea84) (nl 5235205 0xe3a34e7218afe1c6cda117192c400b5c48aee4b904e54049748d669e9871b745b483b9e6187a6bf6473 0x837492332687a687f2a759e6c014954d8a9175dcd564ef9f23069aca16b3f8348171011284800719e2bc))))) (N 5295949 (N 5257884 (N 5237726 (N 5237724 (L 0xe6c2fd5b9ea53371849267cd6790efb55045785469af19dc4720cfd5dc41b599e12d6c961be367300a4) (nl 5237725 0x285aeed3f1d06dc26ba98e2d662d1b21f7adc95b11b12b155eccc3b20c8a15910162997ba7b24e70e67b 0x85169dd207f2b78bffe9eb4bd061479554c531ed7fa745591130307d1306c5fb67b1fdbf4e104414abfc)) (N 5254105 (nl 5254104 0x8dcbba37cbe2524a300355cfc76a8a15d1c7e2f4182607183b2bb358ffd3e98d32270d9badf11a9e7c78 0xf86fbeb05f565d382fde93540c85aceb0e5bdfeb65df1ac33a367fef4a772d536906050dd3287b6e67b) (nl 5254106 0x1af1aa8038d80add6e99f875c62c08e94309010c07ae26c7eabcd6c8f2a659cba747313459752628cd38 0xe888de16a7ff1bb92cdab9b7d67a653576075535d65c0af3f8c77c72b42adf9d392bda40cd8939c5238))) (N 5263644 (N 5257885 (L 0x285aeed3f2ac00fdb20718af0c2db7916e5eb09b4aefef00aef55155c444db410fe9714f9480c4b1afbb) (nl 5257886 0x231be49a4886ed64461b50fef52b045e69b875783d78cc2aea8b230374d6477f4a046f89dea1cdd3e2bc 0x9309eb25e83314c32962b7eab0d053381a6939d1fd1dbf89d64949b1c17732d7dad2451f9622ed628f18)) (N 5263646 (nl 5263645 0x1b4a91dd9283fa0f617f2e724a82e418803b9fa778afab4031298e660e43d150d1f3b2c0955f87e2fbbb 0x85169dd20580edbed978c1dd23e1641041ae3093204d044b3048d93ab6697856352c1370a80e08303558) (nl 5295948 0x841bd28ab673771144702e462584c72eb502275472301469ae7255ad41b3a6740c166959e60105c6d858 0xd22dfea867223d05bd53a635b9f265166da791eb91401fd419ee9d9d708c36d9ac8db9514b699f91e13b)))) (N 5318630 (N 5298469 (N 5295950 (L 0xd37e384d411429cf50f7e754d83d6578b0f8f7eedeefe9c390104f438cf44aa0a6a5c7779787ecbcb538) (nl 5298468 0xd261a245b87617d721f954708fe6a751c593f3a56ee30d3d7d6b3d453b3425d36f289bbfaa22decb5c94 0x2a17306884c0711399df9a40d43a6427289e5b36dd0477727668409c9e9c1ac1d1dc19a9515c0f7b92b3)) (N 5318628 (nl 5298470 0x112ad17c77d9f553584b4b521cf7a3b7b9abfa0c78831525d0f949624b56c9da18f3b148ebece41c034c 0x2a158b44b8cbe5f6924946c68f987409b907b61b4419d6be0d0f1f9ed4cda6532aa682d33fc57098bca0) (nl 5318629 0x11290789d62ecc1585ffa582f66ebcf252315785a5a587ad0588c8ce2684c9b5e20518a1776764b1a8b3 0x445592ec118f7fda04fc52e2ce0ad1c4cb8c2f3c496095123fed29869a89f0f0784abb7e93098ee8634c))) (N 5359116 (N 5324305 (nl 5324304 0x2a158b44b914f4c0c866ddf9396832900f794110401d05b6b3c20461f3f78a75be62929e9a1a4af93494 0x2859462599ecff407986af8649f36c6356470f9970a04755e2ed664a8cf54bb7045e1d703231aae4b9db) (nl 5324306 0x4297a8a922709108210ae563460ff57c377ad46fc5843f73378dc3d06c25f408b59421caeae7b8fc8138 0x8f8a23e2bd466ef0c22463c6096b2c2f02b8f381162ba5593e8cfca7df1bd79f5a30a3fb102c60687c22)) (N 5359118 (nl 5359117 0x2b65a01ae28cff3113c23090a8a1602d035f3a4b0c8786ed7a6327cce5024e4ab993502231c22ab1a8b3 0xf11ac6bff910ffe4747246a44dad52240afd8800916dcc3aec6243f55b46ff6580eec0735d7f20f2b82c) (nl 5362104 0xf521026b6c32d50476ab555e6b857ff2d8d6d6c0d8d3543be93f593c8a31ea8982bf990f6c0292efa7dc 0x1b64c7d36a612aeb6c51789065537c8439984928a6038fce2e71ec1ea881cc6cf338e37c03ff4de4b9db)))))) (N 5861514 (N 5579274 (N 5445896 (N 5364895 (N 5362106 (L 0x35a32a56f32dfeeb9bae66a3608b5e4507d0755b6b72fbb4a846a472786bc89548d4cbbede15041449ac) (nl 5364894 0x8615ec3d312c0ebd5c596ad838119b861dc44d237f86f800b0a065ed2870029ab7a067251528f02d5b6a 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e8fb04da81bc3021cbebb5eb3a2408b2ccbb)) (N 5445894 (nl 5364896 0x86ce9bf88425221d7c59056d54f64172b255e17d2f2e4b1077ca2f03c549311e2d873bb06298d06f0158 0x877c47d5f49097cef809c31c136777e873d03de17c5be4137789acbd6677d8126f570a20919df743c934) (nl 5445895 0x1b45ed77684697e81b5b3c851ef42469e78e4b8171b11b1f660ea8bc168bab74e23ab2af60b66a8bc45d 0x35836b5c3b5982869e4383d971520c1937fe515945907155ffde01aee6a651e8edc6b2b02367ee208830))) (N 5559116 (N 5559114 (L 0x2119e0b1f2554fad2eb93edff56f3ea3d9853e6995608b2e66634042d107f7dfe9a3e12f3dda30c6da634) (nl 5559115 0xff9c7d87577d08a8ea92241d7ee219dbd54cf87235036cea6f5d3ee5387fe433ef2b9c345ef8a9cf01b 0xb31d9b7ed269a967318b2d8a42a9ec1db31542b4c694112235e38527fc6d5f74abc2f4b495257cb3920)) (N 5560375 (nl 5560374 0x106649862bb1a563041763e403cfde39d765a1d80c8a0e94373d990a1f2b96e21c5fb1cfb419a60b9a74 0x2a1a81c5464614d3845efe43ef6803e1967d5ec382fedc042bcecf9567c2a95a813bf0b60bef58e922c3) (nl 5560376 0x8dd57b57aba90a28efaa72f88a15ed2d7ead2814191a0ff7e53fcea72884d70a81957f3ad46e8f35ecf4 0x9309eb25ea3414f580a92403e8f6d4ea2f3671364daf1379c21899060c5373c575310b2ec18eeeab9a74)))) (N 5621119 (N 5619858 (N 5579275 (L 0xff9c7d88add99a02a3af3a33606ef05d8a930b8165d6bd2a8adcced56f648592ddc0de8b89da2ccf473) (nl 5579276 0xe75f0f599fa05065856971edb4e835ff06e9c8e233c44fe84edcb3d04b82af568bbb6f90b2d020e6bb8 0x932649318563d58aafd6775d9cc7c9ab198e70a45f822504d66fa36f9a4b1fb165419bcce59c81dd9774)) (N 5619860 (nl 5619859 0x11290789d1fa6579efb82f7c560c5bf43e44838f46da10d591e4f4d12eba6b7e44f0a6107053c1b74e9b 0x112cb59f58fd4ea46954e2b4f6470d153ac9f51d72d3b5d47067de3d444dd5d8b412039e273447d6e1a0) (nl 5621118 0x10664986ac78923326ea6834726b41c45773fd71c7bac449545025a6f5822af488df63ed41576641e494 0xf86fbeb0a77fb685fce847907068e87c06b0f3b82465249c32c2dcc4dbd7b61a3333ebfd7d9f56db8b3))) (N 5622464 (N 5622462 (nl 5621120 0xf8aaa00917ae492d96b37b1a7af30a930f98f00ff4b5526d7a8208bb331de28224ee5a37c132eaa49b8 0x2a158b44bb15f4f31fb14657790cd1ebe6c4849645db7c1a634ba599f06a64b091c834a750863fdb5e94) (nl 5622463 0x11290789f7648a0972b63cb2f538bd80e6f0a1df96942ac273cb6a831f6e332e14aca76ded9a93bd9e13 0x112cb59f7e677333ec52efeb95057d4221021679a3620199de24229a105509f406288b2f22c4bd17ee58)) (N 5642707 (nl 5642706 0xf504a45e39efdc1988cd4d27346381116dbcb3d2160f3a30e70c6b0a53d6643952f238d33e9ae8007c1e 0xef5b128a603ed05afd6977c97bb97ab03ca04e10227b44b365b7686b7192ff36f480642f10e90dbcaf73) (nl 5642708 0xf61eac63758ab1a67b48b391931a218bc7ffed80deeb5b47dbeebd89f899c40bc0c02698af97453813b8 0xf5210269ea80d625516779f534de91a5529b6eee95371ef4018947b500310a3c1fe3f5dbd275b2357f52))))) (N 5882936 (N 5869795 (N 5864034 (N 5861515 (L 0x11290789d1fa6579efd1a733c1b449ba62352f09cc28eaafc9d6be5a533479abc43d588f8e393c7e4763) (nl 5861516 0x10716f6171f293f40ac69c7ec7c9f9bc30c522f2d4dffd06f11c7d12d579b53d88a83cb093f61840f6cc 0x106649862bad3b4bd6a3e3ae83993262b2dfe85ead243d9c947a23d246d86b35167fb24b675dfa294dcc)) (N 5864036 (nl 5864035 0x2a1a81c5464614d384e246e1741d5bb7599e99516ca055e4e680054ca54c2951b0b235e8adc3afce5fbb 0x931511012c2e5e6ed025626c8d128ec53e320cf3554216fcbf03f579922ec35ed6718ca2f8ce5bbcd874) (nl 5869794 0x9309eb25e5e905c69c02a99c48e1c76bc04cd25f2d865789f5f2dc47a50843e43ba0a7f2be6c8eb620f8 0x1b6819301a7101dfd6a7c535238fe1185dd602cb977d80114d3df5767d78a0091c6165481a350141adbb))) (N 5881675 (N 5869796 (L 0x8462a86c00594b7b251bdd6f2c8d01f22c90e76dead5cf8025df639c0b84f67b754e9e25c0b2eea785ac) (nl 5881674 0x84578290ba13f2d2f0f954647e96fc2f7a411ceaf16bc2bbf4b575f260a7c63d7a21831bb1fd989bdcac 0x2b65a01ac1697fb946b4be95baf41b2c0ea5f5153b5a47e8635b820ab3e67d90d8acc0ce06137faee77b)) (N 5882934 (nl 5881676 0x10716f6187621abe337837231da5fb448559ea346382912367639512b479d6632ff6fe6af6a1952b58cc 0x2aa3617e97afe4a2b390ed89598f9c16d4d9eb6b78aa4ea74f8557e4da715ee72be676c122919987c2cc) (nl 5882935 0xff9c7d88add99a02b7d5299a5de1e55f867c8f2cb3103702917d70916ef52a44dffe02d7a52ac686eb3 0x10716f617a8e2b770ddf488cbb67b00c699f436b8068fb60f28fc333325ad49fb99df62092b14ef984cc)))) (N 5903358 (N 5888696 (N 5888694 (L 0x9326493185640fec3a6cd1a72802dd54c1c3dd4bcaf04f87b69496aeca6bc9d90d433fa3070de96176cc) (nl 5888695 0x1b6819301ab9fbd05d312ed4642c0b4ac3b1565b7f92adb3b9fc6fd1f3a707160c71fa96962dc400df3b 0x8462a86c0537128968ffd84d8393dae53230c36f15acd29f7b58d2b045d1af998caee6ab4ff0aae4d5ac)) (N 5892745 (nl 5892744 0x8615ec3b3aa7071c46a49338fa97ed79338602025865693f405677e2aa7d39fcc43cee4f44c2abe975ac 0x86d4eeb69af3e3b020e9506a3a2660c96f86fdf6b95dcdd18e5cb9c58ceec0ec8838f889c70c75cfc03b) (nl 5892746 0x86d6422845595a15ff1131c5c67df7ba8a1ecc34b1caa58e438cbea9750bb32d1350d5f949eda6671fc0 0x86d213f606b3ba4f5c242e6f72bbfaf46662daa072f19d0bdd67b374bfb67899b4fbb118a843a5cb2df8))) (N 5904619 (N 5903360 (nl 5903359 0xff6767bc50cc1297f9a8f6fbcec74347d69e4e1c3bd7d4590cbe22bfe163096cb0c5694badc03543e13 0x112e99c242a0e1be4f5d9d1937b38af93733254df3d0d4bb209485ecdc3c4dc6a4670adb3004e3db134c) (nl 5904618 0xff4d157ea346fa29a523a83b992ce66139c04ba99671cc2558de06acced89e3a08ed0c54a2d7e6a8fd8 0x2a17306884c0711399df9a40d43a6427289e6faf96ce1b7521410c3084fa9c29ffccd0691c4846b4a3b3)) (N 5905962 (nl 5904620 0xf8c8e237f69ac637ee1cd52ea6ae5cb4e2c93f5e6885da284ab5c1693d6934558ac82ee8598e156f54c 0x2a158b44bb162f54ace7739c5a757136f98c9649855920c0483f788af13393304d26fd342791882404a0) (nl 5905963 0xee0ca2d82284186f618535f19d0e4bba047ab43c3d08794d4b0cc02813cc654f4214bcd85d8f7f0ac713 0x112e99c2680b064dd25baa4fd6de38a5134db74acdc7c4cb653b15a310ecb1d2e9b5fa9d3063f25e022c))))))) (N 6273446 (N 6033144 (N 5949355 (N 5930454 (N 5924780 (N 5924778 (L 0xee0afdb448d0eb977e09af630e2afd61289fc74b5d71da1c88164fe31079e99bd871ba37dba0c498bca0) (nl 5924779 0xf86fbeb0a77fb685fce847907068e87c06d321f502f3f54e0e4e817d62968cb6f476bad3c6a915259b3 0x1112bb1e1b69a25a6f53ec28fcd57ec57cff0483fb512801172e7e12d45ef8bd408c0439134023db134c)) (N 5926123 (nl 5926122 0x2a158b44ae33691d2278fa03bbf661bf13d6684cf2ff0681a59720700634924dd1b3ea49700defa1e494 0x11290789f7648a0972b63cb2f538bd80e6f2d93c1e45f8a8d68f38e95a369d9266ab4af8f059329cac3b) (nl 5926124 0x1112bb1e37793dc611927611f38accd897b1b3ae727672bacc4aa8a69dc3890072bcd51f9d811f35d62c 0xf504a45e391400963ed39472a53d02c4c8a262a2b33cd60c327f73df3a1c99f9a9bb93d37359704eed74))) (N 5946366 (N 5930455 (L 0x1b64c7d36a1830fae8a367e263071c359ad7b9aabdb01d42a5be035b9e00e8db6bed563e926d43b9acbb) (nl 5930456 0x6a2023be8f48bfb4d4727c40bd2ac9a22909ede5a734f5070f372e83b18816050374b0e50ccb3735f9ac 0x84578291325669a1fce7dc87233b09a60ba534584e431eae1429cebd5f078cb779e41801cff704e53856)) (N 5946368 (nl 5946367 0x2b65a01ae28cff3113c23090a8a1602d035f3a4b0c8786ed7a63154e25509acb1be67d141fcc515259b3 0xf63c6f2a8ee9af159f4b513491d879abfc4526a6e8d885e1b6e508994549d8b6cd16462c5db3a477eaec) (nl 5949354 0xf5210269e9a4faa2076f595c4218493818e35dc9007345c0b88dfe1b6a63776d71fae19fa5af0acb7034 0xe388c38dcf3cacc05363749e464d8cbb108f6b49aea45cee6522cc5fa899370d52994cd4f9fba856adb)))) (N 5969516 (N 5952145 (N 5949356 (L 0x845cbc4f87e03742b2e9422696d0ef2f7584c09ded20a68312cbc215e700cc95756764486572e7ed49ac) (nl 5952144 0x8615ec3bae9e345ae45a2663c956ec84706abc1530a2f3ae7d2ee0a48246fb004e80d6add245a21c476a 0x1b48e92f3ae4f5dee6cbd0d52d7fdc665490811d33d4dae3f2870f08be53d5e7646a7c9e08ba3d5b7cbb)) (N 5969514 (nl 5952146 0x8424ff6f581c1b3333065fbdcf370a26f704b5b6a98d88f023f7a914a6e375bf8c7cf52252dd409e8158 0x877c485a7388f459ea28724d15c40243a0b4b62eb63181b634fde648e6daceead0dad9f4264345fd1f42) (nl 5969515 0xff6767bda84c8bb3cbfd7a0c0f70eb4036361889688ab7ac75887b347f7add53e2ad4913b6a4edcbadb 0x106b8344fd37503056034081940e1d0f2f4b20dd0ed1cba92b70bcfec5c1cc8639b0cdd29ac21157aecc))) (N 5971046 (N 5971044 (L 0x932649338ecf18bd6d6e0832c21ec3e4cd0f986408545d1de84cda44346c54908d14c67afcbd9904fc8a) (nl 5971045 0x1b64c7d36a612aeb6c517890661af3f75211ee088ce25d263b3721e55d9bc8873bfb6906490f7b72ccbb 0x845cbc4f87e03742b2e9422697739fb284406843cb4d206c5418e5ddd4733d04e8dfaf8b9a26280785ac)) (N 5972395 (nl 5972394 0x8615ec3d311893543c3e92608bc54dab82a182be4fa7162e148444694a4ef2195a0b794ed9b315826f6a 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e8fb04da81bc3021cbebb5eb3a2408b2ccbb) (nl 5972396 0x849d2d73bd38bd6ab23dc862c8d5bbddb6c10b1dca65e47a206f30e36ef7844cd6caf17c24a2b5473158 0x877c47d5f490b7332b1414e4ac46470bf485dda196e2bb515c823517eb9903a2fc9a608c509c3a73c934))))) (N 6227180 (N 6207019 (N 6054744 (N 6033145 (L 0x1b41485c0a99c1336d5cf59d69a3666ba102b1fa0c9fd7e04f14ba1a3947d2f92194304fdf6c3f34745d) (nl 6033146 0x841bdc73795bbe9fb5bfb89626eff2c6e494faeea0a2d3efaa0eb1c4a48be2a86ac2971c51b3ea2af97c 0x2119e39e19ed9a7fafd1bfb96ce7d2ae554dd467343422365b443843576ad00a5c5ffd3555fbce3256ce0)) (N 6054746 (nl 6054745 0x86bdb5e2fb048b780d11d7708e0182b1a5be5ddc7b15462629f3215730a589a3c44e440235f4edbbfc73 0x86d0db1cdccf8e784332651b6a528844b9ecb869bb773a92424e13739442170a010c8eab42522f804064) (nl 6207018 0x2108c82eef2320d5259c50e10425853f6ce45b1f411139ce9564b6eb54e9914d7426a00723f6ac2a5b9f8 0xff6767bc50cc1297f9a8f6fbc6306b85b5724c8e2d105b899301e6eb73289741941ec976b7200941db3))) (N 6209707 (N 6207020 (L 0xd8bda37ed0882843cd07fe87035f6a1e89fd177a9a4da552a56db5234a9ffb8bb1cdb8075d06dcdd634c) (nl 6209706 0xff4d157ffae035c926851da8a43a3a930129ee002801f0d01abc85d5db5ac0ab59976ce9c78dabc8b5a 0xee0ca2d82284186f618535f19d45445212407240bf7cd279dc47a78a0c9980aa1d95cc3438eaf6379e13)) (N 6227178 (nl 6209708 0xf62274a948ccf8ffff7a5e7076c438b00ab76b8debf37a322d53b1a700a37e8eadcecdc75d4f2ea3b82c 0xee0afdb448d5ca71ceab2b584541451c530fad400a7977695ffda667a9509c4e64c935a99c3f9098bca0) (nl 6227179 0x11290789d1fa6579efb82f7c559e6ac423034019179afe37b6e568688c148ecaebe003dfda7d423f9d3b 0xda7b8dc1cbf5846be95338e5e6bb5932530eab488f99f4d5479885962aecfe0d04edd7c52e99f8dd634c)))) (N 6235644 (N 6229868 (N 6229866 (L 0x10664986bda6a1fb1fedbb6f5868c28f513fe17fa3c9c95d41ff707939e6285e68ec03fd67b38ef93494) (nl 6229867 0x2a173068a5f62f0786963170d30a463784fe954da3601a0abe09da4559569882b4c5c038a4a63f52b8b3 0xf63e534d77a8e5e4aa2f2e9a4d0af974e9dbed7af21c42be79332ccc99e8e0b7edf041fdd49e64e2cc2c)) (N 6232855 (nl 6232854 0xf504a45e39f999ce214f5f14033cfb2dbdfebea49949b74122bfcd0550c2dbd77ebf1e55c9c601d3b774 0x1b64c7d36a1830fae8a367e263071c359aba565c08c062461b755a1464a2328ba22dcd0def3bde8e49db) (nl 6232856 0x87da74f85aeb3fe2cb87a714aa92f8e15cd46ac6774f29b3fbe0edf50b19e2c5e3301e5c25af09d149ac 0x8457829133c4d77ccd92baa4be873d1a40218f8a37877b1f972c1a3368c802680ff461175f43bd088856))) (N 6273175 (N 6235646 (nl 6235645 0x1b48e92f3a57919ce7aa9084094122a14df4cd4fc24dbc32791f0b9ff411844add2a1a00a631dd5b7cbb 0x8786d97404e15120e026c21d25b9fce3686349c2bbec104b984dd2af8acdc3f8c2aad99edd7a5b8c0158) (nl 6273174 0x841bd3112bce88e3cc29f431d3383d998b5f904a7504b0ae12275d942f90b91408a2dc610c85b806d642 0xff6767bda84c8bb3cbfd7a0c0f70eb4035c29f917345f15670b291bcb15f3ea1a9e35b33dfa506367d5)) (N 6273444 (nl 6273176 0x44e69889bd225f202e0937acbdba12d0f94e07585519af84575da14e880719deb6b4ef3ddaa9b1f2fecc 0x932649339162ab474bf47efb2446c55cc2876d54e808a19ef228cd38d1ce78f5413adf73bd6965e9c48a) (nl 6273445 0x1b64c7d36a612aeb6c517890661af3f751f48ab9d7f2a229b0ee789e243d12e3baa86f11b0f608b13cf5 0x87da74f8685ed1e8112d5a27b23c75ef5b050280240ff784d1f5221f8631667dbacb0a46b48e14f505ac)))))) (N 6965996 (N 6880759 (N 6860598 (N 6316646 (N 6316644 (L 0x8615ecc7ba56f5f72de8147ce4651980e31f903b0a70418d99031cdbc429de3565f7ab8098febbcc6f6a) (nl 6316645 0x1b41485c0a99c1336d5cf59d69a3666ba102b1fa0c9fd7e04f14ba1a3947d2f92194304fdf6c3f34745d 0x877d903f837ba85b9b25bd5b1fb4430e2b3f31e94e9654e8375ff5cca447413c35dadb834bc8e73d8d88)) (N 6841699 (nl 6841698 0x20e3dc49856dc307cb2ef2af9c8397786027ab041f600d23a6f73ba50ceec26501c49929f3f98c52da4cc 0x366e5c2a45396fdecb839ebf2bfc2b4c3a801bcb43908adebaa30c630ac009db6ded4c874816b8a0ed5a25b) (nl 6841700 0xd2872ccdd6b5ceb5506591f221ff4a21832af40a7e4f7df7571094850411e1051a057d81a6ad4ce65f3a 0xd27deb157a13b9ebc2a6cd75577f4b25e2527fda19bab22418cd343fcfaf5421f05383a2934442dab442))) (N 6863304 (N 6860599 (L 0x36754cdba81d211bc72bae8fa68bcdecc1c1cc00e1c9678a0bf7fc2d014abef52d3a591e1d55ed017b809bb) (nl 6860600 0xb86672e120268af131eaa124de1db9549aad755521f3513edae3869c69b66a5271fae9285b97407a163a 0xd5de605ec65d9ee23e77fb048c6775e64cceea5060c134b49c93c12cfabe5686fd5c4d025c5a7a159542)) (N 6863306 (nl 6863305 0x36754cdba81c693e0c2f763bf4392c6cb695cf8b17191ca5ff5073bf1fedb4b1f7695b8bfef12902eddb9db 0x8f9350e52e7d9fcff047fa48b1b22e9122f4dca40a3af8f0226563018e85056425d94928b640eb00271a) (nl 6880758 0x8fa66d38826b482523ce16a0c1484b7f8d5a625c9a865bd145c712a3a2bfa858ac106ed3e6cb3d9cf722 0x366f2d30149f732fd19eb2ce39a81a66c376cd7eb858ab1e455bc4d0bb14937a0e9f394ef3845067737e5db)))) (N 6883556 (N 6882205 (N 6880760 (L 0x106b83457e1143a67de5267fd505f5e58b16782e9f486cdc9ba0247fb21982189f54fb2e7c5c9dc149e6) (nl 6882204 0x44e19e80d385dd2fe2cfc8972f2f0cd5e1e795c46dd383031257523a8f35d91bdcf6cee57fa521273c8a 0x366e5c2a453a873b983bb517061c8039d772a0ea7f6b488cc8debabaf6ec896e27905532ea8209572c1fbbb)) (N 6883554 (nl 6882206 0x845cbc4ffcb37a6624440b431a12009d1e31c8b508c377a4bd98f023426b2b6e18c57f6355239490e546 0x87d57aef4fb937f2e674cac0424922efb639ffeb5ae8ebf4b400bb9dd44b776ea9e05d7cb9e2cd43476a) (nl 6883555 0x36754cdba81c693e0c2fa27d96df28773d6804722e7666ba3a027747aeaff8341b4dffd40eaab988eddb9db 0x849d2d9212c760266928730e6071cd3f8456b5e0c6d4b40e83a46fa15ad8ca6807029044eca11fa8d71a))) (N 6964644 (N 6944305 (nl 6944304 0x8fa66cb406bb82394e0139b1898c0c0c7cb0d69f5dfbcaff33be107b2c4b104f1f93333d6fd9bfb31c20 0x28564a6dc5996b10522c214d7766f9ad15441b7f58ab270c6838b9479ccd4c1477d92838d73c6764dd3d) (nl 6944306 0x8f8a2dcb802eb67f3373ee160ad657c7324c13dffd540964fa733f2bc3c64b491ebaae1fe478e8a3b19c 0x22050730a9134615677e18e7c41f7b7492c5ebb1a5cef41fe284fa2c028043d9d402f2803611555235f0c)) (N 6964646 (nl 6964645 0x1b45ed77684697e81b5b3c851ef42469e78e4b8171b11b1f660ea8bc168bab74e23aa006515e4d1f265d 0x8420d2c5c847b0ee83ab4dd7cc22fa5d4516799c718dbd201e5b2a718a562d14d6f6a033f6331ad4b830) (nl 6965995 0x2119e0a76ea550c8e447d9257c947c77c0bec6db857abf00add248daa26b762e70f8a5145a0330af796c4 0x843eb3769b8f093b2362c61b580c74ba753722dce6dc5fb442eeb02ee935012d666c5274947717b108f8))))) (N 7488264 (N 7184606 (N 7184419 (N 6965997 (L 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b) (nl 7184418 0x5dc54d48a07d70dfb7c131436c57e41342f36716c24148ea02d63ed61131fd5e0e2fc3f61833b46bdb68b 0x366ef53db674ffed56e45602297463c653c2845b0a70e6ecb5f5254c0ec0ed931c28306cbaf71680153a6fb)) (N 7184604 (nl 7184420 0x44e6988a3dfc529655eb1daafe09bbe1deb7f905369f921bc1505d392eb45d1e37194ac27c65f1f53e72 0x44e19e80af7191d6451f52bffd768e0a8080efc8a821d9528d383e39a113dc474857de8804502c8bb08a) (nl 7184605 0x36754cdba81c5032781dd64d9fb17429e7944a990e2fd778bc6580ef62172137a142363be9729d6a5b4b9db 0x87da74f8dd32150b83d8088c81fc0321679e4f3a40ee52fd80a7cbd4e5ac446b116028ec594b29114952))) (N 7227806 (N 7227804 (L 0x87d57aef5850057557ffdef20fe58a7a509c131414c45a334ac3526f961882f7ffeff26105132c2d5b6a) (nl 7227805 0x28564a6dc5996b10522c214d7766f9ad15441b7f58ab270c6838fb36340447b27ec534406284c7aed89d 0x8fa7ca59f2e0fee0cc8e1565905509e8c39d7aec070683e7208ab0d6f33d8c10f19ddab57e8de5b645a8)) (N 7488163 (nl 7488162 0x2203414fedc593e286a7d4005dfa0b4815acd3cceb86a2acf802150c08b467be007120550a7dc070bb6f8 0x366d6d52d19816c1ac0d4f238aae3f087c63dd8f2071c0b598ac935f88c27171920ea3decc322a488eaf6fb) (nl 7488164 0xf527a0e581f35b4eae08a67a1d6a18467b67fe50c7399ab7a2e94073975010aeb3da99e16258a1072d90 0xf520c2b78fce843176009076907c3c879b549c583faed8d15289fbb4d4e18e2558ee40bee370f0093538)))) (N 7530205 (N 7488354 (N 7488265 (L 0x367530e2790738c6637e5f65fa4e8a4d6af671ebd7bc8986440747840abb9cbe3b826fe05e69712160c09db) (nl 7488266 0x44e6988bbf7883b2df288ead41ec2b3fa278187d3c365a0281b68db17633eabb677a3ee6023dd602fe72 0x44e19e80b6f6f0744d8433a9ad9bb50f1eb067e4bc30d75d708f606e4fafc69a0d72adc383562504fc8a)) (N 7488356 (nl 7488355 0x366d894c00ac2d9f0f1dd6188c516daf0758c66477a2cba9c6a1ebced098dc2131c9aacc0497f13365e49db 0x87da74fa60d198b3e9088921852f57f5dada802a7533c97a0fb48e318eaa8b7c092c7a5b951dd6414952) (nl 7530204 0x87d57aef5850057557642e1df0dee1c55712cf91f52e46d4fe8d60ee6826675aaf24e93916362543476a 0x1b6374c9efa63b76941eb8af6290c262527fa68fdffea997aafa92674d84f09cd96c1584246fabb1189d))) (N 7531646 (N 7531644 (nl 7530206 0x87c836e6fbcf09c27ff01f651941abe2a605763ccdb807b81208f4eefddec07d1559bbbc80ddac7787c8 0x20e791aba527cad03c45222ba0d7f990b3af1fa1631c0bbcc0feb597e995f1ce24961de35852f9e935b10) (nl 7531645 0x86d04a506fe0c8c0129adaecd5e4b21ea444d0c036392cf899959a7a93c24357b7942aed51124d1f265d 0x877d90417998f0c63cefb0dd4173eaaf3f33a41b84b1f3e90f0d36b3275f203bbae49ba8629976c98d88)) (N 7532997 (nl 7532995 0x20e3dc49856db0c94f0e073f7b58a9bf7b4785ad55f2b53a83d8d046ae09d395fab1368f086fe779349b4 0x86e843abecfb83b7e67c66f8286686817cf6b3d966708242e6e719b9aaf0bcce724fa405cb58847690b5) (nl 7532998 0x5dc54d48a07df9b45ab817a26a8115995e1ee7f3b3a18aeeefcdf345f5f91819f83f5791f6f341e6e4bd7 0x5e54126524e61ca2d065410d7df346dc4ea79711ab420e62dc675a4166e94ad0203cf828858836166215b))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_1 : WTree := N 11415499 (N 10443596 (N 10135436 (N 9917006 (N 9850849 (N 9793884 (N 9790104 (N 9786145 (L 0x36305ba667d16f265611a06e1a62a21e586370e408f995ed3d8adb34da6ff2504588f62788e8d6ef621b) (nl 9786146 0x84e0d9e871f3a79b8a176fa5b0a9ea073349aed64b2c5989a7b0b3a6d0b492871c92a828eee61c1ab914 0x84edca6b88011993500871a50274a5fd2af7f8acabf58741f630545641dc5352d0ce267b1f8e5cce9598)) (N 9790105 (L 0xe580cea252b4d473f2360f1efeca079c82fa1cba683e799415766b01451f7af761711c9361a5d25d79b) (nl 9790106 0x83926a362a27f5b2c43d8473c0e73f961dd7c88097747792b2e49015121618e245b1e174da27f4512e94 0xb28189811621d7def33c61d1103cd103a545d41c446a654e95a607d532b04eaf23157d0db69fb69ef98))) (N 9799644 (N 9793885 (L 0x429980c3b2428252b9c084a49e25d610558babd446717694989b3b63b4df8e5d332dca992060ecda50f3) (nl 9793886 0x86d68173d7d2ac06ee97962904b7cbcd56ea790078a8e06310666455ea92857f822a339cc01dfb213478 0x930b651d2b7944a20ce92f5f977465832d367a8ffa0ea458ccbfcc5dacf493aa225fced52e5e0ffa58d8)) (N 9799646 (nl 9799645 0x358923cd52159910842af5357f407c2b2a09eaed8cc380345b60807059648827167939f3e229a7066d3b 0x86d68173d55c529abfeb8baf7814da081a5240fea21b857fdb0b9336722d6295623d2681ab2f3e31c434) (nl 9850848 0x83ff747f05996e3b4e6ee073f1e31afc5650d322df502a10febbe5c711e9f2a90ca44ba1f03f5ed94d30 0xd37e67b96f997c78669c5785d5d760888abbbaa820102890cad98a0920044d92a75cc806299920be601b)))) (N 9860305 (N 9854629 (N 9850850 (L 0xd37e384d3886df9fe291f2f09682ad2adf4c0760c747e7e9ae33f2db2feb26fedf5340c47286b7e9b714) (nl 9854628 0x9e202e6c390a138a342be55a3b46ca9f8f7da2006c440aa0a941ab1a208ec77018135f36de0e21893ba0 0x112b00e8aeec9c98b58d11e9be4ca735f7c1cf54604eb010324f2db3f30320b6da80bdf644518939da33)) (N 9854630 (L 0x112ad17c77d9f553584b4b521cf7a3b7b9aa1a0221ac71ddc0ef37cfb8740b254caf05cda6beea0b2b38) (nl 9860304 0x44541d346859297dce24c56a0e45c45d1f69cb634ea4053c566af63264ca75901dac0beefcbddd164114 0x4297d815593a33f02167394a8333c4d74adbe97f83abfe87354ce473978d45d4f10231d4065bca082b5b))) (N 9915361 (N 9860306 (L 0x4297a8a9222797179d5cd4b543df11799f6c3643dd94af216d15e5ef9afc1897af63b70ddd4761338254) (nl 9915360 0x8dcbba383cb35aa769956a05f6e210ad9c7bb2771c4b5e1eacfc07e19c243154e5450dafaae8700e0b78 0xf11af62c3023a729d1b40d3bef0255a249153d471d60a6346e06eabc720645baf944bf6fbdc2123f10f3)) (N 9917004 (nl 9915362 0xf11ac6bff910ffe4747246a44dad52240afd8800916dcc3aec6243f55b46ff6580eec0735d7f20cb2b38 0xf53eda6e705bf8d241d2dc11813bf3bb151956f300ff8287e8a2efeef10f9751e1209a857e6809a06ae8) (nl 9917005 0x35a359c32a40a630f8f02d3b01e061c34604f4673aed6847825c6589c1753640ecd4d9ebd8296d082b5b 0x35a32a56f32dfeeb9bae66a3608b5e4507ed3f20aefa8e4e00b7bec28ff9982473d4a43fa12f041ae138))))) (N 10114014 (N 10002146 (N 9921146 (N 9921144 (L 0x87d5cfdefae675e633a1cf1ec1b63fe15ab96e7af84b27bd29e62a7a43823ef179c491b67bbebc3dab6a) (nl 9921145 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e9e35ca356125273c7ae2ed29ce427d63e3b 0x86ce9bf88425221d7c59056d54f64172b255e17d2f2e4b1077ca2f03c549311e2d873bb06298d06f0158)) (N 10002144 (L 0x877c47d5f49097cef809c31c136777e873883a33e077f3c6e181c82c7d088f66c4c600487cf21e1c1934) (nl 10002145 0x35847f6727dcc6884635e56498719d1f1bd3e4f338c85d946278814599c172d68511f8c8f335e49f35dd 0x35836b5c3b5982869e4383d971520c1937fea398faabd49fe6e7c5672e8e377fa30a11644316d3ec8830))) (N 10095116 (N 10095114 (L 0x2119e0b1f2554fad2eb93ee03b95bb119ff7a5fad2141d1706f24e5d2289fb635ef09e805dda30c6da634) (nl 10095115 0x112b00e8a66d014660a51c673dee3f8288288ab1fe270740776f4e94ae09830d7b2f17365c635ba1b8e3 0x1071849d5cbd098deee5718df6c903c8ca3a90f82b4236e2fc4f684b995edac33ae281275fa9f91d854c)) (N 10096375 (nl 10096374 0x1067c37d7f40863397675cc7c8060171052799cdb248f690765acf0b483b606053d8d6284c09db05dc4c 0x445913b505dc96288d1f06d4593a55790fd14c4dda92da91e9fb121c7b94e8102251bb9221edcef1d13b) (nl 10096376 0x9315263d12b22ef0fd113d499b343caaeed58238725f0d2db8232cc98cf3cfe7eab88862fb783c9966f4 0x930b651d3535ab96a59328836c713a5329c28b0df965ccc80d32df4d64fead819001b31679166f92af78)))) (N 10122295 (N 10116534 (N 10114015 (L 0x10179fdb790e5b0d95b89c97b73622906407c1ce2bbe9c4acc8594a4c0f339d7c7da42abd61a026f7993) (nl 10114016 0x1071849d5cc678073f001c82a0bfe7ddd49c03addb2cee48f2f323315c5195298475dc8beb33f232be8c 0xce682428bf1bc6d26d272c805cbeb5bcbf39853fd692cad6162201da8163bde6525b348535ee6351230)) (N 10116536 (nl 10116535 0x445913b50549aa28ed2571a14269b1405926a9a19d296d5131554e154936f421dd90c1259525877258fb 0x9315263d1b48e799bb91dca285c95bce6032f560eaddea67109664b2140496da036810c02aa93ad2be8c) (nl 10122294 0x8f8a23e24a742bffa36432e7ebd48b2998d0f3a8c09783ce6cba575accd74c0eb0a26253468600f265f8 0x35a6ab1fd9fd6bd836fc8a7ce13a25f371c0ffb8f49b13c0e272cd0a46318c068709a01d93cd43112cdb))) (N 10134175 (N 10122296 (L 0x8462bda7ef73d4a6107c58b689e0a15daf6176b38e0c1b6a0ef3ddbb28a6916e1d66cfbea8d00a5626a0) (nl 10134174 0x841bd28ab60cba6644a85464600afa9ed84aa3f775cb9b256572207da72411846f6ab8143bcf8e915ba4 0x10179fdb8f0b9fc1da49ebf58612c9c5f005c0fe3b512d7031ab713da0f2bebad2a6c85bae7ccb8be033)) (N 10135434 (nl 10134176 0x1071849d6111acbdfb263a8ae0d5cffe02e2bf30a1e75af790b8e165e402df386933c080015b2fd6134c 0x93442134898cf95876665b93a38f19a0c22d3aef7ea1f131c4e6a0babf0d673e65e1759082b4df87a444) (nl 10135435 0x45a4320a854b35c50e6b4b2b2f88d696fd768a07d40d5cf0b8e5aad4a4ea5aa45cafb0e2f2dd9ed258fb 0x1071849d722c411cd7f2235363d7d027233b31b592546f28691dc96ed593e6eec9f59a81a54b7607e74c)))))) (N 10198868 (N 10158462 (N 10145246 (N 10141196 (N 10141194 (L 0x44e1f36e5745d8e15141707d48f4ab473d31d64619dc867e7280f01994fe7fe0df04115ecdb50964f80c) (nl 10141195 0x35a6ab1fda997715e927f0dada0ae7871c71d3db345bb22a26cf94c937b409e555c792113cf1341c3e3b 0x8462bda7efbcce96941f3715571bec31ca8cb45e192109477d28d23e46dc96a32a441e1ed385797b642c)) (N 10145244 (L 0x87d5cfdd0a86c135a8101a4d6e085898a1762cb4cf4b43207be190da36efb727db7febbd73a17b7f03b8) (nl 10145245 0x85155bc54759cfda4df6f3233f51742bdbff8e67a359badab89b0c632b22eb2db013adc313d694f331bb 0x851673c260486ad3fcbd3d02a1498dee8a230eb037e345bf26f99206ae18e0e2d3344f3a09018743ae40))) (N 10155860 (N 10155858 (L 0x86d213f60aff78a2e86d1765813ab5d078a90e9f7f401c5b2963dec4c76cc0f16d48909a87f027372df8) (nl 10155859 0x112b00e8a66d01465fd7c0a61d247c5e118502a6bde9406f65ab6172cb7e0114ea33bd4f1e2779f93d33 0x10f4f856f97d5abbdceb5a21bbc9ba46293325a7b79df1b0572e97c3729a714dfb089588fc9446c9ab4c)) (N 10157119 (nl 10157118 0x1067c37e00108193a257865d59fc852af2840d4c8fad56f11d365b04a1581c4cb777180b68369ede9c5a 0xf88f549e335cbeb8f5bf0dfcee478cb65ff89ecaefd27098ce9a9842dcef2940f3bcdf6b094b075cb33) (nl 10157120 0x10f4f856fdc3ffd3941e5453dd39ad57e107ac33f6d9f5a808c5410b6c29c8406d91d64aebea04b7a1cc 0x44541d34697e4e2cdb770dc0f287db450990d98bbb8065661106493721fe83b52b47eb8ec6b9d07e7314)))) (N 10178623 (N 10177278 (N 10158463 (L 0x112b00e8cbd725d5e2d5cddcbc33ae05619de15e7a01c043acf287a30596cb6ea6a34078a72351c01dbb) (nl 10158464 0x10f4f8571dd5d605721ca8cbd2be81cf76036c210916058b2f660942ef998b05af57f461e2cb001264ac 0xf5061e558c631b8e1159362386ccb9bdb022ce0e0934616508b4e01643bb692e0c4cb6b1296f512b7bf4)) (N 10177280 (nl 10177279 0x4455c25848a2271f623e197a6f5fd4fb8ecd06af6b6245b2312d7ed2f8eb2db9c9f4b9c1031265d81533 0xf8aaa00917ae492d96b37b1a7af30a930fbc66553740cf1ffc23fd33471009200822d0dca42c23383cc) (nl 10178622 0x44541d347aac23934a8bee13c44bf0afcd0ca79f1de0611fc5a3632cc3f2f7eeeb71d407f8e5a7477620 0xefcc8679f2ad598fb142fb073280768373815681ad7ecf8b5cf3a181fd2babe376fdd39044599e2e3893))) (N 10182955 (N 10178624 (L 0x112cb59f7e677333ec52efeb95057d42210439653dc4d6ea3d3a29365805a5b7648f678617add33a90ac) (nl 10182954 0xefcae15618b0a5b0df752ce997792fd54d8c55a6f2fd2314336f0279fa99a48093033fac0f94e3bc2e20 0x35a359c31ccd142bb34a7a27fb8724b2fbb7624428a8871ced4bee65e4ea82a9fbfe34384beab15120fb)) (N 10198866 (nl 10182956 0x845ad82c9daab047c5846666505f732f459c21c637ac74284ea22e36e9ef6d3e3f3e00fed4a3c147c820 0x35a1b49f3acbeac0716a1b5cac361b8ced2335c92094f11e166fa12fe77b29d491aa60c09a23e9c80810) (nl 10198867 0xf11af62c3023a729d1b40d3bef0255a249153d471d60a6346e077272a65d6b3dba8d726dfe5618dfc1f3 0xf61eac63758ab1a67b48b391931a218bc8003a45979f7cef55290a19cbb6e70e6e9997c8525cf4efb96c))))) (N 10224894 (N 10204646 (N 10201856 (N 10201854 (L 0xf53eda6ceea9f9f319e33729142f192cdaef42032c3c828b64f7b5d87f997f480568ecb433585622c034) (nl 10201855 0x35877b1efa89cb7ac3312b07251db4006f639f9b24e667af61f9729aaf2f2a3d7214d38b20a9d95f085b 0x845ad82c9df3aa384932771452abd37de45d4acd9167264ad31c5b1e1ea9e55f4d3d6b0fb546c8c9d82c)) (N 10204644 (L 0x87d5cfdd77558ecca4c138d9faf63fb49570d57872b185bad2ada8e311eafbad4601f84da65aa2758618) (nl 10204645 0x35877b1efa7b247f125a6b4768f118dce133f92f2ed0ec50fd633c041cf3eb869c9bcda7dce45c7eee3b 0x84073ca83ec1fc9e56e38c04996acec588cd1d98851c782c84210bd67746d4653fada4928a91217b0fd8))) (N 10222016 (N 10222014 (L 0x877c485a7388f459ea28724d15a68f7c7a1643cc261c763e97a043e0cbcf0c15b2986e6c50541ec753e0) (nl 10222015 0x35a359c31f4b9f24337d8c1a8dfb9a83a5b189f6be8272ff1d5123be7a2b514df9f952be4be559b6585b 0x10699f2220631cbe8d5893a8d4352258286c061ebfa579825ebe32a3d950c4b65a592d8a8ec1067e114c)) (N 10223545 (nl 10223544 0x44e1f37060b11c140ecd0263d2dff6fde0164e06a6b5c2112dfda062552a64fdbf9b839ed3391e4fac38 0x35a359c32a40a630f8f02d3b028a6657642661acb1686afbb656b0808b4aa160f776ba101d399a963e3b) (nl 10223546 0x845ad82c9df3aa3849327714536bf6c819b764d5ffa2817986ef29ebdc3366092cf8a8c6a8d008e4142c 0x87d5cfdf00f887cf2ae03e4b8de9f7943bca0f8bac4eadd92e4076571e6ac190da5be8f2859a29a21934)))) (N 10307245 (N 10285644 (N 10224895 (L 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e9e35ca356125273c7ae2ed29ce427d63e3b) (nl 10224896 0x8498731c752093be124391f851b5266d88fe08e768c8f5df256f04292696883e71061294c1e29623bfd8 0x877c47d5f490b7332b1414e4ac46470bf43d93172aaf09f92e597a02a7c12f685ae0ed5c1b26f51c1934)) (N 10285646 (nl 10285645 0x357fda4bca793c78f953b7a3df9fb586f3fe4b1e0a7bda058cec0bd75507a577008467069b965e57e5dd 0x83fe3fe506602d125946995cdb7b4230d063f3a171f614edfba6458be64cdc4c4ced525f2367cb0787fc) (nl 10307244 0x2119e39e19ed9a7fafd1bfb96ce7d241ec105c50eab931b69d613b5fc3dea5ffa9cef9094695f2b256ce0 0x86bdb5e2fb048b780d11d7708e0182b1a5be0bab9743689aebb4b5e73cdb86f05629f38c80b50cdf6df3))) (N 10437835 (N 10307246 (L 0x851132ef9e66756983e651ba605b813b243c118bdb7434bf50fb08ce121d3f04f8d17be27992105ccee4) (nl 10437834 0x2108c82eef2320d5259c50e10425853f6ce45b1f411139ce9564b6eb54e9914d7426a00723f6ac2a5b9f8 0x10179fdb8f0b9fc1d85f9a5aef8f8806101f0c94a7c1f50a31a091bb5dae7441846407680567c1f065f3)) (N 10443594 (nl 10437836 0xe93b3bcb35902757c5934c1d9ef87febc1a50af28f00c32e090f6aeca25160a2aa30c48df572131dd38 0x93442134898d33ba0594585a3cc01d5a9e24f990aa003a6d64841e7d34a872f85262f8afb77014fda938) (nl 10443595 0x35a6ab1fda997715e927f0dada091270f9f83d314b5a800ccd66db43e9f1559a9d3f18c1bf6d93abcfbb 0x8426f865fce4caedda21ccbfd9f2d732500a35c219dab444aad95cd507629df2cc859bcfd863e5b70558))))))) (N 10787755 (N 10524415 (N 10466454 (N 10458260 (N 10448996 (N 10448994 (L 0x87d5cfdd0a86fb97375fae01a88b4f6fc51713e254b2ff36875e00e006db4cd6cde16b98655e45e07158) (nl 10448995 0x86d4eeb69af3e3b020e9506a3a2660c96f86fdf6b95ddb476f93736395eb107f744644e08591d1c6b9bb 0x86d6422845595a15ff1131c5c67df7ba8a1ecc34b1caa58e438cbea9750bb32d1350d516b8f04d1965c0)) (N 10458258 (L 0x86d213f606b3ba4f5c242e6f72bbfaf46662daa072f19d0bdd67b374bfb67899b4fbb118a843a5cb2df8) (nl 10458259 0x112b00e8a66d01465fd7c0a61ce9d999beb8f4c12bd564318ce3222932dbdc6ce6d277573e7de0dac01b 0x112e99c242a0e1be4f5d9d19380255b1067557fa701b8fa0db2651e119583cc5da636dad49fe66fa5320))) (N 10460780 (N 10460778 (L 0x1067c37e00159acf776d752148bc874b6869e3f07b9f11be3b494323584866d9d4e4ee0c976d471e7314) (nl 10460779 0xf88f549e335cbeb8f5bf0dfcee478cb65fdbe66c4a1489352b6611855041659fb301dc1bea414912a33 0xf8c8e237f69ac637ee1cd52ea6ae5cb4e2ab3eb8fb1adca2f73033f075d71987744502e323d4dcdbb38)) (N 10462123 (nl 10462122 0x44541d347aac5df4d7c21e30995070d622ce6158b30bef5ca97f9e106915ce2dcb32cbd37f3220b7ed14 0x112b00e8cbd725d5e2d5cddcbc33ae05619c015fd5ddcacceb9bb53d79cc89d28349866fd464b2e10f93) (nl 10462124 0x112e99c2680b064dd25baa4fd6de38a5134bebb930b70327b33206ea519f65b6955db58a458edc3b5fd8 0xf5061e558d88403d1ea6b472cf54785762495ad79bdf508482f947970d2f6c2b366aa987b4b0c8dd0a9e)))) (N 10504254 (N 10502610 (N 10466455 (L 0x35a359c329aeb24ff1940bdefd47a126084956748aa8b9a9eb1d3e31a3184f82ab15f9924a06c193bd3b) (nl 10466456 0x845cbc4f874e4361ab8d20ca92382e9237e59fabc7af6f7f56f17c78d77ca69ab4af75ad9cdeaf7059a0 0x8458fc887ec633bc654699b886023f4389cc11b37a81ff08fa9073624f28a8576a3f860c25b82ac8c990)) (N 10502611 (L 0xf11af62c3023a729d1b40d3bef0255a249153d471d60a6346e06e67ca2d2d41de5215cadfdb32ce020f3) (nl 10502612 0xf63c6f2a8ee9af159f4b513491d879abfc4526a6e8db8527ce0b906f3b92d0ded71468f99c61645b8538 0xf53eda6cedce1e6fcfeb1690222936d3d1142b939143b74664a039c49c91fc63a4af0d2c3f0b3622c034))) (N 10508394 (N 10504255 (L 0xe56643be1663b3f2ec2db558a6ed761a1334b8dd8629d4b402c6aee07d7aa5bf62f6b9447779db1bb5b) (nl 10504256 0x845cbc4f87e03742b2e9422696d0ef2f75a18a6330a74a6748cd7161b865cde6949085ac980f8ba1b138 0x87d5cfdd7e7e28d5d2fbd252624a431ed3861aac6574efd9da72c1ebd391126525fd07bb161d69d3976a)) (N 10508396 (nl 10508395 0x35877b1efa7b247f125a6b4768f118dce133f92f2ed0ec50fd633c041cf3eb869c9bcda7dce45c7eee3b 0x8424ff6f581c1b3333065fbdcf370a26f704b5b6a98d88f023f7a914a6e375bf8c7cf52252dd409e8158) (nl 10524414 0x877c485a7388f459ea28724d15c40243a0b4b62eb63181b634fde648e6daceead0dae73aa74171546f42 0x10144e7edeb2cedcead94c0944f50c9da796af4c8fd46172abeff71daf6c6c94e8909e664805a15f7b5b))))) (N 10763180 (N 10589395 (N 10527295 (N 10524416 (L 0x106b83450a0b3f777b9c2f17f64e3d5d6db93e9f1ab7a7fe1b889488711e36c97b724ac6fa5a59f3f138) (nl 10527294 0x934421368bc105f32f9570d75e5a2b0004810becff2cd4353d133a251824ba25da04286485699603208a 0x35a359c32a40a630f8f02d3b028a6657642661acb1686afbb656b0808b4aa160f776ba101d399a963e3b)) (N 10527296 (L 0x845cbc4f87e03742b2e9422697739fb284406843cb4dea56421d74bda8e74c4089c2edae0b9028073158) (nl 10589394 0x87d5cfdf00f887cf2ae03e4f24b8a445e57496cb18456101439f6a9b57c132e89252061ea43dd02abf6a 0x357fda4bca793c78f953b7a3df9fb586f3fe9d4eee4db790cc12cf101d27ca20308ce1e409f17c7fe5dd))) (N 10761919 (N 10589396 (L 0x841bdc73795bbe9fb5bfb89626eff2c6e4954d2e55be37399118757cec73c83f2005f5d07162cff6f97c) (nl 10761918 0x2119e39e19ed9a7fafd1bfb9b30eac8f84a4312e96c883c5fe64c49008b5c84aae60509a55fbce3256ce0 0x112b00e8a66d01465fd7c0a61c9764b5aa4234252a3fc8d371a084269b1a9e3768b74b79f14761630ebb)) (N 10763178 (nl 10761920 0xd8bda37ed0882843cd07fe8702a5f433ecffddc769fc024c23c8a9dae991bd0eac8689bdfe02828a4bcc 0x1067c37e0cf826a5715e04404505ec36fc1c1b10be4f6d45ca5b4748e5ec2b3ca813f2af1dc96fd5c314) (nl 10763179 0x112b00e8a66d01465fd7c0a61c9b0ee1ef6dc3070a6edd866a87c9b2471e9b0efb7a1601727274912a33 0xa7c046e2f11bb3f953461f5cf529f9a17500b57c96575c5b6b632110cb4e121bc7d181179c5c80273b38)))) (N 10771644 (N 10765868 (N 10765866 (L 0x1067c37e158a154d9a6d9db42aad5a6e0f21677b52ae649ad546bfe83ccbc18cc6bf12061f155701ec5a) (nl 10765867 0xefcc8679f38847613c4d2d1139482d6ca113e4f27b29d724a47f03c1f478679841659117e33006e020f3 0xf62274a948ccf8ffff7a5e7076d51aa639a112b82cf644cab7e59e92eb2f0fbcd4945484279090177b38)) (N 10768855 (nl 10768854 0xf5061e558d8d1f176f48306806daa7bdc7c4ceac29285e965698aff1ecbae4872c2cb1d908f957033d14 0x35a359c329aeb24ff1940bdefd47a126084909afd1f4a5785231455d722d177b96dde38ea04bfd67e75b) (nl 10768856 0x861c8ab56c5f32a3ade1158de0d628a1a661897af87b0bceefc252af2f8857621172e20e4a52e85e03ac 0x8458fc888311b7ae64595dd46fc60efbee5ed0832ed4074bae7a4c0a99a1763914a8f45e5d7b9de516d6))) (N 10786110 (N 10771645 (L 0x35877b1ef9e9309e0afe49eb648f50d7b1170eba4616b3ca2f8795bfbc87a3110cbc6b047a5bfc7eee3b) (nl 10771646 0x8786d97404e15120e026c21d25b6142ba7222a25dc198e2421b12d8e06ce3fca3dc6a844ef470636458c 0x83ff75057b3d8ed80c50ad619ba8f14ea7e1cbeca7e794886c4cc8492fb19a1ee42fc06dcf3198e364c2)) (N 10786112 (nl 10786111 0xefcc8679f2ad598fb142fb07329bf2cf7a776da5c584f221aca4e1f3be395d82e391901385b5155b0f93 0xf63e534d77a8e5e4aa2f2e9a4d78eaa50540f31763c69469080bba443552c974df4bf183180c6beff3d8) (nl 10787754 0xefcae15618ba636577f73ed66600350d89613a4f7bfbc89cc74026ebe6baf1ad5a28738e1c33afbc2e20 0x35a359c31ccd142bb34a7a27fb7fd05a715d46fe04fde332005b49a4a3046674e2f8f677e5cb8e46a9fb)))))) (N 11094199 (N 10829696 (N 10828075 (N 10791895 (N 10787756 (L 0x87da74f85aeb3fe2cb87a714aa92f8e15cd46ac6774d97ab56180555d851bff8867a0eda8046fb2f3138) (nl 10791894 0x35a1b49f4362f2a46f8fa3947fac10a998072741b7a232c7f67aa5448b783b6131596a7d175d318d0556 0x35877b1ef9edc03d13392af644b25f17da984561bd49cd9f83fb34386c4af2ba814e64159cdd2659dcdb)) (N 10791896 (L 0x8786d97404e15120e026c21d25b9fce3686349c2bbec104b984dd2af8acdc3f8c2aad99edd7a5b8c0158) (nl 10828074 0x841bd3112bce88e3cc29f431d3383d998b5f904a7504b0ae12275d942f90b91408a2dc61060dcc66ef42 0x10144e7edeb2cedcead94c0944f50c9da772b315fb6aea32fd62bf58c1fda36b4fc3654a35cee99f7b5b))) (N 10828345 (N 10828076 (L 0x9348c64ffc3d6ede7cd8582002d53812ae413e097dbf37d410960407264e239dd0eca1a1dc389efed5d8) (nl 10828344 0x93442136958bcf1514703c2f035caa1ff81831bc97ed9e8a6337b8cf9c46c01e261faa3b0bdfbf0fe88a 0x35a359c32a40a630f8f02d3b02889141418f67b4136fa3b695b8c36a91730b9c202619d7852027d4ae75)) (N 10829694 (nl 10828346 0x87da74f8685ed1e8112d5a27b23aa0d9386e08878617320ae7976c385e79a49897b628e43e1b0634b158 0x87d5d0698a36ea721c7e8e1c479310c38f3089b89099664b74f0e1ed894fc1065752af30988d6ca4bf6a) (nl 10829695 0x35a359c32a40a630f8f02d3b028a66576408fe5dfc78afff2c0e052af5ebccddf26c2e95bb0d9a1c3e3b 0x87da74f8685ed1e8112d5a27b23c75ef5b050280240ff9500835573ffc513c77c8192d57436214cfc758)))) (N 10872894 (N 10832396 (N 10832394 (L 0x87d5d0698a36ea721c89c06b7d58701b463aeef578a26bf0b6c7ac3bb7bce36e56362edb2452e2a4bf6a) (nl 10832395 0x86ce4bfd3a5d9fa076492566397e564850cc5b61daa7e657e9e35ca356125273c7ae2ed29ce427d63e3b 0x8817c376fa88e00dd0128655a8038c9d5d46b5d8dac614dbeec77870cc15c42ce188a6eaef470634b158)) (N 10852645 (nl 10852644 0x877c47d5f490b7332b1414e4ac46470bf485ddc4d042e9891d02e3308de244f05121025d6b26f51c1934 0x357fda4bca793c78f953b7a3df9fb586f3fe9d4eee4db790cc12cf101d27ca7c6a6b3063b3965e57e5dd) (nl 10852646 0x877d903f837ba85b9b25bd5b1fb4430e2b4455ef8b5a4a63fb452435d1c4ef1c9f0a308de479a1b23d88 0x20e21668ca64b3670f315e42990aa2b3b1efcebe428e3b614c9992505cf0d075af7dc952b776ca049134c))) (N 10914744 (N 10872895 (L 0x357fda4bca793c78f953b7a3df9fb586f3fe9d4eee4db790cc12ae0745f2b212182e6680eb67fe32d47d) (nl 10872896 0x877d903f837ba85b9b25bd5b1fb4430e2b4455ef8b5a4a63fb452435d1c4ef1c9f0a3dd46577cd098d88 0x20e3dc49856dc307cb2ef2af9c8397786027ab041f600d23a6f73ba50ceec26501c49929f3f98c52da4cc)) (N 10914746 (nl 10914745 0x86bdb5e2fb048b780d11d7708e0182b1a5be5ddc7b1546262adb792004fbabf5c010bce998b50cdf6df3 0x86d0db1cd8840a86441fa0ffaa09f323e21dd65eaf1ee7e1fbb14ccbbb2d0724831ffcce2ca56639c064) (nl 11094198 0x2108c82eef2320d5259c50e10425853f6ce45b1f411139ce9564b6eb54e9914d7426a00723f6ac2a5b9f8 0x366e5c2a4539b497423d76fc919e45a8471b15a2ae59d1599f66762177b71eac369dd57c7240b393b2db3db))))) (N 11134706 (N 11115805 (N 11113099 (N 11094200 (L 0xd2696a06c1a73412734a5005a018a1d9171c0d438a30329bf9573d5ac38f157ea083232b39a82c7134d8) (nl 11113098 0xd27deb157e5ec91aa74d47dcf78d229030f394399658f52f5264a1fa48b719d8cb1cffe6a2cda4be9ff0 0x36754cdba81d211bc72b3ea55868722fa2294b08e1e9169dc05e2bfcb32944f1630e3f69603d4adf94c3b3b)) (N 11113100 (L 0xd2696a06c1f02e02f6ed2e646c8232281766f66f7cf3b0e26a54070af02c60a79dbe1232556ae3ba3dba) (nl 11115804 0xd5de605ec65d6480b141d62a6798e9f36108a6903b708383d714c3a5c56660446fcfadb5735cf9ac1df8 0x36754cdba81c693e0c2f817b0d654ba8f2ab5569011c5ad9b1ba7580d10d2ae9e15d9f6f483ca984e012b5b))) (N 11133259 (N 11115806 (L 0x8dd3827f496cb08ded4c12e165ed2ea169a528fb209f3f81cc851298e3a0ef6894ec253317f4cbdcb59a) (nl 11133258 0x8fa66d3882fdda7caa7409ba97099c88e5c964cd57b69e678d607882e7113ec306057db672614d8f700c 0x366f2d30149fb7e848588d250e24444bb5837d44cd505ca135bd27729f2f69581b308f7dfcfe8b59d67575b)) (N 11134704 (nl 11133260 0x10699f22a13d1034b53a79a7154fcbd3156085b09ed6b629786b033853a1dddedda1d7ee1117463652e6 0x2aa321ccfebe79671718b06608e5b2d7224db7c62a1688c7b2c43894a8f38ee233d34a127c80e7b58538) (nl 11134705 0x366e5c2a453a8bd06291d157c2ceb130a010218effe3ed3cff8eba3aeaedb1eb51d4e9e8ebbf4bf91e56d3b 0x845ad82d0ec4b2957ecd75a1d738dad31990e8a5ae6ca65a6e8a41ddaf1ae077ba26ce878cd7756d73c6)))) (N 11217144 (N 11136056 (N 11136054 (L 0x8615ac896aa80e4f56f6af7ffc4f484774fe4ee21766eda9cc2305c9986cef83cb13a5c871af120fac38) (nl 11136055 0x36754cdba81c693e0c2fa27d96df28773d6804722e7666ba3a0285cd2b3d3d96406dbbfb9d20e58ae012b5b 0x8498733acaaf3679c9230a54b38bd8779f8e1ab9087002e7d58af77ff2a1f89e9d58115d89e10085659a)) (N 11196805 (nl 11196804 0x8fa66cb406bb82394e0139b1898c0c0c7c688c18d803de885a2f6300b93c047bf29d983902db935d6c20 0x4294dc5d8578e655de22e353ed6348c8683fb4a356872931a6100b04b88d1e9256c95eef936686884ebd) (nl 11196806 0x8dca859e3d7a197e746d22eee07a37e2168ed2f5aef2104b7e6001d4e80be21b3f2add27162cc980401c 0x22050730a9134615677e18e7c41f7b8540809bb51393191fd8592113f1d0e7db7954559aaff8089595b0c))) (N 11218495 (N 11217145 (L 0x35847f6727dcc6884635e56498719d1f1bd392c254f680092351be0cd1a15395ae164f909c1e6c4297dd) (nl 11217146 0x840336375595688ce9dd368d553e2c42d0d016cf656a36c79edc6210fa1020eecad7c14c9372fbb146b0 0x2119e0a76ea550c8e447d9257c947c886e7976def33ee400a3a66fc291bc1a30164a082ed28903af796c4)) (N 11218497 (nl 11218496 0x8439f91f4f2b61ddd377d16af0806d5c57107340c877cd4aff9a6290ef15ba3b5b53d98d31b7fb175a28 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b) (nl 11415498 0x5dc54d48a07d70dfb7c13143243cfd980586fa7f128a99d44a57e672d2cf48d3a2e3995e9f06837f4f48b 0x36754cdba81d1cd52213f76976500729048ac55e7a88d9e646ab5bd1e8c9ba7bd6f70025122fc7de6b27b3b)))))))) (N 15083544 (N 12067644 (N 11763804 (N 11500556 (N 11435659 (N 11419555 (N 11415500 (L 0xd2872ccddb9395c39662fbaa8d4c8af497bfb3ab55e3ed473da9b3de2e3e3d64ebc6293fb5de7b40d93a) (nl 11419554 0xd43c54bffaa6ce351a6b7b23e7c68745c31c71935c1e3d8f2820c39df9b5682c2c968c7ec2361431cf42 0x36754cdba81c693e0c2f817b0d654ba8f2ab5569011c5ae650328920f59b6977b02df4d42e4c633fdd82b5b)) (N 11419556 (L 0x8f9350e52e7d9fcff047fa48b1b22e9122f4dca40a3af8f0226563018e85056425d949280bc86363511a) (nl 11435658 0x8fa66d38826b482523ce16a0c1484b7f8d5a625c9a865bd145c712a3a2bfa858ac107c1a67c968f44722 0x366f2d30149fb7e848587fd950146f69bfc1eb8d188c19b113e82c3232553f942b64658e08562b02e82575b))) (N 11438455 (N 11435660 (L 0x106b83458ae532eda37e1516374b95763147b73e30e04aa28c75772cc737a66de97135d174de345ee466) (nl 11438454 0x44e19e80d385dd2fe2f15f84d07f2add06af7c8c73067aad74d8048dbaaeb0f3b7f513cefba4a9a78c8a 0x366e5c2a453a8bd06291d157c2ceb130a010218effe3ed3cff8eba3aeaedb1eb5198be08033683f2a0c6d3b)) (N 11500554 (nl 11438456 0x845cbc4ffcb37a6624440b431a12009d1e31c8b508c377a4bd98f023426b2b6e18c58ca91a9e63960546 0x87d57aef4fb937f2e674cac0424922efb5f1b568bb2cc45f2f0c1bbe320533fccfc649dad37b2d23976a) (nl 11500555 0x4294dc5d8578e655de22e353ed6348c8684006d43a5906bce536ce3d80ad4397c0b0284bac7b5fd5d6bd 0x8f8a2dcb802eb67f3373ee160ad657c7324c195af9bb587d48912af59ac4e4cc21f92b8e3a662aafb19c)))) (N 11739506 (N 11739320 (N 11739318 (L 0x22050730a9134615677e18e80a4655d2d9147092bfa26b2f395caa44c304d6fb585be34ab611555235f0c) (nl 11739319 0x3674e458c068b7c2a65e049cdd9e293e81bf8438ee893898f55efc73f5a73b096b15169af937b922077187b 0x44e6988a4ad041dd7d9d7b1b754bbca26e1560b9f30a2cc020bd94415dba37208a3c4a8793a2798c8e72)) (N 11739504 (L 0x44e19e80d4e5741a57ddbfd7fc609961ad6bc6b801211fdc8524d1958f9f199015a7238347ed1066008a) (nl 11739505 0x36754cdba81c54c74273f28e5c63a520b031caca67936e0aa8b01eab706eeb851a18f1af913fe00c4d82b5b 0x87da74f8dd32150b83d8088c81fc0321679e4f3a40ee52fd80a7cbd4e5ac446b11603632da4954689952))) (N 11740856 (N 11740854 (L 0x87d57aef5850057557ffdef20fe58a7a509c133f1a9c122db4781bbdd9f303f5ffb6261321558509ab6a) (nl 11740855 0x36754cdba81c54c74273f28e5c63a520b031cb3d8ea87c28f315806d47bc4996984b7ffdc863ae6c48e575b 0x87da74f8dd32150b83d8088c81fc0321679e4f3a40ee52fd80a7cbd4e5ac446b11603632da4954689952)) (N 11743555 (nl 11743554 0x87d57aef5850057557ffdef20fe58a7a509c133f1a9c122db4781bbdd9f303f5ffb6261321558509ab6a 0x36754cdba81c693e0c2fa27d96df28773d6804722e7666ba3a0285cd2b3d3d96406dbbfb9d20e58ae012b5b) (nl 11743556 0x8817c39548130d3d0f673744d6accb1ed5de5a3b206a71d32df5e62708d309ba233505b3b7457096571a 0x8fa66cb406bb82394e0139b1898c0c0c7cb0d6c67d97be1848d8cc2e9f5d1a03e8ddad3a52db935d6c20))))) (N 12043165 (N 11824644 (N 11784054 (N 11763805 (L 0x4294dc5d8578e655de22e353ed6348c8684006d43a5906bce537102c17e43f35c79c345436aee6d24a1d) (nl 11763806 0x8fa7ca59f2e0fee0cc8e1565905509e8c37e09323df8d9c0040af79e5179914a60fd664bad7cfc6af5a8 0x21e75ab54645cfadb2142bcf3185b79cdde75674ab9be20e0ec86e85583162b53b23eba5e1087e7e84578)) (N 11784055 (L 0x4294dc5d8578e655de22e353ed6348c8684006d43a5906bce536ce1a697a0e612322a08ea6522688275d) (nl 11784056 0x8fa7ca59f2e0fee0cc8e1565905509e8c37e09323df8d9c0040af79e5179914a60fd73922e7b27c245a8 0x2203414fee0a4c594074d24cd3f52f48353b7a29fe0919dfacf4ecf7d121169a67dbc0550a7dc070bb6f8))) (N 12043062 (N 11824645 (L 0x35847f6727dcc6884635e56498719d1f1bd3e4f338c85d946278814599c1789b17fd18edb41e6c4297dd) (nl 11824646 0x87828691d21e517ea5be590fd9e92f58b8ef8c072d6f471d7fb4c1ea9e25451d9d26afa2c0d76bc23830 0x2119e0b1f25e780a7cce019ead3fc37b356da10c538dc09397ff30113d7f6fa2c3f822995a0330af796c4)) (N 12043064 (nl 12043063 0x3674fca1052ec2c924a6e4763a015a2bca432c82bf335160f63d064cbc0ea856112d76f563ccccea80e687b 0xf5437f89be7e254c0960a43bd2008149a2bfd9bc624e14e0727dee7dab7ab0dd77001e4ef70da14e3492) (nl 12043164 0xf53e857eb5fc920d77bc49383db00b191ef82551cc0dd4c851ba6cb4483b860889bee8f0e21eef8532aa 0x367530e27907391488bcb9416d98d524d1182d86f584239d4677ab4466c8fb8de4221133960413c352f7b5b)))) (N 12044516 (N 12043255 (N 12043166 (L 0x9348c651f1bfa42a0517035564a1f0885854d2e2deb7fffd7936a6f38677107b82f11af49427d0042272) (nl 12043254 0x9343cc46e93e10eb7372a851d0517a57d48d1e784877bfe55873252a2337e5a695afe5967f391e3b208a 0x366d894c00ac3233d973f25949039ea5cff64708f81b7059fd51eb4ec49a049e5c0e3f8205d533d5581bb5b)) (N 12044514 (nl 12043256 0x87da74fa60d198b3e9088921852f57f5da923979ebb25f579a5c42d8291f4ec3e4345bbe869dc3b89952 0x87d57aef5850057557642e1df0dee1c556ca850f55721f3f7998c10ec5e023eef6f3266071af11ef976a) (nl 12044515 0x367530e279066bd5944a6cfe42428b84045d9f175455cafeaa4eb7d44bd99fc300f48cc8413a78d20e5a75b 0x44e6988bbf7883b2df288ead41ec2b3fa2319e6906ed6909a1e551eeb6216ac420a15428e827cfba4e72))) (N 12045956 (N 12045954 (L 0x44e19e80b6f6f0744d8433a9ad9bb50f1e69e9fe70ad28f18121d02552e23fef33601ecad3391df14c8a) (nl 12045955 0x366a4534c314c4927f27a67bd3905907aa40c9f00e2a11c815a3386cb46b6823fcce3f8205d533d5563bd3b 0x87da74fa60d198b3e9088921852f57f5da923979ebb25f579a5c42d8291f4ec3e4345bbe869dc3b89952)) (N 12066205 (nl 12066204 0x87d57aef5850057557642e1df0dee1c556ca850f55721f3f7998c10ec5e023eef6f3266071af11ef976a 0x35a206b9af3cbccb9c5b78a247904b7c21425149e3937e1d209329b2dd441f787895856e3b39cad48a1d) (nl 12066206 0x860d4910fcfe7f0e099016d66cf397d1940ebbc790369aa4cf171ef6908d92ea2592143e0812cda05a88 0x20e7a7f75b6fae5d011b18276b8be4e9eb5ec2d8631f4b7845cceafc0b9aa1f752588308729677f6fe990)))))) (N 15005244 (N 12128396 (N 12086454 (N 12068995 (N 12067645 (L 0x86d04a50702a156573b6f413d2638884c2fb22a350cfca341b122eafc8c29006c66b2b01253c6c4297dd) (nl 12067646 0x877d90417998f0c63cefb0dd4173eaaf3f33a41b84b1f3e90f0d36b3275f203bbae48e61e19b4b723d88 0x20e21668ca1ff26cc621cfffb2afd1629c13b47b83f2e5df030168c052813001a491b58e527667a4fd834)) (N 12068997 (L 0x86e843abecfb83b7e67c66f8286686817cf1e2fc0d24871a33a1a965f10e96e4a1d0710c5401c01e90b5) (nl 12068998 0x5da966adf8b8f43429608ac581cd85ecae32db4946efee688f9a399514e9304c85ee77349f2001e70c28b 0x5e52c3f572a6248839e34b4c3ea020657965d2a101dcb97d3ba537937a269298add190a64a9fb61663ee3))) (N 12108144 (N 12086455 (L 0x35a206b9a25b1ea75bf63ace2555863f303caee10cb5003a2ad4a71a9b19d59e9b7bf51e179d0a8a675d) (nl 12086456 0x87c836e6fbcf09c27ff01f651941abe2a6057bb7ca1f56d06026e0b8d4dd36b1649a8e12737438ad87c8 0x20e791aba527cad03c45222ba0d7f990b3af1fa1631c0bbcc0feb597e995f1ce24961de35852f9e935b10)) (N 12108146 (nl 12108145 0x86d04a50702a156573b6f413d2638884c2fb22a350cfca341b122eafc8c29006c66b2af30c46d27af7dd 0x877d90417998f0c63cefb0dd4173eaaf3f7beec92a45d378fdb69fe10d8086e1ef6cc1d9c0d1df423d88) (nl 12128394 0x2119e39e19ed9a7fafd1bfcdbf553d55b24e95614e9b517c9aa5c9278906635c5a6fe23ae997fe280c9b4 0x86d04a5070447b010cf96bfa4a917ee0f9734695f38cc1e556e5d16adeb38d1c63fd18edb41e6c4297dd)))) (N 14732354 (N 12129748 (N 12128397 (L 0x2119e39e32167a949283b1cbd79188de3ec023a6f4414ec30bdea191f88e44838fed90da572ffaea51577) (nl 12129747 0x21153933da1902361abcaeac5e999ec134db6849f8399ea78c9cc234f8db31dc6a57b61bbb40d9381ea8b 0x5dc54d48a07d70dfb7c13143243cfd980586fa7f128a99d44a154558578f38548f8250870c53b46bdb68b)) (N 14732352 (nl 12129749 0x5e54126524e2b6c8c4683f66acf9408a9b740cf5620ba3f0512cbf6d1c6cce8dbd4226d0d691e987404e3 0x571c75e50cb0fae02f4819df27b3e155d2f265495a224d2fbfabc4b161296d28d63878a5dc929f3bb2743) (nl 14732353 0xeda11b050c5b13f05579948fff453db820a209ad5acb49ec76f35d1c330a6f50497b503e06d06bcd0ec5 0xeda0d65cea796aeba99b3889c4ce3ab30dd2c264098668da7d72773f00c2b28b9b366941fe2654f865a0))) (N 14733614 (N 14733612 (L 0xecda6a443df4ae7a5df57a208913cdeca806fb7881252bb8b9f3186096529764c861bf892e5cf158889e) (nl 14733613 0xf8aeea8d4924b8b72002ae7e014520c49471ac91f07458c054612176ee2fd2b10086021648e263010dd 0xf8aaa00b2b0a286c621cee1a59d4ed78f3ddc9a9425070f457f065dbd3f5d9d2ec50d6ef27af2084de2)) (N 14753857 (nl 14753856 0xf504a45e39efdc1988722446ae98caa328c93fe65c4330105115ad895e143c0f8b5aaba0059bc39c631e 0xf61ef10b9655cf1153bd6676066f0c17d6bd21437715c34e17830c64a08e4b14f62f849528eaf23010dd) (nl 14753858 0xf61eac6374742986459c2b1b41f82380cf4ee85868769764fdab66cdc4d6a557413edc0d0efd1a05d7e2 0xee7afbebb77c6fa2ea8ae27c407f6b151b8d1b6bd0a1c7efd089e0ab0e22dedd2ef95c5db460ab1e7f52))))) (N 15042865 (N 15017112 (N 15015852 (N 15005245 (L 0x8460c291b3e2425281fafc2082d88cbb37ab2cfc8f55af0a0c87a737e65fe67caed82cbe73c086245465) (nl 15005246 0x84616c710a5a650901ea3fd89d0b4c1e1b03d5599e4ea1a77327be8d13177e66baacbef949eda6671fc0 0x8601ba258ecb95df76af1423f59c2029fbd13bbc4dbe30deb8e806a3897cf30335acdcfb3940ff18e7f8)) (N 15015853 (L 0xed695dbcacdb2007c9100bfcc551586531197ac9adf411ea21b13f4c2832fbe5747929f68a0fb7a2edc5) (nl 15015854 0xeda2ba7fd41cfe058fa3f2ee06c426132c4eb2ad6b6f42da1784f35007ca9fb8ee6ace5ac9f8b113bf62 0xec68f2157bb08be9d0a95c91d4c1c916e3f3d23d642743d0b583e65a4ad97231ed1bcf706380f20e87d8))) (N 15037272 (N 15017113 (L 0x10f53cff3fb77f0a1dfb04d20d3584d488d29ef1a094345b84c845fec09150f7fd6d35684a760d97b0dd) (nl 15017114 0xf8c8e239c5435a0ac2a8945e7760a3a818991e47850b94bdac85956f0fbd41ee35de25a7b3eec51782c 0xee0afdb448d0eb977d968936e8b918b04c973d9c92cfdafca04c6804e3c293d4e28d0158d86e855b949a)) (N 15037274 (nl 15037273 0xf8aeea8d4924b8b72002ae7e014520c49495225a6b913726809e07da9ab678ef9e45c62de2833766045 0x1112bb1e37793dc611927611f38accd897b19f35b8ad91df873f2baf97612e3e0f6131ed63925490ec2c) (nl 15042864 0xf504a45e391400963e79379fedf0eda3c4b4830ce94f7986beccdb19ce57bdbfd101abfe04007cfe0674 0x930d8569eb616c40205661beffe2ba39a3e67539e33a929b2b1fdae4dccb2f84ea9762ba68db7f6a4145)))) (N 15061766 (N 15057517 (N 15042866 (L 0x78d28c53bb1dd2a883661b933155eeced0b57b8cf27d7b8e64bc5e2e977c15e8b525d8c32ed4e786f4a2) (nl 15057516 0x9309eb265e2b7c95abaeb29cc059dae28471f18a396b6c9d03fb9c576e17b4b4ca86e6c74b5b51b21c76 0xf61ef10b969a3962cf309619287b0cc422b4751d73eda39381271b33a9a369a29a1ce9c3f68a4d114ee5)) (N 15061764 (nl 15057518 0xf63c6f2a8e12b26c9d322e7799d080f386b63fc050cadb0d1be61ac8575b7f64351f9feb344411114962 0xf01d078a825764ccc41819ff9ef73a09b6b6181488646d32358b37e85b62a08dd2841f13398ad73f845e) (nl 15061765 0x1069e3ca4244c5c33936efaf0eac258ce27544457e13558b797fadbc55ff5c71fc0f0338297760ef2b45 0x106b8344fd37503056034081940e1d0f2f4b20dd0ed32693f6929b962b746b23e600d60d413a55057ecc))) (N 15063296 (N 15063294 (L 0x932649320c54b9c415e32eb344985fd8fed431f581ef2f3abf6df5c86d85cbf5b0f951cbf4b65154fc8a) (nl 15063295 0x845b1cd4bfd5533cf510d31a8de2f9cd2c86ac17847afb77e0415724af69c953c5c77919de5feb7d3e25 0x845cbc4f87e03742b2e9422697739fb284406843cb55e5c577113070b225895f8d38c8df06d4b35ed5ac)) (N 15064645 (nl 15064644 0x8615ec3bae9e345aeb359cce57d55fc855cdbe50ea9771c4627ead2232ea2ef470c2a3f731f7cdd26f6a 0x8407815060a3a5a302c1e80ad3e1d1ca9b9c64da09ecf6bed9541b663a61ebe6bda37617003278bd3e25) (nl 15064646 0x8424ff6f581c1b3333065fbdcf370a26f704b5b6a98d88f023f7a914a6e375bf8c7cf52252dd407b0180 0x9240fce417c56987a5afdd64bd087068c9ceb086510fcc8f18d32c0222a55d121ae96698c223de4c1f42))))))) (N 15975804 (N 15348144 (N 15320857 (N 15146994 (N 15144294 (N 15083545 (L 0x845b1cd4bfd5533cf510d31a8de2f9cd2c86ac178472361c507e7ffae12c4aad999afff6aaff6024ad1f) (nl 15083546 0x845cbc4f87e03742b2e9422697739fb284406843cb4d206c5418e5ddd4733d04e8dfaf8b9a26280785ac 0x8615ec3d311893543c3e92608bc54dab82593810aa13369e25dadb3b642ddc913c450b20cd0911036f6a)) (N 15144295 (L 0x844a86ba80979ccebd4deffdeb98db9354ab50efae797a140048167867e6e3369951fe489b8f875635c7) (nl 15144296 0x844da0e1ceb908a0f21ccdf3d3a9fd3aae8a66997d1bf9c0663f381f8a79f25c5e3a9ad5c1495ceaf97c 0x211f7536e672bed085f2c2494fa4745b679989e8ef69548c04a995f86b5a830cc4cf528f54d7089a6a7e0))) (N 15319512 (N 15146995 (L 0x850cb3a4b78951c0c38b5b6af9342433a7763aa919dd85d8aaae74ded86082d319f56c36e2a8fdeb7c73) (nl 15146997 0x86cbe4e8d34df6120488d17ece7f546bae94f7352929290fd18d70a12bec5f6034f2afab42522f804064 0x5dc54a51dd0c471409f6cdb5e77593e7c5e655067d2cf059b3b31f4bd530c1659fd9963e4ac175270c248)) (N 15319514 (nl 15319513 0x10f53cff1b5f03c088c9b627f640bd4b3c026cf108e5c483576b6abae18d9dd9520b1ddddeda636e149d 0xf62274a92362d4707c7c5139d8b2ad9cc9ed94ed87ed6631ee692f01b4953a2056f9006d36fe1c63b82c) (nl 15320856 0xff4d1580fb6ee75814f7fee133d068999ea59210ee106086de570a11ba6a12b8c850a93e3ef64e58c3a 0xf18c6a1bc24401653ee08bac104cb0d2f22b0b795f391b0b4939c1634de95b0b74dda102a9594cd120dd)))) (N 15341018 (N 15339673 (N 15320858 (L 0xf62274a948ccf8ffff7a5e7076c438b00ab76b8debf503136a178be74ee205a1ae212c2cd8124aa3b82c) (nl 15339672 0xee0afdb447ac014a00ecaf5d2ec78321af7536104f065ef178162a4461651a0f916a84e78640595b949a 0x112cfa477adef7a915333ebb30501eea325c7877676a6174c94925aa9c9a2e7fee913239bf265ecdb045)) (N 15341016 (nl 15339674 0xf49c47ae87628f3e4c654984dd3e3fdb6f5a9a44fd8d33010c3f4a57ba5cf075e0b66c747ed04a9ecc2c 0x10664986d1b1c7da4aacb03a5163878d70d8fed634126e8a97277b7cad4c7b30aaeec07b7c1e10fe0674) (nl 15341017 0xf5083ea1ba433fee057914dfb17f85966ebbefea61a844776540746574b214a00163ef25948625d77045 0xf63e534d77a8e5e4aa2f2e9a4d0729a52919f728e37aac7ac2573a820182c982f81de8baf38440e2cc2c))) (N 15345266 (N 15345264 (L 0xf504a45e391475595c4569e569614e839d0ff83e5e40d5b486bce704e9c41381e3591fdf9d0114134e74) (nl 15345265 0x1069e3ca2cdefcad9cfd2ba98aab9012d25c21e8d70a502336e57034bb42a59161e0b6acdce25198bb45 0x44e69889baa3d427add625ba29f9072ee0666d88bc766b690ad3b3cae569e9bdbcb2340ea8b82832fecc)) (N 15346795 (nl 15346794 0x10664986b522a0bd2733d5e178b377f5f34047ea292bd9745551726edd83764c16b4c32d71690c5e19f6 0x845b1cd4bf8c594c7162c26c8bb040b471e1ff5f5717b8ef4c59470fed8fdf9f74d72d56aaff6025ee25) (nl 15346796 0x87da74f85aeb3fe2cb87a714ab35a9646b55e5585d04836ba93fbbcef679ab89e0f0bba916dd167255ac 0x845782913256de651f8c4c5cd12b52781872f7c42967bfbc0f7d252b705d7991a3f6cfd7aab0a539dd56))))) (N 15427795 (N 15365694 (N 15365424 (N 15348145 (L 0x8407815060ec9f93866ff8b8d60cf7ff4fd382f9e57a388a46ce7da500512605990306331cabed65ee25) (nl 15348146 0x8786d97404e15120e026c21d25b9fce3686349c2bbec104b984dd2af8acdc3f8c2aad99edd7a5b8d958c 0x9084e5c74a6660f887a728f15471736f87e6a8efdc711ba3fa9f1c12b5fddcef7ab15bbf20f0395e9f42)) (N 15365425 (L 0x1069e3ca4244c5c33936efaf0eb379e56cc78e72b1015efd04c0afe038ef4291a0ab5629e59a0072c53f) (nl 15365426 0x44e69889bd225f202e0937acbdb9f38b3b4400ea8553a0993c2c9ea7f0eee5cfec9e1ce3423cc5d49ecc 0x932649320ed4d0e4d44ecd0063b66a1fdb88d55041e804d5ad518326e0bfef9335c02c36d04b8a69c48a))) (N 15385944 (N 15365695 (L 0x845b1cd4bfd5533cf510d31a8de2f9cd2c6948c8cf8281f3eb531713a31adfcdc387a743c03278bbfd1f) (nl 15365696 0x87da74f8685ed1e8112d5a27b238ac7d57ce3b33fb2891b54edb58b8b639888c1f99a0b480b214f505ac 0x8615ecc1b01f8c6e0d1a341051cf9eebc8367b06f4f1de8f00797f563330653fe7dcf843abe0e04c6f6a)) (N 15385946 (nl 15385945 0x845b1cd4bfd5533cf510d31a8de2f9cd2c6948c8cf827b1fc635d6b3a7cd950a1848060212e5ed64ad1f 0x87da74f8685ed1e8112d5a27b23c75ef5b050280240f2f661a30c86027dd2d3c2735ef34d1f814f505ac) (nl 15427794 0x8615ecc7ba56f5f72de8147ce4651980e2d7458d64dc61fdaa59b3adde08778f09e91edbfd1e237d6f6a 0x844a86ba804ea2de3993edea59e7cbe4443bc01c0a75354db575e22652f048d1ed78c7e91a455bfee5c7)))) (N 15954110 (N 15430495 (N 15427796 (L 0x87c836e4f5ff7f0c88ca4caa2afe3a9538f30a646976168abb84c09a2210aba651807d246e88bd838d88) (nl 15430494 0x20e791b5e06ae69d8f25c742007bf7022a8f6bdb0b0dac6b8255356b7fcc5e27c85603bab18e82ba067cc 0x850cb3a4b78951c0c38b5b6af9342433a7763aa919dd85d8aaae74ded86082d319f56c36e2a8fdeb7c73)) (N 15954108 (nl 15430497 0x86cbe4e8d34df6120488d17ef7e8e4af1d15237fe00d73058ba3f760e83232ea0ff64339bbb0806b4a64 0x5dc54a51dd0ccd79f1b61d36c186627ad620dc49c39f53531497ca74162078a62fd46cd6432911e6e4b94) (nl 15954109 0x366f2b52946f2f30b30f98c5a6f17ab0c52d3fecd085afb5d405ad9c195191a56e472992b5afa07d7868145 0x104fa4a156d965cc1f7eb459115af21f0c90d01d06b028027eae37e29803777e586e653d2d84e5079466))) (N 15973010 (N 15973008 (L 0x1048470be3da94e13823c7860002000c422a8207656f678a88a5703ad9815414552a46b342ad87420876) (nl 15973009 0x366f2b52946f309d94c22b43dd22a2fe3330804c84560070fc3467e795e9ff9516e00803ed074e81359b3c5 0x106b83457e1143a67eb1791ec16384ad7f599498a36b21f654d35dcd783d0359c952d4b656ceb31f19e6)) (N 15974455 (nl 15974454 0x44e19e7f2ce3f1d552bbdcddc76b83045e3130a8c4436a8ffa5a1ffc9759b7153400722454b03aa73c8a 0x36754afe27ec0da03b417b8c80030bd4e8b106090b5ea2c07f329f19df277b9be07b24589ee1d3117734145) (nl 15974456 0x845cbc4ffcb37a6625a1ebe7c17566d95dbbdcc46ec789e02be24132c3efb2bc303bac613838a9eeb546 0x87d57aedcc19b44a813a55c50663a1b832797bac1fc288e2a754e8f77897e111469a6405d70efe03476a)))))) (N 16296912 (N 16055455 (N 15994614 (N 15993252 (N 15975805 (L 0xf6bc07a645113eeddcf06a8ca363d369645b2e64206368840ad5c22bb6d2a6af084bfa528a6dcc9cb45) (nl 15975806 0x8f9350e52e7d9fcff047fa48b1b22e9122f4db2629e61f454d98950c381c16e436dff507bf7f09bc011a 0x8fa66d38826b482523ce16a0c1484b7f8d5a5d0ca3f6c4b3615df0280f9bb322b8c2cb8e59679ce3f722)) (N 15993253 (L 0x36752f04f8d7e118a4ca3896733f6efcf2cc8207ff395efbbe219232d17f4bdcec7e1f9e25d7df7edcbaac7) (nl 15993254 0xecdfa40306f6f6803f4fc5daa151ea7c62fc557adeb53634975cd92d7c946d39478264dabab1fa1ff8fc 0xf360f451b520440640ea7dcbc1c166c369c61f6224a05a21716f7a4f43be763262c0c7549e63b5b8d0ac))) (N 15994704 (N 15994615 (L 0x366f2b52947041fde0bfac4fe509a9b8142de73aab956c872c1753113842c0162d36d00508c43346f60e7c7) (nl 15994616 0x930f24e52728bc0dd9ff6df3a21d5cb5ddcd2633b8a80c7c9b8b77fb5bc510be4ed6b8a868d81d9b5466 0x44a6197d0b23512645ed192b5fea6a6eeea8148f2e58543216d4aa595c436684789584fde0466dbdd476)) (N 15994706 (nl 15994705 0x36754afe27ec0da03b417b8c80030bd4e8b106090b5ea2c0bf5b0aa1dd5cd86b049d38f20b4aa217798e7c7 0x845cbc4ffcb37a6624440b431a12009d1e7846c65a1ede0b16bb49ba8313d3530fb0c0a5b78b9dbeb546) (nl 16055454 0x87d57aef4fb937f2e674cac0424922efb5f1b53db5550c64c557526fee2a61e0617164fde0466dfc476a 0x845d1b27f5bc2e9d8bccc766ed687d688c1c86585c535cf510c1fb95dea9b935793255aff2497b9bd767)))) (N 16058247 (N 16056895 (N 16055456 (L 0x844da0e2438c4bc464c77c58a3698a6cbb24001852a71a58050effd55ffd730275a6953c4c9e31931f1c) (nl 16056894 0x211f752cab3d58dea6179d286936a965952db5bda4bf335f39af3e8e77fd6dda42e49a930428141538918 0x840485305de9588c3b6fd48ddbf70c952684bbf84543c27c0999e7e941d2893ff3e33e61ced1f72997c7)) (N 16058245 (nl 16056896 0x841bdc73ecd8ee2bbef27d3f403b5067f0fce313876dc23236949a4b8b425df341e2a06781669e36f97c 0x2119e0a7567c7322bd3ef333412e80e3d679e6e4b14066da39611b2784b1171ad616d60320138a7e796c4) (nl 16058246 0x83b35a41acfb3783d872ea2d38ca6016df2c9880c875e225666e3b8d22a01c2059ceea2dd242edb108f8 0x2108b59a69851c2e741be01fd55414f4fdb0f01100e17f09bdf72421307ef09c4d23916c24ea4158d2e3b))) (N 16276670 (N 16276668 (L 0x5dc54d48a07d70dfb7c131436c57e41342f36716c24148ea02d63eda2de9fd99c85ded41beaba5270c28b) (nl 16276669 0x366ef3603644bd5b1a07ce77cceeec5dc37c3530053b1331e106834f2a70ee5fb33fbb8004a4385d6d803c5 0x44e6988a3dfc5296542080d68fffd1571923bd609b381384fc6fa95c0fdfe36e6c2bd5f704a709bf3e72)) (N 16276855 (nl 16276854 0x44e19e7f357abf57c27c2f60e687e94611e624a8f755eb38464beb6ae6d92ddd6e73ee1f7b11f7f9b08a 0x36754afe27ec0da03b417b8c80030bd4e8b101a4f6376736359fbf32716abf2f806319659f001aedb167b45) (nl 16276856 0x87da74f8dd32150b8396189a3c33f533b8b714017a487e059de2e2fc3113d196dbffead79f715aa2e952 0x87d57aedd4b081ccf1f1bd96a7e3800488c1ff0b97cc11a9146057236f32cbf3532ccb0015dc48dd5b6a))))) (N 16340395 (N 16297104 (N 16297014 (N 16296913 (L 0x366d6b755167d42f6f30c7992e28b9e1c61a2ba28e48a447f1152303cf2e2e0de2052a33f144e4282f3bac7) (nl 16296914 0xf527a0e3f6cf177ec0aa1fbeb9b7082516bcb913d09f97f40ef21d232d8aacf107066320c55104ee1d88 0xf520c2b78fce843177cb52253f34aa704d61d9c7b569f094817a36c044ec2a540c749862bae65ee0a938)) (N 16297015 (L 0x366f2b5294704246daaff80269aac458334ba9f5867c494a849991a0f86bc05069cfa7b590b7efae56977c7) (nl 16297016 0x44e6988a3dfc529655eb1daafd43d68b476aff0c09605cc0b9bb153f8649384ea990418564568e52fe72 0x44e19e80b6f6f0744dc652041e7763065fc665caa42d6ff7cad89d1f3e4a8c7e91a6fa250b40c5a4108a))) (N 16338954 (N 16297105 (L 0x36754afe27ec0da03b417b8c80030bd4e8b1060940fe6cf7fe62c240288854ccdbe2738d0256f9f3b1737c7) (nl 16297106 0x87da74f8dd32150b83d8088c81fc032167e4cd4b9249b963d9ca256c2654ea4b2f0594a9aba09ad14952 0x87d57aef5850057557ffdef20fe58a7a5053c8666f307aa35c19e941aff71c519b212c34de20c5e25b6a)) (N 16338956 (nl 16338955 0x845d1b27f57334ad0812c5535c6bb76707e345bd7e3a51ca095c9ef461be08f821c182227c19b06998c7 0x87c836e576d97282b0ac32a86b3f7322c80eda370be0dc2e958f91f59a50410fd250135d7884ce80a1c8) (nl 16340394 0x20e791aba527cd3ef77cb90a0d0b3f54cfc759bfe192aa67a14fcd0c5d3c6fcd52362d3e308313cc95710 0x840485305de9588c3b6fd48ddbf70c952684bbf84543c27c0999e7e941d2893ff3e33e61ced1f72997c7)))) (N 16600766 (N 16341747 (N 16340396 (L 0x877d903ff6f8d7e7a458820438ffa0af37abebd4bd09d55ca0c14904709384d0c0e6e86b757b9b498d88) (nl 16341745 0x20e3d952c1fc896c5c7b3aa4fd31ed4d9f72d730b897ca98229424571405b94119cf561f2c8f1a3cae4b0 0x86e843aa6a6da9556ed6b4fd67d62b4495f81bd4c04fe54f7e74013be8277f54dff75ba312dda8f688f8)) (N 16600764 (nl 16341748 0x5dc54d536d2973f6f5da566033e1afaf2d42065942345e8d0696c297ab406c9369283791f6f341e6e4bd7 0x5e54126ff19473ead48d9b12d209cf427866555566d3e4c37e61ac3a30b3dc8c8765f828858836166215b) (nl 16600765 0x36752f04f8d6f63426a1d7db9dc90b908225d02bed0928ee73711c14302b2169dae4c139b66c2be54bfe7c7 0x44e6988bbf7883b2df288ead41ec2b3fa2319a6beadaf39c2894341a358b93f4aed71c1973890452fe72))) (N 16642616 (N 16642614 (L 0x44e19e80b6f6f0744d8433a9ad9bb50f1e69e9d36ad570f7176d06d70f076fd79e510f73ab9a5289fc8a) (nl 16642615 0x930f83bd214847a0b70664a5d0abdf6f5e4b252c621f6724ed4bdbe739db83316822c4d607e0a83198c7 0x44a2960a052f78db62839dbf99130f4de8bac791ea8d57b2c2357b70ca38fec85108a0b1d7389dc0a1c8)) (N 16642795 (nl 16642794 0x223b3b26e5ef702a3da763246aa6379c09a20214d908c2b036c7b77f2f53cbc154e3ad30cf2bd7e935b10 0x845d1b27f57334ad0812c5535c7790d409b04ee2a96bee971fbe200fed930cf62d78c2868beb69e997c7) (nl 16642796 0x87c836e6f9550e69076067c4e3dac578a127f85bfd49bf2cde5642b341392b6904619ac6d33fda4f8d88 0x20e791b5e06ae69d8eb5c49ac7378e0f0a5259d7a5ede49e2b2613241fd736bef9d05665ee50a7dc349b4))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_2 : WTree := N 24430657 (N 20247116 (N 19903046 (N 19874413 (N 19616664 (N 19578864 (N 19573272 (N 19570753 (L 0xeda31463e0cdafbcc59925b9c622bb5da1167adf3fc69d4871f18a74372be03eeb5d2184d4fa8af08045) (nl 19570754 0xeda2ba7fd41cfe058fa3f2ee0689834ed982a4c7d95b718ede0291db737af6670c046acf80f0741bd720 0xecdbe43b9191b716adc4957a9d53dceb3a0090f471184c5e162eff9e85e2a53749f7ef5c8472d235171e)) (N 19573273 (L 0xf8ce807a904e757e21fbc11a70f4290c3f27a495e50e5967d165cd1c94153cf7ea53f234b584553825d) (nl 19573274 0xf8c8e239c5435a0ac2a8945e7760a3a8187b1da217a1603cabe47c45e18eefd83fe3ac34b45112bbf62 0xf5061e558d88403d1e4b8c23e0a8eee1c454a220599c74361e77511cca08d197cbe178cc3447a478f19e))) (N 19613760 (N 19578865 (L 0x930f7ec8bfd4080c9075f2e8c6dbb42b2b256945f5e02711a3c280c3eb2e5689de0b171e3d059e8db2c5) (nl 19578866 0x930f24e4b32356555a80c01d07427c1c6391933a4225ec99644220d51b056608851d6ce476f987b909a0 0x930b651dad785cc7427489bea31a0b76f1a99e2d40d88144ae5ef56b4f5db45abffdbb4ffc2ed78e4690)) (N 19613761 (L 0xf63cc90e9ac35d3097ad1fec6d69840e63eafdac7b535ff00fa209e2174dfa2dace0dd1415b51153825d) (nl 19613762 0xf63c6f2a8e12b26c9d322e7799d080f386b63fc050cadb0d1be61ac8575b5f0bebfbe553efe939294962 0xf01d078a825764ccc6c3e37ed5262db25cfc791d3b7d7f5bea35785ef0851d39dc28d0c96dffa217d45e)))) (N 19700544 (N 19619544 (N 19616665 (L 0x106bdd2916bbf12eb19161e3b5e775b3b0240702a4e06d5d0e271e7ffdd5d7c7029099a7fda180129cc5) (nl 19616666 0x106b83450a0b3f777b9c2f17f64e3d5d6db93e9f1ab902034b8a588f9bc0ea6a211b348829af692a3ea2 0x934421350a58503fc705a43f14d4d7e5b3d6d4bd9417f2413a21f07071e35ab65ce5105d5b4c1daf208a)) (N 19619545 (L 0x845d16339490e8f9e8de74f2570cd7c14bd43e4f7f102040235c1cf63d60fc9e63e52c0141200aa0afa5) (nl 19619546 0x845cbc4f87e03742b2e9422697739fb284406843cb55e5c577113070b225895f8d38c8df06d4b339c182 0x87d5cfdd7e7e28d5d9d748bcf0c8b662b8a1193a83857da329baa9d89ac4fb52a0319a1f1d4bf4aabf6a))) (N 19865244 (N 19700545 (L 0x844f7c865a6fee8cedc50a6c23dc83732b59359efa4b59904666b573242ebfc5902b094e054da941a747) (nl 19700546 0x844da0e1ceb908a0f21ccdf3d3a9fd3aae8ab8d932375d0a4d48fbd7d261fdff35bef1c40d3f2520f97c 0x211f7536e672bed085f2c2494fc01029ee76b80b6b84d3a381de18b5ab117c6c229072f3487082fa6a7e0)) (N 19865246 (nl 19865245 0x84611342302822f79db649b6bc5a2455a64904807253371d35fc35a3ff4cd90fd7ca1bf7c08aa547c5e5 0x87e0f8401457eea0b0d139fb1b10423edb0ae13f6afaefd41c2be6906289f24afe7c0e681491f757186c) (nl 19874412 0x87c19dc75eab8a5a655cbf0129f2a461fdf682cf46bfcbe8b81e44a5d8fc13a1c8a6a09824ed8084e7f8 0x112ef3a64f5193758552cfe4f74918dbb99b6c837a0f2c1084044168aba03dec6b6879d3d5f07df121c5))))) (N 19882795 (N 19877017 (N 19875673 (N 19874414 (L 0xf2de5d6b8bf53316301a0f25f928dadd095e635ddc646b5768269299f48570707b8d301ba74a1b22abcc) (nl 19875672 0x1067c37e2505874ad7dcc39a3c993f01885efc22b0bc39f900cfd910a8c6ad4ae4e121cd3233f1da94f4 0x112ef3a64f5193758552cfe4f74cc307fec6fb655a3e40c37ceb63b5149d10410155e5615e7c7caad25d)) (N 19875674 (L 0xf62274a92362d4707c7c5139d8b2ad9cc9ce5ac621e070039a842194fb55e5b50da50d97a93100a24f62) (nl 19877016 0x1067c37e25930066896cc7f0250f919fc210c11680d2e2424922650d20bff16a3c50c2e200d8fed2a4f6 0xf50a38008eb5dbba7598a609787a761ae9472e9842dc92603eb84f57cca4c27ff1df493c5003143eea45))) (N 19881265 (N 19877018 (L 0xf62274a948ccf8ffff7a5e70763acb33e8a02bee387875c0e5168d67edd42b7ef89e8303ef69ac3c8f62) (nl 19881264 0xf5061e558cac9f1b623ce369411ab204f1e1a962350d4fd947bd38d6dea92ecfdc8825705a02feafd414 0x106bdd290151987a0d1cbcd351a680974d23f3d0764e743223a14279bd8bcc9d07fbe73368975c7b9345)) (N 19881266 (L 0x932ce7abb71c3b73a2a4b0dbc1d8e98bff166e51e7a5f9407d094973b99169a8e47aadc62fbbdd5e03ac) (nl 19882794 0x1067c37e046f80eebdfa791129f249d7a17d88e3207865a06c9fcd653e5f461dbd44692263816d68ccf6 0x845d163393fef518e182539652ab0fbc1bb753da964dec47b3c22a2813f7d32134991e5a7f297f495fa5)))) (N 19897261 (N 19884145 (N 19882796 (L 0x861c8ab56c5f32a3ade1158de1afd1bcc29f1ad95aab39ed7426a77627a19095f517c959a6dadc7c458c) (nl 19884144 0x8458fc8885ef0827282ec2c078ec8db4bd520588986d56cdef8d001faa7a3276b983b3e46d5c86166bd6 0x842559536515c3614eec828c1afb2e87022a4c55d219b62119983d88a5d8d7be099b5736f0d60c895fa5)) (N 19884146 (L 0x8786d97404e15120e026c21d25b6142ba7222a25dc1996bd3c11c3782bece4a59eb500a739fb0636458c) (nl 19897260 0x90889d1061d417bb7dbfc4b9a481b9d6ca497a3317c46fe6b410d0c6862beb2fca3e3fcbe39c1a3b2dc2 0xf34c4dbd926d42858e9e50c1a5a35f505a6206de65413ab31996fbccff8937e43ad964e1f6236bf4925d))) (N 19900165 (N 19897262 (L 0xf63e534d77a8e5e4aa2f2e9a4d599e893daf5641b8ad1a5a8eb0b83075f51eaa8e68babf180c6c381982) (nl 19900164 0xefcae15617d53ef0b2ed49a7cc248863687273e940f2e7102b3d40eb7fbc28a517069eea6394787f061a 0x104ffe84d18d0ee6bead177ed55c22571e04fa149f3693972b7e91e65f2aa62c88535b61d61b2d162cc5)) (N 19903044 (nl 19900166 0x9348c64fe6c5674cbfb30feefe6dabaf61f235388c41f830b4128f2e05afc84b39498128778aa3af0ea2 0x1012a95af707dc5bf04d81d4085f1f0e4ee035904a243ed5156558238ee18433a9ae4c8cdd8dba113e76) (nl 19903045 0x6a207da29bf9716c0a67af0c7cbcad586644dbbe1a15a644b37ad84aa26c1e82a9c45e09524d8de95fa5 0x87da74f85aeb3fe2cb87a714ab35a9646b55e5585d04836ba93fbbcef679ab89e0f0bba916dd164d4182)))))) (N 19984044 (N 19924646 (N 19920596 (N 19920326 (N 19920324 (L 0x35a1b49f41f4f98cc189354c925026077056c2df5549fe3ad944a0a5ed94f3c4e67076aaee06a0badd56) (nl 19920325 0x106bdd2916bbf12eb19161e3b5eeca0c3a598c88c2b882eff8439180ea53558643d4eb5b5a88f3a9ecc5 0x9348c64ffc3d6ede7cd85820037b737c44023cd13058a54f8982b78550476e5c33414f50b035991b4ea2)) (N 19920594 (L 0x9344213512fdf4b29cca8a3442cc4ee3111999b7f1cd01c11e606ebdab3836bc1aa4f6fe1ec1e38fe88a) (nl 19920595 0x845d16339490e8f9e8de74f2570b02ab293d4456e10f645d861d27f6450d4232ac8af209945c97df6e9f 0x87da74f8685ed1e8112d5a27b238ac7d57cda1aa89c1333c0b0837bba8daae32211d22e1a0a3660ff182))) (N 19921946 (N 19921944 (L 0x87d5d0637fff80e8fbb0adafb4fd962e744774847b1b034cdc674467f8564810d937fbf3ab6f9124bf6a) (nl 19921945 0x845d16339490e8f9e8de74f2570cd7c14bb6db00ca1870a61c726bc5058621a7ba1bfaea167baa26afa5 0x87da74f8685ed1e8112d5a27b238ac7d57ce3b33fb295b9f3cdfe7988aad97c7c07cded6f21c14cff182)) (N 19924644 (L 0x87d5d0637fff80e8fbbbdffeeac2f5862b51d9c1632408f21e3e0eb626c36a78d81b7b9e37350724bf6a) (nl 19924645 0x8425595364ccc970cb3e71de18d027980bfd8686ad7850333d04816e26c0d2dbb77ac720d45c97e0afa5 0x8786d974049857305c78b16f238743caadbe9d0a8e91931e942899e7ae648e7d1dd090aa9c836636458c)))) (N 19943546 (N 19940846 (N 19940844 (L 0x928b9f4a6898b28db386bc8bf993bca51997d972870faa709444f41f16986883c0bd3170f68ab1246f42) (nl 19940845 0x845d16339490e8f9e8de74f2570b02ab293d4456e10f5d8960ffe79649bff76f014b50c7e7100c881e9f 0x87da74f8685ed1e8112d5a27b23aa0d9386e08878617320ae7976c385e79a49897b628e43e1b060ff182)) (N 19943544 (L 0x87d5d0698a36ea721c7e8e1c479310c38ee83ee7b1a55883c5c6caa700e56a30e505ac77f256d8d4bf6a) (nl 19943545 0x845d16339490e8f9e8de74f2570cd7c14bd43e4f7f0824ce819dd4ac43978d33d89bf1007f297f481e9f 0x87da74f8685ed1e8112d5a27b23c75ef5ae79f316f203e537decb0071ef263c010e9d96806dadc55f182))) (N 19963796 (N 19963794 (L 0x87d5d0698a36ea721c89c06b7d58701b45f2a42499ae5e29079d94f52f5291fb274e0f5062fd3c5abf6a) (nl 19963795 0x844f7c8659ddfaabe651064501699149785bdf663ddb2379faa1d472715487fdf649c7fcee6f7b225747 0x860d490f0c902dcea9e8dfd6f0590914e4b1a2fd666c8bb7ed127c1011a9089ac85d243499805a623d88)) (N 19966495 (nl 19966494 0x20e7a80196f778e620ea534fb377dbdebf2aafd1b184f43d1b17c03ae99c4fc29022b2a5ddebc2e5cf64c 0x86cc974687b292e1134920808e86e9f94e6c1671401311158e4fdcc2b083764a719f86250f691d0eedf3) (nl 19966497 0x86cbe4e8d34df6120488d17ef7e6f0533c750ee298d2ca19e5ed2ff75d52b6ebdf45d67172496403c064 0x5da963b73547c7f9c05e9059d8d2d2ce2634cf9f56edb6ccb46410c3351090d8bd838c78eb55d1e70c248))))) (N 20225509 (N 20027244 (N 20006994 (N 19984045 (L 0x6a15e06266f533004a6c20d8a1627c2b99858bbcba0bb495cbfcbf69dfed5c377cbaa7fcee6f7b225747) (nl 19984046 0x87c836e4f5ff7f0c88ca4caa2afe3a9538d6461a2255d309b131b2f9a18355ccbece117b1a7e85b98d88 0x20e791b5e06ae69d8f25c742007bf7022a8f6bdb0b0dac6b8255335aca9416dc4bb2dafa2527fd1a067cc)) (N 20006995 (L 0x86cc974687b292e1134920808e88de552f0c7d4e3c691d4b1b106a15f67e30b19a191f1e45691d0eedf3) (nl 20006997 0x86cbe4e8d34df6120488d17ef7e8e4af1d1575bf9528d64f72adbd4aa34d715307bf6e88421e1cdc5864 0x5dc54a51dd0c44a54ebf36d77b424e23a9ce1afc77701b4dcf8ad15529bccfcb38f65f37c7c175270c248))) (N 20206608 (N 20027245 (L 0x84408f82a32823cdb46e819cab544dfe1e3bb43b1492d033c40ff7acada4208ad994191e45691d0eedf3) (nl 20027247 0x87b949e147dfc5da35f75d2eefaf3438851d57a74fddf23bdf11f525eb9bafea07cd4e6aa8496403c064 0x5dc54a51dd0c44a54ebf36d77b424a797d88eed5228862386edf1c8677b698e0c71765cb5889846bdb648)) (N 20206610 (nl 20206609 0x366f2b52946f73e929c965d0bd5dcc034dcc076a6b990d24a1f796203ca898d26634205280d655c419af2c5 0x1031e1da41cacb29426f70c993c173ea457cf8c93e0a6652a8704a6869639d80754328f0b46a33de7af8) (nl 20225508 0x1048470be825a4101cca41eda01900e53db6f90bee539617764b8919f5ca6a73e54b76ad28468256f810 0x366f2b52946f75560b7bf843022968f8d5a23b00e58e99f6018b98a5049f318894eede2514b65437d0e0345)))) (N 20228305 (N 20226955 (N 20225510 (L 0x10699f22a13d1034b81f7c09bdc434b22c5a9a7f24606f5dde6da1677a15688383d3fb8111665b9422e6) (nl 20226954 0x2aa321cb581c8e0c8704c4aca12229059e9752aa80867213d1bed4c24b433c8856811b6b67abff67c618 0x36754afe27ec123505978c8efc19e8bbf3e49bb94cac3ed916674ecd0a89bd5f388df168a01f15b3696b2c5)) (N 20226956 (L 0x845ad82d0ec4b2957f77723cc95b4538ba6bb8c263e80878e5be50844190e23b2bbf084f2d4c8acb43c6) (nl 20228304 0x8615ac87e7088aa6f1bc3a84c069c70ff13dcaa2dc421e5f9c37ea2e09ad715067ea339ff8fb42858618 0xf6c112ae096f493f996510460d7bdf0f6257851bc913533a9fb18e3167181aa7641b0aefcd0fbed3cc5))) (N 20245753 (N 20228306 (L 0x8dd3827f496cb08ded4c12e165ed2ea169a52cf83cb1b4ef45d6306d643677231b7c10f51b32ea988f9a) (nl 20245752 0x8fa66d3882fdda7caa7409ba97099c88e5c96a6f73b9e098f099200031216d8e3c75a6f101b3ac40700c 0x36752f04f8d7e11dd0180eb7e476273d3ed433df818cec35a281ffac8bcab974396e13f699d498b8087a1c7)) (N 20247114 (nl 20245754 0xecddbfe01d53636659470b765f773abd90126b9a23ec2e77a9378349d405bc807fa5c031c77b7be97a66 0xf360f451b52009a4b3b458f19cf29806838f04c27149cb89f360a7e0503d29ab3269e01d6b3653e58538) (nl 20247115 0x366f2b52947042030c0d8271564061d8f7066255b8cff3850dc97c3f8370edbedc2220e2520fb3c8e845947 0x930d40c23d85782f339add57f028c8bc17c4643f82a911a71b21379b941c959a62076818a08bfe77e2e6))))))) (N 20853265 (N 20611704 (N 20310747 (N 20307956 (N 20247206 (N 20247204 (L 0x44a6197d0bb5e37dcc930c4535abbb78471716ffeb858a0dadb40ace1bb8ae3e263868ee92047e3fac38) (nl 20247205 0x36754afe27ec123505978c8efc19e8bbf3e49bb94cac3ed9568fba5508bf1a2e5cb006020c87e4b96bc5947 0x845ad82d0ec4b2957ecd75a1d738dad319d766b6ffc80cc0c7ac9b74efc3885cb1120fc9ef3f7e9b43c6)) (N 20307954 (L 0x8615ac896aa80e4f56f6af7ffc4f484774fe493ffb63ab7868ea5e4c4e5c6f946059833e93787e3fac38) (nl 20307955 0x845d6bd8724b5be808a42bfae525a6eb6ba8afbf0226c6b9c4722011453ec869d408b8a24e739abf48e7 0x8448e68af7289e25c5075bd8d61e7cc9504f1d23dafed934b33f18bae618fb6b9e16c4437e52126fad9c))) (N 20309396 (N 20309394 (L 0x210378464cec49ea85e7deb1f47a59fcb528ea9034146b6ea0fab88df89fb81ce3a89c2d3eec472918518) (nl 20309395 0x84225d33625bc8ff6507aae8b7c66a82cd978dccb82b3563d1da2924e8ae88c3d2d375188afc164d0947 0x83fe3fe575db21d82611a0d2cf81ff95affe29233553c2f443bce232efd7bbba8cc98f8bb91a7f1387fc)) (N 20310745 (L 0x2119e0a7567c7322bd3ef333412e8179f20a17038d25b3d9ddd6794eee86db29a5f351f15cc7f57e796c4) (nl 20310746 0x8368f34fed99eb0fb21dd700b66aec482adee144cf3e3efcbf74685abae1fa75eb9ed8506f83d1175a28 0x2108b59a69851c2e741be01fd55414f4fdb0f01100e17f09bdf72421307ef09c4d23916c24ea4158d2e3b)))) (N 20530706 (N 20527910 (N 20527908 (L 0x5dc54d48a07d70dfb7c13143243d014231cc26a6677252e9ab039b3d681d7f825a94697f64041fded5c8b) (nl 20527909 0x366f2b52946f75560b7bf84302296950c9c8b74fc42c393d1ffc6a290e707998431b63843275291caa42545 0x106b83458ae532eda663d68f38ab04b0767384b3060ddcfd5c4fdddd8b51e8d301feb741acd43cd79466)) (N 20530704 (L 0x44e19e7f2ce3f1d554d54bb7dc6d6376aeebfad0736f6642e082179c22a9a6edc0a1105880a6a4878c8a) (nl 20530705 0x36754afe27ec123505978c8efc19e8bbf3e49bb94cac3ed916674ecd0a89bd5f3851c587b7964dacebdb2c5 0x845cbc4ffcb37a6625a1ebe7c17566d95dbbdcc46ec789e02be24132c3f003d5f4bbb3a6c8ba6c0eb546))) (N 20548154 (N 20548152 (L 0x87d57aedcc19b44a813a55c50663a1b8323131298006614d22604917d6519d49484a0222f963b543976a) (nl 20548153 0x3674c85a864d719dd75951435235ffacc0c9fe7853cb555e646c881faeec71b6a4072b1b25facf3b0ee1c47 0xecdfa40306f6f6803f4fc5daa151ea7c63191f40223f23dae87b37c0104d8febc6bde2d82acd0fc6ebe6)) (N 20550865 (nl 20550864 0xf1bee8b2e96973591cddfdeb1d207822e013a6a51ffd62fbf9daebe2c1171e1a2de61c38896e1686bbf6 0x366f2b52947042030c0d8271564061d8f7066255b8cff391ac418fdfa7ff2c4caaecfe23436882632835947) (nl 20550866 0x930f24e52728bc0dd9ff6df3a21d5cb5ddcd2633b8a80c7c9b8b77fb5bc510ba3d314e112ddd92555466 0x44a6197d0b23512645ed192b5fea6a6eeea8148f2e58543216d4aa595c43668478959244614499152476))))) (N 20835804 (N 20831754 (N 20831568 (N 20611705 (L 0x6a1f2a992efb0decf984ce8866e68152f838f8a91c87e381479a062b7661602b50beade0ce8676d4d0e7) (nl 20611706 0x844da0e2438c4bc464c77c58a3698a6cbb2405934f0e6970532ceb9f36fbeb3b9e2d42de443f4ac24b1c 0x211f752cab3d58dea6179d28af5d83bfbbda81cef9d3d2c8a90dfb9da136db43c80225f623dc7f1538918)) (N 20831569 (L 0x3674c85a864bb9c35eaf1aa7a40788f89a98a3c98252b1ee017a0b40ec363d9d9b14cc909c3edaff43742c5) (nl 20831570 0x44e6988a4ad041dd79ba3b7ac0b73e9a0df340e5959815587bdcb1f9434015cca3127c173d8deb368e72 0x44e19e7f424eae9ee815e0772c66c96addfe281d9ce0eb88e2bdd19a44a409758705b8041df1d8a6008a))) (N 20833104 (N 20831755 (L 0x36754afe27ec123505978c8efc19e8bbf3e49755378503423c8f409e57d36ab0948c42b2d69abd8fa39ecc5) (nl 20831756 0x87da74f8dd32150b8267ca3f9062e6f36ad978787bee0850da66b3591573c6e62bef201a855b545a3952 0x87d57aedd4b081ccf0c36f3bfc1271c43ae45fb08336de814147d2fa16d7ba8f0fe25c0765bf41c9ab6a)) (N 20833105 (L 0x36754afe27ec123505978c8efc19e8bbf3e497553785035127e16792f9bbcd1f4531b52a260bdb8fa1beea5) (nl 20833106 0x87da74f8dd32150b8396189a3c33f533b87099ed44ff8d0cbe11a7397101519f9527001a855b545a3952 0x87d57aedd4b081ccf1f1bd96a7e38004887b81254c48633d24f2c6da72654548791a3c0765bf41c9ab6a)))) (N 20851914 (N 20851812 (N 20835805 (L 0x90e3c475dd8e66a5724cc3bf3a5e766d94c6a18226bda8857847715e438aa834c5d11750e8b2d71b8cc5) (nl 20835806 0x8fb113ac325f6797cf9fd0e454f08a7dbbe45d1f2b4dc67dbf520a6211b413f61aaacb0e29ce1236d11a 0x8fa66d386cf1b46b287042153092cc60ddc90646ed900831d62d2e2a6088287afc0a2283152900714722)) (N 20851813 (L 0x3674c85a864d879104b06429312d531e1297b5d8fa87ec938747afaf7f88f0b7f950fb4e5af706ca2172c47) (nl 20851814 0xf5437f884bf9360289dcf13ef54ff2164f464add16c00368168678ac83a539535fa970ea47b90e0e3492 0xf53e857eb5fc920d7b9fb7411dbb1bd65d016318c792f0eddb8d62ee8e7d920f02e947fe2a967d47a6aa))) (N 20852004 (N 20851915 (L 0x366f2b5294704294ffee51d1eb8f807f33ba7fc22f60947ab9218b63524a464e8dbd31833885325048ce947) (nl 20851916 0x9348c6507043730d7d07e0adcbcaaa144b2558f7c64eedddee087bf932c1f0710817c03ec29fe8442272 0x9343cc46e93e10eb74e31506ecfe368f6380bbb945098ba785d4e6046a2dbcef5d2eae37383ef145348a)) (N 20852006 (nl 20852005 0x36754afe27ec123505978c8efc19e8bbf3e49bb9824c0910959771f353ea969033f5409d03943c95a3aa947 0x87da74f8dd32150b83d8088c81fc032167e4d148ae5c2ed1531b4340a6ea71fcc2056c975de9f4789952) (nl 20853264 0x87d57aef5850057557ffdef20fe58a7a5053c8666f307aa35c19e941aff71c519b21397b5f1ef139ab6a 0x366f2b52946f75560b7bf84302295c7d2ed69b2016a91cb4762724baff021875107ebe291006aaff08ce947)))))) (N 20938497 (N 20877747 (N 20874955 (N 20854705 (N 20853266 (L 0x44e6988a3dfc529655eb1daafd43d68b476b03092572d22e330c331406dec0003c901973169fe7fa4e72) (nl 20854704 0x44e19e80b6f6f0744dc652041e7763065fc665caa42d6ff7cad89d1f3e4a8c7e91a7076b8c3ef0fb608a 0x36754afe27ec123505978c8efc19e8bbf3e49bb9824c0910959771f353ea969033f5409d03943c95a3aa947)) (N 20854706 (L 0x87da74f8dd32150b83d8088c81fc032167e4d148ae5c2ed1531b4340a6ea71fcc2056c975de9f4789952) (nl 20874954 0x87d57aef5850057557ffdef20fe58a7a5053c8666f307aa35c19e941aff71c519b213918b067bcc44b6a 0x845d6bd871b96807013027d3c32c1ae8633633f5711279bd5be2310fcb68ff6948eaf20c92e3cf8d0a47))) (N 20876395 (N 20874956 (L 0x860d490f795efb65a3c413d576083f25c50573469eecea4286e32f1e63f23c3c690557ff0b4fe3697488) (nl 20876394 0x20e7a7f75b6fb0cbbc52af05d7bf2aae0777020ff1d9df7a7145abc754c0a0bdb02adb53406691da5e590 0x84225d33625bc8ff6507aae8b7c66a82cd97dffd9bfd12ef1100ec5db0ceadc93cba3e75a2fc164d0947)) (N 20876396 (L 0x877d903ff6f8d7e7a458820438ffa0af37abebd4bd09d55ca0c14904709384d0c0e6db24f47d6ff23d88) (nl 20877745 0x20e2137206aecb0fd38f0365348914f0c03f05fee697ee9eb89b1ebab5d58240f2b398a1ad6c57ee65330 0x86e843aa6a6da9556ed6b4fd67d62b4495f34af76703ea26cb2e90e82e45596b0f7828a99b86e49e88f8)))) (N 20916895 (N 20895205 (N 20877748 (L 0x5da966b8c564e50ceb58c45e65f1ac47ec400c43a509fe51d03f5a91683eec6fdbc717349f2001e70c28b) (nl 20895204 0x5e52c4003f57cf6bcde7bb74383023616caa4357b9f4ceeb92ad5dddf682c941f02a70a64a9fb61663ee3 0x845d6bd864d7c9e2c0cae9ffa0fa7f1a1f2073b87907551569ea656a5bae42e2d59209b75043ef675b67)) (N 20895206 (L 0x87c836e576d97282b0ac32a86b3f7322c80d1315b40fb21d4e266e28cbd5fa834371b1d376b14e76a1c8) (nl 20916894 0x20e791aba527cd3ef77cb90a0d0b3f54cfc759bfe192aa67a14fcafb4a70f54943eee068feb9ad2c95710 0x84225d33625bc8ff6507aae8b7c66a82cd97dffd9bfd12ef1100ec5db0ceadc93cba3e75a2fc164d0947))) (N 20937145 (N 20916896 (L 0x877d903ff6f8d7e7a458820438ffa0af37abebd4bd09d55ca0c14904709384d0c0e6db24f47d6ff23d88) (nl 20937144 0x2119e0a7567c7322bd3ef333412e8179e638d27e2e30e5ae390400985dd3092dd0f2a7b8ea6f024f096c4 0x84225d9b810198bb38902f0b6b3bf02ddb8bc54443f628206e3f2d79d615f2405bf798996fa707e31513)) (N 20938495 (nl 20937146 0x926a7e691203ea73a27cfa40cc3c4d11a5528614f5e62a8ec011d988dd1f4424a412c5a2c0d76bc23830 0x2119e0a76ea54e5a291042475687f1d6997fb94433a327ffd78b1390abe36296ecae020c728903af796c4) (nl 20938496 0x87b94979d04911ac01e9ac5ac4a78831c76f69056872493d99736740783145079029bb061d3b689e88f8 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b))))) (N 21198864 (N 21158366 (N 21155666 (N 21155664 (L 0x5dc54d536d2973f6f5da566033e1afaf2d4206f2cba5c6b569c89a4788223f7e575870870c53b46bdb68b) (nl 21155665 0x36752f04f8d6f6824be031ab1fadc7b78294a5f895ed741ea7f915d68a09a767fed24b075e396e873e35947 0x9348c651f1bfa42a0517035564a1f0885854cee5c2a58a8fffe5891f05e139ac1126f02ba0872ff42272)) (N 21158364 (L 0x9343cc46e93e10eb7372a851d0517a57d48d1e4d42a007eaeebe5bdbdf5d158f00a0e385d8987e2b208a) (nl 21158365 0x36752f04f8d6f5f057ff624a8a5ea91145e0888c54fc9d6cda20d1f12aea09c7f3837e23436882632835947 0x44aedbcdd1742cba4b5b0ee110577beb3c05f2ae538ae598eaa2b55953479b18126e711d64fb2faa2466))) (N 21178616 (N 21178614 (L 0x44a6197cf5a9bd6c4a8f449fcf6faf798f1b31a3d49e51bde37f7d5636abd3c489d13479fe047de12476) (nl 21178615 0x930fd46d9d8e7afab023c7263789b398a10e20c4edc7a6fed7e5beb8f197115460f3c4e9dc0ac7550a47 0x44a2960a052f78db62839dbf98d82dfe19bb3b16efdf7dbe758d62dd3abe0572c1929fba1bc474bf7488)) (N 21178795 (nl 21178794 0x223b51729c7c0272cf6bef321da3f3a68de0f7cfc209d7e228155399cd440c7b8f0cf745ab8c95f6fe990 0x845d6bd871b96807013027d3c35564fd4c734a7b35142e710a5802e1a54e9b192649c29a6015890d0947) (nl 21178796 0x860d491103041f06e819bd1d86c9b336f03f9a6626900736b412ec76df6339d1fc618d805241aef83d88 0x20e7a80196f778e6206f1e59446feac1d78bbbba426b2d64b8d4f1a2c30cdce8aa346641baade807fd834)))) (N 21220644 (N 21219294 (N 21198865 (L 0x930fd46d90acdcd66fbe8952151dd2d7444a65ebd2f7365a71c17dd0eb997faa86f1bc0eff8ae72f5b67) (nl 21198866 0x44a2960a052f78db62839dbf99130f4de89b55d8217fad8ba5b5c23828750401c068398e8725dfcca1c8 0x223b3b26e5ef702a3da763246aa80ec9f945b8f22bd68630decd5695888f560b4160ae216f2bd7e935b10)) (N 21219295 (L 0x845d6bd8724b5be808a42bfae5c85726ff70a0b3f1846487561ce3e25828b29941759e86eef7890d0947) (nl 21219296 0x87c837718295120de2936bfb1ae73360227fdf206d70667617bf6f48640705e5e0b1f6f8317842c83d88 0x211f7536e67be72dd40785080774f93b1a5f448d6478aaa27a089cb2147f1e6ba32a8a0f4555c2e5a4bb4))) (N 21221995 (N 21220645 (L 0x84942b07025a241c8417d414b843e68783a559e7904b3a25cfd871a580a90e312dba3e75a2fc164d0947) (nl 21220646 0x877d90417998f0c63cefb0dd4173eaaf3f7beec92a45d378fdb69fe10d8086e1ef6cc1d9c0d1df423d88 0x21abf6484763b9c4f189b3adf9dd79200a3352fec535e957b96e8d60853bcfbd63ad58f69902e0880c9b4)) (N 21221998 (nl 21221997 0x86e843abecfb83b7e67c66f8286686817cf6b3d966708242e6e719b9aaf0c235d6563c9e55d678f728b5 0x5dc54d48a07d70dfb7c13143243d014231cc26a6677252e9aac0fa2709956f3f016149f37b8ba5270c28b) (nl 24430656 0x5e54126524e2b6c8c4683f66acf957d6b4e2a5a646f14ed3a5704f216394503b91270f4b5075887663ee3 0xf2deccf3d8d5db53d1cbeec4653fcf4c20347e63078c82a070f63c28d6e8ea8eaa6203189a30de80790f)))))))) (N 25104414 (N 24762954 (N 24460646 (N 24452161 (N 24437425 (N 24431917 (N 24430658 (L 0xf2de5dd3e1562b56eaf747358284b20cbbad293481a5f4ad8b6c0ad1da36cfe033858aefa92f19abcfcc) (nl 24431916 0xf2eb4def47db218e5390d4750df241f460641d764b49ec5e057f18185a758ef9bbb3b9f3012e10b2e4f4 0xf622e4316fbaa80b2747d1920043afcaa85b4df419dc2bcde30ea7760f9d4452885ae41294eeee301687)) (N 24431918 (L 0xf6227511783af80e40732a031d889243c8fd066dbd89fa01df1b59aa6b73aea9f1d0017b325b24e7b82c) (nl 24437424 0xf62f652cdfd63c044eccebafcf34e1915c7d67e6851fc9f08175c3c8fc8632d49532ae82092bb984d35a 0x932d56cbae9bf263c4f399c1917364644cd48098025c872d2dbc0edbddd51a0d65710d8911c176db5cef))) (N 24437695 (N 24437426 (L 0x932ce7abb71c3b73a2a4b0dbc2b811e9831720fdcf880404cdbf9f586801560855c3a1dbaebdb206b3ac) (nl 24437694 0x1067c37e046f80eebdfa791129f99e302bb04acb1cfc5189647be7af41822562c5d606665ac3c6451cf6 0x861cf9d563dee993d02ffe73b06b24378c5cc7384633d1476d0eecd96229c481429ecc03b6fb6c5bf3cf)) (N 24437696 (L 0x861c8ab56c5f32a3ade1158de1afd1bcc29f679e135f4e1f0d127d563c8b07d142105ab1436214f6458c) (nl 24452160 0x8458fc8885ef0827282ec2bcc30d489a3728fc70344d9ada68cce20b3f721ed28167a9a058b0aceebbd6 0xf49cb736cf6f2aa89a05cdf48e5a1edc8baa74a887112265470cc26afa50e16bc90f0e3c93cf00301687)))) (N 24456595 (N 24456325 (N 24452162 (L 0xf49c4816d7ef7e2550ee4711219f1bf35ee732698d3dc80d9a452f27e5c49be3e1b28bb8a87a40e2cc2c) (nl 24456324 0xf4a9b799c4675698b50e6bf256f7926c4433c0f3a8a9036672c48de1e1d6153293a9339c87222fd65674 0x9349356fde451e3ce201f8d4cd21aa191c5101a477ab96a7ad0ef1b220f20660710bc03a0e9613c530ef)) (N 24456326 (L 0x9348c64fe6c5674cbfb30feefe665756d7bcafb26e69e29dc9f61c2d1932457fd8d699a69dac4edcd2cc) (nl 24456594 0x1012a95af707dc5bf04d81d408667366d9112adbf26fb19477ba62d6ec8ba4b32b21731f5c8be5688e76 0x87dae418526af6d2edd68ffa79ef26c91299ae48a6cffa51b3e3cb59772175ee1b7aa4861ef9b2f202c9))) (N 24457945 (N 24456596 (L 0x87da74f85aeb3fe2cb87a714ab33d44e48dc4eae73fb772312ea78003600cbbeaf2964879d7a5b8c55ac) (nl 24457944 0x35a1b49f41f4f98cc1893548dc70e0ecea2db9c6f12a424752848291828ce020d5dac5939604cc122d56 0x87dae418526af6d2edd68ffa79f0fbdf3530a84144d0b63451229f73af734819fef7068a8bac445343cf)) (N 24460644 (nl 24457946 0x87da74f85aeb3fe2cb87a714ab35a9646b7348a711fc3309845ba3599949591e769535685160ecec55ac 0x35a1b49f41f4f98cc0d61055801aeb7179d42ab124ad5087ce0b57cfebcb5acfb9dfb4086870a5982d56) (nl 24460645 0x87874893fc61011dc6fb69ac08751a22ccea9ee58f21ad036a664f325f44cb7b0fc0199d5ef9b2f343cf 0x8786d97404e15120e026c21d25b9fce3686349c2bbec104b984dd2af8acdc3f8c2aad99edd7a5b8d958c))))) (N 24518696 (N 24498446 (N 24480896 (N 24480894 (L 0x928f5693804f781adfa5c8687adf4372667f983745976822de2cc7305a0d3ea7146066e85c446036ef42) (nl 24480895 0x87874893fc18072d434d58fe0642610a1245f22d61c72fd66641166a82db95ff6ae5d0a91e02bd9bf3cf 0x8786d974049857305c78b16f238743caadbe9d0a8e91931e942899e7ae648e7d1dd090aa9c836636458c)) (N 24498444 (L 0x9116734ad45feb2c06f56f36de20ba59e84f611c52a4150e4bf705f3b39ee96eb8f854e9ae8c85cd1f42) (nl 24498445 0x87dae4185fde88d8337c430d80f7c86a24c2621a56e47c786831c6c321eff927c8a79ea9b6fb6c5ab2c9 0x87da74f8685ed1e8112d5a27b23c75ef5b050280240ff9500835573ffc513c77c8192d57436214f505ac))) (N 24499796 (N 24499794 (L 0x87d5d0698a36ea721c89c06b7d58701b463aeed23f423db8f646fe231573f33f18715253dc54b74d6f6a) (nl 24499795 0x87dae4185fde88d8337c430d80f7c86a24a4fecba1f4c17bdde91f8a4491207011784aba7a7433e0b2c9 0x87da74f8685ed1e8112d5a27b23c75ef5ae79f316f203e537decb0071ef263c010e9d96806dadc7b05ac)) (N 24518694 (L 0x87d5d0698a36ea721c89c06b7d58701b463aeed23f423db8f646fe231573f8a15bd63581c135a4d36f6a) (nl 24518695 0x860f602829bdef26d4f2b233c3c6782749f76a482991699b11fc5fb6459c5900e2b5bbd138db6234eb71 0x860d490f0c902dcea9e8dfd6f0588bfdeca6ec94dc46c04d681eaabce1a5633d11231a79d5436aa63d88)))) (N 24542997 (N 24538946 (N 24538944 (L 0x20e7a7f75fbb429914171b223c37064a4ab71512137fb018617a81ea89d668a177c3acd99777f4697f64c) (nl 24538945 0x87ca4dfe132d4064b3d41f06ff1ff11e1786fd291759007a433e1db87c305bc74446850448bb8d8c3b71 0x87c836e4f5ff7f0c88ca4caa2bb2053c350d71cda07b8809c599168a241ed2f98170875508bd95fd8d88)) (N 24542994 (L 0x20e791aba92eb05082475cc55375c215ff16382a1040992ad070646f069cb547d0121e01fdb5e0bed15cc) (nl 24542995 0x86cc974687b292e113492080b7f26e989d8ca998f34d6740d526f0d5b2c4043b751cb2acbec76df9f7f3 0x86cbe4e8d34df6120488d17ef7e8e4af1d1575bf9528d64f72adbb19301a1e457965af5855b0806b4a64))) (N 24583497 (N 24583494 (L 0x5dc54a5ca9b84a2b480ff2d2f71a42656f16e4bf807691345a2f4b5da4a32c75d2124cd6432911e6e4b94) (nl 24583495 0x87bb60fa650d803f2586f36b6b10071ba7d53741aedb5b1fb680396509726058f8c6288d100d6dfc6df3 0x87b949e147dfc5da35f75d2eefaf3438851d57a74fddf23bdf11f525eb9bb046524c0a38a6f6806dc064)) (N 24761509 (nl 24761508 0x5dc54a5ca9b84a2b480ff2d2f71a42656f16e55909e7f95cbd61230d8184ff60c04285cb5889846bdb648 0x3674c2c710c28e8202e352751bbe35fe51852b04759a7814e373dae81e2b6a40e9889933aec1cecfba69cef) (nl 24761510 0x10699f228bd7471f1be5b80439d7c72b986f5638de02d2daf9889aa0b4f579cc7d7dfb0295c8aaed37f8 0x106609d2ec1e892e64cd54b08999460a0c0c6a787e6105794a70fac27b9bde7b6c09e5899f9386eb0810)))))) (N 24845395 (N 24801912 (N 24781668 (N 24764304 (N 24762955 (L 0x366a3f9c428325a2a83dd828a0df79f76d92c6b62b685b9de573843a1ebea14fe052294b159781981b032cf) (nl 24762956 0x845ad82d0a797ddec00996ffc85adad1a7cde1a292be8e9f4fcce1b026f629a473e776bc1188d83d8af8 0x845742dd6ac0bfee0bbdc77989742f9ddcd13239650e52df89776df1d9396bb026f86efe785a7d980810)) (N 24764305 (L 0x8f248235130dd007035960562a5ffea17a71ba288b40af929620a63ad16158b30f2cde3d762f4cffd0ef) (nl 24764306 0x8dd3827f383fddb2ef94a5ed6226859aad31d9f8ce942aaf5cd7a5618b873b890976904c8f1b75bedc38 0x8f8a0f2cce2196e078bee62854d33ab8519022cd7f0edb3f9b4eb929f73ce11733ce050f3e78cf1cc7f8))) (N 24781854 (N 24781669 (L 0x3674f708849c2d44c8101a64123e9850db049d8aeba328f54b597a57a474e8aeceb361d1978e7762bc09cef) (nl 24781670 0x10699f22a13d1034b4d7bed4fcf145ff8d674d2c1f0640aa9a31cb29368ea2f4efbb37d32906490b72e6 0x2aa321cb581c8e0c85d5b3d211ab069638f591de047fde119be1c409fa1c318f44538758e7add4107618)) (N 24781855 (L 0x366a3f9c4283fcdbc8923283d20ff4c7e8636e728ff74028000ab37fc36298b481895c41ffb2fdb4b65fcef) (nl 24781856 0x845ad82d0ec4b2957ec44d496d054fbd49c9e2fc0dea759b3ed14eb8dea849d2c86ce9b21ecc784293c6 0x8615ac87e7088aa6f1843ef8b38eea595e69c632dd37dad20f3e5aec95a7b63f2a55eb0bd8fd172e3618)))) (N 24802104 (N 24802014 (N 24801913 (L 0x3674f708849ba3de3138a22cf8ed895cbe764db97a6be98e5ec267f4123a9ac1a733653cb2365c23955c671) (nl 24801914 0x10699f22b145fb4da439a3e30fb20304c848ab5c9bc4757fc15d7b278b4836227215dd6c1339e1cc8a66 0xf520c2b787377c4d77db083ebd17aef51440328b1f8b985bfef73dc647424c70160fd13bbeebb15e3538)) (N 24802015 (L 0x366a3f9c42834d8b57c5c17568dc533601e7da0456b0971ec881826ef24125e04a6c5d5e205e10072ceed71) (nl 24802016 0x10699f2290227bd5d86e90de916515aeccadd86667eadb4240eef15f76321d857bc26bbeda7d31605ce6 0x9326097fc74cea729a5966c94135be2d1b5cc1df48d2fe0b68c8919821177471c6036c38f33af2f85c38))) (N 24843954 (N 24802105 (L 0x366a3f9c4283fcdbc8923283d20fea643641bfd1c8f97d64762fb2331f7b4c966b01b8bf6400f5841ceed71) (nl 24802106 0x845ad82d0ec4b2957ecd75a1d738dad319d76ab41bda822e40fdb9497059100e4411e7b7a188d84293c6 0x8615ac896aa80e4f56f6af7ffc4f4847754693eda0f78b085793c77a347dd63a94e1a96ff1b0e6b85c38)) (N 24843956 (nl 24843955 0x861d4f7a34b7be5daf6c95ee63580254a6ee1953487ab5ad9706111164355a64183f6a371751e5accbb1 0x8448e68af2dd696f04e59c921fdd168b9f487c258e93f1174e7433f1d3e99aad18d190b60822473d6efc) (nl 24845394 0x20e791aba527e0b4d1396ffd6ea56e9139eeda4e71a4f01914e42b2e8a32b39e7020edb44a7332ec55b10 0x87844c73fdf28e2779cf459233c6207379f1a5239c90c478c08e2570d44476a8cae210901c08c15f9d71))))) (N 25084070 (N 25063909 (N 24846746 (N 24845396 (L 0x83fe3fe575db21d82611a0d2cf81ff95affe29233553c2f443bce232efd7bbba8cc98245381c53bc37fc) (nl 24846745 0x20e3d952c1fc9ce23637f1985ecc1c8a099a57d106a069b13d7f0d2cdd654614d0dd082d72f25e713e4b0 0x8368f34fe94ff9874064da0d93919dd2e2487848aa89c5523b9185bbcac9c2942ea4d8506f83d1175a28)) (N 24846747 (L 0x20d59ec1260d7b894b04ab1793324d349dcc65931b0c2a01efcc1872c6a50ce37d480ae83b14aa4dc1787) (nl 25063908 0x5dc54d48a07df9b45ab817a26a8115995e1ee7f3b3a18aeef010945fe4dc5bc4c67a3fe362a37549a7dd7 0x3674c2c710c22c292dc1dce0a13d44bd59d7f561331816abee9fcc98d5c981350aafb9b146572df11c4ecef))) (N 25066705 (N 25063910 (L 0x104fa4a145bed16d44ac3b989f0277b9324eb1176c85600c4e973a2294d0ea1d01a12bc569b9e2e8e466) (nl 25066704 0x1048470bd2c000825d513ba9b7f86b6a167966b337d55a01a234822567df1fd9f12a6929eaaa24ec5876 0x366a3f9c428325a2a83dd828a0df79f76d92c252164120202c25d299f5fb7b256da3a9708f2cead8dce82cf)) (N 25084068 (nl 25066706 0x6a2023bf08af93090bb12438cda28f00ba0a336cdb154a34e609b681234860a1c4c579b97aafcd47a546 0x6a18c62995b0c21e24562449e69882b19e34e908a665442a39a6fe83f656965eb44eb71dfba00f4b1956) (nl 25084069 0x3674f708849c2d44c8101a64123e8b7d401280e8170afed2cad1208e792bd17eb0e932eaff0d8d511056e0f 0x106b83458ae532eda31c195a77d815fdd7876f4c4dfce208bc4e31c3b4ac437bfc8351c82df2682ee466)))) (N 25085606 (N 25084256 (N 25084254 (L 0x44e19e7f2ce3f1d5518d8e831b9a74c41090769ce4af20cf9f4de9cf8ebf17685a4bde8a4c8879303c8a) (nl 25084255 0x366a3f9c4283fcdbc8923283d20ff452a2dac8daa9cbe61e660c5d00b9ebe7663e970e85440d21f8f2e20ef 0x845cbc4ffcb37a66243ba20108c97be27cc24484a0864770e8e7988c09227d6945f49729e9b897660546)) (N 25085604 (L 0x87d57aedcc19b44a7fd40bde4db7b6c151c65d8086ca376c442b7c137ddd7a7291c950bde56589ec476a) (nl 25085605 0x366a3f9c4283fcdbc8923283d20ff4c7e8636e72c5970a5f3f126b1e0e8e151658ce96dcf6bf5590ee44cef 0x845cbc4ffcb37a662569f05bb49a8a22ca57995d155f5303370b7cd5bf37495cf7c76dc429b897660546))) (N 25088306 (N 25088304 (L 0x87d57aedcc19b44a81025a38f988c5019f5d7ef54fdbbc2827d66ff3d96b052bfb0130bde56589ec476a) (nl 25088305 0x90e4152659cf64f6a86bf13685b1f2d672ef0c3a845f3fc89e4a125ebd66d24457b542b73a57282e20ef 0x8f9350e52e7d9fcff047fa48b1b22e9122f4e0a1264d6e5d9bb680d60f1a8d1eac6942313a7d3513511a)) (N 25104313 (nl 25104312 0x8fa66d38826b482523ce16a0c1484b7f8d5a6287a05e13cbaf7bdbf1e69a295d2e4c0b7153679ce3f722 0x3674f708849dfb126e11d975df190570e70f53652a2f6d853159b2c9536c22f9ae9f4c97dee3fb75d331671) (nl 25104314 0x106b83459aee1e06927d3f5231adcca7e413189fe6adc677cb14e17b7e5088907d1dd790ab8600658e66 0xf53e857ea091d543e133f7442cda2bf53ff24ffa74c2c5084ec0160fceea8be2419d8dd17ce65561e2aa))))))) (N 25429854 (N 25169395 (N 25127454 (N 25105764 (N 25104504 (N 25104415 (L 0x366a3f9c42841aca4c383c9b3fe3c7560df0cf4b16c1d659d4d076abcedbdce23f81c91d2218ef34a4d3d71) (nl 25104416 0x106b83457e1143a67de5267fd43e3b78d150851216795cb1d2a03aec15970302f789f96638c95083ce66 0x9343cc46e0a74369028344f421bbbb8233faccb7f9b766a849359468df03c84bfd608b493ca36577d08a)) (N 25104505 (L 0x366a3f9c4283fcdbc8923283d20fea643641bfd1fe99479bb53769d16aa6c8f84246f35a5b0d4d6054d3d71) (nl 25104506 0x845cbc4ffcb37a6624440b431a12009d1e784ac376315378900c678f03a95b04a2b0989369d4f7660546 0x87d57aef4fb937f2e674cac0424922efb639ffeb5ae8ebf4b400bb9dd44bc88695f99875bf7d01cc476a))) (N 25107204 (N 25105765 (L 0x366a3f9c42834d8b57c5c17568dc533601e7da048c50615607893a0d3d6ca24221b197f9176a67e364d3d71) (nl 25105766 0x106b83457e1143a67de5267fd43e3b78d14eb875c24236bf88faaf9bc2f74166e46a7b449fa95055a9e6 0x44e19e80ae6022f1dc94d04bff05f6397dd7983e21eb3dabcc1b56c4dbe5da1766986b493ca3652dfc8a)) (N 25107205 (L 0x366a3f9c4283fcdbc8923283d20fea643641bfd1fe99479bb53769d16aa6c8f84246f35a5b0d4d6054d3d71) (nl 25107206 0x845cbc4ffcb37a6624440b431a12009d1e784ac376315378900c678f03a95b04a2b0989369d4f7660546 0x87d57aef4fb937f2e674cac0424922efb639ffeb5ae8ebf4b400bb9dd44bc88695f99875bf7d01cc476a)))) (N 25130245 (N 25128894 (N 25127455 (L 0x87dce26b95337057c2b83444233e0543d6fa76b997b8938d9fa128a010a386aac15e4f462aee7d679e71) (nl 25127456 0x844da0e23af5e256e483fdcb36e6bdf15916c396b6389935899701043b680f558e68b168130e6660e07c 0x20e7a7f75bb472fd62fe08cbfe893d82a29a727166d62d7b641f759560d3669489147db604b6b0fa1e990)) (N 25128895 (L 0x87844c73fdf28e2779cf459233c6207379f1f7548062a203ffb4e8a99c649b51faea8b6d8a63df879d71) (nl 25128896 0x841bdc73ecd8ee2bbef27d3f403b5067f0fce313876dc23236949a4b8b425df341e29321006872dfa97c 0x20e2137206f38d417a3a5d2b5b5327c54f3fe232117978e7f3b9d6880b5bf5365e0b97b4bff21e40f5330))) (N 25147704 (N 25130247 (L 0x83b35a41acfcc3ac16ab7687c4d63a5068301c37b98b3770c338a0f79a83295b19a51db96a42edb108f8) (nl 25130248 0x5da966adf8b8f43429608ac5c9e86bead4a7204c501f2687fbad1f89d416113fd82e53acf8c001e70c28b 0x5e52c3f572a6248839e34b4c86bb2da77a2cfd913e85fae325a62a28f637650a0fdef4c1067fb61663ee3)) (N 25147706 (nl 25147705 0x87dce26b8851d2338252f670010d05d24916d6a1ae8852b669a568a82c5ee0d4aea4c91a964fe874cbb1 0x6a1404be5c18408a76a5ca5e91710ef372f14c7a7cc7c709a219e86ef6943df39835a912d06e863b319c) (nl 25169394 0x1f43a9e067db6e1e5d50a0e22e4985d2ccdc7ac880e226808d98885da4c8f360b8256aefed200ce9306f8 0x87844c73fdf28e2779cf459233c6207379f1f7548062a203ffb4e8a99c649b51faea8b6d8a63df879d71))))) (N 25408058 (N 25190996 (N 25189645 (N 25169396 (L 0x841bdc73ecd8ee2bbef27d3f403b5067f0fce313876dc23236949a4b8b425df341e2a06781669e36f97c) (nl 25189644 0x2119e0b191bb00d63c64b30db9aca46be7baaebb0f084c790ccb09d845007f4d9cfd68445cc7f57e796c4 0x87844cdc252e749beeb978c7536bf81ed19d94d38109090a110e8ea49b37e3b6473ce58890a676f89513)) (N 25189646 (L 0x9265c411ca3509f2c5d8c9176aa61a503219dfe682ccad7fb60a9525a7a3f2af76846a33f6331ad4b830) (nl 25190995 0x2119e0b1f25e776ece001be71232f1f5553e3684da388102d6775cc33271df4e8b430aa9d28903af796c4 0x843eb3769b8f093b2362c61b580c74ba753722dce6dc5fb442eeb02ee935012d666c5274947717b108f8))) (N 25392055 (N 25190997 (L 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b) (nl 25392054 0x5dc54d48a07d70dfb7c131436c57e41342f36716c24148ea02d63ed61131fd5e0e2fc3f61833b46bdb68b 0x43e8e459e3788edb4df43960a8a9858abae5559dcd53ef9f767ea402fb41fe57deebca2c1858fcd6d0ef)) (N 25408056 (nl 25392056 0x8fb113ac325f6797cf9fd0e454f08a7dbbe45d1f2b4dc67dbf520a6211b413fc40f32b54b0395aa9811a 0x8fa66d386cf1b46b287042153092cc60ddc90646ed900831d62d2e2a60882881225282c99b9448e3f722) (nl 25408057 0x3673532470a9c60d8e60e78007f119d240d746b55ae3f982f9e180f2d16e32fd79d5f1b34e6b5d931dbc671 0xf5437f884bf9360289dcf13ef4d52d4b41eb09c750d3f8d91f5354e6b9ce2cf3da67a3eb96bae2b6e492)))) (N 25409426 (N 25408076 (N 25408074 (L 0xf53e857ec6057d266fde769e4c9aafcd5036ec1ac1182489882b4aa03e98b35bc505462f88cee5c056aa) (nl 25408075 0x3673532470a8c57edcd1a394121e1f5d5a9c7530bcd5da788c3d80200504245a28bafd30b5b27f51ef5ed71 0x9348c6507043730d7d07e0adcbc355bbc0cbd33df7f9fce8b99e6940521936c7ca16dea011a1bcecd272)) (N 25409424 (L 0x9343cc46ea4fba316309660d2351dfa5c178688a2f4b8a1f273af07d865000285a2ae1e8967759bde48a) (nl 25409425 0x3673532470a7f83fe85f286e3b16b6183a99b4c37c0a48b592651b12cade365bf6d4f1a8aa15ce20af5ed71 0x44e6988a3dfc529655eb1dae93fafcf31c4af03d49cf3e44f496e4ee285af55def9bca6865a1bca2fe72))) (N 25409606 (N 25409604 (L 0x44e19e80b80899ba3beca30debc4635f77ccf197176952717208a0d0d20bb6c0e08b0224ea775974108a) (nl 25409605 0x366a23a3136ec33a8b35041dc9f60f13fe679b79ae8195ee11a764dcc40ec4ac40c40cde7b782d7d9f5ed71 0x87da74f8dd32150b83d8088c81fc032167e4cd4b9249b963d9ca256c2654ea46b53d7d78acebc9214952)) (N 25410955 (nl 25410954 0x87d57aef5850057557ffdef20fe58a7a509c131414c45a334ac3526f961882f7cfa95facbd5759b25b6a 0x366a23a3136ec33a8b35041dc9f60f13fe679b79ae8195ee11a764dcc40ec4ac40c40cde7b782d7d9f5ed71) (nl 25410956 0x87da74f8dd32150b83d8088c81fc032167e4cd4b9249b963d9ca256c2654ea46b53d7d78acebc9214952 0x87d57aef5850057557ffdef20fe58a7a509c131414c45a334ac3526f961882f7cfa95f4a0ea0253cfb6a)))))) (N 25733515 (N 25494745 (N 25452894 (N 25450104 (N 25429855 (L 0x87dce26b95337057c2b83444233e0543d717407edb402626f812220a682f730c4d56e5dfde648fed2671) (nl 25429856 0x860d490f795efb65a3c413d576083f25c5073fe2f325636c1c6a3eb5096afb0846b2d4b80c2df06ca088 0x20e7a7f75bb472fd62fe08cc46a10a09d6e515a22ec532cdee56dade36fd50cc3dd7f0d3a22c684189990)) (N 25450105 (L 0x87dce26b8851d2338252f670010d05d24933a066f20fe54fc216621283eacd363a9d5fb449c5fafa53b1) (nl 25450106 0x87c836e576d97282b0ac32a86b3f7322c80edfb208482b46e3ad7dbf714eb94f211f2e8c778f5b79cdc8 0x20e791aba527e0b4d1396ffdb6bd3b186e3978662950001453f3e7208add1d0ef4b217e1f248ea33c0b10))) (N 25493394 (N 25452895 (L 0x87844c73fdf28e2779cf459233c6207379f1f7548062a203ffb4e8a99c649bae34c8d9ed0bef455a8d71) (nl 25452896 0x877d903ff6f8d7e7a458820438ffa0af37abebd4bd09d55ca0c14904709384d0c0e6e86b757b9b498d88 0x20e3d952c1fc9ce23637f198a6e3e91131c6aea28f5c9328d2bd91668d1b0c3f1c875a3d3ac5b39cae4b0)) (N 25493395 (L 0x87844cdc252e749beeb978c7536bf81ed19d94d38109090a110e8ea49b37e412811b34083a4b58d09513) (nl 25493396 0x926a7e691203ea73a27cfa40cc3c4d11a5528614f5e62a8ec011d988dd1f4424a412c5a2c0d76bc23830 0x2119e0b1f25e776ece001be71232f1f5553e3684da388102d6775cc33271df4e8b430aa9d28903af796c4)))) (N 25713264 (N 25711824 (N 25494746 (L 0x87b94979d04911ac01e9ac5ac4a78831c76f69056872493d99736740783145079029bb061d3b689e88f8) (nl 25494747 0x2108b59a81adf9d49b963b3f815d1aa8cbcf858df0fd2d5465c6026eacaa45b772c202b9189eb8c6d2e3b 0x5dc54d536d2973f6f5da566033e1afaf2d4206f2cba5c6b569c89a4788223f7e575870870c53b46bdb68b)) (N 25711825 (L 0x3674f708849cfa83bc829589e946034fb423ac2c84f6e643555fb1505806859daf627d30b5b27f51ef5ed71) (nl 25711826 0x9348c651f2d14d6ff2e3c1e1ecca9ee0fe1fb42bc6a974aa0881385f2354cf0ceef623dcfebf986cd272 0x9343cc46ea4fba31613f66de587a28b07a58039346a3f204f75a0b1bfcd0aaefde70173736d0e6a3d08a))) (N 25714614 (N 25713265 (L 0x366a3f9c42834d8b57c5c17568dc533601e7da0456b0971ec881826ef24125e04a30317d37d54800af5ed71) (nl 25713266 0x44e6988bbf7883b2df288ead41ec2b3fa278187d3c365a0281b68db1763439d052b470a5c729a462fe72 0x44e19e80b6f6f0744d8433a9ad9bb50f1eb067e4bc30d75d708f606e4fb015b3422e63ffff3af299fc8a)) (N 25714616 (nl 25714615 0x366a3f9c42841a38585713904e1b55795c1884ed54b443229035f16b41485a6dab74bfa50abb0d0dd95ed71 0x44aedbcdd1742cba4b5b0ee110577beb3c05f6ab6f9d5b0663f3d32dd3dd22d298fe5ce012b1d602d466) (nl 25733514 0x44a6197cf5a9bd6c4a8f449fcf6faf798f1b31ceda7609b84d3446a47a8654c2ea247307a7c22504d476 0x44e905fce1f2880366c49762e42eb780d67e6012589dcfc08486bb318828d6b6f14a22edf598ab9f9e71))))) (N 25756646 (N 25753765 (N 25733695 (N 25733516 (L 0x931da60759a35b314c993ba603af12f981fa3b8f5ec047d41c0d1107b4eb6de7522d872182e7c93a4088) (nl 25733694 0x1a111758a1e9ee7561e079569c38eafcbdd4318d9907913b2e0c3e14993112bc006a6398a6580b0189990 0x87dce26b95337057c2b8344423674f58c05457049f41dadaa687f3dc42150ebc2ab5b66eaa81701f9d71)) (N 25733696 (L 0x860d491103165d83090b39fbcead24e318a0a0f109020292ce4b15793bbdca776be04355d260c1723d88) (nl 25753764 0x20e7a80196f7784a71a138a1a963194ca517013636d99533251f4cc3303500caea0f73561ed2381f0f68f 0x44e905fce80a6678663fba8845f9dbcd4094be0ba0164535b3b10dcff82294e0ca097cc260fa16accbb1))) (N 25755295 (N 25753766 (L 0x44d45a78591fe12a0c3ea8bb70bca45aa688f8fada561902ab31ad85a6d576108c99e0f5ee4934476dc8) (nl 25755294 0x1a11010ceb5d5c2cd01be0880c551c0b5528996aa3d653d8ded0f3adc2905fc5e776d396ec148cf3c0b10 0x87dce26b8851d2338252f67000fbebae5b9b52940e9735a0c557a5dca01cef6d624bb63b4c22341f9d71)) (N 25756644 (nl 25755296 0x87c836e6f9550e69076067c4e3dac578a127f85bfd49bf2cde5642b341392b6904619ac6d33fda4f8d88 0x20e791b5e06ae601dfe7dee32c2c93c7c7815630ed2a8d8e077805d482c3e93359f817568e50a7dc349b4) (nl 25756645 0x8813a19a25d42c6d459fe0851855d0e2f7866670fa78e68f6c0862a01d6f61869dc8d9ed3408c15f9d71 0x877d90417998f0c63cefb0dd4173eaaf3f33a41b84b1f3e90f0d36b3275f203bbae49ba8629976c98d88)))) (N 25776896 (N 25757998 (N 25757995 (L 0x21a2e12757db885f938ddbcef7493cacaafe790feec601c13badd528abc08da73fe37521b2bf2119349b4) (nl 25757997 0x86e843abecfb83b7e67c66f8286686817cf6b3d966708242e6e719b9aaf0bcce724fa405cb58847690b5 0x5dc54d48a07df9b45ab817a26a8115995e1ee7f3b3a18aeeefcdf345f5f91819f83f5791f6f341e6e4bd7)) (N 25776894 (L 0x5e54126524e61ca2d065410d7df346dc4ea79711ab420e62dc675a4166e94ad0203cf828858836166215b) (nl 25776895 0x8813a19a25d42c6d459fe0851855d0e2f7866670fa78e68f6c0862a01d6f61869dc8d9ed3408c15f9d71 0x877d90417998f0c63cefb0dd4173eaaf3f7beec92a45d378fdb69fe10d8086e1ef6cc1d9c0d1df423d88))) (N 25778248 (N 25778245 (L 0x21abf6484763b92942bbcdf65ed0a7aad7be987ab9a4cec6edbae30b44253f3353fb41b7256966280c9b4) (nl 25778247 0x86e843abecfb83b7e67c66f8286686817cf6b3d966708242e6e719b9aaf0c235d6563c9e55d678f728b5 0x5dc54d48a07d70dfb7c13143243d014231cc26a6677252e9aac0fa2709956f3f016149f37b8ba5270c28b)) (N 25798498 (nl 25798497 0x5e54126524e2b6c8c4683f66acf957d6b4e2a5a646f14ed3a5704f216394503b91270f4b5075887663ee3 0x5dc54d48a07d70dfb7c13143243cfd980586fa7f128a99d44a154558578f38548f8250870c53b46bdb68b) (nl 25798499 0x5e54126524e2b6c8c4683f66acf9408a9b740cf5620ba3f0512cbf6d1c6cce8dbd4226d0d691e987404e3 0x571c75e50cb0fae02f4819df27b3e155d2f265495a224d2fbfabc4b161296d28d63878a5dc929f3bb2743))))))))

set_option maxRecDepth 200000 in
private def T_R2_S1_3 : WTree := N 34827110 (N 34219609 (N 29965850 (N 29725554 (N 29663359 (N 29644548 (N 29643199 (L 0x36751306bec1e39eed97e12a18e3b1f00e10275de53c49ee82b43c2ab7930a1810a36d77bbba1ddbba90839) (nl 29643200 0x3675130c8a4f52d504accfde2e657b65c42eecc94ddefaf341af2157a3cefca85bd8be66191ccf9c3f7d058 0x366e4b74e45c22f1f8594ce5f2a4b074bcd64a45417cf79097edc25e3ef4523802f7ad058a954174b2f78f8)) (N 29644550 (nl 29644549 0xd361330828315eb7b28199d4da15f5bc12b1321f0fb4c766da99781f516958d2b7f6d6c0277c5ecfd759 0xd362cef8f37b235d85a2bfd3e603ae5d64ee75d8a4ee6b626dbf0f0272a6acadaf2fa1d54bae6733e478) (nl 29663358 0xd507d704c0047de09a60ff81f73b63c6c72017f8a7c4fe4991ffa5f6abffc4c3f9a63779591eebd8896c 0x36751306bec2058b1c65202cba2266b3771acf9e5828a7a509734248cd0b797217665c92799e891bf6d2459))) (N 29663449 (N 29663360 (L 0x3675130c8a4f70319471d3ffc4c40d3c2729fecbd0e80dc1cf7977083234ffac4ae5aff66d013adc7bbec78) (nl 29663448 0x36689b63bb98973e42cff507f0e6fe3d50082f5988a8d90bfa4da97a261f4d4bc4a1ef8ef8f6a997fc3102c 0x36751306bec1e39eed97e12a18e3b2653027a03ff9be2d479b458ae7dc43f60aaf7708190f563a6cfb5a139)) (N 29724198 (nl 29663450 0x3675130c8a4f52d504accfde2e657bdac5cfac94c96b375fc378ce9232a2332427f1bae7c1146f67f94a658 0x3674dabae2905cfa1bf77cbadfaf82d9f3394b012bc3fbac9e0a5bfedf001384e92677ff4ef9600cf58b180) (nl 29724199 0xd266b2f711337910d48a1b1350c2c01f30e3ab745ba13e0383ec9cc1e2ff46c5664b0f828b66dce5e347 0xd28300060634e43d1e350062d7807a01b9b6ddab7c487bc5bf4da0f1e71c2beedd82c56a4449489be8fc)))) (N 29945599 (N 29725644 (N 29725555 (L 0x8dd0cae9950344f856965e1fe0f602466caf9b4c823fbdd98c53a43243918f0ee620dbd2ce367cedabe7) (nl 29725556 0x8f8f239759bdbb9802ceef5d46b89c1fe47f14815b6c4d9a2d73ca36b33a6ebbf0baae1fe478e8a3b19c 0x22050730a9134884223b1761606a2342fe47be5c016fd0aeb0bda886efe4799b88d1e2d7557142ada9f0c)) (N 29725646 (nl 29725645 0x84048530cd644d52083adc03cffdc9fa06019e9d5319b52cea733be0f0c8f7e2854b9ae82865fd3b97c7 0x8420d23fc667f3448e4d7e867c1d94c0a3128fef01a1b408d8c1e249f46e73a1e60875efa960ff12df7c) (nl 29945598 0x2119e0a7567c7322bccd454de8fb13524b66c69a03aa11e082ab90c8c93157609c71ede7789ff854105c4 0x36736f22aacdae9a0de6ef3441bbcdfdb488ee8be82fef2809c9666fd01d12e92fc3d848f0d8ac274405839))) (N 29965759 (N 29945600 (L 0x366e4b74e45c2bdd162badbce09445371d06f846f09d7074f39b1900ecab8dacbc5389dc92be1c6a4e52ba4) (nl 29965758 0x366e4b74e45c2c1777b8e3e2d69fc3c2c863ec9c980a17a43c8869f32440e9e9564ac28a6fd1b5a9254a3ec 0x36736f22aacdd0cf36a479e9679baa1356a7323d89b86a81c86f886e67dd4b4c9108c07012f28942df1e159)) (N 29965848 (nl 29965760 0x366e31542a6ec11f9a8cda4f8bb513ff69dd15ce5de25606fe8f58983e6b86389caa7dd2cac4857f2096f24 0x36689b63bb988b0288b8f5ec830d685e7ebcfb4e29368dfc8ebbd527efb49b4b6e1f653f13544bf6f000938) (nl 29965849 0x36736f22aacdae9a0de6ef3441bbce72d6a0676dfcb1d281225ab52cf4cdfedbce9772e9700cb8d5cf5a139 0x366e4b74e45c2bdd162badbce09445391162d8e7577a6cc7dbbf5a300da3214fe2c5404bbba7ec86c822904))))) (N 30269509 (N 30009144 (N 30007700 (N 30007698 (L 0x3674dabae2905cf675dea958920d35f14d0f26aa18a33b44b934e42ed759588aab3ba282e292403c592b7e0) (nl 30007699 0xd266b2f710ea7f2050d018ffbfe36ac5941a783a16584abf149b6fcddcef15cf8e45023c0a68b18e9347 0xd5e4b3d202e13bf3bbc1c32c8c1a3ed46a0f785a53ce23914bc7dd78a632bef054c8ea150eaf2bf174a8)) (N 30009055 (nl 30009054 0x2c522aaa53fc3e2867367b0347ba31a2de6cf0472518948bf74fa303c5b48072f58b34b1f33a8afd487f0 0x8dd0cae9950344f856965e1fe0f602466caf9b4c823fbdd98c53a43243918f0ee620ce8c4d3851965be7) (nl 30009056 0x8facc025cc7003f99be916accc374e4175b104589fa9cedce8ed96df69ef1b3a2fbef623d88de5b645a8 0x2203414fee0a38e36632519ad399d205fbf02248a61f76a514e26227ea22b9b73ce45d29fa492bfecf6f8))) (N 30269502 (N 30009145 (L 0x84048530cd644d52083adc03cffdc9fa060151d89a65a0fb518763f27fdf8317b59bbced7fa9a5db97c7) (nl 30009146 0x8782860bd087dd0073b3834b74e1e507e9c198b0373dc73342ee9102d9bf9ad589430c3494b9a4c57388 0x20e3d952c1fc896c5c0aff3189f18ce9fc73f78257685906aab180fb477b7b671b6dedda1d77e1a2e73b0)) (N 30269504 (nl 30269503 0x36751306bec2f0b8947dcc9a1439e2c96fc06c96957f800d269e0894cc946c41020ef89fbb1e9a308aa9159 0x3674c0f3577ccb180b5065f5ea5512d6227bb40e4b50cedc637a8d47c4c3ae41f45933cfa912c18da572d90) (nl 30269508 0x3674c09a28a299094a9689bb099bb8493faaeaa4580d6f40693ea815b5de5744555687714d25fba288e3538 0x36751306bec205d416556bdf3ec38e05b02e6dbdfcb3cf8a8a90a4354dbe0ea6821388f276086cc966a9159)))) (N 30311456 (N 30311359 (N 30269510 (L 0x36689bbcea72bd114972d22763c6c2ef7528d3bd854e27c83d56b9a5482c6c69681ce0cfa912c18da572d90) (nl 30311358 0x36689b63bb988b0288b8f5ec830d686292580a53920ac82c431ad4733947156bc91a34714d25fba288e3538 0x1030d378e93a7ea9998cccbc46c2645e50f60939fd2f66b5e2ec9382667c0c03dd8d156ef0bce9dc5bc7)) (N 30311454 (nl 30311360 0x44ac81a1d581063ab9c765292dfe5d15a5c4ff45d84d0212f3e7f9d7d95f138d5a56e86e5041898aeac8 0x1a0f24d63e849f11df01beb6a8c379a96aa32a846123b04459b040fc2d32575d663599214efb4ddbcfb10) (nl 30311455 0x845d1b286242024401edf951e244b4a3c980af91591aa99c6c1e04be63695abbefc78f61bd73648998c7 0x861c2a74922b29aaceba78936fd766ab0bb61a2b11471c6180c73fd36a65393e8359bc2031389dc0a1c8))) (N 34199448 (N 30311545 (nl 30311544 0x20e791aba527cad03c45222ba0d7f990b3af1a933de5d742c91fff25c3156efb4bb0bf0cc81e657749b10 0x845d1b28652055482f6dae36c417d8e684f737fb0e2ff45574336b00efcb4970d07f55f0e4a9a5db97c7) (nl 30311546 0x861c2a748fb12e51562ac0f33a70804106bb48845cf48177bc414a8b277796bc68bdbf7181d780457388 0x20e791aba527cad03c57e20072385dda016ea81336878d62cb134fe3aa8e129a391a71a6e7ebebd33cbb4)) (N 34199450 (nl 34199449 0x36751306bec1e833b7edf22c94fa8d000ec5460d508059059b7f6a98d7906ad1ed99200eba5b8a7dacc79b9 0x3675130c8a4f52d504accfde2e657b65c42eecc94ddefaf341af2157a3cefca85bd8be66191ccf9c3f7d058) (nl 34219608 0x366e4b74e45c22f1f8594ce5f2a4b074bcd64a45417cf79097edc25e3ef4523802f7ad058a954174b2f78f8 0x36751306bec2059047b2f64e2b591ed671c0580fd3896bd42949c04965f66dd5dca6119f0e3ff5bde9095d9)))))) (N 34545054 (N 34520659 (N 34501848 (N 34280449 (N 34219610 (L 0x3675130c8a4f70319471d3ffc4c40d3c2729fecbd0e80dc1cf7977083234ffac4ae5aff66d013adc7bbec78) (nl 34280448 0x36689b63bb98973e42cff507f0e6fe3d50082f5988a8d90bfa4da97a261f4d4bc4a1ef8ef8f6a997fc3102c 0xd2848afa15a5e983fe21f16e2c74ad64f086c219198a768ff33f508003eaf3e45c2fd78aa92efed154c7)) (N 34500499 (nl 34500498 0xd28300060634e43d1e350062d7807a01b9b72feb3163df0fa65764aa2f043791b5071c58903f10d1e8fc 0x36736f22aacdb32ed83d0036bdd2a90db53e0f07efc836b84c2a1bed86bfec61d270efe9553a18c9363c9b9) (nl 34500500 0x366e4b74e45c2bdd162badbce09444c1d77e52a53c3b35c790dafe6552f009c1ff9aea1ed5fb792a185b624 0x366e4b74e45c2c1777b8e3e2d69fc34d82db46fae3a7dcf6d9c84f578a8565fe999222ccb30f1268ef52e6c))) (N 34504548 (N 34501849 (L 0x36736f22aacdb32ed83d0036bdd2a90db53e0d3b5373fe3f229494ddf01a73a301f5041553c212706acabb9) (nl 34501850 0x366e4b74e45c2bdd162badbce09445371d06f846f09d7074f39b1900ecab8dacbc5389dd67262c4d03c7ba4 0x366e4b74e45c2c1777b8e3e2d69fc3c2c863ec9c980a17a43c8869f32440e9e9564ac28b4439c58bdabf3ec)) (N 34504550 (nl 34504549 0xd36183b8a4773f5cce3ce76b13978d56814f09a2f2b24f7a040e068b6a564b65e0e8c5f974467df348d9 0xd6e25ac7fd78acf53489b9f66408a47e24f581be719ab98f16c33705c2192091f2fef1441652b823dd24) (nl 34520658 0xd6c7baa68fe4725b890eaa5f2b91e7fec9455f0ba0c699539135e3f8fb7ee5628c9ffb1644cb6d44896c 0x36736f22aacdd11d5be2d3b8e980646540f373e986d96b9df157c64e62e2ad9b35c7d0860d53f5e4d1552d9)))) (N 34522010 (N 34520749 (N 34520660 (L 0x366e31542a6f8e5e8eff557562bc881f75e60b14e853ca6dc075d2bbf1aaea9c69922ff4d16a4cb332e2c24) (nl 34520748 0x36689b63bb9897d678001d9ee07dcf97fdcee6d6c517b3de92a7026c22de66006c478b97dc81f686b975938 0x36736f22aacdb32ed83d0036bdd2a965628231cdf60e1038d6b21b742adb07b56120f9574fce2577c1912b9)) (N 34522008 (nl 34520750 0x366e4b74e45c2bdd162badbce094451bc000af77b7f08d3b676d50515d2943d664d23a1b74779815dc22904 0x3674dabae2905cf675dea8a56d19d99b5793b65550cd831bed6fe0be5e671969feede78bbe328b029095680) (nl 34522009 0x36736f22aacd03de67707a2a001a400b47e910d595e052227005b1a6950027e55d2efd77bd4f43783b8a5d9 0x366e31542a6ec11f9a8cda4f8bb513ff69dd15ce5de25606fe8f58983e6b86389caa7dd39f2c9561d60bf24))) (N 34523450 (N 34523448 (L 0x36689b63bb988b0288b8f5ec830d685e7ebcfb4e29368dfc8ebbd527efb49b4b6e1f653fe7bc5bd9a575938) (nl 34523449 0x36736f22aacdb32ed83d0036bdd2a982b3e45b3d9597efc54b042552fc3aa52ebd6e6e615357a70eed912b9 0x366e4b74e45c2bdd162badbce09445391162d711228f1dcc2bf6b5a59a154b625749cd5695f3799ed809b04)) (N 34543699 (nl 34543698 0x3674dabae2905cf675dea958920d35f14d0f26aa18a33b44b934e42ed759588aa5df084336449750758b180 0xd2848afa1513f5a2f6aded470ab602b1b6f45ba48ef89007149cf697f7ca71b12d6e72262132d0b204c7) (nl 34543700 0xd5e4b3d20fc2da17fc270100ae861f95c6b66ee9277e50b4a798ef2af7a10d7bd3a59e6bbaa4f42774a8 0x2c5064c998ae7fcbde4a50845bfb1a460c026f2a4dd3df8ba4e898983b2dfb609d76a74c50ddd70b11670))))) (N 34605806 (N 34563949 (N 34545144 (N 34545055 (L 0x8f90ae8b692ec0dee2bbe0689baccf831b4eac2a3ffa3432c879a1d65f1fa148fccc2ea0216270b9cd67) (nl 34545056 0x8facc025cc7003f99be916accc374e4175b109d39c111df5370b82a940ed916e7effbb334a264694f5a8 0x21e75ab546010d7c0ae3c92f04b5457fe75e8e54b014657ca93b769c3a3d492f46783a901013ea0c98578)) (N 34545146 (nl 34545145 0x84225d33d5d8f88b6e3a6f91d111c823d9e223061824e2924f3fc87cf508cd43202d493cf3d3c4ff0947 0x8782860bd087dd0073b3834b74e1e507e9c19999659a5e3c6c848b60057337cd03028b3b9bbee2a37388) (nl 34563948 0x20e2137206aecb0fd31396983a87f11900086947b2583957b6da6ca67a86ca24a8ae5814a7029fb0b0230 0xd2848afa0832577eb648af72e849c41f20128d8204d7fd18a414bc392be2f57e4e12667f52c150b16747))) (N 34585555 (N 34563950 (L 0xd5e4b3d202e13bf3bbc1c32c8c1a3ed469f2b4100cade0104174cfd825a56916c2167e6bbaa4f42774a8) (nl 34585554 0x2c522aaa53fc3e2867367b0347ba31a2de6cf0472518948bf74fa303c5b4801c6ef05f982b804b20a87f0 0x8f90ae8b692ec0dee2bbe0689baccf831b4eac2a3ffa3432c879a1d65f1fa148fccc3be6a2609c111d67)) (N 34605804 (nl 34585556 0x8facc025cc7003f99be916accc374e4175b109d39c111df5370b82a940ed916e7effbb334a264694f5a8 0x22050730a91348842246567a8c895f8fc188516d6dc3ec342709480396da0a1f79b245015f2670e709f0c) (nl 34605805 0x8f90af1169b86777d11ca6155f699102c7176efbb97acb0526a51d98796fa210f6714088da0b8112521d 0x8facc0abccb064e064b3fe418702f306030473b93d85e87f3dfab28c0ac1ce7dbc3ae275e14b19006670)))) (N 34824408 (N 34605896 (N 34605894 (L 0x22050730c13c23bb8e8ed5e86f2c4c6e4d79484b7de3db0699a679c95f11ca0af4e812cfc94e2566a9b20) (nl 34605895 0x84225db9d7b8b2bbc5db236e3f0a2f2fc71fd0d55ce9fcd663c599099d80c726779227f42d9aaf1f07dd 0x87828691d21e517ea5be590fd9e92f58b889ee7cd253ac3829ce100d5d6f6e00d8ba2c415e10387d1c30)) (N 34824403 (nl 34824402 0x2119e0a76ea54e5a29104247106136b3992b203226991d20f5cf2e3e75e145d6413f8a03bf8ecad2f05c4 0x36751306bec2f0bdbfcba2bb85709b09bbc8203ab42745bf5e28fa08cfb659b054d2d7997f8006d27ce02d9) (nl 34824404 0x3674c0f3577ccb180b5065f5ea5512d6227bb404b2b9b859dd476fccc6f591135aff3dd4be25b9e56ee7d90 0x3674c09a28a299094a9689bb099bb8493faaea9abf7658bde30b8a9ab8103a15bbfc91766238f3fa5258538))) (N 34825753 (N 34824410 (nl 34824409 0x36751306bec206223b93c5aec0a848579a7aad2a366b8a0f3f7df941cc749a06afad5abcb139d96b58e02d9 0x36689bbcea72c9e538b9f9d9c1373a3175e96311edf53f187a2b2d6f3143601369f9e3e2be25b9e56ee7d90) (nl 34825752 0x36689b63bb9897d678001d9ee07ddfa4931899a7fab1df7c7fef483d225e0915caf737846238f3fa5258538 0x36751306bec2f0bdbfcba2bb85709b09bbc81e6e17d30d46349372f8b579e0e4f5594074f359d04f767a1c7)) (N 34827108 (nl 34825754 0x3674c0f3577ccb180b5065f5ea5512d6227bb40e4b50cedc637a8d47c4c3ae41f45933d07d7ad1705ae7d90 0x3674c09a28a299094a9689bb099bb8493faaeaa4580d6f40693ea815b5de574455568772218e0b853e58538) (nl 34827109 0x36751306bec2059047b2f64e2b591ed671c05ae4abd4d0208b4c7c415b99aeb96dad6b697659e92726095d9 0x36689bbcea72c9e538b9f9d9c1373a2f5f998f94cf8fe56758cfbbfefdf4d21c6c1f5314a341c60841b8530))))))) (N 39402258 (N 39078348 (N 34887955 (N 34847544 (N 34847360 (N 34847358 (L 0x36689b63bb9897d678001d9ee07ddfa295cd5e32e1712c02dd9bc91292946500aecc473640c68ac192f102c) (nl 34847359 0x104eab7bed63f52c3f6aa1039194fc4a73cfeca475cfabfde2ee1a4c815767e57cb68559078708ffcd47 0x44ac81a1d65bf40c44f56b63e09c5d227c20eb345d433f2a28e5446c3377916e015998beeb946d20eac8)) (N 34847455 (nl 34847454 0x1a0d5ef58336e0b556159437bd0443261fecfa1c9063e9da242d7ba39fc8d73c503260462e7ecbe998990 0x845d6bd8de88359dfb0b5bd24905182524d39dc94bf2d18fbea396d9cd14512d16f0ff4bd43d83ad0a47) (nl 34847456 0x87dc0e16598b82d36642c69ab98dbb760dc31c42df51636fc55ca15eb034124c759214a1b86dbee97488 0x20e7a7f75b6fae5d011b18276b8be4e9eb5ec807497ec28a37867a1c3f181ea1603c63e3c1a1e38512990))) (N 34867608 (N 34847545 (L 0x845d6bd8e5b1bd58e8accffde119a2a59150c7314d7304662b8402ee42dab90acf2ab604b8d3c4ff0947) (nl 34847546 0x87dc0e165f9122cc44cc6ce1d363d6db69d6a804c02314ac431b262fa47548bdbc7d3e7888dcbe237388 0x20e7a7f75b6fae5d012298ec2a3effc6ae085f07d530b21921008573ae514ad894ca28028d9d49e105a34)) (N 34867610 (nl 34867609 0x104eab7be0825707ff05632f6f233e75752afd3465fd16b8d6873276195b063570f970f5a0fda7319b67 0x44ac81a1d581063ab9c765292dfe5d15a5c551858d68655cdaf1bd902146fe8c794798beeb946d20eac8) (nl 34887954 0x1a0f24d63e849f11df01beb6a8c379a96aa377a0c99e3967777df7a73b8bb3e20174595b1e9b4ddbcfb10 0x845d6bd8e71e9f0b7b4eda5fb587e4a086e0dfc5e4c8a1ca88398174c8a82b1473b8230307cd4edf48e7)))) (N 34889396 (N 34889305 (N 34887956 (L 0x87dc0e166221ec40e686452825ff6dcd829d24df7dc9f624d94e11532e72694fe700e6d7283fd29ab188) (nl 34889304 0x211f752cab3d566feae00649fd0363a179157bb4fc64166efff00ef3ccb10a03e46cdb4ac4ebc7aa0c918 0x84942b07772d673ff6c2827988b6a203d6264ee1677d5cbea3df0fe58bd655638dcc2eab3227b3d0ce67)) (N 34889394 (nl 34889306 0x8facc0275021c61e22a6968c0b0695b06589eb2d03d66768b3b883eb9cf02bcb31a962051c7ab5e4f5a8 0x22050a276c846fe114d92249371e102e6c3db032aaa8c7878417191b01920d95cebde10da3ce035ac26d4) (nl 34889395 0x84942b0775d753a88d4a98bdd18f44288fef9cf00c7309c90e174dc4c4e32d54ecf6fafbfc901c5f0947 0x8782860d5327f5df0c4ab2247d562f07f14951e02d427cc8dad0790ebc3ed337fd003e7888dcbe237388))) (N 39076820 (N 39076818 (L 0x2119e39e19ed9a7faf60114f887446f244affd56d5408094e5f5ad00ab50efcd90a9e17364fbed1af09b4) (nl 39076819 0x367337263693d51ecc853797b3189ffd72827a1d75e2ddc29ebe61c622838bb497a869329b87a1c14eb85a3 0x366e4b74e45c49cb99d1b7d44e68224c6713b93d730c9c92e1f9552b171d0db833ec9b8de30f1765016dc24)) (N 39078169 (nl 39078168 0x3674dabae29072f38a9e3a1d58ee241ef5fb5546874333fc42c3b47704263b5f18d6a83a221ba5ce6f0a938 0x36733726369307dfd812bc71dc112bdd66798446fa97171ce18e0968f78e9a4bacbc3a3052a10fdb6de18a3) (nl 39078170 0x366e4b74e45b7c8ca55f3cae7760ae2c5b0ac366f7c0d5ed24c8fccdec281c4f49006c8b9a28857f2096f24 0x3674dabae28e1bb5665d0e36876e357e408886991afe018359cad0fa634b9053542cd41238cdabe2e6da938))))) (N 39162144 (N 39118849 (N 39098598 (N 39078349 (L 0x367337263693b73048df2d804544c2ea19d72627ebfd14158f61a57b01e158ab54748f1c2deb242dbc69583) (nl 39078350 0x366e4b74e45c2bdd162badbce09445391162d8e7577a6cc7dbbf5a300da3214fe2c5404bbba7ec86c822904 0x3674dabae2905cf675dea958920d35f14d0f2b2ec37d9482b233cec56a37ba9c03bb068432a7403c592b7e0)) (N 39098600 (nl 39098599 0xd5e67a3ab0aabacb0b7587f086b5b8a2634e72fb735e1f1c0350d1db0c2b6779679d9c17a370579f8791 0xd5e4b3d20fc2da17fc270100ae861f95c6d3d237dc6e0bb131e1987230ffe41f580afac04290f6321ba8) (nl 39118848 0x2c5064c998f341fd84f5aa4a82c3559952e142770be6661712ed6e840877cd45690a79b470a9b03b11670 0xd5e67a3aa3c91ca6cb104a1c6449d7e1068ab822588dae779d2cb2883a2fc314560e895e246e82f6d791))) (N 39121556 (N 39121554 (L 0xd5e4b3d202e13bf3bbc1c32c8c1a3ed46a10175ec19d9b0ccbbd791f5f043fba467be806c38f21896ba8) (nl 39121555 0x8fae868e6d57e4acab379d9ca466e74e122baa9733013160087abc121c1914ceb4dad75e336d4723b191 0x8facc025cc7003f99be916accc374e4175b109d39c111df5370b82a940ed9174a5483606d28de5b645a8)) (N 39162055 (nl 39162054 0x2203414fee0a4c593fef088e7d4bcdcdb9b2aadf53a6feaa60f1773dfb03f17f0eb0cc4063e92bfecf6f8 0x8fae87146d983ea038884911072572e4388371d682f7cbc9f662b52913d5dda461034ff7a4afd1ffd21d) (nl 39162056 0x8facc0abccb064e064b3fe418702f306030473b93d85e87f3dfab28c0ac1ce8d1d3ffcf7957bcc926670 0x2205073b43b49b0defa0a5f35c72960e3a2a6b555ce5ecbfd724c296d7eea7499455f2cfc94e2566a9b20)))) (N 39380569 (N 39380562 (N 39162145 (L 0x87844cfa73062b3e7992a3df5a0baf36ee08ec9a17c58f82e23612aa66837d1922243762f83f000c87dd) (nl 39162146 0x87828691d21e517ea5be590fd9e92f58b889ee7cd253ac3829ce100d5d6f6e01de60e462e90afa9f1c30 0x2119e0b1f25e780a7cce019ead3fc37b29f2346fb52c63f718f6a024e828f0609cbb6a03bf8ecad2f05c4)) (N 39380564 (nl 39380563 0x3674db0a4a890ab25dc56d798013793d64033df38ad5c45c295675c9d50101dc264d43e5d305952a8bb85a3 0x3674db141169a47399c8d26c43d489f4eb58721ea0b7f2d15b8755c537e50336c0422a71349cc0d77272d90) (nl 39380568 0x3674dabae28f7264d90ef631631b2f680887a8b4ad749335614b709328ffac39213f7e12d8affaec55e3538 0x3674db0a4a880a23ac36298d8a4083efcc09b35e2574fc33ece494b98c15781e2d0241f1e666b89607b85a3))) (N 39381914 (N 39381912 (nl 39380570 0x3674db14116aa5024b58165839a77f428351fcb40618baf997f936d580d08cf4b98d2c65213b9d6bf672d90 0x3674dabae29072f38a9e3a1d58ee24b5a081334a12d55b5d9dbd51a371eb35f71a8a8006c54ed780d9e3538) (nl 39381913 0x3674db0a4a86b37e20ec363099e7fd293b6a384810b20aa082dc81092488f4faab9bc63364efe7bb035c671 0x3674db141168d734a55657466ccd15d4df4f7cd816467dcd8e401926a675c896a271f94d29ee39863272d90)) (N 39382009 (nl 39382008 0x3674dabae28ea525e49c7b0b8c13bb47fc7eb36e23031e31940433f497907199036f4ceece01739b15e3538 0x36689bb3238f61c7a52591e93ac8cabeb29828fa2dba6490e7e3d7c1838571a7df3b13fababb0344aae18a3) (nl 39382010 0x36689bbcea72bd114972d22763c6c2ef7528d842302881063655a43bdb0ace7fd2802952e090b4f6e272d90 0x36689b63bb988b0288b8f5ec830d686292580ed83ce5216a3c19bf09cc257782337d7cf484a3ef0bc5e3538)))))) (N 43936812 (N 39423956 (N 39402445 (N 39402354 (N 39402259 (L 0x44e905fd62cc7b798ea67d61255f5e05627f64da4ea1a3d3096308b151a5e3767d1051f447daed257771) (nl 39402260 0x44e831a7dd5828106c74fc0fe927143868282c240fe3658d0b7feb6f697de311fda1796ca7339edd5388 0x1a11174e66622487f161d9a11d1319b212773ddec70f4c5a7550f4a2a633d0761d5ef96776c51f32ba690)) (N 39402356 (nl 39402355 0x87dce26c02023deebc936842a917028098b4aa52b6207df95ad387d469daa6876045704930e0227f9e71 0x87dc0e16598b82d36642c69ab98dbb760dc31c42df51636fc55ca15eb03412529bda822dbe3375dfba88) (nl 39402444 0x20e7a7f75b6fae5d011b18276b8be4e9eb5ec807497ec28a37867a1c3f181ea1603c630f599200cf9d990 0x87dce26c092bc5a9aa34dc6e412b8d010531d3bab7a0b0cfc7b3f3e8dfa10c603f39517c49e070119d71))) (N 39422509 (N 39402446 (L 0x87dc0e165fa3614865bde9c01b474887923761cae9e0fbd6c46777438fe669a581216361ae056e1f2188) (nl 39422508 0x20e7a7f75b6fae5d012298ec2a3effc6ae085e2c8b091550860931d7f625e7ec85dbc8c00f0fe517c8c5b 0x44e905fd68e459ee8e21a08686efdf8d79c9b4ee0404ab01b9fbed7ebe310bec93f0c01c3a4cd6af0bb1)) (N 39423954 (nl 39422510 0x44e831a7b7578000d0db337216825a9bad4f7f6048f05593bece4a5df6025e263290479499a58866e7c8 0x1a110102b01a40fb2c8be3a5525d76941a5a9b267d008253d5813c82282b1fd0bfe0f27c66e1a1081ab10) (nl 39423955 0x87dce26c092bc5a9aa34dc6e413d243bead21f8fa05114b4624c610bca6fb26ca206eb3210ab99cccbb1 0x87dc0e16620b1e25bd5c248208cabd456ed17e3d428067a52c290ce492adc482d2e2fb9f7addac7787c8)))) (N 39445554 (N 39425306 (N 39425304 (L 0x20e791aba527cad03c45222ba0d7f990b3af1fb739378d7767909b614793edb10247b5ceb1be657749b10) (nl 39425305 0x8813a19a9aa76f90b84a8ee9e8c88c5f4a075b6ad1ab0928400f00e0289ca8b8fddaca22c3345ee36291 0x8facc0275021c61e22a6968c0b0695b06541a07f5e4287d8c50f1abdb6cec524fd213bd3be424d6c45a8)) (N 39425395 (nl 39425394 0x22034446b17b604058c51d82f8a0c42da4ccca2b476bc88d30689ddd44f8859dde2a950048a5ecabea6d4 0x8813a19a99515bf94ed2a52e31a12e8403d0a97976a0b632aa473ebf61a98100813be4b484e070119d71) (nl 39425396 0x8782860d5327f5df0c4ab2247d562f07f14951e02d427cc8dad0790ebc3ed33902a6f699e9056e1f2188 0x20e3dc49856db0c94e9dcb33296ac089f5bd2e3f28fec7bb0dfb9d33299b13d505b6330e2516e1a5389b4))) (N 39445645 (N 39445556 (nl 39445555 0x8813a19a9aa76f90b84a8ee9e8c88c5f4a075b6ad1ab0928400f00e0289ca8b8fddaca22c3345ee36291 0x8facc0275021c61e22a6968c0b0695b06589eb2d03d66768b3b883eb9cf02bcb31a962051c7ab5e4f5a8) (nl 39445644 0x22050a276c846fe114d92249371e102e6c3db032aaa8c7878417191b01920d95cebde10da3ce035ac26d4 0x8813a19a99515bf94ed2a52e31a12e8403d05cb4bdeca201115b66d0f0c00b89691f6a37ed9cc7719d71)) (N 39465896 (nl 39445646 0x8782860d5327f5df0c4ab2247d562f07f14951e02d427cc8dad0790ebc3ed33902a6f6897691900b9188 0x2119e39e19ed9a7faf60114f887446f244affd56d5408094e5f5ad00ab50efce86ba331b803ef854109b4) (nl 39465897 0x2119e39e32167a9492123cbbd2cddca1ab99178f5e13e7a8580480bd17b1d9711f9af4c71416dad2f0625 0x21153933da1902361a4adaeb900f32cc05079a92a35354980978f39d9bba100dab50caa7c044b920aa309))))) (N 43980116 (N 43958503 (N 43938252 (N 43936813 (L 0x3671933d17b0049988aa044844cd112b9afda5ad5f10ce5c4cd8f7cc033fbe251b2cb47fc9d6f23f06bd72d) (nl 43936814 0x366ca78bc578794655f68484e01c937a8f8ee4cd5c3a8d2c9009b555648622ec199131b1e9bdaa02b972d90 0x366ca78bc5787980b783baaad62812062ad69bf9497d5bca75949b17b20218955b3c85538dd0e4179ce3538)) (N 43938254 (nl 43938253 0x3671791c5dc32b3dfa3197d1eb4d9a0cd220e9e1f11abd0dd9d03111a6adf4565df6169d892c09c9f2bd72d 0x366c8d6b0b8b9feac77e180e869d1c5bc6b22901ee447bde1d00ee9b07f4591d5c5a93cfa912c18da572d90) (nl 43958502 0x366c8d6b0b8ba025290b4e347ca89ae761f9e02ddb874a7c028bd45d55704ec69e05e7714d25fba288e3538 0xf368d2b90df68482de8674d338d4010c2029c297fa6d539a1db4a431a458eed61c64209b5cafd3a57771))) (N 43958515 (N 43958504 (L 0xf3675d00e9548474eaf339505be2bb1c4484fec419d7d61224b3e65951f8dde5ced17f43fe8908594d88) (nl 43958514 0x2df804f7f4adfe4f522521b74d0b7224c0d0090096e4dfc195d2f8a15e3e6398d7383e2f0acca1a1e6090 0x44e905fee448ac961825de55ae9433b8772ec39b882e6bb52257b79a9f616348cbc023861dfdfdff9e71)) (N 43980114 (nl 43958516 0x44e831a7b8326dd25c0939acc81f94021d35b9a7144e19f2da33f0e35e98372c022d822ebfd732b37488 0x1a111758a1e9ef1110ae5f0e3745bc71f048f1408af822ddeb79799ada623403fa64a1bd307af272b3390) (nl 43980115 0x44adf759dcef831af4ccdbd0edc8ddef28a61aeebe45b37e04b7962659bd388f24459d5a895f690ccbb1 0x44ac81a1b84d830d0139a04e10d797ff4d01571addb035f60bb6d84e075d279ed6b2fc032b389dc0a1c8)))) (N 44000454 (N 43980206 (N 43980204 (L 0x223b3b26e5ef702a3da763246aa80ec9f945b90801f171cc11d640787dd945f360dc148fcb6a071a5f510) (nl 43980205 0x87dce26d8e215ce97978c92aef3f5cfbc8ca8831b660b967744cd39bd376f09f9c759d5a895f690ccbb1 0x87dc0e16620b1e25bd5c248208cabd456ed17e3d428067a52c290ce492adc482d2e2fc032b389dc0a1c8)) (N 43980295 (nl 43980294 0x20e791b5e06ae69d8ea304c5f5d900f3a01873b5a87d16a3afe7911c28323a63daff3397565e73ae96e10 0x87dce26d8ba7619000e9118ab9d87691c3cfb1f93403666e8b3eece6e53e74db8bb697f171fe4b919d71) (nl 43980296 0x87dc0e165f9122cc44cc6ce1d363d6db69d6a804c02314ac431b262fa47548bec223f69a13d780457388 0x20e791b5e06ae69d8eb5c49ac739653cedd7fceceff4c03912751647ac8383300aa9a978300325733cbb4))) (N 44000545 (N 44000456 (nl 44000455 0x87dce26d8e382b04a2a2e9d10c740d83dc962ed3f1aa47e72171d80a6f3b9572d6dbf5bb8dd011b0db71 0x87dc0e166221ec40e686452825ff6dcd829d24df7dc9f624d94e11532e7269560d4954642fa94664b188) (nl 44000544 0x211f7536e67be72dd40b42ba7cc19ef8f473683b0222a8e17c7d92e3aaefc9903065668e4308b8bd6ec18 0x87dce2f814e75e41a0a1d9a098d7cb7a851da24ee6b61e9b2fc7ed5f37e5174c2641e8f171fe4b919d71)) (N 44001894 (nl 44000546 0x87dc0ea0e8d126711fff71180a7044c2eae6441b8ab5dc658ddae996e121bc9569ec2c9a13d780457388 0x211f7536e67be72dd40785080774f93b0e9283ed6bd0f2840e817882d17b52f9fd79184ca0f25a8214bb4) (nl 44001895 0x8813a19c1bf174d7e769d4073a1578840b5861c03e48d4bf18932c6e18751c6b7b3997f171fe4b919d71 0x8812cd44efdb36142b4d2f5e53a0d8cdb15f57cbca6882fcd06f65b6d7abf04eb1a6f69a13d780457388)))))))

set_option maxRecDepth 200000 in
private def T_R2_S2 : WTree := N 185643872 (N 120284979 (N 61964977 (N 36449970 (N 23562876 (N 10934976 (N 10934970 (N 10934966 (nl 10934965 0x52408545e65f0bad4337f9c0e6fe34d9ecd83e8864e24f6d81ed320f039b630a37821c0cd2beb786af64 0x6c7f1b74d936f6a98d9b0a54674bea9cd472f51e6ae470b95903c7bf6579923fee842942ca2f9d3e4394) (nl 10934967 0x86bdb1a3cc0ee1a5d7fe1ae88d3fe16d760e5cdf4807f549761a5a2551e705e520816c2c6b5e59a1b928 0x8a3d81cde560cbdc94d7e0d8c001de8d50b38f771a3d438a925274dccfc1c3e430446557bd265e661dc4)) (N 10934972 (nl 10934971 0x8ff73c53034cfb17c094ca69ab6f68fb9abb83faf1950cd661001af4113129c26e475cdf9a12c5692ce 0x3d45e1a9b822395e0dedb8932e3176b66d3d6ae493be6a3975481484d78eab88ac8d600e2f2724fed33a) (nl 10934973 0x86c6e69e9bd1a1f8d52a3d4a4a389b8527a32c340a40ee7e0d3d86e1bb203da4bdc70a45a2a8f7cdb642 0x8a787f76454e14976bccaec23ea5b63d4159c92bd580eacb9470b26a529ed163eb07b252024d51ac770a))) (N 23562870 (N 10934978 (nl 10934977 0x5a719bbdb4cf40cdeeb96dd69d486280653e746791d1dacd075a3b92aa2e366d4e52643b5a2db9f4a6db5 0x5c158520a579015962846ee99266e8447dd88a1506c10a8bb0fbfe1a1154c89096822fc71300f74832d41) (nl 10934979 0x5db96e83b33dd4d4472acc01e48e122a8727320125c6e7386bc5d74557e6b062ceac25010bd904be9af71 0x9c0bd2f5f67924c2f42209e21ee9889c73ce3b85e2fd115162024cc244c93347b0a099dabb7c9f25e5737)) (N 23562872 (nl 23562871 0x1adf405d5c145605aed94800587661fe79e3474ac3c646d792876364c11b4eb748a03a592bcdc2cd1d172 0x1c8329c04b41d4b5737f790999c304b9ef061ca155b809444311200e96f25492dac431e6c49bf2b7d8ae6) (nl 23562873 0x211cc8330baaad9f0da8301cb52fffe001136b6a4f0cfb33c7c7d4d5b3b35a3bf80fb19b93c3b9cd9fc48 0x41f2d9c7aacb9cff9df741ff3b4528e5d4a31afc6ff2c55ded84cf988fb367863bbff63238b8d47f25ac078)))) (N 23570976 (N 23570970 (N 23562878 (nl 23562877 0x1ae00763da6a14f8f11e0b99249e39815249d3573dd169bf03eaf6c5f1a27ad391689c56afa45ec327513 0x1c83f0c6c99793a8b5c43ca265eadb8170cb59b24d3580aa6add29e1eb22e840d7bbad2290ce098e4c14f) (nl 23562879 0x211d8f3960edfb0d53df62729ff21354eef4cda33e917bb78480436d46958beb8136e0ff77679c4edb37f 0x41f2da5aef365accfb7fb9d67119b2afa68e0c4f14080ddbf2cd6ceef68fdac5bd5a33c0fc29bb102533dc3)) (N 23570972 (nl 23570971 0x1ace24e2c1f246c9ea6be2898bab308ee8d4500b5ee5c8061738c7c2a7a782a766a082a5a6e34632684ca 0x1c720e45b11fc579af1d3b383134a76bd86f1ef93feeb34a70bcd8089851f12d8516433bc97072600d33a) (nl 23570973 0x210a1e94fedefc77f9b3dbe2b0e23328c10114c51604fcff24e7b905e2a5741e30ad8ce6cee1c6e8d1242 0x41f2ccb75928672ef93a68e626f8e6ed378d301c4e614ac18fa873e617331a2cd74980164a6f35fc68a7e0c))) (N 36449964 (N 23570978 (nl 23570977 0x1dc0f129df6c6a82388cb0ff2b0fae5a96b9e13a1d4a4b1aeece64b97b7cd8a398fff6721f53722c54ff1 0x1f64da8cce99e931fd3e082fa3e74e6f79c28bbffb7a4dd31703fcbc3d6848e68473a22ea76fbaabdbf13) (nl 23570979 0x2108c3ef94b4f65cce4b2d9b05dbe975d6b7b316ff55adb0cde9bf6392967ada047e338b851ef05b0e32f 0x41f2c731f4fbdce25f888fcc0dee78e57f786ee2467cec2aac0fc27224719df083813e54a14e7530ae5dd87)) (N 36449966 (nl 36449965 0x23030c4bcf1762f6a1b44a8e70b56a4d787f4ab186390dc95f074cb0f8c0bf155946fafe2457eeb576e4 0x3d41a27ac1ef4df2ec175b21f1032010601a01478c3b2f15361de2616aa9895c15ef4b888a3ab3e600a8) (nl 36449967 0x8507b999af03c5203c2d94b0577449a371ad529258b94b868501598395424c038ee569fc4b8065b32714 0x8bfd656fb540c05783858bb5f45862c552d8d68a131738fab52affcd80b3eaea84e40f8b27c4318e8b44))))) (N 49085970 (N 49077870 (N 36449976 (N 36449972 (nl 36449971 0x8ff73c53034cfb17c094ca69ab6f6ac5134e601180a5f753d43aac1a4350a276e94bdaf2b8639f30c58 0x3d45e1a9b822395e0dedb8932e31767d3e2b0f61be5fe142a7a239822fff89e433bed47eccda42f91b64) (nl 36449973 0x86c6e69e9bd1a1f8d52a3d4a4a389bbe56b587b6dd67952b89595e72d522fab75901f3172e4db9992794 0x8a787f763d92e1f5687ed862f16ec0bf501575c0b1af5f4962d8bc83b069b9b909edcbc35af9417a7e94)) (N 36449978 (nl 36449977 0x4cc657ebfc73030f66f442f1222b7a1c13315d784c014f7f2f75e96e21f830cd671ac5ad27b319f4a6db5 0x4e6a414eeba081bf2b9a73fa62d3bd4467721282e7e802ea93e245b0f423fc37152fa795fc70103e22ad7) (nl 36449979 0x5db95fa68ee01df93b526688c3bf38b3ab706a5927c1d5a7bbf679eb340ef67ca4b5519bee7eaeab19307 0x9c0bc06188bf47ba6b868cbe3fedac05541dd7775ca966e60baacdbfa135b33c8e16238be7e324c5e5737))) (N 49077876 (N 49077872 (nl 49077871 0x193b5af5a7f6433ed27b8a27cb464d3cb5397069c1edeb8878fe2ba3bd87953e55534df4903ddc625d8c4 0x1f41356fe7f570d49e7d27baf8c5cbe11268a8d24fa145d6744e853e2a34e72346dc4a4db5b6fcf0c0910) (nl 49077873 0x20e51ed2d85a798507491039163e771a13ddbfa3acf8a47e60917164d49ef2f0a23f4b828e5155f622a72 0x41f621927a3160ea047c24c81fe77b820d2c43b419481ee6ee66a675491076a93aaca82152a549ae9f716a2)) (N 49077878 (nl 49077877 0x1ae00763d92df76554831deffb1e5126d97094c5de5f50a5dd70e67ee4a5fc570ee64f19faa45ec327513 0x1c83f0c6c85b761519294ef93c627bb8650c7837c03ceb540c384062fef164ab90e03fbb880b3eb149779) (nl 49077879 0x211d8f3960edfb0d53df62729ffa8ac381def537467135edbb95c63824bd627442d46a679fa81d644d9a9 0x41f2da5aef365accfb7fb9d67119b2afa68e07ca692db49df9ce825863b178af52f6eb3e9913d7899da8dc3)))) (N 61964964 (N 49085976 (N 49085972 (nl 49085971 0x192a3f7b0dd434030e1963b0b0281690e9e6dc50c77373ecd3138b1bea05547a28de684d6af6b84ba5a54 0x1f32e69b829e51da029250f4346e1096e3ec731784e3ef0fc94bda7b6cc49ced787783cd0937857f27764) (nl 49085973 0x20d6cffe73035a8a6bbbf41fe2b32f1846e107f13e201ed873bed67d1289c98da2e21cc7250ca08a52794 0x41f61482288e2b195fb9d80cc69ebb39f11737f8ac36c3dda1a798da64af2f516894410363a807470588596)) (N 49085978 (nl 49085977 0x1acd199a3d3784f1a354be76cf0db72669f195e1b935e6f4494b752a96445a16e781aa848dc9f125d69f1 0x1c7102fd2c6503a1680615a747dcdfccba1018d38f862f763a6b91d68788614ac84782aa9b73004e27f3d) (nl 49085979 0x2108c0384b9d88a60b55143cbdb0aa89d34729c1ac48d0285cb6cd554205ca6ebedbbc1f454f8ebb0e16d 0x41f2c731f4fbdce25f888fcc0dee78e57f786ee2472b9d06b9e4f70152bc8de0626a68a487168d118466987))) (N 61964970 (N 61964966 (nl 61964965 0x9002a6217d3892691ba3fe7e5ee0b62a684c3753b3339849785dd28170cf6513f21bd40b034d3097228 0x3d4698469b7e6040460dfa90a0c7b13c21b49d73a5d9aca7e57561b240dc4c1c03b324b67b0bd8fde864) (nl 61964967 0x86c79d3b7f2d06408beb59c5ecc903c4f94395377b44f06ed4c958c70e57267601af61dcbb4d096d2294 0x8a7931d3f1f72b40061ff0c6c28b091dc70e6c4f879c4322dd682db133bda3731e90c76b9790d54886c4)) (N 61964972 (nl 61964971 0x230291237d315ea10474d6050945f19116cc8dc74652e8612d060407adfd3ef7fbc6ac1c30fa58b0a9e4 0x3d4127527009499d4ed7e6988993a753fe67445d4c5509ad041c99b8701b1093d4ae4d4cc0601acf9ad8) (N 61964973 (L 0x85073e715d1f45ffa1ac6b2a9010761e62df3b47d7d0cb3ee5fabe2a1f718515cca66cc3ddd6f110a014) (nl 61964976 0x8bfcee869694fad3d1a52220e1cf093b1a7d4fcf2cb80be33fa01c9e59b162f244cd85700a8278f1f714 0x4cc645578d819d3d982c92550bb06b977c7d120ca533552dbe94777365d2348a61bc4384ad5319f4a6db5))))))) (N 80068478 (N 74600977 (N 74592877 (N 74592871 (N 61964979 (nl 61964978 0x4e6a2eba7e2b5b5a50bffc8994a5daba1e9d0a54c1283c0bb4633ecebeeb19b7fde23bfc03e7a5fb82ad7 0x5db95fa68ee01df93b526688c3bf38b3ab706a5927c1d5a7bbf679eb340ef67ca4b5519bee7eaeab19307) (nl 74592870 0x9c0bc0618903fbef5db24305788f15b3e274b0321e1ce3634080aaeee8e5354d4cbdd3c38cdb2465e5737 0x1939812cc0cb1f5467b7c0b9f4aa312c22dfb4627749b0e16323bd86a10ca65fcce1282b74877afe89790)) (N 74592873 (nl 74592872 0x1f40e9ca7373eed5834b74b5bde91f39a89814f490c02dc1dce21a9a6e7372fc263d6cbf9cc29a7026744 0x20e4d32d63dd8bb4935a791fc664bcf2e0b8c4dced2e7c0253188abcc1a146033f8e2518b573180f5a2f2) (nl 74592876 0x41f621927a315c55d5d4e0ec5e8d345f5d391543de3290ddcfd389f780b9979c38199d1e458d774c94da522 0x1ade2d9af33ef072d78c5c73b2fdc365f4f0a904f75d70142a2a89689d712c63edfd2476d1dafec327513))) (N 74600971 (N 74592879 (nl 74592878 0x1c8216fde26c6f229c328d7cf441edf7808c8c76d93b0ad0960d17bf9f821ce16799795b880b3eb14c14f 0x210194b68d07697c67eb6111fe9f0bb47207f0372e10addb70eec889f69bbfeeb4d205500ecedaaedb37f) (nl 74600970 0x41f2da5aef365accfb7fb9d67119b2afa68e07ca692db49df9ce825863b178af52f6eb3dc4abc7a6e833dc3 0x1929f3d59952b203f2f2d850d9883e0afbf3aba3a52397e1a7bcbc6e2a0de35f3721d9b42638d6daa05e4)) (N 74600973 (nl 74600972 0x1f2e402c66a83dae6efae3725cf7b1c747d48e1a39d69c7da3c12188a98b3599a5e77893844456596e8d4 0x20d2298f5711da8d7f66e4bb315ae19d2adc2c0d19fb79fb3ed3b1b42f2777bcf071411e3aa4e28b2a014) (nl 74600976 0x41f61482288e2685311294310544741741240988712135d3ba1029782808b6e041c29c27babd9f89065fe16 0x1acd122baac48d57e05a505f2a5ce697855b829b30f5a3d00cfde603ab84658deb789649392a122c54ff1)))) (N 78237877 (N 78237871 (N 74600979 (nl 74600978 0x1c70fb8e9b7245c77eb4d00b635098b77c8ac8fa3694f982f8b41331bad0cb204afbff8e1616d8055d913 0x2108c0384b9d88a60b55143cbdb0aa89d347249e5fa7f600fa52e2a629c0ae521129c033d8dc922dae32f) (nl 78237870 0x41f2d525424fbf20b54fbfbfa646e545b8ed9e540d0441468f846888617e0484155908a48716ad25e79dd87 0x1adf405d5a941c45d524f95d60d99c4b88af2596c8d69fe1356524210f3ae018bfac8e6c8bcdc2cd1d172)) (N 78237873 (nl 78237872 0x1c8329c04a05b7bd85b271180b47766615bbf5aad4508e7eb01fe2f5a10fade50422866724cc9117d8ae6 0x211cc832fac119196dca4e940fbc642a8d6ad140b2cca8f06d6fe4c39eb993b6903f7a2f53f4582d9fc48) (nl 78237876 0x41f2d9c7aacb9cff9df741ff3b4528e5d4a31afc6ff2c55ded84cf988fb367863bbff63238b8d47f25ac078 0x1ae00763da6a14f8f11e0b9924a6b0efe533faeb45b123f53b007010bf81eec7a223b06a0fa45ec327513))) (N 80068471 (N 78237879 (nl 78237878 0x1c83f0c6c99793a8b5c43ca265eadb8170cb59b24d3580aa6add3361fb6b4ad5889e21a2f0fea7ee4c14f 0x211d8f3960edfb0d53df62729ffa8ac381def537467135edbb95c63824bd627442d4699337983aaedb37f) (nl 80068470 0x41f2da5aef365accfb7fb9d67119b2afa68e0c4f14080ddbf2cd6ceef68fdac5bd5a33c0fc29bb102533dc3 0x1ace24e2d89aeab03831ef06400d2622dd276ce87314ab18fdf45d8eda34332d2c2ca1e74afc73b8684ca)) (N 80068473 (nl 80068472 0x1c720e45c948a31fd6979657dd3dad1fa6698f1f5d4071cd21370b3f31b4f58a41530f4d2dba3e460d33a 0x210a1e94edf580a9c4c1fb606b86413950d279267637256e2a7fc55feb98a59c0ef9f2a179554b85f1242) (N 80068476 (L 0x41f2c810ea1d5aa2fd2057ec04930f3847142362443f22b163b1fecd02d3a9a32eb0dd2dd20e2bb129a7e0c) (nl 80068477 0x1acd122baac48d57e04f2ac0707f22abdc699aac7f52b727568b7142158d8aa037338cbd6131fd6c54ff1 0x1c70fb8e9b7245c77eb4d093e0fdd2e4c488447c42169e8f45f4b0693a2377ba82ac3e1047a0590bdbf13)))))) (N 103639472 (N 103631372 (N 80189978 (N 80189976 (nl 80068479 0x2108c0384b9d8941ba22f9f458bd7bff05bbe445b7d9eab9286a79bb3854a2444b30fc1f454f8ebb0e32f 0x41f2c731f4fbdce25f888fcc2768eb26f7c8db763d26eea21a2bc176034210f26974a3a49c725a65e79dddb) (nl 80189977 0x4cc645578d819acedc974269cf46bcbe3481f83ba33c641b2c734107361b7d1f27af7a713c5205920cd6b 0x4e6a2eba7e2b5b5a5062437cc46f76e93c97003675e3881db6e53d2b3a47b61eb382cb27370bdb618519d)) (N 103631370 (nl 80189979 0x5db95fa68ee0ddc0ec8840a6587509d5409755b8b024edaef1e28b94dfaf0c0fee60415a120449531ddcd 0x9c0bc0618903fbef5db28263df4da23ac5141ebd3c165d102bef9aff7c47110eca2052d2e5edfdbb89823) (nl 103631371 0x193a6b8bb07e81f69cd4de91e88bb194de18aebb05770f25fb45081e947ed1c9067e493bdc2306db750cc 0x1f41d42963275177b86887e3e042146c28aa843ba10b1061b92f4f090c535f7995b5914279df566935910))) (N 103631378 (N 103631376 (nl 103631373 0x20e5bd8c5390edbb19a9a6964db0ffc05043ceae4d052ddd54eb5e7750c5ebe0bc15f120005a4cb922370 0x9be51dc7a278d21f0393db1f0f84dde21c98e4b2e15eb0cf68ba11aade8d1687be56ce61ce3bfc34e5fa0) (nl 103631377 0x1ade35096c08d0a699635317e9b2ee9bc2a0c94b79211c0da96712048d9ab2fedef17a5cf0e6ff0510443 0x1c821e6c5b364f565e0984212aff909be192aa21545ed6ae61cf3914d6c07c9e211601e823bfb0a10ef65)) (N 103639470 (nl 103631379 0x21019c25301fd8c8c26ac9f1c45abf5527e3e61e41d5001a4072f64d196335c02d258f5002a14e9d7cd6d 0x9c00d094eabcaa56a7dc5095fca05a3a8a869b738e503193d4887937560443ab0f7f68e23fdb1c3e31a95) (nl 103639471 0x192ade34890614a62804c3d997a45f1c002d3c73861c45e40c0cfc22b6c2577347895cd54700bb2c30c58 0x1f3335f84037422b8f880108a82c34dc6f0fa3302dab3cc3af1542d1ee7718f40cd9103b66526f7fb1b64)))) (N 120284966 (N 103639478 (N 103639476 (nl 103639473 0x20d71f5b30a0de6ef126dc88cb38e5271b7bf5d2ad7575c0a55a14ff5a9608b82062c445f2c48cac72794 0x9bdadaa419ecb8433cd03fda35c1101161ec89335c620e3f884c8e82b6637caf1d2faf9e663c90c322c94) (nl 103639477 0x1acd199a250ea74b7bda635722fc3a04090cfe2794046e3b61bbd2293f4a445acb6c3ee029b0c39fd6a99 0x1c7102fd143c25fb408bba879bd3da18ec15a8ad723470f3c31f028c3644ac906e7d44c44eb452c827f3d)) (N 120284964 (nl 103639479 0x2108c3efa59e8a3b9ac79637a93f57b5bbfe7e84a815d2b16f87698ad4984a4f763b6be5cadfc362fc96d 0x9c0cab04233546c4b65f79f851108c70b78127e6cd8de1000a33f504d91f39194acdbc99de43f526bf495) (nl 120284965 0x9002a621391b92e3588b425dd5303e582bb66d68e2a3180308b765c47756ae86a222041ad1872e6ccb4 0x3d4698469b7e6040460dfa90a0c7b1375dc86b28bf1e7e4efa5285a940e7270ae0fb87b777ef811a4ace))) (N 120284972 (N 120284970 (nl 120284967 0x86c79d3b7f2cebd776b4617b9f2e9fe809626c8990ed1a6f0edf65e0dff852c5e2ad111311472eda54fe 0x8a7931d3f1f4d63bf767041c2bac5faaf3801d5cd75c7829cb0037d009cd32a87c2f254e70c0b6bbabfe) (nl 120284971 0x8ff78045f2d735d35a4bc6d8236d5f517237e96634becc4e98a7eeed64cab6aef5b8bcdf9a12c5692ce 0x3d45e5e8eed53621d1fe0198bb482ff34067379c3d5fa6078310b91f8f61bc9618f8760e2f2724fed33a)) (N 120284976 (nl 120284973 0x86c6eaddcac8a60676d069c34412720aad7b4d7501eee7e80a32a1a454b9a336073a2045a2a8f7cdb642 0x8a787f76454ba52a47dcc9cd5a2ca8ed7dea518b3ab9f6f74aa89eaed92e8487ac81b252024d51ac770a) (N 120284977 (L 0x5a719bbdb4cf433ca9934ba8393b102e0b4b12123fa1321631730c2c9df44fe685e1795b1cac15ee43d41) (nl 120284978 0x5c158520a57901596226b5dcc230848ca06a87fff847b671882dfb9930b83dc7c20dd313600fcfdb3f341 0x5db96e83b33e949bf860a6eb4cd5ef0e9fb2bd14a0dc6bbe6b2e151f4415fe1c4cade6ec85c22669faf71)))))))) (N 156362376 (N 132920979 (N 129154479 (N 129146379 (N 129146373 (N 129146371 (nl 129146370 0x9c0bd2f5f67924c2f42249d964559df538f921d79fa39f774b0237e33e9bc17305bcc654b87229483f151 0x193a6f42f995f0490e98d0f74fe49dfcc444bfd5de94ffb25dc94105cf90569af0f8a5c85ea3f476fe790) (nl 129146372 0x1f41d7e0ac3ebfca2a2c84f319238c0a49fd2067f80b7c9074f2ed159b9c7756d2ea315ec2b3a4e93df4c 0x20e5c1439ca3c743355ca20200827496aa089f03697c64aabae271b5869a76466a8f015e4d702ed259bf0)) (N 129146377 (nl 129146376 0x9be5217eeb8baba71f4618bbfd71b05af2c3f24a7d58934930c88a635b52ba13023cf428b6699a2a4ee20 0x1ae012899c0746b738d1a140dda37e4fb4b37d9d7be798f7aa5dd58e7f2cf48064598fb9d817c66f14a43) (nl 129146378 0x1c83fbec8cb4ff26d72c20ed16955d7157c3a7bb59f4b4d33418e9a02fd828db37cf3b8813c589370d33b 0x211d9a5f4d1dd810715424db3ea6035d44919175f430caabc1a5e184639fa95888948fa01e254be64fbef))) (N 129154473 (N 129154471 (nl 129154470 0x9c1ccecf07baa99e56c5ab7f76ebbdabd66afe1d0d11465797f2d8b6e4eaf9b70bb678df4e8cfd5b8430b 0x192ae1ebd21d82f899d3e88e34c2aadb9d5d3bd079adee1c33e6362609aee3d425c366228353c0db2a9e4) (nl 129154472 0x1f2e8f8924412dfffbf09386d0b5d60cd2f7be32e29dea31898a89dec750f65b97726d1b604e5939f9ad8 0x20d278ec14a63579077daf94a8cda264013db5004fb0abe72e1a306873a0b655a9dde89d085ccead4a014)) (N 129154477 (nl 129154476 0x9bd63434fdf20f4d532712e613560c1c7aad154a5538983fc3ef2b93745a53e6765bfcc97bd4d2c3fa514 0x1dc0f129c5c3531c37692cdb413d5c72980a05b9a8789dd12b081bda3678e3169cfe3eb83510e4a655099) (nl 129154478 0x1f64da8cb6710b8bd5c3ac877a310e928f394c18ae17f3844febd9f46d53d321fd2f4d2769278c1f5d913 0x2108c3efa59e8a3b9ac79637a93f57b5bbfe7e84a815698636ef4dd854a64cff71e77e2b6b6ce3764cadb)))) (N 132791379 (N 132791373 (N 132791371 (nl 132791370 0x9c0cab04233546c4b65f79f85110abd9e6b7df3899f3348ed7b5949dfbf09d88fa634dcb5525cd5cbe10b 0x1ae02e73935eed3a7c06099abc0b91ad972a09762842347bf8f52e550bf2662d03bc75a07d0d2f8afe678) (nl 132791372 0x1c8417d6840ca5aa1a608946f4fd71318321c0e7da64196075cb79380c46df928243f09f2464e97ad8ae6 0x211db64944757e93b489405a106a6cb0a27876ddb6584a025fd8a75144c914c97408f7bbefdc30909f546)) (N 132791377 (nl 132791376 0x9c1d1684935d62f798fe54f9a087fb49393313857e175a91575a5e597f62fff0ab7323a7f1a57605ab976 0x1ae012899c0746b738d1adf1598b19bbc2c72ea0270c7b6aec32f378fdf46f01fcbc1a5d00e1266f14a43) (nl 132791378 0x1c83fbec8cb4ff26d72c2d9d927cf8dd65d758be0519973838d2d317c6da1b33d88f61e823bfb0a11193b 0x211d9a5f4d1dd8107154e4b0ade9f4bece159c07b5221fdcf64734618e77d710cac58e7b9a916be64fbef))) (N 132920973 (N 132920971 (nl 132920970 0x9c1ccecf07baaa3a0594510c813c80829263c85626349a742e3c293f55269c6ab15b6c4812d339e8e430b 0x1adc2355ef9a948420c9d399c50ba3b8476c81443f2cf3a7e5c5d3520eaa01f93963a40332740054ae84a) (nl 132920972 0x1c800cb8e0484cf3bf2f7aeb62e1d09d10ff9c620c1773b7425f581c809512d35abef9afd6a872600d33a 0x21181d082e0783f209c61b95e1e9b671f9790bb8fe2b52ec959b64d862070060d135865836dd11717de42)) (N 132920977 (nl 132920976 0x9c17cce42d77aeee793fcc84d7eb4763c77847b3841bdbcb3cb7d0d26b7e0f04fad8941413793348a69ae 0x1dc0f129ddec30c25ed8625c33689e3abd128df2718927c6cf78ef2bbacec71f25865dee4fc35c9ed5099) (nl 132920978 0x1f64da8ccd5dcf7c13524eded40bd90f77e9b9b2cc47073118a2d3a087e390b0a7785ba4ef3a251e5bf13 0x2108c3ef94b4f65cce4b2dcdfac06c667790db02f5f8e47122510e5865c5b1da67641a0b855f19217cb2f))))) (N 146528979 (N 146528967 (N 133042479 (N 133042477 (nl 133042476 0x9c0cab0423354def888a54e19d71cc805dba76a8183e7b2bbf6a8816f81322b47a13fba077b432ee5dd87 0x4cc645578d819acedc974269cf46bcbe3481f83ba33ccd4532bba1701dc166e874e962654acd31a652811) (nl 133042478 0x4e6a2eba7e2b5b5a5062437cc46f71b175062e92635439186818b445001d2465d5235d6629d368690e587 0x5dc2ac84c6cc447d56178bd8e88c1a74f6a5972f07ed0650eb8c6c643cf622ac4efff84bd25bd023335b7)) (N 146528965 (nl 146528964 0x9c19b3aedca1826a19e31da30c441d8128d7e644f676c4ec5beb862abbf3d5c374cf0ee7b629ad907f9e7 0x9176335b3808647fc6f584c106a7e110436b45d8843b408eb78f6bf35478c40396430a6513cad90e6af) (nl 146528966 0x3d592bfede244e66ac1b56698c5aecdc1b5f488b4ac68c29b5b8e6241a69e8e69c9497f54e5100dbaf0f 0x366a434d3357b123ec79be0a731c2a2bd9f5fa57310e79cdce3605006bd9d19bc395425b5d695f73444b07f))) (N 146528973 (N 146528971 (nl 146528970 0x8a73c840d2a21908ebc0a1e32e1a5ea8a718a4d31457100863bc2dacf09d1dc42b9f6d354a6c2635f8af 0x918b63f2df27141d327ea5b8282293d16f96348265523890c05c02555975e979ce518753d6c2316c16c) (nl 146528972 0x3d5a4393c71f5df4537250fcd4131906c14268d4162077a6d126d255fdbfe918e9b368ac3190ab6d8b94 0x366a435e68b35172109e9065849f3544e0dbc1218a91dac04b110a30c30a930b3ee0fc347d81c0ef8eaf03c)) (N 146528977 (nl 146528976 0x8a91bd48ed081844782d9fd9802d375fc98a4d928e2c71dc45dc0adbf880f9d341daf70bd15d8727a29e 0x914880cf398ce5bd3d01c095fd92ca145b8f5b55befe17a7ccf751de7e3665befb21e7ff19957e6aef8) (nl 146528978 0x3d577a1cf58e905c30bf26b4c6d7b7e0757dc19cdf99ff7b6ab923f84d8a392e2075979c4d84b4157920 0x366a42d8a26c0619799f04f725465241924cff7e01e9a4d2f7c0c84af848f780463ad2ef607808f93279fc8)))) (N 147622473 (N 147622467 (N 147622465 (nl 147622464 0x8a8d8f16b2a93ef1dd24d0565d5c4e380fc206780c9a56aa2195df3e8ab77de9cc03f2f01d56c3862c9e 0x9002a621391b92e3588b425dd5303e0becf348ba843f802c3fc5b9ddc94eb8dfa821c0e03e6e29dc57e) (nl 147622466 0x3d4698469b7e6040460dfa90a0c7b140e5a0cfbe8e675d0be0bbfefbfb766be54aac7e0a12209a4000f8 0x86c79da3ab1af8639c0a31dffcad80c60c700ac7e6a129f952faf668a48bb37d030fbd7e4dbe35eee600)) (N 147622471 (nl 147622470 0x8a7931d3f9afff230dd67f01c8163ded9115c3fdc5272fc9ac01f5ab3f56452b70054f8aa614c6eda4c8 0x8ff78045f2d735d35a4bc6d8236d5f517237e96634becc4e98a7eeed64cab6aef5b8bcdf9a12c5692ce) (nl 147622472 0x3d45e5e8e71a0d3abb8e86b31ede51abdee55eb069aeb4ea357fe085eef82ab8b582760e2f2724fed33a 0x86c6eb45f6b69e6ad6107cab8ec3ebc5f94498555c33f126f1a19f6c3e63f2d93f8c2045a2a8f7cdb642))) (N 147622479 (N 147622477 (nl 147622476 0x8a787f76454ba52a47dcc9cd5a2ca8ed7dea518b3ab9f6f74aa89eaed92e8487ac81b252024d51ac770a 0x4cc657ebfaf6c1cf669d589f08b7d9c22df3eaaea93f63543499e78da8178f2f5b8edcc988cc76ce4700b) (nl 147622478 0x4e6a414eeba081bf2b9a73fa680679d078535d9d5d2d9f1d5dd90ac23d53ee1e829545d3af50806045cb3 0x5dc2c2d07d599d3e1beade5b0fd284ec0049f8cbd7e9af46405265062c0c4e3dc4ac61932aa762fdcb0e3)) (N 156362371 (nl 156362370 0x9c19d169255cf3c64a678b401f63d46c414db6d9c958f2d6d65fe4a81d0ad56f923e52fcb51ce5a8da41b 0x193a6f42f995f0490e98d0f74fe49dfcc444bfd5de94ffb25dc94105cf90569af0f8a4f3f69411c189790) (N 156362372 (L 0x1f41d7e0ac3ebfca2a2c84f319238c0a49fd2067f80b7c9074f2ed159b9c7756d2ea315ec2b3a4e93df4c) (nl 156362373 0x20e5c1439ca85ca93a3b895d219f296a74d4694097a61f020d9a543579da3a4f9f18e15e4d702ed259bf0 0x9be5217eeb8b9eaa2e8672e1d7a723703ab712e399c911d2aaa07597a40aaa939f9769944e59b774d9e20))))))) (N 160258471 (N 158306376 (N 156370476 (N 156370470 (N 156362378 (nl 156362377 0x193c410a1547666956a2ebc9e82bc21c3dcf792c9e3077240deddf67ec73d4b59d27acdd0b70768c60c59 0x1f41cc2797f1bfd9d2c844ec41928509c3631f704d24dd4f3089f25be0c68c7b677731262c711acc55127) (nl 156362379 0x20e5b58a885b63d89967cc4f625b44e40c442731f35f3d1828b733bcd58ae2521a86c91e3b3378106d92f 0x9be4e9fa42f82dab1ef008e0e1304682cc2388e1dc533c17b1bca6627a61776f1508e5bb90d833ed6c30b)) (N 156370472 (nl 156370471 0x192ae1ebd21d82f899d3e88e34c2aadb9d5d3bd079adee1c33e6362609aee3d446783d26b4b3191f6a9e4 0x1f37e3d5ee5c32fc06a768a8f16582e84dccc13428e4999299bc7845a5bbc6bb1067441f91adb17e39ad8) (nl 156370473 0x20dbcd38dec5cfdb171369f1c5c8b2652386735ddef6c3d09dfdf62b2d00d1b0f1fe7d7d085ccead4a014 0x9bdfd7de85a5f79dfa13f24281f95052c89868eecdd14a6da1290ddf4a7456fd991673097e81f3e65f714))) (N 158306370 (N 156370478 (nl 156370477 0x19296befba4803a16b80135297c842b2c0383fbccc6c5c523785804f47319eae8dfc87f10c9bf2ba20be5 0x1f366dd9d6cacfd1156cf4672289cb163e9036eef7cd4de2087da2e4d28e362255a488d642496e30936ff) (nl 156370479 0x20da573cc73473cfdc6975acb5d670f3c59a51949c8f8979fe4e925c3e5ab632fa3f2e31633de680a2f2f 0x9bde42088de296545599c9125c5ef3d27b8ccb1629ebb70a07001ce40db672c8890139eb4b288bf9c610b)) (N 158306372 (nl 158306371 0x193c490be07cf8073c43396b5863dcb4de3f140fb3626e833e10e99304d88dcc2448e93bdc2306db750cc 0x1f41d42963275177b86887e3e042146c28aa843ba10b1061b92f4f090c535f7995b5914279df566935910) (nl 158306373 0x20e5bd8c5390eef27745720583caa2aab52d43b6642762feec52b7433d639b8bd4c07120005a4cb922370 0x9be51dc7bbabd2f23dc6555d696da1e2e231b55d5408ff878c6b6783c028c5b8afc9713c6e3bfc34e5fa0)))) (N 158435976 (N 158435970 (N 158306378 (nl 158306377 0x1ae012899c0746b738d1adf15993915f595505accbd286aa27863192f6da03afb3de90d710e6ff05a1499 0x1c83fbec8b78e1933a913ff468f499145a187743782104f791c779c150d9d8460acdefb0722f2bc10ef65) (nl 158306379 0x211d9a5f3c344b5c74608ca9d1f695212fed7d1d015b54700ccc41d37858d1484ad8a3376fe629bd7cd6d 0x9c1ccecf07baa99e56c66b54e62faf0d5fef0dd21aa37fe362887cfc9dcfef909a1310fcdfdb1c3e31a95)) (N 158435972 (nl 158435971 0x19383dee3cb89f50e112426a1310e98354766176336f83c0d8ae4fe27f42c940e77acd150d8dc2d55e7d8 0x1f3c3ae84cb956d60d492616551dbd725ef9e88ac9e6ed4cb1e68f1a7cf081a9a8b775d09400d47f6e364) (nl 158435973 0x20e0244b3d22f450cc83cae58ca9d6ebd80237988b18947144bb541fe5b60e73079b287a53068cd4f2794 0x9bdfd4273c931e15de61b4a5940c9d4321a417cc4add9745299d77b0ecfa23dde2117a53745bf1e5ae9ae))) (N 158557476 (N 158435978 (nl 158435977 0x1acd199a3cf368c5663b5d7d00e68f61091efc80928d9ec0518579510430b5b677265ded5e39db9856a99 0x1c7102fd2c6503a1680615a747dcdfccba1018d4ece7e7921e024a9f553f2e164c2c3c20e33d6ac0a7f3d) (nl 158435979 0x2112183c5ecffb58d90202f01b70195c7437b5c08ab2bc56b4a1df26f771e770c8734815ea65d7817c96d 0x9c1603083667c0a25637436206552fb66eea2a9368229e594d197a85502669e6c2be4b863fcc13c466987)) (N 158557478 (nl 158557477 0x5a718ce0907189f2e2e107f792a653f0c90de4393b06ee8d7f240f826d2179a387533cefc19a91a652811 0x5c157643811b539d94bc7ecc9d8f4ec1fe69084ca89f5206aa50a82d0bd702c70ecd2c7a8b3acfec5e79d) (N 158557479 (L 0x5db95fa68ee01aeed14ce9735843da101d09e1f39bdf92834bc7755aabac498a31bf7325b24307537ddcd) (nl 160258470 0x9c0bc0618903fbef5db2429f8ec438a8dc8d557bad672777fb28954573e16a5d7efd95585629ad907f9e7 0x1adc2355ef9a948420c9d399c50ba3b8476c816164f886890af8929db42075986a0541ec76135898ef64e)))))) (N 162202477 (N 162080971 (N 160258477 (N 160258473 (nl 160258472 0x1c800cb8df0c2f6022948d42395970d40540bb04a4ea7146ce16846461a59b9acdd0e5655a3350444d33a 0x21181d081d1def6c69e83a0d3c761ac4dcadc99118cd1329362d883a576c961abf953ae3b81da52f18c42) (nl 160258476 0x9c17cce42d77aeee793fd0c5218deac00e2865754e707f6922c3e73ddb0b2c1af9380e3475c411c6417ae 0x1acd199a3cf368c5663b5d7d00e68f61091efc80928d9ec0518579510430b5b677265dee4fc35c9ed5099)) (N 160258479 (nl 160258478 0x1c7102fd2c6503a1680615a747dcdfccba1018d4ece7e7921e024a9f553f2e164c2c3c20e33d6abe5bf13 0x2112183c5ecffb58d90202f01b70195c7437b5c08ab2bc56b4a1df26f771e770c8734815ea65d7817cb2f) (nl 162080970 0x9c1aa977525dd569989c9494ce794fc9960e485c93017e993465d0f36918ae10f17034dcf91e2ae1c6987 0x1adc235607c3722a48442eb97114a96c161314004b6524e804626d82af38852aceaad505e6653d326f64e))) (N 162080977 (N 162080973 (nl 162080972 0x1c800cb8f7350d064a0ee861e5627687d397cd34791985fe21d828b87e23afda4d9d894166e3d87acd33a 0x21181d089529e3b9bddee01e3eb2f17face25bb12be4dcd6f68a45f156e643654cc76ab68461758198c42) (nl 162080976 0x9c17cce475fb4b1a8424597a50c6916c136bd20f12b75e9678c7350c62a9a5e1747e235ea203cf7b2f2c6 0x1adb109ed9ed14d1f0616a73a186a5f5155541bad67181111ec2000cece76cd6d80e37e87f0e4b5ebb419)) (N 162080979 (nl 162080978 0x1c7efa01c95eafadf22c229de9229ca1d395c287bc336265d07b318fe26ee5408ec2b414581e80357bf13 0x2116beabf2d1f570f150547441aa7239ad05e0488e0a4fe268a5ecf3c0529ca81fb46c42d45225c23d92f) (nl 162202476 0x9c1603087eeb7e0958a794f2de4d263da4c31de8d6dddced201c1cb4765db7358555d61bfc9f56d85303b 0x4cc645578d819acedc974269cf46bcbe3481f83ba33c641b2c734107361b7d1f27af7a713c5205920cd6b)))) (N 185643331 (N 178345201 (N 162202479 (nl 162202478 0x4e6a2eba7e2b5b5a5062437cc46f76e93c97003675e3881db6e53d2b3a47b61eb382cb27370bdb618519d 0x5db95fa68ee0ddc0ec8840a6587509d5409755b8b024edaef1e28b94dfaf0c0fee60415a120449531ddcd) (nl 178345200 0x9c0bc0618903fbef5db28263df4da23ac5141ebd3c165d102bef9aff7c47110eca2052d2e5edfdbb89823 0x1b951adf6a70ad7ba666df1f468113063d624f6644c7c073bc0acd756514c4920fa51d777657d734425f8)) (N 178345204 (nl 178345202 0x1d39044259da0932b711d9d7497606491b6b7c3d6a47653d534b3ed866f326539003f1abe959b479ef200 0x2c8831813c79af8e4478fba0fce4ee6c8e01adbeb57697a00aa8b94c441864298f6d48380f5bf9e6e9eda) (nl 185643330 0x2c8831feeb3469f6616d9864a7cdc09d1ea45beb1794b277de5dff4842fa2ec7c1537d707bf4e19fa26f8 0x1ed6d4c412cd2c3a5311db5ff300c91745f6e9d070115b3a96de84d6155239090503eccd34cf2db3601e4))) (N 185643337 (N 185643333 (nl 185643332 0x207abe2701faaaea17b80c6937f878b6c2dd1487d4377d58bbc5bd41918be27203a3c4804f523003245da 0x221ea789f1282999dc5e3d727bdf24041b3c2139aa459a30d553d75071033bf97707fca83a8d516aa6452) (nl 185643336 0x41fb88cad4dabbfba0965f46baa96bb6e7e18d0f6058beb6bff37bb2a83b2f963f2ea31403b25466cbca882 0x1edb03b6d2ced3f8d6fff8a95278d505ebb488b40f79a5d485fc0129a4a35d921c3fce69d796b4ed40267)) (N 185643339 (nl 185643338 0x207eed19c1fc52a89ba629b294a2f16c57fd36c76c6f362bbc2db637c7db6ed1c84f8e73a7f5896ef3e2f 0x2222d67cb129d158604c5abbdc665d16a99c6cb37c7e204b03088ad0c3166ced21d3b8f4df120970eba37) (N 185643870 (L 0x41f355e70dfa3f6efa49c0b7280b0eb8b08e764e797d706e852b42e943ca3daf3eed3bd1f71e6197b0ca343) (nl 185643871 0x193b5af5a7f6433ed27b83be43606562c0be7e18e1a218adfa6b57ab4886d76f6fcc9f0c21839c625d8c4 0x1f41356fe7f570d49e7d2bfb42686f3d59144192ed37eea580f7449374d7b94ed014d8306e1dd1af1fc16))))))))) (N 240448477 (N 234478192 (N 214803338 (N 211158338 (N 205682702 (N 185643878 (N 185643876 (nl 185643873 0x20e51ed2d85f0d17ffbe4aadafd75aea8dfb781682c3b2c1363a64fb15871c823a600bbc9966c1eb5b872 0x41fa9da44b6eee12f2463ab2bcc18ee438d079f3b1870f70307131654db6e0946f511f06ac5181bf03fdaa2) (nl 185643877 0x1ae00763c10519bf2d08b652c809bb890adda5521850d11de5f021b69f7c0deef03ef2a232d8187531947 0x1c83f0c6b032986ef1aee75c09565d8d553c87723cfb744eade71850721361c1e31c4dc6c4aea1f0019e7)) (N 205682700 (nl 185643879 0x211d8f3971d78eec2871d8f35aef633e225aa656d75985243611bfbf0c66999cfd40a21f4621ede37e817 0x41f26ac084865f470a2074692c27989d19a8b1e4f24d6d318d0b157e38330710b32e6b183c1b1a11ee9c8c3) (nl 205682701 0x1b96f85f9ab33fb88302d96a5275e1086801d42bc92ea4563de233f872a1334a244e0cbf1715b734425f8 0x1d3ae1c28a1c9b6f93add422556ad44b460b0102eeae491fcaecc9c82162586dc4f7b7cbe959b479e9dca))) (N 211158332 (N 211158330 (nl 205682704 0x2c8831813c79af8e4479bb8fe69b214667f24c4671b9918df4c7def4b6af4f5e11debbd80f5bf9e6e9eda 0x2c8831feeb3469f6616d9864a7cdc09d1ea45beb1794b277de5dff4842fa2ec7c1537d707bf4e19fa26f8) (nl 211158331 0x1ed6891e9e471570e1cf28d756e56b5637f098fd0a823b9318314f29f9646e8e085e3a2aca7b4e10ed45a 0x207a72818d749420a67559e09bdd1af5b4d6c8d7bb49370f01fb61f4643c3c754bdb89ff2a714bc129064)) (N 211158336 (nl 211158333 0x221e5be47ca212d06b1b8ae9dfc3c6430d35d06596059e87788c3bfe72bd078794ec215f5358a8ed936d2 0x41fb88cad4dac0906aec70287c0737d11267bb4510092e40c39a278703d2440156d9bdeec9c8471e281db02) (nl 211158337 0x1ed929edeba3af72bd6e62fe53115fcc6809b1cb9ce105082c9a0a3a9600141c01c917c3ecc3bf838a867 0x207d1350dad12e2282149407953b7c32d4525f874a10207c1b0514ff038dc6209bbe213bc928879c0c205)))) (N 211158878 (N 211158872 (N 211158870 (nl 211158339 0x2220fcb3c9feacd246bac510dcfee7dd25f19a975570c0ceb169fd59a9eeb1e53992fd4b4ec9d4f4d6e0f 0x41f355e70dfa3f6efa49c0b7418580fa28dee2e7937413c019f3e72cf9b853c97a99eda7c410fc3f0c45d43) (nl 211158871 0x1939812cc0cb1f5467b7c71a631e26368ce1b1ac677d0907dc7fe83778211602acb82c3a34caafbce8a96 0x1f40e9ca7373eed5834b7b162c5d1444129bbd44c45d36351120135ec150a40e04942baad6a29a7026744)) (N 211158876 (nl 211158873 0x20e4d32d63d8f64e8e7b982513bbfd297ff527426e83b717d972c9a91740e81058443072d0a2bfd1ceaf2 0x41fa9da44b6ee97ec39ef6d6fb6747c188dd4b889a6cd31d467c8583c0e4800622d70f8139f3c5f43606922) (nl 211158877 0x1ade2d9ad995d90cd65dbfadfa8568f70ed1bb95ec77bf25b0e4027613e3a1726fb1d061ede07ca7f5f47 0x1c8216fdca43917c74b83f5a3377481cdd5091aca794f3f56b636a16aa3f9c07f3d253d763baa0789b0fd))) (N 214803332 (N 214803330 (nl 211158879 0x210194b69df0fd5b3c7e9781a34a1708ec7440362b026bfe48a0726efcb8c0d11e4342960b4df3f169bef 0x41f26ac084865f470a2075291b114ecff382a2889e0501e1af93a5401c2a1c7aa32c1b6d867c9500ffc78c3) (nl 214803331 0x1eda3cb06ca1f2abbc35a30e27d110bcb9009c38f397af5aa04e1b2ac7f9ef02309d86cd55eb5004e36ca 0x207e26135bcf715b80dbd41769fb2d738f7b1ac063753427a1476c2b090b03656d4ba1046660d3728abb0)) (N 214803336 (nl 214803333 0x22220f764afcf00b45820520b1be98cd76e884fd5c77c3f350c269cf136d16b1c096c58c53db88819aac8 0x41f35add2919e5dbd941e3dc010889cc1b42bcbc040ca10f030990b063f3a58cb24f22fbf7d082f12dc5af8) (nl 214803337 0x1edb03b6d2ced3f8d700057348d2b1ea4a34ce0465b6988b39cb70d842acd2ce95cb7c07158d1f8362ff1 0x207eed19c1fc52a89ba6367c8afcce50b67d7bc012e5b319a9ad2e429116105d01e180cc0635279c0c205))))) (N 214933478 (N 214925378 (N 214925372 (N 214925370 (nl 214803339 0x2222d67cb129d158604c6785d2c039fb081cb6d01e465444d066b7fe482e7975e5f5dcc580b754f4d6e0f 0x41f355e70dfa3f6efa49c0b7418580fa28dee2e7937413c019f3e72cf9b853c97a99eda7c410fc3f0c45d43) (nl 214925371 0x1adf405d5a941c45d524ffbdcf4519e75fcd2aa6cdd7933aa988fda9f86498134614956bd6c46b8975f72 0x1c8329c04b41d4b5737f7f6a0836f9c4590e49440536feb11c23417adfd1c1997151a9c8b03224714bdc2)) (N 214925376 (nl 214925373 0x211cc8330baaad9f0da8367d23a3f4ea6b1b980e5beda8bc4b43149e9272a52135fbab9ff92135cd88a48 0x41f2d9c7aacb9d0c9ae801b1d647db5cd42f383547ee04268f74e80f2574a0197997e05718b713441163478) (nl 214925377 0x1ae00763da6a14f8f10bc22a68e837ae52d25b4be9582c54377b2c86cae2f5c779bb9c940691d39f9e967 0x1c83f0c6c99793a8b5bbb310fb072bdc6b6291f18be6f771eefed07c9a74a46836149d473f1dbc39deafd))) (N 214933472 (N 214933470 (nl 214925379 0x211d8f3960edfba902ad4843b571264271d61c1df4250421e59e176d15b05079994517639511102aa99d9 0x41f2da5aef365accfb7fb9d68a9424f11ede78e30a035f7753143763a7155dd7c4646ec1118568502533e17) (nl 214933471 0x1ace24e2c0720d0a10b79a4702781579793529650541e20a4e4a684f7242dd95e728cfadcf1d742fe20ca 0x1c720e45b11fc579af7af805e6d26c625d6dd8a7ccd5d67523cf34de72ec336d7cd8dbdbd177d5c989e16)) (N 214933476 (nl 214933473 0x210a1e94fedefc77f9b3de02d5b384d6e45923a5fb2f4ed2dd17263135cbd886c59345571aca06e8d2046 0x41f2ccb75928673bf62b28904168541d7e8bed19a2c7e042f5cc74301c9328dbdffe6aa6e2b8591ac85ea0c) (nl 214933477 0x1dc0f129ddec30c25ed862a8a2bf62a3ae5849d3061c41cbf96f2ee0ba25e00612c48cfc82f0652c451f1 0x1f64da8cce99e931fd9bc0678719b8d567ca2c1860107193e61b087b3c4dfa9232859b4fe7cff7d7cdbe5)))) (N 234364796 (N 234364790 (N 234364788 (nl 214933479 0x2108c3ef94b4f6f87d191352a0e8baeb092c6d9d16f95c6ab940d61ec2d58219e24513952a013006ce215 0x41f2c731f4fbdce25f888fcc2768eb26f7c8db763c783dc60c568ce6d4f721028a8b7958710f955d7b5abdb) (nl 234364789 0xe55107da091d9d8c7cd3d4adb30923d2841d85ae4106ca161476d8668da69e17d37e1ea3a1cba0703a3 0x4296d946cb35a1f777793b6857402a1228b9efdf841b359f324c4d7ceffb702de976ba2e3b6b112a9363)) (N 234364794 (nl 234364792 0x36689d8ba1166addcac2907f6d5721e62a6f8a03a8a7ddc49b55fa561856b75a22db33df3d0f4044d881f43 0xde6cefe36cff1d0e084ceb9be23c9e1dd8cda972601b1af3a81fc1d923da93ea48de173728fa1107cda3) (nl 234364795 0xe5623d35a96b527d978aec0e53f7551e06edc45227f223716b3d629205fa873996173f1d4a0d38cde24 0x4297b127f3c3a1da59c3156236ef8db315e2ae34ff23b29fdf343bd993cb9c8fa634b21f24d76fbc6fac))) (N 234364802 (N 234364800 (nl 234364798 0x36689d991f28f3be38246cc12091f948d541bc4d61a6852e54e2eab2641e6278f55a03fbeacc2afce0d1cc4 0xde8aed69e55184c6c010fefbfdea3c1e7f4d0fb00cf5da741eae21ffe749c43981e8500dfecd140c5c74) (nl 234364801 0xe4fab91cf84e8852ba81aeb6bdf4827a306df7bf826e86178980d91f424810efa0c08ef79b76924566c 0x42929da1d17aaa8588972596d2fcf84ed54792732708f0f8cddac018f985ed1ed045f74d466b5d2be7f4)) (N 234478188 (nl 234364804 0x36689d29a49834f7e9b6a5eaf6ea4c8bd11c6893ec3a1c532fd75bfac6d10a96a956721e47df3abfc56ed0c 0xde8475285a3a81b7768f69f584622268595d395f2b70c77717502197b2be5855fd9854b7dacb9367187c) (N 234478189 (L 0x28ca58686015b8ca635bfc45b4de989253f5ddd113b69cbe50cfaed46a9728bf880f066f076cf7845083) (nl 234478190 0x4308ee97573892fd1a665ab1cd6e21ba91e7771c6bad9d52407a58aa8f0b2c2ec6ed0c0044b909891ac3 0xd5e72364d5367a69077059fbc7a1a1e07bd8dd9f25ff585f911bbe92dbd5fccc6b72b6cdfc5dadc6b663))))))) (N 238374336 (N 236300152 (N 234478204 (N 234478198 (N 234478195 (nl 234478194 0xe08073b0fb5bee1c7306b1a194e2fca3213b04a6f2decb3bbb10bef57defa3895608f8017219a6842df3 0x4a5bcbec4258fe3241fea7e08cc52b364d55a3d36b0a819d6318eb69e98fd2a5e470f2de45be4f22b04) (nl 234478196 0x35a332d5c5edab3e283cf3fb30287c4685bc30f5a183847a7e09a19ca06139321e3967d2a584421af70c 0xd5e704f559fca41e00dcc527ed31b461567449f061d4f935546372c97adedd5782111769067da36fb4c8)) (N 234478201 (nl 234478200 0xd69870984a8f68b716de59444bc64278ce980bde37371ae1b13b10e04fc33bba8c662c15b57f612de268 0x28c57fa3206686242d226a4e34f2d704aced1b16525fe0670b2398ead0f8a9dce2884753beaef6085e80) (nl 234478202 0x430415d22012597461a42821fb8ee7bb474bbf0debf43c0f75ba0146de6f616a5b4c930825da7005fdd0 0x367336cfe7efe8caf63e320cb3997cbfdd33834a5a67e60a8626e93882a675a941c0c0db98102c4c79fc58c))) (N 234713104 (N 234713101 (nl 234713100 0xe07b9aebb6d8bf5114e0e5bf67c17aa3c0f97d6f747bd829061234edda58eb78b9bfb637a52dcdc47e44 0x19d9062627388e3b17597fd635f4687d8ca3f8eba9722524f3f519ff2fe0fabd7310a31beb7274fcea7f0) (nl 234713102 0x1bfc3400ad51c28a4b07fa61ca3218e2ac4a2987ca6e2d98f4d08b78616e8ef3e207e0bab3247df53a0f8 0x2c5407a2a3ff4e67e1668884ea44ed395c78471d4ef101c06a27417a87480e3090b33d693825f50cef3f0)) (N 236300149 (nl 236300148 0x2ab01f0b8af48a137ae2750d6cb279e78559cca9fb2a799c30ecf608b9222fadda5f0fe5ee9fe8dd8a8f0 0x2a8d3cb6696060e224122b71a085e4255f6f0b8e537781f59dffcbc0f8f3f6305da87dcb88a246bbaca3) (nl 236300150 0x44cbd2e55c384bde6e753c05f0b9e01e20e19b2a50e7987e46006e0b43d20a14a4f15e3c8a9b7e845ac3 0x36689bb323902e720a80962b9f6f4435a5f0ddacdffd3c14fff339015815e62bcf6051bb58584cae62c16a3)))) (N 236300164 (N 236300158 (N 236300155 (nl 236300154 0xe24357feffd317db22de9d5fe7dbf1898442088b92472c50e9f188083aac2f51b569169bd1bb2a2fbc33 0x2a8e1059f9d0ddc7205ab8afb909d2c615140754a3edd46d779a0b0ccb0f26464618dd1d3ddc2ccb1e30) (nl 236300156 0x44cca688eca8c8c36cb407f1b1866dddecdcae6c225129e964bc57d55dcaf94a4cd69117143f9c17dc54 0xd90d596d6c88e492a5d1329c134ddfeafb401f70bfa0c3fd940ea8f36d98e153834a0fec4b85eea3aaf4)) (N 236300161 (nl 236300160 0xe2442ba2770ffc3211bf2b58c5ab0009522df1f3efa8ae4536be1f3ba9fd34ab7ed81f82677187a98514 0x2a854e091e08c2cb41eed4905dcd78ccd0c67bd1e20cc33005b5acdea4c9b5abfe178c6b4a715a7a232c) (nl 236300162 0x44c3e43810e0adc78e4823d25649e839360a45908b63d736583f90e3ae2d0eb68457ff7c0b29224edc64 0xd905fbd7f984193cc8b42d5125392cef9acf02665babb87344b6f0ecf5306259223429c36658853c87f0))) (N 236795367 (N 236795365 (nl 236795364 0xe23b69519b40cf6619c4d0cef56b819c50d81d216a83c9e63fb0e7b0f366e3864bc352bd45680de08524 0xea9074d05af7327cf023d4098c372960d15bb01398c6f1136d6ce61910cbb7af54c88f23a453bada19d2dd) (nl 236795366 0x320864d65db066d6d3fe163b552aa4880b99ca25d6112a839c4125cf751ce96ce4ed03575b1bcb02a39441 0xd23df72431e5bb11ecae888155506e64b1af009a2ef1847817bba2c41d6487adfb16a50d5773fc7d6f271)) (N 238374331 (nl 238374330 0x136d0d571804cd27ad408e4e3d78f6c2252773ce1ac1607fae343452db7e84da498bbb46ef15ebb8fc3e71 0x1ed6891e9e4baad6e6ae10327802202a02bc633a38abf5ea6ae931a9eca432973ce81956626b6b5b7845a) (N 238374332 (L 0x207a72818d792986ab54413bbcf9cfc97fa29314e972f16654b344751f557707c61299cc2c931a0129064) (nl 238374333 0x221e5be47ca6a8366ffa724500e07b16d8019aa2c42f58decb441e7e65fccb90c976015f5358a8ed936d2 0x41f6a4361bea45c04ec990e7f92f5e72be4f380956d032a6d9d7830c9e28d4922b4db75749c8471e281db02)))))) (N 240318336 (N 238374876 (N 238374870 (N 238374338 (nl 238374337 0x1ed7640d309aa78d66cf2a780a01c9f13835aca06ef19e1fe50961c635a9b6afb400187f1861a5fd11c29 0x207b4d701fc8263d2b755b814ef97990b51bdc2b6e52a8aef7dafc2b3f01561a86e35c91a5c8746643df1) (nl 238374339 0x221f36d30ef5a4ecf01b8c8a92e0243d3917426e886b58fc9e231e3e0894c2feaa4efd67debaff26cc7f9 0x41f6a48da7bfb3d486b630719610261647d44b059f3213b3229bda66d776585970ca3d5b3503b8b493e668f)) (N 238374872 (nl 238374871 0x1939812cc0cb1f5467b7c71a631e26368ce1b1ac677d0907dc7fe83778211602acb82b65ccbacd0773a96 0x1f40e9ca7373eed5834b7b162c5d1444129bbd44c45d36351120135ec150a40e04942baad6a29a7026744) (nl 238374873 0x20e4d32d63dd8bb4935a7f8034d8b1fd4ac0f17f9cad716f2c2aac290a80ac198cce1072d0a2bfd1ceaf2 0x41f621927a4a9411ce8e091edcd34352d5ea0162781b261810d36e83adaf4c13cd15f6b8658bb6118091922))) (N 240318330 (N 238374878 (nl 238374877 0x193a5c1b52d5f8bef42f0a37050dacc397edb7250ec09d5214740c4f812a81a7a87fed8531133fcc0f309 0x1f41c4b905c2e46c4cdc1262a60f9b453786e5923b00a47683399bb27c5d5831aed14ae428f6498fe05a9) (nl 238374879 0x20e5ae1bf62c886b137b99c5c6d85b23abd6994b60e9718cff09abe8ad18a3876da70c7b5c051609969d9 0x41f621ea06200226067535cdae37ddb55f886033ca951524c28726f0e922452ac3a9c5bff4ea82bc27ad0af)) (N 240318332 (nl 240318331 0x1ed6d4c412cd2d71b0ada6cf291a6c01aae05f3036fa054db329b5433ce806ed4c47991165017233601e4 0x207abe2701faac217553d7d86e121ba127c68eb3e6ab68aef19db24902a810d2d2e53b4238f23003245da) (nl 240318333 0x221ea789f1282ad139fa08e1b1f8c6ee80259641c167cf526cbb301c5da0eba48fb27ca92c36e6d45be52 0x41fb88cad4dac0906aec70a851179dba4ba1a47da7b10e403c4f9b70c53e7d1b03f831a4f0a4ef0e2746282)))) (N 240440376 (N 240440370 (N 240318338 (nl 240318337 0x1edb03b6d55569d4ade2136b610495c830ef552ba98318f26333733ea4d69b85880d593d4af3cb6d40267 0x207eed19c4c704b0afa1a56e714b8f8f6c74c2b6836b12ae45002293a58d18dce54296d7199f1ed8a982f) (nl 240318339 0x2222d67d009f03f27679fac2a7fac60dbe0cc37b439023cdea8c4e6f0396a7c42b3029dab43d4defa8c37 0x41f355e70dfa3f6f95f88e9cdfa61b8a25c0eb0e2184533f4a956731e5450b05cff4cff48410fc3f0c45d43)) (N 240440372 (nl 240440371 0x193b5af5a7b2271295622f8e6b9d64eea6e2354058f7cd41eea4b8e7f14abfb266a10907409a3c625d8c4 0x1f41356fe7f570d49e7d2bfb42686f3d5918c6957757a19004c3b9e2f0a9b71cdab5ee91b3a15836aac16) (nl 240440373 0x20e51ed2d85f0e4f5d5a161ce5f0fdd4f2e4ed1e99e5e7e2cda1bdc70224d13f36ef0da4127466f597272 0x41f621927a4a9411ce889644edd94e5ad6058cddb62e75764694a0bbe67fb8f22dd7aeeab2a388738b28aa2))) (N 240448470 (N 240440378 (nl 240440377 0x1ae00763d92df7655470d4813f684f53d9f91cba89e6133b11011c3fbde6774af7394f575191d39f9e967 0x1c83f0c6c85b76151920c567d17ecc135fa3b076feee621b9059e6fdae431ef4282fa36fa7692ea180de7) (nl 240440379 0x211d8f3960edfba902ad4843b5799db104c043b1fc04be581cb39a37f3d827025ae2a11a180d7cd94ce17 0x41f2da5aef365accfb7fb9d68a9424f11ede745e5f2906395a154ccd1436fbc15a01263eae6f84c99da8e17)) (N 240448472 (nl 240448471 0x192a3f7b0d9017d6d1000917507d5b4486069724fac8234768ca1ea7b11acdd648382b89e18bc1f7a5a54 0x1f32e69b829e51da029255347e10b3f32a9c90d94f3892b2748152cad835b7b8dc2c982c04cec3db88c6a) (N 240448473 (L 0x20d6cffe7307ef54c1ccf8168278e715a3694e773c86472e423066affaf465cef2a5ee672d1403f18329a) (nl 240448476 0x41f6148228eece9cf548811f1f74a9ddab0752be2e1b15a53c9eca6992f62448ca078675bbf12a65653f196 0x1acd199a3cf368c5663b5dc9703d53c9fa64b8612720b8c57b7bb9060387ce9d64648cfd7499fa95fabf1)))))))) (N 264132878 (N 263637619 (N 244085377 (N 242262877 (N 242262871 (N 240448479 (nl 240448478 0x1c7102fd2c6503a168061551bf14289869c91d3f3189d3aa3c7c5707dc68c2d107e9796bdbd33d7581c0f 0x2108c0384b9d8941ba22f9f458bd7bff05bbe447c3ece80c31bf774918de3df790f3aa6917b72e7a1dfab) (nl 242262870 0x41f2c731f4fbdce25f888fcc2768eb26f7c8efc37066f87a83dda66873b0663515d0ca2dbebbfc5314469db 0x1adf405d5a941c45d524ffbdcf4d9155f2b7523ad5b74d70e09e76f4c6440c0756cfa97f46dea756b1972)) (N 242262873 (nl 242262872 0x1c8329c04a05b721d6e491c0deae99fb4d4f67c9783e695abd7e57fbf3a04137475131d881710013ee7ec 0x211cc8335b1ff12a04cfc8fdd8277a2c7aa985d0822a843e83a8c1feae38b77fe6b53b5ae484570357048) (nl 242262876 0x41f2d9c7aaecdddc4136d6092df42c33e34264983ec719f71f9b9f4f2fe6fd632221b77718b713441163478 0x1ae00763d92df7655470d4813f684f53d9fda165643f51340febb2d29c4888a3769d50a76691d39f9e967))) (N 244085371 (N 242262879 (nl 242262878 0x1c83f0c6c85b76151920c567d17ecc135fa3b076feee621b9059e6fdae4324060c142557105c97dc7eafd 0x211d8f3960edfba902ad4843b5799db104c043b1fc04be581cb39a37f3d827025ae2a045affd9a23d7fd9) (nl 244085370 0x41f2da5aef365accfb7fb9d68a9424f11ede78e30a035f7753143763a7155dd7c4646ec1118568502533e17 0x1adf405d7301161839b8bbd74973746239821eddbb96f1b92ddd964a6b94362c0e524d22c0e9d0ed22520)) (N 244085373 (nl 244085372 0x1c8329c0622e94c7fe5eece08ab79faf1b537b7d78f822a49e571597797146ed9e63b2575679df3b659c2 0x211cc832fac131d0d09f89bf841c05fcd9a20b5cd06890cfc6b93b84b7350900889946fdb0da75c5563f2) (nl 244085376 0x41fa49b4c30423da0db9f381a246a90d2fb1f02b0cb19270cb4616ea3f8deb654e208c868d01151f728fb8e 0x1ae00763d92df7655470d4813f684f53d9f91cba89e6133b11011c3fbde6774af7394f575191d39f9e967)))) (N 244093477 (N 244093471 (N 244085379 (nl 244085378 0x1c83f0c6c85b76151920c567d17ecc135fa3b076feee621b9059e6fdae431ef4282fa36fa7692e9f7eafd 0x211d8f3960edfba902ad4843b5799db104c043b1fc04be581cb39a37f3d827025ae2a045affd9a23d7fd9) (nl 244093470 0x41f55e9bcb8159100101cd58054b77b4877f47128b9dcc5b723ffc7f52109d3c1f41c63dda0774e6e833e17 0x1ace24e2d89aeab03831f566ae811b2d472f998b2293a08cfec49205fb5d7f5df283273fc4e0371f97aca)) (N 244093473 (nl 244093472 0x1c720e45c80c858c39fcaceefd57f0b2e15acb669a9c8014a89e22fc52bfaedd0bf71188c99448ed3de40 0x210a1e94edf580a9c4c1fb606b86413950d279522ee8eaee9126d991453faaaf1c79db0fd831efffa1ddc) (nl 244093476 0x41f2c810ea1d5aa2fd2057ec04930f38471437af6dfdfad9e825ac3e49e5157d5ecb11cbcf39a2de8c02c0c 0x1acd122baac48d57e04f2b0cdfd5e714cdaf568e714789482aeacf53a616c0b555e48cfd7499fa95fabf1))) (N 263637613 (N 244093479 (nl 244093478 0x1c70fb8e9a362833e219e2952eacbbe33d13bb6c7bb0a42cebeb6d557ef7b4e8f969796bdbd33d7581c0f 0x2108c0384b9d8941ba22f9f458bd7bff05bbe447c3ece80c31bf774918de3df790f3aa6917b72e7a1dfab) (nl 263637612 0x41f2c731f4fbdce25f888fcc2768eb26f7c8efc37066f87a83dda66873b0663515d0ca2dbebbfc5314469db 0x104eaac826dfa73a2c4e9b8597fa04cdd0a53005925a8d2a8288d515c0cde202c3fa7ce58bcb2e435dcd)) (N 263637616 (nl 263637615 0x78d1e76ac85d84fda0b870fa4848030caca6eb25ffb40d3b20c34ddc57a15e01ef9733afc1c1838988ed 0x3666f7ca0d5296bd46c723abc9ba743b8d8875a2ef8f2dd42c104e231c43da4c477b282a49ee5a868308b9d) (nl 263637618 0xf8e4ec0a95b3782e22f7860f6903c66bc112d07d099f5679e865e2ad645a5526fcc180b590f460523fcd 0x104f93a60b4678176546a1eab2030d3e8967574978b7a2cec419c427f95bb19de7299f137d7999c93830))))) (N 263872525 (N 263872513 (N 263637625 (N 263637622 (nl 263637621 0x78d294d41b4d7a6eaa4edfe337f18baf0fdd1154cecb46016c74a64fb27b3363c4333412bd38961b6518 0x3666f7d3d41c082ffd6609d41ead17e7dc47136c08091bb522595f86eff58c570f0cc3b3acf060d0e730500) (nl 263637624 0xf9030b8a85b781db8817ef16ab1c79d9f2a01f0b58fa52279cd11dde8aaa5f816161c009fa1305673aaa 0x104836109845a6412546cbecf5500f5f02abbdca0fe77f065aae99a7afb4ea449f8b701727e5c8283d2c)) (N 263637628 (nl 263637627 0x78cc9bfa11157de646f3adef90ac259585ee58dcb8389a678fcbc8a5fac9e3fe45fbb546e4221c526a14 0x3666f77aa541d5fbf78a07962ab6a17100973ab655b90c0e90e50aa2232c0aed04986d49ca6033a84c9f7fc) (nl 263872512 0xf8fbadf512b17998ac6717e7ee418f6e835cac0438fd55293d647003957025e405d4c1db04d47bbe28ba 0x3675833149c18f0c4725245c965bcfea02d2af38e4a8fca64fb2afec8fe6c7576772680b837117657bd0889))) (N 263872519 (N 263872516 (nl 263872515 0x78e5222d963f047819be46a61cd913d6925f12d6fac216feedc983e121001fabd12445fc3312338e5ebf 0xf363d8adf9b394c94802b35139189a4f9653e379bab80fdb6f0d19a79da86e5dcdecb3cffb22c8bd45b1) (nl 263872518 0xf90bbd93d3fb7d684088b7251e30fd320e942bb1eee709754296f34213e92533401ea84b3836c4bcb401 0x3675832bef73b3689006705998590ddb88fcdb5021accbf35e4ee57e27c3f4de54a5b782d6a5dcb8d413c25)) (N 263872522 (nl 263872521 0x78e3fd25ede31d5b0a116edd9e43fd474c6eacdbf79698e6a9072505e336a41cdd2eb784f6fa18f19344 0xf36262f5d51194bb546f77ce5c27545fbaaf1fa5da229253760c5bcf4b485d6d805a12789cfbfd711bc8) (nl 263872524 0xf90afdc36035e5d3027e863bdef26526f32260ae1bf0d9563a7d507773ad8d35db8c06f3da0ff9708a18 0x1a10fff2e3ef718185401d70567a13c5e4de3b05b70d877b13688b4340fea81bd6682da2baa661b00e3d1)))) (N 264132865 (N 264011377 (N 263872528 (nl 263872527 0x1f43a9149060ed49af0151dea4e90bcb6cbf78b9c5df4bffae42a4ae0169b090374742d9694154002c18c 0x2068a7faa1850449d11a728b2dd86be34a91cbfb39a85bb53e6e375d42851cecb2356100de206398bbe10) (nl 264011376 0x2df7eea2061643e3599dd8c1387c7c3273556aed9543e187d1dac867e224fec1bbd648212821194262060 0x1ae00f92d8961a6fd693e0ad7da6198233bb0b5c0adc9dc717f33c94d5eda4b547067bf7665d4b880adb4)) (N 264011379 (nl 264011378 0x1c83f8f5c807b583722f44bb4847cc8689159e48fac85f3d60a9ddc8016ea72d82af67e1195297bdc26dc 0x211d976889acac3842cebb8240c4f7d8f55cd96b0eec3886471b58f61c1800aa473311527f3c60df22dc0) (nl 264132864 0x216fb51e9b5eb2ca74dfb84074d82c8c27f387f92f0268f1e3ab0993a365b3d71e82d27ce39ec014db31c 0xea93f29e41450df730e5ff994dce2789232b0081fc063d1ba601406523b454cf5377b297e6fecbde52f853))) (N 264132871 (N 264132867 (nl 264132866 0x320be2a443fe425114c041cb16c1a69b4c3acf21a6285e034296a481eb5b7effccc16e8ea1c7d3a0995641 0xd23df7244a0fe0da1a8a18c2d9388d1f684d7d026637bb5d5134f5be41cf737776b93880154ad25e0f271) (nl 264132870 0x136d0d5693858ce0f155adfb2ada18d36f3523f77b5b1c90e6e81732e5cf48736a4e3d5663d78e8bc83e71 0xea93f1de70d1485f9ba7f568648ee8f1180f8eb643eb9dbaf753dce6f3e105e63fba1a6cf10f2fa6e4d2ce)) (N 264132873 (nl 264132872 0x320be1e4738a7cb97f82379a2d826802b229af716d2bb17b6a0ab9ac5f3548850213a4db80477ea9433158 0xd23deb2742d386132b828944a7e7449f908974af2ed9d1c962f156762999ccd4815b890fbb247434d2588) (N 264132876 (L 0x136d0c96c311c7495c17a3ca419ada3b6419b22bc726b8f5198f4dc2516d2c6167f385bbe5d8bdd54c7188) (nl 264132877 0x1ae00f92f1031479d5036ed1af2bfe3855b40cfd86127f21316b24309f686c1a6952f2daee21d0428bb42 0x1c83f8f5e030932999a99fdaf45110f0b6e6925a7c32322b9e729a0c283a1369d8eee261bd0705a61cd08))))))) (N 267656379 (N 265704278 (N 265703738 (N 265703732 (N 265703730 (nl 264132879 0x211d9768a6f352b753fbb8c044d130bd645424663b4d27464f1073af99326c094f0fc75f63c5001ce5138 0x216fb51ea4bfbc663eccd14f5d325d696922026c61e2ed649f0d7f91b5493925c76c942208d0894e41b1c) (nl 265703731 0x1d9edde7b5c08b2be14a9a83e4846023724d8e170c4f1266eccb52c680a79d9e5a166432ef2fda9b7d8ae 0x1f42c74aa4ee09dba660a2a7ce98278d63f3151818ff211a14e25e8b126c853f213ffbbce635329f8c94c)) (N 265703736 (nl 265703733 0x20e6b0ad941b888b6b06d3b113d15c9b0588fe5e8e3e5324e548474302eb1c64a1ca1c10f3214bdc89f46 0x9be2a5454012f2221119c5aa6edb7935dee4e842ede2c17da0dbfde67f55ce5be717aab567417b47b4376) (nl 265703737 0x1d9fb8d64814158d00ec39a15dd63ccdd0f3ce9bd1421fab739050c260604100358c08408081be9b73a59 0x1f43a2393741943cc599eb5d2e9d21aafba38a587d56f72381e58dcb4374ba89dcadeb97973a63a649245))) (N 265704272 (N 265704270 (nl 265703739 0x20e78b9c266f12ec8aa86ca11393e5801a74ce5d26d682924ef920d8c54d3e25e020e68299bae2144cbef 0x9be308c2c995a108fecef35c4b645f12215f406991211469615628a57499326f4134bce2b4fa72d37cf03) (nl 265704271 0x193f19ad5192d60afd4efa941cfd3f9ff6731912d2c38aa2459bdb34f70030485c4d374380892d0773a96 0x1f42c74aa3b681125fd31d557d9e62f3ce2100759b3265fadf07d92adbd5923f643e01aed235329f8c94c)) (N 265704276 (nl 265704273 0x20e6b0ad941b888b6b033a64664fd7b57d2d583378c55a6ee3177845dcd32d4d99605e746696589533f46 0x9be2a545401738c728d0f8a4a0fc73e367f724c227b79f722608f2797cb3fd488833e06b01d8fe8dd2776) (nl 265704277 0x193ff49be3e1cba1c6e252bb691fe2e68e33f7a553f09a281be73716adf97331553c736d6444fe9b73a59 0x1f43a239360576a928fefdb40514e1161b77ac41d56823b3b660f7e2ff0ca0b74cc642ec429b098dde529)))) (N 267647738 (N 267647732 (N 267647730 (nl 265704279 0x20e78b9c266f12ec8aa4e01e5c6c202d8e700723c504e08a93f8058acb27a119ab1bc070cdb98eccf6bef 0x9be308c2c99e2e532e3d5950afa619ca6f30ed5a1f38bc762dd74a244c54f6de99bb56291f573c54edf03) (nl 267647731 0x1d9f298d2a46a1f5528d4d0c809f9e7f7c8bcecde40f81a4bbf0ef48f46b5d030c0ce0bd0a3a7491c3acc 0x1f4312f0197420a517a355306ab365e96e315577efa9f77434626e460e6efcdddcbcd81a7897ff4329a2e)) (N 267647736 (nl 267647733 0x20e6fc5308a19f54dc498639afecba5c138f4f32a27e4ecbdf7b319163c35b28dbc7c0b2a60b69c3526c6 0x9be2f0eab494c2466aa54758fda7493547bbc71255751f8e6c0a0a764be37142f7a82fdfd3089946dcaf6) (nl 267647737 0x1dd799f3c3bf23c97b4b60906c2dc91f747760644377e03e801032c7cf70077467d1c1c76ce0994a31a43 0x1f7b8356b2eca2793ff19199adb20292989e55b4a7aa168c22a541f3c74d1156a26f04f327b9a22db8c83))) (N 267656372 (N 267656370 (nl 267647739 0x211f6cb9a21a212904fa3b2195e5fa3ca68557d7d4295f4a43514ae3b767b14518bac3401584b97716043 0x9be31caaf5b7b5ee56f7148f7e3c2d369f5091aec7a3d91f2bc74d9779bf1152e909ae0ee6eeb2196aced) (nl 267656371 0x193c490be07cf8073c433fcbc6d7d1bf484740b3c0431c12e94af646f3aba51eaf799ee37bc3231e698cc 0x1f41d42963275177b8688c2429e4b7c86f5aa1fec8c0fb0914319cad4456c81da45d761a778431af1fc16)) (N 267656376 (nl 267656373 0x20e5bd8c5390edbb19a9aad698a6120083cb5fe3ef052a10452af276df3cfec86d29d0aae2dd5da3d5c42 0x9be51dc7a278d21f0393db1f0f84fd4b4bcfa153b3163d2622e3a1bfce62693d6c34ba37183112a0d4ab4) (N 267656377 (L 0x1ae012899c0746b738d1ae3dc8e1de24b40cea8ac6130ee7e5e458d2bb77b205df814033980ea4c6f1a43) (nl 267656378 0x1c83fbec8b78e1933a914040d8f103c284a160af0d8a5494058f1f1f9ee2877c622490dc3b909dbd3d813 0x211d9a5f4d1dd8107154e4fd1d40b927bf5b57f25428bb3f9dec22afa89701113ccaa9bd75c1ede37ec43)))))) (N 269478879 (N 267664479 (N 267664473 (N 267664471 (nl 267664470 0x9c1ccecf07baaa3a059451726b058663d41618301f8d9c1eac6cdc796f0f689832ce54c4d2cf6bb9ad407 0x192ade3488c1f879eaeb694037f9a3cf9c8569c84b130d8b0cc66f6cba1d903495bfda34e96315184cfd4) (nl 267664472 0x1f3335f84037422b8f880548f1ced838b5f8337289a1f8b2c54ce0ff5e644496465e6941be1c9b18ca66a 0x20d71f5b30a0de6ef126dc88ce6ffd72b40cea6f0b7f9596f71eb400f740d4e92d71f4dc47cd48806329a)) (N 267664477 (nl 267664476 0x9bdadaa419ecb8433cd03fda35c12f7a912345d42e199920b406be94d691176e2cc414e9c8fa3529aacb4 0x1acd199a24ca8b1f3ec102a9c4344e162c6a483b09cefa42cb02492f4e4a201f101226ffdd226e5240f71) (nl 267664478 0x1c7102fd143c25fb408bba3213b0c925a96d91c9210981c721543c188b10e7ed3a37d83504f20fef81c0f 0x2108c3efa59e8a3b9ac7965123b1992e0ca38504b63acd18438a36c6577acb8ccb553ea14610fd1b9d815))) (N 269478873 (N 269478871 (nl 269478870 0x9c0cab0423354760652d5fafec1d7d4f192c9ee1fe37be4783757c48d6b74eb509edbae5e9f394d2a6e07 0x1ae02e73935eed3a7c060ffb2a7f86b80132361a3522e20ba42f3b08fac57cd2833f76f575e8b8e1d2e78) (nl 269478872 0x1c8417d682d088167dc5a1fe3a8ead0cfc8d795d8bfd668f7c570b826223f54b3729563b94495876ee7ec 0x211db64944757e93b48946ba7ede61bb0c80a381c3388678ade100199516f8598f27b92d256ac3b8649ee)) (N 269478877 (nl 269478876 0x9c1d1684935d62f798fe5d7a33cd4201c6934f34cb71ff97057055713ca35741f40f28f062ad6abb2cab4 0x1ae012899c0746b738d1ae3dc8e1de24b40cea8ac6130ee7e5e458d2bb77b205df814033980ea4c6f1a43) (nl 269478878 0x1c83fbec8b78e1933a914040d8f103c284a160af0d8a5494058f1f1f9ee2877c622490dc3b909dbb3b529 0x211d9a5f4d1dd8107154e4fd1d40b927bf5b57f25428bb3f9dec22afa89701113ccaa8e90db20b2e09bef)))) (N 269600379 (N 269600373 (N 269600371 (nl 269600370 0x9c1ccecf07baaa3a059451726b058663d41618301f8d9c1eac6cdc796f0f689832ce54c4d2cf6bb9ad407 0x95e0cd759018216038a5ada54656a24232afc8f6fa250f7984001c698b3e370ae7fc3d5dfd78c0d08a91e) (nl 269600372 0x9784b6d87f89bc3c3a653fa85665c8972e0fbd5360827904412cb24c512a299800f307ce8b3321b3ee7ec 0x2e579056a54e06b11000342200724856596aeac808a429bd6edb15f53a91710d9b71ed40b7ed3acf71d646)) (N 269600377 (nl 269600376 0x4a3d8e7e01a1a71296faec90a072fca8baa70d2a6f7896b0aebad000d91196dcc50cf28f062ad6abb2cab4 0x1ae01289b47440899d5320cf0cdf7de5aafcb47963c894fa5f453b54397664827a90612e9f24141ab8e43) (nl 269600378 0x1c83fbeca3a1bf3962031113a7849cb364c23dd16bca89fdb5948e6c6a01856703e37a61ff82e464425a5 0x211d9a5f6d90491c592d423d80af158373b402a125459d654a945a4501eb0b849540c68460fee32f4986b))) (N 269608473 (N 269608471 (nl 269608470 0x9c1ccecf503e709eebd384899d2a2ae2c0395923595c1440c7fc0bb5452d4c55bb1dd3fa9065b66971f77 0x1adc2355ef9a948420c9d9fa337f98c2b174ade6eeabe91be69607c993c0096ea290c1422d68aadbdde4a) (nl 269608472 0x1c800cb8df0c2f602294918282fc1489593ec4727386354325c0eda74f080c8842a57051f2b31b673de40 0x21181d082e0783f209c61db606bb08201cd11ab7092137a172fd914f5aa3d86896bcdcb1c3b7889359a46)) (N 269608477 (nl 269608476 0x9c17cce42d77bbeb69ff769f475877aac6354507eab15d3888762e05e2ceca121d2aa8cacd0f762ca2cb4 0x1acd199a3cf368c5663b5dc9703d53c9fb10daece6249f8fd632d30846ff4af5bba6cb000ffcb37420f71) (N 269608478 (L 0x1c7102fd2c6503a168061551bfb9ced977c4a44636b8c32ed1420df7f018feaedf636cb995ec4825e1c0f) (nl 269608479 0x2108c3f00cc0dc49530213d6f3e376a5bbc3ef79c8bd66c4e1dbb0861e688d15f78c1e42142da70dfd815 0x9c0cab046bb90dc546323c5960b4d613226ff904be32acc92bf39537d6b8fd4a926c5d56414e8e9f12d0b)))))))))

set_option maxRecDepth 200000 in
private def T_R2_S3 : WTree := N 972485808 (N 774878214 (N 469427204 (N 294515793 (N 141425809 (N 141377214 (N 141377204 (N 141377199 (N 141377197 (L 0x51946c517e97317e0a389d96229805e6cb9) (nl 141377198 0x515a97d691e12e13096be04b1521dd4d639 0x2c0218d2bd5d323213ce844caf19f402995)) (N 141377202 (L 0x6301daf7efc660aeb905bcec00de4c2cef) (nl 141377203 0x608b7e9bf361f5e5319a31df450438f0b 0x629c3429c8e9a94150e9c6b3b5d599dfb))) (N 141377209 (N 141377205 (L 0x34a3ec2963aae93535f03593a49572b1fb) (nl 141377208 0x4ebbca9e1b8e227a18e58cb08e8262130b5 0x25bc423b48492ed6265eb92e732e73a5b)) (N 141377210 (L 0x27ccf7c91dd0e23245bc7715042bbe51b) (nl 141377211 0x29ddad56f358958e50eb897b8054f919b 0xe37683fda3e0149396ba59d69c1a523f5)))) (N 141425798 (N 141377217 (N 141377215 (L 0x2abebe4ee46378857de69c0f45a0d7c3) (nl 141377216 0x4bca172c3cdeae4772dfe95652b6e6b3 0xae303585a7350cddf33f839f604cda53)) (N 141425796 (L 0x3abeb332c5488a6eb5dee81fb3648a3beb) (nl 141425797 0x5194615a3e968f5926dfd487f69b4a950f9 0x515cd441053537e9770dfebb79fcc032231))) (N 141425803 (N 141425799 (L 0x644fe1c3e5bac2e05d4a014ba9772a9375) (nl 141425802 0x54b4964ffce05d52a66e5cc296826bba80f 0x6084ea425966a4b393f8a90ad1f8aea2b)) (N 141425805 (nl 141425804 0x62959fd02eee580fb3483ddf42ca0f91b 0x34a382e3ca0b28a5d094386030da371bdb) (nl 141425808 0x4ebbb04cb526387047ab9062f1b65a59a95 0x25bc423b48492ed6125702a74819c916b))))) (N 294467204 (N 141425817 (N 141425814 (N 141425810 (L 0x27ccf7c91dd0e23231a6977bb8eb2a05b) (nl 141425811 0x29ddad56f358958e50eb897b8054f919b 0xe37702ee028079d7484856d71b0a523f5)) (N 141425815 (L 0x29ec331ba51bc73434e57b98aa99da23) (nl 141425816 0x4af78bf8fd96fcf629dec8dfb7afe913 0xae303585a7350cddf33f839f604cda53))) (N 294467192 (N 294467190 (L 0xc47c58ef699b3516d68ed88c39dd30fab) (nl 294467191 0x5156770aecddcfea1a12ed212f8bdfc0fd9 0x2cbbf8a68d6e0013cb38a1153053a5a0115)) (N 294467202 (nl 294467193 0x5160c81509d7302cbc77d77552fb401c959 0x6e9fd83620ee6d0467ee9693b39252974f) (nl 294467203 0x60aebd941e5d6af2157a96d744a438f0b 0x62bf7321f3e51e4e34ca2babb57599dfb)))) (N 294467214 (N 294467209 (N 294467205 (L 0x34a1b839e0fb31e467b22f44249b72b1fb) (nl 294467208 0x4bd44b4ea7c0a5175e4a335f5da01c9fedf 0x25df81337344a3e30a3f1e2672ce73a5b)) (N 294467210 (L 0x27f036c148cc573f299cdc0d03cbbe51b) (nl 294467211 0x2a00ec4f1e540a9b34cbee737ff4f919b 0x3caf5d371715d774e322ffd27298e1f21f))) (N 294467217 (N 294467215 (L 0x2cf2add1941ac953bbeceb8f3fa0d7c3) (nl 294467216 0x4dfe06aeec95ff15b0e638d64cb6e6b3 0xb064250856ec5dac3145d31f5a4cda53)) (N 294515791 (nl 294515790 0xc46be3b887b851666cc8c03ed3bc70a15 0x51566c13acbe7477592eef4d4901a37dc19) (nl 294515792 0x6feddf00e9dc4f6bd9d19c1cb1c46aa0f5 0x51658083fd4fbb25c492d25085a9f2383af)))))) (N 447557214 (N 294515817 (N 294515809 (N 294515804 (N 294515802 (L 0x5476a1096a32a03b61eadecdc1fe6a3286f) (nl 294515803 0x60a8293a846219c077d90e02d198aea2b 0x62b8dec859e9cd1c9728a2d7426a0f91b)) (N 294515805 (L 0x34a14ef4475b715502563210b0e0371bdb) (nl 294515808 0x4bd430fd4158bb0d8d103711c0d414e68bf 0x25df81337344a3e2f637679f47b9c916b))) (N 294515814 (N 294515810 (L 0x27f036c148cc573f1586fc73b88b2a05b) (nl 294515811 0x2a00ec4f1e540a9b34cbee737ff4f919b 0x3caf65261cffddc91e3bdfa27a87e1f21f)) (N 294515815 (L 0x2c20229e54d3180272ebcb18a499da23) (nl 294515816 0x4d2b7b7bad4e4dc467e5185fb1afe913 0xb064250856ec5dac3145d31f5a4cda53)))) (N 447557203 (N 447557186 (N 447557184 (L 0xc45826abb9c998c6d06d832a06b0fddd5) (nl 447557185 0x2fa377f6039b89c3063021dae68344affd9 0x515b4811cd699cd76ab08b7800ee10220d5)) (N 447557187 (L 0x516177d8e93c454835fee634b38594cb505) (nl 447557202 0x156f7a10a51259aa7403b338930911f70c9 0x60b116cc4775ac4a4a18d70c2a4438f0b))) (N 447557208 (N 447557204 (L 0x62c1cc5a1cfd5fa669686be09b1599dfb) (nl 447557205 0x34a411bce63c6d4ab93a1996f2ef72b1fb 0x48eccbff33f3d5243ddfd855223b031e309)) (N 447557210 (nl 447557209 0x25e1da6b9c5ce53b3edd5e5b586e73a5b 0x27f28ff971e498975e3b1c41e96bbe51b) (nl 447557211 0x2a034587476c4bf3696a2ea86594f919b 0x12507260b473202651988d5a585497fd649))))) (N 447605809 (N 447605786 (N 447557217 (N 447557215 (L 0x2d184154259eded705d0eedd99a0d7c3) (nl 447557216 0x4e239a317e1a1498faca3c24a6b6e6b3 0xb089b88ae870732f7b29d66db44cda53)) (N 447605784 (L 0xc48f22b0b2b428d7d78205c7a6664ee3f) (nl 447605785 0x15845a7d53ffea1677b290d786da9cf1af9 0x515d42b0c0b9e99b6c4db0ecdc40557eab5))) (N 447605803 (N 447605787 (L 0x51658536c31166012c243eace7da9ab9ee5) (nl 447605802 0x5476a15949ac105f49d0c2c2605b57c7b2f 0x5e9c26728f471fcdb85502061738aea2b)) (N 447605805 (nl 447605804 0x62b9068d4faea49bf34b02bae20a0f91b 0x34a385601967761dc6565e5e6ad4371bdb) (nl 447605808 0x48ecb1adcd8beabe8a49ccc440eda359e49 0x25e1da6b9c5ce53b2ad5a7d42d59c916b)))) (N 447605817 (N 447605814 (N 447605810 (L 0x27f28ff971e498974a253ca89e2b2a05b) (nl 447605811 0x2a034587476c4bf3696a2ea86594f919b 0x125072dfa4d1c08b954a1b5758d387fd649)) (N 447605815 (L 0xb5ff61f032378d67aab0b4cfe99da23) (nl 447605816 0x4d2df7cb099bc5ba2a0b1699abafe913 0xb089b88ae870732f7b29d66db44cda53))) (N 469427186 (N 469427184 (L 0xc47b65a3e4c570383b26b9a94ad8d135f) (nl 469427185 0x2fa377f6039b89c3063021dae68344affd9 0x12862a032b61461f7490898639bd65f32d5)) (N 469427202 (nl 469427187 0x12883ab8b9b1cf1d271d3ac2895bddfe705 0x156f7a109ac943351517e261a90002602c9) (nl 469427203 0x60b116cc4775ac4a4a18d70c2a4438f0b 0x62c1cc5a1cfd5fa669686be09b1599dfb))))))) (N 481139833 (N 480410817 (N 480410786 (N 469427214 (N 469427209 (N 469427205 (L 0x34a411bce63c6d4ab93a1996f2ef72b1fb) (nl 469427208 0x48eccbff33f3d5243ddfd855223b031e309 0x25e1da6b9c5ce53b3edd5e5b586e73a5b)) (N 469427210 (L 0x27f28ff971e498975e3b1c41e96bbe51b) (nl 469427211 0x2a034587476c4bf3696a2ea86594f919b 0x12507260b473202651988d5a585497fd649))) (N 469427217 (N 469427215 (L 0x2d184154259eded705d0eedd99a0d7c3) (nl 469427216 0x4e239a317e1a1498faca3c24a6b6e6b3 0xb089b88ae870732f7b29d66db44cda53)) (N 480410784 (L 0xc48f22b0b2b428d7d78205c7a6664ee3f) (nl 480410785 0x15845a7d53ffea1677b290d786da9cf1af9 0x1286236ed1c7a14e5bd8ca30cefb7f60cb5)))) (N 480410808 (N 480410803 (N 480410787 (L 0x12883424645de32ba58be09b845203a50e5) (nl 480410802 0x156f6d456c8635454fba0acebea01b1ad2f 0x5e9c267e6ca58a37745b4ccb4acc6340f)) (N 480410804 (L 0x62b906992ebb6832e32a7915c1965b58f) (nl 480410805 0x34a38560d38f938d14172da80ab809d63f 0x48ecb1adcd8beabe8a49ccc440eda359e49))) (N 480410811 (N 480410809 (L 0x25e1da6b9c5ce53b2ad5a7d42d59c916b) (nl 480410810 0x27f28ff971e498974a253ca89e2b2a05b 0x2a034587476c4bf3696a2ea86594f919b)) (N 480410815 (nl 480410814 0x125072dfa4d1c08b954a1b5758d387fd649 0xb5ff61f032378d67aab0b4cfe99da23) (nl 480410816 0x4d2df7cb099bc5ba2a0b1699abafe913 0xb089b88ae870732f7b29d66db44cda53))))) (N 481139814 (N 481139803 (N 481139786 (N 481139784 (L 0xc47b65a3e4c570383b26b9a94ad8d135f) (nl 481139785 0x545437ee4f83a208f6699071dd841ae93e0 0x545648a3dd5929bc518a5220782a7ee6489)) (N 481139787 (L 0x54585959659ebddc82a2443f2147dade3e9) (nl 481139802 0x156f6e724c694e9890930c2e551968f6519 0x56e2a24055664ac19443fd32f628f072d44))) (N 481139808 (N 481139804 (L 0x56a4acf9b66ade0b38242c48767f3afea59) (nl 481139805 0x5685b256594d97894294b99bddf54bd1889 0x54769b8ed9f51110bd2d3088a006a0ee569)) (N 481139810 (nl 481139809 0x25e1da6b9c5ce53b2ad5a7d42d59c916b 0x27f28ff971e498974a253ca89e2b2a05b) (nl 481139811 0x2a034587476c4bf3696a2ea86594f919b 0x125072dfa4d1c08b954a1b5758d387fd649)))) (N 481139822 (N 481139817 (N 481139815 (L 0x6e7306d0377a07ab91e1692a3099da23) (nl 481139816 0x8f7e5fad8ff53d6d86dab6713dafe913 0xb089b88ae870732f7b29d66db44cda53)) (N 481139820 (L 0x12317835a638db46d4d863c6174937d1f01) (nl 481139821 0x12f48f9293cefbb7498cc328b4efa0152ce 0x126729e3f42cfe8554bc0e98a5ac7463d26))) (N 481139827 (N 481139823 (L 0x12693a9982bbd90145afb02cdfdaf8c822e) (nl 481139826 0x1550737460eaec7b1df26bedaddce7e89c6 0x3e1ad56aecad965980f426207973196914)) (N 481139829 (nl 481139828 0x46f13054e6cd6978d68982c6094c9d50a6 0x3e3be0c3d59b3e18984f35d96b7e4b0c0e) (nl 481139832 0x6caf6e71b88c75b61ce99bbe2ddcfad016 0xfa2e073a6fe8d38e1d365b82b38ee9f94)))))) (N 621836792 (N 621788197 (N 481139847 (N 481139844 (N 481139834 (L 0xfc3ebcc845c65916a6a8a3e67e2dafe8e) (nl 481139835 0x18793b5da3aac2ab93ad9561634bd60d26 0x61117133e329db0b58b4642ffdab508c96)) (N 481139845 (L 0x6e72921140ba1a2cd0439d9412a069a6) (nl 481139846 0x8f7deaee99354feec53ceadb1fb67896 0xb08943cbf1b085b0b98c0ad7965369d6))) (N 621788192 (N 621788190 (L 0xc47d7d69ac53d6b2cba4eb5364eaaa37e) (nl 621788191 0x4e7c36fd967f8dbe0adb4fcb85b00e19299 0x6fcd3cf2ff0ca3e3fbefcdc9567828353f)) (N 621788193 (L 0x4e6fe741d5d328e6e6f19c41cfdeb4b73bf) (nl 621788196 0x4f7587aab1110a795c8e76479d850efc02f 0x1192e26713f2f95a77bf15b9f01503e30b)))) (N 621788211 (N 621788208 (N 621788198 (L 0x11b3edbff14b749039b40f07372219f1fb) (nl 621788199 0x642f3fb5eb0dc6c4bd62effe9d7058f7bf 0x6301bdb8a8cde81a73c0105ab7e241aadb)) (N 621788209 (L 0x25df8133911500d741b9877a943e521db) (nl 621788210 0x27f036c1669cb4337003d089973e7931f 0x2a00ec4fb55d605a6b017d09c3dcf0dbf))) (N 621788216 (N 621788214 (L 0xe374d17acf83969944f4674fea7e1f21f) (nl 621788215 0x6f0954da7d2b9629bc06e504a763a60b 0x9014adb7d5a6cbebb100324bb479b4fb)) (N 621836790 (nl 621788217 0xb12006952e2201ad89e3c5dd69ec6b19 0xc47a277c36a03dcf757938e27f5f4afa9) (nl 621836791 0x4e7c36fd967a7bda2659765d74c394ed299 0x6fccd3ad656d000b535893ba19582a351f))))) (N 621836817 (N 621836808 (N 621836797 (N 621836793 (L 0x4e7a2648099cdb67fa54583d82e691f44ef) (nl 621836796 0x4f7594d364451870392994d8c1d6e34a02f 0x119279217a5344475de501dfa56ce3e30b)) (N 621836798 (L 0x11b3847a57abbf7d1fd9fb2cec79f9f1fb) (nl 621836799 0x642ed670516e22ec14cbb31d9597fd619f 0x63010e44a8c3c5cc3ed67da479c1c614bb))) (N 621836811 (N 621836809 (L 0x25df813391c14943ca30f9853ba358a4b) (nl 621836810 0x27f036c16748fc9fe9808e59ac74b993b 0x2a00ec4fb55d605a6b03402877162eaff)) (N 621836815 (nl 621836814 0xe37702ee02d700721d7047a1307e1f21f 0x6e36c9a73de3e4d88d92c68a6763a60b) (nl 621836816 0x8f422284965f1a9a828c13d17479b4fb 0xb04d7b61eeda505c5b6fa76329ec6b19)))) (N 774878197 (N 774878186 (N 774878184 (L 0xc47c58ef69f1805a25998598bd4fd8369) (nl 774878185 0x1582505c7552ef5df9e86b1961fcb63c049 0x4e7e5bc01098299dc7901757b3cd0c6483f)) (N 774878187 (L 0x4e7a3a54f5e4398cbd1e78ac86d3d3897af) (nl 774878196 0x4ebba7d6d41ddd8625a25071397ecf59885 0x1192e26713f2ff80c02ca2c15988cde30b))) (N 774878208 (N 774878198 (L 0x11b3edbff14b7ab682219c0ea095e3f1fb) (nl 774878199 0x642f8adce895f919011b9b99c005acdbe9 0x6301bdb8a8cdf467049b2a698ac9d5aadb)) (N 774878210 (nl 774878209 0x25e1da6bba2da493fd065d5f7f914dbdb 0x27f28ff98fb557f02b7ae135141aad169) (nl 774878211 0x2a03458a3ed874cf8418ff7239e22f1e9 0xe374d17acf83f8fdcbcd47e0bd87fd649)))))))) (N 938222786 (N 797525817 (N 796748197 (N 774926808 (N 774926786 (N 774878217 (N 774878215 (L 0x6f2ee85d0f0bf62bc0db5e3574a28e0b) (nl 774878216 0x903a413a67872bedb6b234472ae20f03 0xb1459a17c00261af907858d639c93943)) (N 774926784 (L 0xc47a277c36a0a033fc5219735269293d3) (nl 774926785 0x158249c81bb8f5206f5ef83bea672c27179 0x4e7e4c65ea30e1b8d9a4b4357ae30eae37f))) (N 774926797 (N 774926787 (L 0x4e7a2afacf7cf1a7cf33158a4de9d3897af) (nl 774926796 0x4ebbb4ff8751cf7e0a30ccdc41996808265 0x119279217a4de82a416e7f72d456ade30b)) (N 774926798 (L 0x11b3847a57abbfe5428694f0a6c063f1fb) (nl 774926799 0x644fe4401da452577a3ec48624e5309729 0x63010e44a8c4227ee03ee566e1249a14bb)))) (N 774926816 (N 774926811 (N 774926809 (L 0x25e1da6bbad9ed0085a80a30b87ff8a4b) (nl 774926810 0x27f28ff99061a05ca4f79f0529515993b 0x2a03458a3ed874cf841ac290ed1b6cf29)) (N 774926814 (L 0xe37702ee02d762d6a44928320387fd649) (nl 774926815 0xbab1d24262926ccb16bf470ddf3ee0b 0x8f449ed3f308dd0f008010b88689b163))) (N 796748185 (N 774926817 (L 0xb04ff7b14b8412d0da46354799c93943) (nl 796748184 0xc47c58ef69f186dc506322e50f0161bb3 0x1582505c7552ef5df9e86b1961fcb63c049)) (N 796748187 (nl 796748186 0x12841975b7965c0d0a82767f9d69f666a3f 0x128834245f237027ff81364f043985c89af) (nl 796748196 0x156f783cac86d6568bf4756cd8c1824ca85 0x48ab3d979464781f42e902181f58ae0866f))))) (N 797525786 (N 796748211 (N 796748208 (N 796748198 (L 0x48ad4e4d2239ffd29f0ccf3022afc57a6bf) (nl 796748199 0x642f8adce895f919011b9b99c005acdbe9 0x49a6ac22f0d70ea202451aa57ea1a9f841f)) (N 796748209 (L 0x25e1da6bba2da493fd065d5f7f914dbdb) (nl 796748210 0x27f28ff98fb557f02b7ae135141aad169 0x2a03458a3ed874cf8418ff7239e22f1e9))) (N 796748216 (N 796748214 (L 0xe374d17acf83f8fdcbcd47e0bd87fd649) (nl 796748215 0x6f2ee85d0f0bf62bc0db5e3574a28e0b 0x903a413a67872bedb6b234472ae20f03)) (N 797525784 (nl 796748217 0xb1459a17c00261af907858d639c93943 0xc47a277c36a0a033fc5219735269293d3) (nl 797525785 0x158249c81bb8f5206f5ef83bea6771acf19 0x1286236ed1c7a14e5bd8ca30cefb7f8857f)))) (N 797525808 (N 797525797 (N 797525787 (L 0x12883424645de32ba58be09b845203cc9af) (nl 797525796 0x156f6d456c8635454fba0acebea01af3465 0x48a0e20e86ff32064f2ba92226e99d0b06f)) (N 797525798 (L 0x48ad385ea238bc409d745bc95a891698c99) (nl 797525799 0x642edb68eafe4e7c67e7d4bfdaa06a9729 0x49a6963470d5cab41e03f746cb96682d89f))) (N 797525811 (N 797525809 (L 0x25e1da6bbad9ed0085a80a30b87ff8a4b) (nl 797525810 0x27f28ff99061a05ca4f79f0529515993b 0x2a03458a3eda403b5066c7b7ab496cf29)) (N 797525815 (nl 797525814 0xe37702ee02d762d6a44928320387fd649 0xbab1d25fdc553fad25e5b24121ad303) (nl 797525816 0x8f449ed5d0018f7c29241d301bd0e1f3 0xb04ff7b52f479b1ab12dacd7d1040c3f)))))) (N 798254838 (N 798254811 (N 798254797 (N 798254786 (N 798254784 (L 0xc47c58ef69f186dc506322e50f0161bb3) (nl 798254785 0x545437ee4f83a208f6699071dd841ae93e0 0x545648a3dd5929bc5126c15905e5700e489)) (N 798254787 (L 0x5458595960644ad8dcaba0041cc0f2de3e9) (nl 798254796 0x23f4eaff8f6b10e52f7290aaf57168f6519 0x55ca084b9787029e1e8c3ea9b6760246624))) (N 798254808 (N 798254798 (L 0x55cc190125521003068cc5611997c02b179) (nl 798254799 0x55c7f7960965b271a76657c8ef199a2ec89 0x63012112cb10dba340a912aed84b0d1fa9)) (N 798254809 (L 0x25e1da6bbad9ed0085a80a30b87ff8a4b) (nl 798254810 0x27f28ff99061a05ca4f79f0529515993b 0x2a03458a3eda403b5066c7b7ab496cf29)))) (N 798254821 (N 798254816 (N 798254814 (L 0xe37702ee02d762d6a44928320387fd649) (nl 798254815 0x6e7306d21f4a84013f078ef2e2fcd303 0x8f7e5faf77c5b9c33400dc39f012e1f3)) (N 798254817 (L 0xb089b8ba5f4fb7adeaf367620f9417e1) (nl 798254820 0xc47c58ef69f21e16329196f07937d1f01 0x12f48f9293cefbb7498cc328b4efa0152ce))) (N 798254826 (N 798254822 (L 0x126729e3f4190a0c30cd8fbdbd55ff0f326) (nl 798254823 0x12693a9981ee91bf8c89250195118e73e2e 0x178d3f023d6a962e4536634143bd87e89c6)) (N 798254828 (nl 798254827 0x3e1ad56aeb6e4ec74425bd0908bf70377a 0x46f13054e6cd6978d68982c6094c9d50a6) (nl 798254829 0x3e3be0c3c8c6c9fd061b970ed6edc1506a 0x907c274f808710e8912910f78be6fad016))))) (N 938174191 (N 798254846 (N 798254841 (N 798254839 (L 0x3f141bb427cf757dab13df61705d65874) (nl 798254840 0x433137f6adb6c5a35c581595a94173c2e 0x1c588fc797af52291958e08583d3cf93b6)) (N 798254844 (L 0x1c4d9ecbb7fc914fc4aa72763ad4d91446) (nl 798254845 0x6e72921140ba1a2cd0439d9412a069a6 0x8f7deaee99354feec53ceadb1fb67896))) (N 938174185 (N 798254847 (L 0xb08943cbf1b085b0b98c0ad7965369d6) (nl 938174184 0xc47d7d69ac53d6b2cba4eb5364eaaa37e 0x192833e4fc9903d9e48fdb4c95d8e5eb6c9)) (N 938174187 (nl 938174186 0x4b92bb0580a7948ebb030df107ff8654b09 0x4b96dc709c52a3f573059cc3243db545a79) (nl 938174190 0x4bd428875fd714d60572971b053be24a9a1 0x400ad75e585bd9271c3f2d42f40a32f28b)))) (N 938174211 (N 938174208 (N 938174192 (L 0x6fcd881a042fc36fb9c05a6b544a384f69) (nl 938174193 0x402be2b735b4545cde3426903a46b7737b 0x6e9fbaf6724b24a76f508d60103189ec5b)) (N 938174209 (L 0x1fb03211c543350fece9d4576ab032d5b) (nl 938174210 0x23a9faf950c36ebae05e82582d3e5d769 0x29febadcfcc6b2f5c83505e1af85e9be9))) (N 938174216 (N 938174214 (L 0x3caf420ee9caa16d6af22ce7195ead5449) (nl 938174215 0x6f3164ac6b5f9469f170f4d63bbb1add 0x903cbd89c3daca2be66a421d48d129cd)) (N 938222784 (nl 938174217 0xb14816671c55ffedc02c601d64671d6d 0xc48f4a75a87af2d000abf89bb6bb1f09d) (nl 938222785 0x15845aa518f6057b140ea4c580dadbd67f9 0x4b92abab5a404ca9cd199e68ad66925d649))))))) (N 951344791 (N 949838211 (N 938222816 (N 938222808 (N 938222791 (N 938222787 (L 0x4b96cd1675eb5c10851a39a0eb53b545a79) (nl 938222790 0x4bd435b0130b06cdea0113860d52610ddf9 0x400a6e18bebc354e73a70ed292955dd28b)) (N 938222792 (L 0x6fede17d393e05b59bd2738a61e95e3aa9) (nl 938222793 0x402b79719c14b084359ce8be99863df37b 0x6e9f0b82724102593a6707d22ec2b7963b))) (N 938222811 (N 938222809 (L 0x1fb494f82bea08c19dfdc6e524843f9cb) (nl 938222810 0x23a9faf950c36ebae05e82582d3ea74a9 0x29febadc820bc1ed5ec34dd41586e9be9)) (N 938222814 (L 0x3caf65261cffd80af879eaec2dbeada309) (nl 938222815 0x6e81f0ac614e80a6302dd97400b41d3d 0x8f8d4989b9c9b668252726bb0dca2c2d)))) (N 949838190 (N 949838185 (N 938222817 (L 0xb098a2671244ec2a197646b784671d6d) (nl 949838184 0xc47dbedc0dddd89d7080a5bb000394bbd 0x1582550ee5a4c96713d2211aa30971d16c9)) (N 949838186 (L 0x12841975b7965c0d0a82767f9d69f669469) (nl 949838187 0x128834245f237027ff81364f043985a1679 0x156f783cac86d6568bf4756cd8c18251ed9))) (N 949838193 (N 949838191 (L 0x48a50c3f259f7fcf9a5b1d5d36ce453cfe9) (nl 949838192 0x6fcd881a042a447598178aa4addd55d969 0x48af4ff874d7db40d01432bc5d7048a9d99)) (N 949838209 (nl 949838208 0x48eccc4f1ec57512b7072823204d2e021b9 0x25e1da6bba2da493fd065d5f8a216d4eb) (nl 949838210 0x27f28ff98fb557f0e380b5afddf636169 0x2a034587de75a1b29f9fcd58e54a2f1e9))))) (N 950615808 (N 950615785 (N 949838216 (N 949838214 (L 0x3caf420ee9caad51d921afa673587fd649) (nl 949838215 0x2d1fb6423a8aeff05dab64797bbb1add 0x4e2b0f1f930625b252a4b1c088d129cd)) (N 949838217 (L 0xb098a2671244ec2a197646b784671d6d) (nl 950615784 0xc48f4a75a8792764345e124328501049d 0x15824a17a5a47ed5f04205c6782a06c8599))) (N 950615790 (N 950615786 (L 0x1286236ed1c7a14e5bd8ca30cefb7d3c5a9) (nl 950615787 0x12883424645de32ba58be09b845203ccc79 0x156f6d456c8635454fba0acebea01af39f9)) (N 950615792 (nl 950615791 0x48ab2e8d593707037a8f8b07eca8b9cdd59 0x6fccd8a604259b635f231dc42fe00cdaa9) (nl 950615793 0x48af4ff876c059a5babe1775be6a4f36db9 0x48ecb6609ec432f03e925114c3c8a4e9019)))) (N 950615816 (N 950615811 (N 950615809 (L 0x25e1da6bbad9ed0099b2a5d1373a3f9cb) (nl 950615810 0x27f28ff99061a05d8002ef66f7c0254a9 0x2a034587de776d1e6bed959e56b16cf29)) (N 950615814 (L 0x3caf65261cffe3ef66a96dab87b87fd649) (nl 950615815 0x6e81f0ae491dc493d786b40ddfd9161d 0x8f8d498ba198fa55cc800154ecef250d))) (N 951344785 (N 950615817 (L 0xb098a26af6024e2b82efdca9dd34449d) (nl 951344784 0xc47dbedc0dddd89d7080a5bb000394bbd 0x545437ee4f83a208f6699071dd84eb7acc0)) (N 951344787 (nl 951344786 0x545648a3dd5929bc5126c15905e5700e489 0x5458595960644ad8dcaba0041cc0f2de3e9) (nl 951344790 0x156f6e724c694e9890930c2e551968f6519 0x55102877ba6adecab58ae69f218d7ee27a4)))))) (N 951344846 (N 951344821 (N 951344811 (N 951344808 (N 951344792 (L 0x550e17c22c9557175963e07a9014c0102a9) (nl 951344793 0x5512392d3af731bcc7bdb3bd587b6940599 0x6e9f1e50985f7a34cc3eda61ca9e5586c9)) (N 951344809 (L 0x25e1da6bbad9ed0099b2a5d1373a3f9cb) (nl 951344810 0x27f28ff99061a05d8002ef66f7c0254a9 0x2a034587de776d1e6bed959e56b16cf29))) (N 951344816 (N 951344814 (L 0x3caf65261cffe3ef66a96dab87b87fd649) (nl 951344815 0x6e7306d21f4a84027fb148facea14283 0x8f7e5faf77c5b9d0e4b5e256d6ff9d61)) (N 951344817 (L 0xb089b894592285dfa36045ccc61417e1) (nl 951344820 0x3abfba8633718fa35f8df4976f137d1f01 0x12f48f3354d646a5be5cfeab600f0983458)))) (N 951344835 (N 951344832 (N 951344822 (L 0x126706a9a9b09e3805b849faa3e1a15b350) (nl 951344823 0x1269175f378625eb6173df3e7b9d2e73780 0x1550737460ea95f547224ca5fbd112e3d18)) (N 951344833 (L 0xfa2e073a6fe8d38e19f25447693b089fa) (nl 951344834 0xfc3ebcc845c659166c2c28989791e98ea 0x18793b5da3aac2ab93ad9561634bd60d26))) (N 951344840 (N 951344838 (L 0x9c1a248d498dad1ecb2646fd8f75508c96) (nl 951344839 0x3f141bb427cf757da12c97a70ebcb911a 0x433137f6adb6c5a317e6b989210e1a00a)) (N 951344844 (nl 951344841 0x1c588fc7aada23224dedc2805be7e993b6 0x1c4d9ecbb7fc914fc4aa72763ad4d91446) (nl 951344845 0xb9c09652e8edab08bb667fa394f5278 0x8f394d91536b46667c7f9d1f205ca220))))) (N 961550811 (N 961550790 (N 961550785 (N 951344847 (L 0xb044a66eabe67c2870d2bba5717cfa00) (nl 961550784 0xc47b28df45ca8291c87a50503b577dfc8 0x15824a17a5a47ed5f04205c6782a06c8599)) (N 961550786 (L 0x1286236ed1c7a14e5bd8ca30cefb7d3c5a9) (nl 961550787 0x12883424645de32ba58be09b845203ccc79 0x156f6d456c8635454fba0acebea01af39f9))) (N 961550793 (N 961550791 (L 0x400a6e18c657c2e9eea094b5972193c40b) (nl 961550792 0x6fccd8a604259b635f231dc42fe00cdaa9 0x402b797213db587ab297f8352ffbcc79bb)) (N 961550809 (nl 961550808 0x6e9f0b82724102593a66f8c8a040d1963b 0x25e1da6bbad9ed0099b2a5d1373a3f9cb) (nl 961550810 0x27f28ff99061a05d8002ef66f7c0254a9 0x2a034587de776d1e6bed959e56b16cf29)))) (N 972485785 (N 961550816 (N 961550814 (L 0x3caf65261cffe3ef66a96dab87b87fd649) (nl 961550815 0x6e81f0ae491dc493d786b40ddfd9161d 0x8f8d498ba198fa55cc800154ecef250d)) (N 961550817 (L 0xb098a26af6024e2b82efdca9dd34449d) (nl 972485784 0xc47dbedc0dddd89d7080a5bb000394bbd 0x15824a17a5a47ed5f04205c6782a06c8599))) (N 972485790 (N 972485786 (L 0x1286236ed1c7a14e5bd8ca30cefb7d3c5a9) (nl 972485787 0x12883424645de32ba58be09b845203ccc79 0x156f6d456c8635454fba0acebea01af39f9)) (N 972485792 (nl 972485791 0x400a6e18c657c2e9eea094b5972193c40b 0x6fccd8a604259b635f231dc42fe00cdaa9) (nl 972485793 0x402b797213db587ab297f8352ffbcc79bb 0x6e9f0b82724102593a66f8c8a040d1963b))))))))) (N 1442642190 (N 1266953216 (N 1113859965 (N 973214821 (N 973214790 (N 972485816 (N 972485811 (N 972485809 (L 0x25e1da6bbad9ed0099b2a5d1373a3f9cb) (nl 972485810 0x27f28ff99061a05d8002ef66f7c0254a9 0x2a034587de776d1e6bed959e56b16cf29)) (N 972485814 (L 0x3caf65261cffe3ef66a96dab87b87fd649) (nl 972485815 0x6e81f0ae491dc493d786b40ddfd9161d 0x8f8d498ba198fa55cc800154ecef250d))) (N 973214785 (N 972485817 (L 0xb098a27082f355a23044a1699e54449d) (nl 973214784 0xc47dbedc0dddd89d7080a5bb000394bbd 0x545437ee4f83a208f6699071dd841ae93e0)) (N 973214786 (L 0x545648a3dd5929bc518a5220782a7ee6489) (nl 973214787 0x54585959659ebddc82a2443f2147dade3e9 0x156f6e724c694e9890930c2e551968f6519)))) (N 973214810 (N 973214793 (N 973214791 (L 0x55102877ba6adecab58ae69f219dca41924) (nl 973214792 0x550e17c22c9557175963e07a9014c0102a9 0x5512392d42739c3c2f8d64b4c1df7b40599)) (N 973214808 (L 0x6e9f1e50985f7a34cc3eda61ca9e5586c9) (nl 973214809 0x25e1da6bbad9ed0099b2a5d1373a3f9cb 0x27f28ff99061a05d8002ef66f7c0254a9))) (N 973214815 (N 973214811 (L 0x2a034587de776d1e6bed959e56b16cf29) (nl 973214814 0x3caf65261cffe3ef66a96dab87b87fd649 0x6e7306d21f4a84027fb148facea14283)) (N 973214817 (nl 973214816 0x8f7e5faf77c5b9d0e4b5e256d6ff9d61 0xb089b894592285dfa36045ccc61417e1) (nl 973214820 0x3abfba8633718fa35f8df4976f137d1f01 0x12f48f9293cefbb7498cc328b4efa0152ce))))) (N 973214846 (N 973214829 (N 973214826 (N 973214822 (L 0x126729e3f42cfe8554bc0e98a5ac7463d26) (nl 973214823 0x12693a9982bbd90145afb02cdfdaf8c822e 0x1550737460eaec7b1df26bedaddce7e89c6)) (N 973214827 (L 0x3e1ad56aecad965980f426207973196914) (nl 973214828 0x46f13054e6cd6978d68982c6094c9d50a6 0x3e3be0c3d59b3e18984f35d96b7e4b0c0e))) (N 973214834 (N 973214832 (L 0x6caf6e71b88c75b61ce99bbe2ddcfad016) (nl 973214833 0xfa2e073a6fe8d38e1d365b82b38ee9f94 0xfc3ebcc845c65916a6a8a3e67e2dafe8e)) (N 973214844 (nl 973214835 0x18793b5da3aac2ab93ad9561634bd60d26 0x61117133e329db0b58b4642ffdab508c96) (nl 973214845 0x6e72921140ba1a2cd0439d9412a069a6 0x8f7deaee99354feec53ceadb1fb67896)))) (N 1113859956 (N 1113859951 (N 973214847 (L 0xb08943cbf1b085b0b98c0ad7965369d6) (nl 1113859950 0xc47d7d69ac53d6b2cba4eb5364eaaa37e 0x4e7cc436f528921dd62ad09cfd5c2c11a99)) (N 1113859952 (L 0x7bb3a11f1a751e62d7395c7c27e62f211f) (nl 1113859953 0x4e7ab38167ca9ea09ae748b63911e8dbbbf 0x4f76e109b2f9290a1f20f9893d54313fa2f))) (N 1113859959 (N 1113859957 (L 0x1194b20ef49a4e71fcd3e0e23c1ec1a52b) (nl 1113859958 0x11b5bd67d1f2c9a7bec814d214c3322adb 0x77d44cb5e5edf11f3549ab58ecbdce4d9f)) (N 1113859963 (nl 1113859962 0x630c764489f8943423ce6a8f0fdc208b5f 0x5fb80fd26f89670b9820ee1725d4cec6b) (nl 1113859964 0x61c8c56045111a67b7643c1e3e9dbd21b 0x34941807af07f6c1e593811ad019c6329f)))))) (N 1266949956 (N 1113863199 (N 1113863191 (N 1113859976 (N 1113859974 (L 0x1ae462c6a792e5cba3927a1ad5feb7dc1f) (nl 1113859975 0x74d8816d1ba3f48ba07534370c5ca86b 0x95e3da4a741f2a4d956e817e1972b75b)) (N 1113859977 (L 0xb6ef3327cc9a600f88c0e1d97cb0c585) (nl 1113863190 0xc571de42a572342ee3e75818aa2b6e569 0x4e7c36fd967f8dbe0adb4fcb85b00e19299))) (N 1113863196 (N 1113863192 (L 0x6fee484683815bae2e7bd68fbed228353f) (nl 1113863193 0x4e6fe741d5803c57217b2535a475a1573bf 0x4f7587aab1110a795c8e7739471a78b1a2f)) (N 1113863197 (L 0x1d11c98cc1eb6a7f5b20b62d41106bd05b) (nl 1113863198 0x91e2ffc917c7330199f1ed8509b3da8c3b 0x64504b096f827e8eefeef8c505ca58f7bf)))) (N 1113863215 (N 1113863204 (N 1113863202 (L 0xa53af7c80f1af56c89284f90915bd1b2bf) (nl 1113863203 0x60aebd9450c05b45803cfa64383be52bb 0x62bf732357d264f9d93a0de58ec3a2c1b)) (N 1113863205 (L 0x34a382e3da95ed18c49923dce47ab7529f) (nl 1113863214 0x4bd44b4ea7c0fa8a520b1f8a6707773fedf 0x6f0954da7d2b9629a179e3084c5ca86b))) (N 1266949944 (N 1113863216 (L 0x9014adb7d5a6cbeb9673304f5972b75b) (nl 1113863217 0xb12006952e2201ad89e3c5dd69ec6b19 0xc46be3b887ba3d5d0f06b5e2f2bf4afa9)) (N 1266949946 (nl 1266949945 0x1640b69f37097705e79d06a93d206baa049 0x4e7edbf22780042caf36d9e642074bd6087) (nl 1266949947 0x4e7aba870c4bc1109586d17442a0adb14b7 0x4ebd0135d605e017f028331eff0561e3d17))))) (N 1266953185 (N 1266949964 (N 1266949959 (N 1266949957 (L 0x1196e5fe774a05d36b7f3586c45353a52b) (nl 1266949958 0x11b7f15754a281092d7369769cf7c42adb 0x77d44cb5de531b48726e8dfcd9b6fce5e9)) (N 1266949962 (L 0x630c764489f89444c43c9b751570255989) (nl 1266949963 0x5fba690a98a20ac85397fec2a2b16ec6b 0x61cb1e986e29be2472db4cc9bb7a5d21b))) (N 1266949975 (N 1266949965 (L 0x3491e910f1170792d1223c7a56b6b900c9) (nl 1266949974 0x1ae4885a2a2470076f49ec27318955c049 0x74d8e7059cc152319960edc48ac6a86b)) (N 1266949977 (nl 1266949976 0x95e43fe2f53c87f38e5a3b0b97dcb75b 0xb6ef98c04db7bdb5828f2c64548d93af) (nl 1266953184 0xc571e49c2d7e4be38282d11301fc891d3 0x15846111ad9a3ada9d112ba5c882563c049)))) (N 1266953199 (N 1266953196 (N 1266953186 (L 0x4e7e5bc01098299dc7901757b3cd0c6483f) (nl 1266953187 0x4e7a3a54f572e1988a46a5e61df46e897af 0x4ebba7d6d41ddd8625a25071397ecf8114f)) (N 1266953197 (L 0x1d13fd7c449b27f671cc49842a7e35d05b) (nl 1266953198 0x91e767a81d26a7c97edb872b731ba48c3b 0x642f8adce895f919011b9b99c005acdbe9))) (N 1266953204 (N 1266953202 (L 0x18d92c09c3f36ca388941a88cb759bc3ae9) (nl 1266953203 0x60b116cc79de6145a0981a83efa2852bb 0x62c1cc5b80f62fa1e5520df017f0e2c1b)) (N 1266953214 (nl 1266953205 0x34a153ed1ca4fde9b028c1cd6870f7dac9 0x48eccbff33f37d349bc54b58b7d4351e309) (nl 1266953215 0x6f2ee85d0f0bf62ba72be503c2c6a86b 0x903a413a67872bed9c25324acfdcb75b))))))) (N 1430245945 (N 1289552199 (N 1288819964 (N 1288819956 (N 1288819945 (N 1266953217 (L 0xb1459a17c00261af907858d639c93943) (nl 1288819944 0xc48f22b0b2b614ce79bffb6bc569293d3 0x1640b69f37097705e79d06a93d206baa049)) (N 1288819946 (L 0x128646fda910687be444dcbb7f40f14a287) (nl 1288819947 0x128857b336e5a4cf907c1395c84948ae6b7 0x157023c56ab836b8345b24d1dd978f33317))) (N 1288819959 (N 1288819957 (L 0x48abb4e2730c3eb6225c3d18d91863f1a0f) (nl 1288819958 0x48adc59800e1c6697e800a30dc72c87a6bf 0x77d44cb5de531b48726e8dfcd9b6fce5e9)) (N 1288819962 (L 0x49a7e49c32bd2511ed66285578ed4ab761f) (nl 1288819963 0x5fba690a98a20ac85397fec2a2b16ec6b 0x61cb1e986e29be2472db4cc9bb7a5d21b)))) (N 1289552184 (N 1288819975 (N 1288819965 (L 0x3491e910f1170792d1223c7a56b6b900c9) (nl 1288819974 0x1ae4885a2a2470076f49ec27318955c049 0x74d8e7059cc152319960edc48ac6a86b)) (N 1288819976 (L 0x95e43fe2f53c87f38e5a3b0b97dcb75b) (nl 1288819977 0xb6ef98c04db7bdb5828f2c64548d93af 0xc571e49c2d7e4be38282d11301fc891d3))) (N 1289552187 (N 1289552185 (L 0x2fa377f6039be049a10549cbb09840f72b1) (nl 1289552186 0x162536cd88eadb86e9227f31f6e72a5ab9f 0x185d8c5db53faddf251a78c252a987963cf)) (N 1289552197 (nl 1289552196 0x191722e17d4ed86c11b5d77903d729162c9 0x48ab3d979464781f42eef407346aac3ccb9) (nl 1289552198 0x48ad4e4d2239ffd29f106ab8916da18c839 0x2c0218d2bc11c4ea535949328a0d37edbe9))))) (N 1289600796 (N 1289552215 (N 1289552204 (N 1289552202 (L 0x18d92d9ae18781db6997dc129655e8f841f) (nl 1289552203 0x60b116cc79de6145a0981a83efa2852bb 0x62c1cc5b80f62fa1e5520df017f0e2c1b)) (N 1289552205 (L 0x34a411bd1ccd4238bec39a32fff0f7dac9) (nl 1289552214 0x48eccbff33f3d5243ddfd855223b031e309 0x6f2ee85ef6fdaefbd440cb18db3e63ab))) (N 1289600784 (N 1289552216 (L 0x903a413c4f78e4bdc93a185fe854729b) (nl 1289552217 0xb1459a28dc979c5cc4f6de66bce18cb3 0xc48f22b0b2b614ce79bffb6bc569293d3)) (N 1289600786 (nl 1289600785 0x15845a7d5400409d1287b8c850ed11acf19 0x4e7e4e975d6fb353e0f083dc005233a637f) (nl 1289600787 0x4e7a2d2c423ef27fb89a4f575d6f28437af 0x4ebbb4ff8751cfd9ec8cdc1f861ac015b2f)))) (N 1289600804 (N 1289600799 (N 1289600797 (L 0x48a0e20e86ff32064f2ba92226e6d9938f9) (nl 1289600798 0x48ad385ea238bc409d6a1c2101022652699 0x642edb68eafe4e7c67e7d4bfdaa06a9729)) (N 1289600802 (L 0x49a6963470d5cab41e03f746cb96682d89f) (nl 1289600803 0x5e9c267e6ca58a37745b4ccb44811fb79 0x62b906992ebb6832e32a7915c1965b58f))) (N 1289600815 (N 1289600805 (L 0x34a38560d38f938d14172da80ab809d63f) (nl 1289600814 0x48ecb1adcd8beabe8a49ccc440eda359e49 0xbab1d25fdd1a08bac96725b1ac0894b)) (N 1289600817 (nl 1289600816 0x8f449ed5dad262d6cc58a5a6e1a00a43 0xb04ff7babc3c4bc970088856b9151493) (nl 1430245944 0xc47b65a3e4c4d8fe58fa41b0c60161bb3 0x186deac4d6f030053cf41a158596fb596c9)))))) (N 1430249204 (N 1430245975 (N 1430245953 (N 1430245950 (N 1430245946 (L 0x4b933b37978a5d39be13bc5e96f511960f9) (nl 1430245947 0x4b975ca2b3356ca0762b4c50cef16ae2529 0x4bd581e661bf1767cff879c8cac274809a1)) (N 1430245951 (L 0x400edaf5bd93ed13498bbfd305806b84ab) (nl 1430245952 0x7bb3a11f1a751ecaf7725408cc4eb5d969 0x402fe64e9ae7b24e13392b9a9884753c5b))) (N 1430245964 (N 1430245962 (L 0x6eaa7382556681f13179ce9fc51c5eed09) (nl 1430245963 0x5da9db9746189d1f54407bd976ff3bbeb 0x619f41986ba4baed8150c6f0bf4a72649)) (N 1430245965 (L 0x3494a6e0cb393b66ce3a3d5dc8477eaac9) (nl 1430245974 0x1ae43faf745da96ff048c75f74d5838d09 0x74fe7a882e4b8dfd6b6402ab63bb1add)))) (N 1430249187 (N 1430249184 (N 1430245976 (L 0x9609d36586c6c3bf605d4ff270d129cd) (nl 1430245977 0xb7152c42df41f9813a00371c225793af 0xc581451c1cd3004ac49ff2cf467f2adbd)) (N 1430249185 (L 0x192833e4fc9903d9e48fdb4c95d8e5eb6c9) (nl 1430249186 0x4b92bb0580a7948ebaef234dfb64e6e2b09 0x4b96dc709c52a3f573059cc3243db545a79))) (N 1430249192 (N 1430249190 (L 0x4bd428875fd714d60572971b053be24a9a1) (nl 1430249191 0x4b8bf2738ae554cf1962c6763684e8ffdb 0x6fcd881a042fc36fb9c05a6b544a384f69)) (N 1430249202 (nl 1430249193 0x9d8564e60337fa982a1c3fda90576e3dbb 0x275ea897078e27777e0e38a0433e3786e69) (nl 1430249203 0x5ea089592857bc21e7e77626fb311223b 0x6295ef5b7e71eab1c7c086da7d9adc049))))) (N 1441909953 (N 1441909944 (N 1430249215 (N 1430249205 (L 0x34a411bcf6c71506f07c07116aa777dac9) (nl 1430249214 0x48ecb1adcd8bec2e13b9fb6d2d90b1d8d09 0x6f3164ac6b5f9469f170f4d63bbb1add)) (N 1430249216 (L 0x903cbd89c3daca2be66a421d48d129cd) (nl 1430249217 0xb14816671c55ffedc02c601d64671d6d 0xc48f4a75a87af2d000abf89bb6bb1f09d))) (N 1441909947 (N 1441909945 (L 0x1640b69f3709207f4cc7ea4cef0c44916c9) (nl 1441909946 0x12866a3ca13b63f0f128bd207740914a2f9 0x12887af22f10a0449d5ff3fac048e8ae729)) (N 1441909951 (nl 1441909950 0x157023c56ab88d3ecf304cc2a7ad00aed89 0x48abbbe823438900300d66064525e4249d9) (nl 1441909952 0x7bb3a11f1a6fb5f927741dc96e0a81d969 0x48afdd533eee9866e84bf706dbfd7aafc69)))) (N 1441909975 (N 1441909964 (N 1441909962 (L 0x48ee04c860ab96f3fd6231a39ababe47819) (nl 1441909963 0x5fba690a98a20ac867866877eddc6970b 0x61cb1e986e29be254de651fbc15ceb049)) (N 1441909965 (L 0x3491e910cb10da6102daa958c16d3900c9) (nl 1441909974 0x1ae4885a2a2470076f49ec27318955c049 0x7523a8723f0e9059782a4b195bbb1add))) (N 1442642184 (N 1441909976 (L 0x962f014f9789c61b6d23986068d129cd) (nl 1441909977 0xb73a5a2cf004fbdd46c67f8a1a5793af 0xc581451c1cd3004ac49ff2cf467f2adbd)) (N 1442642186 (nl 1442642185 0x2fa377f6039be0ac058c22ac4168088c931 0x1859b170898e62445af7a7e0dfb6d0fd5c9) (nl 1442642187 0x185dd2dba595a4c93ee247b5527e5c747f9 0x279c9f6ec05147c5e64ec8472575b0520c9)))))))) (N 1594225598 (N 1464512193 (N 1442690815 (N 1442690784 (N 1442642204 (N 1442642193 (N 1442642191 (L 0x48ab3de77f9d4deb4f00765b58a63cb23d9) (nl 1442642192 0x2cbbf8a68d6e56fcca64f98ea1b8e36f769 0x48af5f529b552e4f58eb5c51b880c409f59)) (N 1442642202 (L 0x275eaa28293ddbd95fa0ded31a3448ef3b9) (nl 1442642203 0x60b116cc79de6145b485a2a9e1311223b 0x62c1cc5b80f62fa2b16e0d33f59adc049))) (N 1442642215 (N 1442642205 (L 0x34a411bcf6c71506f07c07116aa777dac9) (nl 1442642214 0x48eccbff33f3d5243ddfd855223b031e309 0x6f3164ae487b8c0039a5d8e4ac5e7aad)) (N 1442642216 (L 0x903cbd8ba0f6c1c31e4b8d8e429f2a33) (nl 1442642217 0xb148166b003080ce9ae6ac156b45fd7d 0xc48f22b0b2b61b50a48998b8171b1f09d)))) (N 1442690792 (N 1442690787 (N 1442690785 (L 0x15824a17a5a47ed5f04205c6782a06c8599) (nl 1442690786 0x4b92addccd7ddb3d089633531c4a4d5a3a9 0x4b96cf47ea1c2dfcff53c982130c7b97a79)) (N 1442690790 (L 0x4bd435b0130b0729cc5d22c951d3b8cc7f9) (nl 1442690791 0x48ab2e8d593707037a8f8b07eca5776f019 0x6fccd8a604259b635f231dc42fe00cdaa9))) (N 1442690803 (N 1442690793 (L 0x48af4ff8766d727838ac8479073bc5d6db9) (nl 1442690802 0x48ecb6609ec432f03e925114c3c8a4e9019 0x5e9c267e6ca58a37745b4ccb413ed97f9)) (N 1442690805 (nl 1442690804 0x62b906992ebb6832e32a7915c1965b58f 0x34a38560d38f938d14172da80ab809d63f) (nl 1442690814 0x48ecb1adcd8beabe8a49ccc440eda359e49 0x6e81f0ae491dc493d786b40ddfd9161d))))) (N 1453577204 (N 1453577187 (N 1453577184 (N 1442690816 (L 0x8f8d498ba198fa55cc800154ecef250d) (nl 1442690817 0xb098a27082d83f701deb5de6d51c449d 0xc47dbedc0dddd89d7080a5bb000394bbd)) (N 1453577185 (L 0x2fa377f6039be0ac058c22ac4168088c931) (nl 1453577186 0x1859b170898e62445af7a7e0dfb6d0fd5c9 0x185dd2dba595a4c93ee247b5527e5c747f9))) (N 1453577192 (N 1453577190 (L 0x279c9f6ec05147c5e64ec8472575b0520c9) (nl 1453577191 0x9d434e3442c3d249e4486fe37b88f6ffdb 0x2cbbf8a68d6e56fcca64f98ea1b8e36f769)) (N 1453577202 (nl 1453577193 0x9d8564e60337fa982a1c3fda908c278f69 0x275eaa281ef521b5c74f9791108e0ec2749) (nl 1453577203 0x60b116cc79de6145b485a2a9e1311223b 0x62c1cc5b80f62fa2b16e0d33f59adc049)))) (N 1464512184 (N 1453577215 (N 1453577205 (L 0x34a411bcf6c71506f07c07116aa777dac9) (nl 1453577214 0x48eccbff33f3d5243ddfd855223b031e309 0x6f3164ae487b8c0039a5d8e4ac5e7aad)) (N 1453577216 (L 0x903cbd8ba0f6c1c31e4b8d8e429f2a33) (nl 1453577217 0xb148166b003080ce9ae6ac156b45fd7d 0xc48f22b0b2b61b50a48998b8171b1f09d))) (N 1464512187 (N 1464512185 (L 0x16400ff103cca99347715f3479dafe70bf9) (nl 1464512186 0x128419c597a7a67ee18e2f0796fb8d38c3d 0x1287f70ba5f424aaf3c4a10a988a131a3cd)) (N 1464512191 (nl 1464512190 0x156f78b4518ec6a4c7aac53e0f20099aa17 0x3fe9d385245815f24daf71edad78c593db) (nl 1464512192 0x7ba9363be6a84738d218f84f4c38074e09 0x4027a7e6091ff8b378412cfce80cc1e5e9)))))) (N 1594222344 (N 1464560787 (N 1464512215 (N 1464512204 (N 1464512202 (L 0x6e9fc270c2ca1850b6f2089f4c15e25689) (nl 1464512203 0x48dee57be22fdb96585507b61c375bb2b4f 0x49cd8078aa0feb89500023b452ca6dba1ef)) (N 1464512205 (L 0x4913a0a4ccfe373fd20c92fa74f2a7ed05f) (nl 1464512214 0x1ad9fa5fc32200373a8ae5885a7be431a9 0xbcb7080a59a20ddd8052021878ccabf3d))) (N 1464560784 (N 1464512216 (L 0xbec7bd982f29c1399fa196ece99de5563) (nl 1464512217 0x108b6fb44338fdf079a37c9a0508684c1d 0x18758bd79850e6bcc4cc3eabb3c3143f3d)) (N 1464560785 (L 0x15824a17a5a47ed5f04205c6782a06c8599) (nl 1464560786 0x4b92addccd7ddb3d089633531c4a4d5a3a9 0x4b96cf47ea1c2dfcff53c982130c7b97a79)))) (N 1464560803 (N 1464560792 (N 1464560790 (L 0x4bd435b0130b0729cc5d22c951d3b8cc7f9) (nl 1464560791 0x48ab2e8d593707037a8f8b07eca5776f019 0x6fccd8a604259b635f231dc42fe00cdaa9)) (N 1464560793 (L 0x48af4ff8766d727838ac8479073bc5d6db9) (nl 1464560802 0x48ecb6609ec432f03e925114c3c8a4e9019 0x5e9c267e6ca58a37745b4ccb413ed97f9))) (N 1464560814 (N 1464560804 (L 0x62b906992ebb6832e32a7915c1965b58f) (nl 1464560805 0x34a38560d38f938d14172da80ab809d63f 0x48ecb1adcd8beabe8a49ccc440eda359e49)) (N 1464560816 (nl 1464560815 0x6e81f0ae491dc493d786b40ddfd9161d 0x8f8d498ba198fa55cc800154ecef250d) (nl 1464560817 0xb098a27082d83f701deb5de6d51c449d 0xc47dbedc0dddd89d7080a5bb000394bbd))))) (N 1594222375 (N 1594222352 (N 1594222347 (N 1594222345 (L 0x1640b49589459b9c32653ee43c211834cd9) (nl 1594222346 0x4b934ef4a45849cb0f74145b92b9e0176d1 0x4b97705fc0035931c79e672ece8aab1b869)) (N 1594222350 (L 0x4bd5868c1f0130dbc28e405ba60162678a9) (nl 1594222351 0x400f8a69c54adecdccc1c06eb5c5c7562b 0x7bb3c6b29d06a8367dc34fbe0decc77f69))) (N 1594222357 (N 1594222353 (L 0x403095c313fd01083119906cd79505d089) (nl 1594222356 0x6eaa9915d7f822bd71886e4282d0a7d1e9 0x11768c9b4236614a26e16584b4c9692d6b)) (N 1594222359 (nl 1594222358 0x11b7f15754a2810941429df1e2089309c9 0x77d4724960e49f5df5b871ef1d3c478be9) (nl 1594222374 0x630c9bd80c8a185a47867f7863ca23a869 0x76173421d82e6b979665092f142e3abd)))) (N 1594225587 (N 1594225584 (N 1594222376 (L 0x97228cff30a9a1598b5e5676214449ad) (nl 1594222377 0xb82de5dc8924d71b7f9325b9348a6c6d 0xc58397fabddfe8353d8adddf28aefbc7d)) (N 1594225585 (L 0x15845aa519e9c7fc7ea64c056cf883b4cd9) (nl 1594225586 0x4b92bb0580a792676cb2de531c72dfeab09 0x4b96dc709c52a1ce24dd33f822fc06630c1))) (N 1594225592 (N 1594225590 (L 0x4bd435b0130b09511a857e5cecdbc857df9) (nl 1594225591 0x4b8c7ed05f567646ed51c69a811e65515b 0x6fee6dda060d94e104112dec321d53f569)) (N 1594225596 (nl 1594225593 0x9d851eb81024826f4edb62d1ae035f51e9 0xa91a92606ed0c372fede5af9f18280abe9) (nl 1594225597 0x1d1489d9116a9a6b1fa92a3b2dba1693bb 0x91e767a81d2634ee9ea8c54b2994cfa3c9))))))) (N 1605986815 (N 1605938187 (N 1605886352 (N 1605886344 (N 1594225615 (N 1594225599 (L 0x6450709cea792ccdb05cda1a83e09885e9) (nl 1594225614 0xa53b3df6758568cdeca71dc41e425cd869 0x6f3164ac6b8d8597de81d2b6ec2e3abd)) (N 1594225616 (L 0x903cbd89c408bb59d37b1ffdf94449ad) (nl 1594225617 0xb14816671c83f11bc7ce025e105b586d 0xc47dbedc0ddfa4093cccf61186bb1f09d))) (N 1605886347 (N 1605886345 (L 0x1640b8f871922fecf22990015d0a5c80df1) (nl 1605886346 0x128464a66e654c6776162f64a54cba28679 0x19178f703933e792a82cc84ecf0b7857851)) (N 1605886350 (L 0x1570261ea35b64cfc98d9467c8be8fca3d1) (nl 1605886351 0x48a59dfcd61be3dff1dd800e9a30dbaf059 0x7bb3c6b2e16c042e89cb4de39e9b025769)))) (N 1605886374 (N 1605886357 (N 1605886353 (L 0x491538e25c296ad81364465f51b00075d59) (nl 1605886356 0x48ee073caac465da8f2ad69dbb079c1d9b9 0x11979572774ecbf3e5ea93bb9535412d6b)) (N 1605886358 (L 0x11b8a0cb54aca8be19adda5e4f1ad2e9c9) (nl 1605886359 0x77d4724960e4e447bac3db0d9001c0b929 0x630c9bd80c8a185a4786842b6052bdfe69))) (N 1605886377 (N 1605886375 (L 0x34079c6e781628d87e21772ecf33012d) (nl 1605886376 0x5512f54bd0915e9a73fd5597df02bfed 0xb5f7dfa2fde0b95c0feacf255c206c6d)) (N 1605938185 (nl 1605938184 0xc583b9662b98a7fffb0d3ff940b57049d 0x1582550ee5a4c96713d2211aa30971d16c9) (nl 1605938186 0x133e3bb47e8a404c51fa1c44f851dd84469 0x185dd2dbaa74d5c6d3b6a68f399efa43479))))) (N 1605986784 (N 1605938197 (N 1605938192 (N 1605938190 (L 0x1917215065e88b3aff0dbc4ffb31e4e5cd9) (nl 1605938191 0x48a50c3f259f7fcf9a5b1d5d36c76ef4c99 0x6fcd881a042a447598178aa4addd55d969)) (N 1605938193 (L 0x48af4ff874d7db40d01432bc5d7048a9d99) (nl 1605938196 0x48eccc4f1ec57512b7072823204d2e021b9 0x1d13fd7c449b27f6742f34dec5f17693bb))) (N 1605938214 (N 1605938198 (L 0x91e767a81d26a7c991bbc694d9204fa3c9) (nl 1605938199 0x642f8adce895f919011b9b99c005acdbe9 0xa53af7c80f1aa56e9b4960c2b1d9bc3ae9)) (N 1605938216 (nl 1605938215 0x2d1fb6423a8aeff05dab64797bbb1add 0x4e2b0f1f930625b252a4b1c088d129cd) (nl 1605938217 0xb098a2671244ec2a197646b784671d6d 0xc48f4a75a8792764345e124328501049d)))) (N 1605986792 (N 1605986787 (N 1605986785 (L 0x15845aa518f5aefafb6453c77c744b427f9) (nl 1605986786 0x4b92addccd73a013a5c8532c25d980623a9 0x4b96cf47e91eaf7a5df2b5813c99b51e479)) (N 1605986790 (L 0x4ebbb4ff86d82e05ec23707bd84bb8f3df9) (nl 1605986791 0x48ab2e8d592ccbda17d594a273726b28c99 0x6fede17d39389db4112d70d27831fe3aa9))) (N 1605986797 (N 1605986793 (L 0x48af4ff874d7db40d01432bc5d7048a9d99) (nl 1605986796 0x4f7594d36351ca5f861080d70b3ec349019 0x48a0e20e86ff32064f24b8bc4754bdfdf19)) (N 1605986799 (nl 1605986798 0x48ad385ea238bc409d27bb9c0a284ab77ef 0x644fe4401da452577a3ec48624e5309729) (nl 1605986814 0x49a6963470d5d07243c4ea8a7ac3c82d89f 0x6e81f0ac614e80a6302dd97400b41d3d)))))) (N 1617602192 (N 1616873197 (N 1616873187 (N 1616873184 (N 1605986816 (L 0x8f8d4989b9c9b668252726bb0dca2c2d) (nl 1605986817 0xb098a2671244ec2a197646b784671d6d 0x3abfd0e4fdb04b4bd36ce5841780394bbd)) (N 1616873185 (L 0x1582550ee5a4c96713d2211aa30971d16c9) (nl 1616873186 0x133e3bb47e8a404c51fa1c44f851dd84469 0x185dd2dbaa74d5c6d3b6a68f399efa43479))) (N 1616873192 (N 1616873190 (L 0x1917215065e88b3aff0dbc4ffb31e4e5cd9) (nl 1616873191 0x4b8bf2739281b2c94e35c72def6914915b 0x6fcd881a042a447598178aa4addd55d969)) (N 1616873193 (L 0x9d8564e6768efb26b56cc0b03895880f69) (nl 1616873196 0xa91a4c32086661b42f50b75e3183786e69 0x48ab3d979464781f42e902181f4e9572f19)))) (N 1616873217 (N 1616873214 (N 1616873198 (L 0x48ad4e4d2239ffd29f0ccf3022afc57a6bf) (nl 1616873199 0x642f8adce895f919011b9b99c005acdbe9 0x49a6ac22f0d70ea202451aa57ea1a9f841f)) (N 1616873215 (L 0x2d1fb6423a8aeff05dab64797bbb1add) (nl 1616873216 0x4e2b0f1f930625b252a4b1c088d129cd 0xb098a2671244ec2a197646b784671d6d))) (N 1617602186 (N 1617602184 (L 0xc48f4a75a8792764345e124328501049d) (nl 1617602185 0x305d57b6d3f7062f76224085d8f3a88c931 0x162536cd88eae14b92216520aa1e43e73c9)) (N 1617602190 (nl 1617602187 0x185dd2dbae0db1cea4dd4a6d056741547f9 0x191722e17d4f857947600b087857b2e7a53) (nl 1617602191 0x79fba404388bc2bd45b1b2f39e9589ee09 0x2d75d8675dc97c803afb17683944836f769))))) (N 1617650787 (N 1617602214 (N 1617602197 (N 1617602193 (L 0x9d8564e6a92422499538e10a3688758f69) (nl 1617602196 0xa91a65437ed60598c3b64d68d19ab8a8bb 0x48ab3d979464781f42eef4073463ee51a89)) (N 1617602198 (L 0x48ad4e4d2239ffd29f106ab8916da18c839) (nl 1617602199 0x2d37e320ca6470e7c93b1ea9e2acd7edbe9 0xa53b10d9eb8727299b6e2ff868f4f9841f))) (N 1617602217 (N 1617602215 (L 0x6f3164ae487b8c0037e0ea0a5e697c8d) (nl 1617602216 0x903cbd8ba0f6c1c282a1f486accd20fd 0xb148166b003080ce9ae6ac156b45fd7d)) (N 1617650785 (nl 1617650784 0xc4909f6549f565c1038536899ccb1f09d 0x15824a17a5a47ed5f04205c6782a06c8599) (nl 1617650786 0x4b92addccd7ddb3d07af2239a45db7349a9 0x4b96cf47e507ce0905e01422a5a002f7a79)))) (N 1617650797 (N 1617650792 (N 1617650790 (L 0x4bd435b0130b0729cc5d22c951d3b8cc7f9) (nl 1617650791 0x48ab2e8d593707037a8f8b07ec7b93e0bef 0x6fccd8a604259b635f231dc42fe00cdaa9)) (N 1617650793 (L 0x48af4ff8711c3bd58921f62e30e07136db9) (nl 1617650796 0x48ecb6609ec432f03e925114c3c8a4e9019 0x48a0e20e86ff32064f2ba92226bb54e230f))) (N 1617650814 (N 1617650798 (L 0x48ad385ea238bc409c7272e64b5f6308c99) (nl 1617650799 0x642edb68eafe4e7c67e7d4bfdaa06a9729 0x49a6963470d5cab41e03f746cb96682d89f)) (N 1617650816 (nl 1617650815 0x6e81f0ae491dc493d786b40ddfd9161d 0x8f8d498ba198fa55cc800154ecef250d) (nl 1617650817 0xb098a27082f6feda41ac82f6180e449d 0xc47dbedc0dddd89d7080a5bb000394bbd)))))))))

private def tS1Of (k0 : ℕ) : WTree :=
  if Nat.ble k0 1 then T_R2_S1_0 else if Nat.ble k0 3 then T_R2_S1_1 else if Nat.ble k0 5 then T_R2_S1_2 else T_R2_S1_3

private def chkA1R1Tuple (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let u0 := u2Of k0; let u1 := u2Of k1; let u2 := u2Of k2
  let u3 := u2Of k3; let u4 := u2Of k4; let u5 := u2Of k5
  let tid := ((((k0 * 15 + k1) * 15 + k2) * 15 + k3) * 15 + k4) * 15 + k5
  let raw := T_R1.get tid
  if Nat.beq (raw % 2) 0 then
    chkR1Entry u0 u1 u2 u3 u4 u5 2 3280500000 bon0 (raw / 2)
  else
    allLt 6 fun c2 => skipIf (bitAt u2 c2) (
      allLt 6 fun c3 => skipIf (bitAt u3 c3) (
        chkR1Entry u0 u1 u2 u3 u4 u5 2 3280500000 (bon23 c2 c3) (T_R1_FB.get (tid * 36 + c2 * 6 + c3))))

private def chkA1R2aTuple (k0 k1 k2 k3 k4 k5 : ℕ) : Bool :=
  let u0 := u2Of k0; let u1 := u2Of k1; let u2 := u2Of k2
  let u3 := u2Of k3; let u4 := u2Of k4; let u5 := u2Of k5
  let tid := ((((k0 * 15 + k1) * 15 + k2) * 15 + k3) * 15 + k4) * 15 + k5
  let h := T_R2_HDR.get tid
  let h0 := h % 648; let r1 := h / 648
  let h1 := r1 % 648; let h2 := r1 / 648
  let tS1 := tS1Of k0
  !Nat.beq (h0 % 6) (h1 % 6) && !Nat.beq (h0 % 6) (h2 % 6) && !Nat.beq (h1 % 6) (h2 % 6) &&
  chkR2Slot1 u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h0 tS1 T_R2_S2 T_R2_S3 &&
  chkR2Slot1 u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h1 tS1 T_R2_S2 T_R2_S3 &&
  chkR2Slot1 u0 u1 u2 u3 u4 u5 k0 k1 k2 k3 k4 k5 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h2 tS1 T_R2_S2 T_R2_S3

private def chkA1At (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 : ℕ) : Bool :=
  let cw0 := cw2Of k0
  allLt (15 - k0) fun d1 =>
    let k1 := k0 + d1; let cw1 := cw0 + cw2Of k1
    allLt (15 - k1) fun d2 =>
      let k2 := k1 + d2; let cw2 := cw1 + cw2Of k2
      allLt (15 - k2) fun d3 =>
        let k3 := k2 + d3; let cw3 := cw2 + cw2Of k3
        allLt (15 - k3) fun d4 =>
          let k4 := k3 + d4; let cw4 := cw3 + cw2Of k4
          allLt (15 - k4) fun d5 =>
            let k5 := k4 + d5; let cw5 := cw4 + cw2Of k5
            skipIf (!cwValidH4 cw5 6) (f k0 k1 k2 k3 k4 k5)

private def chkA1EmptyGe10 : Bool :=
  allLt 5 fun j =>
    let k0 := j + 10; let cw0 := cw2Of k0
    allLt (15 - k0) fun d1 =>
      let k1 := k0 + d1; let cw1 := cw0 + cw2Of k1
      allLt (15 - k1) fun d2 =>
        let k2 := k1 + d2; let cw2 := cw1 + cw2Of k2
        allLt (15 - k2) fun d3 =>
          let k3 := k2 + d3; let cw3 := cw2 + cw2Of k3
          allLt (15 - k3) fun d4 =>
            let k4 := k3 + d4; let cw4 := cw3 + cw2Of k4
            allLt (15 - k4) fun d5 =>
              let k5 := k4 + d5; let cw5 := cw4 + cw2Of k5
              !cwValidH4 cw5 6

set_option maxHeartbeats 1600000 in
private theorem a1_empty_ge10_ok : chkA1EmptyGe10 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_0_ok : chkA1At chkA1R1Tuple 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_1_ok : chkA1At chkA1R1Tuple 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_2_ok : chkA1At chkA1R1Tuple 2 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_3_ok : chkA1At chkA1R1Tuple 3 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_4_ok : chkA1At chkA1R1Tuple 4 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_5_ok : chkA1At chkA1R1Tuple 5 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_6_ok : chkA1At chkA1R1Tuple 6 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_7_ok : chkA1At chkA1R1Tuple 7 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_8_ok : chkA1At chkA1R1Tuple 8 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r1_9_ok : chkA1At chkA1R1Tuple 9 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_0_ok : chkA1At chkA1R2aTuple 0 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_1_ok : chkA1At chkA1R2aTuple 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_2_ok : chkA1At chkA1R2aTuple 2 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_3_ok : chkA1At chkA1R2aTuple 3 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_4_ok : chkA1At chkA1R2aTuple 4 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_5_ok : chkA1At chkA1R2aTuple 5 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_6_ok : chkA1At chkA1R2aTuple 6 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_7_ok : chkA1At chkA1R2aTuple 7 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_8_ok : chkA1At chkA1R2aTuple 8 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem a1_r2a_9_ok : chkA1At chkA1R2aTuple 9 = true := by decide +kernel

open scoped Classical

private abbrev MCore (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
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
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1


-- ============================================================================
-- Shared bridge lemmas from checkSchedH4 to close_of_k7_exact_sched
-- ============================================================================

private lemma allLt_spec : ∀ n (p : ℕ → Bool), allLt n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => by omega
  | n + 1, p, h, k, hk => by
      simp only [allLt, Bool.and_eq_true] at h
      by_cases heq : k = n
      · exact heq ▸ h.1
      · exact allLt_spec n p h.2 k (by omega)

private lemma nat_ble_eq_true (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
private lemma nat_blt_eq_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma pop6_eq_card (a : ℕ) (ha : a < 64) :
    pop6 a = (univ.filter fun t : Fin 6 => bitAt a t.1 = true).card := by
  have h : ∀ x : Fin 64, pop6 x.1 = (univ.filter fun t : Fin 6 => bitAt x.1 t.1 = true).card := by decide
  exact h ⟨a, ha⟩

private lemma fut6_eq_card (a : ℕ) (ha : a < 64) (t : Fin 6) :
    fut6 a t.1 = (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ bitAt a t'.1 = true).card := by
  have h : ∀ (x : Fin 64) (s : Fin 6),
      fut6 x.1 s.1 = (univ.filter fun t' : Fin 6 => s.1 < t'.1 ∧ bitAt x.1 t'.1 = true).card := by decide
  exact h ⟨a, ha⟩ t

private lemma perm720_lt6 (pid : ℕ) (hpid : pid < 720) (t : Fin 6) : perm720 pid t.1 < 6 := by
  have h := allLt_spec 720 perm720OkOne perm720_ok pid hpid
  unfold perm720OkOne at h
  simp only [Bool.and_eq_true, nat_blt_eq_true] at h
  fin_cases t
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private lemma perm720_inj (pid : ℕ) (hpid : pid < 720) {t1 t2 : Fin 6}
    (heq : perm720 pid t1.1 = perm720 pid t2.1) : t1 = t2 := by
  have h := allLt_spec 720 perm720OkOne perm720_ok pid hpid
  unfold perm720OkOne at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false] at h
  by_contra hne
  fin_cases t1 <;> fin_cases t2 <;> simp_all

private lemma stairOk6_spec (b : Fin 6 → Bool) (s : Fin 6 → ℕ)
    (h : stairOk6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = true) :
    ∀ k : ℕ, (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ k := by
  unfold stairOk6 at h
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true] at h
  have hcnt : ∀ k : ℕ,
      (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card =
      (if b 0 = true ∧ s 0 ≤ k then 1 else 0) + (if b 1 = true ∧ s 1 ≤ k then 1 else 0) +
      (if b 2 = true ∧ s 2 ≤ k then 1 else 0) + (if b 3 = true ∧ s 3 ≤ k then 1 else 0) +
      (if b 4 = true ∧ s 4 ≤ k then 1 else 0) + (if b 5 = true ∧ s 5 ≤ k then 1 else 0) := by
    intro k
    rw [card_filter, Fin.sum_univ_six]
  intro k
  by_cases hk : k ≤ 5
  · rw [hcnt k]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · have h6 : (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ 6 := by
      calc (univ.filter fun i : Fin 6 => b i = true ∧ s i ≤ k).card ≤ (univ : Finset (Fin 6)).card := card_filter_le _ _
        _ = 6 := Fintype.card_fin 6
    omega

private lemma pf_eq_need_sub_one_sub_fut (A : Fin 7 → Finset (Fin 13)) (need : Fin 13 → ℕ)
    (v : Fin 13) (hneed : (univ.filter fun t : Fin 7 => v ∈ A t).card = need v)
    (t : Fin 7) (hvt : v ∈ A t) :
    (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 +
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card = need v := by
  have hu : (univ.filter fun t' : Fin 7 => v ∈ A t') =
      ((univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ∪ {t}) ∪
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t') := by
    ext t'; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro hv
      rcases lt_trichotomy t'.1 t.1 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h1, hv⟩)
      · exact Or.inl (Or.inr (Fin.ext h2))
      · exact Or.inr ⟨h3, hv⟩
    · rintro ((⟨_, hv⟩ | rfl) | ⟨_, hv⟩)
      · exact hv
      · exact hvt
      · exact hv
  have hd1 : Disjoint (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') {t} :=
    disjoint_left.mpr fun t' h1 h2 => by
      have := (mem_filter.mp h1).2.1; rw [mem_singleton.mp h2] at this; omega
  have hd2 : Disjoint ((univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ∪ {t})
      (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t') :=
    disjoint_left.mpr fun t' h1 h2 => by
      have hgt := (mem_filter.mp h2).2.1
      rcases mem_union.mp h1 with h1a | h1b
      · have := (mem_filter.mp h1a).2.1; omega
      · rw [mem_singleton.mp h1b] at hgt; omega
  rw [← hneed, hu, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]

private lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v : Fin 13) (Sc : Finset (Fin 13)) (hv_not : v ∉ Sc) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let N3 := ((L3.filter fun b => v ∈ b).biUnion id).erase v
    12 + (N3 ∩ Sc).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card +
        Sc.card + 2 * (L3.filter fun b => v ∈ b).card := by
  intro L3 N3
  let T3 := L3.filter fun b => v ∈ b
  let G2 := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
  have hc3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hb3 b (mem_filter.mp hb).1; have := (mem_filter.mp hb).2; omega
  have hN3_card : N3.card = 2 * T3.card := by
    have heq : N3 = T3.biUnion fun b => b.erase v := by
      ext x; simp only [N3, T3, mem_erase, mem_biUnion, id_eq, mem_filter]
      constructor
      · rintro ⟨hxv, b, hb, hxb⟩; exact ⟨b, hb, hxv, hxb⟩
      · rintro ⟨b, hb, hxv, hxb⟩; exact ⟨hxv, b, hb, hxb⟩
    rw [heq, card_biUnion]
    · rw [sum_congr rfl (fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, hc3 b (mem_filter.mp hb).1]),
        sum_const, smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hxa hxb
      have hxv := (mem_erase.mp hxa).1
      have h2 : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have hc2 := card_le_card h2; rw [card_pair hxv.symm] at hc2
      have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
      omega
  have hU_sub : (univ.erase v) \ (N3 ∪ Sc) ⊆ G2.biUnion (fun e => e.erase v) := by
    intro w hw
    have hwv : w ≠ v := (mem_erase.mp (mem_sdiff.mp hw).1).1
    have hw_notN : w ∉ N3 := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hw_notS : w ∉ Sc := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ h)
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
    have he2 : e.card = 2 := by
      have hle := hb3 e heL
      by_contra hne2
      have hge3 : 3 ≤ e.card := by
        have h2 : ({v, w} : Finset (Fin 13)) ⊆ e := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl; exact hve; exact hwe
        have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
      exact hw_notN (mem_erase.mpr ⟨hwv, mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, hge3⟩, hve⟩, hwe⟩⟩)
    have he_pair : e = {v, w} := by
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl; exact hve; exact hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwv.symm, he2])).symm
    have hdisj_e : Disjoint e Sc := by
      rw [he_pair, disjoint_left]; intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl; exact hv_not; exact hw_notS
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve, hdisj_e⟩, mem_erase.mpr ⟨hwv, hwe⟩⟩
  have hG2_le : (G2.biUnion (fun e => e.erase v)).card ≤ G2.card := by
    calc (G2.biUnion fun e => e.erase v).card
        ≤ ∑ e ∈ G2, (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ G2, 1 := sum_congr rfl fun e he => by
          have h := (mem_filter.mp he).2; rw [card_erase_of_mem h.2.1, h.1]
      _ = G2.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hsub_u : N3 ∪ Sc ⊆ univ.erase v := by
    intro x hx; refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp hx with h1 | h2
    · exact (mem_erase.mp h1).1
    · exact fun heq => hv_not (heq ▸ h2)
  have hdiff : ((univ.erase v) \ (N3 ∪ Sc)).card = 12 - (N3 ∪ Sc).card := by
    rw [card_sdiff_of_subset hsub_u, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hle12 : (N3 ∪ Sc).card ≤ 12 := by
    calc (N3 ∪ Sc).card ≤ (univ.erase v).card := card_le_card hsub_u
      _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hunion : (N3 ∪ Sc).card + (N3 ∩ Sc).card = N3.card + Sc.card := card_union_add_card_inter N3 Sc
  have hle2 : 12 - (N3 ∪ Sc).card ≤ G2.card := by rw [← hdiff]; exact (card_le_card hU_sub).trans hG2_le
  change 12 + (N3 ∩ Sc).card ≤ G2.card + Sc.card + 2 * T3.card
  omega

set_option maxHeartbeats 800000 in
private lemma close_of_k7_checkSchedH4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (A6 : Finset (Fin 13))
    (hA6_sub : A6 ⊆ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hdisj_A6 : Disjoint (S 6) A6)
    (vs : Fin 13)
    (hA6_stair : ∀ k : ℕ, (A6.filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k)
    (u need base : Fin 6 → ℕ)
    (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (hneed : ∀ i : Fin 6, need i + (if slotV i ∈ A6 then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card -
        (if slotV i = vs then 1 else 0))
    (hbase : ∀ i : Fin 6, base i = (if slotV i = vs then 1 else 0) + (if slotV i ∈ A6 then 1 else 0))
    (bon : ℕ → ℕ → ℕ) (wit : ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (hchk : checkSchedH4 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
      (base 0) (base 1) (base 2) (base 3) (base 4) (base 5) bon wit = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  unfold checkSchedH4 at hchk
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true] at hchk
  set pid := wit / 68719476736
  have hpid : pid < 720 := hchk.1.1.1.1.1.1.1.1.1.1.1.1
  let a : Fin 6 → ℕ := fun i =>
    match i.1 with
    | 0 => wit % 64 | 1 => (wit / 64) % 64 | 2 => (wit / 4096) % 64
    | 3 => (wit / 262144) % 64 | 4 => (wit / 16777216) % 64 | _ => (wit / 1073741824) % 64
  have ha_lt : ∀ i : Fin 6, a i < 64 := fun i => by fin_cases i <;> exact Nat.mod_lt _ (by omega)
  have hpop : ∀ i : Fin 6, pop6 (a i) = need i := fun i => by
    fin_cases i
    · exact hchk.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.1.2
  have hround : ∀ t : Fin 6,
      roundOkH4 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
        (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
        (perm720 pid) bon t.1 = true := fun t => by
    fin_cases t
    · exact hchk.1.1.1.1.1.2
    · exact hchk.1.1.1.1.2
    · exact hchk.1.1.1.2
    · exact hchk.1.1.2
    · exact hchk.1.2
    · exact hchk.2
  let perm := perm720 pid
  let cols : Fin 7 → Fin 7 := fun t =>
    if ht : t.1 < 6 then (σ ⟨perm t.1, perm720_lt6 pid hpid ⟨t.1, ht⟩⟩).castSucc else 6
  have hcols_inj : Function.Injective cols := by
    intro t1 t2 heq
    by_cases h1 : t1.1 < 6 <;> by_cases h2 : t2.1 < 6
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have hσ := σ.injective (Fin.castSucc_inj.mp heq)
      have hp := perm720_inj pid hpid (t1 := ⟨t1.1, h1⟩) (t2 := ⟨t2.1, h2⟩) (congrArg Fin.val hσ)
      exact Fin.ext (Fin.mk.inj hp)
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; simp at this; omega
    · simp only [cols, h1, h2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq; simp at this; omega
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if ht : t.1 < 6 then
      univ.filter fun v => ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true
    else A6
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if ht : t.1 < 6 then
      if hv : ∃ i : Fin 6, slotV i = v then
        base hv.choose + fut6 (a hv.choose) t.1 + bon hv.choose.1 (perm t.1)
      else 0
    else
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * d3 v - (if v = vs then 1 else 0) - 1)
  have hmemA_big : ∀ (t : Fin 7) (ht : t.1 < 6) (i : Fin 6), slotV i ∈ A t ↔ bitAt (a i) t.1 = true := by
    intro t ht i
    simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hb⟩; rw [← hslot_inj hj]; exact hb
    · intro hb; exact ⟨i, rfl, hb⟩
  have hneed_eq : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A t).card =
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
      let cf : Fin 6 := ⟨perm t.1, perm720_lt6 pid hpid ⟨t.1, ht⟩⟩
      have hcols_eq : cols t = (σ cf).castSucc := by simp only [cols, ht, ↓reduceDIte, cf]
      have hrt := hround ⟨t.1, ht⟩
      unfold roundOkH4 at hrt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrt
      have hnot_u : bitAt (u i) cf.1 = false := by
        have hbi : bitAt (a i) t.1 = false ∨ bitAt (u i) (perm t.1) = false := by
          fin_cases i
          · exact hrt.1.1.1.1.1.1
          · exact hrt.1.1.1.1.1.2
          · exact hrt.1.1.1.1.2
          · exact hrt.1.1.1.2
          · exact hrt.1.1.2
          · exact hrt.1.2
        rcases hbi with hf | hu'
        · rw [hbit] at hf; exact absurd hf (by decide)
        · exact hu'
      have hv_notS : slotV i ∉ S (σ cf).castSucc := fun h => by
        have := (hu_bit i cf).mpr h; rw [hnot_u] at this; exact absurd this (by decide)
      have hSc_card : (S (σ cf).castSucc).card = 6 := by
        have := hScard (σ cf).castSucc; simp [(σ cf).2] at this; exact this
      have hav := avail_lb_hit L hlin hcov hb3 (slotV i) (S (σ cf).castSucc) hv_notS
      have hbon_le := hbon i cf hv_notS
      rw [hcols_eq, filter_filter]
      rw [hsc_eq, hbase i]
      rw [hSc_card] at hav
      rw [hfut_eq] at hpf hfut_lt
      have hfilt_eq : (L.filter fun e => (e.card = 2 ∧ slotV i ∈ e) ∧ Disjoint e (S (σ cf).castSucc)) =
          L.filter (fun e => e.card = 2 ∧ slotV i ∈ e ∧ Disjoint e (S (σ cf).castSucc)) := by
        ext e; simp [and_assoc]
      rw [hfilt_eq]
      dsimp only [L3, d3, cf] at hav hbon_le hpf hfut_lt hd3v ⊢
      by_cases hvs_eq : slotV i = vs <;> by_cases h6_eq : slotV i ∈ A6
      · rw [if_pos hvs_eq, if_pos h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_pos hvs_eq, if_neg h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_neg hvs_eq, if_pos h6_eq] at hpf hfut_lt ⊢; omega
      · rw [if_neg hvs_eq, if_neg h6_eq] at hpf hfut_lt ⊢; omega
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      simp only [A, ht, ↓reduceDIte] at hvt
      have hcols6 : cols 6 = 6 := by simp [cols]
      rw [hcols6, filter_filter]
      have hfilt_eq : (L.filter fun e => (e.card = 2 ∧ v ∈ e) ∧ Disjoint e (S 6)) =
          L.filter (fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)) := by
        ext e; simp [and_assoc]
      rw [hfilt_eq]
      have hvP : v ∈ P := hA6_sub hvt
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) v (hneed_eq v) 6 (by simp only [A, ht, ↓reduceDIte]; exact hvt)
      rw [if_pos hd3v] at hpf
      have hfut0 : (univ.filter fun t' : Fin 7 => (6 : Fin 7).1 < t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h; have := t'.2; simp at h; omega
      rw [hfut0] at hpf
      have hav6 := avail_lb_hit L hlin hcov hb3 v (S 6) (fun h => disjoint_left.mp hdisj_A6 h hvt)
      have hS6c : (S 6).card = 3 := by rw [hScard]; simp
      rw [hS6c] at hav6
      simp only [score, ht, ↓reduceDIte]
      dsimp only [L3, d3] at hpf hav6 hd3v ⊢
      split_ifs at hpf ⊢ <;> omega
  · intro t k
    by_cases ht : t.1 < 6
    · have hrt := hround ⟨t.1, ht⟩
      unfold roundOkH4 at hrt
      simp only [Bool.and_eq_true] at hrt
      have hst := stairOk6_spec (fun i => bitAt (a i) t.1)
        (fun i => base i + fut6 (a i) t.1 + bon i.1 (perm t.1)) hrt.2 k
      have hmem_ex : ∀ v ∈ (A t).filter (fun v => score t v ≤ k), ∃ i : Fin 6, slotV i = v ∧ bitAt (a i) t.1 = true := by
        intro v hv
        have hvA := (mem_filter.mp hv).1
        simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvA
        exact hvA
      calc ((A t).filter fun v => score t v ≤ k).card
          = (univ.filter fun i : Fin 6 => bitAt (a i) t.1 = true ∧
              base i + fut6 (a i) t.1 + bon i.1 (perm t.1) ≤ k).card := by
            refine card_bij (fun v hv => (hmem_ex v hv).choose) ?_ ?_ ?_
            · intro v hv
              have hvsc := (mem_filter.mp hv).2
              have hch := (hmem_ex v hv).choose_spec
              have hhex : ∃ i : Fin 6, slotV i = v := ⟨(hmem_ex v hv).choose, hch.1⟩
              have hch2 : hhex.choose = (hmem_ex v hv).choose := hslot_inj (hhex.choose_spec.trans hch.1.symm)
              simp only [score, ht, ↓reduceDIte, hhex, hch2] at hvsc
              exact mem_filter.mpr ⟨mem_univ _, hch.2, hvsc⟩
            · intro v1 hv1 v2 hv2 heq
              rw [← (hmem_ex v1 hv1).choose_spec.1, ← (hmem_ex v2 hv2).choose_spec.1, heq]
            · intro i hi
              have hbi := (mem_filter.mp hi).2.1; have hsi := (mem_filter.mp hi).2.2
              have hmem : slotV i ∈ A t := (hmemA_big t ht i).mpr hbi
              have hhex : ∃ j : Fin 6, slotV j = slotV i := ⟨i, rfl⟩
              have hch : hhex.choose = i := hslot_inj hhex.choose_spec
              have hsc_le : score t (slotV i) ≤ k := by simp only [score, ht, ↓reduceDIte, hhex, hch]; exact hsi
              refine ⟨slotV i, mem_filter.mpr ⟨hmem, hsc_le⟩, ?_⟩
              exact hslot_inj (hmem_ex (slotV i) (mem_filter.mpr ⟨hmem, hsc_le⟩)).choose_spec.1
        _ ≤ k := hst
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      simp only [A, score, ht, ↓reduceDIte]
      exact hA6_stair k

private lemma exists_monotone_perm {n : ℕ} (f : Fin n → ℕ) :
    ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, i ≤ j → f (σ i) ≤ f (σ j) := by
  let g : Fin n → ℕ := fun i => f i * n + i.1
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
    have hmod : i.1 = j.1 := by
      have h1 := congrArg (· % n) hij
      dsimp only [g] at h1
      rw [Nat.mul_comm (f i) n, Nat.mul_comm (f j) n, Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
      exact h1
    exact Fin.ext hmod
  let e := (univ.image g).orderIsoOfFin (by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin])
  have hex : ∀ k : Fin n, ∃ i : Fin n, g i = (e k).1 := fun k => by
    have hm := (e k).2; rw [mem_image] at hm; obtain ⟨i, _, hi⟩ := hm; exact ⟨i, hi⟩
  let toF : Fin n → Fin n := fun k => (hex k).choose
  have htoF_spec : ∀ k : Fin n, g (toF k) = (e k).1 := fun k => (hex k).choose_spec
  have htoF_inj : Function.Injective toF := fun k1 k2 hk => by
    have h1 : (e k1).1 = (e k2).1 := by rw [← htoF_spec k1, ← htoF_spec k2, hk]
    exact e.injective (Subtype.ext h1)
  refine ⟨Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj), ?_⟩
  intro i j hij
  have hle : (e i).1 ≤ (e j).1 := e.monotone hij
  rw [← htoF_spec i, ← htoF_spec j] at hle
  change f (toF i) * n + (toF i).1 ≤ f (toF j) * n + (toF j).1 at hle
  have hti : (toF i).1 < n := (toF i).2; have htj : (toF j).1 < n := (toF j).2
  by_contra hgt; push Not at hgt
  have : (f (toF j) + 1) * n ≤ f (toF i) * n := Nat.mul_le_mul_right n hgt
  nlinarith

private lemma cwValidH4_pack (c0 c1 c2 c3 c4 c5 maxEpp : ℕ)
    (s01 : c0 ≤ c1) (s12 : c1 ≤ c2) (s23 : c2 ≤ c3) (s34 : c3 ≤ c4) (s45 : c4 ≤ c5) (h5 : c5 ≤ 5)
    (hepp : eppLb c0 + eppLb c1 + eppLb c2 + eppLb c3 + eppLb c4 + eppLb c5 ≤ maxEpp) :
    cwValidH4 (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) maxEpp = true := by
  unfold cwValidH4
  have e0 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) % 16 = c0 := by omega
  have e1 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 16 % 16 = c1 := by omega
  have e2 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 256 % 16 = c2 := by omega
  have e3 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 4096 % 16 = c3 := by omega
  have e4 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 65536 % 16 = c4 := by omega
  have e5 : (c0 + 16 * c1 + 256 * c2 + 4096 * c3 + 65536 * c4 + 1048576 * c5) / 1048576 = c5 := by omega
  dsimp only; rw [e0, e1, e2, e3, e4, e5]
  simp only [Bool.and_eq_true, nat_ble_eq_true]
  exact ⟨⟨⟨⟨⟨⟨s01, s12⟩, s23⟩, s34⟩, s45⟩, h5⟩, hepp⟩

private lemma eppLb_eq_if (k : ℕ) :
    eppLb k = (if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) := by
  unfold eppLb
  by_cases h2 : k ≤ 2
  · have hb : Nat.ble k 2 = true := (nat_ble_eq_true _ _).mpr h2
    simp [h2, hb]
  · have hb : Nat.ble k 2 = false := by
      cases h : Nat.ble k 2; rfl; exact absurd ((nat_ble_eq_true _ _).mp h) h2
    simp only [h2, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : k = 3
    · subst h3; simp
    · have hb3 : Nat.beq k 3 = false := (nat_beq_eq_false _ _).mpr h3
      simp only [h3, hb3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : k = 4
      · subst h4; simp
      · have hb4 : Nat.beq k 4 = false := (nat_beq_eq_false _ _).mpr h4
        simp [h4, hb4]

private lemma u1_of_singleton (m : ℕ) (hm : m < 64) (hp : pop6 m = 1) :
    ∃ k < 6, u1Of k = m := by
  have h : ∀ x : Fin 64, pop6 x.1 = 1 → ∃ k : Fin 6, u1Of k.1 = x.1 := by decide
  obtain ⟨k, hk⟩ := h ⟨m, hm⟩ hp
  exact ⟨k.1, k.2, hk⟩

private lemma u2_of_pair (m : ℕ) (hm : m < 64) (hp : pop6 m = 2) :
    ∃ k < 15, u2Of k = m := by
  have h : ∀ x : Fin 64, pop6 x.1 = 2 → ∃ k : Fin 15, u2Of k.1 = x.1 := by decide
  obtain ⟨k, hk⟩ := h ⟨m, hm⟩ hp
  exact ⟨k.1, k.2, hk⟩

private lemma u2Of_mono {k1 k2 : ℕ} (h1 : k1 < 15) (h2 : k2 < 15) (hle : u2Of k1 ≤ u2Of k2) : k1 ≤ k2 := by
  have h : ∀ a b : Fin 15, u2Of a.1 ≤ u2Of b.1 → a.1 ≤ b.1 := by decide
  exact h ⟨k1, h1⟩ ⟨k2, h2⟩ hle

private lemma cw1Of_eq_sum (k : ℕ) (hk : k < 6) :
    cw1Of k = ∑ c : Fin 6, (if bitAt (u1Of k) c.1 then 1 else 0) * (16 ^ c.1) := by
  have h : ∀ x : Fin 6, cw1Of x.1 = ∑ c : Fin 6, (if bitAt (u1Of x.1) c.1 then 1 else 0) * (16 ^ c.1) := by decide
  exact h ⟨k, hk⟩

private lemma cw2Of_eq_sum (k : ℕ) (hk : k < 15) :
    cw2Of k = ∑ c : Fin 6, (if bitAt (u2Of k) c.1 then 1 else 0) * (16 ^ c.1) := by
  have h : ∀ x : Fin 15, cw2Of x.1 = ∑ c : Fin 6, (if bitAt (u2Of x.1) c.1 then 1 else 0) * (16 ^ c.1) := by decide
  exact h ⟨k, hk⟩

private lemma hit_exists_ge1 (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (v : Fin 13) (N3v : Finset (Fin 13))
    (hge2 : 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card) :
    ∃ c : Fin 6, v ∉ S (σ c).castSucc ∧ 1 ≤ (N3v ∩ S (σ c).castSucc).card := by
  by_contra hno; push Not at hno
  have h0 : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have h1 := hno (σ.symm c)
    rw [σ.apply_symm_apply] at h1
    have := h1 (mem_filter.mp hc).2
    omega
  omega

private lemma hit_exists_sum2 (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (v : Fin 13) (N3v : Finset (Fin 13))
    (hge2 : 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card) :
    ∃ ca : Fin 6, v ∉ S (σ ca).castSucc ∧
      (2 ≤ (N3v ∩ S (σ ca).castSucc).card ∨
       ∃ cb : Fin 6, ca.1 < cb.1 ∧ v ∉ S (σ cb).castSucc ∧
         1 ≤ (N3v ∩ S (σ ca).castSucc).card ∧ 1 ≤ (N3v ∩ S (σ cb).castSucc).card) := by
  have hreidx : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card =
      ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3v ∩ S c.castSucc).card := by
    refine sum_bij (fun c _ => σ c) ?_ ?_ ?_ ?_
    · intro c hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
    · intro c1 _ c2 _ h; exact σ.injective h
    · intro c hc; exact ⟨σ.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, σ.apply_symm_apply c⟩
    · intro _ _; rfl
  rw [← hreidx] at hge2
  by_cases hex2 : ∃ ca : Fin 6, v ∉ S (σ ca).castSucc ∧ 2 ≤ (N3v ∩ S (σ ca).castSucc).card
  · obtain ⟨ca, hca, h2⟩ := hex2; exact ⟨ca, hca, Or.inl h2⟩
  · push Not at hex2
    let F := univ.filter fun c : Fin 6 => v ∉ S (σ c).castSucc ∧ 1 ≤ (N3v ∩ S (σ c).castSucc).card
    have hF_card : 2 ≤ F.card := by
      have hle : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card ≤ F.card := by
        calc ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S (σ c).castSucc), (N3v ∩ S (σ c).castSucc).card
            = ∑ c ∈ F, (N3v ∩ S (σ c).castSucc).card := by
              symm; refine sum_subset (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1⟩) ?_
              intro c hc hnot
              have hnot1 : ¬ 1 ≤ (N3v ∩ S (σ c).castSucc).card := fun h1 => hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2, h1⟩)
              omega
          _ ≤ ∑ _c ∈ F, 1 := sum_le_sum fun c hc => by have := hex2 c (mem_filter.mp hc).2.1; omega
          _ = F.card := by rw [sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨c1, hc1, c2, hc2, hne⟩ := one_lt_card.mp (by omega : 1 < F.card)
    have h1 := (mem_filter.mp hc1).2; have h2 := (mem_filter.mp hc2).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨c1, h1.1, Or.inr ⟨c2, hlt, h2.1, h1.2, h2.2⟩⟩
    · exact ⟨c2, h2.1, Or.inr ⟨c1, hgt, h1.1, h2.2, h1.2⟩⟩

-- Staircase-at-t=6 helpers (from avail_lb_hit with |S 6| = 3!)
private lemma avail_t6_ge (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (v vs : Fin 13) (hv_not : v ∉ S6)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3v := (L3.filter fun b => v ∈ b).card
    let hv := (((L3.filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card
    3 + (if v = vs then 1 else 0) + hv ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * d3v - (if v = vs then 1 else 0) - 1) := by
  have hav := avail_lb_hit L hlin hcov hb3 v S6 hv_not
  rw [hS6] at hav
  dsimp only at hav ⊢
  split_ifs <;> omega

private lemma stair_A6_R1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (P : Finset (Fin 13)) (hP6 : P.card = 6) (hdisj : Disjoint S6 P)
    (hP_d3 : ∀ v ∈ P, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2)
    (vs v4 v3 : Fin 13) (hvsP : vs ∈ P) (hv4P : v4 ∈ P) (hv3P : v3 ∈ P)
    (hne_s4 : vs ≠ v4) (hne_s3 : vs ≠ v3) (hne_43 : v4 ≠ v3)
    (hvs2 : ((((L.filter fun b => 3 ≤ b.card).filter fun b => vs ∈ b).biUnion id).erase vs ∩ S6).card = 2)
    (hv42 : ((((L.filter fun b => 3 ≤ b.card).filter fun b => v4 ∈ b).biUnion id).erase v4 ∩ S6).card = 2)
    (hv31 : 1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => v3 ∈ b).biUnion id).erase v3 ∩ S6).card) :
    ∀ k : ℕ, (P.filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k := by
  intro k
  let sc : Fin 13 → ℕ := fun v =>
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
      (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v = vs then 1 else 0) - 1)
  change (P.filter fun v => sc v ≤ k).card ≤ k
  have hge : ∀ v ∈ P, 3 + (if v = vs then 1 else 0) +
      ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card ≤ sc v :=
    fun v hv => avail_t6_ge L hlin hcov hb3 S6 hS6 v vs (fun h => disjoint_left.mp hdisj h hv) (hP_d3 v hv)
  by_cases hk2 : k ≤ 2
  · have h0 : (P.filter fun v => sc v ≤ k).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hle
      have := hge v hv; omega
    omega
  · by_cases hk3 : k = 3
    · subst hk3
      have hsub : P.filter (fun v => sc v ≤ 3) ⊆ P \ {vs, v4, v3} := by
        intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        have hle := (mem_filter.mp hv).2
        rcases hm with h | h | h
        · rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
        · rw [h] at hle; have := hge v4 hv4P; rw [if_neg hne_s4.symm, hv42] at this; omega
        · rw [h] at hle; have := hge v3 hv3P; rw [if_neg hne_s3.symm] at this; omega
      have h3sub : ({vs, v4, v3} : Finset (Fin 13)) ⊆ P := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hvsP; exact hv4P; exact hv3P
      have h3c : ({vs, v4, v3} : Finset (Fin 13)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hne_43]; simp [hne_s4, hne_s3]
      calc (P.filter fun v => sc v ≤ 3).card ≤ (P \ {vs, v4, v3}).card := card_le_card hsub
        _ = 3 := by rw [card_sdiff_of_subset h3sub, hP6, h3c]
    · by_cases hk4 : k = 4
      · subst hk4
        have hsub : P.filter (fun v => sc v ≤ 4) ⊆ P \ {vs, v4} := by
          intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          have hle := (mem_filter.mp hv).2
          rcases hm with h | h
          · rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
          · rw [h] at hle; have := hge v4 hv4P; rw [if_neg hne_s4.symm, hv42] at this; omega
        have h2sub : ({vs, v4} : Finset (Fin 13)) ⊆ P := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact hvsP; exact hv4P
        calc (P.filter fun v => sc v ≤ 4).card ≤ (P \ {vs, v4}).card := card_le_card hsub
          _ = 4 := by rw [card_sdiff_of_subset h2sub, hP6, card_pair hne_s4]
      · by_cases hk5 : k = 5
        · subst hk5
          have hsub : P.filter (fun v => sc v ≤ 5) ⊆ P.erase vs := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge vs hvsP; rw [if_pos rfl, hvs2] at this; omega
          calc (P.filter fun v => sc v ≤ 5).card ≤ (P.erase vs).card := card_le_card hsub
            _ = 5 := by rw [card_erase_of_mem hvsP, hP6]
        · calc (P.filter fun v => sc v ≤ k).card ≤ P.card := card_filter_le _ _
            _ = 6 := hP6
            _ ≤ k := by omega

private lemma stair_A6_erase (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (S6 : Finset (Fin 13)) (hS6 : S6.card = 3)
    (P : Finset (Fin 13)) (hP6 : P.card = 6) (hdisj : Disjoint S6 P)
    (hP_d3 : ∀ v ∈ P, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2)
    (w vs u : Fin 13) (hwP : w ∈ P) (hvsA : vs ∈ P.erase w) (huA : u ∈ P.erase w) (hne_su : vs ≠ u)
    (hcond :
      (2 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion id).erase u ∩ S6).card) ∨
      (1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => vs ∈ b).biUnion id).erase vs ∩ S6).card ∧
       1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).biUnion id).erase u ∩ S6).card)) :
    ∀ k : ℕ, ((P.erase w).filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = vs then 1 else 0) - 1) ≤ k).card ≤ k := by
  intro k
  let A6 := P.erase w
  let sc : Fin 13 → ℕ := fun v =>
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e S6).card -
      (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v = vs then 1 else 0) - 1)
  change (A6.filter fun v => sc v ≤ k).card ≤ k
  have hA6_card : A6.card = 5 := by rw [card_erase_of_mem hwP, hP6]
  have hge : ∀ v ∈ A6, 3 + (if v = vs then 1 else 0) +
      ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S6).card ≤ sc v :=
    fun v hv => avail_t6_ge L hlin hcov hb3 S6 hS6 v vs
      (fun h => disjoint_left.mp hdisj h (mem_erase.mp hv).2) (hP_d3 v (mem_erase.mp hv).2)
  by_cases hk2 : k ≤ 2
  · have h0 : (A6.filter fun v => sc v ≤ k).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro v hv hle
      have := hge v hv; omega
    omega
  · by_cases hk3 : k = 3
    · subst hk3
      have hsub : A6.filter (fun v => sc v ≤ 3) ⊆ A6 \ {vs, u} := by
        intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        have hle := (mem_filter.mp hv).2
        rcases hm with h | h
        · rw [h] at hle; have := hge vs hvsA; simp at this; omega
        · rw [h] at hle; have := hge u huA; rcases hcond with h2 | ⟨_, h1⟩ <;> omega
      have h2sub : ({vs, u} : Finset (Fin 13)) ⊆ A6 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hvsA; exact huA
      calc (A6.filter fun v => sc v ≤ 3).card ≤ (A6 \ {vs, u}).card := card_le_card hsub
        _ = 3 := by rw [card_sdiff_of_subset h2sub, hA6_card, card_pair hne_su]
    · by_cases hk4 : k = 4
      · subst hk4
        rcases hcond with hu2 | ⟨hvs1, _⟩
        · have hsub : A6.filter (fun v => sc v ≤ 4) ⊆ A6.erase u := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge u huA; omega
          calc (A6.filter fun v => sc v ≤ 4).card ≤ (A6.erase u).card := card_le_card hsub
            _ = 4 := by rw [card_erase_of_mem huA, hA6_card]
        · have hsub : A6.filter (fun v => sc v ≤ 4) ⊆ A6.erase vs := by
            intro v hv; refine mem_erase.mpr ⟨?_, (mem_filter.mp hv).1⟩
            intro h; have hle := (mem_filter.mp hv).2; rw [h] at hle; have := hge vs hvsA; rw [if_pos rfl] at this; omega
          calc (A6.filter fun v => sc v ≤ 4).card ≤ (A6.erase vs).card := card_le_card hsub
            _ = 4 := by rw [card_erase_of_mem hvsA, hA6_card]
      · calc (A6.filter fun v => sc v ≤ k).card ≤ A6.card := card_filter_le _ _
          _ = 5 := hA6_card
          _ ≤ k := by omega

-- ============================================================================
-- Spec lemmas for nonBits4, chkR1Entry, chkPairs5/Hi, chkS3Row, and master closers
-- ============================================================================

private lemma nonBits4_mem (k : ℕ) (hk : k < 15) (c : Fin 6) (h0 : bitAt (u2Of k) c.1 = false) :
    let p := nonBits4 k
    c.1 = p.1 ∨ c.1 = p.2.1 ∨ c.1 = p.2.2.1 ∨ c.1 = p.2.2.2 := by
  have h : ∀ (x : Fin 15) (y : Fin 6), bitAt (u2Of x.1) y.1 = false →
      let p := nonBits4 x.1
      y.1 = p.1 ∨ y.1 = p.2.1 ∨ y.1 = p.2.2.1 ∨ y.1 = p.2.2.2 := by decide
  exact h ⟨k, hk⟩ c h0

private lemma nonBits4_lt (k : ℕ) (hk : k < 15) :
    let p := nonBits4 k
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by
  have h : ∀ (x : Fin 15),
      let p := nonBits4 x.1
      p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by decide
  exact h ⟨k, hk⟩

private lemma chkR1Entry_spec (u0 u1 u2 u3 u4 u5 d0 baseR1 : ℕ) (bon : ℕ → ℕ → ℕ) (raw : ℕ)
    (h : chkR1Entry u0 u1 u2 u3 u4 u5 d0 baseR1 bon raw = true)
    (vs : Fin 6) (hne : vs.1 ≠ raw % 6) :
    ∃ code, chkR1One u0 u1 u2 u3 u4 u5 d0 vs.1 bon code = true := by
  unfold chkR1Entry at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have h0 := h.1.1.1.1.1.2
  have h1 := h.1.1.1.1.2
  have h2 := h.1.1.1.2
  have h3 := h.1.1.2
  have h4 := h.1.2
  have h5 := h.2
  fin_cases vs
  · have hb : Nat.beq (raw % 6) 0 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0; exact ⟨_, h0⟩
  · have hb : Nat.beq (raw % 6) 1 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1; exact ⟨_, h1⟩
  · have hb : Nat.beq (raw % 6) 2 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2; exact ⟨_, h2⟩
  · have hb : Nat.beq (raw % 6) 3 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨_, h3⟩
  · have hb : Nat.beq (raw % 6) 4 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h4; exact ⟨_, h4⟩
  · have hb : Nat.beq (raw % 6) 5 = false := (nat_beq_eq_false _ _).mpr hne.symm
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h5; exact ⟨_, h5⟩

private lemma chkPairs5_and_hi_eq_spec (kw : ℕ) (hkw : kw < 15) (f : ℕ → ℕ → ℕ → Bool) (bU lo hi : ℕ)
    (hlo : chkPairs5 (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU lo = true)
    (hhi : chkPairs5Hi (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU hi = true)
    (ca : Fin 6) (hca : bitAt (u2Of kw) ca.1 = false) :
    ∃ e, f ca.1 ca.1 e = true := by
  unfold chkPairs5 at hlo; unfold chkPairs5Hi at hhi
  simp only [Bool.and_eq_true] at hlo hhi
  rcases nonBits4_mem kw hkw ca hca with h | h | h | h
  · rw [h]; exact ⟨_, hlo.1.1.1.1⟩
  · rw [h]; exact ⟨_, hlo.2⟩
  · rw [h]; exact ⟨_, hhi.1.1.2⟩
  · rw [h]; exact ⟨_, hhi.2⟩

private lemma chkPairs5_and_hi_lt_spec (kw : ℕ) (hkw : kw < 15) (f : ℕ → ℕ → ℕ → Bool) (bU lo hi : ℕ)
    (hlo : chkPairs5 (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU lo = true)
    (hhi : chkPairs5Hi (nonBits4 kw).1 (nonBits4 kw).2.1 (nonBits4 kw).2.2.1 (nonBits4 kw).2.2.2 f bU hi = true)
    (ca cb : Fin 6) (hlt : ca.1 < cb.1)
    (hca : bitAt (u2Of kw) ca.1 = false) (hcb : bitAt (u2Of kw) cb.1 = false) :
    ∃ e, f ca.1 cb.1 e = true := by
  unfold chkPairs5 at hlo; unfold chkPairs5Hi at hhi
  simp only [Bool.and_eq_true] at hlo hhi
  have hltp := nonBits4_lt kw hkw
  rcases nonBits4_mem kw hkw ca hca with ha | ha | ha | ha <;>
  rcases nonBits4_mem kw hkw cb hcb with hb | hb | hb | hb <;> try omega
  · rw [ha, hb]; exact ⟨_, hlo.1.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hlo.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hlo.1.2⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.1.1.1⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.1.1.2⟩
  · rw [ha, hb]; exact ⟨_, hhi.1.2⟩

private lemma chkS3Row_spec (uC baseU : ℕ) (f : ℕ → ℕ → Bool) (raw : ℕ)
    (h : chkS3Row uC baseU f raw = true) (cC : Fin 6) (h0 : bitAt uC cC.1 = false) :
    ∃ e, f cC.1 e = true := by
  unfold chkS3Row at h; dsimp only at h; simp only [Bool.and_eq_true] at h
  fin_cases cC
  · have hb : bitAt uC 0 = false := h0; have hx := h.1.1.1.1.1; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 1 = false := h0; have hx := h.1.1.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 2 = false := h0; have hx := h.1.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 3 = false := h0; have hx := h.1.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 4 = false := h0; have hx := h.1.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩
  · have hb : bitAt uC 5 = false := h0; have hx := h.2; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact ⟨_, hx⟩

private lemma bitAt_sum_pow2 (f : Fin 6 → Bool) (c : Fin 6) :
    bitAt (∑ j : Fin 6, if f j then pow2 j.1 else 0) c.1 = f c := by
  have hsum : ∑ j : Fin 6, (if f j then pow2 j.1 else 0) =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
      (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) := by
    simp only [Fin.sum_univ_six, pow2]; rfl
  rw [hsum]
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6),
      bitAt ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) x.1 =
      match x.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by decide
  rw [hdec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) c]
  fin_cases c <;> rfl

private lemma sum_pow2_lt64 (f : Fin 6 → Bool) :
    (∑ j : Fin 6, if f j then pow2 j.1 else 0) < 64 := by
  have hsum : ∑ j : Fin 6, (if f j then pow2 j.1 else 0) =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
      (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) := by
    simp only [Fin.sum_univ_six, pow2]; rfl
  rw [hsum]
  split_ifs <;> omega

private lemma pop6_uOf_eq_d3 (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (σ : Fin 6 ≃ Fin 6) (v : Fin 13) (hv6 : v ∉ S 6) :
    pop6 (∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0) =
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
  have heq : (∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0) =
      ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
    refine sum_congr rfl fun j _ => ?_; simp [f]
  rw [heq, pop6_eq_card _ (sum_pow2_lt64 f)]
  have hflt : (univ.filter fun t : Fin 6 => bitAt (∑ j : Fin 6, if f j then pow2 j.1 else 0) t.1 = true) =
      univ.filter fun t : Fin 6 => v ∈ S (σ t).castSucc := by
    ext t; simp only [mem_filter, mem_univ, true_and, bitAt_sum_pow2]; simp [f]
  rw [hflt]
  let L3 := L.filter fun b => 3 ≤ b.card
  symm
  refine card_bij (fun b hb => σ.symm ⟨(c3 ⟨b, (mem_filter.mp hb).1⟩).1, ?_⟩) ?_ ?_ ?_
  · have hlt := (c3 ⟨b, (mem_filter.mp hb).1⟩).2
    by_contra hge
    have h6 : c3 ⟨b, (mem_filter.mp hb).1⟩ = 6 := Fin.ext (by omega)
    exact hv6 ((hS 6 v).mpr ⟨⟨b, (mem_filter.mp hb).1⟩, h6, (mem_filter.mp hb).2⟩)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [σ.apply_symm_apply]
    refine (hS _ v).mpr ⟨⟨b, (mem_filter.mp hb).1⟩, Fin.ext rfl, (mem_filter.mp hb).2⟩
  · intro b1 hb1 b2 hb2 heq_c
    have hc_eq : c3 ⟨b1, (mem_filter.mp hb1).1⟩ = c3 ⟨b2, (mem_filter.mp hb2).1⟩ :=
      Fin.ext (congrArg (fun x : Fin 6 => x.1) (σ.symm.injective heq_c))
    by_contra hne
    exact hc3 ⟨b1, (mem_filter.mp hb1).1⟩ ⟨b2, (mem_filter.mp hb2).1⟩
      (fun h => hne (congrArg Subtype.val h))
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hc_eq
  · intro c hc
    obtain ⟨A, hAc, hvA⟩ := (hS (σ c).castSucc v).mp (mem_filter.mp hc).2
    refine ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, ?_⟩
    have h1 : (⟨(c3 ⟨A.1, A.2⟩).1, by rw [hAc]; exact (σ c).2⟩ : Fin 6) = σ c := by
      apply Fin.ext; change (c3 A).1 = (σ c).1; rw [hAc]; rfl
    simp [h1]

private lemma card_inter_le_five (P : Finset (Fin 13)) (S : Fin 7 → Finset (Fin 13))
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (hmeet : ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) (hdisj : Disjoint (S 6) P) (c : Fin 6) :
    (P ∩ S c.castSucc).card ≤ 5 := by
  obtain ⟨x, hx⟩ := hmeet c
  have hx6 : x ∈ S 6 := (mem_inter.mp hx).1
  have hxS : x ∈ S c.castSucc := (mem_inter.mp hx).2
  have hxnotP : x ∉ P := fun hp => disjoint_left.mp hdisj hx6 hp
  have hsub : P ∩ S c.castSucc ⊆ (S c.castSucc).erase x := by
    intro y hy; exact mem_erase.mpr ⟨fun h => hxnotP (h ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩
  calc (P ∩ S c.castSucc).card ≤ ((S c.castSucc).erase x).card := card_le_card hsub
    _ = (S c.castSucc).card - 1 := card_erase_of_mem hxS
    _ = 5 := by rw [hScard]; simp

private lemma stairOk6Fast_imp (b0 b1 b2 b3 b4 b5 : Bool) (s0 s1 s2 s3 s4 s5 : ℕ)
    (h : stairOk6Fast b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true) :
    stairOk6 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 = true := by
  have hd_pos : ∀ (b : Bool) (s : ℕ), 1 ≤ s →
      (if b then dSc s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) +
      4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    intro b s hs; cases b
    · rfl
    · match s with
      | 0 => omega
      | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
      | n + 6 =>
        have b1 : Nat.ble (n + 6) 1 = false := rfl
        have b2 : Nat.ble (n + 6) 2 = false := rfl
        have b3 : Nat.ble (n + 6) 3 = false := rfl
        have b4 : Nat.ble (n + 6) 4 = false := rfl
        have b5 : Nat.ble (n + 6) 5 = false := rfl
        simp [dSc, b1, b2, b3, b4, b5]
  unfold stairOk6Fast at h; dsimp only at h
  simp only [Bool.and_eq_true, nat_blt_eq_true, nat_ble_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hnz : ∀ (b : Bool) (s : ℕ), (if b then dSc s else 0) < 65536 → b = true → 1 ≤ s := by
    intro b s hlt' hb; subst hb; by_contra h0; have : s = 0 := by omega
    subst this; simp [dSc] at hlt'
  have hpos0 : b0 = true → 1 ≤ s0 := hnz b0 s0 (by omega)
  have hpos1 : b1 = true → 1 ≤ s1 := hnz b1 s1 (by omega)
  have hpos2 : b2 = true → 1 ≤ s2 := hnz b2 s2 (by omega)
  have hpos3 : b3 = true → 1 ≤ s3 := hnz b3 s3 (by omega)
  have hpos4 : b4 = true → 1 ≤ s4 := hnz b4 s4 (by omega)
  have hpos5 : b5 = true → 1 ≤ s5 := hnz b5 s5 (by omega)
  have heq_t : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) →
      (if b then dSc s else 0) =
      (if b && Nat.ble s 1 then 1 else 0) + 8 * (if b && Nat.ble s 2 then 1 else 0) +
      64 * (if b && Nat.ble s 3 then 1 else 0) + 512 * (if b && Nat.ble s 4 then 1 else 0) +
      4096 * (if b && Nat.ble s 5 then 1 else 0) := by
    intro b s hp; cases b
    · rfl
    · exact hd_pos true s (hp rfl)
  have h0_eq : ∀ (b : Bool) (s : ℕ), (b = true → 1 ≤ s) → (if b = true ∧ s ≤ 0 then 1 else 0) = 0 := by
    intro b s hp; split_ifs with h0
    · have := hp h0.1; omega
    · rfl
  rw [heq_t b0 s0 hpos0, heq_t b1 s1 hpos1, heq_t b2 s2 hpos2,
      heq_t b3 s3 hpos3, heq_t b4 s4 hpos4, heq_t b5 s5 hpos5] at h1 h2 h3 h4 h5
  simp only [Bool.and_eq_true, nat_ble_eq_true] at h1 h2 h3 h4 h5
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
  simp only [Bool.and_eq_true, nat_beq_eq_true, nat_ble_eq_true]
  rw [h0_eq b0 s0 hpos0, h0_eq b1 s1 hpos1, h0_eq b2 s2 hpos2,
      h0_eq b3 s3 hpos3, h0_eq b4 s4 hpos4, h0_eq b5 s5 hpos5]
  exact ⟨⟨⟨⟨⟨by omega, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩

private lemma maskOf_lt64_and_pop (n idx : ℕ) (h1 : 1 ≤ n) (h4 : n ≤ 4) (hidx : idx < radOf n) :
    maskOf n idx < 64 ∧ pop6 (maskOf n idx) = n := by
  have hdec : ∀ (a : Fin 4) (i : Fin 20), i.1 < radOf (a.1 + 1) →
      maskOf (a.1 + 1) i.1 < 64 ∧ pop6 (maskOf (a.1 + 1) i.1) = a.1 + 1 := by decide
  have hi20 : idx < 20 := by
    have : radOf n ≤ 20 := by unfold radOf; split <;> omega
    omega
  have := hdec ⟨n - 1, by omega⟩ ⟨idx, hi20⟩ (by simpa [show n - 1 + 1 = n by omega] using hidx)
  simpa [show n - 1 + 1 = n by omega] using this

private lemma roundOkH4Fast_imp (u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (perm : ℕ → ℕ) (bon : ℕ → ℕ → ℕ) (t : ℕ)
    (h : roundOkH4Fast u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 bon t (perm t) = true) :
    roundOkH4 u0 u1 u2 u3 u4 u5 a0 a1 a2 a3 a4 a5 bs0 bs1 bs2 bs3 bs4 bs5 perm bon t = true := by
  unfold roundOkH4Fast at h; unfold roundOkH4
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, stairOk6Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ h.2⟩

private lemma checkSchedH4Code_imp (u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 : ℕ)
    (hn0 : 1 ≤ n0 ∧ n0 ≤ 4) (hn1 : 1 ≤ n1 ∧ n1 ≤ 4) (hn2 : 1 ≤ n2 ∧ n2 ≤ 4)
    (hn3 : 1 ≤ n3 ∧ n3 ≤ 4) (hn4 : 1 ≤ n4 ∧ n4 ≤ 4) (hn5 : 1 ≤ n5 ∧ n5 ≤ 4)
    (bon : ℕ → ℕ → ℕ) (code : ℕ)
    (h : checkSchedH4Code u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon code = true) :
    checkSchedH4 u0 u1 u2 u3 u4 u5 n0 n1 n2 n3 n4 n5 bs0 bs1 bs2 bs3 bs4 bs5 bon
      (unpackWit n0 n1 n2 n3 n4 n5 code) = true := by
  have hrad : ∀ n, 0 < radOf n := fun n => by unfold radOf; split <;> omega
  unfold checkSchedH4Code at h; dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hpid, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩
  set r0 := radOf n0; set a0 := maskOf n0 (code % r0); set c1 := code / r0
  set r1 := radOf n1; set a1 := maskOf n1 (c1 % r1); set c2 := c1 / r1
  set r2 := radOf n2; set a2 := maskOf n2 (c2 % r2); set c3 := c2 / r2
  set r3 := radOf n3; set a3 := maskOf n3 (c3 % r3); set c4 := c3 / r3
  set r4 := radOf n4; set a4 := maskOf n4 (c4 % r4); set c5 := c4 / r4
  set r5 := radOf n5; set a5 := maskOf n5 (c5 % r5); set pid := c5 / r5
  have m0 := maskOf_lt64_and_pop n0 (code % r0) hn0.1 hn0.2 (Nat.mod_lt _ (hrad n0))
  have m1 := maskOf_lt64_and_pop n1 (c1 % r1) hn1.1 hn1.2 (Nat.mod_lt _ (hrad n1))
  have m2 := maskOf_lt64_and_pop n2 (c2 % r2) hn2.1 hn2.2 (Nat.mod_lt _ (hrad n2))
  have m3 := maskOf_lt64_and_pop n3 (c3 % r3) hn3.1 hn3.2 (Nat.mod_lt _ (hrad n3))
  have m4 := maskOf_lt64_and_pop n4 (c4 % r4) hn4.1 hn4.2 (Nat.mod_lt _ (hrad n4))
  have m5 := maskOf_lt64_and_pop n5 (c5 % r5) hn5.1 hn5.2 (Nat.mod_lt _ (hrad n5))
  have hwit : unpackWit n0 n1 n2 n3 n4 n5 code =
      a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736 := rfl
  unfold checkSchedH4; rw [hwit]
  have e0 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) % 64 = a0 := by omega
  have e1 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 64 % 64 = a1 := by omega
  have e2 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 4096 % 64 = a2 := by omega
  have e3 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 262144 % 64 = a3 := by omega
  have e4 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 16777216 % 64 = a4 := by omega
  have e5 : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 1073741824 % 64 = a5 := by omega
  have ep : (a0 + a1 * 64 + a2 * 4096 + a3 * 262144 + a4 * 16777216 + a5 * 1073741824 + pid * 68719476736) / 68719476736 = pid := by omega
  dsimp only; rw [e0, e1, e2, e3, e4, e5, ep]
  simp only [Bool.and_eq_true, nat_beq_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpid, m0.2⟩, m1.2⟩, m2.2⟩, m3.2⟩, m4.2⟩, m5.2⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 0 hr0⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 1 hr1⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 2 hr2⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 3 hr3⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 4 hr4⟩,
    roundOkH4Fast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (perm720 pid) bon 5 hr5⟩

private lemma close_of_chkR1One (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 : ℕ) (hd0_pos : 1 ≤ d0) (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (vs : Fin 6)
    (hA6_stair : ∀ k : ℕ, ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter fun v =>
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
        (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
          (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k)
    (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (code : ℕ) (hchk : chkR1One (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 vs.1 bon code = true) :
    False := by
  let need : Fin 6 → ℕ := fun i => 6 - 2 * (if i.1 = 0 then d0 else 2) - (if Nat.beq vs.1 i.1 then 1 else 0)
  let base : Fin 6 → ℕ := fun i => 1 + (if Nat.beq vs.1 i.1 then 1 else 0)
  have hneed : ∀ i : Fin 6, need i + (if slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card - (if slotV i = slotV vs then 1 else 0) := by
    intro i
    have hm : slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨i, rfl⟩
    have hd_le : (if i.1 = 0 then d0 else 2) ≤ 2 := by rw [← hd_eq i]; exact (mem_filter.mp hm).2
    rw [if_pos hm, hd_eq i]; dsimp only [need]
    by_cases he : i = vs
    · subst he; simp only [Nat.beq_refl, ↓reduceIte]; omega
    · have hne : vs.1 ≠ i.1 := fun h => he (Fin.ext h.symm)
      have hb : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr hne
      rw [if_neg (fun h => he (hslot_inj h)), hb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hbase : ∀ i : Fin 6, base i = (if slotV i = slotV vs then 1 else 0) +
      (if slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) then 1 else 0) := by
    intro i
    have hm : slotV i ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨i, rfl⟩
    rw [if_pos hm]; dsimp only [base]
    by_cases he : i = vs
    · subst he; simp only [Nat.beq_refl, ↓reduceIte]
    · have hb : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => he (Fin.ext h.symm))
      rw [if_neg (fun h => he (hslot_inj h)), hb]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  have hd0_le : d0 ≤ 2 := by
    have hm : slotV 0 ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) := (hslot_mem _).mpr ⟨0, rfl⟩
    have := (mem_filter.mp hm).2; rw [hd_eq 0] at this; exact this
  have hchk' := checkSchedH4Code_imp (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
    (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    bon code hchk
  exact close_of_k7_checkSchedH4 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
    _ (Subset.refl _) hdisj (slotV vs) hA6_stair u need base hu_bit hneed hbase bon _ hbon hchk'

private lemma close_of_chkR2One (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 : ℕ) (hd0_pos : 1 ≤ d0) (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (w : Fin 6) (hw0_or : d0 = 2 ∨ w.1 ≠ 0) (enc : ℕ) (bon : ℕ → ℕ → ℕ)
    (hbon : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
      bon i.1 c.1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).biUnion id).erase (slotV i) ∩
        S (σ c).castSucc).card)
    (hchk : chkR2One (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 w.1 bon enc = true)
    (hA6_stair : ∀ (vs : Fin 6), vs.1 = enc % 6 → vs ≠ w →
      ∀ k : ℕ, (((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).erase (slotV w)).filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
            (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k) :
    False := by
  unfold chkR2One at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hchk
  let vs : Fin 6 := ⟨enc % 6, hchk.1.1⟩
  have hne : vs ≠ w := fun h => hchk.1.2 (congrArg Fin.val h)
  let P := univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2
  let need : Fin 6 → ℕ := fun i =>
    7 - 2 * (if i.1 = 0 then d0 else 2) - (if Nat.beq w.1 i.1 then 0 else if Nat.beq vs.1 i.1 then 2 else 1)
  let base : Fin 6 → ℕ := fun i =>
    if Nat.beq w.1 i.1 then 0 else if Nat.beq vs.1 i.1 then 2 else 1
  have hneed : ∀ i : Fin 6, need i + (if slotV i ∈ P.erase (slotV w) then 1 else 0) =
      7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card - (if slotV i = slotV vs then 1 else 0) := by
    intro i
    have hm : slotV i ∈ P := (hslot_mem _).mpr ⟨i, rfl⟩
    have hd_le : (if i.1 = 0 then d0 else 2) ≤ 2 := by rw [← hd_eq i]; exact (mem_filter.mp hm).2
    rw [hd_eq i]; dsimp only [need]
    by_cases hiw : i = w
    · subst hiw
      have hnv : slotV i ≠ slotV vs := fun h => hne (hslot_inj h).symm
      rw [if_neg (notMem_erase _ _), if_neg hnv]; simp only [Nat.beq_refl, ↓reduceIte, add_zero, Nat.sub_zero]
    · have hmemE : slotV i ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hiw (hslot_inj h), hm⟩
      have hbw : Nat.beq w.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h.symm))
      rw [if_pos hmemE, hbw]
      by_cases hiv : i = vs
      · subst hiv; simp only [Bool.false_eq_true, Nat.beq_refl, ↓reduceIte]; omega
      · have hbv : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiv (Fin.ext h.symm))
        rw [if_neg (fun h => hiv (hslot_inj h)), hbv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hbase : ∀ i : Fin 6, base i = (if slotV i = slotV vs then 1 else 0) +
      (if slotV i ∈ P.erase (slotV w) then 1 else 0) := by
    intro i
    have hm : slotV i ∈ P := (hslot_mem _).mpr ⟨i, rfl⟩
    dsimp only [base]
    by_cases hiw : i = w
    · subst hiw
      have hnv : slotV i ≠ slotV vs := fun h => hne (hslot_inj h).symm
      rw [if_neg (notMem_erase _ _), if_neg hnv]; simp only [Nat.beq_refl, ↓reduceIte, add_zero]
    · have hmemE : slotV i ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hiw (hslot_inj h), hm⟩
      have hbw : Nat.beq w.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h.symm))
      rw [if_pos hmemE, hbw]
      by_cases hiv : i = vs
      · subst hiv; simp only [Bool.false_eq_true, Nat.beq_refl, ↓reduceIte]
      · have hbv : Nat.beq vs.1 i.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiv (Fin.ext h.symm))
        rw [if_neg (fun h => hiv (hslot_inj h)), hbv]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have hd0_le : d0 ≤ 2 := by
    have hm : slotV 0 ∈ P := (hslot_mem _).mpr ⟨0, rfl⟩
    have := (mem_filter.mp hm).2; rw [hd_eq 0] at this; exact this
  have hchk' := checkSchedH4Code_imp (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (need 0) (need 1) (need 2) (need 3) (need 4) (need 5)
    (base 0) (base 1) (base 2) (base 3) (base 4) (base 5)
    ⟨by dsimp only [need]; split_ifs <;> omega, by
      dsimp only [need, Fin.val_zero]
      by_cases hbw0 : Nat.beq w.1 0 = true
      · have hw0 : w.1 = 0 := (nat_beq_eq_true _ _).mp hbw0
        have hd2 : d0 = 2 := by rcases hw0_or with h | h; exact h; omega
        simp only [hbw0, ↓reduceIte]; omega
      · simp only [Bool.eq_false_iff.mpr hbw0, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    ⟨by dsimp only [need]; split_ifs <;> omega, by dsimp only [need]; split_ifs <;> omega⟩
    bon (enc / 6) hchk.2
  exact close_of_k7_checkSchedH4 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
    (P.erase (slotV w)) (erase_subset _ _) (hdisj.mono_right (erase_subset _ _)) (slotV vs)
    (hA6_stair vs rfl hne) u need base hu_bit hneed hbase bon _ hbon hchk'

private lemma bonS1_le_hit_eq (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca : Fin 6)
    (h2 : 2 ≤ (N3 (slotV w) ∩ S (σ ca).castSucc).card) :
    ∀ i c : Fin 6, bonS1 w.1 ca.1 ca.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS1
  by_cases hi : i = w
  · subst hi; simp only [Nat.beq_refl, ↓reduceIte]
    by_cases hc : c = ca
    · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact h2
    · have hb : Nat.beq c.1 ca.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hb]
  · have hb : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp [hb]

private lemma bonS1_le_hit_lt (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca cb : Fin 6) (hlt : ca.1 < cb.1)
    (ha : 1 ≤ (N3 (slotV w) ∩ S (σ ca).castSucc).card)
    (hb : 1 ≤ (N3 (slotV w) ∩ S (σ cb).castSucc).card) :
    ∀ i c : Fin 6, bonS1 w.1 ca.1 cb.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS1
  by_cases hi : i = w
  · subst hi
    have hneq : Nat.beq ca.1 cb.1 = false := (nat_beq_eq_false _ _).mpr (by omega)
    simp only [Nat.beq_refl, hneq, Bool.false_eq_true, ↓reduceIte]
    by_cases hca : c = ca
    · subst hca; simp only [Nat.beq_refl, Bool.true_or, ↓reduceIte]; exact ha
    · by_cases hcb : c = cb
      · subst hcb; simp only [Nat.beq_refl, Bool.or_true, ↓reduceIte]; exact hb
      · have b1 : Nat.beq c.1 ca.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hca (Fin.ext h))
        have b2 : Nat.beq c.1 cb.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hcb (Fin.ext h))
        simp [b1, b2]
  · have hbi : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp [hbi]

private lemma bonS2_le_hit (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w ca cb vB cB : Fin 6) (hne : vB ≠ w)
    (h1 : ∀ i c : Fin 6, bonS1 w.1 ca.1 cb.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card)
    (hB : 1 ≤ (N3 (slotV vB) ∩ S (σ cB).castSucc).card) :
    ∀ i c : Fin 6, bonS2 w.1 ca.1 cb.1 vB.1 cB.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS2
  by_cases hi : i = vB
  · subst hi
    have hbw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hne (Fin.ext h))
    have hs1 : bonS1 w.1 ca.1 cb.1 i.1 c.1 = 0 := by unfold bonS1; simp [hbw]
    rw [hs1, zero_add]
    by_cases hc : c = cB
    · subst hc; simp only [Nat.beq_refl, Bool.and_self, ↓reduceIte]; exact hB
    · have hbc : Nat.beq c.1 cB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hbc]
  · have hbi : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hi (Fin.ext h))
    simp only [hbi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact h1 i c

private lemma bonS3_le_hit (S : Fin 7 → Finset (Fin 13)) (σ : Fin 6 ≃ Fin 6)
    (slotV : Fin 6 → Fin 13) (N3 : Fin 13 → Finset (Fin 13)) (w cw vB cB vC cC : Fin 6)
    (hneBw : vB ≠ w) (hneCw : vC ≠ w) (hneBC : vB ≠ vC)
    (hw : 1 ≤ (N3 (slotV w) ∩ S (σ cw).castSucc).card)
    (hB : 1 ≤ (N3 (slotV vB) ∩ S (σ cB).castSucc).card)
    (hC : 1 ≤ (N3 (slotV vC) ∩ S (σ cC).castSucc).card) :
    ∀ i c : Fin 6, bonS3 w.1 cw.1 vB.1 cB.1 vC.1 cC.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
  intro i c; unfold bonS3
  by_cases hiw : i = w
  · subst hiw
    have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneBw (Fin.ext h.symm))
    have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneCw (Fin.ext h.symm))
    simp only [Nat.beq_refl, Bool.true_and, bB, bC, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hc : c = cw
    · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hw
    · have hbc : Nat.beq c.1 cw.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
      simp [hbc]
  · by_cases hiB : i = vB
    · subst hiB
      have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
      have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hneBC (Fin.ext h))
      simp only [bw, Nat.beq_refl, Bool.true_and, bC, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      by_cases hc : c = cB
      · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hB
      · have hbc : Nat.beq c.1 cB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
        simp [hbc]
    · by_cases hiC : i = vC
      · subst hiC
        have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
        have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiB (Fin.ext h))
        simp only [bw, bB, Nat.beq_refl, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
        by_cases hc : c = cC
        · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hC
        · have hbc : Nat.beq c.1 cC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
          simp [hbc]
      · have bw : Nat.beq i.1 w.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiw (Fin.ext h))
        have bB : Nat.beq i.1 vB.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiB (Fin.ext h))
        have bC : Nat.beq i.1 vC.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hiC (Fin.ext h))
        simp [bw, bB, bC]

private lemma pick6_fin (f : Fin 6 → ℕ) (i : Fin 6) :
    pick6 i.1 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f i := by
  fin_cases i <;> rfl

private lemma close_of_chkR2Slot1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hhit2 : ∀ v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2),
      2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S c.castSucc).card)
    (u k : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 minW baseR2 baseR2_5 tid hdr : ℕ) (hd0_pos : 1 ≤ d0) (hminW_ok : d0 = 2 ∨ 1 ≤ minW) (tS1 tS2 tS3 : WTree)
    (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (hk_u2 : ∀ i : Fin 6, minW ≤ i.1 → k i < 15 ∧ u i = u2Of (k i))
    (hslot : chkR2Slot1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)
      d0 minW baseR2 baseR2_5 tid hdr tS1 tS2 tS3 = true)
    (hA6_all : ∀ (w : Fin 6), w.1 = hdr % 6 → ∀ (vs : Fin 6), vs ≠ w →
      ∀ m : ℕ, (((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).erase (slotV w)).filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
            (if v = slotV vs then 1 else 0) - 1) ≤ m).card ≤ m) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let N3 : Fin 13 → Finset (Fin 13) := fun v => ((L3.filter fun b => v ∈ b).biUnion id).erase v
  have hbitF : ∀ (i c : Fin 6), slotV i ∉ S (σ c).castSucc → bitAt (u i) c.1 = false := by
    intro i c hnot; cases hb : bitAt (u i) c.1; rfl; exact absurd ((hu_bit i c).mp hb) hnot
  unfold chkR2Slot1 at hslot; dsimp only at hslot
  simp only [Bool.and_eq_true, nat_ble_eq_true, nat_blt_eq_true] at hslot
  let w : Fin 6 := ⟨hdr % 6, hslot.1.2⟩
  have hminW : minW ≤ w.1 := hslot.1.1
  have hkw : k w < 15 := (hk_u2 w hminW).1
  have huw_u2 : u w = u2Of (k w) := (hk_u2 w hminW).2
  have hpick_k : pick6 w.1 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = k w := pick6_fin k w
  have hpick_u : pick6 w.1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u w := pick6_fin u w
  have hbody := hslot.2
  rw [hpick_k, hpick_u] at hbody
  set mode := (hdr / 6) % 3
  set vBn := (hdr / 6 / 3) % 6
  set vCn := hdr / 6 / 3 / 6
  by_cases hm0 : mode = 0
  · have hb0 : Nat.beq mode 0 = true := (nat_beq_eq_true _ _).mpr hm0
    simp only [hb0, ↓reduceIte, Bool.and_eq_true] at hbody
    obtain ⟨ca, hca_not, hca_or⟩ := hit_exists_sum2 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
    have hca_b : bitAt (u2Of (k w)) ca.1 = false := huw_u2 ▸ hbitF w ca hca_not
    rcases hca_or with h2 | ⟨cb, hlt, hcb_not, ha1, hb1⟩
    · obtain ⟨e, he⟩ := chkPairs5_and_hi_eq_spec (k w) hkw _ baseR2 _ _ hbody.1 hbody.2 ca hca_b
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS1 w.1 ca.1 ca.1) (fun i c _ => bonS1_le_hit_eq S σ slotV N3 w ca h2 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)
    · have hcb_b : bitAt (u2Of (k w)) cb.1 = false := huw_u2 ▸ hbitF w cb hcb_not
      obtain ⟨e, he⟩ := chkPairs5_and_hi_lt_spec (k w) hkw _ baseR2 _ _ hbody.1 hbody.2 ca cb hlt hca_b hcb_b
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS1 w.1 ca.1 cb.1) (fun i c _ => bonS1_le_hit_lt S σ slotV N3 w ca cb hlt ha1 hb1 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)
  · have hb0 : Nat.beq mode 0 = false := (nat_beq_eq_false _ _).mpr hm0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hm1 : mode = 1
    · have hb1 : Nat.beq mode 1 = true := (nat_beq_eq_true _ _).mpr hm1
      simp only [hb1, ↓reduceIte, Bool.and_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hbody
      let vB : Fin 6 := ⟨vBn, hbody.1.1⟩
      have hneBw : vB ≠ w := fun h => hbody.1.2 (congrArg Fin.val h)
      have hpick_uB : pick6 vB.1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vB := pick6_fin u vB
      obtain ⟨cB, hcB_not, hcB1⟩ := hit_exists_ge1 S σ (slotV vB) (N3 (slotV vB)) (hhit2 (slotV vB) ((hslot_mem _).mpr ⟨vB, rfl⟩))
      have hrow := allLt_spec 6 _ hbody.2 cB.1 cB.2
      rw [hpick_uB] at hrow
      unfold skipIf at hrow
      rw [hbitF vB cB hcB_not] at hrow
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrow
      obtain ⟨ca, hca_not, hca_or⟩ := hit_exists_sum2 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
      have hca_b : bitAt (u2Of (k w)) ca.1 = false := huw_u2 ▸ hbitF w ca hca_not
      rcases hca_or with h2 | ⟨cb, hlt, hcb_not, ha1, hb1'⟩
      · obtain ⟨e, he⟩ := chkPairs5_and_hi_eq_spec (k w) hkw _ baseR2 _ _ hrow.1 hrow.2 ca hca_b
        exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS2 w.1 ca.1 ca.1 vB.1 cB.1)
          (fun i c _ => bonS2_le_hit S σ slotV N3 w ca ca vB cB hneBw (bonS1_le_hit_eq S σ slotV N3 w ca h2) hcB1 i c)
          he (fun vs _ hne => hA6_all w rfl vs hne)
      · have hcb_b : bitAt (u2Of (k w)) cb.1 = false := huw_u2 ▸ hbitF w cb hcb_not
        obtain ⟨e, he⟩ := chkPairs5_and_hi_lt_spec (k w) hkw _ baseR2 _ _ hrow.1 hrow.2 ca cb hlt hca_b hcb_b
        exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS2 w.1 ca.1 cb.1 vB.1 cB.1)
          (fun i c _ => bonS2_le_hit S σ slotV N3 w ca cb vB cB hneBw (bonS1_le_hit_lt S σ slotV N3 w ca cb hlt ha1 hb1') hcB1 i c)
          he (fun vs _ hne => hA6_all w rfl vs hne)
    · have hb1 : Nat.beq mode 1 = false := (nat_beq_eq_false _ _).mpr hm1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, nat_beq_eq_true, nat_blt_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hbody
      rcases hbody with ⟨⟨⟨⟨⟨⟨_, hvB⟩, hvC⟩, hneBw'⟩, hneCw'⟩, hneBC'⟩, hall⟩
      let vB : Fin 6 := ⟨vBn, hvB⟩
      let vC : Fin 6 := ⟨vCn, hvC⟩
      have hneBw : vB ≠ w := fun h => hneBw' (congrArg Fin.val h)
      have hneCw : vC ≠ w := fun h => hneCw' (congrArg Fin.val h)
      have hneBC : vB ≠ vC := fun h => hneBC' (congrArg Fin.val h)
      have hpick_uB : pick6 vBn (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vB := pick6_fin u vB
      have hpick_uC : pick6 vCn (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) = u vC := pick6_fin u vC
      obtain ⟨cw, hcw_not, hcw1⟩ := hit_exists_ge1 S σ (slotV w) (N3 (slotV w)) (hhit2 (slotV w) ((hslot_mem _).mpr ⟨w, rfl⟩))
      obtain ⟨cB, hcB_not, hcB1⟩ := hit_exists_ge1 S σ (slotV vB) (N3 (slotV vB)) (hhit2 (slotV vB) ((hslot_mem _).mpr ⟨vB, rfl⟩))
      obtain ⟨cC, hcC_not, hcC1⟩ := hit_exists_ge1 S σ (slotV vC) (N3 (slotV vC)) (hhit2 (slotV vC) ((hslot_mem _).mpr ⟨vC, rfl⟩))
      have hrow1 := allLt_spec 6 _ hall cw.1 cw.2
      unfold skipIf at hrow1; rw [hbitF w cw hcw_not] at hrow1; simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      have hrow2 := allLt_spec 6 _ hrow1 cB.1 cB.2
      simp only [hpick_uB, skipIf, hbitF vB cB hcB_not, Bool.false_eq_true, ↓reduceIte] at hrow2
      rw [hpick_uC] at hrow2
      obtain ⟨e, he⟩ := chkS3Row_spec (u vC) baseR2 _ _ hrow2 cC (hbitF vC cC hcC_not)
      exact close_of_chkR2One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj u hu_bit d0 hd0_pos hd_eq w (by rcases hminW_ok with h | h; exact Or.inl h; exact Or.inr (by omega)) e (bonS3 w.1 cw.1 vB.1 cB.1 vC.1 cC.1)
        (fun i c _ => bonS3_le_hit S σ slotV N3 w cw vB cB vC cC hneBw hneCw hneBC hcw1 hcB1 hcC1 i c)
        he (fun vs _ hne => hA6_all w rfl vs hne)

private lemma close_of_chkR1Tuple (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : MCore L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (σ : Fin 6 ≃ Fin 6) (slotV : Fin 6 → Fin 13) (hslot_inj : Function.Injective slotV)
    (hslot_mem : ∀ v, v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 6, slotV i = v)
    (hdisj : Disjoint (S 6) (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2))
    (hhit2 : ∀ v ∈ univ.filter (fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2),
      2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S c.castSucc).card)
    (u : Fin 6 → ℕ) (hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc)
    (d0 baseR1 tid : ℕ) (hd0_pos : 1 ≤ d0) (tR1 tFB : WTree)
    (hd_eq : ∀ i : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b => slotV i ∈ b).card = if i.1 = 0 then d0 else 2)
    (hH2_ge2 : 2 ≤ ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter
      fun v => ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S 6).card = 2).card)
    (hH12_ge3 : 3 ≤ ((univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).filter
      fun v => 1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion id).erase v ∩ S 6).card).card)
    (hr1 : (let raw := tR1.get tid
      if Nat.beq (raw % 2) 0 then chkR1Entry (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 baseR1 bon0 (raw / 2)
      else allLt 6 fun c2 => skipIf (bitAt (u 2) c2) (allLt 6 fun c3 => skipIf (bitAt (u 3) c3)
        (chkR1Entry (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) d0 baseR1 (bon23 c2 c3) (tFB.get (tid * 36 + c2 * 6 + c3))))) = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let P := univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
  let N3 : Fin 13 → Finset (Fin 13) := fun v => ((L3.filter fun b => v ∈ b).biUnion id).erase v
  let H2 := P.filter fun v => (N3 v ∩ S 6).card = 2
  let H12 := P.filter fun v => 1 ≤ (N3 v ∩ S 6).card
  have hP6 : P.card = 6 := by
    have heq : P = univ.image slotV := by ext v; simp only [mem_image, mem_univ, true_and]; exact hslot_mem v
    rw [heq, card_image_of_injective _ hslot_inj, card_univ, Fintype.card_fin]
  have hS6c : (S 6).card = 3 := by rw [hScard]; simp
  have hPd3 : ∀ v ∈ P, (L3.filter fun b => v ∈ b).card ≤ 2 := fun v hv => (mem_filter.mp hv).2
  have hpick_vs : ∀ (skip : ℕ), ∃ vs : Fin 6, vs.1 ≠ skip ∧
      ∀ k : ℕ, (P.filter fun v =>
        (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
          (7 - 2 * (L3.filter fun b => v ∈ b).card - (if v = slotV vs then 1 else 0) - 1) ≤ k).card ≤ k := by
    intro skip
    have hex_vs : ∃ v ∈ H2, ∀ (sk : Fin 6), sk.1 = skip → v ≠ slotV sk := by
      by_cases hlt : skip < 6
      · have hne : (H2.erase (slotV ⟨skip, hlt⟩)).Nonempty := card_pos.mp (by
          by_cases hm : slotV ⟨skip, hlt⟩ ∈ H2
          · rw [card_erase_of_mem hm]; change 2 ≤ H2.card at hH2_ge2; omega
          · rw [erase_eq_of_notMem hm]; change 2 ≤ H2.card at hH2_ge2; omega)
        obtain ⟨v, hv⟩ := hne
        exact ⟨v, (mem_erase.mp hv).2, fun sk hsk => by
          have : sk = ⟨skip, hlt⟩ := Fin.ext hsk
          rw [this]; exact (mem_erase.mp hv).1⟩
      · obtain ⟨v, hv⟩ := card_pos.mp (by change 2 ≤ H2.card at hH2_ge2; omega : 0 < H2.card)
        exact ⟨v, hv, fun sk hsk => by have := sk.2; omega⟩
    obtain ⟨v_s, hv_sH2, hv_s_ne⟩ := hex_vs
    obtain ⟨vs, rfl⟩ := (hslot_mem v_s).mp (mem_filter.mp hv_sH2).1
    have hvs_skip : vs.1 ≠ skip := fun h => hv_s_ne vs h rfl
    have hne4 : (H2.erase (slotV vs)).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem hv_sH2]; change 2 ≤ H2.card at hH2_ge2; omega)
    obtain ⟨v4, hv4⟩ := hne4
    have hv4_ne : v4 ≠ slotV vs := (mem_erase.mp hv4).1
    have hv4H2 : v4 ∈ H2 := (mem_erase.mp hv4).2
    have hne3 : ((H12.erase (slotV vs)).erase v4).Nonempty := card_pos.mp (by
      have h1 : 2 ≤ (H12.erase (slotV vs)).card := by
        by_cases hm : slotV vs ∈ H12
        · rw [card_erase_of_mem hm]; change 3 ≤ H12.card at hH12_ge3; omega
        · rw [erase_eq_of_notMem hm]; change 3 ≤ H12.card at hH12_ge3; omega
      by_cases hm2 : v4 ∈ H12.erase (slotV vs)
      · rw [card_erase_of_mem hm2]; omega
      · rw [erase_eq_of_notMem hm2]; omega)
    obtain ⟨v3, hv3⟩ := hne3
    have hv3_ne4 : v3 ≠ v4 := (mem_erase.mp hv3).1
    have hv3_nes : v3 ≠ slotV vs := (mem_erase.mp (mem_erase.mp hv3).2).1
    have hv3H12 : v3 ∈ H12 := (mem_erase.mp (mem_erase.mp hv3).2).2
    refine ⟨vs, hvs_skip, stair_A6_R1 L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3
      (slotV vs) v4 v3 (mem_filter.mp hv_sH2).1 (mem_filter.mp hv4H2).1 (mem_filter.mp hv3H12).1
      hv4_ne.symm hv3_nes.symm hv3_ne4.symm
      (mem_filter.mp hv_sH2).2 (mem_filter.mp hv4H2).2 (mem_filter.mp hv3H12).2⟩
  dsimp only at hr1
  set raw := tR1.get tid
  by_cases hmod : raw % 2 = 0
  · have hb : Nat.beq (raw % 2) 0 = true := (nat_beq_eq_true _ _).mpr hmod
    simp only [hb, ↓reduceIte] at hr1
    obtain ⟨vs, hvs_skip, hst⟩ := hpick_vs ((raw / 2) % 6)
    obtain ⟨code, hcode⟩ := chkR1Entry_spec _ _ _ _ _ _ d0 baseR1 bon0 (raw / 2) hr1 vs hvs_skip
    exact close_of_chkR1One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj u hu_bit d0 hd0_pos hd_eq vs hst bon0 (fun _ _ _ => Nat.zero_le _) code hcode
  · have hb : Nat.beq (raw % 2) 0 = false := (nat_beq_eq_false _ _).mpr hmod
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr1
    have hbitF : ∀ (i c : Fin 6), slotV i ∉ S (σ c).castSucc → bitAt (u i) c.1 = false := by
      intro i c hnot; cases hx : bitAt (u i) c.1; rfl; exact absurd ((hu_bit i c).mp hx) hnot
    obtain ⟨c2, hc2_not, hc2_1⟩ := hit_exists_ge1 S σ (slotV 2) (N3 (slotV 2)) (hhit2 (slotV 2) ((hslot_mem _).mpr ⟨2, rfl⟩))
    obtain ⟨c3', hc3_not, hc3_1⟩ := hit_exists_ge1 S σ (slotV 3) (N3 (slotV 3)) (hhit2 (slotV 3) ((hslot_mem _).mpr ⟨3, rfl⟩))
    have hr2 := allLt_spec 6 _ hr1 c2.1 c2.2
    unfold skipIf at hr2; rw [hbitF 2 c2 hc2_not] at hr2; simp only [Bool.false_eq_true, ↓reduceIte] at hr2
    have hr3 := allLt_spec 6 _ hr2 c3'.1 c3'.2
    unfold skipIf at hr3; rw [hbitF 3 c3' hc3_not] at hr3; simp only [Bool.false_eq_true, ↓reduceIte] at hr3
    obtain ⟨vs, hvs_skip, hst⟩ := hpick_vs ((tFB.get (tid * 36 + c2.1 * 6 + c3'.1)) % 6)
    obtain ⟨code, hcode⟩ := chkR1Entry_spec _ _ _ _ _ _ d0 baseR1 (bon23 c2.1 c3'.1) _ hr3 vs hvs_skip
    have hbon23 : ∀ i c : Fin 6, slotV i ∉ S (σ c).castSucc →
        bon23 c2.1 c3'.1 i.1 c.1 ≤ (N3 (slotV i) ∩ S (σ c).castSucc).card := by
      intro i c _; unfold bon23
      by_cases hi2 : i = 2
      · subst hi2
        have b3 : Nat.beq (2 : Fin 6).1 3 = false := rfl
        simp only [Nat.beq_refl, Bool.true_and, b3, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hc : c = c2
        · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hc2_1
        · have b : Nat.beq c.1 c2.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
          simp [b]
      · by_cases hi3 : i = 3
        · subst hi3
          have b2 : Nat.beq (3 : Fin 6).1 2 = false := rfl
          simp only [b2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.beq_refl, Bool.true_and]
          by_cases hc : c = c3'
          · subst hc; simp only [Nat.beq_refl, ↓reduceIte]; exact hc3_1
          · have b : Nat.beq c.1 c3'.1 = false := (nat_beq_eq_false _ _).mpr (fun h => hc (Fin.ext h))
            simp [b]
        · have b2 : Nat.beq i.1 2 = false := (nat_beq_eq_false _ _).mpr (fun h => hi2 (Fin.ext h))
          have b3 : Nat.beq i.1 3 = false := (nat_beq_eq_false _ _).mpr (fun h => hi3 (Fin.ext h))
          simp [b2, b3]
    exact close_of_chkR1One L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj u hu_bit d0 hd0_pos hd_eq vs hst (bon23 c2.1 c3'.1) hbon23 code hcode

private lemma chkA1At_spec (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (k0 : ℕ)
    (h : chkA1At f k0 = true)
    (k1 k2 k3 k4 k5 : ℕ) (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 15)
    (hcw : cwValidH4 (cw2Of k0 + cw2Of k1 + cw2Of k2 + cw2Of k3 + cw2Of k4 + cw2Of k5) 6 = true) :
    f k0 k1 k2 k3 k4 k5 = true := by
  unfold chkA1At at h
  have h1 := allLt_spec (15 - k0) _ h (k1 - k0) (by omega)
  have e1 : k0 + (k1 - k0) = k1 := by omega
  dsimp only at h1; rw [e1] at h1
  have h2 := allLt_spec (15 - k1) _ h1 (k2 - k1) (by omega)
  have e2 : k1 + (k2 - k1) = k2 := by omega
  rw [e2] at h2
  have h3 := allLt_spec (15 - k2) _ h2 (k3 - k2) (by omega)
  have e3 : k2 + (k3 - k2) = k3 := by omega
  rw [e3] at h3
  have h4 := allLt_spec (15 - k3) _ h3 (k4 - k3) (by omega)
  have e4 : k3 + (k4 - k3) = k4 := by omega
  rw [e4] at h4
  have h5' := allLt_spec (15 - k4) _ h4 (k5 - k4) (by omega)
  have e5 : k4 + (k5 - k4) = k5 := by omega
  rw [e5] at h5'
  unfold skipIf at h5'
  rw [hcw] at h5'
  simpa using h5'

private lemma a1_k0_lt10 (k0 k1 k2 k3 k4 k5 : ℕ) (h01 : k0 ≤ k1) (h12 : k1 ≤ k2) (h23 : k2 ≤ k3) (h34 : k3 ≤ k4) (h45 : k4 ≤ k5) (h5 : k5 < 15)
    (hcw : cwValidH4 (cw2Of k0 + cw2Of k1 + cw2Of k2 + cw2Of k3 + cw2Of k4 + cw2Of k5) 6 = true) :
    k0 < 10 := by
  by_contra hge; push Not at hge
  have h0 := allLt_spec 5 _ a1_empty_ge10_ok (k0 - 10) (by omega)
  have e0 : k0 - 10 + 10 = k0 := by omega
  dsimp only at h0; rw [e0] at h0
  have h1 := allLt_spec (15 - k0) _ h0 (k1 - k0) (by omega)
  have e1 : k0 + (k1 - k0) = k1 := by omega
  rw [e1] at h1
  have h2 := allLt_spec (15 - k1) _ h1 (k2 - k1) (by omega)
  have e2 : k1 + (k2 - k1) = k2 := by omega
  rw [e2] at h2
  have h3 := allLt_spec (15 - k2) _ h2 (k3 - k2) (by omega)
  have e3 : k2 + (k3 - k2) = k3 := by omega
  rw [e3] at h3
  have h4 := allLt_spec (15 - k3) _ h3 (k4 - k3) (by omega)
  have e4 : k3 + (k4 - k3) = k4 := by omega
  rw [e4] at h4
  have h5' := allLt_spec (15 - k4) _ h4 (k5 - k4) (by omega)
  have e5 : k4 + (k5 - k4) = k5 := by omega
  rw [e5] at h5'
  rw [hcw] at h5'; exact Bool.noConfusion h5'

private theorem h2_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro L L3 d3 P N3 hsize hlin hcov hb3 hMcore hL3card hmax4 hle4 hn0 hcore
  obtain ⟨c3, S, hc3, hS, hScard, hP6, hmeet, hdisj, hd3_all, hepp, hsumH, hH_le2, hexH2, hhit2⟩ := hcore

  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm (fun c : Fin 6 => (P ∩ S c.castSucc).card)
  let uOf : Fin 13 → ℕ := fun v => ∑ j : Fin 6, if v ∈ S (σ j).castSucc then pow2 j.1 else 0
  have huOf_bit : ∀ (v : Fin 13) (c : Fin 6), bitAt (uOf v) c.1 = true ↔ v ∈ S (σ c).castSucc := by
    intro v c
    let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
    have heq : uOf v = ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
      refine sum_congr rfl fun j _ => ?_; simp [f]
    rw [heq, bitAt_sum_pow2]; simp [f]
  have huOf_lt : ∀ v : Fin 13, uOf v < 64 := by
    intro v
    let f : Fin 6 → Bool := fun j => decide (v ∈ S (σ j).castSucc)
    have heq : uOf v = ∑ j : Fin 6, if f j then pow2 j.1 else 0 := by
      refine sum_congr rfl fun j _ => ?_; simp [f]
    rw [heq]; exact sum_pow2_lt64 f
  have hpop_uOf : ∀ v ∈ P, pop6 (uOf v) = d3 v := fun v hv =>
    pop6_uOf_eq_d3 L c3 S hc3 hS σ v (fun h => disjoint_left.mp hdisj h hv)
  let e6 := P.equivFinOfCardEq hP6
  obtain ⟨τ, hτ_mono⟩ := exists_monotone_perm (fun i : Fin 6 => uOf (e6.symm i).1)
  let slotV : Fin 6 → Fin 13 := fun i => (e6.symm (τ i)).1
  have hslot_inj : Function.Injective slotV := fun i j hij => τ.injective (e6.symm.injective (Subtype.ext hij))
  have hslot_mem : ∀ v, v ∈ P ↔ ∃ i : Fin 6, slotV i = v := by
    intro v; constructor
    · intro hv; exact ⟨τ.symm (e6 ⟨v, hv⟩), by simp [slotV]⟩
    · rintro ⟨i, rfl⟩; exact (e6.symm (τ i)).2
  have hd_eq : ∀ i : Fin 6, d3 (slotV i) = if i.1 = 0 then 2 else 2 := fun i => by
    simp only [ite_self]; exact hd3_all _ ((hslot_mem _).mpr ⟨i, rfl⟩)
  let u : Fin 6 → ℕ := fun i => uOf (slotV i)
  have hu_bit : ∀ i c : Fin 6, bitAt (u i) c.1 = true ↔ slotV i ∈ S (σ c).castSucc := fun i c => huOf_bit (slotV i) c
  have hki_ex : ∀ i : Fin 6, ∃ k < 15, u2Of k = u i := fun i =>
    u2_of_pair (u i) (huOf_lt _) (by
      rw [hpop_uOf _ ((hslot_mem _).mpr ⟨i, rfl⟩), hd3_all _ ((hslot_mem _).mpr ⟨i, rfl⟩)])
  let k : Fin 6 → ℕ := fun i => (hki_ex i).choose
  have hki_lt : ∀ i : Fin 6, k i < 15 := fun i => (hki_ex i).choose_spec.1
  have hui_eq : ∀ i : Fin 6, u i = u2Of (k i) := fun i => (hki_ex i).choose_spec.2.symm
  have hk_mono : ∀ i j : Fin 6, i ≤ j → k i ≤ k j := fun i j hij =>
    u2Of_mono (hki_lt i) (hki_lt j) (by rw [← hui_eq i, ← hui_eq j]; exact hτ_mono i j hij)
  have hcw_eq : cw2Of (k 0) + cw2Of (k 1) + cw2Of (k 2) + cw2Of (k 3) + cw2Of (k 4) + cw2Of (k 5) =
      (P ∩ S (σ 0).castSucc).card + 16 * (P ∩ S (σ 1).castSucc).card + 256 * (P ∩ S (σ 2).castSucc).card +
      4096 * (P ∩ S (σ 3).castSucc).card + 65536 * (P ∩ S (σ 4).castSucc).card + 1048576 * (P ∩ S (σ 5).castSucc).card := by
    have hsum_c : ∀ c : Fin 6, (∑ i : Fin 6, if bitAt (u i) c.1 = true then 1 else 0) = (P ∩ S (σ c).castSucc).card := by
      intro c
      have hflt : (univ.filter fun i : Fin 6 => bitAt (u i) c.1 = true).card = (P ∩ S (σ c).castSucc).card := by
        refine card_bij (fun i _ => slotV i) ?_ ?_ ?_
        · intro i hi; exact mem_inter.mpr ⟨(hslot_mem _).mpr ⟨i, rfl⟩, (hu_bit i c).mp (mem_filter.mp hi).2⟩
        · intro i1 _ i2 _ h; exact hslot_inj h
        · intro v hv
          obtain ⟨i, rfl⟩ := (hslot_mem v).mp (mem_inter.mp hv).1
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hu_bit i c).mpr (mem_inter.mp hv).2⟩, rfl⟩
      rw [← hflt, card_filter]
    rw [cw2Of_eq_sum _ (hki_lt 0), cw2Of_eq_sum _ (hki_lt 1), cw2Of_eq_sum _ (hki_lt 2),
        cw2Of_eq_sum _ (hki_lt 3), cw2Of_eq_sum _ (hki_lt 4), cw2Of_eq_sum _ (hki_lt 5),
        ← hui_eq 0, ← hui_eq 1, ← hui_eq 2, ← hui_eq 3, ← hui_eq 4, ← hui_eq 5]
    have hrearr : ∑ c : Fin 6, (∑ i : Fin 6, if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 =
        ∑ i : Fin 6, ∑ c : Fin 6, (if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 := by
      simp_rw [sum_mul]; exact sum_comm
    have hL : (∑ c : Fin 6, (if bitAt (u 0) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 1) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 2) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 3) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 4) c.1 = true then 1 else 0) * 16 ^ c.1) +
        (∑ c : Fin 6, (if bitAt (u 5) c.1 = true then 1 else 0) * 16 ^ c.1) =
        ∑ i : Fin 6, ∑ c : Fin 6, (if bitAt (u i) c.1 = true then 1 else 0) * 16 ^ c.1 := by
      simp only [Fin.sum_univ_six]
    rw [hL, ← hrearr]
    simp_rw [hsum_c]
    simp [Fin.sum_univ_six]; ring
  have hcw_valid : cwValidH4 (cw2Of (k 0) + cw2Of (k 1) + cw2Of (k 2) + cw2Of (k 3) + cw2Of (k 4) + cw2Of (k 5)) 6 = true := by
    rw [hcw_eq]
    have hepp_reidx : (∑ c : Fin 6, eppLb (P ∩ S (σ c).castSucc).card) ≤ 6 := by
      have h1 : ∑ c : Fin 6, eppLb (P ∩ S (σ c).castSucc).card = ∑ c : Fin 6, eppLb (P ∩ S c.castSucc).card :=
        Equiv.sum_comp σ (fun c : Fin 6 => eppLb (P ∩ S c.castSucc).card)
      rw [h1]
      have h2 : ∑ c : Fin 6, eppLb (P ∩ S c.castSucc).card =
          ∑ c : Fin 6, (let m := (P ∩ S c.castSucc).card; if m ≤ 2 then 0 else if m = 3 then 1 else if m = 4 then 2 else 4) :=
        sum_congr rfl fun c _ => eppLb_eq_if _
      rw [h2]; exact hepp
    simp only [Fin.sum_univ_six] at hepp_reidx
    exact cwValidH4_pack _ _ _ _ _ _ 6
      (hσ_mono 0 1 (by decide)) (hσ_mono 1 2 (by decide)) (hσ_mono 2 3 (by decide))
      (hσ_mono 3 4 (by decide)) (hσ_mono 4 5 (by decide))
      (card_inter_le_five P S hScard hmeet hdisj (σ 5)) hepp_reidx

  have hk0_lt10 : k 0 < 10 := a1_k0_lt10 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)
    (hk_mono 0 1 (by decide)) (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide))
    (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
  have hr1_all : chkA1R1Tuple (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = true := by
    have hk01 := hk_mono 0 1 (by decide)
    have hk0f : k 0 = 0 ∨ k 0 = 1 ∨ k 0 = 2 ∨ k 0 = 3 ∨ k 0 = 4 ∨ k 0 = 5 ∨ k 0 = 6 ∨ k 0 = 7 ∨ k 0 = 8 ∨ k 0 = 9 := by omega
    rcases hk0f with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hcw_valid hk01 ⊢
    · exact chkA1At_spec _ 0 a1_r1_0_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 1 a1_r1_1_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 2 a1_r1_2_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 3 a1_r1_3_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 4 a1_r1_4_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 5 a1_r1_5_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 6 a1_r1_6_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 7 a1_r1_7_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 8 a1_r1_8_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 9 a1_r1_9_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
  have hr2_all : chkA1R2aTuple (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) = true := by
    have hk01 := hk_mono 0 1 (by decide)
    have hk0f : k 0 = 0 ∨ k 0 = 1 ∨ k 0 = 2 ∨ k 0 = 3 ∨ k 0 = 4 ∨ k 0 = 5 ∨ k 0 = 6 ∨ k 0 = 7 ∨ k 0 = 8 ∨ k 0 = 9 := by omega
    rcases hk0f with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hcw_valid hk01 ⊢
    · exact chkA1At_spec _ 0 a1_r2a_0_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 1 a1_r2a_1_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 2 a1_r2a_2_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 3 a1_r2a_3_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 4 a1_r2a_4_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 5 a1_r2a_5_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 6 a1_r2a_6_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 7 a1_r2a_7_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 8 a1_r2a_8_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
    · exact chkA1At_spec _ 9 a1_r2a_9_ok _ _ _ _ _ hk01 (hk_mono 1 2 (by decide)) (hk_mono 2 3 (by decide)) (hk_mono 3 4 (by decide)) (hk_mono 4 5 (by decide)) (hki_lt 5) hcw_valid
  let H2 := P.filter fun v => (N3 v ∩ S 6).card = 2
  let H12 := P.filter fun v => 1 ≤ (N3 v ∩ S 6).card
  by_cases hR1 : 2 ≤ H2.card ∧ 3 ≤ H12.card
  · unfold chkA1R1Tuple at hr1_all; dsimp only at hr1_all
    rw [← hui_eq 0, ← hui_eq 1, ← hui_eq 2, ← hui_eq 3, ← hui_eq 4, ← hui_eq 5] at hr1_all
    exact close_of_chkR1Tuple L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
      hdisj hhit2 u hu_bit 2 3280500000 _ (by omega) T_R1 T_R1_FB hd_eq hR1.1 hR1.2 hr1_all
  · have hH2_pos : 1 ≤ H2.card := by
      obtain ⟨v, hvP, hv2⟩ := hexH2
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvP, hv2⟩⟩
    have hH2_le2 : H2.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hsub : H2 ⊆ H12 := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
      have h3 := card_le_card hsub
      exact hR1 ⟨by omega, by omega⟩
    unfold chkA1R2aTuple at hr2_all; dsimp only at hr2_all
    rw [← hui_eq 0, ← hui_eq 1, ← hui_eq 2, ← hui_eq 3, ← hui_eq 4, ← hui_eq 5] at hr2_all
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false] at hr2_all
    rcases hr2_all with ⟨⟨⟨⟨⟨hne01, hne02⟩, hne12⟩, hslot0⟩, hslot1⟩, hslot2⟩
    set tid := ((((k 0 * 15 + k 1) * 15 + k 2) * 15 + k 3) * 15 + k 4) * 15 + k 5
    set h0 := T_R2_HDR.get tid % 648
    set h1 := (T_R2_HDR.get tid / 648) % 648
    set h2 := T_R2_HDR.get tid / 648 / 648
    have hS6c : (S 6).card = 3 := by rw [hScard]; simp
    have hPd3 : ∀ v ∈ P, d3 v ≤ 2 := fun v hv => (mem_filter.mp hv).2
    have hstair_of_notH2 : ∀ (w : Fin 6), slotV w ∉ H2 →
        ∀ (vs : Fin 6), vs ≠ w → ∀ m : ℕ, ((P.erase (slotV w)).filter fun v =>
          (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (S 6)).card -
            (7 - 2 * d3 v - (if v = slotV vs then 1 else 0) - 1) ≤ m).card ≤ m := by
      intro w hw_not vs hne
      have hwP : slotV w ∈ P := (hslot_mem _).mpr ⟨w, rfl⟩
      have hvsA : slotV vs ∈ P.erase (slotV w) := mem_erase.mpr ⟨fun h => hne (hslot_inj h), (hslot_mem _).mpr ⟨vs, rfl⟩⟩
      have hw_le1 : (N3 (slotV w) ∩ S 6).card ≤ 1 := by
        have hle2 := hH_le2 _ hwP
        have hne2 : (N3 (slotV w) ∩ S 6).card ≠ 2 := fun h2 => hw_not (mem_filter.mpr ⟨hwP, h2⟩)
        omega
      by_cases hH2_eq1 : H2.card = 1
      · obtain ⟨u2, hu2H2⟩ := card_pos.mp (by omega : 0 < H2.card)
        have hu2P : u2 ∈ P := (mem_filter.mp hu2H2).1
        have hu2_eq2 : (N3 u2 ∩ S 6).card = 2 := (mem_filter.mp hu2H2).2
        have hu2_ne_w : u2 ≠ slotV w := fun h => hw_not (h ▸ hu2H2)
        have hu2A : u2 ∈ P.erase (slotV w) := mem_erase.mpr ⟨hu2_ne_w, hu2P⟩
        by_cases hvs_u2 : slotV vs = u2
        · have hsum_rem : 1 ≤ ∑ v ∈ (P.erase (slotV w)).erase u2, (N3 v ∩ S 6).card := by
            have h1 := sum_erase_add P (fun v => (N3 v ∩ S 6).card) hwP
            have h2 := sum_erase_add (P.erase (slotV w)) (fun v => (N3 v ∩ S 6).card) hu2A
            omega
          have hex : ∃ u ∈ (P.erase (slotV w)).erase u2, 1 ≤ (N3 u ∩ S 6).card := by
            by_contra hno; push Not at hno
            have h0 : ∑ v ∈ (P.erase (slotV w)).erase u2, (N3 v ∩ S 6).card = 0 :=
              sum_eq_zero fun v hv => by have := hno v hv; omega
            omega
          obtain ⟨u, huA, hu1⟩ := hex
          exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u
            hwP hvsA (mem_erase.mp huA).2 (by rw [hvs_u2]; exact (mem_erase.mp huA).1.symm)
            (Or.inr ⟨by rw [hvs_u2, hu2_eq2]; omega, hu1⟩)
        · exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u2
            hwP hvsA hu2A hvs_u2 (Or.inl (le_of_eq hu2_eq2.symm))
      · have hH2_eq2 : H2.card = 2 := by omega
        have hH2_sub : H2 ⊆ P.erase (slotV w) := fun v hv => mem_erase.mpr ⟨fun h => hw_not (h ▸ hv), (mem_filter.mp hv).1⟩
        have hrem : (H2.erase (slotV vs)).Nonempty := card_pos.mp (by
          by_cases hm : slotV vs ∈ H2
          · rw [card_erase_of_mem hm, hH2_eq2]; omega
          · rw [erase_eq_of_notMem hm, hH2_eq2]; omega)
        obtain ⟨u2, hu2⟩ := hrem
        have hu2H2 : u2 ∈ H2 := (mem_erase.mp hu2).2
        exact stair_A6_erase L hlin hcov hb3 (S 6) hS6c P hP6 hdisj hPd3 (slotV w) (slotV vs) u2
          hwP hvsA (hH2_sub hu2H2) (mem_erase.mp hu2).1.symm (Or.inl (by rw [(mem_filter.mp hu2H2).2]))
    have hlt0 : h0 % 6 < 6 := by
      unfold chkR2Slot1 at hslot0; dsimp only at hslot0; simp only [Bool.and_eq_true, nat_blt_eq_true] at hslot0; exact hslot0.1.2
    have hlt1 : h1 % 6 < 6 := by
      unfold chkR2Slot1 at hslot1; dsimp only at hslot1; simp only [Bool.and_eq_true, nat_blt_eq_true] at hslot1; exact hslot1.1.2
    have hlt2 : h2 % 6 < 6 := by
      unfold chkR2Slot1 at hslot2; dsimp only at hslot2; simp only [Bool.and_eq_true, nat_blt_eq_true] at hslot2; exact hslot2.1.2
    let w0 : Fin 6 := ⟨h0 % 6, hlt0⟩
    let w1 : Fin 6 := ⟨h1 % 6, hlt1⟩
    let w2 : Fin 6 := ⟨h2 % 6, hlt2⟩
    by_cases hw0 : slotV w0 ∉ H2
    · exact close_of_chkR2Slot1 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
        hdisj hhit2 u k hu_bit 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h0 (by omega) (Or.inl rfl) (tS1Of (k 0)) T_R2_S2 T_R2_S3 hd_eq
        (fun i _ => ⟨hki_lt i, hui_eq i⟩) hslot0 (fun w hw => by
          have : w = w0 := Fin.ext hw; rw [this]; exact hstair_of_notH2 w0 hw0)
    · by_cases hw1 : slotV w1 ∉ H2
      · exact close_of_chkR2Slot1 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj hhit2 u k hu_bit 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h1 (by omega) (Or.inl rfl) (tS1Of (k 0)) T_R2_S2 T_R2_S3 hd_eq
          (fun i _ => ⟨hki_lt i, hui_eq i⟩) hslot1 (fun w hw => by
            have : w = w1 := Fin.ext hw; rw [this]; exact hstair_of_notH2 w1 hw1)
      · have hw2 : slotV w2 ∉ H2 := by
          intro h2m
          push Not at hw0 hw1
          have hsub : ({slotV w0, slotV w1, slotV w2} : Finset (Fin 13)) ⊆ H2 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact hw0; exact hw1; exact h2m
          have s01 : slotV w0 ≠ slotV w1 := fun h => hne01 (congrArg Fin.val (hslot_inj h))
          have s02 : slotV w0 ≠ slotV w2 := fun h => hne02 (congrArg Fin.val (hslot_inj h))
          have s12 : slotV w1 ≠ slotV w2 := fun h => hne12 (congrArg Fin.val (hslot_inj h))
          have h3 := card_le_card hsub
          rw [card_insert_of_notMem, card_pair s12] at h3
          · omega
          · simp [s01, s02]
        exact close_of_chkR2Slot1 L hsize hlin hcov hb3 hMcore c3 S hc3 hS hScard σ slotV hslot_inj hslot_mem
          hdisj hhit2 u k hu_bit 2 0 26244000000 12449449430074295092224000000000000000000000000000000 tid h2 (by omega) (Or.inl rfl) (tS1Of (k 0)) T_R2_S2 T_R2_S3 hd_eq
          (fun i _ => ⟨hki_lt i, hui_eq i⟩) hslot2 (fun w hw => by
            have : w = w2 := Fin.ext hw; rw [this]; exact hstair_of_notH2 w2 hw2)

end E19H4R1H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  exact E19H4R1H2.h2_solution
