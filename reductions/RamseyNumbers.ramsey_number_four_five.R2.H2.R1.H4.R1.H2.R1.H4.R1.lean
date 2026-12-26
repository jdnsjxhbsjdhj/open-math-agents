import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1

/-! Split `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H4` into 2 cube groups (136 cubes). -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def wAdjB7 (w i j : Nat) : Bool :=
  if i == j then false else let a := min i j; let b := max i j; w.testBit (b * (b - 1) / 2 + a)

private def xEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && wAdjB7 w a b then some (a, b) else none

private def xNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && !wAdjB7 w a b then some (a, b) else none

private def xInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    if a < b && !wAdjB7 w a b then (List.range 7).filterMap fun c =>
      if b < c && !wAdjB7 w a c && !wAdjB7 w b c then some (a, b, c) else none
    else []

private def yEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(1,7),(2,3),(2,5),(3,6),(4,5),(4,6),(5,7),(6,7)]
private def yNonEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(4,7),(5,6)]
private def yInd3 : List (Nat × Nat × Nat) :=
  [(0,2,6),(0,2,7),(0,3,5),(0,3,7),(0,5,6),(1,2,4),(1,2,6),(1,3,4),(1,3,5),(1,5,6),(2,4,7),(3,4,7)]
private def rPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def rTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
private def pPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def pTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

private def bMask : Nat → Nat
  | 0 => 22
  | 1 => 42
  | 2 => 137
  | _ => 69

private def aMask (a0 a1 a2 a3 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private def vXY (x y : Nat) : Nat := x * 8 + y
private def vXR (x r : Nat) : Nat := 56 + x * 4 + r
private def vYR (y r : Nat) : Nat := 84 + y * 4 + r
private def vRR (r1 r2 : Nat) : Nat := 116 + r2 * (r2 - 1) / 2 + r1
private def vRP (r k : Nat) : Nat := 122 + r * 4 + k

private def mkMask : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| mkMask vs

private def mkPos (vs : List Nat) : Nat × Nat := (mkMask vs, 0)
private def mkNeg (vs : List Nat) : Nat × Nat := (0, mkMask vs)

private def lexGeR (r base : Nat) : List (Nat × Nat) :=
  let us := (List.range 7).map (fun x => vXR x r) ++ (List.range 8).map (fun y => vYR y r) ++ (List.range 4).map (fun k => vRP r k)
  let vs := (List.range 7).map (fun x => vXR x (r + 1)) ++ (List.range 8).map (fun y => vYR y (r + 1)) ++ (List.range 4).map (fun k => vRP (r + 1) k)
  (List.range 19).flatMap fun i =>
    let u := us[i]!
    let v := vs[i]!
    let eq := base + i
    if i == 0 then
      [(bit u, bit v), (bit eq, bit u ||| bit v), (bit u ||| bit v ||| bit eq, 0)]
    else
      let eqp := base + (i - 1)
      let c1 := [(bit u, bit eqp ||| bit v)]
      if i + 1 < 19 then
        c1 ++ [(bit eq, bit eqp ||| bit u ||| bit v), (bit u ||| bit v ||| bit eq, bit eqp)]
      else c1

private def clausesOf (w a0 a1 a2 a3 : Nat) : List (Nat × Nat) :=
  let xe := xEdges w
  let xne := xNonEdges w
  let xi3 := xInd3 w
  let xIn := fun x k => (aMask a0 a1 a2 a3 k).testBit x
  let yIn := fun y k => (bMask k).testBit y
  let c1 := (List.range 4).map fun r => mkPos [vRP r 0, vRP r 1, vRP r 2, vRP r 3]
  let k4_1 := xe.flatMap fun (x1, x2) => yEdges.map fun (y1, y2) =>
    mkNeg [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]
  let k4_2 := xe.flatMap fun (x1, x2) => (List.range 8).flatMap fun y => (List.range 4).map fun r =>
    mkNeg [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r]
  let k4_3 := (List.range 7).flatMap fun x => yEdges.flatMap fun (y1, y2) => (List.range 4).map fun r =>
    mkNeg [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r]
  let k4_4 := xe.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkNeg [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let k4_5 := yEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkNeg [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let k4_6 := (List.range 7).flatMap fun x => (List.range 8).flatMap fun y => rPairs.map fun (r1, r2) =>
    mkNeg [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2]
  let k4_7 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkNeg [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_8 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkNeg [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_9 := [mkNeg (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cx_1 := yInd3.flatMap fun (y1, y2, y3) => (List.range 4).map fun r =>
    mkPos [vYR y1 r, vYR y2 r, vYR y3 r]
  let cx_2 := yNonEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkPos [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let cx_3 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkPos [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let cx_4 := [mkPos (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cy_1 := xi3.flatMap fun (x1, x2, x3) => (List.range 4).map fun r =>
    mkPos [vXR x1 r, vXR x2 r, vXR x3 r]
  let cy_2 := xne.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkPos [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let cy_3 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkPos [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let hn := (List.range 4).flatMap fun k =>
    let xsk := (List.range 7).filter (fun x => xIn x k)
    let ysk := (List.range 8).filter (fun y => yIn y k)
    (xsk.flatMap fun x => ysk.flatMap fun y => (List.range 4).map fun r =>
      mkNeg [vXY x y, vXR x r, vYR y r, vRP r k]) ++
    (xsk.flatMap fun x => rPairs.map fun (r1, r2) =>
      mkNeg [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (ysk.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkNeg [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkNeg [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k, vRP r2 k, vRP r3 k])
  let hc2 := pTris.flatMap fun (k1, k2, k3) =>
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 || xIn x k3 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 || yIn y k3 then none else some (mkPos [vXY x y])) ++
        ((List.range 4).map fun r => mkPos [vXR x r, vRP r k1, vRP r k2, vRP r k3])) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 || yIn y k3 then []
      else (List.range 4).map fun r => mkPos [vYR y r, vRP r k1, vRP r k2, vRP r k3]) ++
    (rPairs.map fun (r1, r2) =>
      mkPos [vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r1 k3, vRP r2 k1, vRP r2 k2, vRP r2 k3])
  let hc3 := pPairs.flatMap fun (k1, k2) =>
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k1 || xIn x1 k2 || xIn x2 k1 || xIn x2 k2 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 then none else some (mkPos [vXY x1 y, vXY x2 y])) ++
        ((List.range 4).map fun r => mkPos [vXR x1 r, vXR x2 r, vRP r k1, vRP r k2])) ++
    (yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k1 || yIn y1 k2 || yIn y2 k1 || yIn y2 k2 then []
      else
        ((List.range 7).filterMap fun x =>
          if xIn x k1 || xIn x k2 then none else some (mkPos [vXY x y1, vXY x y2])) ++
        ((List.range 4).map fun r => mkPos [vYR y1 r, vYR y2 r, vRP r k1, vRP r k2])) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else (List.range 8).flatMap fun y =>
        if yIn y k1 || yIn y k2 then []
        else (List.range 4).map fun r => mkPos [vXY x y, vXR x r, vYR y r, vRP r k1, vRP r k2]) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkPos [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2, vRP r3 k1, vRP r3 k2])
  let hc4 := (List.range 4).flatMap fun k =>
    let xsOut := (List.range 7).filter (fun x => !xIn x k)
    let ysOut := (List.range 8).filter (fun y => !yIn y k)
    (xi3.flatMap fun (x1, x2, x3) =>
      if xIn x1 k || xIn x2 k || xIn x3 k then []
      else ysOut.map fun y => mkPos [vXY x1 y, vXY x2 y, vXY x3 y]) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else yNonEdges.flatMap fun (y1, y2) =>
        if yIn y1 k || yIn y2 k then []
        else [mkPos [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]]) ++
    (xsOut.flatMap fun x => yInd3.filterMap fun (y1, y2, y3) =>
      if yIn y1 k || yIn y2 k || yIn y3 k then none
      else some (mkPos [vXY x y1, vXY x y2, vXY x y3])) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else ysOut.flatMap fun y => (List.range 4).map fun r =>
        mkPos [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r, vRP r k]) ++
    (xsOut.flatMap fun x => yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k || yIn y2 k then []
      else (List.range 4).map fun r =>
        mkPos [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r, vRP r k]) ++
    (xsOut.flatMap fun x => ysOut.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkPos [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k])
  let lex := lexGeR 0 138 ++ lexGeR 1 156 ++ lexGeR 2 174
  c1 ++ k4_1 ++ k4_2 ++ k4_3 ++ k4_4 ++ k4_5 ++ k4_6 ++ k4_7 ++ k4_8 ++ k4_9 ++
  cx_1 ++ cx_2 ++ cx_3 ++ cx_4 ++ cy_1 ++ cy_2 ++ cy_3 ++ hn ++ hc2 ++ hc3 ++ hc4 ++ lex

private def unitCl (u : Nat × Bool) : Nat × Nat :=
  if u.2 then (bit u.1, 0) else (0, bit u.1)

private def clausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def bin1 : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) := [
  ((483585,13,26,34,97),[]), ((483585,5,34,81,26),[]), ((483585,25,38,26,97),[(129,false), (126,false)]), ((1714691,14,49,22,73),[(122,false), (127,true), (126,false)]),
  ((944196,11,37,67,28),[(128,true), (122,false), (126,true)]), ((483585,13,81,26,38),[(123,true), (127,true)]), ((1581345,25,37,50,74),[(129,false), (127,false)]), ((1581345,25,26,37,70),[(129,true)]),
  ((1581345,25,38,69,74),[(122,true), (129,false), (128,true)]), ((944196,11,37,20,66),[]), ((483585,18,38,25,97),[(127,true)]), ((1714691,12,49,22,73),[(128,false), (127,false)]),
  ((483585,13,81,37,18),[(128,true)]), ((483585,25,38,26,97),[(129,true), (127,false), (126,true)]), ((483585,13,26,81,38),[(129,false), (128,true), (126,true)]), ((483585,13,24,38,97),[(129,false)]),
  ((1714691,12,49,73,22),[(123,true), (129,true)]), ((1714691,14,49,22,73),[(129,false), (127,false), (126,false)]), ((483585,13,81,26,38),[(129,false), (123,false), (127,true)]), ((483585,25,26,97,38),[(122,false), (129,true)]),
  ((1581345,25,38,69,74),[(122,false), (129,false), (128,true)]), ((944196,11,67,28,37),[(122,false), (129,true)]), ((483585,13,26,97,38),[(126,false), (128,true), (129,true)]), ((1714691,14,22,49,73),[(127,false), (129,true)]),
  ((944196,11,37,66,28),[(126,false)]), ((483585,13,26,81,38),[(129,false), (126,false)]), ((483585,13,26,81,38),[(129,true), (128,true), (126,true)]), ((1581345,25,38,69,74),[(127,false), (128,false)]),
  ((944196,11,37,28,67),[(127,false), (122,true)]), ((944196,11,37,67,28),[(127,true), (124,false), (126,false)]), ((1714691,14,73,22,49),[(126,false), (125,false), (128,true), (127,false)]), ((483585,13,81,26,37),[(126,false)]),
  ((483585,13,26,38,97),[(129,true), (127,false), (123,true)]), ((1714691,12,49,73,22),[(123,false), (129,true)]), ((1581345,5,38,25,74),[(128,false)]), ((483585,5,81,38,26),[(128,false)]),
  ((944196,11,67,37,28),[(123,false), (129,false)]), ((483585,13,26,81,37),[(128,false), (126,true)]), ((944196,11,67,37,20),[(122,false)]), ((1581345,25,37,26,70),[(122,false), (128,true), (123,true)]),
  ((483585,13,81,37,18),[(128,false)]), ((1714691,14,22,49,73),[(123,false), (129,false)]), ((483585,13,26,81,34),[(124,true), (122,true)]), ((483585,13,26,97,38),[(128,false), (129,false)]),
  ((483585,13,25,97,38),[(126,false)]), ((483585,13,81,38,26),[(128,true), (129,false), (127,true)]), ((1581345,25,37,70,50),[(127,false), (126,false)]), ((483585,25,38,26,97),[(125,true), (127,true), (126,true)]),
  ((1581345,25,37,26,70),[(128,false), (123,true)]), ((483585,13,26,97,38),[(122,false), (128,true), (129,false)]), ((483585,13,26,81,34),[(124,false), (122,true)]), ((483585,13,81,37,26),[(127,false), (128,false), (129,false)]),
  ((944196,11,20,37,67),[]), ((746529,21,38,26,73),[(130,false), (125,true), (128,true), (127,false)]), ((746529,5,38,26,73),[(126,true)]), ((1581345,5,38,74,25),[]),
  ((1714691,12,73,49,22),[(128,true)]), ((944196,11,66,28,37),[(122,true)]), ((1581345,25,26,37,70),[(129,false)]), ((1581345,5,25,50,70),[]),
  ((746529,5,26,38,73),[(128,true), (123,true)]), ((483585,13,18,37,81),[(129,false)]), ((483585,13,81,38,26),[(125,false), (124,true), (127,false)]), ((483585,13,24,97,38),[(128,false)]),
  ((1714691,12,49,22,73),[(128,true), (127,false)]), ((1714691,12,22,73,49),[(127,false), (129,true)]), ((1581345,25,38,69,74),[(123,true), (127,true), (128,false)]), ((483585,13,81,37,26),[(126,false), (127,true), (129,true)]),
  ((483585,25,97,26,38),[(127,false), (129,false), (126,true)]), ((483585,13,26,38,81),[(128,true), (124,true), (126,false)]), ((483585,25,26,97,38),[(126,false), (129,false)]), ((1714691,14,73,22,49),[(129,false), (125,true), (128,true), (127,false)]),
  ((944196,11,20,67,37),[(127,true), (129,false)]), ((944196,11,28,67,37),[(123,false), (124,false), (129,true), (127,true)]), ((1581345,25,37,50,70),[(129,true), (123,false)]), ((483585,13,26,34,81),[(129,true)]),
  ((944196,11,37,28,67),[(127,true), (122,true)]), ((1581345,25,37,74,38),[(127,false), (128,false)]), ((746529,21,26,38,73),[(124,false), (128,false), (127,true)]), ((1714691,14,22,73,49),[(127,false), (129,false), (123,true)]),
  ((483585,5,81,38,26),[(128,true)]), ((483585,13,25,97,38),[(129,true), (126,true)]), ((746529,21,38,26,73),[(126,false), (129,true), (127,true)]), ((746529,21,34,26,73),[(126,false)]),
  ((483585,13,81,37,26),[(125,true), (128,true), (129,false)]), ((944196,11,67,20,37),[]), ((483585,13,18,65,38),[]), ((746529,21,26,38,73),[(125,false), (122,false), (127,false)]),
  ((483585,13,81,26,38),[(129,true), (126,true), (127,false)]), ((1714691,14,73,22,49),[(124,true), (128,true), (129,false), (127,true)]), ((483585,13,26,37,81),[(129,false), (128,false)]), ((1714691,14,73,22,49),[(129,false), (128,false), (127,false)])
]
private def bin2 : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) := [
  ((1714691,14,73,22,49),[(128,false), (129,false), (127,true)]), ((483585,25,38,97,26),[(128,true), (126,true)]), ((483585,13,25,38,97),[(126,true), (122,true)]), ((746529,21,26,38,72),[(122,false), (126,false)]),
  ((1581345,5,50,25,74),[(122,true)]), ((746529,5,26,38,73),[(124,true), (123,false)]), ((944196,11,28,67,37),[(123,true), (124,false), (129,true), (127,true)]), ((746529,21,36,26,73),[(129,true)]),
  ((483585,13,26,97,38),[(126,true), (128,true), (129,true)]), ((483585,13,81,37,26),[(125,false), (128,true), (129,false)]), ((483585,13,81,38,26),[(122,false), (129,true), (127,true)]), ((1714691,14,73,22,49),[(126,true), (125,false), (128,true), (127,false)]),
  ((1714691,12,22,73,49),[(128,false), (129,false)]), ((483585,25,38,26,97),[(129,false), (127,false), (126,true)]), ((944196,11,66,28,37),[(122,false)]), ((1581345,5,38,25,74),[(128,true)]),
  ((1714691,12,22,73,49),[(127,true), (129,true)]), ((483585,13,25,38,97),[(126,false), (122,true)]), ((1714691,14,22,73,49),[(126,false), (123,false)]), ((483585,25,26,38,97),[(129,true)]),
  ((483585,13,24,97,38),[(128,true)]), ((1581345,25,37,26,70),[(128,false), (123,false)]), ((746529,21,38,26,73),[(123,false), (125,false), (128,true), (127,false)]), ((483585,13,81,26,38),[(126,false), (127,false)]),
  ((483585,13,81,36,18),[]), ((1581345,5,50,25,70),[(129,false)]), ((944196,11,37,28,66),[(126,true)]), ((483585,13,26,97,34),[(126,false)]),
  ((483585,5,81,26,38),[]), ((746529,21,26,38,72),[(122,true), (126,false)]), ((1714691,12,73,22,49),[(129,true), (127,false)]), ((1714691,12,49,22,73),[(124,true), (127,true)]),
  ((483585,13,18,38,97),[(129,false)]), ((483585,13,81,26,38),[(129,true), (123,false), (127,true)]), ((1581345,5,50,25,74),[(122,false)]), ((1581345,5,50,25,70),[(129,true)]),
  ((746529,5,26,38,73),[(128,false), (123,true)]), ((746529,21,26,38,65),[(127,true)]), ((944196,11,28,67,37),[(126,false), (129,false), (127,true)]), ((944196,11,20,37,66),[(126,false)]),
  ((483585,13,81,26,38),[(129,false), (126,true), (127,false)]), ((483585,25,26,38,97),[(129,false)]), ((483585,25,26,97,38),[(122,true), (129,true)]), ((944196,11,37,28,66),[(126,false)])
]

private theorem bridge_split {L L1 L2 : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool))}
    {cf1 cf2 : ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) → List (Nat × Nat)}
    (hsub : L = L1 ++ L2)
    (heq : ∀ c, cf1 c = cf2 c)
    (h1 : ∀ c ∈ L1, ∀ a : Nat → Bool, (∀ cl ∈ cf2 c, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False)
    (h2 : ∀ c ∈ L2, ∀ a : Nat → Bool, (∀ cl ∈ cf2 c, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False) :
    ∀ c ∈ L, ∀ a : Nat → Bool,
      (∀ cl ∈ cf1 c, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False := by
  intro c hc a hF
  rw [heq c] at hF
  rw [hsub] at hc
  simp only [List.mem_append] at hc
  rcases hc with hb1 | hb2
  · exact h1 c hb1 a hF
  · exact h2 c hb2 a hF

def H1 : Prop :=
  ∀ c ∈ bin1, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfCube c,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
def H2 : Prop :=
  ∀ c ∈ bin2, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfCube c,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1.H4 := fun h1 h2 =>
  bridge_split rfl (fun _ => rfl) h1 h2

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H4_R1
