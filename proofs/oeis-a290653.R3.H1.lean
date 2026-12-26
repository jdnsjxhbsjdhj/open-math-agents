import OMAReductions.R_oeis_a290653_R3
-- Credit: @faddat

namespace StripCert

structure Tile where
  isUp : Bool
  birth : Nat
  die : Nat
deriving DecidableEq, Repr, Inhabited

inductive EqSide where
  | total
  | tile (id : Nat)
deriving DecidableEq, Repr, Inhabited

abbrev EqPair := List Nat × List EqSide

inductive LeafCert where
  | inf (lam : List Int)
  | eq (scale i j : Nat) (lam : List Int)
deriving DecidableEq, Repr, Inhabited

inductive CertNode where
  | leaf (c : LeafCert)
  | branch (cs : List CertNode)
deriving Inhabited

structure State where
  level : Nat
  active : List Nat
  tiles : List Tile
  eqs : List EqPair
deriving Inhabited

def genMasksLoop (rem idx : Nat) (prevSurvD needD : Bool) : List (List Bool) :=
  match rem with
  | 0 => if needD then [] else [[]]
  | rem + 1 =>
    if idx % 2 == 0 then
      let b1 := if !needD then (genMasksLoop rem (idx + 1) false false).map (true :: ·) else []
      let b2 :=
        if prevSurvD then
          if rem > 0 then (genMasksLoop rem (idx + 1) false true).map (false :: ·) else []
        else
          (genMasksLoop rem (idx + 1) false (idx == 0)).map (false :: ·)
      b1 ++ b2
    else
      let b1 := if !needD then (genMasksLoop rem (idx + 1) true false).map (true :: ·) else []
      let b2 := (genMasksLoop rem (idx + 1) false false).map (false :: ·)
      b1 ++ b2

def genMasks (r : Nat) : List (List Bool) :=
  (genMasksLoop r 0 false false).filter (fun m => m.any (· == false))

def findFalseEndFuel (fuel : Nat) (mask : List Bool) (j : Nat) : Nat :=
  match fuel with
  | 0 => j
  | fuel + 1 =>
    if j < mask.length then
      if !mask[j]! then findFalseEndFuel fuel mask (j + 1) else j
    else j

def findFalseEnd (mask : List Bool) (j : Nat) : Nat :=
  findFalseEndFuel (mask.length + 1) mask j

def extractRunsFuel (fuel : Nat) (mask : List Bool) (i : Nat) : List (Nat × Nat) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if i < mask.length then
      if !mask[i]! then
        let j := findFalseEnd mask i
        (i, j) :: extractRunsFuel fuel mask j
      else
        extractRunsFuel fuel mask (i + 1)
    else []

def extractRuns (mask : List Bool) : List (Nat × Nat) :=
  extractRunsFuel (mask.length + 1) mask 0

def setDieList (tiles : List Tile) (active : List Nat) (mask : List Bool) (d : Nat) : List Tile :=
  let dying : List Nat := (List.zip active mask).filterMap (fun p => if !p.2 then some p.1 else none)
  tiles.mapIdx (fun idx t => if idx ∈ dying then { t with die := d } else t)

def minNewOfRun (r : Nat) (run : Nat × Nat) : Nat :=
  let leftU := if run.1 > 0 && (run.1 - 1) % 2 == 0 then 1 else 0
  let rightU := if run.2 < r && run.2 % 2 == 0 then 1 else 0
  1 + leftU + rightU

def remMinNew (r : Nat) (runs : List (Nat × Nat)) : Nat :=
  (runs.map (minNewOfRun r)).sum

def assignRuns (maxN level : Nat) (active : List Nat) (mask : List Bool)
    (runs : List (Nat × Nat)) (curActive : List Nat) (curTiles : List Tile)
    (curEqs : List EqPair) (pos : Nat) : List State :=
  match runs with
  | [] =>
    let tail := ((List.range (active.length - pos)).filterMap fun off =>
      let p := pos + off
      if mask[p]! then some active[p]! else none)
    [{ level := level + 1, active := curActive ++ tail, tiles := curTiles, eqs := curEqs }]
  | run :: rest =>
    let i := run.1
    let j := run.2
    let r := active.length
    let prefixSurv := (List.range (i - pos)).filterMap fun off =>
      let p := pos + off
      if mask[p]! then some active[p]! else none
    let leftU := i > 0 && (i - 1) % 2 == 0
    let rightU := j < r && j % 2 == 0
    let dyingD : List EqSide := (List.range (j - i)).filterMap fun off =>
      let p := i + off
      if p % 2 == 1 then some (.tile active[p]!) else none
    let remMin := remMinNew r rest
    let fixedCost := (if leftU then 1 else 0) + (if rightU then 1 else 0)
    let maxMs := if curTiles.length + remMin + fixedCost + 1 ≤ maxN then
        (maxN - (curTiles.length + remMin + fixedCost) + 1) / 2
      else 0
    (List.range maxMs).flatMap fun ms0 =>
      let ms := ms0 + 1
      let baseId := curTiles.length
      let dLeftTiles := if leftU then [{ isUp := false, birth := level + 1, die := 0 }] else []
      let dLeftSeq := if leftU then [baseId] else []
      let midStart := baseId + dLeftTiles.length
      let midTiles : List Tile := (List.range ms).flatMap fun k =>
        if k > 0 then
          [{ isUp := false, birth := level + 1, die := 0 }, { isUp := true, birth := level + 1, die := 0 }]
        else
          [{ isUp := true, birth := level + 1, die := 0 }]
      let midSeq : List Nat := List.range (2 * ms - 1) |>.map (fun x => midStart + x)
      let newUIds : List Nat := (List.range ms).map (fun k => midStart + 2 * k)
      let rightStart := midStart + midTiles.length
      let dRightTiles := if rightU then [{ isUp := false, birth := level + 1, die := 0 }] else []
      let dRightSeq := if rightU then [rightStart] else []
      assignRuns maxN level active mask rest
        (curActive ++ prefixSurv ++ dLeftSeq ++ midSeq ++ dRightSeq)
        (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles)
        (curEqs ++ [(newUIds, dyingD)]) j

def stepStates (maxN : Nat) (st : State) : List State :=
  let r := st.active.length
  (genMasks r).flatMap fun mask =>
    let runs := extractRuns mask
    if st.tiles.length + remMinNew r runs ≤ maxN then
      let tiles' := setDieList st.tiles st.active mask (st.level + 1)
      assignRuns maxN st.level st.active mask runs [] tiles' st.eqs 0
    else []

def indTile (t : Tile) (k : Nat) : Int :=
  if t.birth ≤ k && k < t.die then 1 else 0

def indSide (tiles : List Tile) (k : Nat) : EqSide → Int
  | .total => 1
  | .tile id => indTile tiles[id]! k

def rowCoeff (tiles : List Tile) (eq : EqPair) (k : Nat) : Int :=
  (eq.1.map (fun id => indTile tiles[id]! k)).sum -
  (eq.2.map (indSide tiles k)).sum

def combCoeff (tiles : List Tile) (eqs : List EqPair) (lam : List Int) (k : Nat) : Int :=
  (List.zipWith (fun l eq => l * rowCoeff tiles eq k) lam eqs).sum

def checkLeaf (m : Nat) (tiles : List Tile) (eqs : List EqPair) (c : LeafCert) : Bool :=
  match c with
  | .inf lam =>
    lam.length == eqs.length &&
    (List.range m).all (fun k => combCoeff tiles eqs lam k ≥ 0) &&
    (List.range m).any (fun k => combCoeff tiles eqs lam k > 0)
  | .eq scale i j lam =>
    0 < scale && lam.length == eqs.length &&
    i < tiles.length && j < tiles.length && i != j &&
    tiles[i]!.isUp == tiles[j]!.isUp &&
    (List.range m).all (fun k =>
      combCoeff tiles eqs lam k == (scale : Int) * (indTile tiles[i]! k - indTile tiles[j]! k))

mutual
def checkNode (maxN : Nat) (st : State) (node : CertNode) : Bool :=
  match node with
  | .leaf c =>
    st.active.length == 1 &&
      let t0 := st.active[0]!
      let m := st.level + 1
      let finalTiles := st.tiles.mapIdx (fun idx t => if idx == t0 then { t with die := m } else t)
      checkLeaf m finalTiles st.eqs c
  | .branch cs =>
    st.active.length != 1 &&
      let nexts := stepStates maxN st
      cs.length == nexts.length && checkNodes maxN nexts cs

def checkNodes (maxN : Nat) (sts : List State) (nodes : List CertNode) : Bool :=
  match sts, nodes with
  | [], [] => true
  | st :: sts', node :: nodes' => checkNode maxN st node && checkNodes maxN sts' nodes'
  | _, _ => false
end

def initStates (maxN : Nat) : List State :=
  let maxK0 := (maxN + 1) / 2
  (List.range (maxK0 - 1)).map fun k0off =>
    let k0 := k0off + 2
    let tiles : List Tile := (List.range (2 * k0 - 1)).map fun idx =>
      { isUp := idx % 2 == 0, birth := 0, die := 0 }
    let active : List Nat := List.range (2 * k0 - 1)
    let uIds : List Nat := (List.range k0).map (fun k => 2 * k)
    { level := 0, active := active, tiles := tiles, eqs := [(uIds, [.total])] }

def cert10 : List CertNode :=
  [.branch [.branch [.branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 2 9 [1, 0, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.inf [0, 0, 1, -1, 0])], .branch [], .leaf (.eq 1 1 3 [0, -1, 0, 0])], .branch [], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 1 5 [0, -1, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [.branch [], .branch [.leaf (.eq 1 1 5 [0, -1, 0, 0, 0])], .branch [.leaf (.inf [0, 0, 1, -1, 0])], .leaf (.eq 1 1 5 [0, -1, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 1 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 1 3 [0, -1, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 1 3 [0, -1, 0, 0])], .branch [], .branch [.branch [], .branch [], .branch [.leaf (.inf [0, 0, 1, -1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 8 [1, 0, 0, 0])], .branch [], .branch [], .branch [.branch [], .branch [.leaf (.inf [0, 0, 1, -1, 0])], .branch [.leaf (.eq 1 0 7 [0, -1, -1, -1, 0])], .leaf (.eq 1 0 7 [1, 0, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 6 [0, -1, -1, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0]), .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])]], .branch [.branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 2 9 [1, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 2 9 [1, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [.branch [.branch [], .branch [], .branch [.leaf (.eq 1 1 5 [0, -1, -1, -1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 2 4 [0, -1, 0, 0, 0])], .branch [], .leaf (.eq 1 2 4 [0, -1, 0, 0])], .branch [], .branch [.branch [], .branch [.leaf (.eq 1 1 3 [0, -1, 0, 0, 0])], .branch [.leaf (.eq 1 1 3 [0, -1, 0, 0, 0])], .leaf (.eq 1 1 3 [0, -1, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 1 3 [0, -1, 0, 0])], .branch [.branch [], .branch [.leaf (.eq 1 2 4 [0, -1, 0, 0, 0])], .branch [.leaf (.eq 1 2 4 [0, -1, 0, 0, 0])], .leaf (.eq 1 2 4 [0, -1, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 2 4 [0, -1, 0, 0])], .leaf (.eq 1 1 3 [0, -1, 0]), .branch [.branch [], .branch [], .leaf (.eq 1 1 3 [0, -1, 0, 0])], .branch []], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.eq 1 2 9 [1, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 2 9 [1, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 1 3 [0, -1, -1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 2 9 [1, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 1 7 [0, -1, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 3 8 [0, 0, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 4 7 [0, 0, -1, 0])], .branch [], .branch [.leaf (.eq 1 3 5 [0, 0, 0, 0])], .leaf (.eq 1 2 7 [1, 0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 2 9 [1, 0, 0])], .branch [.branch [.branch [], .branch [], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .branch [], .leaf (.eq 1 0 3 [0, -1, 0, 0])], .branch [], .branch [.branch [], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .leaf (.eq 1 0 3 [0, -1, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 0 3 [0, -1, 0, 0])], .branch [.branch [], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .branch [.leaf (.eq 1 0 3 [0, -1, 0, 0, 0])], .leaf (.eq 1 0 3 [0, -1, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 0 3 [0, -1, 0, 0])], .leaf (.eq 1 0 3 [0, -1, 0]), .branch [.branch [], .branch [], .leaf (.eq 1 0 3 [0, -1, 0, 0])], .branch []], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.eq 1 3 5 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 3 8 [1, 1, 1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 4 6 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 8 [1, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 0 7 [0, -1, -1, 0])], .leaf (.eq 1 0 7 [1, 0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 9 [1, 0, 0])], .leaf (.eq 1 0 2 [0, 0]), .branch [.branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0]), .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])]], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch []], .branch [.branch [.branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 0 9 [1, 1, 1, 0])], .branch [], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 4 6 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 8 [1, 1, 1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [.leaf (.eq 1 3 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .leaf (.eq 1 0 2 [0, 0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.eq 1 2 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 8 [1, 1, 1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 2 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 7 [0, 0, -1, 0])], .branch [], .branch [.leaf (.eq 1 2 5 [0, -1, 0, 0])], .leaf (.eq 1 0 4 [0, 0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0])], .branch [.branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 1 6 [0, 0, -1, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .leaf (.eq 1 0 6 [1, 1, 0]), .branch [.leaf (.eq 1 2 4 [0, 0, 0, 0])]], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 1, 1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .branch [], .leaf (.eq 1 2 4 [0, 0, 0])], .branch [], .branch [.branch [], .branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 1 7 [0, -1, 0, 0])], .branch [], .branch [], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 1 5 [0, -1, 0, 0])], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 2 6 [0, -1, 0, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [], .branch [.leaf (.eq 1 1 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 2 6 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 1 5 [0, -1, 0, 0])], .branch [], .branch [.leaf (.eq 1 1 5 [0, -1, 0, 0])], .leaf (.eq 1 0 4 [0, 0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0])], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 1 3 [0, 0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 1 3 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 4 [0, 0, 0])], .branch [], .branch [.branch [], .branch [.leaf (.eq 1 1 3 [0, 0, 0, 0])], .branch [.leaf (.eq 2 0 6 [0, -1, -1, 0])], .leaf (.eq 1 1 3 [0, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 2 0 9 [2, 1, 0])], .branch [.branch [], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 5 [0, -1, 0, 0])], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 5 [0, -1, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 5 [0, -1, 0, 0])], .branch [], .branch [.leaf (.eq 1 0 5 [0, -1, 0, 0])], .leaf (.eq 1 0 5 [0, -1, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 2 4 [0, 0, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0, 0])], .branch [.branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [.branch [], .branch [], .leaf (.inf [0, 1, -1, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0]), .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])]], .branch [.branch [], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [.branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .leaf (.eq 1 0 2 [0, 0, 0]), .branch []], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .leaf (.eq 1 0 2 [0, 0]), .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch []], .branch [.branch [], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 1, 1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0])], .branch [.branch [], .branch [], .branch [.leaf (.eq 1 0 9 [1, 1, 1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 8 [0, 0, -1, 0])], .branch [], .leaf (.eq 1 0 6 [0, 0, 0])], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 6 [0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 8 [1, 1, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 4 [0, 0, 0])], .branch [], .branch [], .branch [.branch [], .branch [], .leaf (.eq 1 0 6 [0, 0, 0])], .branch [], .branch [.leaf (.eq 1 1 3 [0, 0, 0])], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 7 [0, -1, 0])], .branch [], .branch [.branch [], .branch [], .branch [.leaf (.inf [0, 1, -1, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [.branch [], .branch [], .leaf (.eq 1 0 2 [0, 0, 0])], .branch [], .branch [.leaf (.eq 1 0 2 [0, 0, 0])], .leaf (.eq 1 0 2 [0, 0]), .branch []], .branch [.branch [], .branch [], .branch [], .branch [], .branch [], .branch [], .branch [], .branch [], .branch [], .leaf (.eq 1 0 2 [0, 0])]]

def checkAll10 : Bool :=
  let inits := initStates 10
  checkNodes 10 inits cert10

theorem cert10_ok : checkAll10 = true := by
  decide +kernel

noncomputable def tileSide (dy : Nat → ℝ) (t : Tile) : ℝ :=
  ∑ k ∈ Finset.Ico t.birth t.die, dy k

noncomputable def evalSide (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) : EqSide → ℝ
  | .total => ∑ k ∈ Finset.range m, dy k
  | .tile id => tileSide dy tiles[id]!

noncomputable def evalEq (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) (eq : EqPair) : ℝ :=
  (eq.1.map (fun id => tileSide dy tiles[id]!)).sum -
  (eq.2.map (evalSide m dy tiles)).sum

lemma tileSide_eq_sum_range (m : Nat) (dy : Nat → ℝ) (t : Tile) (_ht : t.birth ≤ t.die) (hm : t.die ≤ m) :
    tileSide dy t = ∑ k ∈ Finset.range m, ((indTile t k : Int) : ℝ) * dy k := by
  unfold tileSide indTile
  have hsub : Finset.Ico t.birth t.die = (Finset.range m).filter (fun k => t.birth ≤ k ∧ k < t.die) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : t.birth ≤ k <;> by_cases h2 : k < t.die <;> simp [h1, h2]

lemma evalEq_eq_sum_range (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) (eq : EqPair)
    (ht : ∀ t ∈ tiles, t.birth ≤ t.die ∧ t.die ≤ m)
    (h1 : ∀ id ∈ eq.1, id < tiles.length)
    (h2 : ∀ s ∈ eq.2, match s with | .total => True | .tile id => id < tiles.length) :
    evalEq m dy tiles eq = ∑ k ∈ Finset.range m, ((rowCoeff tiles eq k : Int) : ℝ) * dy k := by
  have hpos : ∀ (l : List Nat), (∀ id ∈ l, id < tiles.length) →
      (l.map (fun id => tileSide dy tiles[id]!)).sum =
        ∑ k ∈ Finset.range m, (((l.map (fun id => indTile tiles[id]! k)).sum : Int) : ℝ) * dy k := by
    intro l hl
    induction l with
    | nil => simp
    | cons id rest ih =>
      have hid := hl id (by simp)
      have htile := ht tiles[id] (List.getElem_mem hid)
      have hget : tiles[id]! = tiles[id] := getElem!_pos tiles id hid
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [ih (fun x hx => hl x (by simp [hx])), hget, tileSide_eq_sum_range m dy tiles[id] htile.1 htile.2]
  have hneg : ∀ (l : List EqSide), (∀ s ∈ l, match s with | .total => True | .tile id => id < tiles.length) →
      (l.map (evalSide m dy tiles)).sum =
        ∑ k ∈ Finset.range m, (((l.map (indSide tiles k)).sum : Int) : ℝ) * dy k := by
    intro l hl
    induction l with
    | nil => simp
    | cons s rest ih =>
      have hs := hl s (by simp)
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [ih (fun x hx => hl x (by simp [hx]))]
      congr 1
      cases s with
      | total => simp [evalSide, indSide]
      | tile id =>
        have hid : id < tiles.length := hs
        have htile := ht tiles[id] (List.getElem_mem hid)
        have hget : tiles[id]! = tiles[id] := getElem!_pos tiles id hid
        simp [evalSide, indSide, hget, tileSide_eq_sum_range m dy tiles[id] htile.1 htile.2]
  unfold evalEq rowCoeff
  rw [hpos eq.1 h1, hneg eq.2 h2]
  simp [sub_mul, Finset.sum_sub_distrib]

lemma combCoeff_sum_eq (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) (eqs : List EqPair)
    (lam : List Int)
    (ht : ∀ t ∈ tiles, t.birth ≤ t.die ∧ t.die ≤ m)
    (heqs : ∀ eq ∈ eqs, (∀ id ∈ eq.1, id < tiles.length) ∧
      (∀ s ∈ eq.2, match s with | .total => True | .tile id => id < tiles.length)) :
    ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k =
      (List.zipWith (fun (l : Int) eq => (l : ℝ) * evalEq m dy tiles eq) lam eqs).sum := by
  induction lam generalizing eqs with
  | nil => simp [combCoeff]
  | cons l lam' ih =>
    cases eqs with
    | nil => simp [combCoeff]
    | cons eq eqs' =>
      have hfst := heqs eq (by simp)
      have hrest : ∀ eq' ∈ eqs', (∀ id ∈ eq'.1, id < tiles.length) ∧
          (∀ s ∈ eq'.2, match s with | .total => True | .tile id => id < tiles.length) :=
        fun eq' h' => heqs eq' (by simp [h'])
      unfold combCoeff
      simp only [List.zipWith_cons_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul,
        Finset.sum_add_distrib]
      rw [← ih eqs' hrest]
      congr 1
      rw [evalEq_eq_sum_range m dy tiles eq ht hfst.1 hfst.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring

lemma zipWith_eval_zero (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) (lam : List Int) (eqs : List EqPair)
    (heqs : ∀ eq ∈ eqs, evalEq m dy tiles eq = 0) :
    (List.zipWith (fun (l : Int) eq => (l : ℝ) * evalEq m dy tiles eq) lam eqs).sum = 0 := by
  induction lam generalizing eqs with
  | nil => simp
  | cons l lam' ih =>
    cases eqs with
    | nil => simp
    | cons eq eqs' =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [heqs eq (by simp), mul_zero, zero_add, ih eqs' (fun e he => heqs e (by simp [he]))]

lemma checkLeaf_sound (m : Nat) (dy : Nat → ℝ) (tiles : List Tile) (eqs : List EqPair) (c : LeafCert)
    (hdy : ∀ k < m, 0 < dy k)
    (ht : ∀ t ∈ tiles, t.birth ≤ t.die ∧ t.die ≤ m)
    (heqs_wf : ∀ eq ∈ eqs, (∀ id ∈ eq.1, id < tiles.length) ∧
      (∀ s ∈ eq.2, match s with | .total => True | .tile id => id < tiles.length))
    (heqs : ∀ eq ∈ eqs, evalEq m dy tiles eq = 0)
    (hinj : ∀ i j, i < tiles.length → j < tiles.length → i ≠ j →
      tiles[i]!.isUp = tiles[j]!.isUp → tileSide dy tiles[i]! ≠ tileSide dy tiles[j]!)
    (hc : checkLeaf m tiles eqs c = true) : False := by
  cases c with
  | inf lam =>
    have hzero : ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k = 0 := by
      rw [combCoeff_sum_eq m dy tiles eqs lam ht heqs_wf]
      exact zipWith_eval_zero m dy tiles lam eqs heqs
    simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨_, hnonneg⟩, k0, hk0m, hk0pos⟩ := hc
    have hterm_pos : 0 < ((combCoeff tiles eqs lam k0 : Int) : ℝ) * dy k0 :=
      mul_pos (by exact_mod_cast hk0pos) (hdy k0 hk0m)
    have hrest_nonneg : ∀ k ∈ Finset.range m, 0 ≤ ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact mul_nonneg (by exact_mod_cast hnonneg k hk') (hdy k hk').le
    have hsum_pos : 0 < ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k :=
      Finset.sum_pos' hrest_nonneg ⟨k0, Finset.mem_range.mpr hk0m, hterm_pos⟩
    linarith
  | eq scale i j lam =>
    have hzero : ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k = 0 := by
      rw [combCoeff_sum_eq m dy tiles eqs lam ht heqs_wf]
      exact zipWith_eval_zero m dy tiles lam eqs heqs
    simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hscale, _⟩, hi⟩, hj⟩, hij⟩, hup⟩, hall⟩ := hc
    have hti := ht tiles[i] (List.getElem_mem hi)
    have htj := ht tiles[j] (List.getElem_mem hj)
    have hgi : tiles[i]! = tiles[i] := getElem!_pos tiles i hi
    have hgj : tiles[j]! = tiles[j] := getElem!_pos tiles j hj
    have hdiff : ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k =
        (scale : ℝ) * (tileSide dy tiles[i]! - tileSide dy tiles[j]!) := by
      calc ∑ k ∈ Finset.range m, ((combCoeff tiles eqs lam k : Int) : ℝ) * dy k
          = ∑ k ∈ Finset.range m, (scale : ℝ) * (((indTile tiles[i]! k : Int) : ℝ) - ((indTile tiles[j]! k : Int) : ℝ)) * dy k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.mp hk
            have he := hall k hk'
            have he' : ((combCoeff tiles eqs lam k : Int) : ℝ) =
                (scale : ℝ) * (((indTile tiles[i]! k : Int) : ℝ) - ((indTile tiles[j]! k : Int) : ℝ)) := by
              exact_mod_cast he
            rw [he']
        _ = (scale : ℝ) * (∑ k ∈ Finset.range m, ((indTile tiles[i]! k : Int) : ℝ) * dy k -
              ∑ k ∈ Finset.range m, ((indTile tiles[j]! k : Int) : ℝ) * dy k) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (scale : ℝ) * (tileSide dy tiles[i]! - tileSide dy tiles[j]!) := by
            rw [hgi, hgj, ← tileSide_eq_sum_range m dy tiles[i] hti.1 hti.2,
                ← tileSide_eq_sum_range m dy tiles[j] htj.1 htj.2]
    rw [hdiff] at hzero
    have hspos : (scale : ℝ) ≠ 0 := by exact_mod_cast hscale.ne'
    have heq : tileSide dy tiles[i]! = tileSide dy tiles[j]! :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hspos)
    exact hinj i j hi hj hij hup heq

structure ValidState (m : Nat) (dy : Nat → ℝ) (finalTiles : List Tile) (st : State) : Prop where
  level_lt : st.level < m
  len_le : st.tiles.length ≤ finalTiles.length
  agree : ∀ id, (hid : id < st.tiles.length) →
    (finalTiles[id]'(Nat.lt_of_lt_of_le hid len_le)).isUp = st.tiles[id].isUp ∧
    (finalTiles[id]'(Nat.lt_of_lt_of_le hid len_le)).birth = st.tiles[id].birth ∧
    (id ∉ st.active → (finalTiles[id]'(Nat.lt_of_lt_of_le hid len_le)).die = st.tiles[id].die)
  active_lt : ∀ id ∈ st.active, id < st.tiles.length
  eqs_wf : ∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < st.tiles.length) ∧
    (∀ s ∈ eq.2, match s with | .total => True | .tile id => id < st.tiles.length)
  eqs_hold : ∀ eq ∈ st.eqs, evalEq m dy finalTiles eq = 0

inductive ReachableLeaf (maxN m : Nat) (dy : Nat → ℝ) (finalTiles : List Tile) : State → Prop
  | leaf (st : State) :
      ValidState m dy finalTiles st →
      st.active.length = 1 →
      st.level + 1 = m →
      st.tiles.length = finalTiles.length →
      (∀ t0, st.active = [t0] → (finalTiles[t0]!).die = m) →
      ReachableLeaf maxN m dy finalTiles st
  | step (st st' : State) :
      ValidState m dy finalTiles st →
      st.active.length ≠ 1 →
      st' ∈ stepStates maxN st →
      ReachableLeaf maxN m dy finalTiles st' →
      ReachableLeaf maxN m dy finalTiles st

lemma checkNodes_mem {maxN : Nat} {sts : List State} {nodes : List CertNode}
    (h : checkNodes maxN sts nodes = true) {st : State} (hst : st ∈ sts) :
    ∃ node ∈ nodes, checkNode maxN st node = true := by
  induction sts generalizing nodes st with
  | nil => simp at hst
  | cons a sts' ih =>
    cases nodes with
    | nil => simp [checkNodes] at h
    | cons n nodes' =>
      simp only [checkNodes, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hst with rfl | hmem
      · exact ⟨n, by simp, h.1⟩
      · obtain ⟨node, hn, hc⟩ := ih h.2 hmem
        exact ⟨node, by simp [hn], hc⟩

theorem checkNode_sound (maxN m : Nat) (dy : Nat → ℝ) (finalTiles : List Tile)
    (hdy : ∀ k < m, 0 < dy k)
    (ht : ∀ t ∈ finalTiles, t.birth ≤ t.die ∧ t.die ≤ m)
    (hinj : ∀ i j, i < finalTiles.length → j < finalTiles.length → i ≠ j →
      finalTiles[i]!.isUp = finalTiles[j]!.isUp → tileSide dy finalTiles[i]! ≠ tileSide dy finalTiles[j]!) :
    ∀ (node : CertNode) (st : State),
      ReachableLeaf maxN m dy finalTiles st → checkNode maxN st node = true → False
  | .leaf c, st, hreach, hc => by
    cases hreach with
    | step _ _ _ hne _ =>
      simp [checkNode] at hc
      exact hne hc.1
    | leaf _ hval hlen hm hlen_eq hdie =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hc
      rcases List.length_eq_one_iff.mp hlen with ⟨t0, hact⟩
      have ht0_lt : t0 < st.tiles.length := hval.active_lt t0 (by simp [hact])
      have ht0_final : t0 < finalTiles.length := Nat.lt_of_lt_of_le ht0_lt hval.len_le
      let built := st.tiles.mapIdx (fun idx t => if idx == st.active[0]! then { t with die := st.level + 1 } else t)
      have hact0 : st.active[0]! = t0 := by simp [hact]
      have hbuilt_eq : built = finalTiles := by
        apply List.ext_getElem
        · simp [built, hlen_eq]
        · intro idx hi1 hi2
          have hidx_st : idx < st.tiles.length := by simpa [built] using hi1
          have hag := hval.agree idx hidx_st
          simp only [built, List.getElem_mapIdx, hact0, hm]
          by_cases heq : idx = t0
          · subst heq
            have hdie_t0 := hdie idx hact
            rw [getElem!_pos finalTiles idx hi2] at hdie_t0
            simp only [beq_self_eq_true, ↓reduceIte]
            cases hft : finalTiles[idx]
            cases hst : st.tiles[idx]
            simp_all
          · have hnot : idx ∉ st.active := by simp [hact, heq]
            have hdie_other := hag.2.2 hnot
            simp only [beq_iff_eq, heq, ↓reduceIte]
            cases hft : finalTiles[idx]
            cases hst : st.tiles[idx]
            simp_all
      have heqs_wf : ∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < built.length) ∧
          (∀ s ∈ eq.2, match s with | .total => True | .tile id => id < built.length) := by
        intro eq heq
        have hw := hval.eqs_wf eq heq
        simpa [built, List.length_mapIdx] using hw
      rw [hbuilt_eq] at heqs_wf
      have hchk : checkLeaf m built st.eqs c = true := by
        simpa [built, hact0, hm] using hc.2
      rw [hbuilt_eq] at hchk
      exact checkLeaf_sound m dy finalTiles st.eqs c hdy ht heqs_wf hval.eqs_hold hinj hchk
  | .branch cs, st, hreach, hc => by
    cases hreach with
    | leaf _ _ hlen _ _ _ =>
      simp [checkNode, hlen] at hc
    | step _ st' _ hne hmem hreach' =>
      simp only [checkNode, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      obtain ⟨node', hn', hc'⟩ := checkNodes_mem hc.2.2 hmem
      exact checkNode_sound maxN m dy finalTiles hdy ht hinj node' st' hreach' hc'

end StripCert

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a290653.R2.H1.lean (via LTS Wiki)
open Set MeasureTheory OMA.S_oeis_a290653

namespace TriangleContacts

lemma scaled_distance (k : ℝ) (v x y : Plane) :
    dist (k • x + v) (k • y + v) = |k| * dist x y := by
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

lemma scaled_triangle {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S)
    {k : ℝ} (hk : k ≠ 0) (v : Plane) :
    IsEquilateralTriangle (|k| * L) ((fun x => k • x + v) '' S) := by
  obtain ⟨hs,p,q,r,pq,qr,rp,rfl⟩ := outer
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  refine ⟨mul_pos (abs_pos.mpr hk) hs, k • p+v,k • q+v,k • r+v,
    by rw [scaled_distance,pq],by rw [scaled_distance,qr],by rw [scaled_distance,rp],?_⟩
  have image := F.image_convexHull {p,q,r}
  simp only [Set.image_insert_eq,Set.image_singleton] at image
  exact image

lemma triangle_diameter {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S) :
    Metric.diam S = L := by
  obtain ⟨pos,p,q,r,pq,qr,rp,rfl⟩ := outer
  rw [convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le pos.le ?_) ?_
  · intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with (rfl|rfl|rfl) <;> rcases hy with (rfl|rfl|rfl) <;> grind [dist_comm,dist_self]
  · rw [← pq]
    exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (by simp) (by simp)


private lemma proper_line (x y : Plane) : line[ℝ,x,y] ≠ ⊤ := by
  intro h
  have dim := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h] at dim
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at dim
  omega

/-- Any two points of an open convex planar set avoiding a given finite set
can be joined inside the set by a broken line avoiding those points. -/
theorem joined_away {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) {x y : Plane} (hx : x ∈ U \ (V : Set Plane))
    (hy : y ∈ U \ (V : Set Plane)) : JoinedIn (U \ (V : Set Plane)) x y := by
  classical
  let blocked (t : Plane) : Set Plane := ⋃ v : (V : Set Plane), (line[ℝ,t,v.val] : Set Plane)
  have null (t : Plane) : volume (blocked t) = 0 := measure_iUnion_null fun v =>
    Measure.addHaar_affineSubspace volume _ (proper_line t v.val)
  have pos := ho.measure_pos volume (Set.nonempty_of_mem hx.1)
  have outside : ¬ U ⊆ blocked x ∪ blocked y := fun h => pos.ne'
    (measure_mono_null h (measure_union_null (null x) (null y)))
  obtain ⟨z, hz, havoid⟩ := Set.not_subset.mp outside
  have path (t : Plane) (ht : t ∈ U \ (V : Set Plane)) (good : z ∉ blocked t) :
      JoinedIn (U \ (V : Set Plane)) t z := by
    apply JoinedIn.of_segment_subset
    intro v hv
    refine ⟨hc.segment_subset ht.1 hz hv, ?_⟩
    intro hvV
    have col := (mem_segment_iff_wbtw.mp hv).collinear
    have ne : t ≠ v := fun eq => ht.2 (eq ▸ hvV)
    have hit : z ∈ line[ℝ,t,v] :=
      col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne
    exact good (Set.mem_iUnion.mpr ⟨⟨v,hvV⟩,hit⟩)
  exact (path x hx fun h => havoid (Or.inl h)).trans (path y hy fun h => havoid (Or.inr h)).symm

/-- A property passed across every nonvertex contact propagates to all members
of a finite closed cover, provided each one meets the punctured region. -/
theorem propagate {ι : Type*} [Finite ι] {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (V : Finset Plane) (T : ι → Set Plane) (closed : ∀ i, IsClosed (T i))
    (cover : U ⊆ ⋃ i, T i) (meets : ∀ i, ((U \ (V : Set Plane)) ∩ T i).Nonempty)
    (P : ι → Prop) (step : ∀ i j, ∀ z ∈ U \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : ι} (hi : P i) : P j := by
  classical
  by_contra hj
  let D := U \ (V : Set Plane)
  obtain ⟨x, hx, hxi⟩ := meets i
  obtain ⟨y, hy, hyj⟩ := meets j
  have connected : IsPathConnected D := ⟨x,hx,fun t ht => joined_away ho hc V hx ht⟩
  let yes := ⋃ k : {k // P k}, T k.val
  let no := ⋃ k : {k // ¬ P k}, T k.val
  have left : IsClosed yes := isClosed_iUnion_of_finite fun k => closed k.val
  have right : IsClosed no := isClosed_iUnion_of_finite fun k => closed k.val
  have covered : D ⊆ yes ∪ no := by
    intro z hz
    obtain ⟨k, ht⟩ := Set.mem_iUnion.mp (cover hz.1)
    by_cases hk : P k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,ht⟩)
  obtain ⟨z, hz, za, zb⟩ := isPreconnected_closed_iff.mp connected.isConnected.isPreconnected
    yes no left right covered ⟨x,hx,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩⟩
      ⟨y,hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp za
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp zb
  exact b.prop (step a.val b.val z hz ha hb a.prop)

/-- Positive side length forces full affine dimension, including for real vertices. -/
theorem triangle_facts {s : ℝ} {T : Set Plane} (h : IsEquilateralTriangle s T) :
    IsClosed T ∧ Convex ℝ T ∧ (interior T).Nonempty := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := h
  refine ⟨(Set.toFinite _).isClosed_convexHull ℝ,convex_convexHull _ _,?_⟩
  have hi : AffineIndependent ℝ ![p,q,r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans hrp
    have hqp := (dist_comm q p).trans hpq
    have hrq := (dist_comm r q).trans hqr
    rcases col.wbtw_or_wbtw_or_wbtw with w|w|w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  have span := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at span
  exact span

/-- For an actual dissection the graph joining tiles at nonvertex contacts in
the outer interior is connected.  The finite exceptional set may be chosen freely. -/
theorem dissection_propagate {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (V : Finset Plane) (P : Fin n → Prop)
    (step : ∀ i j, ∀ z ∈ interior S \ (V : Set Plane), z ∈ T i → z ∈ T j → P i → P j)
    {i j : Fin n} (hi : P i) : P j := by
  classical
  have incl (k : Fin n) : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  apply propagate isOpen_interior (triangle_facts outer).2.1.interior V T
    (fun k => (triangle_facts (tiles k)).1) (union_eq.symm ▸ interior_subset) _ P step hi
  intro k
  have pos := isOpen_interior.measure_pos volume (triangle_facts (tiles k)).2.2
  have outside : ¬ interior (T k) ⊆ (V : Set Plane) := fun h => pos.ne'
    (measure_mono_null h (V.finite_toSet.measure_zero _))
  obtain ⟨z,hz,hv⟩ := Set.not_subset.mp outside
  exact ⟨z,⟨interior_mono (incl k) hz,hv⟩,interior_subset hz⟩

/-- A nonvertex maximizer in a polytope forces two distinct vertices on its
supporting hyperplane.  No generic-position assumption is needed. -/
theorem exposed_vertices {A : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ A)
    (nonvertex : z ∉ A) (f : StrongDual ℝ Plane) (bound : ∀ x ∈ A, f x ≤ f z) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f z ∧ f y = f z := by
  classical
  have reaches : ∃ u ∈ A, f u = f z := by
    by_contra! none
    have low : Convex ℝ {x : Plane | f x < f z} := (convex_Iio _).linear_preimage f.toLinearMap
    have hzlow := convexHull_min (fun x hx => (bound x hx).lt_of_ne (none x hx)) low hz
    exact (lt_irrefl (f z)) hzlow
  obtain ⟨u,hu,hfu⟩ := reaches
  by_contra! one
  let K : Set Plane := {x | f x < f z ∨ x = u}
  have convexK : Convex ℝ K := by
    apply convex_iff_openSegment_subset.mpr
    rintro x (hx|rfl) y (hy|rfl) _ ⟨a,b,ha,hb,hab,rfl⟩
    · left
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx),
        mul_pos hb (sub_pos.mpr hy)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos ha (sub_pos.mpr hx)]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hfu]
      nlinarith [congrArg (fun t : ℝ => t * f z) hab, mul_pos hb (sub_pos.mpr hy)]
    · right
      rw [← add_smul,hab,one_smul]
  have sub : A ⊆ K := by
    intro x hx
    rcases (bound x hx).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr (by
        by_contra h
        exact one u hu x hx (Ne.symm h) hfu eq)
  rcases convexHull_min sub convexK hz with lt|eq
  · exact (lt_irrefl _) lt
  · exact nonvertex (eq ▸ hu)

/-- Nonzero functionals constant on a line between distinct vertices.
For a triangle these encode precisely its three unoriented edge directions. -/
def edgeNormals (V : Set Plane) : Set (StrongDual ℝ Plane) :=
  {f | f ≠ 0 ∧ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ f x = f y}

/-- Distinct tiles meeting away from both vertex sets have parallel edges. -/
theorem contact_normal {A B VA VB : Set Plane} {z : Plane}
    (ha : A = convexHull ℝ VA) (hb : B = convexHull ℝ VB)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (dis : Disjoint (interior A) (interior B)) (za : z ∈ A) (zb : z ∈ B)
    (nva : z ∉ VA) (nvb : z ∉ VB) : (edgeNormals VA ∩ edgeNormals VB).Nonempty := by
  have ca : Convex ℝ A := ha ▸ convex_convexHull ℝ VA
  have cb : Convex ℝ B := hb ▸ convex_convexHull ℝ VB
  have sub : interior B ⊆ (interior A)ᶜ := fun x h hx => Set.disjoint_left.mp dis hx h
  have cls : closure (interior B) ⊆ (interior A)ᶜ := closure_minimal sub isOpen_interior.isClosed_compl
  rw [cb.closure_interior_eq_closure_of_nonempty_interior ib] at cls
  have sep : Disjoint (interior A) B :=
    Set.disjoint_left.mpr fun _ hx hy => cls (subset_closure hy) hx
  obtain ⟨f,c,hn,lo,up⟩ := geometric_hahn_banach_of_nonempty_interior ca cb sep ia ⟨z,zb⟩
  have eq := le_antisymm (lo z za) (up z zb)
  obtain ⟨p,hp,q,hq,hpq,ep,eq'⟩ := exposed_vertices (ha ▸ za) nva f (by
    intro x hx
    rw [eq]
    exact lo x (ha ▸ subset_convexHull ℝ VA hx))
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := exposed_vertices (hb ▸ zb) nvb (-f) (by
    intro x hx
    change -f x ≤ -f z
    rw [eq]
    exact neg_le_neg (up x (hb ▸ subset_convexHull ℝ VB hx)))
  refine ⟨f,⟨hn,p,hp,q,hq,hpq,ep.trans eq'.symm⟩,hn,u,hu,v,hv,huv,?_⟩
  exact neg_injective (eu.trans ev.symm)

/-- In every geometric dissection, any two tiles can be joined by a chain
of tiles with shared unoriented edge directions. -/
theorem edge_chain {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (V : Fin n → Finset Plane) (hull : ∀ i, T i = convexHull ℝ (V i : Set Plane))
    (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (edgeNormals (V a) ∩ edgeNormals (V b)).Nonempty) i j := by
  classical
  let allV := Finset.univ.biUnion V
  have avoids {z : Plane} (hz : z ∉ (allV : Set Plane)) (k : Fin n) : z ∉ (V k : Set Plane) :=
    fun h => hz (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)
  apply dissection_propagate outer tiles union_eq allV _ _ (Relation.ReflTransGen.refl (a := i))
  intro a b z hz za zb path
  by_cases eq : a = b
  · exact eq ▸ path
  · exact path.tail (contact_normal (hull a) (hull b) (triangle_facts (tiles a)).2.2
      (triangle_facts (tiles b)).2.2 (dis a b eq) za zb (avoids hz.2 a) (avoids hz.2 b))

/-- Two finite vertex configurations are related by a translation and a
nonzero signed scalar dilation. -/
def Homothetic (A B : Set Plane) : Prop :=
  ∃ (k : ℝ) (_ : k ≠ 0) (v : Plane), B = (fun x => k • x + v) '' A

theorem Homothetic.refl (A : Set Plane) : Homothetic A A :=
  ⟨1,one_ne_zero,0,by simp⟩

theorem Homothetic.trans {A B C : Set Plane} (h : Homothetic A B) (g : Homothetic B C) :
    Homothetic A C := by
  obtain ⟨k,hk,v,rfl⟩ := h
  obtain ⟨l,hl,w,rfl⟩ := g
  refine ⟨l*k,mul_ne_zero hl hk,l • v+w,?_⟩
  simp [Set.image_image, smul_add, smul_smul, add_assoc]

private theorem along_kernel (f : StrongDual ℝ Plane) (hn : f ≠ 0) {a b d e : Plane}
    (hab : a ≠ b) (hde : d ≠ e) (ha : f a = f b) (hd : f d = f e) :
    ∃ k : ℝ, k ≠ 0 ∧ k • (b-a) = e-d := by
  have hn' : f.toLinearMap ≠ 0 := fun h => hn (by ext x; exact LinearMap.congr_fun h x)
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hn'
  rw [finrank_euclideanSpace_fin] at dim
  let v : f.toLinearMap.ker := ⟨b-a,by change f (b-a) = 0; rw [map_sub,ha,sub_self]⟩
  let w : f.toLinearMap.ker := ⟨e-d,by change f (e-d) = 0; rw [map_sub,hd,sub_self]⟩
  have nz : v ≠ 0 := fun eq => hab ((sub_eq_zero.mp (congrArg Subtype.val eq)).symm)
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) v nz).mp (by omega) w
  have raw : k • (b-a) = e-d := congrArg Subtype.val hk
  exact ⟨k,fun zero => hde (sub_eq_zero.mp (by simpa [zero] using raw.symm)).symm,raw⟩

/-- A parallel pair of sides fixes the whole unoriented equilateral frame.
Once the first two vertices match, the third lies at one of two circle
intersections, interchanged by central reflection about the side midpoint. -/
theorem parallel_triangles {a b c d e t : Plane} (hab : a ≠ b) (hde : d ≠ e)
    (ca : dist c a = dist a b) (cb : dist c b = dist a b)
    (td : dist t d = dist d e) (te : dist t e = dist d e)
    (f : StrongDual ℝ Plane) (hf : f ≠ 0) (fab : f a = f b) (fde : f d = f e) :
    Homothetic {a,b,c} {d,e,t} := by
  obtain ⟨k,hk,parallel⟩ := along_kernel f hf hab hde fab fde
  let v := d - k • a
  let w := k • c + v
  have fa : k • a + v = d := by dsimp [v]; abel
  have fb : k • b + v = e := by rw [smul_sub] at parallel; dsimp [v]; rw [← sub_add_cancel e d,← parallel]; abel
  have len : dist d e = |k| * dist a b := by simpa only [fa,fb] using TriangleContacts.scaled_distance k v a b
  have wd : dist w d = dist d e := by simpa only [w,fa,ca,← len] using TriangleContacts.scaled_distance k v c a
  have we : dist w e = dist d e := by simpa only [w,fb,cb,← len] using TriangleContacts.scaled_distance k v c b
  let w' := d+e-w
  have wd' : dist w' d = dist d e := by
    rw [← we, dist_comm w e, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have we' : dist w' e = dist d e := by
    rw [← wd, dist_comm w d, dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [w']; abel
  have different : w ≠ w' := by
    intro eq
    have sum : d+e = w+w := sub_eq_iff_eq_add.mp eq.symm
    have mid : midpoint ℝ d e = w := by
      rw [midpoint_eq_smul_add, sum, ← two_smul ℝ w, smul_smul]
      norm_num
    have len' := dist_midpoint_left (𝕜 := ℝ) d e
    rw [mid,wd,Real.norm_two] at len'
    linarith [dist_pos.mpr hde]
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hde different wd wd' td we we' te with h|h
  · refine ⟨k,hk,v,?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,fa,fb,h,w]
  · let v' := d+e-v
    have ga : -k • a+v' = e := by rw [neg_smul]; dsimp [v']; rw [← fa]; abel
    have gb : -k • b+v' = d := by rw [neg_smul]; dsimp [v']; rw [← fb]; abel
    have gc : -k • c+v' = w' := by rw [neg_smul]; dsimp [v',w',w]; abel
    refine ⟨-k,neg_ne_zero.mpr hk,v',?_⟩
    simp only [Set.image_insert_eq,Set.image_singleton,ga,gb,gc,h]
    exact Set.insert_comm _ _ _

def Regular (V : Set Plane) : Prop :=
  ∃ (s : ℝ) (p q r : Plane), 0 < s ∧ V = {p,q,r} ∧
    dist p q = s ∧ dist q r = s ∧ dist r p = s

private theorem edge_vertices {V : Set Plane} (regular : Regular V) {f : StrongDual ℝ Plane}
    (edge : f ∈ edgeNormals V) : ∃ a b c : Plane, V = {a,b,c} ∧ a ≠ b ∧ f a = f b ∧
    dist c a = dist a b ∧ dist c b = dist a b := by
  obtain ⟨s,p,q,r,hs,rfl,pq,qr,rp⟩ := regular
  obtain ⟨_,a,ha,b,hb,hab,ef⟩ := edge
  have qp := (dist_comm q p).trans pq
  have rq := (dist_comm r q).trans qr
  have pr := (dist_comm p r).trans rp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;> try contradiction
  all_goals first
    | exact ⟨_,_,p,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,q,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto),
        hab,ef,(by grind),(by grind)⟩
    | exact ⟨_,_,r,(by ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto),
        hab,ef,(by grind),(by grind)⟩

theorem edge_rigidity {A B : Set Plane} (ra : Regular A) (rb : Regular B)
    (h : (edgeNormals A ∩ edgeNormals B).Nonempty) : Homothetic A B := by
  obtain ⟨f,ha,hb⟩ := h
  obtain ⟨a,b,c,va,ab,fa,ca,cb⟩ := edge_vertices ra ha
  obtain ⟨d,e,t,vb,de,fd,td,te⟩ := edge_vertices rb hb
  rw [va,vb]
  exact parallel_triangles ab de ca cb td te f ha.1 fa fd

theorem Homothetic.hull {A B : Set Plane} (h : Homothetic A B) :
    Homothetic (convexHull ℝ A) (convexHull ℝ B) := by
  obtain ⟨k,hk,v,rfl⟩ := h
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane k).toAffineMap + AffineMap.const ℝ Plane v
  exact ⟨k,hk,v,(F.image_convexHull A).symm⟩

private theorem regular_vertices {s : ℝ} {T : Set Plane} (tile : IsEquilateralTriangle s T) :
    ∃ V : Finset Plane, Regular (V : Set Plane) ∧ T = convexHull ℝ (V : Set Plane) := by
  classical
  obtain ⟨hs,p,q,r,pq,qr,rp,h⟩ := tile
  refine ⟨{p,q,r},⟨s,p,q,r,hs,by simp,pq,qr,rp⟩,?_⟩
  simpa using h

/-- All tiles of a dissection are translates of signed dilates of any chosen
tile, even with arbitrary real vertices and non-edge-to-edge contacts. -/
theorem tile_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i j : Fin n) :
    Homothetic (T i) (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  have chain := edge_chain outer tiles union_eq dis V hull i j
  have same : Homothetic (V i) (V j) := by
    induction chain with
    | refl => exact .refl _
    | tail _ next ih => exact ih.trans (edge_rigidity (reg _) (reg _) next)
  rw [hull i,hull j]
  exact same.hull

private theorem side_support {a b : Plane} (ab : a ≠ b) (c : Plane) :
    ∃ f : StrongDual ℝ Plane, f ≠ 0 ∧ f a = f b ∧ f c ≤ f a := by
  let line := Submodule.span ℝ ({b-a} : Set Plane)
  have rank : Module.finrank ℝ line = 1 := finrank_span_singleton (sub_ne_zero.mpr ab.symm)
  have proper : line < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    rw [eq,finrank_top,finrank_euclideanSpace_fin] at rank
    contradiction)
  obtain ⟨g,hg,sub⟩ := line.exists_le_ker_of_lt_top proper
  let f : StrongDual ℝ Plane := ⟨g,g.continuous_of_finiteDimensional⟩
  have nz : f ≠ 0 := fun h => hg (by ext x; exact DFunLike.congr_fun h x)
  have z : g (b-a) = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
  have ef : f a = f b := (sub_eq_zero.mp ((g.map_sub b a).symm.trans z)).symm
  rcases le_total (f c) (f a) with le|le
  · exact ⟨f,nz,ef,le⟩
  · exact ⟨-f,neg_ne_zero.mpr nz,congrArg Neg.neg ef,neg_le_neg le⟩

/-- The frame of the outer triangle coincides with the frame of every tile.
The outer side has infinitely many points, so one of its points avoids every
tile vertex and exposes an actual tile edge on that side. -/
theorem outer_homothety {n : ℕ} {L : ℝ} {S : Set Plane} {s : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) (union_eq : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (j : Fin n) :
    Homothetic S (T j) := by
  classical
  choose V reg hull using fun k => regular_vertices (tiles k)
  obtain ⟨pos,a,b,c,ab,bc,ca,hs⟩ := outer
  have ne : a ≠ b := dist_pos.mp (ab.symm ▸ pos)
  obtain ⟨f,fn,fe,fc⟩ := side_support ne c
  have bound : S ⊆ {x | f x ≤ f a} := by
    rw [hs]
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage f.toLinearMap)
    intro x hx
    change f x ≤ f a
    rcases hx with rfl|rfl|eq
    · exact le_rfl
    · exact fe.ge
    · exact eq ▸ fc
  have inf : (segment ℝ a b).Infinite := by
    rw [segment_eq_image_lineMap]
    exact Set.Infinite.image (AffineMap.lineMap_injective ℝ ne).injOn (Set.Icc_infinite zero_lt_one)
  obtain ⟨z,hz,avoid⟩ := inf.exists_notMem_finset (Finset.univ.biUnion V)
  have zs : z ∈ S := by
    rw [hs]
    apply (convex_convexHull ℝ _).segment_subset _ _ hz <;> apply subset_convexHull <;> simp
  have fz : f z = f a := by
    obtain ⟨u,v,_,_,h,rfl⟩ := hz
    simp only [map_add,map_smul,smul_eq_mul,← fe,← add_mul,h,one_mul]
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (union_eq.symm ▸ zs)
  have incl : T k ⊆ S := union_eq ▸ Set.subset_iUnion T k
  obtain ⟨x,hx,y,hy,xy,ex,ey⟩ := exposed_vertices (hull k ▸ hk)
    (fun h => avoid (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,h⟩)) f (by
      intro p hp
      rw [fz]
      exact bound (incl (hull k ▸ subset_convexHull ℝ (V k : Set Plane) hp)))
  have hframe := edge_rigidity (A := {a,b,c}) (B := (V k : Set Plane))
    ⟨L,a,b,c,pos,rfl,ab,bc,ca⟩ (reg k)
    ⟨f,⟨fn,a,by simp,b,by simp,ne,fe⟩,fn,x,hx,y,hy,xy,ex.trans ey.symm⟩
  have seed : Homothetic S (T k) := by rw [hs,hull k]; exact hframe.hull
  exact seed.trans (tile_homothety ⟨pos,a,b,c,ab,bc,ca,hs⟩ tiles union_eq dis k j)

end TriangleContacts

namespace GeomToStrip

open Set OMA.S_oeis_a290653

def stdTri (L : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ L}

def boxTile (isUp : Bool) (a b s : ℝ) : Set (ℝ × ℝ) :=
  if isUp then {z | a ≤ z.1 ∧ b ≤ z.2 ∧ z.1 + z.2 ≤ a + b + s}
  else {z | z.1 ≤ a ∧ z.2 ≤ b ∧ a + b - s ≤ z.1 + z.2}

lemma interior_boxTile (isUp : Bool) (a b s : ℝ) :
    interior (boxTile isUp a b s) =
      if isUp then {z | a < z.1 ∧ b < z.2 ∧ z.1 + z.2 < a + b + s}
      else {z | z.1 < a ∧ z.2 < b ∧ a + b - s < z.1 + z.2} := by
  by_cases hu : isUp
  · subst hu
    have hopen : IsOpen {z : ℝ × ℝ | a < z.1 ∧ b < z.2 ∧ z.1 + z.2 < a + b + s} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    apply le_antisymm
    · intro z hz
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
      obtain ⟨r, hr, hsub⟩ := hz
      have h1 : (z.1 - r / 3, z.2) ∈ boxTile true a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      have h2 : (z.1, z.2 - r / 3) ∈ boxTile true a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      have h3 : (z.1 + r / 3, z.2 + r / 3) ∈ boxTile true a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      simp only [boxTile, ↓reduceIte, mem_ofPred_eq] at h1 h2 h3 ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact interior_maximal (fun z hz => by
        simp only [boxTile, ↓reduceIte, mem_ofPred_eq] at hz ⊢
        exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hopen
  · have hfn : isUp = false := Bool.eq_false_iff.mpr hu
    subst hfn
    have hopen : IsOpen {z : ℝ × ℝ | z.1 < a ∧ z.2 < b ∧ a + b - s < z.1 + z.2} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
    apply le_antisymm
    · intro z hz
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
      obtain ⟨r, hr, hsub⟩ := hz
      have h1 : (z.1 + r / 3, z.2) ∈ boxTile false a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      have h2 : (z.1, z.2 + r / 3) ∈ boxTile false a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      have h3 : (z.1 - r / 3, z.2 - r / 3) ∈ boxTile false a b s := hsub (by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
      simp only [boxTile, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at h1 h2 h3 ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact interior_maximal (fun z hz => by
        simp only [boxTile, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hz ⊢
        exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hopen

theorem normalized_boxes {n : ℕ} {L : ℝ} {S : Set Plane} {side : Fin n → ℕ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (tiles : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) (cover : ⋃ i, T i = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ w : Plane, T j ≠ (fun x => x + w) '' T i) :
    ∃ (isUp : Fin n → Bool) (a b s : Fin n → ℝ),
      (∀ i, 0 < s i) ∧
      (∀ i j, i ≠ j → isUp i = isUp j → s i ≠ s j) ∧
      (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L ∧
      (∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
        (interior (boxTile (isUp j) (a j) (b j) (s j)))) := by
  classical
  have hhom : ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = side i ∧
      T i = (fun x => ((d : ℝ) / L) • x + v) '' S := by
    intro i
    obtain ⟨k, hk, v, place⟩ := TriangleContacts.outer_homothety outer tiles cover dis i
    have scaled := TriangleContacts.scaled_triangle outer hk v
    rw [← place] at scaled
    have len := (TriangleContacts.triangle_diameter scaled).symm.trans
      (TriangleContacts.triangle_diameter (tiles i))
    rcases le_or_gt 0 k with h | h
    · refine ⟨(side i : ℤ), v, by simp, ?_⟩
      have ratio : (side i : ℝ) / L = k :=
        (div_eq_iff outer.1.ne').mpr (by simpa [abs_of_nonneg h] using len.symm)
      simpa only [Int.cast_natCast, ratio] using place
    · refine ⟨-(side i : ℤ), v, by simp, ?_⟩
      have ratio : -(side i : ℝ) / L = k := (div_eq_iff outer.1.ne').mpr (by
        rw [abs_of_neg h, neg_mul] at len
        linarith)
      simpa only [Int.cast_neg, Int.cast_natCast, ratio] using place
  choose d v d_abs place using hhom
  have d_nz (i : Fin n) : d i ≠ 0 := by
    intro hz
    have h := d_abs i
    rw [hz, Int.natAbs_zero] at h
    have pos := (tiles i).1
    simp [← h] at pos
  have d_inj : Function.Injective d := by
    intro i j eq
    by_contra ne
    apply perfect i j ne (v j - v i)
    rw [place j, place i, Set.image_image, eq]
    congr 1
    funext x
    abel
  obtain ⟨hL, p, q, r, hpq, hqr, hrp, hS⟩ := outer
  have hi : AffineIndependent ℝ ![p, q, r] := affineIndependent_iff_not_collinear_set.mpr (by
    intro col
    have hpr := (dist_comm p r).trans hrp
    have hqp := (dist_comm q p).trans hpq
    have hrq := (dist_comm r q).trans hqr
    rcases col.wbtw_or_wbtw_or_wbtw with w | w | w <;>
      have eq := dist_add_dist_eq_iff.mpr w <;> linarith)
  have hli : LinearIndependent ℝ ![q - p, r - p] := by
    have hv := (affineIndependent_iff_linearIndependent_vsub ℝ ![p, q, r] 0).mp hi
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro c hc
    have hc' : ∑ i : {x : Fin 3 // x ≠ 0},
        (if i.1 = 1 then c 0 else c 1) • (![p, q, r] i -ᵥ ![p, q, r] 0) = 0 := by
      have hsub : (∑ i : {x : Fin 3 // x ≠ 0},
          (if i.1 = 1 then c 0 else c 1) • (![p, q, r] i -ᵥ ![p, q, r] 0)) =
          c 0 • (q - p) + c 1 • (r - p) := by
        let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
          { toFun := fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
            invFun := fun i => if i.1 = 1 then 0 else 1
            left_inv := fun i => by fin_cases i <;> rfl
            right_inv := fun ⟨i, hi0⟩ => by
              fin_cases i
              · exact absurd rfl hi0
              · rfl
              · rfl }
        rw [← Equiv.sum_comp e]
        simp [e, Fin.sum_univ_two, vsub_eq_sub]
      rw [hsub]
      simpa [Fin.sum_univ_two] using hc
    have hzero := hv _ hc'
    intro i
    fin_cases i
    · simpa using hzero ⟨1, by decide⟩
    · simpa using hzero ⟨2, by decide⟩
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![q - p, r - p]) := by
    rw [top_le_iff]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : Module.Basis (Fin 2) ℝ Plane := Module.Basis.mk hli hspan
  have hB0 : B 0 = q - p := by simp [B]
  have hB1 : B 1 = r - p := by simp [B]
  let Φₗ : Plane ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (L * B.repr x 0, L * B.repr x 1)
      invFun := fun xy => (xy.1 / L) • (q - p) + (xy.2 / L) • (r - p)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring
      left_inv := fun x => by
        rw [← hB0, ← hB1]
        have hrepr := B.sum_repr x
        rw [Fin.sum_univ_two] at hrepr
        conv_rhs => rw [← hrepr]
        dsimp only
        congr 1 <;> [rw [mul_div_cancel_left₀ _ hL.ne']; rw [mul_div_cancel_left₀ _ hL.ne']]
      right_inv := fun xy => by
        rw [← hB0, ← hB1]
        ext <;> dsimp only <;> simp <;> field_simp [hL.ne'] }
  let Φ : Plane ≃L[ℝ] (ℝ × ℝ) := Φₗ.toContinuousLinearEquiv
  let toXYH : Plane ≃ₜ (ℝ × ℝ) := (Homeomorph.subRight p).trans Φ.toHomeomorph
  have htoXY_apply (x : Plane) : toXYH x = Φ (x - p) := rfl
  have hΦ_qp : Φ (q - p) = (L, 0) := by
    change Φₗ (q - p) = (L, 0)
    rw [← hB0]
    ext <;> dsimp [Φₗ] <;> simp
  have hΦ_rp : Φ (r - p) = (0, L) := by
    change Φₗ (r - p) = (0, L)
    rw [← hB1]
    ext <;> dsimp [Φₗ] <;> simp
  have hS_img : toXYH '' S = stdTri L := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨z, hz, hxy⟩
      rw [hS] at hz
      have hconv : Convex ℝ (toXYH ⁻¹' stdTri L) := by
        let F : Plane →ᵃ[ℝ] (ℝ × ℝ) :=
          { toFun := toXYH
            linear := Φ.toLinearMap
            map_vadd' := fun v u => by
              rw [htoXY_apply, htoXY_apply, vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add]
              rfl }
        apply Convex.affine_preimage F
        exact convex_iff_forall_pos.mpr fun u hu v hv a b ha hb hab => by
          simp only [stdTri, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hu hv ⊢
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have hsub : ({p, q, r} : Set Plane) ⊆ toXYH ⁻¹' stdTri L := by
        intro w hw
        simp only [mem_insert_iff, mem_singleton_iff] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · rw [Set.mem_preimage, htoXY_apply, sub_self, map_zero]; simp [stdTri, hL.le]
        · rw [Set.mem_preimage, htoXY_apply, hΦ_qp]; simp [stdTri, hL.le]
        · rw [Set.mem_preimage, htoXY_apply, hΦ_rp]; simp [stdTri, hL.le]
      have hz' := convexHull_min hsub hconv hz
      simpa [hxy] using hz'
    · rintro ⟨hx, hy, hxy⟩
      let t1 := x / L
      let t2 := y / L
      let t0 := 1 - t1 - t2
      have ht0 : 0 ≤ t0 := by
        dsimp [t0, t1, t2]
        have : x / L + y / L ≤ 1 := by rw [← add_div, div_le_one hL]; exact hxy
        linarith
      have ht1 : 0 ≤ t1 := div_nonneg hx hL.le
      have ht2 : 0 ≤ t2 := div_nonneg hy hL.le
      let w : Fin 3 → ℝ := ![t0, t1, t2]
      let pts : Fin 3 → Plane := ![p, q, r]
      have hw (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> assumption
      have hwsum : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, t0]; ring
      have hmem : ∑ i, w i • pts i ∈ S := by
        rw [hS]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hwsum
          (fun i _ => subset_convexHull _ _ (by fin_cases i <;> simp [pts]))
      refine ⟨∑ i, w i • pts i, hmem, ?_⟩
      have hlin : (∑ i, w i • pts i) - p = t1 • (q - p) + t2 • (r - p) := by
        simp [w, pts, Fin.sum_univ_three, t0]
        module
      rw [htoXY_apply, hlin, map_add, map_smul, map_smul, hΦ_qp, hΦ_rp]
      ext <;> simp [t1, t2, hL.ne']
  let isUp (i : Fin n) : Bool := decide (0 < d i)
  let s (i : Fin n) : ℝ := ((d i).natAbs : ℝ)
  let ab (i : Fin n) : ℝ × ℝ := toXYH (((d i : ℝ) / L) • p + v i)
  let a (i : Fin n) : ℝ := (ab i).1
  let b (i : Fin n) : ℝ := (ab i).2
  have hs_pos (i : Fin n) : 0 < s i := by
    have hpos : 0 < (d i).natAbs := Int.natAbs_pos.mpr (d_nz i)
    dsimp [s]
    exact_mod_cast hpos
  have hinj_side : ∀ i j, i ≠ j → isUp i = isUp j → s i ≠ s j := by
    intro i j hij hup heq
    dsimp [s] at heq
    have habs : (d i).natAbs = (d j).natAbs := by exact_mod_cast heq
    apply hij (d_inj _)
    by_cases hi0 : 0 < d i <;> by_cases hj0 : 0 < d j <;> simp [isUp, hi0, hj0] at hup <;> omega
  have hT_img (i : Fin n) : toXYH '' T i = boxTile (isUp i) (a i) (b i) (s i) := by
    have heq_map (z : Plane) : toXYH (((d i : ℝ) / L) • z + v i) =
        ((d i : ℝ) / L) • toXYH z + ab i := by
      simp only [htoXY_apply, ab]
      have hsub : ((d i : ℝ) / L) • z + v i - p = ((d i : ℝ) / L) • (z - p) + (((d i : ℝ) / L) • p + v i - p) := by
        module
      rw [hsub, map_add, map_smul]
    rw [place i, Set.image_image]
    have hcomp : (fun x => toXYH (((d i : ℝ) / L) • x + v i)) '' S =
        (fun w => ((d i : ℝ) / L) • w + ab i) '' (toXYH '' S) := by
      rw [Set.image_image]
      ext u
      simp only [Set.mem_image, heq_map]
    rw [hcomp, hS_img]
    by_cases hdi : 0 < d i
    · have hup : isUp i = true := by simp [isUp, hdi]
      have hratio : ((d i : ℝ) / L) * L = s i := by
        rw [div_mul_cancel₀ _ hL.ne']
        have hposd : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hdi
        have hcast : ((d i).natAbs : ℝ) = |(d i : ℝ)| := by
          simp
        dsimp [s]
        rw [hcast, abs_of_pos hposd]
      rw [hup]
      ext ⟨x, y⟩
      simp only [boxTile, ↓reduceIte, mem_ofPred_eq, Set.mem_image, stdTri]
      constructor
      · rintro ⟨⟨u, v0⟩, ⟨hu, hv0, huv⟩, hxy⟩
        have hpos : 0 ≤ (d i : ℝ) / L := div_nonneg (by exact_mod_cast hdi.le) hL.le
        have hsum : x + y = ((d i : ℝ) / L) * (u + v0) + (a i + b i) := by
          have hx := congrArg Prod.fst hxy
          have hy := congrArg Prod.snd hxy
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
          dsimp [a, b]; linarith
        have hx1 : a i ≤ x := by
          have hx := congrArg Prod.fst hxy
          simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx
          dsimp [a]; nlinarith
        have hy1 : b i ≤ y := by
          have hy := congrArg Prod.snd hxy
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hy
          dsimp [b]; nlinarith
        have hxy1 : x + y ≤ a i + b i + s i := by
          rw [hsum, ← hratio]
          nlinarith [mul_le_mul_of_nonneg_left huv hpos]
        exact ⟨hx1, hy1, hxy1⟩
      · rintro ⟨hx, hy, hxy⟩
        have hd_pos : 0 < (d i : ℝ) / L := div_pos (by exact_mod_cast hdi) hL
        let u := (x - a i) / ((d i : ℝ) / L)
        let v0 := (y - b i) / ((d i : ℝ) / L)
        refine ⟨(u, v0), ⟨div_nonneg (by linarith) hd_pos.le, div_nonneg (by linarith) hd_pos.le, ?_⟩, ?_⟩
        · rw [← add_div, div_le_iff₀ hd_pos, mul_comm L, hratio]
          linarith
        · ext <;> dsimp [u, v0, a, b] <;> field_simp [(by exact_mod_cast d_nz i : (d i : ℝ) ≠ 0), hL.ne'] <;> ring
    · have hdn : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdi) (d_nz i)
      have hup : isUp i = false := by simp [isUp, hdi]
      have hratio : ((d i : ℝ) / L) * L = -s i := by
        rw [div_mul_cancel₀ _ hL.ne']
        have hnegd : (d i : ℝ) < 0 := by exact_mod_cast hdn
        have hcast : ((d i).natAbs : ℝ) = |(d i : ℝ)| := by
          simp
        dsimp [s]
        rw [hcast, abs_of_neg hnegd, neg_neg]
      rw [hup]
      ext ⟨x, y⟩
      simp only [boxTile, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, Set.mem_image, stdTri]
      constructor
      · rintro ⟨⟨u, v0⟩, ⟨hu, hv0, huv⟩, hxy⟩
        have hneg : (d i : ℝ) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdn.le) hL.le
        have hsum : x + y = ((d i : ℝ) / L) * (u + v0) + (a i + b i) := by
          have hx := congrArg Prod.fst hxy
          have hy := congrArg Prod.snd hxy
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
          dsimp [a, b]; linarith
        have hx1 : x ≤ a i := by
          have hx := congrArg Prod.fst hxy
          simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx
          dsimp [a]; nlinarith
        have hy1 : y ≤ b i := by
          have hy := congrArg Prod.snd hxy
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hy
          dsimp [b]; nlinarith
        have hxy1 : a i + b i - s i ≤ x + y := by
          rw [hsum]
          have hmul : ((d i : ℝ) / L) * L ≤ ((d i : ℝ) / L) * (u + v0) :=
            mul_le_mul_of_nonpos_left huv hneg
          linarith
        exact ⟨hx1, hy1, hxy1⟩
      · rintro ⟨hx, hy, hxy⟩
        have hd_neg : (d i : ℝ) / L < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hdn) hL
        let u := (x - a i) / ((d i : ℝ) / L)
        let v0 := (y - b i) / ((d i : ℝ) / L)
        refine ⟨(u, v0), ⟨div_nonneg_of_nonpos (by linarith) hd_neg.le,
            div_nonneg_of_nonpos (by linarith) hd_neg.le, ?_⟩, ?_⟩
        · rw [← add_div, div_le_iff_of_neg hd_neg, mul_comm L, hratio]
          linarith
        · ext <;> dsimp [u, v0, a, b] <;> field_simp [(by exact_mod_cast d_nz i : (d i : ℝ) ≠ 0), hL.ne'] <;> ring
  refine ⟨isUp, a, b, s, hs_pos, hinj_side, ?_, ?_⟩
  · have hu : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = toXYH '' ⋃ i, T i := by
      rw [Set.image_iUnion]
      exact iUnion_congr (fun i => (hT_img i).symm)
    rw [hu, cover, hS_img]
  · intro i j hij
    rw [← hT_img i, ← hT_img j, ← toXYH.image_interior, ← toXYH.image_interior]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (dis i j hij) hx (toXYH.injective hyx ▸ hy)


def minY (isUp : Fin n → Bool) (b s : Fin n → ℝ) (i : Fin n) : ℝ :=
  if isUp i then b i else b i - s i

def maxY (isUp : Fin n → Bool) (b s : Fin n → ℝ) (i : Fin n) : ℝ :=
  if isUp i then b i + s i else b i

def leftX (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  if isUp i then a i else a i + b i - s i - y

def rightX (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  if isUp i then a i + b i + s i - y else a i

lemma mem_boxTile_iff (isUp : Bool) (a b s x y : ℝ) :
    (x, y) ∈ boxTile isUp a b s ↔
      (if isUp then b else b - s) ≤ y ∧ y ≤ (if isUp then b + s else b) ∧
      (if isUp then a else a + b - s - y) ≤ x ∧ x ≤ (if isUp then a + b + s - y else a) := by
  cases isUp <;> simp [boxTile] <;> constructor <;> intro h <;>
    first | exact ⟨by linarith, by linarith, by linarith⟩ | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mem_interior_boxTile_iff (isUp : Bool) (a b s x y : ℝ) :
    (x, y) ∈ interior (boxTile isUp a b s) ↔
      (if isUp then b else b - s) < y ∧ y < (if isUp then b + s else b) ∧
      (if isUp then a else a + b - s - y) < x ∧ x < (if isUp then a + b + s - y else a) := by
  rw [interior_boxTile]
  cases isUp <;> simp <;> constructor <;> intro h <;>
    first | exact ⟨by linarith, by linarith, by linarith⟩ | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma width_formula (isUp : Bool) (a b s y : ℝ) :
    (if isUp then a + b + s - y else a) - (if isUp then a else a + b - s - y) =
      if isUp then (b + s) - y else y - (b - s) := by
  cases isUp <;> simp <;> ring

lemma leftX_lt_rightX {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (_hs : ∀ i, 0 < s i) {i : Fin n} {y : ℝ}
    (hy1 : minY isUp b s i < y) (hy2 : y < maxY isUp b s i) :
    leftX isUp a b s i y < rightX isUp a b s i y := by
  have hdiff := width_formula (isUp i) (a i) (b i) (s i) y
  change rightX isUp a b s i y - leftX isUp a b s i y = _ at hdiff
  dsimp [minY, maxY] at hy1 hy2
  cases hu : isUp i <;> simp [hu] at hy1 hy2 hdiff <;> linarith

lemma bounds_of_subset_stdTri {L : ℝ} {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L) (i : Fin n) :
    0 ≤ minY isUp b s i ∧ minY isUp b s i < maxY isUp b s i ∧ maxY isUp b s i ≤ L := by
  have hsub : boxTile (isUp i) (a i) (b i) (s i) ⊆ stdTri L :=
    hcover ▸ Set.subset_iUnion (fun j => boxTile (isUp j) (a j) (b j) (s j)) i
  have hs0 := hs i
  cases hu : isUp i
  · have h1 : (a i, b i - s i) ∈ boxTile false (a i) (b i) (s i) := by
      rw [mem_boxTile_iff]; dsimp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h2 : (a i, b i) ∈ boxTile false (a i) (b i) (s i) := by
      rw [mem_boxTile_iff]; dsimp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have s1 := hsub (hu ▸ h1)
    have s2 := hsub (hu ▸ h2)
    simp only [stdTri, mem_ofPred_eq] at s1 s2
    simp only [minY, maxY, hu, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s1.2.1, by linarith [hs0], by linarith [s2.1, s2.2.2]⟩
  · have h1 : (a i, b i) ∈ boxTile true (a i) (b i) (s i) := by
      rw [mem_boxTile_iff]; dsimp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h2 : (a i, b i + s i) ∈ boxTile true (a i) (b i) (s i) := by
      rw [mem_boxTile_iff]; dsimp; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have s1 := hsub (hu ▸ h1)
    have s2 := hsub (hu ▸ h2)
    simp only [stdTri, mem_ofPred_eq] at s1 s2
    simp only [minY, maxY, hu, ↓reduceIte]
    exact ⟨s1.2.1, by linarith [hs0], by linarith [s2.1, s2.2.2]⟩

-- 1D interval partition lemma:
-- If non-empty list of tiles has disjoint open intervals (l_p, r_p) and their closed intervals cover [A, B],
-- and they are sorted by l_p at yMid (or directly by r_p <= l_{p+1}), then they form an exact partition.



-- Pure 1D interval partition lemma on a sorted list of (left, right) pairs
lemma interval_partition_of_sorted :
    ∀ (l : List (ℝ × ℝ)) (A B : ℝ),
      l ≠ [] →
      A < B →
      l.Pairwise (fun u v => u.1 ≤ v.1) →
      (∀ u ∈ l, u.1 < u.2) →
      (∀ u ∈ l, A ≤ u.1 ∧ u.2 ≤ B) →
      (∀ i j, i < l.length → j < l.length → i ≠ j →
        Disjoint (Set.Ioo l[i]!.1 l[i]!.2) (Set.Ioo l[j]!.1 l[j]!.2)) →
      (∀ x ∈ Set.Icc A B, ∃ u ∈ l, u.1 ≤ x ∧ x ≤ u.2) →
      l[0]!.1 = A ∧ l.getLast!.2 = B ∧
        ∀ p, p + 1 < l.length → l[p]!.2 = l[p + 1]!.1 := by
  intro l
  induction l with
  | nil => intro _ _ h; exact absurd rfl h
  | cons u rest ih =>
    intro A B _ hAB hsort hlt hbd hdis hcov
    have hu_lt : u.1 < u.2 := hlt u (by simp)
    have hu_bd : A ≤ u.1 ∧ u.2 ≤ B := hbd u (by simp)
    have hdis_u : ∀ (j : ℕ) (hj : j < rest.length), u.2 ≤ rest[j].1 := by
      intro j hj
      have hj_le : u.1 ≤ rest[j].1 := (List.pairwise_cons.mp hsort).1 rest[j] (List.getElem_mem hj)
      have hj_lt : rest[j].1 < rest[j].2 := hlt rest[j] (List.mem_cons_of_mem u (List.getElem_mem hj))
      by_contra! hbad
      let m0 := (rest[j].1 + min u.2 rest[j].2) / 2
      have hm1 : m0 ∈ Set.Ioo u.1 u.2 :=
        ⟨by dsimp [m0]; linarith [hj_le, hbad, hj_lt, lt_min hbad hj_lt],
         by dsimp [m0]; linarith [min_le_left u.2 rest[j].2]⟩
      have hm2 : m0 ∈ Set.Ioo rest[j].1 rest[j].2 :=
        ⟨by dsimp [m0]; linarith [lt_min hbad hj_lt],
         by dsimp [m0]; linarith [min_le_right u.2 rest[j].2]⟩
      have hd := hdis 0 (j + 1) (by simp) (by simp [hj]) (by omega)
      have h0 : (u :: rest)[0]! = u := rfl
      have hj1 : (u :: rest)[j + 1]! = rest[j] := by
        rw [getElem!_pos _ (j + 1) (by simp [hj])]; rfl
      rw [h0, hj1] at hd
      exact Set.disjoint_left.mp hd hm1 hm2
    have hu_left : u.1 = A := by
      by_contra hne
      have hltA : A < u.1 := lt_of_le_of_ne hu_bd.1 (Ne.symm hne)
      let x := (A + u.1) / 2
      have hx : x ∈ Set.Icc A B := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      obtain ⟨v, hv, hvx⟩ := hcov x hx
      rcases List.mem_cons.mp hv with rfl | hmem
      · dsimp [x] at hvx; linarith
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        have := hdis_u j hj
        dsimp [x] at hvx; linarith
    cases rest with
    | nil =>
      refine ⟨by simp [hu_left], ?_, fun p hp => by simp at hp⟩
      by_contra hne
      have hrtB : u.2 < B := lt_of_le_of_ne hu_bd.2 hne
      let x := (u.2 + B) / 2
      have hx : x ∈ Set.Icc A B := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      obtain ⟨v, hv, hvx⟩ := hcov x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      dsimp [x] at hvx; linarith
    | cons v rest' =>
      have hrv : u.2 ≤ v.1 := hdis_u 0 (by simp)
      have hrest_ne : v :: rest' ≠ [] := by simp
      have hv_lt : v.1 < v.2 := hlt v (by simp)
      have hv_bd : A ≤ v.1 ∧ v.2 ≤ B := hbd v (by simp)
      have huB : u.2 < B := by linarith
      have hu2_eq_v1 : u.2 = v.1 := by
        by_contra hne
        have hltv : u.2 < v.1 := lt_of_le_of_ne hrv hne
        let x := (u.2 + v.1) / 2
        have hx : x ∈ Set.Icc A B := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
        obtain ⟨w, hw, hwx⟩ := hcov x hx
        rcases List.mem_cons.mp hw with hwu | hw'
        · rw [hwu] at hwx; dsimp [x] at hwx; linarith
        · rcases List.mem_cons.mp hw' with hwv | hw''
          · rw [hwv] at hwx; dsimp [x] at hwx; linarith
          · have hvw := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 w hw''
            dsimp [x] at hwx; linarith
      have hrest_sort : (v :: rest').Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hsort).2
      have hrest_lt : ∀ w ∈ v :: rest', w.1 < w.2 := fun w hw => hlt w (List.mem_cons_of_mem u hw)
      have hrest_bd : ∀ w ∈ v :: rest', u.2 ≤ w.1 ∧ w.2 ≤ B := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact ⟨hdis_u j hj, (hbd _ (List.mem_cons_of_mem u (List.getElem_mem hj))).2⟩
      have hrest_dis : ∀ i j, i < (v :: rest').length → j < (v :: rest').length → i ≠ j →
          Disjoint (Set.Ioo (v :: rest')[i]!.1 (v :: rest')[i]!.2) (Set.Ioo (v :: rest')[j]!.1 (v :: rest')[j]!.2) := by
        intro i j hi hj hij
        have hd := hdis (i + 1) (j + 1) (by simpa using Nat.succ_lt_succ hi) (by simpa using Nat.succ_lt_succ hj) (by omega)
        have hi1 : (u :: v :: rest')[i + 1]! = (v :: rest')[i]! := by
          rw [getElem!_pos _ (i + 1) (by simpa using Nat.succ_lt_succ hi), getElem!_pos _ i hi]; rfl
        have hj1 : (u :: v :: rest')[j + 1]! = (v :: rest')[j]! := by
          rw [getElem!_pos _ (j + 1) (by simpa using Nat.succ_lt_succ hj), getElem!_pos _ j hj]; rfl
        rwa [hi1, hj1] at hd
      have hrest_cov : ∀ x ∈ Set.Icc u.2 B, ∃ w ∈ v :: rest', w.1 ≤ x ∧ x ≤ w.2 := by
        intro x hx
        by_cases hxeq : x = u.2
        · subst hxeq
          exact ⟨v, by simp, hu2_eq_v1.symm.le, hu2_eq_v1 ▸ hv_lt.le⟩
        · have hx' : u.2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxeq)
          obtain ⟨w, hw, hwx⟩ := hcov x ⟨by linarith, hx.2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · linarith
          · exact ⟨w, hw', hwx⟩
      have ih_res := ih u.2 B hrest_ne huB hrest_sort hrest_lt hrest_bd hrest_dis hrest_cov
      refine ⟨by simp [hu_left], ?_, ?_⟩
      · simpa using ih_res.2.1
      · intro p hp
        cases p with
        | zero => simp [hu2_eq_v1]
        | succ p' =>
          have hp' : p' + 1 < (v :: rest').length := by simpa using hp
          exact ih_res.2.2 p' hp'

noncomputable def insertBy {α : Type*} (key : α → ℝ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

noncomputable def sortBy {α : Type*} (key : α → ℝ) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)

lemma mem_insertBy {α : Type*} (key : α → ℝ) (x z : α) (l : List α) :
    z ∈ insertBy key x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    dsimp [insertBy]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

lemma mem_sortBy {α : Type*} (key : α → ℝ) (z : α) (l : List α) :
    z ∈ sortBy key l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    dsimp [sortBy]
    rw [mem_insertBy, ih, List.mem_cons]

lemma nodup_insertBy {α : Type*} (key : α → ℝ) (x : α) (l : List α)
    (hl : l.Nodup) (hx : x ∉ l) : (insertBy key x l).Nodup := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    dsimp [insertBy]
    split_ifs
    · exact List.nodup_cons.mpr ⟨hx, hl⟩
    · have hys := List.nodup_cons.mp hl
      have hxy : x ≠ y := fun h => hx (by simp [h])
      have hx_ys : x ∉ ys := fun h => hx (by simp [h])
      refine List.nodup_cons.mpr ⟨?_, ih hys.2 hx_ys⟩
      intro hy
      rw [mem_insertBy] at hy
      rcases hy with rfl | hy'
      · exact hxy rfl
      · exact hys.1 hy'

lemma nodup_sortBy {α : Type*} (key : α → ℝ) (l : List α) (hl : l.Nodup) :
    (sortBy key l).Nodup := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    have hxs := List.nodup_cons.mp hl
    refine nodup_insertBy key x (sortBy key xs) (ih hxs.2) ?_
    rw [mem_sortBy]
    exact hxs.1

lemma pairwise_insertBy {α : Type*} (key : α → ℝ) (x : α) (l : List α)
    (hl : l.Pairwise (fun a b => key a ≤ key b)) :
    (insertBy key x l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    dsimp [insertBy]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact le_trans hxy ((List.pairwise_cons.mp hl).1 z hzs)
    · have hyx : key y ≤ key x := le_of_not_ge hxy
      have hys := List.pairwise_cons.mp hl
      refine List.pairwise_cons.mpr ⟨?_, ih hys.2⟩
      intro z hz
      rw [mem_insertBy] at hz
      rcases hz with rfl | hzs
      · exact hyx
      · exact hys.1 z hzs

lemma pairwise_sortBy {α : Type*} (key : α → ℝ) (l : List α) :
    (sortBy key l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => exact pairwise_insertBy key x (sortBy key xs) ih

noncomputable def midX (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) : ℝ :=
  (leftX isUp a b s i y + rightX isUp a b s i y) / 2

lemma leftX_affine (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    leftX isUp a b s i y = leftX isUp a b s i 0 + (if isUp i then (0 : ℝ) else -1) * y := by
  dsimp [leftX]
  cases isUp i
  · simp; ring
  · simp

lemma rightX_affine (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    rightX isUp a b s i y = rightX isUp a b s i 0 + (if isUp i then (-1 : ℝ) else 0) * y := by
  dsimp [rightX]
  cases isUp i
  · simp
  · simp; ring

lemma midX_affine (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (_y y1 y2 t : ℝ) :
    midX isUp a b s i ((1 - t) * y1 + t * y2) =
      (1 - t) * midX isUp a b s i y1 + t * midX isUp a b s i y2 := by
  dsimp [midX, leftX, rightX]
  cases isUp i <;> simp <;> ring

lemma affine_eq_of_two_pts (c1 c2 d1 d2 y1 y2 : ℝ) (hne : y1 ≠ y2)
    (h1 : c1 + d1 * y1 = c2 + d2 * y1) (h2 : c1 + d1 * y2 = c2 + d2 * y2) :
    c1 = c2 ∧ d1 = d2 := by
  have hd : (d1 - d2) * (y1 - y2) = 0 := by linarith
  have hdd : d1 = d2 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hne))
  subst hdd
  exact ⟨by linarith, rfl⟩

lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (id : ℕ) (hid : id < l.length) : l.idxOf l[id] = id := by
  induction l generalizing id with
  | nil => simp at hid
  | cons a as ih =>
    have has := List.nodup_cons.mp hl
    cases id with
    | zero => simp
    | succ id' =>
      have hid' : id' < as.length := by simpa using hid
      have hne : a ≠ as[id'] := fun h => has.1 (h ▸ List.getElem_mem hid')
      simp [List.idxOf_cons, beq_false_of_ne hne, ih has.2 id' hid']

structure StripGeomData (n : ℕ) (L : ℝ) (isUp : Fin n → Bool) (a b s : Fin n → ℝ) where
  ys : List ℝ
  m : ℕ
  hm_pos : 1 ≤ m
  hm_len : ys.length = m + 1
  ys_sorted : ys.Pairwise (· < ·)
  ys_zero : ys[0]! = 0
  ys_top : ys[m]! = L
  dy : ℕ → ℝ
  dy_def : ∀ k, dy k = ys[k + 1]! - ys[k]!
  dy_pos : ∀ k < m, 0 < dy k
  birthIdx : Fin n → ℕ
  dieIdx : Fin n → ℕ
  idx_lt : ∀ i, birthIdx i < dieIdx i ∧ dieIdx i ≤ m
  ys_birth : ∀ i, ys[birthIdx i]! = minY isUp b s i
  ys_die : ∀ i, ys[dieIdx i]! = maxY isUp b s i
  tile_sum_dy : ∀ i, ∑ k ∈ Finset.Ico (birthIdx i) (dieIdx i), dy k = s i
  sum_dy_total : ∑ k ∈ Finset.range m, dy k = L
  ys_origin : ∀ k, 0 < k → k < m → (∃ i, birthIdx i = k) ∨ (∃ i, dieIdx i = k)

noncomputable def buildStripGeomData {n : ℕ} {L : ℝ} (hL : 0 < L)
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L) :
    StripGeomData n L isUp a b s := by
  classical
  let YSet : Finset ℝ := ({0, L} : Finset ℝ) ∪ Finset.univ.image (minY isUp b s) ∪
    Finset.univ.image (maxY isUp b s)
  let ys : List ℝ := YSet.sort (· ≤ ·)
  have hmem_ys : ∀ y, y ∈ ys ↔ y ∈ YSet := fun y => Finset.mem_sort (r := (· ≤ ·))
  have h0_mem : (0 : ℝ) ∈ ys := (hmem_ys 0).mpr (by simp [YSet])
  have hL_mem : L ∈ ys := (hmem_ys L).mpr (by simp [YSet])
  have hbd_ys : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ L := by
    intro y hy
    rw [hmem_ys] at hy
    simp only [YSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨le_rfl, hL.le⟩
    · exact ⟨hL.le, le_rfl⟩
    · have hb := bounds_of_subset_stdTri hs hcover i
      exact ⟨hb.1, le_trans hb.2.1.le hb.2.2⟩
    · have hb := bounds_of_subset_stdTri hs hcover i
      exact ⟨le_trans hb.1 hb.2.1.le, hb.2.2⟩
  have hsort_le : ys.Pairwise (· ≤ ·) := Finset.pairwise_sort YSet (· ≤ ·)
  have hnodup : ys.Nodup := Finset.sort_nodup YSet (· ≤ ·)
  have hsort_lt : ys.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hle := (List.pairwise_iff_getElem.mp hsort_le) p q hp hq hpq
    exact lt_of_le_of_ne hle (hnodup.getElem_inj_iff.not.mpr hpq.ne)
  have hlen2 : 2 ≤ ys.length := by
    obtain ⟨p0, hp0, h0eq⟩ := List.mem_iff_getElem.mp h0_mem
    obtain ⟨pL, hpL, hLeq⟩ := List.mem_iff_getElem.mp hL_mem
    have hne : p0 ≠ pL := by
      intro h; subst h; linarith
    omega
  let m := ys.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_len : ys.length = m + 1 := by omega
  have hys_zero : ys[0]! = 0 := by
    have h0pos : 0 < ys.length := by omega
    rw [getElem!_pos ys 0 h0pos]
    have hmem0 : ys[0] ∈ ys := List.getElem_mem h0pos
    have hge := (hbd_ys ys[0] hmem0).1
    obtain ⟨p0, hp0, h0eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hle : ys[0] ≤ ys[p0] := by
      by_cases hz : p0 = 0
      · subst hz; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort_le) 0 p0 h0pos hp0 (Nat.pos_of_ne_zero hz)
    linarith
  have hys_top : ys[m]! = L := by
    have hmpos : m < ys.length := by omega
    rw [getElem!_pos ys m hmpos]
    have hmemm : ys[m] ∈ ys := List.getElem_mem hmpos
    have hleL := (hbd_ys ys[m] hmemm).2
    obtain ⟨pL, hpL, hLeq⟩ := List.mem_iff_getElem.mp hL_mem
    have hge : ys[pL] ≤ ys[m] := by
      by_cases hpm : pL = m
      · subst hpm; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsort_le) pL m hpL hmpos (by omega)
    linarith
  let dy : ℕ → ℝ := fun k => ys[k + 1]! - ys[k]!
  have hdy_pos : ∀ k < m, 0 < dy k := by
    intro k hk
    dsimp [dy]
    rw [getElem!_pos ys (k + 1) (by omega), getElem!_pos ys k (by omega)]
    have := (List.pairwise_iff_getElem.mp hsort_lt) k (k + 1) (by omega) (by omega) (by omega)
    linarith
  let birthIdx : Fin n → ℕ := fun i => ys.idxOf (minY isUp b s i)
  let dieIdx : Fin n → ℕ := fun i => ys.idxOf (maxY isUp b s i)
  have hmin_mem : ∀ i, minY isUp b s i ∈ ys := fun i =>
    (hmem_ys _).mpr (by simp [YSet])
  have hmax_mem : ∀ i, maxY isUp b s i ∈ ys := fun i =>
    (hmem_ys _).mpr (by simp [YSet])
  have hys_birth : ∀ i, ys[birthIdx i]! = minY isUp b s i := by
    intro i
    have hlt := List.idxOf_lt_length_iff.mpr (hmin_mem i)
    rw [getElem!_pos ys (birthIdx i) hlt]
    exact List.getElem_idxOf hlt
  have hys_die : ∀ i, ys[dieIdx i]! = maxY isUp b s i := by
    intro i
    have hlt := List.idxOf_lt_length_iff.mpr (hmax_mem i)
    rw [getElem!_pos ys (dieIdx i) hlt]
    exact List.getElem_idxOf hlt
  have hidx_lt : ∀ i, birthIdx i < dieIdx i ∧ dieIdx i ≤ m := by
    intro i
    have hblt := List.idxOf_lt_length_iff.mpr (hmin_mem i)
    have hdlt := List.idxOf_lt_length_iff.mpr (hmax_mem i)
    refine ⟨?_, by dsimp [dieIdx]; omega⟩
    have hlt_val := (bounds_of_subset_stdTri hs hcover i).2.1
    rw [← hys_birth i, ← hys_die i, getElem!_pos ys _ hblt, getElem!_pos ys _ hdlt] at hlt_val
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · simp only [heq] at hlt_val; exact lt_irrefl _ hlt_val
    · have := (List.pairwise_iff_getElem.mp hsort_lt) (dieIdx i) (birthIdx i) hdlt hblt hgt
      linarith
  have htel : ∀ a b, a ≤ b → ∑ k ∈ Finset.Ico a b, dy k = ys[b]! - ys[a]! := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
        dsimp [dy]
        ring
  have htile_sum : ∀ i, ∑ k ∈ Finset.Ico (birthIdx i) (dieIdx i), dy k = s i := by
    intro i
    rw [htel (birthIdx i) (dieIdx i) (hidx_lt i).1.le, hys_die i, hys_birth i]
    dsimp [minY, maxY]
    cases isUp i <;> simp
  have htot_sum : ∑ k ∈ Finset.range m, dy k = L := by
    rw [← Nat.Ico_zero_eq_range, htel 0 m (Nat.zero_le m), hys_top, hys_zero]
    ring
  have hys_origin : ∀ k, 0 < k → k < m → (∃ i, birthIdx i = k) ∨ (∃ i, dieIdx i = k) := by
    intro k hk0 hkm
    have hk_lt : k < ys.length := by omega
    have hmemk : ys[k] ∈ ys := List.getElem_mem hk_lt
    rw [hmem_ys] at hmemk
    simp only [YSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hmemk
    have hgt0 : 0 < ys[k] := by
      rw [← hys_zero, getElem!_pos ys 0 (by omega)]
      exact (List.pairwise_iff_getElem.mp hsort_lt) 0 k (by omega) hk_lt hk0
    have hltL : ys[k] < L := by
      rw [← hys_top, getElem!_pos ys m (by omega)]
      exact (List.pairwise_iff_getElem.mp hsort_lt) k m hk_lt (by omega) hkm
    rcases hmemk with ((heq0 | heqL) | ⟨i, hi⟩) | ⟨i, hi⟩
    · linarith
    · linarith
    · left; exact ⟨i, by dsimp [birthIdx]; rw [hi]; exact idxOf_getElem_of_nodup hnodup k hk_lt⟩
    · right; exact ⟨i, by dsimp [dieIdx]; rw [hi]; exact idxOf_getElem_of_nodup hnodup k hk_lt⟩
  exact {
    ys := ys, m := m, hm_pos := hm_pos, hm_len := hm_len, ys_sorted := hsort_lt,
    ys_zero := hys_zero, ys_top := hys_top, dy := dy, dy_def := fun _ => rfl,
    dy_pos := hdy_pos, birthIdx := birthIdx, dieIdx := dieIdx, idx_lt := hidx_lt,
    ys_birth := hys_birth, ys_die := hys_die, tile_sum_dy := htile_sum, sum_dy_total := htot_sum,
    ys_origin := hys_origin
  }

lemma ys_lt_iff {n : ℕ} {L : ℝ} {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (data : StripGeomData n L isUp a b s) {p q : ℕ} (hp : p ≤ data.m) (hq : q ≤ data.m) :
    data.ys[p]! < data.ys[q]! ↔ p < q := by
  have hp' : p < data.ys.length := by rw [data.hm_len]; omega
  have hq' : q < data.ys.length := by rw [data.hm_len]; omega
  rw [getElem!_pos data.ys p hp', getElem!_pos data.ys q hq']
  constructor
  · intro h
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact lt_irrefl _ h
    · have := (List.pairwise_iff_getElem.mp data.ys_sorted) q p hq' hp' hgt
      linarith
  · intro h
    exact (List.pairwise_iff_getElem.mp data.ys_sorted) p q hp' hq' h

lemma ys_le_iff {n : ℕ} {L : ℝ} {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (data : StripGeomData n L isUp a b s) {p q : ℕ} (hp : p ≤ data.m) (hq : q ≤ data.m) :
    data.ys[p]! ≤ data.ys[q]! ↔ p ≤ q := by
  rw [← not_lt, ← not_lt]
  exact not_congr (ys_lt_iff data hq hp)

lemma getLast!_eq_getElem! {α : Type*} [Inhabited α] (l : List α) (hl : l ≠ []) :
    l.getLast! = l[l.length - 1]! := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih (by simp)

lemma getLast!_map {α β : Type*} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) (hl : l ≠ []) :
    (l.map f).getLast! = f l.getLast! := by
  have hl' : l.map f ≠ [] := by simp [hl]
  rw [getLast!_eq_getElem! (l.map f) hl', getLast!_eq_getElem! l hl]
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [getElem!_pos (l.map f) ((l.map f).length - 1) (by simp; omega),
    getElem!_pos l (l.length - 1) (by omega)]
  simp

structure StripInfo (n : ℕ) [Inhabited (Fin n)] (L : ℝ) (isUp : Fin n → Bool) (a b s : Fin n → ℝ)
    (data : StripGeomData n L isUp a b s) (k : ℕ) where
  tiles : List (Fin n)
  nodup : tiles.Nodup
  mem_iff : ∀ i, i ∈ tiles ↔ data.birthIdx i ≤ k ∧ k < data.dieIdx i
  ne_nil : tiles ≠ []
  len_odd : tiles.length % 2 = 1
  isUp_pat : ∀ p < tiles.length, isUp tiles[p]! = decide (p % 2 = 0)
  left_zero : ∀ y : ℝ, leftX isUp a b s tiles[0]! y = 0
  right_top : ∀ y : ℝ, rightX isUp a b s tiles.getLast! y = L - y
  adj_eq : ∀ y : ℝ, ∀ p, p + 1 < tiles.length →
    rightX isUp a b s tiles[p]! y = leftX isUp a b s tiles[p + 1]! y
  order_on : ∀ y : ℝ, data.ys[k]! < y → y < data.ys[k + 1]! →
    ∀ p q, p < q → q < tiles.length →
      rightX isUp a b s tiles[p]! y ≤ leftX isUp a b s tiles[q]! y

noncomputable def buildStripInfo {n : ℕ} [Inhabited (Fin n)] {L : ℝ} (_hL : 0 < L)
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) (k : ℕ) (hk : k < data.m) :
    StripInfo n L isUp a b s data k := by
  let yk := data.ys[k]!
  let yk1 := data.ys[k + 1]!
  have hdyk : yk < yk1 := by
    have := data.dy_pos k hk
    rw [data.dy_def] at this
    dsimp [yk, yk1]; linarith
  have hyk_ge0 : 0 ≤ yk := by
    rw [← data.ys_zero]
    exact (ys_le_iff data (Nat.zero_le data.m) (by omega)).mpr (Nat.zero_le k)
  have hyk1_leL : yk1 ≤ L := by
    rw [← data.ys_top]
    exact (ys_le_iff data (by omega) le_rfl).mpr (by omega)
  let y1 := (yk + yk1) / 2
  have hy1_lo : yk < y1 := by dsimp [y1]; linarith
  have hy1_hi : y1 < yk1 := by dsimp [y1]; linarith
  let S := sortBy (fun i => leftX isUp a b s i y1)
    (Finset.univ.filter (fun i : Fin n => data.birthIdx i ≤ k ∧ k < data.dieIdx i)).toList
  have hnodup : S.Nodup := nodup_sortBy _ _ (Finset.nodup_toList _)
  have hmem_S : ∀ i, i ∈ S ↔ data.birthIdx i ≤ k ∧ k < data.dieIdx i := by
    intro i
    dsimp [S]
    rw [mem_sortBy, Finset.mem_toList, Finset.mem_filter]
    simp
  have hmin_le : ∀ i ∈ S, minY isUp b s i ≤ yk := by
    intro i hi
    rw [hmem_S] at hi
    rw [← data.ys_birth i]
    exact (ys_le_iff data (le_trans (data.idx_lt i).1.le (data.idx_lt i).2) (by omega)).mpr hi.1
  have hmax_ge : ∀ i ∈ S, yk1 ≤ maxY isUp b s i := by
    intro i hi
    rw [hmem_S] at hi
    rw [← data.ys_die i]
    exact (ys_le_iff data (by omega) (data.idx_lt i).2).mpr hi.2
  have hcov_y : ∀ y : ℝ, yk < y → y < yk1 →
      ∀ x ∈ Set.Icc 0 (L - y), ∃ i ∈ S, leftX isUp a b s i y ≤ x ∧ x ≤ rightX isUp a b s i y := by
    intro y hy_lo hy_hi x hx
    have hy0 : 0 ≤ y := le_trans hyk_ge0 hy_lo.le
    have hxy : x + y ≤ L := by linarith [hx.2]
    have hmem_tri : (x, y) ∈ stdTri L := by
      simp only [stdTri, mem_ofPred_eq]
      exact ⟨hx.1, hy0, hxy⟩
    rw [← hcover, Set.mem_iUnion] at hmem_tri
    obtain ⟨i, hi⟩ := hmem_tri
    rw [mem_boxTile_iff] at hi
    have hb_le : data.birthIdx i ≤ k := by
      have hmin_y : data.ys[data.birthIdx i]! ≤ yk1 := by
        rw [data.ys_birth i]; exact le_trans hi.1 hy_hi.le
      have hlt_b : data.ys[data.birthIdx i]! < data.ys[k + 1]! := by
        rw [data.ys_birth i]; exact lt_of_le_of_lt hi.1 hy_hi
      have hlt_idx := (ys_lt_iff data (le_trans (data.idx_lt i).1.le (data.idx_lt i).2) (by omega)).mp hlt_b
      omega
    have hd_gt : k < data.dieIdx i := by
      have hlt_d : data.ys[k]! < data.ys[data.dieIdx i]! := by
        rw [data.ys_die i]; exact lt_of_lt_of_le hy_lo hi.2.1
      exact (ys_lt_iff data (by omega) (data.idx_lt i).2).mp hlt_d
    exact ⟨i, (hmem_S i).mpr ⟨hb_le, hd_gt⟩, hi.2.2.1, hi.2.2.2⟩
  have hS_ne : S ≠ [] := by
    obtain ⟨i, hi, _⟩ := hcov_y y1 hy1_lo hy1_hi 0 ⟨le_rfl, by linarith⟩
    exact List.ne_nil_of_mem hi
  have hdis_y : ∀ y : ℝ, yk < y → y < yk1 → ∀ p q, p < S.length → q < S.length → p ≠ q →
      Disjoint (Set.Ioo (leftX isUp a b s S[p]! y) (rightX isUp a b s S[p]! y))
        (Set.Ioo (leftX isUp a b s S[q]! y) (rightX isUp a b s S[q]! y)) := by
    intro y hy_lo hy_hi p q hp hq hpq
    have hne : S[p]! ≠ S[q]! := by
      rw [getElem!_pos S p hp, getElem!_pos S q hq]
      exact (hnodup.getElem_inj_iff.not).mpr hpq
    refine Set.disjoint_left.mpr fun x hxp hxq => ?_
    have hp_mem : S[p]! ∈ S := getElem!_pos S p hp ▸ List.getElem_mem hp
    have hq_mem : S[q]! ∈ S := getElem!_pos S q hq ▸ List.getElem_mem hq
    have hp_int : (x, y) ∈ interior (boxTile (isUp S[p]!) (a S[p]!) (b S[p]!) (s S[p]!)) := by
      rw [mem_interior_boxTile_iff]
      exact ⟨lt_of_le_of_lt (hmin_le _ hp_mem) hy_lo, lt_of_lt_of_le hy_hi (hmax_ge _ hp_mem),
        hxp.1, hxp.2⟩
    have hq_int : (x, y) ∈ interior (boxTile (isUp S[q]!) (a S[q]!) (b S[q]!) (s S[q]!)) := by
      rw [mem_interior_boxTile_iff]
      exact ⟨lt_of_le_of_lt (hmin_le _ hq_mem) hy_lo, lt_of_lt_of_le hy_hi (hmax_ge _ hq_mem),
        hxq.1, hxq.2⟩
    exact Set.disjoint_left.mp (hdis S[p]! S[q]! hne) hp_int hq_int
  have hlt_y : ∀ y : ℝ, yk < y → y < yk1 → ∀ i ∈ S, leftX isUp a b s i y < rightX isUp a b s i y := by
    intro y hy_lo hy_hi i hi
    exact leftX_lt_rightX hs (lt_of_le_of_lt (hmin_le i hi) hy_lo) (lt_of_lt_of_le hy_hi (hmax_ge i hi))
  have hbd_y : ∀ y : ℝ, yk < y → y < yk1 → ∀ i ∈ S, 0 ≤ leftX isUp a b s i y ∧ rightX isUp a b s i y ≤ L - y := by
    intro y hy_lo hy_hi i hi
    have hsub : boxTile (isUp i) (a i) (b i) (s i) ⊆ stdTri L :=
      hcover ▸ Set.subset_iUnion (fun j => boxTile (isUp j) (a j) (b j) (s j)) i
    have hy_in : minY isUp b s i ≤ y ∧ y ≤ maxY isUp b s i :=
      ⟨le_trans (hmin_le i hi) hy_lo.le, le_trans hy_hi.le (hmax_ge i hi)⟩
    have hLpt : (leftX isUp a b s i y, y) ∈ stdTri L :=
      hsub ((mem_boxTile_iff (isUp i) (a i) (b i) (s i) _ y).mpr ⟨hy_in.1, hy_in.2, le_rfl, (hlt_y y hy_lo hy_hi i hi).le⟩)
    have hRpt : (rightX isUp a b s i y, y) ∈ stdTri L :=
      hsub ((mem_boxTile_iff (isUp i) (a i) (b i) (s i) _ y).mpr ⟨hy_in.1, hy_in.2, (hlt_y y hy_lo hy_hi i hi).le, le_rfl⟩)
    simp only [stdTri, mem_ofPred_eq] at hLpt hRpt
    exact ⟨hLpt.1, by linarith [hRpt.2.2]⟩
  have hsort_y1 : S.Pairwise (fun i j => leftX isUp a b s i y1 ≤ leftX isUp a b s j y1) :=
    pairwise_sortBy _ _
  have hpart_y1 : leftX isUp a b s S[0]! y1 = 0 ∧ rightX isUp a b s S.getLast! y1 = L - y1 ∧
      ∀ p, p + 1 < S.length → rightX isUp a b s S[p]! y1 = leftX isUp a b s S[p + 1]! y1 := by
    let l1 := S.map (fun i => (leftX isUp a b s i y1, rightX isUp a b s i y1))
    have hres := interval_partition_of_sorted l1 0 (L - y1)
      (by simp [l1]; exact hS_ne) (by linarith)
      (by simpa [l1, List.pairwise_map] using hsort_y1)
      (by intro u hu; simp only [l1, List.mem_map] at hu; obtain ⟨i, hi, rfl⟩ := hu; exact hlt_y y1 hy1_lo hy1_hi i hi)
      (by intro u hu; simp only [l1, List.mem_map] at hu; obtain ⟨i, hi, rfl⟩ := hu; exact hbd_y y1 hy1_lo hy1_hi i hi)
      (by
        intro p q hp hq hpq
        have hp' : p < S.length := by simpa [l1] using hp
        have hq' : q < S.length := by simpa [l1] using hq
        have hlp : l1[p]! = (leftX isUp a b s S[p]! y1, rightX isUp a b s S[p]! y1) := by
          rw [getElem!_pos l1 p hp, getElem!_pos S p hp']; simp [l1]
        have hlq : l1[q]! = (leftX isUp a b s S[q]! y1, rightX isUp a b s S[q]! y1) := by
          rw [getElem!_pos l1 q hq, getElem!_pos S q hq']; simp [l1]
        rw [hlp, hlq]
        exact hdis_y y1 hy1_lo hy1_hi p q hp' hq' hpq)
      (by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := hcov_y y1 hy1_lo hy1_hi x hx
        exact ⟨(leftX isUp a b s i y1, rightX isUp a b s i y1), List.mem_map.mpr ⟨i, hi, rfl⟩, hxi⟩)
    have h0_pos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
    have h0eq : l1[0]! = (leftX isUp a b s S[0]! y1, rightX isUp a b s S[0]! y1) := by
      rw [getElem!_pos l1 0 (by simpa [l1] using h0_pos), getElem!_pos S 0 h0_pos]; simp [l1]
    have hlast_eq : l1.getLast! = (leftX isUp a b s S.getLast! y1, rightX isUp a b s S.getLast! y1) :=
      getLast!_map (fun i => (leftX isUp a b s i y1, rightX isUp a b s i y1)) S hS_ne
    refine ⟨?_, ?_, ?_⟩
    · have := hres.1; rw [h0eq] at this; exact this
    · have := hres.2.1; rw [hlast_eq] at this; exact this
    · intro p hp
      have hp' : p < S.length := by omega
      have hp1' : p + 1 < S.length := hp
      have hlp : l1[p]! = (leftX isUp a b s S[p]! y1, rightX isUp a b s S[p]! y1) := by
        rw [getElem!_pos l1 p (by simpa [l1] using hp'), getElem!_pos S p hp']; simp [l1]
      have hlp1 : l1[p + 1]! = (leftX isUp a b s S[p + 1]! y1, rightX isUp a b s S[p + 1]! y1) := by
        rw [getElem!_pos l1 (p + 1) (by simpa [l1] using hp1'), getElem!_pos S (p + 1) hp1']; simp [l1]
      have := hres.2.2 p (by simpa [l1] using hp)
      rw [hlp, hlp1] at this
      exact this
  have hchain_y1 : ∀ p q, p < q → q < S.length →
      rightX isUp a b s S[p]! y1 ≤ leftX isUp a b s S[q]! y1 := by
    intro p q hpq hq
    induction q with
    | zero => omega
    | succ q' ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hpq) with rfl | hlt
      · exact (hpart_y1.2.2 p hq).le
      · have h1 := ih hlt (by omega)
        have hq'_mem : S[q']! ∈ S := getElem!_pos S q' (by omega) ▸ List.getElem_mem (by omega)
        have h2 := hlt_y y1 hy1_lo hy1_hi S[q']! hq'_mem
        have h3 := hpart_y1.2.2 q' hq
        linarith
  have horder_on : ∀ y : ℝ, yk < y → y < yk1 →
      ∀ p q, p < q → q < S.length →
        rightX isUp a b s S[p]! y ≤ leftX isUp a b s S[q]! y := by
    intro y hy_lo hy_hi p q hpq hq
    have hp : p < S.length := lt_trans hpq hq
    have hp_mem : S[p]! ∈ S := getElem!_pos S p hp ▸ List.getElem_mem hp
    have hq_mem : S[q]! ∈ S := getElem!_pos S q hq ▸ List.getElem_mem hq
    have hmid_y1 : midX isUp a b s S[p]! y1 < midX isUp a b s S[q]! y1 := by
      have hp_lt := hlt_y y1 hy1_lo hy1_hi _ hp_mem
      have hq_lt := hlt_y y1 hy1_lo hy1_hi _ hq_mem
      have hrl := hchain_y1 p q hpq hq
      dsimp [midX]; linarith
    have hmid_y : midX isUp a b s S[p]! y < midX isUp a b s S[q]! y := by
      by_contra! hbad
      let d1 := midX isUp a b s S[q]! y1 - midX isUp a b s S[p]! y1
      let d2 := midX isUp a b s S[p]! y - midX isUp a b s S[q]! y
      have hd1 : 0 < d1 := by dsimp [d1]; linarith
      have hd2 : 0 ≤ d2 := by dsimp [d2]; linarith
      have hden : 0 < d1 + d2 := by linarith
      let t := d1 / (d1 + d2)
      have ht0 : 0 ≤ t := (div_pos hd1 hden).le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      let y0 := (1 - t) * y1 + t * y
      have hmin_lo : yk < min y1 y := lt_min hy1_lo hy_lo
      have hmax_hi : max y1 y < yk1 := max_lt hy1_hi hy_hi
      have hy0_ge : min y1 y ≤ y0 := by
        dsimp [y0]; nlinarith [min_le_left y1 y, min_le_right y1 y, sub_nonneg.mpr ht1]
      have hy0_le : y0 ≤ max y1 y := by
        dsimp [y0]; nlinarith [le_max_left y1 y, le_max_right y1 y, sub_nonneg.mpr ht1]
      have hy0_lo : yk < y0 := lt_of_lt_of_le hmin_lo hy0_ge
      have hy0_hi : y0 < yk1 := lt_of_le_of_lt hy0_le hmax_hi
      have hmid0 : midX isUp a b s S[p]! y0 = midX isUp a b s S[q]! y0 := by
        rw [midX_affine isUp a b s S[p]! y0 y1 y t, midX_affine isUp a b s S[q]! y0 y1 y t]
        have hdiff : ((1 - t) * midX isUp a b s S[q]! y1 + t * midX isUp a b s S[q]! y) -
            ((1 - t) * midX isUp a b s S[p]! y1 + t * midX isUp a b s S[p]! y) =
            (1 - t) * d1 - t * d2 := by dsimp [d1, d2]; ring
        have hzero : (1 - t) * d1 - t * d2 = 0 := by
          dsimp [t]; field_simp [hden.ne']; ring
        linarith
      have hp0_lt := hlt_y y0 hy0_lo hy0_hi _ hp_mem
      have hq0_lt := hlt_y y0 hy0_lo hy0_hi _ hq_mem
      have hmp : midX isUp a b s S[p]! y0 ∈ Set.Ioo (leftX isUp a b s S[p]! y0) (rightX isUp a b s S[p]! y0) :=
        ⟨by dsimp [midX]; linarith, by dsimp [midX]; linarith⟩
      have hmq : midX isUp a b s S[q]! y0 ∈ Set.Ioo (leftX isUp a b s S[q]! y0) (rightX isUp a b s S[q]! y0) :=
        ⟨by dsimp [midX]; linarith, by dsimp [midX]; linarith⟩
      rw [← hmid0] at hmq
      exact Set.disjoint_left.mp (hdis_y y0 hy0_lo hy0_hi p q hp hq hpq.ne) hmp hmq
    have hdis_pq := hdis_y y hy_lo hy_hi p q hp hq hpq.ne
    have hp_lt := hlt_y y hy_lo hy_hi _ hp_mem
    have hq_lt := hlt_y y hy_lo hy_hi _ hq_mem
    by_contra! hbad
    by_cases hrl2 : rightX isUp a b s S[q]! y ≤ leftX isUp a b s S[p]! y
    · dsimp [midX] at hmid_y; linarith
    · have hlt2 : leftX isUp a b s S[p]! y < rightX isUp a b s S[q]! y := lt_of_not_ge hrl2
      have hmx : max (leftX isUp a b s S[p]! y) (leftX isUp a b s S[q]! y) <
          min (rightX isUp a b s S[p]! y) (rightX isUp a b s S[q]! y) :=
        max_lt (lt_min hp_lt hlt2) (lt_min hbad hq_lt)
      let m0 := (max (leftX isUp a b s S[p]! y) (leftX isUp a b s S[q]! y) +
        min (rightX isUp a b s S[p]! y) (rightX isUp a b s S[q]! y)) / 2
      have hm1 : m0 ∈ Set.Ioo (leftX isUp a b s S[p]! y) (rightX isUp a b s S[p]! y) :=
        ⟨by dsimp [m0]; linarith [hmx, le_max_left (leftX isUp a b s S[p]! y) (leftX isUp a b s S[q]! y)],
         by dsimp [m0]; linarith [hmx, min_le_left (rightX isUp a b s S[p]! y) (rightX isUp a b s S[q]! y)]⟩
      have hm2 : m0 ∈ Set.Ioo (leftX isUp a b s S[q]! y) (rightX isUp a b s S[q]! y) :=
        ⟨by dsimp [m0]; linarith [hmx, le_max_right (leftX isUp a b s S[p]! y) (leftX isUp a b s S[q]! y)],
         by dsimp [m0]; linarith [hmx, min_le_right (rightX isUp a b s S[p]! y) (rightX isUp a b s S[q]! y)]⟩
      exact Set.disjoint_left.mp hdis_pq hm1 hm2
  let y2 := (y1 + yk1) / 2
  have hy2_lo : yk < y2 := by dsimp [y2]; linarith
  have hy2_hi : y2 < yk1 := by dsimp [y2]; linarith
  have hy1_ne_y2 : y1 ≠ y2 := by dsimp [y2]; linarith
  have hpart_y2 : leftX isUp a b s S[0]! y2 = 0 ∧ rightX isUp a b s S.getLast! y2 = L - y2 ∧
      ∀ p, p + 1 < S.length → rightX isUp a b s S[p]! y2 = leftX isUp a b s S[p + 1]! y2 := by
    let l2 := S.map (fun i => (leftX isUp a b s i y2, rightX isUp a b s i y2))
    have hsort_y2 : S.Pairwise (fun i j => leftX isUp a b s i y2 ≤ leftX isUp a b s j y2) := by
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      have hord := horder_on y2 hy2_lo hy2_hi p q hpq hq
      have hp_mem : S[p]! ∈ S := getElem!_pos S p hp ▸ List.getElem_mem hp
      have hp_lt := hlt_y y2 hy2_lo hy2_hi _ hp_mem
      rw [getElem!_pos S p hp] at hp_lt
      rw [getElem!_pos S p hp, getElem!_pos S q hq] at hord
      linarith
    have hres := interval_partition_of_sorted l2 0 (L - y2)
      (by simp [l2]; exact hS_ne) (by linarith)
      (by simpa [l2, List.pairwise_map] using hsort_y2)
      (by intro u hu; simp only [l2, List.mem_map] at hu; obtain ⟨i, hi, rfl⟩ := hu; exact hlt_y y2 hy2_lo hy2_hi i hi)
      (by intro u hu; simp only [l2, List.mem_map] at hu; obtain ⟨i, hi, rfl⟩ := hu; exact hbd_y y2 hy2_lo hy2_hi i hi)
      (by
        intro p q hp hq hpq
        have hp' : p < S.length := by simpa [l2] using hp
        have hq' : q < S.length := by simpa [l2] using hq
        have hlp : l2[p]! = (leftX isUp a b s S[p]! y2, rightX isUp a b s S[p]! y2) := by
          rw [getElem!_pos l2 p hp, getElem!_pos S p hp']; simp [l2]
        have hlq : l2[q]! = (leftX isUp a b s S[q]! y2, rightX isUp a b s S[q]! y2) := by
          rw [getElem!_pos l2 q hq, getElem!_pos S q hq']; simp [l2]
        rw [hlp, hlq]
        exact hdis_y y2 hy2_lo hy2_hi p q hp' hq' hpq)
      (by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := hcov_y y2 hy2_lo hy2_hi x hx
        exact ⟨(leftX isUp a b s i y2, rightX isUp a b s i y2), List.mem_map.mpr ⟨i, hi, rfl⟩, hxi⟩)
    have h0_pos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
    have h0eq : l2[0]! = (leftX isUp a b s S[0]! y2, rightX isUp a b s S[0]! y2) := by
      rw [getElem!_pos l2 0 (by simpa [l2] using h0_pos), getElem!_pos S 0 h0_pos]; simp [l2]
    have hlast_eq : l2.getLast! = (leftX isUp a b s S.getLast! y2, rightX isUp a b s S.getLast! y2) :=
      getLast!_map (fun i => (leftX isUp a b s i y2, rightX isUp a b s i y2)) S hS_ne
    refine ⟨?_, ?_, ?_⟩
    · have := hres.1; rw [h0eq] at this; exact this
    · have := hres.2.1; rw [hlast_eq] at this; exact this
    · intro p hp
      have hp' : p < S.length := by omega
      have hp1' : p + 1 < S.length := hp
      have hlp : l2[p]! = (leftX isUp a b s S[p]! y2, rightX isUp a b s S[p]! y2) := by
        rw [getElem!_pos l2 p (by simpa [l2] using hp'), getElem!_pos S p hp']; simp [l2]
      have hlp1 : l2[p + 1]! = (leftX isUp a b s S[p + 1]! y2, rightX isUp a b s S[p + 1]! y2) := by
        rw [getElem!_pos l2 (p + 1) (by simpa [l2] using hp1'), getElem!_pos S (p + 1) hp1']; simp [l2]
      have := hres.2.2 p (by simpa [l2] using hp)
      rw [hlp, hlp1] at this
      exact this
  have hleft_zero_all : isUp S[0]! = true ∧ ∀ y : ℝ, leftX isUp a b s S[0]! y = 0 := by
    have h1 := hpart_y1.1
    have h2 := hpart_y2.1
    rw [leftX_affine] at h1 h2
    have hlin := affine_eq_of_two_pts (leftX isUp a b s S[0]! 0) 0
      (if isUp S[0]! then (0 : ℝ) else -1) 0 y1 y2 hy1_ne_y2
      (by simpa using h1) (by simpa using h2)
    have hup : isUp S[0]! = true := by
      by_contra hf
      have hf' : isUp S[0]! = false := Bool.eq_false_iff.mpr hf
      have hlin2 : (if isUp S[0]! then (0 : ℝ) else -1) = 0 := hlin.2
      rw [hf'] at hlin2
      norm_num at hlin2
    refine ⟨hup, fun y => ?_⟩
    rw [leftX_affine, hlin.1, hlin.2]
    ring
  have hright_top_all : isUp S.getLast! = true ∧ ∀ y : ℝ, rightX isUp a b s S.getLast! y = L - y := by
    have h1 := hpart_y1.2.1
    have h2 := hpart_y2.2.1
    rw [rightX_affine] at h1 h2
    have hlin := affine_eq_of_two_pts (rightX isUp a b s S.getLast! 0) L
      (if isUp S.getLast! then (-1 : ℝ) else 0) (-1) y1 y2 hy1_ne_y2
      (by linarith) (by linarith)
    have hup : isUp S.getLast! = true := by
      by_contra hf
      have hf' : isUp S.getLast! = false := Bool.eq_false_iff.mpr hf
      have hlin2 : (if isUp S.getLast! then (-1 : ℝ) else 0) = -1 := hlin.2
      rw [hf'] at hlin2
      norm_num at hlin2
    refine ⟨hup, fun y => ?_⟩
    rw [rightX_affine, hlin.1, hlin.2]
    ring
  have hadj_all : ∀ p, p + 1 < S.length →
      (isUp S[p + 1]! = !(isUp S[p]!)) ∧
      ∀ y : ℝ, rightX isUp a b s S[p]! y = leftX isUp a b s S[p + 1]! y := by
    intro p hp
    have h1 := hpart_y1.2.2 p hp
    have h2 := hpart_y2.2.2 p hp
    rw [rightX_affine, leftX_affine] at h1 h2
    have hlin := affine_eq_of_two_pts (rightX isUp a b s S[p]! 0) (leftX isUp a b s S[p + 1]! 0)
      (if isUp S[p]! then (-1 : ℝ) else 0) (if isUp S[p + 1]! then (0 : ℝ) else -1) y1 y2 hy1_ne_y2
      h1 h2
    have hup : isUp S[p + 1]! = !(isUp S[p]!) := by
      have hlin2 : (if isUp S[p]! then (-1 : ℝ) else 0) = if isUp S[p + 1]! then 0 else -1 := hlin.2
      cases hp1 : isUp S[p]! <;> cases hp2 : isUp S[p + 1]!
      · simp_all
      · rfl
      · rfl
      · simp_all
    refine ⟨hup, fun y => ?_⟩
    rw [rightX_affine, leftX_affine, hlin.1, hlin.2]
  have hisUp_pat : ∀ p < S.length, isUp S[p]! = decide (p % 2 = 0) := by
    intro p hp
    induction p with
    | zero => simpa using hleft_zero_all.1
    | succ p' ih =>
      have hp' : p' < S.length := by omega
      rw [(hadj_all p' hp).1, ih hp']
      cases hp2 : decide (p' % 2 = 0) <;> simp at hp2 ⊢ <;> omega
  have hlen_odd : S.length % 2 = 1 := by
    have hpos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
    have hlast_eq : S.getLast! = S[S.length - 1]! := getLast!_eq_getElem! S hS_ne
    have hu := hright_top_all.1
    rw [hlast_eq, hisUp_pat (S.length - 1) (by omega)] at hu
    simp only [decide_eq_true_eq] at hu
    omega
  exact {
    tiles := S, nodup := hnodup, mem_iff := hmem_S, ne_nil := hS_ne, len_odd := hlen_odd,
    isUp_pat := hisUp_pat, left_zero := hleft_zero_all.2, right_top := hright_top_all.2,
    adj_eq := fun y p hp => (hadj_all p hp).2 y, order_on := horder_on
  }

section StripCertGlue

open StripCert

lemma drop_eq_getElem!_cons {α : Type*} [Inhabited α] (l : List α) {idx : Nat} (h : idx < l.length) :
    l.drop idx = l[idx]! :: l.drop (idx + 1) := by
  induction l generalizing idx with
  | nil => simp at h
  | cons a as ih =>
    cases idx with
    | zero => simp
    | succ idx' =>
      simp only [List.drop_succ_cons]
      have h' : idx' < as.length := by simpa using h
      have hih := ih h'
      rw [getElem!_pos as idx' h'] at hih
      rw [getElem!_pos (a :: as) (idx' + 1) h, List.getElem_cons_succ]
      exact hih

lemma mem_genMasksLoop_aux (mask : List Bool)
    (h1 : mask.length = 1 → mask[0]! = true)
    (hruleA : 1 < mask.length → mask[0]! = false → mask[1]! = false)
    (hruleB : ∀ p, 0 < p → p + 1 < mask.length → p % 2 = 0 →
      mask[p - 1]! = true → mask[p]! = false → mask[p + 1]! = false)
    (hruleC : 2 ≤ mask.length → mask.length % 2 = 1 →
      mask[mask.length - 2]! = true → mask[mask.length - 1]! = true) :
    ∀ (rem idx : Nat) (prevSurvD needD : Bool),
      idx + rem = mask.length →
      mask.length % 2 = 1 →
      (needD = true → idx < mask.length ∧ mask[idx]! = false) →
      (prevSurvD = true → 0 < idx ∧ idx % 2 = 0 ∧ mask[idx - 1]! = true) →
      mask.drop idx ∈ genMasksLoop rem idx prevSurvD needD := by
  intro rem
  induction rem with
  | zero =>
    intro idx prevSurvD needD hlen _ hneed _
    have hidx : idx = mask.length := by omega
    subst hidx
    have hnd : needD = false := by
      cases hn : needD
      · rfl
      · exfalso; obtain ⟨hlt, _⟩ := hneed hn; exact Nat.lt_irrefl _ hlt
    subst hnd
    simp [genMasksLoop]
  | succ rem ih =>
    intro idx prevSurvD needD hlen hodd hneed hprev
    have hidx_lt : idx < mask.length := by omega
    have hdrop : mask.drop idx = mask[idx]! :: mask.drop (idx + 1) :=
      drop_eq_getElem!_cons mask hidx_lt
    rw [hdrop]
    dsimp [genMasksLoop]
    by_cases heven : idx % 2 = 0
    · simp only [heven, beq_self_eq_true, ↓reduceIte]
      cases hb : mask[idx]!
      · apply List.mem_append_right
        cases hps : prevSurvD
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
          refine ⟨mask.drop (idx + 1), ih (idx + 1) false (idx == 0) (by omega) hodd ?_ (by simp), rfl⟩
          intro heq0
          have hz : idx = 0 := by simpa using heq0
          subst hz
          by_cases hlen1 : mask.length = 1
          · have := h1 hlen1; rw [hb] at this; contradiction
          · refine ⟨by omega, hruleA (by omega) (by simpa using hb)⟩
        · have hdrop_ne : 0 < rem := by
            by_contra hrz
            have hr0 : rem = 0 := by omega
            have hidx_last : idx = mask.length - 1 := by omega
            by_cases hlen1 : mask.length = 1
            · have : idx = 0 := by omega
              subst this
              have := h1 hlen1
              rw [hb] at this
              contradiction
            · have hlen2 : 2 ≤ mask.length := by omega
              obtain ⟨_, _, hp1⟩ := hprev hps
              have hidx1 : idx - 1 = mask.length - 2 := by omega
              rw [hidx1] at hp1
              have := hruleC hlen2 hodd hp1
              rw [← hidx_last, hb] at this
              contradiction
          simp only [↓reduceIte, hdrop_ne, List.mem_map]
          obtain ⟨hpos, _, hm1⟩ := hprev hps
          refine ⟨mask.drop (idx + 1), ih (idx + 1) false true (by omega) hodd ?_ (by simp), rfl⟩
          intro _
          refine ⟨by omega, ?_⟩
          exact hruleB idx hpos (by omega) heven hm1 hb
      · apply List.mem_append_left
        have hnd : needD = false := by
          cases hn : needD
          · rfl
          · exfalso; obtain ⟨_, hbad⟩ := hneed hn; rw [hb] at hbad; contradiction
        simp only [hnd, Bool.not_false, ↓reduceIte, List.mem_map]
        exact ⟨mask.drop (idx + 1), ih (idx + 1) false false (by omega) hodd (by simp) (by simp), rfl⟩
    · have hevb : (idx % 2 == 0) = false := beq_false_of_ne heven
      simp only [hevb, Bool.false_eq_true, ↓reduceIte]
      cases hb : mask[idx]!
      · apply List.mem_append_right
        simp only [List.mem_map]
        exact ⟨mask.drop (idx + 1), ih (idx + 1) false false (by omega) hodd (by simp) (by simp), rfl⟩
      · apply List.mem_append_left
        have hnd : needD = false := by
          cases hn : needD
          · rfl
          · exfalso; obtain ⟨_, hbad⟩ := hneed hn; rw [hb] at hbad; contradiction
        simp only [hnd, Bool.not_false, ↓reduceIte, List.mem_map]
        refine ⟨mask.drop (idx + 1), ih (idx + 1) true false (by omega) hodd (by simp) ?_, rfl⟩
        intro _
        exact ⟨by omega, by omega, hb⟩

lemma mem_genMasks_of_rules (mask : List Bool) (hodd : mask.length % 2 = 1)
    (hany : ∃ p < mask.length, mask[p]! = false)
    (h1 : mask.length = 1 → mask[0]! = true)
    (hruleA : 1 < mask.length → mask[0]! = false → mask[1]! = false)
    (hruleB : ∀ p, 0 < p → p + 1 < mask.length → p % 2 = 0 →
      mask[p - 1]! = true → mask[p]! = false → mask[p + 1]! = false)
    (hruleC : 2 ≤ mask.length → mask.length % 2 = 1 →
      mask[mask.length - 2]! = true → mask[mask.length - 1]! = true) :
    mask ∈ genMasks mask.length := by
  dsimp [genMasks]
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · simpa using mem_genMasksLoop_aux mask h1 hruleA hruleB hruleC mask.length 0 false false
      (by omega) hodd (by simp) (by simp)
  · obtain ⟨p, hp, hfp⟩ := hany
    rw [List.any_eq_true]
    exact ⟨false, (getElem!_pos mask p hp ▸ hfp) ▸ List.getElem_mem hp, by decide⟩

def RunsSpec (mask : List Bool) (pos : Nat) : List (Nat × Nat) → Prop
  | [] => pos ≤ mask.length ∧ ∀ p, pos ≤ p → p < mask.length → mask[p]! = true
  | (i, j) :: rest =>
    pos ≤ i ∧ i < j ∧ j ≤ mask.length ∧
    (∀ p, pos ≤ p → p < i → mask[p]! = true) ∧
    (∀ p, i ≤ p → p < j → mask[p]! = false) ∧
    (j = mask.length ∨ mask[j]! = true) ∧
    RunsSpec mask j rest

lemma findFalseEndFuel_spec (mask : List Bool) :
    ∀ (fuel j : Nat), j ≤ mask.length → mask.length + 1 ≤ j + fuel →
      let e := findFalseEndFuel fuel mask j
      j ≤ e ∧ e ≤ mask.length ∧
      (∀ p, j ≤ p → p < e → mask[p]! = false) ∧
      (e = mask.length ∨ mask[e]! = true) ∧
      (j < mask.length → mask[j]! = false → j < e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hj hfuel
    omega
  | succ fuel ih =>
    intro j hj hfuel
    dsimp [findFalseEndFuel]
    by_cases hlt : j < mask.length
    · rw [if_pos hlt]
      cases hb : mask[j]!
      · simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, _⟩ := ih (j + 1) (by omega) (by omega)
        refine ⟨by omega, h2, ?_, h4, fun _ _ => by omega⟩
        intro p hp1 hp2
        rcases eq_or_lt_of_le hp1 with rfl | hp_gt
        · exact hb
        · exact h3 p (by omega) hp2
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨le_rfl, hj, fun p hp1 hp2 => by omega, Or.inr hb, fun _ hbad => by contradiction⟩
    · rw [if_neg hlt]
      have heq : j = mask.length := by omega
      exact ⟨le_rfl, hj, fun p hp1 hp2 => by omega, Or.inl heq, fun hbad _ => absurd hbad hlt⟩

lemma extractRunsFuel_spec (mask : List Bool) :
    ∀ (fuel pos : Nat), pos ≤ mask.length → mask.length + 1 ≤ pos + fuel →
      RunsSpec mask pos (extractRunsFuel fuel mask pos) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos hpos hfuel
    omega
  | succ fuel ih =>
    intro pos hpos hfuel
    dsimp [extractRunsFuel]
    by_cases hlt : pos < mask.length
    · rw [if_pos hlt]
      cases hb : mask[pos]!
      · simp only [Bool.not_false, ↓reduceIte]
        have hfe := findFalseEndFuel_spec mask (mask.length + 1) pos hpos (by omega)
        dsimp [findFalseEnd]
        set j := findFalseEndFuel (mask.length + 1) mask pos
        have hij : pos < j := hfe.2.2.2.2 hlt hb
        have hih := ih j hfe.2.1 (by omega)
        exact ⟨le_rfl, hij, hfe.2.1, fun p hp1 hp2 => by omega, hfe.2.2.1, hfe.2.2.2.1, hih⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hih := ih (pos + 1) (by omega) (by omega)
        cases hr : extractRunsFuel fuel mask (pos + 1) with
        | nil =>
          rw [hr] at hih
          refine ⟨hpos, fun p hp1 hp2 => ?_⟩
          rcases eq_or_lt_of_le hp1 with rfl | hp_gt
          · exact hb
          · exact hih.2 p (by omega) hp2
        | cons run rest =>
          rcases run with ⟨i, j⟩
          rw [hr] at hih
          refine ⟨Nat.le_trans (Nat.le_succ _) hih.1, hih.2.1, hih.2.2.1, ?_, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2⟩
          intro p hp1 hp2
          rcases eq_or_lt_of_le hp1 with rfl | hp_gt
          · exact hb
          · exact hih.2.2.2.1 p (by omega) hp2
    · rw [if_neg hlt]
      exact ⟨hpos, fun p hp1 hp2 => by omega⟩

lemma extractRuns_spec (mask : List Bool) :
    RunsSpec mask 0 (extractRuns mask) :=
  extractRunsFuel_spec mask (mask.length + 1) 0 (Nat.zero_le _) (by omega)

lemma mem_dying_iff (active : List Nat) (mask : List Bool) (hlen : active.length = mask.length)
    (idx : Nat) :
    idx ∈ (List.zip active mask).filterMap (fun p => if !p.2 then some p.1 else none) ↔
      ∃ q < active.length, active[q]! = idx ∧ mask[q]! = false := by
  induction active generalizing mask with
  | nil =>
    cases mask <;> simp at hlen ⊢
  | cons a as ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      simp only [List.zip_cons_cons, List.filterMap_cons]
      cases b
      · simp only [Bool.not_false, ↓reduceIte, List.mem_cons, ih bs hlen']
        constructor
        · rintro (rfl | ⟨q, hq, haq, hbq⟩)
          · exact ⟨0, by simp, rfl, rfl⟩
          · refine ⟨q + 1, by simp [hq], ?_, ?_⟩
            · simpa [getElem!_pos as q hq, getElem!_pos (a :: as) (q + 1) (by simp [hq])] using haq
            · simpa [getElem!_pos bs q (by omega), getElem!_pos (false :: bs) (q + 1) (by simp; omega)] using hbq
        · rintro ⟨q, hq, haq, hbq⟩
          cases q with
          | zero => left; simpa using haq.symm
          | succ q' =>
            right
            refine ⟨q', by simpa using hq, ?_, ?_⟩
            · simpa [getElem!_pos as q' (by simpa using hq), getElem!_pos (a :: as) (q' + 1) hq] using haq
            · simpa [getElem!_pos bs q' (by simp at hq; omega), getElem!_pos (false :: bs) (q' + 1) (by simp at hq ⊢; omega)] using hbq
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ih bs hlen']
        constructor
        · rintro ⟨q, hq, haq, hbq⟩
          refine ⟨q + 1, by simp [hq], ?_, ?_⟩
          · simpa [getElem!_pos as q hq, getElem!_pos (a :: as) (q + 1) (by simp [hq])] using haq
          · simpa [getElem!_pos bs q (by omega), getElem!_pos (true :: bs) (q + 1) (by simp; omega)] using hbq
        · rintro ⟨q, hq, haq, hbq⟩
          cases q with
          | zero => simp at hbq
          | succ q' =>
            refine ⟨q', by simpa using hq, ?_, ?_⟩
            · simpa [getElem!_pos as q' (by simpa using hq), getElem!_pos (a :: as) (q' + 1) hq] using haq
            · simpa [getElem!_pos bs q' (by simp at hq; omega), getElem!_pos (true :: bs) (q' + 1) (by simp at hq ⊢; omega)] using hbq

end StripCertGlue

section TransitionHelpers

open StripCert

lemma idxOf_append_left {α : Type*} [DecidableEq α] (l1 l2 : List α) {x : α} (hx : x ∈ l1) :
    (l1 ++ l2).idxOf x = l1.idxOf x := by
  induction l1 with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.cons_append]
    by_cases hax : a == x
    · have ha : a = x := by simpa using hax
      subst ha; simp
    · have hne : a ≠ x := fun h => by subst h; simp at hax
      have hx' : x ∈ as := (List.mem_cons.mp hx).resolve_left hne.symm
      simp [List.idxOf_cons, beq_false_of_ne hne, ih hx']

lemma interval_covered_of_adj (r : ℕ) (hr : 0 < r) (f g : ℕ → ℝ) (A B : ℝ)
    (h0 : f 0 = A) (hlast : g (r - 1) = B)
    (hadj : ∀ p, p + 1 < r → g p = f (p + 1)) (_hle : ∀ p < r, f p ≤ g p) :
    ∀ x ∈ Set.Icc A B, ∃ p < r, f p ≤ x ∧ x ≤ g p := by
  intro x hx
  have hwalk : ∀ k < r, (∃ p ≤ k, f p ≤ x ∧ x ≤ g p) ∨ g k < x := by
    intro k hk
    induction k with
    | zero =>
      by_cases hle0 : x ≤ g 0
      · exact Or.inl ⟨0, le_rfl, h0.symm ▸ hx.1, hle0⟩
      · exact Or.inr (lt_of_not_ge hle0)
    | succ k' ih =>
      rcases ih (by omega) with ⟨p, hp, hpx⟩ | hgt
      · exact Or.inl ⟨p, by omega, hpx⟩
      · by_cases hle1 : x ≤ g (k' + 1)
        · exact Or.inl ⟨k' + 1, le_rfl, (hadj k' hk).symm ▸ hgt.le, hle1⟩
        · exact Or.inr (lt_of_not_ge hle1)
  rcases hwalk (r - 1) (by omega) with ⟨p, hp, hpx⟩ | hbad
  · exact ⟨p, by omega, hpx⟩
  · exfalso; linarith [hx.2]

lemma sum_diff_telescope (a b : ℕ) (hab : a < b) (f g : ℕ → ℝ)
    (hadj : ∀ p, a ≤ p → p + 1 < b → g p = f (p + 1)) :
    ∑ p ∈ Finset.Ico a b, (g p - f p) = g (b - 1) - f a := by
  induction b with
  | zero => omega
  | succ b' ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top hlt.le, ih hlt (fun p hp1 hp2 => hadj p hp1 (by omega))]
      have hlink := hadj (b' - 1) (by omega) (by omega)
      have hb1 : b' - 1 + 1 = b' := by omega
      rw [hb1] at hlink
      simp only [Nat.add_sub_cancel]
      linarith

lemma width_sub_eq {n : ℕ} (isUp : Fin n → Bool) (a b s : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    rightX isUp a b s i y - leftX isUp a b s i y =
      if isUp i then maxY isUp b s i - y else y - minY isUp b s i := by
  dsimp [leftX, rightX, minY, maxY]
  cases isUp i <;> simp <;> ring

noncomputable def bornAt {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) : List (Fin n) :=
  if hk : k < data.m then (strips k hk).tiles.filter (fun i => decide (data.birthIdx i = k)) else []

noncomputable def bornPrefix {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) : List (Fin n) :=
  (List.range (k + 1)).flatMap (bornAt data strips)

noncomputable def bornOrder {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) : List (Fin n) :=
  bornPrefix data strips (data.m - 1)

lemma mem_bornAt {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) (i : Fin n) :
    i ∈ bornAt data strips k ↔ k < data.m ∧ data.birthIdx i = k := by
  dsimp [bornAt]
  split_ifs with hk
  · simp only [List.mem_filter, decide_eq_true_eq, (strips k hk).mem_iff]
    constructor
    · rintro ⟨_, heq⟩; exact ⟨hk, heq⟩
    · rintro ⟨_, heq⟩
      refine ⟨⟨heq.le, ?_⟩, heq⟩
      rw [← heq]
      exact (data.idx_lt i).1
  · simp [hk]

lemma nodup_bornAt {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) :
    (bornAt data strips k).Nodup := by
  dsimp [bornAt]
  split_ifs with hk
  · exact (strips k hk).nodup.filter _
  · exact List.nodup_nil

lemma bornPrefix_succ {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) :
    bornPrefix data strips (k + 1) = bornPrefix data strips k ++ bornAt data strips (k + 1) := by
  dsimp [bornPrefix]
  rw [List.range_succ, List.flatMap_append]
  simp

lemma mem_bornPrefix {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) (i : Fin n) :
    i ∈ bornPrefix data strips k ↔ data.birthIdx i ≤ k ∧ data.birthIdx i < data.m := by
  dsimp [bornPrefix]
  simp only [List.mem_flatMap, List.mem_range, mem_bornAt]
  constructor
  · rintro ⟨r, hr, hrm, rfl⟩; exact ⟨by omega, hrm⟩
  · rintro ⟨hle, hm⟩; exact ⟨data.birthIdx i, by omega, hm, rfl⟩

lemma nodup_bornPrefix {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) :
    (bornPrefix data strips k).Nodup := by
  induction k with
  | zero =>
    dsimp [bornPrefix]
    simpa using nodup_bornAt data strips 0
  | succ k ih =>
    rw [bornPrefix_succ]
    refine List.nodup_append.mpr ⟨ih, nodup_bornAt data strips (k + 1), ?_⟩
    intro i hi1 j hj2 hij
    subst hij
    rw [mem_bornPrefix] at hi1
    rw [mem_bornAt] at hj2
    omega

lemma bornPrefix_prefix {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) {k k' : ℕ} (hkk : k ≤ k') :
    ∃ tail, bornPrefix data strips k' = bornPrefix data strips k ++ tail := by
  induction k' with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact ⟨[], by simp⟩
  | succ k' ih =>
    rcases eq_or_lt_of_le hkk with rfl | hlt
    · exact ⟨[], by simp⟩
    · obtain ⟨tail, htail⟩ := ih (by omega)
      rw [bornPrefix_succ, htail, List.append_assoc]
      exact ⟨tail ++ bornAt data strips (k' + 1), rfl⟩

lemma bornOrder_len_le {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) :
    (bornOrder data strips).length ≤ n := by
  classical
  have hnd := nodup_bornPrefix data strips (data.m - 1)
  change (bornOrder data strips).Nodup at hnd
  have hcard := List.toFinset_card_of_nodup hnd
  rw [← hcard]
  exact le_trans (Finset.card_le_univ _) (by simp)

lemma idxOf_bornPrefix {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    {k : ℕ} (hk : k < data.m) {i : Fin n} (hi : i ∈ bornPrefix data strips k) :
    (bornOrder data strips).idxOf i = (bornPrefix data strips k).idxOf i := by
  obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k ≤ data.m - 1)
  change (bornPrefix data strips (data.m - 1)).idxOf i = _
  rw [htail]
  exact idxOf_append_left _ _ hi

lemma mem_bornPrefix_of_strip {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    {k : ℕ} (hk : k < data.m) {i : Fin n} (hi : i ∈ (strips k hk).tiles) :
    i ∈ bornPrefix data strips k := by
  rw [(strips k hk).mem_iff] at hi
  exact (mem_bornPrefix data strips k i).mpr ⟨hi.1, lt_of_lt_of_le (data.idx_lt i).1 (data.idx_lt i).2⟩

lemma getElem!_bornOrder_idxOf {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    {i : Fin n} (hi : i ∈ bornOrder data strips) :
    (bornOrder data strips)[(bornOrder data strips).idxOf i]! = i := by
  have hlt := List.idxOf_lt_length_iff.mpr hi
  rw [getElem!_pos (bornOrder data strips) _ hlt]
  exact List.getElem_idxOf hlt

noncomputable def finalTilesOf {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) : List Tile :=
  (bornOrder data strips).map fun i =>
    { isUp := isUp i, birth := data.birthIdx i, die := data.dieIdx i }

noncomputable def stateTiles {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k) (k : ℕ) : List Tile :=
  (bornPrefix data strips k).map fun i =>
    { isUp := isUp i, birth := data.birthIdx i, die := if data.dieIdx i ≤ k then data.dieIdx i else 0 }

lemma validState_of_geom {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    (k : ℕ) (hk : k < data.m) (st : State)
    (hlv : st.level = k)
    (hact : st.active = (strips k hk).tiles.map (bornOrder data strips).idxOf)
    (htl : st.tiles = stateTiles data strips k)
    (heqs_wf : ∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < st.tiles.length) ∧
      (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st.tiles.length))
    (heqs_hold : ∀ eq ∈ st.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) :
    ValidState data.m data.dy (finalTilesOf data strips) st := by
  have hlen_le : st.tiles.length ≤ (finalTilesOf data strips).length := by
    rw [htl, stateTiles, finalTilesOf, List.length_map, List.length_map]
    obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k ≤ data.m - 1)
    change (bornPrefix data strips k).length ≤ (bornPrefix data strips (data.m - 1)).length
    rw [htail, List.length_append]
    omega
  refine {
    level_lt := by omega
    len_le := hlen_le
    agree := ?_
    active_lt := ?_
    eqs_wf := heqs_wf
    eqs_hold := heqs_hold
  }
  · intro id hid
    have hid_pre : id < (bornPrefix data strips k).length := by
      simpa [htl, stateTiles] using hid
    obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k ≤ data.m - 1)
    have hord_len : id < (bornPrefix data strips (data.m - 1)).length := by
      change id < (bornOrder data strips).length
      simpa [finalTilesOf] using Nat.lt_of_lt_of_le hid hlen_le
    have hord_eq : (bornOrder data strips)[id] = (bornPrefix data strips k)[id] := by
      change (bornPrefix data strips (data.m - 1))[id]'hord_len = _
      simp only [htail]
      exact List.getElem_append_left hid_pre
    have hft' : (finalTilesOf data strips)[id]'(Nat.lt_of_lt_of_le hid hlen_le) =
        { isUp := isUp (bornPrefix data strips k)[id],
          birth := data.birthIdx (bornPrefix data strips k)[id],
          die := data.dieIdx (bornPrefix data strips k)[id] } := by
      have hord_len : id < (bornOrder data strips).length := by
        simpa [finalTilesOf] using Nat.lt_of_lt_of_le hid hlen_le
      have h1 : (finalTilesOf data strips)[id]'(Nat.lt_of_lt_of_le hid hlen_le) =
          { isUp := isUp (bornOrder data strips)[id],
            birth := data.birthIdx (bornOrder data strips)[id],
            die := data.dieIdx (bornOrder data strips)[id] } := by
        change ((bornOrder data strips).map (fun i =>
            ({ isUp := isUp i, birth := data.birthIdx i, die := data.dieIdx i } : Tile)))[id]'(by simpa using hord_len) = _
        rw [List.getElem_map]
      rw [h1]
      exact congrArg (fun x => ({ isUp := isUp x, birth := data.birthIdx x, die := data.dieIdx x } : Tile)) hord_eq
    have hst : st.tiles[id] =
        { isUp := isUp (bornPrefix data strips k)[id],
          birth := data.birthIdx (bornPrefix data strips k)[id],
          die := if data.dieIdx (bornPrefix data strips k)[id] ≤ k
                 then data.dieIdx (bornPrefix data strips k)[id] else 0 } := by
      simp [htl, stateTiles]
    rw [hft', hst]
    refine ⟨rfl, rfl, fun hnot => ?_⟩
    dsimp
    have hmem_pre : (bornPrefix data strips k)[id] ∈ bornPrefix data strips k := List.getElem_mem hid_pre
    have hble : data.birthIdx (bornPrefix data strips k)[id] ≤ k :=
      ((mem_bornPrefix data strips k _).mp hmem_pre).1
    have hidx_eq : (bornOrder data strips).idxOf (bornPrefix data strips k)[id] = id := by
      rw [idxOf_bornPrefix data strips hk hmem_pre]
      exact idxOf_getElem_of_nodup (nodup_bornPrefix data strips k) id hid_pre
    have hnot_strip : (bornPrefix data strips k)[id] ∉ (strips k hk).tiles := by
      intro hm
      apply hnot
      rw [hact, List.mem_map]
      exact ⟨_, hm, hidx_eq⟩
    rw [(strips k hk).mem_iff] at hnot_strip
    have hdie_le : data.dieIdx (bornPrefix data strips k)[id] ≤ k := by omega
    simp [hdie_le]
  · intro id hid
    rw [hact, List.mem_map] at hid
    obtain ⟨i, hi, rfl⟩ := hid
    have hmem := mem_bornPrefix_of_strip data strips hk hi
    rw [idxOf_bornPrefix data strips hk hmem, htl, stateTiles, List.length_map]
    exact List.idxOf_lt_length_iff.mpr hmem

lemma strip_interval_le {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} {data : StripGeomData n L isUp a b s} {k : ℕ}
    (S : StripInfo n L isUp a b s data k) (y : ℝ)
    (hle : ∀ t < S.tiles.length, leftX isUp a b s S.tiles[t]! y ≤ rightX isUp a b s S.tiles[t]! y) :
    (∀ p q, p < q → q < S.tiles.length →
      rightX isUp a b s S.tiles[p]! y ≤ leftX isUp a b s S.tiles[q]! y) ∧
    (∀ t < S.tiles.length, 0 ≤ leftX isUp a b s S.tiles[t]! y ∧ rightX isUp a b s S.tiles[t]! y ≤ L - y) := by
  have hchain : ∀ p q, p < q → q < S.tiles.length →
      rightX isUp a b s S.tiles[p]! y ≤ leftX isUp a b s S.tiles[q]! y := by
    intro p q hpq hq
    induction q with
    | zero => omega
    | succ q' ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hpq) with rfl | hlt
      · exact (S.adj_eq y p hq).le
      · have h1 := ih hlt (by omega)
        have h2 := hle q' (by omega)
        have h3 := S.adj_eq y q' hq
        linarith
  refine ⟨hchain, fun t ht => ⟨?_, ?_⟩⟩
  · by_cases ht0 : t = 0
    · subst ht0; exact (S.left_zero y).ge
    · have h0 := S.left_zero y
      have hle0 := hle 0 (by omega)
      have hc := hchain 0 t (by omega) ht
      linarith
  · by_cases htlast : t = S.tiles.length - 1
    · subst htlast
      rw [← getLast!_eq_getElem! S.tiles S.ne_nil]
      exact (S.right_top y).le
    · have hpos : 0 < S.tiles.length := List.length_pos_of_ne_nil S.ne_nil
      have hl := S.right_top y
      rw [getLast!_eq_getElem! S.tiles S.ne_nil] at hl
      have hlel := hle (S.tiles.length - 1) (by omega)
      have hc := hchain t (S.tiles.length - 1) (by omega) (by omega)
      linarith

lemma strip_interval_width_nonneg {n : ℕ} [Inhabited (Fin n)] {L : ℝ} {isUp : Fin n → Bool}
    {a b s : Fin n → ℝ} (_hs : ∀ i, 0 < s i)
    {data : StripGeomData n L isUp a b s} {k : ℕ} (hk : k < data.m)
    (S : StripInfo n L isUp a b s data k) {y : ℝ}
    (hy1 : data.ys[k]! ≤ y) (hy2 : y ≤ data.ys[k + 1]!)
    (t : ℕ) (ht : t < S.tiles.length) :
    leftX isUp a b s S.tiles[t]! y ≤ rightX isUp a b s S.tiles[t]! y := by
  have hmem : S.tiles[t]! ∈ S.tiles := getElem!_pos S.tiles t ht ▸ List.getElem_mem ht
  have hbd := (S.mem_iff S.tiles[t]!).mp hmem
  have hmin : minY isUp b s S.tiles[t]! ≤ y := by
    have := (ys_le_iff data (le_trans (data.idx_lt _).1.le (data.idx_lt _).2) (by omega)).mpr hbd.1
    rw [data.ys_birth] at this
    linarith
  have hmax : y ≤ maxY isUp b s S.tiles[t]! := by
    have := (ys_le_iff data (by omega) (data.idx_lt _).2).mpr hbd.2
    rw [data.ys_die] at this
    linarith
  have hw := width_sub_eq isUp a b s S.tiles[t]! y
  cases hu : isUp S.tiles[t]! <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hw <;> linarith

lemma strip0_len_ge3 {n : ℕ} [Inhabited (Fin n)] (hn2 : 2 ≤ n) {L : ℝ} (_hL : 0 < L)
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s)
    (S0 : StripInfo n L isUp a b s data 0) :
    3 ≤ S0.tiles.length := by
  by_contra! hlt
  have hodd := S0.len_odd
  have hne := S0.ne_nil
  have hlen1 : S0.tiles.length = 1 := by
    have hpos : 0 < S0.tiles.length := List.length_pos_of_ne_nil hne
    omega
  let i0 := S0.tiles[0]!
  have hi0_mem : i0 ∈ S0.tiles := by
    dsimp [i0]; rw [getElem!_pos S0.tiles 0 (by omega)]; exact List.getElem_mem (by omega)
  have hi0_up : isUp i0 = true := by simpa [i0] using S0.isUp_pat 0 (by omega)
  have hi0_birth : data.birthIdx i0 = 0 := by
    have := ((S0.mem_iff i0).mp hi0_mem).1
    omega
  have hi0_min : minY isUp b s i0 = 0 := by
    rw [← data.ys_birth i0, hi0_birth, data.ys_zero]
  have hb0 : b i0 = 0 := by
    dsimp [minY] at hi0_min
    simpa [hi0_up] using hi0_min
  have ha0 : a i0 = 0 := by
    have hz := S0.left_zero 0
    dsimp [leftX] at hz
    rw [show isUp S0.tiles[0]! = true from hi0_up] at hz
    simpa [i0] using hz
  have hs0 : s i0 = L := by
    have ht := S0.right_top 0
    rw [getLast!_eq_getElem! S0.tiles S0.ne_nil, hlen1] at ht
    simp only [Nat.sub_self] at ht
    dsimp [rightX] at ht
    rw [show isUp S0.tiles[0]! = true from hi0_up] at ht
    have ht' : a i0 + b i0 + s i0 - 0 = L - 0 := by simpa [i0] using ht
    linarith
  have hbox_eq : boxTile (isUp i0) (a i0) (b i0) (s i0) = stdTri L := by
    rw [hi0_up, ha0, hb0, hs0]
    ext ⟨x, y⟩
    simp [boxTile, stdTri]
  let j0 : Fin n := if i0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : j0 ≠ i0 := by
    dsimp [j0]
    split_ifs with h
    · intro heq
      have h10 : (⟨1, by omega⟩ : Fin n).val = (⟨0, by omega⟩ : Fin n).val := congrArg Fin.val (heq.trans h)
      simp at h10
    · exact Ne.symm h
  have hsub_j : boxTile (isUp j0) (a j0) (b j0) (s j0) ⊆ boxTile (isUp i0) (a i0) (b i0) (s i0) := by
    rw [hbox_eq, ← hcover]
    exact Set.subset_iUnion (fun k => boxTile (isUp k) (a k) (b k) (s k)) j0
  let yM := (minY isUp b s j0 + maxY isUp b s j0) / 2
  have hj_lt : minY isUp b s j0 < maxY isUp b s j0 :=
    (bounds_of_subset_stdTri hs hcover j0).2.1
  have hyM1 : minY isUp b s j0 < yM := by dsimp [yM]; linarith
  have hyM2 : yM < maxY isUp b s j0 := by dsimp [yM]; linarith
  have hx_lt := leftX_lt_rightX (a := a) hs hyM1 hyM2
  let xM := midX isUp a b s j0 yM
  have hint_j : (xM, yM) ∈ interior (boxTile (isUp j0) (a j0) (b j0) (s j0)) := by
    rw [mem_interior_boxTile_iff]
    dsimp [minY, maxY] at hyM1 hyM2
    dsimp [leftX, rightX] at hx_lt
    dsimp [xM, midX, leftX, rightX]
    exact ⟨hyM1, hyM2, by linarith, by linarith⟩
  have hint_i : (xM, yM) ∈ interior (boxTile (isUp i0) (a i0) (b i0) (s i0)) :=
    interior_mono hsub_j hint_j
  exact Set.disjoint_left.mp (hdis j0 i0 hij) hint_j hint_i

lemma strip_top_len_eq1 {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (data : StripGeomData n L isUp a b s)
    (S_top : StripInfo n L isUp a b s data (data.m - 1)) :
    S_top.tiles.length = 1 := by
  have hm_ge1 := data.hm_pos
  have htop_eq : data.ys[data.m - 1 + 1]! = L := by
    have h1 : data.m - 1 + 1 = data.m := by omega
    rw [h1]
    exact data.ys_top
  have hle_L : ∀ t < S_top.tiles.length,
      leftX isUp a b s S_top.tiles[t]! L ≤ rightX isUp a b s S_top.tiles[t]! L := by
    intro t ht
    have hm_le := (ys_le_iff data (by omega : data.m - 1 ≤ data.m) le_rfl).mpr (by omega : data.m - 1 ≤ data.m)
    have htop := data.ys_top
    exact strip_interval_width_nonneg hs (by omega : data.m - 1 < data.m) S_top
      (by linarith) (by linarith) t ht
  have hbd := (strip_interval_le S_top L hle_L).2
  have hall_up : ∀ t < S_top.tiles.length, isUp S_top.tiles[t]! = true := by
    intro t ht
    have hbd_t := hbd t ht
    have hle_t := hle_L t ht
    have hsub0 : rightX isUp a b s S_top.tiles[t]! L - leftX isUp a b s S_top.tiles[t]! L = 0 := by
      linarith [hbd_t.1, hbd_t.2]
    rw [width_sub_eq] at hsub0
    by_contra hf
    have hf' : isUp S_top.tiles[t]! = false := Bool.eq_false_iff.mpr hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at hsub0
    have hmem : S_top.tiles[t]! ∈ S_top.tiles := (getElem!_pos S_top.tiles t ht) ▸ List.getElem_mem ht
    have hbi := ((S_top.mem_iff S_top.tiles[t]!).mp hmem).1
    have hlt_min : minY isUp b s S_top.tiles[t]! < L := by
      have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt S_top.tiles[t]!).1.le (data.idx_lt S_top.tiles[t]!).2) le_rfl).mpr (by omega)
      rw [data.ys_birth, data.ys_top] at hlt_ys
      exact hlt_ys
    linarith
  have hpos : 0 < S_top.tiles.length := List.length_pos_of_ne_nil S_top.ne_nil
  by_contra hne1
  have hgt1 : 1 < S_top.tiles.length := by omega
  have h1_up := hall_up 1 hgt1
  have h1_pat := S_top.isUp_pat 1 hgt1
  rw [h1_up] at h1_pat
  simp at h1_pat

structure MaskRules (mask : List Bool) : Prop where
  odd : mask.length % 2 = 1
  has_false : ∃ p < mask.length, mask[p]! = false
  len1_true : mask.length = 1 → mask[0]! = true
  ruleA : 1 < mask.length → mask[0]! = false → mask[1]! = false
  ruleB : ∀ p, 0 < p → p + 1 < mask.length → p % 2 = 0 →
    mask[p - 1]! = true → mask[p]! = false → mask[p + 1]! = false
  ruleC : 2 ≤ mask.length → mask.length % 2 = 1 →
    mask[mask.length - 2]! = true → mask[mask.length - 1]! = true

lemma mask_rules_hold {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1)) :
    MaskRules (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))) := by
  let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
  let r := S0.tiles.length
  let ys := data.ys[k + 1]!
  have hmask_len : mask.length = r := by simp [mask, r]
  have hmask_get : ∀ p < r, mask[p]! = decide (k + 1 < data.dieIdx S0.tiles[p]!) := by
    intro p hp
    rw [getElem!_pos mask p (by omega), getElem!_pos S0.tiles p hp]
    simp [mask]
  have hle_ys : ∀ t < r, leftX isUp a b s S0.tiles[t]! ys ≤ rightX isUp a b s S0.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs (by omega : k < data.m) S0
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) le_rfl t ht
  have hint_S0 := strip_interval_le S0 ys hle_ys
  have hy1_gt : ys < data.ys[k + 2]! := by
    have := data.dy_pos (k + 1) hk1
    rw [data.dy_def] at this
    dsimp [ys]; linarith
  let y1 := (ys + data.ys[k + 2]!) / 2
  have hy1_lo : ys < y1 := by dsimp [y1]; linarith
  have hy1_hi : y1 < data.ys[k + 2]! := by dsimp [y1]; linarith
  have h1 : mask.length = 1 → mask[0]! = true := by
    intro hlen1
    have hr1 : r = 1 := by omega
    rw [hmask_get 0 (by omega)]
    have h0_up : isUp S0.tiles[0]! = true := by simpa using S0.isUp_pat 0 (by omega)
    have hL_eq : leftX isUp a b s S0.tiles[0]! ys = 0 := S0.left_zero ys
    have hR_eq : rightX isUp a b s S0.tiles[0]! ys = L - ys := by
      have ht := S0.right_top ys
      rw [getLast!_eq_getElem! S0.tiles S0.ne_nil] at ht
      change rightX isUp a b s S0.tiles[r - 1]! ys = L - ys at ht
      rw [hr1] at ht
      simpa using ht
    have hmax_eq : maxY isUp b s S0.tiles[0]! = L := by
      have hw := width_sub_eq isUp a b s S0.tiles[0]! ys
      simp only [h0_up, ↓reduceIte] at hw
      linarith
    have hdie_m : data.dieIdx S0.tiles[0]! = data.m := by
      have hd_le := (data.idx_lt S0.tiles[0]!).2
      have htop := data.ys_die S0.tiles[0]!
      have htopL := data.ys_top
      by_contra hne
      have hlt := (ys_lt_iff data hd_le le_rfl).mpr (by omega)
      linarith
    rw [hdie_m]; exact decide_eq_true (by omega)
  have hany : ∃ p < mask.length, mask[p]! = false := by
    by_contra! hall_true
    have hsurv : ∀ i ∈ S0.tiles, i ∈ S1.tiles := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hi
      have htp := hall_true p (by omega)
      rw [hmask_get p hp] at htp
      have hd_gt : k + 1 < data.dieIdx S0.tiles[p]! := by simpa using htp
      have hbi := ((S0.mem_iff S0.tiles[p]!).mp ((getElem!_pos S0.tiles p hp) ▸ List.getElem_mem hp)).1
      rw [← getElem!_pos S0.tiles p hp]
      exact (S1.mem_iff _).mpr ⟨by omega, hd_gt⟩
    have hys_mem : ys ∈ data.ys := by
      have hlen_lt : k + 1 < data.ys.length := by rw [data.hm_len]; omega
      dsimp [ys]
      rw [getElem!_pos data.ys (k + 1) hlen_lt]
      exact List.getElem_mem hlen_lt
    have hcov_S0 : ∀ x ∈ Set.Icc 0 (L - y1), ∃ i ∈ S0.tiles, leftX isUp a b s i y1 ≤ x ∧ x ≤ rightX isUp a b s i y1 := by
      have hle_y1 : ∀ t < r, leftX isUp a b s S0.tiles[t]! y1 ≤ rightX isUp a b s S0.tiles[t]! y1 := by
        intro t ht
        have hm1 : S0.tiles[t]! ∈ S1.tiles := hsurv _ ((getElem!_pos S0.tiles t ht) ▸ List.getElem_mem ht)
        have hbd1 := (S1.mem_iff _).mp hm1
        have hmin1 : minY isUp b s S0.tiles[t]! < y1 := by
          have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles t ht) ▸ List.getElem_mem ht)).1
          have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt S0.tiles[t]!).1.le (data.idx_lt S0.tiles[t]!).2) (by omega)).mpr (by omega : data.birthIdx S0.tiles[t]! < k + 1)
          rw [data.ys_birth] at hlt_ys
          exact lt_trans hlt_ys hy1_lo
        have hmax1 : y1 < maxY isUp b s S0.tiles[t]! := by
          have hle_ys := (ys_le_iff data (by omega) (data.idx_lt S0.tiles[t]!).2).mpr hbd1.2
          rw [data.ys_die] at hle_ys
          exact lt_of_lt_of_le hy1_hi hle_ys
        exact (leftX_lt_rightX hs hmin1 hmax1).le
      have hrpos : 0 < r := List.length_pos_of_ne_nil S0.ne_nil
      have hgl : rightX isUp a b s S0.tiles[r - 1]! y1 = L - y1 := by
        have := S0.right_top y1
        rwa [getLast!_eq_getElem! S0.tiles S0.ne_nil] at this
      intro x hx
      obtain ⟨p, hp, hpx⟩ := interval_covered_of_adj r hrpos
        (fun t => leftX isUp a b s S0.tiles[t]! y1)
        (fun t => rightX isUp a b s S0.tiles[t]! y1)
        0 (L - y1) (S0.left_zero y1) hgl (fun t ht => S0.adj_eq y1 t ht) hle_y1 x hx
      exact ⟨S0.tiles[p]!, (getElem!_pos S0.tiles p hp) ▸ List.getElem_mem hp, hpx⟩
    have hys_gt0 : 0 < ys := by
      have := (ys_lt_iff data (Nat.zero_le _) (by omega)).mpr (by omega : 0 < k + 1)
      rw [data.ys_zero] at this
      exact this
    have hys_ltL : ys < L := by
      have := (ys_lt_iff data (by omega) le_rfl).mpr hk1
      rw [data.ys_top] at this
      exact this
    rcases data.ys_origin (k + 1) (by omega) hk1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj_S1 : j ∈ S1.tiles := (S1.mem_iff j).mpr ⟨hj.le, hj ▸ (data.idx_lt j).1⟩
      have hj_min : minY isUp b s j < y1 := by
        rw [← data.ys_birth j, hj]; exact hy1_lo
      have hj_max : y1 < maxY isUp b s j := by
        have hle_ys := (ys_le_iff data (by omega : k + 2 ≤ data.m) (data.idx_lt j).2).mpr (by have := (data.idx_lt j).1; omega)
        rw [data.ys_die j] at hle_ys
        exact lt_of_lt_of_le hy1_hi hle_ys
      have hj_w := leftX_lt_rightX (a := a) hs hj_min hj_max
      let x1 := midX isUp a b s j y1
      have hx1_in_j : leftX isUp a b s j y1 < x1 ∧ x1 < rightX isUp a b s j y1 := by
        dsimp [x1, midX]; constructor <;> linarith
      have hx1_bd : x1 ∈ Set.Icc 0 (L - y1) := by
        have hsub : boxTile (isUp j) (a j) (b j) (s j) ⊆ stdTri L :=
          hcover ▸ Set.subset_iUnion (fun t => boxTile (isUp t) (a t) (b t) (s t)) j
        have hpt := hsub ((mem_boxTile_iff (isUp j) (a j) (b j) (s j) x1 y1).mpr
          ⟨hj_min.le, hj_max.le, hx1_in_j.1.le, hx1_in_j.2.le⟩)
        simp only [stdTri, mem_ofPred_eq] at hpt
        exact ⟨hpt.1, by linarith [hpt.2.2]⟩
      obtain ⟨i, hi_S0, hxi⟩ := hcov_S0 x1 hx1_bd
      have hij : j ≠ i := by
        intro heq; subst heq
        have := ((S0.mem_iff j).mp hi_S0).1
        omega
      have hi_S1 : i ∈ S1.tiles := hsurv i hi_S0
      have hi_min : minY isUp b s i < y1 := by
        have hbi := ((S0.mem_iff i).mp hi_S0).1
        have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt i).1.le (data.idx_lt i).2) (by omega)).mpr (by omega : data.birthIdx i < k + 1)
        rw [data.ys_birth] at hlt_ys
        exact lt_trans hlt_ys hy1_lo
      have hi_max : y1 < maxY isUp b s i := by
        have hdi := ((S1.mem_iff i).mp hi_S1).2
        have := (ys_le_iff data (by omega) (data.idx_lt i).2).mpr hdi
        rw [data.ys_die] at this
        exact lt_of_lt_of_le hy1_hi this
      have hi_w := leftX_lt_rightX (a := a) hs hi_min hi_max
      have hmx : max (leftX isUp a b s j y1) (leftX isUp a b s i y1) <
          min (rightX isUp a b s j y1) (rightX isUp a b s i y1) :=
        max_lt (lt_min hj_w (lt_of_lt_of_le hx1_in_j.1 hxi.2))
               (lt_min (lt_of_le_of_lt hxi.1 hx1_in_j.2) hi_w)
      let x0 := (max (leftX isUp a b s j y1) (leftX isUp a b s i y1) +
          min (rightX isUp a b s j y1) (rightX isUp a b s i y1)) / 2
      have hx0_j : (x0, y1) ∈ interior (boxTile (isUp j) (a j) (b j) (s j)) := by
        rw [mem_interior_boxTile_iff]
        have hxl := le_max_left (leftX isUp a b s j y1) (leftX isUp a b s i y1)
        have hxr := min_le_left (rightX isUp a b s j y1) (rightX isUp a b s i y1)
        dsimp [minY, maxY] at hj_min hj_max
        dsimp [x0, leftX, rightX] at hmx hxl hxr ⊢
        exact ⟨hj_min, hj_max, by linarith, by linarith⟩
      have hx0_i : (x0, y1) ∈ interior (boxTile (isUp i) (a i) (b i) (s i)) := by
        rw [mem_interior_boxTile_iff]
        have hxl := le_max_right (leftX isUp a b s j y1) (leftX isUp a b s i y1)
        have hxr := min_le_right (rightX isUp a b s j y1) (rightX isUp a b s i y1)
        dsimp [minY, maxY] at hi_min hi_max
        dsimp [x0, leftX, rightX] at hmx hxl hxr ⊢
        exact ⟨hi_min, hi_max, by linarith, by linarith⟩
      exact Set.disjoint_left.mp (hdis j i hij) hx0_j hx0_i
    · have hj_S0 : j ∈ S0.tiles := (S0.mem_iff j).mpr ⟨by have := (data.idx_lt j).1; omega, by omega⟩
      obtain ⟨p, hp, hjp⟩ := List.mem_iff_getElem.mp hj_S0
      have htp := hall_true p (by omega)
      rw [hmask_get p hp, getElem!_pos S0.tiles p hp, hjp] at htp
      simp [hj] at htp
  have hS1_surv_mem : ∀ p < r, mask[p]! = true → S0.tiles[p]! ∈ S1.tiles := by
    intro p hp hmp
    rw [hmask_get p hp] at hmp
    have hd : k + 1 < data.dieIdx S0.tiles[p]! := by simpa using hmp
    have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles p hp) ▸ List.getElem_mem hp)).1
    exact (S1.mem_iff _).mpr ⟨by omega, hd⟩
  have hS1_bd : ∀ i ∈ S1.tiles, 0 ≤ leftX isUp a b s i y1 ∧ rightX isUp a b s i y1 ≤ L - y1 := by
    intro i hi
    have hbd := (S1.mem_iff i).mp hi
    have hmin : minY isUp b s i < y1 := by
      have := (ys_le_iff data (le_trans (data.idx_lt i).1.le (data.idx_lt i).2) (by omega)).mpr hbd.1
      rw [data.ys_birth] at this
      exact lt_of_le_of_lt this hy1_lo
    have hmax : y1 < maxY isUp b s i := by
      have := (ys_le_iff data (by omega) (data.idx_lt i).2).mpr hbd.2
      rw [data.ys_die] at this
      exact lt_of_lt_of_le hy1_hi this
    have hlt := leftX_lt_rightX (a := a) hs hmin hmax
    have hsub : boxTile (isUp i) (a i) (b i) (s i) ⊆ stdTri L :=
      hcover ▸ Set.subset_iUnion (fun t => boxTile (isUp t) (a t) (b t) (s t)) i
    have hLpt := hsub ((mem_boxTile_iff (isUp i) (a i) (b i) (s i) _ y1).mpr ⟨hmin.le, hmax.le, le_rfl, hlt.le⟩)
    have hRpt := hsub ((mem_boxTile_iff (isUp i) (a i) (b i) (s i) _ y1).mpr ⟨hmin.le, hmax.le, hlt.le, le_rfl⟩)
    simp only [stdTri, mem_ofPred_eq] at hLpt hRpt
    exact ⟨hLpt.1, by linarith [hRpt.2.2]⟩
  have hruleA : 1 < mask.length → mask[0]! = false → mask[1]! = false := by
    intro hlen h0
    have h1_lt : 1 < r := by omega
    rw [hmask_get 0 (by omega)] at h0
    have hd0 : data.dieIdx S0.tiles[0]! = k + 1 := by
      have := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles 0 (by omega)) ▸ List.getElem_mem (by omega))).2
      have hnot : ¬ (k + 1 < data.dieIdx S0.tiles[0]!) := by simpa using h0
      omega
    have h0_up : isUp S0.tiles[0]! = true := by simpa using S0.isUp_pat 0 (by omega)
    have h0_max : maxY isUp b s S0.tiles[0]! = ys := by rw [← data.ys_die, hd0]
    have h0_L : leftX isUp a b s S0.tiles[0]! ys = 0 := S0.left_zero ys
    have h0_R : rightX isUp a b s S0.tiles[0]! ys = 0 := by
      have hw := width_sub_eq isUp a b s S0.tiles[0]! ys
      simp only [h0_up, ↓reduceIte] at hw
      linarith
    have h1_L : leftX isUp a b s S0.tiles[1]! ys = 0 := by
      rw [← S0.adj_eq ys 0 h1_lt, h0_R]
    have h1_down : isUp S0.tiles[1]! = false := by simpa using S0.isUp_pat 1 h1_lt
    by_contra h1_t
    have h1_true : mask[1]! = true := Bool.eq_true_of_not_eq_false (by simpa using h1_t)
    have h1_S1 := hS1_surv_mem 1 h1_lt h1_true
    have hbd1 := (hS1_bd _ h1_S1).1
    have hdiff : leftX isUp a b s S0.tiles[1]! y1 = leftX isUp a b s S0.tiles[1]! ys - (y1 - ys) := by
      rw [leftX_affine isUp a b s S0.tiles[1]! y1, leftX_affine isUp a b s S0.tiles[1]! ys, h1_down]
      simp; ring
    linarith
  have hruleB : ∀ p, 0 < p → p + 1 < mask.length → p % 2 = 0 →
      mask[p - 1]! = true → mask[p]! = false → mask[p + 1]! = false := by
    intro p hp0 hp1 hpeven hpm1 hp
    have hp_lt : p < r := by omega
    have hpp1_lt : p + 1 < r := by omega
    have hpm1_lt : p - 1 < r := by omega
    rw [hmask_get p hp_lt] at hp
    have hdp : data.dieIdx S0.tiles[p]! = k + 1 := by
      have := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles p hp_lt) ▸ List.getElem_mem hp_lt)).2
      have hnot : ¬ (k + 1 < data.dieIdx S0.tiles[p]!) := by simpa using hp
      omega
    have hp_up : isUp S0.tiles[p]! = true := by simpa [hpeven] using S0.isUp_pat p hp_lt
    have hp_max : maxY isUp b s S0.tiles[p]! = ys := by rw [← data.ys_die, hdp]
    have hp_LR : leftX isUp a b s S0.tiles[p]! ys = rightX isUp a b s S0.tiles[p]! ys := by
      have hw := width_sub_eq isUp a b s S0.tiles[p]! ys
      simp only [hp_up, ↓reduceIte] at hw
      linarith
    have hlink_ys : rightX isUp a b s S0.tiles[p - 1]! ys = leftX isUp a b s S0.tiles[p + 1]! ys := by
      have h1 := S0.adj_eq ys (p - 1) (by omega)
      have hp1eq : p - 1 + 1 = p := by omega
      rw [hp1eq] at h1
      rw [h1, hp_LR, S0.adj_eq ys p hpp1_lt]
    have hpm1_down : isUp S0.tiles[p - 1]! = false := by
      have : (p - 1) % 2 ≠ 0 := by omega
      simpa [this] using S0.isUp_pat (p - 1) hpm1_lt
    have hpp1_down : isUp S0.tiles[p + 1]! = false := by
      have : (p + 1) % 2 ≠ 0 := by omega
      simpa [this] using S0.isUp_pat (p + 1) hpp1_lt
    by_contra hbad
    have hpp1_true : mask[p + 1]! = true := Bool.eq_true_of_not_eq_false (by simpa using hbad)
    have hm1_S1 := hS1_surv_mem (p - 1) hpm1_lt hpm1
    have hp1_S1 := hS1_surv_mem (p + 1) hpp1_lt hpp1_true
    have hm1_min : minY isUp b s S0.tiles[p - 1]! < ys := by
      have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (p - 1) hpm1_lt) ▸ List.getElem_mem hpm1_lt)).1
      have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt S0.tiles[p - 1]!).1.le (data.idx_lt S0.tiles[p - 1]!).2) (by omega)).mpr (by omega : data.birthIdx S0.tiles[p - 1]! < k + 1)
      rwa [data.ys_birth] at hlt_ys
    have hm1_max : y1 < maxY isUp b s S0.tiles[p - 1]! := by
      have hdi := ((S1.mem_iff _).mp hm1_S1).2
      have hle_ys := (ys_le_iff data (by omega) (data.idx_lt S0.tiles[p - 1]!).2).mpr hdi
      rw [data.ys_die] at hle_ys
      exact lt_of_lt_of_le hy1_hi hle_ys
    have hp1_min : minY isUp b s S0.tiles[p + 1]! < ys := by
      have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (p + 1) hpp1_lt) ▸ List.getElem_mem hpp1_lt)).1
      have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt S0.tiles[p + 1]!).1.le (data.idx_lt S0.tiles[p + 1]!).2) (by omega)).mpr (by omega : data.birthIdx S0.tiles[p + 1]! < k + 1)
      rwa [data.ys_birth] at hlt_ys
    have hp1_max : y1 < maxY isUp b s S0.tiles[p + 1]! := by
      have hdi := ((S1.mem_iff _).mp hp1_S1).2
      have hle_ys := (ys_le_iff data (by omega) (data.idx_lt S0.tiles[p + 1]!).2).mpr hdi
      rw [data.ys_die] at hle_ys
      exact lt_of_lt_of_le hy1_hi hle_ys
    have hm1_w_ys := leftX_lt_rightX (a := a) hs hm1_min (lt_trans hy1_lo hm1_max)
    have hp1_w_ys := leftX_lt_rightX (a := a) hs hp1_min (lt_trans hy1_lo hp1_max)
    have hm1_w_y1 := leftX_lt_rightX (a := a) hs (lt_trans hm1_min hy1_lo) hm1_max
    have hp1_w_y1 := leftX_lt_rightX (a := a) hs (lt_trans hp1_min hy1_lo) hp1_max
    have hm1_R_eq : rightX isUp a b s S0.tiles[p - 1]! y1 = rightX isUp a b s S0.tiles[p - 1]! ys := by
      dsimp [rightX]; rw [hpm1_down]; rfl
    have hp1_R_eq : rightX isUp a b s S0.tiles[p + 1]! y1 = rightX isUp a b s S0.tiles[p + 1]! ys := by
      dsimp [rightX]; rw [hpp1_down]; rfl
    have hp1_L_eq : leftX isUp a b s S0.tiles[p + 1]! y1 = leftX isUp a b s S0.tiles[p + 1]! ys - (y1 - ys) := by
      dsimp [leftX]; rw [hpp1_down]; dsimp; ring
    have hmx : max (leftX isUp a b s S0.tiles[p - 1]! y1) (leftX isUp a b s S0.tiles[p + 1]! y1) <
        min (rightX isUp a b s S0.tiles[p - 1]! y1) (rightX isUp a b s S0.tiles[p + 1]! y1) :=
      max_lt (lt_min hm1_w_y1 (by linarith)) (lt_min (by linarith) hp1_w_y1)
    let x0 := (max (leftX isUp a b s S0.tiles[p - 1]! y1) (leftX isUp a b s S0.tiles[p + 1]! y1) +
        min (rightX isUp a b s S0.tiles[p - 1]! y1) (rightX isUp a b s S0.tiles[p + 1]! y1)) / 2
    have hne : S0.tiles[p - 1]! ≠ S0.tiles[p + 1]! := by
      rw [getElem!_pos S0.tiles (p - 1) hpm1_lt, getElem!_pos S0.tiles (p + 1) hpp1_lt]
      exact (S0.nodup.getElem_inj_iff.not).mpr (by omega)
    have hx0_1 : (x0, y1) ∈ interior (boxTile (isUp S0.tiles[p - 1]!) (a S0.tiles[p - 1]!) (b S0.tiles[p - 1]!) (s S0.tiles[p - 1]!)) := by
      rw [mem_interior_boxTile_iff]
      change minY isUp b s S0.tiles[p - 1]! < y1 ∧ y1 < maxY isUp b s S0.tiles[p - 1]! ∧
        leftX isUp a b s S0.tiles[p - 1]! y1 < x0 ∧ x0 < rightX isUp a b s S0.tiles[p - 1]! y1
      exact ⟨lt_trans hm1_min hy1_lo, hm1_max,
        by dsimp [x0]; linarith [hmx, le_max_left (leftX isUp a b s S0.tiles[p - 1]! y1) (leftX isUp a b s S0.tiles[p + 1]! y1)],
        by dsimp [x0]; linarith [hmx, min_le_left (rightX isUp a b s S0.tiles[p - 1]! y1) (rightX isUp a b s S0.tiles[p + 1]! y1)]⟩
    have hx0_2 : (x0, y1) ∈ interior (boxTile (isUp S0.tiles[p + 1]!) (a S0.tiles[p + 1]!) (b S0.tiles[p + 1]!) (s S0.tiles[p + 1]!)) := by
      rw [mem_interior_boxTile_iff]
      change minY isUp b s S0.tiles[p + 1]! < y1 ∧ y1 < maxY isUp b s S0.tiles[p + 1]! ∧
        leftX isUp a b s S0.tiles[p + 1]! y1 < x0 ∧ x0 < rightX isUp a b s S0.tiles[p + 1]! y1
      exact ⟨lt_trans hp1_min hy1_lo, hp1_max,
        by dsimp [x0]; linarith [hmx, le_max_right (leftX isUp a b s S0.tiles[p - 1]! y1) (leftX isUp a b s S0.tiles[p + 1]! y1)],
        by dsimp [x0]; linarith [hmx, min_le_right (rightX isUp a b s S0.tiles[p - 1]! y1) (rightX isUp a b s S0.tiles[p + 1]! y1)]⟩
    exact Set.disjoint_left.mp (hdis _ _ hne) hx0_1 hx0_2
  have hruleC : 2 ≤ mask.length → mask.length % 2 = 1 →
      mask[mask.length - 2]! = true → mask[mask.length - 1]! = true := by
    intro hlen2 hrodd hm2
    have hrm1 : r - 1 < r := by omega
    have hrm2 : r - 2 < r := by omega
    have hrm2_down : isUp S0.tiles[r - 2]! = false := by
      have : (r - 2) % 2 ≠ 0 := by omega
      simpa [this] using S0.isUp_pat (r - 2) hrm2
    have hrm1_up : isUp S0.tiles[r - 1]! = true := by
      have : (r - 1) % 2 = 0 := by omega
      simpa [this] using S0.isUp_pat (r - 1) hrm1
    by_contra hbad
    have hrm1_false : mask[r - 1]! = false := by
      have : mask[mask.length - 1]! = false := Bool.eq_false_iff.mpr hbad
      simpa [hmask_len] using this
    rw [hmask_get (r - 1) hrm1] at hrm1_false
    have hd_last : data.dieIdx S0.tiles[r - 1]! = k + 1 := by
      have := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (r - 1) hrm1) ▸ List.getElem_mem hrm1)).2
      have hnot : ¬ (k + 1 < data.dieIdx S0.tiles[r - 1]!) := by simpa using hrm1_false
      omega
    have hmax_last : maxY isUp b s S0.tiles[r - 1]! = ys := by rw [← data.ys_die, hd_last]
    have hR_last : rightX isUp a b s S0.tiles[r - 1]! ys = L - ys := by
      have := S0.right_top ys
      rwa [getLast!_eq_getElem! S0.tiles S0.ne_nil] at this
    have hL_last : leftX isUp a b s S0.tiles[r - 1]! ys = L - ys := by
      have hw := width_sub_eq isUp a b s S0.tiles[r - 1]! ys
      simp only [hrm1_up, ↓reduceIte] at hw
      linarith
    have hR_m2_ys : rightX isUp a b s S0.tiles[r - 2]! ys = L - ys := by
      have h1 := S0.adj_eq ys (r - 2) (by omega)
      have : r - 2 + 1 = r - 1 := by omega
      rw [this, hL_last] at h1
      exact h1
    have hR_m2_y1 : rightX isUp a b s S0.tiles[r - 2]! y1 = L - ys := by
      rw [← hR_m2_ys]
      dsimp [rightX]; rw [hrm2_down]; simp
    have hm2_S1 := hS1_surv_mem (r - 2) hrm2 (by simpa [hmask_len] using hm2)
    have hbd_m2 := (hS1_bd _ hm2_S1).2
    linarith
  exact ⟨by simpa [mask] using S0.len_odd, hany, h1, hruleA, hruleB, hruleC⟩

lemma mask_mem_genMasks {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1)) :
    let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
    mask ∈ genMasks S0.tiles.length := by
  have hr := mask_rules_hold hs hcover hdis data hk1 S0 S1
  simpa using mem_genMasks_of_rules _ hr.odd hr.has_false hr.len1_true hr.ruleA hr.ruleB hr.ruleC

lemma surv_pos_lt {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {p q : ℕ} (hpq : p < q) (hq : q < S0.tiles.length)
    (hp_surv : k + 1 < data.dieIdx S0.tiles[p]!)
    (hq_surv : k + 1 < data.dieIdx S0.tiles[q]!) :
    S1.tiles.idxOf S0.tiles[p]! < S1.tiles.idxOf S0.tiles[q]! := by
  have hp : p < S0.tiles.length := lt_trans hpq hq
  let u := S0.tiles[p]!
  let v := S0.tiles[q]!
  have hu_S0 : u ∈ S0.tiles := by dsimp [u]; rw [getElem!_pos S0.tiles p hp]; exact List.getElem_mem hp
  have hv_S0 : v ∈ S0.tiles := by dsimp [v]; rw [getElem!_pos S0.tiles q hq]; exact List.getElem_mem hq
  have hu_S1 : u ∈ S1.tiles := (S1.mem_iff u).mpr ⟨by have := ((S0.mem_iff u).mp hu_S0).1; omega, hp_surv⟩
  have hv_S1 : v ∈ S1.tiles := (S1.mem_iff v).mpr ⟨by have := ((S0.mem_iff v).mp hv_S0).1; omega, hq_surv⟩
  let ys := data.ys[k + 1]!
  let y1 := (ys + data.ys[k + 2]!) / 2
  have hys_lt : ys < data.ys[k + 2]! := by
    have := data.dy_pos (k + 1) hk1; rw [data.dy_def] at this; dsimp [ys]; linarith
  have hy1_lo : ys < y1 := by dsimp [y1]; linarith
  have hy1_hi : y1 < data.ys[k + 2]! := by dsimp [y1]; linarith
  have hu_min : minY isUp b s u < ys := by
    have hbi := ((S0.mem_iff u).mp hu_S0).1
    have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt u).1.le (data.idx_lt u).2) (by omega)).mpr (by omega : data.birthIdx u < k + 1)
    rwa [data.ys_birth u] at hlt_ys
  have hu_max : y1 < maxY isUp b s u := by
    have hle_ys := (ys_le_iff data (by omega) (data.idx_lt u).2).mpr hp_surv
    rw [data.ys_die u] at hle_ys
    exact lt_of_lt_of_le hy1_hi hle_ys
  have hv_min : minY isUp b s v < ys := by
    have hbi := ((S0.mem_iff v).mp hv_S0).1
    have hlt_ys := (ys_lt_iff data (le_trans (data.idx_lt v).1.le (data.idx_lt v).2) (by omega)).mpr (by omega : data.birthIdx v < k + 1)
    rwa [data.ys_birth v] at hlt_ys
  have hv_max : y1 < maxY isUp b s v := by
    have hle_ys := (ys_le_iff data (by omega) (data.idx_lt v).2).mpr hq_surv
    rw [data.ys_die v] at hle_ys
    exact lt_of_lt_of_le hy1_hi hle_ys
  have hle_ys : ∀ t < S0.tiles.length, leftX isUp a b s S0.tiles[t]! ys ≤ rightX isUp a b s S0.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs (by omega : k < data.m) S0
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) le_rfl t ht
  have hchain := (strip_interval_le S0 ys hle_ys).1 p q hpq hq
  have hu_w_ys := leftX_lt_rightX (a := a) hs hu_min (lt_trans hy1_lo hu_max)
  have hv_w_ys := leftX_lt_rightX (a := a) hs hv_min (lt_trans hy1_lo hv_max)
  have hmid_ys : midX isUp a b s u ys < midX isUp a b s v ys := by dsimp [midX]; linarith
  have hne : u ≠ v := by
    dsimp [u, v]
    rw [getElem!_pos S0.tiles p hp, getElem!_pos S0.tiles q hq]
    exact (S0.nodup.getElem_inj_iff.not).mpr hpq.ne
  have hmid_y1 : midX isUp a b s u y1 < midX isUp a b s v y1 := by
    by_contra! hbad
    let d1 := midX isUp a b s v ys - midX isUp a b s u ys
    let d2 := midX isUp a b s u y1 - midX isUp a b s v y1
    have hd1 : 0 < d1 := by dsimp [d1]; linarith
    have hd2 : 0 ≤ d2 := by dsimp [d2]; linarith
    have hden : 0 < d1 + d2 := by linarith
    let t := d1 / (d1 + d2)
    have ht0 : 0 ≤ t := (div_pos hd1 hden).le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let y0 := (1 - t) * ys + t * y1
    have hy0_ge : ys ≤ y0 := by dsimp [y0]; nlinarith [hy1_lo.le, sub_nonneg.mpr ht1]
    have hy0_le : y0 ≤ y1 := by dsimp [y0]; nlinarith [hy1_lo.le, sub_nonneg.mpr ht1]
    have hmid0 : midX isUp a b s u y0 = midX isUp a b s v y0 := by
      rw [midX_affine isUp a b s u y0 ys y1 t, midX_affine isUp a b s v y0 ys y1 t]
      have hdiff : ((1 - t) * midX isUp a b s v ys + t * midX isUp a b s v y1) -
          ((1 - t) * midX isUp a b s u ys + t * midX isUp a b s u y1) =
          (1 - t) * d1 - t * d2 := by dsimp [d1, d2]; ring
      have hzero : (1 - t) * d1 - t * d2 = 0 := by dsimp [t]; field_simp [hden.ne']; ring
      linarith
    have hu0 := leftX_lt_rightX (a := a) hs (lt_of_lt_of_le hu_min hy0_ge) (lt_of_le_of_lt hy0_le hu_max)
    have hv0 := leftX_lt_rightX (a := a) hs (lt_of_lt_of_le hv_min hy0_ge) (lt_of_le_of_lt hy0_le hv_max)
    have hx0_u : (midX isUp a b s u y0, y0) ∈ interior (boxTile (isUp u) (a u) (b u) (s u)) := by
      rw [mem_interior_boxTile_iff]
      dsimp [minY, maxY] at hu_min hu_max
      dsimp [midX, leftX, rightX] at *
      exact ⟨lt_of_lt_of_le hu_min hy0_ge, lt_of_le_of_lt hy0_le hu_max, by linarith, by linarith⟩
    have hx0_v : (midX isUp a b s u y0, y0) ∈ interior (boxTile (isUp v) (a v) (b v) (s v)) := by
      rw [hmid0, mem_interior_boxTile_iff]
      dsimp [minY, maxY] at hv_min hv_max
      dsimp [midX, leftX, rightX] at *
      exact ⟨lt_of_lt_of_le hv_min hy0_ge, lt_of_le_of_lt hy0_le hv_max, by linarith, by linarith⟩
    exact Set.disjoint_left.mp (hdis u v hne) hx0_u hx0_v
  let ip := S1.tiles.idxOf u
  let iq := S1.tiles.idxOf v
  have hip_lt : ip < S1.tiles.length := List.idxOf_lt_length_iff.mpr hu_S1
  have hiq_lt : iq < S1.tiles.length := List.idxOf_lt_length_iff.mpr hv_S1
  have hip_eq : S1.tiles[ip]! = u := by rw [getElem!_pos S1.tiles ip hip_lt]; exact List.getElem_idxOf hip_lt
  have hiq_eq : S1.tiles[iq]! = v := by rw [getElem!_pos S1.tiles iq hiq_lt]; exact List.getElem_idxOf hiq_lt
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · change iq = ip at heq
    have : u = v := by rw [← hip_eq, ← hiq_eq, heq]
    exact hne this
  · have hord := S1.order_on y1 hy1_lo hy1_hi iq ip hgt hip_lt
    rw [hiq_eq, hip_eq] at hord
    have hu_w_y1 := leftX_lt_rightX (a := a) hs (lt_trans hu_min hy1_lo) hu_max
    have hv_w_y1 := leftX_lt_rightX (a := a) hs (lt_trans hv_min hy1_lo) hv_max
    dsimp [midX] at hmid_y1
    linarith

lemma no_gap_between_surv {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (_hs : ∀ i, 0 < s i)
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S1 : StripInfo n L isUp a b s data (k + 1)) {a0 b0 : ℕ}
    (ha0 : a0 ≤ b0) (hb0 : b0 ≤ S1.tiles.length)
    (hzero : ∀ t, a0 ≤ t → t < b0 →
      leftX isUp a b s S1.tiles[t]! data.ys[k + 1]! = rightX isUp a b s S1.tiles[t]! data.ys[k + 1]!) :
    b0 - a0 ≤ 1 ∧ (b0 = a0 + 1 → isUp S1.tiles[a0]! = false ∧ 0 < a0 ∧ b0 < S1.tiles.length ∧
      isUp S1.tiles[a0 - 1]! = true ∧ isUp S1.tiles[b0]! = true) := by
  let ys := data.ys[k + 1]!
  have hdown : ∀ t, a0 ≤ t → t < b0 → isUp S1.tiles[t]! = false := by
    intro t ht1 ht2
    have hlt : t < S1.tiles.length := by omega
    have hz := hzero t ht1 ht2
    have hmem : S1.tiles[t]! ∈ S1.tiles := getElem!_pos S1.tiles t hlt ▸ List.getElem_mem hlt
    have hbd := (S1.mem_iff _).mp hmem
    have hmax : ys < maxY isUp b s S1.tiles[t]! := by
      rw [← data.ys_die]
      exact (ys_lt_iff data (by omega) (data.idx_lt _).2).mpr hbd.2
    have hw := width_sub_eq isUp a b s S1.tiles[t]! ys
    by_contra hf
    have ht_up : isUp S1.tiles[t]! = true := Bool.eq_true_of_not_eq_false hf
    simp only [ht_up, ↓reduceIte] at hw
    linarith
  have hle1 : b0 - a0 ≤ 1 := by
    by_contra! hgt1
    have ha0_lt : a0 < S1.tiles.length := by omega
    have ha1_lt : a0 + 1 < S1.tiles.length := by omega
    have hd0 := hdown a0 le_rfl (by omega)
    have hd1 := hdown (a0 + 1) (by omega) (by omega)
    have hp0 := (S1.isUp_pat a0 ha0_lt).symm
    have hp1 := (S1.isUp_pat (a0 + 1) ha1_lt).symm
    rw [hd0] at hp0
    rw [hd1] at hp1
    simp only [decide_eq_false_iff_not] at hp0 hp1
    omega
  refine ⟨hle1, fun heq => ?_⟩
  have ha0_lt : a0 < S1.tiles.length := by omega
  have hd0 := hdown a0 le_rfl (by omega)
  have hp0 := (S1.isUp_pat a0 ha0_lt).symm
  rw [hd0] at hp0
  have ha0_odd : a0 % 2 = 1 := by
    simp only [decide_eq_false_iff_not] at hp0
    omega
  have ha0_pos : 0 < a0 := by omega
  have hb0_lt : b0 < S1.tiles.length := by
    have hodd := S1.len_odd
    omega
  have hm1_up : isUp S1.tiles[a0 - 1]! = true := by
    have hp := S1.isUp_pat (a0 - 1) (by omega)
    have hev : (a0 - 1) % 2 = 0 := by omega
    rw [hp, hev]; rfl
  have hb0_up : isUp S1.tiles[b0]! = true := by
    have hp := S1.isUp_pat b0 hb0_lt
    have hev : b0 % 2 = 0 := by omega
    rw [hp, hev]; rfl
  exact ⟨hd0, ha0_pos, hb0_lt, hm1_up, hb0_up⟩

lemma midTiles_spec (ms0 bval : ℕ) :
    let mid : List Tile := (List.range (ms0 + 1)).flatMap fun u =>
      if u > 0 then [{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }]
      else [{ isUp := true, birth := bval, die := 0 }]
    mid.length = 2 * (ms0 + 1) - 1 ∧
      ∀ t, (ht : t < mid.length) → mid[t] = { isUp := decide (t % 2 = 0), birth := bval, die := 0 } := by
  induction ms0 with
  | zero => simp
  | succ ms0 ih =>
    intro mid
    have hsplit : mid = ((List.range (ms0 + 1)).flatMap fun u =>
        if u > 0 then ([{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }] : List Tile)
        else [{ isUp := true, birth := bval, die := 0 }]) ++
        [{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }] := by
      dsimp [mid]
      rw [List.range_succ, List.flatMap_append]
      simp
    rcases ih with ⟨hlen, hget⟩
    set prev := (List.range (ms0 + 1)).flatMap fun u =>
      if u > 0 then ([{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }] : List Tile)
      else [{ isUp := true, birth := bval, die := 0 }]
    have hlen' : mid.length = 2 * (ms0 + 2) - 1 := by
      rw [hsplit, List.length_append, hlen]; simp; omega
    refine ⟨hlen', fun t ht => ?_⟩
    have hts : t < prev.length + 2 := by rw [hlen]; rw [hlen'] at ht; omega
    by_cases hlt : t < prev.length
    · have hget_m : mid[t] = prev[t] := by simp only [hsplit, List.getElem_append_left hlt]
      rw [hget_m]
      exact hget t hlt
    · have htge : prev.length ≤ t := Nat.le_of_not_lt hlt
      have hget_m : mid[t] = ([{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }] : List Tile)[t - prev.length]'(by simp; omega) := by
        simp only [hsplit, List.getElem_append_right htge]
      rw [hget_m]
      have hdiff : t - prev.length = 0 ∨ t - prev.length = 1 := by omega
      rcases hdiff with h0 | h1
      · have : t = prev.length := by omega
        subst this
        simp [hlen]
        have hodd : (2 * (ms0 + 1) - 1) % 2 = 1 := by omega
        simp [hodd]
      · have : t = prev.length + 1 := by omega
        subst this
        simp [hlen]
        have hev : (2 * (ms0 + 1) - 1 + 1) % 2 = 0 := by omega
        simp [hev]

lemma pat_tiles_eq (l : List Tile) (aStart ms0 bval : ℕ) (leftU rightU : Bool)
    (hlen : l.length = (if leftU then 1 else 0) + (2 * (ms0 + 1) - 1) + (if rightU then 1 else 0))
    (ha_par : aStart % 2 = 0 ↔ leftU = false)
    (hget : ∀ t, (ht : t < l.length) → l[t] = { isUp := decide ((aStart + t) % 2 = 0), birth := bval, die := 0 }) :
    l = (if leftU then [{ isUp := false, birth := bval, die := 0 }] else []) ++
      ((List.range (ms0 + 1)).flatMap fun u =>
        if u > 0 then [{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }]
        else [{ isUp := true, birth := bval, die := 0 }]) ++
      (if rightU then [{ isUp := false, birth := bval, die := 0 }] else []) := by
  have hm := midTiles_spec ms0 bval
  let mid : List Tile := (List.range (ms0 + 1)).flatMap fun u =>
    if u > 0 then ([{ isUp := false, birth := bval, die := 0 }, { isUp := true, birth := bval, die := 0 }] : List Tile)
    else [{ isUp := true, birth := bval, die := 0 }]
  let dL : List Tile := if leftU then [{ isUp := false, birth := bval, die := 0 }] else []
  let dR : List Tile := if rightU then [{ isUp := false, birth := bval, die := 0 }] else []
  rw [List.append_assoc]
  change l = dL ++ (mid ++ dR)
  have hdL_len : dL.length = if leftU then 1 else 0 := by cases leftU <;> simp [dL]
  have hdR_len : dR.length = if rightU then 1 else 0 := by cases rightU <;> simp [dR]
  have hmid_len : mid.length = 2 * (ms0 + 1) - 1 := hm.1
  have hrhs_len : (dL ++ (mid ++ dR)).length = l.length := by
    simp only [List.length_append, hdL_len, hmid_len, hdR_len, hlen]; omega
  refine List.ext_getElem hrhs_len.symm fun t ht1 ht2 => ?_
  rw [hget t ht1]
  have ha_mid : (aStart + dL.length) % 2 = 0 := by
    cases hl : leftU
    · have : aStart % 2 = 0 := ha_par.mpr hl
      simp [dL, hl]; omega
    · have hne : aStart % 2 ≠ 0 := fun h => by have := ha_par.mp h; rw [hl] at this; contradiction
      simp [dL, hl]; omega
  by_cases htL : t < dL.length
  · simp only [List.getElem_append_left htL]
    cases hl : leftU
    · simp [dL, hl] at htL
    · simp [dL, hl] at htL ⊢
      have ht0 : t = 0 := by omega
      subst ht0
      have hne : aStart % 2 ≠ 0 := fun h => by have := ha_par.mp h; rw [hl] at this; contradiction
      simp [show aStart % 2 = 1 by omega]
  · have hgeL : dL.length ≤ t := Nat.le_of_not_lt htL
    simp only [List.getElem_append_right hgeL]
    by_cases htM : t - dL.length < mid.length
    · simp only [List.getElem_append_left htM]
      rw [hm.2 (t - dL.length) htM]
      have hpar : decide ((aStart + t) % 2 = 0) = decide ((t - dL.length) % 2 = 0) := by
        have hsum : aStart + t = (aStart + dL.length) + (t - dL.length) := by omega
        rw [hsum, Nat.add_mod, ha_mid]; simp
      rw [hpar]
    · have hgeM : mid.length ≤ t - dL.length := Nat.le_of_not_lt htM
      simp only [List.getElem_append_right hgeM]
      cases hr : rightU
      · simp [dR, hr] at ht2; omega
      · have ht2' : t < dL.length + (mid.length + 1) := by
          simpa [dR, hr, List.length_append] using ht2
        have hteq : t = dL.length + mid.length := by omega
        have hzero : t - dL.length - mid.length = 0 := by omega
        have hpar : (aStart + t) % 2 ≠ 0 := by rw [hteq, hmid_len]; omega
        simp only [dR, hr, ↓reduceIte] at ht2 ⊢
        have hsub0 : t - dL.length - mid.length = 0 := hzero
        have hidx0 : ([({ isUp := false, birth := bval, die := 0 } : Tile)][t - dL.length - mid.length]'(by simp; omega)) =
            { isUp := false, birth := bval, die := 0 } := by
          simp [hsub0]
        rw [hidx0]
        simp [decide_eq_false hpar]

lemma sum_Ico_shift (a b : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Ico a b, f p = ∑ off ∈ Finset.range (b - a), f (a + off) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [Finset.sum_Ico_succ_top hab, ih, hsub, Finset.sum_range_succ]
      have hadd : a + (b - a) = b := by omega
      rw [hadd]
    · have h1 : Finset.Ico a (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      have h2 : b + 1 - a = 0 := by omega
      rw [h1, h2, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]

lemma run_slice_match {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    (hrules : MaskRules (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))))
    {i j : ℕ} (hij : i < j) (hj_le : j ≤ S0.tiles.length)
    (hfalse : ∀ p, i ≤ p → p < j → (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i)))[p]! = false)
    (hprev : i = 0 ∨ (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i)))[i - 1]! = true)
    (hnext : j = S0.tiles.length ∨ (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i)))[j]! = true) :
    let aStart := if i = 0 then 0 else S1.tiles.idxOf S0.tiles[i - 1]! + 1
    let bEnd := if j = S0.tiles.length then S1.tiles.length else S1.tiles.idxOf S0.tiles[j]!
    let leftU := decide (0 < i ∧ (i - 1) % 2 = 0)
    let rightU := decide (j < S0.tiles.length ∧ j % 2 = 0)
    let fc := (if leftU then 1 else 0) + (if rightU then 1 else 0)
    let ms0 := (bEnd - aStart - fc) / 2
    aStart < bEnd ∧ bEnd ≤ S1.tiles.length ∧
      (∀ t, aStart ≤ t → t < bEnd → data.birthIdx S1.tiles[t]! = k + 1) ∧
      bEnd - aStart = fc + (2 * (ms0 + 1) - 1) ∧
      ((S1.tiles.take bEnd).drop aStart).map (fun w => ({ isUp := isUp w, birth := k + 1, die := 0 } : Tile)) =
        (if leftU then [{ isUp := false, birth := k + 1, die := 0 }] else []) ++
        ((List.range (ms0 + 1)).flatMap fun u =>
          if u > 0 then [{ isUp := false, birth := k + 1, die := 0 }, { isUp := true, birth := k + 1, die := 0 }]
          else [{ isUp := true, birth := k + 1, die := 0 }]) ++
        (if rightU then [{ isUp := false, birth := k + 1, die := 0 }] else []) ∧
      ∑ u ∈ Finset.range (ms0 + 1), s S1.tiles[aStart + (if leftU then 1 else 0) + 2 * u]! =
        ∑ off ∈ Finset.range (j - i), (if (i + off) % 2 = 1 then s S0.tiles[i + off]! else 0) := by
  intro aStart bEnd leftU rightU fc ms0
  let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
  let r := S0.tiles.length
  let ys := data.ys[k + 1]!
  have hmask_len : mask.length = r := by simp [mask, r]
  have hmask_get : ∀ p < r, mask[p]! = decide (k + 1 < data.dieIdx S0.tiles[p]!) := by
    intro p hp; rw [getElem!_pos mask p (by omega), getElem!_pos S0.tiles p hp]; simp [mask]
  have hle_ys0 : ∀ t < r, leftX isUp a b s S0.tiles[t]! ys ≤ rightX isUp a b s S0.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs (by omega : k < data.m) S0
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) le_rfl t ht
  have hle_ys1 : ∀ t < S1.tiles.length, leftX isUp a b s S1.tiles[t]! ys ≤ rightX isUp a b s S1.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs hk1 S1 le_rfl
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) t ht
  have hodd_in : ∃ p, i ≤ p ∧ p < j ∧ p % 2 = 1 := by
    by_cases hi_odd : i % 2 = 1
    · exact ⟨i, le_rfl, hij, hi_odd⟩
    · have hi_even : i % 2 = 0 := by omega
      by_cases hi0 : i = 0
      · subst hi0
        have hr_ne1 : r ≠ 1 := by
          intro hr1
          have h1t := hrules.len1_true (by simp [r, hr1])
          have hf0 := hfalse 0 (le_refl 0) hij
          rw [h1t] at hf0; contradiction
        have hr_gt1 : 1 < mask.length := by have := S0.len_odd; omega
        have hf1 := hrules.ruleA hr_gt1 (hfalse 0 (le_refl 0) hij)
        have h1_lt : 1 < j := by
          by_contra hle
          have hj1 : j = 1 := by omega
          rcases hnext with hjr | hmj
          · omega
          · rw [hj1, hf1] at hmj; contradiction
        exact ⟨1, by omega, h1_lt, rfl⟩
      · have hm_prev : mask[i - 1]! = true := hprev.resolve_left hi0
        have hm_len : (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))).length = r := by simp [r]
        have hi_lt_rm1 : i + 1 < r := by
          by_contra hge
          have hirm1 : i = r - 1 := by omega
          have hr_ge2 : 2 ≤ (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))).length := by rw [hm_len]; omega
          have hm_last := hrules.ruleC hr_ge2 (by rw [hm_len]; exact S0.len_odd)
            (by
              change mask[mask.length - 2]! = true
              have : mask.length - 2 = i - 1 := by omega
              rw [this]; exact hm_prev)
          have hf_last := hfalse i le_rfl hij
          rw [hm_len] at hm_last
          have : r - 1 = i := by omega
          rw [this, hf_last] at hm_last; contradiction
        have hf1 := hrules.ruleB i (by omega) (by rw [hm_len]; omega) hi_even hm_prev (hfalse i le_rfl hij)
        have hi1_lt : i + 1 < j := by
          by_contra hle
          have hj1 : j = i + 1 := by omega
          rcases hnext with hjr | hmj
          · omega
          · rw [hj1, hf1] at hmj; contradiction
        exact ⟨i + 1, by omega, hi1_lt, by omega⟩
  let A := if i = 0 then (0 : ℝ) else rightX isUp a b s S0.tiles[i - 1]! ys
  let B := if j = r then L - ys else leftX isUp a b s S0.tiles[j]! ys
  have htel0 : B - A = ∑ p ∈ Finset.Ico i j,
      (rightX isUp a b s S0.tiles[p]! ys - leftX isUp a b s S0.tiles[p]! ys) := by
    have ht := sum_diff_telescope i j hij
      (fun p => leftX isUp a b s S0.tiles[p]! ys)
      (fun p => rightX isUp a b s S0.tiles[p]! ys)
      (fun p _ hp2 => S0.adj_eq ys p (by omega))
    rw [ht]
    have hA_eq : A = leftX isUp a b s S0.tiles[i]! ys := by
      dsimp [A]
      split_ifs with hi0
      · subst hi0; exact (S0.left_zero ys).symm
      · exact S0.adj_eq ys (i - 1) (by omega) |>.symm |> fun h => by
          have : i - 1 + 1 = i := by omega
          rw [this] at h; exact h.symm
    have hB_eq : B = rightX isUp a b s S0.tiles[j - 1]! ys := by
      dsimp [B]
      split_ifs with hjr
      · subst hjr
        have hrt := S0.right_top ys
        rw [getLast!_eq_getElem! S0.tiles S0.ne_nil] at hrt
        exact hrt.symm
      · have h1 := S0.adj_eq ys (j - 1) (by omega)
        have : j - 1 + 1 = j := by omega
        rw [this] at h1; exact h1.symm
    rw [hA_eq, hB_eq]
  have hw0_eq : ∀ p, i ≤ p → p < j →
      rightX isUp a b s S0.tiles[p]! ys - leftX isUp a b s S0.tiles[p]! ys =
        if p % 2 = 1 then s S0.tiles[p]! else 0 := by
    intro p hp1 hp2
    have hfp := hfalse p hp1 hp2
    rw [hmask_get p (by omega)] at hfp
    have hd : data.dieIdx S0.tiles[p]! = k + 1 := by
      have := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles p (by omega)) ▸ List.getElem_mem (by omega))).2
      have hnot : ¬ (k + 1 < data.dieIdx S0.tiles[p]!) := by simpa using hfp
      omega
    have hmax_ys : maxY isUp b s S0.tiles[p]! = ys := by rw [← data.ys_die, hd]
    have hw := width_sub_eq isUp a b s S0.tiles[p]! ys
    have hpat := S0.isUp_pat p (by omega)
    by_cases hodd : p % 2 = 1
    · have hf_up : isUp S0.tiles[p]! = false := by rw [hpat]; simp [hodd]
      dsimp [minY, maxY] at hmax_ys hw
      rw [hf_up] at hmax_ys hw
      simp only [Bool.false_eq_true, ↓reduceIte, hodd] at hmax_ys hw ⊢
      linarith
    · have hev : p % 2 = 0 := by omega
      have ht_up : isUp S0.tiles[p]! = true := by rw [hpat]; simp [hev]
      simp only [ht_up, ↓reduceIte] at hw
      simp only [hodd, ↓reduceIte]
      linarith
  have hBA_S0 : B - A = ∑ off ∈ Finset.range (j - i),
      (if (i + off) % 2 = 1 then s S0.tiles[i + off]! else 0) := by
    rw [htel0]
    have hsub : ∑ p ∈ Finset.Ico i j,
        (rightX isUp a b s S0.tiles[p]! ys - leftX isUp a b s S0.tiles[p]! ys) =
        ∑ p ∈ Finset.Ico i j, (if p % 2 = 1 then s S0.tiles[p]! else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_Ico] at hp
      exact hw0_eq p hp.1 hp.2
    rw [hsub, sum_Ico_shift]
  have hAB_lt : A < B := by
    obtain ⟨p0, hp0_ge, hp0_lt, hp0_odd⟩ := hodd_in
    have hsum_pos : 0 < ∑ p ∈ Finset.Ico i j, (if p % 2 = 1 then s S0.tiles[p]! else 0) := by
      refine Finset.sum_pos' (fun p _ => by split_ifs; exact (hs _).le; exact le_rfl)
        ⟨p0, Finset.mem_Ico.mpr ⟨hp0_ge, hp0_lt⟩, by simp [hp0_odd, hs _]⟩
    have hsub : ∑ p ∈ Finset.Ico i j, (if p % 2 = 1 then s S0.tiles[p]! else 0) =
        B - A := by
      rw [htel0]
      exact Finset.sum_congr rfl fun p hp => (hw0_eq p (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2).symm
    linarith
  have ha_le_S1 : aStart ≤ S1.tiles.length := by
    dsimp [aStart]
    split_ifs with hi0
    · exact Nat.zero_le _
    · have hm := hprev.resolve_left hi0
      rw [hmask_get (i - 1) (by omega)] at hm
      have hd : k + 1 < data.dieIdx S0.tiles[i - 1]! := by simpa using hm
      have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (i - 1) (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem1 : S0.tiles[i - 1]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, hd⟩
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem1
      omega
  have hb_le_S1 : bEnd ≤ S1.tiles.length := by
    dsimp [bEnd]
    split_ifs with hjr
    · exact le_rfl
    · have hm := hnext.resolve_left hjr
      rw [hmask_get j (by omega)] at hm
      have hd : k + 1 < data.dieIdx S0.tiles[j]! := by simpa using hm
      have hbi := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles j (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem1 : S0.tiles[j]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, hd⟩
      exact (List.idxOf_lt_length_iff.mpr hmem1).le
  have hab_le : aStart ≤ bEnd := by
    by_cases hi0 : i = 0 <;> by_cases hjr : j = S0.tiles.length <;> simp only [aStart, bEnd, hi0, hjr, ↓reduceIte]
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · dsimp [aStart] at ha_le_S1; rw [if_neg hi0] at ha_le_S1; exact ha_le_S1
    · have hm1 := hprev.resolve_left hi0
      have hm2 := hnext.resolve_left hjr
      rw [hmask_get (i - 1) (by omega)] at hm1
      rw [hmask_get j (by omega)] at hm2
      have hlt := surv_pos_lt hs hdis data hk1 S0 S1 (by omega : i - 1 < j) (by omega)
        (by simpa using hm1) (by simpa using hm2)
      omega
  have hAB_S1_eq : (aStart = bEnd → A = B) := by
    intro heq
    by_cases hi0 : i = 0 <;> by_cases hjr : j = r
    · have ha0 : aStart = 0 := by simp [aStart, hi0]
      have hb0 : bEnd = S1.tiles.length := by simp [bEnd, r, hjr]
      exfalso; exact S1.ne_nil (List.eq_nil_of_length_eq_zero (by omega))
    · have ha0 : aStart = 0 := by simp [aStart, hi0]
      have hb0 : S1.tiles.idxOf S0.tiles[j]! = 0 := by
        have hb_eq : bEnd = S1.tiles.idxOf S0.tiles[j]! := if_neg (by simpa [r] using hjr)
        omega
      have hm2 := hnext.resolve_left (by simpa [r] using hjr)
      rw [hmask_get j (by omega)] at hm2
      have hd2 : k + 1 < data.dieIdx S0.tiles[j]! := by simpa using hm2
      have hbi2 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles j (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem2 : S0.tiles[j]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, hd2⟩
      have hidx2 : S1.tiles[0]! = S0.tiles[j]! := by
        have hlt2 := List.idxOf_lt_length_iff.mpr hmem2
        rw [← hb0, getElem!_pos S1.tiles _ hlt2]
        exact List.getElem_idxOf hlt2
      have hA0 : A = 0 := by simp [A, hi0]
      have hB0 : B = 0 := by
        dsimp [B]; rw [if_neg hjr, ← hidx2]; exact S1.left_zero ys
      linarith
    · have ha_len : S1.tiles.idxOf S0.tiles[i - 1]! + 1 = S1.tiles.length := by
        have ha_eq : aStart = S1.tiles.idxOf S0.tiles[i - 1]! + 1 := if_neg hi0
        have hb_eq : bEnd = S1.tiles.length := if_pos (by simpa [r] using hjr)
        omega
      have hm1 := hprev.resolve_left hi0
      rw [hmask_get (i - 1) (by omega)] at hm1
      have hd1 : k + 1 < data.dieIdx S0.tiles[i - 1]! := by simpa using hm1
      have hbi1 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (i - 1) (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem1 : S0.tiles[i - 1]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, hd1⟩
      have hidx1 : S1.tiles.getLast! = S0.tiles[i - 1]! := by
        rw [getLast!_eq_getElem! S1.tiles S1.ne_nil]
        have hlt1 := List.idxOf_lt_length_iff.mpr hmem1
        have hlast : S1.tiles.length - 1 = S1.tiles.idxOf S0.tiles[i - 1]! := by omega
        rw [hlast, getElem!_pos S1.tiles _ hlt1]
        exact List.getElem_idxOf hlt1
      have hA_top : A = L - ys := by
        dsimp [A]; rw [if_neg hi0, ← hidx1]; exact S1.right_top ys
      have hB_top : B = L - ys := by simp [B, hjr]
      linarith
    · have ha_eq : aStart = S1.tiles.idxOf S0.tiles[i - 1]! + 1 := if_neg hi0
      have hb_eq : bEnd = S1.tiles.idxOf S0.tiles[j]! := if_neg (by simpa [r] using hjr)
      have hidx_eq : S1.tiles.idxOf S0.tiles[i - 1]! + 1 = S1.tiles.idxOf S0.tiles[j]! := by omega
      have hm1 := hprev.resolve_left hi0
      have hm2 := hnext.resolve_left (by simpa [r] using hjr)
      rw [hmask_get (i - 1) (by omega)] at hm1
      rw [hmask_get j (by omega)] at hm2
      have hbi1 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (i - 1) (by omega)) ▸ List.getElem_mem (by omega))).1
      have hbi2 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles j (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem1 : S0.tiles[i - 1]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm1⟩
      have hmem2 : S0.tiles[j]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm2⟩
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem1
      have hlt2 := List.idxOf_lt_length_iff.mpr hmem2
      have hget1 : S1.tiles[aStart - 1]! = S0.tiles[i - 1]! := by
        have h1 : aStart - 1 = S1.tiles.idxOf S0.tiles[i - 1]! := by omega
        rw [h1, getElem!_pos S1.tiles _ hlt1]; exact List.getElem_idxOf hlt1
      have hget2 : S1.tiles[bEnd]! = S0.tiles[j]! := by
        rw [hb_eq, getElem!_pos S1.tiles _ hlt2]; exact List.getElem_idxOf hlt2
      have hadj1 := S1.adj_eq ys (aStart - 1) (by omega)
      have ha_s : aStart - 1 + 1 = bEnd := by omega
      rw [ha_s, hget1, hget2] at hadj1
      dsimp [A, B]; rw [if_neg hi0, if_neg hjr]; exact hadj1
  have hab_lt : aStart < bEnd := lt_of_le_of_ne hab_le (fun h => absurd (hAB_S1_eq h) hAB_lt.ne)
  have hbirth_slice : ∀ t, aStart ≤ t → t < bEnd → data.birthIdx S1.tiles[t]! = k + 1 := by
    intro t ht1 ht2
    have ht_lt : t < S1.tiles.length := lt_of_lt_of_le ht2 hb_le_S1
    have ht_mem : S1.tiles[t]! ∈ S1.tiles := (getElem!_pos S1.tiles t ht_lt) ▸ List.getElem_mem ht_lt
    have ht_bd := (S1.mem_iff _).mp ht_mem
    by_contra hne
    have hle_k : data.birthIdx S1.tiles[t]! ≤ k := by omega
    have hmem0 : S1.tiles[t]! ∈ S0.tiles := (S0.mem_iff _).mpr ⟨hle_k, lt_trans (by omega) ht_bd.2⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hmem0
    have hpeq' : S0.tiles[p]! = S1.tiles[t]! := by rw [getElem!_pos S0.tiles p hp, hpeq]
    have hp_surv : k + 1 < data.dieIdx S0.tiles[p]! := by rw [hpeq']; exact ht_bd.2
    have hidx_S1_t : S1.tiles.idxOf S0.tiles[p]! = t := by
      rw [hpeq', getElem!_pos S1.tiles t ht_lt]; exact idxOf_getElem_of_nodup S1.nodup t ht_lt
    rcases lt_trichotomy p i with hpi | hpi | hpi
    · have hi0 : i ≠ 0 := by omega
      have ha_eq : aStart = S1.tiles.idxOf S0.tiles[i - 1]! + 1 := if_neg hi0
      rcases eq_or_lt_of_le (by omega : p ≤ i - 1) with rfl | hltp
      · omega
      · have hm1 := hprev.resolve_left hi0
        rw [hmask_get (i - 1) (by omega)] at hm1
        have hlt_s := surv_pos_lt hs hdis data hk1 S0 S1 hltp (by omega) hp_surv (by simpa using hm1)
        omega
    · subst hpi
      have hfp := hfalse p le_rfl hij
      rw [hmask_get p hp] at hfp
      simp only [hp_surv, decide_true] at hfp
      contradiction
    · have hj_le_p : j ≤ p := by
        by_contra hltj
        have hfp := hfalse p (by omega) (by omega)
        rw [hmask_get p hp] at hfp
        simp only [hp_surv, decide_true] at hfp
        contradiction
      have hj_lt_r : j < S0.tiles.length := by omega
      have hb_eq : bEnd = S1.tiles.idxOf S0.tiles[j]! := if_neg hj_lt_r.ne
      rcases eq_or_lt_of_le hj_le_p with rfl | hjp
      · omega
      · have hm2 := hnext.resolve_left hj_lt_r.ne
        rw [hmask_get j hj_lt_r] at hm2
        have hlt_s := surv_pos_lt hs hdis data hk1 S0 S1 hjp hp (by simpa using hm2) hp_surv
        omega
  have htel1 : B - A = ∑ t ∈ Finset.Ico aStart bEnd,
      (rightX isUp a b s S1.tiles[t]! ys - leftX isUp a b s S1.tiles[t]! ys) := by
    have ht := sum_diff_telescope aStart bEnd hab_lt
      (fun t => leftX isUp a b s S1.tiles[t]! ys)
      (fun t => rightX isUp a b s S1.tiles[t]! ys)
      (fun t _ ht2 => S1.adj_eq ys t (by omega))
    rw [ht]
    have hA_eq : A = leftX isUp a b s S1.tiles[aStart]! ys := by
      dsimp [A]
      split_ifs with hi0
      · have ha0 : aStart = 0 := if_pos hi0
        rw [ha0]; exact (S1.left_zero ys).symm
      · have ha_eq : aStart = S1.tiles.idxOf S0.tiles[i - 1]! + 1 := if_neg hi0
        have hm1 := hprev.resolve_left hi0
        rw [hmask_get (i - 1) (by omega)] at hm1
        have hbi1 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (i - 1) (by omega)) ▸ List.getElem_mem (by omega))).1
        have hmem1 : S0.tiles[i - 1]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm1⟩
        have hlt1 := List.idxOf_lt_length_iff.mpr hmem1
        have hget1 : S1.tiles[S1.tiles.idxOf S0.tiles[i - 1]!]! = S0.tiles[i - 1]! := by
          rw [getElem!_pos S1.tiles _ hlt1]; exact List.getElem_idxOf hlt1
        have hadj := S1.adj_eq ys (S1.tiles.idxOf S0.tiles[i - 1]!) (by omega)
        rw [hget1, ← ha_eq] at hadj
        exact hadj
    have hB_eq : B = rightX isUp a b s S1.tiles[bEnd - 1]! ys := by
      dsimp [B]
      split_ifs with hjr
      · have hb_eq : bEnd = S1.tiles.length := if_pos (by simpa [r] using hjr)
        have hrt := S1.right_top ys
        rw [getLast!_eq_getElem! S1.tiles S1.ne_nil] at hrt
        rw [hb_eq]; exact hrt.symm
      · have hb_eq : bEnd = S1.tiles.idxOf S0.tiles[j]! := if_neg (by simpa [r] using hjr)
        have hm2 := hnext.resolve_left (by simpa [r] using hjr)
        rw [hmask_get j (by omega)] at hm2
        have hbi2 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles j (by omega)) ▸ List.getElem_mem (by omega))).1
        have hmem2 : S0.tiles[j]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm2⟩
        have hlt2 := List.idxOf_lt_length_iff.mpr hmem2
        have hget2 : S1.tiles[S1.tiles.idxOf S0.tiles[j]!]! = S0.tiles[j]! := by
          rw [getElem!_pos S1.tiles _ hlt2]; exact List.getElem_idxOf hlt2
        have hadj := S1.adj_eq ys (bEnd - 1) (by omega)
        have hs1 : bEnd - 1 + 1 = S1.tiles.idxOf S0.tiles[j]! := by omega
        rw [hs1, hget2] at hadj
        exact hadj.symm
    rw [hA_eq, hB_eq]
  have hw1_eq : ∀ t, aStart ≤ t → t < bEnd →
      rightX isUp a b s S1.tiles[t]! ys - leftX isUp a b s S1.tiles[t]! ys =
        if isUp S1.tiles[t]! then s S1.tiles[t]! else 0 := by
    intro t ht1 ht2
    have hbirth := hbirth_slice t ht1 ht2
    have hmin_ys : minY isUp b s S1.tiles[t]! = ys := by rw [← data.ys_birth, hbirth]
    have hw := width_sub_eq isUp a b s S1.tiles[t]! ys
    dsimp [minY, maxY] at hmin_ys hw
    cases hu : isUp S1.tiles[t]!
    · rw [hu] at hmin_ys hw; simp at hmin_ys hw; simp; linarith
    · rw [hu] at hmin_ys hw; simp at hmin_ys hw; simp; linarith
  have ha_par : aStart % 2 = 0 ↔ leftU = false := by
    dsimp [aStart, leftU]
    split_ifs with hi0
    · simp [hi0]
    · have hm1 := hprev.resolve_left hi0
      rw [hmask_get (i - 1) (by omega)] at hm1
      have hbi1 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles (i - 1) (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem1 : S0.tiles[i - 1]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm1⟩
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem1
      have hget1 : S1.tiles[S1.tiles.idxOf S0.tiles[i - 1]!]! = S0.tiles[i - 1]! := by
        rw [getElem!_pos S1.tiles _ hlt1]; exact List.getElem_idxOf hlt1
      have hp1 := S1.isUp_pat (S1.tiles.idxOf S0.tiles[i - 1]!) hlt1
      have hp0 := S0.isUp_pat (i - 1) (by omega)
      rw [hget1, hp0] at hp1
      have hpos_i : 0 < i := Nat.pos_of_ne_zero hi0
      have hmod : decide ((S1.tiles.idxOf S0.tiles[i - 1]!) % 2 = 0) = decide ((i - 1) % 2 = 0) := hp1.symm
      simp only [decide_eq_decide] at hmod
      simp only [decide_eq_false_iff_not, not_and, hpos_i, true_implies]
      omega
  have hb_par : (bEnd - 1) % 2 = 0 ↔ rightU = false := by
    dsimp [bEnd, rightU]
    split_ifs with hjr
    · have hodd1 := S1.len_odd
      have hfalse_r : decide (j < S0.tiles.length ∧ j % 2 = 0) = false := by simp [hjr]
      rw [hfalse_r]
      simp only [iff_true]
      omega
    · have hm2 := hnext.resolve_left hjr
      rw [hmask_get j (by omega)] at hm2
      have hbi2 := ((S0.mem_iff _).mp ((getElem!_pos S0.tiles j (by omega)) ▸ List.getElem_mem (by omega))).1
      have hmem2 : S0.tiles[j]! ∈ S1.tiles := (S1.mem_iff _).mpr ⟨by omega, by simpa using hm2⟩
      have hlt2 := List.idxOf_lt_length_iff.mpr hmem2
      have hget2 : S1.tiles[S1.tiles.idxOf S0.tiles[j]!]! = S0.tiles[j]! := by
        rw [getElem!_pos S1.tiles _ hlt2]; exact List.getElem_idxOf hlt2
      have hp1 := S1.isUp_pat (S1.tiles.idxOf S0.tiles[j]!) hlt2
      have hp0 := S0.isUp_pat j (by omega)
      rw [hget2, hp0] at hp1
      have hmod : decide ((S1.tiles.idxOf S0.tiles[j]!) % 2 = 0) = decide (j % 2 = 0) := hp1.symm
      simp only [decide_eq_decide] at hmod
      have hb_eq : bEnd = S1.tiles.idxOf S0.tiles[j]! := if_neg hjr
      have hb_pos : 0 < S1.tiles.idxOf S0.tiles[j]! := by omega
      have hj_lt : j < S0.tiles.length := by omega
      simp only [decide_eq_false_iff_not, not_and, hj_lt, true_implies]
      omega
  have hfc_lt : fc < bEnd - aStart := by
    by_contra! hle
    have hnot_both : ¬ (bEnd - aStart = 1 ∧ leftU = true ∧ rightU = true) := by
      rintro ⟨hlen1, hl, hr⟩
      have ha_odd : aStart % 2 ≠ 0 := by intro h; rw [ha_par.mp h] at hl; contradiction
      have hb_eq : bEnd - 1 = aStart := by omega
      have hup_a : isUp S1.tiles[aStart]! = false := by
        rw [S1.isUp_pat aStart (by omega)]; simp [ha_odd]
      have hBA0 : B - A = 0 := by
        rw [htel1]
        have hico : Finset.Ico aStart bEnd = {aStart} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton, hw1_eq aStart le_rfl hab_lt, hup_a]
        rfl
      linarith
    have ha0 := ha_par
    have hb0 := hb_par
    cases hl : leftU <;> cases hr : rightU <;> (
      dsimp [fc] at hle
      simp only [hl, hr] at ha0 hb0 hnot_both hle
      simp at ha0 hb0 hnot_both hle
      omega)
  have hpar_diff : (bEnd - aStart - fc) % 2 = 1 := by
    by_cases hl : leftU = true
    · by_cases hr : rightU = true
      · have hfc1 : fc = 2 := by simp [fc, hl, hr]
        have ha1 : aStart % 2 ≠ 0 := by intro h; have := ha_par.mp h; rw [hl] at this; contradiction
        have hb1 : (bEnd - 1) % 2 ≠ 0 := by intro h; have := hb_par.mp h; rw [hr] at this; contradiction
        rw [hfc1]; omega
      · have hr' : rightU = false := Bool.eq_false_iff.mpr hr
        have hfc1 : fc = 1 := by simp [fc, hl, hr']
        have ha1 : aStart % 2 ≠ 0 := by intro h; have := ha_par.mp h; rw [hl] at this; contradiction
        have hb1 : (bEnd - 1) % 2 = 0 := hb_par.mpr hr'
        rw [hfc1]; omega
    · have hl' : leftU = false := Bool.eq_false_iff.mpr hl
      by_cases hr : rightU = true
      · have hfc1 : fc = 1 := by simp [fc, hl', hr]
        have ha1 : aStart % 2 = 0 := ha_par.mpr hl'
        have hb1 : (bEnd - 1) % 2 ≠ 0 := by intro h; have := hb_par.mp h; rw [hr] at this; contradiction
        rw [hfc1]; omega
      · have hr' : rightU = false := Bool.eq_false_iff.mpr hr
        have hfc1 : fc = 0 := by simp [fc, hl', hr']
        have ha1 : aStart % 2 = 0 := ha_par.mpr hl'
        have hb1 : (bEnd - 1) % 2 = 0 := hb_par.mpr hr'
        rw [hfc1]; omega
  have hlen_eq : bEnd - aStart = fc + (2 * (ms0 + 1) - 1) := by
    dsimp [ms0]; omega
  let slice := (S1.tiles.take bEnd).drop aStart
  have hslice_len : slice.length = bEnd - aStart := by
    simp [slice, List.length_drop, List.length_take, min_eq_left hb_le_S1]
  have hslice_get : ∀ off, (hoff : off < slice.length) →
      slice[off] = S1.tiles[aStart + off]! := by
    intro off hoff
    have hoff' : off < bEnd - aStart := by omega
    have hlt_S1 : aStart + off < S1.tiles.length := by omega
    rw [getElem!_pos S1.tiles (aStart + off) hlt_S1]
    dsimp [slice]
    rw [List.getElem_drop, List.getElem_take]
  let mapped := slice.map (fun w => ({ isUp := isUp w, birth := k + 1, die := 0 } : Tile))
  have hmapped_eq : mapped =
      (if leftU then [{ isUp := false, birth := k + 1, die := 0 }] else []) ++
      ((List.range (ms0 + 1)).flatMap fun u =>
        if u > 0 then [{ isUp := false, birth := k + 1, die := 0 }, { isUp := true, birth := k + 1, die := 0 }]
        else [{ isUp := true, birth := k + 1, die := 0 }]) ++
      (if rightU then [{ isUp := false, birth := k + 1, die := 0 }] else []) := by
    refine pat_tiles_eq mapped aStart ms0 (k + 1) leftU rightU
      (by simp only [mapped, List.length_map, hslice_len, hlen_eq]; dsimp [fc]; omega) ha_par fun t ht => ?_
    have hts : t < slice.length := by simpa [mapped] using ht
    dsimp [mapped]
    rw [List.getElem_map, hslice_get t hts, S1.isUp_pat (aStart + t) (by omega)]
  have hsum_eq : ∑ u ∈ Finset.range (ms0 + 1), s S1.tiles[aStart + (if leftU then 1 else 0) + 2 * u]! =
      ∑ off ∈ Finset.range (j - i), (if (i + off) % 2 = 1 then s S0.tiles[i + off]! else 0) := by
    rw [← hBA_S0, htel1]
    have hsum1 : ∑ t ∈ Finset.Ico aStart bEnd,
        (rightX isUp a b s S1.tiles[t]! ys - leftX isUp a b s S1.tiles[t]! ys) =
        ∑ t ∈ Finset.Ico aStart bEnd, (if isUp S1.tiles[t]! then s S1.tiles[t]! else 0) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      exact hw1_eq t ht.1 ht.2
    rw [hsum1]
    let mOff := if leftU then 1 else 0
    have hico_range : ∑ t ∈ Finset.Ico aStart bEnd, (if isUp S1.tiles[t]! then s S1.tiles[t]! else 0) =
        ∑ off ∈ Finset.range (bEnd - aStart),
          (if isUp S1.tiles[aStart + off]! then s S1.tiles[aStart + off]! else 0) :=
      sum_Ico_shift aStart bEnd (fun t => if isUp S1.tiles[t]! then s S1.tiles[t]! else 0)
    rw [hico_range]
    have ha_mid : (aStart + mOff) % 2 = 0 := by
      cases hl : leftU
      · have := ha_par.mpr hl; simp [mOff, hl]; omega
      · have hne : aStart % 2 ≠ 0 := fun h => by have := ha_par.mp h; rw [hl] at this; contradiction
        simp [mOff, hl]; omega
    have hsplit : ∑ off ∈ Finset.range (bEnd - aStart),
        (if isUp S1.tiles[aStart + off]! then s S1.tiles[aStart + off]! else 0) =
        ∑ off ∈ (Finset.range (bEnd - aStart)).filter (fun off => isUp S1.tiles[aStart + off]! = true),
          s S1.tiles[aStart + off]! := by
      rw [Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_bij (fun u _ => mOff + 2 * u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_range] at hu
      have hm_le_fc : mOff ≤ fc := by dsimp [mOff, fc]; split_ifs <;> omega
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [S1.isUp_pat (aStart + (mOff + 2 * u)) (by omega), decide_eq_true_eq]
      omega
    · intro u1 _ u2 _ h; omega
    · intro off hoff
      rw [Finset.mem_filter, Finset.mem_range] at hoff
      have hlen_mOff : bEnd - aStart = mOff + (2 * (ms0 + 1) - 1) + (if rightU then 1 else 0) := by
        dsimp [mOff, fc] at hlen_eq ⊢; omega
      have hup := hoff.2
      rw [S1.isUp_pat (aStart + off) (by omega), decide_eq_true_eq] at hup
      have hge_m : mOff ≤ off := by
        cases hl : leftU
        · simp [mOff, hl]
        · have hne0 : off ≠ 0 := by intro hz; subst hz; simp [mOff, hl] at ha_mid; omega
          simp [mOff, hl]; omega
      have hlt_top : off < mOff + (2 * (ms0 + 1) - 1) := by
        cases hr : rightU
        · simp [hr] at hlen_mOff; omega
        · have hne_last : off ≠ bEnd - aStart - 1 := by
            intro hlast; have hbe : aStart + off = bEnd - 1 := by omega
            rw [hbe] at hup; have := hb_par.mp hup; rw [hr] at this; contradiction
          simp [hr] at hlen_mOff; omega
      exact ⟨(off - mOff) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u _; dsimp [mOff]; rw [Nat.add_assoc]
  exact ⟨hab_lt, hb_le_S1, hbirth_slice, hlen_eq, hmapped_eq, hsum_eq⟩

end TransitionHelpers

section StepToReachable

open StripCert

lemma tileSide_finalTiles {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (data : StripGeomData n L isUp a b s)
    (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    {w : Fin n} (hw : w ∈ bornOrder data strips) :
    tileSide data.dy (finalTilesOf data strips)[(bornOrder data strips).idxOf w]! = s w := by
  have hlt : (bornOrder data strips).idxOf w < (bornOrder data strips).length :=
    List.idxOf_lt_length_iff.mpr hw
  have hlt_ft : (bornOrder data strips).idxOf w < (finalTilesOf data strips).length := by
    simpa [finalTilesOf] using hlt
  rw [getElem!_pos (finalTilesOf data strips) _ hlt_ft]
  simp only [finalTilesOf, List.getElem_map, List.getElem_idxOf hlt]
  exact data.tile_sum_dy w

lemma surv_slice_eq {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {p1 p2 : ℕ} (hp12 : p1 < p2) (hp2r : p2 ≤ S0.tiles.length)
    (htrue : ∀ p, p1 ≤ p → p < p2 → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true) :
    let aL := if p1 = 0 then 0 else S1.tiles.idxOf S0.tiles[p1]!
    let aR := S1.tiles.idxOf S0.tiles[p2 - 1]! + 1
    aL + (p2 - p1) = aR ∧ aR ≤ S1.tiles.length ∧
    (∀ off, off < p2 - p1 → S1.tiles[aL + off]! = S0.tiles[p1 + off]!) ∧
    (p2 = S0.tiles.length → aR = S1.tiles.length) := by
  let ys := data.ys[k + 1]!
  have hle_ys0 : ∀ t < S0.tiles.length, leftX isUp a b s S0.tiles[t]! ys ≤ rightX isUp a b s S0.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs (by omega : k < data.m) S0
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) le_rfl t ht
  have hle_ys1 : ∀ t < S1.tiles.length, leftX isUp a b s S1.tiles[t]! ys ≤ rightX isUp a b s S1.tiles[t]! ys :=
    fun t ht => strip_interval_width_nonneg hs hk1 S1 le_rfl
      ((ys_le_iff data (by omega) (by omega)).mpr (by omega)) t ht
  have hmem_S1 : ∀ p, p1 ≤ p → p < p2 → S0.tiles[p]! ∈ S1.tiles := by
    intro p hp1 hp2
    have hlt : p < S0.tiles.length := by omega
    have hbd := (S0.mem_iff S0.tiles[p]!).mp ((getElem!_pos S0.tiles p hlt) ▸ List.getElem_mem hlt)
    have hd : k + 1 < data.dieIdx S0.tiles[p]! := by simpa using htrue p hp1 hp2
    exact (S1.mem_iff S0.tiles[p]!).mpr ⟨by omega, hd⟩
  have hid_eq : ∀ off, off < p2 - p1 →
      S1.tiles.idxOf S0.tiles[p1 + off]! = (if p1 = 0 then 0 else S1.tiles.idxOf S0.tiles[p1]!) + off := by
    intro off
    induction off with
    | zero =>
      intro hoff
      simp only [Nat.add_zero]
      split_ifs with hp10
      · subst hp10
        have hm0 := hmem_S1 0 le_rfl (by omega)
        let u0 := S1.tiles.idxOf S0.tiles[0]!
        have hu0_lt : u0 < S1.tiles.length := List.idxOf_lt_length_iff.mpr hm0
        have hu0_eq : S1.tiles[u0]! = S0.tiles[0]! := by
          rw [getElem!_pos S1.tiles u0 hu0_lt]; exact List.getElem_idxOf hu0_lt
        have hzero : ∀ t, 0 ≤ t → t < u0 →
            leftX isUp a b s S1.tiles[t]! ys = rightX isUp a b s S1.tiles[t]! ys := by
          intro t _ ht
          have hchain := (strip_interval_le S1 ys hle_ys1).1 t u0 ht hu0_lt
          have hbd := ((strip_interval_le S1 ys hle_ys1).2 t (by omega)).1
          have hlz := S0.left_zero ys
          rw [← hu0_eq] at hlz
          linarith [hle_ys1 t (by omega)]
        have hng := no_gap_between_surv hs data hk1 S1 (Nat.zero_le u0) hu0_lt.le hzero
        omega
      · rfl
    | succ off ih =>
      intro hoff
      have hih := ih (by omega)
      let u0 := S1.tiles.idxOf S0.tiles[p1 + off]!
      let u1 := S1.tiles.idxOf S0.tiles[p1 + off + 1]!
      have hm0 := hmem_S1 (p1 + off) (by omega) (by omega)
      have hm1 := hmem_S1 (p1 + off + 1) (by omega) (by omega)
      have hu0_lt : u0 < S1.tiles.length := List.idxOf_lt_length_iff.mpr hm0
      have hu1_lt : u1 < S1.tiles.length := List.idxOf_lt_length_iff.mpr hm1
      have hu0_eq : S1.tiles[u0]! = S0.tiles[p1 + off]! := by
        rw [getElem!_pos S1.tiles u0 hu0_lt]; exact List.getElem_idxOf hu0_lt
      have hu1_eq : S1.tiles[u1]! = S0.tiles[p1 + off + 1]! := by
        rw [getElem!_pos S1.tiles u1 hu1_lt]; exact List.getElem_idxOf hu1_lt
      have hlt_u : u0 < u1 := by
        have ht0 : decide (k + 1 < data.dieIdx S0.tiles[p1 + off]!) = true := htrue _ (by omega) (by omega)
        have ht1 : decide (k + 1 < data.dieIdx S0.tiles[p1 + off + 1]!) = true := htrue _ (by omega) (by omega)
        exact surv_pos_lt hs hdis data hk1 S0 S1 (by omega : p1 + off < p1 + off + 1) (by omega)
          (by simpa using ht0) (by simpa using ht1)
      have hzero : ∀ t, u0 + 1 ≤ t → t < u1 →
          leftX isUp a b s S1.tiles[t]! ys = rightX isUp a b s S1.tiles[t]! ys := by
        intro t ht1 ht2
        have hadj := S0.adj_eq ys (p1 + off) (by omega)
        rw [← hu0_eq, ← hu1_eq] at hadj
        have hc1 : rightX isUp a b s S1.tiles[u0]! ys ≤ leftX isUp a b s S1.tiles[t]! ys := by
          rcases eq_or_lt_of_le ht1 with rfl | hgt
          · exact (S1.adj_eq ys u0 (by omega)).le
          · have h1 := S1.adj_eq ys u0 (by omega)
            have h2 := (strip_interval_le S1 ys hle_ys1).1 (u0 + 1) t hgt (by omega)
            linarith [hle_ys1 (u0 + 1) (by omega)]
        have hc2 : rightX isUp a b s S1.tiles[t]! ys ≤ leftX isUp a b s S1.tiles[u1]! ys :=
          (strip_interval_le S1 ys hle_ys1).1 t u1 ht2 hu1_lt
        linarith [hle_ys1 t (by omega)]
      have hng := no_gap_between_surv hs data hk1 S1 (by omega : u0 + 1 ≤ u1) hu1_lt.le hzero
      have hu1_ne : u1 ≠ u0 + 2 := by
        intro heq
        obtain ⟨_, _, _, hup0, hup1⟩ := hng.2 heq
        have hu0_pos : (u0 + 1) - 1 = u0 := by omega
        rw [hu0_pos, hu0_eq] at hup0
        rw [hu1_eq] at hup1
        have hp0 := (S0.isUp_pat (p1 + off) (by omega)).symm.trans hup0
        have hp1 := (S0.isUp_pat (p1 + off + 1) (by omega)).symm.trans hup1
        simp only [decide_eq_true_eq] at hp0 hp1
        omega
      have hu1_eq_succ : u1 = u0 + 1 := by omega
      have hu0_def : u0 = S1.tiles.idxOf S0.tiles[p1 + off]! := rfl
      change u1 = _
      rw [hu1_eq_succ, hu0_def, hih]
      omega
  let aL := if p1 = 0 then 0 else S1.tiles.idxOf S0.tiles[p1]!
  let aR := S1.tiles.idxOf S0.tiles[p2 - 1]! + 1
  have ha_last := hid_eq (p2 - p1 - 1) (by omega)
  have hsub_eq : p1 + (p2 - p1 - 1) = p2 - 1 := by omega
  rw [hsub_eq] at ha_last
  have haR_eq : aL + (p2 - p1) = aR := by
    dsimp [aL, aR]
    omega
  have hm_last := hmem_S1 (p2 - 1) (by omega) (by omega)
  have haR_le : aR ≤ S1.tiles.length := List.idxOf_lt_length_iff.mpr hm_last
  refine ⟨haR_eq, haR_le, ?_, ?_⟩
  · intro off hoff
    have hlt1 : aL + off < S1.tiles.length := by omega
    rw [← hid_eq off hoff, getElem!_pos S1.tiles _ (by rw [hid_eq off hoff]; exact hlt1)]
    exact List.getElem_idxOf (by rw [hid_eq off hoff]; exact hlt1)
  · intro hp2r'
    have hzero : ∀ t, aR ≤ t → t < S1.tiles.length →
        leftX isUp a b s S1.tiles[t]! ys = rightX isUp a b s S1.tiles[t]! ys := by
      intro t ht1 ht2
      have hrt0 := S0.right_top ys
      rw [getLast!_eq_getElem! S0.tiles S0.ne_nil, ← hp2r'] at hrt0
      have hlast1 : S1.tiles[aR - 1]! = S0.tiles[p2 - 1]! := by
        have hsub1 : aR - 1 = S1.tiles.idxOf S0.tiles[p2 - 1]! := Nat.add_sub_cancel _ 1
        rw [hsub1, getElem!_pos S1.tiles _ (List.idxOf_lt_length_iff.mpr hm_last)]
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm_last)
      rw [← hlast1] at hrt0
      have hc1 : rightX isUp a b s S1.tiles[aR - 1]! ys ≤ leftX isUp a b s S1.tiles[t]! ys := by
        have hadd1 : (aR - 1) + 1 = aR := Nat.sub_add_cancel (by dsimp [aR]; exact Nat.succ_le_succ (Nat.zero_le _))
        have hadj := S1.adj_eq ys (aR - 1) (by omega)
        rw [hadd1] at hadj
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · exact hadj.le
        · have h2 := (strip_interval_le S1 ys hle_ys1).1 aR t hgt ht2
          linarith [hle_ys1 aR (by omega)]
      have hbd := ((strip_interval_le S1 ys hle_ys1).2 t ht2).2
      linarith [hle_ys1 t ht2]
    have hng := no_gap_between_surv hs data hk1 S1 haR_le le_rfl hzero
    by_contra hne
    obtain ⟨_, _, hlt_bad, _, _⟩ := hng.2 (by omega)
    exact Nat.lt_irrefl _ hlt_bad

lemma slice_filter_surv_empty {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (data : StripGeomData n L isUp a b s) {k : ℕ} (_hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {aL aR : ℕ} (_haL : aL ≤ aR) (haR : aR ≤ S1.tiles.length)
    (hmatch : ∀ off, off < aR - aL → S1.tiles[aL + off]! ∈ S0.tiles) :
    ((S1.tiles.take aR).drop aL).filter (fun w => data.birthIdx w == k + 1) = [] := by
  rw [List.filter_eq_nil_iff]
  intro w hw
  obtain ⟨off, hoff, hweq⟩ := List.mem_iff_getElem.mp hw
  have hoff' : off < aR - aL := by
    simp only [List.length_drop, List.length_take, min_eq_left haR] at hoff
    exact hoff
  have hlt1 : aL + off < S1.tiles.length := by omega
  have hget : ((S1.tiles.take aR).drop aL)[off] = S1.tiles[aL + off]! := by
    rw [List.getElem_drop, List.getElem_take, getElem!_pos S1.tiles _ hlt1]
  rw [← hweq, hget]
  have hmem0 := hmatch off hoff'
  have hbi := ((S0.mem_iff _).mp hmem0).1
  simp only [beq_iff_eq]
  omega

lemma slice_filter_new_eq {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (data : StripGeomData n L isUp a b s) {k : ℕ} (_hk1 : k + 1 < data.m)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {aStart bEnd : ℕ} (hab : aStart ≤ bEnd) (hb : bEnd ≤ S1.tiles.length)
    (hbirth : ∀ t, aStart ≤ t → t < bEnd → data.birthIdx S1.tiles[t]! = k + 1) :
    ((S1.tiles.take bEnd).drop aStart).filter (fun w => data.birthIdx w == k + 1) =
      (S1.tiles.take bEnd).drop aStart := by
  rw [List.filter_eq_self]
  intro w hw
  obtain ⟨off, hoff, hweq⟩ := List.mem_iff_getElem.mp hw
  have hlen : ((S1.tiles.take bEnd).drop aStart).length = bEnd - aStart := by
    simp [List.length_drop, List.length_take, min_eq_left hb]
  have hoff' : off < bEnd - aStart := by omega
  have hlt1 : aStart + off < S1.tiles.length := by omega
  have hget : ((S1.tiles.take bEnd).drop aStart)[off] = S1.tiles[aStart + off]! := by
    rw [List.getElem_drop, List.getElem_take, getElem!_pos S1.tiles _ hlt1]
  rw [← hweq, hget, beq_iff_eq]
  exact hbirth (aStart + off) (by omega) (by omega)

lemma take_split_slice {α : Type*} (l : List α) {a b : ℕ} (hab : a ≤ b) :
    l.take b = l.take a ++ (l.take b).drop a := by
  have h1 : (l.take b).take a = l.take a := by rw [List.take_take, min_eq_left hab]
  conv_lhs => rw [← List.take_append_drop a (l.take b), h1]

lemma drop_split_slice {α : Type*} (l : List α) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    l.drop a = (l.take b).drop a ++ l.drop b := by
  conv_lhs => rw [← List.take_append_drop b l]
  rw [List.drop_append]
  have hlen : (l.take b).length = b := List.length_take_of_le hb
  rw [hlen]
  have hzero : a - b = 0 := by omega
  rw [hzero, List.drop_zero]

lemma filterMap_if_true_eq_map {α : Type*} (m : ℕ) (p : ℕ → Bool) (f : ℕ → α)
    (hp : ∀ off < m, p off = true) :
    ((List.range m).filterMap fun off => if p off then some (f off) else none) =
      (List.range m).map f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append]
    rw [ih (fun off hoff => hp off (by omega))]
    simp [hp m (by omega)]

lemma list_sum_range_map (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ u ∈ Finset.range m, f u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

lemma sum_filterMap_range_if (m : ℕ) (p : ℕ → Bool) (g : ℕ → ℝ) :
    ((List.range m).filterMap fun off => if p off then some (g off) else none).sum =
      ∑ off ∈ Finset.range m, if p off then g off else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.sum_append, ih, Finset.sum_range_succ]
    cases hp : p m <;> simp [hp]

lemma sum_even_range_eq (k0 : ℕ) (hk0 : 1 ≤ k0) (f : ℕ → ℝ) :
    ∑ q ∈ Finset.range k0, f (2 * q) =
      ∑ p ∈ Finset.range (2 * k0 - 1), (if p % 2 = 0 then f p else 0) := by
  induction k0 with
  | zero => omega
  | succ k0 ih =>
    cases k0 with
    | zero => simp
    | succ k1 =>
      have hlen : 2 * (k1 + 1 + 1) - 1 = (2 * (k1 + 1) - 1) + 2 := by omega
      rw [Finset.sum_range_succ, ih (by omega), hlen, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (2 * (k1 + 1) - 1) % 2 ≠ 0 := by omega
      have h2 : (2 * (k1 + 1) - 1 + 1) % 2 = 0 := by omega
      have h3 : 2 * (k1 + 1) - 1 + 1 = 2 * (k1 + 1) := by omega
      simp [h1, h3]

lemma list_slice_eq_map_range {α : Type*} [Inhabited α] (l : List α) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ l.length) :
    (l.take b).drop a = (List.range (b - a)).map fun off => l[a + off]! := by
  have hlen : ((l.take b).drop a).length = ((List.range (b - a)).map fun off => l[a + off]!).length := by
    simp [List.length_drop, List.length_take, min_eq_left hb]
  refine List.ext_getElem hlen fun off h1 h2 => ?_
  have hoff : off < b - a := by simpa using h2
  have hlt : a + off < l.length := by omega
  rw [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_range, getElem!_pos l _ hlt]

lemma surv_prefix_run {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {pos i j aCur : ℕ} (hpi : pos ≤ i) (hij : i < j) (hj_le : j ≤ S0.tiles.length)
    (htrue : ∀ p, pos ≤ p → p < i → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true)
    (hfalse_i : decide (k + 1 < data.dieIdx S0.tiles[i]!) = false)
    (hpos_spec : (pos = 0 ∧ aCur = 0) ∨
      (0 < pos ∧ pos = S0.tiles.length ∧ aCur = S1.tiles.length) ∨
      (0 < pos ∧ pos < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[pos]!) = true ∧
        aCur = S1.tiles.idxOf S0.tiles[pos]!)) :
    let aStart := if i = 0 then 0 else S1.tiles.idxOf S0.tiles[i - 1]! + 1
    aCur + (i - pos) = aStart ∧ aStart ≤ S1.tiles.length ∧
    (∀ off, off < i - pos → S1.tiles[aCur + off]! = S0.tiles[pos + off]!) ∧
    ((S1.tiles.take aStart).drop aCur).filter (fun w => data.birthIdx w == k + 1) = [] := by
  let aStart := if i = 0 then 0 else S1.tiles.idxOf S0.tiles[i - 1]! + 1
  by_cases hpi_eq : pos = i
  · have hi0 : i = 0 := by
      rcases hpos_spec with ⟨hp0, _⟩ | ⟨_, hpr, _⟩ | ⟨_, _, hm0, _⟩
      · omega
      · omega
      · rw [← hpi_eq] at hfalse_i; rw [hm0] at hfalse_i; contradiction
    have ha0 : aCur = 0 := by
      rcases hpos_spec with ⟨_, ha⟩ | ⟨_, hpr, _⟩ | ⟨_, _, _, _⟩
      · exact ha
      · omega
      · omega
    subst hi0
    simp [ha0]
  · have hpi_lt : pos < i := by omega
    have hi_pos : 0 < i := by omega
    have haCur_eq : aCur = if pos = 0 then 0 else S1.tiles.idxOf S0.tiles[pos]! := by
      rcases hpos_spec with ⟨hp0, ha⟩ | ⟨_, hpr, _⟩ | ⟨hp_pos, _, _, ha⟩
      · simp [hp0, ha]
      · omega
      · simp [hp_pos.ne', ha]
    have hs_eq := surv_slice_eq hs hdis data hk1 S0 S1 hpi_lt (by omega : i ≤ S0.tiles.length) htrue
    dsimp only at hs_eq
    have ha_eq : aStart = S1.tiles.idxOf S0.tiles[i - 1]! + 1 := if_neg hi_pos.ne'
    rw [← haCur_eq, ← ha_eq] at hs_eq
    refine ⟨hs_eq.1, hs_eq.2.1, hs_eq.2.2.1, ?_⟩
    exact slice_filter_surv_empty data hk1 S0 S1 (by omega) hs_eq.2.1 fun off hoff => by
      have hoff' : off < i - pos := by omega
      rw [hs_eq.2.2.1 off hoff', getElem!_pos S0.tiles _ (by omega)]
      exact List.getElem_mem (by omega)

lemma surv_tail {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    {pos aCur : ℕ} (hp_le : pos ≤ S0.tiles.length)
    (htrue : ∀ p, pos ≤ p → p < S0.tiles.length → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true)
    (hpos_spec : (pos = 0 ∧ aCur = 0) ∨
      (0 < pos ∧ pos = S0.tiles.length ∧ aCur = S1.tiles.length) ∨
      (0 < pos ∧ pos < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[pos]!) = true ∧
        aCur = S1.tiles.idxOf S0.tiles[pos]!)) :
    aCur + (S0.tiles.length - pos) = S1.tiles.length ∧
    (∀ off, off < S0.tiles.length - pos → S1.tiles[aCur + off]! = S0.tiles[pos + off]!) ∧
    (S1.tiles.drop aCur).filter (fun w => data.birthIdx w == k + 1) = [] := by
  rcases eq_or_lt_of_le hp_le with hp_eq | hp_lt
  · have ha_len : aCur = S1.tiles.length := by
      rcases hpos_spec with ⟨hp0, _⟩ | ⟨_, _, ha⟩ | ⟨_, hlt, _, _⟩
      · exfalso; exact S0.ne_nil (List.eq_nil_of_length_eq_zero (by omega))
      · exact ha
      · omega
    simp [hp_eq, ha_len]
  · have haCur_eq : aCur = if pos = 0 then 0 else S1.tiles.idxOf S0.tiles[pos]! := by
      rcases hpos_spec with ⟨hp0, ha⟩ | ⟨_, hpr, _⟩ | ⟨hp_pos, _, _, ha⟩
      · simp [hp0, ha]
      · omega
      · simp [hp_pos.ne', ha]
    have hs_eq := surv_slice_eq hs hdis data hk1 S0 S1 hp_lt le_rfl htrue
    dsimp only at hs_eq
    have haR_len : S1.tiles.idxOf S0.tiles[S0.tiles.length - 1]! + 1 = S1.tiles.length := hs_eq.2.2.2 rfl
    rw [← haCur_eq, haR_len] at hs_eq
    refine ⟨hs_eq.1, hs_eq.2.2.1, ?_⟩
    have htake : S1.tiles = S1.tiles.take S1.tiles.length := (List.take_length).symm
    conv_lhs => rw [htake]
    exact slice_filter_surv_empty data hk1 S0 S1 (by omega) le_rfl fun off hoff => by
      have hoff' : off < S0.tiles.length - pos := by omega
      rw [hs_eq.2.2.1 off hoff', getElem!_pos S0.tiles _ (by omega)]
      exact List.getElem_mem (by omega)

lemma remMin_le_bornAt {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) {k : ℕ} (hk1 : k + 1 < data.m)
    (S0 : StripInfo n L isUp a b s data k)
    (S1 : StripInfo n L isUp a b s data (k + 1))
    (hrules : MaskRules (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i)))) :
    ∀ (runs : List (Nat × Nat)) (pos aCur : ℕ),
      RunsSpec (S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))) pos runs →
      ((pos = 0 ∧ aCur = 0) ∨ (0 < pos ∧ pos = S0.tiles.length ∧ aCur = S1.tiles.length) ∨
        (0 < pos ∧ pos < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[pos]!) = true ∧
          aCur = S1.tiles.idxOf S0.tiles[pos]!)) →
      aCur ≤ S1.tiles.length →
      remMinNew S0.tiles.length runs ≤
        ((S1.tiles.drop aCur).filter (fun w => data.birthIdx w == k + 1)).length := by
  intro runs
  induction runs with
  | nil =>
    intro pos aCur _ _ _
    simp [remMinNew]
  | cons run rest ih =>
    rcases run with ⟨i, j⟩
    intro pos aCur hr hpos haCur
    let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
    have hmask_len : mask.length = S0.tiles.length := by simp [mask]
    have hmask_get : ∀ p < S0.tiles.length, mask[p]! = decide (k + 1 < data.dieIdx S0.tiles[p]!) := by
      intro p hp
      rw [getElem!_pos mask p (by omega), getElem!_pos S0.tiles p hp]
      simp [mask]
    obtain ⟨hpi, hij, hj_le, htrue, hfalse, hnext, hrest⟩ := hr
    rw [hmask_len] at hj_le hnext
    have htr : ∀ p, pos ≤ p → p < i → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true := fun p hp1 hp2 => by
      rw [← hmask_get p (by omega)]; exact htrue p hp1 hp2
    have hfi : decide (k + 1 < data.dieIdx S0.tiles[i]!) = false := by
      rw [← hmask_get i (by omega)]; exact hfalse i le_rfl hij
    have hpre := surv_prefix_run hs hdis data hk1 S0 S1 hpi hij hj_le htr hfi hpos
    let aStart := if i = 0 then 0 else S1.tiles.idxOf S0.tiles[i - 1]! + 1
    let bEnd := if j = S0.tiles.length then S1.tiles.length else S1.tiles.idxOf S0.tiles[j]!
    change aCur + (i - pos) = aStart ∧ aStart ≤ S1.tiles.length ∧
      (∀ off, off < i - pos → S1.tiles[aCur + off]! = S0.tiles[pos + off]!) ∧
      ((S1.tiles.take aStart).drop aCur).filter (fun w => data.birthIdx w == k + 1) = [] at hpre
    have hprev : i = 0 ∨ mask[i - 1]! = true := by
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      · have hpi_lt : pos < i := by
          rcases hpos with ⟨hp0, _⟩ | ⟨_, hpr, _⟩ | ⟨_, _, hm0, _⟩
          · omega
          · omega
          · by_contra hle
            have hpeq : pos = i := by omega
            rw [← hpeq] at hfi; rw [hm0] at hfi; contradiction
        exact Or.inr (htrue (i - 1) (by omega) (by omega))
    have hslice := run_slice_match hs hdis data hk1 S0 S1 hrules hij hj_le hfalse hprev hnext
    obtain ⟨hab_lt, hb_le, hbirth, hlen_eq, _, _⟩ := hslice
    change aStart < bEnd at hab_lt
    change bEnd ≤ S1.tiles.length at hb_le
    change ∀ t, aStart ≤ t → t < bEnd → data.birthIdx S1.tiles[t]! = k + 1 at hbirth
    have ha_le_b : aStart ≤ bEnd := hab_lt.le
    have haCur_le_a : aCur ≤ aStart := by omega
    have hdrop1 : S1.tiles.drop aCur = (S1.tiles.take aStart).drop aCur ++ S1.tiles.drop aStart :=
      drop_split_slice S1.tiles haCur_le_a hpre.2.1
    have hdrop2 : S1.tiles.drop aStart = (S1.tiles.take bEnd).drop aStart ++ S1.tiles.drop bEnd :=
      drop_split_slice S1.tiles ha_le_b hb_le
    have hflt_drop : ((S1.tiles.drop aCur).filter (fun w => data.birthIdx w == k + 1)).length =
        (bEnd - aStart) + ((S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1)).length := by
      rw [hdrop1, List.filter_append, hpre.2.2.2, List.nil_append, hdrop2, List.filter_append,
        slice_filter_new_eq data hk1 S1 ha_le_b hb_le hbirth, List.length_append]
      simp only [List.length_drop, List.length_take, min_eq_left hb_le]
    have hnext_pos : (j = 0 ∧ bEnd = 0) ∨
        (0 < j ∧ j = S0.tiles.length ∧ bEnd = S1.tiles.length) ∨
        (0 < j ∧ j < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[j]!) = true ∧
          bEnd = S1.tiles.idxOf S0.tiles[j]!) := by
      by_cases hjr : j = S0.tiles.length
      · exact Or.inr (Or.inl ⟨by omega, hjr, if_pos hjr⟩)
      · have hmj := hnext.resolve_left hjr
        rw [hmask_get j (by omega)] at hmj
        exact Or.inr (Or.inr ⟨by omega, by omega, hmj, if_neg hjr⟩)
    have hih := ih j bEnd hrest hnext_pos hb_le
    have hmin_eq : minNewOfRun S0.tiles.length (i, j) =
        1 + (if decide (0 < i ∧ (i - 1) % 2 = 0) then 1 else 0) +
        if decide (j < S0.tiles.length ∧ j % 2 = 0) then 1 else 0 := by
      have hl_b : (decide (0 < i) && ((i - 1) % 2 == 0)) = decide (0 < i ∧ (i - 1) % 2 = 0) := by
        by_cases h1 : 0 < i <;> by_cases h2 : (i - 1) % 2 = 0 <;> simp [h1, h2]
      have hr_b : (decide (j < S0.tiles.length) && (j % 2 == 0)) = decide (j < S0.tiles.length ∧ j % 2 = 0) := by
        by_cases h1 : j < S0.tiles.length <;> by_cases h2 : j % 2 = 0 <;> simp [h1, h2]
      dsimp [minNewOfRun]
      rw [hl_b, hr_b]
    dsimp [remMinNew] at hih ⊢
    rw [List.map_cons, List.sum_cons, hflt_drop, hmin_eq]
    omega

lemma assignRuns_hits {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    (hn10 : (bornOrder data strips).length ≤ 10)
    {k : ℕ} (hk1 : k + 1 < data.m)
    (hrules : MaskRules ((strips k hk1.le).tiles.map (fun i => decide (k + 1 < data.dieIdx i)))) :
    let S0 := strips k hk1.le
    let S1 := strips (k + 1) hk1
    let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
    let tilesDie := (bornPrefix data strips k).map fun w =>
      ({ isUp := isUp w, birth := data.birthIdx w, die := if data.dieIdx w ≤ k + 1 then data.dieIdx w else 0 } : Tile)
    ∀ (runs : List (Nat × Nat)) (pos aCur : ℕ) (curActive : List Nat) (curTiles : List Tile) (curEqs : List EqPair),
      RunsSpec mask pos runs →
      ((pos = 0 ∧ aCur = 0) ∨ (0 < pos ∧ pos = S0.tiles.length ∧ aCur = S1.tiles.length) ∨
        (0 < pos ∧ pos < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[pos]!) = true ∧
          aCur = S1.tiles.idxOf S0.tiles[pos]!)) →
      aCur ≤ S1.tiles.length →
      curActive = (S1.tiles.take aCur).map (bornOrder data strips).idxOf →
      curTiles = tilesDie ++ ((S1.tiles.take aCur).filter (fun w => data.birthIdx w == k + 1)).map
        (fun w => ({ isUp := isUp w, birth := k + 1, die := 0 } : Tile)) →
      (∀ eq ∈ curEqs, (∀ id ∈ eq.1, id < curTiles.length) ∧
        (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < curTiles.length)) →
      (∀ eq ∈ curEqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) →
      ∃ st' ∈ assignRuns 10 k (S0.tiles.map (bornOrder data strips).idxOf) mask runs curActive curTiles curEqs pos,
        st'.level = k + 1 ∧
        st'.active = S1.tiles.map (bornOrder data strips).idxOf ∧
        st'.tiles = stateTiles data strips (k + 1) ∧
        (∀ eq ∈ st'.eqs, (∀ id ∈ eq.1, id < st'.tiles.length) ∧
          (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st'.tiles.length)) ∧
        (∀ eq ∈ st'.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) := by
  intro S0 S1 mask tilesDie runs
  induction runs with
  | nil =>
    intro pos aCur curActive curTiles curEqs hr hpos haCur hcurAct hcurTiles hcurEqs_wf hcurEqs_hold
    dsimp [RunsSpec] at hr
    have hmask_len : mask.length = S0.tiles.length := by simp [mask]
    have hmask_get : ∀ p < S0.tiles.length, mask[p]! = decide (k + 1 < data.dieIdx S0.tiles[p]!) := by
      intro p hp
      rw [getElem!_pos mask p (by omega), getElem!_pos S0.tiles p hp]
      simp [mask]
    have htr : ∀ p, pos ≤ p → p < S0.tiles.length → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true := by
      intro p hp1 hp2
      rw [← hmask_get p hp2]
      exact hr.2 p hp1 (by omega)
    have htl := surv_tail hs hdis data hk1 S0 S1 (by omega) htr hpos
    let active := S0.tiles.map (bornOrder data strips).idxOf
    let tail := (List.range (active.length - pos)).filterMap fun off =>
      let p := pos + off
      if mask[p]! then some active[p]! else none
    have htail_eq : tail = (S1.tiles.drop aCur).map (bornOrder data strips).idxOf := by
      have hact_len : active.length = S0.tiles.length := by simp [active]
      have hfmap : tail = (List.range (S0.tiles.length - pos)).map fun off =>
          (bornOrder data strips).idxOf S1.tiles[aCur + off]! := by
        dsimp [tail]
        rw [hact_len, filterMap_if_true_eq_map (S0.tiles.length - pos) (fun off => mask[pos + off]!)
          (fun off => active[pos + off]!) (fun off hoff => hr.2 (pos + off) (by omega) (by omega))]
        refine List.ext_getElem (by simp) fun off h1 h2 => ?_
        have hoff : off < S0.tiles.length - pos := by simpa using h1
        have hp_lt : pos + off < S0.tiles.length := by omega
        have ha_p : active[pos + off]! = (bornOrder data strips).idxOf S0.tiles[pos + off]! := by
          rw [getElem!_pos active _ (by omega), getElem!_pos S0.tiles _ hp_lt]
          simp [active]
        rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range, ha_p, htl.2.1 off hoff]
      rw [hfmap]
      refine List.ext_getElem (by simp; omega) fun off h1 h2 => ?_
      have hoff : off < S0.tiles.length - pos := by simpa using h1
      have hlt1 : aCur + off < S1.tiles.length := by omega
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_drop,
        getElem!_pos S1.tiles _ hlt1]
    have hact_eq : curActive ++ tail = S1.tiles.map (bornOrder data strips).idxOf := by
      rw [hcurAct, htail_eq, ← List.map_append, List.take_append_drop]
    have hflt_eq : (S1.tiles.take aCur).filter (fun w => data.birthIdx w == k + 1) = bornAt data strips (k + 1) := by
      have hsplit : S1.tiles = S1.tiles.take aCur ++ S1.tiles.drop aCur := (List.take_append_drop aCur S1.tiles).symm
      have hba : bornAt data strips (k + 1) = S1.tiles.filter (fun w => data.birthIdx w == k + 1) := by
        dsimp [bornAt]; rw [dif_pos hk1]; congr 1
      rw [hba]
      conv_rhs => rw [hsplit]
      rw [List.filter_append, htl.2.2, List.append_nil]
    have htiles_eq : curTiles = stateTiles data strips (k + 1) := by
      rw [hcurTiles, hflt_eq, stateTiles, bornPrefix_succ, List.map_append]
      congr 1
      refine List.map_congr_left fun w hw => ?_
      have hbw : data.birthIdx w = k + 1 := (mem_bornAt data strips (k + 1) w).mp hw |>.2
      have hdw : ¬ (data.dieIdx w ≤ k + 1) := by
        have := (data.idx_lt w).1; omega
      simp [hbw, hdw]
    refine ⟨{ level := k + 1, active := curActive ++ tail, tiles := curTiles, eqs := curEqs }, ?_, rfl,
      hact_eq, htiles_eq, hcurEqs_wf, hcurEqs_hold⟩
    simp [assignRuns, active, tail]
  | cons run rest ih =>
    rcases run with ⟨i, j⟩
    intro pos aCur curActive curTiles curEqs hr hpos haCur hcurAct hcurTiles hcurEqs_wf hcurEqs_hold
    have hmask_len : mask.length = S0.tiles.length := by simp [mask]
    have hmask_get : ∀ p < S0.tiles.length, mask[p]! = decide (k + 1 < data.dieIdx S0.tiles[p]!) := by
      intro p hp
      rw [getElem!_pos mask p (by omega), getElem!_pos S0.tiles p hp]
      simp [mask]
    obtain ⟨hpi, hij, hj_le, htrue, hfalse, hnext, hrest⟩ := hr
    rw [hmask_len] at hj_le hnext
    have htr : ∀ p, pos ≤ p → p < i → decide (k + 1 < data.dieIdx S0.tiles[p]!) = true := fun p hp1 hp2 => by
      rw [← hmask_get p (by omega)]; exact htrue p hp1 hp2
    have hfi : decide (k + 1 < data.dieIdx S0.tiles[i]!) = false := by
      rw [← hmask_get i (by omega)]; exact hfalse i le_rfl hij
    have hpre := surv_prefix_run hs hdis data hk1 S0 S1 hpi hij hj_le htr hfi hpos
    let aStart := if i = 0 then 0 else S1.tiles.idxOf S0.tiles[i - 1]! + 1
    let bEnd := if j = S0.tiles.length then S1.tiles.length else S1.tiles.idxOf S0.tiles[j]!
    change aCur + (i - pos) = aStart ∧ aStart ≤ S1.tiles.length ∧
      (∀ off, off < i - pos → S1.tiles[aCur + off]! = S0.tiles[pos + off]!) ∧
      ((S1.tiles.take aStart).drop aCur).filter (fun w => data.birthIdx w == k + 1) = [] at hpre
    have hprev : i = 0 ∨ mask[i - 1]! = true := by
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      · have hpi_lt : pos < i := by
          rcases hpos with ⟨hp0, _⟩ | ⟨_, hpr, _⟩ | ⟨_, _, hm0, _⟩
          · omega
          · omega
          · by_contra hle
            have hpeq : pos = i := by omega
            rw [← hpeq] at hfi; rw [hm0] at hfi; contradiction
        exact Or.inr (htrue (i - 1) (by omega) (by omega))
    have hslice := run_slice_match hs hdis data hk1 S0 S1 hrules hij hj_le hfalse hprev hnext
    obtain ⟨hab_lt, hb_le, hbirth, hlen_eq, hmapped_eq, hsum_eq⟩ := hslice
    change aStart < bEnd at hab_lt
    change bEnd ≤ S1.tiles.length at hb_le
    change ∀ t, aStart ≤ t → t < bEnd → data.birthIdx S1.tiles[t]! = k + 1 at hbirth
    let active := S0.tiles.map (bornOrder data strips).idxOf
    have hact_len : active.length = S0.tiles.length := by simp [active]
    let leftU := i > 0 && (i - 1) % 2 == 0
    let rightU := j < S0.tiles.length && j % 2 == 0
    have hleftU_eq : leftU = decide (0 < i ∧ (i - 1) % 2 = 0) := by
      dsimp [leftU]; by_cases h1 : 0 < i <;> by_cases h2 : (i - 1) % 2 = 0 <;> simp [h1, h2]
    have hrightU_eq : rightU = decide (j < S0.tiles.length ∧ j % 2 = 0) := by
      dsimp [rightU]; by_cases h1 : j < S0.tiles.length <;> by_cases h2 : j % 2 = 0 <;> simp [h1, h2]
    let fc := (if leftU then 1 else 0) + (if rightU then 1 else 0)
    let ms0 := (bEnd - aStart - fc) / 2
    have hlen_eq' : bEnd - aStart = fc + (2 * (ms0 + 1) - 1) := by
      dsimp [fc, ms0]
      rw [hleftU_eq, hrightU_eq]
      exact hlen_eq
    have hnext_pos : (j = 0 ∧ bEnd = 0) ∨
        (0 < j ∧ j = S0.tiles.length ∧ bEnd = S1.tiles.length) ∨
        (0 < j ∧ j < S0.tiles.length ∧ decide (k + 1 < data.dieIdx S0.tiles[j]!) = true ∧
          bEnd = S1.tiles.idxOf S0.tiles[j]!) := by
      by_cases hjr : j = S0.tiles.length
      · exact Or.inr (Or.inl ⟨by omega, hjr, if_pos hjr⟩)
      · have hmj := hnext.resolve_left hjr
        rw [hmask_get j (by omega)] at hmj
        exact Or.inr (Or.inr ⟨by omega, by omega, hmj, if_neg hjr⟩)
    have hrem := remMin_le_bornAt hs hdis data hk1 S0 S1 hrules rest j bEnd hrest hnext_pos hb_le
    let newPre := (S1.tiles.take aStart).filter (fun w => data.birthIdx w == k + 1)
    let slice := (S1.tiles.take bEnd).drop aStart
    have haCur_le_a : aCur ≤ aStart := by omega
    have hflt_aStart : newPre = (S1.tiles.take aCur).filter (fun w => data.birthIdx w == k + 1) := by
      dsimp [newPre]
      rw [take_split_slice S1.tiles haCur_le_a, List.filter_append, hpre.2.2.2, List.append_nil]
    have hflt_bEnd : (S1.tiles.take bEnd).filter (fun w => data.birthIdx w == k + 1) = newPre ++ slice := by
      dsimp [newPre, slice]
      conv_lhs => rw [take_split_slice S1.tiles hab_lt.le]
      rw [List.filter_append, slice_filter_new_eq data hk1 S1 hab_lt.le hb_le hbirth]
    have hborn_decomp : bornAt data strips (k + 1) =
        newPre ++ slice ++ (S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1) := by
      have hba : bornAt data strips (k + 1) = S1.tiles.filter (fun w => data.birthIdx w == k + 1) := by
        dsimp [bornAt]; rw [dif_pos hk1]; congr 1
      rw [hba]
      conv_lhs => rw [← List.take_append_drop bEnd S1.tiles]
      rw [List.filter_append, hflt_bEnd]
    have hlen_bound : curTiles.length + slice.length + remMinNew S0.tiles.length rest ≤ 10 := by
      have hct_len : curTiles.length = (bornPrefix data strips k).length + newPre.length := by
        rw [hcurTiles, hflt_aStart, List.length_append, List.length_map, List.length_map]
      have hbo_len : (bornPrefix data strips k).length + (bornAt data strips (k + 1)).length ≤ 10 := by
        obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k + 1 ≤ data.m - 1)
        have hbp : (bornPrefix data strips (k + 1)).length ≤ (bornOrder data strips).length := by
          change _ ≤ (bornPrefix data strips (data.m - 1)).length
          rw [htail, List.length_append]; omega
        rw [bornPrefix_succ, List.length_append] at hbp
        omega
      rw [hborn_decomp, List.length_append, List.length_append] at hbo_len
      omega
    have hslice_len : slice.length = bEnd - aStart := by
      simp only [slice, List.length_drop, List.length_take, min_eq_left hb_le]
    let remMin := remMinNew S0.tiles.length rest
    let maxMs := if curTiles.length + remMin + fc + 1 ≤ 10 then
        (10 - (curTiles.length + remMin + fc) + 1) / 2
      else 0
    have hms0_lt : ms0 < maxMs := by
      have h1 : curTiles.length + remMin + fc + 1 ≤ 10 := by
        dsimp [remMin]; omega
      have h2 : curTiles.length + remMin + fc + 2 * ms0 + 1 ≤ 10 := by
        dsimp [remMin]; omega
      dsimp [maxMs]
      rw [if_pos h1]
      omega
    let prefixSurv := (List.range (i - pos)).filterMap fun off =>
      let p := pos + off
      if mask[p]! then some active[p]! else none
    have hprefixSurv_eq : prefixSurv = ((S1.tiles.take aStart).drop aCur).map (bornOrder data strips).idxOf := by
      dsimp [prefixSurv]
      rw [filterMap_if_true_eq_map (i - pos) (fun off => mask[pos + off]!) (fun off => active[pos + off]!)
        (fun off hoff => htrue (pos + off) (by omega) (by omega))]
      refine List.ext_getElem (by simp [List.length_drop, List.length_take, min_eq_left hpre.2.1]; omega) fun off h1 h2 => ?_
      have hoff : off < i - pos := by simpa using h1
      have hp_lt : pos + off < S0.tiles.length := by omega
      have hlt1 : aCur + off < S1.tiles.length := by omega
      have ha_p : active[pos + off]! = (bornOrder data strips).idxOf S0.tiles[pos + off]! := by
        rw [getElem!_pos active _ (by omega), getElem!_pos S0.tiles _ hp_lt]
        simp [active]
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_drop, List.getElem_take,
        ha_p, ← hpre.2.2.1 off hoff, getElem!_pos S1.tiles _ hlt1]
    let baseId := curTiles.length
    have hbaseId : baseId = (bornPrefix data strips k).length + newPre.length := by
      rw [← hflt_aStart] at hcurTiles
      dsimp [baseId]
      rw [hcurTiles, List.length_append, List.length_map, List.length_map]
    have hidx_slice : ∀ (x : ℕ) (hx : x < slice.length),
        (bornOrder data strips).idxOf slice[x] = baseId + x := by
      intro x hx
      obtain ⟨tail_m, htail_m⟩ := bornPrefix_prefix data strips (by omega : k + 1 ≤ data.m - 1)
      have hbo_split : bornOrder data strips =
          (bornPrefix data strips k ++ newPre) ++ slice ++
            ((S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1) ++ tail_m) := by
        change bornPrefix data strips (data.m - 1) = _
        rw [htail_m, bornPrefix_succ, hborn_decomp]
        simp only [List.append_assoc]
      have hbo_split' : bornOrder data strips =
          (bornPrefix data strips k ++ newPre) ++
            (slice ++ ((S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1) ++ tail_m)) := by
        rw [hbo_split, List.append_assoc]
      have hlen_pre : (bornPrefix data strips k ++ newPre).length = baseId := by
        rw [List.length_append, hbaseId]
      have hx_lt_bo : baseId + x < (bornOrder data strips).length := by
        rw [hbo_split']
        simp only [List.length_append, hlen_pre]
        omega
      have hget_bo : (bornOrder data strips)[baseId + x] = slice[x] := by
        have hlt_tail : x < (slice ++ ((S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1) ++ tail_m)).length := by
          rw [List.length_append]; omega
        have hge_pre : (bornPrefix data strips k ++ newPre).length ≤ baseId + x := by omega
        have h1 : (bornOrder data strips)[baseId + x] =
            (slice ++ ((S1.tiles.drop bEnd).filter (fun w => data.birthIdx w == k + 1) ++ tail_m))[baseId + x - (bornPrefix data strips k ++ newPre).length]'(by omega) := by
          simp only [hbo_split']
          exact List.getElem_append_right hge_pre
        have hsub : baseId + x - (bornPrefix data strips k ++ newPre).length = x := by omega
        rw [h1]
        simp only [hsub, List.getElem_append_left hx]
      rw [← hget_bo]
      exact idxOf_getElem_of_nodup (nodup_bornPrefix data strips (data.m - 1)) (baseId + x) hx_lt_bo
    let ms := ms0 + 1
    let dLeftTiles := if leftU then [({ isUp := false, birth := k + 1, die := 0 } : Tile)] else []
    let dLeftSeq := if leftU then [baseId] else []
    let midStart := baseId + dLeftTiles.length
    let midTiles : List Tile := (List.range ms).flatMap fun u =>
      if u > 0 then [{ isUp := false, birth := k + 1, die := 0 }, { isUp := true, birth := k + 1, die := 0 }]
      else [{ isUp := true, birth := k + 1, die := 0 }]
    let midSeq : List Nat := (List.range (2 * ms - 1)).map (fun x => midStart + x)
    let newUIds : List Nat := (List.range ms).map (fun u => midStart + 2 * u)
    let rightStart := midStart + midTiles.length
    let dRightTiles := if rightU then [({ isUp := false, birth := k + 1, die := 0 } : Tile)] else []
    let dRightSeq := if rightU then [rightStart] else []
    let dyingD : List EqSide := (List.range (j - i)).filterMap fun off =>
      let p := i + off
      if p % 2 == 1 then some (.tile active[p]!) else none
    have hmid_len : midTiles.length = 2 * ms - 1 := by
      have hm := midTiles_spec ms0 (k + 1)
      dsimp only at hm
      exact hm.1
    have hdL_len : dLeftTiles.length = if leftU then 1 else 0 := by
      by_cases hl : leftU = true <;> simp [dLeftTiles, hl]
    have hdR_len : dRightTiles.length = if rightU then 1 else 0 := by
      by_cases hr : rightU = true <;> simp [dRightTiles, hr]
    have hseq_eq : dLeftSeq ++ midSeq ++ dRightSeq = slice.map (bornOrder data strips).idxOf := by
      have hdLs : dLeftSeq.length = if leftU then 1 else 0 := by
        by_cases hl : leftU = true <;> simp [dLeftSeq, hl]
      have hdRs : dRightSeq.length = if rightU then 1 else 0 := by
        by_cases hr : rightU = true <;> simp [dRightSeq, hr]
      have hlen_seq : (dLeftSeq ++ midSeq ++ dRightSeq).length = slice.length := by
        simp only [List.length_append, hdLs, hdRs]
        dsimp [midSeq]
        rw [List.length_map, List.length_range, hslice_len, hlen_eq']
        dsimp [ms, fc]
        omega
      refine List.ext_getElem (by rw [hlen_seq, List.length_map]) fun x h1 h2 => ?_
      have hx : x < slice.length := by simpa using h2
      have hidx_x : (bornOrder data strips).idxOf (slice[x]'(by simpa using h2)) = baseId + x := hidx_slice x hx
      rw [List.getElem_map, hidx_x]
      simp only [List.append_assoc]
      by_cases hxL : x < dLeftSeq.length
      · rw [List.getElem_append_left hxL]
        by_cases hl : leftU = true
        · simp [dLeftSeq, hl] at hxL ⊢; omega
        · simp [dLeftSeq, hl] at hxL
      · have hxgeL : dLeftSeq.length ≤ x := Nat.le_of_not_lt hxL
        have hdLs_eq : dLeftSeq.length = dLeftTiles.length := by rw [hdLs, hdL_len]
        rw [List.getElem_append_right hxgeL]
        by_cases hxM : x - dLeftSeq.length < midSeq.length
        · rw [List.getElem_append_left hxM]
          dsimp [midSeq, midStart]
          rw [List.getElem_map, List.getElem_range]
          omega
        · have hxgeM : midSeq.length ≤ x - dLeftSeq.length := Nat.le_of_not_lt hxM
          rw [List.getElem_append_right hxgeM]
          by_cases hr : rightU = true
          · simp [dRightSeq, hr] at h1 ⊢
            dsimp [rightStart, midStart]
            have : x = dLeftTiles.length + midTiles.length := by
              have : x - dLeftSeq.length < midSeq.length + 1 := by omega
              have hdLs_eq2 : dLeftSeq.length = dLeftTiles.length := hdLs_eq
              have hms_len2 : midSeq.length = midTiles.length := by simp [midSeq, hmid_len]
              omega
            omega
          · simp [dRightSeq, hr] at h1
            omega
    have hcurAct' : curActive ++ prefixSurv ++ dLeftSeq ++ midSeq ++ dRightSeq =
        (S1.tiles.take bEnd).map (bornOrder data strips).idxOf := by
      have hsplit_take : S1.tiles.take bEnd = S1.tiles.take aCur ++ (S1.tiles.take aStart).drop aCur ++ slice := by
        have h1 := take_split_slice S1.tiles hab_lt.le
        have h2 := take_split_slice S1.tiles haCur_le_a
        dsimp [slice]
        conv_lhs => rw [h1, h2]
      have hlhs_eq : curActive ++ prefixSurv ++ dLeftSeq ++ midSeq ++ dRightSeq =
          curActive ++ prefixSurv ++ (dLeftSeq ++ midSeq ++ dRightSeq) := by
        simp only [List.append_assoc]
      rw [hlhs_eq, hcurAct, hprefixSurv_eq, hseq_eq, ← List.map_append, ← List.map_append, ← hsplit_take]
    have hnew_tiles_eq : dLeftTiles ++ midTiles ++ dRightTiles =
        slice.map (fun w => ({ isUp := isUp w, birth := k + 1, die := 0 } : Tile)) := by
      dsimp [dLeftTiles, midTiles, dRightTiles, ms, ms0, fc]
      rw [hleftU_eq, hrightU_eq]
      dsimp [slice, aStart, bEnd]
      exact hmapped_eq.symm
    have hcurTiles' : curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles =
        tilesDie ++ ((S1.tiles.take bEnd).filter (fun w => data.birthIdx w == k + 1)).map
          (fun w => ({ isUp := isUp w, birth := k + 1, die := 0 } : Tile)) := by
      have h1 : curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles =
          curTiles ++ (dLeftTiles ++ midTiles ++ dRightTiles) := by
        simp only [List.append_assoc]
      rw [h1, hcurTiles, hnew_tiles_eq, ← hflt_aStart, hflt_bEnd, List.map_append, List.append_assoc]
    have hwf_eq : ∀ eq ∈ curEqs ++ [(newUIds, dyingD)],
        (∀ id ∈ eq.1, id < (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length) ∧
        (∀ sd ∈ eq.2, match sd with
          | .total => True
          | .tile id => id < (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length) := by
      have hlen_tiles' : (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length = baseId + slice.length := by
        have h1 : curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles =
            curTiles ++ (dLeftTiles ++ midTiles ++ dRightTiles) := by
          simp only [List.append_assoc]
        rw [h1, hnew_tiles_eq, List.length_append, List.length_map]
      intro eq heq
      rcases List.mem_append.mp heq with h1 | h2
      · obtain ⟨hw1, hw2⟩ := hcurEqs_wf eq h1
        have hle_len : curTiles.length ≤ (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length := by
          simp only [List.length_append]; omega
        exact ⟨fun id hid => lt_of_lt_of_le (hw1 id hid) hle_len,
          fun sd hsd => by
            have := hw2 sd hsd
            cases sd with
            | total => trivial
            | tile id => exact lt_of_lt_of_le this hle_len⟩
      · rw [List.mem_singleton] at h2
        subst h2
        rw [hlen_tiles']
        refine ⟨?_, ?_⟩
        · intro id hid
          dsimp [newUIds] at hid
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hid
          rw [List.mem_range] at hu
          dsimp [midStart]
          have : dLeftTiles.length + 2 * u < slice.length := by
            rw [hslice_len, hlen_eq', hdL_len]; dsimp [fc, ms, ms0] at hu ⊢; omega
          omega
        · intro sd hsd
          dsimp [dyingD] at hsd
          obtain ⟨off, hoff, hsome⟩ := List.mem_filterMap.mp hsd
          rw [List.mem_range] at hoff
          by_cases hodd : (i + off) % 2 == 1
          · simp only [hodd, ↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            dsimp only
            have hp_lt : i + off < S0.tiles.length := by omega
            have hmem_bp := mem_bornPrefix_of_strip data strips hk1.le
              (by change S0.tiles[i + off]! ∈ S0.tiles; rw [getElem!_pos S0.tiles (i + off) hp_lt]; exact List.getElem_mem hp_lt)
            have hlt_bp : (bornOrder data strips).idxOf S0.tiles[i + off]! < (bornPrefix data strips k).length := by
              rw [idxOf_bornPrefix data strips hk1.le hmem_bp]
              exact List.idxOf_lt_length_iff.mpr hmem_bp
            have ha_eq : active[i + off]! = (bornOrder data strips).idxOf S0.tiles[i + off]! := by
              rw [getElem!_pos active _ (by omega), getElem!_pos S0.tiles _ hp_lt]
              simp [active]
            rw [ha_eq]
            omega
          · simp [hodd] at hsome
    have hnewEq_hold : evalEq data.m data.dy (finalTilesOf data strips) (newUIds, dyingD) = 0 := by
      dsimp [evalEq]
      have hlhs : (newUIds.map (fun id => tileSide data.dy (finalTilesOf data strips)[id]!)).sum =
          ∑ u ∈ Finset.range ms, s S1.tiles[aStart + (if leftU then 1 else 0) + 2 * u]! := by
        dsimp [newUIds]
        rw [List.map_map, list_sum_range_map]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_range] at hu
        dsimp only [Function.comp_apply]
        have hx_lt : dLeftTiles.length + 2 * u < slice.length := by
          rw [hslice_len, hlen_eq', hdL_len]; dsimp [fc, ms, ms0] at hu ⊢; omega
        have hget_sl : slice[dLeftTiles.length + 2 * u] = S1.tiles[aStart + (if leftU then 1 else 0) + 2 * u]! := by
          have hlt1 : aStart + (if leftU then 1 else 0) + 2 * u < S1.tiles.length := by
            rw [hslice_len, hdL_len] at hx_lt; omega
          rw [getElem!_pos S1.tiles _ hlt1]
          dsimp [slice]
          rw [List.getElem_drop, List.getElem_take]
          congr 1; simp only [hdL_len]; omega
        have hmid_eq : midStart + 2 * u = baseId + (dLeftTiles.length + 2 * u) := by
          dsimp [midStart]; omega
        rw [hmid_eq, ← hidx_slice (dLeftTiles.length + 2 * u) hx_lt, hget_sl]
        exact tileSide_finalTiles data strips (by
          have hlt1 : aStart + (if leftU then 1 else 0) + 2 * u < S1.tiles.length := by
            rw [hslice_len, hdL_len] at hx_lt; omega
          have hmem1 : S1.tiles[aStart + (if leftU then 1 else 0) + 2 * u]! ∈ S1.tiles := by
            rw [getElem!_pos S1.tiles _ hlt1]; exact List.getElem_mem hlt1
          have hbp1 := mem_bornPrefix_of_strip data strips hk1 hmem1
          obtain ⟨tail_m, htail_m⟩ := bornPrefix_prefix data strips (by omega : k + 1 ≤ data.m - 1)
          change _ ∈ bornPrefix data strips (data.m - 1)
          rw [htail_m]; exact List.mem_append_left _ hbp1)
      have hrhs : (dyingD.map (evalSide data.m data.dy (finalTilesOf data strips))).sum =
          ∑ off ∈ Finset.range (j - i), if (i + off) % 2 = 1 then s S0.tiles[i + off]! else 0 := by
        dsimp [dyingD]
        rw [List.map_filterMap]
        have hfm : ((List.range (j - i)).filterMap (fun off => Option.map (evalSide data.m data.dy (finalTilesOf data strips))
            (if (i + off) % 2 == 1 then some (EqSide.tile active[i + off]!) else none))).sum =
            ∑ off ∈ Finset.range (j - i), if (i + off) % 2 == 1 then
              tileSide data.dy (finalTilesOf data strips)[active[i + off]!]! else 0 := by
          rw [← sum_filterMap_range_if (j - i) (fun off => (i + off) % 2 == 1)
            (fun off => tileSide data.dy (finalTilesOf data strips)[active[i + off]!]!)]
          congr 1
          refine List.filterMap_congr fun off _ => ?_
          by_cases hodd : (i + off) % 2 = 1 <;> simp [hodd, evalSide, beq_iff_eq]
        change ((List.range (j - i)).filterMap (fun off => Option.map (evalSide data.m data.dy (finalTilesOf data strips))
            (if (i + off) % 2 == 1 then some (EqSide.tile active[i + off]!) else none))).sum = _
        rw [hfm]
        refine Finset.sum_congr rfl fun off hoff => ?_
        rw [Finset.mem_range] at hoff
        by_cases hodd : (i + off) % 2 = 1
        · have hodd_b : ((i + off) % 2 == 1) = true := by simp [hodd]
          simp only [hodd_b, ↓reduceIte]
          rw [if_pos hodd]
          have hp_lt : i + off < S0.tiles.length := by omega
          have ha_p : active[i + off]! = (bornOrder data strips).idxOf S0.tiles[i + off]! := by
            rw [getElem!_pos active _ (by omega), getElem!_pos S0.tiles _ hp_lt]
            simp [active]
          rw [ha_p]
          exact tileSide_finalTiles data strips (by
            have hmem0 : S0.tiles[i + off]! ∈ S0.tiles := by
              rw [getElem!_pos S0.tiles _ hp_lt]; exact List.getElem_mem hp_lt
            have hbp0 := mem_bornPrefix_of_strip data strips hk1.le hmem0
            obtain ⟨tail_m, htail_m⟩ := bornPrefix_prefix data strips (by omega : k ≤ data.m - 1)
            change _ ∈ bornPrefix data strips (data.m - 1)
            rw [htail_m]; exact List.mem_append_left _ hbp0)
        · have hodd_b : ((i + off) % 2 == 1) = false := by simp [hodd]
          simp [hodd_b, hodd]
      rw [hlhs, hrhs]
      dsimp [ms, ms0, fc, aStart, bEnd]
      rw [hleftU_eq, hrightU_eq, hsum_eq, sub_self]
    have hcurEqs_wf' : ∀ eq ∈ curEqs ++ [(newUIds, dyingD)],
        (∀ id ∈ eq.1, id < (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length) ∧
        (∀ sd ∈ eq.2, match sd with
          | .total => True
          | .tile id => id < (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles).length) :=
      hwf_eq
    have hcurEqs_hold' : ∀ eq ∈ curEqs ++ [(newUIds, dyingD)],
        evalEq data.m data.dy (finalTilesOf data strips) eq = 0 := by
      intro eq heq
      rcases List.mem_append.mp heq with h1 | h2
      · exact hcurEqs_hold eq h1
      · rw [List.mem_singleton] at h2; subst h2; exact hnewEq_hold
    obtain ⟨st', hmem_st', hres⟩ := ih j bEnd
      (curActive ++ prefixSurv ++ dLeftSeq ++ midSeq ++ dRightSeq)
      (curTiles ++ dLeftTiles ++ midTiles ++ dRightTiles)
      (curEqs ++ [(newUIds, dyingD)])
      hrest hnext_pos hb_le hcurAct' hcurTiles' hcurEqs_wf' hcurEqs_hold'
    refine ⟨st', ?_, hres⟩
    dsimp [assignRuns]
    have hact_len' : (S0.tiles.map (bornOrder data strips).idxOf).length = S0.tiles.length := by simp
    simp only [hact_len']
    rw [List.mem_flatMap]
    refine ⟨ms0, List.mem_range.mpr hms0_lt, ?_⟩
    exact hmem_st'

lemma geom_step {n : ℕ} [Inhabited (Fin n)] {L : ℝ}
    {isUp : Fin n → Bool} {a b s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j))))
    (data : StripGeomData n L isUp a b s) (strips : ∀ k, k < data.m → StripInfo n L isUp a b s data k)
    (hn10 : (bornOrder data strips).length ≤ 10)
    {k : ℕ} (hk1 : k + 1 < data.m) (st : State)
    (hlv : st.level = k)
    (hact : st.active = (strips k hk1.le).tiles.map (bornOrder data strips).idxOf)
    (htl : st.tiles = stateTiles data strips k)
    (heqs_wf : ∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < st.tiles.length) ∧
      (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st.tiles.length))
    (heqs_hold : ∀ eq ∈ st.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) :
    ∃ st' ∈ stepStates 10 st,
      st'.level = k + 1 ∧
      st'.active = (strips (k + 1) hk1).tiles.map (bornOrder data strips).idxOf ∧
      st'.tiles = stateTiles data strips (k + 1) ∧
      (∀ eq ∈ st'.eqs, (∀ id ∈ eq.1, id < st'.tiles.length) ∧
        (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st'.tiles.length)) ∧
      (∀ eq ∈ st'.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) := by
  let S0 := strips k hk1.le
  let S1 := strips (k + 1) hk1
  let mask := S0.tiles.map (fun i => decide (k + 1 < data.dieIdx i))
  have hrules := mask_rules_hold hs hcover hdis data hk1 S0 S1
  have hmask_mem : mask ∈ genMasks st.active.length := by
    have hlen : st.active.length = mask.length := by simp [hact, mask, S0]
    rw [hlen]
    exact mem_genMasks_of_rules mask hrules.odd hrules.has_false hrules.len1_true hrules.ruleA hrules.ruleB hrules.ruleC
  have hr_eq : st.active.length = S0.tiles.length := by simp [hact, S0]
  have hruns := extractRuns_spec mask
  have hrem := remMin_le_bornAt hs hdis data hk1 S0 S1 hrules (extractRuns mask) 0 0 hruns
    (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _)
  have hrem_bound : st.tiles.length + remMinNew st.active.length (extractRuns mask) ≤ 10 := by
    have hlen_tiles : st.tiles.length = (bornPrefix data strips k).length := by
      rw [htl, stateTiles, List.length_map]
    have hba : S1.tiles.filter (fun w => data.birthIdx w == k + 1) = bornAt data strips (k + 1) := by
      dsimp [bornAt]; rw [dif_pos hk1]; congr 1
    have hbo_len : (bornPrefix data strips k).length + (bornAt data strips (k + 1)).length ≤ 10 := by
      obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k + 1 ≤ data.m - 1)
      have hbp : (bornPrefix data strips (k + 1)).length ≤ (bornOrder data strips).length := by
        change _ ≤ (bornPrefix data strips (data.m - 1)).length
        rw [htail, List.length_append]; omega
      rw [bornPrefix_succ, List.length_append] at hbp
      omega
    rw [hr_eq]
    rw [List.drop_zero, hba] at hrem
    omega
  have hsetDie : setDieList st.tiles st.active mask (k + 1) =
      (bornPrefix data strips k).map fun w =>
        ({ isUp := isUp w, birth := data.birthIdx w, die := if data.dieIdx w ≤ k + 1 then data.dieIdx w else 0 } : Tile) := by
    have hmask_len : st.active.length = mask.length := by simp [hact, mask, S0]
    have hlen_eq : (setDieList st.tiles st.active mask (k + 1)).length = (bornPrefix data strips k).length := by
      simp [setDieList, htl, stateTiles]
    refine List.ext_getElem (by rw [hlen_eq, List.length_map]) fun id hid1 hid2 => ?_
    have hid_bp : id < (bornPrefix data strips k).length := by simpa using hid2
    have hid_st : id < st.tiles.length := by rw [htl, stateTiles, List.length_map]; exact hid_bp
    dsimp [setDieList] at hid1 ⊢
    rw [List.getElem_mapIdx, List.getElem_map]
    let w := (bornPrefix data strips k)[id]
    have hst_id : st.tiles[id] =
        { isUp := isUp w, birth := data.birthIdx w, die := if data.dieIdx w ≤ k then data.dieIdx w else 0 } := by
      simp [htl, stateTiles, w]
    rw [hst_id]
    by_cases hd : id ∈ (List.zip st.active mask).filterMap (fun p => if !p.2 then some p.1 else none)
    · rw [if_pos hd]
      have hq := (mem_dying_iff st.active mask hmask_len id).mp hd
      obtain ⟨q, hq_lt, haq, hmq⟩ := hq
      have hq_S0 : q < S0.tiles.length := by simpa [hr_eq] using hq_lt
      have hmem_S0 : S0.tiles[q]! ∈ S0.tiles := (getElem!_pos S0.tiles q hq_S0) ▸ List.getElem_mem hq_S0
      have hw_eq : w = S0.tiles[q]! := by
        have hact_q : st.active[q]! = (bornOrder data strips).idxOf S0.tiles[q]! := by
          rw [getElem!_pos st.active q hq_lt]
          simp only [hact, List.getElem_map, getElem!_pos S0.tiles q hq_S0]
          rfl
        have haq' : (bornOrder data strips).idxOf S0.tiles[q]! = id := hact_q.symm.trans haq
        have hbp_q := mem_bornPrefix_of_strip data strips hk1.le hmem_S0
        obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : k ≤ data.m - 1)
        have hid_bo : id < (bornOrder data strips).length := by
          dsimp [bornOrder]; rw [htail, List.length_append]; omega
        have hget_bo : (bornOrder data strips)[id]! = w := by
          rw [getElem!_pos (bornOrder data strips) id hid_bo]
          dsimp [bornOrder]
          simp only [htail, List.getElem_append_left hid_bp]
          rfl
        rw [← haq'] at hget_bo
        rw [← hget_bo]
        exact getElem!_bornOrder_idxOf data strips (by
          change _ ∈ bornPrefix data strips (data.m - 1); rw [htail]; exact List.mem_append_left _ hbp_q)
      have hm_S0 : mask[q]! = decide (k + 1 < data.dieIdx w) := by
        have hq_m : q < mask.length := by omega
        rw [getElem!_pos mask q hq_m]
        simp only [mask, List.getElem_map, getElem!_pos S0.tiles q hq_S0, hw_eq]
      rw [hmq] at hm_S0
      have hdie_S0 : k < data.dieIdx S0.tiles[q]! := ((S0.mem_iff _).mp hmem_S0).2
      rw [← hw_eq] at hdie_S0
      have hdie_eq : data.dieIdx w = k + 1 := by
        have hnot : ¬ (k + 1 < data.dieIdx w) := by simpa using hm_S0.symm
        omega
      dsimp [w] at hdie_eq ⊢
      simp [hdie_eq]
    · rw [if_neg hd]
      have hnot_dying : ∀ q < S0.tiles.length, S0.tiles[q]! = w → decide (k + 1 < data.dieIdx w) = true := by
        intro q hq hqw
        by_contra hf
        have hqw' : S0.tiles[q] = w := by rw [← getElem!_pos S0.tiles q hq]; exact hqw
        have hf' : mask[q]! = false := by
          have hq_m : q < mask.length := by omega
          rw [getElem!_pos mask q hq_m]
          simp only [mask, List.getElem_map, hqw', Bool.eq_false_iff.mpr hf]
        have haq : st.active[q]! = id := by
          have hq_a : q < st.active.length := by omega
          rw [getElem!_pos st.active q hq_a]
          simp only [hact, List.getElem_map]
          have hsq : (strips k hk1.le).tiles[q] = w := hqw'
          rw [hsq]
          dsimp [w]
          have hbp_w := List.getElem_mem hid_bp
          rw [idxOf_bornPrefix data strips hk1.le hbp_w]
          exact idxOf_getElem_of_nodup (nodup_bornPrefix data strips k) id hid_bp
        exact hd ((mem_dying_iff st.active mask hmask_len id).mpr ⟨q, by omega, haq, hf'⟩)
      by_cases hk_le : data.dieIdx w ≤ k
      · dsimp [w] at hk_le ⊢
        simp [hk_le, show data.dieIdx (bornPrefix data strips k)[id] ≤ k + 1 by omega]
      · have hgt_k : k < data.dieIdx w := by omega
        have hw_mem_bp : w ∈ bornPrefix data strips k := List.getElem_mem hid_bp
        have hbi_w := (mem_bornPrefix data strips k w).mp hw_mem_bp
        have hw_mem_S0 : w ∈ S0.tiles := (S0.mem_iff w).mpr ⟨hbi_w.1, hgt_k⟩
        obtain ⟨q, hq, hqw⟩ := List.mem_iff_getElem.mp hw_mem_S0
        have hgt_k1 : k + 1 < data.dieIdx w := by
          have := hnot_dying q hq (by rw [getElem!_pos S0.tiles q hq]; exact hqw)
          simpa using this
        dsimp [w] at hk_le hgt_k1 ⊢
        simp [hk_le, show ¬ (data.dieIdx (bornPrefix data strips k)[id] ≤ k + 1) by omega]
  have hwf_die : ∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < (setDieList st.tiles st.active mask (k + 1)).length) ∧
      (∀ sd ∈ eq.2, match sd with
        | .total => True
        | .tile id => id < (setDieList st.tiles st.active mask (k + 1)).length) := by
    have hlen : (setDieList st.tiles st.active mask (k + 1)).length = st.tiles.length := by
      simp [setDieList]
    simpa [hlen] using heqs_wf
  obtain ⟨st', hmem_assign, hst'⟩ := assignRuns_hits hs hdis data strips hn10 hk1 hrules
    (extractRuns mask) 0 0 [] (setDieList st.tiles st.active mask (k + 1)) st.eqs
    hruns (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _) (by simp) (by rw [hsetDie]; simp) hwf_die heqs_hold
  refine ⟨st', ?_, hst'⟩
  dsimp [stepStates]
  rw [List.mem_flatMap]
  refine ⟨mask, hmask_mem, ?_⟩
  rw [if_pos hrem_bound, hlv]
  simpa [hact] using hmem_assign

lemma boxes_to_ReachableLeaf {n : ℕ} [Inhabited (Fin n)] (hn2 : 2 ≤ n) (hn10 : n ≤ 10)
    {L : ℝ} (hL : 0 < L) {isUp : Fin n → Bool} {a b s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i)
    (hcover : (⋃ i, boxTile (isUp i) (a i) (b i) (s i)) = stdTri L)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (boxTile (isUp i) (a i) (b i) (s i)))
      (interior (boxTile (isUp j) (a j) (b j) (s j)))) :
    let data := buildStripGeomData hL hs hcover
    let strips := fun k (hk : k < data.m) => buildStripInfo hL hs hcover hdis data k hk
    ∃ st0 ∈ initStates 10,
      ReachableLeaf 10 data.m data.dy (finalTilesOf data strips) st0 := by
  intro data strips
  have hn_bo : (bornOrder data strips).length ≤ 10 := le_trans (bornOrder_len_le data strips) hn10
  have hreach_down : ∀ (d k : ℕ) (hk : k < data.m), data.m - 1 - k = d →
      ∀ (st : State),
        st.level = k →
        st.active = (strips k hk).tiles.map (bornOrder data strips).idxOf →
        st.tiles = stateTiles data strips k →
        (∀ eq ∈ st.eqs, (∀ id ∈ eq.1, id < st.tiles.length) ∧
          (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st.tiles.length)) →
        (∀ eq ∈ st.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0) →
        ReachableLeaf 10 data.m data.dy (finalTilesOf data strips) st := by
    intro d
    induction d with
    | zero =>
      intro k hk hd st hlv hact htl heqs_wf heqs_hold
      have hkm : k = data.m - 1 := by have := data.hm_pos; omega
      subst hkm
      have hlen1 := strip_top_len_eq1 hs data (strips (data.m - 1) hk)
      have hval := validState_of_geom data strips (data.m - 1) hk st hlv hact htl heqs_wf heqs_hold
      have hact1 : st.active.length = 1 := by rw [hact, List.length_map, hlen1]
      have hlv1 : st.level + 1 = data.m := by have := data.hm_pos; omega
      have htl1 : st.tiles.length = (finalTilesOf data strips).length := by
        rw [htl, stateTiles, finalTilesOf, List.length_map, List.length_map]; rfl
      refine ReachableLeaf.leaf st hval hact1 hlv1 htl1 fun t0 ht0 => ?_
      have ht0_eq : t0 = (bornOrder data strips).idxOf (strips (data.m - 1) hk).tiles[0]! := by
        have hlen_pos : 0 < (strips (data.m - 1) hk).tiles.length := by omega
        have hact_cons : st.active = [(bornOrder data strips).idxOf (strips (data.m - 1) hk).tiles[0]!] := by
          rw [hact]
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
          simp [hx]
        rw [ht0] at hact_cons
        exact (List.cons.inj hact_cons).1
      have hmem_top : (strips (data.m - 1) hk).tiles[0]! ∈ (strips (data.m - 1) hk).tiles := by
        rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem (by omega)
      have hdie_m : data.dieIdx (strips (data.m - 1) hk).tiles[0]! = data.m := by
        have hbd1 := ((strips (data.m - 1) hk).mem_iff _).mp hmem_top
        have hbd2 := (data.idx_lt (strips (data.m - 1) hk).tiles[0]!).2
        omega
      have hbo_mem : (strips (data.m - 1) hk).tiles[0]! ∈ bornOrder data strips := by
        change _ ∈ bornPrefix data strips (data.m - 1)
        exact mem_bornPrefix_of_strip data strips hk hmem_top
      have hidx_lt : t0 < (bornOrder data strips).length := by
        rw [ht0_eq]; exact List.idxOf_lt_length_iff.mpr hbo_mem
      have hidx_ft : t0 < (finalTilesOf data strips).length := by
        simpa [finalTilesOf] using hidx_lt
      rw [getElem!_pos (finalTilesOf data strips) t0 hidx_ft]
      simp only [finalTilesOf, List.getElem_map]
      have hget_bo : (bornOrder data strips)[t0] = (strips (data.m - 1) hk).tiles[0]! := by
        have h1 := getElem!_bornOrder_idxOf data strips hbo_mem
        rw [← ht0_eq, getElem!_pos (bornOrder data strips) t0 hidx_lt] at h1
        exact h1
      rw [hget_bo, hdie_m]
    | succ d' ih =>
      intro k hk hd st hlv hact htl heqs_wf heqs_hold
      have hk1 : k + 1 < data.m := by omega
      have hval := validState_of_geom data strips k hk st hlv hact htl heqs_wf heqs_hold
      have hrules := mask_rules_hold hs hcover hdis data hk1 (strips k hk) (strips (k + 1) hk1)
      have hact_ne1 : st.active.length ≠ 1 := by
        intro h1
        have hlen1 : (strips k hk).tiles.length = 1 := by simpa [hact] using h1
        have hmlen1 : ((strips k hk).tiles.map (fun i => decide (k + 1 < data.dieIdx i))).length = 1 := by
          simp [hlen1]
        have ht0 := hrules.len1_true hmlen1
        obtain ⟨p, hp, hf0⟩ := hrules.has_false
        rw [hmlen1] at hp
        have hp0 : p = 0 := by omega
        subst hp0
        rw [ht0] at hf0
        contradiction
      obtain ⟨st', hmem_step, hlv', hact', htl', hwf', hhold'⟩ :=
        geom_step hs hcover hdis data strips hn_bo hk1 st hlv hact htl heqs_wf heqs_hold
      exact ReachableLeaf.step st st' hval hact_ne1 hmem_step
        (ih (k + 1) hk1 (by omega) st' hlv' hact' htl' hwf' hhold')
  let S0 := strips 0 data.hm_pos
  have hS0_ge3 := strip0_len_ge3 hn2 hL hs hcover hdis data S0
  have hS0_odd := S0.len_odd
  let k0 := (S0.tiles.length + 1) / 2
  have hk0_ge2 : 2 ≤ k0 := by dsimp [k0]; omega
  have hS0_len_eq : S0.tiles.length = 2 * k0 - 1 := by dsimp [k0]; omega
  have hbp0_eq : bornPrefix data strips 0 = S0.tiles := by
    have h0 : bornPrefix data strips 0 = bornAt data strips 0 := by simp [bornPrefix]
    rw [h0]
    dsimp [bornAt]
    have hm0 : 0 < data.m := data.hm_pos
    rw [dif_pos hm0, List.filter_eq_self]
    intro w hw
    have hbi := ((S0.mem_iff w).mp hw).1
    simp; omega
  have hbo_idx_S0 : ∀ p < S0.tiles.length, (bornOrder data strips).idxOf S0.tiles[p]! = p := by
    intro p hp
    have hmem : S0.tiles[p]! ∈ bornPrefix data strips 0 := by
      rw [hbp0_eq, getElem!_pos S0.tiles p hp]; exact List.getElem_mem hp
    rw [idxOf_bornPrefix data strips data.hm_pos hmem, hbp0_eq, getElem!_pos S0.tiles p hp]
    exact idxOf_getElem_of_nodup S0.nodup p hp
  have hk0_le_max : k0 ≤ (10 + 1) / 2 := by
    have hbp0_len : S0.tiles.length ≤ (bornOrder data strips).length := by
      obtain ⟨tail, htail⟩ := bornPrefix_prefix data strips (by omega : 0 ≤ data.m - 1)
      change _ ≤ (bornPrefix data strips (data.m - 1)).length
      rw [htail, List.length_append, hbp0_eq]; omega
    omega
  let uIds : List Nat := (List.range k0).map (fun q => 2 * q)
  let initTiles : List Tile := (List.range (2 * k0 - 1)).map fun idx =>
    { isUp := idx % 2 == 0, birth := 0, die := 0 }
  let st0 : State := { level := 0, active := List.range (2 * k0 - 1), tiles := initTiles, eqs := [(uIds, [.total])] }
  have hst0_mem : st0 ∈ initStates 10 := by
    dsimp [initStates]
    rw [List.mem_map]
    refine ⟨k0 - 2, List.mem_range.mpr (by omega), ?_⟩
    have hk0_eq : k0 - 2 + 2 = k0 := by omega
    simp [st0, uIds, initTiles, hk0_eq]
  have hst0_act : st0.active = S0.tiles.map (bornOrder data strips).idxOf := by
    dsimp [st0]
    refine List.ext_getElem (by simp [hS0_len_eq]) fun p h1 h2 => ?_
    have hp : p < S0.tiles.length := by simpa [hS0_len_eq] using h1
    rw [List.getElem_range, List.getElem_map, ← getElem!_pos S0.tiles p hp, hbo_idx_S0 p hp]
  have hst0_tiles : st0.tiles = stateTiles data strips 0 := by
    dsimp [st0, initTiles, stateTiles]
    rw [hbp0_eq]
    refine List.ext_getElem (by simp [hS0_len_eq]) fun p h1 h2 => ?_
    have hp : p < S0.tiles.length := by simpa [hS0_len_eq] using h1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, ← getElem!_pos S0.tiles p hp]
    have hpat := S0.isUp_pat p hp
    have hmem : S0.tiles[p]! ∈ S0.tiles := by rw [getElem!_pos S0.tiles p hp]; exact List.getElem_mem hp
    have hpat' : (p % 2 == 0) = isUp S0.tiles[p]! := by
      rw [hpat]; by_cases h : p % 2 = 0 <;> simp [h]
    have hbi : data.birthIdx S0.tiles[p]! = 0 := by
      have := ((S0.mem_iff _).mp hmem).1; omega
    have hdie : ¬ (data.dieIdx S0.tiles[p]! ≤ 0) := by
      have := (data.idx_lt S0.tiles[p]!).1; omega
    simp only [Tile.mk.injEq]
    refine ⟨hpat', hbi.symm, ?_⟩
    rw [if_neg hdie]
  have hst0_wf : ∀ eq ∈ st0.eqs, (∀ id ∈ eq.1, id < st0.tiles.length) ∧
      (∀ sd ∈ eq.2, match sd with | .total => True | .tile id => id < st0.tiles.length) := by
    intro eq heq
    have heq' : eq = (uIds, [.total]) := by simpa [st0] using heq
    subst heq'
    refine ⟨?_, by simp⟩
    intro id hid
    dsimp [uIds] at hid
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hid
    rw [List.mem_range] at hq
    have hlen_st : st0.tiles.length = 2 * k0 - 1 := by simp [st0, initTiles]
    omega
  have hst0_hold : ∀ eq ∈ st0.eqs, evalEq data.m data.dy (finalTilesOf data strips) eq = 0 := by
    intro eq heq
    have heq' : eq = (uIds, [.total]) := by simpa [st0] using heq
    subst heq'
    simp only [evalEq, uIds]
    rw [List.map_singleton, List.sum_singleton]
    change (List.map (fun id => tileSide data.dy (finalTilesOf data strips)[id]!)
        (List.map (fun q => 2 * q) (List.range k0))).sum - ∑ k ∈ Finset.range data.m, data.dy k = 0
    rw [data.sum_dy_total, List.map_map, list_sum_range_map]
    simp only [Function.comp_apply]
    have hlhs : ∑ q ∈ Finset.range k0, tileSide data.dy (finalTilesOf data strips)[2 * q]! =
        ∑ q ∈ Finset.range k0, s S0.tiles[2 * q]! := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      have h2q_lt : 2 * q < S0.tiles.length := by omega
      conv_lhs => rw [← hbo_idx_S0 (2 * q) h2q_lt]
      exact tileSide_finalTiles data strips (by
        have hmem0 : S0.tiles[2 * q]! ∈ S0.tiles :=
          (getElem!_pos S0.tiles (2 * q) h2q_lt) ▸ List.getElem_mem h2q_lt
        have hbp0 := mem_bornPrefix_of_strip data strips data.hm_pos hmem0
        obtain ⟨tail_m, htail_m⟩ := bornPrefix_prefix data strips (by omega : 0 ≤ data.m - 1)
        change _ ∈ bornPrefix data strips (data.m - 1)
        rw [htail_m]; exact List.mem_append_left _ hbp0)
    rw [hlhs, sum_even_range_eq k0 (by omega) (fun p => s S0.tiles[p]!), ← hS0_len_eq]
    have htel0 : L = ∑ p ∈ Finset.range S0.tiles.length,
        (rightX isUp a b s S0.tiles[p]! 0 - leftX isUp a b s S0.tiles[p]! 0) := by
      rw [← Nat.Ico_zero_eq_range]
      have hlen_pos : 0 < S0.tiles.length := by omega
      rw [sum_diff_telescope 0 S0.tiles.length hlen_pos
        (fun p => leftX isUp a b s S0.tiles[p]! 0)
        (fun p => rightX isUp a b s S0.tiles[p]! 0)
        (fun p _ hp2 => S0.adj_eq 0 p (by omega))]
      have hrt := S0.right_top 0
      rw [getLast!_eq_getElem! S0.tiles S0.ne_nil] at hrt
      rw [S0.left_zero 0, hrt]
      ring
    have hwidth0 : ∀ p ∈ Finset.range S0.tiles.length,
        rightX isUp a b s S0.tiles[p]! 0 - leftX isUp a b s S0.tiles[p]! 0 =
          if p % 2 = 0 then s S0.tiles[p]! else 0 := by
      intro p hp
      rw [Finset.mem_range] at hp
      have hmem0 : S0.tiles[p]! ∈ S0.tiles := (getElem!_pos S0.tiles p hp) ▸ List.getElem_mem hp
      have hbi : data.birthIdx S0.tiles[p]! = 0 := by
        have := ((S0.mem_iff _).mp hmem0).1; omega
      have hmin0 : minY isUp b s S0.tiles[p]! = 0 := by
        rw [← data.ys_birth, hbi, data.ys_zero]
      have hw := width_sub_eq isUp a b s S0.tiles[p]! 0
      have hpat := S0.isUp_pat p hp
      by_cases hev : p % 2 = 0
      · have hup : isUp S0.tiles[p]! = true := by rw [hpat]; simp [hev]
        dsimp [minY, maxY] at hmin0 hw
        rw [hup] at hmin0 hw
        simp only [↓reduceIte] at hmin0
        simp only [hev, ↓reduceIte] at hw ⊢
        linarith
      · have hdn : isUp S0.tiles[p]! = false := by rw [hpat]; simp [hev]
        dsimp [minY, maxY] at hmin0 hw
        rw [hdn] at hmin0 hw
        simp only [Bool.false_eq_true, ↓reduceIte] at hmin0
        simp only [hev, Bool.false_eq_true, ↓reduceIte] at hw ⊢
        linarith
    have hsum_eq_L : (∑ p ∈ Finset.range S0.tiles.length, if p % 2 = 0 then s S0.tiles[p]! else 0) = L := by
      rw [← Finset.sum_congr rfl hwidth0, ← htel0]
    rw [hsum_eq_L, sub_self]
  exact ⟨st0, hst0_mem, hreach_down (data.m - 1) 0 data.hm_pos (by omega) st0 rfl hst0_act hst0_tiles hst0_wf hst0_hold⟩

lemma dissection_contradiction {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n ≤ 10)
    (hperf : OMA.S_oeis_a290653.HasPerfectDissection n) : False := by
  have : Inhabited (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases hperf with ⟨L, S, side, T, hS, hT, hcov, hdis, hperf_tr⟩
  have hL : 0 < L := hS.1
  obtain ⟨isUp, a, b, s, hs, hinj, hbox_cov, hbox_dis⟩ :=
    normalized_boxes hS hT hcov hdis hperf_tr
  let data := buildStripGeomData hL hs hbox_cov
  let strips := fun k (hk : k < data.m) => buildStripInfo hL hs hbox_cov hbox_dis data k hk
  obtain ⟨st0, hst0_mem, hreach⟩ :=
    boxes_to_ReachableLeaf hn2 hn10 hL hs hbox_cov hbox_dis
  obtain ⟨node, _, hc⟩ := StripCert.checkNodes_mem StripCert.cert10_ok hst0_mem
  have hdy : ∀ k < data.m, 0 < data.dy k := fun k hk => data.dy_pos k hk
  have ht : ∀ t ∈ finalTilesOf data strips, t.birth ≤ t.die ∧ t.die ≤ data.m := by
    intro t ht
    dsimp [finalTilesOf] at ht
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
    have hlt := data.idx_lt w
    exact ⟨hlt.1.le, hlt.2⟩
  have hinj_ft : ∀ i j, i < (finalTilesOf data strips).length → j < (finalTilesOf data strips).length →
      i ≠ j → (finalTilesOf data strips)[i]!.isUp = (finalTilesOf data strips)[j]!.isUp →
      StripCert.tileSide data.dy (finalTilesOf data strips)[i]! ≠
        StripCert.tileSide data.dy (finalTilesOf data strips)[j]! := by
    intro i j hi hj hij hup
    have hi' : i < (bornOrder data strips).length := by simpa [finalTilesOf] using hi
    have hj' : j < (bornOrder data strips).length := by simpa [finalTilesOf] using hj
    rw [getElem!_pos (finalTilesOf data strips) i hi, getElem!_pos (finalTilesOf data strips) j hj]
    simp only [finalTilesOf, List.getElem_map]
    change StripCert.tileSide data.dy { isUp := isUp (bornOrder data strips)[i], birth := data.birthIdx (bornOrder data strips)[i], die := data.dieIdx (bornOrder data strips)[i] } ≠
      StripCert.tileSide data.dy { isUp := isUp (bornOrder data strips)[j], birth := data.birthIdx (bornOrder data strips)[j], die := data.dieIdx (bornOrder data strips)[j] }
    rw [show StripCert.tileSide data.dy { isUp := isUp (bornOrder data strips)[i], birth := data.birthIdx (bornOrder data strips)[i], die := data.dieIdx (bornOrder data strips)[i] } =
        s (bornOrder data strips)[i] from data.tile_sum_dy _,
      show StripCert.tileSide data.dy { isUp := isUp (bornOrder data strips)[j], birth := data.birthIdx (bornOrder data strips)[j], die := data.dieIdx (bornOrder data strips)[j] } =
        s (bornOrder data strips)[j] from data.tile_sum_dy _]
    have hne_w : (bornOrder data strips)[i] ≠ (bornOrder data strips)[j] :=
      ((nodup_bornPrefix data strips (data.m - 1)).getElem_inj_iff.not).mpr hij
    have hup_w : isUp (bornOrder data strips)[i] = isUp (bornOrder data strips)[j] := by
      rw [getElem!_pos _ i hi, getElem!_pos _ j hj] at hup
      simpa [finalTilesOf] using hup
    exact hinj _ _ hne_w hup_w
  exact StripCert.checkNode_sound 10 data.m data.dy (finalTilesOf data strips) hdy ht hinj_ft
    node st0 hreach hc

end StepToReachable

end GeomToStrip

theorem OMA.solution : OMA.R_oeis_a290653_R3.H1 := by
  intro n hn2 hn10 hperf
  exact GeomToStrip.dissection_contradiction hn2 hn10 hperf
