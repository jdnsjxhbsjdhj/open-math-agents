import Mathlib

/-!
# Handlesliding a two-component, linking number 1 framed link

Source: https://mathoverflow.net/questions/321854

Let `L = K₁ ∪ K₂ ⊂ S³` be a two-component framed link with `lk(K₁, K₂) = 1`, and let `L̂`
denote the set of all framed links obtained from `L` by performing an arbitrary finite
sequence of Kirby handleslides. We formalize the question of whether there exists a knot
contained in some link in `L̂` with Arf invariant `1`.

By Alexander's theorem, every classical oriented link in `S³` is the closure of a braid.
We represent an oriented two-component framed link by a closed braid `word` on `n` strands
whose induced permutation has exactly two cycles `K₁` (`false`) and `K₂` (`true`), together
with integer framings `(framing1, framing2)`. A Kirby handleslide of `K₁` over `K₂` forms
the parallel pushoff `K₂'` of `K₂` along its framing `framing2` (by 2-cabling `K₂` and
inserting `framing2 - writhe(K₂)` full twists between `K₂` and `K₂'`), attaches a local
oriented band connecting adjacent strands of `K₁` and `K₂'`, and updates the framing of the
slid component to `framing1 + framing2 + 2 * lk(K₁, K₂)`. The Arf invariant of a knot braid
is defined via Levine's determinant theorem from the reduced Burau representation at `t = -1`:
`|Δ_K(-1)| ≡ ±3 (mod 8) ↔ Arf(K) = 1`.
-/

namespace OMA.S_mo_321854

/-- A braid word is a list of Artin generators `(i, pos)`, representing `σ_i` when `pos = true`
and `σ_i⁻¹` when `pos = false` (acting on strands `i` and `i + 1`). -/
abbrev BraidWord := List (ℕ × Bool)

/-- A braid word is valid on `n` strands if every generator index `i` satisfies `i + 1 < n`. -/
def IsValidBraid (n : ℕ) (w : BraidWord) : Prop :=
  ∀ g ∈ w, g.1 + 1 < n

/-- The transposition on `Fin n` induced by a single generator `(i, pos)`. -/
def braidStepPerm (n : ℕ) (g : ℕ × Bool) : Equiv.Perm (Fin n) :=
  if h : g.1 + 1 < n then
    Equiv.swap ⟨g.1, Nat.lt_of_succ_lt h⟩ ⟨g.1 + 1, h⟩
  else
    1

/-- The strand permutation of a braid word on `n` strands. -/
def braidPerm (n : ℕ) : BraidWord → Equiv.Perm (Fin n)
  | [] => 1
  | g :: rest => braidStepPerm n g * braidPerm n rest

/-- Two strands belong to the same link component if one reaches the other under iterates of
the braid permutation. -/
def SameComponent (n : ℕ) (w : BraidWord) (i j : Fin n) : Prop :=
  ∃ k : ℕ, (braidPerm n w ^ k) i = j

/-- A braid closure on `n` strands is a knot if `n ≥ 1` and all strands lie in a single cycle. -/
def IsKnot (n : ℕ) (w : BraidWord) : Prop :=
  0 < n ∧ ∀ i j : Fin n, SameComponent n w i j

/-- A two-component oriented framed link in `S³`, represented as a closed braid on `n` strands
whose permutation has exactly two cycles `K₁` (`false`) and `K₂` (`true`), with integer
framings `framing1` and `framing2`. -/
structure FramedTwoCompLink where
  n : ℕ
  word : BraidWord
  valid : IsValidBraid n word
  comp : Fin n → Bool
  comp_pres : ∀ i : Fin n, comp (braidPerm n word i) = comp i
  comp_false_ne : ∃ i : Fin n, comp i = false
  comp_true_ne : ∃ i : Fin n, comp i = true
  comp_trans : ∀ i j : Fin n, comp i = comp j → SameComponent n word i j
  framing1 : ℤ
  framing2 : ℤ

/-- Twice the linking number of a two-component braid word, computed as the signed sum of
mixed crossings between `K₁` (`false`) and `K₂` (`true`). -/
def twiceLinkingAux : List Bool → BraidWord → ℤ
  | _, [] => 0
  | c, (i, pos) :: rest =>
    let a := c.getD i false
    let b := c.getD (i + 1) false
    let c' := (c.set i b).set (i + 1) a
    let contrib : ℤ := if a != b then (if pos then 1 else -1) else 0
    contrib + twiceLinkingAux c' rest

/-- The linking number `lk(K₁, K₂)` of a two-component framed link. -/
def linkingNumber (L : FramedTwoCompLink) : ℤ :=
  twiceLinkingAux (List.ofFn L.comp) L.word / 2

/-- The blackboard writhe of a chosen component (`target = false` for `K₁`, `true` for `K₂`). -/
def compWritheAux (target : Bool) : List Bool → BraidWord → ℤ
  | _, [] => 0
  | c, (i, pos) :: rest =>
    let a := c.getD i false
    let b := c.getD (i + 1) false
    let c' := (c.set i b).set (i + 1) a
    let contrib : ℤ := if a == target && b == target then (if pos then 1 else -1) else 0
    contrib + compWritheAux target c' rest

/-- Starting slot index of strand `i` after 2-cabling every `K₂` (`true`) strand. -/
def cableSlot (c : List Bool) (i : ℕ) : ℕ :=
  ((c.take i).map (fun b => if b then 2 else 1)).sum

/-- 2-cable of component `K₂` (`true`) into parallel strands `(K₂, K₂')` with blackboard
framing. -/
def cableK2 : List Bool → BraidWord → BraidWord
  | _, [] => []
  | c, (i, pos) :: rest =>
    let s := cableSlot c i
    let a := c.getD i false
    let b := c.getD (i + 1) false
    let c' := (c.set i b).set (i + 1) a
    let seg : BraidWord :=
      match a, b with
      | false, false => [(s, pos)]
      | false, true => [(s, pos), (s + 1, pos)]
      | true, false => [(s + 1, pos), (s, pos)]
      | true, true => [(s + 1, pos), (s + 2, pos), (s, pos), (s + 1, pos)]
    seg ++ cableK2 c' rest

/-- Strand labels after 2-cabling `K₂`: `0` for `K₁`, `1` for `K₂`, and `2` for the parallel
pushoff `K₂'`. When `side = true`, `K₂'` lies to the right of `K₂`; when `side = false`, to
the left. -/
def cableLabels (c : List Bool) (side : Bool) : List (Fin 3) :=
  c.flatMap (fun b => if b then (if side then [1, 2] else [2, 1]) else [0])

/-- `|d|` full twists (i.e. `2 * |d|` crossings of the sign of `d`) between strands `idx` and
`idx + 1`, adjusting the framing of the pushoff `K₂'`. -/
def framingTwists (idx : ℕ) (d : ℤ) : BraidWord :=
  List.replicate (2 * d.natAbs) (idx, decide (0 ≤ d))

/-- Count of `false` entries in a Boolean list. -/
def countFalse (l : List Bool) : ℕ :=
  l.count false

/-- Delete all strands marked `true` in `drop` from a braid word, reindexing the kept strands
in order. -/
def deleteCompAux : List Bool → BraidWord → BraidWord
  | _, [] => []
  | drop, (i, pos) :: rest =>
    let a := drop.getD i false
    let b := drop.getD (i + 1) false
    let drop' := (drop.set i b).set (i + 1) a
    if !a && !b then
      (countFalse (drop.take i), pos) :: deleteCompAux drop' rest
    else
      deleteCompAux drop' rest

/-- A single Kirby handleslide step on a two-component framed link: slide `K₁` over `K₂` along
its `framing2`-pushoff `K₂'` and a local oriented band connecting adjacent `K₁` and `K₂'`
strands, or swap the ordering of the two components (allowing slides of `K₂` over `K₁`). -/
inductive HandleslideStep : FramedTwoCompLink → FramedTwoCompLink → Prop
  | slide_first_over_second
      (L L' : FramedTwoCompLink)
      (side : Bool)
      (twistIdx bandIdx : ℕ)
      (bandPos : Bool)
      (h_twist :
        let L3 := cableLabels (List.ofFn L.comp) side
        twistIdx + 1 < L3.length ∧
        ((L3.getD twistIdx 0 = 1 ∧ L3.getD (twistIdx + 1) 0 = 2) ∨
         (L3.getD twistIdx 0 = 2 ∧ L3.getD (twistIdx + 1) 0 = 1)))
      (h_band :
        let L3 := cableLabels (List.ofFn L.comp) side
        bandIdx + 1 < L3.length ∧
        ((L3.getD bandIdx 0 = 0 ∧ L3.getD (bandIdx + 1) 0 = 2) ∨
         (L3.getD bandIdx 0 = 2 ∧ L3.getD (bandIdx + 1) 0 = 0)))
      (h_n : L'.n = (cableLabels (List.ofFn L.comp) side).length)
      (h_word :
        L'.word =
          cableK2 (List.ofFn L.comp) L.word ++
          framingTwists twistIdx
            (L.framing2 - compWritheAux true (List.ofFn L.comp) L.word) ++
          [(bandIdx, bandPos)])
      (h_comp :
        ∀ k : Fin L'.n,
          L'.comp k = ((cableLabels (List.ofFn L.comp) side).getD k.1 0 == 1))
      (h_f1 : L'.framing1 = L.framing1 + L.framing2 + 2 * linkingNumber L)
      (h_f2 : L'.framing2 = L.framing2) :
      HandleslideStep L L'
  | swap_components
      (L L' : FramedTwoCompLink)
      (h_n : L'.n = L.n)
      (h_word : L'.word = L.word)
      (h_comp : ∀ (k : Fin L.n) (k' : Fin L'.n), k.1 = k'.1 → L'.comp k' = !(L.comp k))
      (h_f1 : L'.framing1 = L.framing2)
      (h_f2 : L'.framing2 = L.framing1) :
      HandleslideStep L L'

/-- `L̂`: the set of framed two-component links reachable from `L` by an arbitrary finite
sequence of handleslides. -/
def HandleslideReachable (L L' : FramedTwoCompLink) : Prop :=
  Relation.ReflTransGen HandleslideStep L L'

/-- A knot braid `(m, w)` is contained in a two-component link `L` if it is obtained by
retaining either component `K₁` (`dropTarget = true`) or component `K₂` (`dropTarget = false`)
and deleting the other component. -/
def ContainsKnot (L : FramedTwoCompLink) (m : ℕ) (w : BraidWord) : Prop :=
  ∃ dropTarget : Bool,
    let drop := (List.ofFn L.comp).map (fun b => b == dropTarget)
    m = countFalse drop ∧ w = deleteCompAux drop L.word

/-- Unreduced Burau representation matrix at `t = -1` for a single generator `(i, pos)`. -/
def burauGen (n : ℕ) (g : ℕ × Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r c =>
    if g.1 + 1 < n then
      if r.1 = g.1 ∧ c.1 = g.1 then (if g.2 then 2 else 0)
      else if r.1 = g.1 ∧ c.1 = g.1 + 1 then (if g.2 then -1 else 1)
      else if r.1 = g.1 + 1 ∧ c.1 = g.1 then (if g.2 then 1 else -1)
      else if r.1 = g.1 + 1 ∧ c.1 = g.1 + 1 then (if g.2 then 0 else 2)
      else if r = c then 1
      else 0
    else if r = c then 1
    else 0

/-- Unreduced Burau representation matrix at `t = -1` of a braid word on `n` strands. -/
def burauMat (n : ℕ) : BraidWord → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | g :: rest => burauGen n g * burauMat n rest

/-- Determinant `det(I_{n-1} - R_{-1}(w))` of the reduced Burau representation at `t = -1`. -/
def redBurauDet (n : ℕ) (w : BraidWord) : ℤ :=
  let M := burauMat n w
  Matrix.det (Matrix.of fun r c : Fin (n - 1) =>
    let hr : r.1 < n := Nat.lt_of_lt_of_le r.isLt (Nat.sub_le n 1)
    let hc : c.1 < n := Nat.lt_of_lt_of_le c.isLt (Nat.sub_le n 1)
    let hn : n - 1 < n :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le r.1) hr) Nat.one_pos
    (if r = c then (1 : ℤ) else 0) - (M ⟨r.1, hr⟩ ⟨c.1, hc⟩ - M ⟨n - 1, hn⟩ ⟨c.1, hc⟩))

/-- Signed knot determinant `±Δ_K(-1)` computed from the reduced Burau representation at
`t = -1`, stabilizing once by `σ_{n-1}` when `n` is even so that `1 + t + ⋯ + t^{n-1} = 1`
at `t = -1`. -/
def knotDet (n : ℕ) (w : BraidWord) : ℤ :=
  if n % 2 = 1 then
    redBurauDet n w
  else
    redBurauDet (n + 1) (w ++ [(n - 1, true)])

/-- The Arf invariant of a knot braid in `ZMod 2`, via Levine's theorem:
`Arf(K) = 1 ↔ |Δ_K(-1)| ≡ ±3 (mod 8)`. -/
def arfInvariant (n : ℕ) (w : BraidWord) : ZMod 2 :=
  let d := (knotDet n w).natAbs % 8
  if d = 3 ∨ d = 5 then 1 else 0

/-- For every two-component framed link `L = K₁ ∪ K₂ ⊂ S³` with `lk(K₁, K₂) = 1`, there
exists a link `L' ∈ L̂` obtained by handlesliding `L` and a knot contained in `L'` with
Arf invariant `1`. -/
theorem main :
    ∀ L : FramedTwoCompLink, linkingNumber L = 1 →
      ∃ (L' : FramedTwoCompLink) (m : ℕ) (w : BraidWord),
        HandleslideReachable L L' ∧
        ContainsKnot L' m w ∧
        IsValidBraid m w ∧
        IsKnot m w ∧
        arfInvariant m w = 1 := by
  sorry

end OMA.S_mo_321854
