import OMAStatements.S_oeis_a284026

-- Reduction oeis-a284026.R3
-- Credit: @V16-git
-- uses note #2744789

/-!
# Rule 782 from two tests on four cells

At even times from 58 onwards, forbid simultaneous light at (21,5) and
(20,6), and require at most one light among (20,6), (19,7), (18,6).
These are precisely the conditions for the two lit sites (20,5) and (19,6)
to stay lit while (20,4) and (19,5) are dark. See tipCriterion.
In particular the four observed sites need not be stationary or periodic.

A 135-site induction propagates the clock and makes the local calculation
applicable at every step. The additional exclusion near (13,5) follows from
a shared neighbor. A direct translation argument on a sloping half-plane
gives the high bits of the axis. Splitting off the last two bits then yields
the recurrence and the generating series. The two tests themselves remain open.

Conjecture by Chai Wah Wu, formalized by @clementtrecourt. The reflection and
checkerboard arguments build on @qu1r0ra (PR 39638) and @thehalvo (PR 136697)
via R1. The work of @ipt01titus on the diagonal tests in notes 2741685,
2743039 and 2744789 motivated the boundary of this pattern. The lemma
diagonal27 explains how the three allowed words in note 2744789 give a
stricter sufficient test. See https://lefttosolve.com/p/oeis-a284026.
-/

namespace OMA.R_oeis_a284026_R3
open OMA.S_oeis_a284026 (cell a)

/-- One adjacent pair on the 26th diagonal cannot fire together. -/
def H1 : Prop := ∀ t : ℕ, 58 ≤ t → t % 2 = 0 →
  cell 782 t 21 5 = false ∨ cell 782 t 20 6 = false

/-- Of these three neighbors of (19,6) at most one can fire. -/
def H2 : Prop := ∀ t : ℕ, 58 ≤ t → t % 2 = 0 →
  (cell 782 t 20 6).toNat + (cell 782 t 19 7).toNat + (cell 782 t 18 6).toNat ≤ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/reductions/oeis-a284026.R1.lean (via LTS Wiki)
lemma evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
        (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

private lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [evolve, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  let F (c e w n s : Bool) := (782 : ℕ).testBit (c.toNat +
    2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have st (u : ℕ) (a b : ℤ) : cell 782 (u+1) a b = F (cell 782 u a b)
      (cell 782 u (a+1) b) (cell 782 u (a-1) b)
      (cell 782 u a (b+1)) (cell 782 u a (b-1)) := rfl
  have idem (c e w n s) : F (F c e w n s) e w n s = F c e w n s := by
    unfold F
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have iso (c) : F c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [st, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), iso]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [st (t + 1), he, hw, hn, hs, st t i j, idem]

/-- With the two lower bits off, our tests characterize exactly the survival
of the two lit cells at the end of the pattern. -/
lemma tipCriterion (t : ℕ) (a : cell 782 t 20 5 = true) (b : cell 782 t 19 6 = true)
    (c : cell 782 t 20 4 = false) (d : cell 782 t 19 5 = false) :
    (cell 782 (t+1) 20 5 = true ∧ cell 782 (t+1) 19 6 = true) ↔
      (cell 782 t 21 5 = false ∨ cell 782 t 20 6 = false) ∧
      (cell 782 t 20 6).toNat + (cell 782 t 19 7).toNat + (cell 782 t 18 6).toNat ≤ 1 := by
  rw [evolve t 20 5, evolve t 19 6]
  simp only [Int.reduceAdd, Int.reduceSub]
  rw [a,b,c,d]
  cases cell 782 t 21 5 <;> cases cell 782 t 20 6 <;> cases cell 782 t 19 7 <;>
    cases cell 782 t 18 6 <;> decide +kernel

/-- A stricter test on just three sites, following the WNL observation
of @ipt01titus in note 2744789. These two bits being dark ensures both
tests regardless of (21,5) and (18,6). -/
lemma diagonal27 (t : ℕ) (a : cell 782 t 20 5 = true) (b : cell 782 t 19 6 = true)
    (h : cell 782 t 21 6 = false ∨ cell 782 t 20 7 = false)
    (g : cell 782 t 20 7 ≠ cell 782 t 19 8) :
    cell 782 (t+1) 20 6 = false ∧ cell 782 (t+1) 19 7 = false := by
  rw [evolve t 20 6, evolve t 19 7]
  simp only [Int.reduceAdd, Int.reduceSub]
  rw [a,b]
  constructor
  · rcases h with h|h
    · rw [h]
      cases cell 782 t 20 6 <;> cases cell 782 t 20 7 <;> decide +kernel
    · rw [h]
      cases cell 782 t 20 6 <;> cases cell 782 t 21 6 <;> decide +kernel
  · cases r : cell 782 t 20 7 <;> cases s : cell 782 t 19 8 <;>
      simp only [r,s, ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true] at g
    all_goals first | contradiction | cases cell 782 t 19 7 <;> cases cell 782 t 18 7 <;> decide +kernel

private lemma updateResult (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat+w.toNat+n.toNat+s.toNat)) =
      ((c ^^ (c && (e || w || (n || s)))) ||
       ((e ^^ w) ^^ ((e ^^ w) && (n || s))) ||
       ((n ^^ s) ^^ ((n ^^ s) && (e || w))) ||
       (e && w && n && s)) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

/- Kernel calculation for the starting facts. In the shrinking cone
t+|i|+|j|≤96 one can index (i,j) by 9600+i+96*j, since at time zero
the origin has no alias at distance at most 96. The first 33 left-axis
words are stored in slots of 33 bits, low bit at the origin. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma initial :
    (∀ x y : ℕ, x ≤ 20 → y ≤ 12 → y ≤ x →
      (134571322535538502443967828375968756925374864746594994340644672885525365356102078216014664499920897 : ℕ).testBit (16*x+y) = true →
      cell 782 58 x y = (89713541438491374109679941619829152792545441422411553044195816572721034401096646059270891689410561 : ℕ).testBit (16*x+y)) ∧
    (cell 782 58 14 5 = false ∨ cell 782 58 13 6 = false) ∧
    (∀ t : ℕ, 22 ≤ t → t < 58 → cell 782 t 0 0 = true ∧
      cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2) ∧ cell 782 t 2 0 = false) ∧
    (∀ x y : ℕ, 22+y ≤ x+15 → x+y ≤ 22 →
      cell 782 30 (x+8) y = cell 782 22 x y) ∧
    (∀ t : ℕ, 22 ≤ t → t < 30 →
      cell 782 t ((t : ℤ)-14) 0 = false ∧ cell 782 t ((t : ℤ)-15) 0 = false) ∧
    (∀ x : ℕ, 2 ≤ x → x ≤ 8 → cell 782 22 x 0 = false) ∧
    (∀ n k : ℕ, n < 33 → k ≤ n → cell 782 n ((k : ℤ)-n) 0 =
      (5259220151033485504403242256397805446456028077241693554947450344766570682219641301739462728787836367447354783912463230816156059905403580879440441392592970172645149108608813637660329880500228691060112501511360387816616418949808457604602622742745803643028256056598549889526017411061249884282431212814662121109881124377453765066753 : ℕ).testBit (33*n+(n-k))) := by
  let addrGrid (i j : ℤ) := (9600+i+96*j).toNat
  let nextGrid (c : ℕ) : ℕ :=
    let e := c >>> 1
    let w := c <<< 1
    let n := c >>> 96
    let s := c <<< 96
    let h := e ||| w
    let v := n ||| s
    (c ^^^ (c &&& (h ||| v))) |||
    ((e ^^^ w) ^^^ ((e ^^^ w) &&& v)) |||
    ((n ^^^ s) ^^^ ((n ^^^ s) &&& h)) |||
    (e &&& w &&& n &&& s)
  let grid (u : ℕ) := Nat.rec (motive := fun _ => ℕ) (2^9600) (fun _ b => nextGrid b) u
  have grid_zero : grid 0 = 2^9600 := rfl
  have grid_step (u : ℕ) : grid (u+1) = nextGrid (grid u) := rfl
  have grid_proof (t : ℕ) (i j : ℤ)
      (h : t + i.natAbs + j.natAbs ≤ 96) :
      cell 782 t i j = (grid t).testBit (addrGrid i j) := by
    induction t generalizing i j with
    | zero =>
      rw [grid_zero]
      simp only [cell, Nat.testBit_two_pow, addrGrid]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      omega
    | succ t ih =>
      rw [evolve, updateResult, ih i j (by omega), ih (i+1) j (by omega),
        ih (i-1) j (by omega), ih i (j+1) (by omega), ih i (j-1) (by omega)]
      have dir : 96 ≤ addrGrid i j := by unfold addrGrid; omega
      have a : 1 + addrGrid i j = addrGrid (i+1) j := by unfold addrGrid; omega
      have b : addrGrid i j - 1 = addrGrid (i-1) j := by unfold addrGrid; omega
      have c : 96 + addrGrid i j = addrGrid i (j+1) := by unfold addrGrid; omega
      have d : addrGrid i j - 96 = addrGrid i (j-1) := by unfold addrGrid; omega
      rw [grid_step]
      simp only [nextGrid, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, a, b, c, d,
          decide_eq_true dir, decide_eq_true (show 1 ≤ addrGrid i j by omega), Bool.true_and]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have ht : ∀ x : Fin 21, ∀ y : Fin 13, y.val ≤ x.val →
        (134571322535538502443967828375968756925374864746594994340644672885525365356102078216014664499920897 : ℕ).testBit (16*x.val+y.val) = true →
        (grid 58).testBit (addrGrid x.val y.val) =
        (89713541438491374109679941619829152792545441422411553044195816572721034401096646059270891689410561 : ℕ).testBit (16*x.val+y.val) := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro x y hx hy hxy hm
    rw [grid_proof 58 _ _ (by omega)]
    exact ht ⟨x,by omega⟩ ⟨y,by omega⟩ hxy hm
  · rw [grid_proof 58 _ _ (by omega), grid_proof 58 _ _ (by omega)]
    unfold addrGrid grid nextGrid
    decide +kernel
  · have ht : ∀ t : Fin 58, 22 ≤ t.val →
        (grid t.val).testBit (addrGrid 0 0) = true ∧
        (grid t.val).testBit (addrGrid 1 0) = decide (t.val%4=1 ∨ t.val%4=2) ∧
        (grid t.val).testBit (addrGrid 2 0) = false := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro t hlo hhi
    rw [grid_proof t _ _ (by omega), grid_proof t _ _ (by omega), grid_proof t _ _ (by omega)]
    exact ht ⟨t,hhi⟩ hlo
  · have ht : ∀ x : Fin 23, ∀ y : Fin 8, 22+y.val ≤ x.val+15 → x.val+y.val ≤ 22 →
        (grid 30).testBit (addrGrid (x.val+8) y.val) =
        (grid 22).testBit (addrGrid x.val y.val) := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro x y h1 h2
    rw [grid_proof 30 _ _ (by omega), grid_proof 22 _ _ (by omega)]
    exact ht ⟨x,by omega⟩ ⟨y,by omega⟩ h1 h2
  · have ht : ∀ t : Fin 30, 22 ≤ t.val →
        (grid t.val).testBit (addrGrid ((t.val : ℤ)-14) 0) = false ∧
        (grid t.val).testBit (addrGrid ((t.val : ℤ)-15) 0) = false := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro t lo hi
    rw [grid_proof t _ _ (by omega), grid_proof t _ _ (by omega)]
    exact ht ⟨t,hi⟩ lo
  · have ht : ∀ x : Fin 9, 2 ≤ x.val → (grid 22).testBit (addrGrid x.val 0) = false := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro x lo hi
    rw [grid_proof 22 _ _ (by omega)]
    exact ht ⟨x,by omega⟩ lo
  · have ht : ∀ n k : Fin 33, k.val ≤ n.val →
        (grid n.val).testBit (addrGrid ((k.val : ℤ)-n.val) 0) =
        (5259220151033485504403242256397805446456028077241693554947450344766570682219641301739462728787836367447354783912463230816156059905403580879440441392592970172645149108608813637660329880500228691060112501511360387816616418949808457604602622742745803643028256056598549889526017411061249884282431212814662121109881124377453765066753 : ℕ).testBit (33*n.val+(n.val-k.val)) := by
      unfold addrGrid grid nextGrid
      decide +kernel
    intro n k hn hk
    rw [grid_proof n _ _ (by omega)]
    exact ht ⟨n,hn⟩ ⟨k,by omega⟩ hk

private lemma sideFacts (hw : H1) (he : H2) (t : ℕ) (ht : 58 ≤ t) :
    (cell 782 t 21 5 = false ∨ cell 782 t 20 6 = false) ∧
    (cell 782 t 20 6).toNat + (cell 782 t 19 7).toNat + (cell 782 t 18 6).toNat ≤ 1 := by
  by_cases ho : t%2 = 0
  · exact ⟨hw _ ht ho, he _ ht ho⟩
  have a : (t-1)%2 = 0 := by omega
  rw [show t = t-1+1 by omega, paired (t-1) 21 5 (by omega),
    paired (t-1) 20 6 (by omega), paired (t-1) 19 7 (by omega),
    paired (t-1) 18 6 (by omega)]
  exact ⟨hw _ (by omega) a, he _ (by omega) a⟩

/- Close a 135-site predicate with one additional exclusion. Only six
marked cells have varying bits. Unmarked neighbors may take either value.
The only further inputs to a local check are the two hypotheses, equality
of reflected neighbors at (12,12), and the exclusion next to (13,5). -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private lemma clock (hw : H1) (he : H2) (u : ℕ) (hu : 22 ≤ u) :
    cell 782 u 0 0 = true ∧ cell 782 u 1 0 = decide (u%4=1 ∨ u%4=2) ∧
    cell 782 u 2 0 = false := by
  by_cases hs : u < 58
  · exact initial.2.2.1 u hu hs
  let F (c e w n s : Bool) := (782 : ℕ).testBit (c.toNat +
    2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  let shield : ℕ :=
    134571322535538502443967828375968756925374864746594994340644672885525365356102078216014664499920897

  let color (p : ℕ) : ℕ :=
    match p with
    | 0 => 89713541438491374109679941619829149501586543593882562180368137773405685747610625373927631119974401
    | 1 => 89713541438491374109679941619829149501536326779999468734257451458020024435624619644205985639235585
    | 2 => 89713541438491374109679941619829152792545441422411553044195816572721034401096646059270891689410561
    | _ => 89713541438491374109679941619829152792595658236294646490306502888106695713082651788992537170149377

  let tag (x y : ℕ) : ℕ := 16*x+y
  let marked (x y : ℕ) : Bool :=
    decide (x ≤ 20 ∧ y ≤ 12 ∧ y ≤ x) && shield.testBit (tag x y)

  let bitAt (p x y : ℕ) : Bool := (color p).testBit (tag x y)

  let Patch (t : ℕ) : Prop :=
    ∀ x y : ℕ, marked x y = true → cell 782 t x y = bitAt (t%4) x y

  let Lock (t : ℕ) : Prop := cell 782 t 14 5 = false ∨ cell 782 t 13 6 = false

  let pick (p : ℕ) (i j : ℤ) (f : Bool → Bool) : Bool :=
    let x := max i.natAbs j.natAbs
    let y := min i.natAbs j.natAbs
    if marked x y then f (bitAt p x y) else f false && f true
  have picked {t : ℕ} (hp : Patch t) {i j : ℤ} {f : Bool → Bool}
      (h : pick (t%4) i j f = true) : f (cell 782 t i j) = true := by
    have symm : cell 782 t i j =
        cell 782 t (↑(max i.natAbs j.natAbs)) (↑(min i.natAbs j.natAbs)) := by
      rw [cell_natAbs t i j]
      rcases le_total i.natAbs j.natAbs with hle|hle
      · rw [max_eq_right hle, min_eq_left hle, cell_swap]
      · rw [max_eq_left hle, min_eq_right hle]
    rw [symm]
    unfold pick at h
    dsimp only at h
    split at h
    · rename_i he
      rwa [hp _ _ he]
    · rw [Bool.and_eq_true] at h
      cases cell 782 t (↑(max i.natAbs j.natAbs)) (↑(min i.natAbs j.natAbs)) with
      | false => exact h.1
      | true => exact h.2

  let extra (x y : ℕ) (e w n s : Bool) : Bool :=
    if x == 12 && y == 12 then (e == n) && (w == s)
    else if (x == 13 && y == 5) || (x == 20 && y == 5) then !(e && n)
    else if x == 19 && y == 6 then decide (e.toNat + n.toNat + w.toNat ≤ 1)
    else true

  let siteTest (p x y : ℕ) : Bool :=
    if marked x y then
      pick p (x+1 : ℤ) y fun e =>
      pick p (x-1 : ℤ) y fun w =>
      pick p x (y+1 : ℤ) fun n =>
      pick p x (y-1 : ℤ) fun s =>
        !(extra x y e w n s) ||
          (F (bitAt p x y) e w n s == bitAt ((p+1)%4) x y)
    else true

  have tableOK : ∀ p : Fin 4, ∀ x : Fin 21, ∀ y : Fin 13,
      siteTest p.val x.val y.val = true := by
    unfold siteTest pick marked bitAt extra F color shield tag
    decide +kernel
  have marked_bound {x y : ℕ} (h : marked x y = true) :
      x ≤ 20 ∧ y ≤ 12 ∧ y ≤ x := by
    unfold marked at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have start58 : Patch 58 ∧ Lock 58 := by
    refine ⟨?_,initial.2.1⟩
    intro x y h
    have hm := marked_bound h
    unfold marked at h
    rw [Bool.and_eq_true] at h
    exact initial.1 x y hm.1 hm.2.1 hm.2.2 h.2

  have holdsExtra {t : ℕ} (ht : 58 ≤ t)
      (hl : Lock t) (x y : ℕ) : extra x y (cell 782 t (x+1) y)
        (cell 782 t (x-1) y) (cell 782 t x (y+1)) (cell 782 t x (y-1)) = true := by
    obtain ⟨h1,h2⟩ := sideFacts hw he t ht
    unfold extra
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      change ((cell 782 t 13 12 == cell 782 t 12 13) &&
        (cell 782 t 11 12 == cell 782 t 12 11)) = true
      rw [cell_swap t 12 13, cell_swap t 12 11]
      simp
    split
    · rename_i h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · change (!(cell 782 t 14 5 && cell 782 t 13 6)) = true
        rcases hl with h|h <;> simp [h]
      · change (!(cell 782 t 21 5 && cell 782 t 20 6)) = true
        rcases h1 with h|h <;> simp [h]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact decide_eq_true h2
    rfl

  have nextLock (t : ℕ) (hp : Patch t) : Lock (t+1) := by
    have a : cell 782 t 13 5 = true := by
      refine (hp 13 5 (by unfold marked shield tag; decide +kernel)).trans ?_
      exact (show ∀ p : Fin 4, bitAt p.val 13 5 = true by unfold bitAt color tag; decide +kernel) ⟨t%4,by omega⟩
    have b : cell 782 t 12 6 = true := by
      refine (hp 12 6 (by unfold marked shield tag; decide +kernel)).trans ?_
      exact (show ∀ p : Fin 4, bitAt p.val 12 6 = true by unfold bitAt color tag; decide +kernel) ⟨t%4,by omega⟩
    have c : cell 782 t 14 4 = false := by
      refine (hp 14 4 (by unfold marked shield tag; decide +kernel)).trans ?_
      exact (show ∀ p : Fin 4, bitAt p.val 14 4 = false by unfold bitAt color tag; decide +kernel) ⟨t%4,by omega⟩
    cases d : cell 782 t 14 6
    · right
      rw [evolve]
      change F (cell 782 t 13 6) (cell 782 t 14 6) (cell 782 t 12 6)
        (cell 782 t 13 7) (cell 782 t 13 5) = false
      rw [d,b,a]
      unfold F
      cases cell 782 t 13 7 <;> cases cell 782 t 13 6 <;> decide +kernel
    · left
      rw [evolve]
      change F (cell 782 t 14 5) (cell 782 t 15 5) (cell 782 t 13 5)
        (cell 782 t 14 6) (cell 782 t 14 4) = false
      rw [a,d,c]
      unfold F
      cases cell 782 t 15 5 <;> cases cell 782 t 14 5 <;> decide +kernel

  have nextPatch {t : ℕ} (ht : 58 ≤ t)
      (hp : Patch t) (hl : Lock t) : Patch (t+1) := by
    intro x y h
    obtain ⟨hx,hy,_⟩ := marked_bound h
    have ok : siteTest (t%4) x y = true :=
      tableOK ⟨t%4,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩
    unfold siteTest at ok
    rw [if_pos h] at ok
    let T (e w n s : Bool) := !(extra x y e w n s) ||
      (F (bitAt (t%4) x y) e w n s == bitAt ((t%4+1)%4) x y)
    let N (e w n : Bool) := pick (t%4) x (y-1 : ℤ) (T e w n)
    let W (e w : Bool) := pick (t%4) x (y+1 : ℤ) (N e w)
    let E (e : Bool) := pick (t%4) (x-1 : ℤ) y (W e)
    let a := cell 782 t (x+1) y
    let b := cell 782 t (x-1) y
    let c := cell 782 t x (y+1)
    have valE := @picked t hp (x+1) y E ok
    have valW := @picked t hp (x-1) y (W a) valE
    have valN := @picked t hp x (y+1) (N a b) valW
    have val := @picked t hp x (y-1) (T a b c) valN
    dsimp only [T, a, b, c] at val
    rw [holdsExtra ht hl, Bool.not_true, Bool.false_or, beq_iff_eq] at val
    rw [evolve, hp _ _ h, show (t+1)%4=(t%4+1)%4 by omega]
    exact val

  have keep (t : ℕ) (ht : 58 ≤ t) : Patch t ∧ Lock t := by
    induction t, ht using Nat.le_induction with
    | base => exact start58
    | succ t ht ih => exact ⟨nextPatch ht ih.1 ih.2, nextLock t ih.1⟩
  have h0 := (keep u (by omega)).1
  have hv : ∀ r : Fin 4, bitAt r.val 0 0 = true ∧
      bitAt r.val 1 0 = decide (r.val=1 ∨ r.val=2) ∧ bitAt r.val 2 0 = false := by
    unfold bitAt color tag
    decide +kernel
  obtain ⟨a,b,c⟩ := hv ⟨u%4,by omega⟩
  exact ⟨(h0 0 0 (by unfold marked shield tag; decide +kernel)).trans a,
    (h0 1 0 (by unfold marked shield tag; decide +kernel)).trans b,
    (h0 2 0 (by unfold marked shield tag; decide +kernel)).trans c⟩

/- On the sloping half-plane compare translated orbits directly. This
avoids introducing a table for each phase of the moving band. -/
private lemma travel (t : ℕ) (ht : 22 ≤ t) (x y : ℤ)
    (h : (t : ℤ) + y.natAbs ≤ x+15) :
    cell 782 (t+8) (x+8) y = cell 782 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases ho : 22 < x.natAbs + y.natAbs
    · rw [cell_outside _ _ _ (by omega), cell_outside _ _ _ (by omega)]
    have h0 := initial.2.2.2.1 x.natAbs y.natAbs (by omega) (by omega)
    rw [cell_natAbs (22+8) (x+8) y, cell_natAbs 22 x y,
      show ((x+8).natAbs : ℤ) = (x.natAbs : ℤ)+8 by omega]
    exact h0
  | succ t ht ih =>
    rw [show t+1+8 = (t+8)+1 by omega, evolve (t+8), evolve t x y,
      show x+8+1=(x+1)+8 by omega, show x+8-1=(x-1)+8 by omega,
      ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega)]

private lemma rim (t : ℕ) (ht : 22 ≤ t) : cell 782 t ((t : ℤ)-14) 0 = false ∧
    cell 782 t ((t : ℤ)-15) 0 = false := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hb : t < 30
    · exact initial.2.2.2.2.1 t ht hb
    let u := t-8
    have hu : 22 ≤ u := by unfold u; omega
    obtain ⟨a,b⟩ := ih u (by unfold u; omega) hu
    have hu' : t = u+8 := by unfold u; omega
    rw [show (t : ℤ)-14 = ((u : ℤ)-14)+8 by omega,
      show (t : ℤ)-15 = ((u : ℤ)-15)+8 by omega, hu',
      travel u hu _ _ (by omega), travel u hu _ _ (by omega)]
    exact ⟨a,b⟩

private lemma gap (hw : H1) (he : H2) (t : ℕ) (ht : 22 ≤ t)
    (x : ℤ) (lo : 2 ≤ x) (hi : x+14 ≤ t) : cell 782 t x 0 = false := by
  induction t, ht using Nat.le_induction generalizing x with
  | base =>
    rw [show x = (x.toNat : ℤ) by omega]
    exact initial.2.2.2.2.2.1 x.toNat (by omega) (by omega)
  | succ t ht ih =>
    by_cases a : x = 2
    · subst x
      exact (clock hw he (t+1) (by omega)).2.2
    have b := rim (t+1) (by omega)
    by_cases j : x+14 = (t : ℤ)+1
    · rw [show x = (↑(t+1 : ℕ) : ℤ)-14 by omega]
      exact b.1
    by_cases k : x+14 = (t : ℤ)
    · rw [show x = (↑(t+1 : ℕ) : ℤ)-15 by omega]
      exact b.2
    rw [evolve, ih x lo (by omega), ih (x+1) (by omega) (by omega),
        ih (x-1) (by omega) (by omega), show (0:ℤ)-1 = -1 by omega,
        show (0:ℤ)+1 = 1 by omega, cell_neg_j t x 1]
    cases cell 782 t x 1 <;> decide +kernel

private lemma tail_shift (hw : H1) (he : H2) (t : ℕ) (ht : 22 ≤ t) (x : ℤ)
    (hx : 2 ≤ x) : cell 782 (t+8) (x+8) 0 = cell 782 t x 0 := by
  by_cases h : (t : ℤ) ≤ x+15
  · exact travel t ht _ _ (by omega)
  rw [gap hw he t ht x hx (by omega), gap hw he (t+8) (by omega) _ (by omega) (by omega)]

open PowerSeries Finset

/- Split off just the two least significant bits. -/
private lemma decompose (hw : H1) (he : H2) (t : ℕ) (ht : 22 ≤ t) :
    a t = (∑ k ∈ range (t-1),
      if cell 782 t ((k : ℤ)-t) 0 then (2 : ℤ)^(t-k) else 0) +
      (if t%4=1 ∨ t%4=2 then 2 else 0) + 1 := by
  unfold a
  rw [show t+1=t-1+1+1 by omega, sum_range_succ, sum_range_succ]
  have hc := clock hw he t ht
  rw [show ((↑(t-1 : ℕ) : ℤ)-t) = -(1:ℤ) by omega,
      show ((↑(t-1+1 : ℕ) : ℤ)-t) = 0 by omega,
      cell_neg_i t 1 0, hc.2.1, hc.1, show t-(t-1)=1 by omega,
      show t-(t-1+1)=0 by omega]
  simp

private lemma shiftEight (hw : H1) (he : H2) (t : ℕ) (ht : 22 ≤ t) :
    a (t+8) = 256 * a t - 255 * ((if t%4=1 ∨ t%4=2 then 2 else 0)+1) := by
  let val (n k : ℕ) : ℤ := if cell 782 n ((k : ℤ)-n) 0 then 2^(n-k) else 0
  have old : ∑ k ∈ range (t-1), val (t+8) k = 256 * ∑ k ∈ range (t-1), val t k := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    rw [mem_range] at hk
    unfold val
    rw [show (k : ℤ)-↑(t+8 : ℕ) = -(((t : ℤ)-k)+8) by omega,
      show (k : ℤ)-t = -((t : ℤ)-k) by omega, cell_neg_i, cell_neg_i,
      tail_shift hw he t ht _ (by omega), show t+8-k = 8+(t-k) by omega,
      pow_add]
    split <;> norm_num
  have zeros : ∑ k ∈ range 8, val (t+8) (t-1+k) = 0 := by
    refine sum_eq_zero ?_
    intro k hk
    rw [mem_range] at hk
    unfold val
    rw [show (↑(t-1+k : ℕ) : ℤ)-↑(t+8 : ℕ) = -(9-(k : ℤ)) by omega, cell_neg_i,
        gap hw he (t+8) (by omega) _ (by omega) (by omega)]
    rfl
  have shifted : ∑ k ∈ range (t+8-1), val (t+8) k = 256 * ∑ k ∈ range (t-1), val t k := by
    rw [show t+8-1=t-1+8 by omega, sum_range_add, zeros, add_zero, old]
  rw [decompose hw he (t+8) (by omega), decompose hw he t ht,
    show (t+8)%4=t%4 by omega]
  unfold val at shifted
  rw [shifted]
  ring

private lemma paired_balance (form : H1) (bound : H2) (k : ℕ) :
    a (k+32) + a (k+30) - 256 * (a (k+24) + a (k+22)) + 1020 = 0 := by
  have h₁ := shiftEight form bound (k+24) (by omega)
  have h₂ := shiftEight form bound (k+22) (by omega)
  change a (k+24+8) + a (k+22+8) - 256 * (a (k+24) + a (k+22)) + 1020 = 0
  rw [h₁,h₂]
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
private lemma initValues : ∀ n : ℕ, n < 33 → a n = match n with
    | 0 => 1
    | 1 => 3
    | 2 => 7
    | 3 => 13
    | 4 => 25
    | 5 => 59
    | 6 => 127
    | 7 => 215
    | 8 => 407
    | 9 => 957
    | 10 => 2029
    | 11 => 3429
    | 12 => 6437
    | 13 => 15245
    | 14 => 32665
    | 15 => 55067
    | 16 => 103967
    | 17 => 245271
    | 18 => 518935
    | 19 => 876821
    | 20 => 1646865
    | 21 => 3899667
    | 22 => 8355843
    | 23 => 14090241
    | 24 => 26607617
    | 25 => 62783491
    | 26 => 132841475
    | 27 => 224460801
    | 28 => 421593089
    | 29 => 998309891
    | 30 => 2139095043
    | 31 => 3607101441
    | 32 => 6811549697
    | _ => 0 := by
  let g (n k : ℕ) := if (5259220151033485504403242256397805446456028077241693554947450344766570682219641301739462728787836367447354783912463230816156059905403580879440441392592970172645149108608813637660329880500228691060112501511360387816616418949808457604602622742745803643028256056598549889526017411061249884282431212814662121109881124377453765066753 : ℕ).testBit
    (33*n+(n-k)) then (2 : ℤ)^(n-k) else 0
  have cert : ∀ n : Fin 33, ∑ k ∈ range (n.val+1), g n.val k = match n.val with
    | 0 => 1
    | 1 => 3
    | 2 => 7
    | 3 => 13
    | 4 => 25
    | 5 => 59
    | 6 => 127
    | 7 => 215
    | 8 => 407
    | 9 => 957
    | 10 => 2029
    | 11 => 3429
    | 12 => 6437
    | 13 => 15245
    | 14 => 32665
    | 15 => 55067
    | 16 => 103967
    | 17 => 245271
    | 18 => 518935
    | 19 => 876821
    | 20 => 1646865
    | 21 => 3899667
    | 22 => 8355843
    | 23 => 14090241
    | 24 => 26607617
    | 25 => 62783491
    | 26 => 132841475
    | 27 => 224460801
    | 28 => 421593089
    | 29 => 998309891
    | 30 => 2139095043
    | 31 => 3607101441
    | 32 => 6811549697
    | _ => 0 := by
    unfold g
    decide +kernel
  intro n hn
  refine Eq.trans (b := ∑ k ∈ range (n+1), g n k) ?_ (cert ⟨n,hn⟩)
  unfold a
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  rw [initial.2.2.2.2.2.2 n k hn (by omega)]

/- The final finite difference and power-series extraction adapt the R2
calculation of @ipt01titus, https://github.com/lefttosolve2/open-math-agents/pull/302947,
and R1 via LTS Wiki at
https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/reductions/oeis-a284026.R1.lean -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/302947 (@ipt01titus)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/reductions/oeis-a284026.R1.lean (via LTS Wiki)
private lemma recurrence (form : H1) (bound : H2) (n : ℕ) (hn : 33 ≤ n) :
    a n = a (n-1) - a (n-2) + a (n-3) + 256 * a (n-8) - 256 * a (n-9) +
      256 * a (n-10) - 256 * a (n-11) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+33 := ⟨n-33,by omega⟩
  change a (k+33) = a (k+32) - a (k+31) + a (k+30) + 256 * a (k+25) -
    256 * a (k+24) + 256 * a (k+23) - 256 * a (k+22)
  linear_combination paired_balance form bound (k+1) - paired_balance form bound k

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284026.main := by
  intro form bound
  have initVals := initValues
  have recur := recurrence form bound
  constructor
  · intro n hn
    exact_mod_cast recur n hn
  let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  change F * (256 * X ^ 11 - 256 * X ^ 10 + 256 * X ^ 9 - 256 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1) = 4096 * X ^ 32 + 5120 * X ^ 30 + 1024 * X ^ 28 + 2560 * X ^ 27 - 1024 * X ^ 26 + 1536 * X ^ 25 - 4368 * X ^ 24 - 2560 * X ^ 23 - 3348 * X ^ 22 - 2560 * X ^ 21 - 772 * X ^ 20 - 10 * X ^ 19 - 1020 * X ^ 18 + 378 * X ^ 17 - 240 * X ^ 16 - 22 * X ^ 15 - 52 * X ^ 14 - 32 * X ^ 13 - 16 * X ^ 12 - 98 * X ^ 11 - 16 * X ^ 10 + 126 * X ^ 9 + 4 * X ^ 8 + 122 * X ^ 7 + 80 * X ^ 6 + 40 * X ^ 5 + 16 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1
  have lhs : F * (256 * X ^ 11 - 256 * X ^ 10 + 256 * X ^ 9 - 256 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = F + (-1:ℤ) • (F*X^1) + (1:ℤ) • (F*X^2) + (-1:ℤ) • (F*X^3) + (-256:ℤ) • (F*X^8) + (256:ℤ) • (F*X^9) + (-256:ℤ) • (F*X^10) + (256:ℤ) • (F*X^11) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (4096 * X ^ 32 + 5120 * X ^ 30 + 1024 * X ^ 28 + 2560 * X ^ 27 - 1024 * X ^ 26 + 1536 * X ^ 25 - 4368 * X ^ 24 - 2560 * X ^ 23 - 3348 * X ^ 22 - 2560 * X ^ 21 - 772 * X ^ 20 - 10 * X ^ 19 - 1020 * X ^ 18 + 378 * X ^ 17 - 240 * X ^ 16 - 22 * X ^ 15 - 52 * X ^ 14 - 32 * X ^ 13 - 16 * X ^ 12 - 98 * X ^ 11 - 16 * X ^ 10 + 126 * X ^ 9 + 4 * X ^ 8 + 122 * X ^ 7 + 80 * X ^ 6 + 40 * X ^ 5 + 16 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℚ) = (4096:ℤ) • X^32 + (5120:ℤ) • X^30 + (1024:ℤ) • X^28 + (2560:ℤ) • X^27 + (-1024:ℤ) • X^26 + (1536:ℤ) • X^25 + (-4368:ℤ) • X^24 + (-2560:ℤ) • X^23 + (-3348:ℤ) • X^22 + (-2560:ℤ) • X^21 + (-772:ℤ) • X^20 + (-10:ℤ) • X^19 + (-1020:ℤ) • X^18 + (378:ℤ) • X^17 + (-240:ℤ) • X^16 + (-22:ℤ) • X^15 + (-52:ℤ) • X^14 + (-32:ℤ) • X^13 + (-16:ℤ) • X^12 + (-98:ℤ) • X^11 + (-16:ℤ) • X^10 + (126:ℤ) • X^9 + (4:ℤ) • X^8 + (122:ℤ) • X^7 + (80:ℤ) • X^6 + (40:ℤ) • X^5 + (16:ℤ) • X^4 + (8:ℤ) • X^3 + (5:ℤ) • X^2 + (2:ℤ) • X^1 + (1:ℤ) • X^0 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_zsmul,coeff_mul_X_pow',F,coeff_mk,coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 33 ≤ n
  · have hr := recur n hn
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show n ≠ 32 by omega, show n ≠ 30 by omega, show n ≠ 28 by omega, show n ≠ 27 by omega, show n ≠ 26 by omega, show n ≠ 25 by omega, show n ≠ 24 by omega, show n ≠ 23 by omega, show n ≠ 22 by omega, show n ≠ 21 by omega, show n ≠ 20 by omega, show n ≠ 19 by omega, show n ≠ 18 by omega, show n ≠ 17 by omega, show n ≠ 16 by omega, show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega, show n ≠ 10 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,ite_true,ite_false]
    have hRat : (a n : ℚ) = a (n-1) - a (n-2) + a (n-3) + 256*a (n-8) - 256*a (n-9) + 256*a (n-10) - 256*a (n-11) := by exact_mod_cast hr
    norm_num
    linarith [hRat]
  · rw [initVals n (by omega), initVals (n-1) (by omega), initVals (n-2) (by omega), initVals (n-3) (by omega), initVals (n-8) (by omega), initVals (n-9) (by omega), initVals (n-10) (by omega), initVals (n-11) (by omega)]
    interval_cases n <;> norm_num

end OMA.R_oeis_a284026_R3
