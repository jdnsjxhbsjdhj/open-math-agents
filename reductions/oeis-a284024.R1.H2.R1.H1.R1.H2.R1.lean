import OMAReductions.R_oeis_a284024_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a284024 (cell)

-- Each obligation concerns only the single-seed trajectory on x + y = 18.
def H1 : Prop := ∀ t : ℕ, 34 ≤ t → t % 2 = 0 →
  ¬ (cell 782 t 16 2 = true ∧ cell 782 t 15 3 = true)

def H2 : Prop := ∀ t : ℕ, 34 ≤ t → t % 2 = 0 →
  ¬ (cell 782 t 14 4 = true ∧ cell 782 t 13 5 = true)

def H3 : Prop := ∀ t : ℕ, 34 ≤ t → t % 2 = 0 → cell 782 t 12 6 = true

def H4 : Prop := ∀ t : ℕ, 34 ≤ t → t % 2 = 0 →
  ¬ (cell 782 t 11 7 = true ∧ cell 782 t 10 8 = true)

open OMA.R_oeis_a284024_R1.Rule782 (cell_swap cell_neg_i good safeAxis)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a284024_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  let population (t : ℕ) (x y : ℤ) : ℕ :=
    (cell 782 t (x+1) y).toNat + (cell 782 t (x-1) y).toNat +
    (cell 782 t x (y+1)).toNat + (cell 782 t x (y-1)).toNat

  let birth (n : ℕ) : Bool := decide (n = 1 ∨ n = 4)

  let update (c : Bool) (n : ℕ) : Bool := birth n || (decide (n = 0) && c)

  have update_eq (c : Bool) (n : ℕ) (hn : n ≤ 4) :
      (782 : ℕ).testBit (c.toNat + 2*n) = update c n := by
    interval_cases n <;> cases c <;> decide

  have step (t : ℕ) (x y : ℤ) :
      cell 782 (t+1) x y = update (cell 782 t x y) (population t x y) := by
    have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have h := update_eq (cell 782 t x y) (population t x y) (by
      unfold population
      have := bound (cell 782 t (x+1) y)
      have := bound (cell 782 t (x-1) y)
      have := bound (cell 782 t x (y+1))
      have := bound (cell 782 t x (y-1))
      omega)
    exact h

  have update_idempotent (c : Bool) (n : ℕ) :
      update (update c n) n = update c n := by
    by_cases hn : n = 0 <;> simp [update, birth, hn]

  have held (t : ℕ) (x y : ℤ) (h : ((t : ℤ)-x-y)%2 = 0) :
      cell 782 (t+1) x y = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      have off (u v : ℤ) (p : (u+v)%2 = 1) : cell 782 0 u v = false := by
        have ne : ¬ (u = 0 ∧ v = 0) := by omega
        simp [cell, ne]
      rw [step]
      unfold population
      rw [off (x+1) y (by omega), off (x-1) y (by omega),
        off x (y+1) (by omega), off x (y-1) (by omega)]
      simp [update, birth]
    | succ t ih =>
      have pop : population (t+1) x y = population t x y := by
        unfold population
        rw [ih (x+1) y (by omega), ih (x-1) y (by omega),
          ih x (y+1) (by omega), ih x (y-1) (by omega)]
      calc
        cell 782 (t+1+1) x y = update (cell 782 (t+1) x y) (population (t+1) x y) :=
          step (t+1) x y
        _ = update (update (cell 782 t x y) (population t x y)) (population t x y) := by
          rw [pop, step t x y]
        _ = cell 782 (t+1) x y := by rw [update_idempotent, step t x y]

  -- Four phases of the triangle y ≤ x, x + y ≤ 14. Row y stores bit x.

  let rows (p : ℕ) : List ℕ :=
    match p with
    | 0 => [1, 11604, 4768, 2704, 1088, 640, 320, 0]
    | 1 => [3, 11604, 4768, 2704, 1120, 640, 320, 0]
    | 2 => [3, 11606, 4768, 2704, 1136, 640, 320, 0]
    | _ => [1, 11606, 4768, 2704, 1104, 640, 320, 0]

  let ref (p x y : ℕ) : Bool := ((rows p)[min x y]?.getD 0).testBit (max x y)

  have ref_swap (p x y : ℕ) : ref p x y = ref p y x := by
    simp only [ref, min_comm x y, max_comm x y]

  let inward (x : ℕ) : ℕ := if x = 0 then 1 else x-1

  have west (t x y : ℕ) : cell 782 t ((x : ℤ)-1) y = cell 782 t (inward x) y := by
    cases x with
    | zero =>
      simpa [inward] using cell_neg_i t 1 y
    | succ x =>
      rw [show (↑(x+1) : ℤ)-1 = x by omega, show inward (x+1) = x by simp [inward]]

  have south (t x y : ℕ) : cell 782 t x ((y : ℤ)-1) = cell 782 t x (inward y) := by
    rw [cell_swap t ((y : ℤ)-1) x, west, cell_swap t x (inward y)]

  let total (a b c d : Bool) : ℕ := a.toNat+b.toNat+c.toNat+d.toNat

  have pop (t x y : ℕ) : population t x y =
      total (cell 782 t (↑(x+1)) y) (cell 782 t (inward x) y)
        (cell 782 t x (↑(y+1))) (cell 782 t x (inward y)) := by
    simp [population, total, west, south]

  have interior_table : ∀ (p : Fin 4) (x y : Fin 15), x.val+y.val < 14 →
      update (ref p x y)
        (total (ref p (x.val+1) y) (ref p (inward x) y)
          (ref p x (y.val+1)) (ref p x (inward y))) = ref ((p.val+1)%4) x y := by
    decide +kernel

  have hold_table : ∀ (p : Fin 4) (x y : Fin 15), p.val%2 = 0 → x.val+y.val=14 →
      ref p x y = ref ((p.val+1)%4) x y := by decide

  have axis_table : ∀ p : Fin 4, ref p 14 0 = false := by decide

  have edge_table : ∀ (p : Fin 4) (x y : Fin 15) (e n : Bool),
      p.val%2=1 → x.val+y.val=14 → 1 ≤ y.val → y.val ≤ x.val →
      (x.val=y.val → e=n) →
      (update (ref p x y) (total e (ref p (inward x) y) n (ref p x (inward y))) =
        ref ((p.val+1)%4) x y ↔ (y.val < x.val → (e && n) = false)) := by
    decide +kernel

  /- Agreement with the verified reference patch in the first quadrant. -/
  let enclosed (t : ℕ) : Prop :=
    ∀ x y : ℕ, x+y ≤ 14 → cell 782 t x y = ref (t%4) x y

  let aperture (x y : ℕ) : Prop := x+y=14 ∧ 1≤y ∧ y<x

  let outCount (t x y : ℕ) : ℕ :=
    (cell 782 t (↑(x+1)) y).toNat + (cell 782 t x (↑(y+1))).toNat

  /- The six off-axis, off-diagonal adjacent pairs on the outer ring. -/
  let wall (t : ℕ) : Prop :=
    t%2=1 → ∀ x y : ℕ, aperture x y → outCount t x y ≤ 1

  /- With the inner patch still intact, the wall criterion is exact. -/
  have next_iff (t : ℕ) (ht : 29 ≤ t) (h : enclosed t) :
      enclosed (t+1) ↔ wall t := by
    have clock : (t+1)%4 = (t%4+1)%4 := by omega
    let p : Fin 4 := ⟨t%4, by omega⟩
    have one (x y : ℕ) (hr : x+y=14) (hy : 1≤y) (hxy : y≤x) (hp : t%2=1) :
        (cell 782 (t+1) x y = ref ((t+1)%4) x y) ↔ (y<x → outCount t x y ≤ 1) := by
      let e := cell 782 t (↑(x+1)) y
      let n := cell 782 t x (↑(y+1))
      have same : x=y → e=n := by
        intro hxy
        subst y
        exact (cell_swap t (↑(x+1)) x).symm
      have tab := edge_table p ⟨x, by omega⟩ ⟨y, by omega⟩ e n
        (by dsimp [p]; omega) hr hy hxy same
      have a (b c : Bool) : (b && c) = false ↔ b.toNat+c.toNat ≤ 1 := by
        cases b <;> cases c <;> decide
      rw [step, pop, h x y (by omega), h (inward x) y (by simp [inward, show x≠0 by omega]; omega),
        h x (inward y) (by simp [inward, show y≠0 by omega]; omega), clock]
      simpa only [e, n, p, a, outCount] using tab
    constructor
    · intro hn hp x y ha
      obtain ⟨hr, hy, hx⟩ := ha
      exact (one x y hr hy (by omega) hp).mp (hn x y (by omega)) hx
    · intro hw x y hr
      suffices H : ∀ u v : ℕ, u+v≤14 → v≤u →
          cell 782 (t+1) u v = ref ((t+1)%4) u v by
        rcases le_total y x with hxy | hyx
        · exact H x y hr hxy
        · rw [cell_swap, ref_swap]
          exact H y x (by omega) hyx
      intro u v huv hvu
      by_cases hi : u+v<14
      · have hwest : inward u+v≤14 := by
          by_cases hu : u=0 <;> simp [inward, hu] <;> omega
        have hsouth : u+inward v≤14 := by
          by_cases hv : v=0 <;> simp [inward, hv] <;> omega
        rw [step, pop, h u v (by omega), h (u+1) v (by omega), h (inward u) v hwest,
          h u (v+1) (by omega), h u (inward v) hsouth, clock]
        exact interior_table p ⟨u, by omega⟩ ⟨v, by omega⟩ hi
      · have heq : u+v=14 := by omega
        by_cases hv : v=0
        · subst v
          have hu : u=14 := by omega
          subst u
          exact ((good safeAxis (t+1) (by omega)).2 14 (by omega) (by omega)).trans
            (axis_table ⟨(t+1)%4, by omega⟩).symm
        · by_cases hp : t%2=1
          · exact (one u v heq (by omega) hvu hp).mpr
              (fun hlt => hw hp u v ⟨heq, by omega, hlt⟩)
          · rw [held t u v (by omega), h u v huv, clock]
            exact hold_table p ⟨u, by omega⟩ ⟨v, by omega⟩ (by dsimp [p]; omega) heq

  have inward_table : ∀ (p : Fin 4) (x y : Fin 15),
      x.val+y.val=14 → 1≤y.val → y.val<x.val →
      ref p x y = true ∧
        ref p (x.val+1) (inward y) = decide (y.val ≠ 1) ∧
        ref p (inward x) (y.val+1) = decide (y.val ≠ 6) := by
    decide

  have pair_table : ∀ (l r ce cn a b c : Bool), (l || r) = true →
      ((update ce (total a true b l) && update cn (total b r c true)) = true ↔
        l = true ∧ r = true ∧ a = true ∧ b = true ∧ c = true) := by
    decide

  let outerTriple (t x y : ℕ) : Prop :=
    cell 782 t (↑(x+2)) y = true ∧ cell 782 t (↑(x+1)) (↑(y+1)) = true ∧
      cell 782 t x (↑(y+2)) = true

  /- In the two end positions the outward cells would need opposite values
  of their common neighbour. At the four interior positions the two births
  require three consecutive lit cells on radius sixteen. -/
  have pair_iff_triple (t x y : ℕ) (h : enclosed t) (ha : aperture x y) :
      outCount (t+1) x y = 2 ↔ 2≤y ∧ y≤5 ∧ outerTriple t x y := by
    obtain ⟨hr, hy, hx⟩ := ha
    have val := inward_table ⟨t%4, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hr hy hx
    have hxy : cell 782 t x y = true := (h x y (by omega)).trans val.1
    have hl : cell 782 t (↑(x+1)) (inward y) = decide (y ≠ 1) :=
      (h (x+1) (inward y) (by simp [inward, show y≠0 by omega]; omega)).trans val.2.1
    have hr' : cell 782 t (inward x) (↑(y+1)) = decide (y ≠ 6) :=
      (h (inward x) (y+1) (by simp [inward, show x≠0 by omega]; omega)).trans val.2.2
    have ok : (decide (y ≠ 1) || decide (y ≠ 6)) = true := by
      by_cases h₁ : y=1 <;> simp [h₁]
    have both (a b : Bool) : a.toNat+b.toNat=2 ↔ (a && b)=true := by
      cases a <;> cases b <;> decide
    have hp := pair_table (decide (y≠1)) (decide (y≠6))
      (cell 782 t (↑(x+1)) y) (cell 782 t x (↑(y+1)))
      (cell 782 t (↑(x+2)) y) (cell 782 t (↑(x+1)) (↑(y+1)))
      (cell 782 t x (↑(y+2))) ok
    have back (u : ℕ) : inward (u+1) = u := by simp [inward]
    unfold outCount
    rw [both,
      step t (↑(x+1)) y, step t x (↑(y+1)), pop t (x+1) y, pop t x (y+1),
      back, back, hxy, hl, hr', hp]
    simp only [decide_eq_true_eq, outerTriple]
    constructor
    · rintro ⟨h₁, h₆, trip⟩
      exact ⟨by omega, by omega, trip⟩
    · rintro ⟨h₂, h₅, trip⟩
      exact ⟨by omega, by omega, trip⟩

  have wall_iff_triples (t : ℕ) (ht : t%2=0) (h : enclosed t) :
      wall (t+1) ↔ ∀ x y : ℕ, aperture x y → 2≤y → y≤5 → ¬ outerTriple t x y := by
    have bound (u x y : ℕ) : outCount u x y ≤ 2 := by
      unfold outCount
      cases cell 782 u (↑(x+1)) y <;> cases cell 782 u x (↑(y+1)) <;> decide
    constructor
    · intro hw x y ha hy hy' triple
      have htwo := (pair_iff_triple t x y h ha).mpr ⟨hy, hy', triple⟩
      have hle := hw (by omega) x y ha
      omega
    · intro hs _ x y ha
      by_contra hb
      have htwo : outCount (t+1) x y = 2 := by have := bound (t+1) x y; omega
      obtain ⟨hy, hy', hh⟩ := (pair_iff_triple t x y h ha).mp htwo
      exact hs x y ha hy hy' hh

  -- Three dark sites on diagonal 16 rule out every dangerous triple.

  let clear (t : ℕ) : Prop :=
    ∀ x y : ℕ, aperture x y → 2 ≤ y → y ≤ 5 → ¬ outerTriple t x y

  let dark (t : ℕ) : Prop :=
    cell 782 t 15 1 = false ∧ cell 782 t 14 2 = false ∧ cell 782 t 11 5 = false

  let guard (s : ℕ) : Prop :=
    (cell 782 s 16 1 = true ∨ cell 782 s 15 2 = true) ∧
    (cell 782 s 15 2 = true ∨ cell 782 s 14 3 = true) ∧
    cell 782 s 12 5 = cell 782 s 11 6

  have clear_of_dark (t : ℕ) (h : dark t) : clear t := by
    intro x y ha hy hy'
    have hr := ha.1
    have hx : x = 14-y := by omega
    subst x
    obtain ⟨_, h₂, h₅⟩ := h
    interval_cases y <;> norm_num [outerTriple, h₂, h₅]

  have boundary_ref (p : Fin 4) :
      ref p 14 0 = false ∧ ref p 13 1 = true ∧ ref p 12 2 = true ∧
      ref p 10 4 = true ∧ ref p 9 5 = true ∧ ref p 11 3 = true := by
    revert p
    decide +kernel

  have fixed_inward (t : ℕ) (h : enclosed t) :
      cell 782 t 14 0 = false ∧ cell 782 t 13 1 = true ∧ cell 782 t 12 2 = true ∧
      cell 782 t 10 4 = true ∧ cell 782 t 9 5 = true ∧ cell 782 t 11 3 = true := by
    have tab := boundary_ref ⟨t%4, by omega⟩
    have H (x y : ℕ) (hr : x+y≤14) := h x y hr
    exact ⟨(H 14 0 (by decide)).trans tab.1,
      (H 13 1 (by decide)).trans tab.2.1, (H 12 2 (by decide)).trans tab.2.2.1,
      (H 10 4 (by decide)).trans tab.2.2.2.1, (H 9 5 (by decide)).trans tab.2.2.2.2.1,
      (H 11 3 (by decide)).trans tab.2.2.2.2.2⟩

  have through_fifteen (t : ℕ) (ht : 32 ≤ t) (h : enclosed t) (hd : dark t) :
      cell 782 (t+1) 15 0 = false ∧ cell 782 (t+1) 14 1 = true ∧
      cell 782 (t+1) 13 2 = false ∧ cell 782 (t+1) 10 5 = false ∧
      cell 782 (t+1) 11 4 = false := by
    obtain ⟨h0,h1,h2,h4,h5,h3⟩ := fixed_inward t h
    obtain ⟨d1,d2,d5⟩ := hd
    refine ⟨(good safeAxis (t+1) (by omega)).2 15 (by decide) (by omega), ?_, ?_, ?_, ?_⟩
    · rw [step]
      unfold population
      norm_num only
      rw [d1, h1, d2, h0]
      cases cell 782 t 14 1 <;> decide
    · rw [step]
      unfold population
      norm_num only
      rw [d2, h2, h1]
      cases cell 782 t 13 2 <;> cases cell 782 t 13 3 <;> decide
    · rw [step]
      unfold population
      norm_num only
      rw [d5, h5, h4]
      cases cell 782 t 10 5 <;> cases cell 782 t 10 6 <;> decide
    · rw [step]
      unfold population
      norm_num only
      rw [h4, h3, d5]
      cases cell 782 t 11 4 <;> cases cell 782 t 12 4 <;> decide

  /- This is an equivalence while the three stable sites are off. -/
  have dark_next_iff (t : ℕ) (ht : 32 ≤ t) (hp : t%2=0) (h : enclosed t) (hd : dark t) :
      dark (t+2) ↔ guard (t+1) := by
    obtain ⟨f0, f1, f2, f5, f4⟩ := through_fifteen t ht h hd
    obtain ⟨d1,d2,d5⟩ := hd
    unfold dark guard
    rw [step (t+1) 15 1, step (t+1) 14 2, step (t+1) 11 5,
      held t 15 1 (by omega), held t 14 2 (by omega), held t 11 5 (by omega),
      d1, d2, d5]
    unfold population
    norm_num only
    rw [f0,f1,f2,f5,f4]
    have table : ∀ a b c d e : Bool,
        (update false (a.toNat + true.toNat + b.toNat + false.toNat) = false ∧
         update false (b.toNat + false.toNat + c.toNat + true.toNat) = false ∧
         update false (d.toNat + false.toNat + e.toNat + false.toNat) = false) ↔
        (a=true ∨ b=true) ∧ (b=true ∨ c=true) ∧ d=e := by decide
    exact table _ _ _ _ _

  have core_next (t : ℕ) (ht : 29 ≤ t) (hp : t%2=0) (h : enclosed t) (hc : clear t) :
      enclosed (t+2) := by
    have h₁ := (next_iff t ht h).mpr (by intro odd; omega)
    exact (next_iff (t+1) (by omega) h₁).mpr ((wall_iff_triples t hp h).mpr hc)

  let intact (t : ℕ) : Prop := enclosed t ∧ dark t

  have intact_next_iff (t : ℕ) (ht : 32 ≤ t) (hp : t%2=0) (h : intact t) :
      intact (t+2) ↔ guard (t+1) := by
    have core := core_next t (by omega) hp h.1 (clear_of_dark t h.2)
    exact ⟨fun h' => (dark_next_iff t ht hp h.1 h.2).mp h'.2,
      fun hg => ⟨core, (dark_next_iff t ht hp h.1 h.2).mpr hg⟩⟩

  let stable (t : ℕ) : Prop :=
    intact t ∧ cell 782 t 15 2 = true ∧ cell 782 t 12 5 = cell 782 t 11 6

  /- On the even ticks, the near-axis protector is lost exactly when
  both its outward neighbours are on. -/
  have near_iff (t : ℕ) (h : stable t) :
      cell 782 (t+1) 15 2 = true ↔ ¬ (cell 782 t 16 2 = true ∧ cell 782 t 15 3 = true) := by
    obtain ⟨⟨_, d1, d2, _⟩, lit, _⟩ := h
    rw [step, lit]
    unfold population
    norm_num only
    rw [d1, d2]
    cases cell 782 t 16 2 <;> cases cell 782 t 15 3 <;> decide

  -- Compute the initial patch in parallel. The bounds in packed_spec
  -- keep every dependency away from aliases of the origin.

  let bitwiseStep (center east west north south : ℕ) : ℕ :=
    let horizontal := east ||| west
    let vertical := north ||| south
    let singleH := east ^^^ west
    let singleV := north ^^^ south
    let onlyH := singleH ^^^ (singleH &&& vertical)
    let onlyV := singleV ^^^ (singleV &&& horizontal)
    let allFour := east &&& west &&& north &&& south
    let isolated := center ^^^ (center &&& (horizontal ||| vertical))
    onlyH ||| onlyV ||| allFour ||| isolated

  have bitwiseStep_spec (c e w n s k : ℕ) :
      (bitwiseStep c e w n s).testBit k =
      (782 : ℕ).testBit ((c.testBit k).toNat + 2 *
        ((e.testBit k).toNat + (w.testBit k).toNat + (n.testBit k).toNat + (s.testBit k).toNat)) := by
    simp only [bitwiseStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases c.testBit k <;> cases e.testBit k <;> cases w.testBit k <;>
      cases n.testBit k <;> cases s.testBit k <;> decide

  let stepPacked (board : ℕ) : ℕ :=
    bitwiseStep board (board >>> 1) (board <<< 1) (board >>> 60) (board <<< 60)

  let packed (t : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) (2 ^ (41 * 60)) (fun _ b => stepPacked b) t
  have packed0 : packed 0 = 2 ^ (41 * 60) := rfl
  have packed_succ (t : ℕ) : packed (t+1) = stepPacked (packed t) := rfl

  let pos (x y : ℤ) := ((y + 41) * 60 + x).toNat

  have packed_spec (t : ℕ) (x y : ℤ) (hx : x.natAbs + t < 60)
      (hy : (t : ℤ) ≤ y + 40) :
      (packed t).testBit (pos x y) = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      simp only [packed0, pos, cell, Nat.testBit_two_pow]
      congr 1
      apply propext
      omega
    | succ t ih =>
      rw [packed_succ]
      unfold stepPacked
      rw [bitwiseStep_spec]
      have east : 1 + pos x y = pos (x+1) y := by unfold pos; omega
      have west : pos x y - 1 = pos (x-1) y := by unfold pos; omega
      have north : 60 + pos x y = pos x (y+1) := by unfold pos; omega
      have south : pos x y - 60 = pos x (y-1) := by unfold pos; omega
      have low : 60 ≤ pos x y := by unfold pos; omega
      simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, east, west, north, south,
        decide_eq_true (show 1 ≤ pos x y by omega), decide_eq_true low, Bool.true_and]
      rw [ih x y (by omega) (by omega), ih (x+1) y (by omega) (by omega),
        ih (x-1) y (by omega) (by omega), ih x (y+1) (by omega) (by omega),
        ih x (y-1) (by omega) (by omega), cell]

  have value (t : ℕ) (x y : ℤ)
      (ht : t ≤ 40) (hx : x.natAbs ≤ 16) (hy : 0 ≤ y) :
      cell 782 t x y = (packed t).testBit (pos x y) :=
    (packed_spec t x y (by omega) (by omega)).symm

  have early : ∀ t : Fin 34, 22 ≤ t.val → t.val % 4 = 1 →
      (packed (t.val+4)).testBit (pos 3 2) = (packed t.val).testBit (pos 3 2) := by
    decide +kernel

  have core34 : enclosed 34 := by
    have cert : ∀ x y : Fin 15, x.val+y.val ≤ 14 →
        (packed 34).testBit (pos x.val y.val) = ref 2 x.val y.val := by decide +kernel
    intro x y hr
    rw [value 34 x y (by decide) (by omega) (by omega)]
    exact cert ⟨x, by omega⟩ ⟨y, by omega⟩ hr

  -- The two lit flanks on diagonal 16 force matching inputs to (11,5)
  -- when (12,6) is lit. The three excluded pairs preserve the remaining sites.

  let barrier (t : ℕ) : Prop :=
    stable t ∧ cell 782 t 12 4 = true ∧ cell 782 t 10 6 = true

  have base34 : barrier 34 := by

    refine ⟨⟨⟨core34, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · unfold dark
      rw [value 34 15 1 (by decide) (by decide) (by decide),
          value 34 14 2 (by decide) (by decide) (by decide),
          value 34 11 5 (by decide) (by decide) (by decide)]
      decide +kernel
    · rw [value 34 15 2 (by decide) (by decide) (by decide)]
      decide +kernel
    · rw [value 34 12 5 (by decide) (by decide) (by decide),
          value 34 11 6 (by decide) (by decide) (by decide)]
      decide +kernel
    · rw [value 34 12 4 (by decide) (by decide) (by decide)]
      decide +kernel
    · rw [value 34 10 6 (by decide) (by decide) (by decide)]
      decide +kernel

  let exterior (t : ℕ) : Prop :=
    ¬ (cell 782 t 16 2 = true ∧ cell 782 t 15 3 = true) ∧
    ¬ (cell 782 t 14 4 = true ∧ cell 782 t 13 5 = true) ∧
    cell 782 t 12 6 = true ∧
    ¬ (cell 782 t 11 7 = true ∧ cell 782 t 10 8 = true)

  have common_off (t : ℕ) (h : barrier t) (hs : cell 782 t 12 6 = true) :
      cell 782 (t+1) 12 5 = false ∧ cell 782 (t+1) 11 6 = false := by
    have dark5 := h.1.1.2.2.2
    rw [step t 12 5, step t 11 6]
    unfold population
    norm_num only
    rw [h.2.1,h.2.2,hs,dark5]
    constructor
    · cases cell 782 t 12 5 <;> cases cell 782 t 13 5 <;> decide
    · cases cell 782 t 11 6 <;> cases cell 782 t 11 7 <;> decide

  have stable_step (t : ℕ) (ht : 34≤t) (hp : t%2=0) (h : barrier t) (he : exterior t) :
      stable (t+2) := by
    obtain ⟨a,b⟩ := common_off t h he.2.2.1
    have eq : cell 782 (t+2) 12 5 = cell 782 (t+2) 11 6 := by
      rw [held (t+1) 12 5 (by omega), held (t+1) 11 6 (by omega), a,b]

    have lit := (near_iff t h.1).mpr he.1
    have hg : guard (t+1) := ⟨Or.inr lit, Or.inl lit, a.trans b.symm⟩
    exact ⟨(intact_next_iff t (by omega) hp h.1.1).mpr hg,
      (held (t+1) 15 2 (by omega)).trans lit, eq⟩

  have inward_values (t : ℕ) (h : enclosed t) :
      cell 782 t 12 2 = true ∧ cell 782 t 11 3 = true ∧
      cell 782 t 10 4 = true ∧ cell 782 t 9 5 = true ∧ cell 782 t 8 6 = true := by
    have tab : ∀ p : Fin 4, ref p 12 2 = true ∧ ref p 11 3 = true ∧ ref p 10 4 = true ∧
        ref p 9 5 = true ∧ ref p 8 6 = true := by decide
    have v := tab ⟨t%4, by omega⟩
    exact ⟨(h 12 2 (by decide)).trans v.1, (h 11 3 (by decide)).trans v.2.1,
      (h 10 4 (by decide)).trans v.2.2.1, (h 9 5 (by decide)).trans v.2.2.2.1,
      (h 8 6 (by decide)).trans v.2.2.2.2⟩

  have flank_inputs (t : ℕ) (h : barrier t) :
      cell 782 (t+1) 11 4 = false ∧ cell 782 (t+1) 10 5 = false ∧
      cell 782 (t+1) 12 3 = cell 782 t 13 3 ∧
      cell 782 (t+1) 9 6 = cell 782 t 9 7 := by
    obtain ⟨a,b,c,d,e⟩ := inward_values t h.1.1.1
    have h5 := h.1.1.2.2.2
    rw [step t 11 4, step t 10 5, step t 12 3, step t 9 6]
    unfold population
    norm_num only
    rw [a,b,c,d,e,h5,h.2.1,h.2.2]
    refine ⟨?_,?_,?_,?_⟩
    · cases cell 782 t 11 4 <;> decide
    · cases cell 782 t 10 5 <;> decide
    · cases cell 782 t 12 3 <;> cases cell 782 t 13 3 <;> decide
    · cases cell 782 t 9 6 <;> cases cell 782 t 9 7 <;> decide

  /- A lit flank can only switch off when the two adjacent outward cells
  are both lit and the additional site on radius sixteen is also lit. -/
  have flank_iff (t : ℕ) (hp : t%2=0) (h : barrier t) (hs : cell 782 t 12 6 = true) :
      (cell 782 (t+2) 12 4 = true ↔ ¬ (cell 782 t 13 3 = true ∧
        cell 782 t 14 4 = true ∧ cell 782 t 13 5 = true)) ∧
      (cell 782 (t+2) 10 6 = true ↔ ¬ (cell 782 t 9 7 = true ∧
        cell 782 t 11 7 = true ∧ cell 782 t 10 8 = true)) := by
    obtain ⟨a,b,c,d⟩ := flank_inputs t h
    obtain ⟨e,f⟩ := common_off t h hs
    rw [step (t+1) 12 4, step (t+1) 10 6,
      held t 12 4 (by omega), held t 10 6 (by omega), h.2.1, h.2.2]
    unfold population
    norm_num only
    rw [a,b,c,d,e,f, step t 13 4, step t 10 7]
    unfold population
    norm_num only
    rw [h.2.1,h.2.2]
    constructor
    · cases cell 782 t 13 4 <;> cases cell 782 t 13 3 <;>
        cases cell 782 t 14 4 <;> cases cell 782 t 13 5 <;> decide
    · cases cell 782 t 10 7 <;> cases cell 782 t 9 7 <;>
        cases cell 782 t 11 7 <;> cases cell 782 t 10 8 <;> decide

  have barrier_next (t : ℕ) (ht : 34≤t) (hp : t%2=0) (h : barrier t) (he : exterior t) :
      barrier (t+2) := by
    obtain ⟨a,b⟩ := flank_iff t hp h he.2.2.1
    exact ⟨stable_step t ht hp h he, a.mpr (fun bad => he.2.1 bad.2),
      b.mpr (fun bad => he.2.2.2 bad.2)⟩

  have barrier_through (t : ℕ) (ht : 34≤t) (hp : t%2=0)
      (he : ∀ k : ℕ, 34≤k → k<t → k%2=0 → barrier k → exterior k) :
      barrier t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases start : t=34
      · subst t
        exact base34
      have lo : 34≤t-2 := by omega
      have even : (t-2)%2=0 := by omega
      have old := ih (t-2) (by omega) lo even (fun k hk hkt => he k hk (by omega))
      have hn := barrier_next (t-2) lo even old (he (t-2) lo (by omega) even old)
      rwa [show t-2+2=t by omega] at hn

  have evenCore (u : ℕ) (hu : 34 ≤ u) (hp : u%2=0) : enclosed u :=
    (barrier_through u hu hp (fun k hk _ hkp _ =>
      ⟨h1 k hk hkp, h2 k hk hkp, h3 k hk hkp, h4 k hk hkp⟩)).1.1.1

  have darkAt (v : ℕ) (hv : 34 ≤ v) (hp : v%4=1) : cell 782 v 3 2 = false := by
    have a := evenCore (v+1) (by omega) (by omega) 3 2 (by decide)
    norm_num only at a
    rw [held v 3 2 (by omega), show (v+1)%4=2 by omega] at a
    exact a.trans (by decide)

  intro t ht hp
  by_cases h : t < 34
  · rw [value (t+4) 3 2 (by omega) (by decide) (by decide),
        value t 3 2 (by omega) (by decide) (by decide)]
    exact early ⟨t, h⟩ ht hp
  · rw [darkAt t (by omega) hp, darkAt (t+4) (by omega) (by omega)]

end OMA.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1
