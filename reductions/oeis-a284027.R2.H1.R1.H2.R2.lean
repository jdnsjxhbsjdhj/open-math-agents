import OMAReductions.R_oeis_a284027_R2_H1_R1

-- Credit: @AvPrince26
-- Reduction oeis-a284027.R2.H1.R1.H2.R2 of oeis-a284027.R2.H1.R1.H2
-- Source: https://oeis.org/A284027
-- The grid and moving axis certificates are by @qu1r0ra via @eskrishnaram-ai.
-- Adapted from the RulePulse argument for the same automaton.

namespace OMA.R_oeis_a284027_R2_H1_R1_H2_R2

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

/- The two digits of a site are its coordinates. At times 1 modulo 4
the neighbors 43 and 52 of site 42 may both be off. The adjacent 43
can restore the clock even after this loss of support. The four-step
argument keeps one extra condition on the diagonal cell 33. -/

/-- Either 43 or 52 supports the central region in phase three. -/
def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t % 4 = 3 →
    cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true

/-- A simultaneous gap in phase one is followed by two lit samples of 43. -/
def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t % 4 = 1 →
    cell 782 t 4 3 = false → cell 782 t 5 2 = false →
    cell 782 (t+2) 4 3 = true ∧ cell 782 (t+4) 4 3 = true

theorem update_raw (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

-- Checkerboard pairing adapted from @thehalvo, proofs/oeis-a284027.R1.H1.lean.
private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [update_raw, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    have idem : ∀ c e w n s : Bool,
        let gate (c e w n s : Bool) : Bool :=
          (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
        gate (gate c e w n s) e w n s = gate c e w n s := by decide
    rw [update_raw (t + 1), he, hw, hn, hs, update_raw t i j]
    exact idem _ _ _ _ _

/- The ancestors of the twelve sites at time 28 all lie at distance at
   most 14 from the origin at time 22. Check a shrinking diamond, storing
   the value at (x,y) with 0 ≤ y ≤ x in bit 15*y+x. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem seedCheckR2 :
    (cell 782 28 1 1 = false ∧ cell 782 28 2 1 = true ∧ cell 782 28 4 1 = true ∧ cell 782 28 5 2 = true ∧
    cell 782 28 3 1 = false ∧ cell 782 28 5 1 = false ∧ cell 782 28 2 2 = false ∧
    cell 782 28 3 2 = false ∧ cell 782 28 3 3 = false ∧ cell 782 28 4 2 = false ∧
    cell 782 28 6 2 = false ∧ cell 782 28 5 3 = false) ∧
    (∀ a : Fin 7, cell 782 (22+a.val) 2 0 = false) ∧
    ∀ a : Fin 2, cell 782 (26+a.val) 2 1 = true := by
  let masks : List ℕ :=
    [0x10014004401090528168b0003,
     0x100040006000b03aa048b0001,
     0x100040003004f00af048a0001,
     0x9002f00a5028a0003,
     0x1a0060009b0003,
     0xa000800bb0001,
     0x20008002a0001]
  let read (a : ℕ) (i j : ℤ) : Bool :=
    let b := 15 * min i.natAbs j.natAbs + max i.natAbs j.natAbs
    (masks.getD a 0 / 2^b) % 2 == 1
  let step (q : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
    (782 : ℕ).testBit ((q i j).toNat + 2 * ((q (i+1) j).toNat +
      (q (i-1) j).toNat + (q i (j+1)).toNat + (q i (j-1)).toNat))
  have base : ∀ i j : Fin 15, i.val + j.val ≤ 14 →
      cell 782 22 i.val j.val = read 0 i.val j.val := by
    rw [funext (fun i => funext (fun j => cell_eq_gridVal 22 le_rfl i j))]
    unfold read masks
    decide
  have nextRow : ∀ a : Fin 6, ∀ i j : Fin 15, i.val + j.val + (a.val+1) ≤ 14 →
      step (read a.val) i.val j.val = read (a.val+1) i.val j.val := by
    unfold step read masks
    decide
  have ev (a : ℕ) (ha : a ≤ 6) (i j : ℤ) (h : i.natAbs + j.natAbs + a ≤ 14) :
      cell 782 (22+a) i j = read a i j := by
    induction a generalizing i j with
    | zero =>
      rw [cell_natAbs]
      exact base ⟨i.natAbs,by omega⟩ ⟨j.natAbs,by omega⟩ (by omega)
    | succ a ih =>
      rw [cell_natAbs, ← Nat.add_assoc 22 a 1]
      simp only [cell]
      set u := (i.natAbs : ℤ)
      set v := (j.natAbs : ℤ)
      rw [ih (by omega) u v (by omega),
          ih (by omega) (u+1) v (by omega), ih (by omega) (u-1) v (by omega),
          ih (by omega) u (v+1) (by omega), ih (by omega) u (v-1) (by omega)]
      exact nextRow ⟨a,by omega⟩ ⟨i.natAbs,by omega⟩ ⟨j.natAbs,by omega⟩ h
  constructor
  · have finalRow (i j : ℤ) (h : i.natAbs + j.natAbs + 6 ≤ 14) :
        cell 782 28 i j = read 6 i j := ev 6 le_rfl i j h
    rw [finalRow 1 1 (by decide), finalRow 2 1 (by decide),
        finalRow 4 1 (by decide),
        finalRow 5 2 (by decide),
        finalRow 3 1 (by decide),
        finalRow 5 1 (by decide),
        finalRow 2 2 (by decide),
        finalRow 3 2 (by decide),
        finalRow 3 3 (by decide),
        finalRow 4 2 (by decide),
        finalRow 6 2 (by decide),
        finalRow 5 3 (by decide)]
    unfold read masks
    decide
  constructor
  · have check : ∀ a : Fin 7, read a.val 2 0 = false := by
      unfold read masks
      decide
    intro a
    rw [ev a.val (by omega) 2 0 (by omega)]
    exact check a

  · have check : ∀ a : Fin 2, read (4+a.val) 2 1 = true := by
      unfold read masks
      decide
    intro a
    rw [show 26+a.val = 22+(4+a.val) by omega, ev (4+a.val) (by omega) 2 1 (by omega)]
    exact check a

private theorem darkEarly : ∀ t : ℕ, 22 ≤ t → t ≤ 28 → cell 782 t 2 0 = false := by
  intro t lo hi
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, t = 22+r := ⟨t-22,by omega⟩
  exact seedCheckR2.2.1 ⟨r,by omega⟩

set_option maxHeartbeats 1000000 in
private theorem tail_support {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false)
    (r : H1 ∧ H2) : ∀ t : ℕ, 28 ≤ t → cell 782 t 2 1 = true := by
  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  let Track (t : ℕ) : Prop :=
    Edge t ∧ Mid t ∧ cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true
  let rule782 (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  -- Frames record the five sites 32, 41, 33, 42, 51 in this order.
  let view (t : ℕ) : Bool × Bool × Bool × Bool × Bool :=
    ⟨cell 782 t 3 2, cell 782 t 4 1, cell 782 t 3 3, cell 782 t 4 2, cell 782 t 5 1⟩

  /- Two steps from odd time. The old values of 22 and 31 do not matter
  because each sees the lit cell 21. -/
  let jump (f : Bool × Bool × Bool × Bool × Bool) (a b k : Bool) : Bool × Bool × Bool × Bool × Bool :=
    let p := !(f.1 || f.2.1)
    let d := rule782 f.2.2.1 a f.1 a f.1
    let c := rule782 f.2.2.2.1 b f.1 a f.2.1
    let q := rule782 f.2.2.2.2 k f.2.1 b false
    ⟨rule782 f.1 c f.1 d p, rule782 f.2.1 q p c false, d, c, q⟩

  let ready (f : Bool × Bool × Bool × Bool × Bool) (a : Bool) : Prop :=
    f.1 = false ∧ f.2.1 = true ∧ (f.2.2.1 = true → a = true)

  let clearFrame (f : Bool × Bool × Bool × Bool × Bool) : Prop :=
    f.1 = false ∧ f.2.1 = true ∧ f.2.2.1 = false

  have normal :
      ∀ d c q a b k : Bool, (d = true → a = true) → (a = true ∨ b = true) →
        clearFrame (jump ⟨false,true,d,c,q⟩ a b k) := by
    unfold clearFrame jump rule782
    decide

  have dropout :
      ∀ c q k : Bool, jump ⟨false,true,false,c,q⟩ false false k =
        (true,k,false,true,!k) := by
    unfold jump rule782
    decide

  have go (t : ℕ) (ht : 28 ≤ t) (h : Track t) (v : cell 782 (t+1) 2 1 = true) :
      Track (t+1) := by
    refine ⟨advance t (by omega) h.1, move t h.1 h.2.1 h.2.2.1, ?_, v⟩
    have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
    have h3 : cell 782 t 3 0 = false := h.2.1 3 (by decide) (by omega)
    simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, h.2.2.1, h.2.2.2, h3]
    cases cell 782 t 1 0 <;> rfl

  have first (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t) :
      Track (t+1) :=
    go t (by omega) h ((paired t 2 1 (by omega)).trans h.2.2.2)

  have innerPair (t : ℕ) (ht : 29 ≤ t) (h : Track t) :
      cell 782 (t+1) 2 2 = cell 782 t 3 2 ∧
      cell 782 (t+1) 3 1 = !(cell 782 t 3 2 || cell 782 t 4 1) := by
    have h3 : cell 782 t 3 0 = false := h.2.1 3 (by decide) (by omega)
    simp only [update_raw, Int.reduceAdd, Int.reduceSub, cell_swap t 2 1,
      cell_swap t 3 2, h.2.2.2, h3]
    constructor
    · cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
    · cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl

  have simulate (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t) :
      view (t+2) = jump (view t) (cell 782 t 4 3) (cell 782 t 5 2) (cell 782 t 6 1) := by
    have h4 : cell 782 (t+1) 4 0 = false := (first t ht ho h).2.1 4 (by decide) (by omega)
    have h5 : cell 782 t 5 0 = false := h.2.1 5 (by decide) (by omega)
    obtain ⟨e,p⟩ := innerPair t ht h
    unfold view jump rule782
    rw [update_raw (t+1) 3 2, update_raw (t+1) 4 1, paired (t+1) 3 3 (by omega),
      paired (t+1) 4 2 (by omega), paired (t+1) 5 1 (by omega)]
    simp only [Int.reduceAdd, Int.reduceSub, h4, e, p, paired t 3 2 (by omega),
      paired t 4 1 (by omega)]
    simp only [update_raw t 3 3, update_raw t 4 2, update_raw t 5 1, Int.reduceAdd,
      Int.reduceSub, h5, cell_swap t 3 2, cell_swap t 4 3]

  have recover_pair (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (h : Track t)
      (f : clearFrame (view t)) (ha : cell 782 t 4 3 = false)
      (hb : cell 782 t 5 2 = false) (hk : cell 782 t 6 1 = false)
      (r : cell 782 (t+2) 4 3 = true) : cell 782 (t+2) 5 2 = false := by
    have overlap :
        ∀ x y z : Bool, rule782 false x false y true = true →
          rule782 false z true x true = false := by
      unfold rule782
      decide
    have w := simulate t ht ho h
    change cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 3 3 = false at f
    obtain ⟨l,m,d⟩ := f
    have w' : view (t+2) = (true,false,false,true,true) := by
      rw [w, ha, hb, hk]
      unfold view
      rw [l,m,d]
      exact dropout _ _ _
    have pd : cell 782 (t+1) 3 3 = false :=
      (paired (t+1) 3 3 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.1) w')
    have pc : cell 782 (t+1) 4 2 = true :=
      (paired (t+1) 4 2 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.2.1) w')
    have pq : cell 782 (t+1) 5 1 = true :=
      (paired (t+1) 5 1 (by omega)).symm.trans (congrArg (fun x : Bool × Bool × Bool × Bool × Bool => x.2.2.2.2) w')
    rw [update_raw (t+1) 4 3] at r
    rw [update_raw (t+1) 5 2]
    simp only [Int.reduceAdd, Int.reduceSub, pd, pc, paired t 4 3 (by omega), ha] at r
    simp only [Int.reduceAdd, Int.reduceSub, pc, pq, paired t 5 2 (by omega), hb]
    exact overlap _ _ _ r

  have frameReturn (t : ℕ) (ht : 29 ≤ t) (ho : t % 4 = 1)
      (s : Track t) (s' : Track (t+2)) (f : ready (view t) (cell 782 t 4 3)) :
      ready (view (t+4)) (cell 782 (t+4) 4 3) := by
    have recoveryStep :
        ∀ k b u : Bool, (k = false → b = false) →
          ready (jump ⟨true,k,false,true,!k⟩ true b u) true := by
      unfold ready jump rule782
      decide
    have one := simulate t ht (by omega) s
    have two := simulate (t+2) (by omega) (by omega) s'
    change cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
      (cell 782 t 3 3 = true → cell 782 t 4 3 = true) at f
    obtain ⟨l,m,d⟩ := f
    have q : ∀ a b k c e : Bool, (a = true ∨ b = true) →
        clearFrame (jump ⟨false,true,false,c,e⟩ a b k) :=
      fun a b k c e => normal false c e a b k (fun h => False.elim (Bool.false_ne_true h))
    by_cases pair : cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true
    · have nxt : clearFrame (view (t+2)) := by
        rw [one]
        unfold view
        rw [l,m]
        exact normal _ _ _ _ _ _ d pair
      change cell 782 (t+2) 3 2 = false ∧ cell 782 (t+2) 4 1 = true ∧
        cell 782 (t+2) 3 3 = false at nxt
      obtain ⟨l',m',d'⟩ := nxt
      have last : clearFrame (view (t+4)) := by
        rw [two]
        unfold view
        rw [l',m',d']
        exact q _ _ _ _ _ (r.1 (t+2) (by omega) (by omega))
      exact ⟨last.1, last.2.1, fun ht' => False.elim (Bool.false_ne_true
        (last.2.2.symm.trans ht'))⟩
    · have a : cell 782 t 4 3 = false := by
        cases ha : cell 782 t 4 3
        · rfl
        · exact False.elim (pair (Or.inl ha))
      have b : cell 782 t 5 2 = false := by
        cases hb : cell 782 t 5 2
        · rfl
        · exact False.elim (pair (Or.inr hb))
      have old : cell 782 t 3 3 = false := by
        cases he : cell 782 t 3 3
        · rfl
        · exact False.elim (pair (Or.inl (d he)))
      obtain ⟨a',a''⟩ := r.2 t ht ho a b
      have recov (h : cell 782 t 6 1 = false) := recover_pair t ht (by omega) s ⟨l,m,old⟩ a b h a'
      have nxt : view (t+2) = (true,cell 782 t 6 1,false,true,!(cell 782 t 6 1)) := by
        rw [one, a, b]
        unfold view
        rw [l,m,old]
        exact dropout _ _ _
      rw [two, nxt, a', a'']
      exact recoveryStep _ _ _ recov

  have clock (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1) (s : Track t)
      (protect : cell 782 t 1 0 = true → cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true) :
      Track (t+2) ∧ cell 782 (t+2) 1 0 = !(cell 782 t 1 0) := by
    have h := first t ht ho s
    have y : cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, cell_swap t 1 0, cell_swap t 2 1, s.2.2.2]
      cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl
    constructor
    · apply go (t+1) (by omega) h
      obtain ⟨e,p⟩ := innerPair t ht s
      rw [update_raw (t+1) 2 1]
      simp only [Int.reduceAdd, Int.reduceSub, h.2.2.1, h.2.2.2, e, p, y]
      cases u : cell 782 t 1 0
      · cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
      · obtain ⟨l,m⟩ := protect u
        rw [l,m]
        rfl
    · have n : cell 782 (t+1) 1 (-1) = cell 782 (t+1) 1 1 := cell_neg_j (t+1) 1 1
      rw [update_raw (t+1) 1 0]
      simp only [Int.reduceAdd, Int.reduceSub, h.2.2.1, originOn (t+1), n, y]
      cases cell 782 t 1 0 <;> cases cell 782 (t+1) 1 0 <;> rfl

  have initial :
      Track 29 ∧ cell 782 29 1 0 = true ∧ ready (view 29) (cell 782 29 4 3) := by
    have early (k : ℕ) (hk : 22 ≤ k) (hle : k ≤ 28) : Edge k ∧ Mid k := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨base,middle22⟩
      | succ k h ih =>
        obtain ⟨e,m⟩ := ih (by omega)
        exact ⟨advance k h e, move k e m (darkEarly k h (by omega))⟩
    obtain ⟨edge,mid⟩ := early 28 (by decide) le_rfl
    obtain ⟨j,a,b,_,p,q,u,l,d,c,_⟩ := seedCheckR2.1
    have z := darkEarly 28 (by decide) le_rfl
    have h4 : cell 782 28 4 0 = false := mid 4 (by decide) (by decide)
    have w : cell 782 28 1 (-1) = cell 782 28 1 1 := cell_neg_j 28 1 1
    have lamp : cell 782 29 2 1 = true := by
      rw [update_raw 28 2 1]
      simp only [Int.reduceAdd, Int.reduceSub, a, p, j, u, z]
      rfl
    simp only [ready, view]
    refine ⟨go 28 le_rfl ⟨edge,mid,z,a⟩ lamp,?_,?_,?_,?_⟩
    · rw [update_raw 28 1 0]
      simp only [Int.reduceAdd, Int.reduceSub, z, originOn 28, j, w]
      cases cell 782 28 1 0 <;> rfl
    · rw [update_raw 28 3 2]
      simp only [Int.reduceAdd, Int.reduceSub, l, c, u, d, p]
      rfl
    · rw [update_raw 28 4 1]
      simp only [Int.reduceAdd, Int.reduceSub, b, q, p, c, h4]
      rfl
    · rw [paired 28 3 3 (by decide), d]
      intro bad
      exact False.elim (Bool.false_ne_true bad)

  have fullCycle (t : ℕ) (ht : 29 ≤ t) (ho : t % 4 = 1)
      (s : Track t) (x : cell 782 t 1 0 = true) (f : ready (view t) (cell 782 t 4 3)) :
      (Track (t+4) ∧ cell 782 (t+4) 1 0 = true ∧ ready (view (t+4)) (cell 782 (t+4) 4 3)) ∧
      (Track (t+1) ∧ Track (t+2) ∧ Track (t+3)) := by
    obtain ⟨s',x'⟩ := clock t ht (by omega) s (fun _ => ⟨f.1,f.2.1⟩)
    rw [x] at x'
    have deny (bad : cell 782 (t+2) 1 0 = true) : False :=
      Bool.false_ne_true (x'.symm.trans bad)
    obtain ⟨s'',x''⟩ := clock (t+2) (by omega) (by omega) s' (fun bad => False.elim (deny bad))
    rw [x'] at x''
    exact ⟨⟨s'', x'', frameReturn t ht ho s s' f⟩,
      first t ht (by omega) s, s', first (t+2) (by omega) (by omega) s'⟩

  intro t ht
  have orbit (n : ℕ) : Track (29+4*n) ∧ cell 782 (29+4*n) 1 0 = true ∧
      ready (view (29+4*n)) (cell 782 (29+4*n) 4 3) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      rw [show 29+4*(n+1) = 29+4*n+4 by omega]
      exact (fullCycle (29+4*n) (by omega) (by omega) ih.1 ih.2.1 ih.2.2).1
  by_cases b : t = 28
  · subst t
    exact seedCheckR2.1.2.1
  let n := (t-29)/4
  have a := orbit n
  obtain ⟨s₁,s₂,s₃⟩ := (fullCycle (29+4*n) (by omega) (by omega) a.1 a.2.1 a.2.2).2
  have choices : t = 29+4*n ∨ t = 29+4*n+1 ∨ t = 29+4*n+2 ∨ t = 29+4*n+3 := by
    dsimp [n]
    omega
  rcases choices with h | h | h | h
  · rw [h]; exact a.1.2.2.2
  · rw [h]; exact s₁.2.2.2
  · rw [h]; exact s₂.2.2.2
  · rw [h]; exact s₃.2.2.2

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H1_R1.H2 := by
  intro ha hb t ht
  by_cases late : 28 ≤ t
  · exact tail_support inv_base inv_step mid_step mid_base ⟨ha,hb⟩ t late
  · obtain ⟨a,rfl⟩ : ∃ a : ℕ, t = 26+a := ⟨t-26,by omega⟩
    exact seedCheckR2.2.2 ⟨a,by omega⟩

end OMA.R_oeis_a284027_R2_H1_R1_H2_R2
