import OMAReductions.R_oeis_a284027_R2_H2_R1

-- Credit: @AvPrince26
-- Reduction oeis-a284027.R2.H2.R1.H2.R2 of oeis-a284027.R2.H2.R1.H2
-- Source: https://oeis.org/A284027
-- Uses the grid and moving axis certificates of @qu1r0ra as carried
-- into R2 by @eskrishnaram-ai.

namespace OMA.R_oeis_a284027_R2_H2_R1_H2_R2
open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

/- Two possible synchronization events at five exterior cells.
Observe the nine-cell block at t = 28, with 21, 41 and 52 on (the
two digits are the coordinates). Only simultaneous activity of 62 and
53 can destroy it while the axis remains dark. The boundary test below
is exact for persistence of 52. Persistence is sufficient for the
disjunction asked in this branch. -/

/-- The five inputs cannot all be off at an odd update. -/
def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
    ¬ (cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false ∧ cell 782 t 6 3 = false ∧
       cell 782 t 5 4 = false ∧ cell 782 t 4 3 = false)

/-- The five inputs cannot all be on at an odd update. -/
def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
    ¬ (cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true ∧ cell 782 t 6 3 = true ∧
       cell 782 t 5 4 = true ∧ cell 782 t 4 3 = true)

private theorem update_raw (t : ℕ) (i j : ℤ) :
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

set_option maxHeartbeats 1000000 in
/-- Digits denote the coordinates in the reflected octant. With the intervening
axis dark, the outputs are listed in order 21, 41, 52, 31, 51, 22, 32, 33, 42.
The two inputs 62 and 53 need only avoid being ON together. -/
theorem gate_step (a11 a61 a43 a53 a62 : Bool)
    (safe : ¬ (a62 = true ∧ a53 = true)) :
    let gate (c e w n s : Bool) : Bool :=
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    gate true false a11 false false = true ∧
    gate true false false false false = true ∧
    gate true a62 false a53 false = true ∧
    gate false true true false false = false ∧
    gate false a61 true true false = false ∧
    gate false false true false true = false ∧
    gate false false false false false = false ∧
    gate false a43 false a43 false = false ∧
    gate false true false a43 true = false := by
  revert a11 a61 a43 a53 a62
  decide

set_option maxHeartbeats 2000000 in
/-- When 52 is ON, the two outputs 62 and 53 are both ON exactly when
the five inputs 61, 72, 63, 54, 43 agree. The two triples share 63. -/
theorem gate_pair (a62 a53 a61 a72 a63 a54 a43 : Bool) :
    let gate (c e w n s : Bool) : Bool :=
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    (gate a62 a72 true a63 a61 = true ∧ gate a53 a63 a43 a54 true = true) ↔
      a61 = a72 ∧ a72 = a63 ∧ a63 = a54 ∧ a54 = a43 := by
  revert a62 a53 a61 a72 a63 a54 a43
  decide

private theorem pair_iff (t : ℕ) (h : cell 782 t 5 2 = true) :
    (cell 782 (t+1) 6 2 = true ∧ cell 782 (t+1) 5 3 = true) ↔
      cell 782 t 6 1 = cell 782 t 7 2 ∧ cell 782 t 7 2 = cell 782 t 6 3 ∧
      cell 782 t 6 3 = cell 782 t 5 4 ∧ cell 782 t 5 4 = cell 782 t 4 3 := by
  simp only [update_raw, Int.reduceAdd, Int.reduceSub, h]
  exact gate_pair (cell 782 t 6 2) (cell 782 t 5 3) (cell 782 t 6 1)
    (cell 782 t 7 2) (cell 782 t 6 3) (cell 782 t 5 4) (cell 782 t 4 3)

private theorem close_step (t : ℕ) (ht : 28 ≤ t)
    (mid : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) (dark : cell 782 t 2 0 = false)
    (state : cell 782 t 2 1 = true ∧ cell 782 t 4 1 = true ∧ cell 782 t 5 2 = true ∧
      cell 782 t 3 1 = false ∧ cell 782 t 5 1 = false ∧ cell 782 t 2 2 = false ∧
      cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 2 = false)
    (ok : ¬ (cell 782 t 6 2 = true ∧ cell 782 t 5 3 = true)) :
    cell 782 (t+1) 2 0 = false ∧
      cell 782 (t+1) 2 1 = true ∧ cell 782 (t+1) 4 1 = true ∧ cell 782 (t+1) 5 2 = true ∧
      cell 782 (t+1) 3 1 = false ∧ cell 782 (t+1) 5 1 = false ∧ cell 782 (t+1) 2 2 = false ∧
      cell 782 (t+1) 3 2 = false ∧ cell 782 (t+1) 3 3 = false ∧ cell 782 (t+1) 4 2 = false := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := state
  have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
  have p : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
  have q : cell 782 t 2 3 = cell 782 t 3 2 := cell_swap t 3 2
  have r : cell 782 t 3 4 = cell 782 t 4 3 := cell_swap t 4 3
  have m3 : cell 782 t 3 0 = false := mid 3 (by decide) (by omega)
  have m4 : cell 782 t 4 0 = false := mid 4 (by decide) (by omega)
  have m5 : cell 782 t 5 0 = false := mid 5 (by decide) (by omega)
  constructor
  · simp only [update_raw, Int.reduceAdd, Int.reduceSub, dark, m3, n, a]
    cases cell 782 t 1 0 <;> rfl
  · simp only [update_raw, Int.reduceAdd, Int.reduceSub, p, q, r, dark,
      m3, m4, m5, a, b, c, d, e, f, g, h, i]
    exact gate_step (cell 782 t 1 1) (cell 782 t 6 1) (cell 782 t 4 3)
      (cell 782 t 5 3) (cell 782 t 6 2) ok

private theorem forced_safe (t : ℕ) (a : cell 782 t 5 1 = false)
    (b : cell 782 t 4 2 = false) (h : cell 782 (t+1) 5 2 = true) :
    ¬ (cell 782 t 6 2 = true ∧ cell 782 t 5 3 = true) := by
  rintro ⟨u,v⟩
  simp only [update_raw, Int.reduceAdd, Int.reduceSub, a, b, u, v] at h
  cases e : cell 782 t 5 2 <;> rw [e] at h <;> contradiction

/- The ancestors of the eleven sites at time 28 all lie at distance at
   most 14 from the origin at time 22. Check a shrinking diamond, storing
   the value at (x,y) with 0 ≤ y ≤ x in bit 15*y+x. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem seedCheckR2 :
    (cell 782 28 2 1 = true ∧ cell 782 28 4 1 = true ∧ cell 782 28 5 2 = true ∧
    cell 782 28 3 1 = false ∧ cell 782 28 5 1 = false ∧ cell 782 28 2 2 = false ∧
    cell 782 28 3 2 = false ∧ cell 782 28 3 3 = false ∧ cell 782 28 4 2 = false ∧
    cell 782 28 6 2 = false ∧ cell 782 28 5 3 = false) ∧
    ∀ a : Fin 7, cell 782 (22+a.val) 2 0 = false := by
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
    rw [finalRow 2 1 (by decide),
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
  · have check : ∀ a : Fin 7, read a.val 2 0 = false := by
      unfold read masks
      decide
    intro a
    rw [ev a.val (by omega) 2 0 (by omega)]
    exact check a

theorem seed28 :
    cell 782 28 2 1 = true ∧ cell 782 28 4 1 = true ∧ cell 782 28 5 2 = true ∧
    cell 782 28 3 1 = false ∧ cell 782 28 5 1 = false ∧ cell 782 28 2 2 = false ∧
    cell 782 28 3 2 = false ∧ cell 782 28 3 3 = false ∧ cell 782 28 4 2 = false ∧
    cell 782 28 6 2 = false ∧ cell 782 28 5 3 = false :=
  seedCheckR2.1

theorem darkEarly : ∀ t : ℕ, 22 ≤ t → t ≤ 28 → cell 782 t 2 0 = false := by
  intro t lo hi
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, t = 22+r := ⟨t-22,by omega⟩
  exact seedCheckR2.2 ⟨r,by omega⟩

private theorem safe_next (ha : H1) (hb : H2) (t : ℕ) (ht : 28 ≤ t)
    (h : cell 782 t 5 2 = true) (h0 : ¬ (cell 782 t 6 2 = true ∧ cell 782 t 5 3 = true)) :
    ¬ (cell 782 (t+1) 6 2 = true ∧ cell 782 (t+1) 5 3 = true) := by
  by_cases ho : t % 2 = 1
  · intro hp
    obtain ⟨p,q,r,s⟩ := (pair_iff t h).mp hp
    cases u : cell 782 t 6 1
    · exact ha t (by omega) ho ⟨u,p.symm.trans u,q.symm.trans (p.symm.trans u),
        r.symm.trans (q.symm.trans (p.symm.trans u)),
        s.symm.trans (r.symm.trans (q.symm.trans (p.symm.trans u)))⟩
    · exact hb t (by omega) ho ⟨u,p.symm.trans u,q.symm.trans (p.symm.trans u),
        r.symm.trans (q.symm.trans (p.symm.trans u)),
        s.symm.trans (r.symm.trans (q.symm.trans (p.symm.trans u)))⟩
  · rw [paired t 6 2 (by omega), paired t 5 3 (by omega)]
    exact h0

private theorem orbit {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false)
    (assum : (∀ t : ℕ, 28 ≤ t → cell 782 t 5 2 = true) ∨ (H1 ∧ H2))
    (t : ℕ) (ht : 28 ≤ t) :
    Edge t ∧ (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) ∧ cell 782 t 2 0 = false ∧
      (cell 782 t 2 1 = true ∧ cell 782 t 4 1 = true ∧ cell 782 t 5 2 = true ∧
      cell 782 t 3 1 = false ∧ cell 782 t 5 1 = false ∧ cell 782 t 2 2 = false ∧
      cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false ∧ cell 782 t 4 2 = false) ∧ ¬ (cell 782 t 6 2 = true ∧ cell 782 t 5 3 = true) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have early (k : ℕ) (hk : 22 ≤ k) (hle : k ≤ 28) :
        Edge k ∧ (∀ x : ℕ, 3 ≤ x → x + 17 ≤ k + 1 → cell 782 k x 0 = false) := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨base, middle22⟩
      | succ k h ih =>
        obtain ⟨e,m⟩ := ih (by omega)
        exact ⟨advance k h e, move k e m (darkEarly k h (by omega))⟩
    obtain ⟨e,m⟩ := early 28 (by decide) le_rfl
    obtain ⟨a,b,c,d,f,g,h,i,j,p,_⟩ := seed28
    exact ⟨e,m,darkEarly 28 (by decide) le_rfl,⟨a,b,c,d,f,g,h,i,j⟩,
      fun z => Bool.false_ne_true (p.symm.trans z.1)⟩
  | succ t ht ih =>
    obtain ⟨e,m,d,h,ok⟩ := ih
    obtain ⟨d',h'⟩ := close_step t ht m d h ok
    refine ⟨advance t (by omega) e, move t e m d, d', h', ?_⟩
    rcases assum with always | ⟨a,b⟩
    · exact forced_safe (t+1) h'.2.2.2.2.1 h'.2.2.2.2.2.2.2.2
        (always (t+1+1) (by omega))
    · exact safe_next a b t ht h.2.2.1 ok

/-- Excluding both monochromatic patterns is equivalent to keeping 52 on,
even though the requested disjunction also allows 43 as a substitute. -/
theorem persistent_iff :
    (∀ t : ℕ, 28 ≤ t → cell 782 t 5 2 = true) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have nonmono (t : ℕ) (ht : 29 ≤ t) (v : Bool)
        (bad : cell 782 t 6 1 = v ∧ cell 782 t 7 2 = v ∧ cell 782 t 6 3 = v ∧
          cell 782 t 5 4 = v ∧ cell 782 t 4 3 = v) : False := by
      obtain ⟨_,_,_,_,ok⟩ := orbit inv_base inv_step mid_step mid_base (Or.inl h)
        (t+1) (by omega)
      apply ok
      apply (pair_iff t (h t (by omega))).mpr
      obtain ⟨a,b,c,d,e⟩ := bad
      exact ⟨a.trans b.symm, b.trans c.symm, c.trans d.symm, d.trans e.symm⟩
    exact ⟨fun t ht _ => nonmono t ht false, fun t ht _ => nonmono t ht true⟩
  · intro h t ht
    obtain ⟨_,_,_,s,_⟩ := orbit inv_base inv_step mid_step mid_base (Or.inr h) t ht
    exact s.2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H2_R1.H2 := by
  intro ha hb t ht
  exact Or.inl (persistent_iff.mpr ⟨ha,hb⟩ t (by omega))

end OMA.R_oeis_a284027_R2_H2_R1_H2_R2
