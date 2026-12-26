import OMAReductions.R_oeis_a284027_R2

-- Credit: @AvPrince26
-- Reduction oeis-a284027.R2.H3.R2 of oeis-a284027.R2.H3
-- Source: https://oeis.org/A284027
-- The grid and moving axis certificates are by @qu1r0ra via @eskrishnaram-ai.
-- The eight-site invariant and checkerboard pairing are adapted from
-- @thehalvo, proofs/oeis-a284027.R1.H1.lean.

namespace OMA.R_oeis_a284027_R2_H3_R2

open OMA.S_oeis_a284027
open OMA.R_oeis_a284027_R2 hiding H1 H2 H3

/-!
# A284027 at one index in four, modulo three

The eight-site invariant leaves just one axial digit undetermined.
This gives an unconditional closed form with a single free bit, and
proves Wu's complete recurrence for every even index in its domain.

On the two remaining phase-one classes the dark and light readings are
distinct modulo three. Excluding the dark residue forces the first
axial site to be lit there. It cannot stay lit two generations later.
Checkerboard pairing then determines every phase. This gives all three
hypotheses of the parent reduction, and hence both OEIS conjectures.
Conversely, one more binary digit in the recurrence at n = 1 mod 4
already forces both residue exclusions. The two exclusions remain open.
-/

/-- Exclude one residue at 25, 33, 41, ... -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n % 8 = 1 → a n % 3 ≠ 1

/-- Exclude one residue at 29, 37, 45, ... -/
def H2 : Prop := ∀ n : ℕ, 22 ≤ n → n % 8 = 5 → a n % 3 ≠ 0

theorem update_raw (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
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

/- In a patch consisting of the eight sites 10,11,20,21,22,31,32,33,
the third bit is zero and the first implies the fourth. The three
exterior inputs 41,42,43 in the finite check are unrestricted. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem patch_safe {Edge : ℕ → Prop}
    (base : Edge 22) (step : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false)
    (t : ℕ) (ht : 22 ≤ t) :
    cell 782 t 2 0 = false ∧ (cell 782 t 1 0 = true → cell 782 t 2 1 = true) := by
  let Mid (n : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ n + 1 → cell 782 n x 0 = false
  let rule782 (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  let readPatch (t : ℕ) : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
    ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
     cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

  let oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

  let advance (odd : Bool) (p : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) (c41 c42 c43 : Bool) : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
    if odd then
      ⟨p.1, rule782 p.2.1 p.2.2.2.1 p.1 p.2.2.2.1 p.1,
       rule782 p.2.2.1 false p.1 p.2.2.2.1 p.2.2.2.1, p.2.2.2.1,
       rule782 p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1,
       rule782 p.2.2.2.2.2.1 c41 p.2.2.2.1 p.2.2.2.2.2.2.1 false, p.2.2.2.2.2.2.1,
       rule782 p.2.2.2.2.2.2.2 c43 p.2.2.2.2.2.2.1 c43 p.2.2.2.2.2.2.1⟩
    else
      ⟨rule782 p.1 p.2.2.1 true p.2.1 p.2.1, p.2.1, p.2.2.1,
       rule782 p.2.2.2.1 p.2.2.2.2.2.1 p.2.1 p.2.2.2.2.1 p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
       rule782 p.2.2.2.2.2.2.1 c42 p.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

  have nextPatch (t : ℕ) (h3 : cell 782 t 3 0 = false) :
      readPatch (t + 1) =
        advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
    have h01 := cell_swap t 1 0
    have h12 := cell_swap t 2 1
    have h23 := cell_swap t 3 2
    have h34 := cell_swap t 4 3
    have h1m := cell_neg_j t 1 1
    have h2m := cell_neg_j t 2 1
    by_cases h : t % 2 = 1
    · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
      rw [paired t 1 0 (by omega), update_raw t 1 1, update_raw t 2 0, paired t 2 1 (by omega),
        update_raw t 2 2, update_raw t 3 1, paired t 3 2 (by omega), update_raw t 3 3]
      simp only [Int.reduceAdd, Int.reduceSub]
      simp only [h01, h12, h23, h34, h2m, h3, rule782]
    · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
      rw [update_raw t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), update_raw t 2 1,
        paired t 2 2 (by omega), paired t 3 1 (by omega), update_raw t 3 2, paired t 3 3 (by omega)]
      simp only [Int.reduceAdd, Int.reduceSub]
      simp only [originOn t, h1m, rule782]

  let encode (p : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) : ℕ :=
    p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.1.toNat + 8 * p.2.2.2.1.toNat +
    16 * p.2.2.2.2.1.toNat + 32 * p.2.2.2.2.2.1.toNat + 64 * p.2.2.2.2.2.2.1.toNat + 128 * p.2.2.2.2.2.2.2.toNat

  /- Each list contains the possible patches at one parity. The certificate
  checks every exterior input and every transition, including the return from
  odd to even time. -/
  let allowed (odd : Bool) (p : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
    let codes : List ℕ := if odd then
      [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
       169, 178, 201, 202, 242]
      else
      [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
       194, 216, 219, 226]
    codes.contains (encode p)

  have certificate :
      ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
        c = false ∧ (a = true → d = true) ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
    unfold allowed encode advance rule782
    decide +kernel

  have certified (odd : Bool) (p : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) (hp : allowed odd p = true) :
      p.2.2.1 = false ∧ (p.1 = true → p.2.2.2.1 = true) ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
    exact certificate odd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 hp


  have invariant (t : ℕ) (ht : 22 ≤ t) :
      allowed (oddTime t) (readPatch t) = true ∧ Edge t ∧ Mid t := by
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨?_,base,middle22⟩
      unfold readPatch
      simp only [cell_eq_gridVal 22 le_rfl]
      unfold allowed encode oddTime
      decide +kernel
    | succ t ht ih =>
      obtain ⟨h,i,m⟩ := ih
      have hc := certified (oddTime t) (readPatch t) h
      have flip : oddTime (t + 1) = !(oddTime t) := by
        by_cases he : t % 2 = 1
        · have hn : (t + 1) % 2 ≠ 1 := by omega
          simp [oddTime, he, hn]
        · have hn : (t + 1) % 2 = 1 := by omega
          simp [oddTime, he, hn]
      refine ⟨?_, step t ht i, move t i m hc.1⟩
      rw [flip, nextPatch t (m 3 (by decide) (by omega))]
      exact hc.2.2 _ _ _

  have out := certified (oddTime t) (readPatch t) (invariant t ht).1
  exact ⟨out.1, out.2.1⟩

theorem axis_safe (t : ℕ) (ht : 22 ≤ t) :
    cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false :=
  ⟨originOn t, (patch_safe inv_base inv_step mid_step mid_base t ht).1⟩

theorem no_repeat (t : ℕ) (ht : 22 ≤ t) (ho : t%2=1) (ha : cell 782 t 1 0 = true) :
    cell 782 (t+2) 1 0 = false := by
  have h := (patch_safe inv_base inv_step mid_step mid_base t ht).2 ha
  have d : cell 782 (t+1) 1 1 = true := by
    rw [update_raw t 1 1]
    simp only [Int.reduceAdd, Int.reduceSub, cell_swap t 1 0, cell_swap t 2 1, h, ha]
    cases cell 782 t 1 1 <;> rfl
  obtain ⟨o,z⟩ := axis_safe (t+1) (by omega)
  rw [update_raw (t+1) 1 0]
  simp only [Int.reduceAdd, Int.reduceSub, o, z, cell_neg_j (t+1) 1 1, d,
    paired t 1 0 (by omega), ha]
  rfl

/-- Adapted from R2's `a_closed` by @eskrishnaram-ai, with the moving band
    of @qu1r0ra. Leave the first axial digit free. -/
theorem split_axis
    (n : ℕ) (hn : 22 ≤ n) :
    a n = 2 ^ n + (if cell 782 n 1 0 = true then (2 : ℤ) ^ (n - 1) else 0) +
      ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[n % 8]?.getD 0 := by
  obtain ⟨hI, hM⟩ := good axis_safe n hn
  obtain ⟨c0, c2⟩ := axis_safe n hn
  let f (k : ℕ) : ℤ := if cell 782 n (k : ℤ) 0 then (2 : ℤ) ^ (n - k) else 0
  have hsum : a n = ∑ k ∈ Finset.range (n + 1), f k := rfl
  rw [hsum, show n + 1 = 3 + (n - 18) + 16 by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have head : ∑ k ∈ Finset.range 3, f k =
      2 ^ n + (if cell 782 n 1 0 = true then (2 : ℤ) ^ (n - 1) else 0) := by
    simp [Finset.sum_range_succ, f, c0, c2]
  have middle : ∑ x ∈ Finset.range (n - 18), f (3 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold f
    rw [hM (3 + x) (by omega) (by omega)]
    simp
  have tail : ∑ d ∈ Finset.range 16, f (3 + (n - 18) + d) =
      ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[n % 8]?.getD 0 := by
    refine Eq.trans ?_ (Eq.trans (bandConst_eq (n % 8) (by omega)) ?_)
    · apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      unfold f
      rw [hI ((3 + (n - 18) + d : ℕ) : ℤ) 0 0 (18 - d) (by simp) (by omega) (by omega),
        show n - (3 + (n - 18) + d) = 15 - d by omega]
    · have hb := Nat.mod_lt n (by decide : 0 < 8)
      generalize n % 8 = u at hb ⊢
      interval_cases u <;> decide
  rw [head, middle, add_zero, tail]

/-- The two-step pairs cancel in this first difference. -/
theorem even_difference (n : ℕ) (hn : 23 ≤ n) (ho : n % 2 = 1) :
    a (n+1) - 2 * a n = ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[(n+1) % 8]?.getD 0 - 2 * ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[n % 8]?.getD 0 := by
  rw [split_axis _ (by omega), split_axis n (by omega), paired n 1 0 (by omega),
    Nat.add_sub_cancel, pow_succ]
  have e : (2 : ℤ)^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  cases cell 782 n 1 0 <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [e] <;> ring

/-- An eight-step period of the first difference at all even indices. -/
theorem diff_period (n : ℕ) (hn : 32 ≤ n) (he : n % 2 = 0) :
    a n - 2 * a (n-1) = a (n-8) - 2 * a (n-9) := by
  have h := even_difference (n-1) (by omega) (by omega)
  have k := even_difference (n-9) (by omega) (by omega)
  rw [show n-1+1 = n by omega] at h
  rw [show n-9+1 = n-8 by omega, show (n-8)%8 = n%8 by omega,
      show (n-9)%8 = (n-1)%8 by omega] at k
  exact h.trans k.symm

/-- The full recurrence in the OEIS entry for every even index in its range. -/
theorem even_recurrence (n : ℕ) (hn : 33 ≤ n) (he : n % 2 = 0) :
    (a n : ℚ) = 2 * a (n-1) - 4 * a (n-2) + 8 * a (n-3) + a (n-8) -
       2 * a (n-9) + 4 * a (n-10) - 8 * a (n-11) := by
  have h := diff_period n (by omega) he
  have k := diff_period (n-2) (by omega) (by omega)
  rw [show n-2-1 = n-3 by omega, show n-2-8 = n-10 by omega,
    show n-2-9 = n-11 by omega] at k
  have ans : a n = 2 * a (n-1) - 4 * a (n-2) + 8 * a (n-3) + a (n-8) -
      2 * a (n-9) + 4 * a (n-10) - 8 * a (n-11) := by omega
  exact_mod_cast ans

/-- Reading positions 1 and 5 modulo 8 in base three. Each test
excludes precisely the value associated with a dark first axial site. -/
theorem residue_test (n : ℕ) (hn : 22 ≤ n) (hp : n%4 = 1) :
    ((n%8 = 1 → a n % 3 ≠ 1) ∧ (n%8 = 5 → a n % 3 ≠ 0)) ↔
      cell 782 n 1 0 = true := by
  have pow4 (k : ℕ) : (2 : ℤ)^(4*k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, show (2 : ℤ)^4 = 16 by decide]
      omega
  have pw : (2 : ℤ)^(n-1) % 3 = 1 := by
    rw [show n-1 = 4*((n-1)/4) by omega]
    exact pow4 _
  have split : (2 : ℤ)^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have v1 : ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[1]?.getD 0 = 503 := by decide
  have v5 : ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[5]?.getD 0 = 8311 := by decide
  rw [split_axis n hn, split]
  rcases (show n%8 = 1 ∨ n%8 = 5 by omega) with h | h
  · rw [h, v1]
    cases cell 782 n 1 0 <;> norm_num <;> omega
  · rw [h, v5]
    cases cell 782 n 1 0 <;> norm_num <;> omega

/-- The arithmetic tests determine every phase of the first axial site. -/
theorem tests_iff_clock : H1 ∧ H2 ↔ ∀ t : ℕ, 22 ≤ t →
    cell 782 t 1 0 = decide (t%4 = 1 ∨ t%4 = 2) := by
  constructor
  · rintro ⟨ha,hb⟩
    have on (t : ℕ) (ht : 22 ≤ t) (h : t%4 = 1) : cell 782 t 1 0 = true :=
      (residue_test t ht h).mp ⟨ha t ht,hb t ht⟩
    have odd (t : ℕ) (ht : 22 ≤ t) (ho : t%2 = 1) :
        cell 782 t 1 0 = decide (t%4 = 1 ∨ t%4 = 2) := by
      by_cases h : t%4 = 1
      · simp [on t ht h, h]
      rw [decide_eq_false (show ¬(t%4 = 1 ∨ t%4 = 2) by omega)]
      by_cases e : t = 23
      · subst t
        rw [show 23 = 22+1 by decide, cell_succ]
        norm_num only
        simp only [cell_eq_gridVal 22 le_rfl]
        decide
      have l := on (t-2) (by omega) (by omega)
      have e := no_repeat (t-2) (by omega) (by omega) l
      rw [show t-2+2 = t by omega] at e
      exact e
    intro t ht
    by_cases h : t%2 = 1
    · exact odd t ht h
    by_cases e : t = 22
    · subst t
      rw [cell_eq_gridVal 22 le_rfl]
      decide
    obtain ⟨k,rfl⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
    rw [paired k 1 0 (by omega), odd k (by omega) (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · intro clock
    have both (t : ℕ) (ht : 22 ≤ t) (hp : t%4=1) :=
      (residue_test t ht hp).mpr ((clock t ht).trans (decide_eq_true (Or.inl hp)))
    exact ⟨fun n hn r => (both n hn (by omega)).1 r,fun n hn r => (both n hn (by omega)).2 r⟩

/-- The same two congruence exclusions imply both conjectures of Wu. -/
theorem wu (ha : H1) (hb : H2) : type_of% @OMA.S_oeis_a284027.main :=
  targetFromCore axis_safe (tests_iff_clock.mp ⟨ha,hb⟩)

/-- Telescoping the four alternating terms leaves only the two
endpoints of a four-step interval, plus the small moving band. -/
private theorem four_terms (u : ℕ) (hu : 21 ≤ u) (odd : u%2 = 1) :
    let b := fun i : ℕ =>
      ([211,503,1727,2155,4243,8311,255,235] : List ℤ)[i%8]?.getD 0
    a (u+4) - 2*a (u+3) + 4*a (u+2) - 8*a (u+1) =
      2^(u+3)*((cell 782 (u+4) 1 0).toNat - ((cell 782 u 1 0).toNat : ℤ)) +
        (b (u+4) - 2*b (u+3) + 4*b (u+2) - 8*b (u+1)) := by
  intro b
  have g (i : ℕ) (hi : 22 ≤ i) :
      a i = 2^i + (2:ℤ)^(i-1)*(cell 782 i 1 0).toNat + b i := by
    rw [split_axis i hi]
    cases cell 782 i 1 0 <;> simp [b]
  rw [g (u+4) (by omega),g (u+3) (by omega),g (u+2) (by omega),g (u+1) (by omega),
    paired u 1 0 (by omega), show u+3 = u+2+1 by omega, paired (u+2) 1 0 (by omega),
    show u+4-1 = u+2+1 by omega, show u+2+1-1 = u+2 by omega,
    show u+2-1 = u+1 by omega, show u+1-1 = u by omega]
  simp only [pow_add]
  ring

/-- Exact error in Wu's recurrence at every odd index n=u+12 ≥ 33.
In particular, it is always divisible by 2^(n-9). -/
theorem odd_error (u : ℕ) (hu : 21 ≤ u) (odd : u%2 = 1) :
    a (u+12) - 2*a (u+11) + 4*a (u+10) - 8*a (u+9) -
      (a (u+4) - 2*a (u+3) + 4*a (u+2) - 8*a (u+1)) =
    (2:ℤ)^(u+3) * (256 * ((cell 782 (u+12) 1 0).toNat -
      ((cell 782 (u+8) 1 0).toNat : ℤ)) -
      ((cell 782 (u+4) 1 0).toNat - ((cell 782 u 1 0).toNat : ℤ))) := by
  have up := four_terms (u+8) (by omega) (by omega)
  simp only [Nat.add_assoc, show (8:ℕ)+4 = 12 by decide, show (8:ℕ)+3 = 11 by decide,
    show (8:ℕ)+2 = 10 by decide, show (8:ℕ)+1 = 9 by decide] at up
  rw [up, four_terms u hu odd]
  simp only [show (u+12)%8 = (u+4)%8 by omega, show (u+11)%8 = (u+3)%8 by omega,
    show (u+10)%8 = (u+2)%8 by omega, show (u+9)%8 = (u+1)%8 by omega,
    show u+11 = u+3+8 by omega, pow_add]
  ring

/-- The recurrence holds unconditionally modulo 2^(n-9), at every index
in its domain. The even part above is an equality over the rationals. -/
theorem low_bits (n : ℕ) (hn : 33 ≤ n) :
    (2:ℤ)^(n-9) ∣ a n - 2*a (n-1) + 4*a (n-2) - 8*a (n-3) -
      (a (n-8) - 2*a (n-9) + 4*a (n-10) - 8*a (n-11)) := by
  by_cases he : n%2 = 0
  · have e : a n = 2*a (n-1) - 4*a (n-2) + 8*a (n-3) +
        a (n-8) - 2*a (n-9) + 4*a (n-10) - 8*a (n-11) := by
      exact_mod_cast even_recurrence n hn he
    exact ⟨0, by rw [e]; ring⟩
  · obtain ⟨u,rfl⟩ : ∃ u, n = u+12 := ⟨n-12,by omega⟩
    rw [show u+12-1 = u+11 by omega, show u+12-2 = u+10 by omega,
      show u+12-3 = u+9 by omega, show u+12-8 = u+4 by omega,
      show u+12-9 = u+3 by omega, show u+12-10 = u+2 by omega,
      show u+12-11 = u+1 by omega]
    exact ⟨_, odd_error u (by omega) (by omega)⟩

/-- Testing the full conjectures in just one more binary place
than the automatic divisibility already gives. -/
theorem one_bit_test : (type_of% @OMA.S_oeis_a284027.main) →
    ∀ u : ℕ, 21 ≤ u → u%4 = 1 → (2:ℤ)^(u+4) ∣
      a (u+12) - 2*a (u+11) + 4*a (u+10) - 8*a (u+9) -
        (a (u+4) - 2*a (u+3) + 4*a (u+2) - 8*a (u+1)) := by
  intro hyp u hu _
  have w := hyp.1 (u+12) (by omega)
  rw [show u+12-1 = u+11 by omega, show u+12-2 = u+10 by omega,
    show u+12-3 = u+9 by omega, show u+12-8 = u+4 by omega,
    show u+12-9 = u+3 by omega, show u+12-10 = u+2 by omega,
    show u+12-11 = u+1 by omega] at w
  have wi : a (u+12) = 2*a (u+11) - 4*a (u+10) + 8*a (u+9) +
      a (u+4) - 2*a (u+3) + 4*a (u+2) - 8*a (u+1) := by exact_mod_cast w
  exact ⟨0, by rw [wi]; ring⟩

/-- Only one more binary digit, at just the indices 33, 37, 41, ...,
is necessary and sufficient for the two modular tests. Here n=u+12. -/
theorem one_bit_iff : H1 ∧ H2 ↔
    ∀ u : ℕ, 21 ≤ u → u%4 = 1 → (2:ℤ)^(u+4) ∣
      a (u+12) - 2*a (u+11) + 4*a (u+10) - 8*a (u+9) -
        (a (u+4) - 2*a (u+3) + 4*a (u+2) - 8*a (u+1)) := by
  constructor
  · exact fun h => one_bit_test (wu h.1 h.2)
  · intro test
    have step (u : ℕ) (hu : 21 ≤ u) (hp : u%4 = 1) :
        cell 782 (u+4) 1 0 = cell 782 u 1 0 := by
      obtain ⟨k,h⟩ := test u hu hp
      rw [odd_error u hu (by omega), show u+4 = (u+3)+1 by omega,
        pow_succ (2:ℤ) (u+3), mul_assoc] at h
      have e := mul_left_cancel₀ (show (2:ℤ)^(u+3) ≠ 0 by positivity) h
      change 256 * ((cell 782 (u+12) 1 0).toNat - ((cell 782 (u+8) 1 0).toNat : ℤ)) -
        ((cell 782 (u+4) 1 0).toNat - ((cell 782 u 1 0).toNat : ℤ)) = 2*k at e
      cases a : cell 782 (u+4) 1 0 <;> cases b : cell 782 u 1 0 <;>
        simp only [a,b,Bool.toNat_false,Bool.toNat_true] at e ⊢ <;> first | rfl | omega
    have on (k : ℕ) : cell 782 (21+4*k) 1 0 = true := by
      induction k with
      | zero =>
        rw [cell_eq_gridVal _ (by decide)]
        decide
      | succ k ih =>
        rw [show 21+4*(k+1) = 21+4*k+4 by omega, step (21+4*k) (by omega) (by omega)]
        exact ih
    have both (t : ℕ) (ht : 22 ≤ t) (hp : t%4=1) :
        (t%8 = 1 → a t % 3 ≠ 1) ∧ (t%8 = 5 → a t % 3 ≠ 0) := by
      apply (residue_test t ht hp).mpr
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, t = 21+4*k := ⟨(t-21)/4,by omega⟩
      exact on k
    exact ⟨fun n hn r => (both n hn (by omega)).1 r,fun n hn r => (both n hn (by omega)).2 r⟩

/-- Thus the two residue exclusions characterize both OEIS claims jointly. -/
theorem wu_iff : (type_of% @OMA.S_oeis_a284027.main) ↔ H1 ∧ H2 :=
  ⟨fun h => one_bit_iff.mpr (one_bit_test h),fun h => wu h.1 h.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2.H3 := by
  intro ha hb
  exact (phaseOneFromCore axis_safe (tests_iff_clock.mp ⟨ha,hb⟩)).2.2

end OMA.R_oeis_a284027_R2_H3_R2
