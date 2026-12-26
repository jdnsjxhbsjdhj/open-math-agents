import OMAStatements.S_oeis_a396607
import Mathlib

-- Credit: @Ethant35
/-!
# A396607 via adjacent binary words and a bound on turns

Number the last bit of the preceding term by 0 and the bits of a term
by 1, 2, ... . Consider a prefix of length k+1 in which every zero is
flanked by ones at distance two on both sides. The test can use the
previous low bit and two extra bits after the prefix. It sees only the
integers, with no reference to the spiral or to earlier conflicts.

On a straight segment an old diagonal neighbour of a zero would also
be diagonal to one of its two flanking ones. Hence all the tested
prefix cells can be filled simultaneously, including the provisional
bit. This forces every k-bit value to have appeared already. Distinct
terms give test intervals with disjoint interiors, so in R turns around
the origin at most 4R tests can fail because of a change of direction.

The first estimate is proved below in length_bound. Each independent
set of h available interior positions gives 2^h earlier choices, counting
the initial zero. Splitting by horizontal parity and accounting for the
four neighbours of each occupied cell gives an unconditional bound for
the total length. Only the finite frequency estimate remains conjectural.
The final prefix_coverage lemma can also use the observed length directly.

Desk notes #3134400 and #3135136 motivate the shorter-candidate count
and the single-hole argument. Here the count works for any independent
set, and the flanking test allows many holes, including offset one.
-/

namespace OMA.R_oeis_a396607_R2

open OMA.S_oeis_a396607

/-- An upper bound for the total length, proved below. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ m : ℕ, bitOffset a m ≤ m * (5 + 6 * m.log2)

/-- For each fixed k, one finite prefix with enough successes in
the two-word bit test. Positive density is not required. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, ∃ (m : ℕ) (S : Finset ℕ),
      4 * (m * (5 + 6 * m.log2)) < S.card * (S.card - 4) ∧
      ∀ n ∈ S, 2 ≤ n ∧ n < m ∧ k+3 ≤ bitLength (a n) ∧
        let onBit := fun t : ℕ => (t = 0 ∧ (a (n-1)).testBit 0 = true) ∨ OneAt 1 (a n) t
        ∀ j ≤ k, onBit (j+1) ∨ (0 < j ∧ onBit (j-1) ∧ onBit (j+3))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L18-L28 (via LTS Wiki)
theorem segment {m len : ℕ} {f : ℕ → ℤ × ℤ}
    (h₀ : position m = f 0)
    (hs : ∀ i < len, nextPosition (f i).1 (f i).2 = f (i+1)) :
    ∀ i ≤ len, position (m+i) = f i := by
  intro i hi
  induction i with
  | zero => simpa
  | succ i ih =>
    have he := ih (by omega)
    rw [show m + (i + 1) = (m + i) + 1 by omega, position, he]
    exact hs i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L30-L109 (via LTS Wiki)
-- Adapted to keep each whole side, including the seam on the top edge.
set_option maxHeartbeats 900000 in
private theorem sides (m r : ℕ) (h : position m = ((r : ℤ), (r : ℤ))) :
    let q := r+1
    (∀ i : ℕ, m+1 ≤ i → i ≤ m+2*q → position i = ((q : ℤ), q + (m : ℤ) - i)) ∧
    (∀ i : ℕ, m+2*q ≤ i → i ≤ m+4*q → position i = ((m : ℤ) + 3*q - i, -(q : ℤ))) ∧
    (∀ i : ℕ, m+4*q ≤ i → i ≤ m+6*q → position i = (-(q : ℤ), -(m : ℤ) - 5*q + i)) ∧
    (∀ i : ℕ, m+6*q ≤ i → i ≤ m+8*q+1 → position i = (-(m : ℤ) - 7*q + i, (q : ℤ))) := by
  let q := r + 1
  have hq : 0 < q := by omega
  have start : position (m+1) = ((q : ℤ), (q : ℤ)-1) := by
    rw [position, h]
    have hr : (0 : ℤ) ≤ r := by positivity
    simp [nextPosition, q]
  have right (i : ℕ) (lo : m+1 ≤ i) (hi : i ≤ m+2*q) :
      position i = ((q : ℤ), q + (m : ℤ) - i) := by
    have line : ∀ t ≤ 2*q-1, position (m+1+t) = ((q : ℤ), (q : ℤ)-1-t) := by
      apply segment (m := m+1) (f := fun t => ((q : ℤ), (q : ℤ)-1-t))
      · simpa using start
      intro t ht
      dsimp
      rw [nextPosition, if_pos ⟨by omega, by omega, by omega⟩]
      congr 1
      omega
    have he := line (i-(m+1)) (by omega)
    rw [Nat.add_sub_of_le lo] at he
    rw [he]
    congr 1
    omega
  have bottom (i : ℕ) (lo : m+2*q ≤ i) (hi : i ≤ m+4*q) :
      position i = ((m : ℤ) + 3*q - i, -(q : ℤ)) := by
    have line : ∀ t ≤ 2*q, position (m+2*q+t) = ((q : ℤ)-t, -(q : ℤ)) := by
      apply segment (m := m+2*q) (f := fun t => ((q : ℤ)-t, -(q : ℤ)))
      · rw [right _ (by omega) le_rfl]
        simp only [Prod.mk.injEq]
        constructor <;> omega
      intro t ht
      dsimp
      rw [nextPosition, if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
      congr 1
      omega
    have he := line (i-(m+2*q)) (by omega)
    rw [Nat.add_sub_of_le lo] at he
    rw [he]
    congr 1
    omega
  have left (i : ℕ) (lo : m+4*q ≤ i) (hi : i ≤ m+6*q) :
      position i = (-(q : ℤ), -(m : ℤ) - 5*q + i) := by
    have line : ∀ t ≤ 2*q, position (m+4*q+t) = (-(q : ℤ), -(q : ℤ)+t) := by
      apply segment (m := m+4*q) (f := fun t => (-(q : ℤ), -(q : ℤ)+t))
      · rw [bottom _ (by omega) le_rfl]
        simp only [Prod.mk.injEq]
        constructor <;> omega
      intro t ht
      dsimp
      rw [nextPosition, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
      congr 1
      omega
    have he := line (i-(m+4*q)) (by omega)
    rw [Nat.add_sub_of_le lo] at he
    rw [he]
    congr 1
    omega
  refine ⟨right, bottom, left, ?_⟩
  intro i lo hi
  have line : ∀ t ≤ 2*q+1, position (m+6*q+t) = (-(q : ℤ)+t, (q : ℤ)) := by
    apply segment (m := m+6*q) (f := fun t => (-(q : ℤ)+t, (q : ℤ)))
    · rw [left _ (by omega) le_rfl]
      simp only [Prod.mk.injEq]
      constructor <;> omega
    intro t ht
    dsimp
    rw [nextPosition, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  have he := line (i-(m+6*q)) (by omega)
  rw [Nat.add_sub_of_le lo] at he
  rw [he]
  congr 1
  omega

private theorem corner (r : ℕ) : position (4*r*(r+1)) = ((r:ℤ), (r:ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := (sides (4*r*(r+1)) r ih).2.2.2
    rw [show 4*(r+1)*(r+1+1) = 4*r*(r+1) + 8*(r+1) by ring,
      hs _ (by omega) (by omega)]
    congr 1
    omega

/- Cuts lie at the four changes of direction of each ring. Straight
intervals may include either endpoint of a side. -/
set_option maxHeartbeats 900000 in
private theorem straight_cover (R : ℕ) :
    ∃ F : Finset ℕ, F.card ≤ 4*R ∧
      ∀ l u : ℕ, 1 ≤ l → l ≤ u → u ≤ 4*R*(R+1)+1 →
        (∀ b ∈ F, ¬(l < b ∧ b < u)) →
        ∃ x y : ℤ,
          (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x,y-t)) ∨
          (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x-t,y)) ∨
          (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x,y+t)) ∨
          (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x+t,y)) := by
  induction R with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro l u hl hlu hu _
    refine ⟨1, 1, Or.inl ?_⟩
    intro t ht ht'
    have : t = 1 := by omega
    subst t
    decide
  | succ r ih =>
    obtain ⟨F, hF, ih⟩ := ih
    let m := 4*r*(r+1)
    let q := r+1
    let G : Finset ℕ := {m+1, m+2*q, m+4*q, m+6*q}
    have hG : G.card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))))))
    refine ⟨F ∪ G, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro l u hl hlu hu hn
    have hu' : u ≤ m + 8*q + 1 := by
      rw [show m + 8*q = 4*(r+1)*(r+1+1) by unfold m q; ring]
      exact hu
    by_cases prev : u ≤ m+1
    · exact ih l u hl hlu prev fun b hb => hn b (Finset.mem_union_left _ hb)
    have cut (b : ℕ) (hb : b ∈ G) : ¬(l < b ∧ b < u) :=
      hn b (Finset.mem_union_right _ hb)
    have c₁ := cut (m+1) (by simp [G])
    have c₂ := cut (m+2*q) (by simp [G])
    have c₃ := cut (m+4*q) (by simp [G])
    have c₄ := cut (m+6*q) (by simp [G])
    obtain ⟨right, bottom, left, top⟩ := sides m r (corner r)
    by_cases a : u ≤ m+2*q
    · exact ⟨q, (q : ℤ) + m, Or.inl fun t h h' => right t (by omega) (by omega)⟩
    by_cases b : u ≤ m+4*q
    · exact ⟨(m : ℤ) + 3*q, -(q : ℤ), Or.inr (Or.inl fun t h h' => bottom t (by omega) (by omega))⟩
    by_cases c : u ≤ m+6*q
    · exact ⟨-(q : ℤ), -(m : ℤ)-5*q, Or.inr (Or.inr (Or.inl fun t h h' =>
        left t (by omega) (by omega)))⟩
    exact ⟨-(m : ℤ)-7*q, q, Or.inr (Or.inr (Or.inr fun t h h' =>
      top t (by omega) (by omega)))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L111-L141 (via LTS Wiki)
private theorem next_x_le (x y : ℤ) : (nextPosition x y).1 ≤ x+1 := by
  unfold nextPosition
  split_ifs <;> simp; omega

private theorem position_x_le (i : ℕ) : (position i).1 ≤ (i : ℤ) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hstep : position (i+1) = nextPosition (position i).1 (position i).2 := by
      rw [position]
    rw [hstep]
    have := next_x_le (position i).1 (position i).2
    omega

private theorem position_far {i r : ℕ} (h : i+2 ≤ r) :
    ¬ DiagonallyAdjacent (position i) (position (4*r*(r+1))) := by
  rw [corner]
  intro ha
  have hx := position_x_le i
  have hh : ((position i).1 - (r : ℤ)).natAbs = 1 := ha.1
  omega

private theorem diagonal_symm {u v : ℤ×ℤ} :
    DiagonallyAdjacent u v ↔ DiagonallyAdjacent v u := by
  unfold DiagonallyAdjacent
  dsimp
  omega

private theorem no_self_diag (v : ℤ×ℤ) : ¬ DiagonallyAdjacent v v := by
  simp [DiagonallyAdjacent]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L150-L152 (via LTS Wiki)
private theorem offset_mono (a : ℕ → ℕ) : Monotone (bitOffset a) :=
  monotone_nat_of_le_succ fun n => by rw [bitOffset]; omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L160-L175 (via LTS Wiki)
private theorem one_pow (s k i : ℕ) : OneAt s (2^k) i ↔ i = s := by
  have hl : bitLength (2^k) = k+1 := by simp [bitLength, Nat.log2_two_pow]
  unfold OneAt
  rw [hl]
  constructor
  · rintro ⟨j,hj,rfl,hb⟩
    have heq : k + 1 - 1 - j = k := by
      by_contra! hn
      have hn' : k ≠ k-j := by omega
      have hz := Nat.testBit_two_pow_of_ne hn'
      simp [hz] at hb
    omega
  · intro h
    refine ⟨0, by omega, by omega, ?_⟩
    simp


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L221-L227 (via LTS Wiki)
private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitOffset, bitOffset, ih fun i hi => h i (by omega), h n (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L176-L219 (via LTS Wiki)
-- Use the previous provisional bit directly, without a separate state type.
private theorem extension (a : ℕ → ℕ) (ha : a 0 = 0) (n : ℕ)
    (prev : n = 0 ∨ Eligible a n (a n)) :
    ∃ v : ℕ, Eligible a (n+1) v := by
  let s := bitOffset a (n+1)
  let P := fun i => ∃ j, j < n+1 ∧ OneAt (bitOffset a j) (a j) i
  have past {i : ℕ} (hi : P i) : i < s := by
    obtain ⟨j,hj,k,hk,he,_⟩ := hi
    have hbound := offset_mono a (show j+1 ≤ n+1 by omega)
    rw [bitOffset] at hbound
    unfold s
    omega
  have ready : ∀ i j, (P i ∨ i = s) → (P j ∨ j = s) →
      ¬ DiagonallyAdjacent (position i) (position j) := by
    rcases prev with h | h
    · have empty (i : ℕ) : ¬P i := by
        rintro ⟨j,hj,k,hk,he,hb⟩
        rw [show j = 0 by omega, ha] at hb
        simp at hb
      intro i j hi hj
      rw [hi.resolve_left (empty i), hj.resolve_left (empty j)]
      exact no_self_diag _
    · have inc (i : ℕ) (hi : P i ∨ i = s) :
          (∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
            OneAt (bitOffset a n) (a n) i ∨ i = bitOffset a n + bitLength (a n) := by
        rcases hi with ⟨j,hj,hb⟩ | he
        · by_cases hjn : j = n
          · subst j
            exact Or.inr (Or.inl hb)
          · exact Or.inl ⟨j, by omega, hb⟩
        · exact Or.inr (Or.inr he)
      exact fun i j hi hj => h.2.2 i (inc i hi) j (inc j hj)
  let r := s+2
  let b := 4*r*(r+1)
  let k := b-s-1
  have hs : 2*s+1 ≤ b := by
    dsimp [b,r]
    nlinarith
  have hb : s+bitLength (2^k) = b := by
    simp [bitLength, Nat.log2_two_pow]
    dsimp [k]
    omega
  refine ⟨2^k, by positivity, ?_, ?_⟩
  · intro j hj he
    have hl := congrArg bitLength he
    simp [bitLength, Nat.log2_two_pow] at hl
    have hbound := offset_mono a (show j+1 ≤ n+1 by omega)
    rw [bitOffset] at hbound
    change bitOffset a j + (a j).log2 + 1 ≤ s at hbound
    dsimp [k] at hl
    omega
  · intro i hi j hj
    change (P i ∨ OneAt s (2^k) i ∨ i=s+bitLength (2^k)) at hi
    change (P j ∨ OneAt s (2^k) j ∨ j=s+bitLength (2^k)) at hj
    rw [one_pow, hb, ← or_assoc] at hi hj
    have far (t : ℕ) (ht : P t ∨ t = s) :
        ¬ DiagonallyAdjacent (position t) (position b) := by
      have hle : t ≤ s := ht.elim (fun h => (past h).le) le_of_eq
      exact position_far (r := r) (by unfold r; omega)
    rcases hi with hi | rfl <;> rcases hj with hj | rfl
    · exact ready i j hi hj
    · exact far i hi
    · rw [diagonal_symm]; exact far j hj
    · exact no_self_diag _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a396607.R1.lean#L238-L324 (via LTS Wiki)
-- Diagonalize the finite histories and carry the last eligibility step.
private theorem existence :
    ∃ a : ℕ → ℕ, a 0 = 0 ∧ ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n) := by
  classical
  let hist : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) (fun n f =>
    Function.update f (n+1) (sInf {v | Eligible f (n+1) v}))
  let a := fun n => hist n n
  have ha : a 0 = 0 := rfl
  have stable (n i : ℕ) (hi : i ≤ n) : hist n i = a i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases he : i = n+1
      · subst i
        rfl
      change Function.update (hist n) (n+1) _ i = a i
      rw [Function.update_of_ne he, ih (by omega)]
  have step (n : ℕ) : IsLeast {v | Eligible a (n+1) v} (a (n+1)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have prev : n = 0 ∨ Eligible a n (a n) := by
        cases n with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr (ih j (by omega)).1
      obtain ⟨w, hw⟩ := extension a ha n prev
      have agree : ∀ i < n+1, hist n i = a i := fun i hi => stable n i (by omega)
      have hp (x : ℕ) :
          (∃ i, i < n+1 ∧ OneAt (bitOffset (hist n) i) (hist n i) x) ↔
          (∃ i, i < n+1 ∧ OneAt (bitOffset a i) (a i) x) := by
        apply exists_congr
        intro i
        by_cases hi : i < n+1
        · rw [agree i hi, offset_congr (a := hist n) (b := a) (n := i)
            (fun j hj => agree j (by omega))]
        · simp [hi]
      have sets : {v | Eligible (hist n) (n+1) v} = {v | Eligible a (n+1) v} := by
        ext v
        have fresh : (∀ i < n+1, hist n i ≠ v) ↔ (∀ i < n+1, a i ≠ v) := by
          constructor <;> intro h i hi
          · rw [← agree i hi]
            exact h i hi
          · rw [agree i hi]
            exact h i hi
        simp only [Set.mem_ofPred_eq, Eligible, offset_congr agree, fresh, hp]
      have eq : a (n+1) = sInf {v | Eligible a (n+1) v} := by
        change Function.update (hist n) (n+1) (sInf {v | Eligible (hist n) (n+1) v}) (n+1) = _
        rw [Function.update_self, sets]
      rw [eq]
      exact isLeast_csInf ⟨w, hw⟩
  refine ⟨a, ha, ?_⟩
  rintro (_|n) hn
  · omega
  · exact step n

/-- A bit string on a finite interval can be realized below its binary cutoff. -/
private lemma realize (f : ℕ → Bool) (k : ℕ) :
    ∃ x : ℕ, x < 2^k ∧ ∀ i < k, x.testBit i = f i := by
  induction k with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, he⟩ := ih
    cases hk : f k
    · refine ⟨x, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases h : i = k
      · subst i
        rw [Nat.testBit_lt_two_pow hx, hk]
      · exact he i (by omega)
    · refine ⟨2^k+x, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases h : i = k
      · subst i
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx, hk]
        rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega : i < k), he i (by omega)]

/-- Interpret the greatest chosen offset as the provisional one.
This permits all nonempty subsets, including singletons. -/
private lemma encode_offsets (s : ℕ) (T : Finset ℕ) (hne : T.Nonempty)
    (pos : ∀ d ∈ T, 0 < d) :
    ∃ v : ℕ, 0 < v ∧ bitLength v ∈ T ∧
      ∀ i, (OneAt s v i ∨ i = s + bitLength v) ↔ i = s ∨ ∃ d ∈ T, i = s+d := by
  classical
  let L := T.max' hne
  have hL : L ∈ T := T.max'_mem hne
  have hpos := pos L hL
  obtain ⟨x,hx,hbits⟩ := realize (fun i => decide (L-1-i ∈ T)) (L-1)
  let v := 2^(L-1)+x
  have hv : 0 < v := by unfold v; positivity
  have val : bitLength v = L := by
    have e : v.log2 = L-1 := by
      apply (Nat.log2_eq_iff hv.ne').2
      unfold v
      rw [pow_succ]
      omega
    unfold bitLength
    omega
  have inner (d : ℕ) (hd : 0 < d) (hlt : d < L) :
      v.testBit (L-1-d) = true ↔ d ∈ T := by
    have lo : L-1-d < L-1 := by omega
    unfold v
    rw [Nat.testBit_two_pow_add_gt lo, hbits _ lo, decide_eq_true_eq,
      show L-1-(L-1-d) = d by omega]
  refine ⟨v,hv,val.symm ▸ hL,?_⟩
  intro i
  unfold OneAt
  rw [val]
  constructor
  · rintro (⟨d, hd, he, hb⟩ | he)
    · by_cases h : d = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨d, (inner d (by omega) hd).1 hb, he⟩
    · exact Or.inr ⟨L,hL,he⟩
  · rintro (rfl | ⟨d,hd,rfl⟩)
    · refine Or.inl ⟨0,hpos,by omega,?_⟩
      have hb := Nat.testBit_log2 hv.ne'
      unfold bitLength at val
      rwa [show L-1-0 = v.log2 by omega]
    · have hle : d ≤ L := T.le_max' d hd
      by_cases e : d = L
      · exact Or.inr (by omega)
      · exact Or.inl ⟨d, by omega, rfl, (inner d (pos d hd) (by omega)).2 hd⟩

/- One side of a bipartition of the available cells can be used in
any combination. At a greedy step, all those choices have been seen. -/
set_option maxHeartbeats 1000000 in
private theorem free_capacity {a : ℕ → ℕ} (ha : a 0 = 0) {n : ℕ} (hn : 0 < n)
    (hg : IsLeast {v | Eligible a n v} (a n)) (S : Finset ℕ)
    (range : ∀ d ∈ S, 0 < d ∧ d < bitLength (a n))
    (free : ∀ d ∈ S, ∀ i,
      ((∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n) →
      ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + d)))
    (sep : ∀ d ∈ S, ∀ e ∈ S,
      ¬ DiagonallyAdjacent (position (bitOffset a n + d)) (position (bitOffset a n + e))) :
    2^S.card ≤ n := by
  classical
  let s := bitOffset a n
  let past := fun i => ∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i
  let record := fun v : ℕ => S.filter fun d =>
    0 < v ∧ (OneAt s v (s+d) ∨ s+d = s+bitLength v)
  have lead : OneAt s (a n) s := by
    refine ⟨0, by unfold bitLength; omega, by omega, ?_⟩
    simpa [bitLength] using Nat.testBit_log2 (ne_of_gt hg.1.1)
  have ready (i j : ℕ) (hi : past i ∨ i = s) (hj : past j ∨ j = s) :
      ¬ DiagonallyAdjacent (position i) (position j) := by
    have lift (t : ℕ) (ht : past t ∨ t = s) :
        past t ∨ OneAt s (a n) t ∨ t = s + bitLength (a n) := by
      rcases ht with ht | rfl
      · exact Or.inl ht
      · exact Or.inr (Or.inl lead)
    exact hg.1.2.2 i (lift i hi) j (lift j hj)
  have inc : S.powerset ⊆ (Finset.range n).image (fun j => record (a j)) := by
    intro T hT
    have sub := Finset.mem_powerset.mp hT
    rcases T.eq_empty_or_nonempty with he | hne
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, ?_⟩
      simp [ha,he,record]
    obtain ⟨v,hv,hL,enc⟩ := encode_offsets s T hne fun d hd => (range d (sub hd)).1
    have old : ∃ j < n, a j = v := by
      by_contra miss
      have fits : Eligible a n v := by
        refine ⟨hv, fun j hj eq => miss ⟨j,hj,eq⟩, ?_⟩
        intro i hi j hj
        change past i ∨ OneAt s v i ∨ i = s + bitLength v at hi
        change past j ∨ OneAt s v j ∨ j = s + bitLength v at hj
        rw [enc i, ← or_assoc] at hi
        rw [enc j, ← or_assoc] at hj
        rcases hi with hi | ⟨d,hd,rfl⟩ <;> rcases hj with hj | ⟨e,he,rfl⟩
        · exact ready i j hi hj
        · exact free e (sub he) i hi
        · rw [diagonal_symm]
          exact free d (sub hd) j hj
        · exact sep d (sub hd) e (sub he)
      have le := hg.2 fits
      have len := (range _ (sub hL)).2
      have small := Nat.lt_log2_self (n := v)
      have big := Nat.log2_self_le (n := a n) (ne_of_gt hg.1.1)
      have pow : 2 ^ (v.log2 + 1) ≤ 2 ^ (a n).log2 :=
        Nat.pow_le_pow_right (by decide) (by unfold bitLength at len; omega)
      omega
    obtain ⟨j,hj,hje⟩ := old
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩
    rw [hje]
    ext d
    simp only [record, Finset.mem_filter, enc (s+d)]
    constructor
    · rintro ⟨hd,_,he|⟨e,he,eq⟩⟩
      · have := (range d hd).1
        omega
      · exact Nat.add_left_cancel eq ▸ he
    · exact fun hd => ⟨sub hd,hv,Or.inr ⟨d,hd,rfl⟩⟩
  rw [← Finset.card_powerset]
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp))

private lemma next_injective (x y u v : ℤ) :
    nextPosition x y = nextPosition u v → x = u ∧ y = v := by
  unfold nextPosition
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private lemma avoids_origin (n : ℕ) : position (n+1) ≠ position 0 := by
  rw [position, position]
  generalize position n = p
  obtain ⟨x,y⟩ := p
  dsimp only
  unfold nextPosition
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

private lemma distinct_cells : Function.Injective position := by
  intro i
  induction i with
  | zero =>
    rintro (_|j) e
    · rfl
    · exact (avoids_origin j e.symm).elim
  | succ i ih =>
    rintro (_|j) e
    · exact (avoids_origin i e).elim
    · have e' : nextPosition (position i).1 (position i).2 =
          nextPosition (position j).1 (position j).2 := e
      obtain ⟨h₁,h₂⟩ := next_injective _ _ _ _ e'
      exact congrArg Nat.succ (ih (Prod.ext h₁ h₂))

private lemma owner (a : ℕ → ℕ) {m i : ℕ} (hi : i < bitOffset a m) :
    ∃ n < m, ∃ t < bitLength (a n), i = bitOffset a n + t := by
  induction m with
  | zero => simp [bitOffset] at hi
  | succ m ih =>
    rw [bitOffset] at hi
    by_cases h : i < bitOffset a m
    · obtain ⟨n,hn,t,ht,he⟩ := ih h
      exact ⟨n, by omega, t, ht, he⟩
    · exact ⟨m, by omega, i - bitOffset a m, by omega, by omega⟩

/- The complete prefix has at most logarithmic average bit length. The
available cells and leading bits cover all the ones. Every remaining
cell is among their four diagonal neighbours. -/
set_option maxHeartbeats 1700000 in
theorem length_bound {a : ℕ → ℕ} (ha : a 0 = 0)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) (m : ℕ) :
    bitOffset a m ≤ m * (5 + 6 * m.log2) := by
  classical
  let free := fun (n d : ℕ) => ∀ i,
      ((∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n) →
      ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + d))
  let F := fun n => (Finset.range (bitLength (a n))).filter fun d => 0 < d ∧ free n d
  have cap (n : ℕ) (hn : n < m) (S : Finset ℕ) (sub : S ⊆ F n)
      (sep : ∀ d ∈ S, ∀ e ∈ S,
        ¬ DiagonallyAdjacent (position (bitOffset a n + d)) (position (bitOffset a n + e))) :
      S.card ≤ m.log2 := by
    by_cases hz : n = 0
    · subst n
      have empty : F 0 = ∅ := by
        ext d
        simp [F, ha, bitLength]
        omega
      exact (Finset.card_le_card sub).trans (by simp [empty])
    apply (Nat.le_log2 (show m ≠ 0 by omega)).2
    refine le_trans (free_capacity ha (show 0 < n by omega) (hg n (by omega)) S
      ?_ ?_ sep) hn.le
    · intro d hd
      obtain ⟨hlt, hp, _⟩ := Finset.mem_filter.mp (sub hd)
      exact ⟨hp, Finset.mem_range.mp hlt⟩
    · intro d hd
      exact (Finset.mem_filter.mp (sub hd)).2.2
  have limit (n : ℕ) (hn : n < m) : (F n).card ≤ 2 * m.log2 := by
    let part := fun b : ℤ => (F n).filter fun d => (position (bitOffset a n + d)).1 % 2 = b
    have each (b : ℤ) : (part b).card ≤ m.log2 := by
      apply cap n hn _ (Finset.filter_subset _ _)
      intro d hd e he bad
      have h₁ : (position (bitOffset a n + d)).1 % 2 = b := (Finset.mem_filter.mp hd).2
      have h₂ : (position (bitOffset a n + e)).1 % 2 = b := (Finset.mem_filter.mp he).2
      have delta := bad.1
      omega
    have inc : F n ⊆ part 0 ∪ part 1 := by
      intro d hd
      simp only [part, Finset.mem_union, Finset.mem_filter, hd, true_and]
      omega
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
      (by have := each 0; have := each 1; omega))
  let group := fun n => insert (position (bitOffset a n))
    ((F n).image fun d => position (bitOffset a n + d))
  let U := (Finset.range m).biUnion group
  have ub : U.card ≤ m * (1 + 2 * m.log2) := by
    have h (n : ℕ) (hn : n ∈ Finset.range m) : (group n).card ≤ 1 + 2 * m.log2 := by
      have hn' := limit n (Finset.mem_range.mp hn)
      exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ Finset.card_image_le).trans (by omega))
    simpa using Finset.card_biUnion_le_card_mul (Finset.range m) group (1 + 2 * m.log2) h
  have start (n : ℕ) (hn : n < m) : position (bitOffset a n) ∈ U :=
    Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, Finset.mem_insert_self _ _⟩
  have inside (n : ℕ) (hn : n < m) (d : ℕ) (hd : d ∈ F n) :
      position (bitOffset a n+d) ∈ U :=
    Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨d,hd,rfl⟩)⟩
  -- The actually occupied cells are already independent. They need
  -- one copy of the logarithmic bound instead of two.
  let A := fun n => (F n).filter fun d => OneAt (bitOffset a n) (a n) (bitOffset a n + d)
  let sources := fun n => insert (position (bitOffset a n))
    ((A n).image fun d => position (bitOffset a n + d))
  let V := (Finset.range m).biUnion sources
  have vb : V.card ≤ m * (1 + m.log2) := by
    have h (n : ℕ) (hn : n ∈ Finset.range m) : (sources n).card ≤ 1 + m.log2 := by
      have cnt : (A n).card ≤ m.log2 := by
        apply cap n (Finset.mem_range.mp hn) _ (Finset.filter_subset _ _)
        intro d hd e he
        have hn' : 0 < n := by
          have hbit : OneAt (bitOffset a n) (a n) (bitOffset a n + d) := (Finset.mem_filter.mp hd).2
          obtain ⟨b,_,_,hb⟩ := hbit
          by_contra! hz
          rw [show n = 0 by omega, ha] at hb
          simp at hb
        exact (hg n hn').1.2.2 _ (Or.inr (Or.inl (Finset.mem_filter.mp hd).2)) _
          (Or.inr (Or.inl (Finset.mem_filter.mp he).2))
      exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ Finset.card_image_le).trans (by omega))
    simpa using Finset.card_biUnion_le_card_mul (Finset.range m) sources (1 + m.log2) h
  have source (n : ℕ) (hn : n < m) : position (bitOffset a n) ∈ V :=
    Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, Finset.mem_insert_self _ _⟩
  have one (n : ℕ) (hn : n < m) (i : ℕ) (hi : OneAt (bitOffset a n) (a n) i) :
      position i ∈ V := by
    obtain ⟨d,hd,rfl,hb⟩ := hi
    by_cases z : d = 0
    · subst d
      exact source n hn
    have hn' : 0 < n := by
      by_contra! hz
      rw [show n = 0 by omega, ha] at hb
      simp at hb
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨?_,⟨d,hd,rfl,hb⟩⟩,rfl⟩)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, by omega, ?_⟩
    intro t ht
    have e := (hg n hn').1
    refine e.2.2 t ?_ _ (Or.inr (Or.inl ⟨d,hd,rfl,hb⟩))
    rcases ht with ht | rfl
    · exact Or.inl ht
    · refine Or.inr (Or.inl ⟨0, by unfold bitLength; omega, by omega, ?_⟩)
      simpa [bitLength] using Nat.testBit_log2 (ne_of_gt e.1)
  let near := fun z : ℤ × ℤ =>
    ({(z.1+1,z.2+1), (z.1+1,z.2-1), (z.1-1,z.2+1), (z.1-1,z.2-1)} : Finset (ℤ × ℤ))
  have four (z : ℤ × ℤ) (_ : z ∈ V) : (near z).card ≤ 4 := by
    unfold near
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact le_of_eq (Finset.card_singleton _)
  have neighbor (p q : ℤ × ℤ) (h : DiagonallyAdjacent p q) : q ∈ near p := by
    obtain ⟨x,y⟩ := p
    obtain ⟨u,v⟩ := q
    simp only [near, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    simp only [DiagonallyAdjacent] at h
    omega
  have covering : (Finset.range (bitOffset a m)).image position ⊆ U ∪ V.biUnion near := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨n,hn,d,hd,rfl⟩ := owner a (Finset.mem_range.mp hi)
    by_cases hf : free n d
    · have mem : position (bitOffset a n+d) ∈ U := by
        by_cases he : d = 0
        · subst d
          exact start n hn
        exact inside n hn d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, by omega, hf⟩)
      exact Finset.mem_union_left _ mem
    · unfold free at hf
      push Not at hf
      obtain ⟨t,ht,bad⟩ := hf
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨position t, ?_, neighbor _ _ bad⟩)
      rcases ht with ⟨j,hj,hj'⟩ | rfl
      · exact one j (by omega) t hj'
      · exact source n hn
  calc
    bitOffset a m = ((Finset.range (bitOffset a m)).image position).card := by
      rw [Finset.card_image_of_injective _ distinct_cells, Finset.card_range]
    _ ≤ (U ∪ V.biUnion near).card := Finset.card_le_card covering
    _ ≤ U.card + (V.biUnion near).card := Finset.card_union_le _ _
    _ ≤ m * (1 + 2 * m.log2) + V.card * 4 :=
      Nat.add_le_add ub (Finset.card_biUnion_le_card_mul _ _ _ four)
    _ ≤ m * (1 + 2 * m.log2) + (m * (1 + m.log2)) * 4 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ vb) _
    _ = m * (5 + 6 * m.log2) := by ring

/-- Two flanking ones on the same straight segment exclude every
diagonal blocker of the middle cell. -/
private theorem flanks {l u : ℕ}
    (line : ∃ x y : ℤ,
      (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x,y-t)) ∨
      (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x-t,y)) ∨
      (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x,y+t)) ∨
      (∀ t : ℕ, l ≤ t → t ≤ u → position t = (x+t,y))) :
    (∀ i j : ℕ, l ≤ i → i ≤ u → l ≤ j → j ≤ u →
      ¬ DiagonallyAdjacent (position i) (position j)) ∧
    ∀ (v : ℤ × ℤ) (i : ℕ), l+2 ≤ i → i+2 ≤ u →
      DiagonallyAdjacent v (position i) →
      DiagonallyAdjacent v (position (i-2)) ∨ DiagonallyAdjacent v (position (i+2)) := by
  constructor
  · intro i j li iu lj ju
    rcases line with ⟨x,y,h|h|h|h⟩ <;>
      rw [h i li iu, h j lj ju] <;> simp [DiagonallyAdjacent]
  · intro v i li iu hd
    rcases line with ⟨x,y,h|h|h|h⟩ <;>
      rw [h i (by omega) (by omega)] at hd <;>
      rw [h (i-2) (by omega) (by omega), h (i+2) (by omega) (by omega)] <;>
      simp only [DiagonallyAdjacent] at hd ⊢ <;> omega

private theorem offset_ge (a : ℕ → ℕ) (n : ℕ) : n ≤ bitOffset a n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [bitOffset]
    unfold bitLength
    omega

/- Any shorter word fits at a straight occurrence of the test, provided
it is unused. The zero at offset one may use the preceding low bit. -/
set_option maxHeartbeats 1000000 in
private theorem force_word {a : ℕ → ℕ} {n k : ℕ}
    (hn : 2 ≤ n) (hl : k+3 ≤ bitLength (a n))
    (hg : IsLeast {v | Eligible a n v} (a n))
    (dense : let onBit := fun t : ℕ => (t = 0 ∧ (a (n-1)).testBit 0 = true) ∨ OneAt 1 (a n) t
             ∀ j ≤ k, onBit (j+1) ∨ (0 < j ∧ onBit (j-1) ∧ onBit (j+3)))
    (line : ∃ x y : ℤ,
      (∀ t : ℕ, bitOffset a n - 1 ≤ t → t ≤ bitOffset a n + k + 2 → position t = (x,y-t)) ∨
      (∀ t : ℕ, bitOffset a n - 1 ≤ t → t ≤ bitOffset a n + k + 2 → position t = (x-t,y)) ∨
      (∀ t : ℕ, bitOffset a n - 1 ≤ t → t ≤ bitOffset a n + k + 2 → position t = (x,y+t)) ∨
      (∀ t : ℕ, bitOffset a n - 1 ≤ t → t ≤ bitOffset a n + k + 2 → position t = (x+t,y)))
    (v : ℕ) (hv : 0 < v) (hk : bitLength v ≤ k) : ∃ j < n, a j = v := by
  by_contra miss
  let s := bitOffset a n
  have hs : n ≤ s := offset_ge a n
  let past := fun i => ∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i
  let occ := fun i => past i ∨ OneAt s (a n) i ∨ i = s + bitLength (a n)
  have safe : ∀ i, occ i → ∀ j, occ j → ¬ DiagonallyAdjacent (position i) (position j) :=
    hg.1.2.2
  let bit := fun t : ℕ => (t = 0 ∧ (a (n-1)).testBit 0 = true) ∨ OneAt 1 (a n) t
  have real (t : ℕ) (ht : bit t) : occ (s-1+t) := by
    rcases ht with ⟨rfl,hodd⟩ | ⟨b,hb,he,hbit⟩
    · have hs' : s = bitOffset a (n-1) + bitLength (a (n-1)) := by
        rw [← bitOffset, show (n-1).succ = n by omega]
      refine Or.inl ⟨n-1, by omega, bitLength (a (n-1))-1, ?_, ?_, ?_⟩
      · unfold bitLength
        omega
      · have hpos : 0 < bitLength (a (n-1)) := by unfold bitLength; omega
        omega
      · simpa using hodd
    · exact Or.inr (Or.inl ⟨b,hb,by omega,hbit⟩)
  obtain ⟨flat, cover⟩ := flanks line
  have clean (i : ℕ) (hi : past i) (t : ℕ) (lt : s ≤ t) (tu : t ≤ s+k) :
      ¬ DiagonallyAdjacent (position i) (position t) := by
    let j := t-s
    have hj : j ≤ k := by unfold j; omega
    have eq : t = s+j := by unfold j; omega
    rcases dense j hj with h | ⟨hj0, ha, hb⟩
    · have ho := real (j+1) h
      rw [show s-1+(j+1) = t by omega] at ho
      exact safe i (Or.inl hi) t ho
    · intro hd
      have h₁ := real (j-1) ha
      have h₂ := real (j+3) hb
      rw [show s-1+(j-1) = t-2 by omega] at h₁
      rw [show s-1+(j+3) = t+2 by omega] at h₂
      rcases cover (position i) t (by change s-1+2 ≤ t; omega)
        (by change t+2 ≤ s+k+2; omega) hd with bad | bad
      · exact safe i (Or.inl hi) (t-2) h₁ bad
      · exact safe i (Or.inl hi) (t+2) h₂ bad
  have fits : Eligible a n v := by
    refine ⟨hv, fun j hj e => miss ⟨j,hj,e⟩, ?_⟩
    have bounds (i : ℕ) (h : OneAt s v i ∨ i = s + bitLength v) : s ≤ i ∧ i ≤ s+k := by
      rcases h with ⟨j,hj,he,_⟩ | he <;> omega
    intro i hi j hj
    change past i ∨ OneAt s v i ∨ i = s + bitLength v at hi
    change past j ∨ OneAt s v j ∨ j = s + bitLength v at hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact safe i (Or.inl hi) j (Or.inl hj)
    · exact clean i hi j (bounds j hj).1 (bounds j hj).2
    · rw [diagonal_symm]
      exact clean j hj i (bounds i hi).1 (bounds i hi).2
    · have h₁ := bounds i hi
      have h₂ := bounds j hj
      exact flat i j (by change s-1 ≤ i; omega) (by change i ≤ s+k+2; omega)
        (by change s-1 ≤ j; omega) (by change j ≤ s+k+2; omega)
  have le := hg.2 fits
  have small := Nat.lt_log2_self (n := v)
  have big := Nat.log2_self_le (n := a n) (ne_of_gt hg.1.1)
  have pow : 2 ^ (v.log2 + 1) ≤ 2 ^ (a n).log2 :=
    Nat.pow_le_pow_right (by decide) (by unfold bitLength at hk hl; omega)
  omega

/-- If a k-bit word has not appeared, every qualifying test interval
has a distinct change of direction in its interior. -/
private theorem sparse_if_missed {a : ℕ → ℕ}
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n))
    {v k m R : ℕ} (hv : 0 < v) (hk : bitLength v ≤ k)
    (miss : ¬∃ n < m, a n = v) (hR : bitOffset a m ≤ 4*R*(R+1)+1)
    (S : Finset ℕ)
    (test : ∀ n ∈ S, 2 ≤ n ∧ n < m ∧ k+3 ≤ bitLength (a n) ∧
      let onBit := fun t : ℕ => (t = 0 ∧ (a (n-1)).testBit 0 = true) ∨ OneAt 1 (a n) t
      ∀ j ≤ k, onBit (j+1) ∨ (0 < j ∧ onBit (j-1) ∧ onBit (j+3))) :
    S.card ≤ 4*R := by
  obtain ⟨F, hF, flat⟩ := straight_cover R
  have end_le (n : ℕ) (hn : n ∈ S) (j : ℕ) (hj : n < j) :
      bitOffset a n + k + 2 ≤ bitOffset a j - 1 := by
    have hlen := (test n hn).2.2.1
    have hle := offset_mono a (show n+1 ≤ j by omega)
    rw [bitOffset] at hle
    omega
  have turn (n : ℕ) (hn : n ∈ S) :
      ∃ b : ℕ, b ∈ F ∧ bitOffset a n - 1 < b ∧ b < bitOffset a n + k + 2 := by
    by_contra h
    obtain ⟨hn₂, hnm, hlen, hd⟩ := test n hn
    have low := offset_ge a n
    have high := end_le n hn m hnm
    have line := flat (bitOffset a n - 1) (bitOffset a n + k + 2)
      (by omega) (by omega) (by omega) (fun b hb hlt => h ⟨b, hb, hlt⟩)
    obtain ⟨i, hin, hi⟩ := force_word hn₂ hlen (hg n (by omega)) hd line v hv hk
    exact miss ⟨i, lt_trans hin hnm, hi⟩
  choose! f hf using turn
  have sep (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : f i < f j :=
    lt_trans (hf i hi).2.2 (lt_of_le_of_lt (end_le i hi j hij) (hf j hj).2.1)
  refine le_trans (Finset.card_le_card_of_injOn f (fun n hn => (hf n hn).1) ?_) hF
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact ((sep i j hi hj h).ne he).elim
  · exact h
  · exact ((sep j i hj hi h).ne he.symm).elim

/-- A finite certificate, using only the two-word tests and the number
of cells filled. Every positive k-bit or shorter word occurs before m. -/
theorem prefix_coverage {a : ℕ → ℕ}
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n))
    {k m : ℕ} (S : Finset ℕ)
    (enough : 4 * bitOffset a m < S.card * (S.card - 4))
    (test : ∀ n ∈ S, 2 ≤ n ∧ n < m ∧ k+3 ≤ bitLength (a n) ∧
      let onBit := fun t : ℕ => (t = 0 ∧ (a (n-1)).testBit 0 = true) ∨ OneAt 1 (a n) t
      ∀ j ≤ k, onBit (j+1) ∨ (0 < j ∧ onBit (j-1) ∧ onBit (j+3))) :
    ∀ v : ℕ, 0 < v → bitLength v ≤ k → ∃ i < m, a i = v := by
  intro v hv hk
  by_contra miss
  have many : 4 < S.card := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at enough
    omega
  let R := (S.card - 1) / 4
  have few : 4*R < S.card := by unfold R; omega
  have hcard : S.card ≤ 4*(R+1) := by unfold R; omega
  have hmul : S.card * (S.card-4) ≤ 4*(R+1)*(4*R) :=
    Nat.mul_le_mul hcard (by omega)
  have hR : bitOffset a m ≤ 4*R*(R+1)+1 := by nlinarith only [enough, hmul]
  exact (not_le_of_gt few) (sparse_if_missed hg hv hk miss hR S test)

theorem h1_proof : H1 := fun _ ha hg m => length_bound ha hg m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396607.main := by
  intro growth freq
  obtain ⟨a, ha, hg⟩ := existence
  refine ⟨a, ha, hg, ?_⟩
  intro v
  by_cases hz : v = 0
  · exact ⟨0, ha.trans hz.symm⟩
  obtain ⟨m, S, hS, test⟩ := freq a ha hg (bitLength v)
  have enough := lt_of_le_of_lt (Nat.mul_le_mul_left 4 (growth a ha hg m)) hS
  obtain ⟨i, _, he⟩ := prefix_coverage hg S enough test v (Nat.pos_of_ne_zero hz) le_rfl
  exact ⟨i,he⟩

end OMA.R_oeis_a396607_R2
