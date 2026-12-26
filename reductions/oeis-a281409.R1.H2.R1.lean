import OMAReductions.R_oeis_a281409_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/115174
-- Credit: @RoaringRagnar for the terminal criterion and greedy injectivity.
-- Credit: @jazspid for the observed opening through 2*seed-5 and
-- the examples distinguishing consecutive records from odd coverage.

open OMA.S_oeis_a281409 Finset

namespace OMA.R_oeis_a281409_R1_H2_R1

/-- When the last odd gap is 2r+1 and the old maximum is 3r,
can a smaller unused even value prevent one of the next two records?
The possible previous values and second obstructions are explicit. -/
def H1 : Prop :=
  ∀ s : ℕ, 10 ≤ s → ∀ a, Greedy a s → ∀ k r : ℕ,
    s+1 ≤ k → 2*s-5 ≤ 3*r → (44 ≤ s → s%3 ≠ 1 → 5*s+10 ≤ 6*r) →
    a k = 2*r+1 →
    (∀ j ≤ k, a j ≤ 3*r) → (∃ j ≤ k, a j = 3*r) →
    (∀ m ≤ 3*r, Odd m → ∃ j ≤ k, a j = m) →
    (a (k-1) = r ∨ a (k-1) = r+1 ∨ a (k-1) ∣ 5*r+2) →
    ∃ e : ℕ, 0 < e ∧ e ≤ 3*r ∧ Even e ∧ (∀ j ≤ k, a j ≠ e) ∧
      (DivisibilityTriple (a (k-1)) (a k) e ∨ e = r ∨ e = r+1 ∨ e ∣ 5*r+2)

/-- Here the last odd gap x is much smaller than the maximum h.
It divides 2h+3 with quotient at least five. Is there an unused
even obstruction to one of the two prospective records? -/
def H2 : Prop :=
  ∀ s : ℕ, 10 ≤ s → ∀ a, Greedy a s → ∀ k h : ℕ,
    s+1 ≤ k → 2*s-5 ≤ h → (44 ≤ s → s%3 ≠ 1 → 5*s+10 ≤ 2*h) →
    s < a k → Odd (a k) →
    a k ∣ 2*h+3 → 5*a k ≤ 2*h+3 →
    (∀ j ≤ k, a j ≤ h) → (∃ j ≤ k, a j = h) →
    (∀ m ≤ h, Odd m → ∃ j ≤ k, a j = m) →
    DivisibilityTriple (a (k-1)) (a k) (h+1) →
    ∃ e : ℕ, 0 < e ∧ e ≤ h ∧ Even e ∧ (∀ j ≤ k, a j ≠ e) ∧
      (DivisibilityTriple (a (k-1)) (a k) e ∨ DivisibilityTriple (a k) (h+1) e)

lemma between_multiples {d v : ℕ} (q : ℕ)
    (lo : d*q < v) (hi : v < d*(q+1)) : ¬ d ∣ v := by
  rintro ⟨r,rfl⟩
  rcases le_or_gt r q with h|h
  · exact lo.not_ge (Nat.mul_le_mul_left _ h)
  exact hi.not_ge (Nat.mul_le_mul_left _ h)

section Sequence

variable {a : ℕ → ℕ} {s : ℕ} (ha : Greedy a s) (hs : 10 ≤ s)

include ha in
lemma inj : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact False.elim ((ha.2 j (by omega)).1.2.1 i hij he)
  · exact h
  · exact False.elim ((ha.2 i (by omega)).1.2.1 j hji he.symm)

include ha hs in
lemma positive (i : ℕ) : 0 < a i := by
  by_cases z : i = 0
  · rw [z,ha.1];omega
  exact (ha.2 i (by omega)).1.1

include ha in
lemma stair (i : ℕ) (pos : 1 ≤ i) (lt : i < s) : a i = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi := ha.2 i pos
    have h0 := ha.1
    have ai := hi.1.1
    apply le_antisymm
    · apply hi.2
      refine ⟨pos,?_,?_⟩
      · intro j hj
        by_cases z : j = 0
        · rw [z,h0];omega
        rw [ih j hj (by omega) (by omega)]
        omega
      · intro two
        rw [ih (i-1) (by omega) (by omega) (by omega)]
        by_cases e : i = 2
        · simp [e,DivisibilityTriple]
        · rw [ih (i-2) (by omega) (by omega) (by omega)]
          exact Or.inr (Or.inl ⟨2,by omega⟩)
    · by_contra! small
      exact hi.1.2.1 (a i) small (ih _ small ai (by omega))

include ha hs in
lemma above {i : ℕ} (hi : s ≤ i) : s < a i := by
  by_contra! low
  by_cases e : a i = s
  · have : i = 0 := inj ha (e.trans ha.1.symm)
    omega
  have : a i = i := inj ha (stair ha (a i) (positive ha hs i) (by omega))
  omega

include ha hs in
lemma jump : a s = 2*s-5 := by
  have low := above ha hs (le_refl s)
  have f := stair ha (s-2) (by omega) (by omega)
  have g := stair ha (s-1) (by omega) (by omega)
  have h := ha.2 s (by omega)
  apply le_antisymm
  · apply h.2
    refine ⟨by omega,?_,?_⟩
    · intro j hj
      by_cases z : j = 0
      · rw [z,ha.1];omega
      rw [stair ha j (by omega) hj]
      omega
    · intro _
      rw [f,g]
      exact Or.inl ⟨3,by omega⟩
  · by_contra! bad
    have tr := h.1.2.2 (by omega)
    rw [f,g] at tr
    rcases tr with d|d|d
    · exact between_multiples 2 (by omega) (by omega) d
    · exact between_multiples 2 (by omega) (by omega) d
    · exact between_multiples 1 (by omega) (by omega) d

include ha hs in
lemma next_fresh {v : ℕ} (h : s < v) (neq : v ≠ 2*s-5) :
    ∀ j < s+1, a j ≠ v := by
  intro j hj
  by_cases z : j = 0
  · rw [z,ha.1];omega
  by_cases e : j = s
  · rw [e,jump ha hs]
    exact Ne.symm neq
  rw [stair ha j (by omega) (by omega)]
  omega

include ha hs in
lemma second : a (s+1) = s+2 := by
  have low := above ha hs (show s ≤ s+1 by omega)
  have f := stair ha (s-1) (by omega) (by omega)
  have g := jump ha hs
  have h := ha.2 (s+1) (by omega)
  have sub : s+1-2 = s-1 := by omega
  apply le_antisymm
  · apply h.2
    refine ⟨by omega,next_fresh ha hs (by omega) (by omega),?_⟩
    intro _
    rw [sub,Nat.add_sub_cancel,f,g]
    exact Or.inl ⟨3,by omega⟩
  · by_contra! bad
    have tr := h.1.2.2 (by omega)
    rw [sub,Nat.add_sub_cancel,f,g] at tr
    rcases tr with d|d|d
    · exact between_multiples 2 (by omega) (by omega) d
    · exact between_multiples 1 (by omega) (by omega) d
    · exact between_multiples 2 (by omega) (by omega) d

include ha in
lemma third (large : 44 ≤ s) : a (s+2) = s+11 := by
  have hs : 10 ≤ s := by omega
  have low := above ha hs (show s ≤ s+2 by omega)
  have f := jump ha hs
  have g := second ha hs
  have h := ha.2 (s+2) (by omega)
  have sub : s+2-1 = s+1 := by omega
  apply le_antisymm
  · apply h.2
    refine ⟨by omega,?_,?_⟩
    · intro j hj
      by_cases e : j = s+1
      · rw [e,g];omega
      exact next_fresh ha hs (by omega) (by omega) j (by omega)
    · intro _
      rw [sub,Nat.add_sub_cancel,f,g]
      exact Or.inr (Or.inl ⟨3,by omega⟩)
  · by_contra! bad
    have tr := h.1.2.2 (by omega)
    rw [sub,Nat.add_sub_cancel,f,g] at tr
    rcases tr with d|d|d
    · exact between_multiples 1 (by omega) (by omega) d
    · exact between_multiples 2 (by omega) (by omega) d
    · exact between_multiples 2 (by omega) (by omega) d

/-- Select the first new divisor of the sum of the two preceding terms.
In the three case the quotient s+2 is already taken, so skip it. -/
lemma cut_exists {n : ℕ} (large : 44 ≤ n) :
    ∃ t z : ℕ, 2 ≤ t ∧ n < z ∧ z%9 ≠ (n+2)%9 ∧
      ((n%3 = 1 ∧ 3*z+23 = 2*n+18*t ∧ (z ≤ n+6 ∨ z = n+8)) ∨
       (n%3 ≠ 1 ∧ 5*z+23 = 2*n+18*t ∧ z ≤ n+18)) := by
  by_cases c : n%3 = 1
  · let k := (n+23)/18+1
    let u := (2*n+18*k-23)/3
    have b : n < u ∧ u ≤ n+6 ∧ 3*u+23 = 2*n+18*k := by unfold u k;omega
    by_cases hit : u = n+2
    · exact ⟨k+1,u+6,by omega,by omega,by omega,Or.inl ⟨c,by omega,by omega⟩⟩
    exact ⟨k,u,by omega,b.1,by omega,Or.inl ⟨c,b.2.2,Or.inl b.2.1⟩⟩
  · let k := (3*n+23)/18+1
    let t := k + (1+n+4*k)%5
    let z := (2*n+18*t-23)/5
    have b : n < z ∧ z ≤ n+18 ∧ 5*z+23 = 2*n+18*t := by unfold z t k;omega
    exact ⟨t,z,by omega,b.1,by omega,Or.inr ⟨c,b.2.2,b.2.1⟩⟩

/-- Test a candidate v no larger than the next term u of the
progression. Besides continuing, the only possibilities are going
back three steps or dividing the preceding sum by three or five. -/
lemma options {u v n : ℕ} (hn : 44 ≤ n) (low : n < v) (le : v ≤ u)
    (upper : 2*u ≤ 5*n+117) (tr : DivisibilityTriple (u-18) (u-9) v) :
    v = u ∨ v = u-27 ∨ 3*v + 27 = 2*u ∨ 5*v + 27 = 2*u := by
  rcases tr with d|d|d
  · by_cases same : v = u
    · exact Or.inl same
    by_cases lt : v < u-27
    · exact False.elim (between_multiples 1 (by omega) (by omega) d)
    by_cases hi : u-27 < v
    · exact False.elim (between_multiples 2 (by omega) (by omega) d)
    omega
  · by_cases lt : v < u
    · exact False.elim (between_multiples 1 (by omega) (by omega) d)
    omega
  · obtain ⟨k,eq⟩ := d
    have h : k < 7 := by
      by_contra! g
      have := Nat.mul_le_mul_left v g
      omega
    interval_cases k <;> omega

lemma choice {t z j n v : ℕ} (large : 44 ≤ n)
    (branch : ((n%3 = 1 ∧ 3*z+23 = 2*n+18*t ∧ (z ≤ n+6 ∨ z = n+8)) ∨
       (n%3 ≠ 1 ∧ 5*z+23 = 2*n+18*t ∧ z ≤ n+18)))
    (upper : j ≤ t) (low : n < v) (fresh : v ≠ n+2)
    (jumped : 3*v + 27 = 2*(n+2+9*j) ∨ 5*v + 27 = 2*(n+2+9*j)) :
    j = t ∧ v = z := by
  rcases branch with ⟨c,h,g⟩|⟨c,h,g⟩ <;>
    rcases jumped with h'|h' <;> omega

set_option maxHeartbeats 800000 in
include ha in
theorem opening (large : 44 ≤ s) {t z : ℕ} (ht : 2 ≤ t) (hz : s < z)
    (new : z%9 ≠ (s+2)%9) (branch : ((s%3 = 1 ∧ 3*z+23 = 2*s+18*t ∧ (z ≤ s+6 ∨ z = s+8)) ∨
       (s%3 ≠ 1 ∧ 5*z+23 = 2*s+18*t ∧ z ≤ s+18))) :
    ∀ j ≤ t, a (s+1+j) = if j < t then s+2+9*j else z := by
  have hs : 10 ≤ s := by omega
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro bound
    by_cases j0 : j = 0
    · subst j
      simpa [show 0 < t by omega] using second ha hs
    by_cases j1 : j = 1
    · subst j
      simpa [show 1 < t by omega,show s+2+9 = s+11 by omega] using third ha large
    let u := s+2+9*j
    let v := if j < t then u else z
    have prev (k : ℕ) (hk : k < j) : a (s+1+k) = s+2+9*k := by
      rw [ih k hk (by omega),if_pos (by omega)]
    have x : a (s+1+j-2) = u-18 := by
      rw [show s+1+j-2 = s+1+(j-2) by omega,prev (j-2) (by omega)]
      unfold u; omega
    have y : a (s+1+j-1) = u-9 := by
      rw [show s+1+j-1 = s+1+(j-1) by omega,prev (j-1) (by omega)]
      unfold u; omega
    have size : 2*u ≤ 5*s+117 := by unfold u; omega
    have base : v ≤ u ∧ s < v ∧ v ≠ 2*s-5 := by
      unfold v u
      split <;> omega
    have step := ha.2 (s+1+j) (by omega)
    have lim : a (s+1+j) ≤ v := by
      apply step.2
      refine ⟨by omega,?_,?_⟩
      · intro l hl
        rcases lt_or_ge l (s+1) with lt|ge
        · exact next_fresh ha hs base.2.1 base.2.2 l lt
        obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le ge
        rw [eq,prev k (by omega)]
        unfold v u
        split <;> omega
      · intro _
        rw [x,y]
        by_cases b : j < t
        · have e : v = u := if_pos b
          rw [e]
          exact Or.inr (Or.inl ⟨2,by unfold u;omega⟩)
        have e : v = z := if_neg b
        rw [e]
        refine Or.inr (Or.inr ?_)
        rcases branch with h|h
        · exact ⟨3,by unfold u;omega⟩
        exact ⟨5,by unfold u;omega⟩
    have tr := step.1.2.2 (by omega)
    rw [x,y] at tr
    have low := above ha hs (show s ≤ s+1+j by omega)
    change a (s+1+j) = v
    rcases options large low (lim.trans base.1) size tr with eq|eq|div
    · omega
    · by_cases h : j = 2
      · unfold u at eq;omega
      have ne := step.1.2.1 (s+1+(j-3)) (by omega)
      rw [prev (j-3) (by omega)] at ne
      unfold u at eq
      omega
    · have fresh : a (s+1+j) ≠ s+2 := by
        rw [← second ha hs]
        exact Ne.symm (step.1.2.1 (s+1) (by omega))
      obtain ⟨jz,e⟩ := choice large branch bound low fresh div
      rw [e]
      unfold v
      rw [if_neg (by omega)]

/-- The threshold 44 in the opening formula cannot be lowered.
At 43 the parameters are t = 5 and z = 51, but the predicted fourth
step after s+2 repeats 2*s-5. -/
theorem collision (b : ℕ → ℕ) (hb : Greedy b 43) :
    b (43+1+4) ≠ 43+2+9*4 := by
  have jump' := jump hb (by decide)
  intro eq
  have e : b (43+1+4) = b 43 := by omega
  have bad := inj hb e
  omega

lemma cut_unique {t z v w : ℕ} (hz : s < z) (hw : s < w)
    (new : z%9 ≠ (s+2)%9) (other : w%9 ≠ (s+2)%9)
    (one : ((s%3 = 1 ∧ 3*z+23 = 2*s+18*t ∧ (z ≤ s+6 ∨ z = s+8)) ∨
       (s%3 ≠ 1 ∧ 5*z+23 = 2*s+18*t ∧ z ≤ s+18)))
    (two : ((s%3 = 1 ∧ 3*w+23 = 2*s+18*v ∧ (w ≤ s+6 ∨ w = s+8)) ∨
       (s%3 ≠ 1 ∧ 5*w+23 = 2*s+18*v ∧ w ≤ s+18))) :
    t = v ∧ z = w := by
  rcases one with h|h <;> rcases two with g|g <;> omega

include ha hs in
lemma after_stair {i : ℕ} (hi : 1 ≤ i) (pair : a (i-1)+1 = a i)
    (top : ∀ j ≤ i, a j ≤ a i) : s+2 ≤ i ∧ 2*s-5 ≤ a i := by
  have lt : s ≤ i := by
    by_contra! early
    have e := stair ha i hi early
    have u := top 0 (by omega)
    rw [ha.1] at u
    omega
  have high := top s lt
  rw [jump ha hs] at high
  refine ⟨?_,high⟩
  by_contra! bad
  rcases (show i = s ∨ i = s+1 by omega) with rfl|e
  · have x := stair ha (i-1) (by omega) (by omega)
    omega
  rw [e,second ha hs] at high
  omega

include ha in
lemma after_run {t z i : ℕ} (large : 44 ≤ s) (ht : 2 ≤ t)
    (run : ∀ j ≤ t, a (s+1+j) = if j < t then s+2+9*j else z)
    (hi : 1 ≤ i) (pair : a (i-1)+1 = a i) (top : ∀ j ≤ i, a j ≤ a i) :
    s+1+t ≤ i ∧ s+2+9*(t-1) ≤ a i := by
  have st := (after_stair ha (by omega) hi pair top).1
  have lim : s+1+t ≤ i := by
    by_contra! early
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ i by omega)
    have p : i-1 = s+1+(j-1) := by omega
    rw [p,hj,run (j-1) (by omega),if_pos (by omega),run j (by omega),if_pos (by omega)] at pair
    omega
  have h := top (s+1+(t-1)) (by omega)
  rw [run (t-1) (by omega),if_pos (by omega)] at h
  exact ⟨lim,h⟩

include ha in
/-- Every odd value up to the maximum needs a slot. Some slots are
already occupied by even entries in the staircase and the long run. -/
lemma count_slots {t z i : ℕ} (large : 44 ≤ s)
    (run : ∀ j ≤ t, a (s+1+j) = if j < t then s+2+9*j else z)
    (lim : s+1+t ≤ i) (all : ∀ m ≤ a i, Odd m → ∃ j ≤ i, a j = m) :
    (a i+1)/2 + ((s-1)/2+t/2) ≤ i+1 := by
  let O := (range (i+1)).filter fun j => Odd (a j)
  let E := (range (i+1)).filter fun j => ¬Odd (a j)
  have hO : (a i+1)/2 ≤ O.card := by
    rw [← card_range ((a i+1)/2)]
    refine le_trans ?_ (card_image_le (f := a) (s := O))
    apply card_le_card_of_injOn (fun k => 2*k+1)
    · intro k hk
      have b := mem_range.mp hk
      have odd : Odd (2*k+1) := ⟨k,rfl⟩
      obtain ⟨j,le,eq⟩ := all (2*k+1) (by omega) odd
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),eq.symm ▸ odd⟩,eq⟩
    · intro x _ y _ eq
      change 2*x+1 = 2*y+1 at eq
      omega
  let r := (s-1)/2
  let g := fun k : ℕ => if k < r then 2*k+2 else s+1+(2*(k-r)+s%2)
  have hE : r+t/2 ≤ E.card := by
    rw [← card_range (r+t/2)]
    apply card_le_card_of_injOn g
    · intro k hk
      have b := mem_range.mp hk
      apply mem_filter.mpr
      constructor
      · rw [mem_range]
        unfold g r
        split <;> omega
      · by_cases low : k < r
        · have c : 2*k+2 < s := by unfold r at low;omega
          rw [show g k = 2*k+2 from if_pos low,stair ha _ (by omega) c]
          rintro ⟨x,h⟩
          omega
        have b' : 2*(k-r)+s%2 < t := by omega
        rw [show g k = s+1+(2*(k-r)+s%2) from if_neg low,run _ b'.le,if_pos b']
        rintro ⟨x,h⟩
        omega
    · intro x _ y _ eq
      unfold g r at eq
      split_ifs at eq <;> omega
  have sum : O.card + E.card = i+1 := by
    unfold O E
    rw [card_filter_add_card_filter_not,card_range]
  exact (Nat.add_le_add hO hE).trans sum.le

include ha in
theorem window {i : ℕ} (large : 44 ≤ s)
    (hi : 1 ≤ i) (pair : a (i-1)+1 = a i) (top : ∀ j ≤ i, a j ≤ a i)
    (all : ∀ m ≤ a i, Odd m → ∃ j ≤ i, a j = m) :
    (s%3 = 1 → 55*s ≤ 36*i+144) ∧ (s%3 ≠ 1 → 11*s+6 ≤ 6*i) := by
  obtain ⟨t,z,ht,hz,new,branch⟩ := cut_exists large
  have run := opening ha large ht hz new branch
  obtain ⟨lim,b⟩ := after_run ha large ht run hi pair top
  have early := (after_stair ha (by omega) hi pair top).2
  have count := count_slots ha large run lim all
  rcases branch with h|h <;> omega

include ha in
lemma record_bound {i : ℕ} (large : 44 ≤ s) (mod : s%3 ≠ 1)
    (hi : 1 ≤ i) (pair : a (i-1)+1 = a i) (top : ∀ j ≤ i, a j ≤ a i) :
    5*s+14 ≤ 2*a i := by
  obtain ⟨t,z,ht,hz,new,branch⟩ := cut_exists large
  have run := opening ha large ht hz new branch
  have height := (after_run ha large ht run hi pair top).2
  omega

/-- The old maximum h is already present before the last odd hole x
is filled. When x is below h, divisibility in the next triple of
interest gives x as a proper divisor of 2h+3. -/
lemma divisor_case {x h : ℕ} (lo : 1 < x) (hi : x < h)
    (tr : DivisibilityTriple x (h+1) (h+2)) :
    Odd x ∧ x ∣ 2*h+3 ∧ (3*x = 2*h+3 ∨ 5*x ≤ 2*h+3) := by
  have dv : x ∣ 2*h+3 := by
    rcases tr with d|d|d
    · rwa [show 2*h+3=h+1+(h+2) by omega]
    · exact False.elim (between_multiples 1 (by omega) (by omega) d)
    exact False.elim (between_multiples 1 (by omega) (by omega) d)
  refine ⟨?_,dv,?_⟩
  · by_contra no
    have two := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)).trans dv
    omega
  obtain ⟨q,eq⟩ := dv
  by_cases big : 5 ≤ q
  · right
    have b := Nat.mul_le_mul_left x big
    omega
  interval_cases q <;> omega

set_option maxHeartbeats 700000 in
include ha hs in
theorem last_hole (exists_stop : ∃ i, (1 ≤ i ∧ a (i-1)+1 = a i ∧ (∀ j ≤ i, a j ≤ a i) ∧
      (∀ m ≤ a i, Odd m → ∃ j ≤ i, a j = m) ∧ ∃ j ≤ i, a j = a i-2)) :
    ∃ k h, s+1 ≤ k ∧ 2*s-5 ≤ h ∧ (44 ≤ s → s%3 ≠ 1 → 5*s+10 ≤ 2*h) ∧
      s < a k ∧ a k < h ∧ Odd (a k) ∧
      (∀ j ≤ k, a j ≤ h) ∧ (∃ j ≤ k, a j = h) ∧
      (∀ m ≤ h, Odd m → ∃ j ≤ k, a j = m) ∧
      a k ∣ 2*h+3 ∧ (3*a k = 2*h+3 ∨ 5*a k ≤ 2*h+3) ∧
      DivisibilityTriple (a (k-1)) (a k) (h+1) ∧
      ∀ e : ℕ, 0 < e → e ≤ h → Even e → (∀ j ≤ k, a j ≠ e) →
        ¬ (DivisibilityTriple (a (k-1)) (a k) e ∨ DivisibilityTriple (a k) (h+1) e) := by
  classical
  let T := fun i : ℕ => (1 ≤ i ∧ a (i-1)+1 = a i ∧ (∀ j ≤ i, a j ≤ a i) ∧
      (∀ m ≤ a i, Odd m → ∃ j ≤ i, a j = m) ∧ ∃ j ≤ i, a j = a i-2)
  have stop : ∃ i, T i := exists_stop
  let i := Nat.find stop
  have now : T i := Nat.find_spec stop
  obtain ⟨hi,pair,top,odds,l,ll,el⟩ := now
  have bound := after_stair ha hs hi pair top
  let k := i-2
  let h := a i-2
  have ix : i = k+2 := by unfold k;omega
  have ai : a i = h+2 := by unfold h;omega
  have prev : a (k+1) = h+1 := by
    rw [show k+1 = i-1 by omega]
    omega
  have max' (j : ℕ) (hj : j ≤ k) : a j ≤ h := by
    have b := top j (by omega)
    have x := (ha.2 i (by omega)).1.2.1 j (by omega)
    have y := (ha.2 (k+1) (by omega)).1.2.1 j (by omega)
    omega
  have first : s+1 ≤ k := by
    by_contra! e
    have ks : k = s := by omega
    rw [ks,second ha hs] at prev
    omega
  have old : 2*s-5 ≤ h := (jump ha hs) ▸ max' s (by omega)
  have bonus (large : 44 ≤ s) (mod : s%3 ≠ 1) : 5*s+10 ≤ 2*h := by
    have := record_bound ha large mod hi pair top
    omega
  have loc (j : ℕ) (u : j ≤ i) (v : a j ≤ h) : j ≤ k := by
    by_contra! bad
    rcases (show j = k+1 ∨ j = i by omega) with e|e
    · rw [e,prev] at v;omega
    rw [e,ai] at v;omega
  have seen (m : ℕ) (le : m ≤ h) (odd : Odd m) : ∃ j ≤ k, a j = m := by
    obtain ⟨j,u,e⟩ := odds m (by omega) odd
    exact ⟨j,loc j u (by omega),e⟩
  have low := above ha hs (show s ≤ k by omega)
  have exact' : a k < h := by
    by_contra! ge
    have same := (max' k le_rfl).antisymm ge
    have used : ∃ j < i, a j = h-1 := by
      by_contra! absent
      have test : Admissible a i (h-1) := by
        refine ⟨by omega,absent,fun _ => ?_⟩
        rw [show i-2 = k by omega,show i-1=k+1 by omega,same,prev]
        exact Or.inl ⟨2,by omega⟩
      have := (ha.2 i (by omega)).2 test
      omega
    obtain ⟨j,hj,ej⟩ := used
    have minimal : ¬ T (k+1) := Nat.find_min stop (show k+1 < i by omega)
    apply minimal
    refine ⟨by omega,by rw [Nat.add_sub_cancel,prev,same],?_,?_,j,by omega,by omega⟩
    · intro v hv
      rcases eq_or_lt_of_le hv with rfl|lt
      · exact le_rfl
      exact (max' v (by omega)).trans (by omega)
    · intro m le odd
      by_cases mh : m ≤ h
      · obtain ⟨v,u,ev⟩ := seen m mh odd
        exact ⟨v,by omega,ev⟩
      exact ⟨k+1,le_rfl,by omega⟩
  have tr := (ha.2 i (by omega)).1.2.2 (by omega)
  rw [show i-2 = k by omega,show i-1=k+1 by omega,prev,ai] at tr
  obtain ⟨odd,dv,kind⟩ := divisor_case (by omega : 1 < a k) exact' tr
  have init := (ha.2 (k+1) (by omega)).1.2.2 (by omega)
  rw [show k+1-2 = k-1 by omega,Nat.add_sub_cancel,prev] at init
  refine ⟨k,h,first,old,bonus,low,exact',odd,max',⟨l,loc l ll el.le,el⟩,seen,dv,kind,init,?_⟩
  intro e pos le _ missing test
  rcases test with b|b
  · have ok : Admissible a (k+1) e := by
      refine ⟨pos,fun j hj => missing j (by omega),fun _ => ?_⟩
      rwa [show k+1-2 = k-1 by omega,Nat.add_sub_cancel]
    have := (ha.2 (k+1) (by omega)).2 ok
    omega
  have ok : Admissible a i e := by
    refine ⟨pos,?_,fun _ => ?_⟩
    · intro j hj
      by_cases small : j ≤ k
      · exact missing j small
      rw [show j=k+1 by omega,prev]
      omega
    rwa [show i-2=k by omega,show i-1=k+1 by omega,prev]
  have := (ha.2 i (by omega)).2 ok
  omega

include ha hs in
lemma obstruction (target : OMA.R_oeis_a281409_R1.H2) {k h : ℕ} (hk : s+1 ≤ k)
    (top : ∀ j ≤ k, a j ≤ h) (old : ∃ j ≤ k, a j = h)
    (all : ∀ m ≤ h, Odd m → ∃ j ≤ k, a j = m)
    (test : DivisibilityTriple (a (k-1)) (a k) (h+1)) (d : a k ∣ 2*h+3) :
    ∃ e : ℕ, 0 < e ∧ e ≤ h ∧ Even e ∧ (∀ j ≤ k, a j ≠ e) ∧
      (DivisibilityTriple (a (k-1)) (a k) e ∨ DivisibilityTriple (a k) (h+1) e) := by
  by_contra absent
  have even {e : ℕ} (le : e ≤ h) (free : ∀ j ≤ k, a j ≠ e) : Even e := by
    by_contra odd
    obtain ⟨j,l,eq⟩ := all e le (Nat.not_even_iff_odd.mp odd)
    exact free j l eq
  have step := ha.2 (k+1) (by omega)
  have next : a (k+1) = h+1 := by
    have ok : Admissible a (k+1) (h+1) := by
      refine ⟨by omega,fun j hj => ?_,fun _ => ?_⟩
      · have := top j (by omega)
        omega
      rwa [show k+1-2=k-1 by omega,Nat.add_sub_cancel]
    apply le_antisymm (step.2 ok)
    by_contra! low
    have free (j : ℕ) (hj : j ≤ k) := step.1.2.1 j (by omega)
    have tr := step.1.2.2 (by omega)
    rw [show k+1-2=k-1 by omega,Nat.add_sub_cancel] at tr
    exact absent ⟨_,step.1.1,by omega,even (by omega) free,free,Or.inl tr⟩
  have step' := ha.2 (k+2) (by omega)
  have final : a (k+2) = h+2 := by
    have ok : Admissible a (k+2) (h+2) := by
      refine ⟨by omega,?_,fun _ => ?_⟩
      · intro j hj
        by_cases small : j ≤ k
        · have := top j small
          omega
        rw [show j=k+1 by omega,next];omega
      rw [Nat.add_sub_cancel,show k+2-1=k+1 by omega,next]
      exact Or.inl (by rwa [show h+1+(h+2)=2*h+3 by omega])
    apply le_antisymm (step'.2 ok)
    by_contra! low
    have free (j : ℕ) (hj : j ≤ k) := step'.1.2.1 j (by omega)
    have neq := step'.1.2.1 (k+1) (by omega)
    have tr := step'.1.2.2 (by omega)
    rw [Nat.add_sub_cancel,show k+2-1=k+1 by omega,next] at tr
    exact absent ⟨_,step'.1.1,by omega,even (by omega) free,free,Or.inr tr⟩
  apply target s hs a ha (k+2)
  change (1 ≤ (k+2) ∧ a ((k+2)-1)+1 = a (k+2) ∧ (∀ j ≤ (k+2), a j ≤ a (k+2)) ∧
      (∀ m ≤ a (k+2), Odd m → ∃ j ≤ (k+2), a j = m) ∧ ∃ j ≤ (k+2), a j = a (k+2)-2)
  refine ⟨by omega,by rw [show k+2-1=k+1 by omega];omega,?_,?_,?_⟩
  · intro j hj
    by_cases small : j ≤ k
    · have := top j small
      omega
    rcases (show j = k+1 ∨ j = k+2 by omega) with e|e <;> rw [e]
    omega
  · intro m le odd
    by_cases low : m ≤ h
    · obtain ⟨j,small,hit⟩ := all m low odd
      exact ⟨j,by omega,hit⟩
    rcases (show m = h+1 ∨ m = h+2 by omega) with e|e
    · exact ⟨k+1,by omega,by omega⟩
    exact ⟨k+2,le_rfl,by omega⟩
  · obtain ⟨j,l,e⟩ := old
    exact ⟨j,by omega,by omega⟩

end Sequence

lemma rotate (x y z : ℕ) :
    DivisibilityTriple x y z ↔ DivisibilityTriple y z x := by
  unfold DivisibilityTriple
  rw [add_comm z x,add_comm y x]
  tauto

lemma near {r v : ℕ} (hr : 0 < r) (hi : v ≤ 3*r) :
    DivisibilityTriple v (2*r+1) (3*r+1) ↔ v = r ∨ v = r+1 ∨ v ∣ 5*r+2 := by
  constructor
  · rintro (a|b|c)
    · exact Or.inr (Or.inr (by rwa [show 5*r+2 = 2*r+1+(3*r+1) by omega]))
    · by_cases eq : v = r+1
      · exact Or.inr (Or.inl eq)
      rcases lt_or_gt_of_ne eq with lo|gt
      · exact False.elim (between_multiples 1 (by omega) (by omega) b)
      exact False.elim (between_multiples 2 (by omega) (by omega) b)
    · by_cases eq : v = r
      · exact Or.inl eq
      rcases lt_or_gt_of_ne eq with lo|gt
      · exact False.elim (between_multiples 0 (by omega) (by omega) c)
      exact False.elim (between_multiples 1 (by omega) (by omega) c)
  rintro (e|e|dv)
  · exact Or.inr (Or.inr ⟨1,by omega⟩)
  · exact Or.inr (Or.inl ⟨2,by omega⟩)
  exact Or.inl (by rwa [show 2*r+1+(3*r+1) = 5*r+2 by omega])

theorem main : H1 → H2 → OMA.R_oeis_a281409_R1.H2 := by
  intro close far s hs a ha i bad
  obtain ⟨k,h,late,large,bonus,lo,high,odd,top,old,all,dv,kind,init,none⟩ :=
    last_hole ha hs ⟨i,bad⟩
  rcases kind with near'|far'
  · obtain ⟨r,x⟩ := odd
    have hr : 0 < r := by omega
    have eq : h = 3*r := by omega
    subst h
    have first := (near hr (top (k-1) (by omega))).mp (by rw [← x];exact init)
    obtain ⟨e,p,b,even,free,ob⟩ := close s hs a ha k r late large (by intro h m;have := bonus h m;omega)
      x top old all first
    apply none e p b even free
    refine ob.imp_right ?_
    intro t
    rw [x,← rotate e]
    exact (near hr b).mpr t
  · obtain ⟨e,p,b,even,free,ob⟩ := far s hs a ha k h late large bonus lo odd dv far' top old all init
    exact none e p b even free ob

/-- Every failure of either obstruction test gives two consecutive
records, a terminal prefix and hence a linear tail. -/
theorem necessary (target : OMA.R_oeis_a281409_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro s hs a ha k r late large _ x top old all test
    have hr : 0 < r := by omega
    have first : DivisibilityTriple (a (k-1)) (a k) (3*r+1) := by
      rw [x]
      exact (near hr (top _ (by omega))).mpr test
    have d : a k ∣ 2*(3*r)+3 := ⟨3,by omega⟩
    obtain ⟨e,p,b,even,free,ob⟩ := obstruction ha hs target late top old all first d
    refine ⟨e,p,b,even,free,ob.imp_right ?_⟩
    intro t
    rw [x,← rotate e] at t
    exact (near hr b).mp t
  · intro s hs a ha k h late _ _ _ _ dv _ top old all test
    exact obstruction ha hs target late top old all test dv

end OMA.R_oeis_a281409_R1_H2_R1
