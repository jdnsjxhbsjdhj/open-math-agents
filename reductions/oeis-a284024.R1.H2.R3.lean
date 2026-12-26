import OMAReductions.R_oeis_a284024_R1

/-!
# Rule 782 from finite windows on expanding diamonds

A star consists of one site and its four neighbours. Write r for the Manhattan
distance from the seed and m for the distance from the nearer axis.

The first question concerns four-step returns along the axes. The second
concerns finite tests in each remaining row. It allows each star to choose a
different period. Moving one lattice step changes the start time by at most
six and increases the period bound by at most two. The extra comparisons
in a window are exactly what is needed to rewind a neighbouring site.

The moving-front argument gives a finite horizontal cutoff in every row.
No fixed width of strip, global time period, or arbitrary boundary condition
is assumed. The conditions are sufficient. Their necessity is not claimed.

-- Credit: @ipt01titus
The axis reduction is by @NOELOO6.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/oeis-a284024.R1.lean (via LTS Wiki)
-/

namespace OMA.R_oeis_a284024_R1_H2_R3
open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782

/-- A four-step return of each star in the strip along the axes. -/
def H1 : Prop :=
  ∀ i j : ℤ, 2 ≤ i.natAbs + j.natAbs → min i.natAbs j.natAbs ≤ 2 →
    let r := i.natAbs + j.natAbs
    let m := min i.natAbs j.natAbs
    let a := min (6*r+8) (r+65)
    ∀ t : ℕ, a ≤ t → t ≤ a + 2*m + 11 →
      ∀ u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 →
        cell 782 (t+4) u v = cell 782 t u v

/-- Two rays on the next layer that agree once stay equal if their inputs agree.
Only the neighbour behind the new site is on the same layer. -/
lemma rays (d P Q : ℕ)
    (drive : ∀ t : ℕ, P ≤ t → ∀ x y : ℤ, (t : ℤ) < x+d →
      cell 782 (t+Q) (x+Q) y = cell 782 t x y)
    (t : ℕ) (ht : P ≤ t) (x y : ℤ) (hx : (t : ℤ) ≤ x+d)
    (start : cell 782 (t+Q) (x+Q) y = cell 782 t x y) (n : ℕ) :
    cell 782 (t+n+Q) (x+n+Q) y = cell 782 (t+n) (x+n) y := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have hs : P ≤ t+n := by omega
    rw [show t+n.succ+Q=t+n+Q+1 by omega, show t+n.succ=t+n+1 by omega,
      show x+(n.succ : ℤ)+Q=x+n+1+Q by omega, show x+(n.succ : ℤ)=x+n+1 by omega,
      Rule782Core.evolve, Rule782Core.evolve (t+n) (x+n+1) y,
      show x+n+1+Q+1=x+n+1+1+Q by omega, show x+n+1+Q-1=x+n+Q by omega,
      show x+n+1-1=x+n by omega, ih, drive _ hs (x+n+1) y (by omega),
      drive _ hs (x+n+1+1) y (by omega), drive _ hs (x+n+1) (y+1) (by omega),
      drive _ hs (x+n+1) (y-1) (by omega)]

lemma twoStates (a b c e : Bool) (ab : b = a → c = b)
    (bc : c = b → e = c) (ac : c = a → e = b) : e = b := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all

/-- Moving depth less than d has period 2^d from time 2^d on.
The one-bit return argument follows the observation in the notes by @12fn
and @yuka30240. It needs no state-count bound for the full triangle. -/
lemma dyadic (d : ℕ) :
    ∀ t : ℕ, 2^d ≤ t → ∀ x y : ℤ, (t : ℤ) < x+d →
      cell 782 (t+2^d) (x+↑(2^d : ℕ)) y = cell 782 t x y := by
  induction d with
  | zero =>
    intro t ht x y hx
    rw [cell_outside _ _ _ (by omega), cell_outside _ _ _ (by omega)]
  | succ d ih =>
    intro t ht x y hx
    rw [pow_succ] at ht ⊢
    let P : ℕ := 2^d
    have hP : P ≤ t := by omega
    have twice : ∀ s : ℕ, P ≤ s → ∀ u v : ℤ, (s : ℤ) < u+d →
        cell 782 (s+P*2) (u+↑(P*2 : ℕ)) v = cell 782 s u v := by
      intro s hs u v hu
      rw [show s+P*2=s+P+P by omega, show u+↑(P*2 : ℕ)=u+P+P by omega]
      exact (ih (s+P) (by omega) (u+P) v (by omega)).trans (ih s hs u v hu)
    apply twoStates (cell 782 (t-P) (x-P) y) _ (cell 782 (t+P) (x+P) y)
    · intro h
      have z := rays d P P ih (t-P) (by omega) (x-P) y (by omega) (by
        rw [show t-P+P=t by omega, sub_add_cancel]; exact h) P
      rwa [show t-P+P=t by omega, sub_add_cancel] at z
    · intro h
      have z := rays d P P ih t hP x y (by omega) h P
      rw [show t+P+P=t+P*2 by omega, show x+P+P=x+↑(P*2 : ℕ) by omega] at z
      exact z
    · intro h
      have z := rays d P (P*2) twice (t-P) (by omega) (x-P) y (by omega) (by
        rw [show t-P+P*2=t+P by omega, show x-P+↑(P*2 : ℕ)=x+P by omega]; exact h) P
      rw [show t-P+P=t by omega, sub_add_cancel] at z
      exact z

/-- Away from the strip, each row has a finite test. The permitted period, length of
the observation window and horizontal cutoff depend only on the row number y. -/
def H2 : Prop :=
  ∀ x y : ℕ, 3 ≤ y → y ≤ x → x < 2 * 2^(10*y+72) →
    let a := min (6*(x+y)+8) (x+6*y+55)
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*y+4 ∧
      ∀ t : ℕ, a ≤ t → t ≤ a+2*y+11 →
        ∀ u v : ℤ, (u-x).natAbs + (v-y).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v

lemma powBound (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Once the start time is on the linear branch, translating the star also
translates both ends of its window. The whole test is inside the moving layer. -/
lemma wholeRow (g : H2) (x y : ℕ) (hy : 3 ≤ y) (hx : y ≤ x) :
    let a := min (6*(x+y)+8) (x+6*y+55)
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*y+4 ∧
      ∀ t : ℕ, a ≤ t → t ≤ a+2*y+11 →
        ∀ u v : ℤ, (u-x).natAbs + (v-y).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    let P : ℕ := 2^(10*y+72)
    by_cases small : x < 2*P
    · exact g x y hy hx small
    have big : 10*y+72 < P := powBound _
    obtain ⟨p,hp,bp,per⟩ := ih (x-P) (by omega) (by omega)
    refine ⟨p,hp,bp,?_⟩
    intro t lo hi u v dist
    have move (s : ℕ) (hs : t ≤ s) (hs' : s ≤ t+p) :
        cell 782 s u v = cell 782 (s-P) (u-P) v := by
      have z := dyadic (10*y+72) (s-P) (by omega) (u-P) v (by omega)
      rw [show s-P+2^(10*y+72)=s by omega, sub_add_cancel] at z
      exact z
    rw [move (t+p) (by omega) le_rfl, move t le_rfl (by omega), show t+p-P=t-P+p by omega]
    exact per (t-P) (by omega) (by omega) (u-P) v (by omega)

lemma bulk (g : H2) (i j : ℤ) (h : 3 ≤ min i.natAbs j.natAbs) :
    let r := i.natAbs + j.natAbs
    let m := min i.natAbs j.natAbs
    let a := min (6*r+8) (r+65+5*(m-2))
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*m+4 ∧
      ∀ t : ℕ, a ≤ t → t ≤ a + 2*m + 11 →
        ∀ u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v := by
  dsimp only
  by_cases e : j.natAbs ≤ i.natAbs
  · obtain ⟨p,hp,bp,w⟩ := wholeRow g i.natAbs j.natAbs (by omega) e
    refine ⟨p,hp,by omega,?_⟩
    intro t lo hi u v d
    rw [cell_natAbs (t+p), cell_natAbs t]
    exact w t (by omega) (by omega) _ _ (by omega)
  obtain ⟨p,hp,bp,w⟩ := wholeRow g j.natAbs i.natAbs (by omega) (by omega)
  refine ⟨p,hp,by omega,?_⟩
  intro t lo hi u v d
  rw [cell_natAbs (t+p), cell_natAbs t, cell_swap (t+p), cell_swap t]
  exact w t (by omega) (by omega) _ _ (by omega)

/-- No return test centred at the origin or its neighbours is needed.
The radius-two stars cover the punctured diamond, and the origin is always on. -/
lemma inner (h : H1) (t : ℕ) (lo : 20 ≤ t) (hi : t ≤ 31)
    (u v : ℤ) (hr : u.natAbs + v.natAbs ≤ 2) : cell 782 (t+4) u v = cell 782 t u v := by
  by_cases e : u.natAbs + v.natAbs = 2
  · exact h u v (by omega) (by omega) t (by omega) (by omega) u v (by simp)
  by_cases e' : u.natAbs + v.natAbs = 1
  · have d : (2*u).natAbs + (2*v).natAbs = 2 := by omega
    exact h (2*u) (2*v) (by omega) (by omega) t (by omega) (by omega) u v (by omega)
  have hu : u = 0 := by omega
  have hv : v = 0 := by omega
  rw [hu, hv, Rule782Core.origin, Rule782Core.origin]

/-- Choose a period separately at each site. -/
lemma windows (h : H1) (g : H2) (i j : ℤ) :
    let r := i.natAbs + j.natAbs
    let m := min i.natAbs j.natAbs
    let a := max 20 (min (6*r+8) (r+65+5*(m-2)))
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*m+4 ∧ (r ≤ 2 → p = 4) ∧
      ∀ t : ℕ, a ≤ t → t ≤ a + 2*m + 11 →
        ∀ u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v := by
  dsimp only
  by_cases hr : i.natAbs + j.natAbs < 2
  · refine ⟨4, by decide, by omega, fun _ => rfl, ?_⟩
    intro t lt ht u v huv
    exact inner h t (by omega) (by omega) u v (by omega)
  by_cases hs : min i.natAbs j.natAbs ≤ 2
  · refine ⟨4, by decide, by omega, fun _ => rfl, ?_⟩
    intro t lt ht
    exact h i j (by omega) hs t (by omega) (by omega)
  obtain ⟨p,hp,bp,hp'⟩ := bulk g i j (by omega)
  refine ⟨p,hp,bp,by omega,?_⟩
  intro t lt ht
  exact hp' t (by omega) (by omega)

-- A neighbour of period q supplies its values past the checked window.
-- Rewind both ends by q until the two times have a recorded comparison.
lemma rewind (f : ℕ → Bool) (p q a b d s : ℕ) (hq : 0 < q)
    (ha : a ≤ s) (hab : a + q ≤ b+1) (hd : d+q ≤ b+1)
    (base : ∀ t, a ≤ t → t ≤ b → f (t+p) = f t)
    (past : ∀ t, d ≤ t → t+q ≤ s+p → f (t+q) = f t) :
    f (s+p) = f s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hb : s ≤ b
    · exact base s ha hb
    have left := past (s-q) (by omega) (by omega)
    have right := past (s-q+p) (by omega) (by omega)
    rw [show s-q+q=s by omega] at left
    rw [show s-q+p+q=s+p by omega] at right
    rw [right, left]
    exact ih (s-q) (by omega) (by omega) (fun t ht ht' => past t ht (by omega))

/-- Compare times in order of the later endpoint. Even when neighbouring
periods differ, both comparisons needed for a rewind are strictly earlier. -/
lemma propagate (p start : ℤ → ℤ → ℕ)
    (pos : ∀ i j, 0 < p i j)
    (size : ∀ i j, p i j ≤ 2 * min i.natAbs j.natAbs + 4)
    (slow : ∀ i j u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 → start u v ≤ start i j + 6)
    (win : ∀ i j : ℤ, ∀ t : ℕ, start i j ≤ t →
      t ≤ start i j + 2 * min i.natAbs j.natAbs + 11 →
      ∀ u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 →
        cell 782 (t+p i j) u v = cell 782 t u v)
    (n : ℕ) (i j : ℤ) (t : ℕ) (hn : t+p i j = n)
    (ht : start i j ≤ t) :
    cell 782 (t+p i j) i j = cell 782 t i j := by
  induction n using Nat.strong_induction_on generalizing i j t with
  | h n ih =>
    let a := start i j
    let b := a + 2 * min i.natAbs j.natAbs + 11
    by_cases hb : t ≤ b
    · exact win i j t ht hb i j (by simp)
    obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    have near (u v : ℤ) (huv : (u-i).natAbs + (v-j).natAbs ≤ 1) :
        cell 782 (s+p i j) u v = cell 782 s u v := by
      have close := slow i j u v huv
      have height : min u.natAbs v.natAbs ≤ min i.natAbs j.natAbs + 1 := by omega
      have lim := size u v
      apply rewind (fun k => cell 782 k u v) (p i j) (p u v) a b
        (start u v) s (pos u v) (by omega) (by omega) (by omega)
      · exact fun k l r => win i j k l r u v huv
      · intro k hk hk'
        exact ih (k+p u v) (by omega) u v k rfl hk
    rw [show s+1+p i j = s+p i j+1 by omega, Rule782Core.evolve, Rule782Core.evolve s i j,
      near i j (by simp), near (i+1) j (by omega), near (i-1) j (by omega),
      near i (j+1) (by omega), near i (j-1) (by omega)]

lemma four (h : H1) (g : H2) (t : ℕ) (ht : 20 ≤ t) :
    cell 782 (t+4) 1 0 = cell 782 t 1 0 := by
  choose p pos size fixed win using windows h g
  have e : p 1 0 = 4 := fixed 1 0 (by decide)
  let start (i j : ℤ) :=
    let r := i.natAbs + j.natAbs
    let m := min i.natAbs j.natAbs
    max 20 (min (6*r+8) (r+65+5*(m-2)))
  have slow (i j u v : ℤ) (d : (u-i).natAbs + (v-j).natAbs ≤ 1) :
      start u v ≤ start i j + 6 := by
    have radius : u.natAbs + v.natAbs ≤ i.natAbs + j.natAbs + 1 := by omega
    have height : min u.natAbs v.natAbs ≤ min i.natAbs j.natAbs + 1 := by omega
    dsimp only [start]
    omega
  have per := propagate p start pos size slow win (t+p 1 0) 1 0 t rfl (by simpa [start] using ht)
  exact e ▸ per

lemma axial (h : H1) (g : H2) (t : ℕ) (ht : 20 ≤ t) :
    cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hb : t < 24
    · interval_cases t
      · rw [cell_eq_gridVal 20 (by decide)]
        decide
      · rw [cell_eq_gridVal 21 (by decide)]
        decide
      · exact site22
      · exact site23
    have step := four h g (t-4) (by omega)
    rw [show t-4+4=t by omega] at step
    rw [step, ih (t-4) (by omega) (by omega), show (t-4)%4=t%4 by omega]

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1.H2 := by
  intro h g t ht odd off
  rw [axial h g t (by omega), decide_eq_false_iff_not] at off
  rw [axial h g (t+2) (by omega), decide_eq_true_eq]
  omega

end OMA.R_oeis_a284024_R1_H2_R3
