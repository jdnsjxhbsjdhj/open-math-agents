import OMAReductions.R_oeis_a268084_R1_H2_R1_H2_R2

-- Reduction oeis-a268084.R1.H2.R1.H2.R2.H2.R1 of step oeis-a268084.R1.H2.R1.H2.R2.H2
-- Credit: @a458312

/-!
# A268084: the last two letters via integer intervals

In the marked terminal x y [a] write k = count a x = count a y. For
at most two nonempty runs of the opposite letter, five_blocks proves
length x ≤ 2T unconditionally given a mixed square, even for a single
final a. The proof constructs intervals of classes and resolves the
rounding exceptions by finding additional classes.

For the other words, use the prefix path with horizontal steps for
the opposite letter. Column i runs from s i to s (i+1). A direction
(d,b) is counted once if three equally spaced columns have a common
point after shifting down by 0,b,2b. The six off-diagonal comparisons
of endpoints are necessary and sufficient (overlap). Each resulting
direction gives a distinct type of abelian square (hit).

If the final run of a has length at least k+1, the vertical directions
already cover the k term after doubling. H1 only needs to cover the
horizontal extent. When the final run has length between 2 and k, H2
is an interval count up to a cut at height k. Both problems exclude
the cases with at most one rising interior column and involve only
natural numbers, with no word or permutation data.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1
open OMA.S_oeis_a268084 Finset
open OMA.R_oeis_a268084_R1_H2_R1_H2_R2 (types_finite join_sq two_pure_runs count_reversal)

/-- If the final vertical segment has length at least the preceding
height, count just the directions with positive horizontal component.
This bound makes no parity assumption, and has no median parameter. -/
def H1 : Prop :=
  ∀ (t : ℕ) (s : ℕ → ℕ), s 0 = 0 → Monotone s → 2*s t ≤ s (t+1) →
    (∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1)) →
    t ≤ 2*{v : ℕ × ℕ | 0 < v.1 ∧ ∃ i : ℕ, i+2*v.1 ≤ t ∧
        s (i+v.1) ≤ s (i+1)+v.2 ∧ s (i+2*v.1) ≤ s (i+v.1+1)+v.2 ∧
        s (i+2*v.1) ≤ s (i+1)+2*v.2 ∧ s i+v.2 ≤ s (i+v.1+1) ∧
        s (i+v.1)+v.2 ≤ s (i+2*v.1+1) ∧ s i+2*v.2 ≤ s (i+2*v.1+1)}.ncard

/-- For a shorter final segment of length at least two, compare all
nonzero directions with the distance to the median height. The six inequalities test
membership of the second coordinate in a single integer interval. -/
def H2 : Prop :=
  ∀ (t k j : ℕ) (s : ℕ → ℕ), s 0 = 0 → Monotone s → s (t+1) = 2*k+1 →
    k < s t → s t+2 ≤ 2*k+1 → j < t → s j ≤ k →
    (∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1)) →
    k+j ≤ 2*{v : ℕ × ℕ | 0 < v.1+v.2 ∧ ∃ i : ℕ, i+2*v.1 ≤ t ∧
        s (i+v.1) ≤ s (i+1)+v.2 ∧ s (i+2*v.1) ≤ s (i+v.1+1)+v.2 ∧
        s (i+2*v.1) ≤ s (i+1)+2*v.2 ∧ s i+v.2 ≤ s (i+v.1+1) ∧
        s (i+v.1)+v.2 ≤ s (i+2*v.1+1) ∧ s i+2*v.2 ≤ s (i+2*v.1+1)}.ncard

section
variable {a : Bool} {w : List Bool}

-- The coordinate count and tile lemmas are adapted from the local equality study.
-- The two coordinates count unmarked and marked letters in a half-square.
lemma point_bound (w : List Bool) (a : Bool) : (((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))).card ≤ numNonequiv w :=
  card_image_le.trans (Set.ncard_eq_toFinset_card _ (types_finite w)).ge

lemma point_mem {x y : ℕ} {u : List Bool} (h : u ∈ abSq w)
    (hx : u.count (!a) = 2*x) (hy : u.count a = 2*y) :
    (x,y) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := by
  refine mem_image.mpr ⟨↑u,(Set.Finite.mem_toFinset _).mpr ⟨_,h,rfl⟩,?_⟩
  simp [hx,hy]

lemma tile (a : Bool) (l r : List Bool) {x y : ℕ}
    (h : l++r <:+: w) (hp : 0 < x+y)
    (lx : l.count (!a)=x) (ly : l.count a=y) (rx : r.count (!a)=x) (ry : r.count a=y) :
    (x,y) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := by
  have hn : 0 < l.length := by
    have e : l.count (!a)+l.count a=l.length := by cases a <;> simp
    omega
  have perm : l.Perm r := by
    apply List.perm_iff_count.mpr
    intro b
    rcases show b=a ∨ b=(!a) by cases a <;> cases b <;> decide with h'|h'
    · rw [h',ly,ry]
    · rw [h',lx,rx]
  apply point_mem (u:=l++r) ⟨h,join_sq hn perm⟩
  · rw [List.count_append,lx,rx];omega
  · rw [List.count_append,ly,ry];omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
-- Adapted from replicate_square_mem and two_pure_runs to count mixed classes as well.
theorem pure_hit (b : Bool) {r i : ℕ} (hw : List.replicate r b <:+: w) (hi : 0 < i) (le : 2*i ≤ r) :
    List.replicate (2*i) b ∈ abSq w := by
  have hh : List.replicate (2*i) b <:+: List.replicate r b := by
    refine ⟨[],List.replicate (r-2*i) b,?_⟩
    simp [ Nat.add_sub_of_le le]
  refine ⟨hh.trans hw,i,hi,by simp,?_⟩
  simp [ List.take_replicate,List.drop_replicate,show 2*i-i=i by omega,
    show min i (2*i)=i by omega]

/-- Count two families of pure classes and an interval of mixed
classes. A further mixed class may sit off the line or to its left. -/
lemma spectrum (a : Bool) (p q lo m d : ℕ) {r t : ℕ}
    (z : List.replicate r (!a) <:+: w) (o : List.replicate t a <:+: w) (hp : 2*p ≤ r) (hq : 2*q ≤ t)
    (hd : 0 < d)
    (band : ∀ i < m, (lo+i+1,d) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))) (e x y : ℕ)
    (gift : e=0 ∨ e=1 ∧ 0 < x ∧ 0 < y ∧ (x ≤ lo ∨ y ≠ d) ∧ (x,y) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))) :
    p+q+m+e ≤ numNonequiv w := by
  let f (i : ℕ) : ℕ × ℕ := if i<p then (i+1,0) else
    if i<p+q then (0,i-p+1) else if i<p+q+m then (lo+(i-(p+q))+1,d) else (x,y)
  have lim : (range (p+q+m+e)).card ≤ (((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      rw [mem_coe,mem_range] at hi
      rw [mem_coe]
      unfold f
      split_ifs with h1 h2 h3
      · apply point_mem (pure_hit _ z (i:=i+1) (by omega) (by omega))
        · simp
        · cases a <;> simp [List.count_replicate]
      · apply point_mem (pure_hit _ o (i:=i-p+1) (by omega) (by omega))
        · cases a <;> simp [List.count_replicate]
        · simp
      · exact band (i-(p+q)) (by omega)
      · exact (gift.resolve_left (by omega)).2.2.2.2
    · intro i hi j hj eq
      rw [mem_coe,mem_range] at hi hj
      unfold f at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
  rw [card_range] at lim
  exact lim.trans (point_bound w a)

/-- Choose r letters of the first run, all of the third run,
and exactly the required padding in the fourth. -/
theorem interval_hit {l d r s i : ℕ}
    (h : List.replicate l a ++ List.replicate d (!a) ++ List.replicate r a ++ List.replicate s (!a) <:+: w)
    (hr : 0 < r) (hle : r ≤ l) (hi : d ≤ 2*i) (hu : 2*i ≤ d + min d s) :
    (i,r) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := by
  let u := List.replicate r a ++ List.replicate i (!a)
  let v := List.replicate (d-i) (!a) ++ List.replicate r a ++ List.replicate (2*i-d) (!a)
  have sub : u++v <:+: List.replicate l a ++ List.replicate d (!a) ++ List.replicate r a ++ List.replicate s (!a) := by
    refine ⟨List.replicate (l-r) a, List.replicate (s-(2*i-d)) (!a), ?_⟩
    have B : List.replicate l a = List.replicate (l-r) a ++ List.replicate r a := by
      simp only [List.replicate_append_replicate,Nat.sub_add_cancel hle]
    have C : List.replicate d (!a) = List.replicate i (!a) ++ List.replicate (d-i) (!a) := by
      simp only [List.replicate_append_replicate,Nat.add_sub_of_le (by omega : i ≤ d)]
    have D : List.replicate s (!a) = List.replicate (2*i-d) (!a) ++ List.replicate (s-(2*i-d)) (!a) := by
      simp only [List.replicate_append_replicate,Nat.add_sub_of_le (by omega : 2*i-d ≤ s)]
    rw [B,C,D]
    simp only [u,v,List.append_assoc]
  apply tile a u v (sub.trans h) (by omega)
  all_goals cases a <;> simp [u,v,List.count_replicate] <;> omega

theorem interval_score {l d r s p q : ℕ}
    (h : List.replicate l a ++ List.replicate d (!a) ++ List.replicate r a ++ List.replicate s (!a) <:+: w)
    (hr : 0 < r) (hle : r ≤ l) (hd : 0 < d)
    (z : List.replicate p (!a) <:+: w) (o : List.replicate q a <:+: w) (e x y : ℕ)
    (gift : e=0 ∨ e=1 ∧ 0 < x ∧ 0 < y ∧ (x ≤ (d-1)/2 ∨ y ≠ r) ∧ (x,y) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))) :
    p/2+q/2+((d+min d s)/2 - (d-1)/2)+e ≤ numNonequiv w := by
  apply spectrum a _ _ ((d-1)/2) _ r z o (by omega) (by omega) hr _ e x y gift
  intro i hi
  exact interval_hit h hr hle (by omega) (by omega)

theorem mixed_pays {p q : ℕ} (u : List.replicate p a <:+: w) (v : List.replicate q (!a) <:+: w)
    (mixed : ∃ t ∈ abSq w, false ∈ t ∧ true ∈ t) :
    p/2 + q/2 + 1 ≤ numNonequiv w := by
  obtain ⟨s,hs,hf,ht⟩ := mixed
  obtain ⟨d,_,_,hp⟩ := hs.2
  have two (b : Bool) : 0 < (s.take d).count b ∧ s.count b = 2*(s.take d).count b := by
    have mem : b ∈ s := by cases b <;> assumption
    have hpos := List.count_pos_iff.mpr mem
    have he := List.count_append (l₁:=s.take d) (l₂:=s.drop d) (a:=b)
    rw [List.take_append_drop] at he
    have := hp.count_eq b
    omega
  let x := (s.take d).count (!a)
  let y := (s.take d).count a
  have pt : (x,y) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := point_mem hs (two _).2 (two _).2
  have hx : 0 < x := (two _).1
  have hy : 0 < y := (two _).1
  have small := spectrum a (q/2) (p/2) x 0 1 v u (by omega) (by omega)
    (by omega) (by intro i hi; omega) 1 x y
    (Or.inr ⟨rfl,hx,hy,Or.inl le_rfl,pt⟩)
  omega

theorem framed_both {i : ℕ} (h : [a] ++ List.replicate (2*i) (!a) ++ [a] <:+: w) :
    (i,1) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) ∧ (1,i) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!(!a))/2,v.count (!a)/2))) := by
  have sub : ([a] ++ List.replicate i (!a)) ++ (List.replicate i (!a) ++ [a]) <:+: w := by
    have C : List.replicate (2*i) (!a) = List.replicate i (!a) ++ List.replicate i (!a) := by
      simp only [List.replicate_append_replicate,two_mul]
    rw [C] at h
    simpa only [List.append_assoc] using h
  constructor
  · apply tile a _ _ sub (by omega)
    all_goals cases a <;> simp [List.count_replicate]
  · apply tile (!a) _ _ sub (by omega)
    all_goals cases a <;> simp [List.count_replicate]

lemma infix_max {b : Bool} {i j : ℕ} (hi : List.replicate i b <:+: w) (hj : List.replicate j b <:+: w) :
    List.replicate (max i j) b <:+: w := by
  rcases le_total i j with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma framed_sub {i j d : ℕ} (h : List.replicate i a ++ List.replicate d (!a) ++ List.replicate j a <:+: w)
    (hi : 0 < i) (hj : 0 < j) : [a] ++ List.replicate d (!a) ++ [a] <:+: w := by
  apply List.IsInfix.trans _ h
  refine ⟨List.replicate (i-1) a,List.replicate (j-1) a,?_⟩
  have ex : List.replicate i a = List.replicate (i-1) a ++ [a] := by
    change List.replicate i a = List.replicate (i-1) a ++ List.replicate 1 a
    rw [← List.replicate_add, Nat.sub_add_cancel hi]
  have ey : List.replicate j a = [a] ++ List.replicate (j-1) a := by
    change List.replicate j a = List.replicate 1 a ++ List.replicate (j-1) a
    rw [← List.replicate_add,Nat.add_sub_of_le hj]
  rw [ex,ey]
  simp only [List.append_assoc]

/-- When both unmarked runs are to the left of the middle marked
letter, the final marked run is long enough to match the middle run.
The two parity obstructions each produce an additional mixed class. -/
theorem beyond {p b d z c k : ℕ}
    (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a)
    (hk : p+d+c = 2*k+1) (hb : 0 < b) (hd : 0 < d) (hz : 0 < z)
    (h : p+d ≤ k) :
    k+b+z ≤ 2*numNonequiv w := by
  have B : List.replicate b (!a) <:+: w := ⟨List.replicate p a,List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a, by
    simp only [hw,List.append_assoc]⟩
  have Z : List.replicate z (!a) <:+: w := ⟨List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a, List.replicate c a, by
    simp only [hw,List.append_assoc]⟩
  have C : List.replicate c a <:+: w := ⟨List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a), [], by simp [hw]⟩
  have sub : List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a <:+: w :=
    ⟨List.replicate p a,[], by simp [hw,List.append_assoc]⟩
  have band (i : ℕ) (hi : i < ((z+min z b)/2 - (z-1)/2)) : ((z-1)/2+i+1,d) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := by
    let j := (z-1)/2+i+1
    let u := List.replicate (2*j-z) (!a) ++ List.replicate d a ++ List.replicate (z-j) (!a)
    let v := List.replicate j (!a) ++ List.replicate d a
    have hu : 2*j-z ≤ b := by dsimp [j]; omega
    have hl : j ≤ z := by dsimp [j]; omega
    have hv : z ≤ 2*j := by dsimp [j]; omega
    have ha : u++v <:+: List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a := by
      refine ⟨List.replicate (b-(2*j-z)) (!a),List.replicate (c-d) a,?_⟩
      have hb' : List.replicate b (!a) = List.replicate (b-(2*j-z)) (!a) ++ List.replicate (2*j-z) (!a) := by
        simp only [List.replicate_append_replicate,Nat.sub_add_cancel hu]
      have hz' : List.replicate z (!a) = List.replicate (z-j) (!a) ++ List.replicate j (!a) := by
        simp only [List.replicate_append_replicate,Nat.sub_add_cancel hl]
      have hc' : List.replicate c a = List.replicate d a ++ List.replicate (c-d) a := by
        simp only [List.replicate_append_replicate,Nat.add_sub_of_le (by omega : d ≤ c)]
      rw [hb',hz',hc']
      simp only [u,v,List.append_assoc]
    change (j,d) ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))
    apply tile a u v (ha.trans sub) (by omega)
    all_goals cases a <;> simp [u,v,List.count_replicate] <;> omega
  have cost := spectrum a ((max b z)/2) (c/2) ((z-1)/2) (((z+min z b)/2 - (z-1)/2)) d
    (infix_max B Z) C (by omega) (by omega) hd band
  have plain := cost 0 0 0 (Or.inl rfl)
  by_contra! hbad
  have hb' : b%2=0 := by omega
  have hlt : b < z := by omega
  have hck : c=k+1 := by omega
  by_cases hp : 0 < p
  · have hh : List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a <:+: w :=
      ⟨[],List.replicate z (!a) ++ List.replicate c a,by simp [hw,List.append_assoc]⟩
    have fr := framed_sub hh hp hd
    rw [show b=2*(b/2) by omega] at fr
    have extra := (framed_both fr).1
    have hc := cost 1 (b/2) 1 (Or.inr ⟨rfl,by omega,by omega,Or.inl (by omega),extra⟩)
    omega
  · have hh : List.replicate b (!a) ++ List.replicate d (!(!a)) ++ List.replicate z (!a) <:+: w := by
      simp only [Bool.not_not]
      exact ⟨List.replicate p a,List.replicate c a,by simp only [hw,List.append_assoc]⟩
    have fr := framed_sub hh hb hz
    rw [show d=2*(d/2) by omega] at fr
    have extra := (framed_both fr).2
    simp only [Bool.not_not] at extra
    have hc := cost 1 1 (d/2) (Or.inr ⟨rfl,by omega,by omega,Or.inl (by omega),extra⟩)
    omega

/-- Three marked runs, with the longer separating run first. The
shorter one can be matched on the left side in its entirety. -/
theorem inside_left {p b d z c k : ℕ}
    (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a)
    (hk : p+d+c = 2*k+1) (hd : 0 < d) (hz : 0 < z) (hc : 0 < c) (hle : z ≤ b) :
    k+b ≤ 2*numNonequiv w := by
  have P : List.replicate p a <:+: w := ⟨[], List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a,
    by simp [hw,List.append_assoc]⟩
  have B : List.replicate b (!a) <:+: w := ⟨List.replicate p a,List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a,
    by simp only [hw,List.append_assoc]⟩
  have D : List.replicate d a <:+: w := ⟨List.replicate p a ++ List.replicate b (!a),List.replicate z (!a) ++ List.replicate c a,
    by simp only [hw,List.append_assoc]⟩
  have C : List.replicate c a <:+: w := ⟨List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a), [], by simp [hw]⟩
  have sub : List.replicate b (!a) ++ List.replicate d (!(!a)) ++ List.replicate z (!a) ++ List.replicate c (!(!a)) <:+: w := by
    simp only [Bool.not_not]
    exact ⟨List.replicate p a,[], by simp [hw,List.append_assoc]⟩
  have aa : List.replicate (max p (max d c)) (!(!a)) <:+: w := by
    rw [Bool.not_not]
    exact infix_max P (infix_max D C)
  have pay := interval_score sub hz hle hd aa B 0 0 0 (Or.inl rfl)
  omega

theorem inside {p b d z c k : ℕ}
    (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a)
    (hk : p+d+c = 2*k+1) (hp : 0 < p) (hb : 0 < b) (hd : 0 < d) (hz : 0 < z) (hc : 0 < c) :
    k+max b z ≤ 2*numNonequiv w := by
  rcases le_total z b with h|h
  · rw [max_eq_left h]
    exact inside_left hw hk hd hz hc h
  · have hw' : w.reverse = List.replicate c a ++ List.replicate z (!a) ++ List.replicate d a ++ List.replicate b (!a) ++ List.replicate p a := by
      simp only [hw,List.reverse_append,List.reverse_replicate,List.append_assoc]
    have h' := inside_left hw' (k:=k) (by omega) hd hb hp h
    rw [max_eq_right h,← count_reversal w]
    exact h'

/-- At most one unmarked run, possibly empty. -/
theorem solitary {p b c k : ℕ} (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate c a)
    (hk : p+c = 2*k+1) (hm : ∃ t ∈ abSq w, false ∈ t ∧ true ∈ t) :
    k+b ≤ 2*numNonequiv w := by
  have P : List.replicate p a <:+: w := ⟨[],List.replicate b (!a) ++ List.replicate c a, by simp [hw,List.append_assoc]⟩
  have B : List.replicate b (!a) <:+: w := ⟨List.replicate p a,List.replicate c a,hw.symm⟩
  have C : List.replicate c a <:+: w := ⟨List.replicate p a ++ List.replicate b (!a),[],by simp [hw]⟩
  have h := mixed_pays (infix_max P C) B hm
  omega

/-- In fact the estimate for two nonempty unmarked runs does not
require a mixed square, a double, or a particular final run length. -/
theorem two_runs {p b d z c k : ℕ} {u : List Bool}
    (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a)
    (hk : p+d+c = 2*k+1) (hb : 0 < b) (hd : 0 < d) (hz : 0 < z) (hc : 0 < c)
    (hu : u <+: w) (ha : u.count a = k) :
    u.length ≤ 2*numNonequiv w := by
  have H : u.count a + u.count (!a)=u.length := by cases a <;> simp
  by_cases he : p+d ≤ k
  · have hs : w.count (!a) = b+z := by rw [hw]; cases a <;> simp [List.count_replicate]
    have := hu.isInfix.count_le (!a)
    have := beyond hw hk hb hd hz he
    omega
  let t := List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a
  have ht : t <+: w := ⟨List.replicate z (!a) ++ List.replicate c a, by simp only [hw,t,List.append_assoc]⟩
  have hta : t.count a = p+d := by cases a <;> simp [t,List.count_replicate]
  have htb : t.count (!a) = b := by cases a <;> simp [t,List.count_replicate]
  have hx : u.count (!a) ≤ b := by
    rcases List.prefix_or_prefix_of_prefix hu ht with hh|hh
    · exact (hh.isInfix.count_le _).trans htb.le
    · have := hh.isInfix.count_le a
      omega
  by_cases hp : 0 < p
  · have := inside hw hk hp hb hd hz hc
    omega
  by_cases h : z ≤ b
  · have := inside_left hw hk hd hz hc h
    omega
  have D : List.replicate d a <:+: w := ⟨List.replicate p a ++ List.replicate b (!a),List.replicate z (!a) ++ List.replicate c a,
    by simp only [hw,List.append_assoc]⟩
  have Z : List.replicate z (!a) <:+: w := ⟨List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a,List.replicate c a,hw.symm⟩
  have := two_pure_runs a D Z
  omega

theorem one_run {p b c k : ℕ} {u : List Bool}
    (hw : w = List.replicate p a ++ List.replicate b (!a) ++ List.replicate c a) (hk : p+c = 2*k+1)
    (hm : ∃ t ∈ abSq w, false ∈ t ∧ true ∈ t) (hu : u <+: w) (ha : u.count a = k) :
    u.length ≤ 2*numNonequiv w := by
  have H : u.count a + u.count (!a)=u.length := by cases a <;> simp
  have hs : w.count (!a) = b := by rw [hw]; cases a <;> simp [List.count_replicate]
  have := hu.isInfix.count_le (!a)
  have := solitary hw hk hm
  omega

/-- All decompositions into five alternating blocks are allowed,
including zero-length blocks. Only the single-gap case uses mixedness. -/
theorem five_blocks (a : Bool) (x y : List Bool) (he : x.count a=y.count a)
    (hm : ∃ t ∈ abSq (x++y++[a]), false ∈ t ∧ true ∈ t)
    (p b d z c : ℕ)
    (hw : x++y++[a] = List.replicate p a ++ List.replicate b (!a) ++ List.replicate d a ++ List.replicate z (!a) ++ List.replicate c a) :
    x.length ≤ 2*numNonequiv (x++y++[a]) := by
  let w := x++y++[a]
  have hu : x <+: w := ⟨y++[a],by simp [w]⟩
  have hk : p+d+c = 2*x.count a+1 := by
    have H := congrArg (List.count a) hw
    cases a <;> simp [List.count_replicate] at H he <;> omega
  have one {s t v : ℕ} (h : w = List.replicate s a ++ List.replicate t (!a) ++ List.replicate v a)
      (hs : s+v=2*x.count a+1) := one_run h hs hm hu rfl
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · exact one (s:=p+d) (t:=z) (v:=c)
      (by simp only [w,hw,List.replicate_zero,List.append_nil,List.replicate_append_replicate]) hk
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact one (s:=p) (t:=b+z) (v:=c)
      (by simp only [w,hw,List.replicate_zero,List.append_nil,List.append_assoc,
        List.replicate_add]) (by omega)
  rcases Nat.eq_zero_or_pos z with rfl|hz
  · exact one (s:=p) (t:=b) (v:=d+c)
      (by simp only [w,hw,List.replicate_zero,List.append_nil,List.append_assoc,
        List.replicate_add]) (by omega)
  rcases Nat.eq_zero_or_pos c with rfl|hc
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hz
    have hl := congrArg List.reverse hw
    simp only [List.replicate_zero,List.append_nil,List.reverse_append,
      List.reverse_replicate,List.reverse_singleton,List.singleton_append] at hl
    have hh := congrArg List.head? hl
    cases a <;> simp [Nat.add_comm 1 z,List.replicate_succ] at hh
  exact two_runs hw hk hb hd hz hc hu rfl

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
/-- Column model of a unit lattice path. The last column is included. -/
theorem path_columns (p : ℕ → ℕ) {n : ℕ} (ho : p 0 = 0)
    (hs : ∀ i < n, p (i+1) = p i ∨ p (i+1) = p i + 1) :
    p n ≤ n ∧ ∃ h : ℕ → ℕ, h 0 = 0 ∧ Monotone h ∧
      (∀ x, n-p n < x → h x = p n) ∧
      ∀ x ≤ n-p n, ∀ y, h x ≤ y → y ≤ h (x+1) → x+y ≤ n ∧ p (x+y) = y := by
  induction n with
  | zero =>
    refine ⟨by omega, fun _ => 0, rfl, monotone_const, fun _ _ => ho.symm, ?_⟩
    intro x hx y hy hy'
    simp only at hy hy'
    simp [show x=0 by omega, show y=0 by omega, ho]
  | succ n ih =>
    obtain ⟨hle,h,hz,hm,hend,hpt⟩ := ih (fun i hi => hs i (by omega))
    rcases hs n (by omega) with eq|eq
    · refine ⟨by omega,h,hz,hm,fun x hx => (hend x (by omega)).trans eq.symm,?_⟩
      intro x hx y hy hy'
      by_cases hxr : x ≤ n-p n
      · obtain ⟨h1,h2⟩ := hpt x hxr y hy hy'
        exact ⟨by omega,h2⟩
      · rw [hend x (by omega)] at hy
        rw [hend (x+1) (by omega)] at hy'
        rw [show x+y=n+1 by omega]
        exact ⟨le_rfl,by omega⟩
    · let t (x : ℕ) := if x ≤ n-p n then h x else p (n+1)
      have top (x : ℕ) : h x ≤ p n := by
        have hv := hm (show x ≤ n+x+1 by omega)
        rwa [hend (n+x+1) (by omega)] at hv
      refine ⟨by omega,t,by simpa [t] using hz,?_,?_,?_⟩
      · intro a b hab
        have := hm hab
        have := top a
        dsimp only [t]
        split_ifs <;> omega
      · intro x hx
        exact if_neg (by omega)
      · intro x hx y hy hy'
        have hxr : x ≤ n-p n := by omega
        simp only [t, if_pos hxr] at hy
        by_cases up : y ≤ h (x+1)
        · obtain ⟨h1,h2⟩ := hpt x hxr y hy up
          exact ⟨by omega,h2⟩
        · have last : n-p n < x+1 := by
            by_contra! he
            simp only [t,if_pos he] at hy'
            omega
          simp only [t,if_neg (not_le.mpr last)] at hy'
          rw [hend (x+1) last] at up
          rw [show x+y=n+1 by omega]
          exact ⟨le_rfl,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
theorem total_counts (u : List Bool) (a : Bool) :
    u.count a + u.count (!a) = u.length := by
  cases a <;> simp

theorem prefix_steps (w : List Bool) (a : Bool) :
    ∀ i < w.length, (w.take (i+1)).count a = (w.take i).count a ∨
      (w.take (i+1)).count a = (w.take i).count a + 1 := by
  intro i hi
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  simp only [Option.toList_some,List.count_append,List.count_singleton]
  split_ifs <;> omega

theorem arith_to_square (w : List Bool) (a : Bool) (i d b : ℕ) (hd : 0 < d)
    (he : i+2*d ≤ w.length)
    (h1 : (w.take (i+d)).count a = (w.take i).count a + b)
    (h2 : (w.take (i+2*d)).count a = (w.take i).count a + 2*b) :
    ∃ u ∈ abSq w, u.length = 2*d ∧ u.count a = 2*b := by
  let s := (w.drop i).take d
  let t := ((w.drop i).drop d).take d
  have hs : s.length = d := by simp only [s,List.length_take,List.length_drop]; omega
  have ht : t.length = d := by simp only [t,List.length_take,List.length_drop]; omega
  rw [List.take_add,List.count_append] at h1
  rw [show 2*d=d+d by omega,List.take_add,List.take_add (i:=d),List.count_append,
    List.count_append] at h2
  have cs : s.count a = b := Nat.add_left_cancel h1
  have ct : t.count a = b := by
    change (w.take i).count a + (s.count a + t.count a) = _ at h2
    omega
  have perm : s.Perm t := by
    apply List.perm_iff_count.mpr
    intro c
    rcases show c=a ∨ c=(!a) by cases c <;> cases a <;> decide with h|h
    · rw [h,cs,ct]
    · rw [h]
      have := total_counts s a
      have := total_counts t a
      omega
  have inf : (s++t) <:+: w := by
    have e : s++t = (w.drop i).take (d+d) := List.take_add.symm
    rw [e]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  exact ⟨s++t,⟨inf,join_sq (by omega) perm⟩,
    by rw [List.length_append]; omega,by rw [List.count_append]; omega⟩

section

variable {w : List Bool} {a : Bool} {s : ℕ → ℕ} {t : ℕ}

lemma straight (a : Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ w.length)
    (e : (w.take i).count a = (w.take j).count a) :
    w.take j = w.take i ++ List.replicate (j-i) (!a) := by
  let r := (w.drop i).take (j-i)
  have he : w.take j = w.take i ++ r := by
    unfold r
    rw [← List.take_add, Nat.add_sub_of_le h]
  rw [he,List.count_append] at e
  have hc : r.count (!a) = r.length := by have := total_counts r a; omega
  have hl : r.length = j-i := by simp only [r,List.length_take,List.length_drop]; omega
  rw [he]
  exact congrArg (w.take i ++ ·) (List.eq_replicate_iff.mpr
    ⟨hl, fun _ hx => (List.count_eq_length.mp hc _ hx).symm⟩)

lemma both_counts (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    {i z : ℕ} (hi : i ≤ t) (lo : s i ≤ z) (up : z ≤ s (i+1)) :
    i+z ≤ w.length ∧ (w.take (i+z)).count a = z ∧ (w.take (i+z)).count (!a) = i := by
  obtain ⟨le,eq⟩ := pt i hi z lo up
  have h := total_counts (w.take (i+z)) a
  rw [List.length_take_of_le le] at h
  exact ⟨le, eq, by omega⟩

lemma prefix_floor (hz : s 0 = 0) (hs : Monotone s)
    (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    {u : List Bool} (hu : u <+: w) (hi : u.count (!a) ≤ t) :
    s (u.count (!a)) ≤ u.count a := by
  rcases Nat.eq_zero_or_pos (u.count (!a)) with h|h
  · rw [h,hz]; exact Nat.zero_le _
  obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  change u.count (!a) = i+1 at hi'
  rw [hi']
  obtain ⟨_,he,hc⟩ := both_counts pt (i:=i) (z:=s (i+1)) (by omega) (hs (Nat.le_succ i)) le_rfl
  rcases List.prefix_or_prefix_of_prefix hu (List.take_prefix (i+s (i+1)) w) with H|H
  · have := H.isInfix.count_le (!a)
    omega
  · exact he.ge.trans (H.isInfix.count_le a)

lemma flat_on {l r : ℕ} (h : l ≤ r) (he : ∀ i, l ≤ i → i < r → s i = s (i+1)) :
    s l = s r := by
  induction r, h using Nat.le_induction with
  | base => rfl
  | succ r h ih => exact (ih (fun i a b => he i a (by omega))).trans (he r h (by omega))

lemma at_most_one (hs : Monotone s) (h : 2 ≤ t) (hp : ¬(∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1))) :
    ∃ r : ℕ, 1 ≤ r ∧ r < t ∧ s r = s 1 ∧ s (r+1) = s t := by
  by_cases he : ∃ i : ℕ, 0 < i ∧ i < t ∧ s i < s (i+1)
  · obtain ⟨r,hr,ht,d⟩ := he
    refine ⟨r,hr,ht,(flat_on hr ?_).symm,flat_on ht ?_⟩
    · intro i a b
      exact le_antisymm (hs (Nat.le_succ i)) (le_of_not_gt fun e => hp ⟨i,r,a,b,ht,e,d⟩)
    · intro i a b
      exact le_antisymm (hs (Nat.le_succ i)) (le_of_not_gt fun e => hp ⟨r,i,hr,a,b,d,e⟩)
  · refine ⟨1,le_rfl,h,rfl,flat_on h ?_⟩
    intro i a b
    exact le_antisymm (hs (Nat.le_succ i)) (le_of_not_gt fun e => he ⟨i,by omega,b,e⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6efaab7308eb783c7e1c2c4fdbc48da75b90eea/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean#L2100-L2107 (via LTS Wiki)
-- Reprove mixed_twice from the two equal counts, without square_to_arith.
lemma marked_twice (b : Bool) (hm : ∃ t ∈ abSq w, false ∈ t ∧ true ∈ t) :
    2 ≤ w.count b := by
  obtain ⟨u,hu,hf,ht⟩ := hm
  obtain ⟨d,_,_,hp⟩ := hu.2
  have pos := List.count_pos_iff.mpr (show b ∈ u by cases b <;> assumption)
  have he := List.count_append (l₁:=u.take d) (l₂:=u.drop d) (a:=b)
  rw [List.take_append_drop] at he
  have ct := hp.count_eq b
  have := hu.1.count_le b
  omega

lemma pieces (hz : s 0 = 0) (hs : Monotone s) (ht : w.count (!a) = t)
    (hl : s (t+1) = w.count a)
    (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    {r : ℕ} (hr : 1 ≤ r) (hr' : r < t) (h₀ : s r = s 1) (h₁ : s (r+1) = s t) :
    w = List.replicate (s 1) a ++ List.replicate r (!a) ++
      List.replicate (s t - s 1) a ++ List.replicate (t-r) (!a) ++
      List.replicate (s (t+1) - s t) a := by
  have h1 := hs (show 1 ≤ t by omega)
  have he := hs (Nat.le_succ t)
  obtain ⟨l₁,c₁,b₁⟩ := both_counts pt (i:=0) (z:=s 1) (Nat.zero_le _)
    (by rw [hz]; exact Nat.zero_le _) le_rfl
  obtain ⟨l₂,c₂,b₂⟩ := both_counts pt (i:=r) (z:=s 1) (by omega) h₀.le (h1.trans h₁.ge)
  obtain ⟨l₃,c₃,b₃⟩ := both_counts pt (i:=r) (z:=s t) (by omega) (h₀.le.trans h1) h₁.ge
  obtain ⟨l₄,c₄,b₄⟩ := both_counts pt (i:=t) (z:=s t) le_rfl le_rfl he
  have first := straight (w:=w) (!a) (i:=0) (Nat.zero_le _) l₁
    (by rw [b₁,List.take_zero,List.count_nil])
  have left := straight a (i:=0+s 1) (by omega) l₂ (c₁.trans c₂.symm)
  have mid := straight (!a) (i:=r+s 1) (by omega) l₃ (b₂.trans b₃.symm)
  have right := straight a (i:=r+s t) (by omega) l₄ (c₃.trans c₄.symm)
  have last := straight (!a) (i:=t+s t) (j:=w.length) l₄ le_rfl
    (by rw [b₄,List.take_length,ht])
  have size := total_counts w a
  rw [show w.length-(t+s t) = s (t+1)-s t by omega,List.take_length] at last
  rw [show t+s t-(r+s t) = t-r by omega] at right
  rw [show r+s t-(r+s 1) = s t-s 1 by omega] at mid
  rw [show r+s 1-(0+s 1) = r by omega] at left
  rw [List.take_zero,List.nil_append,Nat.sub_zero,Nat.zero_add] at first
  rw [last,right,mid,left,Nat.zero_add,first]
  simp only [Bool.not_not]

lemma hit (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    (v : ℕ × ℕ) (hd : 0 < v.1 + v.2)
    (h : ∃ i z : ℕ, i+2*v.1 ≤ t ∧
        s i ≤ z ∧ z ≤ s (i+1) ∧
        s (i+v.1) ≤ z+v.2 ∧ z+v.2 ≤ s (i+v.1+1) ∧
        s (i+2*v.1) ≤ z+2*v.2 ∧ z+2*v.2 ≤ s (i+2*v.1+1)) :
    v ∈ ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2))) := by
  obtain ⟨i,z,hi,l₀,u₀,l₁,u₁,l₂,u₂⟩ := h
  obtain ⟨_,h₀⟩ := pt i (by omega) z l₀ u₀
  obtain ⟨_,h₁⟩ := pt (i+v.1) (by omega) (z+v.2) l₁ u₁
  obtain ⟨le,h₂⟩ := pt (i+2*v.1) hi (z+2*v.2) l₂ u₂
  rw [show i+v.1+(z+v.2) = i+z+(v.1+v.2) by omega] at h₁
  rw [show i+2*v.1+(z+2*v.2) = i+z+2*(v.1+v.2) by omega] at le h₂
  obtain ⟨u,hu,hlen,hcnt⟩ := arith_to_square w a (i+z) (v.1+v.2) v.2 hd le
    (by rw [h₁,h₀]) (by rw [h₂,h₀])
  have := total_counts u a
  exact point_mem hu (by omega) hcnt

/-- Pairwise comparisons of the three left and three right endpoints
of the translated columns suffice for a common integral height. -/
lemma overlap (hs : Monotone s) (v : ℕ × ℕ) :
    (∃ i : ℕ, i+2*v.1 ≤ t ∧
        s (i+v.1) ≤ s (i+1)+v.2 ∧ s (i+2*v.1) ≤ s (i+v.1+1)+v.2 ∧
        s (i+2*v.1) ≤ s (i+1)+2*v.2 ∧ s i+v.2 ≤ s (i+v.1+1) ∧
        s (i+v.1)+v.2 ≤ s (i+2*v.1+1) ∧ s i+2*v.2 ≤ s (i+2*v.1+1)) ↔
    (∃ i z : ℕ, i+2*v.1 ≤ t ∧
        s i ≤ z ∧ z ≤ s (i+1) ∧
        s (i+v.1) ≤ z+v.2 ∧ z+v.2 ≤ s (i+v.1+1) ∧
        s (i+2*v.1) ≤ z+2*v.2 ∧ z+2*v.2 ≤ s (i+2*v.1+1)) := by
  constructor
  · rintro ⟨i,hi,h₁,h₂,h₃,h₄,h₅,h₆⟩
    refine ⟨i,max (s i) (max (s (i+v.1)-v.2) (s (i+2*v.1)-2*v.2)),hi,?_⟩
    have e₀ := hs (show i ≤ i+1 by omega)
    have e₁ := hs (show i+v.1 ≤ i+v.1+1 by omega)
    have e₂ := hs (show i+2*v.1 ≤ i+2*v.1+1 by omega)
    omega
  · rintro ⟨i,z,hi,h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨i,hi,by omega⟩

lemma suffix_pair (a : Bool) (v : List Bool)
    (hm : ∃ t ∈ abSq (v++[a]), false ∈ t ∧ true ∈ t)
    (h : ¬∃ r, v++[a] = r++[!a,a]) : ∃ r, v++[a] = r++[a,a] := by
  rcases List.eq_nil_or_concat v with rfl|⟨r,b,rfl⟩
  · have := marked_twice a hm
    simp at this
  · rcases show b=a ∨ b=(!a) by cases b <;> cases a <;> decide with rfl|hb
    · exact ⟨r,by simp⟩
    · exact False.elim (h ⟨r,by simp [hb]⟩)

lemma long_budget (H : H1) (hz : s 0 = 0) (hs : Monotone s)
    (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    {k : ℕ} (he : s (t+1) = 2*k+1) (h : s t ≤ k)
    (hj : (∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1))) :
    k+t ≤ 2*numNonequiv w := by
  let P := ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))
  let Q : ℕ × ℕ → Prop := fun v => 0 < v.1
  let : DecidablePred Q := fun v => Nat.decLt 0 v.1
  let E := P.filter Q
  let F := P.filter fun v => ¬Q v
  have pos : t ≤ 2*E.card := by
    refine (H t s hz hs (by omega) hj).trans (Nat.mul_le_mul_left 2 ?_)
    rw [← Set.ncard_coe_finset E]
    apply Set.ncard_le_ncard _ E.finite_toSet
    rintro v ⟨hv,hm⟩
    exact mem_filter.mpr ⟨hit pt v (by omega) ((overlap hs v).mp hm),hv⟩
  have vert : (range ((k+1)/2)).card ≤ F.card := by
    refine card_le_card_of_injOn (fun i => (0,i+1)) ?_ ?_
    · intro i hi
      rw [mem_coe,mem_range] at hi
      refine mem_filter.mpr ⟨hit pt (0,i+1) (by simp) ?_,by simp [Q]⟩
      exact ⟨t,s t,by simp only [Nat.mul_zero,Nat.add_zero]; omega⟩
    · intro i _ j _ eq
      simpa using eq
  rw [card_range] at vert
  have split : E.card+F.card = P.card := card_filter_add_card_filter_not Q
  have bd : P.card ≤ numNonequiv w := point_bound w a
  omega

lemma short_budget (H : H2) (hz : s 0 = 0) (hs : Monotone s)
    (pt : ∀ i ≤ t, ∀ z, s i ≤ z → z ≤ s (i+1) →
      i+z ≤ w.length ∧ (w.take (i+z)).count a = z)
    {k j : ℕ} (he : s (t+1) = 2*k+1) (h : k < s t) (hr : s t+2 ≤ 2*k+1)
    (hj : j < t) (hf : s j ≤ k)
    (hjmp : (∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1))) :
    k+j ≤ 2*numNonequiv w := by
  let P := ((types_finite w).toFinset.image (fun v => (v.count (!a)/2,v.count a/2)))
  refine (H t k j s hz hs he h hr hj hf hjmp).trans (Nat.mul_le_mul_left 2 ?_)
  refine le_trans ?_ (point_bound w a)
  change _ ≤ P.card
  rw [← Set.ncard_coe_finset P]
  apply Set.ncard_le_ncard _ P.finite_toSet
  rintro v ⟨hv,hm⟩
  exact hit pt v hv ((overlap hs v).mp hm)

end

/-- The arithmetic bounds suffice even without requiring a separate
witness of nonalternation, since the final two letters already agree. -/
theorem aa_bound (H₁ : H1) (H₂ : H2) (a : Bool) (x y r : List Bool)
    (he : x.count a = y.count a)
    (hm : ∃ t ∈ abSq (x++y++[a]), false ∈ t ∧ true ∈ t)
    (hw : x++y++[a] = r++[a,a]) :
    x.length ≤ 2*numNonequiv (x++y++[a]) := by
  let w := x++y++[a]
  let t := w.count (!a)
  let k := x.count a
  let j := x.count (!a)
  have heq : w.count a = 2*k+1 := by simp [w,k,he]; omega
  have hwc : w.length - w.count a = t := by
    have := total_counts w a
    unfold t
    omega
  obtain ⟨_,s,hz,hs,htop,pt⟩ :=
    path_columns (fun i => (w.take i).count a) (by simp) (prefix_steps w a)
  simp only [List.take_length,hwc] at htop pt
  have hl := htop (t+1) (by omega)
  have hend := hl.trans heq
  have h2 : 2 ≤ t := marked_twice (!a) hm
  by_cases hj : (∃ i l : ℕ, 0 < i ∧ i < l ∧ l < t ∧ s i < s (i+1) ∧ s l < s (l+1))
  · have hx : x <+: w := ⟨y++[a],by simp [w]⟩
    have hjt : j ≤ t := hx.isInfix.count_le _
    have hxlen : x.length = k+j := (total_counts x a).symm
    rw [hxlen]
    by_cases h : s t ≤ k
    · exact (Nat.add_le_add_left hjt k).trans (long_budget H₁ hz hs pt hend h hj)
    have hf : s j ≤ k := prefix_floor hz hs pt hx hjt
    have hj' : j < t := lt_of_le_of_ne hjt (by intro h'; rw [h'] at hf; contradiction)
    have hr : r <+: w := ⟨[a,a],hw.symm⟩
    have hrt : r.count (!a) = t := by unfold t w; rw [hw]; cases a <;> simp
    have hra : r.count a+2 = 2*k+1 := by
      change (x++y++[a]).count a = _ at heq
      rw [hw] at heq
      simpa using heq
    have lr := prefix_floor hz hs pt hr hrt.le
    rw [hrt] at lr
    exact short_budget H₂ hz hs pt hend (by omega) (by omega) hj' hf hj
  obtain ⟨b,hb,hb',h₀,h₁⟩ := at_most_one hs h2 hj
  exact five_blocks a x y he hm _ _ _ _ _ (pieces hz hs rfl hl pt hb hb' h₀ h₁)

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1_H2_R2.H2 := by
  intro long short a x y he u bound hm _
  by_contra hn
  obtain ⟨r,hr⟩ := suffix_pair a (x++y) hm hn
  have h : x.length ≤ 2*numNonequiv u := aa_bound long short a x y r he hm hr
  omega

end OMA.R_oeis_a268084_R1_H2_R1_H2_R2_H2_R1
