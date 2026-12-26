import OMAStatements.S_oeis_a288249

/-
assembled by scripts/preflight.py from problems/OeisA288249
local modules are inlined below
-/

/- inlined OeisA288249.Upper -/
/- Adapted from proofs/oeis-a288249.R1.H1.lean in lefttosolve2/open-math-agents
at 98a53cfb2d6e39fb0ac8c589d58bceb0b0564244 (Apache-2.0).
Changed the import and stated the last theorem directly with a local name.
See third_party/lefttosolve for the license and notice. -/

-- Credit: @longvvy

open Finset OMA.S_oeis_a288249

/-!
We use signed vertical crossings on the integer grid. Their sum is the
shoelace sum. The nonintersection condition gives a discrete turning
identity at vertices and bounds the absolute crossing count elsewhere.
After removing the square perimeter, only a constant deficit remains.

If the deficit is too small, the first two rows and columns at each
side force four long edges. A corner incident to a link from this frame
to the interior uses up the entire available deficit. The other three
corners must then be shared, which is incompatible with the two coordinate
permutations.
-/

namespace LatinPolygon

abbrev Pt := ℤ × ℤ

def det (a b c : Pt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def s (x : ℤ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

-- The half-open convention counts the right endpoint of a projected edge.
def jump (a b p : Pt) : ℤ :=
  (if a.1 < p.1 then 1 else 0) - (if b.1 < p.1 then 1 else 0)

def ray (a b p : Pt) : ℤ := s (det a b p) * |jump a b p|

lemma rot (a b c : Pt) : det a b c = det b c a := by unfold det; ring
lemma flip (a b c : Pt) : det b a c = -det a b c := by unfold det; ring

lemma sneg (x : ℤ) : s (-x) = -s x := by unfold s; split_ifs <;> omega

lemma ray_rev (a b p : Pt) : ray b a p = -ray a b p := by
  simp only [ray, flip a b, sneg, jump, abs_sub_comm (if b.1 < p.1 then (1 : ℤ) else 0)]
  ring

lemma ray_self (a b : Pt) : ray a b a = 0 ∧ ray a b b = 0 := by
  simp [ray, det, s, mul_comm]

lemma inner_sign {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hl : c.1 < a.1) (hr : a.1 < d.1) :
    0 < -(t * (b.1 - a.1)) * det c d a := by
  have e : -(t * (b.1 - a.1)) * det c d a =
      (d.1 - a.1) * (t * det a b c) + (a.1 - c.1) * (t * det a b d) := by
    unfold det
    ring
  rw [e]
  exact add_pos (mul_pos (by omega) hc) (mul_pos (by omega) hd)

lemma pos_s {x : ℤ} (h : 0 < x) : s x = 1 := by unfold s; split_ifs <;> omega
lemma neg_s {x : ℤ} (h : x < 0) : s x = -1 := by simp [s, h]

lemma side_ray {a b c d : Pt} {t : ℤ}
    (hc : 0 < t * det a b c) (hd : 0 < t * det a b d)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) :
    ray c d a = s (-(t * (b.1 - a.1))) * jump c d a := by
  have aux : ∀ u v : Pt, 0 < t * det a b u → 0 < t * det a b v →
      u.1 < a.1 → a.1 < v.1 → ray u v a = s (-(t * (b.1 - a.1))) := by
    intro u v hu hv hlu hrv
    have h := inner_sign hu hv hlu hrv
    simp only [ray, jump, if_pos hlu, if_neg (not_lt.mpr hrv.le), sub_zero, abs_one, mul_one]
    rcases mul_pos_iff.mp h with h | h
    · rw [pos_s h.1, pos_s h.2]
    · rw [neg_s h.1, neg_s h.2]
  rcases lt_or_gt_of_ne hac with h | h <;> rcases lt_or_gt_of_ne had with k | k
  · simp [ray, jump, h.not_gt, k.not_gt]
  · rw [ray_rev, aux d c hd hc k h]
    simp [jump, h.not_gt, k]
  · rw [aux c d hc hd h k]
    simp [jump, h, k.not_gt]
  · simp [ray, jump, h, k]

lemma jump_eq (a b p : Pt) (h : a.1 < b.1) :
    |jump a b p| = jump a b p := by
  apply abs_of_nonneg
  unfold jump
  split_ifs <;> omega

lemma square_pos {a b c d : Pt} (hab : a.1 < b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  have j : jump c d b - jump c d a = jump a b c - jump a b d := by
    unfold jump
    split_ifs <;> omega
  have aux : ∀ t : ℤ, 0 < t * det a b c → 0 < t * det a b d →
      ray c d b - ray c d a = s (-(t * (b.1 - a.1))) * (jump a b c - jump a b d) := by
    intro t hc hd
    have h₁ : 0 < -t * det b a c := by rw [flip a b, neg_mul_neg]; exact hc
    have h₂ : 0 < -t * det b a d := by rw [flip a b, neg_mul_neg]; exact hd
    rw [side_ray h₁ h₂ hbc hbd, side_ray hc hd hac had,
      show -t * (a.1 - b.1) = t * (b.1 - a.1) by ring, ← mul_sub, j]
  rcases mul_pos_iff.mp h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [aux 1 (by simpa using hc) (by simpa using hd), neg_s (by omega : -(1 * (b.1 - a.1)) < 0)]
    simp [ray, pos_s hc, pos_s hd, jump_eq a b _ hab]
  · rw [aux (-1) (by simpa using hc) (by simpa using hd), pos_s (by omega : 0 < -(-1 * (b.1 - a.1)))]
    simp [ray, neg_s hc, neg_s hd, jump_eq a b _ hab]
    ring

lemma square_side {a b c d : Pt} (hab : a.1 ≠ b.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : 0 < det a b c * det a b d) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact square_pos h' hac had hbc hbd h
  · have e := square_pos h' hbc hbd hac had (by simpa only [flip a b, neg_mul_neg] using h)
    rw [ray_rev a b, ray_rev a b] at e
    omega

-- Moving one endpoint of the ray across a disjoint segment gives the
-- same signed change when the roles of the two segments are exchanged.
lemma square {a b c d : Pt} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1) (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ray c d b - ray c d a = ray a b d - ray a b c := by
  by_cases hc : 0 < det a b c * det a b d
  · exact square_side hab hac had hbc hbd hc
  · exact (square_side hcd hac.symm hbc.symm had.symm hbd.symm
      (by exact lt_of_not_ge fun e => h ⟨le_of_not_gt hc,e⟩)).symm

variable {n : ℕ} [NeZero n]

/-- Signed vertical crossings. The two incident edges contribute zero. -/
def count (F : ZMod n → ZMod n → ℤ) (j : ZMod n) : ℤ := ∑ i, F i j

def turn (F : ZMod n → ZMod n → ℤ) (i : ZMod n) : ℤ :=
  F (i-1) (i+1) + F i (i-1)

structure Crossings (F : ZMod n → ZMod n → ℤ) : Prop where
  size : 22 < n
  start : ∀ i, F i i = 0
  stop : ∀ i, F i (i + 1) = 0
  disjoint : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    F j (i+1) - F j i = F i (j+1) - F i j

omit [NeZero n] in
lemma next_ne (hn : 22 < n) (i : ZMod n) : i + 1 ≠ i := by
  have h : (1 : ZMod n) ≠ 0 := by
    intro he
    have e := congrArg ZMod.val he
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), ZMod.val_zero] at e
    omega
  exact fun he => h (add_left_cancel (he.trans (add_zero i).symm))


omit [NeZero n] in
lemma next_two (hn : 22 < n) (i : ZMod n) : i+1 ≠ i-1 := by
  intro he
  have h : (2 : ZMod n) = 0 := by
    apply add_left_cancel (a := i)
    rw [← one_add_one_eq_two, ← add_assoc, he, sub_add_cancel, add_zero]
  have e := congrArg ZMod.val (show ((2 : ℕ) : ZMod n) = 0 by simpa using h)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < n), ZMod.val_zero] at e
  omega

lemma shift (f : ZMod n → ℤ) (k : ZMod n) : ∑ i, f (i+k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

variable {F : ZMod n → ZMod n → ℤ}

lemma constant_step (h : Crossings F) (i : ZMod n) :
    count F (i+1) + turn F (i+1) = count F i + turn F i := by
  have eq : ∀ j : ZMod n, F j (i+1) - F j i - (F i (j+1) - F i j) =
      (if j = i-1 then turn F i else 0) - (if j = i+1 then turn F (i+1) else 0) := by
    intro j
    by_cases hp : j = i-1
    · subst j
      have e := h.stop (i-1)
      rw [sub_add_cancel] at e
      simp [turn, (next_two h.size i).symm, h.start, e]
    by_cases hq : j = i+1
    · subst j
      rw [if_neg hp]
      simp [turn, h.start, h.stop, add_comm]
      ring
    rw [if_neg hp, if_neg hq]
    by_cases hij : i = j
    · subst j; ring
    rw [h.disjoint i j hij (Ne.symm hq) (fun e => hp (eq_sub_iff_add_eq.mpr e))]
    ring
  have z := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift (F i), sum_ite_eq', mem_univ, if_true] at z
  unfold count
  omega

-- Group ordered edge-vertex pairs by their cyclic distance. The square
-- identity makes the sum independent of distance away from the two ends.
def diagonal (F : ZMod n → ZMod n → ℤ) (k : ZMod n) : ℤ :=
  ∑ i, (F (i+k) i + F i (i+k+1))

lemma diagonal_one (F : ZMod n → ZMod n → ℤ) :
    diagonal F 1 = ∑ i, turn F i := by
  rw [← shift (turn F) 1]
  simp [diagonal, turn, add_comm]

lemma diagonal_step (h : Crossings F) (k : ZMod n)
    (h₀ : k ≠ 0) (h₁ : k ≠ 1) (h₂ : k+1 ≠ 0) :
    diagonal F k = diagonal F (k-1) := by
  unfold diagonal
  rw [← shift (fun i => F (i+(k-1)) i + F i (i+(k-1)+1)) 1]
  simp only [show ∀ i : ZMod n, i+1+(k-1) = i+k by intro i; abel, sum_add_distrib]
  rw [show ∑ i, F (i+1) (i+k+1) = ∑ i, F i (i+k) by
    rw [← shift (fun i => F i (i+k)) 1]
    simp only [add_right_comm _ k (1 : ZMod n)]]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e := h.disjoint i (i+k)
    (fun e => h₀ (add_left_cancel (e.symm.trans (add_zero i).symm)))
    (fun e => h₁ (add_left_cancel e.symm))
    (fun e => h₂ (add_left_cancel ((add_assoc i k 1).symm.trans (e.trans (add_zero i).symm))))
  omega

lemma diagonal_val (h : Crossings F) (k : ZMod n) :
    diagonal F k = diagonal F 1 - (if k = 0 then diagonal F 1 else 0) -
      (if k = -1 then diagonal F 1 else 0) := by
  have hn := h.size
  have h1 := next_ne hn 0
  simp only [zero_add] at h1
  by_cases hz : k = 0
  · subst k
    simp [diagonal, h.start, h.stop, h1]
  by_cases hm : k = -1
  · subst k
    have e : ∀ i : ZMod n, F (i + -1) i = 0 := by
      intro i
      simpa using h.stop (i + -1)
    simp [diagonal, h.start, hz, e]
  rw [if_neg hz, if_neg hm, sub_zero, sub_zero]
  have aux : ∀ m : ℕ, m < n → (m : ZMod n) ≠ 0 → (m : ZMod n) ≠ -1 →
      diagonal F m = diagonal F 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hmn h₀ h₂
      by_cases h₁ : ((m+1 : ℕ) : ZMod n) = 1
      · rw [h₁]
      rw [diagonal_step h _ h₀ h₁ (fun e => h₂ (eq_neg_iff_add_eq_zero.mpr e)),
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply ih (by omega)
      · intro e
        simp [e] at h₁
      · intro e
        simp [e] at h₀
  simpa using aux k.val (ZMod.val_lt k) (by simpa using hz) (by simpa using hm)

lemma sum_diagonal (F : ZMod n → ZMod n → ℤ) :
    ∑ k, diagonal F k = 2 * ∑ i, count F i := by
  unfold diagonal
  rw [sum_comm]
  simp only [sum_add_distrib, count]
  have a (i : ZMod n) : ∑ k, F (i+k) i = ∑ k, F k i :=
    Equiv.sum_comp (Equiv.addLeft i) (fun k => F k i)
  have b (i : ZMod n) : ∑ k, F i (i+k+1) = ∑ k, F i k := by
    rw [← shift (F i) 1]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => F i (k+1))
  simp_rw [a, b]
  rw [sum_comm (f := fun i k => F i k), two_mul]

lemma total_turn (h : Crossings F) :
    2 * ∑ i, count F i = ((n : ℤ)-2) * ∑ i, turn F i := by
  rw [← sum_diagonal]
  rw [sum_congr rfl (fun k _ => diagonal_val h k)]
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, diagonal_one]
  ring

lemma count_sum (h : Crossings F) (j : ZMod n) :
    ∑ i, count F i = ((n : ℤ)-2) * (count F j + turn F j) := by
  have hconst (k : ℕ) : count F (j+k) + turn F (j+k) = count F j + turn F j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, constant_step h, ih]
  have eq (i : ZMod n) : count F i + turn F i = count F j + turn F j := by
    simpa only [ZMod.natCast_zmod_val, show j+(i-j) = i by abel] using hconst (i-j).val
  have r := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at r
  have hn := h.size
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
  linear_combination total_turn h + ((n : ℤ)-2) * r

def hits (v : ZMod n → Pt) (i j : ZMod n) : ℤ := ray (v i) (v (i+1)) (v j)

structure Simple (v : ZMod n → Pt) : Prop where
  size : 22 < n
  unique : Function.Injective (fun i => (v i).1)
  separated : ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i →
    ¬ (det (v i) (v (i+1)) (v j) * det (v i) (v (i+1)) (v (j+1)) ≤ 0 ∧
       det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) (v (i+1)) ≤ 0)

variable {v : ZMod n → Pt}

omit [NeZero n] in
lemma Simple.cross (h : Simple v) : Crossings (hits v) where
  size := h.size
  start i := (ray_self _ _).1
  stop i := (ray_self _ _).2
  disjoint i j hij hp hq := by
    have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun e x => e (h.unique x)
    exact square (inj (next_ne h.size i).symm) (inj (next_ne h.size j).symm)
      (inj hij) (inj hq.symm) (inj hp) (inj (fun e => hij (add_right_cancel e)))
      (h.separated i j hij hp hq)

lemma left_turn {a b c : Pt} (ha : b.1 < a.1) (hc : b.1 < c.1) (hn : a.1 ≠ c.1) :
    ray a b c + ray b c a = s (det a b c) := by
  unfold ray jump
  rw [← rot a b c, if_pos ha, if_pos hc]
  rcases lt_or_gt_of_ne hn with e | e <;> simp [e, e.not_gt]

lemma vertex_bound (h : Simple v) : |∑ i, count (hits v) i| ≤ (n : ℤ) - 2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (ZMod n)) (fun i => (v i).1)
    univ_nonempty
  have least (i) : (v j).1 ≤ (v i).1 := hj i (mem_univ i)
  have strict (i) (e : i ≠ j) : (v j).1 < (v i).1 :=
    lt_of_le_of_ne (least i) fun f => e (h.unique f.symm)
  have hz : count (hits v) j = 0 := by
    apply sum_eq_zero
    intro i _
    simp [hits, ray, jump, not_lt.mpr (least i), not_lt.mpr (least (i+1))]
  have hprev : j-1 ≠ j := by
    intro e
    exact next_ne h.size j ((congrArg (· + 1) e.symm).trans (sub_add_cancel _ _))
  have ht : turn (hits v) j = s (det (v (j-1)) (v j) (v (j+1))) := by
    unfold turn hits
    rw [sub_add_cancel]
    exact left_turn (strict _ hprev) (strict _ (next_ne h.size j))
      (fun e => next_two h.size j (h.unique e.symm))
  rw [count_sum h.cross j, hz, zero_add, ht, abs_mul]
  have hn := h.size
  have hs (x : ℤ) : |s x| ≤ 1 := by unfold s; split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)).trans
    (by rw [mul_one, abs_of_nonneg (by omega : (0:ℤ) ≤ n-2)])

noncomputable section

def grid (N : ℤ) := Icc (1 : ℤ) N

def col (N : ℤ) (a b : Pt) (x : ℤ) : ℤ :=
  ∑ y ∈ grid N, s (det a b (x,y))

lemma sum_level {N u : ℤ} (hu : u ∈ grid N) :
    ∑ y ∈ grid N, s (y-u) = N+1-2*u := by
  have hu' := mem_Icc.mp hu
  have f : ∀ y : ℤ, s (y-u) = (if u < y then (1 : ℤ) else 0) -
      (if y < u then 1 else 0) := by
    intro y
    unfold s
    split_ifs <;> omega
  simp_rw [f]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  have h₁ : {y ∈ grid N | u < y} = Ioc u N := by
    ext; simp [grid]; omega
  have h₂ : {y ∈ grid N | y < u} = Ico 1 u := by
    ext; simp [grid]; omega
  rw [h₁,h₂]
  simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, Int.card_Ico]
  omega

lemma s_scale {d : ℤ} (hd : 0 < d) (z : ℤ) : s (d*z) = s z := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [neg_s h, neg_s (mul_neg_of_pos_of_neg hd h)]
  · simp [h]
  · rw [pos_s h, pos_s (mul_pos hd h)]

lemma col_end {N : ℤ} {a b : Pt} (hab : a.1 < b.1) (hb : b.2 ∈ grid N) :
    col N a b b.1 = N+1-2*b.2 := by
  unfold col
  rw [← sum_level hb]
  refine sum_congr rfl fun y _ => ?_
  rw [show det a b (b.1,y) = (b.1-a.1)*(y-b.2) by unfold det; ring,
    s_scale (by omega)]

-- Reflect the intermediate columns in the midpoint of an edge. The
-- rounding errors in the two integer height sums cancel exactly.
lemma col_pair {N x : ℤ} {a b : Pt} (ha : a.2 ∈ grid N) (hb : b.2 ∈ grid N)
    (hx : x ∈ Ioo a.1 b.1) :
    col N a b x + col N a b (a.1+b.1-x) = 2*(N+1-a.2-b.2) := by
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
  let r (u y : ℤ) := s (det a b (u,y)) - s (y-a.2)
  let t (u y : ℤ) := s (det a b (u,y)) - s (y-b.2)
  let I := Icc (min a.2 b.2) (max a.2 b.2)
  have sub : I ⊆ grid N := by
    intro y hy
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    rw [mem_Icc] at hy
    apply mem_Icc.mpr
    omega
  have out (u y : ℤ) (h₁ : a.1 < u) (h₂ : u < b.1) (hy : y ∉ I) :
      r u y = 0 ∧ t u y = 0 := by
    have e : det a b (u,y) = (b.1-u)*(y-a.2)+(u-a.1)*(y-b.2) := by unfold det; ring
    rw [mem_Icc] at hy
    unfold r t
    rw [e]
    by_cases h : y < a.2
    · have p : y-a.2 < 0 := by omega
      have q : y-b.2 < 0 := by omega
      rw [neg_s p, neg_s q, neg_s (add_neg (mul_neg_of_pos_of_neg (by omega) p)
        (mul_neg_of_pos_of_neg (by omega) q))]
      simp
    · have p : 0 < y-a.2 := by omega
      have q : 0 < y-b.2 := by omega
      rw [pos_s p, pos_s q, pos_s (add_pos (mul_pos (by omega) p) (mul_pos (by omega) q))]
      simp
  let w := a.1+b.1-x
  have h₁ : ∑ y ∈ I, r x y = ∑ y ∈ grid N, r x y :=
    sum_subset sub fun y _ hy => (out x y hl hr hy).1
  have h₂ : ∑ y ∈ I, t w y = ∑ y ∈ grid N, t w y :=
    sum_subset sub fun y _ hy => (out w y (by unfold w; omega) (by unfold w; omega) hy).2
  have eq : ∑ y ∈ I, r x y = ∑ y ∈ I, -t w y := by
    refine sum_nbij' (fun y => a.2+b.2-y) (fun y => a.2+b.2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y hy; simp only [I, mem_Icc] at hy ⊢; omega
    · intro y _; omega
    · intro y _; omega
    · intro y _
      unfold r t
      rw [show det a b (w,a.2+b.2-y) = -det a b (x,y) by unfold det w; ring,
        show a.2+b.2-y-b.2 = -(y-a.2) by ring, sneg, sneg]
      ring
  rw [sum_neg_distrib, h₁, h₂] at eq
  unfold r t at eq
  rw [sum_sub_distrib, sum_sub_distrib, sum_level ha, sum_level hb] at eq
  unfold col
  unfold w at eq
  omega

def ink (N : ℤ) (a b : Pt) := ∑ x ∈ grid N, ∑ y ∈ grid N, ray a b (x,y)

-- This endpoint correction telescopes around the polygon.
def potential (N : ℤ) (a : Pt) := (N+1)*a.1 - a.1*a.2 - a.2

def wedge (a b : Pt) := a.1*b.2 - b.1*a.2

lemma ink_pos {N : ℤ} {a b : Pt} (h : a.1 < b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  let I := Ioo a.1 b.1
  have e : ∑ x ∈ I, col N a b x = ∑ x ∈ I, col N a b (a.1+b.1-x) := by
    refine sum_nbij' (fun x => a.1+b.1-x) (fun x => a.1+b.1-x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x hx; simp only [I, mem_Ioo] at hx ⊢; omega
    · intro x _; omega
    · intro x _; omega
    · intro x _
      rw [show a.1+b.1-(a.1+b.1-x) = x by ring]
  have v : ∑ x ∈ I, (col N a b x + col N a b (a.1+b.1-x)) =
      ∑ _x ∈ I, 2*(N+1-a.2-b.2) :=
    sum_congr rfl fun _ hx => col_pair ha.2 hb.2 hx
  rw [sum_add_distrib, ← e, sum_const, nsmul_eq_mul] at v
  have cardI : (I.card : ℤ) = b.1-a.1-1 := by
    rw [Int.card_Ioo]
    omega
  rw [cardI] at v
  have t : Ioc a.1 b.1 = insert b.1 I := by
    ext x
    simp only [I, mem_insert, mem_Ioc, mem_Ioo]
    omega
  have sub : Ioc a.1 b.1 ⊆ grid N := by
    have hx := mem_Icc.mp ha.1
    have hy := mem_Icc.mp hb.1
    intro x hx'
    rw [mem_Ioc] at hx'
    apply mem_Icc.mpr
    omega
  have he : ink N a b = ∑ x ∈ Ioc a.1 b.1, col N a b x := by
    unfold ink
    rw [← sum_subset sub (f := fun x => ∑ y ∈ grid N, ray a b (x,y)) (by
      intro x _ hx
      rw [mem_Ioc] at hx
      apply sum_eq_zero
      intro y _
      have z : jump a b (x,y) = 0 := by
        simp only [jump]; split_ifs <;> omega
      simp [ray,z])]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    obtain ⟨l,r⟩ := mem_Ioc.mp hx
    simp [ray, jump, l, r.not_gt]
  rw [he, t, sum_insert (by simp [I]), col_end h hb.2]
  unfold wedge potential
  linarith only [v]

lemma edge_ink {N : ℤ} {a b : Pt} (h : a.1 ≠ b.1)
    (ha : a.1 ∈ grid N ∧ a.2 ∈ grid N) (hb : b.1 ∈ grid N ∧ b.2 ∈ grid N) :
    ink N a b = wedge a b + potential N b - potential N a := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ink_pos h ha hb
  · have r : ink N a b = -ink N b a := by
      simp only [ink, ray_rev b a, sum_neg_distrib]
    rw [r, ink_pos h hb ha]
    unfold wedge
    ring

def winding (v : ZMod n → Pt) (p : Pt) := ∑ i, ray (v i) (v (i+1)) p

lemma grid_sum {N : ℤ} (h : Simple v)
    (hv : ∀ i, (v i).1 ∈ grid N ∧ (v i).2 ∈ grid N) :
    ∑ p ∈ grid N ×ˢ grid N, winding v p = ∑ i, wedge (v i) (v (i+1)) := by
  unfold winding
  rw [sum_comm]
  have e (i : ZMod n) : ∑ p ∈ grid N ×ˢ grid N, ray (v i) (v (i+1)) p =
      wedge (v i) (v (i+1)) + potential N (v (i+1)) - potential N (v i) := by
    rw [sum_product]
    exact edge_ink (fun he => next_ne h.size i (h.unique he.symm)) (hv i) (hv _)
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, shift (fun i => potential N (v i)) 1]
  ring

def polygon (n : ℕ) (x y : ℕ → ℕ) (i : ZMod n) : Pt := (x i.val, y i.val)

lemma succ_val (i : ZMod n) : (i+1).val = (i.val+1)%n := by
  conv => lhs; arg 1; lhs; rw [← ZMod.natCast_zmod_val i]
  rw [← Nat.cast_succ, ZMod.val_natCast]

lemma index_ne {i j : ZMod n} (h : i ≠ j) : i.val ≠ j.val := by
  intro e
  apply h
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, e]

variable {x y : ℕ → ℕ}

lemma polygon_simple (hn : 22 < n) (h : Valid n x y) : Simple (polygon n x y) where
  size := hn
  unique := by
    intro i j hij
    have e : x i.val = x j.val := Nat.cast_injective (R := ℤ) hij
    exact of_not_not fun ne => index_ne ne (h.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) e)
  separated i j hij hp hq := by
    have r := h.2.2.2 i.val (ZMod.val_lt i) j.val (ZMod.val_lt j) (index_ne hij)
      (by rw [← succ_val]; exact index_ne hp) (by rw [← succ_val]; exact index_ne hq)
    simpa only [polygon, det, succ_val, cr] using r

lemma polygon_mem (h : Valid n x y) (i : ZMod n) :
    (polygon n x y i).1 ∈ grid n ∧ (polygon n x y i).2 ∈ grid n := by
  have hx : 1 ≤ x i.val ∧ x i.val ≤ n := h.1.mapsTo (ZMod.val_lt i)
  have hy : 1 ≤ y i.val ∧ y i.val ≤ n := h.2.1.mapsTo (ZMod.val_lt i)
  simp only [polygon, grid, mem_Icc]
  omega

lemma polygon_area (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) = |∑ p ∈ grid n ×ˢ grid n, winding (polygon n x y) p| := by
  rw [grid_sum (polygon_simple hn h) (polygon_mem h)]
  unfold area2
  rw [Int.natCast_natAbs]
  congr 1
  refine sum_nbij' (fun i => (i : ZMod n)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro i _; exact mem_range.mpr (ZMod.val_lt i)
  · intro i hi; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro i hi
    simp only [wedge, polygon, succ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

lemma side_sum_zero (v : ZMod n → Pt) (p : Pt) :
    ∑ i, jump (v i) (v (i+1)) p = 0 := by
  unfold jump
  rw [sum_sub_distrib, shift (fun i => if (v i).1 < p.1 then (1 : ℤ) else 0) 1, sub_self]

lemma extreme_y_aux {a b p : Pt} (h : a.1 < p.1) (k : p.1 ≤ b.1)
    (hbp : b ≠ p) {t : ℤ} (ha : 0 ≤ t * (p.2-a.2)) (hb : 0 ≤ t * (p.2-b.2))
    (ht : t ≠ 0) (hne : a.2 ≠ b.2) : s (det a b p) = s t := by
  have r : t * det a b p = (b.1-p.1)*(t*(p.2-a.2)) + (p.1-a.1)*(t*(p.2-b.2)) := by
    unfold det; ring
  have hh : 0 < t * det a b p := by
    rw [r]
    by_cases e : p.2 = b.2
    · have hg : p.1 ≠ b.1 := fun ex => hbp (Prod.ext ex.symm e.symm)
      have hp := mul_ne_zero ht (show p.2-a.2 ≠ 0 by omega)
      exact add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (mul_nonneg (by omega) hb)
    · have hp := mul_ne_zero ht (show p.2-b.2 ≠ 0 by omega)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) ha) (mul_pos (by omega) (by omega))
  rcases mul_pos_iff.mp hh with h'|h'
  · rw [pos_s h'.1, pos_s h'.2]
  · rw [neg_s h'.1, neg_s h'.2]

lemma extreme_y (v : ZMod n → Pt) (p : Pt) (t : ℤ) (ht : t ≠ 0)
    (hp : ∀ i, v i ≠ p) (h : ∀ i, 0 ≤ t * (p.2-(v i).2))
    (hy : ∀ i, (v i).2 ≠ (v (i+1)).2) : winding v p = 0 := by
  rw [← mul_zero (s t), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := extreme_y_aux l (le_of_not_gt r) (hp _) (h _) (h _) ht (hy i)
    simp [ray,jump,l,r,e]
  · have e := extreme_y_aux r (le_of_not_gt l) (hp _) (h _) (h _) ht (hy i).symm
    rw [ray_rev]
    simp [ray,jump,l,r,e]
  · simp [ray,jump,l,r]

lemma extreme_x (v : ZMod n → Pt) (p : Pt) (j : ZMod n)
    (h : ∀ i, (v i).1 ≤ p.1) (hj : (v j).1 = p.1)
    (hu : Function.Injective (fun i => (v i).1)) : winding v p = 0 := by
  have e (a b : Pt) (ha : a.1 < p.1) (hb : b.1 = p.1) (hy : b.2 = (v j).2) :
      ray a b p = s (p.2 - (v j).2) := by
    have eq : det a b p = (p.1-a.1)*(p.2-(v j).2) := by unfold det; rw [hb,hy]; ring
    simp [ray, eq, s_scale (show 0 < p.1-a.1 by omega), jump, ha, hb]
  rw [← mul_zero (s (p.2-(v j).2)), ← side_sum_zero v p, mul_sum]
  apply sum_congr rfl
  intro i _
  have hi (k : ZMod n) (he : ¬(v k).1 < p.1) : v k = v j :=
    congrArg v (hu ((le_antisymm (h k) (le_of_not_gt he)).trans hj.symm))
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · rw [hi _ r, e _ _ l hj rfl]
    simp [jump,l,hj]
  · rw [hi _ l, ray_rev, e _ _ r hj rfl]
    simp [jump,r,hj]
  · simp [ray,jump,l,r]

def inside (N : ℤ) := Ioo (1 : ℤ) N ×ˢ Ioo (1 : ℤ) N

def vertices (v : ZMod n → Pt) := univ.image v

lemma perimeter (hn : 22 < n) (h : Valid n x y) {p : Pt}
    (hp : p ∈ grid n ×ˢ grid n) (hi : p ∉ inside n)
    (hv : p ∉ vertices (polygon n x y)) :
    winding (polygon n x y) p = 0 := by
  let v := polygon n x y
  have mem (i) : 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n := by
    simpa only [v, grid, mem_Icc, and_assoc] using polygon_mem h i
  have ne (i) : v i ≠ p := fun e => hv (mem_image.mpr ⟨i,mem_univ _,e⟩)
  have hy (i) : (v i).2 ≠ (v (i+1)).2 := by
    intro he
    have he' : y i.val = y (i+1).val := Nat.cast_injective (R := ℤ) he
    exact index_ne (next_ne hn i).symm
      (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt _) he')
  simp only [grid, inside, mem_product, mem_Icc, mem_Ioo] at hp hi
  change winding v p = 0
  by_cases l : p.1 = 1
  · apply sum_eq_zero
    intro i _
    simp [ray,jump,l,not_lt.mpr (mem i).1,not_lt.mpr (mem (i+1)).1]
  by_cases r : p.1 = n
  · obtain ⟨j,hj,he⟩ := h.1.surjOn (show n ∈ Set.Icc 1 n from ⟨by omega,le_rfl⟩)
    apply extreme_x v p (j : ZMod n) (fun i => by have := mem i; omega) _ (polygon_simple hn h).unique
    change j < n at hj
    simp [v,polygon,ZMod.val_natCast,Nat.mod_eq_of_lt hj,he,r]
  by_cases b : p.2 = 1
  · exact extreme_y v p (-1) (by decide) ne (fun i => by have := mem i; omega) hy
  · exact extreme_y v p 1 (by decide) ne (fun i => by have := mem i; omega) hy

def free (v : ZMod n → Pt) := inside n \ vertices v

def loss (v : ZMod n → Pt) := ∑ p ∈ free v, (2 - |winding v p|)

def outer (v : ZMod n → Pt) := vertices v \ inside n

lemma area_le (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) ≤ (n : ℤ)-2 + ∑ p ∈ free (polygon n x y), |winding (polygon n x y) p| := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sub : vertices v ⊆ grid n ×ˢ grid n := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (polygon_mem h i)
  have small : free v ⊆ grid n ×ˢ grid n \ vertices v := by
    intro p hp
    simp only [free, inside, grid, mem_sdiff, mem_product, mem_Ioo, mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1.le,hp.1.1.2.le⟩,⟨hp.1.2.1.le,hp.1.2.2.le⟩⟩, hp.2⟩
  have r : ∑ p ∈ free v, winding v p = ∑ p ∈ grid n ×ˢ grid n \ vertices v, winding v p := by
    apply sum_subset small
    intro p hp he
    obtain ⟨hg,hv⟩ := mem_sdiff.mp hp
    exact perimeter hn h hg (fun hi => he (mem_sdiff.mpr ⟨hi,hv⟩)) hv
  have z : |∑ p ∈ vertices v, winding v p| ≤ (n : ℤ)-2 := by
    unfold vertices
    rw [sum_image inj.injOn]
    exact vertex_bound (polygon_simple hn h)
  rw [polygon_area hn h, ← sum_sdiff sub, ← r, add_comm]
  exact (abs_add_le _ _).trans (add_le_add z (abs_sum_le_sum_abs _ _))

lemma area_loss (hn : 22 < n) (h : Valid n x y) :
    (area2 n x y : ℤ) + loss (polygon n x y) ≤
      2*(n:ℤ)^2 - 9*((n:ℤ)-1) + 2*((outer (polygon n x y)).card:ℤ) - 3 := by
  let v := polygon n x y
  have inj : Function.Injective v := fun _ _ e => (polygon_simple hn h).unique (congrArg Prod.fst e)
  have sz : (vertices v).card = n := by
    rw [vertices, card_image_of_injective _ inj, card_univ, ZMod.card]
  have si : ((inside n).card : ℤ) = ((n : ℤ)-2)^2 := by
    unfold inside
    rw [card_product, Int.card_Ioo, Nat.cast_mul, pow_two]
    congr 1 <;> omega
  have sf : ((free v).card : ℤ) + n = ((outer v).card : ℤ) + (inside n).card := by
    have a := card_sdiff_add_card_inter (inside n) (vertices v)
    have b := card_sdiff_add_card_inter (vertices v) (inside n)
    rw [inter_comm] at b
    unfold free outer
    omega
  have e := area_le hn h
  unfold loss
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((free v).card : ℤ) + n = _ at sf
  dsimp [v] at sf
  linarith only [e,si,sf]

/-- A point strictly between the endpoints, with integer homogeneous weights. -/
structure Cut (a b q : Pt) : Prop where
  weights : ∃ u w : ℤ, 0 < u ∧ 0 < w ∧
    (u+w)*q.1 = u*a.1 + w*b.1 ∧ (u+w)*q.2 = u*a.2 + w*b.2

lemma Cut.sign {a b q : Pt} (e : Cut a b q) (c : Pt) :
    s (det a q c) = s (det a b c) := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det a q c = w * det a b c := by
    unfold det
    linear_combination (c.2-a.2) * hx - (c.1-a.1) * hy
  rw [← s_scale (add_pos hu hw), z, s_scale hw]

lemma Cut.between {a b q : Pt} (e : Cut a b q) (hab : a.1 ≠ b.1) :
    (a.1 < q.1 ∧ q.1 < b.1) ∨ (b.1 < q.1 ∧ q.1 < a.1) := by
  obtain ⟨u,w,hu,hw,hx,_⟩ := e.weights
  rcases lt_or_gt_of_ne hab with h|h
  · left
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hw (sub_pos.mpr h)]
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
  · right
    constructor <;> apply lt_of_mul_lt_mul_left _ (add_pos hu hw).le
    · nlinarith [mul_pos hu (sub_pos.mpr h)]
    · nlinarith [mul_pos hw (sub_pos.mpr h)]

lemma Cut.keep {a b q c d : Pt} (e : Cut a b q)
    (h : 0 < det c d a * det c d b) : 0 < det c d a * det c d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det c d q = u * det c d a + w * det c d b := by
    unfold det
    linear_combination (d.1-c.1) * hy - (d.2-c.2) * hx
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact mul_pos ha (pos_of_mul_pos_right (z.symm ▸
      add_pos (mul_pos hu ha) (mul_pos hw hb)) (add_pos hu hw).le)
  · apply mul_pos_of_neg_of_neg ha
    apply neg_of_mul_neg_right _ (add_pos hu hw).le
    rw [z]
    exact add_neg (mul_neg_of_pos_of_neg hu ha) (mul_neg_of_pos_of_neg hw hb)

lemma Cut.prev {a b q c : Pt} (e : Cut a b q)
    (hab : a.1 ≠ b.1) (_hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (hqc : q.1 ≠ c.1) :
    ray c a q + ray a q c = ray c a b + ray a b c := by
  have eq : s (det c a q) = s (det c a b) := by rw [rot c a q, rot c a b, e.sign]
  unfold ray
  rw [eq, e.sign, rot c a b, ← mul_add, ← mul_add]
  congr 1
  have := e.between hab
  unfold jump
  split_ifs <;> norm_num <;> omega

lemma Cut.disjoint {a b q c d : Pt} (e : Cut a b q)
    (h : ¬ (det a b c * det a b d ≤ 0 ∧ det c d a * det c d b ≤ 0)) :
    ¬ (det a q c * det a q d ≤ 0 ∧ det c d a * det c d q ≤ 0) := by
  intro ⟨h₁,h₂⟩
  apply h
  refine ⟨?_, le_of_not_gt fun f => (e.keep f).not_ge h₂⟩
  have hc := e.sign c
  have hd := e.sign d
  by_contra! z
  have hs (x y : ℤ) (he : s x = s y) : (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
    unfold s at he
    split_ifs at he <;> omega
  apply (not_lt_of_ge h₁)
  rw [mul_pos_iff, (hs _ _ hc).1,(hs _ _ hd).1,(hs _ _ hc).2,(hs _ _ hd).2]
  exact mul_pos_iff.mp z

lemma Cut.follow {a b q d : Pt} (e : Cut a b q) (h : det b d a ≠ 0) :
    0 < det b d a * det b d q := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  have z : (u+w) * det b d q = u * det b d a := by
    unfold det
    linear_combination (d.1-b.1) * hy - (d.2-b.2) * hx
  apply pos_of_mul_pos_right _ (add_pos hu hw).le
  rw [mul_left_comm, z, mul_left_comm]
  exact mul_pos hu (mul_self_pos.mpr h)

def Turns (v : ZMod n → Pt) : Prop :=
  ∀ i, det (v (i+1)) (v (i+1+1)) (v i) ≠ 0

-- Subdividing an edge at a point in a fresh column preserves the
-- corrected crossing count. Here we telescope just the changed terms.
lemma on_edge (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) :
    winding v q = count (hits v) i + turn (hits v) i := by
  have inj : ∀ {i j}, i ≠ j → (v i).1 ≠ (v j).1 := fun f g => f (h.unique g)
  let R (j : ZMod n) := ray (v i) q (v j)
  have eq (j : ZMod n) :
      ray (v j) (v (j+1)) q - hits v j i - (R (j+1) - R j) =
        if j = i-1 then turn (hits v) i else 0 := by
    by_cases hj : j = i-1
    · rw [if_pos hj]
      subst j
      have ne : i ≠ i-1 := fun f => next_ne h.size i
        ((congrArg (· + 1) f).trans (sub_add_cancel _ _))
      have hs := e.prev (inj (next_ne h.size i).symm) (inj ne) (inj (next_two h.size i)) (hq _)
      unfold turn hits R
      rw [sub_add_cancel, (ray_self _ _).2, (ray_self _ _).1]
      omega
    rw [if_neg hj]
    by_cases hij : i = j
    · subst j
      have z : s (det (v i) q (v (i+1))) = 0 := by rw [e.sign]; simp [det, mul_comm,s]
      have r : s (det (v i) (v (i+1)) q) = 0 := by
        rw [rot, flip q (v (i+1)), sneg, ← rot (v i) q (v (i+1)), z, neg_zero]
      unfold R hits
      rw [(ray_self _ _).1, (ray_self _ _).1]
      simp [ray,z,r]
    have hs : ¬ (det (v i) q (v j) * det (v i) q (v (j+1)) ≤ 0 ∧
        det (v j) (v (j+1)) (v i) * det (v j) (v (j+1)) q ≤ 0) := by
      by_cases he : i+1 = j
      · subst j
        exact fun w => (e.follow (ht i)).not_ge w.2
      exact e.disjoint (h.separated i j hij he fun f => hj (eq_sub_iff_add_eq.mpr f))
    have g := square (hq i).symm (inj (next_ne h.size j).symm) (inj hij)
      (inj (fun f => hj (eq_sub_iff_add_eq.mpr f.symm))) (hq _) (hq _) hs
    exact sub_eq_zero.mpr g
  have a := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  simp only [sum_sub_distrib, shift R, sum_ite_eq', mem_univ, if_true] at a
  unfold winding count
  omega

lemma on_edge_bound (h : Simple v) (ht : Turns v) (i : ZMod n) (q : Pt)
    (hq : ∀ j, q.1 ≠ (v j).1) (e : Cut (v i) (v (i+1)) q) : |winding v q| ≤ 1 := by
  have a := vertex_bound h
  rw [count_sum h.cross i, abs_mul, abs_of_pos (by have := h.size; omega : 0 < (n:ℤ)-2)] at a
  rw [on_edge h ht i q hq e]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)-2 by have := h.size; omega)
  rwa [mul_one]

lemma Cut.zero {a b q : Pt} (e : Cut a b q) : det a b q = 0 := by
  obtain ⟨u,w,hu,hw,hx,hy⟩ := e.weights
  apply mul_left_cancel₀ (add_pos hu hw).ne'
  unfold det
  linear_combination (b.1-a.1) * hy - (b.2-a.2) * hx

lemma Cut.straddle {a b q c d : Pt} (e : Cut a b q) (g : Cut c d q) :
    det c d a * det c d b ≤ 0 := by
  by_contra! f
  have he := e.keep f
  rw [g.zero, mul_zero] at he
  exact lt_irrefl _ he

lemma Cut.no_next {a b q d : Pt} (e : Cut a b q) (f : Cut b d q) (h : det b d a ≠ 0) :
    False := by
  have he := e.follow h
  rw [f.zero, mul_zero] at he
  exact lt_irrefl _ he

omit [NeZero n] in
lemma cut_unique (h : Simple v) (ht : Turns v) {i j : ZMod n} {q : Pt}
    (e : Cut (v i) (v (i+1)) q) (f : Cut (v j) (v (j+1)) q) : i = j := by
  by_contra hij
  by_cases hp : i+1 = j
  · subst j; exact e.no_next f (ht i)
  by_cases hq : j+1 = i
  · subst i; exact f.no_next e (ht j)
  exact h.separated i j hij hp hq ⟨f.straddle e, e.straddle f⟩

lemma ray_at_height {a b : Pt} {X Y : ℤ} (e : Cut a b (X,Y)) (hab : a.1 ≠ b.1)
    (y : ℤ) : ray a b (X,y) = s (y-Y) * jump a b (X,y) := by
  have z : det a b (X,y) = (b.1-a.1)*(y-Y) := by
    have g := e.zero
    unfold det at *
    linear_combination g
  unfold ray
  rw [z]
  rcases e.between hab with ⟨l,r⟩ | ⟨l,r⟩
  · change a.1 < X at l
    change X < b.1 at r
    simp [s_scale (show 0 < b.1-a.1 by omega), jump,l,r.not_gt]
  · change b.1 < X at l
    change X < a.1 at r
    rw [show (b.1-a.1)*(y-Y) = -((a.1-b.1)*(y-Y)) by ring,
      sneg,s_scale (by omega)]
    simp [jump,l,r.not_gt]

def Active (v : ZMod n → Pt) (X : ℤ) (i : ZMod n) :=
  jump (v i) (v (i+1)) (X,0) ≠ 0

-- Compare the query to the highest crossing at or below it. Only
-- that one edge can change its contribution.
lemma fresh_bound (h : Simple v) (ht : Turns v) (X y : ℤ)
    (fresh : ∀ i, X ≠ (v i).1) (Y : ZMod n → ℤ)
    (cross : ∀ i, Active v X i → Cut (v i) (v (i+1)) (X,Y i)) :
    |winding v (X,y)| ≤ 2 := by
  classical
  let J (i : ZMod n) := jump (v i) (v (i+1)) (X,0)
  have f (i : ZMod n) (z : ℤ) : ray (v i) (v (i+1)) (X,z) = s (z-Y i) * J i := by
    by_cases hi : Active v X i
    · exact ray_at_height (cross i hi) (fun g => next_ne h.size i (h.unique g.symm)) _
    · have he : J i = 0 := not_ne_iff.mp hi
      rw [he,mul_zero]
      change s _ * |J i| = 0
      simp [he]
  let B := univ.filter (fun i => Active v X i ∧ Y i ≤ y)
  by_cases hb : B.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image B Y hb
    obtain ⟨hai,hyi⟩ := (mem_filter.mp hi).2
    have w := on_edge_bound h ht i _ fresh (cross i hai)
    have diff (j : ZMod n) :
        ray (v j) (v (j+1)) (X,y) - ray (v j) (v (j+1)) (X,Y i) =
        if j = i then s (y-Y i) * J i else 0 := by
      rw [f, f]
      by_cases hj : j = i
      · subst j; simp [s]
      rw [if_neg hj]
      by_cases ha : Active v X j
      · have he : Y j ≠ Y i := by
          intro g
          have t := cross j ha
          rw [g] at t
          exact hj (cut_unique h ht t (cross i hai))
        by_cases hy : Y j ≤ y
        · have := hm j (mem_filter.mpr ⟨mem_univ _,ha,hy⟩)
          rw [pos_s (by omega : 0 < y-Y j),pos_s (by omega : 0 < Y i-Y j),sub_self]
        · rw [neg_s (by omega : y-Y j < 0),neg_s (by omega : Y i-Y j < 0),sub_self]
      · have he : J j = 0 := not_ne_iff.mp ha
        simp [he]
    have g := sum_congr (s₁ := univ) rfl (fun j _ => diff j)
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at g
    have le : |s (y-Y i) * J i| ≤ 1 := by
      unfold s J jump
      split_ifs <;> norm_num
    unfold winding at *
    rw [abs_le] at w le ⊢
    omega
  · have he (i : ZMod n) : ray (v i) (v (i+1)) (X,y) = -J i := by
      rw [f]
      by_cases ha : Active v X i
      · have hy : ¬ Y i ≤ y := fun e => hb ⟨i,mem_filter.mpr ⟨mem_univ _,ha,e⟩⟩
        rw [neg_s (by omega : y-Y i < 0),neg_one_mul]
      · have hj : J i = 0 := not_ne_iff.mp ha
        simp [hj]
    unfold winding
    simp_rw [he]
    rw [sum_neg_distrib, show ∑ i, J i = 0 from side_sum_zero v (X,0)]
    norm_num

def dil (k : ℤ) (p : Pt) : Pt := (k*p.1,k*p.2)

lemma dil_det (a b c : Pt) (k : ℤ) :
    det (dil k a) (dil k b) (dil k c) = (k*k) * det a b c := by
  unfold det dil
  ring

omit [NeZero n] in
lemma dil_simple (h : Simple v) {k : ℤ} (hk : 0 < k) : Simple (dil k ∘ v) where
  size := h.size
  unique _ _ e := h.unique (mul_left_cancel₀ hk.ne' e)
  separated i j he hp hq := by
    have hv := h.separated i j he hp hq
    have eq (u w : ℤ) : (k*k*u) * (k*k*w) ≤ 0 ↔ u*w ≤ 0 := by
      rw [show k*k*u*(k*k*w) = (k*k*(k*k))*(u*w) by ring]
      have hp : 0 < k*k*(k*k) := by positivity
      exact ⟨fun g => le_of_not_gt (fun f => (mul_pos hp f).not_ge g),
        mul_nonpos_of_nonneg_of_nonpos hp.le⟩
    simpa only [Function.comp_apply, dil_det, eq] using hv

omit [NeZero n] in
lemma dil_turn (h : Turns v) {k : ℤ} (hk : 0 < k) : Turns (dil k ∘ v) := by
  intro i
  simp only [Function.comp_apply, dil_det]
  exact mul_ne_zero (by positivity) (h i)

lemma dil_jump (a b p : Pt) {k : ℤ} (hk : 0 < k) :
    jump (dil k a) (dil k b) (dil k p) = jump a b p := by
  simp only [jump,dil,mul_lt_mul_iff_right₀ hk]

lemma dil_wind (v : ZMod n → Pt) (p : Pt) {k : ℤ} (hk : 0 < k) :
    winding (dil k ∘ v) (dil k p) = winding v p := by
  simp only [winding,Function.comp_apply,ray,dil_det,dil_jump _ _ _ hk,s_scale (mul_pos hk hk)]

lemma cut_scaled {a b : Pt} {k X : ℤ} (l : a.1 < X) (r : X < b.1)
    (hd : b.1 - a.1 ∣ k) : ∃ Y, Cut (dil k a) (dil k b) (k*X,Y) := by
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d*((b.1-X)*a.2+(X-a.1)*b.2),⟨b.1-X,X-a.1,by omega,by omega,?_,?_⟩⟩ <;>
    unfold dil <;> ring

lemma wind_fresh (h : Simple v) (ht : Turns v) (p : Pt) (hp : ∀ i, p.1 ≠ (v i).1) :
    |winding v p| ≤ 2 := by
  let dx (i : ZMod n) := (v (i+1)).1 - (v i).1
  let k := ∏ i, |dx i|
  have hk : 0 < k := by
    apply prod_pos
    intro i _
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => next_ne h.size i (h.unique e)))
  have hd (i) : dx i ∣ k := by
    have f : |dx i| ∣ k := dvd_prod_of_mem (fun i => |dx i|) (mem_univ i)
    simpa using f
  have a (i) : ∃ Y, Active (dil k ∘ v) (k*p.1) i →
      Cut (dil k (v i)) (dil k (v (i+1))) (k*p.1,Y) := by
    by_cases he : Active (dil k ∘ v) (k*p.1) i
    · have g : jump (v i) (v (i+1)) p ≠ 0 := by rw [← dil_jump _ _ _ hk]; exact he
      have f := hp i
      have f' := hp (i+1)
      by_cases l : (v i).1 < p.1
      · have r : p.1 < (v (i+1)).1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,hY⟩ := cut_scaled l r (hd i)
        exact ⟨Y,fun _ => hY⟩
      · have r : (v (i+1)).1 < p.1 := by unfold jump at g; split_ifs at g <;> omega
        obtain ⟨Y,⟨u,w,hu,hw,hx,hy⟩⟩ := cut_scaled r (by exact lt_of_le_of_ne (le_of_not_gt l) f)
          (show (v i).1 - (v (i+1)).1 ∣ k by rw [← neg_sub,neg_dvd]; exact hd i)
        exact ⟨Y, fun _ => ⟨w,u,hw,hu,by rw [add_comm w, hx, add_comm],by rw [add_comm w,hy,add_comm]⟩⟩
    · exact ⟨0,fun ha => (he ha).elim⟩
  choose Y hY using a
  rw [← dil_wind v p hk]
  exact fresh_bound (dil_simple h hk) (dil_turn ht hk) _ _
    (fun i e => hp i (mul_left_cancel₀ hk.ne' e)) Y hY

-- Scale the grid and move slightly to the left, preserving the half-open
-- convention. Average an upward and a downward perturbation to handle ties.
def probe (k t : ℤ) (p : Pt) : Pt := (k*p.1-1,k*p.2+t)

lemma probe_lt {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*x < k*y-1 ↔ x < y := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by omega : k*x < k*y) (by omega)
  · intro h
    have u := mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (show 0 ≤ k by omega)
    rw [mul_add,mul_one] at u
    omega

lemma probe_fresh {k : ℤ} (hk : 1 < k) (x y : ℤ) : k*y-1 ≠ k*x := by
  by_cases h : x < y
  · have := (probe_lt hk x y).mpr h
    omega
  · have := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ k by omega)
    omega

lemma probe_ray {k : ℤ} (hk : 1 < k) (a b p : Pt) (t : ℤ) :
    ray (dil k a) (dil k b) (probe k t p) =
      s (k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) * |jump a b p| := by
  have he : det (dil k a) (dil k b) (probe k t p) =
      k*(k * det a b p + ((b.1-a.1)*t + (b.2-a.2))) := by unfold det dil probe; ring
  unfold ray
  rw [he, s_scale (by omega)]
  simp only [jump, dil, probe, probe_lt hk]

lemma pair_sign {k u w z : ℤ} (hu : |u| < k) (hw : |w| < k) (h : s u = -s w) :
    s (k*z+u) + s (k*z+w) = 2*s z := by
  rw [abs_lt] at hu hw
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh : k*z ≤ k*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_neg_one] at hh
    rw [neg_s hz, neg_s (by omega : k*z+u < 0),neg_s (by omega : k*z+w < 0)]
    norm_num
  · rw [hz,mul_zero,zero_add,zero_add,h]
    simp [s]
  · have hh : k*1 ≤ k*z := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_one] at hh
    rw [pos_s hz, pos_s (by omega : 0 < k*z+u),pos_s (by omega : 0 < k*z+w)]
    norm_num

lemma offset {N a b : ℤ} (ha : |a| < N) (hb : |b| < N) (hne : a ≠ 0) :
    |a*N+b| < N*N+N ∧ |a*(-N)+b| < N*N+N ∧ s (a*N+b) = -s (a*(-N)+b) := by
  have hn : 0 < N := lt_of_le_of_lt (abs_nonneg _) ha
  have hm : |a*N| < N*N := by simpa only [abs_mul,abs_of_pos hn] using
    (show |a| * N < N*N from mul_lt_mul_of_pos_right ha hn)
  rw [abs_lt] at hm hb
  rw [mul_neg]
  refine ⟨abs_lt.mpr (by omega),abs_lt.mpr (by omega),?_⟩
  rcases lt_or_gt_of_ne hne with e|e
  · have hg := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hn.le
    rw [neg_one_mul] at hg
    rw [neg_s (by omega : a*N+b < 0),pos_s (by omega : 0 < -(a*N)+b)]
  · have hg := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hn.le
    rw [one_mul] at hg
    rw [pos_s (by omega : 0 < a*N+b),neg_s (by omega : -(a*N)+b < 0)]
    norm_num

lemma winding_bound (h : Simple v) (ht : Turns v)
    (hv : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n) (p : Pt) :
    |winding v p| ≤ 2 := by
  let N : ℤ := n
  let k := N*N+N
  have hn := h.size
  have hk : 1 < k := by unfold k N; nlinarith
  have b (t : ℤ) : |winding (dil k ∘ v) (probe k t p)| ≤ 2 :=
    wind_fresh (dil_simple h (by omega)) (dil_turn ht (by omega)) _ (fun _ => probe_fresh hk _ _)
  have eq : winding (dil k ∘ v) (probe k N p) + winding (dil k ∘ v) (probe k (-N) p) =
      2 * winding v p := by
    unfold winding
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have a := hv i
    have c := hv (i+1)
    simp only [grid,mem_Icc] at a c
    obtain ⟨l,r,e⟩ := offset (N:=N) (a := (v (i+1)).1-(v i).1) (b := (v (i+1)).2-(v i).2)
      (by rw [abs_lt]; unfold N; omega) (by rw [abs_lt]; unfold N; omega)
      (sub_ne_zero.mpr fun g => next_ne h.size i (h.unique g))
    simp only [Function.comp_apply,probe_ray hk]
    rw [← add_mul, pair_sign l r e, mul_assoc]
    rfl
  have b₁ := b N
  have b₂ := b (-N)
  rw [abs_le] at b₁ b₂ ⊢
  omega

lemma polygon_turns (hn : 22 < n) (h : Valid n x y) : Turns (polygon n x y) := by
  intro i
  have g := h.2.2.1 i.val (ZMod.val_lt i) (i+1).val (ZMod.val_lt _)
    (index_ne (next_ne hn i).symm)
  rw [← rot]
  simp only [det,polygon,succ_val]
  simp only [cr,succ_val] at g
  intro e
  apply g
  linear_combination e

def quad (a p : Pt) : ℤ :=
  |(if a.1 < p.1 then (1:ℤ) else 0) - (if a.2 < p.2 then 1 else 0)|

lemma across {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : p.2 ≤ a.2) (hz : p.2 ≤ b.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = -1 := by
  have t := extreme_y_aux ha hb hne (t:=-1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma across' {a b p : Pt} (ha : a.1 < p.1) (hb : p.1 ≤ b.1)
    (hy : a.2 < p.2) (hz : b.2 < p.2) (hne : b ≠ p) (hh : a.2 ≠ b.2) :
    s (det a b p) = 1 := by
  have t := extreme_y_aux ha hb hne (t:=1) (by omega) (by omega) (by decide) hh
  exact t.trans (by decide)

lemma swap_det (a b p : Pt) : det a.swap b.swap p.swap = -det a b p := by
  unfold det
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

lemma swap_base {a b p : Pt} (hy : a.2 ≠ b.2) (ha : a ≠ p) (hb : b ≠ p)
    (g : a.2 < p.2 ↔ b.2 < p.2) : ray a b p = quad b p - quad a p := by
  have e (c d : Pt) (hn : d ≠ p) (hne : c.2 ≠ d.2)
      (l : c.1 < p.1) (r : ¬ d.1 < p.1)
      (k : c.2 < p.2 ↔ d.2 < p.2) :
      ray c d p = quad d p - quad c p := by
    by_cases g : d.2 < p.2
    · have z := across' l (le_of_not_gt r) (k.mpr g) g hn hne
      norm_num [ray,jump,quad,l,r,g,k.mpr g,z]
    · have f : ¬ c.2 < p.2 := mt k.mp g
      have z := across l (le_of_not_gt r) (le_of_not_gt f) (le_of_not_gt g) hn hne
      norm_num [ray,jump,quad,l,r,g,f,z]
  by_cases l : a.1 < p.1 <;> by_cases r : b.1 < p.1
  · simp [ray,jump,quad,g,l,r]
  · exact e a b hb hy l r g
  · rw [ray_rev, e b a ha hy.symm r l g.symm]; ring
  · simp [ray,jump,quad,g,l,r]

lemma swap_ray {a b p : Pt} (hx : a.1 ≠ b.1) (hy : a.2 ≠ b.2)
    (ha : a ≠ p) (hb : b ≠ p) :
    ray a b p + ray a.swap b.swap p.swap = quad b p - quad a p := by
  by_cases g : a.2 < p.2 ↔ b.2 < p.2
  · rw [swap_base hy ha hb g]
    simp [ray,jump,g]
  by_cases j : a.1 < p.1 ↔ b.1 < p.1
  · have sa : a.swap ≠ p.swap := fun h => ha (Prod.swap_injective h)
    have sb : b.swap ≠ p.swap := fun h => hb (Prod.swap_injective h)
    have q (c : Pt) : quad c.swap p.swap = quad c p := by
      simp only [quad,Prod.fst_swap,Prod.snd_swap]; rw [abs_sub_comm]
    rw [swap_base (a:=a.swap) (b:=b.swap) hx sa sb j,q,q]
    simp [ray,jump,j]
  simp only [ray,jump,quad,swap_det,sneg,Prod.fst_swap]
  split_ifs <;> norm_num <;> tauto

def Separate (v : ZMod n → Pt) := ∀ i, (v i).1 ≠ (v (i+1)).1 ∧ (v i).2 ≠ (v (i+1)).2

lemma swap_wind (p : Pt) (h : Separate v) (hp : ∀ i, v i ≠ p) :
    winding (Prod.swap ∘ v) p.swap = -winding v p := by
  have e (i : ZMod n) := swap_ray (h i).1 (h i).2 (hp i) (hp (i+1))
  have g := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_sub_distrib,shift (fun i => quad (v i) p) 1] at g
  simp only [winding,Function.comp_apply]
  omega

def reflect (n : ℕ) (a : ℤ) := (n:ℤ)+1-a
def up (n : ℕ) (a : Pt) : Pt := (a.1,reflect n a.2)
def mirrorPt (n : ℕ) (a : Pt) : Pt := (reflect n a.1,a.2)
def rev (v : ZMod n → Pt) := up n ∘ v
def tr (v : ZMod n → Pt) := Prod.swap ∘ v
def mir (v : ZMod n → Pt) := mirrorPt n ∘ v

lemma rev_wind (v : ZMod n → Pt) (p : Pt) :
    winding (rev v) (up n p) = -winding v p := by
  have e (a b : Pt) : det (up n a) (up n b) (up n p) = -det a b p := by
    unfold det up reflect
    ring
  simp only [winding,rev,Function.comp_apply,ray,e,sneg,jump,neg_mul,sum_neg_distrib]
  rfl

-- Vertices have already been counted. Each other interior grid point
-- contributes the difference between two and its absolute crossing count.
def fee (v : ZMod n → Pt) (p : Pt) :=
  if p ∈ vertices v then (0:ℤ) else 2-|winding v p|

def bot (v : ZMod n → Pt) :=
  if (1,1) ∈ vertices v then (2:ℤ) else 0

def bill (v : ZMod n → Pt) := bot v + fee v (2,2) + fee v (2,3) + fee v (3,2) + fee v (3,3)

lemma tr_mem (p : Pt) : p.swap ∈ vertices (tr v) ↔ p ∈ vertices v := by
  simp [vertices,tr]

lemma rev_mem (p : Pt) : up n p ∈ vertices (rev v) ↔ p ∈ vertices v := by
  have he : Function.Injective (up n) := by
    intro a b h
    simp only [up,reflect,Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  simp only [vertices,mem_image,rev,Function.comp_apply,he.eq_iff]

lemma rev_fee (p : Pt) : fee (rev v) (up n p) = fee v p := by
  simp only [fee,rev_mem,rev_wind,abs_neg]

lemma tr_fee (h : Separate v) (p : Pt) : fee (tr v) p.swap = fee v p := by
  unfold fee
  simp only [tr_mem]
  split
  · rfl
  next he =>
    have hp (i) : v i ≠ p := fun e => he (mem_image.mpr ⟨i,mem_univ _,e⟩)
    rw [tr,swap_wind p h hp,abs_neg]

lemma mir_fee (h : Separate v) (p : Pt) : fee (mir v) (mirrorPt n p) = fee v p := by
  have hs : Separate (rev (tr v)) := by
    intro i
    have hi := h i
    simp only [rev,tr,Function.comp_apply,up,reflect,Prod.fst_swap,Prod.snd_swap]
    exact ⟨hi.2,by omega⟩
  exact (tr_fee hs (up n p.swap)).trans ((rev_fee p.swap).trans (tr_fee h p))

lemma tr_bill (h : Separate v) : bill (tr v) = bill v := by
  have e (a b : ℤ) : fee (tr v) (a,b) = fee v (b,a) := tr_fee h (b,a)
  have f : bot (tr v) = bot v := by
    unfold bot
    simp only [show (1,1) ∈ vertices (tr v) ↔ (1,1) ∈ vertices v from tr_mem (1,1)]
  unfold bill
  rw [f,e,e,e,e]
  ring

-- Consequences of a putative counterexample in any orientation of
-- the square. The last inequality charges two for each occupied corner.
structure Board (v : ZMod n → Pt) : Prop where
  size : 22 < n
  bounds : ∀ i, 1 ≤ (v i).1 ∧ (v i).1 ≤ n ∧ 1 ≤ (v i).2 ∧ (v i).2 ≤ n
  xi : Function.Injective (fun i => (v i).1)
  yi : Function.Injective (fun i => (v i).2)
  nonneg : ∀ p, 0 ≤ fee v p
  small : ∀ S : Finset Pt, S ⊆ inside n → ∑ p ∈ S, fee v p ≤ 4
  low : bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) ≤ 4

lemma Board.sep (h : Board v) : Separate v := fun i =>
  ⟨fun e => next_ne h.size i (h.xi e.symm),fun e => next_ne h.size i (h.yi e.symm)⟩

omit [NeZero n] in
lemma rev_rev (v : ZMod n → Pt) : rev (rev v) = v := by
  funext i
  simp [rev,up,reflect]

lemma Board.flipY (h : Board v) : Board (rev v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [rev,up,Function.comp_apply,reflect]; omega
  xi := h.xi
  yi := by
    intro i j he
    apply h.yi
    simp only [rev,up,Function.comp_apply,reflect] at he
    dsimp
    omega
  nonneg p := by
    have eq : up n (up n p) = p := by simp [up,reflect]
    rw [← eq,rev_fee]
    exact h.nonneg _
  small S hs := by
    have eq (p : Pt) : fee (rev v) p = fee v (up n p) := by
      rw [← rev_fee,rev_rev]
    have he : Function.Injective (up n) := by
      intro a b g
      simp only [up,reflect,Prod.mk.injEq] at g
      exact Prod.ext g.1 (by omega)
    simp_rw [eq]
    rw [← sum_image he.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,up,reflect] at t ⊢
    omega
  low := by
    change bill (rev v) + bill (rev (rev v)) + bill (rev (mir v)) + bill (rev (rev (mir v))) ≤ 4
    rw [rev_rev,rev_rev]
    linarith only [h.low]

lemma Board.transpose (h : Board v) : Board (tr v) where
  size := h.size
  bounds i := by
    have := h.bounds i
    simp only [tr,Function.comp_apply,Prod.fst_swap,Prod.snd_swap]; omega
  xi := h.yi
  yi := h.xi
  nonneg p := (h.nonneg p.swap).trans_eq (tr_fee h.sep p.swap).symm
  small S hs := by
    have eq (p : Pt) : fee (tr v) p = fee v p.swap := tr_fee h.sep p.swap
    simp_rw [eq]
    rw [← sum_image Prod.swap_injective.injOn]
    apply h.small
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have t := hs hq
    simp only [inside,mem_product,mem_Ioo,Prod.fst_swap,Prod.snd_swap] at t ⊢
    tauto
  low := by
    have sm : Separate (mir v) := by
      intro i
      have hi := h.sep i
      simp only [mir,mirrorPt,Function.comp_apply,reflect]
      exact ⟨by omega,hi.2⟩
    have sr : Separate (rev (mir v)) := by
      intro i
      have hi := h.sep i
      simp only [rev,up,mir,mirrorPt,Function.comp_apply,reflect]
      omega
    change bill (tr v) + bill (tr (mir v)) + bill (tr (rev v)) + bill (tr (rev (mir v))) ≤ 4
    rw [tr_bill h.sep,tr_bill sm,tr_bill h.flipY.sep,tr_bill sr]
    linarith only [h.low]

lemma Board.flipX (h : Board v) : Board (mir v) := h.transpose.flipY.transpose

def Adj (i j : ZMod n) := i+1 = j ∨ j+1 = i

omit [NeZero n] in
lemma Adj.sym {i j : ZMod n} (h : Adj i j) : Adj j i := h.symm

omit [NeZero n] in
lemma Adj.two {i a b c : ZMod n} (ha : Adj i a) (hb : Adj i b) (hc : Adj i c)
    (h : a ≠ b) : c = a ∨ c = b := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> grind

lemma lower (p : Pt) (h : winding v p ≠ 0) :
    ∃ i j, Adj i j ∧ (v i).1 < p.1 ∧ p.1 ≤ (v j).1 ∧ 0 ≤ det (v i) (v j) p := by
  by_contra! g
  apply h
  rw [← neg_zero,← side_sum_zero v p,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases l : (v i).1 < p.1 <;> by_cases r : (v (i+1)).1 < p.1
  · simp [ray,jump,l,r]
  · have e := g i (i+1) (.inl rfl) l (le_of_not_gt r)
    simp [ray,jump,l,r,neg_s e]
  · have e := g (i+1) i (.inr rfl) r (le_of_not_gt l)
    rw [ray_rev]
    simp [ray,jump,l,r,neg_s e]
  · simp [ray,jump,l,r]

lemma live (p : Pt) (h : fee v p < 2) (ne : ∀ i, v i ≠ p) : winding v p ≠ 0 := by
  have g : p ∉ vertices v := by
    intro hp
    obtain ⟨i,_,hi⟩ := mem_image.mp hp
    exact ne i hi
  intro e
  simp [fee,g,e] at h

lemma Board.near (h : Board v) :
    ∃ i j, Adj i j ∧ (v i).1 = 1 ∧ 2 ≤ (v j).1 ∧
      ((v j).1-2)*((v i).2-5) + ((v j).2-5) ≤ 0 := by
  let S := ({(2,2),(2,3),(2,4),(2,5)} : Finset Pt)
  have hn := h.size
  have hs : S ⊆ inside n := by
    intro p hp
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [inside,mem_product,mem_Ioo] <;> omega
  have ex : ∃ p ∈ S, winding v p ≠ 0 := by
    by_contra! g
    have u (a : ℤ) (ha : (2,a) ∈ S) :
        fee v (2,a) = 2 - (if (2,a) ∈ vertices v then 2 else 0) := by
      simp [fee,g _ ha]; split <;> norm_num
    have ub := h.small S hs
    have eq : ∑ p ∈ S, fee v p = fee v (2,2)+fee v (2,3)+fee v (2,4)+fee v (2,5) := by
      norm_num [S,add_assoc]
    rw [eq,u 2 (by simp [S]),u 3 (by simp [S]),u 4 (by simp [S]),u 5 (by simp [S])] at ub
    have uni (a b : ℤ) (ea : (2,a) ∈ vertices v) (eb : (2,b) ∈ vertices v) : a = b := by
      obtain ⟨i,_,ei⟩ := mem_image.mp ea
      obtain ⟨j,_,ej⟩ := mem_image.mp eb
      have he := h.xi (show (v i).1 = (v j).1 by rw [ei,ej])
      rw [he,ej] at ei
      exact (congrArg Prod.snd ei).symm
    split_ifs at ub <;> first | omega | grind
  obtain ⟨p,hp,hw⟩ := ex
  obtain ⟨i,j,ha,hl,hr,he⟩ := lower p hw
  have hxy : p.1 = 2 ∧ p.2 ≤ 5 := by
    simp only [S,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num
  have hi := h.bounds i
  have l : (v i).1 = 1 := by omega
  refine ⟨i,j,ha,l,by omega,?_⟩
  unfold det at he
  rw [l,hxy.1] at he
  nlinarith [mul_nonneg (show 0 ≤ (v j).1-1 by omega) (show 0 ≤ 5-p.2 by omega)]

-- The long edge at the left, indexed from its lower end. Reflections
-- and transposition transport this description to all four sides.
def Along (v : ZMod n → Pt) (i j : ZMod n) : Prop :=
  Adj i j ∧ (v i).1 + (v j).1 = 3 ∧ (v i).2 ≤ 9 ∧ (n:ℤ)-8 ≤ (v j).2

lemma Board.along (h : Board v) : ∃ i j, Along v i j := by
  obtain ⟨i,j,e,a,b,c⟩ := h.near
  obtain ⟨i',k,f,d,g,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at d g z
  have he := h.xi (d.trans a.symm)
  subst i'
  have hn := h.size
  have s := h.bounds j
  have t := h.bounds k
  have u := h.bounds i
  have l : (v j).1 = 2 ∧ (v j).2 ≤ 5 ∨ 3 ≤ (v j).1 ∧ (v i).2 ≤ 9 := by
    by_cases p : (v j).1 = 2
    · rw [p] at c
      left; exact ⟨p,by norm_num at c; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! r
      nlinarith [mul_nonneg (show 0 ≤ (v j).1-3 by omega) (show 0 ≤ (v i).2-5 by omega)]
  have r : (v k).1 = 2 ∧ (n:ℤ)-4 ≤ (v k).2 ∨ 3 ≤ (v k).1 ∧ (n:ℤ)-8 ≤ (v i).2 := by
    by_cases p : (v k).1 = 2
    · rw [p] at z
      left; exact ⟨p,by norm_num at z; omega⟩
    · right
      refine ⟨by omega,?_⟩
      by_contra! q
      nlinarith [mul_nonneg (show 0 ≤ (v k).1-3 by omega) (show 0 ≤ (n:ℤ)-4-(v i).2 by omega)]
  rcases l with l|l <;> rcases r with r|r
  · have hj := h.xi (l.1.trans r.1.symm)
    subst k
    omega
  · exact ⟨j,i,e.sym,by omega,by omega,by omega⟩
  · exact ⟨i,k,f,by omega,by omega,by omega⟩
  · omega

lemma Board.noFar (h : Board v) {i j k : ZMod n} (e : Along v i j)
    (hj : (v j).1 = 1) (hk : (v k).1 = 3) (hl : (v k).2 ≤ 2) (a : Adj j k) : False := by
  obtain ⟨b,c,bc,bx,cx,z⟩ := h.flipY.near
  simp only [rev,Function.comp_apply,up,reflect] at bx cx z
  have hb := h.xi (bx.trans hj.symm)
  subst b
  have hn := h.size
  have bj := h.bounds j
  obtain ⟨ij,s,t,_⟩ := e
  have ne : i ≠ k := by intro g; subst k; omega
  rcases ij.sym.two a bc ne with rfl|rfl
  · rw [show (v c).1 = 2 by omega] at z
    norm_num at z
    omega
  · rw [hk] at z
    norm_num at z
    omega

variable {i j k l : ZMod n}

omit [NeZero n] in
lemma Along.back (a : Along v i j) : Along (rev v) j i := by
  obtain ⟨e,f,g,h⟩ := a
  exact ⟨e.sym,by simp [rev,up]; omega,by simp [rev,up,reflect]; omega,
    by simp [rev,up,reflect]; omega⟩

lemma Board.first (h : Board v) (a : Along v i j) {t : ZMod n} (hx : (v t).1 ≤ 2) :
    t = i ∨ t = j := by
  have m := h.bounds i
  have w := h.bounds j
  have r := h.bounds t
  have e := a.2.1
  by_cases p : (v t).1 = (v i).1
  · exact .inl (h.xi p)
  · exact .inr (h.xi (by dsimp; omega))

lemma Board.inner (h : Board v) (a : Along v i j) (b : Along (tr v) k l) (ne : i ≠ k) :
    3 ≤ (v k).1 := by
  by_contra! e
  rcases h.first a (show (v k).1 ≤ 2 by omega) with f|f
  · exact ne f.symm
  · have u := h.bounds l
    have hn := h.size
    have m := a.2.2.2
    have s : (v k).2 + (v l).2 = 3 := b.2.1
    subst k
    omega

lemma Board.bill_nn (h : Board v) : 0 ≤ bill v := by
  have e : 0 ≤ bot v := by unfold bot; split <;> omega
  unfold bill
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg e (h.nonneg _)) (h.nonneg _))
    (h.nonneg _)) (h.nonneg _)

lemma Board.row (h : Board v) (a : Along v i j) {y : ℤ} (hy : y ≤ 3)
    (big : y < (v i).2 ∨ (v i).1 = 1) (cheap : fee v (2,y) < 2) :
    (v i).1 = 1 ∧ ∃ t, Adj i t ∧ 3 ≤ (v t).1 ∧
      ((v t).1-2)*((v i).2-y) + ((v t).2-y) ≤ 0 := by
  have hn := h.size
  obtain ⟨ha,he,hlo,hhi⟩ := a
  have aa : Along v i j := ⟨ha,he,hlo,hhi⟩
  have hi := h.bounds i
  have hj := h.bounds j
  have w : winding v (2,y) ≠ 0 := by
    apply live _ cheap
    intro t ht
    have xt : (v t).1 = 2 := congrArg Prod.fst ht
    have yt : (v t).2 = y := congrArg Prod.snd ht
    rcases h.first aa (t:=t) xt.le with rfl|rfl <;> omega
  obtain ⟨u,t,e,f,g,r⟩ := lower _ w
  change (v u).1 < 2 at f
  change 2 ≤ (v t).1 at g
  have bu := h.bounds u
  have bt := h.bounds t
  have z : ((v t).1-2)*((v u).2-y) + ((v t).2-y) ≤ 0 := by
    unfold det at r
    rw [show (v u).1 = 1 by omega] at r
    dsimp at r
    linarith only [r]
  have ge : 3 ≤ (v t).1 := by
    by_contra! m
    rw [show (v t).1 = 2 by omega] at z
    norm_num at z
    rcases h.first aa (t:=t) (by omega) with rfl|rfl <;> omega
  rcases h.first aa (t:=u) (by omega) with hu|hu
  · subst u; exact ⟨by omega,t,e,ge,z⟩
  · subst u
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v j).2-y by omega)]

lemma Board.corner (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (cheap : fee v (2,2) < 2) :
    (v i).1 = 1 ∧ (v i).2 = 3 ∧ (v k).1 = 3 ∧ (v k).2 = 1 ∧ Adj i k := by
  have z : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  obtain ⟨hx,t,e,f,r⟩ := h.row a (by decide) (.inl (by omega)) cheap
  have bt := h.bounds t
  have hn := h.size
  have p : (v t).2 = 1 ∧ (v t).1 = 3 ∧ (v i).2 = 3 := by
    have q := mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with he|he
  · subst t; exact ⟨hx,p.2.2,p.2.1,p.1,e⟩
  · have big : (n:ℤ)-8 ≤ (v l).1 := b.2.2.2
    subst t; omega

lemma Board.linked (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) : 1 ≤ fee v (2,2) := by
  by_contra! g
  obtain ⟨hx,hy,fx,fy,e⟩ := h.corner a b ne (by omega)
  have nv : (2,2) ∉ vertices v := by
    intro f
    obtain ⟨t,_,ht⟩ := mem_image.mp f
    have p : (v t).1 = 2 := congrArg Prod.fst ht
    have q : (v t).2 = 2 := congrArg Prod.snd ht
    have := a.2.2.2
    have hn := h.size
    rcases h.first a p.le with rfl|rfl <;> omega
  have z : ray (v i) (v k) (2,2) = 0 := by norm_num [ray,det,hx,hy,fx,fy,s]
  have rh (t : ZMod n) (p : t ≠ i) (q : t+1 ≠ i) : ray (v t) (v (t+1)) (2,2) = 0 := by
    have u (m : ZMod n) (e : m ≠ i) : ¬(v m).1 < 2 := by
      have := h.bounds m
      intro f
      exact e (h.xi (by dsimp; omega))
    simp [ray,jump,u t p,u _ q]
  have r (t : ZMod n) : |ray (v t) (v (t+1)) (2,2)| ≤ 1 := by
    unfold ray s jump
    split_ifs <;> norm_num
  have ub : |winding v (2,2)| ≤ 1 := by
    unfold winding
    rcases e with e|e
    · rw [sum_eq_single (i-1)]
      · exact r _
      · intro m _ hm
        by_cases f : m = i
        · subst m; rw [e,z]
        exact rh m f (fun d => hm (eq_sub_iff_add_eq.mpr d))
      · simp
    · rw [sum_eq_single i]
      · exact r _
      · intro m _ hm
        by_cases f : m+1 = i
        · have hm' : m = k := add_right_cancel (f.trans e.symm)
          subst m; rw [e,ray_rev,z,neg_zero]
        exact rh m hm f
      · simp
  rw [fee,if_neg nv] at g
  omega

lemma Board.zero (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (z : bill v ≤ 0) : i = k ∧ ((v i).1 = 2 ∨ (v k).2 = 2) := by
  have h₀ : 0 ≤ bot v := by unfold bot; split <;> omega
  have e : bot v + fee v (2,2) ≤ 0 := by
    unfold bill at z
    linarith only [z,h.nonneg (2,3),h.nonneg (3,2),h.nonneg (3,3)]
  have hi : i = k := by
    by_contra f
    have := h.linked a b f
    omega
  refine ⟨hi,?_⟩
  by_contra! f
  subst k
  have bi := h.bounds i
  have bj := h.bounds j
  have bl := h.bounds l
  have a' := a.2.1
  have b' : (v i).2 + (v l).2 = 3 := b.2.1
  have hv : (1,1) ∈ vertices v := mem_image.mpr ⟨i,mem_univ _,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
  rw [bot,if_pos hv] at e
  have := h.nonneg (2,2)
  omega

def Loose (v : ZMod n → Pt) (i : ZMod n) := ∃ t, Adj i t ∧
    3 ≤ (v t).1 ∧ (v t).1 ≤ (n:ℤ)-2 ∧ 3 ≤ (v t).2 ∧ (v t).2 ≤ (n:ℤ)-2

omit [NeZero n] in
lemma Loose.transpose (e : Loose v i) : Loose (tr v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,c,d,a,b⟩

omit [NeZero n] in
lemma Loose.flipX (e : Loose v i) : Loose (mir v) i := by
  obtain ⟨t,g,a,b,c,d⟩ := e
  exact ⟨t,g,by simp [mir,mirrorPt,reflect];omega,by simp [mir,mirrorPt,reflect];omega,c,d⟩

lemma Board.open_end (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (g : Loose v i) : i ≠ k ∧ ¬ Adj i k ∧ ¬ Adj i l := by
  obtain ⟨t,ht,xt,_,yt,_⟩ := g
  obtain ⟨ak,s,_,r⟩ := b
  change (v k).2 + (v l).2 = 3 at s
  change (n:ℤ)-8 ≤ (v l).1 at r
  have u := h.bounds k
  have w := h.bounds l
  have q := h.bounds i
  have hn := h.size
  obtain ⟨aj,p,z,y⟩ := a
  have jt : j ≠ t := by intro e; subst t; omega
  have jn : 1 ≤ (v j).1 := (h.bounds j).1
  have x : ¬ Adj i l := by
    intro e
    rcases aj.two ht e jt with f|f <;> subst l <;> omega
  refine ⟨fun f => x (f.symm ▸ ak),?_,x⟩
  intro e
  rcases aj.two ht e jt with f|f <;> subst k <;> omega

-- A link into the interior costs two more units beyond the loss at
-- (2,2). If (2,3) is a vertex, inspect the next column at (3,3).
lemma Board.more (h : Board v) (a : Along v i j) (b : Along (tr v) k l)
    (ne : i ≠ k) (nk : ¬ Adj i k) (nl : ¬ Adj i l) :
    2 ≤ fee v (2,3) ∨ ((v i).1 = 2 ∧ 2 ≤ fee v (3,3)) := by
  have zi : 3 ≤ (v i).2 := h.transpose.inner b a ne.symm
  have hn := h.size
  have hi := h.bounds i
  have hj := h.bounds j
  have f := a.2.1
  have far := a.2.2.2
  have tall (t : ZMod n) (at' : Adj i t) : 3 ≤ (v t).2 := by
    by_contra! g
    rcases h.transpose.first b (t:=t) (show (v t).2 ≤ 2 by omega) with rfl|rfl
    · exact nk at'
    · exact nl at'
  by_cases p : 2 ≤ fee v (2,3)
  · exact Or.inl p
  right
  have q : ¬ (3 < (v i).2 ∨ (v i).1 = 1) := by
    intro g
    obtain ⟨hx,t,e,ht,r⟩ := h.row a (by decide) g (lt_of_not_ge p)
    have yt := tall t e
    have sn : (v i).2 ≠ (v t).2 := by
      intro eq
      have he := h.yi eq
      subst t
      omega
    have sumgt : 6 < (v i).2 + (v t).2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ (v t).1-3 by omega) (show 0 ≤ (v i).2-3 by omega)]
  have ix : (v i).1 = 2 := by omega
  have iy : (v i).2 = 3 := by omega
  have jx : (v j).1 = 1 := by omega
  refine ⟨ix,?_⟩
  by_contra! g
  have nv (t : ZMod n) : v t ≠ (3,3) := by
    intro e
    have te := h.yi ((show (v t).2 = 3 from congrArg Prod.snd e).trans iy.symm)
    subst t
    rw [e] at ix
    norm_num at ix
  obtain ⟨u,t,e,hu,ht,r⟩ := lower _ (live _ g nv)
  change (v u).1 < 3 at hu
  change 3 ≤ (v t).1 at ht
  have bt := h.bounds t
  unfold det at r
  dsimp at r
  rcases h.first a (t:=u) (by omega) with d|d
  · subst u
    have yt := tall t e
    rw [ix,iy] at r
    have eq := h.yi (show (v t).2 = (v i).2 by omega)
    subst t
    omega
  · subst u
    rw [jx] at r
    by_cases z : (v t).1 = 3
    · have yt : (v t).2 ≤ 2 := by
        rw [z] at r
        have neq : (v t).2 ≠ 3 := by
          intro y
          have eq := h.yi (y.trans iy.symm)
          subst t
          omega
        omega
      exact h.noFar a jx z yt e
    · nlinarith [mul_nonneg (show 0 ≤ (v t).1-4 by omega) (show 0 ≤ (v j).2-3 by omega)]

-- A loose end would exhaust the budget of four. At each other corner
-- the two long edges would have to meet at a single noncorner vertex.
lemma Board.closed (h : Board v) (a : Along v i j) : ¬ Loose v i := by
  intro loose
  obtain ⟨k,l,b⟩ := h.transpose.along
  obtain ⟨m,p,c⟩ := h.flipX.along
  obtain ⟨u,t,d⟩ := h.flipY.transpose.along
  obtain ⟨ne,nk,nl⟩ := h.open_end a b loose
  have f : 2 ≤ fee v (2,2) := le_of_not_gt (fun g => nk (h.corner a b ne g).2.2.2.2)
  have g := h.more a b ne nk nl
  have e₁ := h.nonneg (2,3)
  have e₂ := h.nonneg (3,2)
  have e₃ := h.nonneg (3,3)
  have bn : 0 ≤ bot v := by unfold bot; split <;> omega
  have bl : 4 ≤ bill v := by unfold bill; omega
  have upb := h.low
  have b₁ := h.flipX.bill_nn
  have b₂ := h.flipY.bill_nn
  have b₃ := h.flipX.flipY.bill_nn
  have z₁ := h.flipY.zero a.back d (by omega)
  have z₂ := h.flipX.zero c b.back (by omega)
  have z₃ := h.flipX.flipY.zero c.back d.back (by omega)
  have nJ : ¬ Adj k j := by
    intro kj
    have jk := kj.sym
    have ji := a.1.sym
    have jt : Adj j t := z₁.1.symm ▸ d.1
    have ik := h.inner a b ne
    have hn := h.size
    have a₁ := a.2.1
    have a₂ := (h.bounds j).1
    have k₁ : (v k).1 ≤ 9 := b.2.2.1
    have t₁ : (n:ℤ)-8 ≤ (v t).1 := d.2.2.2
    have it : i ≠ t := by intro e; subst t; omega
    rcases ji.two jt jk it with r|r
    · exact ne r.symm
    · subst t; omega
  have g' := h.transpose.more b a ne.symm (fun r => nk r.sym) nJ
  have q (x y : ℤ) : fee (tr v) (x,y) = fee v (y,x) := tr_fee h.sep (y,x)
  rw [q,q] at g'
  change 2 ≤ fee v (3,2) ∨ (v k).2 = 2 ∧ 2 ≤ fee v (3,3) at g'
  have cap : bill v ≤ 4 := by omega
  unfold bill at cap
  have x₂ : (v i).1 = 2 := by omega
  have y₂ : (v k).2 = 2 := by omega
  have eq₁ : (v i).1 + (v j).1 = 3 := a.2.1
  have eq₂ : (v k).2 + (v l).2 = 3 := b.2.1
  have eq₃ := c.2.1
  have eq₄ := d.2.1
  have w₁ := z₁.2
  have w₂ := z₂.2
  have w₃ := z₃.2
  simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap]
    at w₁ w₂ w₃ eq₃ eq₄
  omega

omit [NeZero n] in
lemma Loose.flipY (e : Loose v i) : Loose (rev v) i :=
  e.transpose.flipX.transpose

lemma Board.stuck (h : Board v) (e : Loose v i) : 3 ≤ (v i).1 := by
  obtain ⟨j,k,a⟩ := h.along
  by_contra! g
  rcases h.first a (t:=i) (by omega) with rfl|rfl
  · exact h.closed a e
  · exact h.flipY.closed a.back e.flipY

-- The cycle would be confined to the eight outer coordinate levels.
lemma Board.absurd (h : Board v) : False := by
  let inner (i : ZMod n) := 3 ≤ (v i).1 ∧ (v i).1 ≤ (n:ℤ)-2 ∧
      3 ≤ (v i).2 ∧ (v i).2 ≤ (n:ℤ)-2
  have step (i : ZMod n) (hi : inner (i+1)) : inner i := by
    have e : Loose v i := ⟨i+1,.inl rfl,hi⟩
    have a := h.flipX.stuck e.flipX
    have b := h.flipY.transpose.stuck e.flipY.transpose
    simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at a b
    exact ⟨h.stuck e,by omega,h.transpose.stuck e.transpose,by omega⟩
  obtain ⟨a,b,f⟩ := h.along
  have out (i : ZMod n) : ¬ inner i := by
    have r (k : ℕ) : ¬ inner (a+k) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,add_zero]
        intro hh
        have := hh.1
        have := h.bounds b
        have := f.2.1
        omega
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact fun g => ih (step _ g)
    simpa only [ZMod.natCast_zmod_val,show a+(i-a) = i by abel] using r (i-a).val
  obtain ⟨c,d,g⟩ := h.flipX.along
  obtain ⟨s,t,p⟩ := h.transpose.along
  obtain ⟨u,w,q⟩ := h.flipY.transpose.along
  have sub : (univ : Finset (ZMod n)) ⊆ {a,b,c,d,s,t,u,w} := by
    intro i _
    have o := out i
    unfold inner at o
    simp only [mem_insert,mem_singleton]
    by_cases hx : (v i).1 ≤ 2
    · rcases h.first f hx with z|z <;> tauto
    by_cases rx : (mir v i).1 ≤ 2
    · rcases h.flipX.first g rx with z|z <;> tauto
    by_cases hy : (tr v i).1 ≤ 2
    · rcases h.transpose.first p hy with z|z <;> tauto
    have ry : (tr (rev v) i).1 ≤ 2 := by
      simp only [tr,rev,mir,up,mirrorPt,reflect,Function.comp_apply,Prod.fst_swap] at rx hy ⊢
      omega
    rcases h.flipY.transpose.first q ry with z|z <;> tauto
  have le := card_le_card sub
  rw [card_univ,ZMod.card] at le
  have hn := h.size
  have cap : ({a,b,c,d,s,t,u,w} : Finset (ZMod n)).card ≤ 8 := by
    calc
      _ ≤ ({b,c,d,s,t,u,w} : Finset (ZMod n)).card + 1 := card_insert_le _ _
      _ ≤ 8 := by
        have e₁ := card_insert_le b ({c,d,s,t,u,w} : Finset (ZMod n))
        have e₂ := card_insert_le c ({d,s,t,u,w} : Finset (ZMod n))
        have e₃ := card_insert_le d ({s,t,u,w} : Finset (ZMod n))
        have e₄ := card_insert_le s ({t,u,w} : Finset (ZMod n))
        have e₅ := card_insert_le t ({u,w} : Finset (ZMod n))
        have e₆ := card_insert_le u ({w} : Finset (ZMod n))
        rw [card_singleton] at e₆
        omega
  omega

def tips (n : ℕ) := ({1,(n:ℤ)} : Finset ℤ)

def bonus (v : ZMod n → Pt) (p : Pt) : ℤ := if p ∈ vertices v then 2 else 0

-- Count horizontal and vertical extremes separately. An occupied
-- corner is counted in both sets.
lemma tip_bound (hn : 22 < n)
    (bounds : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n)
    (xi : Function.Injective (fun i => (v i).1)) (yi : Function.Injective (fun i => (v i).2)) :
    2*((outer v).card:ℤ) + (∑ p ∈ tips n ×ˢ tips n, bonus v p) ≤ 8 := by
  let X := (vertices v).filter fun p => p.1 ∈ tips n
  let Y := (vertices v).filter fun p => p.2 ∈ tips n
  have sx : Set.InjOn Prod.fst (X : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (xi he)
  have sy : Set.InjOn Prod.snd (Y : Set Pt) := by
    intro a ha b hb he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact congrArg v (yi he)
  have xsub : X.image Prod.fst ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ysub : Y.image Prod.snd ⊆ tips n := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hp).2
  have ts : (tips n).card = 2 := by
    have hn' : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
    rw [tips,card_insert_of_notMem hn',card_singleton]
  have cx := card_le_card xsub
  have cy := card_le_card ysub
  rw [card_image_of_injOn sx,ts] at cx
  rw [card_image_of_injOn sy,ts] at cy
  have sub : outer v ⊆ X ∪ Y := by
    intro p hp
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hp
    obtain ⟨i,_,he⟩ := mem_image.mp hv
    have bg := bounds i
    rw [he] at bg
    simp only [inside,grid,mem_Icc,mem_product,mem_Ioo] at bg ho
    simp only [X,Y,mem_union,mem_filter,hv,true_and,tips,mem_insert,mem_singleton]
    omega
  have e : (tips n ×ˢ tips n).filter (fun p => p ∈ vertices v) = X ∩ Y := by
    ext p; simp [X,Y]; tauto
  have c := card_union_add_card_inter X Y
  have d := card_le_card sub
  unfold bonus
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]
  omega

def nearSet (n : ℕ) := ({2,3,reflect n 2,reflect n 3} : Finset ℤ)

omit [NeZero n] in
lemma sum_near (hn : 22 < n) (f : ℤ → ℤ) :
    ∑ u ∈ nearSet n, f u = f 2 + (f 3 + (f (reflect n 2) + f (reflect n 3))) := by
  have a : (2 : ℤ) ∉ ({3,reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have b : (3 : ℤ) ∉ ({reflect n 2,reflect n 3} : Finset ℤ) := by simp [reflect];omega
  have c : reflect n 2 ∉ ({reflect n 3} : Finset ℤ) := by simp [reflect]
  rw [nearSet,sum_insert a,sum_insert b,sum_insert c,sum_singleton]

lemma sum_bills (hn : 22 < n) (h : Separate v) :
    bill v + bill (rev v) + bill (mir v) + bill (rev (mir v)) =
      (∑ p ∈ tips n ×ˢ tips n, bonus v p) +
      ∑ p ∈ nearSet n ×ˢ nearSet n, fee v p := by
  have n1 : (1:ℤ) ∉ ({(n:ℤ)} : Finset ℤ) := by simp; omega
  have R (v : ZMod n → Pt) (a b : ℤ) :
      fee (rev v) (a,b) = fee v (a,reflect n b) := by
    have e := rev_fee (v:=v) (a,reflect n b)
    rw [show up n (a,reflect n b) = (a,b) by simp [up,reflect]] at e
    exact e
  have M (a b : ℤ) : fee (mir v) (a,b) = fee v (reflect n a,b) := by
    have e := mir_fee h (reflect n a,b)
    rw [show mirrorPt n (reflect n a,b) = (a,b) by simp [mirrorPt,reflect]] at e
    exact e
  have r (v : ZMod n → Pt) (a : ℤ) :
      bonus (rev v) (a,1) = bonus v (a,n) := by
    have e := rev_mem (v:=v) (a,n)
    rw [show up n (a,n) = (a,1) by simp [up,reflect]] at e
    simp only [bonus,e]
  have m (b : ℤ) : bonus (mir v) (1,b) = bonus v (n,b) := by
    have e : (1,b) ∈ vertices (mir v) ↔ ((n:ℤ),b) ∈ vertices v := by
      have g := (tr_mem (v:=rev (tr v)) (b,1)).trans
        ((show (b,1) ∈ vertices (rev (tr v)) ↔ (b,(n:ℤ)) ∈ vertices (tr v) by
          simpa [up,reflect] using rev_mem (v:=tr v) (b,(n:ℤ))).trans (tr_mem (v:=v) ((n:ℤ),b)))
      exact g
    simp only [bonus,e]
  have bot_eq (w : ZMod n → Pt) : bot w = bonus w (1,1) := rfl
  rw [sum_product,sum_product]
  simp only [bill,bot_eq,r,m,R,M,tips,sum_insert n1,sum_singleton,sum_near hn]
  abel

lemma fee_total (v : ZMod n → Pt) : ∑ p ∈ inside n, fee v p = loss v := by
  rw [← sum_subset (show free v ⊆ inside n from sdiff_subset) (f:=fee v) (by
    intro p hp he
    have hv : p ∈ vertices v := by
      by_contra nv
      exact he (mem_sdiff.mpr ⟨hp,nv⟩)
    simp [fee,hv])]
  exact sum_congr rfl fun p hp => if_neg (mem_sdiff.mp hp).2

lemma corner_loss (hn : 22 < n) (h : Valid n x y) :
    2*((outer (polygon n x y)).card:ℤ)-3 ≤ loss (polygon n x y) := by
  let v := polygon n x y
  have b : ∀ i, (v i).1 ∈ grid n ∧ (v i).2 ∈ grid n := polygon_mem h
  have hx : Function.Injective (fun i => (v i).1) := (polygon_simple hn h).unique
  have hy : Function.Injective (fun i => (v i).2) := by
    intro i j e
    have he : y i.val = y j.val := Nat.cast_injective (R := ℤ) e
    exact of_not_not fun ne => index_ne ne (h.2.1.injOn (ZMod.val_lt i) (ZMod.val_lt j) he)
  have hs : Separate v := fun i => ⟨fun e => next_ne hn i (hx e.symm),fun e => next_ne hn i (hy e.symm)⟩
  have nn (p : Pt) : 0 ≤ fee v p := by
    unfold fee
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (winding_bound (polygon_simple hn h) (polygon_turns hn h) b p)
  have sub (S : Finset Pt) (he : S ⊆ inside n) : ∑ p ∈ S, fee v p ≤ loss v :=
    (sum_le_sum_of_subset_of_nonneg he fun p _ _ => nn p).trans_eq (fee_total v)
  by_contra! bad
  change loss v < 2*((outer v).card:ℤ)-3 at bad
  have z := tip_bound hn b hx hy
  have nb : 0 ≤ ∑ p ∈ tips n ×ˢ tips n, bonus v p := by
    apply sum_nonneg
    intro p _
    unfold bonus
    split <;> omega
  apply Board.absurd (v:=v)
  refine ⟨hn,?_,hx,hy,nn,?_,?_⟩
  · intro i
    simpa only [grid,mem_Icc,and_assoc] using b i
  · intro S he
    have := sub S he
    omega
  · rw [sum_bills hn hs]
    have nears : nearSet n ⊆ Ioo (1:ℤ) n := by
      intro a ha
      simp only [nearSet,mem_insert,mem_singleton,reflect] at ha
      rw [mem_Ioo]
      omega
    have u := sub (nearSet n ×ˢ nearSet n) (product_subset_product nears nears)
    apply le_trans (add_le_add le_rfl u)
    omega

end

end LatinPolygon

open LatinPolygon

theorem OeisA288249.upper : ∀ n : ℕ, 22 < n → ∀ x y, Valid n x y →
    (area2 n x y : ℤ) ≤ 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1) := by
  intro n hn x y hv
  let : NeZero n := ⟨by omega⟩
  have bound := area_loss hn hv
  have deficit := corner_loss hn hv
  omega

/- inlined OeisA288249.Certificate -/
/-! A certificate interface shared by individual polygons and families. -/

namespace OeisA288249
open OMA.S_oeis_a288249

def goal (n : ℕ) : ℤ := 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1)

/-- Attainment by one polygon in the original orientation convention. -/
def Attains (n : ℕ) : Prop := ∃ x y, Valid n x y ∧ (area2 n x y : ℤ) = goal n

abbrev Point := ℕ × ℕ
abbrev Edge := Point × Point

def turn (e : Edge) (p : Point) : ℤ :=
  cr ((e.2.1 : ℤ) - e.1.1) ((e.2.2 : ℤ) - e.1.2)
    ((p.1 : ℤ) - e.1.1) ((p.2 : ℤ) - e.1.2)

def cross (e f : Edge) : ℤ :=
  cr ((e.2.1 : ℤ) - e.1.1) ((e.2.2 : ℤ) - e.1.2)
    ((f.2.1 : ℤ) - f.1.1) ((f.2.2 : ℤ) - f.1.2)

def weight (e : Edge) : ℤ :=
  (e.1.1 : ℤ) * e.2.2 - (e.2.1 : ℤ) * e.1.2

def inside (n : ℕ) (p : Point) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

def proper (e f : Edge) : Prop :=
  e.1.1 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧ cross e f ≠ 0 ∧
    (e.2 = f.1 ∨ f.2 = e.1 ∨ 0 < turn e f.1 * turn e f.2 ∨ 0 < turn f e.1 * turn f e.2)

lemma proper.flip {e f : Edge} (h : proper e f) : proper f e := by
  have flip : cross f e = -cross e f := by unfold cross cr; ring
  exact ⟨h.1.symm, h.2.1.symm, by rw [flip]; exact neg_ne_zero.mpr h.2.2.1,
    by rcases h.2.2.2 with a | a | a | a <;> tauto⟩

lemma bij_of_distinct {n : ℕ} {f : ℕ → ℕ}
    (hr : ∀ i < n, 1 ≤ f i ∧ f i ≤ n)
    (hd : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j) :
    Set.BijOn f (Set.Iio n) (Set.Icc 1 n) := by
  have hi : Set.InjOn f ↑(Finset.range n) := by
    intro i hi j hj he
    exact by_contra fun h => hd i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h he
  have sub : (Finset.range n).image f ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (hr i (Finset.mem_range.mp hi'))
  have eq : (Finset.range n).image f = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injOn hi, Finset.card_range, Nat.card_Icc]
    omega
  have bij := (Finset.image_eq_iff_bijOn_of_card
    (by rw [Finset.card_range, Nat.card_Icc]; omega :
      (Finset.range n).card ≤ (Finset.Icc 1 n).card)).mp eq
  simpa using bij

def edge (n : ℕ) (p : ℕ → Point) (i : ℕ) : Edge := (p i, p ((i+1)%n))

theorem of_edges {n : ℕ} {p : ℕ → Point}
    (hr : ∀ i < n, inside n (p i))
    (hp : ∀ i < n, ∀ j < n, i < j → proper (edge n p i) (edge n p j))
    (hs : (∑ i ∈ Finset.range n, weight (edge n p i)) = goal n)
    (hn : 22 < n) : Attains n := by
  have both : ∀ i < n, ∀ j < n, i ≠ j → proper (edge n p i) (edge n p j) := by
    intro i hi j hj h
    rcases lt_or_gt_of_ne h with e | e
    · exact hp i hi j hj e
    · exact (hp j hj i hi e).flip
  have different : ∀ i < n, ∀ j < n, i ≠ j → p i ≠ p j :=
    fun i hi j hj e h => (both i hi j hj e).1 (congrArg Prod.fst h)
  refine ⟨fun i => (p i).1, fun i => (p i).2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact bij_of_distinct (fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩)
      (fun i hi j hj ne => (both i hi j hj ne).1)
  · exact bij_of_distinct (fun i hi => (hr i hi).2.2)
      (fun i hi j hj ne => (both i hi j hj ne).2.1)
  · exact fun i hi j hj h => (both i hi j hj h).2.2.1
  · intro i hi j hj ne nij nji bad
    have pos : 0 < n := by omega
    rcases (both i hi j hj ne).2.2.2 with e | e | e | e
    · exact different _ (Nat.mod_lt _ pos) _ hj nij e
    · exact different _ (Nat.mod_lt _ pos) _ hi nji e
    · exact not_lt.mpr bad.1 e
    · exact not_lt.mpr bad.2 e
  · change (((∑ i ∈ Finset.range n, weight (edge n p i))).natAbs : ℤ) = _
    rw [hs, Int.natCast_natAbs, abs_of_nonneg]
    have h : (22 : ℤ) < n := by exact_mod_cast hn
    unfold goal
    nlinarith [sq_nonneg ((n : ℤ) - 5)]

end OeisA288249

/- inlined OeisA288249.Separation -/
/-!
Two exact criteria for separating nonparallel segments. All points in the
parametric construction have integer coordinates. The equations for the
intersection of the two supporting lines are used without division.
-/
namespace OeisA288249.Family

abbrev P := ℤ × ℤ
abbrev E := P × P

def orient (a b c : P) := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
def det (e f : E) :=
  (e.2.1-e.1.1)*(f.2.2-f.1.2) - (e.2.2-e.1.2)*(f.2.1-f.1.1)

def level (a : P) := a.2 - a.1

def sameSide (e f : E) := orient e.1 e.2 f.1 * orient e.1 e.2 f.2

def Apart (e f : E) : Prop :=
  e.2 = f.1 ∨ f.2 = e.1 ∨ 0 < sameSide e f ∨ 0 < sameSide f e

def Good (e f : E) : Prop :=
  e.1.1 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧ det e f ≠ 0 ∧ Apart e f

lemma det_swap (e f : E) : det f e = -det e f := by unfold det; ring

lemma Apart.swap {e f : E} (h : Apart e f) : Apart f e := by
  unfold Apart at *
  tauto

lemma Good.swap {e f : E} (h : Good e f) : Good f e :=
  ⟨h.1.symm, h.2.1.symm, by rw [det_swap]; exact neg_ne_zero.mpr h.2.2.1, h.2.2.2.swap⟩

lemma det_sub (e f : E) : orient e.1 e.2 f.2 = orient e.1 e.2 f.1 + det e f := by
  unfold orient det
  ring

lemma coord_x (e f : E) :
    (det e f - orient f.1 f.2 e.1) * e.1.1 + orient f.1 f.2 e.1 * e.2.1 =
    (det e f + orient e.1 e.2 f.1) * f.1.1 - orient e.1 e.2 f.1 * f.2.1 := by
  unfold det orient
  ring

lemma coord_y (e f : E) :
    (det e f - orient f.1 f.2 e.1) * e.1.2 + orient f.1 f.2 e.1 * e.2.2 =
    (det e f + orient e.1 e.2 f.1) * f.1.2 - orient e.1 e.2 f.1 * f.2.2 := by
  unfold det orient
  ring

lemma endpoint {e f : E} (hd : det e f ≠ 0)
    (hs : e.1.1 ≠ f.1.1) (ht : e.2.1 ≠ f.2.1)
    (he : sameSide e f = 0) (hf : sameSide f e = 0) : Apart e f := by
  have x := coord_x e f
  have y := coord_y e f
  rw [sameSide, det_sub, mul_eq_zero] at he
  rw [sameSide, det_sub, det_swap, mul_eq_zero] at hf
  rcases he with v | v <;> rcases hf with u | u
  · rw [u, v] at x
    exact (hs (mul_left_cancel₀ hd (by simpa using x))).elim
  · have u' : orient f.1 f.2 e.1 = det e f := by omega
    rw [u', v] at x y
    exact Or.inl (Prod.ext (mul_left_cancel₀ hd (by simpa using x))
      (mul_left_cancel₀ hd (by simpa using y)))
  · have v' : orient e.1 e.2 f.1 = -det e f := by omega
    rw [u, v'] at x y
    exact Or.inr (Or.inl (Prod.ext (mul_left_cancel₀ hd (by simpa using x.symm))
      (mul_left_cancel₀ hd (by simpa using y.symm))))
  · have u' : orient f.1 f.2 e.1 = det e f := by omega
    have v' : orient e.1 e.2 f.1 = -det e f := by omega
    rw [u', v'] at x
    exact (ht (mul_left_cancel₀ hd (by simpa using x))).elim

theorem weakSides {e f : E} (hd : det e f ≠ 0)
    (hs : e.1.1 ≠ f.1.1) (ht : e.2.1 ≠ f.2.1)
    (he : 0 ≤ sameSide e f) (hf : 0 ≤ sameSide f e) : Apart e f := by
  rcases he.eq_or_lt with h | h
  · rcases hf.eq_or_lt with g | g
    · exact endpoint hd hs ht h.symm g.symm
    · exact Or.inr (Or.inr (Or.inr g))
  · exact Or.inr (Or.inr (Or.inl h))

def Below (e f : E) : Prop :=
  level e.1 ≠ level e.2 ∧ level f.1 ≠ level f.2 ∧
  level e.1 ≤ level f.1 ∧ level e.1 ≤ level f.2 ∧
  level e.2 ≤ level f.1 ∧ level e.2 ≤ level f.2

lemma weights {t d : ℤ} (hd : 0 < d) (h : t * (t-d) ≤ 0) : 0 ≤ t ∧ t ≤ d := by
  constructor
  · by_contra! v
    exact (not_lt.mpr h) (mul_pos_of_neg_of_neg v (by omega))
  · by_contra! v
    exact (not_lt.mpr h) (mul_pos (by omega) (by omega))

lemma zero_weights {a b u v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ne : a ≠ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u*a + v*b = 0) : u = 0 ∨ v = 0 := by
  have hp := mul_nonneg hu ha
  have hq := mul_nonneg hv hb
  have z := mul_eq_zero.mp (show u*a = 0 by omega)
  have w := mul_eq_zero.mp (show v*b = 0 by omega)
  rcases z with z | z <;> rcases w with w | w <;> omega

lemma meetLevel {a b c d D u v : ℤ} (h : 0 < D) (ne : a ≠ b) (nf : c ≠ d)
    (ac : a ≤ c) (ad : a ≤ d) (bc : b ≤ c) (bd : b ≤ d)
    (hu : u*(u-D) ≤ 0) (hv : v*(v-D) ≤ 0)
    (he : (D-u)*a + u*b = (D-v)*c + v*d) :
    u*(u-D) = 0 ∧ v*(v-D) = 0 := by
  obtain ⟨hu₁, hu₂⟩ := weights h hu
  obtain ⟨hv₁, hv₂⟩ := weights h hv
  let t := max a b
  have x : 0 ≤ t-a := sub_nonneg.mpr (le_max_left _ _)
  have y : 0 ≤ t-b := sub_nonneg.mpr (le_max_right _ _)
  have z : 0 ≤ c-t := sub_nonneg.mpr (max_le ac bc)
  have w : 0 ≤ d-t := sub_nonneg.mpr (max_le ad bd)
  have first := add_nonneg (mul_nonneg (sub_nonneg.mpr hu₂) x) (mul_nonneg hu₁ y)
  have last := add_nonneg (mul_nonneg (sub_nonneg.mpr hv₂) z) (mul_nonneg hv₁ w)
  have sum : (D-u)*(t-a) + u*(t-b) + ((D-v)*(c-t) + v*(d-t)) = 0 := by
    linarith only [he]
  have um := zero_weights x y (by omega) (sub_nonneg.mpr hu₂) hu₁
    (show (D-u)*(t-a) + u*(t-b) = 0 by omega)
  have vm := zero_weights z w (by omega) (sub_nonneg.mpr hv₂) hv₁
    (show (D-v)*(c-t) + v*(d-t) = 0 by omega)
  rw [mul_eq_zero, mul_eq_zero]
  omega

lemma ordered_pos {e f : E} (hd : 0 < det e f)
    (hs : e.1.1 ≠ f.1.1) (ht : e.2.1 ≠ f.2.1)
    (hb : Below e f ∨ Below f e) : Apart e f := by
  by_cases g : 0 < sameSide e f
  · exact Or.inr (Or.inr (Or.inl g))
  by_cases h : 0 < sameSide f e
  · exact Or.inr (Or.inr (Or.inr h))
  let u := orient f.1 f.2 e.1
  let v := -orient e.1 e.2 f.1
  let D := det e f
  have hx : sameSide e f = v*(v-D) := by
    rw [sameSide, det_sub]
    unfold v D
    ring
  have hy : sameSide f e = u*(u-D) := by
    rw [sameSide, det_sub, det_swap]
    unfold u D
    ring
  have he : (D-u)*level e.1 + u*level e.2 = (D-v)*level f.1 + v*level f.2 := by
    unfold D u v level
    linarith only [coord_y e f, coord_x e f]
  have hv : v*(v-D) ≤ 0 := hx ▸ (le_of_not_gt g)
  have hu : u*(u-D) ≤ 0 := hy ▸ (le_of_not_gt h)
  have r : u*(u-D) = 0 ∧ v*(v-D) = 0 := by
    rcases hb with ⟨a,b,c,d,p,q⟩ | ⟨a,b,c,d,p,q⟩
    · exact meetLevel hd a b c d p q hu hv he
    · exact (meetLevel hd a b c d p q hv hu he.symm).symm
  exact endpoint hd.ne' hs ht (hx.trans r.2) (hy.trans r.1)

theorem ordered {e f : E} (hd : det e f ≠ 0)
    (hs : e.1.1 ≠ f.1.1) (ht : e.2.1 ≠ f.2.1)
    (hb : Below e f ∨ Below f e) : Apart e f := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact (ordered_pos (by rw [det_swap]; omega : 0 < det f e) hs.symm ht.symm hb.symm).swap
  · exact ordered_pos h hs ht hb

end OeisA288249.Family

/- inlined OeisA288249.Quadratic -/
/-!
The two independent indices vary over intervals with affine upper bounds.
At fixed k the expressions below are affine in the indices. At a corner
they are quadratic in k, with easily checked forward differences.
-/
namespace OeisA288249.Family

structure Bound where
  d : ℤ
  g : ℤ

def Bound.last (m : Bound) (k : ℤ) := m.d + m.g * k

structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ

namespace Q

def eval (q : Q) (k i j : ℤ) :=
  q.a + q.b*k + q.c*k*k + (q.u+q.v*k)*i + (q.w+q.z*k)*j

def neg (q : Q) : Q := ⟨-q.a,-q.b,-q.c,-q.u,-q.v,-q.w,-q.z⟩

lemma eval_neg (q : Q) (k i j : ℤ) : q.neg.eval k i j = -q.eval k i j := by
  unfold neg eval
  dsimp
  ring

def corner (q : Q) (t : ℤ) (m n : Bound) : Bool :=
  let s := q.c + q.v*m.g + q.z*n.g
  decide (t ≤ q.a + q.u*m.d + q.w*n.d) &&
  decide (0 ≤ s) &&
  decide (0 ≤ q.b + q.v*m.d + q.u*m.g + q.z*n.d + q.w*n.g + s)

lemma corner_sound {q : Q} {t : ℤ} {m n : Bound} (h : q.corner t m n = true)
    {k : ℤ} (hk : 0 ≤ k) : t ≤ q.eval k (m.last k) (n.last k) := by
  simp only [corner, Bool.and_eq_true, decide_eq_true_eq] at h
  have p : 0 ≤ k*(k-1) := by
    rcases hk.eq_or_lt with u | u
    · simp [← u]
    exact mul_nonneg hk (by omega)
  have a := mul_nonneg h.1.2 p
  have b := mul_nonneg h.2 hk
  unfold eval Bound.last
  linarith only [h.1.1,a,b]

def zero : Bound := ⟨0,0⟩

def fixed (q : Bound) := (q.d == 0) && (q.g == 0)

def test (q : Q) (t : ℤ) (m n : Bound) : Bool :=
  q.corner t zero zero &&
    (fixed m || q.corner t m zero) &&
    (fixed n || (q.corner t zero n && (fixed m || q.corner t m n)))

lemma fixed_eq {m : Bound} (h : fixed m = true) : m = zero := by
  cases m
  simpa [fixed, zero] using h

lemma interpolate {a b i r t : ℤ} (hi : 0 ≤ i) (hir : i ≤ r)
    (ha : t ≤ a+b*0) (hb : t ≤ a+b*r) : t ≤ a+b*i := by
  rcases le_total 0 b with h | h
  · have := mul_nonneg h hi
    simp only [mul_zero, add_zero] at ha
    omega
  · have := mul_le_mul_of_nonpos_left hir h
    omega

lemma sound {q : Q} {t k i j : ℤ} {m n : Bound} (h : q.test t m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    t ≤ q.eval k i j := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have b' : q.corner t m zero = true := b.elim (fun z => (fixed_eq z).symm ▸ a) id
  have c' : q.corner t zero n = true ∧ q.corner t m n = true := by
    rcases c with z | ⟨u,w⟩
    · rw [fixed_eq z]
      exact ⟨a,b'⟩
    exact ⟨u,w.elim (fun z => (fixed_eq z).symm ▸ u) id⟩
  have col (l : Bound) (u : q.corner t l zero = true) (v : q.corner t l n = true) :
      t ≤ q.eval k (l.last k) j := by
    have h₀ := corner_sound u hk
    rw [show zero.last k = 0 by simp [zero, Bound.last]] at h₀
    exact interpolate hj hn h₀ (corner_sound v hk)
  have h₀ := col zero a c'.1
  have h₁ := col m b' c'.2
  rw [show zero.last k = 0 by simp [zero, Bound.last]] at h₀
  unfold eval at h₀ h₁ ⊢
  rw [add_right_comm _ ((q.u+q.v*k)*i)]
  rw [add_right_comm _ ((q.u+q.v*k)*0)] at h₀
  rw [add_right_comm _ ((q.u+q.v*k)*m.last k)] at h₁
  exact interpolate hi hm h₀ h₁

def nz (q : Q) (m n : Bound) : Bool := q.test 1 m n || q.neg.test 1 m n

lemma nz_sound {q : Q} {k i j : ℤ} {m n : Bound} (h : q.nz m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    q.eval k i j ≠ 0 := by
  simp only [nz, Bool.or_eq_true] at h
  rcases h with h | h
  · have := sound h hk hi hm hj hn
    omega
  · have w := sound h hk hi hm hj hn
    rw [eval_neg] at w
    omega

/-- A pair of tests with a common choice of sign. -/
def parallelSigns (p q : Q) (t : ℤ) (m n : Bound) : Bool :=
  (p.test t m n && q.test t m n) || (p.neg.test t m n && q.neg.test t m n)

lemma parallelSigns_sound {p q : Q} {k i j t : ℤ} {m n : Bound}
    (h : p.parallelSigns q t m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    (t ≤ p.eval k i j ∧ t ≤ q.eval k i j) ∨
    (t ≤ -p.eval k i j ∧ t ≤ -q.eval k i j) := by
  simp only [parallelSigns, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨sound a hk hi hm hj hn, sound b hk hi hm hj hn⟩
  · rw [← eval_neg, ← eval_neg]
    exact Or.inr ⟨sound a hk hi hm hj hn, sound b hk hi hm hj hn⟩

end Q
end OeisA288249.Family

/- inlined OeisA288249.Motion -/
/-! A moving point has one affine dependence on k and two diagonal
translations. The determinants have no mixed term in the two indices. -/
namespace OeisA288249.Family

structure L where
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  u : ℤ
  v : ℤ

namespace L

def eval (a : L) (k i j : ℤ) : P :=
  (a.x+a.dx*k+a.u*i+a.v*j, a.y+a.dy*k+a.u*i+a.v*j)

def sub (a b : L) : L :=
  ⟨a.x-b.x, a.y-b.y, a.dx-b.dx, a.dy-b.dy, a.u-b.u, a.v-b.v⟩

def wedge (a b : L) : Q :=
  ⟨a.x*b.y-a.y*b.x,
   a.dx*b.y+a.x*b.dy-a.dy*b.x-a.y*b.dx,
   a.dx*b.dy-a.dy*b.dx,
   a.u*(b.y-b.x)-b.u*(a.y-a.x),
   a.u*(b.dy-b.dx)-b.u*(a.dy-a.dx),
   a.v*(b.y-b.x)-b.v*(a.y-a.x),
   a.v*(b.dy-b.dx)-b.v*(a.dy-a.dx)⟩

lemma wedge_eval (a b : L) (k i j : ℤ) :
    (a.wedge b).eval k i j =
      (a.eval k i j).1 * (b.eval k i j).2 - (a.eval k i j).2 * (b.eval k i j).1 := by
  simp only [wedge, eval, Q.eval]
  ring

lemma sub_eval (a b : L) (k i j : ℤ) :
    (a.sub b).eval k i j =
      ((a.eval k i j).1 - (b.eval k i j).1, (a.eval k i j).2 - (b.eval k i j).2) := by
  simp only [sub, eval]
  apply Prod.ext <;> dsimp <;> ring

def rank (x dx u v : ℤ) : Q := ⟨x,dx,0,u,0,v,0⟩

def distinct (m n : Bound) (x dx u v : ℤ) : Bool :=
  (rank x dx u v).nz m n ||
    (x % 3 != 0 && dx % 3 == 0 && u % 3 == 0 && v % 3 == 0)

lemma distinct_sound {m n : Bound} {x dx u v k i j : ℤ} (h : distinct m n x dx u v = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    x+dx*k+u*i+v*j ≠ 0 := by
  simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with h | ⟨⟨⟨hx, hd⟩, hu⟩, hv⟩
  · simpa [rank, Q.eval] using Q.nz_sound h hk hi hm hj hn
  · intro z
    apply hx
    have t := congrArg (fun a : ℤ => a % 3) z
    simpa only [Int.add_emod, Int.mul_emod, hd, hu, hv, zero_mul, Int.zero_emod,
      add_zero, Int.emod_emod] using t

def apartX (a b : L) (m n : Bound) : Bool :=
  distinct m n (a.x-b.x) (a.dx-b.dx) (a.u-b.u) (a.v-b.v)

def apartY (a b : L) (m n : Bound) : Bool :=
  distinct m n (a.y-b.y) (a.dy-b.dy) (a.u-b.u) (a.v-b.v)

lemma ax {a b : L} {m n : Bound} {k i j : ℤ}
    (h : a.apartX b m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    (a.eval k i j).1 ≠ (b.eval k i j).1 := by
  unfold apartX at h
  intro eq
  exact distinct_sound h hk hi hm hj hn (by simp only [eval] at eq; linarith only [eq])

lemma ay {a b : L} {m n : Bound} {k i j : ℤ}
    (h : a.apartY b m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    (a.eval k i j).2 ≠ (b.eval k i j).2 := by
  unfold apartY at h
  intro eq
  exact distinct_sound h hk hi hm hj hn (by simp only [eval] at eq; linarith only [eq])

def low (a b : L) : Bool :=
  decide (a.y-a.x ≤ b.y-b.x) && decide (a.dy-a.dx ≤ b.dy-b.dx)

def tilt (a b : L) : Bool := (a.y-a.x != b.y-b.x) && (a.low b || b.low a)

lemma level_eval (a : L) (k i j : ℤ) :
    level (a.eval k i j) = (a.y-a.x)+(a.dy-a.dx)*k := by
  simp only [level, eval]
  ring

lemma low_sound {a b : L} (h : a.low b = true) {k : ℤ} (hk : 0 ≤ k) (i j : ℤ) :
    level (a.eval k i j) ≤ level (b.eval k i j) := by
  simp only [low, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [level_eval, level_eval]
  exact add_le_add h.1 (mul_le_mul_of_nonneg_right h.2 hk)

lemma tilt_sound {a b : L} (h : a.tilt b = true) {k : ℤ} (hk : 0 ≤ k) (i j : ℤ) :
    level (a.eval k i j) ≠ level (b.eval k i j) := by
  simp only [tilt, low, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rw [level_eval, level_eval]
  rcases h with ⟨ne,⟨a,b⟩ | ⟨a,b⟩⟩ <;>
    have := mul_le_mul_of_nonneg_right b hk <;> omega

end L
end OeisA288249.Family

/- inlined OeisA288249.Compare -/
namespace OeisA288249.Family

structure M where
  a : L
  b : L

namespace M

def eval (e : M) (k i j : ℤ) : E := (e.a.eval k i j, e.b.eval k i j)

def turns (e : M) (p : L) := (e.b.sub e.a).wedge (p.sub e.a)

def determinant (e f : M) := (e.b.sub e.a).wedge (f.b.sub f.a)

lemma turn_eval (e : M) (p : L) (k i j : ℤ) :
    (e.turns p).eval k i j = orient (e.a.eval k i j) (e.b.eval k i j) (p.eval k i j) := by
  rw [turns, L.wedge_eval, L.sub_eval, L.sub_eval]
  rfl

lemma det_eval (e f : M) (k i j : ℤ) :
    (e.determinant f).eval k i j = det (e.eval k i j) (f.eval k i j) := by
  rw [determinant, L.wedge_eval, L.sub_eval, L.sub_eval]
  rfl

def side (e f : M) (t : ℤ) (m n : Bound) :=
  (e.turns f.a).parallelSigns (e.turns f.b) t m n

lemma side_sound {e f : M} {m n : Bound} {k i j t : ℤ}
    (h : e.side f t m n = true) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    t*t ≤ sameSide (e.eval k i j) (f.eval k i j) := by
  have w := Q.parallelSigns_sound h hk hi hm hj hn
  rw [turn_eval, turn_eval] at w
  rcases w with ⟨a,b⟩ | ⟨a,b⟩
  · exact mul_le_mul a b ht (ht.trans a)
  · have := mul_le_mul a b ht (ht.trans a)
    rw [neg_mul_neg] at this
    exact this

def below (e f : M) := e.a.tilt e.b && f.a.tilt f.b &&
  e.a.low f.a && e.a.low f.b && e.b.low f.a && e.b.low f.b

lemma below_sound {e f : M} {k : ℤ} (h : e.below f = true) (hk : 0 ≤ k) (i j : ℤ) :
    Below (e.eval k i j) (f.eval k i j) := by
  simp only [below, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,p⟩,q⟩ := h
  exact ⟨L.tilt_sound a hk i j, L.tilt_sound b hk i j, L.low_sound c hk i j,
    L.low_sound d hk i j, L.low_sound p hk i j, L.low_sound q hk i j⟩

def ranks (e f : M) (m n : Bound) : Bool :=
  e.a.apartX f.a m n && e.a.apartY f.a m n

lemma ranks_sound {e f : M} {m n : Bound} {k i j : ℤ} (h : e.ranks f m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    (e.eval k i j).1.1 ≠ (f.eval k i j).1.1 ∧
    (e.eval k i j).1.2 ≠ (f.eval k i j).1.2 := by
  simp only [ranks, Bool.and_eq_true] at h
  exact ⟨L.ax h.1 hk hi hm hj hn, L.ay h.2 hk hi hm hj hn⟩

end M
end OeisA288249.Family

/- inlined OeisA288249.Layers -/
/-!
Each layer associates a line of the certificate with the initial point
of the next line. Its tracks record the one or two kinds of edges within it.
-/
namespace OeisA288249.Family

structure A where
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  deriving DecidableEq

def slide (a : P) (s : ℤ) : P := (a.1+s,a.2+s)

namespace A

def eval (a : A) (k : ℤ) : P := (a.x+a.dx*k,a.y+a.dy*k)
def move (a : A) (s t : ℤ) : A := ⟨a.x+s,a.y+s,a.dx+t,a.dy+t⟩
def lift (a : A) (u v : ℤ) : L := ⟨a.x,a.y,a.dx,a.dy,u,v⟩

lemma move_eval (a : A) (s t k : ℤ) :
    (a.move s t).eval k = slide (a.eval k) (s+t*k) := by
  simp only [move, eval, slide]
  apply Prod.ext <;> dsimp <;> ring

end A

structure Track where
  a : A
  b : A
  u : ℤ
  v : ℤ

namespace Track

def left (t : Track) : M := ⟨t.a.lift t.u 0, t.b.lift t.v 0⟩
def right (t : Track) : M := ⟨t.a.lift 0 t.u, t.b.lift 0 t.v⟩
def edge (t : Track) (k i : ℤ) : E :=
  (slide (t.a.eval k) (t.u*i), slide (t.b.eval k) (t.v*i))

lemma left_eval (t : Track) (k i j : ℤ) : t.left.eval k i j = t.edge k i := by
  simp [left, M.eval, A.lift, L.eval, A.eval, edge, slide]

lemma right_eval (t : Track) (k i j : ℤ) : t.right.eval k i j = t.edge k j := by
  simp [right, M.eval, A.lift, L.eval, A.eval, edge, slide]

end Track

inductive Block
  | one (a : A)
  | run (a b : A) (s : ℤ) (d g : ℕ)

def Block.start : Block → A
  | .one a | .run a _ _ _ _ => a

def fore (a b : A) (s : ℤ) : Track := ⟨a,b,s,3*s⟩
def back (a b : A) (s : ℤ) : Track := ⟨b,a.move s 0,3*s,s⟩

structure Layer where
  entry : Block
  stop : A

def first (z : A) : List Block → A
  | [] => z
  | b::_ => b.start

def link (z : A) : List Block → List Layer
  | [] => []
  | b::bs => ⟨b,first z bs⟩ :: link z bs

namespace Layer

def tracks (l : Layer) : List Track :=
  match l.entry with
  | .one a => [⟨a,l.stop,0,0⟩]
  | .run a b s _ _ => [fore a b s,back a b s]

def bound (l : Layer) : Bound :=
  match l.entry with
  | .one _ => Q.zero
  | .run _ _ _ d g => ⟨(d : ℤ)-1,g⟩

def count (l : Layer) (k : ℕ) :=
  match l.entry with
  | .one _ => 1
  | .run _ _ _ d g => d+g*k

def draw (l : Layer) (k : ℕ) : List E :=
  (List.range (l.count k)).flatMap (fun i => l.tracks.map (fun t => t.edge k i))

lemma limit (l : Layer) {k i : ℕ} (h : i < l.count k) :
    (i : ℤ) ≤ l.bound.last k := by
  rcases l with ⟨b,c⟩
  cases b <;> simp [bound, count, Bound.last, Q.zero] at h ⊢
  all_goals omega

lemma extract {l : Layer} {k : ℕ} {e : E} (he : e ∈ l.draw k) :
    ∃ i : ℕ, i < l.count k ∧ ∃ t ∈ l.tracks, t.edge k i = e := by
  simpa [draw] using he

end Layer
end OeisA288249.Family

/- inlined OeisA288249.Intervals -/
/-!
Affine bounds for a single projection. Comparing these bounds directly
lets the kernel reuse them across a row of comparisons.
-/
namespace OeisA288249.Family

structure Axis where
  x : ℤ
  v : ℤ
  u : ℤ

namespace Axis

def eval (p : Axis) (k i : ℤ) := p.x + p.v*k + p.u*i

def sub (p q : Axis) : Axis := ⟨p.x-q.x,p.v-q.v,p.u-q.u⟩
def scale (p : Axis) (r : ℤ) : Axis := ⟨p.x*r,p.v*r,p.u*r⟩

lemma sub_eval (p q : Axis) (k i : ℤ) :
    (p.sub q).eval k i = p.eval k i - q.eval k i := by simp [eval,sub]; ring
lemma scale_eval (p : Axis) (r k i : ℤ) :
    (p.scale r).eval k i = p.eval k i * r := by simp [eval,scale]; ring

def ends (p : Axis) (m : Bound) : P := (p.x+p.u*m.d,p.v+p.u*m.g)
def lo (p : Axis) (m : Bound) : P := if p.u < 0 then p.ends m else (p.x,p.v)
def hi (p : Axis) (m : Bound) : P := if p.u < 0 then (p.x,p.v) else p.ends m

def line (a : P) (k : ℤ) := a.1+a.2*k

lemma ends_line (p : Axis) (m : Bound) (k : ℤ) :
    line (p.ends m) k = p.eval k (m.last k) := by
  simp only [eval, line, ends, Bound.last]
  ring

lemma limits (p : Axis) {m : Bound} {k i : ℤ} (a : 0 ≤ i) (b : i ≤ m.last k) :
    line (p.lo m) k ≤ p.eval k i ∧ p.eval k i ≤ line (p.hi m) k := by
  unfold lo hi
  split
  · rename_i h
    rw [ends_line]
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left b h.le) _,
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h.le a)⟩
  · rename_i h
    rw [ends_line]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (le_of_not_gt h) a),
      add_le_add_right (mul_le_mul_of_nonneg_left b (le_of_not_gt h)) _⟩

def before (p q : Axis) (m n : Bound) : Bool :=
  decide ((p.hi m).1 < (q.lo n).1) && decide ((p.hi m).2 ≤ (q.lo n).2)

def separate (p q : Axis) (m n : Bound) :=
  p.before q m n || q.before p n m

def distinct (p q : Axis) (m n : Bound) :=
  p.separate q m n || (p.u % 3 == 0 && q.u % 3 == 0 &&
    p.v % 3 == q.v % 3 && p.x % 3 != q.x % 3)

lemma before_sound {p q : Axis} {m n : Bound} {k i j : ℤ} (h : p.before q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    p.eval k i < q.eval k j := by
  simp only [before, Bool.and_eq_true, decide_eq_true_eq] at h
  exact lt_of_le_of_lt (p.limits hi hm).2 (lt_of_lt_of_le
    (add_lt_add_of_lt_of_le h.1 (mul_le_mul_of_nonneg_right h.2 hk)) (q.limits hj hn).1)

lemma separate_sound {p q : Axis} {m n : Bound} {k i j : ℤ}
    (h : p.separate q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    p.eval k i ≠ q.eval k j := by
  simp only [separate, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (before_sound h hk hi hm hj hn).ne
  · exact (before_sound h hk hj hn hi hm).ne'

lemma distinct_sound {p q : Axis} {m n : Bound} {k i j : ℤ}
    (h : p.distinct q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    p.eval k i ≠ q.eval k j := by
  simp only [distinct, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with sep | ⟨⟨⟨pu,qu⟩,v⟩,x⟩
  · exact separate_sound sep hk hi hm hj hn
  · intro eq
    have z : (p.x-q.x+(p.v-q.v)*k+p.u*i-q.u*j)%3 = 0 := by
      unfold eval at eq
      rw [show p.x-q.x+(p.v-q.v)*k+p.u*i-q.u*j = 0 by linarith only [eq]]
      decide
    simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, pu, qu, v,
      sub_self, Int.zero_emod, zero_mul, add_zero, sub_zero, Int.emod_emod] at z
    omega

end Axis
end OeisA288249.Family

/- inlined OeisA288249.TwoRows -/
/-! Edges in one alternating block are treated symbolically, including
the adjacent cases where a strict half-plane test would fail. -/
namespace OeisA288249.Family

def rev (e : E) : E := (e.2,e.1)

lemma det_rev (e f : E) : det (rev e) f = -det e f := by
  simp only [det, rev]
  ring

lemma det_rev_right (e f : E) : det e (rev f) = -det e f := by
  simp only [det, rev]
  ring

lemma same_rev (e f : E) : sameSide (rev e) f = sameSide e f := by
  have hr (p : P) : orient e.2 e.1 p = -orient e.1 e.2 p := by unfold orient; ring
  simp only [sameSide, rev, hr, neg_mul_neg]

lemma same_rev_right (e f : E) : sameSide e (rev f) = sameSide e f := by
  simp only [sameSide, rev, mul_comm]

/-- Temporarily orient each edge from row a to row b. -/
def across (a b : P) (s i j : ℤ) : E :=
  (slide a (s*i),slide b (3*s*j))

lemma det_across (a b : P) (s i j x y : ℤ) :
    det (across a b s i j) (across a b s x y) =
    (level b - level a) * s * ((x-i) - 3*(y-j)) := by
  simp only [across, slide, det, level]
  ring

lemma same_across (a b : P) (s i j x y : ℤ) :
    sameSide (across a b s i j) (across a b s x y) =
    3 * ((level b-level a) * s)^2 * ((x-i)*(y-j)) := by
  have left : orient (slide a (s*i)) (slide b (3*s*j)) (slide a (s*x)) =
      -(level b-level a)*s*(x-i) := by simp only [orient, slide, level]; ring
  have right : orient (slide a (s*i)) (slide b (3*s*j)) (slide b (3*s*y)) =
      -(level b-level a)*3*s*(y-j) := by simp only [orient, slide, level]; ring
  simp only [sameSide, across, left, right]
  ring

lemma slopes {a b : P} {s i j x y : ℤ} (h : level b ≠ level a) (hs : s ≠ 0)
    (ne : x-i-3*(y-j) ≠ 0) : det (across a b s i j) (across a b s x y) ≠ 0 := by
  rw [det_across]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) hs) ne

lemma ordered_rows {a b : P} {s i j x y : ℤ} (h : level b ≠ level a) (hs : s ≠ 0)
    (ne : 0 < (x-i)*(y-j)) : 0 < sameSide (across a b s i j) (across a b s x y) := by
  rw [same_across]
  exact mul_pos (mul_pos (by decide) (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) hs))) ne

lemma front_front {a b : P} {s i j : ℤ} (h : level b ≠ level a) (hs : s ≠ 0)
    (lt : i < j) : Good (across a b s i i) (across a b s j j) := by
  have ne : s*i ≠ s*j := fun eq => lt.ne (mul_left_cancel₀ hs eq)
  refine ⟨?_, ?_, slopes h hs (by omega), Or.inr (Or.inr (Or.inl (ordered_rows h hs ?_)))⟩
  · exact fun eq => ne (add_left_cancel (a := a.1) eq)
  · exact fun eq => ne (add_left_cancel (a := a.2) eq)
  · exact mul_pos (by omega) (by omega)

lemma back_back {a b : P} {s i j : ℤ} (h : level b ≠ level a) (hs : s ≠ 0)
    (lt : i < j) :
    Good (rev (across a b s (i+1) i)) (rev (across a b s (j+1) j)) := by
  have ne : 3*s*i ≠ 3*s*j := fun eq => lt.ne (mul_left_cancel₀ (mul_ne_zero (by decide) hs) eq)
  refine ⟨?_, ?_, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
  · exact fun eq => ne (add_left_cancel (a := b.1) eq)
  · exact fun eq => ne (add_left_cancel (a := b.2) eq)
  · rw [det_rev, det_rev_right, neg_neg]
    exact slopes h hs (by omega)
  · rw [same_rev, same_rev_right]
    exact ordered_rows h hs (mul_pos (by omega) (by omega))

lemma front_back {a b : P} {s i j : ℤ} (h : level b ≠ level a) (hs : s ≠ 0)
    (hx : (slide a (s*i)).1 ≠ (slide b (3*s*j)).1)
    (hy : (slide a (s*i)).2 ≠ (slide b (3*s*j)).2) :
    Good (across a b s i i) (rev (across a b s (j+1) j)) := by
  refine ⟨hx,hy,?_,?_⟩
  · rw [det_rev_right]
    exact neg_ne_zero.mpr (slopes h hs (by omega))
  · by_cases eq : i = j
    · subst i
      exact Or.inl rfl
    by_cases eq' : i = j+1
    · subst i
      exact Or.inr (Or.inl rfl)
    right; right; left
    rw [same_rev_right]
    apply ordered_rows h hs
    rcases lt_or_gt_of_ne eq with w | w
    · exact mul_pos (by omega) (by omega)
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)

lemma fore_edge (a b : A) (s k i : ℤ) :
    (fore a b s).edge k i = across (a.eval k) (b.eval k) s i i := rfl

lemma back_edge (a b : A) (s k i : ℤ) :
    (back a b s).edge k i = rev (across (a.eval k) (b.eval k) s (i+1) i) := by
  simp only [back, Track.edge, A.move_eval, rev, across, slide]
  congr 2 <;> ring

theorem row_internal {a b : A} {s : ℤ} {d g : ℕ} {c : A} {k : ℕ}
    (h : level (b.eval k) ≠ level (a.eval k)) (hs : s ≠ 0)
    (hr : (fore a b s).left.ranks (back a b s).right ⟨(d : ℤ)-1,g⟩ ⟨(d : ℤ)-1,g⟩ = true) :
    (Layer.draw ⟨.run a b s d g,c⟩ k).Pairwise Good := by
  let l : Layer := ⟨.run a b s d g,c⟩
  have both (i j : ℕ) (hi : i < l.count k) (hj : j < l.count k) :
      Good ((fore a b s).edge k i) ((back a b s).edge k j) := by
    have t := M.ranks_sound hr (Int.natCast_nonneg k) (Int.natCast_nonneg i) (l.limit hi)
      (Int.natCast_nonneg j) (l.limit hj)
    rw [Track.left_eval, Track.right_eval] at t
    rw [fore_edge, back_edge]
    exact front_back h hs t.1 t.2
  change (l.draw k).Pairwise Good
  rw [Layer.draw, List.pairwise_flatMap]
  constructor
  · intro i hi
    have w := both i i (List.mem_range.mp hi) (List.mem_range.mp hi)
    simpa [l, Layer.tracks] using w
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have hi' : i < l.count k := by simpa using hi
    have hj' : j < l.count k := by simpa using hj
    simp only [List.getElem_range]
    intro e he f hf
    simp only [l, Layer.tracks, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · rw [fore_edge, fore_edge]
      exact front_front h hs (by omega)
    · exact both i j hi' hj'
    · exact (both j i hj' hi').swap
    · rw [back_edge, back_edge]
      exact back_back h hs (by omega)

end OeisA288249.Family

/- inlined OeisA288249.Strips -/
/-! Fast tests for two tracks whose endpoints stay on fixed rows. -/
namespace OeisA288249.Family

lemma line_level (a b c : P) (hc : level c = level a ∨ level c = level b) :
    orient a b c =
      if level c = level a then (level a-level b)*(c.1-a.1)
      else (level a-level b)*(c.1-b.1) := by
  split
  · rename_i eq
    have eq' : c.2 = a.2-a.1+c.1 := by unfold level at eq; omega
    unfold orient level
    rw [eq']
    ring
  · rename_i ne
    have eq := hc.resolve_left ne
    have eq' : c.2 = b.2-b.1+c.1 := by unfold level at eq; omega
    unfold orient level
    rw [eq']
    ring

lemma aligned {e f : E} (ha : level f.1 = level e.1) (hb : level f.2 = level e.2)
    (h : level e.1 ≠ level e.2)
    (ord : (e.1.1 < f.1.1 ∧ e.2.1 < f.2.1) ∨ (f.1.1 < e.1.1 ∧ f.2.1 < e.2.1)) :
    0 < sameSide e f := by
  have ne : level f.2 ≠ level e.1 := hb ▸ h.symm
  rw [sameSide, line_level _ _ _ (Or.inl ha), line_level _ _ _ (Or.inr hb),
    if_pos ha, if_neg ne, mul_mul_mul_comm]
  refine mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr h)) ?_
  rcases ord with ⟨a,b⟩ | ⟨a,b⟩
  · exact mul_pos (by omega) (by omega)
  · exact mul_pos_of_neg_of_neg (by omega) (by omega)

namespace Track

def x (t : Track) : Axis := ⟨t.a.x,t.a.dx,t.u⟩
def y (t : Track) : Axis := ⟨t.a.y,t.a.dy,t.u⟩
def finish (t : Track) : Axis := ⟨t.b.x,t.b.dx,t.v⟩
def delta (t : Track) := t.finish.sub t.x

def ha (t : Track) := t.a.y - t.a.x
def hb (t : Track) := t.b.y - t.b.x
def dh (t : Track) := t.hb - t.ha
def rows (t : Track) := t.a.dx == t.a.dy && t.b.dx == t.b.dy && t.ha != t.hb

def flip (t : Track) : Track := ⟨t.b,t.a,t.v,t.u⟩

lemma height {t : Track} (h : t.rows = true) (k i : ℤ) :
    level (t.edge k i).1 = t.ha ∧ level (t.edge k i).2 = t.hb ∧ t.ha ≠ t.hb := by
  simp only [rows, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  refine ⟨?_,?_,h.2⟩ <;> simp only [ha, hb, level, edge, slide, A.eval, h.1.1, h.1.2] <;> ring

lemma flip_rows {t : Track} (h : t.rows = true) : t.flip.rows = true := by
  simp only [rows, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, flip, ha, hb] at *
  exact ⟨h.1.symm,h.2.symm⟩

def bands (p q : Track) (m n : Bound) :=
  (p.ha == q.ha && p.hb == q.hb) &&
    ((p.x.before q.x m n && p.finish.before q.finish m n) ||
      (q.x.before p.x n m && q.finish.before p.finish n m))

lemma bands_sound {p q : Track} {m n : Bound} {k i j : ℤ}
    (hp : p.rows = true) (hq : q.rows = true) (h : p.bands q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    0 < sameSide (p.edge k i) (q.edge k j) := by
  obtain ⟨a,b,g⟩ := height hp k i
  obtain ⟨c,d,_⟩ := height hq k j
  simp only [bands, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨u,v⟩,w⟩ := h
  apply aligned (c.trans (u.symm.trans a.symm)) (d.trans (v.symm.trans b.symm))
    (by rw [a,b]; exact g)
  rcases w with ⟨r,s⟩ | ⟨r,s⟩
  · exact Or.inl ⟨Axis.before_sound r hk hi hm hj hn,Axis.before_sound s hk hi hm hj hn⟩
  · exact Or.inr ⟨Axis.before_sound r hk hj hn hi hm,Axis.before_sound s hk hj hn hi hm⟩

lemma det_level (e f : E) :
    det e f = (e.2.1-e.1.1)*(level f.2-level f.1) -
      (f.2.1-f.1.1)*(level e.2-level e.1) := by
  unfold det level
  ring

end Track
end OeisA288249.Family

/- inlined OeisA288249.Cone -/
/-! A coarse direction test for pairs involving the exceptional edges.
A segment with |Δx| < 8 |Δh| cannot be parallel to one with
|Δx| > 8 |Δh|. The constant only affects the speed of verification. -/
namespace OeisA288249.Family

namespace Axis

def positive (p : Axis) (m : Bound) := decide (0 < (p.lo m).1) && decide (0 ≤ (p.lo m).2)

lemma positive_sound {p : Axis} {m : Bound} {k i : ℤ} (h : p.positive m = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) : 0 < p.eval k i := by
  simp only [positive, Bool.and_eq_true, decide_eq_true_eq] at h
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg h.1 (mul_nonneg h.2 hk)) (p.limits hi hm).1

def dominates (p q : Axis) (m : Bound) :=
  let t := q.scale (-1)
  ((p.sub q).positive m && (p.sub t).positive m) ||
    ((q.sub p).positive m && (t.sub p).positive m)

lemma dominates_sound {p q : Axis} {m : Bound} {k i : ℤ} (h : p.dominates q m = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) : |q.eval k i| < |p.eval k i| := by
  simp only [dominates, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;>
    have u := positive_sound a hk hi hm <;>
    have v := positive_sound b hk hi hm <;>
    simp only [sub_eval, scale_eval, mul_neg_one] at u v <;>
    rw [abs_lt] <;>
    constructor <;> linarith [le_abs_self (p.eval k i), neg_le_abs (p.eval k i)]

end Axis

lemma steep_det {x y u v : ℤ} (h : |x| < 8*|y|) (g : 8*|v| < |u|) :
    x*v - u*y ≠ 0 := by
  intro eq
  have e := congrArg abs (sub_eq_zero.mp eq)
  rw [abs_mul, abs_mul] at e
  have h' : 0 < |y| := by linarith [abs_nonneg x]
  have ne : |x| * |v| < |u| * |y| := calc
    _ ≤ 8 * |y| * |v| := mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    _ = 8 * |v| * |y| := by ring
    _ < _ := mul_lt_mul_of_pos_right g h'
  exact ne.ne e

namespace Track

def scaledHeight (t : Track) : Axis :=
  (Axis.mk t.dh ((t.b.dy-t.b.dx)-(t.a.dy-t.a.dx)) 0).scale 8

lemma scaled_eval (t : Track) (k i : ℤ) :
    |t.scaledHeight.eval k i| = 8 * |level (t.edge k i).2 - level (t.edge k i).1| := by
  rw [scaledHeight, Axis.scale_eval, abs_mul, mul_comm]
  have hh : |(8 : ℤ)| = 8 := by decide
  rw [hh]
  congr 2
  simp only [Axis.eval, dh, hb, ha, level, edge, slide, A.eval]
  ring

def oblique (t : Track) (m : Bound) := t.scaledHeight.dominates t.delta m
def shallow (t : Track) (m : Bound) := t.delta.dominates t.scaledHeight m

lemma oblique_det {p q : Track} {m n : Bound} {k i j : ℤ}
    (hp : p.oblique m = true) (hq : q.shallow n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    det (p.edge k i) (q.edge k j) ≠ 0 := by
  have a := Axis.dominates_sound hp hk hi hm
  have b := Axis.dominates_sound hq hk hj hn
  simp only [scaled_eval, delta, Axis.sub_eval] at a b
  rw [det_level]
  exact steep_det a b

end Track
end OeisA288249.Family

/- inlined OeisA288249.TrackCheck -/
namespace OeisA288249.Family
namespace Track

def dirs (p q : Track) (m n : Bound) :=
  (p.rows && q.rows && (p.delta.scale q.dh).separate (q.delta.scale p.dh) m n) ||
  (p.shallow m && q.oblique n) || (p.oblique m && q.shallow n) ||
  (p.left.determinant q.right).nz m n

def clear (p q : Track) (m n : Bound) :=
  ((p.left.below q.right || q.right.below p.left) && p.finish.distinct q.finish m n) ||
  (p.rows && q.rows && (p.bands q m n || p.bands q.flip m n)) ||
  p.left.side q.right 1 m n || q.right.side p.left 1 m n ||
  (p.finish.distinct q.finish m n && p.left.side q.right 0 m n && q.right.side p.left 0 m n)

def quick (p q : Track) (m n : Bound) :=
  p.x.distinct q.x m n && p.y.distinct q.y m n && p.dirs q m n && p.clear q m n

lemma dirs_sound {p q : Track} {m n : Bound} {k i j : ℤ}
    (h : p.dirs q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    det (p.edge k i) (q.edge k j) ≠ 0 := by
  simp only [dirs, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ((⟨⟨hp,hq⟩,dd⟩ | ⟨a,b⟩) | ⟨a,b⟩) | h
  · obtain ⟨a,b,_⟩ := height hp k i
    obtain ⟨c,d,_⟩ := height hq k j
    have w := Axis.separate_sound dd hk hi hm hj hn
    simp only [Axis.scale_eval, delta, Axis.sub_eval] at w
    rw [det_level,a,b,c,d]
    exact sub_ne_zero.mpr w
  · rw [det_swap]
    exact neg_ne_zero.mpr (oblique_det b a hk hj hn hi hm)
  · exact oblique_det a b hk hi hm hj hn
  · have w := Q.nz_sound h hk hi hm hj hn
    rwa [M.det_eval, left_eval, right_eval] at w

set_option maxHeartbeats 600000 in
lemma clear_sound {p q : Track} {m n : Bound} {k i j : ℤ}
    (h : p.clear q m n = true)
    (hd : det (p.edge k i) (q.edge k j) ≠ 0)
    (hx : (p.edge k i).1.1 ≠ (q.edge k j).1.1)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    Apart (p.edge k i) (q.edge k j) := by
  simp only [clear, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with (((⟨r,t⟩ | ⟨⟨hp,hq⟩,w⟩) | a) | b) | ⟨⟨t,a⟩,b⟩
  · apply ordered hd hx (Axis.distinct_sound t hk hi hm hj hn)
    rcases r with r | r
    · have v := M.below_sound r hk i j
      rw [left_eval,right_eval] at v
      exact Or.inl v
    · have v := M.below_sound r hk i j
      rw [left_eval,right_eval] at v
      exact Or.inr v
  · right; right; left
    rcases w with a | a
    · exact bands_sound hp hq a hk hi hm hj hn
    · rw [← same_rev_right, show rev (q.edge k j) = q.flip.edge k j from rfl]
      exact bands_sound hp (flip_rows hq) a hk hi hm hj hn
  · right; right; left
    have := M.side_sound a (by decide) hk hi hm hj hn
    rw [left_eval,right_eval] at this
    omega
  · right; right; right
    have := M.side_sound b (by decide) hk hi hm hj hn
    rw [left_eval,right_eval] at this
    omega
  · refine weakSides hd hx (Axis.distinct_sound t hk hi hm hj hn) ?_ ?_
    · simpa only [zero_mul, left_eval, right_eval] using M.side_sound a le_rfl hk hi hm hj hn
    · simpa only [zero_mul, left_eval, right_eval] using M.side_sound b le_rfl hk hi hm hj hn

lemma quick_sound {p q : Track} {m n : Bound} {k i j : ℤ}
    (h : p.quick q m n = true)
    (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : i ≤ m.last k) (hj : 0 ≤ j) (hn : j ≤ n.last k) :
    Good (p.edge k i) (q.edge k j) := by
  simp only [quick, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,d⟩,s⟩ := h
  have hx := Axis.distinct_sound a hk hi hm hj hn
  have hy := Axis.distinct_sound b hk hi hm hj hn
  have hd := dirs_sound d hk hi hm hj hn
  exact ⟨hx,hy,hd,clear_sound s hd hx hk hi hm hj hn⟩

end Track
end OeisA288249.Family

/- inlined OeisA288249.PairCheck -/
/-! Lift the two-track test to all edges drawn by different layers. -/
namespace OeisA288249.Family
namespace Layer

def compare (l r : Layer) : Bool :=
  l.tracks.all fun t => r.tracks.all fun u => t.quick u l.bound r.bound

lemma compare_sound {l r : Layer} (h : l.compare r = true)
    {k : ℕ} {e f : E} (he : e ∈ l.draw k) (hf : f ∈ r.draw k) : Good e f := by
  obtain ⟨i,hi,t,ht,rfl⟩ := extract he
  obtain ⟨j,hj,u,hu,rfl⟩ := extract hf
  simp only [compare, List.all_eq_true] at h
  exact Track.quick_sound (h t ht u hu) (Int.natCast_nonneg k)
    (Int.natCast_nonneg i) (l.limit hi) (Int.natCast_nonneg j) (r.limit hj)

end Layer

def pairs : List Layer → Bool
  | [] => true
  | l::ls => ls.all (l.compare ·) && pairs ls

theorem pairs_sound {ls : List Layer} (h : pairs ls = true) (k : ℕ) :
    ls.Pairwise (fun l r => ∀ e ∈ l.draw k, ∀ f ∈ r.draw k, Good e f) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [pairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr
      ⟨fun r hr _ he _ hf => Layer.compare_sound (h.1 r hr) he hf, ih h.2⟩

end OeisA288249.Family

/- inlined OeisA288249.Walk -/
namespace OeisA288249.Family

def Box (n : ℕ) (p : P) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

def areaTerm (e : E) := e.1.1 * e.2.2 - e.1.2 * e.2.1

/-- Matching lists of endpoints make a walk, including the empty case. -/
def Walk (a : P) (w : List E) (b : P) :=
  a :: w.map Prod.snd = w.map Prod.fst ++ [b]

lemma Walk.append {a b c : P} {v w : List E} (h : Walk a v b) (g : Walk b w c) :
    Walk a (v ++ w) c := by
  unfold Walk at *
  rw [List.map_append, ← List.cons_append, h, List.append_assoc, List.singleton_append,
    g, List.map_append, List.append_assoc]

lemma Walk.successor {a : P} {w : List E} (h : Walk a w a) {i : ℕ} (hi : i < w.length) :
    w[i].2 = (w[(i+1)%w.length]'(Nat.mod_lt _ (by omega))).1 := by
  unfold Walk at h
  have e := congrArg (fun l : List P => l[i+1]?) h
  simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some] at e
  by_cases hi' : i+1 < w.length
  · rw [List.getElem?_append_left (by simpa using hi'), List.getElem?_map,
      List.getElem?_eq_getElem hi', Option.map_some] at e
    simpa only [Nat.mod_eq_of_lt hi'] using Option.some.inj e
  · have he : i+1 = w.length := by omega
    rw [List.getElem?_append_right (by simp; omega), List.length_map, he,
      Nat.sub_self, List.getElem?_cons_zero] at e
    have u := congrArg (fun l : List P => l[0]?) h
    rw [List.getElem?_cons_zero, List.getElem?_append_left (by simp; omega),
      List.getElem?_map, List.getElem?_eq_getElem (show 0 < w.length by omega),
      Option.map_some] at u
    simpa only [he, Nat.mod_self] using Option.some.inj (e.trans u)

def castP (t : Point) : P := (t.1,t.2)
def castE (e : Edge) : E := (castP e.1,castP e.2)

lemma castP_inj {a b : Point} (h : castP a = castP b) : a = b := by
  simpa [castP, Prod.ext_iff] using h

lemma of_good {e f : Edge} (h : Good (castE e) (castE f)) : proper e f := by
  refine ⟨fun eq => h.1 (congrArg Nat.cast eq), fun eq => h.2.1 (congrArg Nat.cast eq),
    h.2.2.1, ?_⟩
  rcases h.2.2.2 with h | h | h | h
  · exact Or.inl (castP_inj h)
  · exact Or.inr (Or.inl (castP_inj h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

lemma weight_cast (e : Edge) : weight e = areaTerm (castE e) := by
  simp only [weight, areaTerm, castE, castP]
  ring

theorem of_walk {n : ℕ} {w : List E} {a : P} (hn : 22 < n)
    (hw : Walk a w a) (len : w.length = n)
    (hb : ∀ e ∈ w, Box n e.1) (hp : w.Pairwise Good)
    (hs : (w.map areaTerm).sum = goal n) : Attains n := by
  subst n
  let p : ℕ → Point := fun i =>
    if h : i < w.length then (w[i].1.1.toNat,w[i].1.2.toNat) else (0,0)
  have start (i : ℕ) (hi : i < w.length) : castP (p i) = w[i].1 := by
    have ht := hb _ (List.getElem_mem hi)
    unfold Box at ht
    simp only [p, dif_pos hi, castP, Int.toNat_of_nonneg (show 0 ≤ w[i].1.1 by omega),
      Int.toNat_of_nonneg (show 0 ≤ w[i].1.2 by omega), Prod.mk.eta]
  have edges (i : ℕ) (hi : i < w.length) : castE (edge w.length p i) = w[i] := by
    rw [edge, castE, start i hi, start _ (Nat.mod_lt _ (by omega)), ← hw.successor hi]
  refine of_edges (p := p) ?_ ?_ ?_ hn
  · intro i hi
    have ht := hb _ (List.getElem_mem hi)
    unfold Box at ht
    simp only [p, dif_pos hi, inside]
    omega
  · intro i hi j hj lt
    apply of_good
    rw [edges i hi, edges j hj]
    exact List.pairwise_iff_getElem.mp hp i j hi hj lt
  · have hmap : (List.range w.length).map (fun i => weight (edge w.length p i)) =
        w.map areaTerm := by
      refine List.ext_getElem (by simp) ?_
      intro i hi hj
      have hi' : i < w.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, weight_cast, edges i hi']
    simpa only [List.toFinset_range] using
      (List.sum_toFinset (fun i => weight (edge w.length p i))
        (List.nodup_range (n := w.length))).trans ((congrArg List.sum hmap).trans hs)

end OeisA288249.Family

/- inlined OeisA288249.Local -/
namespace OeisA288249.Family

def span (n : ℕ) (m : Bound) (x y u : ℤ) : Bool :=
  (L.rank x y u 0).test 1 m Q.zero &&
    (L.rank ((n : ℤ)-x) (24-y) (-u) 0).test 0 m Q.zero

lemma span_sound {n : ℕ} {m : Bound} {x y u : ℤ} (h : span n m x y u = true)
    {k i : ℕ} (hi : (i : ℤ) ≤ m.last k) :
    1 ≤ x+y*k+u*i ∧ x+y*k+u*i ≤ ((n+24*k : ℕ) : ℤ) := by
  rw [span, Bool.and_eq_true] at h
  have h₀ : 0 ≤ Q.zero.last k := by simp [Q.zero, Bound.last]
  have a := Q.sound h.1 (Int.natCast_nonneg k) (Int.natCast_nonneg i) hi le_rfl h₀
  have b := Q.sound h.2 (Int.natCast_nonneg k) (Int.natCast_nonneg i) hi le_rfl h₀
  simp only [L.rank, Q.eval] at a b
  push_cast
  constructor <;> linarith only [a,b]

def Track.inside (n : ℕ) (m : Bound) (t : Track) : Bool :=
  span n m t.a.x t.a.dx t.u && span n m t.a.y t.a.dy t.u

lemma Track.inside_sound {n k i : ℕ} {m : Bound} {t : Track} (h : t.inside n m = true)
    (hi : (i : ℤ) ≤ m.last k) : Box (n+24*k) (t.edge k i).1 := by
  rw [inside, Bool.and_eq_true] at h
  exact ⟨(span_sound h.1 hi).1, (span_sound h.1 hi).2, span_sound h.2 hi⟩

def Layer.shape (l : Layer) : Bool :=
  match l.entry with
  | .one _ => true
  | .run a b s d g =>
    (s != 0) && decide (l.stop = a.move (s*d) (s*g)) &&
    (b.dy == b.dx) && (a.dy == a.dx) && (b.y-b.x != a.y-a.x) &&
    (fore a b s).left.ranks (back a b s).right l.bound l.bound

lemma Layer.internal {l : Layer} (h : l.shape = true) (k : ℕ) :
    (l.draw k).Pairwise Good := by
  rcases l with ⟨b,c⟩
  cases b with
  | one a => simp [draw, count, tracks, List.range_one]
  | run a b s d g =>
    simp only [shape, bound, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hs,_⟩,hb⟩,ha⟩,hl⟩,hr⟩ := h
    apply row_internal _ hs hr
    simp only [A.eval, level, ha, hb]
    omega

lemma row_walk (a b : A) (s k : ℤ) (t : ℕ) :
    Walk (a.eval k) ((List.range t).flatMap fun (i : ℕ) =>
      [(fore a b s).edge k i, (back a b s).edge k i]) (slide (a.eval k) (s*t)) := by
  induction t with
  | zero => simp [Walk,slide]
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply Walk.append ih
    simp [Walk, fore_edge, back_edge, across, rev]

lemma Layer.walk {l : Layer} (h : l.shape = true) (k : ℕ) :
    Walk (l.entry.start.eval k) (l.draw k) (l.stop.eval k) := by
  rcases l with ⟨b,c⟩
  cases b with
  | one a => simp [Walk, Block.start, draw, count, tracks, Track.edge, slide, List.range_one]
  | run a b s d g =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
    have eq : c = a.move (s*d) (s*g) := h.1.1.1.1.2
    change Walk (a.eval k) _ (c.eval k)
    rw [eq, A.move_eval, show s*d+s*g*(k : ℤ) = s*((d+g*k : ℕ) : ℤ) by push_cast; ring]
    simpa only [draw, tracks, count, List.map_cons, List.map_nil] using
      row_walk a b s k (d+g*k)

def locally (n : ℕ) (ls : List Layer) : Bool :=
  ls.all fun l => l.shape && l.tracks.all (Track.inside n l.bound)

lemma link_walk {z : A} {bs : List Block} {n : ℕ} (h : locally n (link z bs) = true)
    (k : ℕ) : Walk ((first z bs).eval k)
      ((link z bs).flatMap (fun l => l.draw k)) (z.eval k) := by
  induction bs with
  | nil => simp [link, first, Walk]
  | cons b bs ih =>
    rw [locally, link, List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [link, List.flatMap_cons]
    exact Walk.append (Layer.walk h.1.1 k) (ih h.2)

theorem locally_sound {n : ℕ} {ls : List Layer} (h : locally n ls = true)
    (hp : pairs ls = true) (k : ℕ) :
    (∀ e ∈ ls.flatMap (fun l => l.draw k), Box (n+24*k) e.1) ∧
    (ls.flatMap (fun l => l.draw k)).Pairwise Good := by
  simp only [locally, List.all_eq_true, Bool.and_eq_true] at h
  constructor
  · intro e he
    obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp he
    obtain ⟨i,hi,t,ht,rfl⟩ := Layer.extract he
    exact Track.inside_sound ((h l hl).2 t ht) (l.limit hi)
  · exact List.pairwise_flatMap.mpr ⟨fun l hl => Layer.internal (h l hl).1 k, pairs_sound hp k⟩

end OeisA288249.Family

/- inlined OeisA288249.Area -/
/-!
The two determinants in a single step of an alternating row add to
minus the step times the tip height. The total is therefore quadratic.
-/
namespace OeisA288249.Family

def mass (w : List E) := (w.map areaTerm).sum

lemma pair_mass (a b : A) (s k i : ℤ) :
    areaTerm ((fore a b s).edge k i) + areaTerm ((back a b s).edge k i) =
      -s * level (b.eval k) := by
  rw [fore_edge, back_edge]
  simp only [areaTerm, rev, across, slide, level]
  ring

def runEdges (a b : A) (s k : ℤ) (t : ℕ) :=
  (List.range t).flatMap fun i : ℕ =>
    [(fore a b s).edge k i, (back a b s).edge k i]

lemma run_length (a b : A) (s k : ℤ) (t : ℕ) :
    (runEdges a b s k t).length = 2*t := by
  induction t with
  | zero => simp [runEdges]
  | succ t ih =>
    unfold runEdges at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.mul_succ]

lemma run_mass (a b : A) (s k : ℤ) (t : ℕ) :
    mass (runEdges a b s k t) = t * (-s * level (b.eval k)) := by
  induction t with
  | zero => simp [mass, runEdges]
  | succ t ih =>
    unfold mass runEdges at *
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp only [List.flatMap_singleton, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, pair_mass]
    push_cast
    ring

def size (l : Layer) (k : ℕ) : ℤ :=
  match l.entry with
  | .one _ => 1
  | .run _ _ _ d g => 2*((d : ℤ) + g*k)

def value (l : Layer) (k : ℕ) : ℤ :=
  match l.entry with
  | .one a => areaTerm (a.eval k, l.stop.eval k)
  | .run _ b s d g => ((d : ℤ) + g*k) * (-s * level (b.eval k))

lemma layer_len (l : Layer) (k : ℕ) : ((l.draw k).length : ℤ) = size l k := by
  rcases l with ⟨b,c⟩
  cases b with
  | one a => simp [Layer.draw, Layer.count, Layer.tracks, size, List.range_one]
  | run a b s d g =>
    change ((runEdges a b s k (d+g*k)).length : ℤ) = 2*((d : ℤ)+g*k)
    rw [run_length]
    push_cast
    rfl

lemma layer_val (l : Layer) (k : ℕ) : mass (l.draw k) = value l k := by
  rcases l with ⟨b,c⟩
  cases b with
  | one a =>
    simp [mass, Layer.draw, Layer.count, Layer.tracks, value, List.range_one, Track.edge, slide]
  | run a b s d g =>
    change mass (runEdges a b s k (d+g*k)) = _
    rw [run_mass]
    simp [value]

def total (f : Layer → ℕ → ℤ) (ls : List Layer) (k : ℕ) :=
  (ls.map (fun l => f l k)).sum

lemma total_length (ls : List Layer) (k : ℕ) :
    ((ls.flatMap (fun l => l.draw k)).length : ℤ) = total size ls k := by
  induction ls with
  | nil => simp [total]
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add, layer_len, ih]
    simp [total]

lemma total_mass (ls : List Layer) (k : ℕ) :
    mass (ls.flatMap (fun l => l.draw k)) = total value ls k := by
  induction ls with
  | nil => simp [mass, total]
  | cons l ls ih =>
    have h (u v : List E) : mass (u ++ v) = mass u + mass v := by simp [mass]
    rw [List.flatMap_cons, h, layer_val, ih]
    simp [total]

def Quad (f : ℕ → ℤ) : Prop :=
  ∀ t : ℕ, let k := (t : ℤ)
    2*f t = (k-1)*(k-2)*f 0 - 2*k*(k-2)*f 1 + k*(k-1)*f 2

lemma Quad.add {f g : ℕ → ℤ} (a : Quad f) (b : Quad g) : Quad (fun k => f k + g k) := by
  intro t
  dsimp only
  have h₁ := a t
  have h₂ := b t
  dsimp only at h₁ h₂
  linarith only [h₁,h₂]

lemma Quad.agree {f g : ℕ → ℤ} (a : Quad f) (b : Quad g)
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (k : ℕ) : f k = g k := by
  have h := a k
  have w := b k
  dsimp only at h w
  rw [h₀,h₁,h₂] at h
  omega

lemma quad_size (l : Layer) : Quad (size l) := by
  rcases l with ⟨b,c⟩
  intro t
  cases b <;> simp [size] <;> ring

lemma quad_value (l : Layer) : Quad (value l) := by
  rcases l with ⟨b,c⟩
  intro t
  cases b <;> simp [value, A.eval, areaTerm, level] <;> ring

lemma quad_total {f : Layer → ℕ → ℤ} (h : ∀ l, Quad (f l)) (ls : List Layer) :
    Quad (total f ls) := by
  induction ls with
  | nil => intro t; simp [total]
  | cons l ls ih =>
    have eq : total f (l::ls) = fun k => f l k + total f ls k := by funext k; simp [total]
    rw [eq]
    exact (h l).add ih

lemma quad_n (n : ℕ) : Quad (fun k => ((n+24*k : ℕ) : ℤ)) := by
  intro t
  simp
  ring

lemma quad_goal (n : ℕ) : Quad (fun k => goal (n+24*k)) := by
  intro t
  simp [goal]
  ring

def sample (n : ℕ) (ls : List Layer) (k : ℕ) :=
  total size ls k == ((n+24*k : ℕ) : ℤ) && total value ls k == goal (n+24*k)

def totals (n : ℕ) (ls : List Layer) := sample n ls 0 && sample n ls 1 && sample n ls 2

lemma totals_sound {n : ℕ} {ls : List Layer} (h : totals n ls = true) (k : ℕ) :
    (ls.flatMap (fun l => l.draw k)).length = n+24*k ∧
    mass (ls.flatMap (fun l => l.draw k)) = goal (n+24*k) := by
  simp only [totals, sample, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨e,f⟩⟩ := h
  have len := (quad_total quad_size ls).agree (quad_n n) a c e k
  rw [← total_length] at len
  exact ⟨by exact_mod_cast len,
    (total_mass ls k).trans ((quad_total quad_value ls).agree (quad_goal n) b d f k)⟩

end OeisA288249.Family

/- inlined OeisA288249.FiniteCheck -/
namespace OeisA288249.FiniteCheck

/-- Orientations are evaluated as differences of two natural numbers. -/
def pos (e : Edge) (p : Point) : ℕ :=
  e.1.1 * e.2.2 + e.2.1 * p.2 + p.1 * e.1.2

def neg (e : Edge) (p : Point) : ℕ :=
  e.1.1 * p.2 + e.2.1 * e.1.2 + p.1 * e.2.2

lemma turn_eq (e : Edge) (p : Point) :
    turn e p = (pos e p : ℤ) - neg e p := by
  unfold pos neg turn OMA.S_oeis_a288249.cr
  push_cast
  ring

lemma cross_eq (e f : Edge) :
    cross e f = turn e f.2 - turn e f.1 := by
  unfold turn cross OMA.S_oeis_a288249.cr
  ring

end OeisA288249.FiniteCheck

/- inlined OeisA288249.Packed -/
/-!
A packed natural number stores one value per edge in base 2^24.
The high bit of each digit is used to compare entire lists at once.
All arithmetic below is in the kernel.
-/
namespace OeisA288249.Packed

def bit (i : ℕ) := 24 * i + 23

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (f n <<< (24*n)) + pack f n

theorem pack_step (f : ℕ → ℕ) (n : ℕ) :
    pack f (n+1) = 2^(24*n) * f n + pack f n := by
  rw [pack, Nat.shiftLeft_eq, Nat.mul_comm]

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hb : ∀ i < n, f i < 2^24) :
    pack f n < 2^(24*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun i hi => hb i (by omega))
    have a : f n + 1 ≤ 2^24 := hb n (by omega)
    rw [pack_step, Nat.mul_succ 24, pow_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ a)

theorem pack_bit {n i : ℕ} {f : ℕ → ℕ} (hb : ∀ j < n, f j < 2^24)
    (hi : i < n) : (pack f n).testBit (bit i) = (f i).testBit 23 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : ∀ j < n, f j < 2^24 := fun j hj => hb j (by omega)
    rw [pack_step, Nat.testBit_two_pow_mul_add _ (pack_lt h)]
    by_cases e : i = n
    · subst i
      rw [if_neg (by unfold bit; omega), show bit n - 24*n = 23 by unfold bit; omega]
    · rw [if_pos (by unfold bit; omega)]
      exact ih h (by omega)

theorem add (f g : ℕ → ℕ) (n : ℕ) :
    pack f n + pack g n = pack (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_step, pack_step g, pack_step (fun i => _ + _), ← ih]
    ring

theorem mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * pack f n = pack (fun i => c * f i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_step, pack_step (fun i => c * f i), Nat.mul_add, ih]
    ring

theorem congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack f n = pack g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_step, pack_step g, h n (by omega), ih (fun i hi => h i (by omega))]

def mask (n : ℕ) := pack (fun _ => 8388608) n

def gt (n a b : ℕ) := pack (fun _ => 8388607) n + a - b

def diff (n a b : ℕ) := gt n a b ||| gt n b a

theorem mask_bit {n i : ℕ} (hi : i < n) : (mask n).testBit (bit i) = true := by
  unfold mask
  rw [pack_bit (by intros; decide) hi]
  decide

theorem gt_bit {n i : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < 8388608) (hg : ∀ j < n, g j < 8388608) (hi : i < n) :
    (gt n (pack f n) (pack g n)).testBit (bit i) = true ↔ g i < f i := by
  let d := fun j => 8388607 + f j - g j
  have hd : ∀ j < n, d j < 2^24 := by
    intro j hj
    have := hf j hj
    dsimp [d]
    omega
  have val : pack (fun _ => 8388607) n + pack f n = pack d n + pack g n := by
    rw [add, add d]
    apply congr
    intro j hj
    have := hg j hj
    dsimp [d]
    omega
  rw [gt, val, Nat.add_sub_cancel, pack_bit hd hi, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  have := hd i hi
  dsimp [d] at *
  omega

theorem diff_bit {n i : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < 8388608) (hg : ∀ j < n, g j < 8388608) (hi : i < n) :
    (diff n (pack f n) (pack g n)).testBit (bit i) = true ↔ f i ≠ g i := by
  rw [diff, Nat.testBit_or, Bool.or_eq_true, gt_bit hf hg hi, gt_bit hg hf hi]
  omega

def all (n v : ℕ) := (mask n &&& v) == mask n

theorem all_bit {n i v : ℕ} (hi : i < n) (h : all n v = true) :
    v.testBit (bit i) = true := by
  rw [all, beq_iff_eq] at h
  have hh := congrArg (fun u : ℕ => u.testBit (bit i)) h
  simpa only [Nat.testBit_and, mask_bit hi, Bool.true_and] using hh

def mark (i : ℕ) := 1 <<< bit i

theorem mark_bit (i j : ℕ) :
    (mark i).testBit (bit j) = true ↔ i = j := by
  rw [mark, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  unfold bit
  omega

end OeisA288249.Packed

/- inlined OeisA288249.Rows -/
namespace OeisA288249.Packed
open FiniteCheck

/-- The two nonnegative terms in a signed turn, with the line fixed. -/
def lp (n : ℕ) (e : Edge) (v : ℕ → Point) :=
  (e.1.1 * e.2.2) * pack (fun _ => 1) n +
  e.2.1 * pack (fun i => (v i).2) n + e.1.2 * pack (fun i => (v i).1) n

def lm (n : ℕ) (e : Edge) (v : ℕ → Point) :=
  e.1.1 * pack (fun i => (v i).2) n +
  (e.2.1 * e.1.2) * pack (fun _ => 1) n + e.2.2 * pack (fun i => (v i).1) n

/-- The same terms, with the point fixed. -/
def rp (n : ℕ) (v : ℕ → Edge) (p : Point) :=
  pack (fun i => (v i).1.1 * (v i).2.2) n +
  p.2 * pack (fun i => (v i).2.1) n + p.1 * pack (fun i => (v i).1.2) n

def rm (n : ℕ) (v : ℕ → Edge) (p : Point) :=
  p.2 * pack (fun i => (v i).1.1) n +
  pack (fun i => (v i).2.1 * (v i).1.2) n + p.1 * pack (fun i => (v i).2.2) n

theorem lp_eq (n : ℕ) (e : Edge) (v : ℕ → Point) :
    lp n e v = pack (fun i => pos e (v i)) n := by
  simp only [lp, mul, add]
  apply congr
  intros
  unfold pos
  ring

theorem lm_eq (n : ℕ) (e : Edge) (v : ℕ → Point) :
    lm n e v = pack (fun i => neg e (v i)) n := by
  simp only [lm, mul, add]
  apply congr
  intros
  unfold neg
  ring

theorem rp_eq (n : ℕ) (v : ℕ → Edge) (p : Point) :
    rp n v p = pack (fun i => pos (v i) p) n := by
  simp only [rp, mul, add]
  apply congr
  intros
  unfold pos
  ring

theorem rm_eq (n : ℕ) (v : ℕ → Edge) (p : Point) :
    rm n v p = pack (fun i => neg (v i) p) n := by
  simp only [rm, mul, add]
  apply congr
  intros
  unfold neg
  ring

lemma small {n : ℕ} (hn : n ≤ 1024) (a b c : Point)
    (ha : inside n a) (hb : inside n b) (hc : inside n c) :
    pos (a,b) c ≤ 3145728 ∧ neg (a,b) c ≤ 3145728 := by
  have t (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) : x*y ≤ 1048576 :=
    Nat.mul_le_mul (hx.trans hn) (hy.trans hn)
  obtain ⟨_, h₁, _, h₂⟩ := ha
  obtain ⟨_, h₃, _, h₄⟩ := hb
  obtain ⟨_, h₅, _, h₆⟩ := hc
  have := t _ _ h₁ h₄
  have := t _ _ h₃ h₆
  have := t _ _ h₅ h₂
  have := t _ _ h₁ h₆
  have := t _ _ h₃ h₂
  have := t _ _ h₅ h₄
  simp only [pos, neg]
  omega

def side (n a b c d : ℕ) :=
  (gt n a b &&& gt n c d) ||| (gt n b a &&& gt n d c)

theorem side_bit {n i : ℕ} {a b c d : ℕ → ℕ}
    (h : ∀ j < n, a j ≤ 3145728 ∧ b j ≤ 3145728)
    (q : ∀ j < n, c j ≤ 3145728 ∧ d j ≤ 3145728)
    (hi : i < n)
    (v : (side n (pack a n) (pack b n) (pack c n) (pack d n)).testBit (bit i) = true) :
    0 < ((a i : ℤ) - b i) * ((c i : ℤ) - d i) := by
  have ha : ∀ j < n, a j < 8388608 := fun j hj => lt_of_le_of_lt (h j hj).1 (by decide)
  have hb : ∀ j < n, b j < 8388608 := fun j hj => lt_of_le_of_lt (h j hj).2 (by decide)
  have hc : ∀ j < n, c j < 8388608 := fun j hj => lt_of_le_of_lt (q j hj).1 (by decide)
  have hd : ∀ j < n, d j < 8388608 := fun j hj => lt_of_le_of_lt (q j hj).2 (by decide)
  rw [side, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, gt_bit ha hb hi, gt_bit hc hd hi, gt_bit hb ha hi,
    gt_bit hd hc hi] at v
  rcases v with ⟨f, g⟩ | ⟨f, g⟩
  · exact mul_pos (by omega) (by omega)
  · exact mul_pos_of_neg_of_neg (by omega) (by omega)

theorem direction_bit {n i : ℕ} {e : Edge} {v : ℕ → Edge}
    (h : ∀ j < n, pos e (v j).1 ≤ 3145728 ∧ neg e (v j).1 ≤ 3145728)
    (q : ∀ j < n, pos e (v j).2 ≤ 3145728 ∧ neg e (v j).2 ≤ 3145728)
    (hi : i < n)
    (w : (diff n
      (pack (fun j => pos e (v j).2) n + pack (fun j => neg e (v j).1) n)
      (pack (fun j => pos e (v j).1) n + pack (fun j => neg e (v j).2) n)).testBit
        (bit i) = true) : cross e (v i) ≠ 0 := by
  have sm (j : ℕ) (hj : j < n) : pos e (v j).2 + neg e (v j).1 < 8388608 := by
    have := h j hj
    have := q j hj
    omega
  have sn (j : ℕ) (hj : j < n) : pos e (v j).1 + neg e (v j).2 < 8388608 := by
    have := h j hj
    have := q j hj
    omega
  rw [add, add, diff_bit (f := fun j => pos e (v j).2 + neg e (v j).1)
    (g := fun j => pos e (v j).1 + neg e (v j).2) sm sn hi] at w
  rw [cross_eq, turn_eq, turn_eq]
  omega

def row (n : ℕ) (v : ℕ → Edge) (i : ℕ) : Bool :=
  let e := v i
  let a := lp n e (fun j => (v j).1)
  let b := lm n e (fun j => (v j).1)
  let c := lp n e (fun j => (v j).2)
  let d := lm n e (fun j => (v j).2)
  let cx := diff n (e.1.1 * pack (fun _ => 1) n) (pack (fun j => (v j).1.1) n)
  let cy := diff n (e.1.2 * pack (fun _ => 1) n) (pack (fun j => (v j).1.2) n)
  let det := diff n (c+b) (a+d)
  let sep := side n a b c d ||| side n (rp n v e.1) (rm n v e.1) (rp n v e.2) (rm n v e.2)
  all n (mark i ||| ((cx &&& cy &&& det) &&&
    (sep ||| mark ((i+1)%n) ||| mark ((i+n-1)%n))))

lemma row_sound {n : ℕ} {p : ℕ → Point}
    (hu : n ≤ 1024) (hb : ∀ i < n, inside n (p i))
    {i j : ℕ} (hi : i < n) (hj : j < n) (ne : i < j)
    (hr : row n (edge n p) i = true) : proper (edge n p i) (edge n p j) := by
  let v := edge n p
  have hpos : 0 < n := by omega
  have a (l : ℕ) (hl : l < n) : inside n (v l).1 := hb l hl
  have b (l : ℕ) (_ : l < n) : inside n (v l).2 := hb _ (Nat.mod_lt _ hpos)
  have hx (l : ℕ) (hl : l < n) : (v l).1.1 < 8388608 :=
    lt_of_le_of_lt ((a l hl).2.1.trans hu) (by decide)
  have hy (l : ℕ) (hl : l < n) : (v l).1.2 < 8388608 :=
    lt_of_le_of_lt ((a l hl).2.2.2.trans hu) (by decide)
  change row n v i = true at hr
  unfold row at hr
  have w := all_bit hj hr
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    mark_bit, mul, Nat.mul_one, lp_eq, lm_eq, rp_eq, rm_eq] at w
  rcases w with e | ⟨⟨⟨xx, yy⟩, dd⟩, se⟩
  · omega
  refine ⟨(diff_bit (f := fun _ => (v i).1.1) (g := fun j => (v j).1.1)
      (fun _ _ => hx i hi) hx hj).mp xx,
    (diff_bit (f := fun _ => (v i).1.2) (g := fun j => (v j).1.2)
      (fun _ _ => hy i hi) hy hj).mp yy, ?_, ?_⟩
  · exact direction_bit (v := v) (e := v i)
      (fun l hl => small hu _ _ _ (a i hi) (b i hi) (a l hl))
      (fun l hl => small hu _ _ _ (a i hi) (b i hi) (b l hl)) hj dd
  rcases se with ((left | right) | next) | prev
  · right; right; left
    rw [turn_eq, turn_eq]
    exact side_bit (fun l hl => small hu _ _ _ (a i hi) (b i hi) (a l hl))
      (fun l hl => small hu _ _ _ (a i hi) (b i hi) (b l hl)) hj left
  · right; right; right
    rw [turn_eq, turn_eq]
    exact side_bit (fun l hl => small hu _ _ _ (a l hl) (b l hl) (a i hi))
      (fun l hl => small hu _ _ _ (a l hl) (b l hl) (b i hi)) hj right
  · exact Or.inl (congrArg p next)
  · right; left
    have prev' : (j+1)%n = i := by
      rw [← prev, Nat.mod_add_mod, show i+n-1+1 = i+n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    exact congrArg p prev'

def verify (n : ℕ) (p : ℕ → Point) : Bool :=
  let is := List.range n
  is.all (fun i => decide (1 ≤ (p i).1) && decide ((p i).1 ≤ n) &&
    decide (1 ≤ (p i).2) && decide ((p i).2 ≤ n)) &&
  is.all (row n (edge n p)) &&
    ((is.map (fun i => weight (edge n p i))).sum == goal n)

theorem sound {n : ℕ} {p : ℕ → Point} (hn : 22 < n) (hu : n ≤ 1024)
    (h : verify n p = true) : Attains n := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  have hb : ∀ i < n, inside n (p i) := by
    intro i hi
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h.1.1 i hi
    exact ⟨a,b,c,d⟩
  refine of_edges (p := p) hb (fun i hi j hj e => row_sound hu hb hi hj e (h.1.2 i hi)) ?_ hn
  simpa [List.toFinset_range, h.2] using
    (List.sum_toFinset (fun i => weight (edge n p i)) (List.nodup_range (n := n))).trans h.2

end OeisA288249.Packed

/- inlined OeisA288249.Decode -/
/-!
A code supplies a candidate cycle. The soundness argument checks the
expanded coordinates directly, so arbitrary natural numbers are safe inputs.
-/
namespace OeisA288249.Packed

/-- Translate a pair of ten-bit coordinates along the diagonal. -/
def move (v d sign : ℕ) := if sign == 0 then v + 1025*d else v - 1025*d

/-- The low four bits select a displacement, a repeated double step (14)
or an explicit point (15). The most recent point is low in the accumulator. -/
def expand : ℕ → ℕ → ℕ → ℕ
  | 0, _, w => w
  | t+1, code, w =>
    if code == 0 then w else
    let c := code % 16
    let u := code >>> 4
    let a := (w >>> 20) % 1048576
    if c == 15 then expand t (u >>> 20) ((w <<< 20) + u % 1048576)
    else if c == 14 then
      let s := u % 2
      let rest := if u % 128 < 2 then u >>> 7 else code - 32
      expand t rest ((w <<< 40) + (move a 1 s <<< 20) + move (w % 1048576) 3 s)
    else
      let d := if c / 2 == 1 then 3 else if c / 2 == 2 then 2 else c / 2 + 1
      expand t u ((w <<< 20) + move a d (c % 2))

def atIndex (n w i : ℕ) : Point :=
  let v := w >>> (20 * (n-1-i))
  (v % 1024, (v >>> 10) % 1024)

def cycle (n code : ℕ) := verify n (atIndex n (expand n code 0))

theorem attain {n code : ℕ} (hn : 22 < n) (hu : n ≤ 1024) (h : cycle n code = true) :
    Attains n := sound hn hu h

end OeisA288249.Packed

/- inlined OeisA288249.Progression -/
namespace OeisA288249

/-- All orders of a given residue starting at `a`. -/
def Progression (a : ℕ) := ∀ k : ℕ, Attains (a+24*k)

def batch : ℕ → List ℕ → Bool
  | _, [] => true
  | a, w :: ws => Packed.cycle a w && batch (a+24) ws

theorem prepend {a : ℕ} {ws : List ℕ} (ha : 22 < a)
    (hu : a+24*ws.length ≤ 1024) (hc : batch a ws = true) :
    Progression (a+24*ws.length) → Progression a := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, Nat.mul_succ] at hu ⊢
    rw [batch, Bool.and_eq_true] at hc
    intro h k
    cases k with
    | zero => simpa using Packed.attain ha (by omega) hc.1
    | succ k =>
      have h' : Progression (a+24+24*ws.length) := by
        rwa [show a+24+24*ws.length = a+(24*ws.length+24) by omega]
      rw [show a+24*(k+1) = a+24+24*k by omega]
      exact ih (a := a+24) (by omega) (by omega) hc.2 h' k

end OeisA288249

/- inlined OeisA288249.Family -/
namespace OeisA288249.Family

def frame : A := ⟨2,3,0,0⟩

def check (n : ℕ) (bs : List Block) : Bool :=
  let ls := link frame bs
  decide (first frame bs = frame) && locally n ls && totals n ls

/-- A finite certificate establishes an infinite family. -/
theorem progression {n : ℕ} {bs : List Block} (hn : 22 < n)
    (hp : pairs (link frame bs) = true) (h : check n bs = true) : Progression n := by
  intro k
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨start, shape⟩, total⟩ := h
  have w := link_walk shape k
  rw [start] at w
  obtain ⟨hbox,hgood⟩ := locally_sound shape hp k
  obtain ⟨len,area⟩ := totals_sound total k
  exact of_walk (by omega) w len hbox hgood area

end OeisA288249.Family

/- inlined OeisA288249.Initial -/
/-!
Each hexadecimal numeral represents the complete cycle of the indicated
order. See Decode.lean for the encoding. The small examples at 23 and 24
come from Tom Sirgedas via Deldor14, those at 25 through 32 from winsid96.
-/
namespace OeisA288249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take25 : Progression 313 → Progression 25 :=
  prepend (a := 25) (ws := [
    0x6001f06417f05c19f00418f00803f1d01405fa00340ef30200bf04413f04012f0205015f01c07f0580ff02c09f0480cfa01806f00c02f, -- n = 25
    0xc001f0c42ff0bc31f00430f00803f51505015f17108021f0280af0a42af107822f08c26f09828f09c29f0581ef17510b42ef4a02064a0300cf06c1af0901ff0741bf0b023f07c1cf005413f060405c16f01405f00c02f, -- n = 49
    0x12001f12447f11c49f00448f301004f01406f0d036f0902bf0b832f04c21f0982df0c434f0d437f5131719511046f0404011f10c43f08460a08042806017f0ac29f0e831fa0a828f09c24f04805f020a026f131d30b02cf159507c1efa020a0600bc2ff008c23f01807f00c02f, -- n = 73
    0x18001f1845ff17c61f00460f301004f5901c08f703c10f0dc39f0ec3ef0682df0e43df0f03ff0f440f13453f0e03af191b1717107c2e0bde0c835e410940139804210bc1808027d5c340d3c41f3889625f88ae2bfd02e609424f15052f10037f06c05f00fc3bf1404df14c51f480c06080800c02efb508821f0c431f01807f00c02f, -- n = 97
    0x78007c791dfc771e7c011e3cc04013c0501bc5f3883e15457f0701df17c61f08838f1705ff18062f19869f11645ef1b070f71711a46bf11c874f08021f1d876f060dc36f1c06ef1885bf1a866f08405f1b46af018c60fc019c65f0206005cc02b83b0e7c2308bc1f08c237889c27788b02c78b86c1afa00e639f83060103002e602012449f0200e83af01807f00c02f, -- n = 121
    0x24001f2448ff23c91f00490f301004f01406f17d226323232262388e7e322610845e4290fe2368e5e3b8f7e12889e3a0f3e3c0f9e3f103ee245119e1204be4711de0c21885e4410de408fde3e0f1e1300bf80390dbe3d0ede41003f8fbe04101010041002b847117c2709bc6f4898b8988d435788420fa04411fa05010100407850103002e80201685af01c08f01807f00c02f, -- n = 145
    0x15000f95253f94e54f802547980802780a0378de71719191317191317122c8df191309c28f2749ff12148af23c93f0ac50f23091f24094f25899f71288a4f0a82bf298a6f0613c4ef2809ef26496f25090f0b005fc022885f2488ef208025c95f060208060208080606019c298a3e16859e17ac41f38b898b898c8b890441789c26fa05014fa050101304c784010304002e60601a469f01785ef01c08f01807f00c02f, -- n = 169
    0x30001f304bff2fcc1f004c0f301004f01406f1bd2217a44c5c5c5c4c5c270a3c9c27bca2297c49626fca72afc31173ca42a7ca82b3dc4a128fc42f389745e786018f97c5f7830b62d784e2bcadf0611c46f27c9df2b0a8f0c805f2a4a4f026c96f2a8a6f294a2f6020606060208009d003386017bc330cbd6cc6c44f48d898c8b8b89244978b22c78b42cfa0205014fa004e2b8aef0c0806060802080a0201d876f019465f01807f00c02f, -- n = 193
    0xd8007cd935fcd7367c01363cc04013c0501bc8f38b898c88de9190b82ff2d4b7f12d0b9f2fcc3f0dc68f2f0c1f300c4f2e8bdf2d8b8f10bce2691a9e1b06fe6b1ade0c338cde138c7317c5314bcb82dbcbd2ebcc4303c38017cc12f3c0b92d3cc22fbe0200674010303010e1b46bf0e438f51b1391d475f10bce2e20fa442f14651f898b896659f8cc32fa0205e187a004e318c6f02ecbbf0208020298a6f020c06022489f0201e078f0a01a469f01c08f01807f00c02f, -- n = 217
    0x1e000f9e277f9de78f802787980802780a03793e9107ce3221fa464300c7cbe303ccf353c3e1cfccc34bc4ca33bcd135bcc431fdc4c644cb337c45f1d275f8781ef9dc777810e438f88e364d7f08020615855f304bff31cc4f0338caf354d0f0f405f348ccf350cff80800dd00c00ba00970f03b787e1f78e83a7a8aa2a785eb117d2322e20f8ac2b3c4c5c4bc2f3c711c3c0310cbd0057401a669f8604002e80202bcaff02060a02025c97f020c83f01807f00c02f, -- n = 241
    0x84003e84a0fe83a13e00a11e602009e0280de57a441f38c88de9190d837f358d8f39cecf1107ff390eaf1388e6f3a4eef370dff7107c709c7e22f90140fc4210fd0641bc087e1f7c471e277f802e61805ff364d7f37cdcf0398e2f3b4e8f10c05f3a8e4f3b0e7f808019d00c00ba00a710841788a227900407a8be2f785eb11bd2262e26322625f17de262e26a1a9e3e8f9e01b871e802ba0280e5397c200174004e304c1f020602c4b1f020298a6f023c8ff01807f00c02f, -- n = 265
    0x120007d2147fd1f487c01483cc04013c0501bcaf38b8c885e711fce262e2e32262e362e2e26287221e21087e8b231e88a2be2311de8a22fe80215e628d239e2288de8f23de1846919e800b886c1afc11945bd0941fc118453d0540bc47017e808180820181808180773004e80606029c4891fe2408fe579c5c4c6441f3885e350d4f17131717131d13f0fcf2308bf410c44f46d1bf0701df005c86219e00b980173030604004e35cd7f0324c9f02060602ccb3f01807f00c02f -- n = 289
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take313 : Progression 457 → Progression 313 :=
  prepend (a := 313) (ws := [
    0x9c003e9ca6fe9ba73e00a71e602009e0280de5f9c5c6443f3895e917191317131b171713149928f12049f4b930f4a52df1309af4b12ff46122f314c934f12c4cf4d936f0c26498f4005c43b0ebe098a5de90a3fe098259e8ea35e2680bf400b98082018200a73006e8060602dc4e937e2709be5f9c5c4c6442f3885e398e6f107ce2e2632288a23e4c12fe824895e99a67e00b924493c0273040103010200807808e3a4e9f036cdbf0206060308c2f01c08f01807f00c02f, -- n = 313
    0x54001f5454ff53d51f00550f301004f01406f33ce2e322279c4bf48b8c898b883eb17171314f940f1384ff51948f50545f148a6f51147f4c13af315294cf14452f5394ef0c294a4f4005c4400ffe0a4a8de9ca6fe0a4289e9aa65e2980bf401398082018200b73008e80606031c5494fe2a0a7e679c5c4c6443f3885e3e0f8f13191317131d149926f290a3f413c50f52d4bf005c9e279e01b9801730301022689f808e3ecfbf03b4edf0206060344d1f01c08f01807f00c02f, -- n = 337
    0xb4003eb4acfeb3ad3e00ad1e602009e0280de6f9c5c6445f3899e91719107ce20fac5c5c4c556563c54157d5e583d59577c582cbd5c57fd4854bcc562593c57163d6659bc30b12c3d0017111444f82c2af7aa2a7f82c0ae7a9aa578b202fd004e6005d00c10063980574030301ae2d4b3f16859f37ce2e26322279c42f214857898a44917898b898a689a78a7c9f796057fa0aa2b7ac6b1f802e55154f00dcc013981801724a92f808e4350df03fcfff0206060380e0f01c08f01807f00c02f, -- n = 361
    0xc0003ec0affebfb03e00b01e602009e0280de779c5c6446f389be91719107ce217ac5c5c4c56e5c3c5a16fd765e3d715d7c5e2fbd745dfd605abcc57a5f3c5d17bd7e5fbc30bd2f3d0017112849f82f2bb7ad2b3f82f0ba7acab178be02fd006e6005d00c1006b980674030301ce304bff1805ff3bce2e263222f9c42f2388e7898a689a7898b898a92a4f8aa6a9f9785dfa0b62e7af6bdf802e5b16cf011cc013981802726e9bf808e47d1ff044511f02060603bceff01c08f01807f00c02f, -- n = 385
    0x198007d9965fd97667c01663cc04013c0501bcff38b8c8a7e710bd22e3220f9c43f58b8b898b0cc478c030fb1cc87b12c6f8c8657b18c7faf0c1798b24ca78c6327b2ccb786192647a002e22789df06458ef6057ff06418cf5f57af19405fa011cc00ba018200273026e8060603dc66997e330cbe7f9c5c4c6446f24290f8b887e717107d22b42d1e6418fe8308c5ec9b27e00b984613c057302ccb3781030102a8aa784012e49124f02060603f8fef01c08f01807f00c02f, -- n = 409
    0x1b0007db16bfdaf6c7c016c3cc04013c0501bd0f38b8c8a9e710fd22e322179c43f58b8b898b3cd078cc33fb4cd47b42d2f8d46b7b48d3fb20cd798b54d678d2357b5cd77861aa6a7a002e22a0a7f06a5a6f66597f06a1a4f65592f1ac05fa011cc013a018200373028e80606041c6c9afe360d7e879c5c4c6447f26699f8b889e7171315d575f160180f350d3f419c68f6adabf005cce339e02b98017401030102d2b4f84012e4d936f02060604350df01c08f01807f00c02f -- n = 433
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take457 : Progression 553 → Progression 457 :=
  prepend (a := 457) (ws := [
    0x1c8007dc971fdc7727c01723cc04013c0501bd1f38b8c8abe7113d22e322179c44f58b8b898b6cdc78d836fb7ce07b72def8e0717b78dffb50d9798b84e278de387b8ce37861c2707a002e22c8b1f0705bef6c5aff0701bcf6b5aaf1c405fa015cc013a01820047302ae80606045c729c7e390e3e8f9c5c4c6448f28aa2f8b887e9131713162188f165595f380dff41b46ef70dc3f005cda369e033980373030102f8be784012e52148f02060604711cf01c08f01807f00c02f, -- n = 457
    0x1e0007de177fddf787c01783cc04013c0501bd3f3883e719177ce2e2e3223f9c5c3717c644c751dbdd575fc5bd70bdc772fc793b3dc4727dc8733dce747dc5da773c781e7dde77bc18eb3abdd875bdd173bdcc723c7a017f01c26f7dca71bc8201cf737c18077403030303ae806005cc09b8ef3b7c7b1ebd3f3883e71319117ca92a5e262bfaffe2e2e2e262d334de751d3e83b0efe814040e83a1e1403398181820057304c17816e55555f020604d936f04b12cf01c08f01807f00c02f, -- n = 481
    0x1f8007df97dfdf77e7c017e3cc04013c0501bd4f3883e71917fce2e2e322479c5db777c644c7b1f3ded7bfc5d576bddf78fc7f3e3ddc787de0793de67a7dc5f27d3c7e1ffdf67dbc18f73dbdf07bbde979bde4783c80017f01da757de277bc8201e7797c18087403030303ee806005cc0a38fb3e7c81203d4f3883e7131911bcb22c9e262c8b23e2e2e2e262ddb77e7b1ebe83e0fbe814040f43d1e1403b98181820067328ca7816e59d67f0206051545f04ed3bf01c08f01807f00c02f, -- n = 505
    0x210007e1183fe0f847c01843cc04013c0501bd5f3883e719187ce2e2e3224f9c5f37d7c644c8120be0581fc5ed7cbdf77efc85413df47e7df87f3dfe807dc60a833c84217e0e83bc190340be0881be017fbdfc7e3c86017f01f27b7dfa7dbc8201ff7f7c180974030303042e806005cc0ab907417c8721bd5f3883e7131911fcbb2ede262d1b47e2e2e2e262e83a1e81203e841107e81404100401e140439818182007734cd37816e5e579f0206055154f05294af01c08f01807f00c02f -- n = 529
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take553 : Progression 625 → Progression 553 :=
  prepend (a := 553) (ws := [
    0x228007e2989fe278a7c018a3cc04013c0501bd6f3883e71918fce2e2e322579c60b837c644c87223e1d87fc60582be0f84fc8b443e0c847e10853e16867dc622893c8a22fe2689bc190f43be2087be1985be14843c8c017f020a817e1283bc820217857c180a74030303046e806005cc0b3913447c8d233d6f3883e71319123cc4311e262dab6be2e2e2e262f2bcbe8721be844113e8140410c431e1404b98181820087370dc7816e62d8bf0206058d63f056559f01c08f01807f00c02f, -- n = 553
    0x240007e418ffe3f907c01903cc04013c0501bd7f3883e719197ce2e2e3225f9c623897c644c8d23be358dfc61d88be278afc91473e248a7e288b3e2e8c7dc63a8f3c90247e3e8fbc191b46be388dbe318bbe2c8a3c92017f0222877e2a89bc82022f8b7c180b7403030304ae806005cc0bb91f477c9324bd7f3883e71319127ccd335e262e3b8fe2e2e2e262fd3f5e8d233e84711fe81404118461e1405398181820097394e57816e6759df020605c972f05a168f01c08f01807f00c02f, -- n = 577
    0x12c003f2ccaff2bcb3e00cb1e602009e0280dec7a441f38c8cfe919191712fce31dc7be322649929f26c9fe31ac75f1fc87e4ba51f1e483f20489f23493ee3294a9e4b12ff2b4ade0c93a4df2849df24c8df22481e4c00bf811d46bf2147de410123c8be0c05b98202020277403002e8061c95a53e4c931ecfa44c5c4c644af35ad6f898bb4ed7898b883e7184a12f49925f425095f40a02092248f0a025cc040c00ba00a73baeef816e6c1b0f0206060982f0205dd77f01c08f01807f00c02f -- n = 601
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend625 (h : Progression 625) : Progression 25 :=
  take25 (take313 (take457 (take553 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take26 : Progression 314 → Progression 26 :=
  prepend (a := 26) (ws := [
    0x6401f06818f0601af00419f00803f01004f0300df103811f04c15f5d505817f0280af4c4201c07f0340cf00440ef05012f01405f00c02f, -- n = 26
    0xc401f0c830f0c032f00431f00803f35105416f17190280af09827f06c21f08825f05c20f09026f10b42ff5b510b02df460a080a0340df00b82cf06418f0a423f07c1cf0781bf08c1df0701af4a4005013f01405f00c02f, -- n = 50
    0x49007c4a123c4812bc01127cc04013f42c0bbc0c037c340dbd42e0cbc260b7c13087c310d3c350dfdc42f08622f82209788e23f804e8082c06418f0ac29f0c02cf0b42af0e031f0a828f09c24f04805f060a026f13109425f10bc2ff3910f83ef06c1af4020a00ec3bf00cc33f008c23f01807f00c02f, -- n = 74
    0x30803e310c1e300c5e008c3e602009ea6ae227ac0f043c4c13bc1b0b7f44d13fc5014fc5215bc57177c4e143edc45c17bd281818281904711fc2010047f008027d44c5c6c41f5889425788a82a785a1678bc2e78a626f8b62c78b42bf89e24f8ac29783402f8ba2df808e60200c830f0701bf0b82ef01807f00c02f, -- n = 98
    0x79007c7a1e3c781ebc011e7cc04013c0501bc5f4883e15858f0701df17c61f08838f1705ff18062f19869f11645ef1b070f71711a46bf11cc75f08021f1dc77f080dc36f1c06ef1885bf1a866f08405f1b46af018c60fc819c65f00dd002b83b0e7c2308bec41f08c23786619789c27789e27f8b86c1afa0100e238f8306006e802012449f00f43df01807f00c02f, -- n = 122
    0x48803e49121e48125e00923e602009e0280de2fa4644c74644711cfc4c1f083c8020bc7b1fbc46a1bfc751e7c26113c721dfc761ebc1f3891646f84812f91e47f83010108220790640f8fc3df8ee39784a02fa0de3578f03a78f23af900fe3ef840601040400ae12046f09c26f510fc298a7e20fb44c46b1afc54400ffd820087d008085217c07c1f3c08180273002e15856f01807f00c02f, -- n = 146
    0xa9007caa2a3ca82abc012a7cc04013c0501bc6f3883e919107d63224591be322613851e4e93fe242915e47927e158a1e46123e48129e4b133f225194be15057e5394fe102789de5013de4c92de4a121e1600bf804510be4911de41004b92be101400ba020017300ce14c51f0b42cf17d22348d3e20f8791e7c5c48721fc644e137d0280a7d03008098263c200373004e6019c67f01807f00c02f, -- n = 170
    0x18200f98460798061780260f980802780a0378be7107d2237a44c6c5c5c4c4ae2c3c2a0afcb62e3cb12d7c2e17bcb42dfca02abdc4bb2f7c2d0bbcbf2ffc0bd2efc5d173d0017108c22f81725b795253f81705a794a51785e02fd002e8019d000b980570c22ff86017f8be710bc3f8ffe22fa449e27bc5c16fd02b0b3d00ba2ebc01715856781050101304c7802e1f87ef01d074f01807f00c02f, -- n = 194
    0xd9007cda363cd836bc01367cc04013c0501bc7f38b8c88be919107c5996be2e2e26263191e18063e671a1e6499be1a0d5e6619fe5c185ee2699abe19869e6b9afe06a9a7e348d1e800b884e137c0d133bcc12ffc0d0333cbd2ebc35017e82001740400ae8060601dc370d9e1b06bea23f9c5c4c6442f13c4f7883e9107c5b96fe340cfe818865e80691a5e00b8c4313c01716c5b78103002e284a1f020606021c87f01807f00c02f, -- n = 218
    0x3c401f3c8f0f3c0f2f004f1f301004f01406f23ce2e322e2379c6441f48d8b8b8989bc70786c1bf9cc7479c272f8743b79c873f9a06d7b89d676f8721d79de77f81da75f8ea3a7a002e216057f03a4e6f364d7f03a0e4f354d2f0ec05fa0208005d00c033982018180870f43c78781dfa891e71713171910bc58963e2e263220f8cc333c741cfd0370e3d00ea3abc0171b86e7804e32ccbf0206080202d0b4f06020606025896f01807f00c02f, -- n = 242
    0x84803e85211e84215e00a13e602009e0280de4f9c5c64645c48f3883e9131b17171313d8f8f0f03df3f900f3e4fdf10082f3f0fff3a0f2f7140d05f0fc40f41d07f041503f20480f4005c4310c3e0809fde789dfe0801f9e769d5e2080bf400ba00173010e608080606025c43109e21083ea24f9c5c4c5c4c5c43f18a62f8b885e384e1f2007ff40f43ef4040902f005c7a1e9e01b8e0383c2002719064783002e6060294a5f01807f00c02f, -- n = 266
    0x48401f48920f48122f00521f301004f01406f27d220fa44ef3883e9171b171713143910f10843f45918f44515f1188ef45117f4010af7146d1df11446f47d1ff04751bf2348cf4005c4368d9e08ca2de84a0fe08c229e82a05e2380bf4040c1000b980e74002e8025c4891fe2408fe57a441f4883eb10bc6b1ade262e36262e27e1f9e46117e821889e808d235e00b90c433c017301040401da76f806e364d9f0328caf0202ecbbf0202c0b0f01807f00c02f -- n = 290
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take314 : Progression 386 → Progression 314 :=
  prepend (a := 314) (ws := [
    0x27200fa749c7a709d78029cf980802780a03795e9107d22879c41f48b898d8b8b898a4c94789024fa5c987a5296f8984d7a5897fa30917b8a669af896267a6e9bf826a99f9324c7a002e21dc76f04c52ef4851ff04c12cf4751af13405fa005cc1000b981074002e8029c4e937e2709be5fa441f4885eb10bc741d1e2632281205e262e288a23e4c12fe824895e8099265e00b924493c0273010401030200807806e3acebf0370dcf020328caf0202fcbff01807f00c02f, -- n = 314
    0x151007d52543d5054bc01547cc04013c0501bcbf4883e914bce20fa44c5c4c6c5c5c4c53e503c4e13fd46523d41517c5229bd4451fd304ebdc54b537c5114bd4f53fc14d52fca5293d001711024078292a37a729bf8290a27a6a9978a602fd002e60208005cc093a00174016e2a4a7f15053f33d220fa443f5885e3e8faf13143d0ff145d17f131d14a529f290a3f413c50f405294af005c9e279e0139801740103010224897806e3f4fdf03b8eef020364d9f020338cef01807f00c02f, -- n = 338
    0x5a401f5a968f5a16af00569f301004f01406f33d220fa454f3883e91317107d62e2e262ab2b1e2a0abeaf2c1eacabbe2c165eae2bfea42a5ee2b1acbe2b8b1eb3acfe0b2ac7e58961e800b888b22bc16157bd5153fc160573d4d52bc59017e802730104002e6051d000ba00c716a59f8b42cf9be9107d2227ac42f218867898a4290f8a58967898e8a7c9f796057fa0aa2b7a02c4b17802e55154f00dcc00ba00818017248927806e43d0ff040100f0203a0e8f020374ddf01807f00c02f -- n = 362
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend386 (h : Progression 386) : Progression 26 :=
  take26 (take314 h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take27 : Progression 315 → Progression 27 :=
  prepend (a := 27) (ws := [
    0x6801f06c19f0641bf0041af00803f01004f01405f03813f01c08f0300ef04c17f503c11f006018f0280bf05c16f05012f0440df0480ff03407f101806f05815f04010f02009f00c02f, -- n = 27
    0xc801f0cc31f0c433f00432f00803f351d153913190380ef0b02df0a42bf0601cf0641df08424f0a82cf09429f510bc30f48020803c0ff08c22f009823f06c19f0b826f0781bf06818f400801ff64005414f01405f00c02f, -- n = 51
    0x12801f12c49f1244bf0044af301004f715b02c0cf0ac2df05822f90b02ef0b831f0bc32f0e03ff0b42ff571d5159111848f424a262a0280bf51d10f43df511445f0808420f10c41f0fc3cf0c429f0f038f0c82bf05405fc0600dc35f40409824f1950a028f06819f20a00a82af01807f00c02f, -- n = 75
    0x62007c63187c6118fc0118bcc04013d6441f38ec9a9ac8988a62af82c0bf8b82f78b22e78381778aa2cf8b42ef8862778ba2ff80c0307830130a228fa12304010201806f86619fab898b898d989e27fa8ae2bf8305a16789c2678be2df89821f83602f8b62b78bc2d78ac29f9015623002e840c42ff150781df0c832f01807f00c02f, -- n = 99
    0x7a007c7b1e7c791efc011ebcc04013c0501bc2f38c883e9131b0641af18864f08839f17c62f18c65f41b070f19869f1c476fd171711cc75f08422f1e078f0e438f1d874f1d473f1c86ff1a461f1c06cf08c05f1b468f1d072f0e037f6005d000ba01802707c1e784811f9887a1ef8b89889a26f8d8988c030786e1b78ee3bf830100ce33f8340dfa006e608020800ec3bf01807f00c02f, -- n = 123
    0x24801f24c91f24493f00492f301004f01406f1bd22e323220fac23093c7a1f3c28117c771ebc7b1f7d084223c7e207c8923bf45c5c48b237c270a3c90243c45113c8e233c8d22fc8a21fc811e7c88213c29017c85203c8c22bc4410fd8027404030400ce12046f0a829f0bc280a1e262e2e20f86d1b7c4310bc8f23fc180830037301030104002e14c53f01807f00c02f, -- n = 147
    0x15400f95654f95255f802557980802780a0378de910bd2322636244917e32262613851e50145e4c137e24411be47927e158a1e46123e48129e625214de15057e54151e042789de51943e4a121e1600bec046911e4911de4d931e0ba0097257c28082020027400ce15453f0b42cf14451f511fc360d9e20fb448621bc4e137d0280a7f0200809625bc0373008e1ac6bf01807f00c02f, -- n = 171
    0x61003e61983e60987e00985e602009e0280de3fa442f4885e71b0a029f2749ff1270a1f29cabf0c45cf290a9f2a0acf288a5f278a0f113c5e17de18063e60181e042d8b5e1b8af2b7c4711bca027bca528bcac2a3c32017ca9293c0a1273caa29be8180274004e801dc308bfe19865e2e8bbeb6300c1e22fa442f4891c4778b89344d78b42cfa05215788e2b8aef028ca3f0206020a02022088f0201e87af02018c63f01807f00c02f, -- n = 195
    0x36801f36cd9f364dbf004daf301004f01406f27d220f9c6443f4889eb0d436f308c4f0e869f2fcc2f30cc5f4330d0f318c9f344d6fd1717134cd5f0e43af360d8f1a468f358d4f354d3f348cff324c1f340ccf0ec05f334c8f350d2f1a067f6015d001ba0180174012e1b06af0f03bf1bc40101e26246119e2e2624d937e2632258963e338cde6b9afe0c041801ba80820037304002e802020c83f01807f00c02f, -- n = 219
    0x3c801f3ccf1f3c4f3f004f2f301004f01406f27ce20f9c6447f3898d8681af99a67f899868f9ae6df87a3a79a86cf9b06e79a46af99c687889e3b0eef0f03df3c0f0f021cc72f0dc6f9bbe2e8b9e6819de6a9a5e6e1b1e1f00be6c9a9e068999e6d1adf4040c03ba0180173012e1e477f0fc3ef1d475f51b13b20481f10fce26322e21f8b22cbc644c4cb32fc721c7d0350dbc471bc6f781a669f8403006e2d4b5f02060280a0f026098f02021084f01ec7bf01807f00c02f, -- n = 243
    0x42801f42d09f4250bf0050af301004f01406f2bd22e322579c5c64644e63a3c644f43dbc3d0fbc4ea3b7cfe403ce93c3cf63ebc4420fcf33e3cfa3f7d44c50441bc40107d08423c106413c82207d00f93dfc66197cf13bfcee3afc81003efcf73cfced3abc41017e008202018180a740304014e21884f11444f10842f3b127ce2e2378c631bc5c5c41f1ca72f902407a0105060105040103010303006e324c9f02060202a0a8f022088f010c43f01c08f01807f00c02f, -- n = 267
    0x91003e91a43e90a47e00a45e602009e0280de5fa45c644af38c883e7191313f900f1914310ef10c44f140905f45918f40508f43912f1288ff42d10f44915f51314711ef11847f48120f04791cf2388df404450ff1c06ff42507f41903f2046113f43d0bf41502f11c05f8005d00c00ba0180a740304016e24890f12c4af1312449f133ce2e2278cf33fc5c4c6c5c4c4fa3ebc8d233d008283008282001730404010300ae348d2f02060202dcb7f01c08f01807f00c02f -- n = 291
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take315 : Progression 459 → Progression 315 :=
  prepend (a := 315) (ws := [
    0x4e801f4ed39f4e53bf0053af301004f01406f33d22e32277a44c646441f22c8c78c8a489378922578a348efa5c987a32907a4c9578a04dfa46947a5496fa898a689b789826fa709c7826c9a79344cfa025293f8f43cfa428ffa3c8df9026095fa4e91fa3a8d789a02fc004e8080208039d00c1006389e273c51143c4e13bcec4bf38b891e3a8eaf131d107c87a1fe4c931e8041418041410013980274008e3b4edf0206020318c6f0280a0f013c4ff01c08f01807f00c02f, -- n = 315
    0x54801f54d51f54553f00552f301004f01406f37d220fa44df38b898c883e910fce2ea9da7be290a7ea3a93e9b279e9fa87e2a14de9e283ea1a8de2a5a9dea4a97e298a9ea82a1e0a7299e52949e8180442107e0a528fe9ca6fea6291ea127fe9f275e2b00bea0a7de23a0017401030301ae8005d006b8aa2a3c5715bd44ef4883e91313a4e9f1717107d220f92649bca428fd05114bd4d537c20140503c04724a92f81060304012e3b0ecf020380e0f020354d5f015455f01c08f01807f00c02f, -- n = 339
    0xb5003eb5ad3eb4ad7e00ad5e602009e0280de77a44c5c644df38b8b883e7107d22279c5d553557c58167d5f587d4e553d5756fc5a2cbd54567d5b57bc56359bd6158fc5916bd685a3c166593cb12c3d030088e237c16257fd5153fd64583d5a55fd5654bc5c017d5955bc574002e6005cc0c0c06ba01808200e716a59f8ba2e79fe9171319107c7d9f7e2e2e2e20f9c6c4c53b4efcb02bfd057163d65597c20158563c0574040260987830304010e3f8fef02060802038ce3f016c5bf01c08f01807f00c02f, -- n = 363
    0x182007d83607d8160fc0160bcc04013c0501bd0f48c8a5e719191319131710bcaf2c1e322b62dde2d8b9e2b12cbebb2f1eb0ad1eb72e5e3117feb5ae1eb92ebea262be2fde2f0bfec0301e0bf2f9e5f17be80b8adfe4b92deb4acfeb32c7e40bc2e7eb7ad7eb2ac5e2f80bf001b98082008202018127404020e310c2f18c62f1318461f14bce23791244bc5c4c5c42f68aa8aa797a5e7a010506010504004e6005d800b98200a722a8af802e3e0f8f0304c1f01c08f01807f00c02f, -- n = 387
    0x33400fb36ccfb32cdf802cd7980802780a037a3e919153ce32322632262e21f9765e3c6458461bc6118bc57a5f7d8e643d79603d8662bc6832fd83623d8a637d44c59465bc64197d98663c196653cca327d018961fca1283d815ffd7e5efc819062fd8760fd7d5ebc65017e00473010401040403028e808045c6819de348d1e26338cfe29f9c47f2489278c8b883e9131d15a569f324c8f4020a0c020a0800dcc00ba008180818280a724e93f802e41d07f0334cdf01c08f01807f00c02f, -- n = 411
    0x6c801f6cdb1f6c5b3f005b2f301004f01406f47d22e322c79c5c646446f31cc878c8b38cf78ce3478b24cafb4cd47b22cc7b3cd178dc6bfb36d07b44d2fa898b58d778d435fb60d87835cd679ac6afa0342cff95855fb32cbfb2cc9f90350d1fb3ecdfb2ac978d602fc00ee8080606061d00c1008b8da363c6f1bbc6c1b3cec50f38b899e50541f156559f1717107cbc2f1e6a9a9e804141804141003b98081818037500ae51144f020602044511f0370dcf01b46df01c08f01807f00c02f -- n = 435
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take459 : Progression 555 → Progression 459 :=
  prepend (a := 459) (ws := [
    0x72801f72dc9f725cbf005caf301004f01406f4bd2262e322c7a441f4883e911fd6368dded9369e3b1c3ed7b65ed9b6be8de381edb373ee0b8dfa2e2e2e1b8be3a8edee4391e709c1ee3389ee2b87ee137fedcb63ee0379e3b80bedeb71ee2385e701bfec043a00174002e8061d00c04100938e6393c781dfd4f48b898c8a649978ab2acf883eb1315c571f1315f57df13162188f13164d93f37cdef71dc7f06020c1b86ff25d000ba001740102e8ba782d6b5f8105014ea02060802048120f038ce3f01807f00c02f, -- n = 459
    0x3c400fbc6f0fbc2f1f802f17980802780a037a7e913171916bd220fa441f4891eb1cc74f729ccf1f0edf71dcaf72dcdf4751d8f739d1f765defd1717176dddf1ec7cf781e0f3b4ecf779dcf775dbf769d7f745c9f761d4f1f405f755d0f771daf3b0ebf6025d000ba00174034e806020804dc791e1e3f0fbeafa45c4c644c544513c56b5afc41f5898b06c1f898b24c97898b3acef898b50d479d6757bbeeff8301060e83af94e8005d000ba001730cc3782fabef8105014e51d47f0206080204bd2ff03bceff01807f00c02f, -- n = 483
    0x3f400fbf6fcfbf2fdf802fd7980802780a037abe913171916fd220fa441f4893eb1ec7cf789e4f208f9f77de2f78de5f47b1f0f799e9f7c5f6fd171717cdf5f20482f7e1f8f3e4f8f7d9f4f7d5f3f7c9eff7a5e1f7c1ecf20c05f7b5e8f7d1f2f3e0f7f6029d000ba00174036e8060208055c7f1f9e42107ebfa45c4c6442f2b8ae78d8d898b2acaf898b4ed3f898b64d97898b7adef9ee7b7beefbf830f83ef906016e8005d000ba0027330cc78505016e57d5ff02060802050541f03ecfbf01807f00c02f, -- n = 507
    0x42400fc2708fc2309f803097980802780a037ade9131719177d220fa441f4895eb20482f7e9fcf22105f7ddfaf7edfdf481208f7fa01f8260efd1717182e0df21c88f84210f41504f83a0cf8360bf82a07f805f9f82204f22405f81600f8320af41103f602dd000ba0017403ae8060208059c85211e45113ec7a45c4c6443f2dcb778d8d898b4ed3f898b78de7898b8ee3f898ba4e97a06817c1f07f8310441f906018e8005d000ba0037354d578505016e5c571f02060802054150f041d07f01807f00c02f -- n = 531
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend555 (h : Progression 555) : Progression 27 :=
  take27 (take315 (take459 h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take29 : Progression 317 → Progression 29 :=
  prepend (a := 29) (ws := [
    0x7001f0741bf06c1df0041cf701004f01807f0401af01405f03010f304c15f0280bf04411f06819f06418f0480ff002c06f003c0cf05012f10340df06017f00380ef02009f00c02f, -- n = 29
    0xd001f0d433f0cc35f00434f301004f71506c1df1d0300df0b02ef08425f08826f03c17f310a82df0b830f0340ef0c832f0c404a04811f0741bf0c02cf03805f0a424f0bc2bf09823f0701af1b51507c1ff05414f0c431f40a028f0c006419f01807f00c02f, -- n = 53
    0x13001f1344bf12c4df0044cf301004f391317570300df0d036f0d437f0f03ff05c23f0e03cf0f440f11449f0d838fb517111848f2c080200ec3bf042c02c0cf5131b5b10e439f4008420f12046f11041f0fc3af1043df0e834f05805f11c45f08060208009824f06017f4009425f01807f00c02f, -- n = 77
    0xc800f8ca31f8c632f802327980802780a03787eb04c14f10443f110045f12c4ff0682ef1204df13050f11849f10844f107d222e0bde0c835e310c5e1004054298a3e12849e22085e2488de28099e0d80be26891e022881e27095f401b8310bfec1f06c1b7a87c1f78d898b8a85414f850c030781c07f810400aa2af808e23f802e0e439f01807f00c02f, -- n = 101
    0x1f001f1f47bf1ec7df0047cf301004f01406f710bd22e32322e22f8c3e32260e03be388e7e22c8bde318cfe10075e300cbe320d1e350dbee23b0f1e0f841e3d0f5e0c1c871e3a0e5e368d5e340c9e1080bf802f0b3e330c5e4100358d3e0c1a067f0100c100139803d0efc22087dc41f489889c27786017f898ec8b82e78701bfa03a0f7a050100d8367802e60602012449f00f83ef01807f00c02f, -- n = 125
    0x94007c9524fc93257c01253cc04013c0501bc5f4898c8c8c898b88ee3cf8c8984411f91245f88e23b78f63ff84c2378f03ef8f840790442fb891c48784a1379244978308a22791845790a4179003e784e02fe00ec38f8fc3d7904010640f8301040404010400ae12447f0a027f1bda20f9c46e1bbc4410fd023093d02808084213c200173004e1705cf01c08f01807f00c02f, -- n = 149
    0x56003e56957e5595be00959e602009e0280de379c41f38c898c8c898b891e48f8c8985014f94251f89124779264bf8582979204af9284c79344efb894c547856167954557830a228794851793a4d79304a785a02fe011c44f92c49790401364cf83010404010403002e6019c2a8a7e1705be17ac41f38d8b898c898b890c4378a027fa052157a050101384e784002e80206080801ac6bf018060f01c08f01807f00c02f, -- n = 173
    0x31001f314c3f30cc5f004c4f301004f01406f0bd22179c4c5c6443f584c13f9344e794653789324f795657f8642f795056f958587b898c894e54f885e712f8c0f0c432f308c2f061745cf09c59963e10040c2308be4e937e58159e1980be56951e04f133e57155e53147f401ba01808180274004e18c61f0d033f111444f5107d221f9c4c5c4c6448c233c49725fc5b16bc5c16fd010270a3d0027164597840140507804ea02060c01ec7bf0201ac6bf01807f00c02f, -- n = 197
    0x37001f374dbf36cddf004dcf301004f01406f23d2322479c5c2f0c3cb82ebcbe307cc331fc3b1b3cc0317cc4323dc4bd2ffc42f389ac6c78701cf9b46d7830d635784e32cc9f0615053f2ecb9f320c4f0e405f314c0f31cc3f304bef606021d0100438721c3c3c0efc6d1b7c6d44c4741d3c41f5898b88de2a0a8f1712dcb7f1a869f4040c031f4009cc0c14180c00b8ab2afc0174011244f802e1dc77f00e83af01807f00c02f, -- n = 221
    0x1e800f9ea79f9e67af8027a7980802780a03791e917191317113ce3232263226362e2e262711c9e1b871e751d9e729d3e1d8f1e741d7e6a1bde62771e1e1d077e791e5e183b8ede800b8859163c0ed3abcdd36fc0ec3a3cd935bc3c017e8017401040403008e602080608021c3d8f3e1e879e4f9c5c41f3885eb17131710bc6699be3b0ebe81c073e779dfe00b8e0383c0376002e60802d8b6f0c020602025c97f01c08f01807f00c02f, -- n = 245
    0x43001f4350bf42d0df0050cf301004f01406f2bd220f9c6447f38c86e1c79b46e79d678788a40f9d077789cc7579da7979c071fb883e394e7f117c82a0fe21889e85215e04400ffe238f53cfc01730c430f9ba6df9c670781d47379e276788802f9dc7479e075fc0300ee806005d0053886213c46117c8220bd461183c2f588de2a4a9f171319107c61987e2e2626c9b3e3f8fde01c073e802ba0280e93a7c28182002718c637810304002e2a0a8f024491f01807f00c02f, -- n = 269
    0x24800fa4a91fa4692f802927980802780a03795e9171910bce23f9c4c644c64644c6c5c5c4c512453c43113d1a473d15467c47243d1846fd0443bcc51e483c4611fd2248bc308f23bd001710da367823a8d7a1a85f82388c7a1283789002fd002e8080208020601dcc013a018200a712648f89224797e71710fce2178d735fc5c41f6883e3f4fdf2388df411045f47d1ff0741ef005c88221e01b98027604004e368daf0330ccf02060202d4b5f01807f00c02f -- n = 293
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take317 : Progression 437 → Progression 317 :=
  prepend (a := 317) (ws := [
    0x27800fa7a9dfa769ef8029e7980802780a03797e9171910fce257a45c646441f58b8b898a54967892257a649a7a5a98f89a4e7a6099fa3893798a6c9c789826fa749d7861364d7a002e21dc76f04d532f49523f04d130f4851ef13805fa009d0100c100539803740304016e27c9df13c4ef33ce2e2279c42f1d274f883e717107c89225e4d133e825097e9ba6fe00b9284a3c0473010301020681f808e3b0ecf0378def0206020310c4f01c08f01807f00c02f, -- n = 317
    0xaa003eaaaa7ea9aabe00aa9e602009e0280de67a45c6444f3897e917191319107d62e2e262a1289e278a1ea5299ea2a93e29951ea4297e9a27de62a72a1e290a7ea92a5e185394de800b8881203c14d52bd3d4efc14c523d394dbc54017e8027401040304016e6011d00c100638ab2a7c55153cdf38b88be710bc7d9f7e32262e263226295255e5314be8280a3ea7a9fe00b940503c0474010303010500ae3f8fef03c0f0f020602034cd3f01c08f01807f00c02f, -- n = 341
    0xb6003eb6ad7eb5adbe00ad9e602009e0280de6fa45c644ff48c898b8b8c88beb17171315695cf15456f58964f57561f164b4f58163f53156f3159968f16059f5a96af0c2ccb2f4005c445915e0b2ac5eaaaa7e0b22c1ea8a9de2d00bf4033a018180820200f74030401ae2dcb5f16c5af3bce2e237900403c4c5c41f38b898c883e50541f2c8b1f415857f59d67f005cac2b1e01b944513c08181830017400ee40d03f0206020388e2f01c08f01807f00c02f, -- n = 365
    0x184007d8560fd83617c01613cc04013c0501bcef48b8c8a5e7107d22e3220fa442f58b8b898ae4ba78b62e7af4be7aeabcf8be607af0bdfac8b7798afcc078bc2ffb04c178617e5f7a002e225494f05f57af5b56bf05f178f5a566f18005fa00dd000ba018200173024e80608039c61983e308c1e7f9c5c47f2248978b885e71710fcabaafe5f17be82e0bbebfaffe00b9705c3c0572acab78103010284a1784012e45515f02060203c4f1f01c08f01807f00c02f, -- n = 389
    0x33800fb3acdfb36cef802ce7980802780a0379fe9171914fce217a45c6441f4887eb17171316298cf18462f64994f63591f194ccf64193f5f186f3165998f19065f6699af0c32ccaf4005c44f93de0cab25ec2b07e0ca321ec0afde3300bf4023a001740304004e604dd00c1007b8cf337c6719bd0f38b891e49124f1710fce2e2636262b62d9e65193e8310c7ecbb2fe00b988623c06740401030102aeabf84012e49d27f020602040100f01c08f01807f00c02f -- n = 413
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take437 : Progression 533 → Progression 437 :=
  prepend (a := 437) (ws := [
    0x1b4007db56cfdb36d7c016d3cc04013c0501bd0f48b8c8a9e710fd22e3220fa444f58b8b898b44d278ce347b54d67b4ad4f8d66c7b50d5fb28cf798b5cd878d435fb64d97861ae6b7a002e22a4a8f06b5aaf6759bf06b1a8f66596f1b005fa015d000ba018200373028e80608041c6d9b3e368d9e8f9c5c49f26c9b78b885e913171315d976f13160581f358d5f41a069f6bdaff005cd0341e03ba00173030102d4b5784012e4e539f020602043d0ff01c08f01807f00c02f, -- n = 437
    0x1cc007dcd72fdcb737c01733cc04013c0501bd1f48b8c8ade710bce2e2e32217a444f58b8b898b74de78da377b84e27b7ae0f8e2727b80e1fb58db798b8ce478e038fb94e57861c6717a002e22ccb2f0715c2f6d5b3f0711c0f6c5aef1c805fa015d0013a0181818027302ce80608045c739cbe398e5e979c5c48f284a178b885e71717131910bcccb33e711c3e8370dfee3b8fe00b9b86e3c077330cc78103030302fcbf784018e51545f02060204791ef01c08f01807f00c02f, -- n = 461
    0x1e4007de578fde3797c01793cc04013c0501bd3f3883e71917fce2e3223f9c5c7727c644c761dfdd976fc5c171bdcb73fc7a3bbdc8737dcc743dd2757dc5de783c791ebde278bc18ed3b3ddc76bdd574bdd0733c7b017f01c6707dce72bc8201d3747c180774030303ee806005cc09b8f13bfc7c1efd3f3883e7131911bcabaafe262c0b03e2e2e262d5355e761d7e83b8f1e814040ea3a9e14033981820077308c27814e5695af020604e138f04b92ef01c08f01807f00c02f, -- n = 485
    0x1fc007dfd7efdfb7f7c017f3cc04013c0501bd4f3883e719187ce2e322479c5df787c644c7c1f7df17cfc5d977bde379fc803ebde0797de47a3dea7b7dc5f67e3c7f203dfa7ebc18f93e3df47cbded7abde8793c81017f01de767de678bc8201eb7a7c1808740303042e806005cc0a38fd3efc82207d4f3883e7131911fcb4ad3e262c9b27e2e2e262dfb7fe7c1efe83e8fde814040f63d9e1403b98182008732ccb7814e5b16cf0206051d47f04f53df01c08f01807f00c02f -- n = 509
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take533 : Progression 605 → Progression 533 :=
  prepend (a := 533) (ws := [
    0x214007e1584fe13857c01853cc04013c0501bd5f3883e71918fce2e3224f9c5f77e7c644c8220fe0982fc5f17dbdfb7ffc8641bdf87f7dfc803e02817dc60e843c8521be1284bc1905413e0c82be0580be007f3c87017f01f67c7dfe7ebc820203807c1809740303046e806005cc0ab90941fc8821fd5f3883e71319123cbdaf7e262d2b4be2e2e262ea3a9e82207e841909e81404102409e14043981820097350d47814e5f97ef0206055956f05314cf01c08f01807f00c02f, -- n = 533
    0x22c007e2d8afe2b8b7c018b3cc04013c0501bd6f3883e719197ce2e322579c60f847c644c88227e2188fc60983be1385fc8c44be10857e14863e1a877dc6268a3c8b233e2a8abc1911443e2488be1d86be18853c8d017f020e827e1684bc82021b867c180a74030304ae806005cc0b391544fc8e237d6f3883e71319127cc6b1be262dbb6fe2e2e262f4bd3e8821fe844915e8140410e439e1404b9818200a7374dd7814e64190f0206059565f056d5bf01c08f01807f00c02f, -- n = 557
    0x244007e4590fe43917c01913cc04013c0501bd7f3883e71919fce2e3225f9c6278a7c644c8e23fe398efc62189be2b8bfc9247be288b7e2c8c3e328d7dc63e903c9124be4290bc191d473e3c8ebe358cbe308b3c93017f0226887e2e8abc8202338c7c180b74030304ee806005cc0bb92147fc9424fd7f3883e7131912bccfb3fe262e4b93e2e2e262ff3fde8e237e847921e8140411a469e140539818200b7398e67814e689a2f020605d174f05a96af01c08f01807f00c02f -- n = 581
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take605 : Progression 629 → Progression 605 :=
  prepend (a := 605) (ws := [
    0x97001f9765bf96e5df0065cf301004f01406f63d220f9c645af3899e717191712fce31fc83e32264a12bf28ca7e31cc7df21c8fe4c255f2048bf22491f2549bee32b4b1e4b931f2d4b5e0c94a51f2a4a5f26c95f24489e4c80bf811f473f23485e410125c93e0c05b982018180c73034e806005d00c392d4afc9a267d9f4898b898c88fe699a6f1710fcf63d9e2e2e262e30b42de9424fe84a92de81404126499e1404b98081818200673def7f8401ee6a5a9f0206061184f0205e579f01c08f01807f00c02f -- n = 605
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend629 (h : Progression 629) : Progression 29 :=
  take29 (take317 (take437 (take533 (take605 h))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take30 : Progression 318 → Progression 30 :=
  prepend (a := 30) (ws := [
    0x7401f0781cf0701ef0041df00803f01004f01405f004012f504c16f0380ff05c19f195150681bf0a0280af04811f06c18f003c0cf05413f04410f02008f00c02f, -- n = 30
    0xd401f0d834f0d036f00435f301004f5701c08f0a42bf0601ff03417f07022f07c24f09829f0a82cf75150c032f08400240af0681af308c23f5910cc33f40480604811f0a026f09021f00b428f0841df03805f07418f09c25f00781cf03c0ef06419f01807f00c02f, -- n = 54
    0x13401f1384cf1304ef0044df301004f5917175b3510e43bf03c10f11c49f10845f10c46f0b836f0ec40f05023f0fc43f1204af012c4bf0a20e038f06460280bf510a82af13191310f43df08c22f12848f0f037f04c05f01003cf11041f0d02ef20801043ff02064608009824f3506017f09c27f01807f00c02f, -- n = 78
    0xca00f8cc3278c833780232f9808027d98160678661af8701df8761ff83817f8721f787820788a25f8681b78d8b8b889e17c61f0681bf18c63f011cc8c00b84410bc182308bc360d3c4b11fc400f7c1b017c3e0ebc3d0e7c3f0f3c98320c3c6c4370dfc441107d66c54153c2809fd002752303002e10c43f01807f00c02f, -- n = 102
    0xfa00f8fc3e78f83f78023ef980802780a03787e9107ce322622f0c1e36262a0e03be263a0ede360dfe318cfe10075e300cbe320d1ea23b8f3e0f03fe3d8f7e141c871e380dde338c9e350cde3c8e3e330c7e310bde0f80be328c5e81b86de80358d3e100c00ba003707a1df84210789e913171319517c5ff0e037f40a01c872f080206015455f0201284af01807f00c02f, -- n = 126
    0x25401f25894f25096f00495f301004f01406f17ce20fa442f38b88f63ef8984612791446790a4478fe41f84e2478f840f900427b891e48f84c13f92649f8308e23791a45f90840785002f9023e79063ff91042f9011243f8303004e8005cc02b84b127c290a3c5f38d8988d234f8b88f43d788c22fa04812fa011c47783030503006e80801785ef01807f00c02f, -- n = 150
    0xad007cae2b3cac2bbc012b7cc04013c0501bc6f48b8c889e71317124c95f130a42af288a4f274a0f25c9bf0b454f25099f2609cf7129ca9f0b02df2acabf0614c52f294a3f27098f0b805f26494f26c97f2809df202849ff060206011d00c1003385815bc2f0bbd445f4898b8988f03c78b8989204878a428fa05415fa014c5378303030604008e6060201b06cf01807f00c02f, -- n = 174
    0x31401f318c4f310c6f004c5f301004f01406f17ce20fa447f3898d8b8b8989645a78561679745e796a5cf85e3079705df948577b897e60f85c17f98661f81825ff8be2f7a002e212047f02f4baf2b4abf02f0b8f2a4a6f0c005fa005cc03ba0017300ae18c61f0c430f17ce217a46c42f58b8989445178bc2efa05816fa017c5f7802e2c0b0f020294a5f08026098f0a02020080f01d876f01807f00c02f, -- n = 198
    0x37401f378dcf370def004ddf301004f01406f0bd221f9c41f4897e70c432f2f8c0f30cc6f31ccbf0e46cf310c9f320ccf2fcc1f107ce26b9b3e1c073e6d9b7e0c358d5e0b8cf337c56157cc12ffccc323c3a017cc9313ccb31fcc630fd80b74002e600dd001386f1b7c3b0ebcdcc6444f3885e9107c50141e20f8bb2efc6a1a7d010320cfd00173040104017a5ef808e28ca3f02025094f02288af0201dc77f01807f00c02f, -- n = 222
    0x1ea00f9ec7a79e87b78027af980802780a03791e71719131711fd220fa46c5c5c4c4e2393c370e3cea3b3ce53a7c3b1e3ce83afcd437bdc4ef3c7c3a0efcf33cfc0f13bfc771dbd001710b42cf81da7579ba6df81d87479b26b787802fd0104002e801dcc04100c0c04387c1ebc3d0f3d448f38b898c8b887e2d8b6f10fc681a1e3b0ebe81c073e80771dde00b8e0383c02719e67f806e2e4b9f08020606026098f01807f00c02f, -- n = 246
    0x86803e87219e8621de00a1be602009e0280de4f9c5c6441f3891e9107d226362e2e2627d1f9e1e87de81209e7ea03e20909e80207e761edee283a13e20083e85a17e084a0fe41905e800b886418fc10540bcf53cfc104403cf13bbc42017e80174002e8021cc00ba01818097110437886217a893e7171319131710bc6298be21fa44ea3abc82207d03e0ffd010641bc0171f07c781050101c872780ae320c8f02e8baf020606029ca7f01807f00c02f, -- n = 270
    0x24a00fa4c927a4893780292f980802780a03795e7107d22179c49f4883e9191b171713144914f10c44f4691cf45519f11c90f4611bf4110ef7147d21f11847f48d23f04851ff23c8ef4005c4370dbe08ea35e86a17e08e231e84a0de2400bf404101000ba00973004e8005cc053893247c49123caf3885e9107ce2178d8363c41f1e0787883e40100f2388df411045f404791ef005c88221e013980371de77f806e36cdbf0334cdf0202fcbff02d4b5f01807f00c02f -- n = 294
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take318 : Progression 390 → Progression 318 :=
  prepend (a := 318) (ws := [
    0x9e803e9f279e9e27de00a7be602009e0280de5f9c5c6443f3895e9107d2217ac5c5c4c52a4b3c4912bd324d3d2d4c7c4d273d304cfd1c49bdc5374e7c4c137d3b4efc1394dfc9b26bd001710f03bf826a997a4a91f8268987a428f789c02fd006e8005d00539803740303016e2809ef13c4ef512fce2e26322179c43f1d8767883e41104f13143d0ff26899f41284bf404d936f005c94251e02ba001720681f806e3bceff0378def0206060314c5f01807f00c02f, -- n = 318
    0xaa803eab2a9eaa2ade00aabe602009e0280de679c5c6444f3897e9107d221fac5c5c4c542513c4f143d4a533d45527c532a3d4852fd344fbdc54f547c5214fd5354fc15153fca729bd0017110440f829aa57a7a9df8298a47a729b78a802fd008e8005d005b9804740303018e2b0aaf15454f5133ce2e263221f9c42f1f67df885e46519f13149124f298a5f414051f405394ef005ca0281e033a00172308c7808e3f8fef03c0f0f0206060350d4f01807f00c02f, -- n = 342
    0x2da00fadcb67ad8b77802b6f980802780a0379be9171913bce2e2e262e20fa441f3883eb17171315695cf15456f58964f57561f164b4f58163f53156f7159d69f16059f5ad6bf05a567f2ccb2f4005c445915e0b2ac5eaaaa7e0b22c1ea8a9de2d00bf4013980174002e602060606039d00c1006b8b82dbc5b16bd44ef38b88be3f8fef171717131710bd2322a1285e59163e82b0afe80b32cde00b958563c03730501026e9bf8603030400ee40501f020602038ce3f01807f00c02f -- n = 366
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend390 (h : Progression 390) : Progression 30 :=
  take30 (take318 h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take31 : Progression 319 → Progression 31 :=
  prepend (a := 31) (ws := [
    0x7801f07c1df0741ff0041ef00803f01004f01405f04819f01c08f0601cf359105417f3103c10f05014f0701bf06416f04407f06818f05811f06c1af0280bf05c15f0380ef02009f01806f00c02f, -- n = 31
    0xd801f0dc35f0d437f00436f301004f9310701ef02c0cf0b02ef0b42ff0a42cf07823f09028f03c18f08025f510c032f0340ef0d034f0c240204c12f08c21f0c829f09422f08820f03805f07c1cfa406c19f1370741df10ac2bf05815f40c02009c27f01807f00c02f, -- n = 55
    0x4e007c4f137c4d13fc0113bcc04013d5c43f6ab888021781e08789025788761ff88a24782812786c1ef89225f8098267808621f82008f8721cfa88220f8304611788e22f809423787c1df82602f8741b787a1d7b4084207806e6409c25f15d5131b190801ff0e038fc0c030f01807f00c02f, -- n = 79
    0x19801f19c65f19467f00466f301004f01406f710bd232360b831e270a1e0e85fe2589de278a3e82c0b9e290abe2e8c5fa2eae22f8c3e0e03be320c9e1785de310c1e308bfe2f0b7e2a89be2e0b1e0f00be2c8a9e300bdf8c041010013980330c7c1f07bdc4340d3c6441f08e23f85a1678c631f8340dfb0106002e6020a020600c832f01807f00c02f, -- n = 103
    0xfc00f8fe3ef8fa3ff8023f7980802780a03785e919131911645bf1911a06af0681bf117861f1c874f17464f1a86ef0843df19c6cf1b871f51311e07af0741ef1f07cf01e878f0f03bf401b46bf0b42cf19463f1885ff201d06ff1ac67f1845ef07805f80608020808009c2007de11043e2610041e21f9c42f38b8d88cc3378761d7a01050600d234f8106002e1284af01c08f01807f00c02f, -- n = 127
    0x25801f25c95f25497f00496f301004f01406f17ce20f9c6441f0e63af8c898b84612791646f90a44788fc4178ee3e785023f8e83d78f03efb892049784c13f9284a78308c22f91c4678fa3c784e02f8f43a781043f78f63b791042fb010401023ff802e806005cc02b84a123c290a3c5f38d8b8988d836788a227a04812fa0406010600f23cf802e6080801745df01c08f01807f00c02f, -- n = 151
    0x15c00f95e56f95a57f802577980802780a03785e910fce20f9c64645c41f585415f92c4c785e29f9264b792e4cfa1405279344ef94a557e8b8b894e54f85c17f9585678a629795454795253f94c51f93a4af94850786002f9424e79505378a428fb004e6080806005cc01ba00270ac2a786218787e9119866f11c471f17107ce244913e24a129e288a1e55957e0c0404d937e00b98081808180173002ea02018060f01807f00c02f, -- n = 175
    0x63003e6398be6298fe0098de602009e0280de3fa44c5c6446f38985816f94c54795e59f86630795858f9605a796c5df95657794e54f898b89897e60f86419f988627810be2f7b01016e5af89825f95253f95c55f9765b796858786802f96256796657f90300ce806020801dc318c3e1a869e6e636227a45c4c6442f12e4bf89445178bc2ef805a177a01030604010503002e2689af0206080201f07cf01ac6bf01c08f01807f00c02f, -- n = 199
    0x37801f37cddf374dff004def301004f01406f27d220f9c6444f3889eb0d837f318c8f0ec6bf30cc6f31cc9f4340d4f328cdf354dafd1717135cd9f0e83bf370dcf1ac6af368d8f364d7f358d3f334c5f350d0f0f005f344ccf360d6f1a869f6015cc023a0180174012e1b86cf0f43cf1fd62624711de2e2624e93be3225a96be348d1e6d9b7e0c041801ba818057304002e8022088f01807f00c02f, -- n = 223
    0x3d801f3dcf5f3d4f7f004f6f301004f01406f27ce20f9c6449f48681af99a67f899868f9b66ff87c3b79b06ef9b87079a86bfc89a66af889e3c0f2f0f43ef3d0f4f021d474f0dc719c3e102f0bbe6819de6b9a9e701b9e1f80be6e9b1e068999e6f1b5f004ba0180173012e1ec79f1003ff1dc77f91313d20c83f10fce26322e22f8ba2ebc4c9327c741cfd0350dbc471c471781030604004e2f4bdf02060288a2f02689af02021886f01e87af01807f00c02f, -- n = 247
    0x21c00fa1e86fa1a87f802877980802780a03795e9171912bd220f9c644ea3b3c644f83ebc3e0ffc4ee3c7d02413ced3d3cfa3fbc45217cf73f3cfe407d44c50842bc4110bd0c433c10a423c8420fd00fd3efc6819fcf53cfcf23bfc81043ffcfb3dfcf13bbc42017e00820180174014e80608029c4410de2308be2622089e25f9c5c43f17e5ff898c898b8989d274f906417a010506010504010301c8727810400ae308c2f02060202a8aaf01c08f01807f00c02f, -- n = 271
    0x93003e93a4be92a4fe00a4de602009e0280de5fa45c644cf4883e71913140904f19144112f11045f141909f4691cf4150cf44916f12c91f43d14f45919f513148122f11c48f49124f048920f2408ff4045513f1c871f4350bf42907f2047117f44d0ff42506f12005f8005d00c00ba00c740304016e25092f1304bf131284af133ce2e22f8d4353c4c6c5c4c4fe3fbc8f23bd00828300828200173040400ee35cd7f02060202e4b9f01c08f01807f00c02f -- n = 295
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take319 : Progression 439 → Progression 319 :=
  prepend (a := 319) (ws := [
    0x4f801f4fd3df4f53ff0053ef301004f01406f33d22e3226f9c5c41f38c883e4691cf1914a12af1284bf147921f4c934f47524f4a92ef1449df49d2cf4b931f51314e13af1344ef4f13cf04e938f2709bf404b52bf1f07bf49523f4891ff204d12ff4ad27f4851ef13805f8009d00c00b98180d740304018e2809ef14851f1314050f137ce2e22f8e338fc5c644c5c4c51344fc9b26bd00828300828200273021c877830300ee398e6f0206020320c8f01c08f01807f00c02f, -- n = 319
    0xab003eabaabeaaaafe00aade602009e0280de6fa441f489de7107d220fa443f38baa7ea0f8a62a7a96a6fa74a07a86a3f8aa547a80a2fa8ea578a9ea97a9aa7f8a82afaa8aa782a4a8794e537a060110c42f829ca5fa7a9dfaa0a67a8ca1fa849f78ae02fa8aa1788e8005d000b980e74002e8035c56155e2c0afea277a441f4883e3b8eef1710bc8fa3fe26295255e5314be8290a7ea8aa3e100a2289e023a001723c8f784012e3c4f1f020388e2f02035cd7f015856f01c08f01807f00c02f, -- n = 343
    0x5b801f5bd6df5b56ff0056ef301004f01406f3bd2262e322879c41f4883e9113ce2eaabab3e2c8b5eb1acbea92b1eadabfe2d969eac2bbeafac5e2b3ad5eb2acfe2d0b7eb62d9e0b52d1e59965e818044811fe0b32c7eaaaa7eb42c9eaf2b7ead2ade2e80beaeab5e2ba00174002e6041d00c04100738b72d7c5e177cff48b898c885e40100f1710bd220f93f4ffcb22c7d058167d695a7c2015c573c05727c9f781026699f84014e40d03f020608020394e5f01705cf01c08f01807f00c02f, -- n = 367
    0xc3003ec3b0bec2b0fe00b0de602009e0280de879c4c5c644ff38c885e7107d222f9c5c56f5c7c5f183d7b5f7d6a5c3d735dfc61303d705d7d775ebc57f60bd7d5ffc60187d84613c182603cbf2fbd030089a267c17e5efd6d5afd805f3d765cfd725bbc63017d755cbc674002e6009d00c07ba018081810718660f8c831fa1e71317131910bc88a23e2e217a4549527c4c554553cbe2f7d0181607c201745d3c06740103028ea3f8103014e45114f02060c03dcf7f018862f01c08f01807f00c02f, -- n = 391
    0x19e007d9f677d9d67fc0167bcc04013c0501bd1f48c8ade9191319131710fcbd2f9e322c4315e310c7e2bf303ec9329ebeb09ec531de3499bec3b19ec7323ea262cc335e328cdece339e0cd331e66197e80c6b17e51945ec2b07ec12ffe40ca31fec5b0fec0afde3300bf0023980820082020167404022e348d0f1a869f131a068f14fce2479294a7c54d537c41f4898e8adab6f996657a010506010504006e6005d0040c013a8097258967802e42509f033ccff01c08f01807f00c02f -- n = 415
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take439 : Progression 535 → Progression 439 :=
  prepend (a := 439) (ws := [
    0x6d801f6ddb5f6d5b7f005b6f301004f01406f47ce262e322bfa441f4883e911bd6338d1ecf341e389afecdb3decfb43e8d4359ed134bed6b65fa2e2e2d7b63e380e3eda369e6b9aded9361ed8b5fed7357ed2b3bed6351e3900bed4b49ed835de6b1abec03ba00174002e805dd00c040c08b8dc36bc731cbd1f48c8b898a3e8ff898d883eb13158160f1315b16cf1315dd77f13160982f354d4f6cdb3f06020c021a069f1dd000ba001740102c6b1f82b4ad7829ca77818e60806044511f0364d9f01807f00c02f, -- n = 439
    0x73801f73dcdf735cff005cef301004f01406f4bd2262e322cf9c41f4883e911fd6370dfedb371e3b9c7ed9b6dedbb73e8e0389edd37bee2b95fa2e2e2e3b93e3b0efee6399e719c5ee5391ee4b8fee3387edeb6bee2381e3c00bee0b79ee438de711c3ec043a00174002e6065d00c04100938e839bc791e3d4f48b898c898a6e9bf8ab6adf883eb1315cd73f160581f1316318cf13165d97f384e0f72dcbf06020c1bc70f25d000ba008180272ecbb782dab6f8105012e4e93af02060802048922f0394e5f01807f00c02f, -- n = 463
    0x3cc00fbcef2fbcaf3f802f37980802780a037a9e713171916bd220fa441f4891eb1d476f739d0f1f4eff72dcef73dd1f4761dcf749d5f775e2fd1717177de1f1f07df791e4f3bceef789e0f785dff779dbf755cdf771d8f1f805f765d4f781def3b8edf6025d000ba00174034e8060206051c7a1e5e3f8fdeaf9c4c5c4c644c548523c41f5898b08c27898b2ccb7898b42d0f898b58d679da767bc6f1f83010ec3bfe014e8005d000ba002730ec3f82fcbf7818e52d4bf02060c04d134f03c4f1f01807f00c02f, -- n = 487
    0x7f801f7fdfdf7f5fff005fef301004f01406f57d2262e322e79c41f4883e9127d63e0fbef33d1e419f7ef1bcdef3bd3e8f83e9ef53dbefabf5fa2e2e2fbbf3e41107efe3f9e7d9f5efd3f1efcbefefb3e7ef6bcbefa3e1e4200bef8bd9efc3ede7d1f3ec053a00174002e6071d00c04100ab9003fbc85213d7f48b898c887e58561f1b1b13165d97f16adabf1316d9b6f131705c1f3e4f8f7edfbf061f47ef20c02dd000ba00818047334cd78505014e59164f02060802050d43f03f4fdf01807f00c02f -- n = 511
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take535 : Progression 607 → Progression 535 :=
  prepend (a := 535) (ws := [
    0x42c00fc2f0afc2b0bf8030b7980802780a037ade9107ce322af9c4af38c8c891e7c5f3f19131720c84f82e0df81608f17fa02f7ddfcf22107f7d1faf7e1fdf7184212f21887f85214f0641905f83a0cf7f5f8f21c05f7e9f4f0809fef7edf6f82205f602080805fff021d0100c05398157403002e8059c85211e44911ebfa44c5c4c6445f2eebbf8b887e6d1b4f17107ceababe82a09e84210be8101804180c05398081805736edbf84018e5e97af0206056d5bf02054150f01c08f01807f00c02f, -- n = 535
    0x22e007e2f8b7e2d8bfc018bbcc04013c0501bdc55f4883e719183d221fa4644bf590e447c2d0c791e89fc270b7c2f0cfa441127c350efc4b157e8b8b8c4f14f91c47fc59167a26897c55147c5313fc4d11fc3b0afc4910792002fc430e7c51137a2488fb018e80800dd0103a018017402ae6045914f24490f519157d2262e263222f984613c41f5898b74dd7898baaeaf883e7adebf44510f8ae2bf060222089fc035cc02ba005737adef8368da7814e61d87f020605a168f0205755df046519f01807f00c02f, -- n = 559
    0x246007e47917e4591fc0191bcc04013c0501bdc56f4883e71918bd221fa4644cf591a477c5d18792a8ffc57177c5f18fa4711e7c651afc7b217e8b8b8c7f20f9284afc89227a3e8f7c85207c831ffc7d1dfc6b16fc791c792c02fc731a7c811f7a3c8efb01ae80800dd0113a018017402ce6048920f25c96f51915bd2262e263223799665bc41f5898b98e67898bd4f57883e80200f4751cf90e43f06022388ffc039cc02ba006739ee7f838ce37814e66599f020605dd77f0205b16cf049525f01807f00c02f -- n = 583
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take607 : Progression 655 → Progression 607 :=
  prepend (a := 607) (ws := [
    0x25e007e5f977e5d97fc0197bcc04013c0501bdc57f4883e719193d221fa4644df59264a7c8d24793695fc87237c8f24fa4a12a7c9526fcab2d7e8b8b8caf2cf9344dfcb92e7a56957cb52c7cb32bfcad29fc9b22fca928793802fca3267cb12b7a5494fb01ce80800dd0123a018017402ee604b92cf2749cf51915fd2262e263223f9a86a3c41f5898bbcef7898bfefff883e85615f4a528f96e5bf060225095fc03dcc02ba00773c2f0f83b0ec7814e6adabf0206061986f0205ed7bf04c531f01807f00c02f, -- n = 607
    0x276007e779d7e759dfc019dbcc04013c0501bd9f3883e71919fd222fa45c4cf59304cfcbd3079429bfcb72f7cbf30fa4d1367cc532fcdb397e8b8b8cdf38f94050fce93a7a6e9b7ce5387ce337fcdd35fccb2efcd934794402fcd3327ce1377a6c9afb01ae608015d013ba0180173032e4e938f28ca2f67ce20f9c4c6446f364d978d883eb1317b9eef13185615f131718c230f4d534f9ce73f06020c2649af35cc041002ba00973e2f8f83d0f4785014e6d5b5f0206064d93f062589f01807f00c02f -- n = 631
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend655 (h : Progression 655) : Progression 31 :=
  take31 (take319 (take439 (take535 (take607 h))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take33 : Progression 321 → Progression 33 :=
  prepend (a := 33) (ws := [
    0x8001f0841ff07c21f00420f00803f571b01c07f0681bf104c16f0601af03413f510741ef48060a02008f03c0ef07017f04810f0440ff05812f0380df01405f00c02f, -- n = 33
    0xe001f0e437f0dc39f00438f301004f50741ff1702009f0b42ff07023f08c28f03419f08026f0a82dfb50d036f0202c0cf130cc33f0a0605c16f0b02afd10bc2cf09822f03805f0841cf0ac29f02807c1df131b13109c27f04c12f0c431f20681af01807f00c02f, -- n = 57
    0xa000f8a227f89e28f8022879808027ab89898120578641a782a12fd8661af86c1cf87e2378681b7c89c87a1ff8b898898277b2040100802079301405fa8b885a16f883e7510842f31344df020608c22f11c45f0e432f1043df05805f0dc30f11041f11844fc0f03af020600a828f05c16f09826f01807f00c02f, -- n = 81
    0x34003e348cfe338d3e008d1e602009e0280de1f9c64446123c4c5c17063c5c17bc56167c44512bc4f14fc1b0c3c4c147c50153e4462193c1a06fc6619bc202f0bbc5f177c54143c1c017f004a117c5213bc5915bd80b057157c201803706618f83a0e785e71d15312c4bf170b82df406019f208016c5bf0a0206010040f00c832f01c08f01807f00c02f, -- n = 105
    0x80007c811ffc7f207c01203cc04013c0501bcc6441f4885e913118463f19130741ef1d477f117462f19c6bf0843cf19069f1a06cf1b871f711e87cf08021f1f87ef060ec3af1e076f1c46ef1b068f08805fc01885df1a866f20801bc6df0208009d000ba10903f0f7c654426097d442f09e27f8c88be2ff8721c78741cfa03c0ffa050100e038780ca32f84004e1384ef010441f01807f00c02f, -- n = 129
    0x13000f9324bf92e4cf8024c7980802780a0378be91319191317131711ec7df191308c24f2348ff11d47af1fc83f09c48f1f081f20084f21889f7124894f09827f25896f0611c46f2408ef22486f21080f0a005fc01e875f2087ef208021c85f0602060208080208015c25893e14851e37b441f488e238f88c22fa04812fa0501011044784040103004e1785ef01c08f01807f00c02f, -- n = 153
    0xb0007cb12bfcaf2c7c012c3cc04013c0501bc6f3883e719131717171317124c95f19130a42af294a7f123492f25c9bf0b454f25099f2609cf278a1f712a8acf0b02df2b8aef0614c52f2a0a6f2849ef27098f0b805fc02488df26896f208027c9df0602060606020806005cc033857157c2f0bbc2f5883e71b1713191717122489f14851f40a82bf40a020280a0f080606080206080801b46df018862f01c08f01807f00c02f, -- n = 177
    0x32001f324c7f31cc9f004c8f301004f01406f1fce217a445f38b89895255f8c8985e18797a5ff894a55795e59f86630795858f9605a796c5cfb898462786419f98c637830be2f79805f79725b796858786802fe015452f964577904016e5af81030300ae8009cc03b86418bc350d3d447f3898d89891645f8b894651f8bc2efa06018fa018260f82a0b78101705c785050400ae8021485f01f47df01807f00c02f, -- n = 201
    0x1c000f9c26ff9be70f802707980802780a037b88fe710bd221fa42c0b7cae2c3cbf313c3a1afcbc30bc4ba2fbcc131bcb42dfdc41f1725df88be364dbf0e039f378def021a869f11c6498fe00b985013fcb12bfcb72d3c0be2ebcc5303c39017cc22f3cc42ffe00374004e601dcc0388dfe1d875e360d9e22789dea2e26362279c4c6c4c644c4a4293c4ac2b3c691a3c02d0bbd0057405017a5ef84002e29ca7f0208025896f02388ef01e87af01c872f01807f00c02f, -- n = 225
    0x7c003e7c9efe7b9f3e009f1e602009e0280de4f9c41f38c88fe30c833f318c8f35cdcf10077f350daf1348d6f364def330cff7107c689a7e22f8f13cfc3e0ffcf63dbc08761d7c471c26ff802e616c5af324c7f33cccf0358d2f374d8f0fc05f368d4f370d7f21d00c00b980970f83d78822078f03c7a8b42cf85eb113ce26322e21f8b52d7c751d3c0330d3d005740501aa6af85006e2e0b8f0206028ca3f026c9bf021c87f01807f00c02f, -- n = 249
    0x44001f4450ff43d11f00510f301004f01406f2bce20f9c644af18701cf9bc7079de7a788c41f9d879789d47779e27b79c873fb883e3a4ebf117c84a17e2208be8721de0441103e238f93dfc01730ca3279c26ff9ce72781dc7579ea78788a02f9e47679e877f96e806005cc05388821bc4711bc84213d46418fc2f5889e912a8aaf17117c65195e26e1b9e40901e01c875e802ba0280ed3b7c0e238bc03719a66f8103002e602a0a8f024c93f01807f00c02f, -- n = 273
    0x25000fa5293fa4e94f802947980802780a03793e717171910bce257a44c64644c6c5c5c4c516463c44117d1e483d19477c4824bd1c47fd0844bcc522493c47123d2649bc3091243d001710de37782428f7a2287f82408e7a1a85789202fd002e8080208029cc013a018181809712a49f89424f93e717171319107ce2278df37fc41f6883e40501f2408ff411446f48d23f005c8a229e01b980271e679f804e388e2f0338cef0206060602d0b4f01c08f01807f00c02f -- n = 297
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take321 : Progression 441 → Progression 321 :=
  prepend (a := 321) (ws := [
    0x50001f5053ff4fd41f00540f301004f01406f2fd22e322179c5c4af48b8c887eb17171314b930f1284bf4d938f4c535f1389ef4d137f4812af314e93cf1344ef4f93ef0c2749cf4005c43c8f1e09ca6de94a4fe09c269e92a45e2780bf4023a018200a7303004e8060802dc5093fe2809fe679c5c43f38b887e3bceff107ce2e26289225e4e137e825899e9da77e00b92c4b3c0474010301020c837806e3c8f2f060374ddf0206020318c6f01c08f01807f00c02f, -- n = 321
    0xac003eacaafeabab3e00ab1e602009e0280de67a45c6443f38b897e91719113d62e2e262a3291e280a3ea72a1ea4a9be2a155ea629fe9c285e62a92a9e298a9eab2ade1854951e800b888320bc15153bd414ffc150533d3d4ebc55017e805740304016e60600dd00c100638ad2afc56157cdf38b889e71710fc80a03e2632262e26292a4be5414fe8288a5ea9aa7e00b944513c0773030102328cf806e41104f0603bceff0206020354d5f01c08f01807f00c02f, -- n = 345
    0x170007d715bfd6f5c7c015c3cc04013c0501bcdf48b8c8a1e71713191719117d62e2e262af2c1e2b0afeb32d1eb0acbe2d16deb22cfea82b5e62b52d9e2c8b5eb72dde185a969e800b888d233c16959bd5955fc168593d5554bc5b017e806740304010303020e80608035c5c96fe2e0b7e779c5c46f2048178b8b883e71710fca2a8be5a167e82b8b1eb5ad7e00b95c573c037290a47810301060304010e41505f0206020390e4f01c08f01807f00c02f, -- n = 369
    0x62001f62587f61d89f00588f301004f01406f3bd22e3228f9c5c41f48b8c88deb17171315d978f1705df5f980f5e57df180c2f5f17ff5a172f3160984f17c60f61986f0c304c0f4005c44b92de0c0afdeb8adfe0c02f9eb6ad5e3080bf403ba01820017303022e80608039c62987e310c3e7f9c5c47f2288a78b8b885e71710bcabaafe6017fe82e8bdec1b07e00b9745d3c0572b4ad7810301028aa2f8304010e45d17f02060203ccf3f01c08f01807f00c02f, -- n = 393
    0x68001f6859ff67da1f005a0f301004f01406f3fd22e322979c5c42f48b8c88feb171713163990f18863f65998f64595f198cef65197f6018af316699cf19466f6799ef0c334ccf4005c450941e0ccb2dec4b0fe0cc329ec2b05e3380bf4043a01820027303024e8060803dc6899fe340cfe879c5c48f24c9378b8b887e717107cb4ad3e66197e8318c9ecdb37e00b98c633c0772d8b6781030102b4ad78304010e4a529f020602040902f01c08f01807f00c02f -- n = 417
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take441 : Progression 537 → Progression 441 :=
  prepend (a := 441) (ws := [
    0x1b8007db96dfdb76e7c016e3cc04013c0501bd0f48b8c8abe710fce2e3220fa444f58b8b898b4cd478d034fb5cd87b52d6f8d86d7b58d7fb30d1798b64da78d6367b6cdb7861b26c7a002e22acaaf06c5aef6859ff06c1acf6759af1b405fa015d000ba01818037302ae80608041c6e9b7e370dbe8f9c5c48f26a9af8b887e7171319107cc2b0be6c1afe8348d5ed9b67e00b9a4693c077308c2781030302e2b8f84016e4e138f020602044511f01c08f01807f00c02f, -- n = 441
    0x1d0007dd173fdcf747c01743cc04013c0501bd1f48b8c8ade7113ce2e32217a444f58b8b898b7ce078dc37fb8ce47b82e2f8e4737b88e3fb60dd798b94e678e2397b9ce77861ca727a002e22d4b4f0725c6f6e5b7f0721c4f6d5b2f1cc05fa015d0013a01818047302ce80608045c749cfe3a0e7e979c5c49f28ea3f8b889e71713163d8ff1316759df390e3f41bc70f72dcbf005cde379e03ba0027303030cc3784016e5294af020602048120f01c08f01807f00c02f, -- n = 465
    0x1e8007de979fde77a7c017a3cc04013c0501bd2f48b8c8afe7117ce2e32217a445f58b8b898bacec78e83afbbcf07bb2eef8f0797bb8effb90e9798bc4f278ee3c7bccf37861e2787a002e22fcbef0785def745cff0781dcf735caf1e405fa019d0013a01818057302ee80608049c7a9e7e3d0f3e9f9c5c4af2b2acf8b887eb1717131691a4f1316c9b2f3c0eff41d476f78de3f005cea3a9e043a002730304032ccb784016e5715cf02060204bd2ff01c08f01807f00c02f, -- n = 489
    0x200007e017ffdff807c01803cc04013c0501bd4f3883e71918fce322479c5e3797c644c7d1fbdf57dfc5dd78bde77afc813f3de47a7de87b3dee7c7dc5fa7f3c80207dfe7fbc18fb3ebdf87dbdf17bbdec7a3c82017f01e2777dea79bc8201ef7b7c18087403046e806005cc0a38ff3f7c8320bd4f3883e71319123cb72dde262cab2be2e262e1b87e7d1f3e83f0ffe814040f83e1e1403b98200a7330cc7812e5c571f0206052549f04fd3ff01c08f01807f00c02f -- n = 513
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take537 : Progression 609 → Progression 537 :=
  prepend (a := 537) (ws := [
    0x10c003f0cc2ff0bc33e00c31e602009e0280dea7a45c6459f388fe7171910fd2237ac5c5c4c606823c80207e0e843e09837c8442be0c83fdf880bcc612853c83213e1685bc3109423d001711a66978423077c02fff8421067bfafd790a02fd00ee800dd00c0c03b9819740304028e4350bf21885f57ce2e26797d5f7c5c43f36edbf8b8b898b9ce77898bbeeffa1083fa102417c2709f802e81204f025d001b981820017374dd784016e60180f02060205354df01c08f01807f00c02f, -- n = 537
    0x230007e318bfe2f8c7c018c3cc04013c0501bd6f3883e71919fce322579c613857c644c8922be2589fc60d84be1786fc8d453e14867e18873e1e887dc62a8b3c8c237e2e8bbc191344be2889be2187be1c863c8e017f0212837e1a85bc82021f877c180a740304ee806005cc0b3917457c8f23bd6f3883e7131912bcc9325e262dcb73e2e262f6bdbe89223e845117e81404110441e1404b98200c7378de7812e65595f0206059d67f05755df01c08f01807f00c02f, -- n = 561
    0x248007e4991fe47927c01923cc04013c0501bd7f3883e7191a7ce3225f9c62b8b7c644c8f243e3d8ffc6258abe2f8cfc93483e2c8c7e308d3e368e7dc642913c9224fe4691bc191f47be408fbe398dbe348c3c94017f022a897e328bbc8202378d7c180b7403052e806005cc0bb923487c95253d7f3883e7131912fcd2349e262e5b97e2e26301405e8f23be848123e8140411c471e1405398200d739ce77812e69da7f020605d976f05b16cf01c08f01807f00c02f -- n = 585
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take609 : Progression 633 → Progression 609 :=
  prepend (a := 609) (ws := [
    0x260007e6197fe5f987c01983cc04013c0501bd8f3883e7191afce322679c643917c644c9525be5595fc63d90be4792fc994b3e44927e48933e4e947dc65a973c98267e5e97bc192b4abe5895be5193be4c923c9a017f02428f7e4a91bc82024f937c180c7403056e806005cc0c392f4b7c9b26bd8f3883e71319133cdb36de262eebbbe2e2630bc2fe95253e84b12fe814041284a1e1405b98200e73c0f07812e6e5b9f0206061585f05ed7bf01c08f01807f00c02f -- n = 609
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend633 (h : Progression 633) : Progression 33 :=
  take33 (take321 (take441 (take537 (take609 h))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take34 : Progression 322 → Progression 34 :=
  prepend (a := 34) (ws := [
    0x8401f08820f08022f00421f00803f7102008f1d04412f05016f0641df10601af71d10781ff2402409f0741cf06817f06c19f0540efa005815f00380df01405f00c02f, -- n = 34
    0xe401f0e838f0e03af00439f301004f30701ef50a42bf0280bf0c433f06821f0a02cf03c19f09029f08026f0b430f310d437f40d836f40b82ef0240afd5950bc2ff0206017f0d032f0841af0b028f0ac27f03805f09420f0c02df0cc31f40209824f00781cf571304c12f800741df01807f00c02f, -- n = 58
    0x14401f14850f14052f00451f301004f53595d10d437f1b5d03c10f12c4df0d83df11c4af0a834f10c47f1204bf05425f1304ef0a060648620280bf15913110842f26460a620a0a06418f0c42ff0d031f13443f0ec36f0c02ef0b42af05005f60200a026fb91b1b0781df840cc33f01807f00c02f, -- n = 82
    0x34803e350d1e340d5e008d3e602009eb220fa44c6c4c44e143cdc1104bc6018bc41123c54163c1a0c7c5115bc55167c5a177dc46519fd2018182005214bc04a12bd040103c100f043e44c6443f388a629f88cc337862187b04e1378c630f8ba2d783602f8ac28f8b22af8b02a789020fb00bc2e781050104002e800d032f0701bf509825f0d435f01807f00c02f, -- n = 106
    0x40803e41101e40105e00903e602009e0280de1fa441f48c8b88c43278d898a83a0f7898f03d78e039f8ce35f8421e78c834f8d0367a88f63ef83e1078fe3ff850761d78e83978d63478dc3578fa3af8d433f8cc31784002f8d2337a0721c7a00de36f8404002e800dc1f87be11043e27a441f3898ba8c631f8741cfa0500ec3b78303002e15c57f0201304cf01807f00c02f, -- n = 130
    0x26401f26898f2609af00499f301004f01406f17ce20fa443f38988fe40f8984812f91c48791246790643f85025790042f908447b89264af84e14792e4bf8309224792247f91042785202f90a40790e41f91844f9011a45f8103006e8005cc02b84d12fc2a0a7c5f38d8988d635f8b88fa3ef89023fa04a137a012449783030604006e808018060f01807f00c02f, -- n = 154
    0xb1007cb22c3cb02cbc012c7cc04013c0501bc6f48b8c88fe7125c99f130a82bf298a8f284a4f26c9ff0b856f2609df270a0f712acadf0b42ef2bcaff0615454f2a4a7f2809cf0bc05f27498f27c9bf290a1f20294a3f0601dd00c1003385a163c300bfd447f38b8988f83e78989284a78a829fa056167a0154557830303012c4b7808e802060201c070f01807f00c02f, -- n = 178
    0xc9007cca323cc832bc01327cc04013c0501bc8f3885e911fc54155e17861e58967e1a8c1e57163e59169e5c177e255961e5f185ee2ea5d97be26198be1a06be6398fe042f8bde61181e5a15be5f979e1b00be5e171e05a965f805c96fe04ba00273010e19463f0dc36f18461f511bc3c8f3e240903e2624791fe25314de2f0bbe819067e62189e0c1800ba80674002e60201f07cf01807f00c02f, -- n = 202
    0xe1007ce2383ce038bc01387cc04013c0501bc7f3883e911bd23220f8bb2f7c5c5c4c4ce343c320cfcd6363cd1357c361bbcd435fcc032bdc4db377c350dbcdf37fc0dd36fc6d1b3d001710a428f81b26b799263f81b06a798a61786e02fd04002e808019d000b980770e237f8701bf8fe710bc4a92be2178a629bc41f4883e2fcbff1b06bf40cc34f40368daf005c66199e00b8be2fbc081801715254f802e25094f02288af01807f00c02f, -- n = 226
    0x1f200f9f47c79f07d78027cf980802780a03791e7107d2247a46441f48d8b8b8989cc7478701cf9dc7879d276f8783d79d877f9b0717b89e67af8761e79ee7bf81ea79f8f23c7a002e21705bf03c4eef384dff03c0ecf374daf0f405fa0208005d010043a00173010e1f47bf0f83df23ce217a46c41f16a5af898b887e350d4f1e077f40e43af403c8f2f005c721c9e0138d334fc0174002e2e0b8f0a02028ca3f026499f01807f00c02f, -- n = 250
    0x44401f44910f44112f00511f301004f01406f27d22e3220f9c48f4883e9171b17171313f900f0f83ff41908f40505f10886f41107f3c0faf7142d0df10442f43d0ff04350bf21484f4005c4328c9e084a0de7c9efe084209e7a9e5e2180bf4040c1000ba00873002e80608025c45111e22087ea2579c5c42f3885e320c8f10fce2761d9e42107e81f881e8085215e00b8fc3f3c01730101ce73f80ae32ccbf02f4bdf02060202a4a9f01807f00c02f, -- n = 274
    0x94803e95251e94255e00a53e602009e0280de579c41f489de9107d232362e2e2628b231e2208be8f241e8ca3be24125e8e23fe84225ee291a4be23891e93a4fe092a47e48921e800b88701bfc12147bd1143fc120473d0d42bc49017e8082020017401ce8005cc05389524fc4a127caf3885e9107d62178dc373c41f1e87a7883e41104f2408ff411446f4048922f005c8a229e013980371e679f806e37cdff0340d0f020304c1f02dcb7f01807f00c02f -- n = 298
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take322 : Progression 394 → Progression 322 :=
  prepend (a := 322) (ws := [
    0x50401f50940f50142f00541f301004f01406f2fce20fa450f4883e919131b17171314b930f1284bf4d938f4c535f1389ef4d137f4812af714ed3df1344ef4fd3ff04f53bf2749cf4005c43d0f3e09ca6de94a4fe09c269e92a45e2780bf400ba0200174020e8005cc05b8a127fc5013fcbf3885e910bd620f8eb3afc42f21284f883e46519f2709bf412c4cf404e93af005c96259e01b98037210847808e3b8eef0388e2f020340d0f0318c6f01807f00c02f, -- n = 322
    0x56401f56958f5615af00559f301004f01406f33ce20fa452f4883e919107d62e2e262a3291e280a3ea72a1ea4a9be2a155ea629fe9c285ee2a9aabe298a9eabaafe0aaaa7e54951e800b888420fc15153bd414ffc150533d3d4ebc55017e8027404002e8049d000b980c715a55f8ac2af99e710bd221fac41f1fa7ef898d898a3c8f7883e4b92ef2a0a7f414452f4054952f005ca2289e02398037402308c7808e40100f03d0f4f02037cdff0354d5f01807f00c02f, -- n = 346
    0xb8803eb92e1eb82e5e00ae3e602009e0280de6f9c41f48a9e9107d2263220fac5c5c4c55e583c5615fd665a3d61597c5a2dbd6459fd5056bdc56b5b7c5916bd6f5bfc16d5afcb52d3d0017111c46f82d2b37ab2abf82d0b27aaaa978b602fd004e80208005d00a3a0017301ae2e4b7f1705bf37ce217a444f5883e43d0ff149d27f1314cd33f131913151946f2d0b3f415c58f405a96af005cae2b9e023a008200174010500ae44912f041906f0203b8eef0390e4f01807f00c02f -- n = 370
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend394 (h : Progression 394) : Progression 34 :=
  take34 (take322 h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take35 : Progression 323 → Progression 35 :=
  prepend (a := 35) (ws := [
    0x8801f08c21f08423f00422f00803f1501405f04011f04c16f04814f0601ffb105c18f307c20f040300cf0701bf4c06c1af06417f05410f62408003c0ef01806f00c02f, -- n = 35
    0xe801f0ec39f0e43bf0043af301004f506c1df590240af0b42ff08026f03c1af09c2bf07024f0a82df31910d838f240280bf0d435f080208240804c12f09022f0bc28f09823f08c21f08820f03805f07c1cf600741bf5d309425f1505815f0d034f40b02cf01807f00c02f, -- n = 59
    0x52007c53147c5114fc0114bcc04013ec1f48b886c1c78b82008f88c24786a1e787820f8281378721ff886237988942678260a78a0287810304811f88a21fe889022f87e1df8741af82a02f8882178103042121405213f885eb50dc37f539108c22f4c1344df0200f43df0200c030f01807f00c02f, -- n = 83
    0x6a007c6b1a7c691afc011abcc04013c0501be46441f48c8d8320d78a42a783c18f89e2978a62afa0b83078ac2cf8c2337e8b8b88c632f83a0f78d03478621878cc3278ca31f8c42ff8b228f8c02e783e02f8ba2c78c831786017fb010404002e80800d032f0801ff3171310f43df107c25897e1785de338cfe0c041800b980174002e0d435f01807f00c02f, -- n = 107
    0x82007c83207c8120fc0120bcc04013c0501bdc44f3883e7191b07c20f1a86cf0903df19c6af1ac6df41d078f1b871f1e47efd171711ec7df08c24f20080f0f43cf1f87cf1f47bf1e877f1c469f1e074f09405f1d470f1f07af0f03bf6020806005cc023990400fbc542709bd44c44611bc454153c5c4c46318fc3b0ebc7f1ffc1808300173040103004e12449f01807f00c02f, -- n = 131
    0x13400f9364cf9324df8024d7980802780a0378de71719191717131b08c24f20884f0a849f1fc82f20c85f423090f21889f24496fd1717124c95f0a42af26098f12448f25894f25493f2488ff22481f2408cf0ac05f23488f25092f12047f6005cc0c10100c0c03384c12bc2c0afcc6c454153c5c5c4c5c4c5c5c47a1ebc4711bc9725fc1824097c8300820181801730304002ea014451f01807f00c02f, -- n = 155
    0x59003e59963e58967e00965e602009e0280de37a441f38c8c883eb124493f1913130a42af2a0aaf280a3f124095f25c9bf0b454f25099f2609cf312b0aef0b02df2c0b0f0214c52f2aca9f27098f0b805f6025490f26896f28ca0f05d004f93be1400ba02018017400ce16457f0bc2ef15455f511fc380e1e2e20f884213c48e23bc52147d02a0aff0200809e27bc04730103004e1bc6ff01807f00c02f, -- n = 179
    0x32801f32cc9f324cbf004caf301004f01406f1fce20f9c6441f484c13f9324df894052f95e59f86630795858f9605a794853f98b8c89895255f889e310c6f0c833f320c8f0217c5ef0dc5b96be04100c042388de4e135e53949e5a161e1a00be58959e052941e5915df000ba018017300ee19463f0d434f18461f511845f0bd62179c4c645c41f4892e4bf8bc2efa04e14788e2d8b6f0202a8aaf060a02025495f0206021886f01f87ef01c070f01807f00c02f, -- n = 203
    0x38801f38ce1f384e3f004e2f301004f01406f27ce20f9c6445f3889eb0d837f328ccf0f06df31ccaf32ccdf4350d8f338d1f364defd1757136cddf0ec3cf380e0f1b46cf378dcf374dbf368d7f344c9f360d4f0f405f354d0f370daf1b06bf6015cc02ba0180173012e1c06ef0f83df1fc4390fe24791fe2e26250141e256159e3225c973e358d5e6f9bfe1c875ec041801ba818082801740103002e60202288af01807f00c02f, -- n = 227
    0x1f400f9f67cf9f27df8027d7980802780a03795e7107ce322e3224f8d535fc644c5c3c0f7cef3c7ce93b3c4e239bcdb383c411e7cd837bcdc387dc4f43dbc3f103cf83e3c18781dfcf23c3ce1373c40017cde363c0e638bcdf36bcec3a7d808200e538fc0974030403002e6029c3e0f5e21083e579c4c645c4c5c4c4b62dbc4c4cd337c771dbd03d0fbd020300830180271a068780ae60602060298a6f02789ef01c08f01807f00c02f, -- n = 251
    0x22400fa2688fa2289f802897980802780a03795e9171912fce20f9c644ee3c3c644fc3fbc3f103c4f23d7d06423cf13e3cfe40bc4621fcfb403d02417d44c50c43bc4210fd10443c10e433c86217d01013ffc6a1a7cf93dfcf63cfc810840fcff3efcf53cbc43017e00820180173016e80608029c45111e2388de262288be25f9c5c44f1886278b8d8b8989da76f90a427a010506010504010304040400ae31cc7f02060202b0acf01c08f01807f00c02f, -- n = 275
    0x95003e95a53e94a57e00a55e602009e0280de5fa45c644df3883e71913141908f19145116f11446f14290df47920f42510f4591af13093f44d18f4691df513149126f12049f4a128f049924f24891f4046517f1d073f4450ff4390bf204811bf45d13f4350af12405f8005d00c00b980d740304016e25894f1344cf1312c4bf133ce2e2378d9367c4f33cfc5c4c50240bc91243d0082830082820017304010300ce370dcf02060202ecbbf01c08f01807f00c02f -- n = 299
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take323 : Progression 443 → Progression 323 :=
  prepend (a := 323) (ws := [
    0x50801f50d41f50543f00542f301004f01406f33d22e3227f9c41f38c883e47920f1914b12ef12c4cf148925f4d938f48528f4b932f1489ff4ad30f4c935f51314f13ef1384ff50140f04f93cf2789df404c52ff1f87df4a527f49923f204e133f4bd2bf49522f13c05f8009d00c00b980f740304018e288a0f14c52f1314451f137ce2e2378e83a3c5c6c5c4c51745fc9d273d0082830082820027304040400ee3acebf0206020328caf01c08f01807f00c02f, -- n = 323
    0x15a007d5b567d5956fc0156bcc04013c0501bcdf4883e913fce20f9c41f4887e717550d45f15055f53d51f4f944f51d4bf158aaf51149f52d4ef154d56f54553f15456f56158f055954f2a4a8f40c0222087f05494ff5053ff55150f52947f51942f16005f52546f11d000b98017301ee8005d006b8ae2b3c59163d44ef4883e9107c781e1e2e20f9c6c4c52e4bbca829fd053153d55557c20148523c047404024691f84014e3ccf3f020390e4f020364d9f015c57f01c08f01807f00c02f, -- n = 347
    0x5c801f5cd71f5c573f00572f301004f01406f3bd22e3229f9c41f38c887e53950f1915715ef15c58f154955f59968f54558f57962f178b7f56d60f58965f51315b16ef1685bf5c170f05b96cf2d8b5f405855ff24891f56557f55953f205a163f57d5bf55552f16c05f8011d00c00b981374030401ce2e8b8f17c5ef131745df13fce2e24790c433c52a4abc5324cbc5c4c541507cb52d3d00828300828200473040103010500ee43d0ff02060203a0e8f01c08f01807f00c02f, -- n = 371
    0x31400fb16c4fb12c5f802c57980802780a0379fe91719157ce20f9c6444f2ccb478c8ae8bb78ba2f78ad4b6fafcc07ad2b87aecbd78c861fae6bc7af4befa898b08c378c030fb10c47830cc2798460fa02f2bbf9384dfae2b7fadcb5f90300bdfaeeb9fadab578c202fc00ae806005cc0aba018200f718c6278ca327898c631f8a1e717127c8f23de29e279e2a3a8fe2e262ab2ade60981e804141804141002b98200818017500ee48521f02060203dcf7f01c08f01807f00c02f, -- n = 395
    0x68801f68da1f685a3f005a2f301004f01406f47ce262e3222f9c50f4883e911bce2e2c5b1be330cfecbb33ec3319ec7b27e3419dec6323ec9b2de2cdb3deccb37e338d1ed0341e0cf339e66999e818045314be0cd32fec4b0fece331ec931fec7315e3500bec8b1de3ba00174020e6015d00c040c08b8d133fc6b1abd1f3898b898c889e71314bd2ff154150f13158962f1315b56df330cbf406759df08064190f01dd000ba00275010e4c932f04a92af02060c042108f01a469f01c08f01807f00c02f -- n = 419
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take443 : Progression 539 → Progression 443 :=
  prepend (a := 443) (ws := [
    0x6e801f6edb9f6e5bbf005baf301004f01406f47d2262e322bfa441f4883e911bda340d3ed1349e391b3ecfb45ed1b4be8d6361ed3353ed8b6dfa2e2e2d9b6be388e5edc371e6c9b1edb369edab67ed935fed4b43ed8359e3980bed6b51eda365e6c1afec0c033a00174002e805dd00c041008b8de373c741cfd3f48b898c8a4e93f8d883eb13158d63f1315bd6ff1315e97af13161585f35cd6f6ddb7f06020c041a46af401dd000ba001740102ccb3782baaef85014ea02060802045515f036cdbf01807f00c02f, -- n = 443
    0x74801f74dd1f745d3f005d2f301004f01406f4bce262e322d79c41f4883e911fd6370dfedd379e3c1cbedbb75eddb7be8e2391edf383ee4b9dfa2e2e2e5b9be3b8f1ee83a1e729c9ee7399ee6b97ee538fee0b73ee4389e3c80bee2b81ee6395e721c7ec043a00174002e6069d00c040c0938ea3a3c7a1e7d3f3898b898c8a6a9af898d883eb1315d174f161585f13164190f13166d9bf38ce2f73dcff06020c021bc70f21d000ba008180372eebbf82dcb7782c4b17814ea02060c049124f039ce7f01807f00c02f, -- n = 467
    0x1ea007deb7a7de97afc017abcc04013c0501bd3f4885e916fd221fa46448f58ea3b7ba4ea78fc78fb9ee97ba6eafa3b8f07bacecfbc2f37e8b8b8bc6f2f8fa3f7bd0f479e2787bccf27bcaf1fbc4effbb2e8fbc0ee78fe02fbbaec7bc8f179e077fb012e80800dd00dba00274026e3d4f3f2007ff5153d2217a44c549527c6c41f5898b0ac2f898b34cd7883e6c1b0f3bceef79de7f06020c1d877f29cc02ba0037310c4782febff85014e5314cf02050140f0204c932f01807f00c02f, -- n = 491
    0x202007e03807e0180fc0180bcc04013c0501bd4f4883e719177d221fa46449f58f63e7bd4f679087efbcef57bd6f6fa3e8fc7bdcf8fbf2ff7e8b8b8bf6fef906427c010079fa7e7bfcfe7bfafdfbf4fbfbe2f4fbf0fa790a02fbeaf87bf8fd79f87dfb014e80800dd00eba0180174028e400fef21885f57d2262e263221795e57bc6c41f5898b2ecbf898b5ed7f883e715c5f3ecfaf7fdfff06020c1f07df2dcc02ba0047334cd78322c8f85012e58561f0206052d4bf02050140f01807f00c02f -- n = 515
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take539 : Progression 563 → Progression 539 :=
  prepend (a := 539) (ws := [
    0x21a007e1b867e1986fc0186bcc04013c0501bd5f4883e71917fd221fa4644af5902417c0502791484fbff017c0702fa419087c0d04fc230b7e8b8b8c270af912457c310c7a12847c2d0a7c2b09fc2507fc1300fc2106791602fc1b047c29097a1083fb016e80800dd00fba018017402ae4310af2308bf5bd2262e263221f9705c3c6c41f5898b52d4f898b88e27883e769daf41d06f85e17f06020c20883f31cc02ba0057358d678346d1f85012e5cd73f020605695af02053d4ff01807f00c02f -- n = 539
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend563 (h : Progression 563) : Progression 35 :=
  take35 (take323 (take443 (take539 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take37 : Progression 325 → Progression 37 :=
  prepend (a := 37) (ws := [
    0x9001f09423f08c25f00424f00803f39171b02409f0781ff105c1af0701ef04417f5108422f48060a0280af04c12f0801bf05814f05413f06816f400400ff01405f00c02f, -- n = 37
    0xf001f0f43bf0ec3df0043cf301004f9d108c25f02c0cf0c433f08426f0b02ff0a42df0401bf08828f0b430f310d437f400300df0e439f0206819f0d032f09821f03c05f00a024f0b82bf2080a404a00781cf51508020f7506418f0e038f02009c27f00741df01807f00c02f, -- n = 61
    0x2a003e2a8a7e298abe008a9e602009f217863e05017e1e87fe1405de1c077e0984fe15869e1b075e1c879e2784d13fc1104bc5214bc037104410f8801f78781cf8741b786815f8761c782402f87e1efa132420054147ab883e750dc37f131b535308420f0414050f012048f0200c832f01807f00c02f, -- n = 85
    0x36003e368d7e358dbe008d9e602009e0280de1fa444411bc644c5c18067c5f187c59173c45215bc4b143c1d0c7c4813bc4c147ec4661a3c1b073c6a1abc28300bfc62183c51133c1c017c4e123c05614bc4f12bc5c167d808202c0afc5514fc2003706a19fe83eb1317111c47f190ac2af18c63f90bc2ef40641af4019465f020c0606020800f43df00c832f01807f00c02f, -- n = 109
    0x21001f21483f20c85f00484f301004f01406f910fce2632322310c9e262e0f03fe3c0f5e390ebe2308cde358dfe1107de340dbe360e1f223f101e10845e41105e101e879e3d8f3e380d9e1180bf80330c3e370d5e3a8e5ec040398e3e1010040c01ba0042103c2408fdc43f48e898e8b88d234f8c8781dfa03e107a0500ee3bf830103002e6014852f02010441f01c08f01807f00c02f, -- n = 133
    0x9c007c9d26fc9b277c01273cc04013c0501bc5f3883e7191319131711fc81f191309025f24493f11e47ef20c87f0a04af20085f21088f2288df7125898f09c28f2689af0612448f25092f2348af22084f0a405fc01f879f21882f208022c89f060208020806005cc02b84d12fc2a0a7c5f38d8b898e88ec3b789023fa04a137a0501011846784004e60808018060f01c08f01807f00c02f, -- n = 157
    0x5a003e5a967e5996be00969e602009e0280de37a44c5c4c6443f589892a4bf8c8985415f95255f89224b79364ff85c2b79304ef93850794452fb895c58785a177964597830aa2a795855794a5179404e785e02fe012c48f93c4d7904014650f8105006e802060208019c2c8afe1805fe3fa45c41f48908427891e47f8a829fa056167a0501014852785006ea020c080201bc6ff01c08f01807f00c02f, -- n = 181
    0xcc007ccd32fccb337c01333cc04013c0501bc8f4885e911fc55159e18063e5996be1b8c5e58167e5a16de5d17be256965e60189ee2ea5e97fe263191e1a86de65195e0c308c1e62185e5b15fe5f175e1b00be6097de05b969f805d973e04ba00274010e19864f0e037f511bd626241907e26248923e254151e300bfe819869e806298be0c1800ba80674004e801f47df01807f00c02f, -- n = 205
    0x1c800f9ca71f9c672f802727980802780a03791e9107ce32217a4642c0b7cb22d3cc3323c3b1b7cc031bc4be30bcc532bcb82efdc4c644bf307c44f389bc7078721d79c4717830d835f88e334cbf08020614450f2d4b3f2ecb8f0308bef324c4f0e805f318c0f320c3f808009d00c00ba00870e43878781df8dc377a8a027f85eb113d2322e20fac4c5c4b02c3c6b1abd0102d0bbd00474018e63f8604002e80298a6f02060a0202388ef01f47df01807f00c02f, -- n = 229
    0x3f001f3f4fbf3ecfdf004fcf301004f01406f27d220f9c6447f38661a79946679b67078823cf9b06f789ac6d79ba7179a069fb883e354d7f117c7a9efe1f881e7d1f5e043c0efe238e538fc01730b82df99a65f9a668781b46b79c26e788002f9bc6c79c06dfb00ee806005d004b87e1f3c42107c7a1ebd45b16bc2f588be2789ef17131910bc5d977e26398fe3b8ede01a06be802ba0280d9367c202001717c5f7810304002e2749df022489f01807f00c02f, -- n = 253
    0x45001f45513f44d15f00514f301004f01406f2bd220f9c644af38721d79c47279e67c788e42f9e07b789dc7979ea7d79d075fb883e3b4eff117c86a1fe2288de89225e0442107e238fd3efc01730cc32f9ca71f9d674781e47779f27a788c02f9ec7879f079fb014e806005d005388a223c4811fc8621bd465193c2f588de2b4adf17117c6699be26f9bfe41905e01d077e802ba0280f13c7c20200371a06878103004e2b0acf025495f01807f00c02f, -- n = 277
    0x96003e96a57e95a5be00a59e602009e0280de57a45c6443f388fe71317171910bd62e2e2628d239e2288de91249e8ea43e24929e90247e8622de6293251e24093e95255e1849925e800b88711c3c12548bd1544fc124483d1143bc4a017e803740303010300ee600dd00c10053897257c4b12bcbf38b889e710bc6f1bde2e262e2e2627f9ffe49123e82308fe93a4fe00b918463c0573030604004e384e1f034cd3f02060202e4b9f01c08f01807f00c02f -- n = 301
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take325 : Progression 445 → Progression 325 :=
  prepend (a := 325) (ws := [
    0xa2003ea2a87ea1a8be00a89e602009e0280de5fa45c6444f3895e9171910fd62e2e26299269e25899e9d279e9aa73e27941e9c277e9225de629f281e2709fea1285e184f93de800b887b1ebc13d4ebd2d4afc13c4e3d2949bc50017e804740304014e6011d00c1005b8a3287c51143ccf38b88be710fc799e7e32262e2628a229e4f13be82609be9fa7fe00b9304c3c0673030105006e3d8f6f0394e5f0206020320c8f01c08f01807f00c02f, -- n = 325
    0x57001f5755bf56d5df0055cf301004f01406f33d22e3222f9c4bf48b8c889eb17171315294cf14452f54954f53551f154acf54153f4f146f3155958f15055f5695af0c2acaaf4005c442909e0aaaa5ea2a87e0aa2a1ea0a7de2b00bf402ba018200b7300ae80608031c5795be2b8ade6f9c5c46f3887e41505f145d17f13171314a529f2a8a9f414853f55d57f005ca4291e03b98180175006e42108f03dcf7f020602035cd7f01c08f01807f00c02f, -- n = 349
    0xba003ebaae7eb9aebe00ae9e602009e0280de6fa45c6450f38b883e71719117d62e2e262b12c9e2b8b1eb52d9eb2ad3e2d971eb42d7eaa2bde62b72e1e2d0b7eb92e5e185b96de800b888f23bc16d5abd5d56fc16c5a3d5955bc5c017e806740303002e606041d00c1006b8bb2e7c5d173cef38b88fe41d07f1717107ce2e2632262a328de5b16be82c0b3eb7adfe00b960583c047292a4f810303026a9af830400ee4290af0206020398e6f01c08f01807f00c02f, -- n = 373
    0xc6003ec6b17ec5b1be00b19e602009e0280de77a45c6451f38b885e7171911bd62e2e262bd2f9e2e8bdec1309ebeb03e30989ec0307eb62ede62c3311e300c3ec5315e1861985e800b8899263c18560bd755cfc184603d715bbc62017e807740303004e606045d00c100738c7317c6318bcff38b891e46519f171710bce2e26322ac2b1e61183e82f0bfec3b0fe00b9785e3c06750103030294a57830400ee4711cf02060203d4f5f01c08f01807f00c02f, -- n = 397
    0x69001f695a3f68da5f005a4f301004f01406f3fd22e322a79c41f38b8b8c88feb171713164994f18c64f6699cf65599f19cd0f6619bf6118ef31679a0f19867f689a2f0c33ccef4005c451945e0ceb35ec6b17e0ce331ec4b0de3400bf4043a01818180173028e8060803dc699a3e348d1e879c5c48f2509478b883e717171319107cb9ae7e6719be8320cbecfb3fe00b990643c0572ecbb78103030302b6adf84014e4ad2bf020602041104f01c08f01807f00c02f -- n = 421
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take445 : Progression 541 → Progression 445 :=
  prepend (a := 445) (ws := [
    0xde003edeb77eddb7be00b79e602009e0280de87a45c6455f3885e7171719123d62e2e262d5359e348d5ed9369ed6b63e369b9ed8367ece34de62db371e360dbedd375e186d9b5e800b88ad2b3c1b56cbda568fc1b46c3da167bc6e017e80974030303004e6055d00c100838df377c6f1bbd1f38b893e4e93af1710bce2e2e2632262c2b0be6d1b3e8350d7edbb6fe00b9a86a3c077310c478103030302e0b8784014e4f53df020602044d13f01c08f01807f00c02f, -- n = 445
    0xea003eeaba7ee9babe00ba9e602009e0280de8fa45c6456f3887e7171719127d62e2e262e1389e378e1ee5399ee2b93e399d1ee4397eda37de62e73a1e390e7ee93a5e18739cde800b88b72dbc1cd72bdbd6efc1cc723db96dbc74017e80a74030303006e6059d00c1008b8eb3a7c751d3d2f38b895e5314cf1710fce2e2e26322cbb2fe731cbe8380e3ee7b9fe00b9c0703c097501030303030ac2f84014e53d4ff020602048922f01c08f01807f00c02f, -- n = 469
    0x1ec007ded7afdeb7b7c017b3cc04013c0501bd4f3883e719173ce2e2e2e322379c4c5cd73fc644c781e7de178fc5c973bdd375fc7c3cbdd0757dd4763dda777dc5e67a3c7b1f3dea7abc18f13c3de478bddd76bdd8753c7d017f01ce727dd674bc8201db767c0818067403030303038e806005cc0a38f53cfc7e1f7d4f3883e71319117cadab7e262c4311e2e2e2e2e262d8361e781dfe83c8f5e814040ee3b9e140c03b9818181820047316c5f816e5795ef020604fd3ff04d535f01c08f01807f00c02f, -- n = 493
    0x204007e0580fe03817c01813cc04013c0501bd5f3883e71917bce2e2e2e3223f9c4c5e579fc644c7e1ffdf97efc5e179bdeb7bfc823fbde87b7dec7c3df27d7dc5fe803c8120be0280bc18fd3f3dfc7ebdf57cbdf07b3c83017f01e6787dee7abc8201f37c7c081807740303030303ce806005cc0ab9013ffc8420fd5f3883e7131911bcb6adbe262cd335e2e2e2e2e262e2b8be7e1f7e83f901e814040fa3e9e140c043981818182005733acef816e5c170f020605394ef051144f01c08f01807f00c02f -- n = 517
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take541 : Progression 613 → Progression 541 :=
  prepend (a := 541) (ws := [
    0x21c007e1d86fe1b877c01873cc04013c0501bd6f3883e719183ce2e2e2e322479c4c5fd7ffc644c84217e1184fc5f97fbe0381fc8842be00817e04823e0a837dc616863c87223e1a86bc1909423e1484be0d82be08813c89017f01fe7e7e0680bc82020b827c0818087403030303040e806005cc0b390d42fc8a227d6f3883e7131911fcbfaffe262d6359e2e2e2e2e262ed3b5e8420fe84290de81404106419e140c04b981818182006735ed7f816e60982f020605755df054d53f01c08f01807f00c02f, -- n = 541
    0x234007e358cfe338d7c018d3cc04013c0501bd7f3883e71918bce2e2e2e3224f9c4c61585fc644c8a22fe298afc61185be1b87fc8e45be18877e1c883e22897dc62e8c3c8d23be328cbc1915453e2c8abe2588be20873c8f017f0216847e1e86bc820223887c0818097403030303044e806005cc0bb91945fc9023fd7f3883e71319123cc8b23e262df37de2e2e2e2e262f7bdfe8a227e845919e81404112449e140c0539818181820077382e0f816e65194f020605b16cf058962f01c08f01807f00c02f, -- n = 565
    0x24c007e4d92fe4b937c01933cc04013c0501bd8f3883e719193ce2e2e2e322579c4c62d8bfc644c90247e4190fc6298bbe338dfc9448be308d7e348e3e3a8f7dc646923c93253e4a92bc1921483e4490be3d8ebe388d3c95017f022e8a7e368cbc82023b8e7c08180a7403030303048e806005cc0c392548fc96257d8f3883e71319127cd1b47e262e83a1e2e2e2e2e26302409e9023fe848925e8140411e479e140c05b98181818200873a6e9f816e699a6f020605ed7bf05c571f01c08f01807f00c02f -- n = 589
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take613 : Progression 637 → Progression 613 :=
  prepend (a := 613) (ws := [
    0x264007e6598fe63997c01993cc04013c0501bd9f3883e71919bce2e2e2e3225f9c4c64591fc644c9625fe5996fc64191be4b93fc9a4bbe48937e4c943e52957dc65e983c9926be6298bc192d4b3e5c96be5594be50933c9b017f0246907e4e92bc820253947c08180b740303030304ce806005cc0cb9314bfc9c26fd9f3883e7131912bcdab6be262f13c5e2e2e2e2e2630cc33e96257e84b931e8140412a4a9e140c06398181818200973caf2f816e6e1b8f020606298af060180f01c08f01807f00c02f -- n = 613
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend637 (h : Progression 637) : Progression 37 :=
  take37 (take325 (take445 (take541 (take613 h))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take38 : Progression 326 → Progression 38 :=
  prepend (a := 38) (ws := [
    0x9401f09824f09026f00425f00803f751d3b0300cf10641bf07c20f04817f0701ef5108823f2a042601c07f05c16f06818f0841df404c11f05013f800400ff01405f00c02f, -- n = 38
    0xf401f0f83cf0f03ef0043df301004f515d309427f0300df0d838f0c835f08828f0a02df0b431f0401bf0a42ef0dc39f0c0340efb10e83af404c4a0c0604c12f0801ef0bc2bf0d432f03c05f0a825f0b82af09c24f07c1df1d73509826f06017f20640b02cf408421f01807f00c02f, -- n = 62
    0x55007c56153c5415bc01157cc04013d6e6d4340dbc740f043c43117c3e107c380f3c2d0cfc4411bc1609fc41113c3f0a229fe5209224f8501006e1bf81004fd898b8d887e1ffadc8a4297804e12848f4ca20406819f0c42ff0c02ef11c43f1083df05405f11842f0ec38f840a828f1506017f0ac2bf01807f00c02f, -- n = 86
    0xda00f8dc3678d837780236f980802780a03787e71911204af1305817f1705ef15c5af11184bf14455f07432f13853f14856f07ce2338d3e0d839e358d7e0c04041785de2f8bbe2d0afe2989de0e00be82588de2a0a1e2a8a3e416859e2d8b3e100c01b8350cfc1e077c2f48c8d889a26fad85c16fa02e0c7a0400c230f80b02c7802e806010040f01807f00c02f, -- n = 110
    0x85007c86213c8421bc01217cc04013c0501bc1f4883e7107d232322358dbe260f841e3d0f9e3a8f1e378e7e11881e360e3e380e9ee23f903e11047e41907e0c1f87de3e8f7e3a0e1e1200be388d9e398dfe3c0ebe403c8efe10101000b980174002e10c41f09424f0bd2262e22b8afe20f9c4691a7c4721cbc3e0f7d020087d007e1fbc0761dbc180173002e8015455f0201284af01807f00c02f, -- n = 134
    0x27401f2789cf2709ef0049df301004f01406f17ce20fa446f10642f8984a1379244a791a48790e45f85226790844f910467b892e4cf85014f9364df8309625792a49f91844785402f91242791643f92046f9012247f80ce8005cc02b84f137c2b0abc5f3898c8988de37f890240f89424fa04c13fa012c4b78303010c437806e80201a86af018862f01807f00c02f, -- n = 158
    0x5a803e5b169e5a16de0096be602009e0280df222f9c41f48c8984612790a43f89224b79364ff85c2b79304ef93850792049fb89891a47f892a4bf885e912bcb1f0b42ef2ccb3f0815454f09c51943e04b92be040c1f87de4410de49921e50139e1780bf804b123e4f135e4101000b98057400b22bf86017f887c1efa883eb107ce2398e7e20f881207c646c494253c645414fd024097d00371445178606011645f8103002e801c471f019866f016058f01807f00c02f, -- n = 182
    0x33401f338ccf330cef004cdf301004f01406f0bce322179c4c646445f38a85a17795255f9645af86c31795e59f9665b797a60f896c5cfc8960597898dac898e64f8681af99665f840c230790209e27797e5ef9765c786a02f9705a7815a53f96857f97c5e78600ae8080206009d00c013867197c370dbc6318fd44c6cd45c43f3883e7107c4a92be2e254151e32300bfe819067e800ba80828080ae2bbc200271304c7802ec020c83f020c01b06cf01807f00c02f, -- n = 206
    0x39401f398e4f390e6f004e5f301004f01406f1fce20fa447f38c883e2fcc1f1717131348d4f0cc34f368dcf354d9f0dc70f360dbf310cef7137ce1f0d837f38ce3f0384dff1bc6ef4005c42a0a7e06e9b5e66997e06e1b1e6498de1c00bf41000ba0180774002e601dc398e3e1c871e3f9c42f48d883e2a0a8f1710fc61987e370dbe81a06be806f1bde00b8d0343c0171846178103002e2acabf0a02025896f02308cf01807f00c02f, -- n = 230
    0xfd007cfe3f3cfc3fbc013f7cc04013c0501bc3f4885e7107d225f9c41f48d8b8b8989d47678721d79e47a79da78f87a3e79e079f9b8737b89ee7cf8781ef9f67df81f27bf8f63d7a002e21785df03d4f2f394e3f03d0f0f384def0f805fa0208005cc05ba00173004e800dc3f8fbe1f87de17a443f3885e9131b10bc5e179e2e2178d8363c4e83a3c7a1e7d03a0efd00f63dbc080eb3afc0271ae6bf84004e2fcbff02c0b0f020290a4f02689af0202288af01807f00c02f, -- n = 254
    0x45401f45914f45116f00515f301004f01406f27ce20fa44df38c8c898d8b8b898a0482787e207a14867a0a84f886447a1085f9e87f7b8a1e88f88421fa2689f822287f90e437a002e21a067f04350af3f4fbf043108f3e4f6f11005fa005d0100c06ba00173012e22c89f11444f27ce217a441f5883e330ccf131713171313bceff21885f410041f404390ef005c80201e00ba0017301c671f806e33ccff030cc3f0202d0b4f02a8aaf01807f00c02f, -- n = 278
    0x12d007d2e4b3d2c4bbc014b7cc04013c0501bcaf3883e913fce20fa4646c5c5c4c51a473c4511bd22493d1d487c49253d2048fd0c45bdc5274a7c48127d2b4afc12949fc9324bd001710e438f824a917a2a89f8248907a2287789402fd010404002e603dd000b980a712e4af89625795e710bd2217ac41f1bc6f7898c89f07c7883e42108f24891f411847f4049926f005c8c231e01398027301ec7b7806e384e1f0354d5f02030cc3f02e4b9f01807f00c02f -- n = 302
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take326 : Progression 446 → Progression 326 :=
  prepend (a := 326) (ws := [
    0xa2803ea3289ea228de00a8be602009e0280de5fa441f48a1e919191317131b17171314c934f12c4cf4e93cf4d539f13ca0f4e13bf4912ef714fd41f1384ff50d43f05053ff27c9ef4005c43d8f5e09ea75e96a57e09e271e94a4de2800bf400b98082020201074002e802dc51943e288a1e67a441f4885eb10bc789e3e20f9c41f68a3a8ef93c4efa09826fa027c9f7802e4c130f009cc00b9801721685f808e3d0f4f0394e5f02034cd3f020320c8f01807f00c02f, -- n = 326
    0x2ba00fabcae7ab8af7802aef980802780a03799e7107d229f9c41f48c883eb17171315294cf14452f54954f53551f154acf54153f4f146f7155d59f15055f56d5bf056557f2acaaf4005c44310be0aaaa5ea2a87e0aa2a1ea0a7de2b00bf4013a0200173026e8005cc0638af2b7c5715bccf3885e9113d620f90240bc4c51745fc52248bc41f26499795454fa0a429fa02acab7802e52148f011cc013980172348d7806e41505f03e4f9f020384e1f035cd7f01807f00c02f, -- n = 350
    0xba803ebb2e9eba2ede00aebe602009e0280de6f9c41f48abe7107d2263220fac5c5c4c562593c57163d6a5b3d655a7c5b2e3d685afd5457bdc56f5c7c5a16fd735cfc1715bfcb72dbd0017112047f82dab57abaadf82d8b47ab2ab78b802fd004e80208005cc0aba0017301ae2ecb9f1745cf37ce217a445f5883e45114f14a529f14dd37f13191315294af2d8b5f416059f405b96ef005cb02c1e023a0082008180275008e45d17f042d0bf0203c0f0f0398e6f01807f00c02f, -- n = 374
    0x63401f6398cf6318ef0058df301004f01406f3bd220fa456f4883e9171910bd62e2e262bd2f9e2e8bdec1309ebeb03e30989ec0307eb62edee2c3b13e300c3ec5b17e0c4b0fe61985e800b8899263c18560bd755cfc184603d715bbc62017e803740304002e8059d000ba00e718e62f8c63179fe9107d222fac42f24e93f8a789e7898a96a5f898b898abeaff98460fa0bc2ffa030cc37802e5e178f015cc0c01ba00175008e4a92af046d1bf02040100f0203d4f5f01807f00c02f, -- n = 398
    0x1a5007da6693da469bc01697cc04013c0501bc9f488be7107d22df9c6446f38b16c6f898ce347b34ce7b2acc7b1ec9f8d6687b18c8fb20ca7b8b3ed0f8d435fb46d1f8319e677b3acdfb28c878d802fb22c67b26c7fb30caf90332cbf8300ce80606dd000b980574012e34cd1f1b46cf2bd22279c42f4889eb107c9a269e2a6299e2e262b8ae3e2c5315e6719be8340d3e80cf33de0c0c1403b9820077500ae4dd37f04ad2bf02044d13f042509f0203c8f2f01807f00c02f -- n = 422
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take446 : Progression 470 → Progression 446 :=
  prepend (a := 446) (ws := [
    0x1bd007dbe6f3dbc6fbc016f7cc04013c0501bd0f3883e916fce20fa441f4887eb17171316a9acf1a46af6c9b4f6b5b1f1b4dcf6c1b3f671a6f716ddb9f1b06df6edbbf06e5b7f36cdaf4005c45715be0dab65ed2b47e0da361ed0b3de3700bf4023a00174002e606dd000b981071be6ef8de377a1e710bd2247ac41f294a578abeaff8aecbb7898b02c0f898b18c679b46cfa0d435fa036cdb7802e6a1a8f019d000ba008180575008e5354df050541f0204751df044d13f01807f00c02f -- n = 446
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend470 (h : Progression 470) : Progression 38 :=
  take38 (take326 (take446 h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take39 : Progression 327 → Progression 39 :=
  prepend (a := 39) (ws := [
    0x9801f09c25f09427f00426f00803f1501405f04813f05418f05016f06821fb10641af75108c24f46040300cf0781df4c0741cf06c19f05c12f62408004410f01806f00c02f, -- n = 39
    0xf801f0fc3df0f43ff0043ef301004f97308423f0340ef0dc39f08027f0b832f0441cf0a82ff0982cf0cc36f0e03af0c0380ffb10ec3bf0701bf0e838f09c20f0c82ef04005f0b428f0d833f0e437f02060846207c1df1910a429f5305815f6084a020600781ef01807f00c02f, -- n = 63
    0xac00f8ae2af8aa2bf8022b79808027a9ab8c81405f8701d782a14786c1cf8721df8741e787a20788c26fd8ab88622f883e14854f6a0a011044f2c02c0cf513171310dc37f131951512048f114c53f424209023f1384cf12446f05805f411441f0f036f4012c49f01003ef060200b82cf05c16f040a429f01807f00c02f, -- n = 87
    0x37003e378dbe368dfe008dde602009e0280de1f9c4c6444b137c4c17063c5e183c59173c44a13fc5315fc1c0cbc50157c54163cc644671a7c1b073c6c1b3c2008300bfc6117fc58153c1d017e804f12bc5614bc5c167c805d16fc2d0b3e0081803706a19f83c0ef85e9191911304cf0b02bf19465f90bc2ef006019f408018c63f01685af02080806010040f01807f00c02f, -- n = 111
    0x21801f21c85f21487f00486f301004f01406f17ce20f9c644c6c1f083c6e1c3c250ffc6b1bbc6f1c7d0781f3c721d7c7d20bf45d5c47f207c24097c84213c3f0fbc82203c811ffc7e1efc751b7c7c1e3c26017c791d3c801fbc3e0f7d8017403002e6015c21081e1384de1784a12bc455157c5c4c46619bc3d0f3c8320fc2208fd80830082008180173002e1344df01807f00c02f, -- n = 135
    0x4f003e4f93be4e93fe0093de602009e0280de2fa44c6446f10642f898b84a1379284b791c48f90e45f85226790844f910467989304d785014f9384e78109625792e4af91844785402f91242791643f922477b01011e46f80ce80208015c2889fe15855e2689bea237b44c46f1bfc481207c4a127d02609fe809324fc1808621bc0374004e19064f01807f00c02f, -- n = 159
    0x5b003e5b96be5a96fe0096de602009e0280de37a441f38c885e71b125497f1913130a82bf2b0aef290a7f125099f26c9ff0b856f2609df270a0f312c0b2f0b42ef2d0b4f0215454f2bcadf2809cf0bc05f6026494f2789af29ca4f05d0051943e140c013a018017400ce16c59f0c02ff15c57f511fc390e5e2e26240903e2e249125e2a0a7e815859f81004051145e00b98037304002e1c471f01807f00c02f, -- n = 183
    0x33801f33ccdf334cff004cef301004f01406f1fd22e20fa4644c5c270a3c9d27fc4a42a7cb32dfc3418bcb02d7cb42e3ca82afcc5c644c4ad2bfc44f1906578661a7998667810c230786e2ecb9f0208060212047f2809ef2aca8f2e0b4f0d405f2d4b0f02a4a4f2d8b2f6020808005cc1003b867197c360d7c6318fd44711bc2f5887e719107ce20f89a26bc6017fd0280a7c471745d781015c577830506002e23c8ff0602020080f01c872f01807f00c02f, -- n = 207
    0x1cc00f9ce72f9ca73f802737980802780a03791e7107ce32257a44c531fc644c4c360dfcdc37bcd435fc4c4327ccb33fc3a1bbcc8337ccc343cc4e038bc390ebce4393c086d1b3cdf377cd0333c3b017d80c9313cce32bcd7353c17401a668f84014e806005cc0438731c7c3c0efc6f1bfd448f3898c8b89894050789898260f8d835fa06e1c7e040101a469781018661f80ee80206025c97f023c8ff01807f00c02f, -- n = 231
    0x1fc00f9fe7ef9fa7ff8027f7980802780a0378de7107d220f9c644df1b26df8c898b87a1f79e67af9da78789cc7579be7278843df9b87179c072fb89f07d788020f9f87e7830f43cf9ec7a79ca70788202f9c46e781d47379c66f79e076fb010401d273f81ae806005d000b980670fc3e788621785e21886f1710bd2262e263222f8c5317c4ce33bc791e3d03e0ffd0203008301803750101906478103015254f81013c4f784002e22489f01c08f01807f00c02f, -- n = 255
    0x116007d17457d1545fc0145bcc04013c0501bcbf48b8c88de91919107ce32262791e9e32280205e20083e27b1f3e85219e7a9f9e8120de23913e7fa09e83213ea26288225e21889e8a229e089221e4410fe8082a07e350d3e7e9f7e7d1efe408620fe819ffe7c9ede2200bf000ba0180174040400ce8060802dc46115e2408fe262308de2679c5c42f18661f898b883e37cdff171313b8eef21c86f4020a0c020a08005cc1000b980174004e318c6f02060202c4b1f01c08f01807f00c02f, -- n = 279
    0x4b801f4bd2df4b52ff0052ef301004f01406f2fce323225f9c64644c6441f2148678c8a308d788c23f8a1c88fa44927a1a8a7a348f789a4afa2e8e7a3c90fa898a50957892257a58967825494792849fa023a8df8e839fa2a89fa2487f902488ffa368bfa2287789402fc004e80208080602dd0100c05b89a263c4e137c4c4c133c4cf3898b88be368daf17107d226281a07e49925e8041418041410013a0081808180571ba6ef802e602fcbff025c97f01c08f01807f00c02f -- n = 303
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take327 : Progression 447 → Progression 327 :=
  prepend (a := 327) (ws := [
    0xa3003ea3a8bea2a8fe00a8de602009e0280de6fa45c644bf38c8b8b8c8c885e48924f1914c132f1304df149929f4e93cf4952cf4c936f14ca1f4bd34f4d939f513150142f13c50f51144f050940f2809ff404d533f1f87df4b52bf4a927f204f137f4cd2ff4a526f14005f800dd0100c0c100c05ba018200d71485178a829f8a228f9d899e71711bc769dbe2e262e2e2e20f918463c9f27bd00828300828200373010303010304006e3c0f0f020602033ccff0298a6f014852f01c08f01807f00c02f, -- n = 327
    0x57801f57d5df5755ff0055ef301004f01406f3bce263228fa4644c645c41f2749e78c8a90a578a429f8a7ca0faa4aa7a7aa27a94a778b256fa8ea67a9ca8fa898ab0ad78aa2b7ab8ae782b4ac795855fa029aa5f912447a8aa1fa849ff902a8a7fa96a3fa829f78ac02fc004e608020808045d0040c0738b12bfc5a167c5715fce44df3883e9117c7f1fde3220fa44c5c5334cfcab2abd0082830082820017301040103010500ee40501f020c037cdff02c0b0f016058f01c08f01807f00c02f, -- n = 351
    0xbb003ebbaebebaaefe00aede602009e0280de7f9c5c6453f38b8c8c8b885e54954f19158162f16059f155959f5a96cf5555cf58966f17cb9f57d64f59969f51315c172f16c5cf5d174f05c970f2e0b7f4059563f24c92f5755bf56957f205b167f58d5ff56556f17005f800dcc10100c0c09ba018180f71785d78c02ff8ba2ef9d89be717131911fc89a27e29725de2e2e20f9c548523cb72dbd008283008282002730103010303010500ce45916f02060603b4edf02f8bef01785ef01c08f01807f00c02f, -- n = 375
    0x63801f63d8df6358ff0058ef301004f01406f43ce2e322af9c5c64645c43f2d4b678c8af0bd78bc2ff8adcb8fb04c27adaba7af4bf78ca62faeebe7afcc0fa898b10c578c2317b18c678314c4798861fa02fabdf93a4e7aeab9fae4b7f90308bffaf6bbfae2b778c402fc008e608080606055d00c0c0838c831bc66197c6318fcec4ef38b898c891e49525f150140f1717107ce2aeabbe61985e804141804141001b980818081818017500ce4a128f02060603f0fcf0328caf019064f01c08f01807f00c02f, -- n = 399
    0x69801f69da5f695a7f005a6f301004f01406f43ce32322af9c64644c6446f304c278c8b20c978c832f8b0cc4fb34ce7b0ac67b24cb78d668fb1eca7b2cccfa898b40d178ce347b48d278344d079a067fa032ac9f94c52fb1ac5fb14c3f90338cbfb26c7fb12c378d002fc00ee802080806055d0100c0838d6353c6c1afc4c6a1abc51f3898b893e4c531f154952f17107d2262b62d9e6799de804141804141003ba00818081808280872689a7802e604290af034cd3f01c08f01807f00c02f -- n = 423
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take447 : Progression 543 → Progression 447 :=
  prepend (a := 447) (ws := [
    0x6f801f6fdbdf6f5bff005bef301004f01406f47d2262e322c79c41f4883e911bda348d5ed3351e399b7ed1b4ded3b53e8d8369ed535bedab75fa2e2e2dbb73e390e7ede379e6d9b5edd371edcb6fedb367ed6b4beda361e3a00bed8b59edc36de6d1b3ec0c033a00174002e6061d00c041008b8e037bc751d3d3f48b898c898a589678d883eb13159565f15cd73f1315f97ef13162589f364d8f6edbbf06020c041a86bf401dd000ba008180272d0b4782beaff85012e4bd2ff02060802045d17f0374ddf01807f00c02f, -- n = 447
    0x1d6007dd7757dd575fc0175bcc04013c0501bd2f3885e916bd221fa46447f58de387b7ce078f273fb76df7b7ee0fa390e67b84e2fb9ae97e8b8b8b9ee8f8f03cfba8ea79ce737ba4e87ba2e7fb9ce5fb8adefb98e478f402fb92e27ba0e779cc72fb010e80800dd00d3a00273024e3ace9f1ec7af514bce21f9334cfc4c6c41f5898aeebbf898b12c4f883e67d9ff394e4f74dd3f06020c021c071f21cc02ba00272f4bd782e2b8f82cab2f81ae4c932f049525f01807f00c02f, -- n = 471
    0xf7003ef7bdbef6bdfe00bdde602009e0280de9fa442f48b9e710fd232247ac761dfdd6763c7f3cfdd375bdd7767d1e0793dda777de57abf45c5c5e77a7c7e1ffdec7b3cf33cbdea7a3de979fde678fddd757de4783c80017de1773de879bcf23c7d8097404006e6071d0013a01371ee7af902407a8a9e910bd220f94e53bc6c41f5898b0ec3f8b3ccf7883e6d1b4f3c4f0f7adebf06020c1dc78f29cc02398057314c578302c0f85012e54551f02050942f0204d134f01807f00c02f, -- n = 495
    0x206007e07817e0581fc0181bcc04013c0501bd4f4883e71917bce21fa46449f58f83efbdcf8790a7ffbd6f77bdef8fa3f0fe7be4fafbfb017e8b8b8bff00f90842fc090279fe7f7c05007c02fffbfcfdfbeaf6fbf8fc790c02fbf2fa7c00ff79fc7efb014e80800dcc0f3a0180174028e40900f21c86f57d2262e263221f96358fc6c41f5898b32ccf8b66d9f883e725c9f3f4fcf80e03f06020c1f47ef2dcc02398067338ce78326c9f85010e59966f020605354df02050942f01807f00c02f -- n = 519
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take543 : Progression 591 → Progression 543 :=
  prepend (a := 543) (ws := [
    0x10f003f0fc3bf0ec3fe00c3de602009e0280deb79c41f38c8bfe910fd232257ac83213e06823c8b42fe0381be07827d210853e0a837e1586bf45c5c617867c8a22fe1c873d0b42be1a863e1985fe1684fe0d817e14843c8c017e11833e1885bd0a427d80b7404006e807dd00c00b9816721c86791a467ade7107ce263221f9745d3c41f5898b5ad6f898b90e47883e779def42508f86e1bf060221085fc031cc02ba0057360d87834ed3f816e5dd77f020605795ef055154f01807f00c02f, -- n = 543
    0x46c00fc6f1afc6b1bf8031b7980802780a037afe9107ce3230f9c43f48c897eb2288bf87a20f24517f86e1ef87e21f48a22cf88a25f8b632fd171718be31f24091f8d234f45d16f8ca30f8c62ff8ba2bf8961df8b228f24805f8a624f8c22ef45915f6031d01001b98217403002e805dc8d231e49925ec7a44c5c4c6446f31ac6f898d898b7adef8bbaeef883e7cdf3f45514f8ce33f0622c8cf20c035cc02398087380e07836edbf812e64190f020605b96ef02058d63f01807f00c02f -- n = 567
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend591 (h : Progression 591) : Progression 39 :=
  take39 (take327 (take447 (take543 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take41 : Progression 329 → Progression 41 :=
  prepend (a := 41) (ws := [
    0xa001f0a427f09c29f00428f00803f3519171b0280af08823f106c1ef08022f0541bf5709426f08060a0340df05c16f0901ff06818f06417f0781af484004811f01405f00c02f, -- n = 41
    0x8000f8821ff87e20f8022079808027ae80e04784a13f8240efd84c1478521678641cf84e14fc883e91390ec3df0a00d836f0c040340ef08822f1310c431f10f83ef6206418f0e838f40d030f0a823f04c05f0dc34f60a00bc2df00801ef7506017f08421f01807f00c02f, -- n = 65
    0x58007c5915fc57167c01163cc04013ecd5c5c43f08221f8b8280af8a62af88424f82e14f88c2678922778a029f8a82b78102a0b7c01806f88a22f8305013f8a4287e88aa29789824788e21783002f8a227f84006e6060200b02af06418f717131b1909c26f11044f00f03cf060800ac2bf01807f00c02f, -- n = 89
    0x38003e388dfe378e3e008e1e602009e0280de179c645c44d13fc4c18067c6018bc5b17bc4e14fc55167c1e0d3c5215fc5616bcc644691afc1c077c6e1bbc2008320c7c63187c5e16fc5714bc1d017c05313bc59157c8300bfc5f177c1820180270721bf83e0f786a1afa883e917131b114050f19510c430f20641af402019465f06060208060206010441f01807f00c02f, -- n = 113
    0x22001f22487f21c89f00488f301004f01406f910fce263232262338d3e262e0f841e3e0fde3b0f3e2328d5e378e7e11881e360e3e380e9f2241109e11047e4310de101f87de3f8fbe3a0e1e1200bf80350cbe390dde3c8edec0403b8ebe041010040c01ba004410bc25093dc43f48c898b88c431788da36f8c87c1efa04010fa0500f63df8104002e806015054f02010c43f01c08f01807f00c02f, -- n = 137
    0x28001f2849ff27ca1f004a0f301004f01406f17ce2e20fa441f3898b890642f8c8984a13792a4bf88fa41790e45f85226790844f91046791c48fb89344e785014f93c4f7830962579304b792247791844785402fe01043ef914437904011e46f830103002e8005cc0c02b84f137c2b0abc5f38b8d8988e238f88f23cf89424fa04c13fa050101204878404002e80806018862f01c08f01807f00c02f, -- n = 161
    0x2e001f2e4b7f2dcb9f004b8f301004f01406f0fce20fa45c6447f18521579344e793e51794653f8602d794052f9485479364ef885e2c8b4f0bc30f2d8b6f0216458f05c55953e2388de4e937e54149e1880be52941e53947e5113fe43a018200173006e1745bf0c831f3731b1710bce2e22788c233c498263c5815fd02a0afc2730401013c4f7802e23c8ff02060201d074f08019465f01c08f01807f00c02f, -- n = 185
    0x1a000f9a267f99e68f802687980802780a0378be71317107ce3222f9c644c5c4b32d7c644c310cbcc531fc4ad2cbcb72efc35193cb42e7cb82f3cbe307dc4ca333c340d7cce33bc186318bcc831bcc12fbcbc2e3c36017f00b22b7cba2dbc8200bf2f7c18082018057403002e60206015c338cbe1b86de1fac5c4c5c41f3898c892a4af8b89895655f8c430fa06419fa05010180607850304004ea0206022c8bf0c0801d475f01c08f01807f00c02f, -- n = 209
    0xe8007ce939fce73a7c013a3cc04013c0501bc9f3883e71910bd2321705fe5b171e63999e1e0dfe62195e26118de6499de5e17fee20f8c130fc45f1c271f8741df9cc737810dc36f88e344cff005cc298a5e5c96fe5f979e063185e66991e1d80be65189e6618ff010013a0180173012e1d072f0f43cf1c070f514851f0bd62279c4c645c4c4a4293c4c5c4b42d3c6d1b3c02f0c3d0057405018a62f84002e802080206026c9bf024c93f01fc7ff01807f00c02f, -- n = 233
    0x80003e809ffe7fa03e00a01e602009e0280de4f9c41f38c891e70cc34f338d0f37ce4f1087bf370e2f1368def384e6f350d7f7107c6c9b7e2279c4fa3f3c40107cfe3fbc187a1e7c471d273f802e61785df344cff35cd4f0378daf394e0f10405f388dcf390dff6021d00c00b980971003f78862178f83e7a8ba2e785eb113ce250943e2e2278bc2f3c4cb32fc791e3d010340d7d004740501ba6ef8404004e2fcbff02060208027c9ff022c8bf01807f00c02f, -- n = 257
    0x46001f46517f45d19f00518f301004f01406f2bd220f9c644bf18741df9cc7479ee7e789043f9e87d789e47b79f27f79d877fb883e3c4f3f117c88a27e2308fe8b22de044310be239013ffc01730d033f9d273f9de76781ec7979fa7c788e02f9f47a79f87bf98e806005d005388c22bc49123c88223d46719bc2f5887eb1312bcaff1711bc691a5e2709c3e42909e01d879e802ba0280f53d7c28280271aa6af8103004e802a4a9f025c97f01807f00c02f, -- n = 281
    0x98003e98a5fe97a63e00a61e602009e0280de4f9c5c5c6443f3895e7171910bd62e2e2628f241e2308fe93251e90a4be2512de9224fe88235e6295259e24895e9725de184a929e800b88731cbc12949bd1945fc128493d1544bc4b017e803740303014e600dd00c0c0c04b89925fc4c12fc9f38b8b898c885e7113c731cde262e2e26281a07e4a127e823891e95a57e00b91c473c05730301f47d7804e3a4e9f0354d5f0206060602e0b8f01c08f01807f00c02f -- n = 305
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take329 : Progression 449 → Progression 329 :=
  prepend (a := 329) (ws := [
    0x52001f52547f51d49f00548f301004f01406f2bce2e2e322279c4bf38b8c887eb17171314d938f1304df4f940f4e53df140a2f4f13ff4a132f3150944f13c50f51946f0c284a0f4005c43e8f9e0a0a7de98a5fe0a0279e96a55e2880bf4023a018180b73008e8060606029c52947e290a3e579c5c5c4c6443f3887e3d4f5f107ce2e2628c231e5013fe82689dea1a87e00b9344d3c067303021e87f806e3e0f8f039ce7f02060606031cc7f01c08f01807f00c02f, -- n = 329
    0xb0003eb0abfeafac3e00ac1e602009e0280de5f9c5c5c6445f3899e71719113d62e2e262a72a1e290a7eab2b1ea8aabe2b15deaa2afea0295e62ad2b9e2a8adeaf2bde1856959e800b888721bc15955bd4951fc158553d4550bc57017e805740303018e6015d00c0c0c05b8b12bfc5815fcbf38b8b898c889e710fc83a0fe26362e2e26296a5be56157e8298a9eadab7e00b94c533c07730304023e8ff806e4290af03e4f9f020606060358d6f01c08f01807f00c02f, -- n = 353
    0x5e001f5e577f5dd79f00578f301004f01406f37d22e322979c41f38b8c88beb171713159968f16059f5b970f5a56df170baf5b16ff56162f315c974f16c5cf5d976f0c2e4b8f4005c448921e0b8addeb0abfe0b82d9eaeab5e2e80bf4033a018180173024e80608035c5e977e2f0bbe779c5c47f21284f8b883e7171319107ca6a9be5c16fe82c8b5eb9ae7e00b964593c0372a0a8781030302729cf84012e4310cf02060203a0e8f01c08f01807f00c02f, -- n = 377
    0xc8003ec8b1fec7b23e00b21e602009e0280de77a45c6453f3885e7171911bd62e2e262bf301e2f0bfec3311ec0b0be3118dec230feb82f5e62c5319e308c5ec731de1862989e800b889b26bc18961bd795dfc188613d755cbc63017e807740303004e604dd00c100738c931fc6418fcff38b891e46d1bf1710bce2e2632262afabfe62187e82f8c1ec5b17e00b97c5f3c0572c4b17810303029ca7784012e4791ef02060203dcf7f01c08f01807f00c02f, -- n = 401
    0xd4003ed4b4fed3b53e00b51e602009e0280de7fa45c6454f3887e7171911fd62e2e262cb331e320cbecf341eccb3be341a5ece33fec4325e62d1349e338d1ed334de18689a1e800b88a5293c1a167bd9163fc1a0673d8d62bc69017e808740303006e6051d00c1007b8d534fc6a1a7d0f38b893e4b52df1710fce2e26322b8ae3e6819fe8328cded1b47e00b994653c077501030302c6b1f84012e4c130f020602041906f01c08f01807f00c02f -- n = 425
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take449 : Progression 545 → Progression 449 :=
  prepend (a := 449) (ws := [
    0xe0003ee0b7fedfb83e00b81e602009e0280de87a45c6455f3889e71719123d62e2e262d7361e350d7edb371ed8b6be371bdeda36fed0355e62dd379e368ddedf37de186e9b9e800b88af2bbc1b96dbda969fc1b86d3da568bc6f017e809740303008e6055d00c100838e137fc701bfd1f38b895e4fd3ff17113ce2e262c0b03e6e1b7e8358d9eddb77e00b9ac6b3c0b730302f0bc784012e50942f020602045515f01c08f01807f00c02f, -- n = 449
    0xec003eecbafeebbb3e00bb1e602009e0280de8fa45c6456f388be71719127d62e2e262e3391e380e3ee73a1ee4b9be3a1d5ee639fedc385e62e93a9e398e9eeb3ade18749d1e800b88b92e3c1d173bdc16ffc1d0733dbd6ebc75017e80a74030300ae6059d00c1008b8ed3afc761d7d2f38b897e54551f1710fd62e2e262cb32de741cfe8388e5ee9ba7e00b9c4713c0c7303040310c4784012e55154f020602049124f01c08f01807f00c02f, -- n = 473
    0x1f0007df17bfdef7c7c017c3cc04013c0501bd4f3883e71917bce2e2e322379c4c5d174fc644c791ebde579fc5cd74bdd776fc7d3d3dd4767dd8773dde787dc5ea7b3c7c1f7dee7bbc18f33cbde879bde177bddc763c7e017f01d2737dda75bc8201df777c0818067403030303ce806005cc0a38f73d7c7f1fbd4f3883e7131911bcb02c1e262c5315e2e2e2e262da369e791e3e83d0f7e814040f03c1e140c03b9818182006731ac6f814e58d63f0206050541f04dd37f01c08f01807f00c02f, -- n = 497
    0x208007e0981fe07827c01823cc04013c0501bd5f3883e719183ce2e2e3223f9c4c5e97afc644c7f203dfd7ffc5e57abdef7cfc83403dec7c7df07d3df67e7dc602813c8220fe0681bc18ff3fbe007fbdf97dbdf47c3c84017f01ea797df27bbc8201f77d7c08180774030303040e806005cc0ab903407c85213d5f3883e7131911fcb92e5e262ce339e2e2e2e262e4b93e7f1fbe840103e814040fc3f1e140c0439818182007733ecff814e5d575f0206054150f051946f01c08f01807f00c02f -- n = 521
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take545 : Progression 617 → Progression 545 :=
  prepend (a := 545) (ws := [
    0x220007e2187fe1f887c01883cc04013c0501bd6f3883e71918bce2e2e322479c4c60180fc644c8521be1585fc5fd80be0782fc89433e04827e08833e0e847dc61a873c88227e1e87bc190b42be1885be1183be0c823c8a017f02027f7e0a81bc82020f837c08180874030303044e806005cc0b390f437c8b22bd6f3883e71319123cc2309e262d735de2e2e2e262ef3bde85213e84310fe81404108421e140c04b98181820087362d8f814e61d87f0206057d5ff055555f01c08f01807f00c02f, -- n = 545
    0x238007e398dfe378e7c018e3cc04013c0501bd7f3883e719193ce2e2e3224f9c4c61986fc644c8b233e2d8bfc61586be1f88fc8f463e1c887e20893e268a7dc6328d3c8e23fe368dbc191745be308bbe2989be24883c90017f021a857e2287bc820227897c08180974030303048e806005cc0bb91b467c91243d7f3883e71319127ccb32de262e0381e2e2e2e262f9be7e8b22be84611be81404114451e140c05398181820097386e1f814e66599f020605b96ef059164f01c08f01807f00c02f, -- n = 569
    0x250007e5193fe4f947c01943cc04013c0501bd8f3883e71919bce2e2e322579c4c6318cfc644c9124be4591fc62d8cbe378efc95493e348e7e388f3e3e907dc64a933c94257e4e93bc192348be4891be418fbe3c8e3c96017f02328b7e3a8dbc82023f8f7c08180a7403030304ce806005cc0c3927497c9725bd8f3883e7131912bcd4351e262e93a5e2e2e2e26304411e91243e849127e81404120481e140c05b981818200a73aaeaf814e6adabf020605f57df05cd73f01c08f01807f00c02f -- n = 593
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take617 : Progression 641 → Progression 617 :=
  prepend (a := 617) (ws := [
    0x268007e6999fe679a7c019a3cc04013c0501bd9f3883e7191a3ce2e2e3225f9c4c64992fc644c97263e5d97fc64592be4f94fc9b4c3e4c947e50953e56967dc662993c9a26fe6699bc192f4bbe6097be5995be54943c9c017f024a917e5293bc820257957c08180b74030303050e806005cc0cb9334c7c9d273d9f3883e7131912fcdd375e262f23c9e2e2e2e2630ec3be9725be84c133e8140412c4b1e140c063981818200b73cef3f814e6f5bdf020606318cf060982f01c08f01807f00c02f -- n = 617
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend641 (h : Progression 641) : Progression 41 :=
  take41 (take329 (take449 (take545 (take617 h))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take42 : Progression 330 → Progression 42 :=
  prepend (a := 42) (ws := [
    0xa401f0a828f0a02af00429f00803f1501405f04813f05417f07021f04c14f0601af08425fb70681bf13709827f02080340df07c1ef0801ff09422f08820f0781df05812f06c19f6240a004410f01c07f00c02f, -- n = 42
    0x10401f10840f10042f00441f301004f5b51509427f02c0cf0c834f0cc35f08428f0b030f0401df0a42ef0c033f31950f03ef0260e83af40bc2ff02009fd1310b42df131750fc3ff08a0e437f0605414f09c25f0d832f0a021f04405f0c42cf0d431f0b82bfa00801ef5305013f08822f01807f00c02f, -- n = 66
    0x16401f16858f1605af00459f301004f731717131d137d11244bf04c14f14c55f0d03cf13851f12c4ff10047f05c29f13c52f15056f015c57f2406011846f03c10f939112048f0a428f15854f13449f0f034f05805f1444ef1404df11440f2014850f42824c0206060200b02afb35717131708c22f400ec3bf00c030f01807f00c02f, -- n = 90
    0x1c401f1c870f1c072f00471f301004f01406f0fce322e2270a1e260b831e300c5e2d8bde22409be2a8b3e0f069e290afe2b0b5e0f9c46b1b7c1c077c6f1bfc180808310c3c63187c5e16fc5714bc1d017d04d123c58153c59157c82f0bbc5f177c18201803706e1af83e0f785e919112449f114451f570c02ff406019f602019465f01705cf06060806010842f01807f00c02f, -- n = 114
    0x22401f22888f2208af00489f301004f01406f710fce20fa442f388de38f8984010f8fc4078f23e78e63bf8482178e03af8e83c7b890642f84612790e43f830822079023ff8f03a784a02f8ea3878ee39f8f83cf900fa3df83004e8005cc01b9804510fc26097d46442f38d8988c230f8d88e43978801ffa042117a01044178300ec3b784004e808015856f012048f01807f00c02f, -- n = 138
    0x50803e51141e50145e00943e602009e0280de379c6464644c642108bc7d1ffc47c207c8722fc29133c84227c88233c82217c7e203c42f389344e785014f93e4ff8309625784e23c8df0e839f2007ef21482f23088f0a805f22484f02047cf22886f80208080806019c2789be15855f7263620f9c4c5c41f488f23cf8c8c89424f804411fa030501011c477810641f840103002e6019465f01685af014451f01807f00c02f, -- n = 162
    0x17200f9745c79705d78025cf980802780a0378be7107d222fa4493257c5c5c4c4a62a3c280a7cae2c3ca92b7c2c16bcac2bfc9828bdc4b32d7c2b0b3cb72dfc0b52cfc59163d0017108420f81625779424ff816056793a4d785a02fd040400ae8005cc02b85d16fc2e0b7c5f3885e9107c4310de262e20f89c273c5815fd0290abd00b22cbc017148527802e802022489f0201e87af01c070f01807f00c02f, -- n = 186
    0x68803e691a1e681a5e009a3e602009e0280de4f9c42f488be71312c0b2f0c833f2e4bbf0dc64f2d8b9f2e8bcf300c3f12ccb8f318caf717130cc5f132ccdf0d837f33ccff0218c62f328c8f2f0b5f31cc4f0e005f310c0f02f4bafc0304bff009cc02ba00273012e1a467f0e438f19465f511fc40101e244111e2624b12de256159e310c3e8066199e0c18013980674002e602020c83f01807f00c02f, -- n = 210
    0x3a401f3a8e8f3a0eaf004e9f301004f01406f1fce20fa449f4883e30cc5f1717131358d8f0d035f378e0f364ddf0e072f370dff320d2f7138ce5f0dc38f39ce7f0394e3f1c470f4005c42b0abe0709bde6899fe0701b9e66995e1c80bf41000ba00974002e601dc3a8e7e1d073e3f9c42f48d885e2b4adf10fc6398fe380dfe81a86de80711c5e00b8d4353c01718c637806e2c0b0f0a02026098f02388ef01807f00c02f, -- n = 234
    0x80803e81201e80205e00a03e602009e0280de47a441f4893e719107d23a2e2e262771e1e1d077e7b1f1e789ebe1f0fde7a1efe701d5ee27d9fbe1e87de7f9ffe07e9f7e3e8f9e800b885f17bc0f93dbce939fc0f83d3ce538bc3f017e81820017403012e8005d00438811ffc400ffc9f4883e91b10bc5e97be2e21f9c4df37fc7c1efd03b0f3d00fa3ebc0171d876781030101b46d78103004e300c0f0a0202a0a8f0202749df01807f00c02f, -- n = 258
    0x8c803e8d231e8c235e00a33e602009e0280de4f9c41f489be9107d226362e2e26283211e20083e87221e84a1be22115e8621fe7c205ee289a2be21889e8ba2fe08aa27e44911e800b886a1a7c11143bd013ffc110433cfd3ebc45017e80174002e8035d000b9809711a45f88c22f93e710bd220fac42f1a268f883e398e6f1313c4f1f22087f410442f4044912f005c82209e01ba00171ca72f804e350d4f0314c5f0202d8b6f02b0acf01807f00c02f, -- n = 282
    0x4c401f4c930f4c132f00531f301004f01406f2bce20fa44ff4883e9107d62e2e2628f241e2308fe93251e90a4be2512de9224fe88235ee295a5be24895e97a5fe096a57e4a929e800b88741cfc12949bd1945fc128493d1544bc4b017e80274002e803dd000b980a71324bf89825f95e710bd2217ac42f1c671f883e3ecfbf13141906f25093f411c48f404a92af005c8e239e023a00171f47d7806e398e6f035cd7f020314c5f02ecbbf01807f00c02f -- n = 306
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend330 (h : Progression 330) : Progression 42 :=
  take42 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take43 : Progression 331 → Progression 43 :=
  prepend (a := 43) (ws := [
    0xa801f0ac29f0a42bf0042af00803f175101c07f104c15f05c18f06c1df08826f108022f931507c20f309c28f0403c0ff09825f0841ef08c21f06814f09424fc4040701bf04204811f01806f00c02f, -- n = 43
    0x8400f88620f88221f802217980802780a03783e10f885c18781e0878701d78721df8260f7a8621af84c16f86a1c7a88781f782209788020780761cf81040360d785614f87c19fd05414784e12782402f82600420ffa9a84a12f89886e1bf8340cfa0603002e0b02cf02008020f01807f00c02f, -- n = 67
    0xb400f8b62cf8b22df8022d79808027a9ad8e8d81606788823788222787a20f8681d788422f83215783e91313b15858f009c2709de01d877f44c404013e2a1685befa2621f87fe20f84f13fe817421209424783c0ef8741c788e21f8861f783002f88c2178801ef8721bfa002e0c02ef06819f0ac2bf01807f00c02f, -- n = 91
    0x72007c731c7c711cfc011cbcc04013c0501bc3f08a23f8d88a62af82e0c78c03178ba30788922778b22ef8a02b78bc30f83a1b798b8b88d83778380ef8e03878306a1a7b00cc327830521478ac2a78c62ff8be2d783e02f8c42f78b82cf809c25fa010303006e0ec39f0801ff5131b13171d114451f171b0d033f406019f406019c67f06015c57f06012048f010040f00dc37f00781ef01c08f01807f00c02f, -- n = 115
    0x45003e45913e44917e00915e602009e0280de379c5c64644c6c2108bc721d3c26107c6f1cbc731d7d07c203c761e7c8121bf45c5c483217c2509bc88223c41103c86213c8520fc821ffc791c7c801f3c27017c7d1e3c8420bc400ffd8017404030300ce11042f0a027f0bc26099e2e2e20f8681a3c3f0fbc8721fc1808300273010303004e13c4ff01807f00c02f, -- n = 139
    0xa2007ca3287ca128fc0128bcc04013c0501bc5f48b8c88be7121c89f131709827f2609af24895f22c8ff0a84ef2208df23090f312709ef0a42af280a0f021344cf26c99f2408cf0ac05f23488f23c8bf25492f602024c91f06015d00c1002b853147c2c0afc4f13fd444f4898b898c88ea3af890c43789825fa04e147d012e4bf8305006ea02060602019064f01807f00c02f, -- n = 163
    0x2e801f2ecb9f2e4bbf004baf301004f01406f1fce20f9c6442f38c892e4cf8c898b85816f95e58f95256789445379365078622cf9304f793850fb89685b785e1879705c7830b02bf9645879424e786002f93c4c7814c51793e4d795854fb0104014a51f8403004e806005cc03b85c16bc320c7c7f38d8b8989084278b892a4af8ae2b7a05a177a04060106060103006e6080801d475f01c08f01807f00c02f, -- n = 187
    0xd2007cd3347cd134fc0134bcc04013c0501bc7f4883e71910bd214053e50947e25816be5b977e1a8c9e5a173e5c179e5615fe17ac4b12cfc44f1986778681af9a0687810c631786e2fcbdf0a005c425093e52145e57959e5e171e1b00bec05a961e5d16df0013a018017400ee1a467f0dc36f19465f512448f0bd621fa4645c42f4893e4ff8c430fa05215788e2f8bef0608020a0202749df02060a02020882f01d074f01807f00c02f, -- n = 211
    0xea007ceb3a7ce93afc013abcc04013c0501bc8f3883e71912fce264997e3226261b871e701c5e6c1b7e26419be679a7e1d8e1e661a3e681a9e62721cde1d077e741d1e04378dde719c3e6a1a1e1e00bec066991e6919de6d9b1e0ba00d7357c180b7403002e6021c3a8e7e1e879e388e3ea2479c49324fc5c42f15054789806078dc36fa0701cfe040101ac6b783010500ae2acabf02060208024491f01807f00c02f, -- n = 235
    0x102007d03407d0140fc0140bcc04013c0501bc9f38c8c893e91913191378e0f1913b0eef0ec3cf1388e5f3d8f8f384e8f3b8f2f1087ff3acf0f3c8f5f51313f0fef0f83ff40100f03f8fcf1f87df403c4eff18861f3a4e7f398e3f203e0f3f3bcebf394e2f0fc05f80208020808025d0100c04b88420bc4310bc4c41107c4af3898b887e2e0b8f131710bc6e9bbe3e8f9e8041418041410041800ba00471765df802e6028ca3f020481f01c08f01807f00c02f, -- n = 259
    0x11a007d1b467d1946fc0146bcc04013c0501bcbf48b8c893e7191719191313d8f8f19141106f10442f13e8fdf43910f3e500f4190af1208bf40d08f4290df513145116f11045f46118f045914f22889f4042507f1b06bf404fff3f8fbf204410bf41d03f3f4faf11405f8005d0100c100c04ba018200b711c46789224788c2379d895e717117c6719de2e262e2e20f8f23cbc89223d008283008282001730103010304004e344d1f02060202ccb3f024090f011c47f01c08f01807f00c02f, -- n = 283
    0x132007d334c7d314cfc014cbcc04013c0501bccf48b8c897e719171919107c87221e3228e23de23891e28922be93251e88a31e8f245e2712fe8da41e9124bea2629625de25097e98261e097259e4b12be8090a3fe3b0ebe8ca2fe8b227e4094247e8fa37e8aa25e2580bf0013a0201820180b740304018e26898f13c4ef1304cf3b12fce2e2378e0383c5c4c5c4c5c4c509427c95253d008283008282008200173030103008e38ce3f0206020308c2f02709cf01344df01c08f01807f00c02f -- n = 307
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take331 : Progression 451 → Progression 331 :=
  prepend (a := 331) (ws := [
    0x29400fa96a4fa92a5f802a57980802780a0379be91719137d2322632322179264a3c645344dbc4d13bc52a4b7d3e503d294c3d364ebc5428fd334e3d3a4f7d44c54451bc50147d48523c146513ca2287d01394dfc801ffd314bfd2e4afc81404efd374cfd2d4abc51017e003740401040401ae80608035c53149e2a8a9e290a5e762679c5c48f1ea7af883ed107c8e239e50941e804141804141001b98027300ae3e0f8f0206020344d1f02a0a8f014c53f01c08f01807f00c02f, -- n = 331
    0x58801f58d61f58563f00562f301004f01406f37ce323228fa4644c6443f27ca078c8a98a778a62a78a84a2faacac7a82a47a9ca978b457fa96a87aa4aafa898ab8af78ac2bfac0b0782bcae795c56fa02a2a7f91444fa92a3fa8ca1f902b0a9fa9ea5fa8aa178ae02fc008e8020808045d0100c06b8b42cbc5b16bc4c59167c4ef3898b88fe40100f19107d226298a63e56959e8041418041410023a00818082807720681f802e6037cdff02c4b1f01c08f01807f00c02f, -- n = 355
    0x2f400faf6bcfaf2bdf802bd7980802780a0379fe7171914fd220f9c645c42f2acac78c8ac8b378b22d78ab4aefadcb87ab2b07accb578c05dfac6b47ad4b6fa898ae8bb78b82efaf0bc782ecba79745cfa02d2b3f92a4a7ac2affabcadf902e0b5faceb1fabaad78ba02fc006e60806005d009ba018180f717c5e78c2307898be2ff89fe7171319117c87a1fe362629ca73e2e262e2a6299e5c971e804141804141001398081820017405010e44912f02060603bceff01c08f01807f00c02f, -- n = 379
    0x32400fb26c8fb22c9f802c97980802780a0379fe71919157d232263222f96e5c3c6457c5fbc5f183c5725d7d86623d715e3d7e60bc6631fd7b603d82617d44c58c63bc6218fd90643c18e633cc6317d01815ffc9e277d795dfd765cfc818860fd7f5efd755cbc63017e0067401040402ae8080603dc66195e338cde26328cbe2879c4c5c49f2489278a84a17883e913156d5bf314c4f4020a0c020a08019d0040c013a807724e93f802e603f4fdf0324c9f01c08f01807f00c02f, -- n = 403
    0x1aa007dab6a7da96afc016abcc04013c0501bd1f38b8c8afe9107ce322e227986623c6459465bc6519bc58a637d9e683d89643d9666bc6c34fd93663d9a677d44c5a469bc681a7da86a3c1a6693cd2347d019965fca92a3d9163fd8e62fc81a066fd9764fd8d62bc69017e005730403002e805dd00c0c08b8d6353c6d1b3c4c6b1afc51f38b898c88fe4cd33f155154f13158d63f17131715d976f344d0f4020a0c020a08011cc040c1000ba00175010e4d936f02060604350df01c08f01807f00c02f -- n = 427
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take451 : Progression 547 → Progression 451 :=
  prepend (a := 451) (ws := [
    0xe1003ee1b83ee0b87e00b85e602009e0280de97a44c5c6457f4883e9191911fd6358d9ed5359e3a1bbed3b55ed5b5be8da371ed7363edcb7dfa2e2e2ddb7be398e9ee0381e6e9b9edf379edeb77edd36fed8b53edc369e3a80bedab61ede375e6e1b7ec043a02020017402ee8060208049c711c1e3b0ebea7a45c4c5294a7c6c41f5898ad4b57898aecbb7898b883e62d8bf36cdaf6fdbff06020c1b06df25cc00ba001740102dab6f82c8b278501ae6080204711cf037cdff01807f00c02f, -- n = 451
    0x76801f76dd9f765dbf005daf301004f01406f4fd2262e322cfa441f48c8c891eb1c472f709c4f1e8e9f6fdc2f70dc5f4731d0f719c9f745d6fd1717174dd5f1e47af761d8f3a4e8f759d4f755d3f749cff725c1f741ccf1ec05f735c8f751d2f3a0e7f6025d0101000ba01974030104026e3b8ecf1f07bf57d22e263229ea7be3620fac4c57c5f3c4c58b62fc4c5c41f340d079ce737baeebf8301060e439f94e6005d000ba00172febff82ecbb785016ea0206080204ad2bf03acebf01807f00c02f, -- n = 475
    0x1f2007df37c7df17cfc017cbcc04013c0501bd3f4885e9173d222fa448f58ee3c7bb4ee79007afbaeed7bb6eefa3c8f47bbcf0fbd2f77e8b8b8bd6f6f8fe407be0f879ea7a7bdcf67bdaf5fbd4f3fbc2ecfbd0f2790202fbcaf07bd8f579e879fb012e8015d00e3a00274026e3e4f7f20881f5153d2217a441f2a0a878ae8ba7883eb1316318cf131685a1f1316e1b8f3ccf2f7bdeff06020c1e079f29d002ba003731ec7f830cc378105012e54d53f02051144f0204d936f01807f00c02f, -- n = 499
    0x41400fc1704fc1305f803057980802780a037a9e9107ce322f7a445f4893eb1f47ef7c9f4f21901f7bdf2f7cdf5f47f200f7d9f9f80606fd1717180e05f21486f82208f40500f81a04f81603f809fff7e5f1f801fcf21c05f7f5f8f81202f400fff6029d002ba01e7403002e8051c82205e4410feafa44c5c4c6443f2cab2f8b0cc37883eb1316799ef1316d9b6f131735cdf3fcfef81e07f06020c1f87ff2dd002ba0047342d0f8330cc78105010e5a168f0206053d4ff02051144f01807f00c02f -- n = 523
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take547 : Progression 571 → Progression 547 :=
  prepend (a := 547) (ws := [
    0x111003f11c43f10c47e00c45e602009e0280deb79c41f38c8c1e710fd232257ac84217e0a833c8c437e0782be0b837d214863e0e847e1987bf45c5c61b877c8b233e20883d0d433e1e873e1d86fe1a85fe11827e18853c8d017e15843e1c86bd0c42fd80b7404006e6081d00c00b9816722087791c46fade7107ce26322279795e7c41f5898b5ed7f8b98e67883e789e2f42d0af87e1ff060221486fc031cc02398077364d978352d4f814e5f17cf0206058160f055956f01807f00c02f -- n = 547
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend571 (h : Progression 571) : Progression 43 :=
  take43 (take331 (take451 (take547 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take45 : Progression 333 → Progression 45 :=
  prepend (a := 45) (ws := [
    0xb001f0b42bf0ac2df0042cf00803f15704c14f37570380ef107820f09827f0641df08824f08c25f0501af510a42af2a46064602008f06017f007c1cf06818f0a021f005413f6004811f01806f00c02f, -- n = 45
    0x11001f11443f10c45f00444f301004f708824f1b570300df0e03af0a02bf0441ff0982af10cc37f0a82df713110042f20f83ef4202c0cf0c832f59110441f424606c1af0ec39f0b026f04805f0dc34f0d833f0b428f0e838f084c209022f1317509c27f3506819f0c431f06008421f01807f00c02f, -- n = 69
    0x17001f1745bf16c5df0045cf301004f3913190280bf0e83cf0642bfb0ec3df0f841f11c4ef0f03ef9107d2322627a2c0b5e013a004b12fc201204fd46c7441f08c23788a228fe02e808821f13c4df06805f412445f0fc38f13049f60a011042f020800bc2dfb708420f400b82ef01807f00c02f, -- n = 93
    0xe800f8ea39f8e63af8023a7980802780a03783e7191919114453f130641af19066f17c62f14857f1645df07c36f1585bf1685ef31711b06ef0741ef1c872f06020d033f19c65f1885ff16c56f07805f015c52f17459f2018c61f0c430f8080806005c1d071faa20f9c4c5c41f388a82a79d86619780340df8e0387a0300d234f8303010503002e6010441f01807f00c02f, -- n = 117
    0x23001f2348bf22c8df0048cf301004f01406f910fce2e32322e262368dfe262e10043e40105e3d0fbe2348dde398efe12085e380ebe3a0f1f2243111e11849e45115e1020881e41903e3c0e9e1280bf80370d3e3b0e5e3e8f5ec0403d8f3e040c10100c0c01ba004510fc26097d443f48b8b883e19465f191003ff408422f40a01fc7ff0a060206020606015455f011c47f01c08f01807f00c02f, -- n = 141
    0x14800f94a51f94652f802527980802780a0378be7107ce322279c487227c644c2609fc9926fc48121bc8b23fc2a13bc88237c8c243c92257dc49e283c290abca228bc184d133c9c26bc9524bc90233c2b017f0086207c8e22bc820093247c18047403002e6015c2889fe16057e2f9c41f38988e639f89825fa04e147a050101284a785006e601b86ef019064f01c08f01807f00c02f, -- n = 165
    0x5e003e5e977e5d97be00979e602009e0280de379c42f4883e717131709827f2609af278a1f124897f28ca7f0c05af280a5f290a8f712749ff10bce25b171e17861e5d175e0c2c8b1e138ab2a7c1846117c9b267ca8293c31017ca5283c09724bca628bca127bd80818180174004e6019c2f0b9e19063eb663621f9c4c6c4c48220bc5c48e23bc5715bc5815fd010270a3d002715455786040304002e801f07cf01d074f018c63f01807f00c02f, -- n = 189
    0x35001f354d3f34cd5f004d4f301004f01406f17ce262e2e32322579c4b72e7c644c320cfcc932fc4b12dbcbb2ffc3619bcb82f7cbc303cc2317dc4ce343c350dbcd234bc1865193ccc32bcc530bcc02f3c37017f00b62c7cbe2ebc8200c3307c180a74040303010300ae1a467f0e037f0fd62e262e2e262e21f89c273c4ae2bbc6418fd0330d3d028080c4313c0b42d3c03713e4ff802e6060c0801dc77f01c08f01807f00c02f, -- n = 213
    0x1d800f9da75f9d676f802767980802780a03793e7107ce3221f9c642f0c3cba2f3ccb343c3d1c7cc833bc4c632bccd34bcc030fdc4c644c7327c45f1ca73f8761e79d4757810e037f88e354d3f08020615454f2f4bbf30cc0f0328c6f344ccf0f005f338c8f340cbf80600dd00c00b980970ec3a787c1ef8e4397a8a829f85eb113ce26322e20f8a92a7c5c4b82e3c6f1bbc0300c7d00574019e67f86040103002e2b0acf020602749df025495f020481f01807f00c02f, -- n = 237
    0x82003e82a07e81a0be00a09e602009e0280de579c41f38c88de7190d436f348d4f38ce8f10c7df380e6f1378e2f394eaf360dbf7107c6e9bfe22f8fd3ffc4110bd0240bc087c1efc471da75f802e617c5ef354d3f36cd8f0388def3a4e4f10805f398e0f3a0e3f806019d00c00b980a710440788821f8fc3f7a8bc2ef85eb117ce362e263220f8be2fbc5c4d0343c7b1ebc0360dfd005740501c270f840103004e304c1f020608080290a4f02348df01807f00c02f, -- n = 261
    0x8e003e8ea37e8da3be00a39e602009e0280de2fa442f4898c898b893e719131919131b17171314290cf10442f44914f43511f1148cf44113f3f106f3145918f11045f4691af0c22c8af4005c4348d1e08aa25e82a07e08a221e809fde2300bf400ba020082018097301040104004e8015c4811de2388dea20fac4c6444f4898c8b88be354d5f1710bce2627b9efe284211e45113e821087e8ba2fe04085a17e00ba001760103004e360d8f0802080202c4b1f020284a1f026098f01c08f01807f00c02f, -- n = 285
    0x134007d354cfd334d7c014d3cc04013c0501bcbf38b8c883e717123ce262e2e32262e26362e2e26291249e23891e95259e92a53e25931e94257e8a23de6297261e25097e99265e184b92de800b88741cfc12d4abd1d46fc12c4a3d1945bc4c017e80173010403030103010e606005d00c0c05b89b267c4d133cbf38b898c898b8b887e394e5f17131717131d14350df25895f412049f4bd2ff005c90241e013980173030604004e3a0e8f06034cd3f0206060300c0f01c08f01807f00c02f -- n = 309
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take333 : Progression 453 → Progression 333 :=
  prepend (a := 333) (ws := [
    0x53001f5354bf52d4df0054cf301004f01406f33ce2e322179c5c4bf48b8c898b883eb17171314e93cf1344ef50944f4f541f144a4f50143f4b136f3151948f14051f5294af0c28ca2f4005c43f0fbe0a2a85e9aa67e0a2281e98a5de2900bf401398082018200b7303004e80606031c5394be298a5e679c5c4c6441f38b889e3e8faf191317131d148922f288a1f41384ff51d47f005c9c271e01b980173030105006e3f4fdf060394e5f020606033ccff01c08f01807f00c02f, -- n = 333
    0xb2003eb2ac7eb1acbe00ac9e602009e0280de6f9c4c644df38b8b883e71719107ce20fac5c5c4c552553c53153d5a573d55567c572c3d5856fd4453bcc55e583c5615fd6258bc30af2bbd0017111043f82baad7a9aa5f82b8ac7a92a378b002fd004e6005d00c0c00b9818180d74010301ae2d0b2f16458f5137ce20fa443f1f07c78b8b8b883e7171314c130f14e93af2b4acf2b8adf415055f57d5ff005ca82a1e01b98027303024e93f83030400ce3ecfbf020c037cdff01807f00c02f, -- n = 357
    0xbe003ebeaf7ebdafbe00af9e602009e0280de779c4c6450f38b883e91719107ce217ac5c5c4c56a5b3c5916bd725d3d6d5c7c5d2f3d705cfd5c59bcc5765e3c5c177d7a5ebc30bb2ebd0017112448f82eab97acab1f82e8b87ac2af78bc02fd006e6005d00c1000b98181074010301ce300bef17c5ef513bce20fa444f2148578b8b885e717107d22a7a9fe5d173e82d0b7ebbaefe00b9685a3c0473029aa6f81030102769df8304010e4350df020c03b8eef01c08f01807f00c02f, -- n = 381
    0x32800fb2ac9fb26caf802ca7980802780a0379fe71719143ce2e2e2179c5c6441f3887eb171713160984f17c60f6298cf61589f18cc8f6218bf5d17ef3163990f18863f64992f0c31cc6f4005c44e137e0c6b15ebeaf7e0c6311ebcaede3200bf40239801740303004e60606041d00c0c07b8cb327c65193cff38b898c88be4711cf17171710bce2e2632322b22c9e6318be8300c3ec7b1fe00b980603c05730501030302a2a8f83030400ee47d1ff02060603f0fcf01c08f01807f00c02f, -- n = 405
    0xd6003ed6b57ed5b5be00b59e602009e0280de879c5c6454f3887e7171913171910fd62e2e262cd339e328cded1349eceb43e349a9ed0347ec632de62d3351e340d3ed5355e18699a5e800b88a6297c1a568bd9564fc1a4683d9163bc6a017e804740301040303006e6051d00c0c0838d7357c6b1abd0f38b898c88de4b92ef1710fce2e26322e262be2f9e691a3e8330cfed3b4fe00b998663c06730401030302ceb3f84014e4c531f020606042d0bf01c08f01807f00c02f -- n = 429
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take453 : Progression 549 → Progression 453 :=
  prepend (a := 453) (ws := [
    0xe2003ee2b87ee1b8be00b89e602009e0280de8f9c5c6455f3889e71719131719113d62e2e262d9369e358d9edd379edab73e379c1edc377ed235de62df381e370dfee1385e186f9bde800b88b02bfc1bd6ebdad6afc1bc6e3da969bc70017e805740301040303008e6055d00c0c08b8e3387c711c3d1f38b898c88fe50140f1710bd62e2e26322e262c8b23e6f1bbe8360dbedfb7fe00b9b06c3c0773040103030402eebbf84014e50d43f02060604691af01c08f01807f00c02f, -- n = 453
    0x1dc007ddd76fddb777c01773cc04013c0501bd3f3883e71916fce2e2e2e3223f9c5bf707c644c741d7dd174fc5b96fbdc371fc783abdc0717dc4723dca737dc5d6763c771e3dda76bc18e93a3dd474bdcd72bdc8713c79017f01be6e7dc670bc8201cb727c18077403030303036e806005cc09b8ed3afc7a1e7d3f3883e71319113ca6a9be262beafbe2e2e2e2e262d1345e741cfe83a8ede814040e6399e140339818181820037300c07818e54150f020604d134f04a92af01c08f01807f00c02f, -- n = 477
    0x3e800fbeaf9fbe6faf802fa7980802780a037a9e7107ce322a79c4bf38c88de7131755d7f19131e87bf7a5ebf1745d6f76ddff1f8f6f761ddf771e0f789e5f717b9f0f1f47ef7c9f2f063d4f4f7b1eaf795e2f781dcf1fc05fc0759d1f779daf208078de1f0206019d00c05b98147403002e6051c7c9efe400ffea79c41f3898c88be57d5ff1710bccb32de2e262dc371e7a1e7e83d8f9e814040f23c9e140c03b9820067332ccf84016e58962f0206050d43f04e539f01c08f01807f00c02f, -- n = 501
    0x20c007e0d82fe0b837c01833cc04013c0501bd5f3883e71917fce2e2e2e3224f9c5ef7c7c644c80207e0180fc5e97bbdf37dfc8440bdf07d7df47e3dfa7f7dc606823c83213e0a82bc1901403e0480bdfd7ebdf87d3c85017f01ee7a7df67cbc8201fb7e7c1809740303030303ee806005cc0ab90540fc86217d5f3883e7131911bcb8ae3e262d0b43e2e2e2e2e262e6399e801ffe840905e814040fe3f9e140439818181820057348d27818e5d174f0206054952f052148f01c08f01807f00c02f -- n = 525
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take549 : Progression 621 → Progression 549 :=
  prepend (a := 549) (ws := [
    0x224007e2588fe23897c01893cc04013c0501bd6f3883e719187ce2e2e2e322579c607827c644c8621fe1986fc60181be0b83fc8a43be08837e0c843e12857dc61e883c8922be2288bc190d433e1c86be1584be10833c8b017f0206807e0e82bc820213847c180a7403030303042e806005cc0b391143fc8c22fd6f3883e7131911fcc1b07e262d9b67e2e2e2e2e262f0bc3e86217e843911e8140410a429e1404b981818182006736cdb7818e61986f0206058561f055d57f01c08f01807f00c02f, -- n = 549
    0x47800fc7b1dfc771ef8031e7980802780a037afe7107ce322bf9c4ef38c893e71318761ff19132308df8c633f18661ef88e27f2411af88225f89228f8aa2df718da38f23c90f8ea3af0646518f8d232f8b62af8a224f24405fc087a19f89a22f20808ae29f0206025d00c07398177403002e605dc8ea37e49123ebf9c41f3898c891e65595f1710bce6399e2e262fbbefe8c22fe84691de81404116459e140c053982009739ee7f84016e66198f020605c170f059966f01c08f01807f00c02f, -- n = 573
    0x254007e5594fe53957c01953cc04013c0501bd8f3883e719197ce2e2e2e322679c6378e7c644c9224fe4992fc6318dbe3b8ffc9649be388f7e3c903e42917dc64e943c9525be5294bc1925493e4c92be4590be408f3c97017f02368c7e3e8ebc820243907c180c740303030304ae806005cc0c392949fc9825fd8f3883e71319127cd3b4fe262ebbafe2e2e2e2e26305c17e92247e849929e81404122489e1405b98181818200873b4ed7818e6a9aaf020605fd7ff05d575f01c08f01807f00c02f -- n = 597
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take621 : Progression 693 → Progression 621 :=
  prepend (a := 621) (ws := [
    0x26c007e6d9afe6b9b7c019b3cc04013c0501bd9f3883e71919fce2e2e2e3226f9c64f947c644c98267e6198fc64993be5395fc9c4cbe50957e54963e5a977dc6669a3c9b273e6a9abc19314c3e6498be5d96be58953c9d017f024e927e5694bc82025b967c180d740303030304ee806005cc0cb9354cfc9e277d9f3883e7131912bcdcb73e262f4bd3e2e2e2e2e26310441e9825fe84c935e8140412e4b9e1406398181818200973d8f67818e6f1bcf020606398ef061184f01c08f01807f00c02f, -- n = 621
    0xa1001fa1683fa0e85f00684f301004f01406f6bd220f9c6469f38c8c8c898b899e7199e69f19132789ff9e67bf198666f9ae6ff2893ef9a26df9b270f9ca75f719fa80f284a2fa0a82f064f53cf9f27af9d672f9c26cf28c05fc099a61f9ba6af20809ce71f06031cc041010100c14ba0180174034e5053ff290a3f6fd2262e263225f9cc733c4c5fc7f3c5c4c5c41f68c771dfa789dfa13e507a050104e93a785014e6005cc00b98200a73fefff818e73dcff020606799ef02064d93f01c08f01807f00c02f, -- n = 645
    0x53800fd3b4dfd374ef8034e7980802780a037b7e7107ce322df9c52f38c89be71319f67ff1913290a5fa4693f19e67efa0e87f2a14afa0285fa1288fa2a8df71a5a98f29ca8fa6a9af0652548fa5292fa368afa2284f2a405fc09fa79fa1a82f2080a2e89f0206035d00c093981b7403002e606dca6a97e55153edf9c41f3898c899e775ddf1710bd0a429e2e26325c97ea428fe85294de81404146519e140c07398200d742f0bf84016e781e0f020606b1acf0689a2f01c08f01807f00c02f -- n = 669
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take693 : Progression 741 → Progression 693 :=
  prepend (a := 693) (ws := [
    0x2b4007eb5acfeb3ad7c01ad3cc04013c0501bdcf3883e7191c3ce2e32263226f9c697a67c644caa2afea9aafc691a5be9ba7fcae55be98a77e9ca83ea2a97dc6aeac3cad2bbeb2acbc1955553eacaabea5a8bea0a73caf017f0296a47e9ea6bc8202a3a87c180d7401040303060e806005cc0e395955fcb02bfdcf3883e71319137cf7bdfe2630fc3fe2e2e2632263344d1eaa2a7e855959e81404152549e14063a0081818200f7445117818e7c9f2f020606edbbf06c5b1f01c08f01807f00c02f, -- n = 693
    0x59800fd9b65fd9766f803667980802780a037bbe7107ce322ef9c54f38c89fe7131ab6aff19132c0b1fb06c3f1aa6aefaceb7f2d162fac2b5fad2b8faeabdf71b1ac8f2ccb4fb2acaf0658560fb12c2faf6bafae2b4f2d405fc0abaa9fadab2f2080aeeb9f020603dd00c0a3981d7403002e6075cb2ac7e5b16beef9c41f3898c89de80601f1710bd1c471e2e2633acebeb02bfe858965e8140415e579e140c08398200f74771df84016e81204f02060729caf0701c0f01c08f01807f00c02f -- n = 717
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend741 (h : Progression 741) : Progression 45 :=
  take45 (take333 (take453 (take549 (take621 (take693 h)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take46 : Progression 286 → Progression 46 :=
  prepend (a := 46) (ws := [
    0xb401f0b82cf0b02ef0042df00803fb04412f17590340df08823f05c1df07821f04c1cfd109c29f51710a82bf6420a428f080a01c07f00a026f05414f0941ff06c18f06817f07c19f06016f4004811f01405f00c02f, -- n = 46
    0x8a00f88c22788823780222f9808027b9a84612f8ba85e18f81c07f885015f8781f786a1cf8240ff8721e785c1a798880217908220f81a07786e1bf888621fa08420785020360d786418787e1df87c1d78701af86217f85a15782202fd24013044107883e930b02cf06418f240cc33f02009826f01807f00c02f, -- n = 70
    0x17401f1785cf1705ef0045df301004f731717175b9319191905817f14c55f0e842f0d83ff1144af06c2bf0c83cf13c52f3115c59f40840c060803c10f711304cf420a428f15854f1484ff0f032f06805f0fc36f12845f1083af84808020a0606060200b82cf0701bf35710d034f0a027fc840a00e038f01807f00c02f, -- n = 94
    0x75007c761d3c741dbc011d7cc04013c0501bc3f3883e7114453f1306019f19066f17c62f114055f1645df07c36f1585bf1685ef07ce2378e3e0e83de398e7e0c040419865e338cbe310bfe2d8ade0f00be82a8a1e2e0b1e2e8b3e418861e318c3e0c00b980370721bf8400ff87e7112048f114852f570c831f40641af60201a469f018060f020a0208011846f01807f00c02f, -- n = 118
    0x8d007c8e233c8c23bc01237cc04013c0501bc1f3883e7171919131911b870f1b131508021f1321086f1f07ff1cc77f09042f1c075f1d078f5121c89f08823f22c8bf0a10440f2007ef1dc74f1e876f22481f1d873f1c86ef08c05f1d472f40fc3ef401ec79f0208080606005cc00b846113c25093d441f3898c8b8b883e9131751c471f1003ff40a020882f02080206020606015455f01344df01807f00c02f, -- n = 142
    0xa5007ca6293ca429bc01297cc04013c0501bc4f3898b8c8c8c8b8d89890a43f8c8984c13f9324df890243791647f85427791046f9184879244afc893e50f85215794651f8409a2679384d792a49792046785602fe010c40f91c457904012648f810503040404030103008e1444ff0b02bf0bd62e262e262e20f9c5c47f1ffc644c12fd0270a3d03008094253c2801730103002e60c0801705cf01807f00c02f, -- n = 166
    0x17a00f97c5e79785f78025ef980802780a0378be7107d22279c644c6c5c5c4c4aa2b3c290abcb22d3cad2c7c2d173cb02cfc9c29bdc4b72e7c2c0b7cbb2efc0b92dfc5b16bd0017108821f816a59794a51f81685879424f785c02fd002e806011d000b980570be2ef85e1778be710bc3e8fbe2179c4c644c49d277c5a167d02a0afd00b62dbc017150547814050781030120487802e1f07cf01c872f01807f00c02f, -- n = 190
    0xd5007cd6353cd435bc01357cc04013c0501bc9f3885e9123c5a16de19869e5e97fe1c0cde5d17be5f181e6218fe25b979e6519dee2e263993e2679a3e1b871e699a7e04328c9e67199e60173e65991e1c80be64189e06097df8062987e053a00273012e1ac69f0e839f19c67f511fc41105e245115e2624c131e25795fe320c7e80681a1e0c18013a80674002e602021485f01807f00c02f, -- n = 214
    0x3b401f3b8ecf3b0eef004edf301004f01406f7123ce3232322279c64300c7cbd2ffc4c933bcd335fc3c1cbcd0357cd4363cc832fdc4c64644cf347c42f389cc7478761e79d675f830e238784e36cd9f0808020615454f300bef32cc8f360d4f0f405fc0338c9f358d2f806011d010100c043980751cfc3e0f7d45414fd441f0fc3f7885e71317107c52149e2e26323226318de3232380dfe018865e80c140406d1b5e06699be061987e0c10023980173012a4af802e20481f01807f00c02f, -- n = 238
    0x105007d06413d0441bc01417cc04013c0501bc9f38b8c898b891e9107d226f9c3e2e2e262791e9e1d879e7d1f9e7a9f3e1f901e7c1f7e721ddee27fa03e1f07fe81a07e0809ffe3f8fde800b886017fc0fd3ebced3afc0fc3e3ce939bc40017e820200174010e602080606025c42105e20881ea24f9c5c4c645c43f18260f883e9107c719c7e3f0fbe81e07be807f1fde00b8f03c3c01730101b66df808e310c4f08020606028ca3f01807f00c02f -- n = 262
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend286 (h : Progression 286) : Progression 46 :=
  take46 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take23 : Progression 311 → Progression 23 :=
  prepend (a := 23) (ws := [
    0x5801f05c15f05417f00416f301004f303810f710300df05014f0400ff02405f003c0efa01c08f02c0bf0280af0340cf01807f00c02f, -- n = 23
    0xb801f0bc2df0b42ff0042ef00803f1b13171d3102c0bf1d0a029f09026f08c25f04c1af08023f590ac2cf0c020604280280af05c16f00841ef06417f0a822f005012f05414f02409f00c02f, -- n = 47
    0x23003e2388be2288fe0088de602009e61184be762e0601be1c075e14057e09841e13055e21986fe1505be17842113da883d0f7c080902bc320cbdc40103c017103a0e78761cf85813782402f86e1a786c19f85a1478741c7a405304a11f883e09c27f3506819f0c431f008822f01807f00c02f, -- n = 71
    0x5e007c5f177c5d17fc0117bcc04013c0501bc2f3883e10042f131705416f15056f13851f11c4bf0642cf11049f1204cf311605af06019f1705cf020ac2af15c55f13048f06805f12444f12c47f1444ef602013c4dfa05cc01382f0b7f41f488721cf8a84c12f88a22f88c23785414fa02c0bfd00a629f8094257802e600dc37f01807f00c02f, -- n = 95
    0x1d801f1dc75f1d477f00476f301004f01406f13c24897e3622b8b3e0c033e320cde308c9e2268a5e2e8c3e2a0b5e310cbe0f071e0f9c46f1c7c1d07bc741d3c18370dbc806a1a3c182b0abc5a163c6718fc6317bc20017c6618bc60177c05213fd00818180470781d7842107a889e711384ef190d835f00641af4060201a469f060a080601304cf007c1ff01c08f01807f00c02f, -- n = 119
    0x11c00f91e46f91a47f802477980802780a037b889e9171919107d610845e3b0f1e13887e398ede3b8f3e840109e3d0fbe42915fa2eae243913e1304fe46119e21885e45111e4490fe43107e3e8ebe42101e1400be408f9e4410de21083ec013a02018200473008c227852147b8d889e27f898b8b883e911b86ef10440f22c8bf09025f6020c020a020602060208020a08011c47f01807f00c02f, -- n = 143
    0xa6007ca7297ca529fc0129bcc04013c0501bc5f48b8c88fe22c8df131709c28f2709ef25899f23c93f0ac50f23091f24094f31280a2f0a82bf290a4f0213c4ef27c9df25090f0b005f2448cf24c8ff26496f602025c95f01dd00c1002b85514fc2d0b3c51147d446f38b8988e83a7891244f89c26fa05014fd01364df83011c477808e802060201a068f01807f00c02f, -- n = 167
    0x5f003e5f97be5e97fe0097de602009e0280de3f9c4c5c6446f385415f93c50794e55f8622e794854f95056795c59f94653793e50f898b89896e5cf86018f9785e7810b62d7b01015e56f8922479424ff94c51f96657795854786402f95252795653fb00ce806020601dc2f8bbe19865e6e63621f9c4c5c4c6441f11e47f89364df8b42cf8056167a01030604010404002e24892f02060c01e078f019c67f01c08f01807f00c02f, -- n = 191
    0x1ac00f9ae6af9aa6bf8026b7980802780a03793e7107ce3221fa46442f58661a797c60787233f9765f797e60fa19066798462f99a697e8bab899e68f8701cf9a86a78ce3379a46879a267f99c65f98a5ef99864787402f9926279a06778cc32fb006e80800dd00c00b980970d43478761d78de1f87ef122489f1713126098f13171312c0b0f19464f34cd3f0d837f6020c009d000ba00373040103002e20481f01807f00c02f, -- n = 215
    0x77003e779dbe769dfe009dde602009e0280de4f9c41f38c88be71913190cc34f324cbf1320cdf34cd7f0f072f340d5f350d8f338d1f328ccf113c741d5e1d879e761d9e04388e1e1b8db367c5b16bccc32bcd133bcd8353c3d017cd5343c0cd323cd634be0082018057403002e6025c3b8ebe1f07be398e7ea362763f8ffe21f9c6c5c4c6441f1605878b898c898a62f8e037fa0681af88e368daf033ccff080206080202ccb3f02060808025896f02020882f01e479f01807f00c02f, -- n = 239
    0x83003e83a0be82a0fe00a0de602009e0280de579c41f38c89de384e3f1913170fc40f3ecfdf3d4f8f13b8f2f39cecf1107ff390eaf3a0edf7140102f10843f41104f061f87df3f8fcf3b4e8f10c05f3a8e4f03c8eef3ace6f3e0f5f6020803c4eff039d00c00b980a710440788a22795e7107ce263220f8be2fbc4d334fc7d1f3d040107d020300830180475008e304c1f020602b8aef0290a4f01c08f01807f00c02f, -- n = 263
    0x11e007d1f477d1d47fc0147bcc04013c0501bcbf48b8c895e7191319191313e8fcf1914210af10843f13f901f44914f3f504f4290ef1248df41d0cf43911f51314611af11446f4711cf046918f2308bf404350bf1b86df41503f408fff204510ff42d07f404fef11805f8005d01004100c053a018200b712047789424f88e23f9d895e71711bc699a7e2e263220f8f63dbc8b22bd0082830082820017301040103006e358d6f02060202d4b5f024892f012048f01c08f01807f00c02f -- n = 287
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take311 : Progression 455 → Progression 311 :=
  prepend (a := 311) (ws := [
    0x9b003e9ba6be9aa6fe00a6de602009e0280de67a45c644cf38b8b8c8c883e44914f19148122f12049f145919f4a92cf4551cf48926f13c99f47d24f49929f51314c132f12c4cf4d134f04c930f26097f4049523f1e077f4751bf46917f204b127f48d1ff46516f13005f8009d0100c0c0c063a018200c71384d78a027f89a26f9d897e71711fc729cbe2e2e2e20f90b42fc9725bd0082830082820027301030303008e3a0e8f0206020310c4f02789ef01384ef01c08f01807f00c02f, -- n = 311
    0xa7003ea7a9bea6a9fe00a9de602009e0280de6fa45c644ff48b8c8c885e4a92cf1914e13af1384ff14b931f50944f4b534f4e93ef154a5f4dd3cf4f941f51315214af14452f5314cf052948f290a3f404f53bf20881f4d533f4c92ff205113ff4ed37f4c52ef14805f800dd0100c1007ba018200d71505378ac2af8a629f9d899e717123c7b9efe262e2e20f920483ca328bd008283008282003730103010400ae3e8faf020602034cd3f02a8aaf015054f01c08f01807f00c02f, -- n = 335
    0x59801f59d65f59567f00566f301004f01406f3bd22e3228fa45c646443f284a278c8aa0a978a82af8a8ca4fab4ae7a8aa67aa4ab78b658fa9eaa7aacacfa898ac0b178ae2c7ac8b2782c4b0796057fa02aaa9f91845fa9aa5fa94a3f902b8abfaa6a7fa92a378b002fc008e8080608045d00c100738b42cbc5c16fc59167cec4df38b891e41906f107ce2e20f9354d7caf2bbd00828300828200473010301024c93780ce42509f0206020388e2f02d8b6f01685af01c08f01807f00c02f, -- n = 359
    0xbf003ebfafbebeaffe00afde602009e0280de7fa45c6453f48b8c8c889e5695cf1915a16af1685bf157961f5c974f57564f5a96ef184bdf59d6cf5b971f51315e17af1745ef5f17cf05e978f2f0bbf405b56bf25895f59563f5895ff205d16ff5ad67f5855ef17805f8015d0100c1009ba018200f71805f78c430f8be2ff9d89de717127c8c231e36262e2e20f94a52bcbb2ebd00828300828200573010301040500ce46d1bf02060203c4f1f0308c2f018060f01c08f01807f00c02f, -- n = 383
    0xcb003ecbb2becab2fe00b2de602009e0280de87a45c6455f48b8c8c88be5c974f19160182f18061f15d979f6298cf5d57cf60986f19cc9f5fd84f61989f513164192f18c64f65194f064990f320c7f4061583f2809ff5f57bf5e977f2063187f60d7ff5e576f19005f8019d0100c100aba018201071986578d033f8ca32f9d89fe71712bc95255e2a2a8be262e2e20f95f57fcc731bd0082830082820067301030104010500ce4b52df020602040100f0338cef019866f01c08f01807f00c02f, -- n = 407
    0x35c00fb5ed6fb5ad7f802d77980802780a037a3e71719163ce20f9c645c44f314c678c8b30cd78cc33f8b1cc8fb44d27b1aca7b34cf78da6afb2ece7b3cd0fa898b50d578d2357b58d678354d479a869fa033acdf956557b2ac9fb24c7f90348cffb36cbfb22c778d402fc00ae60806005cc0c3a018181171b06b78dc36f898d83678a3e7171319123c9c271e2ab2ade2b3acfe2e262e2bd2f5e699a5e8041418041410023980818200818037500ee4ed3bf020606043d0ff01c08f01807f00c02f -- n = 431
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take455 : Progression 551 → Progression 455 :=
  prepend (a := 455) (ws := [
    0xe3003ee3b8bee2b8fe00b8de602009e0280de97a44c5c6458f3883e9191911fd6360dbed7361e3a9bfed5b5ded7b63e8dc379ed936bedeb85fa2e2e2dfb83e3a0ebee2389e6f9bdee1381ee0b7fedf377edab5bede371e3b00bedcb69ee037de6f1bbec043a020200173030e8060208049c721c5e3b8edea7a45c4c645304c3c6c41f5898ad8b678af4bd7898b883e63d8ff374dcf70dc3f06020c1b46ef25cc00ba008180272deb7f82ccb3785014ea0206080204791ef0384e1f01807f00c02f, -- n = 455
    0x77801f77dddf775dff005def301004f01406f53ce262e322cfa441f48c8c891eb1cc74f719c8f1ecebf70dc6f71dc9f4741d4f729cdf755dafd1717175dd9f1e87bf771dcf3aceaf769d8f765d7f759d3f735c5f751d0f1f005f745ccf761d6f3a8e9f6025d0101000ba01974030103028e3c0eef1f47cf57ce262e26322a0a83e20fac4c580603c4c58f63fc4c5c41f348d279d2747bb6edf83010e83afe014e6005d000ba0017306c1f82f4bd781aea02060c04c130f03b4edf01807f00c02f, -- n = 479
    0x1f6007df77d7df57dfc017dbcc04013c0501bd3f4885e9177ce22fa448f58f03cfbbcf079027bfbb6ef7bbef0fa3d0f67bc4f2fbdaf97e8b8b8bdef8f90040fbe8fa79ee7b7be4f87be2f7fbdcf5fbcaeefbd8f4790402fbd2f27be0f779ec7afb012e8015cc0eba00274026e3ecf9f20c82f5153d2217a442f2aaaaf8aecbb7883eb1316398ef1695a5f1316f1bcf3d4f4f7cdf3f06020c1e47af29d002398057322c8f8310c478105010e56158f02051946f0204e138f01807f00c02f, -- n = 503
    0x41c00fc1f06fc1b07f803077980802780a037a9e9107ce322ff9c45f4893eb1f87ff7d9f8f21d03f7cdf6f7ddf9f480204f7e9fdf8160afd1717181e09f21887f8320cf40d02f82a08f82607f81a03f7f5f5f81200f22005f805fcf82206f40901f6029d002b981f7403002e8051c83209e44911eafa44c5c4c6444f2d4b578b10c47883eb131681a0f16e9baf131745d1f40500f82e0bf06020c1fc80f2dd002398067346d1f8334cd7810500ee5b56df0206054551f02051946f01807f00c02f -- n = 527
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take551 : Progression 575 → Progression 551 :=
  prepend (a := 551) (ws := [
    0x226007e27897e2589fc0189bcc04013c0501bd6f3883e719183d222fa44af590a437c1d08791a87fc17077c1f08fa4310e7c250afc3b117e8b8b8c3f10f91846fc49127a1e877c45107c430ffc3d0dfc2b06fc390c791c02fc330a7c410f7a1c86fb016e8015d0103a018017302ce44910f23c8ef5bce20f9c4c6444f2f6bdf883eb1316c5b1f13173dcff131799e6f4350cf88e23f060221887fc031d002ba0067368da78356d5f814e5f97ef0206058962f056158f01807f00c02f -- n = 551
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend575 (h : Progression 575) : Progression 23 :=
  take23 (take311 (take455 (take551 h)))

end OeisA288249

/- inlined OeisA288249.Multiples -/
/-!
Each hexadecimal numeral represents the complete cycle of the indicated
order. See Decode.lean for the encoding. The small examples at 23 and 24
come from Tom Sirgedas via Deldor14, those at 25 through 32 from winsid96.
-/
namespace OeisA288249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take24 : Progression 312 → Progression 24 :=
  prepend (a := 24) (ws := [
    0x5c01f06016f05818f00417f00803f1501405f0300df103410f04413f04814f505015f003c0ef02008f40380cf04c0ff02c0af01806f00c02f, -- n = 24
    0xbc01f0c02ef0b830f0042ff00803f01004f04813f08026f0601bf07020f107c22f05818f04c14f91710741ef15717510b02df48040380ef00ac29f09424f08c21f0841cf0881ff06c12fa4602005c16f02409f00c02f, -- n = 48
    0x11c01f12046f11848f00447f301004f59171d1d315b03c10f0fc41f0e83df0d038f0a42ff10042f0f440f04820f10443f411445f0380ff0d836f111044f42a0ec39f060405815f0b42bf0b02af10c3ff0f037f04405f1083ef0dc34f208008c21fb5131d17130741cf800c030f809425f01807f00c02f, -- n = 72
    0x5f007c6017bc5e183c0117fcc04013c0501bc2f589887e20f898280af8a02978681df88a24f83416788423f88c25789627798b88b02d78300cf8ba2ef830105414f8a628f89c25f88e21783202f80721a789222f9509e26f80ae0bc2df06c1af310c431f131b110c43f590a428f005416f406015455f060606010040f00dc37f01807f00c02f, -- n = 96
    0x1dc01f1e076f1d878f00477f301004f01406f7113ce2622a8afe0e03be2f8c3e11071e2e0bfe300c5e330d3e22c8bde360e1ee2e2348d7e2388e7e10043e3a8ebe041b86de380dde310b7e350cde1080be368d5e0318c1f80338cbe040c040c0239903d0efc5c2408fd441f08c2378e88b02c786c1afa00e4397830601030103002e12449f0200e439f01c08f01807f00c02f, -- n = 120
    0x11e00f92047791c48780247f980802780a0378be71919131b1311cc75f1308021f21086f1fc82f11bc74f1e47df09044f1d87bf1e87ef712248bf08c24f2348df0610c42f21c85f2087ff1ec76f09805f41d06ff1f078f1f479f2020c81f020a02080806015c2488fe1384dea22f9c4c5c4c6446d1b7c42107d02108bd0088223c080203c280174002e601705cf011445f009425f01807f00c02f, -- n = 144
    0x14e00f95053794c54780253f980802780a0378be910fd2262e3624290fe3226261304fe4e13de4a12fe4591fe242115e4491de1509fe46121ee250947e14855e5294be0c2709be4f93be4b929e48119e47113e46911e1580be45109e47917e426097e410049923e140c041001ba00570a428785815f8de19866f10bda2ea41105e26899e813851e8141004049125e00b980170ec3b7802e19465f01807f00c02f, -- n = 168
    0x17e00f9805f797c6078025ff980802780a0378de910fd221f9c6c49d27fc644c4c2c0b7cb42dbcac2bfca329fc49c28bca129bc3016fca42a3dc4b92efc2f0c3cbd2f7c185a167cb72d7caf2b3ca8293ca6287ca5283c31017ca2273ca728fc85815fc8200ab2a7c28180374006e8019c2f0b9e19063e3fa46c41f10c4378b8ba93c4f78b22c7a05a177a05040101545578103008e21485f0a0201d074f01807f00c02f, -- n = 192
    0x35c01f360d6f358d8f004d7f301004f01406f1fce21fa448f4896a5bf8c898986419f99867798863f9765ff89685d79725f786c33f978607b89a269f86a1b79aa6af830cc32f99e66f98e6279805e797c5cf97a5c786e02f9745a797e5df82e8030cc1f08021d001b980770d43478701bf8fe7107c45917e20f899267c4c4b12c7c65193d0330d3d02820080c230bc080b32cfc0471384e7802e2388ef020c83f01807f00c02f, -- n = 216
    0x3bc01f3c0eef3b8f0f004eff301004f01406f27d221fa44c5c646464300c7cbe303ccf353c3e1cfccc34bc4ca33bcd135bcc431fdc4c644cb337c45f1d275f8781ef9da76f810e438f88e364d7f08020615855f304bff31cc4f0338caf354d0f0f405f348ccf350cff8080806020800dd004b8761d3c3f0fbcc55153c1f0fc3f7889e91b107d22e262e20f8bd2f7c711c3d0310cbc57401a669f860503002e608020298a6f0a02025495f02020481f01807f00c02f, -- n = 240
    0x41c01f42106f41908f00507f301004f01406f27ce21fa44df38b89ca73f8c898987c1ff9f87f79e87bf9d677f89c87579d27778843ff9d8787b8a0281f882217a0a82f830fc3ef9fe7ef9ee7a79e07679dc74f9da74788602f9d47279de75f82e803ccf1f0606035d001b9809710440788821f93e7113c59165e2625e97be26a9abe2701c1e3e8f9e81f881e81410040791e5e0c0c00ba8057180607802e2c4b1f0284a1f01807f00c02f, -- n = 264
    0x11f007d2047bd1e483c0147fcc04013c0501bcbf3887e9127ce2e1e07be759dbe7fa09e25117e7e205e27c9fbe80a0de791ebe6322e27c1f5e22f91946fc48127d1d477c088a227c4721283f8304010d63579dc7679ea79781fa7cfa0a80789202fa047e7a087ffb03012e800dcc05b88e233c4b12bcc6a1a7c1f12c4b788be71312e0b8f113c691a5e2e2741d1e262799e7e44911e81e87de2ba02008180f73dfc18200371aa6af804e2ecbbf02ccb3f02026499f01807f00c02f -- n = 288
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take312 : Progression 456 → Progression 312 :=
  prepend (a := 312) (ws := [
    0x4dc01f4e136f4d938f00537f301004f01406f7113ce2279c43f489de710843f41106f42d0ef44515f4591bf45d1cf14097f4511af4611df91b144112f113ce298a67e2709fe9aa6be0c4b12be2392047bc2820761d7d07417d1d463c4f017d1a453c115447d1b45bd0e42fd80e74006e6011cc0239809a263c51143d454751d3c1f14651f8b889e7113d22178e0383c4fb3efc646450d437c95253d01043113d00475050305021284f810500ce38ce3f020344d1f0304c1f08020298a6f01807f00c02f, -- n = 312
    0xa7803ea829dea72a1e00a9fe602009e0280de6f9c41f48c893e719191913171910bc94255e2e29a26de2609bea0285e296261e9ea81e95267e9d27de29147e9ba79e62e2a4295e280a3ea6a9be0c51143e40c1400b987b1ebd2f4b7c13e4ebd314bbd424e7d2e4b3c51017d2b4a3e80174030104040403012e808005cc06b8a6293c5314bcdf3885e7107d62761d9e2e20f9c41f3898a3c8f78c942507809a277a03028aa2f802e4d535f00dcc1800b980818057501d274f802e36cdbf0344d1f01807f00c02f, -- n = 336
    0xb3803eb42cdeb32d1e00acfe602009e0280de77a441f489be717107d22632322179c41f29aa7f898ac2bfab8af7aaead78a8ca5faa2aaf8b4587a9ca9faa4ab7b8ac2b1f8b22d7acab2f8315e577abeaefab4abfaa6a778b802fa296a37aa8a87aaaa8f902b6acf802e6009d010041000b98180d74002e8039c5a967e2e8b9ea27fa441f48989ee7bf8b8b885ed107c9ca73e5715be82b8b1e80b02c1e0ac2b1e0c01b9802725695f8304012e3e8faf0203b8eef02038ce3f02c4b1f016c5bf01807f00c02f, -- n = 360
    0x17f007d805fbd7e603c015ffcc04013c0501bcff4883e9143ce217a44c5c6442f3883e58d65f131705df5d176f5bd72f157161f5a56df180bcf5996bf5a96ef715e57bf17c60f5f57df062ecbaf5dd75f5c96ff5ad66f18805f45855cf5b168f5b569f205cd71f005cc013a01808200273020e8005d007b8c12ffc6318bd1f4883e9107c84a13e2e21fa45c4c54f53fcba2e7d05d17bd01785e3c1705c3c082818037304010284a1784016e4310cf0203f4fdf0203c8f2f02f8bef018461f01807f00c02f, -- n = 384
    0x65c01f66196f65998f00597f301004f01406f43ce20fa459f38c8c8b42dfad0b57af2bf78d464faecbe78ae8bc7af6c07adcb8fb883e5cd75f10fce2c8b27e330cfecab2be0c6418fe1b983607c017313e4f7ad6b4fae2b77af0ba7b00bdfaf8bb78ce02fafebd7afcbcfc0403032e8005cc0838cc32bc6b1abc49e277c691a7c50f3885e9107c8b22de2a328de262a92a5e2e262e2b32cde6398de8082d8b9e801ba0281775dfc200173040102aaaaf810501ae46519f0204290af040100f01807f00c02f, -- n = 408
    0x1af007db06bbdae6c3c016bfcc04013c0501bd1f4885e9153ce2e3220f9c6444f38b1ac7f8c89898d034fb48d37b38cffb26cbf8b18c97b22cb78d869fb28cc7b8b52d5f8d6367b5ad6f831a468fb4ed2fb3ece7b30ca7b2cc8fb2ac878da02fb24c67b2ec9f82e8066d99f06011d00c00ba018181474004e8045c6c1ade370dbea297a442f4885e4b12cf107ce2e262b52d5e2e262bcaf3e689a1e8348d5e81410040cd335e0c02b982001730302c2b0f818e4bd2ff0204751df02043d0ff0350d4f01807f00c02f -- n = 432
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take456 : Progression 504 → Progression 456 :=
  prepend (a := 456) (ws := [
    0x38e00fb90e37b8ce47802e3f980802780a037a5e9107ce322bf9c5c5c5c5c6445f38b4ad3f8c89898dc37fb78df7b68dbfb56d7f8b48d57b52d778e46ffb58d87b8b82e1f8e2397b8ae2f831bc6efb7edefb6eda7b60d67b5cd4fb5ad478e602fb54d27b5ed5f82e806cdb1f06015d00c0c0c0c0c0bba0180174024e38ce1f1d073f514fd2262e263221f93e4fbc4c56e5bbc5c5c5c5c5c4c58e63bcdd373d06f1c3d02820081b26cbc18067303030303040102e2b8f818e50541f020604a128f0204751df01807f00c02f, -- n = 456
    0x3be00fbc0ef7bbcf07802eff980802780a037b8a5e9107ce322a79c44f48c8b8c8b88be716f5bff1913131d075f751d6f731cff70dc7f16f1c2f705c6f1e0ebf711c8f71765dbf1dc78f775ddf063a8e9f75dd5f73dccf721c4f719c1f715c0f1e405f709bcf71dc3f05d00e5b93e0c02b98201820200473028e806005d0093980ef3b7c7a1e7d45c53f4898b898c885e52d4bf1710bd6262e262e262e2d334de749d1e83a8ede81410040e5395e0c02b980818180174031cc778401ce5394ef020604e138f0204b52df03c0f0f01807f00c02f -- n = 480
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend504 (h : Progression 504) : Progression 24 :=
  take24 (take312 (take456 h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take28 : Progression 316 → Progression 28 :=
  prepend (a := 28) (ws := [
    0x6c01f0701af0681cf0041bf00803f01004f01405f03010f35104c15f513104011f06419f05414f0480df05012f03807fc003c0ff02009f01806f00c02f, -- n = 28
    0xcc01f0d032f0c834f00433f00803f1501405f05817f0902af0701ff08024f108c26f0681cf05c18f917508422f15717510c031f480404010f00bc2df0a428f09c25f09420f09823f07c16fa46020a205414f02008f00c02f, -- n = 52
    0x12c01f1304af1284cf0044bf301004f59195d5b171d0380ff11447f0c037f10444f0902ef0f441f10845f04c22f11848f0a010c43f6402c0cfb50fc3ff06460648402c0605815f0ac29f0b82bf11c3df0d430f0a828f09c24f04805f6009423f7b19515b0741cf820cc33f01807f00c02f, -- n = 76
    0x31803e320c5e310c9e008c7e602009e723221f84511fc5c0f043c57167c320ebc4b13fc1a0bbc48137c4c143c51153dc4e45f187c08301805214bc84a12bc2010047c380e3c42f4889c27788b62dfe10304c12f8b42c78a828f83202f89a2478a026789e25f874197b00aa29f806e84800c42ff530741cf709424f400d435f01807f00c02f, -- n = 100
    0x3d803e3e0f5e3d0f9e008f7e602009e0280df2227a46445a173c1d07bc63197c230ebc6018fc6419bc6a1b7c45d18bc701d3dc5c46d1bfc4751dfc2108bc791e7c08390e3c741cbc6617fc6e1abc22017c711bbc067193f006b1a7c017404008e820f83cf171309825f07c24091e20f859167c380dfd00761dbc18300273004e12c4bf0200f43df01c08f01807f00c02f, -- n = 124
    0x93007c9424bc92253c0124fcc04013c0501bc1f48c898b8c8c8380ef8d235f8fa41784a23f8f440788ee3df8fe4278e039f98c8b88ec3c7898b891847784812f92248f8308c22f9010e42f8304010661978d83578e63878f63bf9083ff9003d785002f9063f79043efc0403010404002e12848f0a428f1b09c27f10bce20f9c4c5c7446e1bbc481207c6445113c01d07bd0180808621bc0818180711c7c017306002e14451f01807f00c02f, -- n = 148
    0x15600f95855795456780255f980802780a0378be910fd2217ac48922fc644c4c270a3ca028bc9826fc8f24fc48823bc8d24bc2b147c90253dc4a529fc2a0afca92a7c185013fca3287c9b263c94243c92237c91233c2c017c8e223c9323fc84e137c820097257c280274006e8015c2a0a5e16859e37a46c41f488fc3f7a90c43789e277a05014fa050401012c4b7804ea0201e078f0a02019c67f01807f00c02f, -- n = 172
    0x30c01f310c2f308c4f004c3f301004f01406f1bd221fa445f5894251f8c898985a1779705d796059f94e55f894053794a5578622ef950567b897a5ff86018f98260f830b82df9765cf96658795854795452f95252786402f94c50795653f90b42cf904015e56f8500ae800dd003386017bc330cbc7f4898d898c891a46f8ba9445178b62d7a05c17fa050401015c577808ea0208020882f0201d876f01807f00c02f, -- n = 196
    0x6d803e6e1b5e6d1b9e009b7e602009e0280de3f9c43f4893e712e4bbf1913130cc34f340d2f320cbf2fcc3f12e0bef2f4c2f0dc69f300c4f71354d7f0d837f364d9f061a067f34cd1f32cc8f310c0f308bdf304bcf0e005f2f8b8f30cbff05d006398be0c04ba0037300ee1b06af0e438f1fce26245115e21f8a1287c4b32cfc6719bd0340d7d02820080c631bc1828037148527804e2348df021485f01807f00c02f, -- n = 220
    0xf3007cf43cbcf23d3c013cfcc04013c0501bc9f3887e9113d23218865e61189e699b1e1f8ebe681ade2671a5e6a9b5e64197ee26322679a3e22f8ed3bfc3d0fbcf13c7c08741cfc471ba6df8401030b22c798a61f99664781a46779b26a787c02f9ac6879b069fc04008e800dcc04b8781dbc400ffcc5815fc1f100407887e710bd226255155e262e3626318de398e5e819067e2ba00d735fc0cd337c0174004e8020294a5f025c97f02020c83f01807f00c02f, -- n = 244
    0x21600fa18857a1486780285f980802780a03793e710fd227f9c4e93afc644c4c3f103d0040bcf83efcef3cfc4e83bbced3cbc43207cf03d3dc50541fc4210fd09427c18801ffd03407cfb3e3cf43c3cf23b7cf13b3c44017cee3a3cf33bfc17401ee7af8301ee800dcc04b88420bc45113c9f3889e2d0b4f107c61185e26b9afe3f8fde820083e814100407b1ede0c01ba804718a62f802e2ccb3f028ca3f01807f00c02f, -- n = 268
    0x24600fa48917a4492780291f980802780a03795e710fd226f9c3c0f7cf23d3d03423c4b237d0041bc4fe40bd0542bcf83efdc41f1fa7ff88be4751ff1244af48521f022308bf11c86a17e00b986e1b7cf53cfcfb3e3c1023fbd09413c4a017d06403d0840fd80d74006e6029c4811de26097e6368d9e0f898263c44f3889e30cc3f107c689a3e263a27b1ede45915e8041e87de23a028101407c0f13c7c0671a86a7802e308c2f02c8b2f02026c9bf01807f00c02f -- n = 292
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take316 : Progression 436 → Progression 316 :=
  prepend (a := 316) (ws := [
    0x27600fa789d7a749e78029df980802780a03799e7107d23224fa464644c5c6441f2288b78b8a4091788e247a589778a308e7a52967a2c8ffa4c95789a4cfa4694798b8a689b7896267a729cf831304bf90305002e61cc72f46d19f04a926f4751af4b925f46918f13005f45d14fa02080602080808025d01000b980c71384d789c26f99e710bce26362626f9bfe20f9c41f3898a1a86f8c92e4b7809024fa03026298f802e48521f009cc1800b980671c471784002e338cef0310c4f01807f00c02f, -- n = 316
    0x153007d5454bd52553c0154fcc04013c0501bcff4883e9107d232323232323232262e3221f9c41f2729df898a2297a90a57a86a378a649bfa7aa0f8aa537a749ffa7ca17b8a9aa7f8a82afaa2a8f8314a527a96a4fa8ca1fa7e9d78ae02fa26e997a809e7a829ef9028ea2f802e600dd00c04101010101010101000ba0017401ee2aca9f16057f2bd6262689a3e2626e9bbe262741d1e262e20f9c41f3883e7107ce26291245e52147e8290a7e80a6299e0a2289e0c02398300173002e6005cc00ba00174002e8020350d4f032ccbf02a0a8f015856f01807f00c02f, -- n = 340
    0x5ac01f5b16af5a96cf0056bf301004f01406f3bd220fa44ff3883e913191910bce20f95154fc4c57163d6058bd5b57bc54a53fd55567c5b2cbd5255fd5656bdc56559fc5a16fd695a7c18b12c3d63587d5e56fd5754bc5d017d14f52bd58553d59557c815f577c0173004e8080208005cc07ba0017401ce2dcb5f1785df513fd220fa441f1f87e78b885ed107c9ea7be5815fe82c0b3e80b22c9e0ae2b9e0c01b9802725e97f84014e3fcfff0203c0f0f020394e5f02ccb3f01705cf01807f00c02f, -- n = 364
    0xc1803ec2305ec1309e00b07e602009e0280de879c5c6451f38c883e9171915456f55156f5956af194bff58968f158164f59d6cf5695df7107cafac3e21f9c57d5ffc6118bd81607c18be2f7c372deb6f802e625494f55d55f5755af59160f5b167f5a162f18805f5ad66f5a965f80608005d00c08ba0181810718660f8cc32f892849f8c83278a1e7171319107c85a17e2e21f9c5c55254bcbd2f3d0105615fd003740502c6b1f840103010292a4f810301ae4390ef02060603dcf7f0300c0f01807f00c02f, -- n = 388
    0x33600fb38cd7b34ce7802cdf980802780a037a1e7107d22dfa4645b173d6c5bbd7d60bc6b32fd7a603c5785f3d7f613d725d7dc41f2eebcf887e7165597f19c68f66599f06328c9f0dcc3b0be00b98a1283d6f5b7d755cbd7c5e3d845ffd805ebc68017d835fbd825f7e0201b74002e6041c67199e360d7e25013fe350d5e2879c42f4885e46d1bf152148f13155154f131715a96af324c8f4041705df400dd0140bdaf7e1000ba00272aeabf8105018e4791ef0204310cf040902f01807f00c02f -- n = 412
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take436 : Progression 532 → Progression 436 :=
  prepend (a := 436) (ws := [
    0x36600fb68d97b64da7802d9f980802780a037a3e910bd22b79c6441f38c889e7164593f1913131a46af6a1aaf681a3f65d9bf164196f6559af1b4d5f6619cf716b5aff1b06df6c5b1f06350d3f6ada9f68da0f67198f66995f66594f1b805f65990f66d97f05d00cfb3be0c023a01801740302ce8009d008b8da363c6f1bbd452f4885e910fc98a63e262af2bde2e262b72dde2e262beafbe699a5e8350d7e81410040cf33de0c02b98200173040102c2b0f816e4d134f02047d1ff02044511f0358d6f01807f00c02f, -- n = 436
    0x1cb007dcc72bdca733c0172fcc04013c0501bd2f4883e71914fce2379c646445f38b52d5f8c89898de387b80e17b70ddfb5ed9f8b50d77b5ad978e670fb60da7b8b8ae3f8e439fb92e4f831c06ffb86e0fb76dc7b68d87b64d6fb62d678e802fb5cd47b66d7f82e806ddb5f06015d0100c03398137403002e8049c729c7e3a8e9ea29fa44c5c4c6442f27a9ef8b887e5f57df17107cc9325e6f9bde8380e3e81410040db36de0c033980818017300c078401ae50140f020604a92af02047d1ff01807f00c02f, -- n = 460
    0x1e3007de478bde2793c0178fcc04013c0501bd3f4883e719153ce23f9c646446f38b82e1f8c89898ea3b7bb0ed7ba0e9fb8ee5f8b80e37b8ae578f276fb90e67b8bbaeff8f03cfbc2f0f831d875fbb6ecfba6e87b98e47b94e2fb92e278f402fb8ce07b96e3f82e8073dcdf06019d0100c03b98147403002e804dc789dfe3d8f5ea2a7a44c5c4c6443f29ea7f8b887e63d8ff17107cd3b4fe759d5e83b0efe81410040e739de0c03b980818027324c978401ae54952f020604e539f0204b92ef01807f00c02f, -- n = 484
    0x1fb007dfc7ebdfa7f3c017efcc04013c0501bd4f4883e719157ce2479c646447f38bb2edf8c89898f63e7be0f97bd0f5fbbef1f8bb0ef7bbaf178fe7cfbc0f27b8beafbf8fc3ffbf2fcf831f07bfbe6f8fbd6f47bc8f07bc4eefbc2ee790002fbbcec7bc6eff82e8079de5f0601dd0100c04398157403002e8051c7e9f7e40901ea2afa44c5c4c6444f2c2b0f8b887e685a1f17107cde379e7b9ede83e0fbe81410040f33cde0c043980818037348d278401ae59164f0206052148f0204f53df01807f00c02f -- n = 508
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take532 : Progression 604 → Progression 532 :=
  prepend (a := 532) (ws := [
    0x213007e1484be12853c0184fcc04013c0501bd5f4885e917bce3220f9c6448f38be2f9f8c8989902417c11057c0101fbeefdf8be0fb7beafd790a82fbf0fe7b8c1b07f90842fc2308f8320881fc1704fc07007bf8fc7bf4fafbf2fa790c02fbecf87bf6fbf82e807fdfdf06021d00c00ba0181e74004e8055c85211e4390dea2b7a442f488fe5e579f131699a6f17131709c2f17131745d1f40d02f420883f40a080207f9fef06025cc1000b9820047352d4f816e5f17cf02056d5bf0205354df041906f01807f00c02f, -- n = 532
    0x22b007e2c8abe2a8b3c018afcc04013c0501bd6f4885e9183ce3220f9c6449f38c1305f8c898990e447c41117c310dfc1f09f8c11077c1b09791688fc210a7b8c4b13f91445fc5314f8322087fc4710fc370c7c29087c2506fc2306791802fc1d047c2707f82e8085e15f06025d00c00ba0182074004e8059c8b229e46919ea2bfa442f4891e62d8bf1316e1b8f1713175dd7f17131799e6f43d0ef422089f40a0802085a16f06029cc1000b9820057376ddf816e6398ef0205a96af0205715cf044912f01807f00c02f, -- n = 556
    0x243007e4490be42913c0190fcc04013c0501bd7f4885e918bce3220f9c644af38c4311f8c898991a477c711d7c6119fc4f15f8c41137c4b1579228efc51167b8c7b1ff92048fc8320f832388dfc771cfc67187c59147c5512fc5312792402fc4d107c5713f82e808be2df06029d00c00ba0182274004e805dc91241e49925ea2c7a442f4893e6759df131729caf171317b1ecf171317edfbf46d1af42388ff40a080208ba2ef0602dcc1000b982006739ae6f816e681a0f0205e579f0205ad6bf04791ef01807f00c02f -- n = 580
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend604 (h : Progression 604) : Progression 28 :=
  take28 (take316 (take436 (take532 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take32 : Progression 320 → Progression 32 :=
  prepend (a := 32) (ws := [
    0x7c01f0801ef07820f0041ff00803f01004f01405f01c08f02c11f505819f0280cf105417f513105015f0741df06418f06016f405c14f04007fc004c13f0300df0240bf01806f00c02f, -- n = 32
    0xdc01f0e036f0d838f00437f301004f9310701ef02c0cf0b02ef0b42ff0a42cf07823f09028f03c18f08025f310c433f0340ef0d435f0600bc2df05815f08c21f0a024f0c029f09422f08820f03805f07c1cfa206c19f1310741df5710ac2bf05414f400c832f06009826f01807f00c02f, -- n = 56
    0x13c01f1404ef13850f0044ff301004f595357131750e03af110042f04011f1284cf0c037f11448f10846f0ec41f04c24f11849f12c4df082060f43df40c832f02009f5131d171310f03cf09023f1344bf0dc30f05005f800fc3bf11c44f2012447f0c0602060208409c25f1505815f0a028f01807f00c02f, -- n = 80
    0xce00f8d03378cc34780233f980802780a037b898b8b8ba88a23f8982c0bf8b02d78621d789a28f83818789427f89c2978a62b798c88c231f92120280afc88ca32fa40105a1678b62cf8ac29f89e25783602f8a42778a226f87418f940ae2af83030301030068197ea8c8b8bab898c88a028785815fa00ba2ef80a82a7802e60600f83ef00cc33f01807f00c02f, -- n = 104
    0xfe00f9003f78fc4078023ff980802780a03789e7107d2362318cbe260e03be3a0ede378e5e22e0c3e348dbe10079e330d7e350ddee23c8f7e0f841e3e8fbe0c1d875e3b8ebe390dfe358cde1100be8308b9e360d1e368d3e40398e3e141000b980470821ff846117a889e71b1917118862f0e839f40741ef401e078f01c070f0206080808014451f00f43df008421f01807f00c02f, -- n = 128
    0x97007c9825bc96263c0125fcc04013c0501bc1f48c898b8c8c8b83a0f78de38f8ec3cf8f840790243784c24f8fc42790443f90644798c8c88fa3ff898b892049784a13792a4af8309023f9011644f84040106a1a78e438791041f9083f785202f81003e790c40f8f23b7b040403010404002e1304af0a829f1b0a028f10bce20f9c4c5c4c46c1b3c485217c644711bc01e07fd0180808a22bc18082818017306002e14c53f01807f00c02f, -- n = 152
    0x2bc01f2c0aef2b8b0f004aff301004f01406f17d221fa443f4891a47f8c898985014f9485379384ff9264bf89184979224b785829f9284c7b895255f85616795a56f830a428f94e52f93e4e79304a792c48f92a48785a02f92446792e49f90a027f90401364cf84006e800dd002b856153c2e0b7c6f48d883e9120080f522489f14450f40a42af40a080202689af0208020a0201e87af0a0201a469f01807f00c02f, -- n = 176
    0x31c01f320c6f318c8f004c7f301004f01406f1bd221fa445f38b894a53f8c898985c17f9785f79685bf95657f89485579525778642ff958587b898261f86219798a62f830bc2ef97e5ef96e5a796056795c54f95a54786602f95452795e55f90b82df904016658f830300ae800dd0033862183c340cfc7f4898d898c891e47f8da94c5378ba2e7a05e187a050401016459783006ea0208021084f0201e078f01807f00c02f, -- n = 200
    0x6f803e701bde6f1c1e009bfe602009e0280de3fa443f4893e912f4bff1913130d035f350d6f330cff30cc7f12f0c2f304c6f0e06bf310c8f71364dbf0dc38f374ddf061a869f35cd5f33cccf320c4f318c1f314c0f0e405f308bcf31cc3f05d0065993e1004ba0037400ee1b86cf0e839f23d226248121e2178a1287c4c4b92e7c691a3d0350dbd02820080ca32bc080bb2efc047148527802e24c93f02021c87f01807f00c02f, -- n = 224
    0x3dc01f3e0f6f3d8f8f004f7f301004f01406f27d221fa443f38c8c86419f98c6479ae6e78803bf9a86d789a46b79b26f799867fb898c89a66af88be3c4f3f0f83ff3d4f5f021d875f11c709bfe10040c2d0b3e6498fe67999e06b1a5e6e9b1e1f80be6d1a9e6e1aff0100c01ba00374012e1e878f10440f316458f07c41105e227a44c6c4c644b02c3c5c4c5c6c4ca32bc751d3d0330d3c57401b66df81a268f802e608020a02080294a5f02026499f02021485f01807f00c02f, -- n = 248
    0x43c01f4410ef43910f0050ff301004f01406f2bce21fa448f48b8701cf9bc7079de7a788c41f9d879789d47779e27b79c873fb883e3a4ebf117c84a17e2208be86a1be0441103e238f93dfc01730ca3279c26ff9ce72781dc7579ea78788a02f9e47679e877fb04010e800dcc053886213c4711bcc6418fc1f11c477889e71312b4adf117c65195e2626d9b7e40901e81c875e2ba0280ed3b7c201803719a66f804e2c0b0f02a0a8f02024491f01807f00c02f, -- n = 272
    0x49c01f4a126f49928f00527f301004f01406f2fce21fa44af3898c87c1ff9ec7c7a0e86789847fa088578a04837a128779f87ffb883e40503f117c90a47e25097e92a4be044711be2391143fc01730e037f9f27bf9fe7e7820c817a1a84789602fa14827a1883fc0103014e800dcc05b892243c4d133cc4c6f1bbcc49a26bc44f3889e9107c699a7e2e323627d1f5e46919e81f881e2ba028105417c0820200571ac6b781018e63f816e5bf802e2749df01807f00c02f -- n = 296
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take320 : Progression 440 → Progression 320 :=
  prepend (a := 320) (ws := [
    0x27e00fa809f7a7ca078029ff980802780a03799e7107d2322579c64644c5c6441f2308d78b8a4893789024fa609978a38907a5a987a3491fa5497789c4dfa4e96798b8a709d789826fa7a9ef831344cf90305002e61d474f47d1df04b92af4851ef4c929f4791cf13405f46d18fa02080602080806029d01000b980c713c4e789e27799e710bce20fac4e1387c5c4c5c41f3898a2288f8c9324c78092257a03026a9af802e49525f009cc1800b9820057501bc6f7802e340d0f0318c6f01807f00c02f, -- n = 320
    0x2ae00fab0ab7aacac7802abf980802780a0379fe9107d22179c646464646464644c5c6443f3883e4f53ff1314853f5314ef51d4af14d93bf50545f158a8f4f943f50946f7154553f15456f55555f0629ca6f53d4df52947f50d3ef16005f44ed36f51140f51541f2052d49f005cc01ba0180820202020202020180274002e803dc56957e2c8b1e6f8d334fc4c4df37fc4c4ea3abc5c41f3883e7107ce20f9c4c52649bca6297d053153d0150543c148523c18047306002e6005cc00b9808180374002e8020358d6f02a8aaf015c57f01807f00c02f, -- n = 344
    0xb7803eb82ddeb72e1e00adfe602009e0280de77a441f489fe710bd2262e3221f9c4c55555fc4c58167d6459bd5f58bc54c547d59577c5c2d3d5656fd5a57bdc5695afc5b173d6d5b7c18b32cbd67597d6257fd5b55bc5e017d151533d5c563d5d567c8163587c08180374030104004e603dd000ba00e71725bf8be2f7a1e9107d220f8fe3fbc5c4c6c4c645c4c541507cb22c7d05916bd01685a3c160583c18280273040104025e97f84014e40501f0203c8f2f02039ce7f02d8b6f01745df01807f00c02f, -- n = 368
    0x61c01f62186f61988f00587f301004f01406f3fd2262e3228f9c43f38c8c887e7107cb6adfe262f0bfebe2fdebbaf5e2b32d7eb8aebe31181eb72e7eb92edee2c0b07e308c5ec2b0be0c5f97debfafbebd2efeb9adde3200be8b5acdeba2e1ebaae3e40bdaf3e00b9803740403006e6045d00c041007b8c430bc65193d450f48b898c883e4350df1710bd22e20f95655bcbe2f7d05f183d0180603c1785e3c18047301030294a5784018e44110f0206080203d4f5f018c63f01807f00c02f, -- n = 392
    0x67c01f6819ef679a0f0059ff301004f01406f43ce20fa45cf38c8b82efae0b97b02c378d866fafcc278af8c07b06c47aecbcfb883e5ed7df10fce2ccb37e340d3eceb3be0c66197e1b98b627c0173146517ae6b8faf2bb7b00be7b10c1fb08bf78d202fb0ec17b0cc0fc03038e8005cc0838d033bc6d1b3c4a2287c6b1afc50f3885e910fc90241e2a5295e262ab2ade2e2b72dde65995e8082e8bde801ba02817f5ffc2008180472b2acf8105016e48d23f0204390ef041104f01807f00c02f -- n = 416
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take440 : Progression 536 → Progression 440 :=
  prepend (a := 440) (ws := [
    0xdb803edc36dedb371e00b6fe602009e0280de8fa44c5c6453f388be7191911bce262ceb3fe26350d7ed635ded3b55e2ca333ed0b4be371b1ecf347ed134dee2d8b67e368ddedab6be0c6b9aded7b5bed534fed1b3de3800be8ccb29ed2341ed2b43e40d5b53e040c033a020180573026e8060208045c6e1b5e388e1ea297a45c4c6443f26298f8b885e5ad6bf17107cc0301e6b1abe8358d9e80d8361e0d4351e0c1402b9808180172dcb7784018e4d134f02060802044d13f01bc6ff01807f00c02f, -- n = 440
    0x1cf007dd073bdce743c0173fcc04013c0501bd2f4883e71914fce247a46445f38b5ad7f8c89898e038fb88e37b78dffb66dbf8b58d97b62db78e871fb68dc7b8b92e5f8e63a7b9ae6f831c470fb8ee2fb7ede7b70da7b6cd8fb6ad878ea02fb64d67b6ed9f82e806edb9f06015d01004398137403002e8049c739cbe3b0ebea29fa44c5c4c6443f284a178b887e5fd7ff107ccb32de709c1e8388e5e81410040dd375e0c03398047304c1784018e51545f020604b12cf02048521f01807f00c02f, -- n = 464
    0x1e7007de879bde67a3c0179fcc04013c0501bd3f4883e719153ce24fa46446f38b8ae3f8c89898ec3bfbb8ef7ba8ebfb96e7f8b88e57b92e778f477fb98e87b8bc2f1f8f23d7bcaf2f831dc76fbbeeefbaeea7ba0e67b9ce4fb9ae478f602fb94e27b9ee5f82e8074dd1f06019d01004b98147403002e804dc799e3e3e0f7ea2a7a44c5c4c6444f2a8aa78b887e64591f107cd5b57e769d9e83b8f1e81410040e93a5e0c03b98057328ca784018e55d57f020604ed3bf0204c130f01807f00c02f, -- n = 488
    0x1ff007e007fbdfe803c017ffcc04013c0501bd4f4883e719157ce257a46447f38bbaeff8c89898f83efbe8fb7bd8f7fbc6f3f8bb8f17bc2f379007dfbc8f47b8bf2fdf8fe407bfafef831f47cfbeefafbdef67bd0f27bccf0fbcaf0790202fbc4ee7bcef1f82e807ade9f0601dd01005398157403002e8051c7f9fbe41103ea2afa44c5c4c6445f2ccb378b887e68da3f107ce0381e7c9f1e83e8fde81410040f53d5e0c0439806734cd3784018e5a569f020605294af0204fd3ff01807f00c02f -- n = 512
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take536 : Progression 608 → Progression 536 :=
  prepend (a := 536) (ws := [
    0x217007e1885be16863c0185fcc04013c0501bd5f4883e71915bce25fa46448f38beafbf8c898990441fc19077c0903fbf6fff8be8fd7bf2ff790c83fbf9007b8c2309f90a437c2b0af8320c82fc1f06fc0f027c00fe7bfcfcfbfafc790e02fbf4fa7bfefdf82e8080e01f06021d01005b98167403002e8055c85a13e4410fea2b7a44c5c4c6446f2f0bc78b887e6d5b5f107ceababe82a09e841909e8141004101405e0c04b98077370dc784018e5ed7bf0206056559f0205394ef01807f00c02f, -- n = 536
    0x22f007e308bbe2e8c3c018bfcc04013c0501bd6f4883e71915fce267a46449f38c1b07f8c898991044fc49137c390ffc270bf8c19097c230b791889fc290c7b8c5315f916467c5b16f8322488fc4f12fc3f0e7c310a7c2d08fc2b08791a02fc25067c2f09f82e8086e19f06025d01006398177403002e8059c8ba2be4711bea2bfa44c5c4c6447f314c578b887e71dc7f107cf53d5e88a21e844915e814100410d435e0c05398087394e5784018e6358df020605a168f0205755df01807f00c02f, -- n = 560
    0x247007e4891be46923c0191fcc04013c0501bd7f4883e719163ce26fa4644af38c4b13f8c898991c47fc791f7c691bfc5717f8c49157c531779248ffc59187b8c8321f922497c8b22f8323c8efc7f1efc6f1a7c61167c5d14fc5b14792602fc55127c5f15f82e808ce31f06029d01006b98187403002e805dc91a43e4a127ea2c7a44c5c4c6448f338ce78b887e765d9f107cffbffe8ea39e847921e8141004119465e0c05b980973b8ee784018e67d9ff020605dd77f0205b16cf01807f00c02f -- n = 584
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend608 (h : Progression 608) : Progression 32 :=
  take32 (take320 (take440 (take536 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take36 : Progression 324 → Progression 36 :=
  prepend (a := 36) (ws := [
    0x8c01f09022f08824f00423f00803f5101806f03c10f04814f05c1bf1d04412f0701ef95108021f46040280af007c1df06819f04c0ef06016f204205013f01405f00c02f, -- n = 36
    0xec01f0f03af0e83cf0043bf301004f5150741ff170280bf0bc31f07825f03c1af08828f0942af0b02ff0c032f950d838f040300df710e439f4a0605c16f0b82cf00cc2ef09822f03805f0841cf0a827f82806007c1df3917509024f05815f0d034f40a429f01807f00c02f, -- n = 60
    0x14c01f15052f14854f00453f301004f3757131750e03af510042f04011f1284cf0c037f11448f0ec41f05426f10846f11849f3113850f413c4ff4603c10f0fc3ff514451f0209424f1344bf0dc30f05005f201043df11c44f2a12447f020602064600ac29f51b71b13171908821f460f03cf4600a82af01807f00c02f, -- n = 84
    0xd600f8d83578d436780235f9808027a980e04785ed11244bf1305c18f1705ef10047f14455f07432f13853f14856f15c5af07c318cbe4180b861187c18200818048123c080808027c4c350d7c6c4c5c41f0a02878988d234f86418f90105013f8be2ef8b42bf8a627783802f808a2078aa28f900b62cf83008e0e036f0781df0cc33f01807f00c02f, -- n = 108
    0x10600f90841790442780241f980802780a03789e7107d22e362348d7e260e83de3c0f5e398ede2310cfe368e3e1087de350dfe370e5ee23e8ffe10043e40903e0c1e879e3d8f3e3b0e7e378d5e1180be8338c5e380d9e388dbe403b8ebe140c1000b9804708620f84811f8be71b1311785ef119866f0f03bf40781ff401f07cf01d074f0606020808014c53f010040f008822f01807f00c02f, -- n = 132
    0x9b007c9c26bc9a273c0126fcc04013c0501bc5f4883e919107c3b8f3e32262e1204be47923e44919e4110de3d0ffe3d901e14893e3c0fde3e103f224a92fe13851e4c933e102408fe49121e408f9e1400be3f0f1e043105e3f8f5e46113ec0410042907e00ba020017400ae1304af0a829f1bc300c1e20f8701c3c644711bd02509bd02830083007d1f7c0173006e17c5ff01807f00c02f, -- n = 156
    0x2cc01f2d0b2f2c8b4f004b3f301004f01406f17d221fa444f3892249f8c898985215795055794051f92e4df89204b792a4d785a2af9304e7b895a57f85816f96258f830a829f95654f9465079384c79344af9324a785c02f92c4879364bf90a428f904013e4ef83008e800dd002b85815bc2f0bbc6f4898d898c8904417a9244978a6297a05415fa050401013c4f7804ea020801dc77f0201ac6bf01807f00c02f, -- n = 180
    0xcb007ccc32bcca333c0132fcc04013c0501bc6f4887e911fce254957e32262617861e60185e5c177e57967e25415de56965e198c3e58169ee26298fe19067e64993e0c300bfe61983e5d971e5a161e5915be58959e1a00be57151e5995fe42f0bbe41005b96be0c03ba0037400ce19062f0d434f1fd220fa441f12248fa94c5378be2f7a06018fa050401016c5b786008e25094f02022489f0201e87af01807f00c02f, -- n = 204
    0x71803e721c5e711c9e009c7e602009e0280de3fa443f4895e71304c3f1913130d436f360daf340d3f31ccbf1300c6f314caf0e46df320ccf71374dff0e039f384e1f061b06bf36cd9f34cd0f330c8f328c5f324c4f0e805f318c0f32cc7f05d006799be0c053a0037400ee1c06ef0ec3af23d224791fe21f8a629bc4c4bb2efc6b1abd0360dfd02820080ce33bc180be2fbc03715254f804ea02022489f01807f00c02f, -- n = 228
    0x7d803e7e1f5e7d1f9e009f7e602009e0280de4fa441f48c88fe90cc34f328ccf36ce0f10479f360def1358daf374e2f340d3f71319135cd9f117c7a9efe1f881e7c9f3e043c0efe238e538fc2008185c16fccd32fcd3343c0da35bce1373c40017cde363ce036fe0077404002e8025c3e0f5e21083e62d8b5e0f884213c44f4883e710bc5a169e3626719de323b8ede81a06bf401ba00df37fc0d5357c05716e5bf802e298a6f02026c9bf02021c87f01807f00c02f, -- n = 252
    0x44c01f45112f44914f00513f301004f01406f2bd221fa447f38c8b8721d79c47279e67c788e42f9e07b789dc7979ea7d79d075fb883e3b4eff117c86a1fe2288de88a23e0442107e238fd3efc01730cc32f9ca71f9d674781e47779f27a788c02f9ec7879f079fb040300ee800dd005388821bc4811fcc65193c1f12048788be91312ccb3f113c65195e2e2626f9bfe41905e81d077e2ba0280f13c7c2018081802719a66f802e2d8b6f0202a8aaf02024c93f01807f00c02f, -- n = 276
    0x25600fa58957a5496780295f980802780a03797e710fd226fa43f103cfa3f3d0b443c4d247d0843bc50642bd0d44bd0040fdc41f20a83f88be49527f12c4cf4a529f022408ff11c8aa27e00b98721c7cfd3efd03403c10a41bd11433c4c017d0e423d1042fe00d74006e602dc4a125e2709be626388e1e624e139e2279c44f4885e360d8f13c0f0f1b13f8fef23c8ef410041f15d014084a13e00ba80571b66df81019264f81725cf802e27c9ff01807f00c02f -- n = 300
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take324 : Progression 444 → Progression 324 :=
  prepend (a := 324) (ws := [
    0x28600fa88a17a84a27802a1f980802780a0379de9107d2217a46464646464644c5c6442f3883e4a52bf131344ef4e13af4cd36f148927f4b531f1449ef4a92ff4b932f714f53ff14051f50541f062749cf4ed39f4d933f4bd2af14c05f449d22f4c12cf4c52df204dd35f005cc013a01808202020202020200274002e8039c51943e2a0a7e678c631bc4c4d234bc4c4dd377c41f3883e7107ce20f9c4c515457c9c26fd04e13fd013c4f3c1344d3c18037306002e6005cc00b980474002e8020324c9f0280a0f014852f01807f00c02f, -- n = 324
    0x15b007d5c56bd5a573c0156fcc04013c0501bcef4883e912bce323226322632322179c41f282a1f898a62a7aa0a97a96a778a749ffa8aa4f8ae557a84a3fa8ca57b8aaaabf8ac2bfab2acf83152547aa6a8fa9ca5fa8ea178b202fa27e9d7a90a27a92a2f9029ea6f802e6009d01004100410100c053a0017401ce2bcadf16859f513fd220fa44ee3bbc5c4c5c42f6883e4b52df2a0a7f415055f4055154f05314cf0600dcc013b001730400eea0203a0e8f020374ddf02acabf016058f01807f00c02f, -- n = 348
    0xb9803eba2e5eb92e9e00ae7e602009e0280de77a441f48a9e913171910bce20f95956fc4c5916bd685abd6359bc55255fd5d587c5d2dbd5a57fd5e58bdc56d5bfc5c177d715c7c18b52d3d6b5a7d6658fd5f56bc5f017d15754bd60573d61577c8167597c0173004e8060208051d000ba00e71765cf8c02ffa1e9107d220fac4c509427c52d4b7c4c645c4c545517cb42cfd05a16fd016c5b3c164593c1803730401040105012e4310cf040d03f0203d0f4f0203a4e9f02e0b8f01785ef01807f00c02f, -- n = 372
    0x31600fb18c57b14c67802c5f980802780a0379fe9131719147ce22fa46443f3883e5c573f1317c60f60182f5ed7ef15a96ff5d579f18cc2f5c977f5d97af7161587f18863f62589f06304c0f60d81f5f97bf5dd72f19405f45bd6af5e174f5e575f205fd7df005cc01ba0200573022e806020803dc63189e330cbea287a45c4c6442f2248978b885e52549f107cad2b5e6017fe8300c3e80c2309e0be2f9e0c02398027298a6784016e45515f0206080203dcf7f019064f01807f00c02f, -- n = 396
    0x34600fb48d17b44d27802d1f980802780a037a1e913171914fce2279c5c6445f3898b12c5f898ca337b30cd7b26cb78b00c2fb1ac8f8d2677b14c7fb1cc97b8b3acff8d034fb42d0f8319a667b36ccfb2cc9fb1ec578d602fa30ac07b20c67b22c6f9032ecaf810300ae80606011cc09ba01808201071a46878d835fa8a3e9171319107c8f23de2e2279c5c4c56f5bfccc32fd06619fd019c673c194653c182804730302ccb378401ce48521f02060802041906f01a86af01807f00c02f -- n = 420
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take444 : Progression 492 → Progression 444 :=
  prepend (a := 444) (ws := [
    0x37600fb78dd7b74de7802ddf980802780a037a3e9131719153ce22f9c5c6446f3898b42d1f898d6367b60d97b56d778b30cefb4ad4f8de6d7b44d3fb4cd57b8b6adbf8dc37fb72dcf831b26c7b66d8fb5cd5fb4ed178e202fa33acc7b50d27b52d2f9035ed6f810300ce80606015cc0a3a01808201171bc6e78e438fa8a5e917131910bc98261e2e21fac5c5c4c584613cd835fd06c1b7d01b46d3c1ac6b3c18280573030402ecbb78401ce4cd33f02060802045515f01c070f01807f00c02f, -- n = 444
    0x3a600fba8e97ba4ea7802e9f980802780a037a5e9107ce3229f9c49f38c88be716c5b3f1913131c472f721caf701c3f6ddbbf16c1b6f6d5baf1d4e5f6e1bcf71735cff1d075f745d1f06390e3f72dc9f70dc0f6f1b8f6e9b5f6e5b4f1d805f6d9b0f6edb7f05d00dfb7be0c02ba0180973026e806005d00938e939fc771dbd453f4898b898c889e51d47f1710bcbf2fde2e262cd335e719c5e8390e7e81410040df37de0c0339820047302c0f84016e5294af020604b92ef02048d23f01807f00c02f -- n = 468
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend492 (h : Progression 492) : Progression 36 :=
  take36 (take324 (take444 h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take40 : Progression 328 → Progression 40 :=
  prepend (a := 40) (ws := [
    0x9c01f0a026f09828f00427f00803f01004f04c14f08022f03c19f07020f0641ff07821f08423f5710681bf31509025f0646080280af04811f0881cf06015f07418f05413f05012f0941df040400ff01405f00c02f, -- n = 40
    0x7e00f8801f787c2078021ff9808027be8d8e816067885817f8641a784214785016f8200e785e19783e0e43bf0380ff0f43df0280e036f0c0405013f09c25f09824f0d431f0b829f03c05f0d030f0b42af406007c1dfb5108822f10ac2bf1906819f400e83af00781ef01807f00c02f, -- n = 64
    0x57007c5815bc56163c0115fcc04013d4d756d4d647410047c4812bc4311bc3d107c320e3c4912fc150a3c46127c2f0a62afd120a228f81806f88a22f889c277a161009e26f83002e406819f0d834f0d433f13048f11c42f05805f12c47f1003dfa0200ac29f05c16f3171b13191909424f11044f4040bc2ff01807f00c02f, -- n = 88
    0x1bc01f1c06ef1b870f0046ff301004f01406f0fce322622689fe0d037e2b8b3e10069e2a0afe2c0b5e2f0c3e2288ade320d1ee2e2308c7e2348d7e0f03fe368dbe0419865e340cde2d0a7e310bde0f80be328c5e02d8b1f802f8bbe040c04100c01b8370d7c21083c1f3898e88a028786418fa00d435782209783060103002e6011044f0200d836f01807f00c02f, -- n = 112
    0x10e00f91043790c44780243f980802780a03789e9107d22e26322368dfe260f03fe3e0fde3b8f5e2330d7e388ebe11081e370e7e390edee240907e10845e4290be0c1f87de3f8fbe3d0efe398dde1200be8358cde3a0e1e3a8e3e403d8f3e10040c1000ba004708821784a127a88be91913118862f0f83df407c20f4020080f01e078f020806020a02015054f008c23f01807f00c02f, -- n = 136
    0x4f803e5013de4f141e0093fe602009e0280dee227a441f48c898b88f63ef8c898b84a1379264af91a48790c4578fc41f8fe42785425f8f841790042fc89324df85014f93a4ef8409424f92c4a790a40785202f9043e781144379063f792046fb0104011243f83010404002e8011cc827099e2a16057ea217ac4c46318fc41f488f03c78c892247a04c13fa0506010606040103006e801745df01807f00c02f, -- n = 160
    0x16e00f9705b796c5c78025bf980802780a0378de710fd22179c6c49525fc644c4c2a0afcac2bbca429fc9b27fc49426bc9927bc2e15fc9c283dc4b12cfc2d0bbcb52d7c1856157caf2b7ca7293ca0273c9e267c9d263c2f017c9a253c9f26fc174014650f8503004e800dcc03385a163c300bfc6f38988ea3af89890240f8b8b892c4b78aa2a7a056167a05040101445178103006e80201e078f01c070f01807f00c02f, -- n = 184
    0xcf007cd033bcce343c0133fcc04013c0501bc7f3887e9113ce322e25695fe32262618063e6218de5e17fe5996fe256165e5896de1a0c7e5a171ee264997e19869e6699be0c310c3e6398be5f979e5c169e5b163e5a961e1a80be59159e5b967e0ba00bb2e7c1820180474006e601dc330c9e1b06be3f9c41f58989204878b8989545578c2307a062197a05040101745d785010300ae802288af01fc7ff01807f00c02f, -- n = 208
    0x39c01f3a0e6f398e8f004e7f301004f01406f27ce21fa45c6464642e0bfcb62e3cc7333c3c1bfcc432bc4c231bcc933bcbc2ffdc4c644c3317c45f1c271f8741df9ca72f810dc36f88e344cff08020614c52f2e4b7f2fcbcf0318c2f334c8f0ec05f328c4f330c7f80808060800dcc04b8721c3c3d0f3cc52147c1f0f43d7887e7131b107ce2e20f9c4b42d3c6d1b3d02f0c3c574019665f8604002e60206020284a1f026499f024491f0201f47df01807f00c02f, -- n = 232
    0xff007d003fbcfe403c013ffcc04013c0501bc9f3887e912bce322e26e9bfe3226261e07be7a1ede761dfe719cfe26e1c5e709cde200f7e721d1ee27c9f7e1f881e7e9fbe0c3d0f3e7b9ebe779d9e741c9e731c3e729c1e2080be711b9e739c7e0ba00eb3a7c1820180a74006e6025c3f0f9e21083e4f9c44f15c577898b8989b06c78f23c7a07a1f7a05040101d475783010301a669f812e2b4adf02749df01807f00c02f, -- n = 256
    0x117007d1845bd16463c0145fcc04013c0501bcbf3887e9117d232322e1d077e731d1e7b9f9e2410fe7a1f5e2791ede7c9fde761dfee20f8f13cfc45f22289f88c23fa2a8af8110c42f88e404fff005cc340cfe749cfe779d9e07b1e5e7e9f1e2380be7d1e9e7e1efec10101002ba00373016e22888f12448f31319c66f3124892f113ce217a442f190647883e713138ce3f21484f40ec3cf15d01407a9ebe100c00b9803719665f81017a5ef815e57f802e25495f01807f00c02f, -- n = 280
    0x12f007d304bbd2e4c3c014bfcc04013c0501bcbf3887e913bce20083e7f201e87a29e27127e86225e28521de88a2de8220fee20f90942fc45f25295f89826fa5a96f8112448f88e46517f005cc3a0e7e809ffe83a09e087215e8aa21e2680be89219e8a21fec073a00373016e25894f13c4ef3131cc72f312789ef113ce2278cc333c43f1c070789e479789fa7ef922487a0822178ae80a04350df0c005d401b8e338fc01719665f81765df802e284a1f01807f00c02f -- n = 304
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take328 : Progression 448 → Progression 328 :=
  prepend (a := 328) (ws := [
    0x51c01f52146f51948f00547f301004f01406f3bd220fa443f38c8c8c8c8c8c898b8c885e7107c96a5fe262709fe9e27de9ba75e293257e98a6be29141e97267e9926dee2a0a87e288a5ea2a8be0c4f93de9fa7be9d26fe99a5de2a00be895a4de9a261e9aa63e409da73e00b980274030104040404040403006e8005d00738a528fc55153ccf1906478989a86a78989be6ff8b898b883e7107ce20f9c4c519467c9e277d04f143d0140503c1384e3c18037306002e6005cc00b98200374002e802032ccbf0288a2f014c53f01807f00c02f, -- n = 328
    0x15f007d6057bd5e583c0157fcc04013c0501bcef4883e9133d23226322632322179c41f28aa3f898a82afaa8ab7a9ea978a7ca1fa92a6f8b0567a8ca5fa94a77b8ab2adf8ae2c7abaaef83156557aaeaafaa4a7fa96a378b402fa2869f7a98a47a9aa4f902a6a8f802e6009d0100410041010063a0017401ce2c4aff16c5af513fd220fa46c4f63dbc4c5c42f6883e4c531f2a8a9f415456f4056158f054150f0600dcc013b0017400eea0a0203a8eaf02037cdff02b4adf016459f01807f00c02f, -- n = 352
    0x2ee00faf0bb7aecbc7802bbf980802780a0379fe9107d226f9c644c5c644c646443f3883e5755ff131685bf5b16ef59d6af15595bf58565f178b8f57963f58966f715c573f1745ef5d575f062dcb6f5bd6df5a967f58d5ef18005f456d56f59160f59561f205ad69f005cc01ba0200820180820180d74002e803dc5e977e308c1ea287a441f4898d8a108478b883e7131d107ca328de5b16be82d8b9e80b82e1e0b42d1e0c023980273060103010ea041505f0203e4f9f0203b8eef02e4b9f017c5ff01807f00c02f, -- n = 376
    0x63c01f6418ef63990f0058ff301004f01406f43ce2e322c7a45c6458167d6058bd715dbc68317d6e5d3c56c5c3d735e3d665a7dc41f2d6b6f887e716258bf19065f6358df06310c3f0dcbdaf3e00b989b26bd63587d6959bd705b3d785cfd745bbc65017d775cbd765c7e0182018740303020e324c7f1a468f126899f19c67f143ce2e2632217914453c541507c4c6c4c5c5c55e57bcc330bd0105916bd003740502deb7f840103010402a0a878105018e45d17f02060603f4fdf0318c6f01807f00c02f, -- n = 400
    0xd3803ed434ded3351e00b4fe602009e0280de87a44c5c6453f388de719113ce20f98d63fc4c6619fd9c67bd9766bc58662fd91657c6a343d8e64fd9265bdc5a168fc691abda5697c18cf33bd9f677d9a65fd9363bc6c017d18b61bd94643d95647c819b667c0173008e806019cc09ba01808201071a86978da367a8a3e917131910bc91a47e2e21f96358fc5c4c5735cfcce337d0671a3d01a0683c198663c180573040102ccb378401ae49926f02060802042108f01ac6bf01807f00c02f -- n = 424
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take448 : Progression 496 → Progression 448 :=
  prepend (a := 448) (ws := [
    0x6fc01f701bef6f9c0f005bff301004f01406f47d2262e322a79c47f38c88be7107cd2b4fe26360dbeda36ded7b65e2cf347ed4b5be381b9ed3357ed535dee2dcb77e378e1edeb7be0c6d9b5edbb6bed935fed5b4de3900be8d1b3ded6351ed6b53e40d9b63e00b9805740300ee6051d00c041008b8e037bc731cbd452f48b898c887e4d535f1710fcbaaebe2e262c4311e6d1b3e8368dde80dc371e0d8361e0c03398200172f0bc78401ae4e138f02060802045d17f01c471f01807f00c02f, -- n = 448
    0x1d7007dd875bdd6763c0175fcc04013c0501bd2f4898b8c8abe7123ce3223f9c4c5bd6ffc4c721cfdcc73bdc772bc5b46e7dc1717c763a3dbe70fdc271bdc5d174fc751dbdd5757c18e739bdcf737dca71fdc36fbc78017d1b96d3dc4703dc5707c81cb727c0818077403010e6055d00c04100938ec3abc791e3d453f48b898c889e51d47f1710fcc3b0fe2e262ceb3be731cbe8398e9e80e83a1e0e4391e0c140339820027314c578401ae5294af02060802049926f01dc77f01807f00c02f -- n = 472
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend496 (h : Progression 496) : Progression 40 :=
  take40 (take328 (take448 h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take44 : Progression 332 → Progression 44 :=
  prepend (a := 44) (ws := [
    0xac01f0b02af0a82cf0042bf00803f01004f04011f07824f05819f0681ef107420f05016f04412f917106c1cf157130a029f040380ef00a427f08c22f0841ff07c1af0801df06410fa4602005414f02409f00c02f, -- n = 44
    0x10c01f11042f10844f00443f301004f3d109828f515d0340ef0e03af08c29f30e43bf0d839f0441ef0ac31f910fc41f240300df0f83ef01043ff60dc35f240605414f0a427f0f038f0d430f04005f0ec37f0c82ff0a026f40600841ff971b571b10d034f0701bf0f43df20b02cf008822f01807f00c02f, -- n = 68
    0x16c01f1705af1685cf0045bf301004f75191759131b1904011f12c4df0b038f1204bf05c2af11449f114454f5113c51f315c59f0204c14c53f0300dfb11284af515856f0824060824080200fc3df0781df0dc35f14046f0e837f0d834f0c42df0cc30f05805f80460b82cf1d1d13d51908c22f40a00ec3bf01807f00c02f, -- n = 92
    0x1cc01f1d072f1c874f00473f301004f01406f17ce262280a5e0d839e2d8bbe1086de2c0b7e2e0bde310cbe22a8b5e340d9ee2e2328cfe2368dfe0f841e388e3e041a869e360d5e2f0afe330c5e1000be348cde02f8b9f80318c3e0410040c02b8390dfc22087c1f0882278c8988a82a786819fa00dc3778306002e80602011c47f0200e038f01c08f01807f00c02f, -- n = 116
    0x45803e46115e45119e00917e602009e0280de279c5c4c6442f488e239f8983e1079004178f63f788d437f8ea3cf8462178e43bf8ec3d7b890a43f84411f91244f8308220790640f8fc3df8ee39784a02fa0de3578f03a78f23af900fe3ef84004e8020606011c23089e1304bea2279c5c41f0c43178801ffa04010fa010842780f83e78105002ec06015856f009024f01807f00c02f, -- n = 140
    0x51803e52145e51149e00947e602009e0280de379c5c6464646c48120fc644c4c2509bc9826bc9024fc8722fc48021bc8522bc29137c88233dc49d27fc280a7ca1287c184c12fc9b267c93243c8c223c8a217c89213c2a017c86203c8b21fc174011e46f85040404030300ce1444ff0ac2af51b113ce2e262e20f9c47e1fbc4b12bd02609fd028200808e23bc0273002e606019c67f014c53f01807f00c02f, -- n = 164
    0xbb007cbc2ebcba2f3c012efcc04013c0501bc6f3887e9113d624c937e32262615859e58165e54157e4f947e24c13de4e945e178b3e50149ee25a96fe1705fe5c973e0c2c0afe59963e55951e52141e5113be50939e1800be4f131e5193fe0ba00a7297c280474006e6019c2e0b5e18861e379c41f589890641f8b89344d78ae2b7a05816fa050401014c53780ce801f47df01c872f01807f00c02f, -- n = 188
    0x69803e6a1a5e691a9e009a7e602009e0280de3f9c43f488be9131712c4b3f1913130c432f320caf300c3f2dcbbf12c0b6f2d4baf0d465f2e0bcf71334cff0d035f344d1f0619063f32cc9f30cc0f2f0b8f2e8b5f2e4b4f0d805f2d8b0f2ecb7f05d005f97be0c041002ba0037300ee1a066f0dc36f1fce20f889227c4c494253c4c644ae2bbc6318bd0320cfd02820080be2fbc3008200374002e2308cf020481f01807f00c02f, -- n = 212
    0xeb007cec3abcea3b3c013afcc04013c0501bc9f3887e9107d2323217861e5d179e659a1e1e8e3e6419de263195e669a5e60187ee2632263993e22f8e539fc3b0f3ce93a7c08701bfc471aa69f8401030aa2a797a5df98660781946379a266787802f99c6479a065fc0404002e800dcc04b8741cbc3e0f7cc5414fc1f0f83e7887e7107d626323220f9c4b82e3c6f1bbd0300c7c574019e67f8604002e6020a020802789ef024c93f0201fc7ff01807f00c02f, -- n = 236
    0x103007d0440bd02413c0140fcc04013c0501bc9f3887e9133d22e2709c7e3226261e87de7c1f5e781e7e739d7e2701cde729d5e208fbe741d9ee27e9ffe20083e80a03e0c3e0f7e7d9f3e799e1e761d1e751cbe749c9e2100be731c1e759cfe0ba00ef3b7c18200c74006e6025c400fde21885e4f9c44f4896a5af8d8989b86e78f63d7a07c1ffa05040101dc7778301040500eea0202bcaff027c9ff01807f00c02f, -- n = 260
    0x11b007d1c46bd1a473c0146fcc04013c0501bcbf3887e911fd232321d879e751d9e7da01e24913e7c1fde27b1f5e7ea05e781e7ee20f8f53dfc45f22a8bf88e247a328cf8111043f88e41503f005cc350d3e769d7e799e1e07d1ede809f9e2400be7f1f1e801f7f0101003ba00373016e2308af12849f3131a468f3125094f113ce217a442f194657898b883e3a4e9f21c86f40f03df15d01407c9f3e140c00ba003719a66f81017e5ff816258f802e25c97f01807f00c02f, -- n = 284
    0x26600fa68997a649a780299f980802780a037b889e7113ce21fa44df4882217a00817a0e857a1a88fa248bfa268c789e4afa208b7a288cfc8d8a18877889e714b52ff1344ef4c531f0625093f11c8e235e14103a0e7e81a03e8ca29e2700be8b221e088a1be8ba25e8520ff006ba00373008e6011cc04c12de2809fea2a398e5e0f8a1287c5c44f3889e9107c6d9b7e20fa464509427c9324bd0104210fd004750503050601fc7f780ee378def02033ccff02fcbff08020290a4f01807f00c02f -- n = 308
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take332 : Progression 452 → Progression 332 :=
  prepend (a := 332) (ws := [
    0x52c01f5314af5294cf0054bf301004f01406f37ce20fa46448f48c8c8c898b8c885e49126f1714c132f12c4cf4f13ef14a12cf4e53cf4992ff4d93af144a1f4cd38f317151146f13c50f52549f062809ff2060a005cc3c8f1e95a53e09d26de96a55e9f26be95251e2800be93a49f400ba0180820202020087404002e6035c52145e290a3e679c42f3883eb13a8eaf1317107ce20f9c4c51a46bc649f27bc04c137d018141507c01726298f806e60c005cc00ba0037501ce73f802e364d9f033ccff028ca3f01807f00c02f, -- n = 332
    0xb1803eb22c5eb12c9e00ac7e602009e0280de77a441f4899e719107d22632322179c41f292a5f898aa2b7ab0ad7aa6ab78a84a3fa9aa8f8b2577a94a7fa9ca97b8abaaff8b02cfac2b0f8315a567ab6acfaaca9fa9ea578b602fa28ea17aa0a67aa2a6f902aeaaf802e6009d010041000ba0180c74002e8039c59963e2e0b7ea27fa441f48989ea7af8b898c883ed107c9aa6be56157e82b0afe80ae2b9e0aa2a9e0c01b9802724e93f810304010e3e0f8f0203b0ecf020384e1f02bcaff01685af01807f00c02f, -- n = 356
    0xbd803ebe2f5ebd2f9e00af7e602009e0280de7f9c41f48a9e9131919113d22b0ac7e262d8b9eb82e5eb5adde2ad2bfeb2ad3e2f975eb12cfeb32d5ee2baaefe2f0bfebcaf3e0c5c971eb9ae3eb72d7eb3ac5e3080be8afab5eb42c9eb4acbe40b7adbe10023a02008201474002e603dc5f97be310c3ea27f9c42f4885e42509f1314cd33f131d107ca6299e5c16fe82e0bbe80ba2e9e0b62d9e041401b98027401026c9b7814e4310cf0203e8faf03c0f0f02ecbbf018060f01807f00c02f, -- n = 380
    0x193007d9464bd92653c0164fcc04013c0501bd0f3883e9163d232322c8b5eb22cdebaaf5e3498feb92f1e2b82e9ebbaf9eb52dbee20f96f5c7c43f38b1ac7f8ca337b22c8f8318c62f86e5fd7df005cc4e939eb3acbeb6ad5eba2e1ebe2efebc2e5e3300bebdaedebd2ebf010100c3a00173020e328c8f1a869f12709bf1a068f143ce217a441f2288a78d898a9aa6f883e7158962f314c4f4041685bf400dd0140b9ae7e1000b980272a0a878501ae45d17f02042108f03f8fef01807f00c02f, -- n = 404
    0x1ab007dac6abdaa6b3c016afcc04013c0501bd1f4885e9147ce21fa45c646444f38b12c5f8c89898ce347b40d17b30cdfb1ec9f8b10c77b1ac978d668fb20ca7b8b4ad3f8d435fb52d4f831a067fb46d0fb36cc7b28c87b24c6fb22c678d802fb1cc47b26c7f82e8065d95f06011d0100c1001b981174004e8045c6b1a9e368d9ea297a442f4883e49d27f17107d6262e2e20f9755d7ccf33bd0681a7d028200819665bc1805730103010402c2b0f84018e4a92af02046d1bf0204350df0348d2f01807f00c02f -- n = 428
  ]) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem take452 : Progression 500 → Progression 452 :=
  prepend (a := 452) (ws := [
    0x1c3007dc470bdc2713c0170fcc04013c0501bd2f4883e719157ce2e2e2e2e2e3222f9c5a168fc644c4c6d1bbdb86ebdb06cfda76afc5a069bda56abc71377da86b3dc5bd6ffc701c7dc1707c18dc36fdbb6e7db36c3dac6a3daa697da9693c72017da6683dab69fc174035ed6f8300ae8060606060606055d00c00ba01271c26ff8e6397a8a7e91317131910bc9ca73e20f9c5c5c5c5c5c4c58a62bcdb36bd06e1bfd02820081ae6bbc180673030303030302e2b8f81ae4f13cf0206049926f02046d1bf01807f00c02f, -- n = 452
    0x1db007ddc76bdda773c0176fcc04013c0501be451f4887e9153ce227a4645c6446f38b72ddf8c89898e63a7ba0e97b90e5fb7ee1f8b70df7b7ae178ee74fb80e27b8baaebf8ec3bfbb2ecf831d073fba6e8fb96e47b88e07b84defb82de78f002fb7cdc7b86dff82e8071dc5f06019d00c1010023981474006e8045d00761d5e3c8f1ea29fa443f4883e51545f17117ce262e262cfb3fe739cde83a0ebe81410040e338de0c03b9818017320c878401ee52148f0204e539f0204a128f03b8eef01807f00c02f -- n = 476
  ]) (by decide) (by decide) (by decide +kernel)

theorem descend500 (h : Progression 500) : Progression 44 :=
  take44 (take332 (take452 h))

end OeisA288249

/- inlined OeisA288249.Cover -/
namespace OeisA288249

set_option maxHeartbeats 800000 in
/-- Each arithmetic progression is extended down to its first admissible
order. Splitting off the remainder of n-23 selects one of them. -/
theorem cover
    (h504 : Progression 504) (h625 : Progression 625) (h386 : Progression 386)
    (h555 : Progression 555) (h604 : Progression 604) (h629 : Progression 629)
    (h390 : Progression 390) (h655 : Progression 655) (h608 : Progression 608)
    (h633 : Progression 633) (h394 : Progression 394) (h563 : Progression 563)
    (h492 : Progression 492) (h637 : Progression 637) (h470 : Progression 470)
    (h591 : Progression 591) (h496 : Progression 496) (h641 : Progression 641)
    (h330 : Progression 330) (h571 : Progression 571) (h500 : Progression 500)
    (h741 : Progression 741) (h286 : Progression 286) (h575 : Progression 575)
    (n : ℕ) (hn : 22 < n) : Attains n := by
  have base (m : ℕ) (lo : 23 ≤ m) (hi : m < 47) : Progression m := by
    interval_cases m
    · exact descend575 h575
    · exact descend504 h504
    · exact descend625 h625
    · exact descend386 h386
    · exact descend555 h555
    · exact descend604 h604
    · exact descend629 h629
    · exact descend390 h390
    · exact descend655 h655
    · exact descend608 h608
    · exact descend633 h633
    · exact descend394 h394
    · exact descend563 h563
    · exact descend492 h492
    · exact descend637 h637
    · exact descend470 h470
    · exact descend591 h591
    · exact descend496 h496
    · exact descend641 h641
    · exact descend330 h330
    · exact descend571 h571
    · exact descend500 h500
    · exact descend741 h741
    · exact descend286 h286
  have h := base (23+(n-23)%24) (by omega) (by omega) ((n-23)/24)
  rwa [show 23+(n-23)%24+24*((n-23)/24) = n by omega] at h

end OeisA288249

/- inlined OeisA288249.Windows -/
namespace OeisA288249.Family

/-- Exactly the comparisons starting in the next t layers. -/
def window : ℕ → List Layer → Bool
  | 0, _ => true
  | _+1, [] => true
  | t+1, l::ls => ls.all (l.compare ·) && window t ls

lemma cut (t : ℕ) {ls : List Layer} (h : window t ls = true) (r : pairs (ls.drop t) = true) :
    pairs ls = true := by
  induction t generalizing ls with
  | zero => exact r
  | succ t ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      rw [window, Bool.and_eq_true] at h
      rw [pairs, Bool.and_eq_true]
      exact ⟨h.1,ih h.2 r⟩

end OeisA288249.Family

/- inlined OeisA288249.Rays -/
/-!
The 24 cyclic lists from solver/families.dat. Every comparison is checked
in the kernel. Splitting into groups of eight starting layers limits memory.
-/
namespace OeisA288249.Family

def family504 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨311,311,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨328,328,15,15⟩ 1 2 0,
  .one ⟨11,10,0,0⟩,
  .one ⟨361,361,18,18⟩,
  .run ⟨12,11,0,0⟩ ⟨367,367,18,18⟩ 1 9 0,
  .run ⟨21,20,0,0⟩ ⟨400,400,18,18⟩ 1 12 1,
  .one ⟨33,32,1,1⟩,
  .one ⟨438,438,21,21⟩,
  .run ⟨34,33,1,1⟩ ⟨442,442,21,21⟩ 1 9 1,
  .one ⟨43,42,2,2⟩,
  .one ⟨470,470,24,24⟩,
  .run ⟨44,43,2,2⟩ ⟨482,482,24,24⟩ 1 2 0,
  .one ⟨46,45,2,2⟩,
  .one ⟨490,490,24,24⟩,
  .one ⟨47,46,2,2⟩,
  .one ⟨496,496,24,24⟩,
  .one ⟨48,47,2,2⟩,
  .one ⟨498,498,24,24⟩,
  .one ⟨124,123,6,6⟩,
  .one ⟨500,500,24,24⟩,
  .run ⟨244,245,12,12⟩ ⟨443,443,21,21⟩ (-1) 2 0,
  .one ⟨242,243,12,12⟩,
  .one ⟨436,436,21,21⟩,
  .run ⟨241,242,12,12⟩ ⟨397,397,18,18⟩ (-1) 2 0,
  .one ⟨239,240,12,12⟩,
  .one ⟨364,364,18,18⟩,
  .run ⟨238,239,12,12⟩ ⟨358,358,18,18⟩ (-1) 9 1,
  .run ⟨229,230,11,11⟩ ⟨329,329,15,15⟩ (-1) 5 0,
  .run ⟨224,225,11,11⟩ ⟨312,312,15,15⟩ (-1) 21 1,
  .one ⟨203,204,10,10⟩,
  .one ⟨249,249,12,12⟩,
  .run ⟨127,128,6,6⟩ ⟨248,250,12,12⟩ 1 21 1,
  .run ⟨148,149,7,7⟩ ⟨313,315,15,15⟩ 1 5 0,
  .run ⟨153,154,7,7⟩ ⟨330,332,15,15⟩ 1 23 1,
  .run ⟨176,177,8,8⟩ ⟨399,401,18,18⟩ 1 13 1,
  .one ⟨189,190,9,9⟩,
  .one ⟨439,441,21,21⟩,
  .run ⟨190,191,9,9⟩ ⟨444,446,21,21⟩ 1 8 1,
  .one ⟨198,199,10,10⟩,
  .one ⟨469,471,24,24⟩,
  .one ⟨199,200,10,10⟩,
  .one ⟨481,483,24,24⟩,
  .run ⟨200,201,10,10⟩ ⟨486,488,24,24⟩ 1 2 0,
  .one ⟨202,203,10,10⟩,
  .one ⟨492,494,24,24⟩,
  .one ⟨475,479,24,24⟩,
  .one ⟨468,474,24,24⟩,
  .one ⟨5,127,0,6⟩,
  .one ⟨472,477,24,24⟩,
  .one ⟨473,478,24,24⟩,
  .one ⟨476,480,24,24⟩,
  .one ⟨484,487,24,24⟩,
  .one ⟨493,495,24,24⟩,
  .one ⟨245,246,12,12⟩,
  .one ⟨497,499,24,24⟩,
  .one ⟨246,247,12,12⟩,
  .one ⟨501,501,24,24⟩,
  .one ⟨126,125,6,6⟩,
  .one ⟨499,497,24,24⟩,
  .one ⟨125,124,6,6⟩,
  .one ⟨495,493,24,24⟩,
  .one ⟨480,476,24,24⟩,
  .one ⟨247,126,12,6⟩,
  .one ⟨478,473,24,24⟩,
  .one ⟨474,468,24,24⟩,
  .one ⟨477,472,24,24⟩,
  .one ⟨479,475,24,24⟩,
  .one ⟨487,484,24,24⟩,
  .one ⟨494,492,24,24⟩,
  .run ⟨123,122,6,6⟩ ⟨491,489,24,24⟩ (-1) 2 0,
  .one ⟨121,120,6,6⟩,
  .one ⟨483,481,24,24⟩,
  .one ⟨120,119,6,6⟩,
  .one ⟨471,469,24,24⟩,
  .run ⟨119,118,6,6⟩ ⟨467,465,24,24⟩ (-1) 8 1,
  .one ⟨111,110,5,5⟩,
  .one ⟨441,439,21,21⟩,
  .run ⟨110,109,5,5⟩ ⟨437,435,21,21⟩ (-1) 26 1,
  .run ⟨84,83,4,4⟩ ⟨359,357,18,18⟩ (-1) 10 1,
  .run ⟨74,73,3,3⟩ ⟨327,325,15,15⟩ (-1) 5 0,
  .run ⟨69,68,3,3⟩ ⟨310,308,15,15⟩ (-1) 20 1,
  .one ⟨49,48,2,2⟩,
  .one ⟨250,248,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨503,1,24,0⟩,
  .one ⟨504,502,24,24⟩,
  .one ⟨502,504,24,24⟩,
  .one ⟨1,503,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs504 : pairs (link ⟨2,3,0,0⟩ family504) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family625 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨396,396,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨406,406,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨410,410,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨446,446,18,18⟩ 1 14 0,
  .run ⟨25,24,0,0⟩ ⟨491,491,18,18⟩ 1 14 1,
  .one ⟨39,38,1,1⟩,
  .one ⟨535,535,21,21⟩,
  .run ⟨40,39,1,1⟩ ⟨539,539,21,21⟩ 1 3 0,
  .run ⟨43,42,1,1⟩ ⟨549,549,21,21⟩ 1 17 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨604,604,24,24⟩,
  .one ⟨61,60,2,2⟩,
  .one ⟨608,608,24,24⟩,
  .one ⟨62,61,2,2⟩,
  .one ⟨617,617,24,24⟩,
  .one ⟨63,62,2,2⟩,
  .one ⟨619,619,24,24⟩,
  .one ⟨157,156,6,6⟩,
  .one ⟨621,621,24,24⟩,
  .run ⟨305,306,12,12⟩ ⟨550,550,21,21⟩ (-1) 3 0,
  .run ⟨302,303,12,12⟩ ⟨540,540,21,21⟩ (-1) 2 0,
  .one ⟨300,301,12,12⟩,
  .one ⟨533,533,21,21⟩,
  .one ⟨299,300,12,12⟩,
  .one ⟨488,488,18,18⟩,
  .run ⟨298,299,12,12⟩ ⟨443,443,18,18⟩ (-1) 10 1,
  .run ⟨288,289,11,11⟩ ⟨411,411,15,15⟩ (-1) 2 0,
  .run ⟨286,287,11,11⟩ ⟨404,404,15,15⟩ (-1) 3 0,
  .run ⟨283,284,11,11⟩ ⟨394,394,15,15⟩ (-1) 28 1,
  .one ⟨255,256,10,10⟩,
  .one ⟨310,310,12,12⟩,
  .run ⟨160,161,6,6⟩ ⟨309,311,12,12⟩ 1 29 1,
  .run ⟨189,190,7,7⟩ ⟨397,399,15,15⟩ 1 3 0,
  .one ⟨192,193,7,7⟩,
  .one ⟨407,409,15,15⟩,
  .run ⟨193,194,7,7⟩ ⟨412,414,15,15⟩ 1 26 1,
  .run ⟨219,220,8,8⟩ ⟨490,492,18,18⟩ 1 15 1,
  .one ⟨234,235,9,9⟩,
  .one ⟨536,538,21,21⟩,
  .one ⟨235,236,9,9⟩,
  .one ⟨541,543,21,21⟩,
  .one ⟨236,237,9,9⟩,
  .one ⟨546,548,21,21⟩,
  .run ⟨237,238,9,9⟩ ⟨551,553,21,21⟩ 1 16 1,
  .one ⟨253,254,10,10⟩,
  .one ⟨605,607,24,24⟩,
  .one ⟨254,255,10,10⟩,
  .one ⟨612,614,24,24⟩,
  .one ⟨600,603,24,24⟩,
  .one ⟨613,615,24,24⟩,
  .one ⟨610,613,24,24⟩,
  .one ⟨5,159,0,6⟩,
  .one ⟨606,610,24,24⟩,
  .one ⟨595,602,24,24⟩,
  .one ⟨614,616,24,24⟩,
  .one ⟨306,307,12,12⟩,
  .one ⟨618,620,24,24⟩,
  .one ⟨307,308,12,12⟩,
  .one ⟨622,622,24,24⟩,
  .one ⟨159,158,6,6⟩,
  .one ⟨620,618,24,24⟩,
  .one ⟨158,157,6,6⟩,
  .one ⟨611,609,24,24⟩,
  .one ⟨156,155,6,6⟩,
  .one ⟨607,605,24,24⟩,
  .one ⟨155,154,6,6⟩,
  .one ⟨603,601,24,24⟩,
  .one ⟨616,612,24,24⟩,
  .one ⟨598,593,24,24⟩,
  .one ⟨615,611,24,24⟩,
  .one ⟨609,606,24,24⟩,
  .one ⟨602,600,24,24⟩,
  .one ⟨599,596,24,24⟩,
  .one ⟨308,160,12,6⟩,
  .one ⟨601,599,24,24⟩,
  .run ⟨154,153,6,6⟩ ⟨592,590,24,24⟩ (-1) 14 1,
  .one ⟨140,139,5,5⟩,
  .one ⟨548,546,21,21⟩,
  .one ⟨139,138,5,5⟩,
  .one ⟨543,541,21,21⟩,
  .one ⟨138,137,5,5⟩,
  .one ⟨538,536,21,21⟩,
  .run ⟨137,136,5,5⟩ ⟨534,532,21,21⟩ (-1) 30 1,
  .run ⟨107,106,4,4⟩ ⟨444,442,18,18⟩ (-1) 11 1,
  .one ⟨96,95,3,3⟩,
  .one ⟨409,407,15,15⟩,
  .run ⟨95,94,3,3⟩ ⟨405,403,15,15⟩ (-1) 3 0,
  .run ⟨92,91,3,3⟩ ⟨395,393,15,15⟩ (-1) 28 1,
  .one ⟨64,63,2,2⟩,
  .one ⟨311,309,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨624,1,24,0⟩,
  .one ⟨625,623,24,24⟩,
  .one ⟨623,625,24,24⟩,
  .one ⟨1,624,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs625 : pairs (link ⟨2,3,0,0⟩ family625) = true := by
  iterate 12
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family386 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨242,242,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨253,253,15,15⟩ 1 2 0,
  .one ⟨11,10,0,0⟩,
  .one ⟨274,274,18,18⟩,
  .run ⟨12,11,0,0⟩ ⟨283,283,18,18⟩ 1 7 0,
  .run ⟨19,18,0,0⟩ ⟨307,307,18,18⟩ 1 7 1,
  .run ⟨26,25,1,1⟩ ⟨329,329,21,21⟩ 1 2 0,
  .run ⟨28,27,1,1⟩ ⟨336,336,21,21⟩ 1 8 1,
  .one ⟨36,35,2,2⟩,
  .one ⟨362,362,24,24⟩,
  .one ⟨37,36,2,2⟩,
  .one ⟨366,366,24,24⟩,
  .one ⟨38,37,2,2⟩,
  .one ⟨370,370,24,24⟩,
  .one ⟨39,38,2,2⟩,
  .one ⟨378,378,24,24⟩,
  .one ⟨40,39,2,2⟩,
  .one ⟨380,380,24,24⟩,
  .one ⟨96,95,6,6⟩,
  .one ⟨382,382,24,24⟩,
  .run ⟨187,188,12,12⟩ ⟨337,337,21,21⟩ (-1) 3 0,
  .one ⟨184,185,12,12⟩,
  .one ⟨327,327,21,21⟩,
  .one ⟨183,184,12,12⟩,
  .one ⟨304,304,18,18⟩,
  .run ⟨182,183,12,12⟩ ⟨280,280,18,18⟩ (-1) 2 0,
  .run ⟨180,181,12,12⟩ ⟨271,271,18,18⟩ (-1) 5 1,
  .run ⟨175,176,11,11⟩ ⟨254,254,15,15⟩ (-1) 3 0,
  .run ⟨172,173,11,11⟩ ⟨243,243,15,15⟩ (-1) 17 1,
  .one ⟨155,156,10,10⟩,
  .one ⟨192,192,12,12⟩,
  .run ⟨99,100,6,6⟩ ⟨191,193,12,12⟩ 1 17 1,
  .run ⟨116,117,7,7⟩ ⟨244,246,15,15⟩ 1 3 0,
  .run ⟨119,120,7,7⟩ ⟨255,257,15,15⟩ 1 17 1,
  .run ⟨136,137,8,8⟩ ⟨306,308,18,18⟩ 1 7 1,
  .one ⟨143,144,9,9⟩,
  .one ⟨328,330,21,21⟩,
  .one ⟨144,145,9,9⟩,
  .one ⟨333,335,21,21⟩,
  .run ⟨145,146,9,9⟩ ⟨338,340,21,21⟩ 1 8 1,
  .one ⟨153,154,10,10⟩,
  .one ⟨371,373,24,24⟩,
  .one ⟨154,155,10,10⟩,
  .one ⟨374,376,24,24⟩,
  .one ⟨369,372,24,24⟩,
  .one ⟨363,367,24,24⟩,
  .one ⟨360,365,24,24⟩,
  .one ⟨5,99,0,6⟩,
  .one ⟨364,368,24,24⟩,
  .one ⟨375,377,24,24⟩,
  .one ⟨188,189,12,12⟩,
  .one ⟨379,381,24,24⟩,
  .one ⟨189,190,12,12⟩,
  .one ⟨383,383,24,24⟩,
  .one ⟨98,97,6,6⟩,
  .one ⟨381,379,24,24⟩,
  .one ⟨97,96,6,6⟩,
  .one ⟨377,375,24,24⟩,
  .one ⟨368,364,24,24⟩,
  .one ⟨365,360,24,24⟩,
  .one ⟨190,98,12,6⟩,
  .one ⟨367,363,24,24⟩,
  .one ⟨372,369,24,24⟩,
  .one ⟨376,374,24,24⟩,
  .one ⟨95,94,6,6⟩,
  .one ⟨373,371,24,24⟩,
  .run ⟨94,93,6,6⟩ ⟨361,359,24,24⟩ (-1) 8 1,
  .one ⟨86,85,5,5⟩,
  .one ⟨335,333,21,21⟩,
  .one ⟨85,84,5,5⟩,
  .one ⟨330,328,21,21⟩,
  .run ⟨84,83,5,5⟩ ⟨326,324,21,21⟩ (-1) 18 1,
  .run ⟨66,65,4,4⟩ ⟨272,270,18,18⟩ (-1) 6 1,
  .run ⟨60,59,3,3⟩ ⟨252,250,15,15⟩ (-1) 3 0,
  .run ⟨57,56,3,3⟩ ⟨241,239,15,15⟩ (-1) 16 1,
  .one ⟨41,40,2,2⟩,
  .one ⟨193,191,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨385,1,24,0⟩,
  .one ⟨386,384,24,24⟩,
  .one ⟨384,386,24,24⟩,
  .one ⟨1,385,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs386 : pairs (link ⟨2,3,0,0⟩ family386) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family555 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨346,346,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨356,356,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨360,360,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨387,387,18,18⟩ 1 11 0,
  .one ⟨22,21,0,0⟩,
  .one ⟨429,429,18,18⟩,
  .run ⟨23,22,0,0⟩ ⟨438,438,18,18⟩ 1 10 1,
  .run ⟨33,32,1,1⟩ ⟨469,469,21,21⟩ 1 6 0,
  .run ⟨39,38,1,1⟩ ⟨489,489,21,21⟩ 1 14 1,
  .one ⟨53,52,2,2⟩,
  .one ⟨535,535,24,24⟩,
  .one ⟨136,135,6,6⟩,
  .one ⟨538,538,24,24⟩,
  .one ⟨137,136,6,6⟩,
  .one ⟨542,542,24,24⟩,
  .one ⟨138,137,6,6⟩,
  .one ⟨551,551,24,24⟩,
  .run ⟨270,271,12,12⟩ ⟨490,490,21,21⟩ (-1) 2 0,
  .one ⟨268,269,12,12⟩,
  .one ⟨467,467,21,21⟩,
  .run ⟨267,268,12,12⟩ ⟨435,435,18,18⟩ (-1) 2 0,
  .run ⟨265,266,12,12⟩ ⟨426,426,18,18⟩ (-1) 3 0,
  .run ⟨262,263,12,12⟩ ⟨384,384,18,18⟩ (-1) 7 1,
  .run ⟨255,256,11,11⟩ ⟨361,361,15,15⟩ (-1) 2 0,
  .run ⟨253,254,11,11⟩ ⟨354,354,15,15⟩ (-1) 3 0,
  .run ⟨250,251,11,11⟩ ⟨344,344,15,15⟩ (-1) 23 1,
  .one ⟨227,228,10,10⟩,
  .one ⟨275,275,12,12⟩,
  .run ⟨143,144,6,6⟩ ⟨274,276,12,12⟩ 1 24 1,
  .run ⟨167,168,7,7⟩ ⟨347,349,15,15⟩ 1 3 0,
  .one ⟨170,171,7,7⟩,
  .one ⟨357,359,15,15⟩,
  .run ⟨171,172,7,7⟩ ⟨362,364,15,15⟩ 1 25 1,
  .run ⟨196,197,8,8⟩ ⟨437,439,18,18⟩ 1 10 1,
  .run ⟨206,207,9,9⟩ ⟨468,470,21,21⟩ 1 7 0,
  .run ⟨213,214,9,9⟩ ⟨491,493,21,21⟩ 1 13 1,
  .one ⟨226,227,10,10⟩,
  .one ⟨531,533,24,24⟩,
  .one ⟨271,272,12,12⟩,
  .one ⟨546,548,24,24⟩,
  .one ⟨536,541,24,24⟩,
  .one ⟨5,143,0,6⟩,
  .one ⟨540,544,24,24⟩,
  .one ⟨529,537,24,24⟩,
  .one ⟨543,546,24,24⟩,
  .one ⟨547,549,24,24⟩,
  .one ⟨548,550,24,24⟩,
  .one ⟨272,273,12,12⟩,
  .one ⟨552,552,24,24⟩,
  .one ⟨142,141,6,6⟩,
  .one ⟨549,547,24,24⟩,
  .one ⟨141,140,6,6⟩,
  .one ⟨545,543,24,24⟩,
  .one ⟨140,139,6,6⟩,
  .one ⟨541,539,24,24⟩,
  .one ⟨139,138,6,6⟩,
  .one ⟨534,532,24,24⟩,
  .one ⟨550,545,24,24⟩,
  .one ⟨537,534,24,24⟩,
  .one ⟨544,540,24,24⟩,
  .one ⟨539,536,24,24⟩,
  .one ⟨533,531,24,24⟩,
  .one ⟨530,527,24,24⟩,
  .one ⟨273,142,12,6⟩,
  .one ⟨532,530,24,24⟩,
  .run ⟨135,134,6,6⟩ ⟨526,524,24,24⟩ (-1) 12 1,
  .run ⟨123,122,5,5⟩ ⟨488,486,21,21⟩ (-1) 7 0,
  .run ⟨116,115,5,5⟩ ⟨466,464,21,21⟩ (-1) 27 1,
  .run ⟨89,88,4,4⟩ ⟨385,383,18,18⟩ (-1) 8 1,
  .one ⟨81,80,3,3⟩,
  .one ⟨359,357,15,15⟩,
  .run ⟨80,79,3,3⟩ ⟨355,353,15,15⟩ (-1) 3 0,
  .run ⟨77,76,3,3⟩ ⟨345,343,15,15⟩ (-1) 23 1,
  .one ⟨54,53,2,2⟩,
  .one ⟨276,274,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨554,1,24,0⟩,
  .one ⟨555,553,24,24⟩,
  .one ⟨553,555,24,24⟩,
  .one ⟨1,554,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs555 : pairs (link ⟨2,3,0,0⟩ family555) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family604 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨376,376,15,15⟩,
  .run ⟨8,7,0,0⟩ ⟨392,392,15,15⟩ 1 2 0,
  .run ⟨10,9,0,0⟩ ⟨434,434,18,18⟩ 1 12 0,
  .run ⟨22,21,0,0⟩ ⟨476,476,18,18⟩ 1 15 1,
  .run ⟨37,36,1,1⟩ ⟨522,522,21,21⟩ 1 2 0,
  .run ⟨39,38,1,1⟩ ⟨529,529,21,21⟩ 1 2 0,
  .run ⟨41,40,1,1⟩ ⟨536,536,21,21⟩ 1 11 1,
  .one ⟨52,51,2,2⟩,
  .one ⟨570,570,24,24⟩,
  .run ⟨53,52,2,2⟩ ⟨582,582,24,24⟩ 1 2 0,
  .one ⟨55,54,2,2⟩,
  .one ⟨590,590,24,24⟩,
  .one ⟨56,55,2,2⟩,
  .one ⟨596,596,24,24⟩,
  .one ⟨57,56,2,2⟩,
  .one ⟨598,598,24,24⟩,
  .one ⟨149,148,6,6⟩,
  .one ⟨600,600,24,24⟩,
  .one ⟨294,295,12,12⟩,
  .one ⟨534,534,21,21⟩,
  .run ⟨293,294,12,12⟩ ⟨530,530,21,21⟩ (-1) 3 0,
  .one ⟨290,291,12,12⟩,
  .one ⟨520,520,21,21⟩,
  .run ⟨289,290,12,12⟩ ⟨473,473,18,18⟩ (-1) 2 0,
  .run ⟨287,288,12,12⟩ ⟨431,431,18,18⟩ (-1) 12 1,
  .run ⟨275,276,11,11⟩ ⟨393,393,15,15⟩ (-1) 6 0,
  .run ⟨269,270,11,11⟩ ⟨374,374,15,15⟩ (-1) 25 1,
  .one ⟨244,245,10,10⟩,
  .one ⟨299,299,12,12⟩,
  .run ⟨152,153,6,6⟩ ⟨298,300,12,12⟩ 1 26 1,
  .run ⟨178,179,7,7⟩ ⟨377,379,15,15⟩ 1 5 0,
  .run ⟨183,184,7,7⟩ ⟨394,396,15,15⟩ 1 27 1,
  .run ⟨210,211,8,8⟩ ⟨475,477,18,18⟩ 1 15 1,
  .one ⟨225,226,9,9⟩,
  .one ⟨521,523,21,21⟩,
  .one ⟨226,227,9,9⟩,
  .one ⟨526,528,21,21⟩,
  .one ⟨227,228,9,9⟩,
  .one ⟨531,533,21,21⟩,
  .run ⟨228,229,9,9⟩ ⟨535,537,21,21⟩ 1 11 1,
  .one ⟨239,240,10,10⟩,
  .one ⟨569,571,24,24⟩,
  .one ⟨240,241,10,10⟩,
  .one ⟨581,583,24,24⟩,
  .run ⟨241,242,10,10⟩ ⟨586,588,24,24⟩ 1 2 0,
  .one ⟨243,244,10,10⟩,
  .one ⟨592,594,24,24⟩,
  .one ⟨575,579,24,24⟩,
  .one ⟨568,574,24,24⟩,
  .one ⟨5,152,0,6⟩,
  .one ⟨572,577,24,24⟩,
  .one ⟨573,578,24,24⟩,
  .one ⟨576,580,24,24⟩,
  .one ⟨584,587,24,24⟩,
  .one ⟨593,595,24,24⟩,
  .one ⟨295,296,12,12⟩,
  .one ⟨597,599,24,24⟩,
  .one ⟨296,297,12,12⟩,
  .one ⟨601,601,24,24⟩,
  .one ⟨151,150,6,6⟩,
  .one ⟨599,597,24,24⟩,
  .one ⟨150,149,6,6⟩,
  .one ⟨595,593,24,24⟩,
  .one ⟨580,576,24,24⟩,
  .one ⟨297,151,12,6⟩,
  .one ⟨578,573,24,24⟩,
  .one ⟨574,568,24,24⟩,
  .one ⟨577,572,24,24⟩,
  .one ⟨579,575,24,24⟩,
  .one ⟨587,584,24,24⟩,
  .one ⟨594,592,24,24⟩,
  .run ⟨148,147,6,6⟩ ⟨591,589,24,24⟩ (-1) 2 0,
  .one ⟨146,145,6,6⟩,
  .one ⟨583,581,24,24⟩,
  .one ⟨145,144,6,6⟩,
  .one ⟨571,569,24,24⟩,
  .run ⟨144,143,6,6⟩ ⟨567,565,24,24⟩ (-1) 11 1,
  .one ⟨133,132,5,5⟩,
  .one ⟨533,531,21,21⟩,
  .one ⟨132,131,5,5⟩,
  .one ⟨528,526,21,21⟩,
  .one ⟨131,130,5,5⟩,
  .one ⟨523,521,21,21⟩,
  .run ⟨130,129,5,5⟩ ⟨519,517,21,21⟩ (-1) 29 1,
  .run ⟨101,100,4,4⟩ ⟨432,430,18,18⟩ (-1) 13 1,
  .run ⟨88,87,3,3⟩ ⟨391,389,15,15⟩ (-1) 5 0,
  .run ⟨83,82,3,3⟩ ⟨375,373,15,15⟩ (-1) 25 1,
  .one ⟨58,57,2,2⟩,
  .one ⟨300,298,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨603,1,24,0⟩,
  .one ⟨604,602,24,24⟩,
  .one ⟨602,604,24,24⟩,
  .one ⟨1,603,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs604 : pairs (link ⟨2,3,0,0⟩ family604) = true := by
  iterate 12
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family629 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨398,398,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨408,408,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨412,412,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨451,451,18,18⟩ 1 13 0,
  .run ⟨24,23,0,0⟩ ⟨493,493,18,18⟩ 1 16 1,
  .run ⟨40,39,1,1⟩ ⟨543,543,21,21⟩ 1 3 0,
  .run ⟨43,42,1,1⟩ ⟨553,553,21,21⟩ 1 17 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨608,608,24,24⟩,
  .one ⟨61,60,2,2⟩,
  .one ⟨612,612,24,24⟩,
  .one ⟨62,61,2,2⟩,
  .one ⟨621,621,24,24⟩,
  .one ⟨63,62,2,2⟩,
  .one ⟨623,623,24,24⟩,
  .one ⟨158,157,6,6⟩,
  .one ⟨625,625,24,24⟩,
  .run ⟨307,308,12,12⟩ ⟨554,554,21,21⟩ (-1) 3 0,
  .run ⟨304,305,12,12⟩ ⟨544,544,21,21⟩ (-1) 2 0,
  .one ⟨302,303,12,12⟩,
  .one ⟨490,490,18,18⟩,
  .run ⟨301,302,12,12⟩ ⟨448,448,18,18⟩ (-1) 11 1,
  .run ⟨290,291,11,11⟩ ⟨413,413,15,15⟩ (-1) 2 0,
  .run ⟨288,289,11,11⟩ ⟨406,406,15,15⟩ (-1) 3 0,
  .run ⟨285,286,11,11⟩ ⟨396,396,15,15⟩ (-1) 28 1,
  .one ⟨257,258,10,10⟩,
  .one ⟨312,312,12,12⟩,
  .run ⟨161,162,6,6⟩ ⟨311,313,12,12⟩ 1 29 1,
  .run ⟨190,191,7,7⟩ ⟨399,401,15,15⟩ 1 3 0,
  .one ⟨193,194,7,7⟩,
  .one ⟨409,411,15,15⟩,
  .run ⟨194,195,7,7⟩ ⟨414,416,15,15⟩ 1 26 1,
  .run ⟨220,221,8,8⟩ ⟨492,494,18,18⟩ 1 17 1,
  .one ⟨237,238,9,9⟩,
  .one ⟨545,547,21,21⟩,
  .one ⟨238,239,9,9⟩,
  .one ⟨550,552,21,21⟩,
  .run ⟨239,240,9,9⟩ ⟨555,557,21,21⟩ 1 16 1,
  .one ⟨255,256,10,10⟩,
  .one ⟨609,611,24,24⟩,
  .one ⟨256,257,10,10⟩,
  .one ⟨616,618,24,24⟩,
  .one ⟨604,607,24,24⟩,
  .one ⟨617,619,24,24⟩,
  .one ⟨614,617,24,24⟩,
  .one ⟨5,160,0,6⟩,
  .one ⟨610,614,24,24⟩,
  .one ⟨599,606,24,24⟩,
  .one ⟨618,620,24,24⟩,
  .one ⟨308,309,12,12⟩,
  .one ⟨622,624,24,24⟩,
  .one ⟨309,310,12,12⟩,
  .one ⟨626,626,24,24⟩,
  .one ⟨160,159,6,6⟩,
  .one ⟨624,622,24,24⟩,
  .one ⟨159,158,6,6⟩,
  .one ⟨615,613,24,24⟩,
  .one ⟨157,156,6,6⟩,
  .one ⟨611,609,24,24⟩,
  .one ⟨156,155,6,6⟩,
  .one ⟨607,605,24,24⟩,
  .one ⟨620,616,24,24⟩,
  .one ⟨602,597,24,24⟩,
  .one ⟨619,615,24,24⟩,
  .one ⟨613,610,24,24⟩,
  .one ⟨606,604,24,24⟩,
  .one ⟨603,600,24,24⟩,
  .one ⟨310,161,12,6⟩,
  .one ⟨605,603,24,24⟩,
  .run ⟨155,154,6,6⟩ ⟨596,594,24,24⟩ (-1) 14 1,
  .one ⟨141,140,5,5⟩,
  .one ⟨552,550,21,21⟩,
  .one ⟨140,139,5,5⟩,
  .one ⟨547,545,21,21⟩,
  .run ⟨139,138,5,5⟩ ⟨542,540,21,21⟩ (-1) 31 1,
  .run ⟨108,107,4,4⟩ ⟨449,447,18,18⟩ (-1) 12 1,
  .one ⟨96,95,3,3⟩,
  .one ⟨411,409,15,15⟩,
  .run ⟨95,94,3,3⟩ ⟨407,405,15,15⟩ (-1) 3 0,
  .run ⟨92,91,3,3⟩ ⟨397,395,15,15⟩ (-1) 28 1,
  .one ⟨64,63,2,2⟩,
  .one ⟨313,311,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨628,1,24,0⟩,
  .one ⟨629,627,24,24⟩,
  .one ⟨627,629,24,24⟩,
  .one ⟨1,628,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs629 : pairs (link ⟨2,3,0,0⟩ family629) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family390 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨244,244,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨255,255,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨273,273,18,18⟩ 1 11 0,
  .one ⟨22,21,0,0⟩,
  .one ⟨308,308,18,18⟩,
  .run ⟨23,22,0,0⟩ ⟨322,322,18,18⟩ 1 4 1,
  .one ⟨27,26,1,1⟩,
  .one ⟨336,336,21,21⟩,
  .run ⟨28,27,1,1⟩ ⟨340,340,21,21⟩ 1 8 1,
  .one ⟨36,35,2,2⟩,
  .one ⟨366,366,24,24⟩,
  .one ⟨37,36,2,2⟩,
  .one ⟨370,370,24,24⟩,
  .one ⟨38,37,2,2⟩,
  .one ⟨374,374,24,24⟩,
  .one ⟨39,38,2,2⟩,
  .one ⟨382,382,24,24⟩,
  .one ⟨40,39,2,2⟩,
  .one ⟨384,384,24,24⟩,
  .one ⟨97,96,6,6⟩,
  .one ⟨386,386,24,24⟩,
  .run ⟨189,190,12,12⟩ ⟨341,341,21,21⟩ (-1) 2 0,
  .one ⟨187,188,12,12⟩,
  .one ⟨334,334,21,21⟩,
  .run ⟨186,187,12,12⟩ ⟨319,319,18,18⟩ (-1) 4 0,
  .one ⟨182,183,12,12⟩,
  .one ⟨306,306,18,18⟩,
  .run ⟨181,182,12,12⟩ ⟨270,270,18,18⟩ (-1) 4 1,
  .run ⟨177,178,11,11⟩ ⟨256,256,15,15⟩ (-1) 3 0,
  .run ⟨174,175,11,11⟩ ⟨245,245,15,15⟩ (-1) 17 1,
  .one ⟨157,158,10,10⟩,
  .one ⟨194,194,12,12⟩,
  .run ⟨100,101,6,6⟩ ⟨193,195,12,12⟩ 1 17 1,
  .run ⟨117,118,7,7⟩ ⟨246,248,15,15⟩ 1 3 0,
  .run ⟨120,121,7,7⟩ ⟨257,259,15,15⟩ 1 17 1,
  .run ⟨137,138,8,8⟩ ⟨309,311,18,18⟩ 1 9 1,
  .one ⟨146,147,9,9⟩,
  .one ⟨337,339,21,21⟩,
  .run ⟨147,148,9,9⟩ ⟨342,344,21,21⟩ 1 8 1,
  .one ⟨155,156,10,10⟩,
  .one ⟨375,377,24,24⟩,
  .one ⟨156,157,10,10⟩,
  .one ⟨378,380,24,24⟩,
  .one ⟨373,376,24,24⟩,
  .one ⟨367,371,24,24⟩,
  .one ⟨364,369,24,24⟩,
  .one ⟨5,100,0,6⟩,
  .one ⟨368,372,24,24⟩,
  .one ⟨379,381,24,24⟩,
  .one ⟨190,191,12,12⟩,
  .one ⟨383,385,24,24⟩,
  .one ⟨191,192,12,12⟩,
  .one ⟨387,387,24,24⟩,
  .one ⟨99,98,6,6⟩,
  .one ⟨385,383,24,24⟩,
  .one ⟨98,97,6,6⟩,
  .one ⟨381,379,24,24⟩,
  .one ⟨372,368,24,24⟩,
  .one ⟨369,364,24,24⟩,
  .one ⟨192,99,12,6⟩,
  .one ⟨371,367,24,24⟩,
  .one ⟨376,373,24,24⟩,
  .one ⟨380,378,24,24⟩,
  .one ⟨96,95,6,6⟩,
  .one ⟨377,375,24,24⟩,
  .run ⟨95,94,6,6⟩ ⟨365,363,24,24⟩ (-1) 8 1,
  .one ⟨87,86,5,5⟩,
  .one ⟨339,337,21,21⟩,
  .run ⟨86,85,5,5⟩ ⟨335,333,21,21⟩ (-1) 9 1,
  .run ⟨77,76,4,4⟩ ⟨307,305,18,18⟩ (-1) 17 1,
  .run ⟨60,59,3,3⟩ ⟨254,252,15,15⟩ (-1) 3 0,
  .run ⟨57,56,3,3⟩ ⟨243,241,15,15⟩ (-1) 16 1,
  .one ⟨41,40,2,2⟩,
  .one ⟨195,193,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨389,1,24,0⟩,
  .one ⟨390,388,24,24⟩,
  .one ⟨388,390,24,24⟩,
  .one ⟨1,389,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs390 : pairs (link ⟨2,3,0,0⟩ family390) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family655 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨408,408,15,15⟩ 1 2 0,
  .one ⟨9,8,0,0⟩,
  .one ⟨419,419,15,15⟩,
  .run ⟨10,9,0,0⟩ ⟨423,423,15,15⟩ 1 2 0,
  .run ⟨12,11,0,0⟩ ⟨462,462,18,18⟩ 1 12 0,
  .one ⟨24,23,0,0⟩,
  .one ⟨507,507,18,18⟩,
  .run ⟨25,24,0,0⟩ ⟨516,516,18,18⟩ 1 13 1,
  .run ⟨38,37,1,1⟩ ⟨556,556,21,21⟩ 1 6 0,
  .run ⟨44,43,1,1⟩ ⟨576,576,21,21⟩ 1 2 0,
  .run ⟨46,45,1,1⟩ ⟨583,583,21,21⟩ 1 16 1,
  .one ⟨62,61,2,2⟩,
  .one ⟨635,635,24,24⟩,
  .one ⟨161,160,6,6⟩,
  .one ⟨638,638,24,24⟩,
  .one ⟨162,161,6,6⟩,
  .one ⟨642,642,24,24⟩,
  .one ⟨163,162,6,6⟩,
  .one ⟨651,651,24,24⟩,
  .one ⟨320,321,12,12⟩,
  .one ⟨581,581,21,21⟩,
  .run ⟨319,320,12,12⟩ ⟨577,577,21,21⟩ (-1) 2 0,
  .one ⟨317,318,12,12⟩,
  .one ⟨554,554,21,21⟩,
  .run ⟨316,317,12,12⟩ ⟨513,513,18,18⟩ (-1) 2 0,
  .run ⟨314,315,12,12⟩ ⟨504,504,18,18⟩ (-1) 3 0,
  .run ⟨311,312,12,12⟩ ⟨459,459,18,18⟩ (-1) 11 1,
  .run ⟨300,301,11,11⟩ ⟨424,424,15,15⟩ (-1) 2 0,
  .run ⟨298,299,11,11⟩ ⟨417,417,15,15⟩ (-1) 2 0,
  .run ⟨296,297,11,11⟩ ⟨409,409,15,15⟩ (-1) 28 1,
  .one ⟨268,269,10,10⟩,
  .one ⟨325,325,12,12⟩,
  .run ⟨168,169,6,6⟩ ⟨324,326,12,12⟩ 1 28 1,
  .run ⟨196,197,7,7⟩ ⟨410,412,15,15⟩ 1 3 0,
  .one ⟨199,200,7,7⟩,
  .one ⟨420,422,15,15⟩,
  .run ⟨200,201,7,7⟩ ⟨425,427,15,15⟩ 1 30 1,
  .run ⟨230,231,8,8⟩ ⟨515,517,18,18⟩ 1 13 1,
  .run ⟨243,244,9,9⟩ ⟨555,557,21,21⟩ 1 7 0,
  .one ⟨250,251,9,9⟩,
  .one ⟨578,580,21,21⟩,
  .run ⟨251,252,9,9⟩ ⟨582,584,21,21⟩ 1 16 1,
  .one ⟨267,268,10,10⟩,
  .one ⟨631,633,24,24⟩,
  .one ⟨321,322,12,12⟩,
  .one ⟨646,648,24,24⟩,
  .one ⟨636,641,24,24⟩,
  .one ⟨5,168,0,6⟩,
  .one ⟨640,644,24,24⟩,
  .one ⟨629,637,24,24⟩,
  .one ⟨643,646,24,24⟩,
  .one ⟨647,649,24,24⟩,
  .one ⟨648,650,24,24⟩,
  .one ⟨322,323,12,12⟩,
  .one ⟨652,652,24,24⟩,
  .one ⟨167,166,6,6⟩,
  .one ⟨649,647,24,24⟩,
  .one ⟨166,165,6,6⟩,
  .one ⟨645,643,24,24⟩,
  .one ⟨165,164,6,6⟩,
  .one ⟨641,639,24,24⟩,
  .one ⟨164,163,6,6⟩,
  .one ⟨634,632,24,24⟩,
  .one ⟨650,645,24,24⟩,
  .one ⟨637,634,24,24⟩,
  .one ⟨644,640,24,24⟩,
  .one ⟨639,636,24,24⟩,
  .one ⟨633,631,24,24⟩,
  .one ⟨630,627,24,24⟩,
  .one ⟨323,167,12,6⟩,
  .one ⟨632,630,24,24⟩,
  .run ⟨160,159,6,6⟩ ⟨626,624,24,24⟩ (-1) 15 1,
  .one ⟨145,144,5,5⟩,
  .one ⟨580,578,21,21⟩,
  .run ⟨144,143,5,5⟩ ⟨575,573,21,21⟩ (-1) 7 0,
  .run ⟨137,136,5,5⟩ ⟨553,551,21,21⟩ (-1) 31 1,
  .run ⟨106,105,4,4⟩ ⟨460,458,18,18⟩ (-1) 12 1,
  .one ⟨94,93,3,3⟩,
  .one ⟨422,420,15,15⟩,
  .run ⟨93,92,3,3⟩ ⟨418,416,15,15⟩ (-1) 3 0,
  .run ⟨90,89,3,3⟩ ⟨407,405,15,15⟩ (-1) 27 1,
  .one ⟨63,62,2,2⟩,
  .one ⟨326,324,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨654,1,24,0⟩,
  .one ⟨655,653,24,24⟩,
  .one ⟨653,655,24,24⟩,
  .one ⟨1,654,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs655 : pairs (link ⟨2,3,0,0⟩ family655) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family608 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨378,378,15,15⟩,
  .run ⟨8,7,0,0⟩ ⟨394,394,15,15⟩ 1 2 0,
  .run ⟨10,9,0,0⟩ ⟨439,439,18,18⟩ 1 11 0,
  .run ⟨21,20,0,0⟩ ⟨478,478,18,18⟩ 1 18 1,
  .run ⟨39,38,1,1⟩ ⟨533,533,21,21⟩ 1 2 0,
  .run ⟨41,40,1,1⟩ ⟨540,540,21,21⟩ 1 11 1,
  .one ⟨52,51,2,2⟩,
  .one ⟨574,574,24,24⟩,
  .run ⟨53,52,2,2⟩ ⟨586,586,24,24⟩ 1 2 0,
  .one ⟨55,54,2,2⟩,
  .one ⟨594,594,24,24⟩,
  .one ⟨56,55,2,2⟩,
  .one ⟨600,600,24,24⟩,
  .one ⟨57,56,2,2⟩,
  .one ⟨602,602,24,24⟩,
  .one ⟨150,149,6,6⟩,
  .one ⟨604,604,24,24⟩,
  .one ⟨296,297,12,12⟩,
  .one ⟨538,538,21,21⟩,
  .run ⟨295,296,12,12⟩ ⟨534,534,21,21⟩ (-1) 3 0,
  .run ⟨292,293,12,12⟩ ⟨475,475,18,18⟩ (-1) 2 0,
  .run ⟨290,291,12,12⟩ ⟨436,436,18,18⟩ (-1) 13 1,
  .run ⟨277,278,11,11⟩ ⟨395,395,15,15⟩ (-1) 6 0,
  .run ⟨271,272,11,11⟩ ⟨376,376,15,15⟩ (-1) 25 1,
  .one ⟨246,247,10,10⟩,
  .one ⟨301,301,12,12⟩,
  .run ⟨153,154,6,6⟩ ⟨300,302,12,12⟩ 1 26 1,
  .run ⟨179,180,7,7⟩ ⟨379,381,15,15⟩ 1 5 0,
  .run ⟨184,185,7,7⟩ ⟨396,398,15,15⟩ 1 27 1,
  .run ⟨211,212,8,8⟩ ⟨477,479,18,18⟩ 1 17 1,
  .one ⟨228,229,9,9⟩,
  .one ⟨530,532,21,21⟩,
  .one ⟨229,230,9,9⟩,
  .one ⟨535,537,21,21⟩,
  .run ⟨230,231,9,9⟩ ⟨539,541,21,21⟩ 1 11 1,
  .one ⟨241,242,10,10⟩,
  .one ⟨573,575,24,24⟩,
  .one ⟨242,243,10,10⟩,
  .one ⟨585,587,24,24⟩,
  .run ⟨243,244,10,10⟩ ⟨590,592,24,24⟩ 1 2 0,
  .one ⟨245,246,10,10⟩,
  .one ⟨596,598,24,24⟩,
  .one ⟨579,583,24,24⟩,
  .one ⟨572,578,24,24⟩,
  .one ⟨5,153,0,6⟩,
  .one ⟨576,581,24,24⟩,
  .one ⟨577,582,24,24⟩,
  .one ⟨580,584,24,24⟩,
  .one ⟨588,591,24,24⟩,
  .one ⟨597,599,24,24⟩,
  .one ⟨297,298,12,12⟩,
  .one ⟨601,603,24,24⟩,
  .one ⟨298,299,12,12⟩,
  .one ⟨605,605,24,24⟩,
  .one ⟨152,151,6,6⟩,
  .one ⟨603,601,24,24⟩,
  .one ⟨151,150,6,6⟩,
  .one ⟨599,597,24,24⟩,
  .one ⟨584,580,24,24⟩,
  .one ⟨299,152,12,6⟩,
  .one ⟨582,577,24,24⟩,
  .one ⟨578,572,24,24⟩,
  .one ⟨581,576,24,24⟩,
  .one ⟨583,579,24,24⟩,
  .one ⟨591,588,24,24⟩,
  .one ⟨598,596,24,24⟩,
  .run ⟨149,148,6,6⟩ ⟨595,593,24,24⟩ (-1) 2 0,
  .one ⟨147,146,6,6⟩,
  .one ⟨587,585,24,24⟩,
  .one ⟨146,145,6,6⟩,
  .one ⟨575,573,24,24⟩,
  .run ⟨145,144,6,6⟩ ⟨571,569,24,24⟩ (-1) 11 1,
  .one ⟨134,133,5,5⟩,
  .one ⟨537,535,21,21⟩,
  .one ⟨133,132,5,5⟩,
  .one ⟨532,530,21,21⟩,
  .run ⟨132,131,5,5⟩ ⟨527,525,21,21⟩ (-1) 30 1,
  .run ⟨102,101,4,4⟩ ⟨437,435,18,18⟩ (-1) 14 1,
  .run ⟨88,87,3,3⟩ ⟨393,391,15,15⟩ (-1) 5 0,
  .run ⟨83,82,3,3⟩ ⟨377,375,15,15⟩ (-1) 25 1,
  .one ⟨58,57,2,2⟩,
  .one ⟨302,300,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨607,1,24,0⟩,
  .one ⟨608,606,24,24⟩,
  .one ⟨606,608,24,24⟩,
  .one ⟨1,607,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs608 : pairs (link ⟨2,3,0,0⟩ family608) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family633 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨400,400,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨410,410,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨414,414,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨456,456,18,18⟩ 1 12 0,
  .run ⟨23,22,0,0⟩ ⟨495,495,18,18⟩ 1 18 1,
  .run ⟨41,40,1,1⟩ ⟨550,550,21,21⟩ 1 2 0,
  .run ⟨43,42,1,1⟩ ⟨557,557,21,21⟩ 1 17 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨612,612,24,24⟩,
  .one ⟨61,60,2,2⟩,
  .one ⟨616,616,24,24⟩,
  .one ⟨62,61,2,2⟩,
  .one ⟨625,625,24,24⟩,
  .one ⟨63,62,2,2⟩,
  .one ⟨627,627,24,24⟩,
  .one ⟨159,158,6,6⟩,
  .one ⟨629,629,24,24⟩,
  .run ⟨309,310,12,12⟩ ⟨558,558,21,21⟩ (-1) 3 0,
  .one ⟨306,307,12,12⟩,
  .one ⟨548,548,21,21⟩,
  .one ⟨305,306,12,12⟩,
  .one ⟨492,492,18,18⟩,
  .run ⟨304,305,12,12⟩ ⟨453,453,18,18⟩ (-1) 12 1,
  .run ⟨292,293,11,11⟩ ⟨415,415,15,15⟩ (-1) 2 0,
  .run ⟨290,291,11,11⟩ ⟨408,408,15,15⟩ (-1) 3 0,
  .run ⟨287,288,11,11⟩ ⟨398,398,15,15⟩ (-1) 28 1,
  .one ⟨259,260,10,10⟩,
  .one ⟨314,314,12,12⟩,
  .run ⟨162,163,6,6⟩ ⟨313,315,12,12⟩ 1 29 1,
  .run ⟨191,192,7,7⟩ ⟨401,403,15,15⟩ 1 3 0,
  .one ⟨194,195,7,7⟩,
  .one ⟨411,413,15,15⟩,
  .run ⟨195,196,7,7⟩ ⟨416,418,15,15⟩ 1 26 1,
  .run ⟨221,222,8,8⟩ ⟨494,496,18,18⟩ 1 18 1,
  .one ⟨239,240,9,9⟩,
  .one ⟨549,551,21,21⟩,
  .one ⟨240,241,9,9⟩,
  .one ⟨554,556,21,21⟩,
  .run ⟨241,242,9,9⟩ ⟨559,561,21,21⟩ 1 16 1,
  .one ⟨257,258,10,10⟩,
  .one ⟨613,615,24,24⟩,
  .one ⟨258,259,10,10⟩,
  .one ⟨620,622,24,24⟩,
  .one ⟨608,611,24,24⟩,
  .one ⟨621,623,24,24⟩,
  .one ⟨618,621,24,24⟩,
  .one ⟨5,161,0,6⟩,
  .one ⟨614,618,24,24⟩,
  .one ⟨603,610,24,24⟩,
  .one ⟨622,624,24,24⟩,
  .one ⟨310,311,12,12⟩,
  .one ⟨626,628,24,24⟩,
  .one ⟨311,312,12,12⟩,
  .one ⟨630,630,24,24⟩,
  .one ⟨161,160,6,6⟩,
  .one ⟨628,626,24,24⟩,
  .one ⟨160,159,6,6⟩,
  .one ⟨619,617,24,24⟩,
  .one ⟨158,157,6,6⟩,
  .one ⟨615,613,24,24⟩,
  .one ⟨157,156,6,6⟩,
  .one ⟨611,609,24,24⟩,
  .one ⟨624,620,24,24⟩,
  .one ⟨606,601,24,24⟩,
  .one ⟨623,619,24,24⟩,
  .one ⟨617,614,24,24⟩,
  .one ⟨610,608,24,24⟩,
  .one ⟨607,604,24,24⟩,
  .one ⟨312,162,12,6⟩,
  .one ⟨609,607,24,24⟩,
  .run ⟨156,155,6,6⟩ ⟨600,598,24,24⟩ (-1) 14 1,
  .one ⟨142,141,5,5⟩,
  .one ⟨556,554,21,21⟩,
  .one ⟨141,140,5,5⟩,
  .one ⟨551,549,21,21⟩,
  .run ⟨140,139,5,5⟩ ⟨547,545,21,21⟩ (-1) 31 1,
  .run ⟨109,108,4,4⟩ ⟨454,452,18,18⟩ (-1) 13 1,
  .one ⟨96,95,3,3⟩,
  .one ⟨413,411,15,15⟩,
  .run ⟨95,94,3,3⟩ ⟨409,407,15,15⟩ (-1) 3 0,
  .run ⟨92,91,3,3⟩ ⟨399,397,15,15⟩ (-1) 28 1,
  .one ⟨64,63,2,2⟩,
  .one ⟨315,313,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨632,1,24,0⟩,
  .one ⟨633,631,24,24⟩,
  .one ⟨631,633,24,24⟩,
  .one ⟨1,632,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs633 : pairs (link ⟨2,3,0,0⟩ family633) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family394 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨246,246,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨257,257,15,15⟩ 1 2 0,
  .one ⟨11,10,0,0⟩,
  .one ⟨281,281,18,18⟩,
  .run ⟨12,11,0,0⟩ ⟨287,287,18,18⟩ 1 7 0,
  .run ⟨19,18,0,0⟩ ⟨314,314,18,18⟩ 1 8 1,
  .one ⟨27,26,1,1⟩,
  .one ⟨340,340,21,21⟩,
  .run ⟨28,27,1,1⟩ ⟨344,344,21,21⟩ 1 8 1,
  .one ⟨36,35,2,2⟩,
  .one ⟨370,370,24,24⟩,
  .one ⟨37,36,2,2⟩,
  .one ⟨374,374,24,24⟩,
  .one ⟨38,37,2,2⟩,
  .one ⟨378,378,24,24⟩,
  .one ⟨39,38,2,2⟩,
  .one ⟨386,386,24,24⟩,
  .one ⟨40,39,2,2⟩,
  .one ⟨388,388,24,24⟩,
  .one ⟨98,97,6,6⟩,
  .one ⟨390,390,24,24⟩,
  .run ⟨191,192,12,12⟩ ⟨345,345,21,21⟩ (-1) 2 0,
  .one ⟨189,190,12,12⟩,
  .one ⟨338,338,21,21⟩,
  .run ⟨188,189,12,12⟩ ⟨311,311,18,18⟩ (-1) 2 0,
  .one ⟨186,187,12,12⟩,
  .one ⟨284,284,18,18⟩,
  .run ⟨185,186,12,12⟩ ⟨278,278,18,18⟩ (-1) 6 1,
  .run ⟨179,180,11,11⟩ ⟨258,258,15,15⟩ (-1) 3 0,
  .run ⟨176,177,11,11⟩ ⟨247,247,15,15⟩ (-1) 17 1,
  .one ⟨159,160,10,10⟩,
  .one ⟨196,196,12,12⟩,
  .run ⟨101,102,6,6⟩ ⟨195,197,12,12⟩ 1 17 1,
  .run ⟨118,119,7,7⟩ ⟨248,250,15,15⟩ 1 3 0,
  .run ⟨121,122,7,7⟩ ⟨259,261,15,15⟩ 1 18 1,
  .run ⟨139,140,8,8⟩ ⟨313,315,18,18⟩ 1 9 1,
  .one ⟨148,149,9,9⟩,
  .one ⟨341,343,21,21⟩,
  .run ⟨149,150,9,9⟩ ⟨346,348,21,21⟩ 1 8 1,
  .one ⟨157,158,10,10⟩,
  .one ⟨379,381,24,24⟩,
  .one ⟨158,159,10,10⟩,
  .one ⟨382,384,24,24⟩,
  .one ⟨377,380,24,24⟩,
  .one ⟨371,375,24,24⟩,
  .one ⟨368,373,24,24⟩,
  .one ⟨5,101,0,6⟩,
  .one ⟨372,376,24,24⟩,
  .one ⟨383,385,24,24⟩,
  .one ⟨192,193,12,12⟩,
  .one ⟨387,389,24,24⟩,
  .one ⟨193,194,12,12⟩,
  .one ⟨391,391,24,24⟩,
  .one ⟨100,99,6,6⟩,
  .one ⟨389,387,24,24⟩,
  .one ⟨99,98,6,6⟩,
  .one ⟨385,383,24,24⟩,
  .one ⟨376,372,24,24⟩,
  .one ⟨373,368,24,24⟩,
  .one ⟨194,100,12,6⟩,
  .one ⟨375,371,24,24⟩,
  .one ⟨380,377,24,24⟩,
  .one ⟨384,382,24,24⟩,
  .one ⟨97,96,6,6⟩,
  .one ⟨381,379,24,24⟩,
  .run ⟨96,95,6,6⟩ ⟨369,367,24,24⟩ (-1) 8 1,
  .one ⟨88,87,5,5⟩,
  .one ⟨343,341,21,21⟩,
  .run ⟨87,86,5,5⟩ ⟨339,337,21,21⟩ (-1) 20 1,
  .run ⟨67,66,4,4⟩ ⟨279,277,18,18⟩ (-1) 7 1,
  .run ⟨60,59,3,3⟩ ⟨256,254,15,15⟩ (-1) 3 0,
  .run ⟨57,56,3,3⟩ ⟨245,243,15,15⟩ (-1) 16 1,
  .one ⟨41,40,2,2⟩,
  .one ⟨197,195,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨393,1,24,0⟩,
  .one ⟨394,392,24,24⟩,
  .one ⟨392,394,24,24⟩,
  .one ⟨1,393,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs394 : pairs (link ⟨2,3,0,0⟩ family394) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family563 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨353,353,15,15⟩ 1 2 0,
  .one ⟨9,8,0,0⟩,
  .one ⟨364,364,15,15⟩,
  .run ⟨10,9,0,0⟩ ⟨368,368,15,15⟩ 1 2 0,
  .run ⟨12,11,0,0⟩ ⟨392,392,18,18⟩ 1 13 0,
  .one ⟨25,24,0,0⟩,
  .one ⟨434,434,18,18⟩,
  .one ⟨26,25,0,0⟩,
  .one ⟨440,440,18,18⟩,
  .run ⟨27,26,0,0⟩ ⟨449,449,18,18⟩ 1 7 1,
  .run ⟨34,33,1,1⟩ ⟨472,472,21,21⟩ 1 4 0,
  .one ⟨38,37,1,1⟩,
  .one ⟨486,486,21,21⟩,
  .one ⟨39,38,1,1⟩,
  .one ⟨490,490,21,21⟩,
  .run ⟨40,39,1,1⟩ ⟨494,494,21,21⟩ 1 15 1,
  .one ⟨55,54,2,2⟩,
  .one ⟨543,543,24,24⟩,
  .one ⟨56,55,2,2⟩,
  .one ⟨546,546,24,24⟩,
  .one ⟨139,138,6,6⟩,
  .one ⟨550,550,24,24⟩,
  .one ⟨140,139,6,6⟩,
  .one ⟨559,559,24,24⟩,
  .run ⟨274,275,12,12⟩ ⟨495,495,21,21⟩ (-1) 2 0,
  .one ⟨272,273,12,12⟩,
  .one ⟨488,488,21,21⟩,
  .one ⟨271,272,12,12⟩,
  .one ⟨484,484,21,21⟩,
  .run ⟨270,271,12,12⟩ ⟨473,473,21,21⟩ (-1) 2 0,
  .run ⟨268,269,12,12⟩ ⟨446,446,18,18⟩ (-1) 2 0,
  .one ⟨266,267,12,12⟩,
  .one ⟨437,437,18,18⟩,
  .one ⟨265,266,12,12⟩,
  .one ⟨431,431,18,18⟩,
  .run ⟨264,265,12,12⟩ ⟨389,389,18,18⟩ (-1) 6 1,
  .run ⟨258,259,11,11⟩ ⟨369,369,15,15⟩ (-1) 2 0,
  .run ⟨256,257,11,11⟩ ⟨362,362,15,15⟩ (-1) 2 0,
  .run ⟨254,255,11,11⟩ ⟨354,354,15,15⟩ (-1) 25 1,
  .one ⟨229,230,10,10⟩,
  .one ⟨279,279,12,12⟩,
  .run ⟨145,146,6,6⟩ ⟨278,280,12,12⟩ 1 25 1,
  .run ⟨170,171,7,7⟩ ⟨355,357,15,15⟩ 1 3 0,
  .one ⟨173,174,7,7⟩,
  .one ⟨365,367,15,15⟩,
  .run ⟨174,175,7,7⟩ ⟨370,372,15,15⟩ 1 26 1,
  .run ⟨200,201,8,8⟩ ⟨448,450,18,18⟩ 1 8 1,
  .run ⟨208,209,9,9⟩ ⟨474,476,21,21⟩ 1 4 0,
  .one ⟨212,213,9,9⟩,
  .one ⟨487,489,21,21⟩,
  .one ⟨213,214,9,9⟩,
  .one ⟨491,493,21,21⟩,
  .run ⟨214,215,9,9⟩ ⟨496,498,21,21⟩ 1 14 1,
  .one ⟨228,229,10,10⟩,
  .one ⟨539,541,24,24⟩,
  .one ⟨275,276,12,12⟩,
  .one ⟨554,556,24,24⟩,
  .one ⟨544,549,24,24⟩,
  .one ⟨5,145,0,6⟩,
  .one ⟨548,552,24,24⟩,
  .one ⟨537,545,24,24⟩,
  .one ⟨551,554,24,24⟩,
  .one ⟨555,557,24,24⟩,
  .one ⟨556,558,24,24⟩,
  .one ⟨276,277,12,12⟩,
  .one ⟨560,560,24,24⟩,
  .one ⟨144,143,6,6⟩,
  .one ⟨557,555,24,24⟩,
  .one ⟨143,142,6,6⟩,
  .one ⟨553,551,24,24⟩,
  .one ⟨142,141,6,6⟩,
  .one ⟨549,547,24,24⟩,
  .one ⟨141,140,6,6⟩,
  .one ⟨542,540,24,24⟩,
  .one ⟨558,553,24,24⟩,
  .one ⟨545,542,24,24⟩,
  .one ⟨552,548,24,24⟩,
  .one ⟨547,544,24,24⟩,
  .one ⟨541,539,24,24⟩,
  .one ⟨538,535,24,24⟩,
  .one ⟨277,144,12,6⟩,
  .one ⟨540,538,24,24⟩,
  .run ⟨138,137,6,6⟩ ⟨534,532,24,24⟩ (-1) 13 1,
  .one ⟨125,124,5,5⟩,
  .one ⟨493,491,21,21⟩,
  .one ⟨124,123,5,5⟩,
  .one ⟨489,487,21,21⟩,
  .run ⟨123,122,5,5⟩ ⟨485,483,21,21⟩ (-1) 4 0,
  .run ⟨119,118,5,5⟩ ⟨471,469,21,21⟩ (-1) 27 1,
  .run ⟨92,91,4,4⟩ ⟨390,388,18,18⟩ (-1) 7 1,
  .one ⟨85,84,3,3⟩,
  .one ⟨367,365,15,15⟩,
  .run ⟨84,83,3,3⟩ ⟨363,361,15,15⟩ (-1) 3 0,
  .run ⟨81,80,3,3⟩ ⟨352,350,15,15⟩ (-1) 24 1,
  .one ⟨57,56,2,2⟩,
  .one ⟨280,278,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨562,1,24,0⟩,
  .one ⟨563,561,24,24⟩,
  .one ⟨561,563,24,24⟩,
  .one ⟨1,562,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs563 : pairs (link ⟨2,3,0,0⟩ family563) = true := by
  iterate 12
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family492 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨305,305,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨322,322,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨349,349,18,18⟩ 1 13 0,
  .run ⟨24,23,0,0⟩ ⟨394,394,18,18⟩ 1 6 1,
  .one ⟨30,29,1,1⟩,
  .one ⟨414,414,21,21⟩,
  .one ⟨31,30,1,1⟩,
  .one ⟨418,418,21,21⟩,
  .one ⟨32,31,1,1⟩,
  .one ⟨422,422,21,21⟩,
  .one ⟨33,32,1,1⟩,
  .one ⟨426,426,21,21⟩,
  .run ⟨34,33,1,1⟩ ⟨430,430,21,21⟩ 1 9 1,
  .one ⟨43,42,2,2⟩,
  .one ⟨458,458,24,24⟩,
  .run ⟨44,43,2,2⟩ ⟨470,470,24,24⟩ 1 2 0,
  .one ⟨46,45,2,2⟩,
  .one ⟨478,478,24,24⟩,
  .one ⟨47,46,2,2⟩,
  .one ⟨484,484,24,24⟩,
  .one ⟨48,47,2,2⟩,
  .one ⟨486,486,24,24⟩,
  .one ⟨121,120,6,6⟩,
  .one ⟨488,488,24,24⟩,
  .run ⟨238,239,12,12⟩ ⟨431,431,21,21⟩ (-1) 2 0,
  .one ⟨236,237,12,12⟩,
  .one ⟨424,424,21,21⟩,
  .one ⟨235,236,12,12⟩,
  .one ⟨420,420,21,21⟩,
  .one ⟨234,235,12,12⟩,
  .one ⟨416,416,21,21⟩,
  .one ⟨233,234,12,12⟩,
  .one ⟨412,412,21,21⟩,
  .run ⟨232,233,12,12⟩ ⟨391,391,18,18⟩ (-1) 2 0,
  .run ⟨230,231,12,12⟩ ⟨346,346,18,18⟩ (-1) 7 1,
  .run ⟨223,224,11,11⟩ ⟨323,323,15,15⟩ (-1) 5 0,
  .run ⟨218,219,11,11⟩ ⟨306,306,15,15⟩ (-1) 21 1,
  .one ⟨197,198,10,10⟩,
  .one ⟨243,243,12,12⟩,
  .run ⟨124,125,6,6⟩ ⟨242,244,12,12⟩ 1 21 1,
  .run ⟨145,146,7,7⟩ ⟨307,309,15,15⟩ 1 5 0,
  .run ⟨150,151,7,7⟩ ⟨324,326,15,15⟩ 1 23 1,
  .run ⟨173,174,8,8⟩ ⟨393,395,18,18⟩ 1 7 1,
  .one ⟨180,181,9,9⟩,
  .one ⟨415,417,21,21⟩,
  .one ⟨181,182,9,9⟩,
  .one ⟨419,421,21,21⟩,
  .one ⟨182,183,9,9⟩,
  .one ⟨423,425,21,21⟩,
  .one ⟨183,184,9,9⟩,
  .one ⟨427,429,21,21⟩,
  .run ⟨184,185,9,9⟩ ⟨432,434,21,21⟩ 1 8 1,
  .one ⟨192,193,10,10⟩,
  .one ⟨457,459,24,24⟩,
  .one ⟨193,194,10,10⟩,
  .one ⟨469,471,24,24⟩,
  .run ⟨194,195,10,10⟩ ⟨474,476,24,24⟩ 1 2 0,
  .one ⟨196,197,10,10⟩,
  .one ⟨480,482,24,24⟩,
  .one ⟨463,467,24,24⟩,
  .one ⟨456,462,24,24⟩,
  .one ⟨5,124,0,6⟩,
  .one ⟨460,465,24,24⟩,
  .one ⟨461,466,24,24⟩,
  .one ⟨464,468,24,24⟩,
  .one ⟨472,475,24,24⟩,
  .one ⟨481,483,24,24⟩,
  .one ⟨239,240,12,12⟩,
  .one ⟨485,487,24,24⟩,
  .one ⟨240,241,12,12⟩,
  .one ⟨489,489,24,24⟩,
  .one ⟨123,122,6,6⟩,
  .one ⟨487,485,24,24⟩,
  .one ⟨122,121,6,6⟩,
  .one ⟨483,481,24,24⟩,
  .one ⟨468,464,24,24⟩,
  .one ⟨241,123,12,6⟩,
  .one ⟨466,461,24,24⟩,
  .one ⟨462,456,24,24⟩,
  .one ⟨465,460,24,24⟩,
  .one ⟨467,463,24,24⟩,
  .one ⟨475,472,24,24⟩,
  .one ⟨482,480,24,24⟩,
  .run ⟨120,119,6,6⟩ ⟨479,477,24,24⟩ (-1) 2 0,
  .one ⟨118,117,6,6⟩,
  .one ⟨471,469,24,24⟩,
  .one ⟨117,116,6,6⟩,
  .one ⟨459,457,24,24⟩,
  .run ⟨116,115,6,6⟩ ⟨455,453,24,24⟩ (-1) 8 1,
  .one ⟨108,107,5,5⟩,
  .one ⟨429,427,21,21⟩,
  .one ⟨107,106,5,5⟩,
  .one ⟨425,423,21,21⟩,
  .one ⟨106,105,5,5⟩,
  .one ⟨421,419,21,21⟩,
  .one ⟨105,104,5,5⟩,
  .one ⟨417,415,21,21⟩,
  .run ⟨104,103,5,5⟩ ⟨413,411,21,21⟩ (-1) 22 1,
  .run ⟨82,81,4,4⟩ ⟨347,345,18,18⟩ (-1) 8 1,
  .run ⟨74,73,3,3⟩ ⟨321,319,15,15⟩ (-1) 5 0,
  .run ⟨69,68,3,3⟩ ⟨304,302,15,15⟩ (-1) 20 1,
  .one ⟨49,48,2,2⟩,
  .one ⟨244,242,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨491,1,24,0⟩,
  .one ⟨492,490,24,24⟩,
  .one ⟨490,492,24,24⟩,
  .one ⟨1,491,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs492 : pairs (link ⟨2,3,0,0⟩ family492) = true := by
  iterate 13
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family637 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨402,402,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨412,412,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨416,416,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨461,461,18,18⟩ 1 11 0,
  .run ⟨22,21,0,0⟩ ⟨497,497,18,18⟩ 1 21 1,
  .run ⟨43,42,1,1⟩ ⟨561,561,21,21⟩ 1 17 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨616,616,24,24⟩,
  .one ⟨61,60,2,2⟩,
  .one ⟨620,620,24,24⟩,
  .one ⟨62,61,2,2⟩,
  .one ⟨629,629,24,24⟩,
  .one ⟨63,62,2,2⟩,
  .one ⟨631,631,24,24⟩,
  .one ⟨160,159,6,6⟩,
  .one ⟨633,633,24,24⟩,
  .run ⟨311,312,12,12⟩ ⟨562,562,21,21⟩ (-1) 3 0,
  .one ⟨308,309,12,12⟩,
  .one ⟨494,494,18,18⟩,
  .run ⟨307,308,12,12⟩ ⟨458,458,18,18⟩ (-1) 13 1,
  .run ⟨294,295,11,11⟩ ⟨417,417,15,15⟩ (-1) 2 0,
  .run ⟨292,293,11,11⟩ ⟨410,410,15,15⟩ (-1) 3 0,
  .run ⟨289,290,11,11⟩ ⟨400,400,15,15⟩ (-1) 28 1,
  .one ⟨261,262,10,10⟩,
  .one ⟨316,316,12,12⟩,
  .run ⟨163,164,6,6⟩ ⟨315,317,12,12⟩ 1 29 1,
  .run ⟨192,193,7,7⟩ ⟨403,405,15,15⟩ 1 3 0,
  .one ⟨195,196,7,7⟩,
  .one ⟨413,415,15,15⟩,
  .run ⟨196,197,7,7⟩ ⟨418,420,15,15⟩ 1 26 1,
  .run ⟨222,223,8,8⟩ ⟨496,498,18,18⟩ 1 20 1,
  .one ⟨242,243,9,9⟩,
  .one ⟨558,560,21,21⟩,
  .run ⟨243,244,9,9⟩ ⟨563,565,21,21⟩ 1 16 1,
  .one ⟨259,260,10,10⟩,
  .one ⟨617,619,24,24⟩,
  .one ⟨260,261,10,10⟩,
  .one ⟨624,626,24,24⟩,
  .one ⟨612,615,24,24⟩,
  .one ⟨625,627,24,24⟩,
  .one ⟨622,625,24,24⟩,
  .one ⟨5,162,0,6⟩,
  .one ⟨618,622,24,24⟩,
  .one ⟨607,614,24,24⟩,
  .one ⟨626,628,24,24⟩,
  .one ⟨312,313,12,12⟩,
  .one ⟨630,632,24,24⟩,
  .one ⟨313,314,12,12⟩,
  .one ⟨634,634,24,24⟩,
  .one ⟨162,161,6,6⟩,
  .one ⟨632,630,24,24⟩,
  .one ⟨161,160,6,6⟩,
  .one ⟨623,621,24,24⟩,
  .one ⟨159,158,6,6⟩,
  .one ⟨619,617,24,24⟩,
  .one ⟨158,157,6,6⟩,
  .one ⟨615,613,24,24⟩,
  .one ⟨628,624,24,24⟩,
  .one ⟨610,605,24,24⟩,
  .one ⟨627,623,24,24⟩,
  .one ⟨621,618,24,24⟩,
  .one ⟨614,612,24,24⟩,
  .one ⟨611,608,24,24⟩,
  .one ⟨314,163,12,6⟩,
  .one ⟨613,611,24,24⟩,
  .run ⟨157,156,6,6⟩ ⟨604,602,24,24⟩ (-1) 14 1,
  .one ⟨143,142,5,5⟩,
  .one ⟨560,558,21,21⟩,
  .run ⟨142,141,5,5⟩ ⟨555,553,21,21⟩ (-1) 32 1,
  .run ⟨110,109,4,4⟩ ⟨459,457,18,18⟩ (-1) 14 1,
  .one ⟨96,95,3,3⟩,
  .one ⟨415,413,15,15⟩,
  .run ⟨95,94,3,3⟩ ⟨411,409,15,15⟩ (-1) 3 0,
  .run ⟨92,91,3,3⟩ ⟨401,399,15,15⟩ (-1) 28 1,
  .one ⟨64,63,2,2⟩,
  .one ⟨317,315,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨636,1,24,0⟩,
  .one ⟨637,635,24,24⟩,
  .one ⟨635,637,24,24⟩,
  .one ⟨1,636,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs637 : pairs (link ⟨2,3,0,0⟩ family637) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family470 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨290,290,15,15⟩,
  .run ⟨8,7,0,0⟩ ⟨300,300,15,15⟩ 1 2 0,
  .run ⟨10,9,0,0⟩ ⟨336,336,18,18⟩ 1 11 0,
  .one ⟨21,20,0,0⟩,
  .one ⟨371,371,18,18⟩,
  .run ⟨22,21,0,0⟩ ⟨388,388,18,18⟩ 1 1 1,
  .run ⟨23,22,1,1⟩ ⟨393,393,21,21⟩ 1 3 0,
  .run ⟨26,25,1,1⟩ ⟨404,404,21,21⟩ 1 13 1,
  .run ⟨39,38,2,2⟩ ⟨448,448,24,24⟩ 1 3 0,
  .one ⟨42,41,2,2⟩,
  .one ⟨462,462,24,24⟩,
  .one ⟨43,42,2,2⟩,
  .one ⟨464,464,24,24⟩,
  .one ⟨113,112,6,6⟩,
  .one ⟨466,466,24,24⟩,
  .run ⟨229,230,12,12⟩ ⟨405,405,21,21⟩ (-1) 2 0,
  .run ⟨227,228,12,12⟩ ⟨394,394,21,21⟩ (-1) 2 0,
  .run ⟨225,226,12,12⟩ ⟨385,385,18,18⟩ (-1) 5 0,
  .one ⟨220,221,12,12⟩,
  .one ⟨369,369,18,18⟩,
  .run ⟨219,220,12,12⟩ ⟨333,333,18,18⟩ (-1) 10 1,
  .run ⟨209,210,11,11⟩ ⟨301,301,15,15⟩ (-1) 4 0,
  .run ⟨205,206,11,11⟩ ⟨288,288,15,15⟩ (-1) 18 1,
  .one ⟨187,188,10,10⟩,
  .one ⟨234,234,12,12⟩,
  .run ⟨116,117,6,6⟩ ⟨233,235,12,12⟩ 1 19 1,
  .run ⟨135,136,7,7⟩ ⟨291,293,15,15⟩ 1 3 0,
  .run ⟨138,139,7,7⟩ ⟨302,304,15,15⟩ 1 23 1,
  .run ⟨161,162,8,8⟩ ⟨372,374,18,18⟩ 1 7 1,
  .run ⟨168,169,9,9⟩ ⟨395,397,21,21⟩ 1 3 0,
  .run ⟨171,172,9,9⟩ ⟨406,408,21,21⟩ 1 11 1,
  .one ⟨182,183,10,10⟩,
  .one ⟨442,444,24,24⟩,
  .one ⟨5,116,0,6⟩,
  .one ⟨438,441,24,24⟩,
  .one ⟨456,460,24,24⟩,
  .one ⟨439,442,24,24⟩,
  .one ⟨443,445,24,24⟩,
  .one ⟨458,461,24,24⟩,
  .one ⟨444,446,24,24⟩,
  .run ⟨183,184,10,10⟩ ⟨447,449,24,24⟩ 1 3 0,
  .one ⟨186,187,10,10⟩,
  .one ⟨455,457,24,24⟩,
  .one ⟨230,231,12,12⟩,
  .one ⟨463,465,24,24⟩,
  .one ⟨231,232,12,12⟩,
  .one ⟨467,467,24,24⟩,
  .one ⟨115,114,6,6⟩,
  .one ⟨465,463,24,24⟩,
  .one ⟨114,113,6,6⟩,
  .one ⟨461,459,24,24⟩,
  .one ⟨446,436,24,24⟩,
  .one ⟨459,456,24,24⟩,
  .one ⟨232,115,12,6⟩,
  .one ⟨457,453,24,24⟩,
  .one ⟨460,458,24,24⟩,
  .run ⟨112,111,6,6⟩ ⟨452,450,24,24⟩ (-1) 2 0,
  .one ⟨110,109,6,6⟩,
  .one ⟨445,443,24,24⟩,
  .one ⟨109,108,6,6⟩,
  .one ⟨441,439,24,24⟩,
  .run ⟨108,107,6,6⟩ ⟨435,433,24,24⟩ (-1) 10 1,
  .run ⟨98,97,5,5⟩ ⟨403,401,21,21⟩ (-1) 3 0,
  .run ⟨95,94,5,5⟩ ⟨392,390,21,21⟩ (-1) 7 1,
  .run ⟨88,87,4,4⟩ ⟨370,368,18,18⟩ (-1) 23 1,
  .run ⟨65,64,3,3⟩ ⟨299,297,15,15⟩ (-1) 3 0,
  .run ⟨62,61,3,3⟩ ⟨289,287,15,15⟩ (-1) 18 1,
  .one ⟨44,43,2,2⟩,
  .one ⟨235,233,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨469,1,24,0⟩,
  .one ⟨470,468,24,24⟩,
  .one ⟨468,470,24,24⟩,
  .one ⟨1,469,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs470 : pairs (link ⟨2,3,0,0⟩ family470) = true := by
  iterate 9
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family591 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨373,373,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨383,383,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨387,387,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨417,417,18,18⟩ 1 11 0,
  .run ⟨22,21,0,0⟩ ⟨453,453,18,18⟩ 1 3 0,
  .run ⟨25,24,0,0⟩ ⟨465,465,18,18⟩ 1 10 1,
  .run ⟨35,34,1,1⟩ ⟨497,497,21,21⟩ 1 4 0,
  .one ⟨39,38,1,1⟩,
  .one ⟨511,511,21,21⟩,
  .one ⟨40,39,1,1⟩,
  .one ⟨515,515,21,21⟩,
  .run ⟨41,40,1,1⟩ ⟨519,519,21,21⟩ 1 16 1,
  .run ⟨57,56,2,2⟩ ⟨571,571,24,24⟩ 1 2 0,
  .one ⟨59,58,2,2⟩,
  .one ⟨578,578,24,24⟩,
  .one ⟨149,148,6,6⟩,
  .one ⟨587,587,24,24⟩,
  .run ⟨288,289,12,12⟩ ⟨520,520,21,21⟩ (-1) 2 0,
  .one ⟨286,287,12,12⟩,
  .one ⟨513,513,21,21⟩,
  .one ⟨285,286,12,12⟩,
  .one ⟨509,509,21,21⟩,
  .run ⟨284,285,12,12⟩ ⟨498,498,21,21⟩ (-1) 2 0,
  .one ⟨282,283,12,12⟩,
  .one ⟨462,462,18,18⟩,
  .one ⟨281,282,12,12⟩,
  .one ⟨450,450,18,18⟩,
  .run ⟨280,281,12,12⟩ ⟨414,414,18,18⟩ (-1) 8 1,
  .run ⟨272,273,11,11⟩ ⟨388,388,15,15⟩ (-1) 2 0,
  .run ⟨270,271,11,11⟩ ⟨381,381,15,15⟩ (-1) 3 0,
  .run ⟨267,268,11,11⟩ ⟨371,371,15,15⟩ (-1) 26 1,
  .one ⟨241,242,10,10⟩,
  .one ⟨293,293,12,12⟩,
  .run ⟨152,153,6,6⟩ ⟨292,294,12,12⟩ 1 27 1,
  .run ⟨179,180,7,7⟩ ⟨374,376,15,15⟩ 1 3 0,
  .one ⟨182,183,7,7⟩,
  .one ⟨384,386,15,15⟩,
  .run ⟨183,184,7,7⟩ ⟨389,391,15,15⟩ 1 25 1,
  .run ⟨208,209,8,8⟩ ⟨464,466,18,18⟩ 1 11 1,
  .run ⟨219,220,9,9⟩ ⟨499,501,21,21⟩ 1 4 0,
  .one ⟨223,224,9,9⟩,
  .one ⟨512,514,21,21⟩,
  .one ⟨224,225,9,9⟩,
  .one ⟨516,518,21,21⟩,
  .run ⟨225,226,9,9⟩ ⟨521,523,21,21⟩ 1 15 1,
  .one ⟨240,241,10,10⟩,
  .one ⟨567,569,24,24⟩,
  .one ⟨289,290,12,12⟩,
  .one ⟨582,584,24,24⟩,
  .one ⟨572,577,24,24⟩,
  .one ⟨5,152,0,6⟩,
  .one ⟨576,580,24,24⟩,
  .one ⟨565,573,24,24⟩,
  .one ⟨579,582,24,24⟩,
  .one ⟨583,585,24,24⟩,
  .one ⟨584,586,24,24⟩,
  .one ⟨290,291,12,12⟩,
  .one ⟨588,588,24,24⟩,
  .one ⟨151,150,6,6⟩,
  .one ⟨585,583,24,24⟩,
  .one ⟨150,149,6,6⟩,
  .one ⟨581,579,24,24⟩,
  .one ⟨148,147,6,6⟩,
  .one ⟨577,575,24,24⟩,
  .one ⟨147,146,6,6⟩,
  .one ⟨570,568,24,24⟩,
  .one ⟨586,581,24,24⟩,
  .one ⟨573,570,24,24⟩,
  .one ⟨580,576,24,24⟩,
  .one ⟨575,572,24,24⟩,
  .one ⟨569,567,24,24⟩,
  .one ⟨566,563,24,24⟩,
  .one ⟨291,151,12,6⟩,
  .one ⟨568,566,24,24⟩,
  .run ⟨146,145,6,6⟩ ⟨562,560,24,24⟩ (-1) 14 1,
  .one ⟨132,131,5,5⟩,
  .one ⟨518,516,21,21⟩,
  .one ⟨131,130,5,5⟩,
  .one ⟨514,512,21,21⟩,
  .run ⟨130,129,5,5⟩ ⟨510,508,21,21⟩ (-1) 4 0,
  .run ⟨126,125,5,5⟩ ⟨496,494,21,21⟩ (-1) 27 1,
  .run ⟨99,98,4,4⟩ ⟨415,413,18,18⟩ (-1) 9 1,
  .one ⟨90,89,3,3⟩,
  .one ⟨386,384,15,15⟩,
  .run ⟨89,88,3,3⟩ ⟨382,380,15,15⟩ (-1) 3 0,
  .run ⟨86,85,3,3⟩ ⟨372,370,15,15⟩ (-1) 26 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨294,292,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨590,1,24,0⟩,
  .one ⟨591,589,24,24⟩,
  .one ⟨589,591,24,24⟩,
  .one ⟨1,590,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs591 : pairs (link ⟨2,3,0,0⟩ family591) = true := by
  iterate 12
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family496 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨307,307,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨324,324,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨354,354,18,18⟩ 1 12 0,
  .run ⟨23,22,0,0⟩ ⟨396,396,18,18⟩ 1 8 1,
  .one ⟨31,30,1,1⟩,
  .one ⟨422,422,21,21⟩,
  .one ⟨32,31,1,1⟩,
  .one ⟨426,426,21,21⟩,
  .one ⟨33,32,1,1⟩,
  .one ⟨430,430,21,21⟩,
  .run ⟨34,33,1,1⟩ ⟨434,434,21,21⟩ 1 9 1,
  .one ⟨43,42,2,2⟩,
  .one ⟨462,462,24,24⟩,
  .run ⟨44,43,2,2⟩ ⟨474,474,24,24⟩ 1 2 0,
  .one ⟨46,45,2,2⟩,
  .one ⟨482,482,24,24⟩,
  .one ⟨47,46,2,2⟩,
  .one ⟨488,488,24,24⟩,
  .one ⟨48,47,2,2⟩,
  .one ⟨490,490,24,24⟩,
  .one ⟨122,121,6,6⟩,
  .one ⟨492,492,24,24⟩,
  .run ⟨240,241,12,12⟩ ⟨435,435,21,21⟩ (-1) 2 0,
  .one ⟨238,239,12,12⟩,
  .one ⟨428,428,21,21⟩,
  .one ⟨237,238,12,12⟩,
  .one ⟨424,424,21,21⟩,
  .one ⟨236,237,12,12⟩,
  .one ⟨420,420,21,21⟩,
  .run ⟨235,236,12,12⟩ ⟨393,393,18,18⟩ (-1) 2 0,
  .run ⟨233,234,12,12⟩ ⟨351,351,18,18⟩ (-1) 8 1,
  .run ⟨225,226,11,11⟩ ⟨325,325,15,15⟩ (-1) 5 0,
  .run ⟨220,221,11,11⟩ ⟨308,308,15,15⟩ (-1) 21 1,
  .one ⟨199,200,10,10⟩,
  .one ⟨245,245,12,12⟩,
  .run ⟨125,126,6,6⟩ ⟨244,246,12,12⟩ 1 21 1,
  .run ⟨146,147,7,7⟩ ⟨309,311,15,15⟩ 1 5 0,
  .run ⟨151,152,7,7⟩ ⟨326,328,15,15⟩ 1 23 1,
  .run ⟨174,175,8,8⟩ ⟨395,397,18,18⟩ 1 9 1,
  .one ⟨183,184,9,9⟩,
  .one ⟨423,425,21,21⟩,
  .one ⟨184,185,9,9⟩,
  .one ⟨427,429,21,21⟩,
  .one ⟨185,186,9,9⟩,
  .one ⟨431,433,21,21⟩,
  .run ⟨186,187,9,9⟩ ⟨436,438,21,21⟩ 1 8 1,
  .one ⟨194,195,10,10⟩,
  .one ⟨461,463,24,24⟩,
  .one ⟨195,196,10,10⟩,
  .one ⟨473,475,24,24⟩,
  .run ⟨196,197,10,10⟩ ⟨478,480,24,24⟩ 1 2 0,
  .one ⟨198,199,10,10⟩,
  .one ⟨484,486,24,24⟩,
  .one ⟨467,471,24,24⟩,
  .one ⟨460,466,24,24⟩,
  .one ⟨5,125,0,6⟩,
  .one ⟨464,469,24,24⟩,
  .one ⟨465,470,24,24⟩,
  .one ⟨468,472,24,24⟩,
  .one ⟨476,479,24,24⟩,
  .one ⟨485,487,24,24⟩,
  .one ⟨241,242,12,12⟩,
  .one ⟨489,491,24,24⟩,
  .one ⟨242,243,12,12⟩,
  .one ⟨493,493,24,24⟩,
  .one ⟨124,123,6,6⟩,
  .one ⟨491,489,24,24⟩,
  .one ⟨123,122,6,6⟩,
  .one ⟨487,485,24,24⟩,
  .one ⟨472,468,24,24⟩,
  .one ⟨243,124,12,6⟩,
  .one ⟨470,465,24,24⟩,
  .one ⟨466,460,24,24⟩,
  .one ⟨469,464,24,24⟩,
  .one ⟨471,467,24,24⟩,
  .one ⟨479,476,24,24⟩,
  .one ⟨486,484,24,24⟩,
  .run ⟨121,120,6,6⟩ ⟨483,481,24,24⟩ (-1) 2 0,
  .one ⟨119,118,6,6⟩,
  .one ⟨475,473,24,24⟩,
  .one ⟨118,117,6,6⟩,
  .one ⟨463,461,24,24⟩,
  .run ⟨117,116,6,6⟩ ⟨459,457,24,24⟩ (-1) 8 1,
  .one ⟨109,108,5,5⟩,
  .one ⟨433,431,21,21⟩,
  .one ⟨108,107,5,5⟩,
  .one ⟨429,427,21,21⟩,
  .one ⟨107,106,5,5⟩,
  .one ⟨425,423,21,21⟩,
  .run ⟨106,105,5,5⟩ ⟨421,419,21,21⟩ (-1) 23 1,
  .run ⟨83,82,4,4⟩ ⟨352,350,18,18⟩ (-1) 9 1,
  .run ⟨74,73,3,3⟩ ⟨323,321,15,15⟩ (-1) 5 0,
  .run ⟨69,68,3,3⟩ ⟨306,304,15,15⟩ (-1) 20 1,
  .one ⟨49,48,2,2⟩,
  .one ⟨246,244,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨495,1,24,0⟩,
  .one ⟨496,494,24,24⟩,
  .one ⟨494,496,24,24⟩,
  .one ⟨1,495,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs496 : pairs (link ⟨2,3,0,0⟩ family496) = true := by
  iterate 12
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family641 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨404,404,15,15⟩,
  .one ⟨8,7,0,0⟩,
  .one ⟨414,414,15,15⟩,
  .run ⟨9,8,0,0⟩ ⟨418,418,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨460,460,18,18⟩ 1 12 0,
  .run ⟨23,22,0,0⟩ ⟨502,502,18,18⟩ 1 19 1,
  .one ⟨42,41,1,1⟩,
  .one ⟨561,561,21,21⟩,
  .run ⟨43,42,1,1⟩ ⟨565,565,21,21⟩ 1 17 1,
  .one ⟨60,59,2,2⟩,
  .one ⟨620,620,24,24⟩,
  .one ⟨61,60,2,2⟩,
  .one ⟨624,624,24,24⟩,
  .one ⟨62,61,2,2⟩,
  .one ⟨633,633,24,24⟩,
  .one ⟨63,62,2,2⟩,
  .one ⟨635,635,24,24⟩,
  .one ⟨161,160,6,6⟩,
  .one ⟨637,637,24,24⟩,
  .run ⟨313,314,12,12⟩ ⟨566,566,21,21⟩ (-1) 2 0,
  .one ⟨311,312,12,12⟩,
  .one ⟨559,559,21,21⟩,
  .run ⟨310,311,12,12⟩ ⟨499,499,18,18⟩ (-1) 2 0,
  .run ⟨308,309,12,12⟩ ⟨457,457,18,18⟩ (-1) 12 1,
  .run ⟨296,297,11,11⟩ ⟨419,419,15,15⟩ (-1) 2 0,
  .run ⟨294,295,11,11⟩ ⟨412,412,15,15⟩ (-1) 3 0,
  .run ⟨291,292,11,11⟩ ⟨402,402,15,15⟩ (-1) 28 1,
  .one ⟨263,264,10,10⟩,
  .one ⟨318,318,12,12⟩,
  .run ⟨164,165,6,6⟩ ⟨317,319,12,12⟩ 1 29 1,
  .run ⟨193,194,7,7⟩ ⟨405,407,15,15⟩ 1 3 0,
  .one ⟨196,197,7,7⟩,
  .one ⟨415,417,15,15⟩,
  .run ⟨197,198,7,7⟩ ⟨420,422,15,15⟩ 1 27 1,
  .run ⟨224,225,8,8⟩ ⟨501,503,18,18⟩ 1 20 1,
  .one ⟨244,245,9,9⟩,
  .one ⟨562,564,21,21⟩,
  .run ⟨245,246,9,9⟩ ⟨567,569,21,21⟩ 1 16 1,
  .one ⟨261,262,10,10⟩,
  .one ⟨621,623,24,24⟩,
  .one ⟨262,263,10,10⟩,
  .one ⟨628,630,24,24⟩,
  .one ⟨616,619,24,24⟩,
  .one ⟨629,631,24,24⟩,
  .one ⟨626,629,24,24⟩,
  .one ⟨5,163,0,6⟩,
  .one ⟨622,626,24,24⟩,
  .one ⟨611,618,24,24⟩,
  .one ⟨630,632,24,24⟩,
  .one ⟨314,315,12,12⟩,
  .one ⟨634,636,24,24⟩,
  .one ⟨315,316,12,12⟩,
  .one ⟨638,638,24,24⟩,
  .one ⟨163,162,6,6⟩,
  .one ⟨636,634,24,24⟩,
  .one ⟨162,161,6,6⟩,
  .one ⟨627,625,24,24⟩,
  .one ⟨160,159,6,6⟩,
  .one ⟨623,621,24,24⟩,
  .one ⟨159,158,6,6⟩,
  .one ⟨619,617,24,24⟩,
  .one ⟨632,628,24,24⟩,
  .one ⟨614,609,24,24⟩,
  .one ⟨631,627,24,24⟩,
  .one ⟨625,622,24,24⟩,
  .one ⟨618,616,24,24⟩,
  .one ⟨615,612,24,24⟩,
  .one ⟨316,164,12,6⟩,
  .one ⟨617,615,24,24⟩,
  .run ⟨158,157,6,6⟩ ⟨608,606,24,24⟩ (-1) 14 1,
  .one ⟨144,143,5,5⟩,
  .one ⟨564,562,21,21⟩,
  .run ⟨143,142,5,5⟩ ⟨560,558,21,21⟩ (-1) 34 1,
  .run ⟨109,108,4,4⟩ ⟨458,456,18,18⟩ (-1) 13 1,
  .one ⟨96,95,3,3⟩,
  .one ⟨417,415,15,15⟩,
  .run ⟨95,94,3,3⟩ ⟨413,411,15,15⟩ (-1) 3 0,
  .run ⟨92,91,3,3⟩ ⟨403,401,15,15⟩ (-1) 28 1,
  .one ⟨64,63,2,2⟩,
  .one ⟨319,317,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨640,1,24,0⟩,
  .one ⟨641,639,24,24⟩,
  .one ⟨639,641,24,24⟩,
  .one ⟨1,640,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs641 : pairs (link ⟨2,3,0,0⟩ family641) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family330 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨202,202,15,15⟩,
  .run ⟨8,7,0,0⟩ ⟨212,212,15,15⟩ 1 2 0,
  .one ⟨10,9,0,0⟩,
  .one ⟨233,233,18,18⟩,
  .run ⟨11,10,0,0⟩ ⟨248,248,18,18⟩ 1 5 0,
  .run ⟨16,15,0,0⟩ ⟨266,266,18,18⟩ 1 1 1,
  .run ⟨17,16,1,1⟩ ⟨271,271,21,21⟩ 1 3 0,
  .run ⟨20,19,1,1⟩ ⟨282,282,21,21⟩ 1 7 1,
  .run ⟨27,26,2,2⟩ ⟨308,308,24,24⟩ 1 3 0,
  .one ⟨30,29,2,2⟩,
  .one ⟨322,322,24,24⟩,
  .one ⟨31,30,2,2⟩,
  .one ⟨324,324,24,24⟩,
  .one ⟨78,77,6,6⟩,
  .one ⟨326,326,24,24⟩,
  .run ⟨159,160,12,12⟩ ⟨283,283,21,21⟩ (-1) 2 0,
  .run ⟨157,158,12,12⟩ ⟨272,272,21,21⟩ (-1) 2 0,
  .one ⟨155,156,12,12⟩,
  .one ⟨263,263,18,18⟩,
  .run ⟨154,155,12,12⟩ ⟨245,245,18,18⟩ (-1) 4 0,
  .run ⟨150,151,12,12⟩ ⟨230,230,18,18⟩ (-1) 5 1,
  .run ⟨145,146,11,11⟩ ⟨213,213,15,15⟩ (-1) 4 0,
  .run ⟨141,142,11,11⟩ ⟨200,200,15,15⟩ (-1) 12 1,
  .one ⟨129,130,10,10⟩,
  .one ⟨164,164,12,12⟩,
  .run ⟨81,82,6,6⟩ ⟨163,165,12,12⟩ 1 13 1,
  .run ⟨94,95,7,7⟩ ⟨203,205,15,15⟩ 1 3 0,
  .run ⟨97,98,7,7⟩ ⟨214,216,15,15⟩ 1 17 1,
  .run ⟨114,115,8,8⟩ ⟨265,267,18,18⟩ 1 2 1,
  .run ⟨116,117,9,9⟩ ⟨273,275,21,21⟩ 1 3 0,
  .run ⟨119,120,9,9⟩ ⟨284,286,21,21⟩ 1 5 1,
  .one ⟨124,125,10,10⟩,
  .one ⟨302,304,24,24⟩,
  .one ⟨5,81,0,6⟩,
  .one ⟨298,301,24,24⟩,
  .one ⟨316,320,24,24⟩,
  .one ⟨299,302,24,24⟩,
  .one ⟨303,305,24,24⟩,
  .one ⟨318,321,24,24⟩,
  .one ⟨304,306,24,24⟩,
  .run ⟨125,126,10,10⟩ ⟨307,309,24,24⟩ 1 3 0,
  .one ⟨128,129,10,10⟩,
  .one ⟨315,317,24,24⟩,
  .one ⟨160,161,12,12⟩,
  .one ⟨323,325,24,24⟩,
  .one ⟨161,162,12,12⟩,
  .one ⟨327,327,24,24⟩,
  .one ⟨80,79,6,6⟩,
  .one ⟨325,323,24,24⟩,
  .one ⟨79,78,6,6⟩,
  .one ⟨321,319,24,24⟩,
  .one ⟨306,296,24,24⟩,
  .one ⟨319,316,24,24⟩,
  .one ⟨162,80,12,6⟩,
  .one ⟨317,313,24,24⟩,
  .one ⟨320,318,24,24⟩,
  .run ⟨77,76,6,6⟩ ⟨312,310,24,24⟩ (-1) 2 0,
  .one ⟨75,74,6,6⟩,
  .one ⟨305,303,24,24⟩,
  .one ⟨74,73,6,6⟩,
  .one ⟨301,299,24,24⟩,
  .run ⟨73,72,6,6⟩ ⟨295,293,24,24⟩ (-1) 4 1,
  .run ⟨69,68,5,5⟩ ⟨281,279,21,21⟩ (-1) 3 0,
  .run ⟨66,65,5,5⟩ ⟨270,268,21,21⟩ (-1) 13 1,
  .run ⟨53,52,4,4⟩ ⟨231,229,18,18⟩ (-1) 6 1,
  .run ⟨47,46,3,3⟩ ⟨211,209,15,15⟩ (-1) 3 0,
  .run ⟨44,43,3,3⟩ ⟨201,199,15,15⟩ (-1) 12 1,
  .one ⟨32,31,2,2⟩,
  .one ⟨165,163,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨329,1,24,0⟩,
  .one ⟨330,328,24,24⟩,
  .one ⟨328,330,24,24⟩,
  .one ⟨1,329,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs330 : pairs (link ⟨2,3,0,0⟩ family330) = true := by
  iterate 9
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family571 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨357,357,15,15⟩ 1 2 0,
  .one ⟨9,8,0,0⟩,
  .one ⟨368,368,15,15⟩,
  .run ⟨10,9,0,0⟩ ⟨372,372,15,15⟩ 1 2 0,
  .run ⟨12,11,0,0⟩ ⟨402,402,18,18⟩ 1 11 0,
  .one ⟨23,22,0,0⟩,
  .one ⟨438,438,18,18⟩,
  .one ⟨24,23,0,0⟩,
  .one ⟨444,444,18,18⟩,
  .run ⟨25,24,0,0⟩ ⟨453,453,18,18⟩ 1 8 1,
  .run ⟨33,32,1,1⟩ ⟨479,479,21,21⟩ 1 7 0,
  .run ⟨40,39,1,1⟩ ⟨502,502,21,21⟩ 1 15 1,
  .one ⟨55,54,2,2⟩,
  .one ⟨551,551,24,24⟩,
  .one ⟨56,55,2,2⟩,
  .one ⟨554,554,24,24⟩,
  .one ⟨141,140,6,6⟩,
  .one ⟨558,558,24,24⟩,
  .one ⟨142,141,6,6⟩,
  .one ⟨567,567,24,24⟩,
  .run ⟨278,279,12,12⟩ ⟨503,503,21,21⟩ (-1) 2 0,
  .run ⟨276,277,12,12⟩ ⟨480,480,21,21⟩ (-1) 2 0,
  .run ⟨274,275,12,12⟩ ⟨450,450,18,18⟩ (-1) 2 0,
  .one ⟨272,273,12,12⟩,
  .one ⟨441,441,18,18⟩,
  .one ⟨271,272,12,12⟩,
  .one ⟨435,435,18,18⟩,
  .run ⟨270,271,12,12⟩ ⟨399,399,18,18⟩ (-1) 8 1,
  .run ⟨262,263,11,11⟩ ⟨373,373,15,15⟩ (-1) 2 0,
  .run ⟨260,261,11,11⟩ ⟨366,366,15,15⟩ (-1) 2 0,
  .run ⟨258,259,11,11⟩ ⟨358,358,15,15⟩ (-1) 25 1,
  .one ⟨233,234,10,10⟩,
  .one ⟨283,283,12,12⟩,
  .run ⟨147,148,6,6⟩ ⟨282,284,12,12⟩ 1 25 1,
  .run ⟨172,173,7,7⟩ ⟨359,361,15,15⟩ 1 3 0,
  .one ⟨175,176,7,7⟩,
  .one ⟨369,371,15,15⟩,
  .run ⟨176,177,7,7⟩ ⟨374,376,15,15⟩ 1 26 1,
  .run ⟨202,203,8,8⟩ ⟨452,454,18,18⟩ 1 9 1,
  .run ⟨211,212,9,9⟩ ⟨481,483,21,21⟩ 1 7 0,
  .run ⟨218,219,9,9⟩ ⟨504,506,21,21⟩ 1 14 1,
  .one ⟨232,233,10,10⟩,
  .one ⟨547,549,24,24⟩,
  .one ⟨279,280,12,12⟩,
  .one ⟨562,564,24,24⟩,
  .one ⟨552,557,24,24⟩,
  .one ⟨5,147,0,6⟩,
  .one ⟨556,560,24,24⟩,
  .one ⟨545,553,24,24⟩,
  .one ⟨559,562,24,24⟩,
  .one ⟨563,565,24,24⟩,
  .one ⟨564,566,24,24⟩,
  .one ⟨280,281,12,12⟩,
  .one ⟨568,568,24,24⟩,
  .one ⟨146,145,6,6⟩,
  .one ⟨565,563,24,24⟩,
  .one ⟨145,144,6,6⟩,
  .one ⟨561,559,24,24⟩,
  .one ⟨144,143,6,6⟩,
  .one ⟨557,555,24,24⟩,
  .one ⟨143,142,6,6⟩,
  .one ⟨550,548,24,24⟩,
  .one ⟨566,561,24,24⟩,
  .one ⟨553,550,24,24⟩,
  .one ⟨560,556,24,24⟩,
  .one ⟨555,552,24,24⟩,
  .one ⟨549,547,24,24⟩,
  .one ⟨546,543,24,24⟩,
  .one ⟨281,146,12,6⟩,
  .one ⟨548,546,24,24⟩,
  .run ⟨140,139,6,6⟩ ⟨542,540,24,24⟩ (-1) 13 1,
  .run ⟨127,126,5,5⟩ ⟨501,499,21,21⟩ (-1) 7 0,
  .run ⟨120,119,5,5⟩ ⟨478,476,21,21⟩ (-1) 26 1,
  .run ⟨94,93,4,4⟩ ⟨400,398,18,18⟩ (-1) 9 1,
  .one ⟨85,84,3,3⟩,
  .one ⟨371,369,15,15⟩,
  .run ⟨84,83,3,3⟩ ⟨367,365,15,15⟩ (-1) 3 0,
  .run ⟨81,80,3,3⟩ ⟨356,354,15,15⟩ (-1) 24 1,
  .one ⟨57,56,2,2⟩,
  .one ⟨284,282,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨570,1,24,0⟩,
  .one ⟨571,569,24,24⟩,
  .one ⟨569,571,24,24⟩,
  .one ⟨1,570,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs571 : pairs (link ⟨2,3,0,0⟩ family571) = true := by
  iterate 10
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family500 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨309,309,15,15⟩ 1 2 0,
  .run ⟨9,8,0,0⟩ ⟨326,326,15,15⟩ 1 2 0,
  .run ⟨11,10,0,0⟩ ⟨353,353,18,18⟩ 1 13 0,
  .one ⟨24,23,0,0⟩,
  .one ⟨394,394,18,18⟩,
  .run ⟨25,24,0,0⟩ ⟨408,408,18,18⟩ 1 8 1,
  .one ⟨33,32,1,1⟩,
  .one ⟨434,434,21,21⟩,
  .run ⟨34,33,1,1⟩ ⟨438,438,21,21⟩ 1 9 1,
  .one ⟨43,42,2,2⟩,
  .one ⟨466,466,24,24⟩,
  .run ⟨44,43,2,2⟩ ⟨478,478,24,24⟩ 1 2 0,
  .one ⟨46,45,2,2⟩,
  .one ⟨486,486,24,24⟩,
  .one ⟨47,46,2,2⟩,
  .one ⟨492,492,24,24⟩,
  .one ⟨48,47,2,2⟩,
  .one ⟨494,494,24,24⟩,
  .one ⟨123,122,6,6⟩,
  .one ⟨496,496,24,24⟩,
  .run ⟨242,243,12,12⟩ ⟨439,439,21,21⟩ (-1) 2 0,
  .one ⟨240,241,12,12⟩,
  .one ⟨432,432,21,21⟩,
  .run ⟨239,240,12,12⟩ ⟨405,405,18,18⟩ (-1) 4 0,
  .one ⟨235,236,12,12⟩,
  .one ⟨392,392,18,18⟩,
  .run ⟨234,235,12,12⟩ ⟨350,350,18,18⟩ (-1) 7 1,
  .run ⟨227,228,11,11⟩ ⟨327,327,15,15⟩ (-1) 5 0,
  .run ⟨222,223,11,11⟩ ⟨310,310,15,15⟩ (-1) 21 1,
  .one ⟨201,202,10,10⟩,
  .one ⟨247,247,12,12⟩,
  .run ⟨126,127,6,6⟩ ⟨246,248,12,12⟩ 1 21 1,
  .run ⟨147,148,7,7⟩ ⟨311,313,15,15⟩ 1 5 0,
  .run ⟨152,153,7,7⟩ ⟨328,330,15,15⟩ 1 22 1,
  .run ⟨174,175,8,8⟩ ⟨395,397,18,18⟩ 1 13 1,
  .one ⟨187,188,9,9⟩,
  .one ⟨435,437,21,21⟩,
  .run ⟨188,189,9,9⟩ ⟨440,442,21,21⟩ 1 8 1,
  .one ⟨196,197,10,10⟩,
  .one ⟨465,467,24,24⟩,
  .one ⟨197,198,10,10⟩,
  .one ⟨477,479,24,24⟩,
  .run ⟨198,199,10,10⟩ ⟨482,484,24,24⟩ 1 2 0,
  .one ⟨200,201,10,10⟩,
  .one ⟨488,490,24,24⟩,
  .one ⟨471,475,24,24⟩,
  .one ⟨464,470,24,24⟩,
  .one ⟨5,126,0,6⟩,
  .one ⟨468,473,24,24⟩,
  .one ⟨469,474,24,24⟩,
  .one ⟨472,476,24,24⟩,
  .one ⟨480,483,24,24⟩,
  .one ⟨489,491,24,24⟩,
  .one ⟨243,244,12,12⟩,
  .one ⟨493,495,24,24⟩,
  .one ⟨244,245,12,12⟩,
  .one ⟨497,497,24,24⟩,
  .one ⟨125,124,6,6⟩,
  .one ⟨495,493,24,24⟩,
  .one ⟨124,123,6,6⟩,
  .one ⟨491,489,24,24⟩,
  .one ⟨476,472,24,24⟩,
  .one ⟨245,125,12,6⟩,
  .one ⟨474,469,24,24⟩,
  .one ⟨470,464,24,24⟩,
  .one ⟨473,468,24,24⟩,
  .one ⟨475,471,24,24⟩,
  .one ⟨483,480,24,24⟩,
  .one ⟨490,488,24,24⟩,
  .run ⟨122,121,6,6⟩ ⟨487,485,24,24⟩ (-1) 2 0,
  .one ⟨120,119,6,6⟩,
  .one ⟨479,477,24,24⟩,
  .one ⟨119,118,6,6⟩,
  .one ⟨467,465,24,24⟩,
  .run ⟨118,117,6,6⟩ ⟨463,461,24,24⟩ (-1) 8 1,
  .one ⟨110,109,5,5⟩,
  .one ⟨437,435,21,21⟩,
  .run ⟨109,108,5,5⟩ ⟨433,431,21,21⟩ (-1) 13 1,
  .run ⟨96,95,4,4⟩ ⟨393,391,18,18⟩ (-1) 22 1,
  .run ⟨74,73,3,3⟩ ⟨325,323,15,15⟩ (-1) 5 0,
  .run ⟨69,68,3,3⟩ ⟨308,306,15,15⟩ (-1) 20 1,
  .one ⟨49,48,2,2⟩,
  .one ⟨248,246,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨499,1,24,0⟩,
  .one ⟨500,498,24,24⟩,
  .one ⟨498,500,24,24⟩,
  .one ⟨1,499,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs500 : pairs (link ⟨2,3,0,0⟩ family500) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family741 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨466,466,15,15⟩ 1 2 0,
  .one ⟨9,8,0,0⟩,
  .one ⟨477,477,15,15⟩,
  .run ⟨10,9,0,0⟩ ⟨481,481,15,15⟩ 1 2 0,
  .run ⟨12,11,0,0⟩ ⟨538,538,18,18⟩ 1 12 0,
  .run ⟨24,23,0,0⟩ ⟨577,577,18,18⟩ 1 23 1,
  .one ⟨47,46,1,1⟩,
  .one ⟨648,648,21,21⟩,
  .run ⟨48,47,1,1⟩ ⟨652,652,21,21⟩ 1 2 0,
  .run ⟨50,49,1,1⟩ ⟨659,659,21,21⟩ 1 19 1,
  .one ⟨69,68,2,2⟩,
  .one ⟨720,720,24,24⟩,
  .one ⟨70,69,2,2⟩,
  .one ⟨724,724,24,24⟩,
  .one ⟨71,70,2,2⟩,
  .one ⟨733,733,24,24⟩,
  .one ⟨72,71,2,2⟩,
  .one ⟨735,735,24,24⟩,
  .one ⟨186,185,6,6⟩,
  .one ⟨737,737,24,24⟩,
  .one ⟨363,364,12,12⟩,
  .one ⟨657,657,21,21⟩,
  .run ⟨362,363,12,12⟩ ⟨653,653,21,21⟩ (-1) 2 0,
  .one ⟨360,361,12,12⟩,
  .one ⟨646,646,21,21⟩,
  .one ⟨359,360,12,12⟩,
  .one ⟨574,574,18,18⟩,
  .run ⟨358,359,12,12⟩ ⟨535,535,18,18⟩ (-1) 17 1,
  .run ⟨341,342,11,11⟩ ⟨482,482,15,15⟩ (-1) 2 0,
  .run ⟨339,340,11,11⟩ ⟨475,475,15,15⟩ (-1) 2 0,
  .run ⟨337,338,11,11⟩ ⟨467,467,15,15⟩ (-1) 33 1,
  .one ⟨304,305,10,10⟩,
  .one ⟨368,368,12,12⟩,
  .run ⟨189,190,6,6⟩ ⟨367,369,12,12⟩ 1 33 1,
  .run ⟨222,223,7,7⟩ ⟨468,470,15,15⟩ 1 3 0,
  .one ⟨225,226,7,7⟩,
  .one ⟨478,480,15,15⟩,
  .run ⟨226,227,7,7⟩ ⟨483,485,15,15⟩ 1 31 1,
  .run ⟨257,258,8,8⟩ ⟨576,578,18,18⟩ 1 24 1,
  .one ⟨281,282,9,9⟩,
  .one ⟨649,651,21,21⟩,
  .one ⟨282,283,9,9⟩,
  .one ⟨654,656,21,21⟩,
  .run ⟨283,284,9,9⟩ ⟨658,660,21,21⟩ 1 19 1,
  .one ⟨302,303,10,10⟩,
  .one ⟨721,723,24,24⟩,
  .one ⟨303,304,10,10⟩,
  .one ⟨728,730,24,24⟩,
  .one ⟨716,719,24,24⟩,
  .one ⟨729,731,24,24⟩,
  .one ⟨726,729,24,24⟩,
  .one ⟨5,188,0,6⟩,
  .one ⟨722,726,24,24⟩,
  .one ⟨711,718,24,24⟩,
  .one ⟨730,732,24,24⟩,
  .one ⟨364,365,12,12⟩,
  .one ⟨734,736,24,24⟩,
  .one ⟨365,366,12,12⟩,
  .one ⟨738,738,24,24⟩,
  .one ⟨188,187,6,6⟩,
  .one ⟨736,734,24,24⟩,
  .one ⟨187,186,6,6⟩,
  .one ⟨727,725,24,24⟩,
  .one ⟨185,184,6,6⟩,
  .one ⟨723,721,24,24⟩,
  .one ⟨184,183,6,6⟩,
  .one ⟨719,717,24,24⟩,
  .one ⟨732,728,24,24⟩,
  .one ⟨714,709,24,24⟩,
  .one ⟨731,727,24,24⟩,
  .one ⟨725,722,24,24⟩,
  .one ⟨718,716,24,24⟩,
  .one ⟨715,712,24,24⟩,
  .one ⟨366,189,12,6⟩,
  .one ⟨717,715,24,24⟩,
  .run ⟨183,182,6,6⟩ ⟨708,706,24,24⟩ (-1) 17 1,
  .one ⟨166,165,5,5⟩,
  .one ⟨656,654,21,21⟩,
  .one ⟨165,164,5,5⟩,
  .one ⟨651,649,21,21⟩,
  .run ⟨164,163,5,5⟩ ⟨647,645,21,21⟩ (-1) 37 1,
  .run ⟨127,126,4,4⟩ ⟨536,534,18,18⟩ (-1) 18 1,
  .one ⟨109,108,3,3⟩,
  .one ⟨480,478,15,15⟩,
  .run ⟨108,107,3,3⟩ ⟨476,474,15,15⟩ (-1) 3 0,
  .run ⟨105,104,3,3⟩ ⟨465,463,15,15⟩ (-1) 32 1,
  .one ⟨73,72,2,2⟩,
  .one ⟨369,367,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨740,1,24,0⟩,
  .one ⟨741,739,24,24⟩,
  .one ⟨739,741,24,24⟩,
  .one ⟨1,740,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs741 : pairs (link ⟨2,3,0,0⟩ family741) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family286 : List Block := [
  .one ⟨2,3,0,0⟩,
  .one ⟨7,6,0,0⟩,
  .one ⟨174,174,15,15⟩,
  .run ⟨8,7,0,0⟩ ⟨184,184,15,15⟩ 1 2 0,
  .one ⟨10,9,0,0⟩,
  .one ⟨202,202,18,18⟩,
  .run ⟨11,10,0,0⟩ ⟨217,217,18,18⟩ 1 4 0,
  .run ⟨15,14,0,0⟩ ⟨232,232,18,18⟩ 1 1 1,
  .run ⟨16,15,1,1⟩ ⟨236,236,21,21⟩ 1 2 0,
  .run ⟨18,17,1,1⟩ ⟨244,244,21,21⟩ 1 5 1,
  .run ⟨23,22,2,2⟩ ⟨264,264,24,24⟩ 1 3 0,
  .one ⟨26,25,2,2⟩,
  .one ⟨278,278,24,24⟩,
  .one ⟨27,26,2,2⟩,
  .one ⟨280,280,24,24⟩,
  .one ⟨67,66,6,6⟩,
  .one ⟨282,282,24,24⟩,
  .run ⟨137,138,12,12⟩ ⟨245,245,21,21⟩ (-1) 2 0,
  .one ⟨135,136,12,12⟩,
  .one ⟨234,234,21,21⟩,
  .one ⟨134,135,12,12⟩,
  .one ⟨229,229,18,18⟩,
  .run ⟨133,134,12,12⟩ ⟨214,214,18,18⟩ (-1) 4 0,
  .run ⟨129,130,12,12⟩ ⟨199,199,18,18⟩ (-1) 4 1,
  .run ⟨125,126,11,11⟩ ⟨185,185,15,15⟩ (-1) 4 0,
  .run ⟨121,122,11,11⟩ ⟨172,172,15,15⟩ (-1) 10 1,
  .one ⟨111,112,10,10⟩,
  .one ⟨142,142,12,12⟩,
  .run ⟨70,71,6,6⟩ ⟨141,143,12,12⟩ 1 11 1,
  .run ⟨81,82,7,7⟩ ⟨175,177,15,15⟩ 1 3 0,
  .run ⟨84,85,7,7⟩ ⟨186,188,15,15⟩ 1 15 1,
  .run ⟨99,100,8,8⟩ ⟨231,233,18,18⟩ 1 1 1,
  .run ⟨100,101,9,9⟩ ⟨235,237,21,21⟩ 1 3 0,
  .run ⟨103,104,9,9⟩ ⟨246,248,21,21⟩ 1 3 1,
  .one ⟨106,107,10,10⟩,
  .one ⟨258,260,24,24⟩,
  .one ⟨5,70,0,6⟩,
  .one ⟨254,257,24,24⟩,
  .one ⟨272,276,24,24⟩,
  .one ⟨255,258,24,24⟩,
  .one ⟨259,261,24,24⟩,
  .one ⟨274,277,24,24⟩,
  .one ⟨260,262,24,24⟩,
  .run ⟨107,108,10,10⟩ ⟨263,265,24,24⟩ 1 3 0,
  .one ⟨110,111,10,10⟩,
  .one ⟨271,273,24,24⟩,
  .one ⟨138,139,12,12⟩,
  .one ⟨279,281,24,24⟩,
  .one ⟨139,140,12,12⟩,
  .one ⟨283,283,24,24⟩,
  .one ⟨69,68,6,6⟩,
  .one ⟨281,279,24,24⟩,
  .one ⟨68,67,6,6⟩,
  .one ⟨277,275,24,24⟩,
  .one ⟨262,252,24,24⟩,
  .one ⟨275,272,24,24⟩,
  .one ⟨140,69,12,6⟩,
  .one ⟨273,269,24,24⟩,
  .one ⟨276,274,24,24⟩,
  .run ⟨66,65,6,6⟩ ⟨268,266,24,24⟩ (-1) 2 0,
  .one ⟨64,63,6,6⟩,
  .one ⟨261,259,24,24⟩,
  .one ⟨63,62,6,6⟩,
  .one ⟨257,255,24,24⟩,
  .run ⟨62,61,6,6⟩ ⟨251,249,24,24⟩ (-1) 2 1,
  .run ⟨60,59,5,5⟩ ⟨243,241,21,21⟩ (-1) 3 0,
  .run ⟨57,56,5,5⟩ ⟨233,231,21,21⟩ (-1) 11 1,
  .run ⟨46,45,4,4⟩ ⟨200,198,18,18⟩ (-1) 5 1,
  .run ⟨41,40,3,3⟩ ⟨183,181,15,15⟩ (-1) 3 0,
  .run ⟨38,37,3,3⟩ ⟨173,171,15,15⟩ (-1) 10 1,
  .one ⟨28,27,2,2⟩,
  .one ⟨143,141,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨285,1,24,0⟩,
  .one ⟨286,284,24,24⟩,
  .one ⟨284,286,24,24⟩,
  .one ⟨1,285,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs286 : pairs (link ⟨2,3,0,0⟩ family286) = true := by
  iterate 9
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

def family575 : List Block := [
  .one ⟨2,3,0,0⟩,
  .run ⟨7,6,0,0⟩ ⟨359,359,15,15⟩ 1 2 0,
  .one ⟨9,8,0,0⟩,
  .one ⟨370,370,15,15⟩,
  .run ⟨10,9,0,0⟩ ⟨374,374,15,15⟩ 1 2 0,
  .run ⟨12,11,0,0⟩ ⟨407,407,18,18⟩ 1 10 0,
  .one ⟨22,21,0,0⟩,
  .one ⟨440,440,18,18⟩,
  .one ⟨23,22,0,0⟩,
  .one ⟨446,446,18,18⟩,
  .run ⟨24,23,0,0⟩ ⟨455,455,18,18⟩ 1 10 1,
  .run ⟨34,33,1,1⟩ ⟨486,486,21,21⟩ 1 6 0,
  .run ⟨40,39,1,1⟩ ⟨506,506,21,21⟩ 1 15 1,
  .one ⟨55,54,2,2⟩,
  .one ⟨555,555,24,24⟩,
  .one ⟨56,55,2,2⟩,
  .one ⟨558,558,24,24⟩,
  .one ⟨142,141,6,6⟩,
  .one ⟨562,562,24,24⟩,
  .one ⟨143,142,6,6⟩,
  .one ⟨571,571,24,24⟩,
  .run ⟨280,281,12,12⟩ ⟨507,507,21,21⟩ (-1) 2 0,
  .one ⟨278,279,12,12⟩,
  .one ⟨484,484,21,21⟩,
  .run ⟨277,278,12,12⟩ ⟨452,452,18,18⟩ (-1) 2 0,
  .one ⟨275,276,12,12⟩,
  .one ⟨443,443,18,18⟩,
  .one ⟨274,275,12,12⟩,
  .one ⟨437,437,18,18⟩,
  .run ⟨273,274,12,12⟩ ⟨404,404,18,18⟩ (-1) 9 1,
  .run ⟨264,265,11,11⟩ ⟨375,375,15,15⟩ (-1) 2 0,
  .run ⟨262,263,11,11⟩ ⟨368,368,15,15⟩ (-1) 2 0,
  .run ⟨260,261,11,11⟩ ⟨360,360,15,15⟩ (-1) 25 1,
  .one ⟨235,236,10,10⟩,
  .one ⟨285,285,12,12⟩,
  .run ⟨148,149,6,6⟩ ⟨284,286,12,12⟩ 1 25 1,
  .run ⟨173,174,7,7⟩ ⟨361,363,15,15⟩ 1 3 0,
  .one ⟨176,177,7,7⟩,
  .one ⟨371,373,15,15⟩,
  .run ⟨177,178,7,7⟩ ⟨376,378,15,15⟩ 1 26 1,
  .run ⟨203,204,8,8⟩ ⟨454,456,18,18⟩ 1 10 1,
  .run ⟨213,214,9,9⟩ ⟨485,487,21,21⟩ 1 7 0,
  .run ⟨220,221,9,9⟩ ⟨508,510,21,21⟩ 1 14 1,
  .one ⟨234,235,10,10⟩,
  .one ⟨551,553,24,24⟩,
  .one ⟨281,282,12,12⟩,
  .one ⟨566,568,24,24⟩,
  .one ⟨556,561,24,24⟩,
  .one ⟨5,148,0,6⟩,
  .one ⟨560,564,24,24⟩,
  .one ⟨549,557,24,24⟩,
  .one ⟨563,566,24,24⟩,
  .one ⟨567,569,24,24⟩,
  .one ⟨568,570,24,24⟩,
  .one ⟨282,283,12,12⟩,
  .one ⟨572,572,24,24⟩,
  .one ⟨147,146,6,6⟩,
  .one ⟨569,567,24,24⟩,
  .one ⟨146,145,6,6⟩,
  .one ⟨565,563,24,24⟩,
  .one ⟨145,144,6,6⟩,
  .one ⟨561,559,24,24⟩,
  .one ⟨144,143,6,6⟩,
  .one ⟨554,552,24,24⟩,
  .one ⟨570,565,24,24⟩,
  .one ⟨557,554,24,24⟩,
  .one ⟨564,560,24,24⟩,
  .one ⟨559,556,24,24⟩,
  .one ⟨553,551,24,24⟩,
  .one ⟨550,547,24,24⟩,
  .one ⟨283,147,12,6⟩,
  .one ⟨552,550,24,24⟩,
  .run ⟨141,140,6,6⟩ ⟨546,544,24,24⟩ (-1) 13 1,
  .run ⟨128,127,5,5⟩ ⟨505,503,21,21⟩ (-1) 7 0,
  .run ⟨121,120,5,5⟩ ⟨483,481,21,21⟩ (-1) 26 1,
  .run ⟨95,94,4,4⟩ ⟨405,403,18,18⟩ (-1) 10 1,
  .one ⟨85,84,3,3⟩,
  .one ⟨373,371,15,15⟩,
  .run ⟨84,83,3,3⟩ ⟨369,367,15,15⟩ (-1) 3 0,
  .run ⟨81,80,3,3⟩ ⟨358,356,15,15⟩ (-1) 24 1,
  .one ⟨57,56,2,2⟩,
  .one ⟨286,284,12,12⟩,
  .one ⟨6,5,0,0⟩,
  .one ⟨4,4,0,0⟩,
  .one ⟨3,2,0,0⟩,
  .one ⟨574,1,24,0⟩,
  .one ⟨575,573,24,24⟩,
  .one ⟨573,575,24,24⟩,
  .one ⟨1,574,0,24⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem pairs575 : pairs (link ⟨2,3,0,0⟩ family575) = true := by
  iterate 11
    refine cut 8 (by decide +kernel) ?_
  decide +kernel

end OeisA288249.Family

/- inlined OeisA288249.All -/
namespace OeisA288249.Family

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow504 : Progression 504 :=
  progression (bs := family504) (by decide) pairs504 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow625 : Progression 625 :=
  progression (bs := family625) (by decide) pairs625 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow386 : Progression 386 :=
  progression (bs := family386) (by decide) pairs386 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow555 : Progression 555 :=
  progression (bs := family555) (by decide) pairs555 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow604 : Progression 604 :=
  progression (bs := family604) (by decide) pairs604 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow629 : Progression 629 :=
  progression (bs := family629) (by decide) pairs629 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow390 : Progression 390 :=
  progression (bs := family390) (by decide) pairs390 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow655 : Progression 655 :=
  progression (bs := family655) (by decide) pairs655 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow608 : Progression 608 :=
  progression (bs := family608) (by decide) pairs608 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow633 : Progression 633 :=
  progression (bs := family633) (by decide) pairs633 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow394 : Progression 394 :=
  progression (bs := family394) (by decide) pairs394 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow563 : Progression 563 :=
  progression (bs := family563) (by decide) pairs563 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow492 : Progression 492 :=
  progression (bs := family492) (by decide) pairs492 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow637 : Progression 637 :=
  progression (bs := family637) (by decide) pairs637 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow470 : Progression 470 :=
  progression (bs := family470) (by decide) pairs470 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow591 : Progression 591 :=
  progression (bs := family591) (by decide) pairs591 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow496 : Progression 496 :=
  progression (bs := family496) (by decide) pairs496 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow641 : Progression 641 :=
  progression (bs := family641) (by decide) pairs641 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow330 : Progression 330 :=
  progression (bs := family330) (by decide) pairs330 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow571 : Progression 571 :=
  progression (bs := family571) (by decide) pairs571 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow500 : Progression 500 :=
  progression (bs := family500) (by decide) pairs500 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow741 : Progression 741 :=
  progression (bs := family741) (by decide) pairs741 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow286 : Progression 286 :=
  progression (bs := family286) (by decide) pairs286 (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem grow575 : Progression 575 :=
  progression (bs := family575) (by decide) pairs575 (by decide +kernel)

theorem all_orders (n : ℕ) (hn : 22 < n) : Attains n :=
  cover
    grow504 grow625 grow386 grow555 grow604 grow629
    grow390 grow655 grow608 grow633 grow394 grow563
    grow492 grow637 grow470 grow591 grow496 grow641
    grow330 grow571 grow500 grow741 grow286 grow575 n hn

end OeisA288249.Family

/- inlined OeisA288249 -/
namespace OeisA288249
open OMA.S_oeis_a288249

/-- A nonempty set with an attained upper bound has that supremum. -/
theorem maximum {n : ℕ} (hn : 22 < n) (h : Attains n) :
    (a n : ℤ) = 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1) := by
  obtain ⟨x, y, valid, value⟩ := h
  let S := {v : ℕ | ∃ u w, Valid n u w ∧ v = area2 n u w}
  have mem : area2 n x y ∈ S := ⟨x, y, valid, rfl⟩
  have bound : ∀ v ∈ S, v ≤ area2 n x y := by
    rintro _ ⟨u, w, hvalid, rfl⟩
    exact_mod_cast (upper n hn u w hvalid).trans_eq value.symm
  have heq : a n = area2 n x y :=
    le_antisymm (csSup_le ⟨_, mem⟩ bound) (le_csSup ⟨_, bound⟩ mem)
  exact (congrArg (fun t : ℕ => (t : ℤ)) heq).trans value

/-- The exact proposition from the frozen statement. -/
theorem main : ∀ n : ℕ, 22 < n → (a n : ℤ) = 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1) :=
  fun n hn => maximum hn (Family.all_orders n hn)

end OeisA288249

/- inlined OeisA288249Submission -/
/- This entry is assembled against the full catalogue statement.
The development library stops at OeisA288249.main, since its derived
interface omits the unfinished declaration in the catalogue. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a288249.main :=
  OeisA288249.main
