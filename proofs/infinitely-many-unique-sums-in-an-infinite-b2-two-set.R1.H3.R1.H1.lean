import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1

/-!
Four positive singleton sums by the fourteenth positive mark.
The threshold and the reconstruction by parity come from Jamar Johnson's
finite tests, as described in the parent reduction.

Keep the positive marks through a cut m in decreasing order. Above m, until the
next mark, a sum with odd multiplicity among known positive pairs must be a
singleton. At the next mark the pair with zero reverses this parity.

A mark strictly before the next odd sum costs one singleton and introduces a
new positive gap. There are at most three gaps. Comparisons use the three
coordinates of a nonnegative linear form in these gaps. An undecided
comparison is refined by comparing two gaps and taking their difference.
All branches of this finite case analysis are checked below.
-/

namespace FourSums

abbrev V := Nat × Nat × Nat

def add (s t : V) : V := (s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)
def below (s t : V) : Bool := s.1 ≤ t.1 && s.2.1 ≤ t.2.1 && s.2.2 ≤ t.2.2
def less (s t : V) : Bool := below s t && s != t

def sums : List V → List V
  | [] => []
  | x :: xs => (x :: xs).map (add x) ++ sums xs

/-- Removing equal pairs preserves the parity of every multiplicity. -/
def paired : Nat → List V → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, x :: xs => xs.contains x && paired k (xs.erase x)

/-- Only discard forms certainly outside (m,c]. In particular, two different
forms that evaluate to the same number cause no difficulty. -/
def window (m c x : V) : Bool := !(below x m) && !(less c x)

def nextOdd (xs : List V) (m c : V) : Bool :=
  xs.length < 14 && less m c && paired 12 (c :: (sums xs).filter (window m c))

def quiet (xs : List V) (m : V) : Bool :=
  xs.length < 14 && (sums xs).all (fun x => below x m)

def overflow (xs : List V) (x : V) : Bool :=
  2 < (sums xs).count x + if xs.contains x then 1 else 0

inductive Ax where
  | xy | xz | yz

def move (i : Ax) (d : Ordering) (a : V) : V :=
  let (x,y,z) := a
  match i, d with
  | .xy, .gt => (x,x+y,z)
  | .xy, .eq => (0,x+y,z)
  | .xy, .lt => (x+y,y,z)
  | .xz, .gt => (x,y,x+z)
  | .xz, .eq => (0,y,x+z)
  | .xz, .lt => (x+z,y,z)
  | .yz, .gt => (x,y,y+z)
  | .yz, .eq => (x,0,y+z)
  | .yz, .lt => (x,y+z,z)

def free (b : Nat) (x : V) : Bool :=
  if b == 3 then x.1 == 0 else if b == 2 then x.2.1 == 0 else x.2.2 == 0

def gap (b : Nat) (m : V) : V :=
  if b == 3 then (1,m.2.1,m.2.2)
  else if b == 2 then (m.1,1,m.2.2) else (m.1,m.2.1,1)

def freshOK (xs : List V) (m : V) (b : Nat) (u : Option V) : Bool :=
  free b m && xs.all (free b) && u.all (free b)

/-- A step compares the next mark with the next odd sum c. Its three
subtrees cover equality, skipping c, and a fresh mark before c, respectively.
With no singleton left to spend we need only the equality case. If all known
pair sums have passed, only a fresh mark can follow. The remaining cases
record three representations, an impossible upper bound, or a subdivision
of the space of positive gap values. -/
inductive Tree where
  | hit (x : V)
  | out
  | cut (i : Ax) (p q r : Tree)
  | step (c : V) (p q r : Tree)
  | force (c : V) (p : Tree)
  | fresh (p : Tree)
  | stop

def check (t : Tree) (xs : List V) (m : V) (b : Nat) (u : Option V) : Bool :=
  match t with
  | .hit x => overflow xs x
  | .out => u.any (fun c => below c m)
  | .cut i p q r =>
    check p (xs.map (move i .gt)) (move i .gt m) b (u.map (move i .gt)) &&
    check q (xs.map (move i .eq)) (move i .eq m) b (u.map (move i .eq)) &&
    check r (xs.map (move i .lt)) (move i .lt m) b (u.map (move i .lt))
  | .step c p q r =>
    nextOdd xs m c && freshOK xs m b (some c) &&
    check p (c :: xs) c b none &&
    check q xs c (b-1) none &&
    check r (gap b m :: xs) (gap b m) (b-1) (some c)
  | .force c p => b == 0 && nextOdd xs m c && check p (c :: xs) c 0 none
  | .fresh p => quiet xs m && freshOK xs m b none &&
    check p (gap b m :: xs) (gap b m) (b-1) none
  | .stop => b == 0 && quiet xs m

open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set Finset
open scoped Classical

def val (v x : V) : ℕ := v.1*x.1 + v.2.1*x.2.1 + v.2.2*x.2.2

def Pos (v : V) : Prop := 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2

def Covers (A : Set ℕ) (xs : List ℕ) (m : ℕ) : Prop :=
  xs.Pairwise (· > ·) ∧ ∀ x, x ∈ xs ↔ x ∈ A ∧ 0 < x ∧ x ≤ m

def budget (A : Set ℕ) (N m b : ℕ) : Prop :=
  ((Ioc m N).filter (fun n => r A n = 1)).card ≤ b

/-- The optional strict upper bound is kept during coordinate changes.
It is needed only just after choosing a fresh mark before an odd sum. -/
def State (A : Set ℕ) (N : ℕ) (v : V) (xs : List V) (m : V) (b : ℕ) (u : Option V) : Prop :=
  Pos v ∧ Covers A (xs.map (val v)) (val v m) ∧ budget A N (val v m) b ∧
    ∀ c, u = some c → val v m < val v c

private lemma below_sound {s t : V} (v : V) (h : below s t = true) : val v s ≤ val v t := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ h.1.1) (Nat.mul_le_mul_left _ h.1.2))
    (Nat.mul_le_mul_left _ h.2)

private lemma less_sound {v s t : V} (hv : Pos v) (h : less s t = true) :
    val v s < val v t := by
  simp only [less, below, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,hne⟩ := h
  have h1 := Nat.mul_le_mul_left v.1 hx
  have h2 := Nat.mul_le_mul_left v.2.1 hy
  have h3 := Nat.mul_le_mul_left v.2.2 hz
  unfold val
  rcases hx.eq_or_lt with e | lt
  · rcases hy.eq_or_lt with f | lt
    · rcases hz.eq_or_lt with g | lt
      · exact (hne (Prod.ext e (Prod.ext f g))).elim
      · have := Nat.mul_lt_mul_of_pos_left lt hv.2.2
        omega
    · have := Nat.mul_lt_mul_of_pos_left lt hv.2.1
      omega
  · have := Nat.mul_lt_mul_of_pos_left lt hv.1
    omega

/-- Choose a chart by comparing the two indicated positive coordinates. -/
private lemma move_spec (i : Ax) (v : V) (hv : Pos v) :
    ∃ d w, Pos w ∧ ∀ x, val w (move i d x) = val v x := by
  rcases v with ⟨a,b,c⟩
  simp only [Pos] at hv
  cases i with
  | xy =>
    rcases lt_trichotomy b a with h | h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.gt, (k,b,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · subst a
      refine ⟨.eq, (b,b,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.lt, (a,k,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
  | xz =>
    rcases lt_trichotomy c a with h | h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.gt, (k,b,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · subst a
      refine ⟨.eq, (c,b,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.lt, (a,b,k), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
  | yz =>
    rcases lt_trichotomy c b with h | h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.gt, (a,k,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · subst b
      refine ⟨.eq, (a,c,c), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
      refine ⟨.lt, (a,b,k), by unfold Pos; dsimp; omega, ?_⟩
      intro x; simp [val, move]; ring

private lemma moved_state {A : Set ℕ} {N : ℕ} {v : V} {xs : List V} {m : V} {b : ℕ}
    {u : Option V} (h : State A N v xs m b u) (i : Ax) :
    ∃ d w, State A N w (xs.map (move i d)) (move i d m) b (u.map (move i d)) := by
  obtain ⟨d,w,hw,e⟩ := move_spec i v h.1
  refine ⟨d,w,hw,?_,?_,?_⟩
  · simpa only [List.map_map, Function.comp_def, e] using h.2.1
  · rw [e]
    exact h.2.2.1
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [e, e]
    exact h.2.2.2 x hx

def fill (b : ℕ) (v : V) (k : ℕ) : V :=
  if b == 3 then (k,v.2.1,v.2.2)
  else if b == 2 then (v.1,k,v.2.2) else (v.1,v.2.1,k)

private lemma fill_pos {v : V} {k : ℕ} (b : ℕ) (hv : Pos v) (hk : 0 < k) :
    Pos (fill b v k) := by
  unfold fill
  split_ifs <;> simp only [Pos] at * <;> tauto

private lemma fill_eval {b : ℕ} {x : V} (v : V) (k : ℕ) (h : free b x = true) :
    val (fill b v k) x = val v x ∧ val (fill b v k) (gap b x) = val v x + k := by
  unfold fill free gap at *
  split_ifs at * <;> simp only [beq_iff_eq] at h <;> simp [val, h] <;> omega

private lemma paired_sound {k : ℕ} {l : List V} (h : paired k l = true) (v : V) (n : ℕ) :
    ((l.map (val v)).count n) % 2 = 0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons a as => simp [paired] at h
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [paired, Bool.and_eq_true, List.contains_iff_mem] at h
      have he := ((List.perm_cons_erase h.1).map (val v)).count_eq n
      have hrec := ih h.2
      rw [List.map_cons, List.count_cons, he, List.map_cons, List.count_cons]
      split <;> omega

/-- On the open-closed interval from m to c, the old pair count is
odd precisely at c. The filter can keep extra forms without harm. -/
private lemma odd_sound {xs : List V} {m c v : V} (hv : Pos v)
    (h : nextOdd xs m c = true) (n : ℕ) (hm : val v m < n) (hc : n ≤ val v c) :
    (((sums xs).map (val v)).count n + if val v c = n then 1 else 0) % 2 = 0 := by
  simp only [nextOdd, Bool.and_eq_true] at h
  have he : (((sums xs).filter (window m c)).map (val v)).count n =
      ((sums xs).map (val v)).count n := by
    simp only [List.count_eq_countP, List.countP_map, List.countP_filter, Function.comp_def]
    apply List.countP_congr
    intro x _
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨And.left, fun hx => ⟨hx,?_⟩⟩
    simp only [window, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · cases eq : below x m
      · rfl
      · have := below_sound v eq
        omega
    · cases eq : less c x
      · rfl
      · have := less_sound hv eq
        omega
  have hp := paired_sound h.2 v n
  simpa only [List.map_cons, List.count_cons, beq_iff_eq, he] using hp

private lemma quiet_sound {xs : List V} {m : V} (h : quiet xs m = true)
    (v : V) (n : ℕ) (hn : val v m < n) : ((sums xs).map (val v)).count n = 0 := by
  simp only [quiet, Bool.and_eq_true, List.all_eq_true] at h
  apply List.count_eq_zero.mpr
  intro hx
  obtain ⟨x,hin,rfl⟩ := List.mem_map.mp hx
  exact hn.not_ge (below_sound v (h.2 x hin))

/-- Unordered pairs from a decreasing list, including the diagonal. -/
private def positivePairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x :: xs).map (fun y => (y,x)) ++ positivePairs xs

private lemma positivePairs_spec {xs : List ℕ} (h : xs.Pairwise (· > ·)) :
    (positivePairs xs).Nodup ∧
    ∀ p : ℕ × ℕ, p ∈ positivePairs xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≤ p.2 := by
  induction xs with
  | nil => simp [positivePairs]
  | cons a xs ih =>
    have hd := h.nodup
    obtain ⟨ha, hxs⟩ := List.pairwise_cons.mp h
    obtain ⟨hnd, hm⟩ := ih hxs
    constructor
    · rw [positivePairs, List.nodup_append]
      refine ⟨hd.map (fun _ _ he => congrArg Prod.fst he), hnd, ?_⟩
      rintro p hp q hq rfl
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
      exact (lt_irrefl a) (ha a ((hm _).mp hq).2.1)
    · rintro ⟨x,y⟩
      rw [positivePairs, List.mem_append, hm]
      constructor
      · rintro (hp | ⟨hx,hy,hxy⟩)
        · obtain ⟨t,ht,he⟩ := List.mem_map.mp hp
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          refine ⟨ht, List.mem_cons_self, ?_⟩
          rcases List.mem_cons.mp ht with rfl | h'
          · exact le_rfl
          · exact (ha _ h').le
        · exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy⟩
      · rintro ⟨hx,hy,hxy⟩
        change x ≤ y at hxy
        rcases List.mem_cons.mp hy with hya | hy
        · left
          exact List.mem_map.mpr ⟨x,hx,Prod.ext rfl hya.symm⟩
        · right
          refine ⟨?_, hy, hxy⟩
          rcases List.mem_cons.mp hx with hxa | hx
          · change x = a at hxa
            exact ((ha y hy).not_ge (hxa ▸ hxy)).elim
          · exact hx

private lemma sums_pairs (v : V) (xs : List V) :
    (sums xs).map (val v) =
    (positivePairs (xs.map (val v))).map (fun p => p.1 + p.2) := by
  have he (x y : V) : val v (add x y) = val v y + val v x := by
    simp only [val,add,Nat.mul_add]
    omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sums,List.map_append,ih,List.map_cons,positivePairs,List.map_map,
      Function.comp_def,he]

private lemma count_known {A : Set ℕ} {v : V} {xs : List V} {m : ℕ}
    (hc : Covers A (xs.map (val v)) m) (n : ℕ) :
    ((sums xs).map (val v)).count n =
      ((Icc 1 (n / 2)).filter
        (fun a => a ∈ xs.map (val v) ∧ n - a ∈ xs.map (val v))).card := by
  obtain ⟨hnd,hm⟩ := positivePairs_spec hc.1
  rw [sums_pairs,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    simp only [List.mem_toFinset,List.mem_filter,hm,Function.comp_apply,beq_iff_eq] at hp
    obtain ⟨⟨hx,hy,hle⟩,he⟩ := hp
    have hpos := ((hc.2 x).mp hx).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,by omega⟩,hx,by rwa [show n-x=y by omega]⟩
  · rintro ⟨x,y⟩ hp ⟨u,w⟩ hq h
    simp only [List.mem_toFinset,List.mem_filter,Function.comp_apply,beq_iff_eq] at hp hq
    change x = u at h
    exact Prod.ext h (show y=w by omega)
  · intro x hx
    obtain ⟨hi,hx,hy⟩ := mem_filter.mp hx
    obtain ⟨_,hle⟩ := mem_Icc.mp hi
    refine ⟨(x,n-x), ?_, rfl⟩
    simp only [List.mem_toFinset,List.mem_filter,hm,Function.comp_apply,beq_iff_eq]
    exact ⟨⟨hx,hy,by omega⟩,by omega⟩

lemma count_le {A : Set ℕ} (h0 : 0 ∈ A) {v : V} {xs : List V} {m : ℕ}
    (hc : Covers A (xs.map (val v)) m) (n : ℕ) :
    ((sums xs).map (val v)).count n + (if n ∈ A then 1 else 0) ≤ r A n := by
  rw [OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.rep A h0, count_known hc]
  refine Nat.add_le_add_right (card_le_card ?_) _
  intro x hx
  obtain ⟨hi,hx,hy⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi,((hc.2 _).mp hx).1,((hc.2 _).mp hy).1⟩

lemma count_eq {A : Set ℕ} (h0 : 0 ∈ A) {v : V} {xs : List V} {m : ℕ}
    (hc : Covers A (xs.map (val v)) m) {z : ℕ} (hz : ∀ x ∈ A, m < x → x < z → False)
    (n : ℕ) (hn : n ≤ z) :
    r A n = ((sums xs).map (val v)).count n + (if n ∈ A then 1 else 0) := by
  refine le_antisymm ?_ (count_le h0 hc n)
  rw [OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.rep A h0, count_known hc]
  refine Nat.add_le_add_right (card_le_card ?_) _
  intro x hx
  obtain ⟨hi,hx,hy⟩ := mem_filter.mp hx
  obtain ⟨hxpos,hle⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨hi,
    (hc.2 _).mpr ⟨hx,hxpos,le_of_not_gt (fun h => hz _ hx h (by omega))⟩,
    (hc.2 _).mpr ⟨hy,by omega,le_of_not_gt (fun h => hz _ hy h (by omega))⟩⟩

/-- The next mark exists while fewer than fourteen have been recorded. -/
private lemma next_mark {A : Set ℕ} {N m : ℕ} {xs : List ℕ}
    (hA : 14 ≤ ((Icc 1 N).filter (fun x => x ∈ A)).card)
    (hc : Covers A xs m) (hl : xs.length < 14) :
    ∃ z ∈ A, m < z ∧ z ≤ N ∧ ∀ x ∈ A, m < x → x < z → False := by
  let S := (Ioc m N).filter (fun i => i ∈ A)
  have hs : S.Nonempty := by
    obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_lt_of_le (lt_of_le_of_lt xs.toFinset_card_le hl) hA)
    obtain ⟨hi,ha⟩ := mem_filter.mp hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp hi
    have hm : m < x := lt_of_not_ge fun h => hout
      (List.mem_toFinset.mpr ((hc.2 _).mpr ⟨ha,hx1,h⟩))
    exact ⟨x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,hxN⟩,ha⟩⟩
  obtain ⟨hi,ha⟩ := mem_filter.mp (min'_mem S hs)
  obtain ⟨hm,hN⟩ := mem_Ioc.mp hi
  refine ⟨S.min' hs,ha,hm,hN,?_⟩
  intro x hx hmx hxz
  exact hxz.not_ge (min'_le _ x (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmx,hxz.le.trans hN⟩,hx⟩))

private lemma covers_add {A : Set ℕ} {xs : List ℕ} {m z : ℕ} (hc : Covers A xs m)
    (hz : z ∈ A) (hm : m < z) (he : ∀ x ∈ A, m < x → x < z → False) :
    Covers A (z :: xs) z := by
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => lt_of_le_of_lt ((hc.2 x).mp hx).2.2 hm,hc.1⟩,?_⟩
  intro x
  rw [List.mem_cons, hc.2]
  constructor
  · rintro (rfl | ⟨hx,hp,hle⟩)
    · exact ⟨hz,by omega,le_rfl⟩
    · exact ⟨hx,hp,hle.trans hm.le⟩
  · rintro ⟨hx,hp,hle⟩
    rcases hle.eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx,hp,le_of_not_gt (fun ht => he x hx ht h)⟩

private lemma covers_skip {A : Set ℕ} {xs : List ℕ} {m z c : ℕ} (hc : Covers A xs m)
    (he : ∀ x ∈ A, m < x → x < z → False) (hm : m < c) (hz : c < z) :
    Covers A xs c := by
  refine ⟨hc.1,?_⟩
  intro x
  rw [hc.2]
  exact ⟨fun ⟨hx,hp,hl⟩ => ⟨hx,hp,hl.trans hm.le⟩,
    fun ⟨hx,hp,hl⟩ => ⟨hx,hp,le_of_not_gt fun h => he x hx h (lt_of_le_of_lt hl hz)⟩⟩

private lemma budget_mono {A : Set ℕ} {N m c b : ℕ} (hb : budget A N m b) (h : m < c) :
    budget A N c b := by
  unfold budget at *
  refine le_trans (card_le_card ?_) hb
  intro i hi
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  obtain ⟨hc,hn⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.trans hc,hn⟩,hr⟩

private lemma spend {A : Set ℕ} {N m c b : ℕ} (hb : budget A N m b) (h : m < c)
    (hn : c ≤ N) (hr : r A c = 1) : 0 < b ∧ budget A N c (b-1) := by
  have ht : (Ioc c N).filter (fun i => r A i = 1) ⊂ (Ioc m N).filter (fun i => r A i = 1) := by
    constructor
    · intro i hi
      obtain ⟨hi,hu⟩ := mem_filter.mp hi
      obtain ⟨hc,hn'⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.trans hc,hn'⟩,hu⟩
    · intro hh
      exact (lt_irrefl c) (mem_Ioc.mp (mem_filter.mp
        (hh (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hn⟩,hr⟩))).1).1
  have := card_lt_card ht
  unfold budget at *
  omega

/-- A fresh mark is a singleton and the new free coordinate records its gap. -/
private def Early (A : Set ℕ) (N : ℕ) (v : V) (xs : List V) (m : V) (b : ℕ)
    (u : Option V) : Prop :=
  0 < b ∧ ∃ z, val v m < z ∧ Covers A (z :: xs.map (val v)) z ∧
    budget A N z (b-1) ∧ ∀ c, u = some c → z < val v c

private lemma fill_state {A : Set ℕ} {N : ℕ} {v : V} {xs : List V} {m : V} {b : ℕ}
    {u : Option V} (hv : Pos v) (hf : freshOK xs m b u = true)
    (he : Early A N v xs m b u) :
    ∃ w, State A N w (gap b m :: xs) (gap b m) (b-1) u := by
  obtain ⟨_,z,hz,hcov,hb,hu⟩ := he
  simp only [freshOK, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at hf
  let k := z - val v m
  have hm : val (fill b v k) (gap b m) = z := by
    rw [(fill_eval v k hf.1.1).2, Nat.add_sub_of_le hz.le]
  have hx : xs.map (val (fill b v k)) = xs.map (val v) :=
    List.map_congr_left fun x h => (fill_eval v k (hf.1.2 x h)).1
  refine ⟨fill b v k, fill_pos b hv (Nat.sub_pos_of_lt hz),?_,?_,?_⟩
  · rw [List.map_cons, hx, hm]
    exact hcov
  · rw [hm]
    exact hb
  · intro c hc
    rw [hm, (fill_eval v k (hf.2 c hc)).1]
    exact hu c hc

private lemma overflow_false {A : Set ℕ} {v : V} {xs : List V} {m : ℕ} {x : V}
    (h0 : 0 ∈ A) (hcap : ∀ n, r A n ≤ 2) (hs : Covers A (xs.map (val v)) m)
    (h : overflow xs x = true) : False := by
  have hu := (count_le h0 hs (val v x)).trans (hcap _)
  have hcnt : (sums xs).count x ≤ ((sums xs).map (val v)).count (val v x) :=
    List.count_le_count_map
  simp only [overflow, decide_eq_true_eq, List.contains_iff_mem] at h
  by_cases hx : x ∈ xs
  · have hm := ((hs.2 _).mp (List.mem_map.mpr ⟨x,hx,rfl⟩)).1
    rw [if_pos hx] at h
    rw [if_pos hm] at hu
    omega
  · rw [if_neg hx] at h
    omega

private lemma advance_quiet {A : Set ℕ} {N : ℕ} {v : V} {xs : List V} {m : V} {b : ℕ}
    {u : Option V} (h0 : 0 ∈ A)
    (hA : 14 ≤ ((Icc 1 N).filter (fun x => x ∈ A)).card)
    (hs : State A N v xs m b u) (hq : quiet xs m = true) :
    Early A N v xs m b none := by
  obtain ⟨_,hcov,hb,_⟩ := hs
  have ht := hq
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨z,hz,hgt,hN,he⟩ := next_mark hA hcov (by rw [List.length_map]; exact ht.1)
  have hr := count_eq h0 hcov he z le_rfl
  rw [if_pos hz, quiet_sound hq v z hgt, Nat.zero_add] at hr
  obtain ⟨hp,hn⟩ := spend hb hgt hN hr
  exact ⟨hp,z,hgt,covers_add hcov hz hgt he,hn,by simp⟩

private lemma advance {A : Set ℕ} {N : ℕ} {v : V} {xs : List V} {m : V} {b : ℕ}
    {u : Option V} {c : V} (h0 : 0 ∈ A) (cap : ∀ n, r A n ≤ 2)
    (hA : 14 ≤ ((Icc 1 N).filter (fun x => x ∈ A)).card)
    (hs : State A N v xs m b u) (hc : nextOdd xs m c = true) :
    State A N v (c :: xs) c b none ∨
    (0 < b ∧ State A N v xs c (b-1) none) ∨ Early A N v xs m b (some c) := by
  obtain ⟨hv,hcov,hb,_⟩ := hs
  have htest := hc
  simp only [nextOdd, Bool.and_eq_true, decide_eq_true_eq] at htest
  have hm := less_sound hv htest.1.2
  obtain ⟨z,hz,hgt,hN,he⟩ := next_mark hA hcov (by rw [List.length_map]; exact htest.1.1)
  rcases lt_trichotomy z (val v c) with h | h | h
  · have hr : r A z = 1 := by
      have hp := odd_sound hv hc z hgt h.le
      rw [if_neg h.ne'] at hp
      have eq := count_eq h0 hcov he z le_rfl
      rw [if_pos hz] at eq
      have := cap z
      omega
    obtain ⟨hp,hn⟩ := spend hb hgt hN hr
    refine Or.inr (Or.inr ⟨hp,z,hgt,covers_add hcov hz hgt he,hn,?_⟩)
    rintro _ h'
    cases h'
    exact h
  · subst z
    exact Or.inl ⟨hv,by rw [List.map_cons]; exact covers_add hcov hz hm he,
      budget_mono hb hm,by simp⟩
  · have hr : r A (val v c) = 1 := by
      have hp := odd_sound hv hc (val v c) hm le_rfl
      rw [if_pos rfl] at hp
      have eq := count_eq h0 hcov he (val v c) h.le
      rw [if_neg (fun hx => he _ hx hm h)] at eq
      have := cap (val v c)
      omega
    obtain ⟨hp,hn⟩ := spend hb hm (h.le.trans hN) hr
    exact Or.inr (Or.inl ⟨hp,hv,covers_skip hcov he hm h,hn,by simp⟩)

/-- Every accepted subtree excludes its input state, for any positive
integer values of the current coordinates. -/
private theorem sound {A : Set ℕ} {N : ℕ} (h0 : 0 ∈ A) (cap : ∀ n, r A n ≤ 2)
    (hA : 14 ≤ ((Icc 1 N).filter (fun x => x ∈ A)).card)
    (t : Tree) {v : V} {xs : List V} {m : V} {b : ℕ} {u : Option V}
    (ok : check t xs m b u = true) (hs : State A N v xs m b u) : False := by
  induction t generalizing v xs m b u with
  | hit x =>
    rw [check] at ok
    exact overflow_false h0 cap hs.2.1 ok
  | out =>
    rw [check, Option.any_eq_true] at ok
    obtain ⟨c,hc,hl⟩ := ok
    exact (hs.2.2.2 c hc).not_ge (below_sound v hl)
  | cut i p q r ihp ihq ihr =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨d,w,h⟩ := moved_state hs i
    cases d with
    | gt => exact ihp ok.1.1 h
    | eq => exact ihq ok.1.2 h
    | lt => exact ihr ok.2 h
  | step c p q r ihp ihq ihr =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨hc,hf⟩,hp⟩,hq⟩,hr⟩ := ok
    rcases advance h0 cap hA hs hc with h | ⟨_,h⟩ | early
    · exact ihp hp h
    · exact ihq hq h
    · obtain ⟨w,hw⟩ := fill_state hs.1 hf early
      exact ihr hr hw
  | force c p ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl,hc⟩,hp⟩ := ok
    rcases advance h0 cap hA hs hc with h | ⟨h,_⟩ | ⟨h,_⟩
    · exact ih hp h
    · exact (lt_irrefl 0) h
    · exact (lt_irrefl 0) h
  | fresh p ih =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨w,hw⟩ := fill_state hs.1 ok.1.2 (advance_quiet h0 hA hs ok.1.1)
    exact ih ok.2 hw
  | stop =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
    have := (advance_quiet h0 hA hs ok.2).1
    omega

private theorem finish (t : Tree) (h : check t [] (0,0,0) 3 none = true) :
    OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H1 := by
  intro A h0 hcap N hA
  by_contra! hfew
  apply sound h0 hcap hA t (v := (1,1,1)) h
  refine ⟨by unfold Pos; decide,?_,?_,by simp⟩
  · simp [Covers, val]
    exact fun _ _ hx => ne_of_gt hx
  · have he : Ioc 0 N = Icc 1 N := by ext; simp; omega
    simp only [budget, val, Nat.mul_zero, Nat.zero_add, he]
    omega

private theorem cut_ok {xs : List V} {m : V} {b : Nat} {u : Option V} {p q r : Tree}
    (i : Ax)
    (hp : check p (xs.map (move i .gt)) (move i .gt m) b (u.map (move i .gt)) = true)
    (hq : check q (xs.map (move i .eq)) (move i .eq m) b (u.map (move i .eq)) = true)
    (hr : check r (xs.map (move i .lt)) (move i .lt m) b (u.map (move i .lt)) = true) :
    check (.cut i p q r) xs m b u = true := by
  rw [check, hp, hq, hr]
  rfl

private theorem step_ok {xs : List V} {m : V} {b : Nat} {u : Option V} {p q r : Tree}
    (c : V) (h : (nextOdd xs m c && freshOK xs m b (some c)) = true)
    (hp : check p (c :: xs) c b none = true)
    (hq : check q xs c (b-1) none = true)
    (hr : check r (gap b m :: xs) (gap b m) (b-1) (some c) = true) :
    check (.step c p q r) xs m b u = true := by
  rw [check, h, hp, hq, hr]
  rfl

private theorem force_ok {xs : List V} {m : V} {u : Option V} {p : Tree}
    (c : V) (h : nextOdd xs m c = true) (hp : check p (c :: xs) c 0 none = true) :
    check (.force c p) xs m 0 u = true := by
  rw [check, h, hp]
  rfl

private theorem fresh_ok {xs : List V} {m : V} {b : Nat} {u : Option V} {p : Tree}
    (h : (quiet xs m && freshOK xs m b none) = true)
    (hp : check p (gap b m :: xs) (gap b m) (b-1) none = true) :
    check (.fresh p) xs m b u = true := by
  rw [check, h, hp]
  rfl

/- The certificate is split into small subtrees so kernel reduction is local.
Each leaf of the block decomposition is checked by reflexivity. The four
lemmas above combine the results without rechecking the descendants. -/

private def naaaaaa : Tree := .hit (10,0,0)
set_option maxHeartbeats 800000 in
private theorem hnaaaaaa : check naaaaaa [(9,0,0),(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (9,0,0) 2 none = true := rfl

private def naaaaaba : Tree := .step (13,0,0) (.hit (14,0,0)) (.force (15,0,0) (.force (16,0,0) (.hit (17,0,0)))) (.cut .xz (.force (13,0,13) (.hit (14,0,14))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaaaaaba : check naaaaaba [(12,0,0),(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (12,0,0) 1 none = true := rfl

private def naaaaabb : Tree := .force (14,0,0) (.force (15,0,0) (.force (18,0,0) (.force (22,0,0) (.force (24,0,0) (.hit (25,0,0))))))
set_option maxHeartbeats 800000 in
private theorem hnaaaaabb : check naaaaabb [(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (12,0,0) 0 none = true := rfl

private def naaaaabc : Tree := .cut .xz (.force (10,0,11) (.force (12,0,12) (.force (13,0,13) (.hit (14,0,14))))) (.hit (0,0,10)) (.cut .xz (.force (11,0,12) (.force (12,0,12) (.force (13,0,13) (.hit (14,0,14))))) (.force (0,0,13) (.hit (0,0,14))) (.cut .xz (.force (12,0,12) (.force (12,0,13) (.force (13,0,13) (.hit (14,0,14))))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaaaaabc : check naaaaabc [(9,0,1),(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (9,0,1) 0 (some (12,0,0)) = true := rfl

private def naaaaab : Tree := .step (12,0,0) naaaaaba naaaaabb naaaaabc
set_option maxHeartbeats 800000 in
private theorem hnaaaaab : check naaaaab [(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (9,0,0) 1 none = true := step_ok (12,0,0) rfl hnaaaaaba hnaaaaabb hnaaaaabc

private def naaaaac0 : Tree := .step (8,9,0) (.step (9,9,0) (.hit (10,10,0)) (.force (11,12,0) (.force (12,12,0) (.force (13,13,0) (.hit (14,14,0))))) (.cut .xz (.force (9,9,9) (.hit (10,10,10))) (.out) (.out))) (.force (9,9,0) (.hit (10,10,0))) (.cut .xz (.force (8,9,8) (.force (8,9,9) (.force (9,9,9) (.hit (10,10,10))))) (.hit (0,8,8)) (.cut .yz (.force (8,9,9) (.force (9,9,9) (.hit (10,10,10)))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaaaaac0 : check naaaaac0 [(7,8,0),(7,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,8,0) 1 (some (9,9,0)) = true := rfl

private def naaaaac1 : Tree := .hit (0,8,0)
set_option maxHeartbeats 800000 in
private theorem hnaaaaac1 : check naaaaac1 [(0,8,0),(0,7,0),(0,5,0),(0,3,0),(0,2,0),(0,1,0)] (0,8,0) 1 (some (0,9,0)) = true := rfl

private def naaaaac2 : Tree := .cut .xy (.step (9,9,0) (.hit (10,10,0)) (.force (9,10,0) (.force (12,12,0) (.force (12,13,0) (.force (13,13,0) (.hit (14,14,0)))))) (.cut .xz (.force (9,9,9) (.hit (10,10,10))) (.out) (.out))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaaaac2 : check naaaaac2 [(8,1,0),(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (8,1,0) 1 (some (9,0,0)) = true := rfl

private def naaaaac : Tree := .cut .xy naaaaac0 naaaaac1 naaaaac2
set_option maxHeartbeats 800000 in
private theorem hnaaaaac : check naaaaac [(7,1,0),(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,1,0) 1 (some (9,0,0)) = true := cut_ok .xy hnaaaaac0 hnaaaaac1 hnaaaaac2

private def naaaaa : Tree := .step (9,0,0) naaaaaa naaaaab naaaaac
set_option maxHeartbeats 800000 in
private theorem hnaaaaa : check naaaaa [(7,0,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,0,0) 2 none = true := step_ok (9,0,0) rfl hnaaaaaa hnaaaaab hnaaaaac

private def naaaab : Tree := .step (8,0,0) (.step (9,0,0) (.hit (10,0,0)) (.force (11,0,0) (.force (12,0,0) (.hit (13,0,0)))) (.cut .xz (.force (9,0,9) (.hit (10,0,10))) (.out) (.out))) (.force (10,0,0) (.force (11,0,0) (.force (14,0,0) (.force (17,0,0) (.force (18,0,0) (.hit (19,0,0))))))) (.cut .xz (.force (8,0,8) (.force (8,0,9) (.force (9,0,9) (.hit (10,0,10))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaaaab : check naaaab [(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,0,0) 1 none = true := rfl

private def naaaac0aa : Tree := .step (9,9,0) (.hit (10,10,0)) (.force (9,10,0) (.force (10,12,0) (.force (12,12,0) (.force (13,13,0) (.hit (14,14,0)))))) (.cut .xz (.force (8,8,9) (.force (9,9,9) (.hit (10,10,10)))) (.force (0,8,9) (.hit (0,14,14))) (.cut .yz (.force (9,8,9) (.force (9,9,9) (.hit (10,10,10)))) (.hit (8,0,8)) (.cut .xz (.force (9,9,9) (.hit (10,10,10))) (.force (0,9,9) (.hit (0,10,10))) (.cut .yz (.force (9,9,9) (.hit (10,10,10))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnaaaac0aa : check naaaac0aa [(7,7,0),(6,7,0),(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 1 none = true := rfl

private def naaaac0ab : Tree := .force (8,8,0) (.force (9,9,0) (.hit (10,10,0)))
set_option maxHeartbeats 800000 in
private theorem hnaaaac0ab : check naaaac0ab [(6,7,0),(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 0 none = true := rfl

private def naaaac0ac : Tree := .cut .xz (.force (7,7,7) (.force (7,8,8) (.force (9,9,9) (.hit (10,10,10))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaaac0ac : check naaaac0ac [(6,7,1),(6,7,0),(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,7,1) 0 (some (7,7,0)) = true := rfl

private def naaaac0a : Tree := .step (7,7,0) naaaac0aa naaaac0ab naaaac0ac
set_option maxHeartbeats 800000 in
private theorem hnaaaac0a : check naaaac0a [(6,7,0),(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,7,0) 1 none = true := step_ok (7,7,0) rfl hnaaaac0aa hnaaaac0ab hnaaaac0ac

private def naaaac0b : Tree := .force (7,7,0) (.force (7,8,0) (.force (9,9,0) (.hit (10,10,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaaac0b : check naaaac0b [(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,7,0) 0 none = true := rfl

private def naaaac0c : Tree := .cut .xz (.force (6,7,6) (.force (6,7,7) (.force (7,7,7) (.force (9,9,9) (.hit (10,10,10)))))) (.hit (0,6,6)) (.cut .yz (.force (6,7,7) (.force (7,7,7) (.force (7,7,8) (.force (9,9,9) (.hit (10,10,10)))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaaaac0c : check naaaac0c [(5,6,1),(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,6,1) 0 (some (6,7,0)) = true := rfl

private def naaaac0 : Tree := .step (6,7,0) naaaac0a naaaac0b naaaac0c
set_option maxHeartbeats 800000 in
private theorem hnaaaac0 : check naaaac0 [(5,6,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,6,0) 1 (some (7,7,0)) = true := step_ok (6,7,0) rfl hnaaaac0a hnaaaac0b hnaaaac0c

private def naaaac1 : Tree := .hit (0,6,0)
set_option maxHeartbeats 800000 in
private theorem hnaaaac1 : check naaaac1 [(0,6,0),(0,5,0),(0,3,0),(0,2,0),(0,1,0)] (0,6,0) 1 (some (0,7,0)) = true := rfl

private def naaaac20aa : Tree := .step (9,9,0) (.hit (10,10,0)) (.force (10,11,0) (.force (12,12,0) (.cut .xy (.force (12,26,0) (.force (13,26,0) (.hit (14,28,0)))) (.hit (0,28,0)) (.force (26,13,0) (.hit (28,14,0)))))) (.cut .xz (.force (8,9,9) (.force (9,9,9) (.hit (10,10,10)))) (.hit (0,8,8)) (.cut .xz (.force (9,9,9) (.hit (10,10,10))) (.force (0,9,9) (.hit (0,10,10))) (.cut .yz (.force (9,9,9) (.hit (10,10,10))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnaaaac20aa : check naaaac20aa [(7,8,0),(7,7,0),(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,8,0) 1 none = true := rfl

private def naaaac20ab : Tree := .force (8,9,0) (.force (9,9,0) (.hit (10,10,0)))
set_option maxHeartbeats 800000 in
private theorem hnaaaac20ab : check naaaac20ab [(7,7,0),(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,8,0) 0 none = true := rfl

private def naaaac20ac : Tree := .cut .yz (.force (7,8,8) (.force (8,8,9) (.force (9,9,9) (.hit (10,10,10))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaaac20ac : check naaaac20ac [(7,7,1),(7,7,0),(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,1) 0 (some (7,8,0)) = true := rfl

private def naaaac20a : Tree := .step (7,8,0) naaaac20aa naaaac20ab naaaac20ac
set_option maxHeartbeats 800000 in
private theorem hnaaaac20a : check naaaac20a [(7,7,0),(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 1 none = true := step_ok (7,8,0) rfl hnaaaac20aa hnaaaac20ab hnaaaac20ac

private def naaaac20b : Tree := .force (7,8,0) (.force (8,8,0) (.force (9,9,0) (.hit (10,10,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaaac20b : check naaaac20b [(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 0 none = true := rfl

private def naaaac20c : Tree := .cut .xz (.force (7,7,7) (.force (7,8,7) (.force (7,8,8) (.force (9,9,9) (.hit (10,10,10)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaaac20c : check naaaac20c [(6,7,1),(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,7,1) 0 (some (7,7,0)) = true := rfl

private def naaaac20 : Tree := .step (7,7,0) naaaac20a naaaac20b naaaac20c
set_option maxHeartbeats 800000 in
private theorem hnaaaac20 : check naaaac20 [(6,7,0),(5,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,7,0) 1 (some (7,7,0)) = true := step_ok (7,7,0) rfl hnaaaac20a hnaaaac20b hnaaaac20c

private def naaaac21 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaaaac21 : check naaaac21 [(0,7,0),(0,5,0),(0,3,0),(0,2,0),(0,1,0)] (0,7,0) 1 (some (0,7,0)) = true := rfl

private def naaaac22 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaaaac22 : check naaaac22 [(7,1,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,1,0) 1 (some (7,0,0)) = true := rfl

private def naaaac2 : Tree := .cut .xy naaaac20 naaaac21 naaaac22
set_option maxHeartbeats 800000 in
private theorem hnaaaac2 : check naaaac2 [(6,1,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (6,1,0) 1 (some (7,0,0)) = true := cut_ok .xy hnaaaac20 hnaaaac21 hnaaaac22

private def naaaac : Tree := .cut .xy naaaac0 naaaac1 naaaac2
set_option maxHeartbeats 800000 in
private theorem hnaaaac : check naaaac [(5,1,0),(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (5,1,0) 1 (some (7,0,0)) = true := cut_ok .xy hnaaaac0 hnaaaac1 hnaaaac2

private def naaaa : Tree := .step (7,0,0) naaaaa naaaab naaaac
set_option maxHeartbeats 800000 in
private theorem hnaaaa : check naaaa [(5,0,0),(3,0,0),(2,0,0),(1,0,0)] (5,0,0) 2 none = true := step_ok (7,0,0) rfl hnaaaaa hnaaaab hnaaaac

private def naaabaa : Tree := .step (10,0,0) (.step (11,0,0) (.hit (12,0,0)) (.force (14,0,0) (.force (15,0,0) (.hit (16,0,0)))) (.cut .xz (.force (11,0,11) (.hit (12,0,12))) (.out) (.out))) (.force (12,0,0) (.force (15,0,0) (.force (16,0,0) (.hit (18,0,0))))) (.cut .xz (.force (8,0,9) (.force (10,0,10) (.force (11,0,11) (.hit (12,0,12))))) (.hit (0,0,8)) (.cut .xz (.force (9,0,10) (.force (10,0,10) (.force (11,0,11) (.hit (12,0,12))))) (.hit (0,0,9)) (.cut .xz (.force (10,0,10) (.force (10,0,11) (.force (11,0,11) (.hit (12,0,12))))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnaaabaa : check naaabaa [(7,0,0),(6,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,0,0) 1 none = true := rfl

private def naaabab : Tree := .force (8,0,0) (.force (10,0,0) (.force (13,0,0) (.hit (16,0,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaabab : check naaabab [(6,0,0),(3,0,0),(2,0,0),(1,0,0)] (7,0,0) 0 none = true := rfl

private def naaabac : Tree := .cut .xz (.force (7,0,7) (.force (7,0,8) (.force (10,0,10) (.force (10,0,11) (.hit (13,0,14)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaabac : check naaabac [(6,0,1),(6,0,0),(3,0,0),(2,0,0),(1,0,0)] (6,0,1) 0 (some (7,0,0)) = true := rfl

private def naaaba : Tree := .step (7,0,0) naaabaa naaabab naaabac
set_option maxHeartbeats 800000 in
private theorem hnaaaba : check naaaba [(6,0,0),(3,0,0),(2,0,0),(1,0,0)] (6,0,0) 1 none = true := step_ok (7,0,0) rfl hnaaabaa hnaaabab hnaaabac

private def naaabb : Tree := .stop
set_option maxHeartbeats 800000 in
private theorem hnaaabb : check naaabb [(3,0,0),(2,0,0),(1,0,0)] (6,0,0) 0 none = true := rfl

private def naaabc : Tree := .cut .xz (.force (6,0,6) (.force (6,0,7) (.force (7,0,7) (.force (9,0,10) (.hit (12,0,13)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaabc : check naaabc [(5,0,1),(3,0,0),(2,0,0),(1,0,0)] (5,0,1) 0 (some (6,0,0)) = true := rfl

private def naaab : Tree := .step (6,0,0) naaaba naaabb naaabc
set_option maxHeartbeats 800000 in
private theorem hnaaab : check naaab [(3,0,0),(2,0,0),(1,0,0)] (5,0,0) 1 none = true := step_ok (6,0,0) rfl hnaaaba hnaaabb hnaaabc

private def naaac0aa0aaa : Tree := .step (9,18,0) (.hit (10,20,0)) (.force (9,20,0) (.hit (11,24,0))) (.cut .yz (.force (8,17,18) (.force (9,18,18) (.hit (10,20,20)))) (.hit (7,0,16)) (.cut .xz (.force (8,18,9) (.force (9,18,9) (.hit (10,20,10)))) (.hit (0,16,8)) (.cut .yz (.force (9,18,18) (.hit (10,20,20))) (.hit (8,0,17)) (.cut .xz (.force (9,18,9) (.hit (10,20,10))) (.force (0,18,9) (.hit (0,20,10))) (.cut .yz (.force (9,18,18) (.hit (10,20,20))) (.out) (.out))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0aaa : check naaac0aa0aaa [(7,15,0),(7,14,0),(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (7,15,0) 1 none = true := rfl

private def naaac0aa0aab : Tree := .force (8,17,0) (.force (9,18,0) (.hit (10,20,0)))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0aab : check naaac0aa0aab [(7,14,0),(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (7,15,0) 0 none = true := rfl

private def naaac0aa0aac : Tree := .cut .yz (.force (7,15,15) (.force (8,16,17) (.force (9,18,18) (.hit (10,20,20))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0aac : check naaac0aa0aac [(7,14,1),(7,14,0),(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (7,14,1) 0 (some (7,15,0)) = true := rfl

private def naaac0aa0aa : Tree := .step (7,15,0) naaac0aa0aaa naaac0aa0aab naaac0aa0aac
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0aa : check naaac0aa0aa [(7,14,0),(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (7,14,0) 1 none = true := step_ok (7,15,0) rfl hnaaac0aa0aaa hnaaac0aa0aab hnaaac0aa0aac

private def naaac0aa0ab : Tree := .force (7,15,0) (.force (8,16,0) (.force (9,18,0) (.hit (10,20,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0ab : check naaac0aa0ab [(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (7,14,0) 0 none = true := rfl

private def naaac0aa0ac : Tree := .cut .xz (.force (7,14,7) (.force (7,15,7) (.force (7,16,8) (.force (9,18,9) (.hit (10,20,10)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0ac : check naaac0aa0ac [(6,14,1),(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (6,14,1) 0 (some (7,14,0)) = true := rfl

private def naaac0aa0a : Tree := .step (7,14,0) naaac0aa0aa naaac0aa0ab naaac0aa0ac
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0a : check naaac0aa0a [(6,14,0),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (6,14,0) 1 none = true := step_ok (7,14,0) rfl hnaaac0aa0aa hnaaac0aa0ab hnaaac0aa0ac

private def naaac0aa0b : Tree := .force (7,14,0) (.force (7,15,0) (.force (7,16,0) (.force (9,18,0) (.hit (10,20,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0b : check naaac0aa0b [(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (6,14,0) 0 none = true := rfl

private def naaac0aa0c0 : Tree := .force (6,12,13) (.force (6,14,14) (.force (7,14,14) (.force (7,15,15) (.force (8,17,18) (.hit (9,19,20))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c0 : check naaac0aa0c0 [(5,10,11),(5,10,10),(4,9,9),(3,7,7),(3,6,6),(2,4,4),(1,2,2)] (5,10,11) 0 (some (6,14,14)) = true := rfl

private def naaac0aa0c1 : Tree := .hit (5,0,11)
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c1 : check naaac0aa0c1 [(5,0,11),(5,0,10),(4,0,9),(3,0,7),(3,0,6),(2,0,4),(1,0,2)] (5,0,11) 0 (some (6,0,14)) = true := rfl

private def naaac0aa0c20 : Tree := .force (6,13,14) (.force (6,14,14) (.force (7,14,14) (.force (7,15,15) (.cut .xz (.force (8,18,27) (.hit (9,20,30))) (.hit (0,20,30)) (.force (27,18,18) (.hit (30,20,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c20 : check naaac0aa0c20 [(5,11,12),(5,10,10),(4,9,9),(3,7,7),(3,6,6),(2,4,4),(1,2,2)] (5,11,12) 0 (some (6,14,14)) = true := rfl

private def naaac0aa0c21 : Tree := .force (7,0,14) (.force (7,0,15) (.cut .xz (.force (8,0,27) (.force (9,0,27) (.hit (10,0,30)))) (.hit (0,0,30)) (.force (27,0,18) (.hit (30,0,20)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c21 : check naaac0aa0c21 [(5,0,12),(5,0,10),(4,0,9),(3,0,7),(3,0,6),(2,0,4),(1,0,2)] (5,0,12) 0 (some (6,0,14)) = true := rfl

private def naaac0aa0c220 : Tree := .force (6,14,14) (.cut .xz (.force (6,14,21) (.force (7,14,21) (.force (7,15,22) (.cut .xy (.cut .xz (.force (8,27,36) (.hit (9,30,40))) (.hit (0,30,40)) (.force (36,27,27) (.hit (40,30,30)))) (.hit (0,30,30)) (.force (27,18,27) (.hit (30,20,30))))))) (.hit (0,12,18)) (.force (21,14,14) (.force (21,14,15) (.force (22,15,15) (.force (27,18,18) (.hit (30,20,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c220 : check naaac0aa0c220 [(5,12,13),(5,10,10),(4,9,9),(3,7,7),(3,6,6),(2,4,4),(1,2,2)] (5,12,13) 0 (some (6,14,14)) = true := rfl

private def naaac0aa0c221 : Tree := .force (6,0,14) (.cut .xz (.force (6,0,21) (.force (7,0,21) (.force (7,0,22) (.cut .xz (.force (8,0,36) (.hit (9,0,40))) (.hit (0,0,40)) (.force (36,0,27) (.hit (40,0,30))))))) (.hit (0,0,18)) (.force (21,0,14) (.force (21,0,15) (.force (22,0,15) (.force (27,0,18) (.hit (30,0,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c221 : check naaac0aa0c221 [(5,0,13),(5,0,10),(4,0,9),(3,0,7),(3,0,6),(2,0,4),(1,0,2)] (5,0,13) 0 (some (6,0,14)) = true := rfl

private def naaac0aa0c222 : Tree := .cut .xz (.force (6,14,6) (.cut .xy (.force (6,21,7) (.force (7,21,7) (.force (7,22,7) (.cut .xy (.force (8,36,9) (.hit (9,40,10))) (.hit (0,40,10)) (.force (36,27,9) (.hit (40,30,10))))))) (.hit (0,18,6)) (.force (21,14,7) (.force (21,15,7) (.force (22,15,7) (.force (27,18,9) (.hit (30,20,10)))))))) (.hit (0,13,6)) (.cut .yz (.force (6,14,14) (.force (7,14,14) (.force (7,15,15) (.force (7,15,16) (.force (9,18,18) (.hit (10,20,20))))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c222 : check naaac0aa0c222 [(5,13,1),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (5,13,1) 0 (some (6,14,0)) = true := rfl

private def naaac0aa0c22 : Tree := .cut .yz naaac0aa0c220 naaac0aa0c221 naaac0aa0c222
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c22 : check naaac0aa0c22 [(5,12,1),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (5,12,1) 0 (some (6,14,0)) = true := cut_ok .yz hnaaac0aa0c220 hnaaac0aa0c221 hnaaac0aa0c222

private def naaac0aa0c2 : Tree := .cut .yz naaac0aa0c20 naaac0aa0c21 naaac0aa0c22
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c2 : check naaac0aa0c2 [(5,11,1),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (5,11,1) 0 (some (6,14,0)) = true := cut_ok .yz hnaaac0aa0c20 hnaaac0aa0c21 hnaaac0aa0c22

private def naaac0aa0c : Tree := .cut .yz naaac0aa0c0 naaac0aa0c1 naaac0aa0c2
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0c : check naaac0aa0c [(5,10,1),(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (5,10,1) 0 (some (6,14,0)) = true := cut_ok .yz hnaaac0aa0c0 hnaaac0aa0c1 hnaaac0aa0c2

private def naaac0aa0 : Tree := .step (6,14,0) naaac0aa0a naaac0aa0b naaac0aa0c
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa0 : check naaac0aa0 [(5,10,0),(4,9,0),(3,7,0),(3,6,0),(2,4,0),(1,2,0)] (5,10,0) 1 none = true := step_ok (6,14,0) rfl hnaaac0aa0a hnaaac0aa0b hnaaac0aa0c

private def naaac0aa1aa : Tree := .step (0,21,0) (.hit (0,25,0)) (.force (0,27,0) (.force (0,28,0) (.force (0,29,0) (.hit (0,33,0))))) (.cut .yz (.force (0,20,21) (.force (0,21,21) (.hit (0,25,25)))) (.hit (0,0,19)) (.cut .yz (.force (0,21,21) (.hit (0,25,25))) (.hit (0,0,20)) (.cut .yz (.force (0,21,21) (.hit (0,25,25))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1aa : check naaac0aa1aa [(0,18,0),(0,15,0),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,18,0) 1 none = true := rfl

private def naaac0aa1ab : Tree := .force (0,20,0) (.force (0,21,0) (.hit (0,30,0)))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1ab : check naaac0aa1ab [(0,15,0),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,18,0) 0 none = true := rfl

private def naaac0aa1ac : Tree := .cut .yz (.force (0,17,18) (.force (0,18,18) (.force (0,21,21) (.hit (0,25,25))))) (.hit (0,0,16)) (.cut .yz (.force (0,18,18) (.force (0,18,19) (.force (0,21,21) (.hit (0,25,25))))) (.hit (0,0,17)) (.cut .yz (.force (0,18,18) (.force (0,19,20) (.force (0,21,21) (.hit (0,25,25))))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1ac : check naaac0aa1ac [(0,15,1),(0,15,0),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,15,1) 0 (some (0,18,0)) = true := rfl

private def naaac0aa1a : Tree := .step (0,18,0) naaac0aa1aa naaac0aa1ab naaac0aa1ac
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1a : check naaac0aa1a [(0,15,0),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,15,0) 1 none = true := step_ok (0,18,0) rfl hnaaac0aa1aa hnaaac0aa1ab hnaaac0aa1ac

private def naaac0aa1b : Tree := .force (0,17,0) (.force (0,18,0) (.force (0,21,0) (.hit (0,27,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1b : check naaac0aa1b [(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,15,0) 0 none = true := rfl

private def naaac0aa1c : Tree := .cut .yz (.force (0,12,13) (.force (0,15,15) (.force (0,17,18) (.hit (0,19,20))))) (.hit (0,0,11)) (.cut .yz (.force (0,13,14) (.force (0,15,15) (.force (0,18,18) (.force (0,18,19) (.hit (0,20,21)))))) (.hit (0,0,12)) (.cut .yz (.force (0,14,15) (.force (0,15,15) (.force (0,18,18) (.force (0,19,20) (.hit (0,21,22)))))) (.hit (0,0,13)) (.cut .yz (.force (0,15,15) (.force (0,15,16) (.force (0,18,18) (.force (0,20,21) (.hit (0,22,23)))))) (.hit (0,0,14)) (.cut .yz (.force (0,15,15) (.force (0,16,17) (.force (0,18,18) (.force (0,21,21) (.hit (0,25,25)))))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1c : check naaac0aa1c [(0,10,1),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,10,1) 0 (some (0,15,0)) = true := rfl

private def naaac0aa1 : Tree := .step (0,15,0) naaac0aa1a naaac0aa1b naaac0aa1c
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa1 : check naaac0aa1 [(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,4,0),(0,2,0)] (0,10,0) 1 none = true := step_ok (0,15,0) rfl hnaaac0aa1a hnaaac0aa1b hnaaac0aa1c

private def naaac0aa2aa : Tree := .step (15,8,0) (.step (18,9,0) (.hit (20,10,0)) (.force (20,11,0) (.hit (24,13,0))) (.cut .xz (.force (17,9,18) (.force (18,9,18) (.hit (20,10,20)))) (.hit (0,8,16)) (.cut .xz (.force (18,9,18) (.hit (20,10,20))) (.force (0,9,18) (.hit (0,10,20))) (.cut .xz (.force (18,9,18) (.hit (20,10,20))) (.force (0,9,18) (.hit (0,10,20))) (.cut .yz (.force (18,9,9) (.hit (20,10,10))) (.out) (.out)))))) (.force (17,9,0) (.force (18,9,0) (.hit (20,10,0)))) (.cut .xz (.force (15,8,15) (.force (16,9,17) (.force (18,9,18) (.hit (20,10,20))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2aa : check naaac0aa2aa [(14,8,0),(14,7,0),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,8,0) 1 none = true := rfl

private def naaac0aa2ab : Tree := .force (15,8,0) (.force (16,9,0) (.force (18,9,0) (.hit (20,10,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2ab : check naaac0aa2ab [(14,7,0),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,8,0) 0 none = true := rfl

private def naaac0aa2ac : Tree := .cut .yz (.force (14,8,8) (.force (15,8,8) (.force (16,8,9) (.force (18,9,9) (.hit (20,10,10)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2ac : check naaac0aa2ac [(14,7,1),(14,7,0),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,7,1) 0 (some (14,8,0)) = true := rfl

private def naaac0aa2a : Tree := .step (14,8,0) naaac0aa2aa naaac0aa2ab naaac0aa2ac
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2a : check naaac0aa2a [(14,7,0),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,7,0) 1 none = true := step_ok (14,8,0) rfl hnaaac0aa2aa hnaaac0aa2ab hnaaac0aa2ac

private def naaac0aa2b : Tree := .force (14,8,0) (.force (15,8,0) (.force (16,8,0) (.force (18,9,0) (.hit (20,10,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2b : check naaac0aa2b [(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,7,0) 0 none = true := rfl

private def naaac0aa2c0 : Tree := .force (12,6,13) (.force (14,7,14) (.force (14,8,14) (.force (15,8,15) (.force (17,9,18) (.hit (19,10,20))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c0 : check naaac0aa2c0 [(10,5,11),(10,5,10),(9,5,9),(7,4,7),(6,3,6),(4,2,4),(2,1,2)] (10,5,11) 0 (some (14,7,14)) = true := rfl

private def naaac0aa2c1 : Tree := .force (0,6,13) (.hit (0,10,20))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c1 : check naaac0aa2c1 [(0,5,11),(0,5,10),(0,5,9),(0,4,7),(0,3,6),(0,2,4),(0,1,2)] (0,5,11) 0 (some (0,7,14)) = true := rfl

private def naaac0aa2c20 : Tree := .force (13,6,14) (.force (14,7,14) (.force (14,8,14) (.force (15,8,15) (.force (18,9,18) (.hit (20,10,20))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c20 : check naaac0aa2c20 [(11,5,12),(10,5,10),(9,5,9),(7,4,7),(6,3,6),(4,2,4),(2,1,2)] (11,5,12) 0 (some (14,7,14)) = true := rfl

private def naaac0aa2c21 : Tree := .force (0,6,14) (.force (0,7,14) (.force (0,8,14) (.force (0,8,15) (.force (0,9,18) (.hit (0,10,20))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c21 : check naaac0aa2c21 [(0,5,12),(0,5,10),(0,5,9),(0,4,7),(0,3,6),(0,2,4),(0,1,2)] (0,5,12) 0 (some (0,7,14)) = true := rfl

private def naaac0aa2c220 : Tree := .cut .yz (.force (14,6,21) (.force (14,7,21) (.force (14,8,22) (.force (15,8,23) (.force (18,9,27) (.hit (20,10,30))))))) (.hit (12,0,18)) (.force (14,21,14) (.cut .yz (.force (14,21,36) (.force (14,22,36) (.force (15,23,38) (.force (18,27,45) (.hit (20,30,50)))))) (.force (15,0,38) (.force (18,0,45) (.hit (20,0,50)))) (.force (14,36,14) (.force (14,36,15) (.force (15,38,15) (.force (18,45,18) (.hit (20,50,20))))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c220 : check naaac0aa2c220 [(12,5,13),(10,5,10),(9,5,9),(7,4,7),(6,3,6),(4,2,4),(2,1,2)] (12,5,13) 0 (some (14,7,14)) = true := rfl

private def naaac0aa2c221 : Tree := .cut .yz (.force (0,6,21) (.force (0,7,21) (.force (0,8,22) (.force (0,8,23) (.force (0,9,27) (.hit (0,10,30))))))) (.hit (0,0,18)) (.force (0,21,14) (.cut .yz (.force (0,21,36) (.force (0,22,36) (.force (0,23,38) (.force (0,27,45) (.hit (0,30,50)))))) (.force (0,0,38) (.force (0,0,45) (.hit (0,0,50)))) (.force (0,36,14) (.force (0,36,15) (.force (0,38,15) (.force (0,45,18) (.hit (0,50,20))))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c221 : check naaac0aa2c221 [(0,5,13),(0,5,10),(0,5,9),(0,4,7),(0,3,6),(0,2,4),(0,1,2)] (0,5,13) 0 (some (0,7,14)) = true := rfl

private def naaac0aa2c2220 : Tree := .cut .xy (.force (14,21,7) (.cut .xy (.cut .xz (.force (14,36,22) (.force (15,36,22) (.force (15,38,23) (.force (18,45,27) (.hit (20,50,30)))))) (.force (0,38,23) (.force (0,45,27) (.hit (0,50,30)))) (.force (22,36,7) (.force (22,36,8) (.force (23,38,8) (.force (27,45,9) (.hit (30,50,10))))))) (.force (0,36,7) (.force (0,36,8) (.force (0,38,8) (.force (0,45,9) (.hit (0,50,10)))))) (.force (36,21,7) (.force (36,22,8) (.force (38,23,8) (.force (45,27,9) (.hit (50,30,10)))))))) (.hit (0,18,6)) (.force (21,6,7) (.force (21,7,7) (.force (22,8,8) (.force (23,8,8) (.force (27,9,9) (.hit (30,10,10)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c2220 : check naaac0aa2c2220 [(13,5,6),(10,5,5),(9,5,5),(7,4,4),(6,3,3),(4,2,2),(2,1,1)] (13,5,6) 0 (some (14,7,7)) = true := rfl

private def naaac0aa2c2221 : Tree := .force (14,0,7) (.hit (20,0,10))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c2221 : check naaac0aa2c2221 [(13,0,6),(10,0,5),(9,0,5),(7,0,4),(6,0,3),(4,0,2),(2,0,1)] (13,0,6) 0 (some (14,0,7)) = true := rfl

private def naaac0aa2c22220 : Tree := .force (14,7,14) (.cut .yz (.cut .xy (.force (14,22,22) (.force (15,22,23) (.force (15,23,23) (.force (18,27,27) (.hit (20,30,30)))))) (.force (0,22,22) (.force (0,22,23) (.force (0,23,23) (.force (0,27,27) (.hit (0,30,30)))))) (.cut .yz (.force (22,7,30) (.force (22,8,30) (.force (23,8,31) (.force (27,9,36) (.hit (30,10,40)))))) (.force (23,0,31) (.force (27,0,36) (.hit (30,0,40)))) (.force (22,30,22) (.force (22,30,23) (.force (23,31,23) (.force (27,36,27) (.hit (30,40,30)))))))) (.hit (13,0,20)) (.force (14,22,14) (.force (15,23,15) (.force (15,23,16) (.force (18,27,18) (.hit (20,30,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c22220 : check naaac0aa2c22220 [(13,6,14),(10,5,10),(9,5,9),(7,4,7),(6,3,6),(4,2,4),(2,1,2)] (13,6,14) 0 (some (14,7,14)) = true := rfl

private def naaac0aa2c22221 : Tree := .force (0,7,14) (.cut .yz (.cut .yz (.force (0,7,30) (.force (0,8,30) (.force (0,8,31) (.force (0,9,36) (.hit (0,10,40)))))) (.force (0,0,31) (.force (0,0,36) (.hit (0,0,40)))) (.force (0,30,22) (.force (0,30,23) (.force (0,31,23) (.force (0,36,27) (.hit (0,40,30))))))) (.hit (0,0,20)) (.force (0,22,14) (.force (0,23,15) (.force (0,23,16) (.force (0,27,18) (.hit (0,30,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c22221 : check naaac0aa2c22221 [(0,6,14),(0,5,10),(0,5,9),(0,4,7),(0,3,6),(0,2,4),(0,1,2)] (0,6,14) 0 (some (0,7,14)) = true := rfl

private def naaac0aa2c22222 : Tree := .cut .yz (.force (14,7,7) (.cut .xy (.force (14,22,8) (.force (15,23,8) (.force (16,23,8) (.force (18,27,9) (.hit (20,30,10)))))) (.hit (0,20,7)) (.cut .xy (.force (22,30,8) (.force (23,30,8) (.force (23,31,8) (.force (27,36,9) (.hit (30,40,10)))))) (.force (0,31,8) (.force (0,36,9) (.hit (0,40,10)))) (.force (30,7,8) (.force (30,8,8) (.force (31,8,8) (.force (36,9,9) (.hit (40,10,10))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c22222 : check naaac0aa2c22222 [(14,6,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (14,6,1) 0 (some (14,7,0)) = true := rfl

private def naaac0aa2c2222 : Tree := .cut .xz naaac0aa2c22220 naaac0aa2c22221 naaac0aa2c22222
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c2222 : check naaac0aa2c2222 [(13,6,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (13,6,1) 0 (some (14,7,0)) = true := cut_ok .xz hnaaac0aa2c22220 hnaaac0aa2c22221 hnaaac0aa2c22222

private def naaac0aa2c222 : Tree := .cut .yz naaac0aa2c2220 naaac0aa2c2221 naaac0aa2c2222
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c222 : check naaac0aa2c222 [(13,5,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (13,5,1) 0 (some (14,7,0)) = true := cut_ok .yz hnaaac0aa2c2220 hnaaac0aa2c2221 hnaaac0aa2c2222

private def naaac0aa2c22 : Tree := .cut .xz naaac0aa2c220 naaac0aa2c221 naaac0aa2c222
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c22 : check naaac0aa2c22 [(12,5,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (12,5,1) 0 (some (14,7,0)) = true := cut_ok .xz hnaaac0aa2c220 hnaaac0aa2c221 hnaaac0aa2c222

private def naaac0aa2c2 : Tree := .cut .xz naaac0aa2c20 naaac0aa2c21 naaac0aa2c22
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c2 : check naaac0aa2c2 [(11,5,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (11,5,1) 0 (some (14,7,0)) = true := cut_ok .xz hnaaac0aa2c20 hnaaac0aa2c21 hnaaac0aa2c22

private def naaac0aa2c : Tree := .cut .xz naaac0aa2c0 naaac0aa2c1 naaac0aa2c2
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2c : check naaac0aa2c [(10,5,1),(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (10,5,1) 0 (some (14,7,0)) = true := cut_ok .xz hnaaac0aa2c0 hnaaac0aa2c1 hnaaac0aa2c2

private def naaac0aa2 : Tree := .step (14,7,0) naaac0aa2a naaac0aa2b naaac0aa2c
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa2 : check naaac0aa2 [(10,5,0),(9,5,0),(7,4,0),(6,3,0),(4,2,0),(2,1,0)] (10,5,0) 1 none = true := step_ok (14,7,0) rfl hnaaac0aa2a hnaaac0aa2b hnaaac0aa2c

private def naaac0aa : Tree := .cut .xy naaac0aa0 naaac0aa1 naaac0aa2
set_option maxHeartbeats 800000 in
private theorem hnaaac0aa : check naaac0aa [(5,5,0),(4,5,0),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (5,5,0) 1 none = true := cut_ok .xy hnaaac0aa0 hnaaac0aa1 hnaaac0aa2

private def naaac0ab : Tree := .force (6,6,0) (.cut .xy (.force (6,14,0) (.force (7,14,0) (.force (7,15,0) (.hit (10,21,0))))) (.force (0,15,0) (.force (0,17,0) (.hit (0,19,0)))) (.force (14,7,0) (.force (14,8,0) (.force (15,8,0) (.hit (21,11,0))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0ab : check naaac0ab [(4,5,0),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (5,5,0) 0 none = true := rfl

private def naaac0ac : Tree := .cut .xz (.force (5,5,5) (.force (5,6,6) (.cut .xy (.force (6,14,6) (.force (7,14,7) (.force (7,15,7) (.force (7,16,8) (.hit (8,18,9)))))) (.force (0,14,6) (.force (0,14,7) (.hit (0,16,8)))) (.cut .yz (.force (14,7,14) (.force (14,8,14) (.force (15,8,15) (.force (16,9,17) (.hit (18,10,19)))))) (.force (15,0,15) (.force (16,0,17) (.hit (18,0,19)))) (.force (14,14,6) (.force (14,14,7) (.force (15,15,7) (.force (16,17,8) (.hit (18,19,9)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0ac : check naaac0ac [(4,5,1),(4,5,0),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (4,5,1) 0 (some (5,5,0)) = true := rfl

private def naaac0a : Tree := .step (5,5,0) naaac0aa naaac0ab naaac0ac
set_option maxHeartbeats 800000 in
private theorem hnaaac0a : check naaac0a [(4,5,0),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (4,5,0) 1 none = true := step_ok (5,5,0) rfl hnaaac0aa hnaaac0ab hnaaac0ac

private def naaac0b : Tree := .force (5,5,0) (.force (5,6,0) (.cut .xy (.force (6,14,0) (.force (7,14,0) (.force (7,15,0) (.hit (8,17,0))))) (.force (0,15,0) (.hit (0,17,0))) (.force (14,7,0) (.force (14,8,0) (.force (15,8,0) (.hit (17,9,0)))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0b : check naaac0b [(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (4,5,0) 0 none = true := rfl

private def naaac0c0 : Tree := .force (4,5,4) (.force (4,5,5) (.force (5,5,5) (.cut .xy (.force (6,14,6) (.force (6,14,7) (.hit (7,16,8)))) (.hit (0,16,8)) (.cut .yz (.force (14,7,14) (.force (14,8,14) (.force (14,8,15) (.hit (16,9,17))))) (.force (14,0,15) (.hit (16,0,17))) (.force (14,14,6) (.force (14,14,7) (.force (14,15,7) (.hit (16,17,8)))))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac0c0 : check naaac0c0 [(3,4,4),(3,4,3),(3,3,3),(2,2,2),(1,1,1)] (3,4,4) 0 (some (4,5,4)) = true := rfl

private def naaac0c1 : Tree := .hit (0,4,4)
set_option maxHeartbeats 800000 in
private theorem hnaaac0c1 : check naaac0c1 [(0,4,4),(0,4,3),(0,3,3),(0,2,2),(0,1,1)] (0,4,4) 0 (some (0,5,4)) = true := rfl

private def naaac0c2 : Tree := .cut .yz (.force (4,5,5) (.force (5,5,5) (.force (5,5,6) (.cut .xy (.cut .xz (.force (6,14,14) (.force (7,14,14) (.force (7,15,15) (.force (7,15,16) (.hit (8,17,18)))))) (.force (0,15,15) (.force (0,15,16) (.hit (0,17,18)))) (.force (14,14,7) (.force (14,14,8) (.force (15,15,8) (.force (16,15,9) (.hit (18,17,10))))))) (.hit (0,14,8)) (.force (14,7,7) (.force (14,8,8) (.force (15,8,8) (.force (15,8,9) (.hit (17,9,10)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac0c2 : check naaac0c2 [(4,4,1),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (4,4,1) 0 (some (4,5,0)) = true := rfl

private def naaac0c : Tree := .cut .xz naaac0c0 naaac0c1 naaac0c2
set_option maxHeartbeats 800000 in
private theorem hnaaac0c : check naaac0c [(3,4,1),(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (3,4,1) 0 (some (4,5,0)) = true := cut_ok .xz hnaaac0c0 hnaaac0c1 hnaaac0c2

private def naaac0 : Tree := .step (4,5,0) naaac0a naaac0b naaac0c
set_option maxHeartbeats 800000 in
private theorem hnaaac0 : check naaac0 [(3,4,0),(3,3,0),(2,2,0),(1,1,0)] (3,4,0) 1 (some (5,5,0)) = true := step_ok (4,5,0) rfl hnaaac0a hnaaac0b hnaaac0c

private def naaac1 : Tree := .hit (0,4,0)
set_option maxHeartbeats 800000 in
private theorem hnaaac1 : check naaac1 [(0,4,0),(0,3,0),(0,2,0),(0,1,0)] (0,4,0) 1 (some (0,5,0)) = true := rfl

private def naaac20aaaa : Tree := .cut .xy (.step (8,18,0) (.step (9,18,0) (.hit (10,20,0)) (.force (11,24,0) (.hit (13,28,0))) (.cut .xz (.force (9,18,9) (.hit (10,20,10))) (.out) (.out))) (.force (9,18,0) (.hit (10,20,0))) (.cut .yz (.force (8,18,18) (.force (9,18,18) (.hit (10,20,20)))) (.out) (.out))) (.hit (0,20,0)) (.step (18,9,0) (.hit (20,10,0)) (.force (18,10,0) (.force (24,12,0) (.force (24,13,0) (.hit (28,15,0))))) (.cut .xz (.force (18,9,18) (.hit (20,10,20))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaaa : check naaac20aaaa [(8,9,0),(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (8,9,0) 1 none = true := rfl

private def naaac20aaab : Tree := .cut .xy (.force (8,18,0) (.force (9,18,0) (.hit (10,20,0)))) (.hit (0,20,0)) (.force (18,9,0) (.hit (20,10,0)))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaab : check naaac20aaab [(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (8,9,0) 0 none = true := rfl

private def naaac20aaac0 : Tree := .force (8,8,9) (.force (8,9,9) (.cut .xy (.cut .xz (.force (8,18,18) (.force (9,18,18) (.hit (10,20,20)))) (.hit (0,20,20)) (.force (18,18,9) (.hit (20,20,10)))) (.hit (0,18,10)) (.force (18,9,9) (.hit (20,10,10)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac0 : check naaac20aaac0 [(7,7,8),(7,7,7),(5,6,6),(5,5,5),(4,5,5),(3,3,3),(2,2,2),(1,1,1)] (7,7,8) 0 (some (8,9,9)) = true := rfl

private def naaac20aaac1 : Tree := .hit (7,0,8)
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac1 : check naaac20aaac1 [(7,0,8),(7,0,7),(5,0,6),(5,0,5),(4,0,5),(3,0,3),(2,0,2),(1,0,1)] (7,0,8) 0 (some (8,0,9)) = true := rfl

private def naaac20aaac20a0 : Tree := .cut .yz (.force (8,17,26) (.force (8,18,26) (.force (9,18,27) (.hit (10,20,30))))) (.force (9,0,27) (.hit (10,0,30))) (.force (8,26,8) (.force (8,26,9) (.force (9,27,9) (.hit (10,30,10)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac20a0 : check naaac20aaac20a0 [(8,17,8),(7,15,8),(7,14,7),(5,11,5),(5,10,5),(4,9,4),(3,6,3),(2,4,2),(1,2,1)] (8,17,8) 0 none = true := rfl

private def naaac20aaac20a1 : Tree := .cut .yz (.force (0,17,26) (.force (0,18,26) (.force (0,18,27) (.hit (0,20,30))))) (.force (0,0,27) (.hit (0,0,30))) (.force (0,26,8) (.force (0,26,9) (.force (0,27,9) (.hit (0,30,10)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac20a1 : check naaac20aaac20a1 [(0,17,8),(0,15,8),(0,14,7),(0,11,5),(0,10,5),(0,9,4),(0,6,3),(0,4,2),(0,2,1)] (0,17,8) 0 none = true := rfl

private def naaac20aaac20a2 : Tree := .cut .yz (.force (17,9,18) (.force (18,9,18) (.hit (20,10,20)))) (.hit (20,0,20)) (.cut .xz (.force (17,18,26) (.force (18,18,26) (.force (18,18,27) (.hit (20,20,30))))) (.force (0,18,27) (.hit (0,20,30))) (.force (26,18,8) (.force (26,18,9) (.force (27,18,9) (.hit (30,20,10))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac20a2 : check naaac20aaac20a2 [(17,9,8),(15,8,8),(14,7,7),(11,6,5),(10,5,5),(9,5,4),(6,3,3),(4,2,2),(2,1,1)] (17,9,8) 0 none = true := rfl

private def naaac20aaac20a : Tree := .cut .xy naaac20aaac20a0 naaac20aaac20a1 naaac20aaac20a2
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac20a : check naaac20aaac20a [(8,9,8),(7,8,8),(7,7,7),(5,6,5),(5,5,5),(4,5,4),(3,3,3),(2,2,2),(1,1,1)] (8,9,8) 0 none = true := cut_ok .xy hnaaac20aaac20a0 hnaaac20aaac20a1 hnaaac20aaac20a2

private def naaac20aaac20 : Tree := .force (8,9,8) naaac20aaac20a
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac20 : check naaac20aaac20 [(7,8,8),(7,7,7),(5,6,5),(5,5,5),(4,5,4),(3,3,3),(2,2,2),(1,1,1)] (7,8,8) 0 (some (8,9,8)) = true := force_ok (8,9,8) rfl hnaaac20aaac20a

private def naaac20aaac21 : Tree := .hit (0,8,8)
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac21 : check naaac20aaac21 [(0,8,8),(0,7,7),(0,6,5),(0,5,5),(0,5,4),(0,3,3),(0,2,2),(0,1,1)] (0,8,8) 0 (some (0,9,8)) = true := rfl

private def naaac20aaac22 : Tree := .cut .yz (.force (8,9,9) (.cut .xy (.cut .xz (.force (8,18,18) (.force (9,18,18) (.hit (10,20,20)))) (.hit (0,20,20)) (.force (18,18,9) (.hit (20,20,10)))) (.force (0,18,9) (.hit (0,20,10))) (.force (18,9,9) (.hit (20,10,10))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac22 : check naaac20aaac22 [(8,8,1),(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (8,8,1) 0 (some (8,9,0)) = true := rfl

private def naaac20aaac2 : Tree := .cut .xz naaac20aaac20 naaac20aaac21 naaac20aaac22
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac2 : check naaac20aaac2 [(7,8,1),(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,8,1) 0 (some (8,9,0)) = true := cut_ok .xz hnaaac20aaac20 hnaaac20aaac21 hnaaac20aaac22

private def naaac20aaac : Tree := .cut .yz naaac20aaac0 naaac20aaac1 naaac20aaac2
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaac : check naaac20aaac [(7,7,1),(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,1) 0 (some (8,9,0)) = true := cut_ok .yz hnaaac20aaac0 hnaaac20aaac1 hnaaac20aaac2

private def naaac20aaa : Tree := .step (8,9,0) naaac20aaaa naaac20aaab naaac20aaac
set_option maxHeartbeats 800000 in
private theorem hnaaac20aaa : check naaac20aaa [(7,7,0),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 1 none = true := step_ok (8,9,0) rfl hnaaac20aaaa hnaaac20aaab hnaaac20aaac

private def naaac20aab : Tree := .force (8,8,0) (.force (8,9,0) (.cut .xy (.force (8,18,0) (.force (9,18,0) (.hit (10,20,0)))) (.hit (0,20,0)) (.force (18,9,0) (.hit (20,10,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aab : check naaac20aab [(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,7,0) 0 none = true := rfl

private def naaac20aac0 : Tree := .force (6,7,7) (.force (7,7,7) (.force (8,9,8) (.cut .xy (.force (8,18,8) (.force (9,18,9) (.hit (10,20,10)))) (.hit (0,20,10)) (.cut .yz (.force (18,9,18) (.hit (20,10,20))) (.hit (20,0,20)) (.force (18,18,8) (.force (18,18,9) (.hit (20,20,10))))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac0 : check naaac20aac0 [(5,6,6),(5,6,5),(5,5,5),(4,5,4),(3,3,3),(2,2,2),(1,1,1)] (5,6,6) 0 (some (7,7,7)) = true := rfl

private def naaac20aac1 : Tree := .hit (0,6,6)
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac1 : check naaac20aac1 [(0,6,6),(0,6,5),(0,5,5),(0,5,4),(0,3,3),(0,2,2),(0,1,1)] (0,6,6) 0 (some (0,7,7)) = true := rfl

private def naaac20aac20 : Tree := .force (7,7,7) (.force (7,7,8) (.force (8,9,8) (.cut .xy (.force (8,18,8) (.force (9,18,9) (.hit (10,20,10)))) (.force (0,18,8) (.force (0,18,9) (.hit (0,20,10)))) (.cut .yz (.force (18,9,18) (.hit (20,10,20))) (.hit (20,0,20)) (.force (18,18,8) (.force (18,18,9) (.hit (20,20,10))))))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac20 : check naaac20aac20 [(6,6,7),(5,6,5),(5,5,5),(4,5,4),(3,3,3),(2,2,2),(1,1,1)] (6,6,7) 0 (some (7,7,7)) = true := rfl

private def naaac20aac21 : Tree := .force (0,7,7) (.force (0,7,8) (.hit (0,12,12)))
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac21 : check naaac20aac21 [(0,6,7),(0,6,5),(0,5,5),(0,5,4),(0,3,3),(0,2,2),(0,1,1)] (0,6,7) 0 (some (0,7,7)) = true := rfl

private def naaac20aac22 : Tree := .cut .yz (.force (7,7,7) (.force (8,7,8) (.force (8,9,9) (.cut .xy (.cut .xz (.force (8,18,18) (.force (9,18,18) (.hit (10,20,20)))) (.hit (0,20,20)) (.force (18,18,9) (.hit (20,20,10)))) (.hit (0,13,7)) (.force (18,9,9) (.hit (20,10,10))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac22 : check naaac20aac22 [(7,6,1),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (7,6,1) 0 (some (7,7,0)) = true := rfl

private def naaac20aac2 : Tree := .cut .xz naaac20aac20 naaac20aac21 naaac20aac22
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac2 : check naaac20aac2 [(6,6,1),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (6,6,1) 0 (some (7,7,0)) = true := cut_ok .xz hnaaac20aac20 hnaaac20aac21 hnaaac20aac22

private def naaac20aac : Tree := .cut .xz naaac20aac0 naaac20aac1 naaac20aac2
set_option maxHeartbeats 800000 in
private theorem hnaaac20aac : check naaac20aac [(5,6,1),(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,6,1) 0 (some (7,7,0)) = true := cut_ok .xz hnaaac20aac0 hnaaac20aac1 hnaaac20aac2

private def naaac20aa : Tree := .step (7,7,0) naaac20aaa naaac20aab naaac20aac
set_option maxHeartbeats 800000 in
private theorem hnaaac20aa : check naaac20aa [(5,6,0),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,6,0) 1 none = true := step_ok (7,7,0) rfl hnaaac20aaa hnaaac20aab hnaaac20aac

private def naaac20ab : Tree := .force (6,7,0) (.force (7,7,0) (.force (8,9,0) (.hit (9,10,0))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20ab : check naaac20ab [(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,6,0) 0 none = true := rfl

private def naaac20ac : Tree := .cut .yz (.force (5,6,6) (.force (6,6,7) (.force (7,7,7) (.force (8,9,9) (.cut .xy (.cut .xz (.force (8,18,18) (.force (9,18,18) (.hit (10,20,20)))) (.hit (0,20,20)) (.force (18,18,9) (.hit (20,20,10)))) (.force (0,18,9) (.hit (0,20,10))) (.force (18,9,9) (.hit (20,10,10)))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac20ac : check naaac20ac [(5,5,1),(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,5,1) 0 (some (5,6,0)) = true := rfl

private def naaac20a : Tree := .step (5,6,0) naaac20aa naaac20ab naaac20ac
set_option maxHeartbeats 800000 in
private theorem hnaaac20a : check naaac20a [(5,5,0),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,5,0) 1 none = true := step_ok (5,6,0) rfl hnaaac20aa hnaaac20ab hnaaac20ac

private def naaac20b : Tree := .force (5,6,0) (.force (6,6,0) (.force (7,7,0) (.force (8,9,0) (.hit (11,12,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaaac20b : check naaac20b [(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (5,5,0) 0 none = true := rfl

private def naaac20c : Tree := .cut .xz (.force (5,5,5) (.force (5,6,5) (.force (5,6,6) (.force (7,7,7) (.force (8,9,8) (.cut .yz (.force (8,9,18) (.cut .xy (.force (8,18,18) (.cut .xz (.force (8,18,27) (.hit (9,20,30))) (.hit (0,20,30)) (.force (27,18,18) (.hit (30,20,20))))) (.hit (0,20,20)) (.force (18,9,18) (.hit (20,10,20))))) (.cut .xz (.force (8,0,27) (.hit (9,0,30))) (.hit (0,0,30)) (.force (27,0,18) (.hit (30,0,20)))) (.force (8,18,8) (.force (8,18,9) (.cut .xy (.force (8,27,9) (.hit (9,30,10))) (.hit (0,30,10)) (.force (27,18,9) (.hit (30,20,10)))))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaaac20c : check naaac20c [(4,5,1),(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (4,5,1) 0 (some (5,5,0)) = true := rfl

private def naaac20 : Tree := .step (5,5,0) naaac20a naaac20b naaac20c
set_option maxHeartbeats 800000 in
private theorem hnaaac20 : check naaac20 [(4,5,0),(3,3,0),(2,2,0),(1,1,0)] (4,5,0) 1 (some (5,5,0)) = true := step_ok (5,5,0) rfl hnaaac20a hnaaac20b hnaaac20c

private def naaac21 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaaac21 : check naaac21 [(0,5,0),(0,3,0),(0,2,0),(0,1,0)] (0,5,0) 1 (some (0,5,0)) = true := rfl

private def naaac22 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaaac22 : check naaac22 [(5,1,0),(3,0,0),(2,0,0),(1,0,0)] (5,1,0) 1 (some (5,0,0)) = true := rfl

private def naaac2 : Tree := .cut .xy naaac20 naaac21 naaac22
set_option maxHeartbeats 800000 in
private theorem hnaaac2 : check naaac2 [(4,1,0),(3,0,0),(2,0,0),(1,0,0)] (4,1,0) 1 (some (5,0,0)) = true := cut_ok .xy hnaaac20 hnaaac21 hnaaac22

private def naaac : Tree := .cut .xy naaac0 naaac1 naaac2
set_option maxHeartbeats 800000 in
private theorem hnaaac : check naaac [(3,1,0),(3,0,0),(2,0,0),(1,0,0)] (3,1,0) 1 (some (5,0,0)) = true := cut_ok .xy hnaaac0 hnaaac1 hnaaac2

private def naaa : Tree := .step (5,0,0) naaaa naaab naaac
set_option maxHeartbeats 800000 in
private theorem hnaaa : check naaa [(3,0,0),(2,0,0),(1,0,0)] (3,0,0) 2 none = true := step_ok (5,0,0) rfl hnaaaa hnaaab hnaaac

private def naabaaaaa : Tree := .step (16,0,0) (.hit (17,0,0)) (.force (19,0,0) (.hit (20,0,0))) (.cut .xz (.force (16,0,16) (.hit (17,0,17))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaabaaaaa : check naabaaaaa [(15,0,0),(10,0,0),(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (15,0,0) 1 none = true := rfl

private def naabaaaab : Tree := .force (17,0,0) (.force (18,0,0) (.force (21,0,0) (.hit (22,0,0))))
set_option maxHeartbeats 800000 in
private theorem hnaabaaaab : check naabaaaab [(10,0,0),(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (15,0,0) 0 none = true := rfl

private def naabaaaac : Tree := .cut .xz (.force (11,0,12) (.force (13,0,14) (.hit (15,0,16)))) (.hit (0,0,11)) (.cut .xz (.force (12,0,13) (.force (14,0,15) (.hit (16,0,17)))) (.hit (0,0,12)) (.cut .xz (.force (13,0,14) (.force (15,0,15) (.force (15,0,16) (.hit (17,0,18))))) (.hit (0,0,14)) (.cut .xz (.force (14,0,15) (.force (15,0,15) (.force (16,0,16) (.hit (17,0,17))))) (.hit (0,0,14)) (.cut .xz (.force (15,0,15) (.force (15,0,16) (.force (16,0,16) (.hit (17,0,17))))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnaabaaaac : check naabaaaac [(10,0,1),(10,0,0),(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (10,0,1) 0 (some (15,0,0)) = true := rfl

private def naabaaaa : Tree := .step (15,0,0) naabaaaaa naabaaaab naabaaaac
set_option maxHeartbeats 800000 in
private theorem hnaabaaaa : check naabaaaa [(10,0,0),(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (10,0,0) 1 none = true := step_ok (15,0,0) rfl hnaabaaaaa hnaabaaaab hnaabaaaac

private def naabaaab : Tree := .force (11,0,0) (.force (13,0,0) (.force (16,0,0) (.hit (18,0,0))))
set_option maxHeartbeats 800000 in
private theorem hnaabaaab : check naabaaab [(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (10,0,0) 0 none = true := rfl

private def naabaaac : Tree := .cut .xz (.force (8,0,9) (.force (10,0,10) (.force (10,0,11) (.hit (12,0,13))))) (.hit (0,0,8)) (.cut .xz (.force (9,0,10) (.force (10,0,10) (.force (11,0,12) (.hit (13,0,14))))) (.hit (0,0,9)) (.cut .xz (.force (10,0,10) (.force (10,0,11) (.force (12,0,13) (.hit (14,0,15))))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaabaaac : check naabaaac [(7,0,1),(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (7,0,1) 0 (some (10,0,0)) = true := rfl

private def naabaaa : Tree := .step (10,0,0) naabaaaa naabaaab naabaaac
set_option maxHeartbeats 800000 in
private theorem hnaabaaa : check naabaaa [(7,0,0),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (7,0,0) 1 none = true := step_ok (10,0,0) rfl hnaabaaaa hnaabaaab hnaabaaac

private def naabaab : Tree := .force (8,0,0) (.force (12,0,0) (.force (14,0,0) (.hit (16,0,0))))
set_option maxHeartbeats 800000 in
private theorem hnaabaab : check naabaab [(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (7,0,0) 0 none = true := rfl

private def naabaac : Tree := .cut .xz (.force (6,0,7) (.force (7,0,7) (.force (8,0,9) (.hit (10,0,11))))) (.hit (0,0,6)) (.cut .xz (.force (7,0,7) (.force (7,0,8) (.force (9,0,10) (.hit (11,0,12))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaabaac : check naabaac [(5,0,1),(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (5,0,1) 0 (some (7,0,0)) = true := rfl

private def naabaa : Tree := .step (7,0,0) naabaaa naabaab naabaac
set_option maxHeartbeats 800000 in
private theorem hnaabaa : check naabaa [(5,0,0),(4,0,0),(2,0,0),(1,0,0)] (5,0,0) 1 none = true := step_ok (7,0,0) rfl hnaabaaa hnaabaab hnaabaac

private def naabab : Tree := .force (6,0,0) (.force (7,0,0) (.hit (8,0,0)))
set_option maxHeartbeats 800000 in
private theorem hnaabab : check naabab [(4,0,0),(2,0,0),(1,0,0)] (5,0,0) 0 none = true := rfl

private def naabac : Tree := .cut .xz (.force (5,0,5) (.force (5,0,6) (.force (7,0,7) (.force (7,0,8) (.hit (9,0,10)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaabac : check naabac [(4,0,1),(4,0,0),(2,0,0),(1,0,0)] (4,0,1) 0 (some (5,0,0)) = true := rfl

private def naaba : Tree := .step (5,0,0) naabaa naabab naabac
set_option maxHeartbeats 800000 in
private theorem hnaaba : check naaba [(4,0,0),(2,0,0),(1,0,0)] (4,0,0) 1 none = true := step_ok (5,0,0) rfl hnaabaa hnaabab hnaabac

private def naabb : Tree := .stop
set_option maxHeartbeats 800000 in
private theorem hnaabb : check naabb [(2,0,0),(1,0,0)] (4,0,0) 0 none = true := rfl

private def naabc : Tree := .cut .xz (.force (4,0,4) (.force (4,0,5) (.force (5,0,5) (.force (6,0,7) (.hit (8,0,9)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaabc : check naabc [(3,0,1),(2,0,0),(1,0,0)] (3,0,1) 0 (some (4,0,0)) = true := rfl

private def naab : Tree := .step (4,0,0) naaba naabb naabc
set_option maxHeartbeats 800000 in
private theorem hnaab : check naab [(2,0,0),(1,0,0)] (3,0,0) 1 none = true := step_ok (4,0,0) rfl hnaaba hnaabb hnaabc

private def naac0aa0aaa0a : Tree := .step (7,21,0) (.step (7,23,0) (.hit (9,29,0)) (.force (8,26,0) (.hit (9,29,0))) (.cut .yz (.force (7,23,23) (.hit (9,29,29))) (.hit (7,0,22)) (.cut .yz (.force (7,23,23) (.hit (9,29,29))) (.out) (.out)))) (.force (7,23,0) (.hit (9,29,0))) (.cut .xz (.force (7,21,7) (.force (7,23,7) (.hit (9,29,9)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa0a : check naac0aa0aaa0a [(6,21,0),(6,19,0),(5,15,0),(4,14,0),(3,10,0),(3,9,0),(2,7,0),(2,6,0),(1,3,0)] (6,21,0) 1 none = true := rfl

private def naac0aa0aaa0b : Tree := .force (7,21,0) (.force (7,23,0) (.hit (9,29,0)))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa0b : check naac0aa0aaa0b [(6,19,0),(5,15,0),(4,14,0),(3,10,0),(3,9,0),(2,7,0),(2,6,0),(1,3,0)] (6,21,0) 0 none = true := rfl

private def naac0aa0aaa0c : Tree := .cut .yz (.force (6,21,21) (.force (7,21,21) (.force (7,22,23) (.force (7,23,23) (.hit (9,29,29)))))) (.hit (6,0,20)) (.cut .yz (.force (6,21,21) (.force (7,21,21) (.force (7,23,23) (.hit (9,29,29))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa0c : check naac0aa0aaa0c [(6,19,1),(6,19,0),(5,15,0),(4,14,0),(3,10,0),(3,9,0),(2,7,0),(2,6,0),(1,3,0)] (6,19,1) 0 (some (6,21,0)) = true := rfl

private def naac0aa0aaa0 : Tree := .step (6,21,0) naac0aa0aaa0a naac0aa0aaa0b naac0aa0aaa0c
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa0 : check naac0aa0aaa0 [(6,19,0),(5,15,0),(4,14,0),(3,10,0),(3,9,0),(2,7,0),(2,6,0),(1,3,0)] (6,19,0) 1 none = true := step_ok (6,21,0) rfl hnaac0aa0aaa0a hnaac0aa0aaa0b hnaac0aa0aaa0c

private def naac0aa0aaa1 : Tree := .step (0,23,0) (.hit (0,29,0)) (.force (0,26,0) (.hit (0,29,0))) (.cut .yz (.force (0,22,23) (.force (0,23,23) (.hit (0,29,29)))) (.hit (0,0,20)) (.cut .yz (.force (0,23,23) (.hit (0,29,29))) (.hit (0,0,21)) (.cut .yz (.force (0,23,23) (.hit (0,29,29))) (.hit (0,0,22)) (.cut .yz (.force (0,23,23) (.hit (0,29,29))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa1 : check naac0aa0aaa1 [(0,19,0),(0,15,0),(0,14,0),(0,10,0),(0,9,0),(0,7,0),(0,6,0),(0,3,0)] (0,19,0) 1 none = true := rfl

private def naac0aa0aaa2a : Tree := .step (21,15,0) (.step (23,16,0) (.hit (29,20,0)) (.force (26,18,0) (.hit (29,20,0))) (.cut .xz (.force (23,16,23) (.hit (29,20,29))) (.hit (0,15,22)) (.cut .xz (.force (23,16,23) (.hit (29,20,29))) (.hit (0,20,30)) (.cut .yz (.force (23,16,16) (.hit (29,20,20))) (.out) (.out))))) (.force (23,16,0) (.hit (29,20,0))) (.cut .yz (.force (21,15,15) (.force (23,16,16) (.hit (29,20,20)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2a : check naac0aa0aaa2a [(21,14,0),(19,13,0),(15,10,0),(14,10,0),(10,7,0),(9,6,0),(7,5,0),(6,4,0),(3,2,0)] (21,14,0) 1 none = true := rfl

private def naac0aa0aaa2b : Tree := .force (21,15,0) (.force (23,16,0) (.hit (29,20,0)))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2b : check naac0aa0aaa2b [(19,13,0),(15,10,0),(14,10,0),(10,7,0),(9,6,0),(7,5,0),(6,4,0),(3,2,0)] (21,14,0) 0 none = true := rfl

private def naac0aa0aaa2c0 : Tree := .force (21,14,21) (.force (21,15,21) (.force (22,15,23) (.force (23,16,23) (.hit (29,20,29)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2c0 : check naac0aa0aaa2c0 [(19,13,20),(19,13,19),(15,10,15),(14,10,14),(10,7,10),(9,6,9),(7,5,7),(6,4,6),(3,2,3)] (19,13,20) 0 (some (21,14,21)) = true := rfl

private def naac0aa0aaa2c1 : Tree := .force (0,14,21) (.hit (0,20,30))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2c1 : check naac0aa0aaa2c1 [(0,13,20),(0,13,19),(0,10,15),(0,10,14),(0,7,10),(0,6,9),(0,5,7),(0,4,6),(0,2,3)] (0,13,20) 0 (some (0,14,21)) = true := rfl

private def naac0aa0aaa2c2 : Tree := .cut .xz (.force (21,14,21) (.force (21,15,21) (.cut .yz (.force (23,15,39) (.force (23,16,39) (.hit (29,20,49)))) (.hit (20,0,34)) (.force (23,39,23) (.hit (29,49,29)))))) (.force (0,14,21) (.force (0,15,21) (.cut .yz (.force (0,15,39) (.force (0,16,39) (.hit (0,20,49)))) (.hit (0,0,34)) (.force (0,39,23) (.hit (0,49,29)))))) (.cut .yz (.force (21,14,14) (.force (21,15,15) (.cut .xy (.force (23,39,16) (.hit (29,49,20))) (.hit (0,34,14)) (.force (39,15,16) (.force (39,16,16) (.hit (49,20,20))))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2c2 : check naac0aa0aaa2c2 [(20,13,1),(19,13,0),(15,10,0),(14,10,0),(10,7,0),(9,6,0),(7,5,0),(6,4,0),(3,2,0)] (20,13,1) 0 (some (21,14,0)) = true := rfl

private def naac0aa0aaa2c : Tree := .cut .xz naac0aa0aaa2c0 naac0aa0aaa2c1 naac0aa0aaa2c2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2c : check naac0aa0aaa2c [(19,13,1),(19,13,0),(15,10,0),(14,10,0),(10,7,0),(9,6,0),(7,5,0),(6,4,0),(3,2,0)] (19,13,1) 0 (some (21,14,0)) = true := cut_ok .xz hnaac0aa0aaa2c0 hnaac0aa0aaa2c1 hnaac0aa0aaa2c2

private def naac0aa0aaa2 : Tree := .step (21,14,0) naac0aa0aaa2a naac0aa0aaa2b naac0aa0aaa2c
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa2 : check naac0aa0aaa2 [(19,13,0),(15,10,0),(14,10,0),(10,7,0),(9,6,0),(7,5,0),(6,4,0),(3,2,0)] (19,13,0) 1 none = true := step_ok (21,14,0) rfl hnaac0aa0aaa2a hnaac0aa0aaa2b hnaac0aa0aaa2c

private def naac0aa0aaa : Tree := .cut .xy naac0aa0aaa0 naac0aa0aaa1 naac0aa0aaa2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aaa : check naac0aa0aaa [(6,13,0),(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (6,13,0) 1 none = true := cut_ok .xy hnaac0aa0aaa0 hnaac0aa0aaa1 hnaac0aa0aaa2

private def naac0aa0aab : Tree := .cut .xy (.force (6,21,0) (.force (7,21,0) (.force (7,22,0) (.force (7,23,0) (.hit (9,29,0)))))) (.force (0,22,0) (.force (0,23,0) (.hit (0,29,0)))) (.force (21,14,0) (.force (21,15,0) (.force (22,15,0) (.force (23,16,0) (.hit (29,20,0))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aab : check naac0aa0aab [(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (6,13,0) 0 none = true := rfl

private def naac0aa0aac0 : Tree := .force (6,12,13) (.force (6,13,13) (.cut .xy (.cut .xz (.force (6,21,21) (.force (7,21,21) (.force (7,22,23) (.hit (8,25,26))))) (.force (0,22,23) (.hit (0,25,26))) (.force (21,21,14) (.force (21,21,15) (.force (23,22,16) (.hit (26,25,18)))))) (.hit (0,21,15)) (.force (21,14,14) (.force (21,15,15) (.force (22,15,16) (.hit (25,17,18)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac0 : check naac0aa0aac0 [(5,10,11),(5,10,10),(4,10,10),(3,7,7),(3,6,6),(2,5,5),(2,4,4),(1,2,2)] (5,10,11) 0 (some (6,13,13)) = true := rfl

private def naac0aa0aac1 : Tree := .hit (5,0,11)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac1 : check naac0aa0aac1 [(5,0,11),(5,0,10),(4,0,10),(3,0,7),(3,0,6),(2,0,5),(2,0,4),(1,0,2)] (5,0,11) 0 (some (6,0,13)) = true := rfl

private def naac0aa0aac20 : Tree := .force (6,13,13) (.force (6,13,14) (.cut .xy (.cut .xz (.force (6,21,21) (.force (7,21,21) (.force (7,23,23) (.hit (9,29,29))))) (.force (0,23,23) (.hit (0,29,29))) (.force (21,21,14) (.force (21,21,15) (.force (23,23,16) (.hit (29,29,20)))))) (.force (0,21,14) (.force (0,21,15) (.hit (0,28,20)))) (.force (21,14,14) (.force (21,15,15) (.force (23,16,16) (.hit (29,20,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac20 : check naac0aa0aac20 [(5,11,12),(5,10,10),(4,10,10),(3,7,7),(3,6,6),(2,5,5),(2,4,4),(1,2,2)] (5,11,12) 0 (some (6,13,13)) = true := rfl

private def naac0aa0aac21 : Tree := .hit (5,0,12)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac21 : check naac0aa0aac21 [(5,0,12),(5,0,10),(4,0,10),(3,0,7),(3,0,6),(2,0,5),(2,0,4),(1,0,2)] (5,0,12) 0 (some (6,0,13)) = true := rfl

private def naac0aa0aac220a0 : Tree := .cut .yz (.force (6,20,27) (.force (6,21,27) (.force (7,21,28) (.force (7,23,30) (.hit (9,29,38)))))) (.force (7,0,28) (.force (7,0,30) (.hit (9,0,38)))) (.force (6,27,6) (.force (6,27,7) (.force (7,28,7) (.force (7,30,7) (.hit (9,38,9))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac220a0 : check naac0aa0aac220a0 [(6,19,6),(5,17,6),(5,15,5),(4,14,4),(3,10,3),(3,9,3),(2,7,2),(2,6,2),(1,3,1)] (6,19,6) 0 none = true := rfl

private def naac0aa0aac220a1 : Tree := .cut .yz (.force (0,20,27) (.force (0,21,27) (.force (0,21,28) (.hit (0,24,32))))) (.force (0,0,28) (.hit (0,0,32))) (.force (0,27,6) (.force (0,27,7) (.force (0,28,7) (.hit (0,32,8)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac220a1 : check naac0aa0aac220a1 [(0,19,6),(0,17,6),(0,15,5),(0,14,4),(0,10,3),(0,9,3),(0,7,2),(0,6,2),(0,3,1)] (0,19,6) 0 none = true := rfl

private def naac0aa0aac220a2 : Tree := .cut .yz (.force (20,14,21) (.force (21,14,21) (.force (21,15,21) (.force (23,16,23) (.hit (29,20,29)))))) (.force (20,0,21) (.force (23,0,23) (.hit (29,0,29)))) (.cut .xz (.force (20,21,27) (.force (21,21,27) (.force (21,21,28) (.force (23,23,30) (.hit (29,29,38)))))) (.force (0,21,28) (.force (0,23,30) (.hit (0,29,38)))) (.force (27,21,6) (.force (27,21,7) (.force (28,21,7) (.force (30,23,7) (.hit (38,29,9)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac220a2 : check naac0aa0aac220a2 [(19,13,6),(17,12,6),(15,10,5),(14,10,4),(10,7,3),(9,6,3),(7,5,2),(6,4,2),(3,2,1)] (19,13,6) 0 none = true := rfl

private def naac0aa0aac220a : Tree := .cut .xy naac0aa0aac220a0 naac0aa0aac220a1 naac0aa0aac220a2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac220a : check naac0aa0aac220a [(6,13,6),(5,12,6),(5,10,5),(4,10,4),(3,7,3),(3,6,3),(2,5,2),(2,4,2),(1,2,1)] (6,13,6) 0 none = true := cut_ok .xy hnaac0aa0aac220a0 hnaac0aa0aac220a1 hnaac0aa0aac220a2

private def naac0aa0aac220 : Tree := .force (6,13,6) naac0aa0aac220a
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac220 : check naac0aa0aac220 [(5,12,6),(5,10,5),(4,10,4),(3,7,3),(3,6,3),(2,5,2),(2,4,2),(1,2,1)] (5,12,6) 0 (some (6,13,6)) = true := force_ok (6,13,6) rfl hnaac0aa0aac220a

private def naac0aa0aac221 : Tree := .hit (0,12,6)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac221 : check naac0aa0aac221 [(0,12,6),(0,10,5),(0,10,4),(0,7,3),(0,6,3),(0,5,2),(0,4,2),(0,2,1)] (0,12,6) 0 (some (0,13,6)) = true := rfl

private def naac0aa0aac222 : Tree := .cut .yz (.force (6,13,13) (.cut .xy (.cut .xz (.force (6,21,21) (.force (7,21,21) (.force (7,21,22) (.force (7,23,23) (.hit (9,29,29)))))) (.force (0,21,22) (.force (0,23,23) (.hit (0,29,29)))) (.force (21,21,14) (.force (21,21,15) (.force (22,21,15) (.force (23,23,16) (.hit (29,29,20))))))) (.force (0,21,14) (.force (0,23,16) (.hit (0,29,20)))) (.force (21,14,14) (.force (21,14,15) (.force (21,15,15) (.force (23,16,16) (.hit (29,20,20)))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac222 : check naac0aa0aac222 [(6,12,1),(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (6,12,1) 0 (some (6,13,0)) = true := rfl

private def naac0aa0aac22 : Tree := .cut .xz naac0aa0aac220 naac0aa0aac221 naac0aa0aac222
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac22 : check naac0aa0aac22 [(5,12,1),(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (5,12,1) 0 (some (6,13,0)) = true := cut_ok .xz hnaac0aa0aac220 hnaac0aa0aac221 hnaac0aa0aac222

private def naac0aa0aac2 : Tree := .cut .yz naac0aa0aac20 naac0aa0aac21 naac0aa0aac22
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac2 : check naac0aa0aac2 [(5,11,1),(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (5,11,1) 0 (some (6,13,0)) = true := cut_ok .yz hnaac0aa0aac20 hnaac0aa0aac21 hnaac0aa0aac22

private def naac0aa0aac : Tree := .cut .yz naac0aa0aac0 naac0aa0aac1 naac0aa0aac2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aac : check naac0aa0aac [(5,10,1),(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (5,10,1) 0 (some (6,13,0)) = true := cut_ok .yz hnaac0aa0aac0 hnaac0aa0aac1 hnaac0aa0aac2

private def naac0aa0aa : Tree := .step (6,13,0) naac0aa0aaa naac0aa0aab naac0aa0aac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0aa : check naac0aa0aa [(5,10,0),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (5,10,0) 1 none = true := step_ok (6,13,0) rfl hnaac0aa0aaa hnaac0aa0aab hnaac0aa0aac

private def naac0aa0ab : Tree := .force (6,12,0) (.force (6,13,0) (.cut .xy (.force (6,21,0) (.force (7,21,0) (.hit (9,28,0)))) (.hit (0,28,0)) (.force (21,14,0) (.hit (28,19,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0ab : check naac0aa0ab [(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (5,10,0) 0 none = true := rfl

private def naac0aa0ac : Tree := .cut .xz (.force (5,10,5) (.force (5,12,6) (.force (6,13,6) (.cut .xy (.force (6,21,6) (.force (6,21,7) (.hit (7,24,8)))) (.hit (0,24,8)) (.cut .yz (.force (21,14,21) (.force (21,15,21) (.force (21,15,22) (.hit (24,17,25))))) (.force (21,0,22) (.hit (24,0,25))) (.force (21,21,6) (.force (21,21,7) (.force (21,22,7) (.hit (24,25,8)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0ac : check naac0aa0ac [(4,10,1),(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (4,10,1) 0 (some (5,10,0)) = true := rfl

private def naac0aa0a : Tree := .step (5,10,0) naac0aa0aa naac0aa0ab naac0aa0ac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0a : check naac0aa0a [(4,10,0),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (4,10,0) 1 none = true := step_ok (5,10,0) rfl hnaac0aa0aa hnaac0aa0ab hnaac0aa0ac

private def naac0aa0b : Tree := .force (5,10,0) (.force (5,12,0) (.force (6,13,0) (.force (7,14,0) (.force (7,16,0) (.hit (8,18,0))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0b : check naac0aa0b [(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (4,10,0) 0 none = true := rfl

private def naac0aa0c0 : Tree := .force (4,9,10) (.force (4,10,10) (.force (5,10,10) (.force (5,12,13) (.hit (6,14,15)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c0 : check naac0aa0c0 [(3,7,8),(3,7,7),(3,6,6),(2,5,5),(2,4,4),(1,2,2)] (3,7,8) 0 (some (4,10,10)) = true := rfl

private def naac0aa0c1 : Tree := .force (5,0,10) (.force (5,0,13) (.force (6,0,13) (.cut .xz (.cut .xz (.force (6,0,28) (.force (7,0,28) (.force (7,0,31) (.force (9,0,36) (.hit (10,0,40)))))) (.force (0,0,31) (.force (0,0,36) (.hit (0,0,40)))) (.force (28,0,21) (.force (28,0,22) (.force (31,0,24) (.force (36,0,27) (.hit (40,0,30))))))) (.hit (0,0,18)) (.force (21,0,14) (.force (22,0,16) (.force (24,0,17) (.force (27,0,18) (.hit (30,0,20)))))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c1 : check naac0aa0c1 [(3,0,8),(3,0,7),(3,0,6),(2,0,5),(2,0,4),(1,0,2)] (3,0,8) 0 (some (4,0,10)) = true := rfl

private def naac0aa0c20 : Tree := .force (4,10,10) (.cut .xz (.force (4,10,15) (.force (5,10,15) (.force (5,13,19) (.hit (6,15,22))))) (.hit (0,8,12)) (.force (15,10,10) (.force (15,10,11) (.force (19,13,13) (.force (19,13,14) (.hit (22,15,16)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c20 : check naac0aa0c20 [(3,8,9),(3,7,7),(3,6,6),(2,5,5),(2,4,4),(1,2,2)] (3,8,9) 0 (some (4,10,10)) = true := rfl

private def naac0aa0c21 : Tree := .force (4,0,10) (.cut .xz (.force (4,0,15) (.hit (6,0,21))) (.hit (0,0,12)) (.force (15,0,10) (.force (15,0,11) (.hit (21,0,15)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c21 : check naac0aa0c21 [(3,0,9),(3,0,7),(3,0,6),(2,0,5),(2,0,4),(1,0,2)] (3,0,9) 0 (some (4,0,10)) = true := rfl

private def naac0aa0c22 : Tree := .cut .xz (.force (4,10,4) (.cut .xy (.force (4,15,5) (.force (5,15,5) (.force (5,19,6) (.hit (6,22,7))))) (.hit (0,12,4)) (.force (15,10,5) (.force (15,11,5) (.force (19,13,6) (.force (19,14,6) (.hit (22,16,7)))))))) (.hit (0,9,4)) (.cut .yz (.force (4,10,10) (.force (5,10,10) (.force (5,11,12) (.force (6,13,13) (.cut .xz (.force (6,14,21) (.hit (7,16,24))) (.hit (0,16,24)) (.force (21,14,14) (.force (21,14,15) (.hit (24,16,17))))))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c22 : check naac0aa0c22 [(3,9,1),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (3,9,1) 0 (some (4,10,0)) = true := rfl

private def naac0aa0c2 : Tree := .cut .yz naac0aa0c20 naac0aa0c21 naac0aa0c22
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c2 : check naac0aa0c2 [(3,8,1),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (3,8,1) 0 (some (4,10,0)) = true := cut_ok .yz hnaac0aa0c20 hnaac0aa0c21 hnaac0aa0c22

private def naac0aa0c : Tree := .cut .yz naac0aa0c0 naac0aa0c1 naac0aa0c2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0c : check naac0aa0c [(3,7,1),(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (3,7,1) 0 (some (4,10,0)) = true := cut_ok .yz hnaac0aa0c0 hnaac0aa0c1 hnaac0aa0c2

private def naac0aa0 : Tree := .step (4,10,0) naac0aa0a naac0aa0b naac0aa0c
set_option maxHeartbeats 800000 in
private theorem hnaac0aa0 : check naac0aa0 [(3,7,0),(3,6,0),(2,5,0),(2,4,0),(1,2,0)] (3,7,0) 1 none = true := step_ok (4,10,0) rfl hnaac0aa0a hnaac0aa0b hnaac0aa0c

private def naac0aa1a : Tree := .step (0,14,0) (.step (0,15,0) (.hit (0,19,0)) (.force (0,16,0) (.hit (0,18,0))) (.cut .yz (.force (0,15,15) (.hit (0,19,19))) (.out) (.out))) (.force (0,15,0) (.force (0,18,0) (.hit (0,20,0)))) (.cut .yz (.force (0,14,14) (.force (0,15,15) (.hit (0,19,19)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1a : check naac0aa1a [(0,13,0),(0,7,0),(0,6,0),(0,5,0),(0,4,0),(0,2,0)] (0,13,0) 1 none = true := rfl

private def naac0aa1b : Tree := .force (0,14,0) (.force (0,16,0) (.force (0,19,0) (.hit (0,21,0))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1b : check naac0aa1b [(0,7,0),(0,6,0),(0,5,0),(0,4,0),(0,2,0)] (0,13,0) 0 none = true := rfl

private def naac0aa1c0 : Tree := .force (0,9,10) (.force (0,12,13) (.hit (0,14,15)))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1c0 : check naac0aa1c0 [(0,7,8),(0,7,7),(0,6,6),(0,5,5),(0,4,4),(0,2,2)] (0,7,8) 0 (some (0,13,13)) = true := rfl

private def naac0aa1c1 : Tree := .hit (0,0,8)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1c1 : check naac0aa1c1 [(0,0,8),(0,0,7),(0,0,6),(0,0,5),(0,0,4),(0,0,2)] (0,0,8) 0 (some (0,0,13)) = true := rfl

private def naac0aa1c2 : Tree := .cut .yz (.force (0,10,11) (.force (0,13,13) (.force (0,13,14) (.hit (0,15,16))))) (.hit (0,0,9)) (.cut .yz (.force (0,11,12) (.force (0,13,13) (.force (0,14,14) (.force (0,14,15) (.hit (0,16,17)))))) (.hit (0,0,10)) (.cut .yz (.force (0,12,13) (.force (0,13,13) (.force (0,14,14) (.force (0,15,15) (.hit (0,19,19)))))) (.hit (0,0,11)) (.cut .yz (.force (0,13,13) (.force (0,13,14) (.force (0,14,14) (.force (0,15,15) (.hit (0,19,19)))))) (.hit (0,0,12)) (.cut .yz (.force (0,13,13) (.force (0,14,14) (.force (0,14,15) (.force (0,15,15) (.hit (0,19,19)))))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1c2 : check naac0aa1c2 [(0,8,1),(0,7,0),(0,6,0),(0,5,0),(0,4,0),(0,2,0)] (0,8,1) 0 (some (0,13,0)) = true := rfl

private def naac0aa1c : Tree := .cut .yz naac0aa1c0 naac0aa1c1 naac0aa1c2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1c : check naac0aa1c [(0,7,1),(0,7,0),(0,6,0),(0,5,0),(0,4,0),(0,2,0)] (0,7,1) 0 (some (0,13,0)) = true := cut_ok .yz hnaac0aa1c0 hnaac0aa1c1 hnaac0aa1c2

private def naac0aa1 : Tree := .step (0,13,0) naac0aa1a naac0aa1b naac0aa1c
set_option maxHeartbeats 800000 in
private theorem hnaac0aa1 : check naac0aa1 [(0,7,0),(0,6,0),(0,5,0),(0,4,0),(0,2,0)] (0,7,0) 1 none = true := step_ok (0,13,0) rfl hnaac0aa1a hnaac0aa1b hnaac0aa1c

private def naac0aa2aaaaa : Tree := .step (16,9,0) (.hit (20,11,0)) (.force (18,9,0) (.hit (20,10,0))) (.cut .xz (.force (16,9,16) (.hit (20,11,20))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaaaa : check naac0aa2aaaaa [(15,9,0),(14,7,0),(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (15,9,0) 1 none = true := rfl

private def naac0aa2aaaab : Tree := .force (16,9,0) (.hit (20,11,0))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaaab : check naac0aa2aaaab [(14,7,0),(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (15,9,0) 0 none = true := rfl

private def naac0aa2aaaac : Tree := .cut .yz (.cut .xy (.force (15,24,9) (.force (16,24,9) (.force (16,25,9) (.hit (20,31,11))))) (.force (0,25,9) (.hit (0,31,11))) (.force (24,8,9) (.force (24,9,9) (.force (25,9,9) (.hit (31,11,11)))))) (.hit (14,0,8)) (.cut .xz (.force (15,9,15) (.force (16,9,16) (.hit (20,11,20)))) (.hit (0,8,15)) (.cut .yz (.force (15,9,9) (.force (16,9,9) (.hit (20,11,11)))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaaac : check naac0aa2aaaac [(14,7,1),(14,7,0),(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (14,7,1) 0 (some (15,9,0)) = true := rfl

private def naac0aa2aaaa : Tree := .step (15,9,0) naac0aa2aaaaa naac0aa2aaaab naac0aa2aaaac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaaa : check naac0aa2aaaa [(14,7,0),(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (14,7,0) 1 none = true := step_ok (15,9,0) rfl hnaac0aa2aaaaa hnaac0aa2aaaab hnaac0aa2aaaac

private def naac0aa2aaab : Tree := .cut .xy (.force (15,24,0) (.force (16,24,0) (.force (16,25,0) (.hit (20,31,0))))) (.force (0,25,0) (.hit (0,31,0))) (.force (24,8,0) (.force (24,9,0) (.force (25,9,0) (.hit (31,11,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaab : check naac0aa2aaab [(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (14,7,0) 0 none = true := rfl

private def naac0aa2aaac : Tree := .cut .xz (.force (14,7,14) (.cut .yz (.force (15,8,24) (.force (15,9,24) (.force (16,9,25) (.hit (20,11,31))))) (.force (16,0,25) (.hit (20,0,31))) (.force (15,24,15) (.force (15,24,16) (.force (16,25,16) (.hit (20,31,20))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaac : check naac0aa2aaac [(13,7,1),(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (13,7,1) 0 (some (14,7,0)) = true := rfl

private def naac0aa2aaa : Tree := .step (14,7,0) naac0aa2aaaa naac0aa2aaab naac0aa2aaac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aaa : check naac0aa2aaa [(13,7,0),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (13,7,0) 1 none = true := step_ok (14,7,0) rfl hnaac0aa2aaaa hnaac0aa2aaab hnaac0aa2aaac

private def naac0aa2aab : Tree := .force (14,7,0) (.force (15,8,0) (.force (15,9,0) (.force (16,9,0) (.hit (20,11,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aab : check naac0aa2aab [(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (13,7,0) 0 none = true := rfl

private def naac0aa2aac : Tree := .cut .xz (.force (12,7,13) (.force (13,7,13) (.force (14,7,14) (.force (15,9,15) (.force (15,9,16) (.hit (17,10,18))))))) (.hit (0,6,11)) (.cut .xz (.force (13,7,13) (.force (13,7,14) (.force (14,7,14) (.force (15,9,15) (.force (16,9,16) (.hit (20,11,20))))))) (.hit (0,6,12)) (.cut .xz (.force (13,7,13) (.force (14,7,14) (.force (14,7,15) (.force (15,9,15) (.force (16,9,16) (.hit (20,11,20))))))) (.force (0,7,13) (.force (0,7,14) (.hit (0,10,20)))) (.cut .yz (.force (13,7,7) (.force (14,7,7) (.force (15,7,8) (.force (15,9,9) (.force (16,9,9) (.hit (20,11,11))))))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aac : check naac0aa2aac [(10,6,1),(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,6,1) 0 (some (13,7,0)) = true := rfl

private def naac0aa2aa : Tree := .step (13,7,0) naac0aa2aaa naac0aa2aab naac0aa2aac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2aa : check naac0aa2aa [(10,6,0),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,6,0) 1 none = true := step_ok (13,7,0) rfl hnaac0aa2aaa hnaac0aa2aab hnaac0aa2aac

private def naac0aa2ab : Tree := .force (12,7,0) (.force (13,7,0) (.force (14,7,0) (.force (16,9,0) (.hit (18,10,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2ab : check naac0aa2ab [(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,6,0) 0 none = true := rfl

private def naac0aa2ac : Tree := .cut .yz (.force (10,6,6) (.force (12,6,7) (.force (13,7,7) (.force (14,7,7) (.force (15,8,9) (.hit (17,9,10))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2ac : check naac0aa2ac [(10,5,1),(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,5,1) 0 (some (10,6,0)) = true := rfl

private def naac0aa2a : Tree := .step (10,6,0) naac0aa2aa naac0aa2ab naac0aa2ac
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2a : check naac0aa2a [(10,5,0),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,5,0) 1 none = true := step_ok (10,6,0) rfl hnaac0aa2aa hnaac0aa2ab hnaac0aa2ac

private def naac0aa2b : Tree := .force (10,6,0) (.force (12,6,0) (.force (13,7,0) (.force (14,7,0) (.hit (19,10,0)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2b : check naac0aa2b [(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,5,0) 0 none = true := rfl

private def naac0aa2c0 : Tree := .force (9,5,10) (.force (10,5,10) (.force (10,6,10) (.force (12,7,13) (.hit (14,8,15)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c0 : check naac0aa2c0 [(7,4,8),(7,4,7),(6,3,6),(5,3,5),(4,2,4),(2,1,2)] (7,4,8) 0 (some (10,5,10)) = true := rfl

private def naac0aa2c1 : Tree := .hit (0,4,8)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c1 : check naac0aa2c1 [(0,4,8),(0,4,7),(0,3,6),(0,3,5),(0,2,4),(0,1,2)] (0,4,8) 0 (some (0,5,10)) = true := rfl

private def naac0aa2c20 : Tree := .force (10,5,10) (.cut .yz (.force (10,5,16) (.force (10,6,16) (.force (13,7,20) (.force (13,7,21) (.hit (15,8,24)))))) (.force (13,0,20) (.force (13,0,21) (.force (14,0,21) (.force (16,0,26) (.force (17,0,27) (.force (18,0,27) (.hit (20,0,30)))))))) (.force (10,16,10) (.force (10,16,11) (.force (13,20,13) (.force (13,21,14) (.hit (15,24,16)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c20 : check naac0aa2c20 [(8,4,9),(7,4,7),(6,3,6),(5,3,5),(4,2,4),(2,1,2)] (8,4,9) 0 (some (10,5,10)) = true := rfl

private def naac0aa2c21 : Tree := .force (0,5,10) (.cut .yz (.force (0,5,16) (.hit (0,8,24))) (.force (0,0,20) (.hit (0,0,26))) (.force (0,16,10) (.force (0,16,11) (.hit (0,24,16)))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c21 : check naac0aa2c21 [(0,4,9),(0,4,7),(0,3,6),(0,3,5),(0,2,4),(0,1,2)] (0,4,9) 0 (some (0,5,10)) = true := rfl

private def naac0aa2c220a0 : Tree := .cut .xy (.force (10,16,16) (.force (11,16,17) (.force (13,20,20) (.force (14,21,21) (.force (14,21,22) (.hit (16,24,25))))))) (.force (0,16,16) (.force (0,16,17) (.force (0,20,20) (.force (0,21,21) (.hit (0,24,24)))))) (.cut .yz (.force (16,5,22) (.force (16,6,22) (.force (20,7,27) (.force (21,7,28) (.force (21,7,29) (.hit (24,8,33))))))) (.force (20,0,27) (.force (21,0,28) (.force (21,0,29) (.force (26,0,36) (.force (27,0,36) (.hit (30,0,40))))))) (.force (16,22,16) (.force (16,22,17) (.force (20,27,20) (.force (21,28,21) (.force (21,29,22) (.hit (24,33,25))))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c220a0 : check naac0aa2c220a0 [(10,5,15),(9,4,14),(7,4,11),(6,3,9),(5,3,8),(4,2,6),(2,1,3)] (10,5,15) 0 none = true := rfl

private def naac0aa2c220a1 : Tree := .hit (9,0,14)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c220a1 : check naac0aa2c220a1 [(10,0,15),(9,0,14),(7,0,11),(6,0,9),(5,0,8),(4,0,6),(2,0,3)] (10,0,15) 0 none = true := rfl

private def naac0aa2c220a2 : Tree := .force (10,16,10) (.force (11,17,12) (.force (13,20,13) (.force (14,21,14) (.force (14,22,15) (.hit (16,25,17))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c220a2 : check naac0aa2c220a2 [(10,15,10),(9,14,10),(7,11,7),(6,9,6),(5,8,5),(4,6,4),(2,3,2)] (10,15,10) 0 none = true := rfl

private def naac0aa2c220a : Tree := .cut .yz naac0aa2c220a0 naac0aa2c220a1 naac0aa2c220a2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c220a : check naac0aa2c220a [(10,5,10),(9,4,10),(7,4,7),(6,3,6),(5,3,5),(4,2,4),(2,1,2)] (10,5,10) 0 none = true := cut_ok .yz hnaac0aa2c220a0 hnaac0aa2c220a1 hnaac0aa2c220a2

private def naac0aa2c220 : Tree := .force (10,5,10) naac0aa2c220a
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c220 : check naac0aa2c220 [(9,4,10),(7,4,7),(6,3,6),(5,3,5),(4,2,4),(2,1,2)] (9,4,10) 0 (some (10,5,10)) = true := force_ok (10,5,10) rfl hnaac0aa2c220a

private def naac0aa2c221 : Tree := .force (0,5,10) (.cut .yz (.cut .yz (.force (0,5,22) (.force (0,6,22) (.force (0,7,27) (.force (0,7,28) (.hit (0,10,40)))))) (.force (0,0,27) (.force (0,0,28) (.force (0,0,29) (.hit (0,0,40))))) (.force (0,22,16) (.force (0,22,17) (.force (0,27,20) (.force (0,28,21) (.hit (0,40,30))))))) (.hit (0,0,14)) (.force (0,16,10) (.force (0,17,12) (.force (0,20,13) (.force (0,21,14) (.hit (0,30,20)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c221 : check naac0aa2c221 [(0,4,10),(0,4,7),(0,3,6),(0,3,5),(0,2,4),(0,1,2)] (0,4,10) 0 (some (0,5,10)) = true := rfl

private def naac0aa2c222 : Tree := .cut .yz (.force (10,5,5) (.cut .xy (.force (10,16,6) (.force (12,17,6) (.force (13,20,7) (.force (14,21,7) (.force (15,22,8) (.hit (17,25,9))))))) (.hit (0,14,5)) (.cut .xy (.force (16,22,6) (.force (17,22,6) (.force (20,27,7) (.force (21,28,7) (.force (22,29,8) (.hit (25,33,9))))))) (.force (0,27,7) (.force (0,28,7) (.force (0,29,8) (.force (0,36,9) (.hit (0,40,10)))))) (.force (22,5,6) (.force (22,6,6) (.force (27,7,7) (.force (28,7,7) (.force (29,7,8) (.hit (33,8,9)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c222 : check naac0aa2c222 [(10,4,1),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (10,4,1) 0 (some (10,5,0)) = true := rfl

private def naac0aa2c22 : Tree := .cut .xz naac0aa2c220 naac0aa2c221 naac0aa2c222
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c22 : check naac0aa2c22 [(9,4,1),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (9,4,1) 0 (some (10,5,0)) = true := cut_ok .xz hnaac0aa2c220 hnaac0aa2c221 hnaac0aa2c222

private def naac0aa2c2 : Tree := .cut .xz naac0aa2c20 naac0aa2c21 naac0aa2c22
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c2 : check naac0aa2c2 [(8,4,1),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (8,4,1) 0 (some (10,5,0)) = true := cut_ok .xz hnaac0aa2c20 hnaac0aa2c21 hnaac0aa2c22

private def naac0aa2c : Tree := .cut .xz naac0aa2c0 naac0aa2c1 naac0aa2c2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2c : check naac0aa2c [(7,4,1),(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (7,4,1) 0 (some (10,5,0)) = true := cut_ok .xz hnaac0aa2c0 hnaac0aa2c1 hnaac0aa2c2

private def naac0aa2 : Tree := .step (10,5,0) naac0aa2a naac0aa2b naac0aa2c
set_option maxHeartbeats 800000 in
private theorem hnaac0aa2 : check naac0aa2 [(7,4,0),(6,3,0),(5,3,0),(4,2,0),(2,1,0)] (7,4,0) 1 none = true := step_ok (10,5,0) rfl hnaac0aa2a hnaac0aa2b hnaac0aa2c

private def naac0aa : Tree := .cut .xy naac0aa0 naac0aa1 naac0aa2
set_option maxHeartbeats 800000 in
private theorem hnaac0aa : check naac0aa [(3,4,0),(3,3,0),(2,3,0),(2,2,0),(1,1,0)] (3,4,0) 1 none = true := cut_ok .xy hnaac0aa0 hnaac0aa1 hnaac0aa2

private def naac0ab : Tree := .force (4,5,0) (.cut .xy (.force (4,10,0) (.force (5,10,0) (.force (5,12,0) (.hit (6,14,0))))) (.force (0,12,0) (.force (0,13,0) (.hit (0,18,0)))) (.force (10,5,0) (.force (10,6,0) (.force (12,7,0) (.hit (14,8,0))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0ab : check naac0ab [(3,3,0),(2,3,0),(2,2,0),(1,1,0)] (3,4,0) 0 none = true := rfl

private def naac0ac : Tree := .cut .yz (.force (3,4,4) (.force (4,4,5) (.cut .xy (.cut .xz (.force (4,10,10) (.force (5,10,10) (.force (5,11,12) (.hit (6,13,14))))) (.force (0,11,12) (.hit (0,13,14))) (.force (10,10,5) (.force (10,10,6) (.force (12,11,7) (.hit (14,13,8)))))) (.hit (0,10,6)) (.force (10,5,5) (.force (10,6,6) (.force (11,6,7) (.hit (13,7,8)))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0ac : check naac0ac [(3,3,1),(3,3,0),(2,3,0),(2,2,0),(1,1,0)] (3,3,1) 0 (some (3,4,0)) = true := rfl

private def naac0a : Tree := .step (3,4,0) naac0aa naac0ab naac0ac
set_option maxHeartbeats 800000 in
private theorem hnaac0a : check naac0a [(3,3,0),(2,3,0),(2,2,0),(1,1,0)] (3,3,0) 1 none = true := step_ok (3,4,0) rfl hnaac0aa hnaac0ab hnaac0ac

private def naac0b : Tree := .force (3,4,0) (.force (4,4,0) (.cut .xy (.force (4,10,0) (.force (5,10,0) (.force (5,11,0) (.hit (7,15,0))))) (.force (0,11,0) (.force (0,14,0) (.hit (0,16,0)))) (.force (10,5,0) (.force (10,6,0) (.force (11,6,0) (.hit (15,8,0)))))))
set_option maxHeartbeats 800000 in
private theorem hnaac0b : check naac0b [(2,3,0),(2,2,0),(1,1,0)] (3,3,0) 0 none = true := rfl

private def naac0c : Tree := .cut .xz (.force (3,3,3) (.force (3,4,3) (.force (3,4,4) (.cut .xy (.force (4,10,4) (.force (4,10,5) (.hit (5,12,6)))) (.hit (0,12,6)) (.cut .yz (.force (10,5,10) (.force (10,6,10) (.force (10,6,11) (.hit (12,7,13))))) (.force (10,0,11) (.hit (12,0,13))) (.force (10,10,4) (.force (10,10,5) (.force (10,11,5) (.hit (12,13,6)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnaac0c : check naac0c [(2,3,1),(2,3,0),(2,2,0),(1,1,0)] (2,3,1) 0 (some (3,3,0)) = true := rfl

private def naac0 : Tree := .step (3,3,0) naac0a naac0b naac0c
set_option maxHeartbeats 800000 in
private theorem hnaac0 : check naac0 [(2,3,0),(2,2,0),(1,1,0)] (2,3,0) 1 (some (3,3,0)) = true := step_ok (3,3,0) rfl hnaac0a hnaac0b hnaac0c

private def naac1 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaac1 : check naac1 [(0,3,0),(0,2,0),(0,1,0)] (0,3,0) 1 (some (0,3,0)) = true := rfl

private def naac2 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnaac2 : check naac2 [(3,1,0),(2,0,0),(1,0,0)] (3,1,0) 1 (some (3,0,0)) = true := rfl

private def naac : Tree := .cut .xy naac0 naac1 naac2
set_option maxHeartbeats 800000 in
private theorem hnaac : check naac [(2,1,0),(2,0,0),(1,0,0)] (2,1,0) 1 (some (3,0,0)) = true := cut_ok .xy hnaac0 hnaac1 hnaac2

private def naa : Tree := .step (3,0,0) naaa naab naac
set_option maxHeartbeats 800000 in
private theorem hnaa : check naa [(2,0,0),(1,0,0)] (2,0,0) 2 none = true := step_ok (3,0,0) rfl hnaaa hnaab hnaac

private def nab : Tree := .fresh (.force (3,0,1) (.force (4,0,1) (.cut .xz (.force (4,0,6) (.force (5,0,6) (.force (6,0,7) (.hit (8,0,10))))) (.force (0,0,7) (.hit (0,0,8))) (.force (6,0,1) (.cut .xz (.force (6,0,8) (.force (7,0,8) (.hit (10,0,12)))) (.force (0,0,9) (.hit (0,0,10))) (.force (8,0,1) (.hit (12,0,2))))))))
set_option maxHeartbeats 800000 in
private theorem hnab : check nab [(1,0,0)] (2,0,0) 1 none = true := rfl

private def nac0aa0aaaa : Tree := .step (5,11,0) (.step (5,12,0) (.hit (7,16,0)) (.force (5,13,0) (.force (5,14,0) (.cut .xy (.force (5,20,0) (.hit (7,26,0))) (.hit (0,12,0)) (.cut .xy (.force (20,34,0) (.hit (23,39,0))) (.force (0,34,0) (.hit (0,39,0))) (.force (34,14,0) (.hit (39,16,0))))))) (.cut .yz (.force (5,12,12) (.hit (7,16,16))) (.out) (.out))) (.force (5,12,0) (.force (5,13,0) (.hit (6,15,0)))) (.cut .yz (.force (5,11,11) (.force (5,12,12) (.hit (7,16,16)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaaa : check nac0aa0aaaa [(5,10,0),(3,9,0),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (5,10,0) 1 none = true := rfl

private def nac0aa0aaab : Tree := .force (5,11,0) (.force (5,12,0) (.cut .xy (.force (5,18,0) (.hit (6,21,0))) (.hit (0,12,0)) (.force (18,12,0) (.force (18,13,0) (.hit (21,15,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaab : check nac0aa0aaab [(3,9,0),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (5,10,0) 0 none = true := rfl

private def nac0aa0aaac0 : Tree := .cut .xy (.force (4,15,5) (.cut .xy (.force (4,20,5) (.hit (5,24,6))) (.hit (0,24,6)) (.force (20,15,5) (.force (20,16,5) (.hit (24,19,6)))))) (.hit (0,12,4)) (.force (15,10,5) (.force (15,11,5) (.force (16,11,5) (.force (16,12,5) (.hit (19,14,6))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaac0 : check nac0aa0aaac0 [(3,9,4),(3,9,3),(3,6,3),(2,6,2),(2,5,2),(2,4,2),(1,3,1),(1,2,1)] (3,9,4) 0 (some (5,10,5)) = true := rfl

private def nac0aa0aaac1 : Tree := .hit (0,9,4)
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaac1 : check nac0aa0aaac1 [(0,9,4),(0,9,3),(0,6,3),(0,6,2),(0,5,2),(0,4,2),(0,3,1),(0,2,1)] (0,9,4) 0 (some (0,10,5)) = true := rfl

private def nac0aa0aaac2 : Tree := .cut .xz (.force (5,10,5) (.force (5,11,5) (.cut .yz (.force (5,11,17) (.force (5,12,17) (.hit (7,16,23)))) (.hit (4,0,14)) (.force (5,17,5) (.hit (7,23,7)))))) (.force (0,10,5) (.hit (0,12,6))) (.cut .yz (.force (5,10,10) (.force (5,11,11) (.cut .xy (.force (5,17,12) (.hit (7,23,16))) (.hit (0,14,10)) (.force (17,11,12) (.force (17,12,12) (.hit (23,16,16))))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaac2 : check nac0aa0aaac2 [(4,9,1),(3,9,0),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (4,9,1) 0 (some (5,10,0)) = true := rfl

private def nac0aa0aaac : Tree := .cut .xz nac0aa0aaac0 nac0aa0aaac1 nac0aa0aaac2
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaac : check nac0aa0aaac [(3,9,1),(3,9,0),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,9,1) 0 (some (5,10,0)) = true := cut_ok .xz hnac0aa0aaac0 hnac0aa0aaac1 hnac0aa0aaac2

private def nac0aa0aaa : Tree := .step (5,10,0) nac0aa0aaaa nac0aa0aaab nac0aa0aaac
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aaa : check nac0aa0aaa [(3,9,0),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,9,0) 1 none = true := step_ok (5,10,0) rfl hnac0aa0aaaa hnac0aa0aaab hnac0aa0aaac

private def nac0aa0aab : Tree := .cut .xy (.force (4,15,0) (.cut .xy (.force (4,20,0) (.force (5,20,0) (.force (5,21,0) (.force (5,22,0) (.hit (7,30,0)))))) (.force (0,21,0) (.force (0,22,0) (.hit (0,31,0)))) (.force (20,15,0) (.force (20,16,0) (.force (21,16,0) (.force (22,17,0) (.hit (30,23,0)))))))) (.hit (0,12,0)) (.force (15,10,0) (.force (15,11,0) (.force (16,11,0) (.force (16,12,0) (.force (17,12,0) (.hit (23,16,0)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aab : check nac0aa0aab [(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,9,0) 0 none = true := rfl

private def nac0aa0aac0 : Tree := .cut .xy (.force (3,12,9) (.force (4,12,9) (.force (4,13,10) (.hit (5,16,12))))) (.force (0,13,10) (.hit (0,16,12))) (.force (12,8,9) (.force (12,9,9) (.force (13,9,10) (.hit (16,11,12)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aac0 : check nac0aa0aac0 [(3,6,7),(3,6,6),(2,6,6),(2,5,5),(2,4,4),(1,3,3),(1,2,2)] (3,6,7) 0 (some (3,9,9)) = true := rfl

private def nac0aa0aac1 : Tree := .hit (3,0,7)
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aac1 : check nac0aa0aac1 [(3,0,7),(3,0,6),(2,0,6),(2,0,5),(2,0,4),(1,0,3),(1,0,2)] (3,0,7) 0 (some (3,0,9)) = true := rfl

private def nac0aa0aac2 : Tree := .cut .yz (.force (3,9,9) (.force (4,9,10) (.cut .xz (.force (4,10,15) (.hit (5,12,18))) (.hit (0,12,18)) (.force (15,10,10) (.force (15,10,11) (.hit (18,12,13))))))) (.hit (3,0,8)) (.cut .yz (.force (3,9,9) (.cut .xz (.force (4,10,15) (.cut .xy (.cut .xz (.force (4,15,20) (.hit (5,18,24))) (.hit (0,18,24)) (.force (20,15,15) (.force (20,15,16) (.hit (24,18,19))))) (.hit (0,12,12)) (.force (15,10,15) (.force (15,11,16) (.hit (18,13,19)))))) (.hit (0,8,12)) (.force (15,10,10) (.force (15,10,11) (.force (16,11,11) (.force (16,11,12) (.hit (19,13,14)))))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aac2 : check nac0aa0aac2 [(3,7,1),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,7,1) 0 (some (3,9,0)) = true := rfl

private def nac0aa0aac : Tree := .cut .yz nac0aa0aac0 nac0aa0aac1 nac0aa0aac2
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aac : check nac0aa0aac [(3,6,1),(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,6,1) 0 (some (3,9,0)) = true := cut_ok .yz hnac0aa0aac0 hnac0aa0aac1 hnac0aa0aac2

private def nac0aa0aa : Tree := .step (3,9,0) nac0aa0aaa nac0aa0aab nac0aa0aac
set_option maxHeartbeats 800000 in
private theorem hnac0aa0aa : check nac0aa0aa [(3,6,0),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,6,0) 1 none = true := step_ok (3,9,0) rfl hnac0aa0aaa hnac0aa0aab hnac0aa0aac

private def nac0aa0ab : Tree := .cut .xy (.force (3,12,0) (.force (4,12,0) (.force (4,13,0) (.force (5,15,0) (.hit (6,19,0)))))) (.force (0,13,0) (.force (0,15,0) (.force (0,17,0) (.hit (0,21,0))))) (.force (12,8,0) (.force (12,9,0) (.force (13,9,0) (.force (15,10,0) (.hit (19,13,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0ab : check nac0aa0ab [(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (3,6,0) 0 none = true := rfl

private def nac0aa0ac : Tree := .cut .xz (.force (3,6,3) (.cut .yz (.force (3,8,12) (.force (3,9,12) (.force (3,9,13) (.hit (4,11,16))))) (.force (3,0,13) (.hit (4,0,16))) (.force (3,12,3) (.force (3,12,4) (.force (3,13,4) (.hit (4,16,5))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa0ac : check nac0aa0ac [(2,6,1),(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (2,6,1) 0 (some (3,6,0)) = true := rfl

private def nac0aa0a : Tree := .step (3,6,0) nac0aa0aa nac0aa0ab nac0aa0ac
set_option maxHeartbeats 800000 in
private theorem hnac0aa0a : check nac0aa0a [(2,6,0),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (2,6,0) 1 none = true := step_ok (3,6,0) rfl hnac0aa0aa hnac0aa0ab hnac0aa0ac

private def nac0aa0b : Tree := .force (3,6,0) (.force (3,8,0) (.cut .xy (.force (4,15,0) (.force (5,15,0) (.force (5,16,0) (.force (5,17,0) (.hit (6,20,0)))))) (.force (0,16,0) (.force (0,17,0) (.hit (0,20,0)))) (.force (15,10,0) (.force (15,11,0) (.force (16,11,0) (.force (17,12,0) (.hit (20,14,0))))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa0b : check nac0aa0b [(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (2,6,0) 0 none = true := rfl

private def nac0aa0c : Tree := .cut .yz (.force (2,6,6) (.force (3,6,6) (.force (3,7,8) (.force (3,8,9) (.hit (4,10,11)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa0c : check nac0aa0c [(2,5,1),(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (2,5,1) 0 (some (2,6,0)) = true := rfl

private def nac0aa0 : Tree := .step (2,6,0) nac0aa0a nac0aa0b nac0aa0c
set_option maxHeartbeats 800000 in
private theorem hnac0aa0 : check nac0aa0 [(2,5,0),(2,4,0),(1,3,0),(1,2,0)] (2,5,0) 1 none = true := step_ok (2,6,0) rfl hnac0aa0a hnac0aa0b hnac0aa0c

private def nac0aa1a : Tree := .step (0,10,0) (.step (0,11,0) (.hit (0,13,0)) (.force (0,15,0) (.force (0,17,0) (.hit (0,19,0)))) (.cut .yz (.force (0,11,11) (.hit (0,13,13))) (.out) (.out))) (.force (0,11,0) (.force (0,12,0) (.hit (0,14,0)))) (.cut .yz (.force (0,10,10) (.force (0,11,11) (.hit (0,13,13)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa1a : check nac0aa1a [(0,9,0),(0,5,0),(0,4,0),(0,3,0),(0,2,0)] (0,9,0) 1 none = true := rfl

private def nac0aa1b : Tree := .force (0,10,0) (.force (0,12,0) (.force (0,13,0) (.hit (0,15,0))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa1b : check nac0aa1b [(0,5,0),(0,4,0),(0,3,0),(0,2,0)] (0,9,0) 0 none = true := rfl

private def nac0aa1c : Tree := .cut .yz (.force (0,7,8) (.force (0,8,9) (.hit (0,10,11)))) (.hit (0,0,6)) (.cut .yz (.force (0,8,9) (.force (0,9,9) (.force (0,9,10) (.hit (0,11,12))))) (.hit (0,0,7)) (.cut .yz (.force (0,9,9) (.force (0,9,10) (.force (0,10,10) (.force (0,10,11) (.hit (0,12,13)))))) (.hit (0,0,8)) (.cut .yz (.force (0,9,9) (.force (0,10,10) (.force (0,10,11) (.force (0,11,11) (.hit (0,13,13)))))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa1c : check nac0aa1c [(0,5,1),(0,5,0),(0,4,0),(0,3,0),(0,2,0)] (0,5,1) 0 (some (0,9,0)) = true := rfl

private def nac0aa1 : Tree := .step (0,9,0) nac0aa1a nac0aa1b nac0aa1c
set_option maxHeartbeats 800000 in
private theorem hnac0aa1 : check nac0aa1 [(0,5,0),(0,4,0),(0,3,0),(0,2,0)] (0,5,0) 1 none = true := step_ok (0,9,0) rfl hnac0aa1a hnac0aa1b hnac0aa1c

private def nac0aa2aa0aaa : Tree := .step (12,19,0) (.hit (16,25,0)) (.force (13,21,0) (.force (14,21,0) (.force (14,22,0) (.hit (16,25,0))))) (.cut .yz (.force (12,19,19) (.hit (16,25,25))) (.hit (11,0,18)) (.cut .xz (.force (12,19,12) (.hit (16,25,16))) (.hit (0,18,12)) (.cut .yz (.force (12,19,19) (.hit (16,25,25))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0aaa : check nac0aa2aa0aaa [(11,17,0),(10,15,0),(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (11,17,0) 1 none = true := rfl

private def nac0aa2aa0aab : Tree := .force (12,19,0) (.force (13,20,0) (.hit (16,25,0)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0aab : check nac0aa2aa0aab [(10,15,0),(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (11,17,0) 0 none = true := rfl

private def nac0aa2aa0aac : Tree := .cut .yz (.force (11,17,17) (.force (12,18,19) (.force (12,19,19) (.hit (16,25,25))))) (.hit (10,0,16)) (.cut .xz (.force (11,17,11) (.force (12,19,12) (.hit (16,25,16)))) (.force (0,17,11) (.force (0,19,12) (.hit (0,25,16)))) (.cut .yz (.force (11,17,17) (.force (12,19,19) (.hit (16,25,25)))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0aac : check nac0aa2aa0aac [(10,15,1),(10,15,0),(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (10,15,1) 0 (some (11,17,0)) = true := rfl

private def nac0aa2aa0aa : Tree := .step (11,17,0) nac0aa2aa0aaa nac0aa2aa0aab nac0aa2aa0aac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0aa : check nac0aa2aa0aa [(10,15,0),(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (10,15,0) 1 none = true := step_ok (11,17,0) rfl hnac0aa2aa0aaa hnac0aa2aa0aab hnac0aa2aa0aac

private def nac0aa2aa0ab : Tree := .force (11,17,0) (.force (12,18,0) (.force (12,19,0) (.force (13,20,0) (.hit (15,23,0)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0ab : check nac0aa2aa0ab [(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (10,15,0) 0 none = true := rfl

private def nac0aa2aa0ac : Tree := .cut .xz (.force (10,15,10) (.force (11,17,11) (.force (11,18,12) (.force (12,19,12) (.hit (16,25,16)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0ac : check nac0aa2aa0ac [(9,15,1),(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (9,15,1) 0 (some (10,15,0)) = true := rfl

private def nac0aa2aa0a : Tree := .step (10,15,0) nac0aa2aa0aa nac0aa2aa0ab nac0aa2aa0ac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0a : check nac0aa2aa0a [(9,15,0),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (9,15,0) 1 none = true := step_ok (10,15,0) rfl hnac0aa2aa0aa hnac0aa2aa0ab hnac0aa2aa0ac

private def nac0aa2aa0b : Tree := .force (10,15,0) (.force (11,17,0) (.force (11,18,0) (.force (12,19,0) (.hit (16,25,0)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0b : check nac0aa2aa0b [(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (9,15,0) 0 none = true := rfl

private def nac0aa2aa0c0 : Tree := .force (8,13,14) (.force (9,15,15) (.cut .xz (.force (9,15,25) (.hit (11,18,30))) (.hit (0,18,30)) (.force (25,15,15) (.force (25,15,16) (.hit (30,18,19))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c0 : check nac0aa2aa0c0 [(6,10,11),(6,10,10),(6,9,9),(5,8,8),(4,6,6),(3,5,5),(2,3,3)] (6,10,11) 0 (some (9,15,15)) = true := rfl

private def nac0aa2aa0c1 : Tree := .force (8,0,14) (.hit (12,0,20))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c1 : check nac0aa2aa0c1 [(6,0,11),(6,0,10),(6,0,9),(5,0,8),(4,0,6),(3,0,5),(2,0,3)] (6,0,11) 0 (some (9,0,15)) = true := rfl

private def nac0aa2aa0c20 : Tree := .force (8,14,15) (.force (9,15,15) (.cut .xz (.cut .xy (.cut .xz (.force (9,25,35) (.hit (11,30,42))) (.hit (0,30,42)) (.force (35,25,25) (.force (35,25,26) (.hit (42,30,31))))) (.force (0,25,25) (.force (0,25,26) (.hit (0,30,31)))) (.force (25,15,25) (.force (25,16,26) (.hit (30,19,31))))) (.hit (0,11,18)) (.force (25,15,15) (.force (26,16,17) (.hit (31,19,20))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c20 : check nac0aa2aa0c20 [(6,11,12),(6,10,10),(6,9,9),(5,8,8),(4,6,6),(3,5,5),(2,3,3)] (6,11,12) 0 (some (9,15,15)) = true := rfl

private def nac0aa2aa0c21 : Tree := .force (8,0,15) (.force (9,0,15) (.cut .xz (.cut .xz (.force (9,0,35) (.hit (11,0,42))) (.hit (0,0,42)) (.force (35,0,25) (.force (35,0,26) (.hit (42,0,31))))) (.hit (0,0,18)) (.force (25,0,15) (.force (26,0,17) (.hit (31,0,20))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c21 : check nac0aa2aa0c21 [(6,0,12),(6,0,10),(6,0,9),(5,0,8),(4,0,6),(3,0,5),(2,0,3)] (6,0,12) 0 (some (9,0,15)) = true := rfl

private def nac0aa2aa0c220 : Tree := .force (8,15,9) (.force (9,15,9) (.cut .xy (.cut .xy (.force (9,35,10) (.hit (11,42,12))) (.hit (0,42,12)) (.force (35,25,10) (.force (35,26,10) (.hit (42,31,12))))) (.hit (0,18,7)) (.force (25,15,10) (.force (26,17,10) (.hit (31,20,12))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c220 : check nac0aa2aa0c220 [(6,12,7),(6,10,6),(6,9,6),(5,8,5),(4,6,4),(3,5,3),(2,3,2)] (6,12,7) 0 (some (9,15,9)) = true := rfl

private def nac0aa2aa0c221 : Tree := .force (0,15,10) (.force (0,17,10) (.hit (0,20,12)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c221 : check nac0aa2aa0c221 [(0,12,7),(0,10,6),(0,9,6),(0,8,5),(0,6,4),(0,5,3),(0,3,2)] (0,12,7) 0 (some (0,15,9)) = true := rfl

private def nac0aa2aa0c2220 : Tree := .force (9,15,15) (.cut .xz (.force (9,15,25) (.force (10,15,25) (.force (10,17,28) (.hit (12,20,33))))) (.hit (0,12,20)) (.force (25,15,15) (.force (25,15,16) (.force (28,17,17) (.force (28,17,18) (.hit (33,20,21)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c2220 : check nac0aa2aa0c2220 [(7,12,13),(6,10,10),(6,9,9),(5,8,8),(4,6,6),(3,5,5),(2,3,3)] (7,12,13) 0 (some (9,15,15)) = true := rfl

private def nac0aa2aa0c2221 : Tree := .force (9,0,15) (.cut .xz (.force (9,0,25) (.force (10,0,25) (.force (10,0,28) (.hit (12,0,33))))) (.hit (0,0,20)) (.force (25,0,15) (.force (25,0,16) (.force (28,0,17) (.force (28,0,18) (.hit (33,0,21)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c2221 : check nac0aa2aa0c2221 [(7,0,13),(6,0,10),(6,0,9),(5,0,8),(4,0,6),(3,0,5),(2,0,3)] (7,0,13) 0 (some (9,0,15)) = true := rfl

private def nac0aa2aa0c22220 : Tree := .force (9,15,9) (.cut .xy (.force (9,25,10) (.force (10,25,10) (.force (10,28,11) (.hit (12,33,13))))) (.hit (0,20,8)) (.force (25,15,10) (.force (25,16,10) (.force (28,17,11) (.force (28,18,11) (.hit (33,21,13)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c22220 : check nac0aa2aa0c22220 [(7,13,8),(6,10,6),(6,9,6),(5,8,5),(4,6,4),(3,5,3),(2,3,2)] (7,13,8) 0 (some (9,15,9)) = true := rfl

private def nac0aa2aa0c22221 : Tree := .hit (0,13,8)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c22221 : check nac0aa2aa0c22221 [(0,13,8),(0,10,6),(0,9,6),(0,8,5),(0,6,4),(0,5,3),(0,3,2)] (0,13,8) 0 (some (0,15,9)) = true := rfl

private def nac0aa2aa0c22222 : Tree := .cut .yz (.force (9,15,15) (.force (10,15,15) (.force (10,16,17) (.force (11,17,17) (.force (11,18,19) (.hit (13,21,22))))))) (.force (9,0,15) (.hit (12,0,20))) (.cut .xz (.force (9,15,9) (.force (10,15,10) (.force (10,17,11) (.force (11,17,11) (.force (11,19,12) (.hit (13,22,14))))))) (.hit (0,14,9)) (.cut .yz (.force (9,15,15) (.force (10,15,15) (.force (11,17,17) (.force (11,17,18) (.force (12,19,19) (.hit (16,25,25))))))) (.out) (.out)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c22222 : check nac0aa2aa0c22222 [(8,13,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (8,13,1) 0 (some (9,15,0)) = true := rfl

private def nac0aa2aa0c2222 : Tree := .cut .xz nac0aa2aa0c22220 nac0aa2aa0c22221 nac0aa2aa0c22222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c2222 : check nac0aa2aa0c2222 [(7,13,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (7,13,1) 0 (some (9,15,0)) = true := cut_ok .xz hnac0aa2aa0c22220 hnac0aa2aa0c22221 hnac0aa2aa0c22222

private def nac0aa2aa0c222 : Tree := .cut .yz nac0aa2aa0c2220 nac0aa2aa0c2221 nac0aa2aa0c2222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c222 : check nac0aa2aa0c222 [(7,12,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (7,12,1) 0 (some (9,15,0)) = true := cut_ok .yz hnac0aa2aa0c2220 hnac0aa2aa0c2221 hnac0aa2aa0c2222

private def nac0aa2aa0c22 : Tree := .cut .xz nac0aa2aa0c220 nac0aa2aa0c221 nac0aa2aa0c222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c22 : check nac0aa2aa0c22 [(6,12,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (6,12,1) 0 (some (9,15,0)) = true := cut_ok .xz hnac0aa2aa0c220 hnac0aa2aa0c221 hnac0aa2aa0c222

private def nac0aa2aa0c2 : Tree := .cut .yz nac0aa2aa0c20 nac0aa2aa0c21 nac0aa2aa0c22
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c2 : check nac0aa2aa0c2 [(6,11,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (6,11,1) 0 (some (9,15,0)) = true := cut_ok .yz hnac0aa2aa0c20 hnac0aa2aa0c21 hnac0aa2aa0c22

private def nac0aa2aa0c : Tree := .cut .yz nac0aa2aa0c0 nac0aa2aa0c1 nac0aa2aa0c2
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0c : check nac0aa2aa0c [(6,10,1),(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (6,10,1) 0 (some (9,15,0)) = true := cut_ok .yz hnac0aa2aa0c0 hnac0aa2aa0c1 hnac0aa2aa0c2

private def nac0aa2aa0 : Tree := .step (9,15,0) nac0aa2aa0a nac0aa2aa0b nac0aa2aa0c
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa0 : check nac0aa2aa0 [(6,10,0),(6,9,0),(5,8,0),(4,6,0),(3,5,0),(2,3,0)] (6,10,0) 1 none = true := step_ok (9,15,0) rfl hnac0aa2aa0a hnac0aa2aa0b hnac0aa2aa0c

private def nac0aa2aa1aaa : Tree := .step (0,24,0) (.hit (0,27,0)) (.force (0,31,0) (.force (0,32,0) (.hit (0,40,0)))) (.cut .yz (.force (0,24,24) (.hit (0,27,27))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1aaa : check nac0aa2aa1aaa [(0,23,0),(0,19,0),(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,23,0) 1 none = true := rfl

private def nac0aa2aa1aab : Tree := .force (0,24,0) (.hit (0,27,0))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1aab : check nac0aa2aa1aab [(0,19,0),(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,23,0) 0 none = true := rfl

private def nac0aa2aa1aac : Tree := .cut .yz (.force (0,22,23) (.force (0,23,23) (.force (0,24,24) (.hit (0,27,27))))) (.hit (0,0,20)) (.cut .yz (.force (0,23,23) (.force (0,23,24) (.force (0,24,24) (.hit (0,27,27))))) (.hit (0,0,27)) (.cut .yz (.force (0,23,23) (.force (0,24,24) (.hit (0,27,27)))) (.hit (0,0,22)) (.cut .yz (.force (0,23,23) (.force (0,24,24) (.hit (0,27,27)))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1aac : check nac0aa2aa1aac [(0,19,1),(0,19,0),(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,19,1) 0 (some (0,23,0)) = true := rfl

private def nac0aa2aa1aa : Tree := .step (0,23,0) nac0aa2aa1aaa nac0aa2aa1aab nac0aa2aa1aac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1aa : check nac0aa2aa1aa [(0,19,0),(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,19,0) 1 none = true := step_ok (0,23,0) rfl hnac0aa2aa1aaa hnac0aa2aa1aab hnac0aa2aa1aac

private def nac0aa2aa1ab : Tree := .force (0,22,0) (.force (0,23,0) (.force (0,29,0) (.hit (0,32,0))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1ab : check nac0aa2aa1ab [(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,19,0) 0 none = true := rfl

private def nac0aa2aa1ac : Tree := .cut .yz (.force (0,19,19) (.force (0,20,21) (.force (0,22,23) (.hit (0,25,26))))) (.hit (0,0,18)) (.cut .yz (.force (0,19,19) (.force (0,21,22) (.force (0,23,23) (.force (0,23,24) (.hit (0,26,27)))))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1ac : check nac0aa2aa1ac [(0,17,1),(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,17,1) 0 (some (0,19,0)) = true := rfl

private def nac0aa2aa1a : Tree := .step (0,19,0) nac0aa2aa1aa nac0aa2aa1ab nac0aa2aa1ac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1a : check nac0aa2aa1a [(0,17,0),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,17,0) 1 none = true := step_ok (0,19,0) rfl hnac0aa2aa1aa hnac0aa2aa1ab hnac0aa2aa1ac

private def nac0aa2aa1b : Tree := .force (0,19,0) (.force (0,20,0) (.force (0,22,0) (.hit (0,25,0))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1b : check nac0aa2aa1b [(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,17,0) 0 none = true := rfl

private def nac0aa2aa1c0 : Tree := .force (0,13,14) (.force (0,15,16) (.hit (0,18,19)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c0 : check nac0aa2aa1c0 [(0,10,11),(0,10,10),(0,9,9),(0,8,8),(0,6,6),(0,5,5),(0,3,3)] (0,10,11) 0 (some (0,17,17)) = true := rfl

private def nac0aa2aa1c1 : Tree := .hit (0,0,11)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c1 : check nac0aa2aa1c1 [(0,0,11),(0,0,10),(0,0,9),(0,0,8),(0,0,6),(0,0,5),(0,0,3)] (0,0,11) 0 (some (0,0,17)) = true := rfl

private def nac0aa2aa1c20 : Tree := .force (0,14,15) (.force (0,16,17) (.hit (0,19,20)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c20 : check nac0aa2aa1c20 [(0,11,12),(0,10,10),(0,9,9),(0,8,8),(0,6,6),(0,5,5),(0,3,3)] (0,11,12) 0 (some (0,17,17)) = true := rfl

private def nac0aa2aa1c21 : Tree := .hit (0,0,12)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c21 : check nac0aa2aa1c21 [(0,0,12),(0,0,10),(0,0,9),(0,0,8),(0,0,6),(0,0,5),(0,0,3)] (0,0,12) 0 (some (0,0,17)) = true := rfl

private def nac0aa2aa1c22 : Tree := .cut .yz (.force (0,15,16) (.force (0,17,17) (.force (0,17,18) (.hit (0,20,21))))) (.hit (0,0,13)) (.cut .yz (.force (0,16,17) (.force (0,17,17) (.force (0,18,19) (.hit (0,21,22))))) (.hit (0,0,14)) (.cut .yz (.force (0,17,17) (.force (0,17,18) (.force (0,19,19) (.force (0,19,20) (.hit (0,22,23)))))) (.hit (0,0,15)) (.cut .yz (.force (0,17,17) (.force (0,18,19) (.force (0,19,19) (.force (0,20,21) (.hit (0,23,24)))))) (.hit (0,0,16)) (.cut .yz (.force (0,17,17) (.force (0,19,19) (.force (0,19,20) (.force (0,21,22) (.hit (0,24,25)))))) (.out) (.out)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c22 : check nac0aa2aa1c22 [(0,12,1),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,12,1) 0 (some (0,17,0)) = true := rfl

private def nac0aa2aa1c2 : Tree := .cut .yz nac0aa2aa1c20 nac0aa2aa1c21 nac0aa2aa1c22
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c2 : check nac0aa2aa1c2 [(0,11,1),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,11,1) 0 (some (0,17,0)) = true := cut_ok .yz hnac0aa2aa1c20 hnac0aa2aa1c21 hnac0aa2aa1c22

private def nac0aa2aa1c : Tree := .cut .yz nac0aa2aa1c0 nac0aa2aa1c1 nac0aa2aa1c2
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1c : check nac0aa2aa1c [(0,10,1),(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,10,1) 0 (some (0,17,0)) = true := cut_ok .yz hnac0aa2aa1c0 hnac0aa2aa1c1 hnac0aa2aa1c2

private def nac0aa2aa1 : Tree := .step (0,17,0) nac0aa2aa1a nac0aa2aa1b nac0aa2aa1c
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa1 : check nac0aa2aa1 [(0,10,0),(0,9,0),(0,8,0),(0,6,0),(0,5,0),(0,3,0)] (0,10,0) 1 none = true := step_ok (0,17,0) rfl hnac0aa2aa1a hnac0aa2aa1b hnac0aa2aa1c

private def nac0aa2aa2aaa : Tree := .step (19,7,0) (.hit (25,9,0)) (.force (21,7,0) (.force (21,8,0) (.force (22,8,0) (.hit (25,9,0))))) (.cut .xz (.force (19,7,19) (.hit (25,9,25))) (.hit (0,6,18)) (.cut .xz (.force (19,7,19) (.hit (25,9,25))) (.force (0,7,19) (.hit (0,9,25))) (.cut .yz (.force (19,7,7) (.hit (25,9,9))) (.out) (.out))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2aaa : check nac0aa2aa2aaa [(17,6,0),(15,6,0),(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (17,6,0) 1 none = true := rfl

private def nac0aa2aa2aab : Tree := .force (19,7,0) (.force (20,7,0) (.hit (25,9,0)))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2aab : check nac0aa2aa2aab [(15,6,0),(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (17,6,0) 0 none = true := rfl

private def nac0aa2aa2aac : Tree := .cut .xz (.force (17,6,17) (.force (18,7,19) (.force (19,7,19) (.hit (25,9,25))))) (.hit (0,6,16)) (.cut .xz (.force (17,6,17) (.force (19,7,19) (.hit (25,9,25)))) (.out) (.out))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2aac : check nac0aa2aa2aac [(15,6,1),(15,6,0),(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,6,1) 0 (some (17,6,0)) = true := rfl

private def nac0aa2aa2aa : Tree := .step (17,6,0) nac0aa2aa2aaa nac0aa2aa2aab nac0aa2aa2aac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2aa : check nac0aa2aa2aa [(15,6,0),(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,6,0) 1 none = true := step_ok (17,6,0) rfl hnac0aa2aa2aaa hnac0aa2aa2aab hnac0aa2aa2aac

private def nac0aa2aa2ab : Tree := .force (17,6,0) (.force (18,7,0) (.force (19,7,0) (.hit (25,9,0))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2ab : check nac0aa2aa2ab [(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,6,0) 0 none = true := rfl

private def nac0aa2aa2ac : Tree := .cut .yz (.force (15,6,6) (.force (17,6,6) (.force (18,6,7) (.force (19,7,7) (.hit (25,9,9)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2ac : check nac0aa2aa2ac [(15,5,1),(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,5,1) 0 (some (15,6,0)) = true := rfl

private def nac0aa2aa2a : Tree := .step (15,6,0) nac0aa2aa2aa nac0aa2aa2ab nac0aa2aa2ac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2a : check nac0aa2aa2a [(15,5,0),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,5,0) 1 none = true := step_ok (15,6,0) rfl hnac0aa2aa2aa hnac0aa2aa2ab hnac0aa2aa2ac

private def nac0aa2aa2b : Tree := .force (15,6,0) (.force (17,6,0) (.force (18,6,0) (.force (19,7,0) (.force (20,7,0) (.hit (23,8,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2b : check nac0aa2aa2b [(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,5,0) 0 none = true := rfl

private def nac0aa2aa2c0 : Tree := .force (13,5,14) (.force (15,5,15) (.force (15,6,15) (.force (15,6,16) (.hit (18,7,19)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c0 : check nac0aa2aa2c0 [(10,4,11),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (10,4,11) 0 (some (15,5,15)) = true := rfl

private def nac0aa2aa2c1 : Tree := .hit (0,4,11)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c1 : check nac0aa2aa2c1 [(0,4,11),(0,4,10),(0,3,9),(0,3,8),(0,2,6),(0,2,5),(0,1,3)] (0,4,11) 0 (some (0,5,15)) = true := rfl

private def nac0aa2aa2c20 : Tree := .force (14,5,15) (.force (15,5,15) (.force (15,6,15) (.force (16,6,17) (.hit (19,7,20)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c20 : check nac0aa2aa2c20 [(11,4,12),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (11,4,12) 0 (some (15,5,15)) = true := rfl

private def nac0aa2aa2c21 : Tree := .hit (0,4,12)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c21 : check nac0aa2aa2c21 [(0,4,12),(0,4,10),(0,3,9),(0,3,8),(0,2,6),(0,2,5),(0,1,3)] (0,4,12) 0 (some (0,5,15)) = true := rfl

private def nac0aa2aa2c220 : Tree := .force (15,5,15) (.cut .yz (.force (15,5,21) (.force (15,6,21) (.force (17,6,23) (.force (17,6,24) (.hit (20,7,28)))))) (.force (17,0,23) (.force (17,0,24) (.hit (20,0,28)))) (.force (15,21,15) (.force (15,21,16) (.force (17,23,17) (.force (17,24,18) (.hit (20,28,21)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c220 : check nac0aa2aa2c220 [(12,4,13),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (12,4,13) 0 (some (15,5,15)) = true := rfl

private def nac0aa2aa2c221 : Tree := .force (0,5,15) (.hit (0,6,18))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c221 : check nac0aa2aa2c221 [(0,4,13),(0,4,10),(0,3,9),(0,3,8),(0,2,6),(0,2,5),(0,1,3)] (0,4,13) 0 (some (0,5,15)) = true := rfl

private def nac0aa2aa2c2220 : Tree := .force (15,5,15) (.cut .yz (.cut .xy (.force (15,21,21) (.force (16,21,22) (.force (17,23,23) (.force (18,24,25) (.hit (21,28,29)))))) (.force (0,21,21) (.hit (0,28,28))) (.cut .yz (.force (21,5,27) (.force (21,6,27) (.force (23,6,29) (.force (24,6,31) (.hit (28,7,36)))))) (.force (23,0,29) (.force (24,0,31) (.hit (28,0,36)))) (.force (21,27,21) (.force (21,27,22) (.force (23,29,23) (.force (24,31,25) (.hit (28,36,29)))))))) (.hit (13,0,18)) (.force (15,21,15) (.force (16,22,17) (.force (17,23,17) (.force (18,25,19) (.hit (21,29,22)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c2220 : check nac0aa2aa2c2220 [(13,4,14),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (13,4,14) 0 (some (15,5,15)) = true := rfl

private def nac0aa2aa2c2221 : Tree := .force (0,5,15) (.cut .yz (.cut .yz (.force (0,5,27) (.force (0,6,27) (.force (0,6,29) (.force (0,6,31) (.hit (0,7,36)))))) (.force (0,0,29) (.force (0,0,31) (.hit (0,0,36)))) (.force (0,27,21) (.force (0,27,22) (.force (0,29,23) (.force (0,31,25) (.hit (0,36,29))))))) (.hit (0,0,18)) (.force (0,21,15) (.force (0,22,17) (.force (0,23,17) (.force (0,25,19) (.hit (0,29,22)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c2221 : check nac0aa2aa2c2221 [(0,4,14),(0,4,10),(0,3,9),(0,3,8),(0,2,6),(0,2,5),(0,1,3)] (0,4,14) 0 (some (0,5,15)) = true := rfl

private def nac0aa2aa2c22220a00 : Tree := .force (15,21,21) (.force (17,22,23) (.force (17,23,23) (.force (19,25,26) (.hit (22,29,30)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a00 : check nac0aa2aa2c22220a00 [(15,20,20),(14,18,19),(10,14,14),(9,12,12),(8,11,11),(6,8,8),(5,7,7),(3,4,4)] (15,20,20) 0 none = true := rfl

private def nac0aa2aa2c22220a01 : Tree := .force (0,21,21) (.hit (0,28,28))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a01 : check nac0aa2aa2c22220a01 [(0,20,20),(0,18,19),(0,14,14),(0,12,12),(0,11,11),(0,8,8),(0,7,7),(0,4,4)] (0,20,20) 0 none = true := rfl

private def nac0aa2aa2c22220a02 : Tree := .cut .yz (.cut .xy (.force (21,27,27) (.force (22,27,28) (.force (23,29,29) (.force (25,31,32) (.hit (29,36,37)))))) (.force (0,27,27) (.force (0,27,28) (.force (0,29,29) (.force (0,31,32) (.hit (0,36,37)))))) (.cut .yz (.force (27,5,33) (.force (27,6,33) (.force (29,6,35) (.force (31,6,38) (.hit (36,7,44)))))) (.force (29,0,35) (.force (31,0,38) (.hit (36,0,44)))) (.force (27,33,27) (.force (27,33,28) (.force (29,35,29) (.force (31,38,32) (.hit (36,44,37)))))))) (.hit (18,0,23)) (.force (21,27,21) (.force (22,28,23) (.force (23,29,23) (.force (25,32,26) (.hit (29,37,30))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a02 : check nac0aa2aa2c22220a02 [(20,5,20),(18,4,19),(14,4,14),(12,3,12),(11,3,11),(8,2,8),(7,2,7),(4,1,4)] (20,5,20) 0 none = true := rfl

private def nac0aa2aa2c22220a0 : Tree := .cut .xy nac0aa2aa2c22220a00 nac0aa2aa2c22220a01 nac0aa2aa2c22220a02
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a0 : check nac0aa2aa2c22220a0 [(15,5,20),(14,4,19),(10,4,14),(9,3,12),(8,3,11),(6,2,8),(5,2,7),(3,1,4)] (15,5,20) 0 none = true := cut_ok .xy hnac0aa2aa2c22220a00 hnac0aa2aa2c22220a01 hnac0aa2aa2c22220a02

private def nac0aa2aa2c22220a1 : Tree := .hit (14,0,19)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a1 : check nac0aa2aa2c22220a1 [(15,0,20),(14,0,19),(10,0,14),(9,0,12),(8,0,11),(6,0,8),(5,0,7),(3,0,4)] (15,0,20) 0 none = true := rfl

private def nac0aa2aa2c22220a2 : Tree := .force (15,21,15) (.force (17,23,17) (.force (17,23,18) (.force (19,26,19) (.hit (25,34,25)))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a2 : check nac0aa2aa2c22220a2 [(15,20,15),(14,19,15),(10,14,10),(9,12,9),(8,11,8),(6,8,6),(5,7,5),(3,4,3)] (15,20,15) 0 none = true := rfl

private def nac0aa2aa2c22220a : Tree := .cut .yz nac0aa2aa2c22220a0 nac0aa2aa2c22220a1 nac0aa2aa2c22220a2
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220a : check nac0aa2aa2c22220a [(15,5,15),(14,4,15),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (15,5,15) 0 none = true := cut_ok .yz hnac0aa2aa2c22220a0 hnac0aa2aa2c22220a1 hnac0aa2aa2c22220a2

private def nac0aa2aa2c22220 : Tree := .force (15,5,15) nac0aa2aa2c22220a
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22220 : check nac0aa2aa2c22220 [(14,4,15),(10,4,10),(9,3,9),(8,3,8),(6,2,6),(5,2,5),(3,1,3)] (14,4,15) 0 (some (15,5,15)) = true := force_ok (15,5,15) rfl hnac0aa2aa2c22220a

private def nac0aa2aa2c22221 : Tree := .force (0,5,15) (.cut .yz (.cut .yz (.cut .yz (.force (0,5,33) (.force (0,6,33) (.force (0,6,35) (.force (0,6,38) (.hit (0,7,44)))))) (.force (0,0,35) (.force (0,0,38) (.hit (0,0,44)))) (.force (0,33,27) (.force (0,33,28) (.force (0,35,29) (.force (0,38,32) (.hit (0,44,37))))))) (.hit (0,0,23)) (.force (0,27,21) (.force (0,28,23) (.force (0,29,23) (.force (0,32,26) (.hit (0,37,30))))))) (.hit (0,0,19)) (.force (0,21,15) (.force (0,23,17) (.force (0,23,18) (.force (0,26,19) (.hit (0,34,25)))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22221 : check nac0aa2aa2c22221 [(0,4,15),(0,4,10),(0,3,9),(0,3,8),(0,2,6),(0,2,5),(0,1,3)] (0,4,15) 0 (some (0,5,15)) = true := rfl

private def nac0aa2aa2c22222 : Tree := .cut .yz (.force (15,5,5) (.cut .xy (.force (15,21,6) (.force (17,23,6) (.force (18,23,6) (.force (19,26,7) (.hit (25,34,9)))))) (.hit (0,19,5)) (.cut .xy (.force (21,27,6) (.force (23,28,6) (.force (23,29,6) (.force (26,32,7) (.hit (30,37,8)))))) (.hit (0,23,5)) (.cut .xy (.force (27,33,6) (.force (28,33,6) (.force (29,35,6) (.force (32,38,7) (.hit (37,44,8)))))) (.force (0,35,6) (.force (0,38,7) (.hit (0,44,8)))) (.force (33,5,6) (.force (33,6,6) (.force (35,6,6) (.force (38,6,7) (.hit (44,7,8)))))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22222 : check nac0aa2aa2c22222 [(15,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (15,4,1) 0 (some (15,5,0)) = true := rfl

private def nac0aa2aa2c2222 : Tree := .cut .xz nac0aa2aa2c22220 nac0aa2aa2c22221 nac0aa2aa2c22222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c2222 : check nac0aa2aa2c2222 [(14,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (14,4,1) 0 (some (15,5,0)) = true := cut_ok .xz hnac0aa2aa2c22220 hnac0aa2aa2c22221 hnac0aa2aa2c22222

private def nac0aa2aa2c222 : Tree := .cut .xz nac0aa2aa2c2220 nac0aa2aa2c2221 nac0aa2aa2c2222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c222 : check nac0aa2aa2c222 [(13,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (13,4,1) 0 (some (15,5,0)) = true := cut_ok .xz hnac0aa2aa2c2220 hnac0aa2aa2c2221 hnac0aa2aa2c2222

private def nac0aa2aa2c22 : Tree := .cut .xz nac0aa2aa2c220 nac0aa2aa2c221 nac0aa2aa2c222
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c22 : check nac0aa2aa2c22 [(12,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (12,4,1) 0 (some (15,5,0)) = true := cut_ok .xz hnac0aa2aa2c220 hnac0aa2aa2c221 hnac0aa2aa2c222

private def nac0aa2aa2c2 : Tree := .cut .xz nac0aa2aa2c20 nac0aa2aa2c21 nac0aa2aa2c22
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c2 : check nac0aa2aa2c2 [(11,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (11,4,1) 0 (some (15,5,0)) = true := cut_ok .xz hnac0aa2aa2c20 hnac0aa2aa2c21 hnac0aa2aa2c22

private def nac0aa2aa2c : Tree := .cut .xz nac0aa2aa2c0 nac0aa2aa2c1 nac0aa2aa2c2
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2c : check nac0aa2aa2c [(10,4,1),(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (10,4,1) 0 (some (15,5,0)) = true := cut_ok .xz hnac0aa2aa2c0 hnac0aa2aa2c1 hnac0aa2aa2c2

private def nac0aa2aa2 : Tree := .step (15,5,0) nac0aa2aa2a nac0aa2aa2b nac0aa2aa2c
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa2 : check nac0aa2aa2 [(10,4,0),(9,3,0),(8,3,0),(6,2,0),(5,2,0),(3,1,0)] (10,4,0) 1 none = true := step_ok (15,5,0) rfl hnac0aa2aa2a hnac0aa2aa2b hnac0aa2aa2c

private def nac0aa2aa : Tree := .cut .xy nac0aa2aa0 nac0aa2aa1 nac0aa2aa2
set_option maxHeartbeats 800000 in
private theorem hnac0aa2aa : check nac0aa2aa [(6,4,0),(6,3,0),(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (6,4,0) 1 none = true := cut_ok .xy hnac0aa2aa0 hnac0aa2aa1 hnac0aa2aa2

private def nac0aa2ab : Tree := .force (8,5,0) (.force (10,5,0) (.force (11,6,0) (.force (11,7,0) (.force (12,7,0) (.hit (14,8,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2ab : check nac0aa2ab [(6,3,0),(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (6,4,0) 0 none = true := rfl

private def nac0aa2ac : Tree := .cut .yz (.force (6,4,4) (.force (8,4,5) (.cut .xz (.force (9,5,15) (.hit (11,6,18))) (.hit (0,6,18)) (.force (15,5,5) (.force (15,5,6) (.hit (18,6,7))))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2ac : check nac0aa2ac [(6,3,1),(6,3,0),(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (6,3,1) 0 (some (6,4,0)) = true := rfl

private def nac0aa2a : Tree := .step (6,4,0) nac0aa2aa nac0aa2ab nac0aa2ac
set_option maxHeartbeats 800000 in
private theorem hnac0aa2a : check nac0aa2a [(6,3,0),(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (6,3,0) 1 none = true := step_ok (6,4,0) rfl hnac0aa2aa hnac0aa2ab hnac0aa2ac

private def nac0aa2b : Tree := .force (6,4,0) (.force (8,4,0) (.force (9,5,0) (.cut .xy (.force (9,15,0) (.force (10,15,0) (.hit (13,20,0)))) (.hit (0,20,0)) (.force (15,5,0) (.hit (20,7,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0aa2b : check nac0aa2b [(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (6,3,0) 0 none = true := rfl

private def nac0aa2c : Tree := .cut .xz (.force (6,3,6) (.force (6,4,6) (.force (7,4,8) (.force (8,5,9) (.hit (10,6,11)))))) (.out) (.out)
set_option maxHeartbeats 800000 in
private theorem hnac0aa2c : check nac0aa2c [(5,3,1),(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (5,3,1) 0 (some (6,3,0)) = true := rfl

private def nac0aa2 : Tree := .step (6,3,0) nac0aa2a nac0aa2b nac0aa2c
set_option maxHeartbeats 800000 in
private theorem hnac0aa2 : check nac0aa2 [(5,3,0),(4,2,0),(3,2,0),(2,1,0)] (5,3,0) 1 none = true := step_ok (6,3,0) rfl hnac0aa2a hnac0aa2b hnac0aa2c

private def nac0aa : Tree := .cut .xy nac0aa0 nac0aa1 nac0aa2
set_option maxHeartbeats 800000 in
private theorem hnac0aa : check nac0aa [(2,3,0),(2,2,0),(1,2,0),(1,1,0)] (2,3,0) 1 none = true := cut_ok .xy hnac0aa0 hnac0aa1 hnac0aa2

private def nac0ab : Tree := .cut .xy (.force (2,6,0) (.force (3,6,0) (.force (3,7,0) (.force (3,8,0) (.hit (4,10,0)))))) (.force (0,7,0) (.force (0,8,0) (.force (0,9,0) (.hit (0,11,0))))) (.force (6,3,0) (.force (6,4,0) (.force (7,4,0) (.force (8,5,0) (.hit (10,6,0))))))
set_option maxHeartbeats 800000 in
private theorem hnac0ab : check nac0ab [(2,2,0),(1,2,0),(1,1,0)] (2,3,0) 0 none = true := rfl

private def nac0ac0a0 : Tree := .cut .xz (.force (2,6,6) (.force (3,6,6) (.force (3,6,7) (.force (3,7,8) (.hit (4,9,10)))))) (.force (0,6,7) (.force (0,7,8) (.hit (0,9,10)))) (.force (6,6,3) (.force (6,6,4) (.force (7,6,4) (.force (8,7,5) (.hit (10,9,6))))))
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a0 : check nac0ac0a0 [(2,5,3),(2,4,3),(2,4,2),(1,3,2),(1,2,1)] (2,5,3) 0 none = true := rfl

private def nac0ac0a1aa : Tree := .cut .yz (.force (0,8,14) (.force (0,10,15) (.force (0,11,17) (.force (0,11,18) (.force (0,12,21) (.cut .yz (.force (0,13,35) (.hit (0,18,48))) (.hit (0,0,30)) (.force (0,35,21) (.force (0,35,22) (.hit (0,48,30)))))))))) (.hit (0,0,12)) (.cut .yz (.force (0,14,20) (.force (0,15,20) (.force (0,17,23) (.force (0,18,25) (.force (0,21,28) (.force (0,21,30) (.force (0,22,31) (.hit (0,30,42))))))))) (.force (0,0,23) (.force (0,0,25) (.force (0,0,28) (.hit (0,0,35))))) (.force (0,20,5) (.force (0,20,6) (.force (0,23,6) (.force (0,25,7) (.force (0,28,7) (.force (0,30,9) (.force (0,31,9) (.hit (0,42,12))))))))))
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a1aa : check nac0ac0a1aa [(0,7,5),(0,6,3),(0,5,3),(0,4,3),(0,4,2),(0,3,2),(0,2,1)] (0,7,5) 0 none = true := rfl

private def nac0ac0a1a : Tree := .force (0,7,5) nac0ac0a1aa
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a1a : check nac0ac0a1a [(0,6,3),(0,5,3),(0,4,3),(0,4,2),(0,3,2),(0,2,1)] (0,6,3) 0 none = true := force_ok (0,7,5) rfl hnac0ac0a1aa

private def nac0ac0a1 : Tree := .force (0,6,3) nac0ac0a1a
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a1 : check nac0ac0a1 [(0,5,3),(0,4,3),(0,4,2),(0,3,2),(0,2,1)] (0,5,3) 0 none = true := force_ok (0,6,3) rfl hnac0ac0a1a

private def nac0ac0a2 : Tree := .force (6,3,3) (.force (6,3,4) (.force (6,4,4) (.force (7,4,5) (.hit (9,5,6)))))
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a2 : check nac0ac0a2 [(5,3,3),(4,2,3),(4,2,2),(3,2,2),(2,1,1)] (5,3,3) 0 none = true := rfl

private def nac0ac0a : Tree := .cut .xy nac0ac0a0 nac0ac0a1 nac0ac0a2
set_option maxHeartbeats 800000 in
private theorem hnac0ac0a : check nac0ac0a [(2,3,3),(2,2,3),(2,2,2),(1,2,2),(1,1,1)] (2,3,3) 0 none = true := cut_ok .xy hnac0ac0a0 hnac0ac0a1 hnac0ac0a2

private def nac0ac0 : Tree := .force (2,3,3) nac0ac0a
set_option maxHeartbeats 800000 in
private theorem hnac0ac0 : check nac0ac0 [(2,2,3),(2,2,2),(1,2,2),(1,1,1)] (2,2,3) 0 (some (2,3,3)) = true := force_ok (2,3,3) rfl hnac0ac0a

private def nac0ac1 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac0ac1 : check nac0ac1 [(2,0,3),(2,0,2),(1,0,2),(1,0,1)] (2,0,3) 0 (some (2,0,3)) = true := rfl

private def nac0ac2 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac0ac2 : check nac0ac2 [(2,3,1),(2,2,0),(1,2,0),(1,1,0)] (2,3,1) 0 (some (2,3,0)) = true := rfl

private def nac0ac : Tree := .cut .yz nac0ac0 nac0ac1 nac0ac2
set_option maxHeartbeats 800000 in
private theorem hnac0ac : check nac0ac [(2,2,1),(2,2,0),(1,2,0),(1,1,0)] (2,2,1) 0 (some (2,3,0)) = true := cut_ok .yz hnac0ac0 hnac0ac1 hnac0ac2

private def nac0a : Tree := .step (2,3,0) nac0aa nac0ab nac0ac
set_option maxHeartbeats 800000 in
private theorem hnac0a : check nac0a [(2,2,0),(1,2,0),(1,1,0)] (2,2,0) 1 none = true := step_ok (2,3,0) rfl hnac0aa hnac0ab hnac0ac

private def nac0b : Tree := .force (2,3,0) (.force (2,4,0) (.force (3,4,0) (.cut .xy (.force (3,9,0) (.force (4,9,0) (.force (5,11,0) (.hit (6,14,0))))) (.force (0,11,0) (.force (0,16,0) (.force (0,17,0) (.hit (0,22,0))))) (.force (9,5,0) (.force (9,6,0) (.force (11,6,0) (.hit (14,8,0))))))))
set_option maxHeartbeats 800000 in
private theorem hnac0b : check nac0b [(1,2,0),(1,1,0)] (2,2,0) 0 none = true := rfl

private def nac0c0aa0 : Tree := .force (2,3,6) (.cut .xy (.force (2,6,6) (.cut .xz (.force (2,6,9) (.hit (3,8,12))) (.hit (0,8,12)) (.force (9,6,6) (.force (9,6,7) (.hit (12,8,9)))))) (.force (0,6,7) (.hit (0,8,9))) (.force (6,3,6) (.force (6,4,6) (.force (6,4,7) (.hit (8,5,9))))))
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa0 : check nac0c0aa0 [(2,3,5),(2,2,4),(1,2,4),(1,2,3),(1,1,2)] (2,3,5) 0 none = true := rfl

private def nac0c0aa10 : Tree := .force (2,0,9) (.cut .xz (.force (2,0,12) (.force (3,0,12) (.force (3,0,18) (.force (4,0,19) (.cut .xz (.force (4,0,25) (.hit (6,0,36))) (.hit (0,0,20)) (.force (25,0,20) (.force (25,0,21) (.hit (36,0,30))))))))) (.force (0,0,18) (.force (0,0,19) (.force (0,0,20) (.hit (0,0,24))))) (.force (12,0,9) (.force (12,0,10) (.force (18,0,15) (.force (19,0,15) (.force (20,0,15) (.force (21,0,16) (.force (21,0,17) (.hit (30,0,24))))))))))
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa10 : check nac0c0aa10 [(2,0,7),(2,0,6),(1,0,5),(1,0,4),(1,0,3)] (2,0,7) 0 none = true := rfl

private def nac0c0aa11 : Tree := .hit (0,0,10)
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa11 : check nac0c0aa11 [(0,0,7),(0,0,6),(0,0,5),(0,0,4),(0,0,3)] (0,0,7) 0 none = true := rfl

private def nac0c0aa12 : Tree := .force (9,0,6) (.force (9,0,7) (.force (10,0,8) (.force (15,0,10) (.force (15,0,11) (.cut .xz (.force (15,0,27) (.force (16,0,27) (.force (17,0,30) (.hit (24,0,42))))) (.hit (0,0,25)) (.force (27,0,11) (.force (27,0,12) (.force (30,0,13) (.hit (42,0,18))))))))))
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa12 : check nac0c0aa12 [(7,0,5),(6,0,4),(5,0,4),(4,0,3),(3,0,2)] (7,0,5) 0 none = true := rfl

private def nac0c0aa1 : Tree := .cut .xz nac0c0aa10 nac0c0aa11 nac0c0aa12
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa1 : check nac0c0aa1 [(2,0,5),(2,0,4),(1,0,4),(1,0,3),(1,0,2)] (2,0,5) 0 none = true := cut_ok .xz hnac0c0aa10 hnac0c0aa11 hnac0c0aa12

private def nac0c0aa2 : Tree := .force (2,6,2) (.force (2,6,3) (.cut .xy (.force (2,9,3) (.hit (3,12,4))) (.hit (0,12,4)) (.force (9,6,3) (.force (9,7,3) (.hit (12,9,4))))))
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa2 : check nac0c0aa2 [(2,5,2),(2,4,2),(1,4,2),(1,3,1),(1,2,1)] (2,5,2) 0 none = true := rfl

private def nac0c0aa : Tree := .cut .yz nac0c0aa0 nac0c0aa1 nac0c0aa2
set_option maxHeartbeats 800000 in
private theorem hnac0c0aa : check nac0c0aa [(2,3,2),(2,2,2),(1,2,2),(1,2,1),(1,1,1)] (2,3,2) 0 none = true := cut_ok .yz hnac0c0aa0 hnac0c0aa1 hnac0c0aa2

private def nac0c0a : Tree := .force (2,3,2) nac0c0aa
set_option maxHeartbeats 800000 in
private theorem hnac0c0a : check nac0c0a [(2,2,2),(1,2,2),(1,2,1),(1,1,1)] (2,2,2) 0 none = true := force_ok (2,3,2) rfl hnac0c0aa

private def nac0c0 : Tree := .force (2,2,2) nac0c0a
set_option maxHeartbeats 800000 in
private theorem hnac0c0 : check nac0c0 [(1,2,2),(1,2,1),(1,1,1)] (1,2,2) 0 (some (2,2,2)) = true := force_ok (2,2,2) rfl hnac0c0a

private def nac0c1 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac0c1 : check nac0c1 [(0,2,2),(0,2,1),(0,1,1)] (0,2,2) 0 (some (0,2,2)) = true := rfl

private def nac0c2 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac0c2 : check nac0c2 [(2,2,1),(1,2,0),(1,1,0)] (2,2,1) 0 (some (2,2,0)) = true := rfl

private def nac0c : Tree := .cut .xz nac0c0 nac0c1 nac0c2
set_option maxHeartbeats 800000 in
private theorem hnac0c : check nac0c [(1,2,1),(1,2,0),(1,1,0)] (1,2,1) 0 (some (2,2,0)) = true := cut_ok .xz hnac0c0 hnac0c1 hnac0c2

private def nac0 : Tree := .step (2,2,0) nac0a nac0b nac0c
set_option maxHeartbeats 800000 in
private theorem hnac0 : check nac0 [(1,2,0),(1,1,0)] (1,2,0) 1 (some (2,2,0)) = true := step_ok (2,2,0) rfl hnac0a hnac0b hnac0c

private def nac1 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac1 : check nac1 [(0,2,0),(0,1,0)] (0,2,0) 1 (some (0,2,0)) = true := rfl

private def nac2 : Tree := .out
set_option maxHeartbeats 800000 in
private theorem hnac2 : check nac2 [(2,1,0),(1,0,0)] (2,1,0) 1 (some (2,0,0)) = true := rfl

private def nac : Tree := .cut .xy nac0 nac1 nac2
set_option maxHeartbeats 800000 in
private theorem hnac : check nac [(1,1,0),(1,0,0)] (1,1,0) 1 (some (2,0,0)) = true := cut_ok .xy hnac0 hnac1 hnac2

private def na : Tree := .step (2,0,0) naa nab nac
set_option maxHeartbeats 800000 in
private theorem hna : check na [(1,0,0)] (1,0,0) 2 none = true := step_ok (2,0,0) rfl hnaa hnab hnac

private def n : Tree := .fresh na
set_option maxHeartbeats 800000 in
private theorem hn : check n [] (0,0,0) 3 none = true := fresh_ok rfl hna

end FourSums

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H1 := by
  exact FourSums.finish FourSums.n FourSums.hn
