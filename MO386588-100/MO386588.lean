import Lower
namespace MO386588

def Avoids (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ (b : Nat) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ f x = b) → xs.sum ≠ n

def Possible (n k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ x, 0 < x → x < n → f x < k) ∧ Avoids n f

def Reach (f : Nat → Nat) (b i t : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, 0 < x ∧ x < i ∧ f x = b) ∧ xs.sum = t

variable {f : Nat → Nat} {n k i a b c t : Nat}

theorem initial (f : Nat → Nat) (b t : Nat) :
    Nat.testBit 1 t = true ↔ Reach f b 1 t := by
  have h : (1 : Nat) = 2 ^ 0 := rfl
  rw [h, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · intro e
    exact ⟨[], by simp, by simp, e⟩
  · rintro ⟨xs, _, hall, rfl⟩
    cases xs with
    | nil => rfl
    | cons x xs => have := hall x (by simp); omega

theorem nextBit (h : 0 < i) (he : f i = b)
    (ha : ∀ t, a.testBit t = true → Reach f b i t)
    (ht : (step a i).testBit t = true) : Reach f b (i+1) t := by
  simp only [step, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with old | ⟨le, bit⟩
  · obtain ⟨xs,nd,all,e⟩ := ha _ old
    exact ⟨xs,nd,fun x hx => ⟨(all x hx).1, Nat.lt_succ_of_lt (all x hx).2.1,
      (all x hx).2.2⟩,e⟩
  · obtain ⟨xs,nd,all,e⟩ := ha _ bit
    refine ⟨i :: xs, List.nodup_cons.mpr ⟨fun hi => Nat.lt_irrefl _ (all i hi).2.1,nd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h, Nat.lt_succ_self _, he⟩
      exact ⟨(all x hx).1,Nat.lt_succ_of_lt (all x hx).2.1,(all x hx).2.2⟩
    · rw [List.sum_cons]; omega

/-- A real slot stores only reachable sums. A disabled slot covers all small bits. -/
def Slot (n k : Nat) (f : Nat → Nat) (i j m : Nat) : Prop :=
  (j < k → ∀ t, m.testBit t = true → Reach f j i t) ∧
  (k ≤ j → ∀ t, (2^((n+1)/2)-2 : Nat).testBit t = true → m.testBit t = true)

variable {j m : Nat}

theorem Slot.keep (s : Slot n k f i j m) : Slot n k f (i+1) j m := by
  refine ⟨?_,s.2⟩
  intro hj t ht
  obtain ⟨xs,nd,all,e⟩ := s.1 hj t ht
  exact ⟨xs,nd,fun x hx => ⟨(all x hx).1,Nat.lt_succ_of_lt (all x hx).2.1,
    (all x hx).2.2⟩,e⟩

theorem Slot.add (s : Slot n k f i j m) (h : 0 < i) (e : f i = j) (hj : j < k) :
    Slot n k f (i+1) j (step m i) :=
  ⟨fun _ _ => nextBit h e (s.1 hj), fun h' => by omega⟩

theorem Slot.safe (s : Slot n k f i j m) (hj : j < k) (hi : i ≤ n)
    (av : Avoids n f) : m.testBit n = false := by
  cases h : m.testBit n with
  | false => rfl
  | true =>
    obtain ⟨xs,nd,all,e⟩ := s.1 hj n h
    exact False.elim (av j xs nd (fun x hx => ⟨(all x hx).1,
      Nat.lt_of_lt_of_le (all x hx).2.1 hi,(all x hx).2.2⟩) e)

theorem smallBit (hn : 3 ≤ n) (ht : (2^((n+1)/2)-2 : Nat).testBit t = true) :
    0 < t ∧ t < (n+1)/2 := by
  generalize hd : (n+1)/2 = d at *
  cases d with
  | zero => omega
  | succ d =>
    rw [Nat.pow_succ, Nat.mul_comm, show 2 * 2^d - 2 = 2 * (2^d - 1) by omega,
      Nat.mul_comm 2 (2^d - 1), ← Nat.shiftLeft_eq _ 1] at ht
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at ht
    simp at ht
    omega

/-- Two large summands cannot fit. If every colour already makes t,
the colour of n-t necessarily completes a forbidden subset. -/
theorem prune (hn : 3 ≤ n) (hk : k ≤ 3) (hi : i ≤ n/2+1)
    (bound : ∀ x, 0 < x → x < n → f x < k) (av : Avoids n f)
    (sa : Slot n k f i 0 a) (sb : Slot n k f i 1 b) (sc : Slot n k f i 2 c) :
    a &&& b &&& c &&& (2^((n+1)/2)-2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit t <;> simp
  cases hb : b.testBit t <;> simp
  cases hc : c.testBit t <;> simp
  cases ht : (2^((n+1)/2)-2 : Nat).testBit t with
  | false => rfl
  | true =>
    have := smallBit hn ht
    have hj := bound (n-t) (by omega) (by omega)
    have hr : Reach f (f (n-t)) i t := by
      have e : f (n-t) = 0 ∨ f (n-t) = 1 ∨ f (n-t) = 2 := by omega
      rcases e with e|e|e
      · rw [e]; exact sa.1 (by omega) t ha
      · rw [e]; exact sb.1 (by omega) t hb
      · rw [e]; exact sc.1 (by omega) t hc
    obtain ⟨xs,nd,all,eq⟩ := hr
    exfalso
    apply av (f (n-t)) ((n-t)::xs)
    · exact List.nodup_cons.mpr ⟨fun h => by have := (all _ h).2.1; omega,nd⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨by omega,by omega,rfl⟩
      have := all x hx
      exact ⟨by omega,by omega,this.2.2⟩
    · rw [List.sum_cons]; omega

theorem dfs_complete (hn : 3 ≤ n) (hk : k ≤ 3)
    (bound : ∀ x, 0 < x → x < n → f x < k) (av : Avoids n f)
    (d : Nat) (hi : 0 < i) (eq : i+d = n/2+1)
    (sa : Slot n k f i 0 a) (sb : Slot n k f i 1 b) (sc : Slot n k f i 2 c) :
    dfs n k (2^((n+1)/2)-2) d i a b c = true := by
  induction d generalizing i a b c with
  | zero => rfl
  | succ d ih =>
    have hj := bound i hi (by omega)
    rw [dfs]
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
    have e : f i = 0 ∨ f i = 1 ∨ f i = 2 := by omega
    rcases e with e|e|e
    · have s := sa.add hi e (by omega)
      exact Or.inl (Or.inl ⟨⟨s.safe (by omega) (by omega) av,
        prune hn hk (by omega) bound av s sb.keep sc.keep⟩,
        ih (by omega) (by omega) s sb.keep sc.keep⟩)
    · have s := sb.add hi e (by omega)
      exact Or.inl (Or.inr ⟨⟨⟨by omega,s.safe (by omega) (by omega) av⟩,
        prune hn hk (by omega) bound av sa.keep s sc.keep⟩,
        ih (by omega) (by omega) sa.keep s sc.keep⟩)
    · have s := sc.add hi e (by omega)
      exact Or.inr ⟨⟨⟨by omega,s.safe (by omega) (by omega) av⟩,
        prune hn hk (by omega) bound av sa.keep sb.keep s⟩,
        ih (by omega) (by omega) sa.keep sb.keep s⟩

theorem complete (hn : 3 ≤ n) (hk : k ≤ 3) (p : Possible n k) :
    search n k = true := by
  obtain ⟨f,bound,av⟩ := p
  have h := bound 1 (by omega) (by omega)
  apply dfs_complete hn hk bound av _ (by omega) (by omega)
  · exact ⟨fun _ t => (initial f 0 t).mp,fun h => by omega⟩
  · split
    · exact ⟨fun _ t => (initial f 1 t).mp,fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ _ h => h⟩
  · split
    · exact ⟨fun _ t => (initial f 2 t).mp,fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ _ h => h⟩

/-- Recompute sums on the full interval to certify explicit witnesses,
independently of any extension heuristic used to find them. -/
def sums (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let a := sums f b i
    if f (i+1) = b then step a (i+1) else a

theorem covered (h : Reach f b (i+1) t) : (sums f b i).testBit t = true := by
  induction i generalizing t with
  | zero => exact (initial f b t).mpr h
  | succ i ih =>
    obtain ⟨xs,nd,all,rfl⟩ := h
    rw [sums]
    by_cases mem : i+1 ∈ xs
    · rw [if_pos (all _ mem).2.2,step,Nat.testBit_or]
      rw [Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        (List.perm_cons_erase mem).sum_nat,List.sum_cons]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel_left]
      apply ih
      refine ⟨xs.erase (i+1),nd.erase _,?_,rfl⟩
      intro x hx
      have hx' := all x (List.mem_of_mem_erase hx)
      have ne : x ≠ i+1 := by
        intro e
        subst x
        exact nd.not_mem_erase hx
      exact ⟨hx'.1,by omega,hx'.2.2⟩
    · have old : (sums f b i).testBit xs.sum = true := by
        apply ih
        refine ⟨xs,nd,?_,rfl⟩
        intro x hx
        have ne : x ≠ i+1 := fun e => mem (e ▸ hx)
        have := all x hx
        exact ⟨this.1,by omega,this.2.2⟩
      split
      · simp [step,Nat.testBit_or,old]
      · exact old

def verify (n k : Nat) (f : Nat → Nat) : Bool :=
  ((List.range n).all fun x => decide (f x < k)) &&
  ((List.range k).all fun j => !(sums f j (n-1)).testBit n)

theorem verified (hn : 2 ≤ n) (hv : verify n k f = true) : Possible n k := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,Bool.not_eq_true'] at hv
  refine ⟨f,fun x _ hx => hv.1 x hx,?_⟩
  intro j xs nd all eq
  have hj : j < k := by
    cases xs with
    | nil => simp at eq; omega
    | cons x xs =>
      have h := all x (by simp)
      rw [← h.2.2]
      exact hv.1 x h.2.1
  have h : Reach f j (n-1+1) n := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact ⟨xs,nd,all,eq⟩
  have bit := covered h
  rw [hv.2 j hj] at bit
  contradiction

/-- The extension criterion works for any number of colours. -/
theorem half_iff (hn : 2 ≤ n) :
    Possible n k ↔ ∃ f : Nat → Nat,
      (∀ x, 0 < x → x ≤ n/2 → f x < k) ∧
      (∀ j, j < k → ¬ Reach f j (n/2+1) n) ∧
      (∀ t, 0 < t → t < (n+1)/2 → ∃ j, j < k ∧ ¬ Reach f j (n/2+1) t) := by
  constructor
  · rintro ⟨f,bd,av⟩
    refine ⟨f,fun x hx hy => bd x hx (by omega),?_,?_⟩
    · rintro j _ ⟨xs,nd,all,e⟩
      apply av j xs nd _ e
      intro x hx
      have := all x hx
      exact ⟨this.1,by omega,this.2.2⟩
    · intro t ht ht'
      refine ⟨f (n-t),bd _ (by omega) (by omega),?_⟩
      rintro ⟨xs,nd,all,e⟩
      apply av (f (n-t)) ((n-t)::xs)
      · exact List.nodup_cons.mpr ⟨fun h => by have := all _ h; omega,nd⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by omega,by omega,rfl⟩
        have := all x hx
        exact ⟨this.1,by omega,this.2.2⟩
      · rw [List.sum_cons]; omega
  · rintro ⟨f,bd,noN,miss⟩
    let g := fun x => if h : n/2 < x ∧ x < n then
      Classical.choose (miss (n-x) (by omega) (by omega)) else f x
    have small : ∀ x, x ≤ n/2 → g x = f x := by
      intro x hx
      exact dif_neg (by omega)
    have large (x : Nat) (h : n/2 < x ∧ x < n) :
        g x < k ∧ ¬ Reach f (g x) (n/2+1) (n-x) := by
      unfold g
      rw [dif_pos h]
      exact Classical.choose_spec (miss (n-x) (by omega) (by omega))
    have bound : ∀ x, 0 < x → x < n → g x < k := by
      intro x hx hy
      by_cases h : x ≤ n/2
      · rw [small x h]; exact bd x hx h
      exact (large x ⟨by omega,hy⟩).1
    refine ⟨g,bound,?_⟩
    intro j xs nd all eq
    have convertSmall (x : Nat) (hx : x ∈ xs) (h : x ≤ n/2) :
        0 < x ∧ x < n/2+1 ∧ f x = j :=
      ⟨(all x hx).1,by omega,(small x h).symm.trans (all x hx).2.2⟩
    by_cases big : ∃ x ∈ xs, n/2 < x
    · obtain ⟨x,hx,h⟩ := big
      have ex := all x hx
      have total := (List.perm_cons_erase hx).sum_nat
      rw [List.sum_cons] at total
      have forbid := (large x ⟨h,ex.2.1⟩).2
      rw [ex.2.2] at forbid
      apply forbid
      refine ⟨xs.erase x,nd.erase _,?_,by omega⟩
      intro y hy
      have sub := (List.perm_cons_erase hy).sum_nat
      rw [List.sum_cons] at sub
      exact convertSmall y (List.mem_of_mem_erase hy) (by omega)
    · have hj : j < k := by
        cases xs with
        | nil => simp at eq; omega
        | cons x xs =>
          have := all x (by simp)
          rw [← this.2.2]
          exact bound x this.1 this.2.1
      exact noN j hj ⟨xs,nd,fun x hx =>
        convertSmall x hx (Nat.le_of_not_lt (fun h => big ⟨x,hx,h⟩)),eq⟩

/-- Exact meaning of the mask on a whole initial interval. -/
theorem sums_iff : (sums f b i).testBit t = true ↔ Reach f b (i+1) t := by
  refine ⟨?_,covered⟩
  induction i generalizing t with
  | zero => exact (initial f b t).mp
  | succ i ih =>
    rw [sums]
    split
    · next he => exact nextBit (by omega) he (fun t => ih (t := t))
    · intro ht
      obtain ⟨xs,nd,all,e⟩ := ih ht
      exact ⟨xs,nd,fun x hx => ⟨(all x hx).1,Nat.lt_succ_of_lt (all x hx).2.1,
        (all x hx).2.2⟩,e⟩

/-- Entry x is the colour of x. Index zero is a dummy. -/
def witness : Nat → List Nat
  | 2 => [0,0]
  | 3 => [0,0,1]
  | 4 => [0,0,0,1]
  | 5 => [0,0,0,1,1]
  | 6 => [0,0,0,1,1,1]
  | 7 => [0,0,0,0,1,1,1]
  | 8 => [0,0,0,0,1,1,1,1]
  | 9 => [0,0,1,0,0,1,1,0,1]
  | 10 => [0,0,1,0,0,1,1,1,0,1]
  | 11 => [0,0,1,0,0,0,1,1,1,0,1]
  | 12 => [0,0,0,0,0,1,1,2,1,1,1,1]
  | 13 => [0,0,0,0,0,1,1,2,2,1,1,1,1]
  | 14 => [0,0,0,0,0,1,1,1,2,2,1,1,1,1]
  | 15 => [0,0,0,0,0,1,1,1,2,2,2,1,1,1,1]
  | 16 => [0,0,0,0,0,0,1,1,1,2,2,1,1,1,1,1]
  | 17 => [0,0,0,0,0,0,1,1,1,2,2,2,1,1,1,1,1]
  | 18 => [0,0,0,0,0,0,1,1,1,1,2,2,2,1,1,1,1,1]
  | 19 => [0,0,0,0,0,0,1,1,1,1,2,2,2,2,1,1,1,1,1]
  | 20 => [0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,1,1,1,1,1]
  | 21 => [0,0,0,0,0,0,1,1,2,1,1,2,2,1,2,2,1,1,1,1,1]
  | 22 => [0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,1,1,1,1,1,1]
  | 23 => [0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1]
  | 24 => [0,0,0,0,0,0,0,1,1,2,1,1,1,2,2,1,2,2,1,1,1,1,1,1]
  | 25 => [0,0,0,0,0,0,0,1,1,1,2,1,1,2,2,1,2,2,2,1,1,1,1,1,1]
  | 26 => [0,0,0,0,0,0,0,1,1,1,2,2,1,1,2,1,1,2,2,2,1,1,1,1,1,1]
  | 27 => [0,0,0,0,0,0,0,1,1,1,2,2,2,1,2,1,1,1,2,2,2,1,1,1,1,1,1]
  | 28 => [0,0,0,0,0,0,0,1,1,1,1,2,2,2,1,1,1,1,2,2,2,2,1,1,1,1,1,1]
  | 29 => [0,0,0,0,0,0,0,0,1,1,1,2,2,1,1,2,2,1,1,2,2,2,1,1,1,1,1,1,1]
  | 30 => [0,0,0,0,0,0,0,0,1,1,1,2,2,2,1,1,2,1,1,1,2,2,2,1,1,1,1,1,1,1]
  | 31 => [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,1,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1]
  | 32 => [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,1,1,1,1,1,2,2,2,2,1,1,1,1,1,1,1]
  | 33 => [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,2,1,1,1,1,1,2,2,2,2,1,1,1,1,1,1,1]
  | 34 => [0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1]
  | 35 => [0,0,0,0,0,0,0,0,1,1,2,1,1,1,2,2,2,1,2,1,1,1,2,2,2,1,2,2,1,1,1,1,1,1,1]
  | 36 => [0,0,0,0,0,0,0,1,1,0,2,1,1,2,2,1,2,2,2,1,1,2,1,1,2,2,1,1,2,2,1,1,1,1,1,1]
  | 37 => [0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1]
  | 38 => [0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1]
  | 39 => [0,0,0,0,0,0,0,0,0,1,1,2,1,1,2,1,2,2,2,1,2,1,1,1,2,1,2,2,1,2,2,1,1,1,1,1,1,1,1]
  | 40 => [0,0,0,0,0,0,0,0,0,1,2,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,2,2,2,2,1,2,1,1,1,1,1,1,1,1]
  | 41 => [0,0,0,0,0,0,0,0,1,2,1,1,0,2,2,2,2,1,1,1,2,1,2,2,2,1,1,1,1,1,2,2,1,2,1,1,1,1,1,1,1]
  | 42 => [0,0,0,0,0,0,0,0,0,1,1,1,2,1,1,2,1,2,2,2,2,2,3,3,1,1,2,1,2,2,1,2,2,2,1,1,1,1,1,1,1,1]
  | 43 => [0,0,0,0,0,0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,1,1,1]
  | 44 => [0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,1,1,3,2,2,2,2,2,3,3,3,1,1,2,2,1,1,2,2,2,2,1,1,1,1,1,1,1,1]
  | 45 => [0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,1,3,3,2,2,1,2,3,2,3,3,1,1,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1]
  | 46 => [0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,1,1,2,2,2,2,2,2,2,3,3,1,1,1,1,2,2,2,1,2,2,2,1,1,1,1,1,1,1,1,1]
  | 47 => [0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,0,1]
  | 48 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,1,1,2,3,2,2,2,2,2,3,3,3,1,1,1,2,2,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 49 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,1,1,3,3,2,2,1,2,3,2,3,3,1,1,2,2,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 50 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,1,3,3,3,2,1,1,2,2,2,3,2,1,1,2,1,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 51 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,3,1,3,2,2,1,2,2,3,3,2,3,3,1,2,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 52 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,1,3,2,1,1,2,2,3,2,2,3,2,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 53 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,1,3,1,1,1,2,3,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 54 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 55 => [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,1,1,1,2,2,3,3,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]
  | 56 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,1,3,3,2,1,1,2,2,3,2,2,3,2,1,2,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 57 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,1,3,3,1,1,1,2,3,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 58 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,1,3,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 59 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,1,1,1,1,2,2,3,3,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 60 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,3,1,1,1,1,2,2,3,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 61 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,1,1,1,1,2,3,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 62 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,1,1,1,1,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 63 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,2,1,1,2,2,3,3,2,2,3,2,2,2,2,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 64 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,2,1,1,2,2,3,2,2,3,2,2,2,2,2,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 65 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,1,1,2,2,2,2,2,3,3,3,3,3,3,3,1,1,3,1,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 66 => [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,2,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]
  | 67 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,1,1,1,2,2,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 68 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,1,1,1,2,2,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 69 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,3,1,1,1,2,3,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 70 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,1,1,1,2,2,2,2,2,3,3,3,3,3,3,3,1,3,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,2,1,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 71 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,1,1,2,2,2,2,2,3,3,3,3,3,3,3,3,1,3,1,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,2,2,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 72 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,1,1,2,2,2,2,3,3,3,3,3,3,3,3,3,1,1,2,3,2,2,2,2,2,2,2,2,2,2,1,1,1,1,2,2,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 73 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,1,2,2,2,2,2,3,3,3,3,3,3,3,3,3,1,1,3,3,2,2,2,2,2,2,2,2,2,3,1,1,1,1,2,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 74 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,3,2,2,2,2,1,1,1,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 75 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,2,2,2,2,1,1,1,1,3,3,3,3,3,3,3,3,1,1,1,1,1,1,2,2,2,2,2,2,3,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 76 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,1,1,3,3,3,3,3,3,3,3,3,3,3,1,1,1,1,2,2,2,2,2,2,2,2,3,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 77 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,1,1,3,3,3,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 78 => [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,3,2,2,2,2,2,1,1,1,3,3,3,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]
  | 79 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,2,2,2,2,1,1,1,1,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 80 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,3,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 81 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,1,1,3,3,3,3,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,2,3,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 82 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,3,2,2,2,2,2,1,1,1,3,3,3,3,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,2,3,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 83 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,2,2,2,2,2,1,1,1,3,3,3,3,3,3,3,3,3,3,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 84 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,1,1,1,1,2,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,3,3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 85 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,2,2,3,1,1,1,1,1,1,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 86 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,3,2,2,2,2,2,2,1,2,1,3,3,3,3,3,3,3,3,3,3,3,3,2,1,1,1,1,2,2,2,2,2,2,2,3,2,3,3,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 87 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,1,1,1,1,1,2,2,2,2,2,2,2,2,2,3,3,1,1,1,1,1,1,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 88 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,3,3,3,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3,1,1,1,1,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 89 => [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,2,2,2,2,2,3,3,3,3,3,3,3,3,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,1,3,1,1,1,1,1,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
  | 90 => [0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,2,1,2,1,2,1,2,3,2,3,1,3,1,2,1,3,1,2,3,2,3,1,3,1,3,1,3,1,3,3,1,3,1,3,1,3,1,3,1,1,2,1,2,1,2,1,2,1,1,1,1,2,1,2,1,2,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1]
  | 91 => [0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1]
  | 92 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,1,3,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,1,1,1,1,1,1,1,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 93 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,3,3,3,3,3,3,3,3,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3,1,1,1,1,1,3,3,3,3,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 94 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,3,3,3,3,3,3,3,3,1,1,1,1,2,2,2,2,2,2,2,2,2,2,3,3,3,1,1,1,1,1,3,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 95 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,1,2,2,2,2,2,3,3,3,3,3,3,3,3,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,3,1,3,1,1,1,1,1,1,3,3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 96 => [0,0,0,0,0,0,0,0,1,2,1,2,3,0,0,0,1,1,2,2,3,3,3,0,1,1,2,2,2,3,3,3,1,1,1,2,2,2,3,3,3,1,1,1,2,2,2,2,3,1,1,1,3,2,2,2,2,1,1,1,1,3,2,2,2,1,1,1,1,3,3,2,2,1,1,1,1,1,3,2,2,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1]
  | 97 => [0,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,1,2,1,2,1,2,1,2,1,1,1,1,1,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1]
  | 98 => [0,0,0,3,0,0,3,0,0,3,1,0,3,1,0,3,1,0,3,1,0,3,1,1,3,2,1,3,2,1,3,2,1,3,2,1,3,2,1,3,2,2,3,2,2,3,2,2,3,2,2,1,3,2,1,1,2,3,1,2,2,1,2,2,1,2,2,1,1,2,1,1,2,1,1,2,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1]
  | 99 => [0,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,1,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,1,2,1,2,1,2,1,2,1,2,1,1,1,1,1,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1]
  | 100 => [0,0,0,3,0,0,3,0,0,3,0,0,3,0,1,3,0,1,3,0,1,3,1,1,3,1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,2,2,3,2,2,3,2,2,3,2,2,1,2,3,1,2,1,3,2,1,3,2,1,2,2,1,2,1,1,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | _ => []

def paint (n x : Nat) := (witness n).getD x 0

theorem upperTable : ((List.range 99).all fun i =>
    verify (i+2) (value (i+2)) (paint (i+2))) = true := by native_decide

theorem upperBound (lo : 2 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  have h := List.all_eq_true.mp upperTable (n-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact verified lo h


def Exact (n r : Nat) : Prop := Possible n r ∧ ∀ k, k < r → ¬ Possible n k

theorem table (lo : 2 ≤ n) (hi : n ≤ 100) : Exact n (value n) := by
  refine ⟨upperBound lo hi, ?_⟩
  intro k hk p
  obtain ⟨f,bound,av⟩ := p
  have h := bound 1 (by omega) (by omega)
  by_cases e : n = 2
  · subst n
    change k < 1 at hk
    omega
  have hn : 3 ≤ n := by omega
  have hv : value n ≤ 4 := by unfold value; repeat' first | split | omega
  have p' : Possible n (value n - 1) :=
    ⟨f,fun x hx hy => by have := bound x hx hy; omega,av⟩
  have bad := complete hn (by omega) p'
  rw [lowerTable n hn hi] at bad
  contradiction

theorem exact42 : Exact 42 4 := table (n := 42) (by decide) (by decide)
theorem exact43 : Exact 43 3 := table (n := 43) (by decide) (by decide)
theorem exact47 : Exact 47 3 := table (n := 47) (by decide) (by decide)

theorem firstFour : Exact 42 4 ∧ ∀ m, 2 ≤ m → m < 42 → Possible m 3 := by
  refine ⟨exact42,?_⟩
  intro m lo hi
  obtain ⟨f,bound,av⟩ := upperBound lo (by omega)
  have hv : value m ≤ 3 := by
    unfold value
    repeat' first | split | omega
  exact ⟨f,fun x hx hy => Nat.lt_of_lt_of_le (bound x hx hy) hv,av⟩

#print axioms firstFour
#print axioms table
end MO386588
