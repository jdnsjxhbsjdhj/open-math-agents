import MO386588

/-!
# Ramsey numbers for integers — the two-colour threshold and exact values to 100

Source: https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers
The second paragraph asks whether 11 is the largest n with f(n) = 2.
This companion to mo-386588 preserves the example formalized by @Genbox
in #82998. See the argument by @jdnsjxhbsjdhj in #169374 and review #122048.
Formalized with OpenAI ChatGPT.

A colouring on all naturals is restricted to 1 ≤ x < n. Every colouring of
that interval extends arbitrarily outside it. A list with no repetitions
represents a finite subset in any order. The one-colour case at 11 fails
already on 1 and 10. The finite table is the one in #169374.
The first target requiring four colours is 42, followed by a return to
three colours at 43 and again at 47. No value above 100 is asserted.
-/

namespace OMA.S_mo_386588_two_colour

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = b) → xs.sum ≠ n

def Hit (n : Nat) (c : Nat → Bool) : Prop :=
  (∃ a b, 0 < a ∧ a < b ∧ b < n ∧ a + b = n ∧ c a = c b) ∨
  (∃ a b d, 0 < a ∧ a < b ∧ b < d ∧ d < n ∧ a + b + d = n ∧
    c a = c b ∧ c b = c d)

variable {n m : Nat} {c : Nat → Bool}

theorem opposite (h : ¬ Hit n c) {s : Nat} (hs : 0 < s) (hlt : 2*s < n) :
    c s ≠ c (n-s) := by
  intro e
  exact h (.inl ⟨s,n-s,hs,by omega,by omega,by omega,e⟩)

private theorem twoColors {a b d : Bool} (h : a ≠ b) (g : d ≠ b) : a = d := by
  cases a <;> cases b <;> cases d <;> simp_all

theorem addColor (h : ¬ Hit n c) (hm : 2*m < n) {u v : Nat}
    (hu : 0 < u) (hv : u < v) (hs : u+v ≤ m) (e : c u = c v) :
    c (u+v) = c u := by
  apply twoColors (opposite h (s := u+v) (by omega) (by omega))
  intro g
  exact h (.inr ⟨u,v,n-(u+v),hu,hv,by omega,by omega,by omega,e,e.symm.trans g⟩)

theorem red (h : ¬ Hit n c) (hm : 2*m < n) (e : c 3 = c 1) :
    ∀ k, 3 ≤ k → k ≤ m → c k = c 1 := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lo hi
    by_cases eq : k = 2
    · subst k
      exact e
    rw [Nat.add_comm]
    exact addColor h hm (by decide) (by omega) (by omega) (ih (by omega) (by omega)).symm

theorem blue (h : ¬ Hit n c) (hm : 2*m < n) (h5 : 5 ≤ m) (e : c 3 ≠ c 1) :
    ∀ k, 2 ≤ k → k ≤ m → c k = c 3 := by
  have b2 : c 2 = c 3 := by
    apply twoColors _ e
    intro r
    exact e (addColor h hm (u := 1) (v := 2) (by decide) (by decide) (by omega) r.symm)
  have b5 : c 5 = c 3 :=
    (addColor h hm (u := 2) (v := 3) (by decide) (by decide) h5 b2).trans b2
  have b4 : c 4 = c 3 := by
    apply twoColors _ e
    intro r
    exact e (b5.symm.trans (addColor h hm (u := 1) (v := 4)
      (by decide) (by decide) h5 r.symm))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro lo hi
    by_cases small : k ≤ 4
    · have casesK : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases casesK with rfl | rfl | rfl
      · exact b2
      · rfl
      · exact b4
    have t := ih (k-2) (by omega) (by omega) (by omega)
    have s := addColor h hm (u := 2) (v := k-2) (by decide) (by omega)
      (by omega) (b2.trans t.symm)
    rw [show 2 + (k-2) = k by omega] at s
    exact s.trans b2

theorem upper (hn : 12 ≤ n) (c : Nat → Bool) : Hit n c := by
  apply Classical.byContradiction
  intro h
  let m := (n-1)/2
  have hm : 2*m < n := by omega
  have h5 : 5 ≤ m := by omega
  have parity : n = 2*m+1 ∨ n = 2*m+2 := by omega
  apply h
  right
  by_cases e : c 3 = c 1
  · have r := red h hm e
    rcases parity with odd | even
    · have t := r (m-2) (by omega) (by omega)
      exact ⟨3,m-2,m,by omega,by omega,by omega,by omega,by omega,
        e.trans t.symm,t.trans (r m (by omega) (by omega)).symm⟩
    · have t := r (m-1) (by omega) (by omega)
      exact ⟨3,m-1,m,by omega,by omega,by omega,by omega,by omega,
        e.trans t.symm,t.trans (r m (by omega) (by omega)).symm⟩
  · have b := blue h hm h5 e
    have t := b (m-1) (by omega) (by omega)
    have g := t.trans (b m (by omega) (by omega)).symm
    rcases parity with odd | even
    · exact ⟨2,m-1,m,by omega,by omega,by omega,by omega,by omega,
        (b 2 (by decide) (by omega)).trans t.symm,g⟩
    · exact ⟨3,m-1,m,by omega,by omega,by omega,by omega,by omega,t.symm,g⟩

theorem hit_excludes (hit : Hit n c) : ¬ Avoids n c := by
  intro av
  rcases hit with ⟨a,b,ha,hab,hb,s,e⟩ | ⟨a,b,d,ha,hab,hbd,hd,s,e,f⟩
  · apply av (c b) [a,b]
    · simp [Nat.ne_of_lt hab]
    · simp [e] <;> omega
    · simpa using s
  · apply av (c d) [a,b,d]
    · simp [Nat.ne_of_lt hab, Nat.ne_of_lt hbd, Nat.ne_of_lt (Nat.lt_trans hab hbd)]
    · simp [e,f] <;> omega
    · simpa [Nat.add_assoc] using s

private theorem permSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- All subset sums for colour b on 1 through k. -/
def sums (c : Nat → Bool) (b : Bool) : Nat → List Nat
  | 0 => [0]
  | k+1 =>
    let l := sums c b k
    if c (k+1) = b then l ++ l.map (fun s => k+1+s) else l

theorem covers (c : Nat → Bool) (b : Bool) (k : Nat) (xs : List Nat)
    (nd : xs.Nodup) (ok : ∀ x ∈ xs, 0 < x ∧ x ≤ k ∧ c x = b) :
    xs.sum ∈ sums c b k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sums]
    | cons x xs =>
      have := ok x (by simp)
      omega
  | succ k ih =>
    rw [sums]
    by_cases mem : k+1 ∈ xs
    · have p := List.perm_cons_erase mem
      have q := List.nodup_cons.mp (p.nodup_iff.mp nd)
      have col := (ok _ mem).2.2
      have sub := ih (xs.erase (k+1)) q.2 (by
        intro x hx
        have z := ok x (p.mem_iff.mpr (List.mem_cons_of_mem _ hx))
        have ne : x ≠ k+1 := by
          intro eq
          subst x
          exact q.1 hx
        exact ⟨z.1,by omega,z.2.2⟩)
      simp only [col, if_true, permSum p, List.sum_cons]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,sub,rfl⟩))
    · have sub := ih xs nd (by
        intro x hx
        have z := ok x hx
        have ne : x ≠ k+1 := by
          intro eq
          subst x
          exact mem hx
        exact ⟨z.1,by omega,z.2.2⟩)
      split
      · exact List.mem_append.mpr (.inl sub)
      · exact sub

/-- The partition verified in open-math-agents PR 82998. -/
def example11 (x : Nat) : Bool := [1,3,4,5,9].contains x

theorem lower : Avoids 11 example11 := by
  intro b xs nd ok eq
  have h := covers example11 b 10 xs nd (by
    intro x hx
    have z := ok x hx
    exact ⟨z.1,by omega,z.2.2⟩)
  rw [eq] at h
  have check : ∀ t : Bool, 11 ∉ sums example11 t 10 := by decide +kernel
  exact check b h

def Works (n : Nat) := ∃ c, Avoids n c

theorem maximum : Works 11 ∧ ∀ n, Works n → n ≤ 11 := by
  refine ⟨⟨example11,lower⟩, ?_⟩
  rintro n ⟨c,h⟩
  by_cases hn : 12 ≤ n
  · exact (hit_excludes (upper hn c) h).elim
  · omega

theorem one_color_fails (c : Nat → Bool) (same : c 1 = c 10) : ¬ Avoids 11 c :=
  hit_excludes (.inl ⟨1,10,by decide,by decide,by decide,rfl,same⟩)

/-- The colours on the interval are numbered from 0 to k - 1. -/
def Possible (n k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ x, 0 < x → x < n → f x < k) ∧
    ∀ (b : Nat) (xs : List Nat), xs.Nodup →
      (∀ x ∈ xs, 0 < x ∧ x < n ∧ f x = b) → xs.sum ≠ n

/-- Claimed minimum on the interval 2 ≤ n ≤ 100. -/
def value (n : Nat) : Nat :=
  if n = 2 then 1 else if n ≤ 11 then 2 else
  if n ≤ 41 ∨ n = 43 ∨ n = 47 then 3 else 4

theorem main :
    (∃ c, Avoids 11 c) ∧
    (¬ Avoids 11 (fun _ => false)) ∧
    (∀ n : Nat, 12 ≤ n → ∀ c, ¬ Avoids n c) ∧
    (∀ n : Nat, 2 ≤ n → n ≤ 100 →
      Possible n (value n) ∧ ∀ k, k < value n → ¬ Possible n k) := by
  refine ⟨⟨example11, lower⟩, one_color_fails _ rfl,
    fun _ hn c => hit_excludes (upper hn c), ?_⟩
  intro n lo hi
  exact MO386588.table lo hi

#print axioms main

end OMA.S_mo_386588_two_colour
