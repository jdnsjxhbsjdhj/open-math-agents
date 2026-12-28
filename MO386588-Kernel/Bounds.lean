import Witnesses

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

namespace MO386588.Binary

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

theorem one_color_fails (c : Nat → Bool) (same : c 1 = c 10) : ¬ Avoids 11 c :=
  hit_excludes (.inl ⟨1,10,by decide,by decide,by decide,rfl,same⟩)

/-- Recode the two available natural numbers as Booleans on the interval. -/
theorem toBool (h : Possible n 2) : ∃ c, Avoids n c := by
  obtain ⟨f,bound,av⟩ := h
  refine ⟨fun x => decide (f x = 1), ?_⟩
  intro b xs nd hall
  apply av (if b then 1 else 0) xs nd
  intro x hx
  obtain ⟨h1,h2,e⟩ := hall x hx
  have := bound x h1 h2
  refine ⟨h1,h2,?_⟩
  cases b <;> simp at e ⊢ <;> omega

theorem noTwo (lo : 12 ≤ n) : ¬ Possible n 2 := by
  intro h
  obtain ⟨c,good⟩ := toBool h
  exact hit_excludes (upper lo c) good
end MO386588.Binary

namespace MO386588
variable {n : Nat}

theorem noOne (lo : 3 ≤ n) : ¬ Possible n 1 := by
  rintro ⟨f,bound,av⟩
  apply av 0 [1,n-1]
  · simp; omega
  · intro x hx
    simp at hx
    have hx1 : 0 < x := by omega
    have hx2 : x < n := by omega
    have := bound x hx1 hx2
    exact ⟨hx1,hx2,by omega⟩
  · simp; omega

theorem active (lo : 42 ≤ n) (hi : n ≤ 100) (h43 : n ≠ 43) (h47 : n ≠ 47) :
    excluded.testBit n = false := by
  have test : ((List.range 101).all fun j =>
      decide (j < 42 ∨ j = 43 ∨ j = 47) || !excluded.testBit j) = true := by decide +kernel
  have h := List.all_eq_true.mp test n (List.mem_range.mpr (by omega))
  simpa [show ¬ n < 42 by omega,h43,h47] using h

theorem tableOf (cert : check excluded 26 1 1 1 1 = false)
    (lo : 2 ≤ n) (hi : n ≤ 100) : Exact n (value n) := by
  have ok := upperBound lo hi
  unfold value at ok ⊢
  split at ok <;> rename_i h2
  · rw [if_pos h2]
    refine ⟨ok, ?_⟩
    rintro k hk ⟨f,bound,_⟩
    have := bound 1 (by decide) (by omega)
    omega
  rw [if_neg h2]
  split at ok <;> rename_i h11
  · rw [if_pos h11]
    exact minimal ok (noOne (by omega))
  rw [if_neg h11]
  split at ok <;> rename_i h3
  · rw [if_pos h3]
    exact minimal ok (Binary.noTwo (by omega))
  rw [if_neg h3]
  exact minimal ok (impossible (by omega) hi
    (active (by omega) hi (by omega) (by omega)) cert)

theorem firstFourOf (cert : check excluded 26 1 1 1 1 = false) :
    Exact 42 4 ∧ ∀ m, 2 ≤ m → m < 42 → Possible m 3 := by
  refine ⟨tableOf cert (n := 42) (by decide) (by decide), ?_⟩
  intro m lo hi
  obtain ⟨f,bound,av⟩ := upperBound lo (by omega)
  have hv : value m ≤ 3 := by
    unfold value
    repeat' first | split | omega
  exact ⟨f,fun x hx hy => Nat.lt_of_lt_of_le (bound x hx hy) hv,av⟩

end MO386588
