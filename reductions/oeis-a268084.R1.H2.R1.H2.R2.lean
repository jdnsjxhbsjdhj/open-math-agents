import OMAReductions.R_oeis_a268084_R1_H2_R1

-- Reduction oeis-a268084.R1.H2.R1.H2.R2 of step oeis-a268084.R1.H2.R1.H2
-- Credit: @a458312

/-!
# Testing only the two ends of odd-count prefixes

Mark a letter a. Call X ++ Y ++ [a] a terminal if X and Y have the same
number of a's. Say the first part is long if |X| ≥ 2T+1, where T counts
the non-equivalent abelian squares in the terminal itself.

H1 and H2 are open. They ask only for a local property of the first
occurrence of each letter and of the last marked letter, respectively.
They require both a mixed square and a double. We prove here that these
two applicability conditions can always be recovered in the argument,
by proving a one-sided median bound when either witness is absent.

In a putative nonalternating mixed equality word of length 4k+3, orient
the longer side of the middle odd-count letter first. Trim through the
last occurrence of that letter. By H2 this occurrence is isolated on
the left. In the reverse word, some terminal has first part of length
2k+1, even if its marked letter changes. H1 forces the very same
occurrence to have an equal neighbour, a contradiction.

The local criteria are motivated by the odd equality cases described
in notes 3123666 and 3123669 on the root problem. The run decomposition,
catalogue arguments and alternating helpers below adapt the credited
proofs. No unproved classification or numerical computation is used.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R2

open OMA.S_oeis_a268084

/-- The first occurrence of either letter in a mixed, nonalternating
terminal with a long first part is immediately followed by the same letter. -/
def H1 : Prop :=
  ∀ (a : Bool) (x y : List Bool), x.count a=y.count a →
    let u := x++y++[a]
    2*numNonequiv u+1 ≤ x.length →
    (∃ s ∈ abSq u, false ∈ s ∧ true ∈ s) →
    (∃ b : Bool, [b,b] <:+: u) →
    ∀ b : Bool, ∃ v r : List Bool, b ∉ v ∧ u=v++b::b::r

/-- Under the same conditions the final occurrence of the marked letter
is immediately preceded by the other letter. -/
def H2 : Prop :=
  ∀ (a : Bool) (x y : List Bool), x.count a=y.count a →
    let u := x++y++[a]
    2*numNonequiv u+1 ≤ x.length →
    (∃ s ∈ abSq u, false ∈ s ∧ true ∈ s) →
    (∃ b : Bool, [b,b] <:+: u) →
    ∃ r : List Bool, u=r++[!a,a]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H2.R1.H1.lean (via LTS Wiki)
theorem squareSet_finite (w : List Bool) : (abSq w).Finite := by
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists] using hu.1.sublist

theorem types_finite (w : List Bool) : ((((↑) : List Bool → Multiset Bool) '' abSq w)).Finite :=
  (squareSet_finite w).image _

theorem replicate_square_mem {w : List Bool} (a : Bool) {r i : ℕ}
    (hw : List.replicate r a <:+: w) (hpos : 0 < i) (hi : 2 * i ≤ r) :
    Multiset.replicate (2*i) a ∈ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
  let s := List.replicate (2*i) a
  have hsub : s <:+: List.replicate r a := by
    refine ⟨[],List.replicate (r-2*i) a,?_⟩
    simp [s, Nat.add_sub_of_le hi]
  refine ⟨s,⟨hsub.trans hw, i, hpos, by simp [s], ?_⟩,rfl⟩
  have hr : 2*i-i=i := by omega
  simp [s,List.take_replicate,List.drop_replicate,hr,show min i (2*i) = i by omega]

/-- Opposite constant runs force disjoint families of abelian-square types. -/
theorem two_pure_runs {w : List Bool} (a : Bool) {r s : ℕ}
    (hr : List.replicate r a <:+: w) (hs : List.replicate s (!a) <:+: w) :
    r/2 + s/2 ≤ numNonequiv w := by
  classical
  let t (i : ℕ) := if i < r/2 then Multiset.replicate (2*(i+1)) a
    else Multiset.replicate (2*(i-r/2+1)) (!a)
  let I := Finset.range (r/2+s/2)
  have ing (i : ℕ) (hi : i∈I) : t i ∈ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
    have hu : i < r/2+s/2 := Finset.mem_range.mp hi
    by_cases hh : i < r/2
    · simp only [t, if_pos hh]
      exact replicate_square_mem (i:=i+1) a hr (by omega) (by omega)
    · simp only [t, if_neg hh]
      exact replicate_square_mem (i:=i-r/2+1) (!a) hs (by omega) (by omega)
  have hinj : Set.InjOn t (I : Set ℕ) := by
    intro i _ j _ he
    have hv := congrArg (Multiset.count a) he
    have hc := congrArg Multiset.card he
    have hna : (!a) ≠ a := by cases a <;> decide
    by_cases hi : i < r/2 <;> by_cases hj : j < r/2 <;>
      simp only [t,hi,hj,if_true,if_false,Multiset.count_replicate,
        if_neg hna,Multiset.card_replicate] at hv hc <;> omega
  have hind : ((I.image t : Finset _) : Set _) ⊆ (((↑) : List Bool → Multiset Bool) '' abSq w) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ing i hi
  have bound := Set.ncard_le_ncard hind (types_finite w)
  rwa [Set.ncard_coe_finset, Finset.card_image_iff.mpr hinj, Finset.card_range] at bound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
theorem join_sq {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
    IsAbSq (s++v) := by
  refine ⟨s.length,hp,?_,?_⟩
  · simp only [List.length_append]; have := hperm.length_eq; omega
  · simpa using hperm

theorem square_reverse {u w : List Bool} (h : u ∈ abSq w) :
    u.reverse ∈ abSq w.reverse := by
  obtain ⟨hi,l,hp,hl,he⟩ := h
  refine ⟨hi.reverse,?_⟩
  have e : u.reverse = (u.drop l).reverse ++ (u.take l).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [e]
  apply join_sq
  · simp; omega
  exact (List.reverse_perm _).trans (he.symm.trans (List.reverse_perm _).symm)

theorem count_reversal (w : List Bool) : numNonequiv w.reverse = numNonequiv w := by
  let T := fun (w : List Bool) => ((↑) : List Bool → Multiset Bool) '' abSq w
  have h (v : List Bool) : T v ⊆ T v.reverse := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,square_reverse hu,Multiset.coe_eq_coe.mpr (List.reverse_perm _)⟩
  exact congrArg Set.ncard (Set.Subset.antisymm (show T w.reverse ⊆ T w by simpa using h w.reverse) (h w))

theorem enough_lengths {w : List Bool} {k : ℕ} (d : ℕ → ℕ)
    (inj : ∀ i j, i≤k → j≤k → d i = d j → i=j)
    (hit : ∀ i≤k, ∃ v ∈ abSq w, v.length = d i) :
    k < numNonequiv w := by
  let A := ((↑) : List Bool → Multiset Bool) '' abSq w
  have hf : A.Finite := types_finite w
  let I := Finset.range (k+1)
  have hm : ∀ i ∈ (I : Set ℕ), d i ∈ Multiset.card '' A := by
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨v,hv,he⟩ := hit i hi'
    exact ⟨(v : Multiset Bool),⟨v,hv,rfl⟩,he⟩
  have hinj : Set.InjOn d (I : Set ℕ) := by
    intro i hi j hj he
    exact inj i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
  have hc := (Set.ncard_le_ncard_of_injOn d hm hinj (hf.image _)).trans
    (Set.ncard_image_le hf)
  rw [Set.ncard_coe_finset, Finset.card_range] at hc
  exact hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
theorem double_or_alt {w : List Bool} {j : ℕ} (h : w.length = 2*j+1) :
    (∃ a : Bool, [a,a] <:+: w) ∨ (∃ a : Bool, w=(List.replicate j [a,!a]).flatten ++ [a]) := by
  induction j generalizing w with
  | zero =>
    cases w with
    | nil => simp at h
    | cons x xs =>
      have : xs=[] := by simpa using h
      exact Or.inr ⟨x,by simp [this]⟩
  | succ j ih =>
    obtain ⟨a,b,u,e⟩ : ∃ a b u, w=a::b::u := by
      match w with
      | [] => simp at h
      | [_] => simp at h
      | a::b::u => exact ⟨_,_,_,rfl⟩
    subst w
    simp only [List.length_cons] at h
    have hu : u <:+: a::b::u := ⟨[a,b],[],by simp⟩
    by_cases hab : b=a
    · subst b; exact Or.inl ⟨a,[],u,rfl⟩
    rcases ih (w:=u) (by omega) with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact Or.inl ⟨x,hx.trans hu⟩
    by_cases hbx : b=x
    · have hc : ∃ v, u=x::v := by
        rw [hx]
        cases j <;> simp [List.replicate_succ]
      obtain ⟨v,hv⟩ := hc
      exact Or.inl ⟨b,[a],v,by simp [hv,hbx]⟩
    have h1 : x=a := by cases a <;> cases b <;> cases x <;> simp_all
    have h2 : b=(!a) := by cases a <;> cases b <;> simp_all
    exact Or.inr ⟨a,by simp [hx,h1,h2,List.replicate_succ]⟩

theorem alt_add (a : Bool) (i j : ℕ) :
    (List.replicate (i+j) [a,!a]).flatten =
    (List.replicate i [a,!a]).flatten ++ (List.replicate j [a,!a]).flatten := by
  simp only [List.replicate_add,List.flatten_append]

theorem alt_len (a : Bool) (i : ℕ) :
    (List.replicate i [a,!a]).flatten.length = 2*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.length_append,List.length_cons,
      List.length_nil,ih]
    omega

lemma slice (a : Bool) (k : ℕ) (v : List Bool) (h : k < v.count a) :
    ∃ y z : List Bool, y.count a=k ∧ v=y++[a]++z := by
  induction v generalizing k with
  | nil => simp at h
  | cons b v ih =>
    by_cases e : b=a
    · subst b
      cases k with
      | zero => exact ⟨[],v,rfl,rfl⟩
      | succ k =>
        simp only [List.count_cons_self] at h
        obtain ⟨y,z,hy,hz⟩ := ih k (by omega)
        exact ⟨a::y,z,by simp [hy],by rw [hz];rfl⟩
    · rw [List.count_cons_of_ne e] at h
      obtain ⟨y,z,hy,hz⟩ := ih k h
      exact ⟨b::y,z,by rw [List.count_cons_of_ne e,hy],by rw [hz];rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268084.R1.H2.R1.H2.R1.lean (via LTS Wiki) — @LRC07
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H2.R1.H1.lean (via LTS Wiki)

-- The four-run argument is reused with a specified first letter and no size condition.
set_option maxHeartbeats 2500000 in
theorem unary_shape {w : List Bool} (a : Bool) (u : List Bool) (hw : w=a::u)
    (hu : ¬∃ v ∈ abSq w, false ∈ v ∧ true ∈ v) :
    ∃ x y z t : ℕ, (t=0 ∨ x<z) ∧ w=List.replicate x a ++ List.replicate y (!a) ++
      List.replicate z a ++ List.replicate t (!a) := by
  let R (a : Bool) (n : ℕ) := List.replicate n a
  let four (a : Bool) (x y z t : ℕ) :=
    R a x ++ R (!a) y ++ R a z ++ R (!a) t

  have trim {a : Bool} {x y z t p q : ℕ} (hx : p≤x) (ht : q≤t) :
      four a p y z q <:+: four a x y z t := by
    refine ⟨R a (x-p), R (!a) (t-q), ?_⟩
    have ha : R a (x-p) ++ R a p = R a x := by rw [← List.replicate_add]; congr 1; omega
    have hb : R (!a) q ++ R (!a) (t-q) = R (!a) t := by rw [← List.replicate_add]; congr 1; omega
    simpa only [four,List.append_assoc] using
      congrArg₂ (fun left right => left ++ R (!a) y ++ R a z ++ right) ha hb

  have joined {s v : List Bool} (hp : 0<s.length) (hperm : s.Perm v) :
      IsAbSq (s++v) := by
    refine ⟨s.length,hp,?_,?_⟩
    · simp only [List.length_append]; have := hperm.length_eq; omega
    · simpa using hperm

  have at_right (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
      IsAbSq (four a (z%2) y z y) := by
    let e := z%2
    let h := z/2
    let b := !a
    let s := R a e ++ R b y ++ R a h
    let v := R a (e+h) ++ R b y
    have sz : z = h+(e+h) := by dsimp [e,h]; omega
    have rep : R a z = R a h ++ R a (e+h) := by
      change List.replicate z a = List.replicate h a ++ List.replicate (e+h) a
      rw [←List.replicate_add,sz]
    have split : four a e y z y = s ++ v := by
      dsimp only [four]
      rw [rep]
      simp only [s,v,b,List.append_assoc]
    rw [show z%2=e by rfl,split]
    apply joined
    · simp [s,R]; omega
    · apply List.perm_iff_count.mpr
      intro c
      simp only [s,v,R,List.count_append,List.count_replicate]
      split_ifs <;> omega

  have at_left (a : Bool) {y z : ℕ} (hy : 0<y) (hz : 0<z) :
      IsAbSq (four a z y z (y%2)) := by
    let e := y%2
    let h := y/2
    let b := !a
    let s := R a z ++ R b (h+e)
    let v := R b h ++ R a z ++ R b e
    have sy : y = (h+e)+h := by dsimp [e,h]; omega
    have rep : R (!a) y = R (!a) (h+e) ++ R (!a) h := by
      change List.replicate y (!a) = List.replicate (h+e) (!a) ++ List.replicate h (!a)
      rw [←List.replicate_add,sy]
    have split : four a z y z e = s ++ v := by
      dsimp only [four]
      rw [rep]
      simp only [s,v,b,List.append_assoc]
    rw [show y%2=e by rfl,split]
    apply joined
    · simp [s,R]; omega
    · apply List.perm_iff_count.mpr
      intro c
      simp only [s,v,R,List.count_append,List.count_replicate]
      split_ifs <;> omega

  have both (a : Bool) {x y z t : ℕ} (hy : 0<y) (hz : 0<z) :
      false ∈ four a x y z t ∧ true ∈ four a x y z t := by
    have a_mem : a ∈ R a z := List.mem_replicate.mpr ⟨by omega,rfl⟩
    have b_mem : (!a) ∈ R (!a) y := List.mem_replicate.mpr ⟨by omega,rfl⟩
    cases a <;> simp_all [four,List.mem_append, Bool.not_true, Bool.not_false]

  have inequalities {w : List Bool}
      (hu : ¬ ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u)
      {a : Bool} {x y z t : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
      (hf : four a x y z t <:+: w) : x<z ∧ t<y := by
    constructor
    · by_contra! bad
      exact hu ⟨_,⟨(trim bad (by omega : y%2≤t)).trans hf,at_left a hy hz⟩,both a hy hz⟩
    · by_contra! bad
      exact hu ⟨_,⟨(trim (by omega : z%2≤x) bad).trans hf,at_right a hy hz⟩,both a hy hz⟩

  have split_run (a : Bool) (u : List Bool) :
      ∃ x v, 0<x ∧ a::u = R a x ++ v ∧ (v=[] ∨ ∃ s, v=(!a)::s) := by
    induction u with
    | nil => exact ⟨1,[],by decide,by simp [R],Or.inl rfl⟩
    | cons b u ih =>
      by_cases h : b=a
      · subst b
        obtain ⟨x,v,hx,hv,ht⟩ := ih
        exact ⟨x+1,v,by omega,by simpa [R,List.replicate_succ] using congrArg (List.cons a) hv,ht⟩
      · have hb : b = !a := by cases a <;> cases b <;> simp_all
        exact ⟨1,b::u,by decide,by simp [R],Or.inr ⟨u,by rw [hb]⟩⟩

  obtain ⟨x,v,hx,e1,t1⟩ := split_run a u
  rcases t1 with nil1|⟨u2,e2⟩
  · refine ⟨x,0,0,0,Or.inl rfl,?_⟩
    simp [hw,e1,nil1,R]
  obtain ⟨y,v2,hy,e3,t2⟩ := split_run (!a) u2
  rcases t2 with nil2|⟨u3,e4⟩
  · refine ⟨x,y,0,0,Or.inl rfl,?_⟩
    simp [hw,e1,e2,e3,nil2,R]
  simp only [Bool.not_not] at e4
  obtain ⟨z,v3,hz,e5,t3⟩ := split_run a u3
  rcases t3 with nil3|⟨u4,e6⟩
  · refine ⟨x,y,z,0,Or.inl rfl,?_⟩
    simp [hw,e1,e2,e3,e4,e5,nil3,R,List.append_assoc]
  obtain ⟨t,v4,ht,e7,t4⟩ := split_run (!a) u4
  have ew : w=four a x y z t ++ v4 := by
    simp [hw,e1,e2,e3,e4,e5,e6,e7,four,List.append_assoc]
  have hf : four a x y z t <:+: w := ⟨[],v4,by simp [ew]⟩
  obtain ⟨hxz,hty⟩ := inequalities hu hx hy hz ht hf
  rcases t4 with nil4|⟨u5,e8⟩
  · exact ⟨x,y,z,t,Or.inr hxz,by simpa only [nil4,List.append_nil] using ew⟩
  simp only [Bool.not_not] at e8
  obtain ⟨p,v5,hp,e9,_⟩ := split_run a u5
  have hs : four (!a) y z t p <:+: w := by
    refine ⟨R a x,v5,?_⟩
    simp [ew,four,e8,e9,List.append_assoc]
  have hb := (inequalities hu hy hz ht hp hs).1
  omega

theorem reverse_mixed {w : List Bool} (h : ∃ v ∈ abSq w, false ∈ v ∧ true ∈ v) :
    ∃ v ∈ abSq w.reverse, false ∈ v ∧ true ∈ v := by
  obtain ⟨v,hv,hf,ht⟩ := h
  exact ⟨v.reverse, square_reverse hv, List.mem_reverse.mpr hf, List.mem_reverse.mpr ht⟩

/-- A terminal with equal letter counts before its last marked letter
and no mixed square satisfies the sharp one-sided median estimate. -/
theorem unmixed_terminal {a : Bool} {u v : List Bool} (h : u.count a=v.count a)
    (hu : ¬∃ s ∈ abSq (u++v++[a]), false ∈ s ∧ true ∈ s) :
    u.length/2 ≤ numNonequiv (u++v++[a]) := by
  let w := u++v++[a]
  have rev : ¬∃ s ∈ abSq w.reverse, false ∈ s ∧ true ∈ s := by
    intro hs
    apply hu
    simpa only [List.reverse_reverse] using reverse_mixed hs
  obtain ⟨x,y,z,t,hc,he⟩ := unary_shape a (u++v).reverse
    (by rw [show w=u++v++[a] from rfl, List.reverse_append]; rfl) rev
  have hw : w=List.replicate t (!a) ++ List.replicate z a ++
      List.replicate y (!a) ++ List.replicate x a := by
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_replicate,List.append_assoc]
      using congrArg List.reverse he
  have nc : w.count a=2*u.count a+1 := by simp [w,h]; omega
  have nx : w.count a=z+x := by rw [hw]; cases a <;> simp [List.count_replicate]
  have ua : u.count a + u.count (!a)=u.length := by cases a <;> simp
  have up : u <+: w := ⟨v++[a],by simp [w]⟩
  have hz : List.replicate z a <:+: w := by
    exact ⟨List.replicate t (!a),List.replicate y (!a)++List.replicate x a,
      by simp only [hw,List.append_assoc]⟩
  rcases hc with rfl|hx
  · have hy : List.replicate y (!a) <:+: w := by
      exact ⟨List.replicate z a,List.replicate x a,by simp [hw]⟩
    have hr : List.replicate x a <:+: w := by
      exact ⟨List.replicate z a++List.replicate y (!a),[],by simp [hw]⟩
    have hb : u.count (!a) ≤ y := by
      have nb : w.count (!a)=y := by rw [hw]; cases a <;> simp [List.count_replicate]
      exact (up.isInfix.count_le _).trans nb.le
    have h1 := two_pure_runs a hz hy
    have h2 := two_pure_runs a hr hy
    change u.length/2 ≤ numNonequiv w
    omega
  · let r := List.replicate t (!a) ++ List.replicate z a
    have hp : r <+: w := by
      exact ⟨List.replicate y (!a)++List.replicate x a,by simp only [hw,r,List.append_assoc]⟩
    have ht : List.replicate t (!a) <:+: w := (List.prefix_append _ _).isInfix.trans hp.isInfix
    have rb : r.count (!a)=t := by cases a <;> simp [r,List.count_replicate]
    have ra : r.count a=z := by cases a <;> simp [r,List.count_replicate]
    have hb : u.count (!a) ≤ t := by
      rcases List.prefix_or_prefix_of_prefix up hp with he|he
      · exact (he.isInfix.count_le _).trans rb.le
      · have := he.isInfix.count_le a
        omega
    have h1 := two_pure_runs a hz ht
    change u.length/2 ≤ numNonequiv w
    omega

/-- At most one extra occurrence of either letter in an alternating word. -/
theorem balanced {u : List Bool} (a : Bool)
    (hu : ¬∃ b : Bool, [b,b] <:+: u) :
    2*u.count a ≤ u.length+1 ∧ u.length ≤ 2*u.count a+1 := by
  induction u using List.twoStepInduction with
  | nil => simp
  | singleton b => by_cases e : b=a <;> simp [e]
  | cons_cons b c u ih =>
    have ne : c≠b := by
      intro he
      subst c
      exact hu ⟨b,[],u,rfl⟩
    have h := ih (fun ⟨t,ht⟩ => hu ⟨t,ht.trans (show u <:+: b::c::u from ⟨[b,c],[],by simp⟩)⟩)
    have h1 : (b::c::u).count a=u.count a+1 := by
      cases a <;> cases b <;> cases c <;> simp_all
    rw [h1,List.length_cons,List.length_cons]
    omega

/-- All positive multiples of four up to the available length yield different classes. -/
theorem alternating_long {w : List Bool} {j : ℕ} (h : 4*j+1 ≤ w.length)
    (hd : ¬∃ b : Bool, [b,b] <:+: w) : j ≤ numNonequiv w := by
  cases j with
  | zero => omega
  | succ k =>
    let v := w.take (4*(k+1)+1)
    have hv : v <:+: w := (List.take_prefix _ w).isInfix
    have len : v.length=2*(2*(k+1))+1 := by
      simp only [v,List.length_take]
      omega
    rcases double_or_alt len with ⟨b,hb⟩|⟨a,ha⟩
    · exact (hd ⟨b,hb.trans hv⟩).elim
    apply enough_lengths (k:=k) (fun i => 4*(i+1)) (by intros; omega)
    intro i hi
    let s := (List.replicate (i+1) [a,!a]).flatten
    have ls : s.length=2*(i+1) := alt_len _ _
    have sub : s++s <:+: v := by
      refine ⟨[],(List.replicate (2*(k-i)) [a,!a]).flatten++[a],?_⟩
      rw [List.nil_append,ha, show 2*(k+1)=(i+1+(i+1))+2*(k-i) by omega,
        alt_add,alt_add]
      simp only [s,List.append_assoc]
    exact ⟨s++s,⟨sub.trans hv,join_sq (by omega) (List.Perm.refl _)⟩,
      by rw [List.length_append,ls]; omega⟩

theorem no_double_terminal {a : Bool} {x y : List Bool} (h : x.count a=y.count a)
    (hd : ¬∃ b : Bool, [b,b] <:+: x++y++[a]) :
    x.length/2 ≤ numNonequiv (x++y++[a]) := by
  have hx : x <:+: x++y++[a] := ⟨[],y++[a],by simp⟩
  have hl := (balanced a (fun ⟨b,hb⟩ => hd ⟨b,hb.trans hx⟩)).2
  have ht := (balanced a hd).1
  simp only [List.count_append,List.count_singleton_self] at ht
  exact alternating_long (by omega) hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9eb0e04ce0750e5f1b7a023b92fb8948043ee0af/reductions/oeis-a268084.R1.H2.R3.lean#L172-L178 (via LTS Wiki)
-- Adapted equality-of-types argument with the finite set supplied above.
theorem complete_prefix {w u : List Bool} (h : u <:+: w) (hc : numNonequiv w ≤ numNonequiv u) :
    ∀ s ∈ abSq w, ∃ t ∈ abSq u, t.Perm s := by
  let T (v : List Bool) := ((↑) : List Bool → Multiset Bool) '' abSq v
  have sub : T u ⊆ T w := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,⟨hv.1.trans h,hv.2⟩,rfl⟩
  have e : T u=T w := by
    by_contra ne
    exact (Nat.not_lt.mpr hc)
      (Set.ncard_lt_ncard (ssubset_of_subset_of_ne sub ne) (types_finite w))
  intro s hs
  have mem : (s : Multiset Bool) ∈ T u := e.symm ▸ (show (s : Multiset Bool) ∈ T w from ⟨s,hs,rfl⟩)
  obtain ⟨t,ht,hts⟩ := mem
  exact ⟨t,ht,Multiset.coe_eq_coe.mp hts⟩

/-- A long first part forces a terminal to keep both witness kinds.
Otherwise the one-sided estimate gives enough classes for equality of catalogues. -/
theorem witnesses {w x y : List Bool} {a : Bool} (h : x.count a=y.count a)
    (hx : 2*numNonequiv w+1≤x.length) (hsub : x++y++[a] <:+: w)
    (hm : ∃ s ∈ abSq w, false ∈ s ∧ true ∈ s) (hd : ∃ b : Bool, [b,b] <:+: w) :
    2*numNonequiv (x++y++[a])+1≤x.length ∧
    (∃ s ∈ abSq (x++y++[a]), false ∈ s ∧ true ∈ s) ∧
    (∃ b : Bool, [b,b] <:+: x++y++[a]) := by
  have le : numNonequiv (x++y++[a]) ≤ numNonequiv w := by
    refine Set.ncard_le_ncard ?_ (types_finite w)
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1.trans hsub,hs.2⟩,rfl⟩
  refine ⟨by omega,?_,?_⟩
  · by_contra hn
    have low := unmixed_terminal h hn
    obtain ⟨s,hs,hf,ht⟩ := hm
    obtain ⟨t,ht',hp⟩ := complete_prefix hsub (by omega) s hs
    exact hn ⟨t,ht',hp.mem_iff.mpr hf,hp.mem_iff.mpr ht⟩
  · by_contra hn
    have low := no_double_terminal h hn
    obtain ⟨b,hb⟩ := hd
    have sq : [b,b] ∈ abSq w := ⟨hb,1,by decide,rfl,List.Perm.refl _⟩
    obtain ⟨t,ht,hp⟩ := complete_prefix hsub (by omega) [b,b] sq
    have e : t=[b,b] := List.perm_replicate.mp (show t.Perm (List.replicate 2 b) from hp)
    exact hn ⟨b,e ▸ ht.1⟩

/-- Split at the middle occurrence of the odd-count letter and orient
the longer side first. -/
theorem oriented (k : ℕ) (w : List Bool) (h : w.length=4*k+3) :
    ∃ (a : Bool) (x y : List Bool), x.count a=y.count a ∧ 2*k+1≤x.length ∧
      (w=x++[a]++y ∨ w.reverse=x++[a]++y) := by
  obtain ⟨a,n,hn⟩ : ∃ (a : Bool) (n : ℕ), w.count a=2*n+1 := by
    have := List.count_true_add_count_false w
    by_cases hz : w.count true%2=1
    · exact ⟨true,w.count true/2,by omega⟩
    · exact ⟨false,w.count false/2,by omega⟩
  obtain ⟨x,y,hx,he⟩ := slice a n w (by omega)
  rw [he,List.count_append,List.count_append,List.count_singleton_self] at hn
  by_cases hh : 2*k+1≤x.length
  · exact ⟨a,x,y,by omega,hh,Or.inl he⟩
  · rw [he,List.length_append,List.length_append] at h
    refine ⟨a,y.reverse,x.reverse,by simp only [List.count_reverse]; omega,?_,Or.inr ?_⟩
    · simp only [List.length_reverse]
      change x.length+1+y.length=4*k+3 at h
      omega
    · simp [he,List.reverse_append]

/-- Every length 4k+3 word has a terminal with first part of length 2k+1. -/
theorem terminal (k : ℕ) (w : List Bool) (h : w.length=4*k+3) :
    ∃ (a : Bool) (x y z : List Bool), x.count a=y.count a ∧ x.length=2*k+1 ∧
      w=x++y++[a]++z := by
  let x := w.take (2*k+1)
  let v := w.drop (2*k+1)
  have he : x++v=w := List.take_append_drop _ _
  have hx : x.length=2*k+1 := by simp only [x,List.length_take]; omega
  have hv : v.length=2*k+2 := by simp only [v,List.length_drop]; omega
  obtain ⟨a,ha⟩ : ∃ a : Bool, x.count a < v.count a := by
    have := List.count_true_add_count_false x
    have := List.count_true_add_count_false v
    by_cases hh : x.count true < v.count true
    · exact ⟨true,hh⟩
    · exact ⟨false,by omega⟩
  obtain ⟨y,z,hy,hz⟩ := slice a (x.count a) v ha
  exact ⟨a,x,y,z,hy.symm,hx,by rw [← he,hz];simp only [List.append_assoc]⟩

/-- Two descriptions of the first occurrence of b agree on its successor. -/
theorem first_agree {b c d : Bool} {v r p q : List Bool} (hv : b ∉ v) (hp : b ∉ p)
    (he : v ++ b::c::r = p ++ b::d::q) : c=d := by
  induction v generalizing p with
  | nil =>
    cases p with
    | nil => simp at he; exact he.1
    | cons a p =>
      have e : b=a := (List.cons.inj he).1
      exact False.elim (hp (by simp [e]))
  | cons a v ih =>
    cases p with
    | nil =>
      have e : a=b := (List.cons.inj he).1
      exact False.elim (hv (by simp [e]))
    | cons f p =>
      exact ih (fun hb => hv (List.mem_cons_of_mem _ hb))
        (fun hb => hp (List.mem_cons_of_mem _ hb)) (List.cons.inj he).2

/-- Truncate at the last a. The omitted suffix contains no a, so the
singleton at the end of the terminal becomes a forbidden first occurrence
when the entire word is read backwards. -/
theorem incompatible (h1 : H1) (h2 : H2) {k : ℕ} {w x y : List Bool} {a : Bool}
    (hl : w.length=4*k+3) (ht : numNonequiv w=k)
    (hm : ∃ s ∈ abSq w, false ∈ s ∧ true ∈ s) (hd : ∃ b : Bool, [b,b] <:+: w)
    (he : x.count a=y.count a) (hx : 2*k+1≤x.length) (hw : w=x++[a]++y) : False := by
  obtain ⟨p,q,hp,hq⟩ := slice a (x.count a) ([a]++y)
    (by rw [List.count_append,List.count_singleton_self]; omega)
  have wf : w=x++p++[a]++q := by
    rw [hw,List.append_assoc,hq]
    simp only [List.append_assoc]
  have miss : a ∉ q.reverse := by
    have e := congrArg (List.count a) hq
    simp only [List.count_append,List.count_singleton_self] at e
    rw [← List.count_eq_zero,List.count_reverse]
    omega
  have sub : x++p++[a] <:+: w := ⟨[],q,by rw [List.nil_append,wf]⟩
  obtain ⟨bound,mixed,pair⟩ := witnesses hp.symm (by omega) sub hm hd
  obtain ⟨r,hr⟩ := h2 a x p hp.symm bound mixed pair
  have rev : w.reverse=q.reverse++a::(!a)::r.reverse := by
    rw [wf,hr]
    simp [List.reverse_append]
  obtain ⟨b,i,j,z,hb,hi,hv⟩ := terminal k w.reverse (by simpa using hl)
  have sub' : i++j++[b] <:+: w.reverse := ⟨[],z,by rw [List.nil_append,hv]⟩
  have hd' : ∃ c : Bool, [c,c] <:+: w.reverse := by
    obtain ⟨c,hc⟩ := hd
    exact ⟨c,by simpa using hc.reverse⟩
  obtain ⟨bound',mixed',pair'⟩ := witnesses hb
    (by rw [count_reversal,ht,hi]) sub' (reverse_mixed hm) hd'
  obtain ⟨v,t,hv',ht'⟩ := h1 b i j hb bound' mixed' pair' a
  have ha : (!a)=a := first_agree (r:=r.reverse) (q:=t++z) miss hv' (by
    rw [← rev,hv,ht']
    simp only [List.append_assoc,List.cons_append])
  cases a <;> contradiction

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1.H2 := by
  intro h1 h2 k w hl ht hm
  rcases double_or_alt (j:=2*k+1) (w:=w) (by omega) with hd|ha
  · exfalso
    obtain ⟨a,x,y,he,hx,hw|hw⟩ := oriented k w hl
    · exact incompatible h1 h2 hl ht hm hd he hx hw
    · obtain ⟨c,hc⟩ := hd
      exact incompatible h1 h2 (w:=w.reverse) (k:=k) (by simpa using hl)
        ((count_reversal w).trans ht) (reverse_mixed hm) ⟨c,by simpa using hc.reverse⟩ he hx hw
  · exact ha

end OMA.R_oeis_a268084_R1_H2_R1_H2_R2
