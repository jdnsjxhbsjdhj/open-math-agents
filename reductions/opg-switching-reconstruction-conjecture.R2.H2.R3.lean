import OMAReductions.R_opg_switching_reconstruction_conjecture_R2

-- Reduction opg-switching-reconstruction-conjecture.R2.H2.R3 of step opg-switching-reconstruction-conjecture.R2.H2
-- Credit: @Falcury

namespace OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3

/-
Choose one isomorphism e_i of each matched card. A common block s is a
set whose image t is independent of i. In a nonisomorphic pair:

* If the pivot matching σ also carries s to t, count the ordered double
  switches in the block which return a copy of G. The off-diagonal terms
  occur twice. The diagonals differ by |s|. Thus |s| is even.
* Conversely, internal signed degree sums recover the block membership
  of each pivot whenever |s| is even. This gives a parity refinement test:
  in an even common subblock, the number of vertices of even degree into
  the enclosing even common block must be even.
* Any pivot crossing one odd block crosses every odd block, by applying
  the even case to symmetric differences. In particular three disjoint
  odd common blocks suffice for reconstruction.

Neither branch assumes the presence of singleton blocks.
-/

open OMA.S_opg_switching_reconstruction_conjecture Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8501cb147ce4a937ed8fcdfad3ae555c26768eda/reductions/opg-switching-reconstruction-conjecture.R2.lean#L42-L52 (via LTS Wiki)
-- Credit: @Air-crypto (switchAdj, switchInvolution and switchMap)
private theorem switchAdj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a b : V) :
    (switch G v).Adj a b ↔ a ≠ b ∧ (if a = v ∨ b = v then ¬ G.Adj a b else G.Adj a b) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : a = v ∨ b = v
  · have hr : b = v ∨ a = v := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (b = v ∨ a = v) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

private theorem switchInvolution {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) : switch (switch G a) a = G := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y; simp
  by_cases h : x = a ∨ y = a <;> simp [switchAdj, hxy, h]

private theorem switchMap {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    Nonempty (switch G v ≃g switch H (e v)) := by
  classical
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change (switch H (e v)).Adj (e x) (e y) ↔ (switch G v).Adj x y
  rw [switchAdj, switchAdj]
  simp only [e.injective.ne_iff, e.injective.eq_iff, e.map_rel_iff]


variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma commute (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    switch (switch G i) j = switch (switch G j) i := by
  ext x y
  by_cases h : x = y
  · subst y; simp
  by_cases p : x = i ∨ y = i <;> by_cases q : x = j ∨ y = j <;>
    simp [switchAdj,h,p,q]

omit [Fintype V] in
lemma diagonal (f : V → V → ℤ) (hf : ∀ i j, f i j = f j i) (s : Finset V) :
    Even ((∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + ∑ j ∈ s, f a j, ?_⟩
    simp only [sum_insert ha, sum_add_distrib]
    have eq : ∑ j ∈ s, f j a = ∑ j ∈ s, f a j := sum_congr rfl fun j _ => hf j a
    linarith

omit [Fintype V] [DecidableEq V] in
lemma reindexZ (e : V ≃ V) (s t : Finset V) (he : ∀ x, x ∈ s ↔ e x ∈ t)
    (f g : V → ℤ) (h : ∀ x, f x = g (e x)) :
    ∑ i ∈ s, f i = ∑ j ∈ t, g j :=
  Finset.sum_equiv e he (fun i _ => h i)

omit [Fintype V] in
lemma even_block (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i))
    (hne : ¬ Nonempty (G ≃g H)) (s t : Finset V)
    (h : ∀ i x, x ∈ s ↔ e i x ∈ t) (ha : ∀ x, x ∈ s ↔ σ x ∈ t) :
    Even s.card := by
  let f := fun (A : SimpleGraph V) => if Nonempty (G ≃g A) then (1:ℤ) else 0
  let F := fun (A : SimpleGraph V) (i j : V) => f (switch (switch A i) j)
  have sym (A : SimpleGraph V) (i j : V) : F A i j = F A j i := by
    unfold F
    rw [commute]
  have equal : (∑ i ∈ s, ∑ j ∈ s, F G i j) = ∑ i ∈ t, ∑ j ∈ t, F H i j := by
    refine reindexZ σ s t ha _ _ fun i => ?_
    refine reindexZ (e i).toEquiv s t (h i) _ _ fun j => ?_
    obtain ⟨u⟩ := switchMap (e i) j
    have iff : Nonempty (G ≃g switch (switch G i) j) ↔
        Nonempty (G ≃g switch (switch H (σ i)) (e i j)) :=
      ⟨fun ⟨b⟩ => ⟨b.trans u⟩,fun ⟨b⟩ => ⟨b.trans u.symm⟩⟩
    change f (switch (switch G i) j) = f (switch (switch H (σ i)) (e i j))
    simp only [f,iff]
  have dG (i : V) : F G i i = 1 := by
    unfold F
    rw [switchInvolution]
    simp [f]
  have dH (i : V) : F H i i = 0 := by
    unfold F
    rw [switchInvolution]
    simp [f,hne]
  have a := (diagonal _ (sym H) t).sub (diagonal _ (sym G) s)
  simp only [dG,dH,sum_const_zero,sub_zero,sum_const,nsmul_eq_mul,mul_one,equal,
    sub_sub_cancel] at a
  exact_mod_cast a

/-- The deck recovers, for every common block, the signed internal row
sum at the matched pivot. An external pivot contributes zero. -/
lemma recover_block (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i))
    (s t : Finset V) (h : ∀ i x, x ∈ s ↔ e i x ∈ t) :
    ∀ i, (if i ∈ s then (s.card : ℤ) - 1 - 2 * ∑ y ∈ s, (if G.Adj i y then (1:ℤ) else 0)
          else 0) =
      (if σ i ∈ t then (t.card : ℤ) - 1 - 2 * ∑ y ∈ t, (if H.Adj (σ i) y then (1:ℤ) else 0)
          else 0) := by
  let w := fun (A : SimpleGraph V) (x y : V) =>
    (1:ℤ) - (if x = y then 1 else 0) - 2 * (if A.Adj x y then 1 else 0)
  let score := fun (A : SimpleGraph V) (u : Finset V) =>
    ∑ x ∈ u, ∑ y ∈ u, w A x y
  let row := fun (A : SimpleGraph V) (u : Finset V) (i : V) =>
    if i ∈ u then ∑ y ∈ u, w A i y else 0
  have delta (A : SimpleGraph V) (u : Finset V) (i : V) :
      score (switch A i) u = score A u - 4 * row A u i := by
    have entry (x y : V) : w (switch A i) x y =
        w A x y - 2 * (if i = x then w A i y else 0) -
        2 * (if i = y then w A i x else 0) := by
      by_cases hxy : x = y
      · subst y
        by_cases hi : i = x
        · subst i; simp [w]
        simp [w,hi]
      by_cases hi : i = x
      · subst i
        by_cases ha : A.Adj x y <;> simp [switchAdj,w,hxy,ha]
      by_cases hj : i = y
      · subst i
        by_cases ha : A.Adj x y <;>
          simp [switchAdj,w,hxy,hi,ha,A.adj_comm y x]
      simp [switchAdj,w,hxy,hi,hj,Ne.symm hi,Ne.symm hj]
    unfold score
    simp_rw [entry, sum_sub_distrib, ← mul_sum]
    rw [sum_comm (f := fun x y => if i = x then w A i y else 0)]
    by_cases hi : i ∈ u <;> simp [sum_ite_eq, row,hi]
    ring
  have cardeq (i : V) : score (switch G i) s = score (switch H (σ i)) t := by
    refine reindexZ (e i).toEquiv s t (h i) _ _ fun x => ?_
    refine reindexZ (e i).toEquiv s t (h i) _ _ fun y => ?_
    simp [w,(e i).map_rel_iff]
  have eq (i : V) : score G s - 4 * row G s i = score H t - 4 * row H t (σ i) := by
    rw [← delta,← delta]
    exact cardeq i
  have total (A : SimpleGraph V) (u : Finset V) :
      ∑ i, row A u i = score A u := by
    simp [row,score]
  have sums := sum_congr (s₁ := (univ : Finset V)) rfl (fun i _ => eq i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,σ.sum_comp (row H t),
    total,total,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at sums
  have high : (4 : ℤ) < Fintype.card V := by omega
  have sc : score G s = score H t := by
    apply mul_left_cancel₀ (show (Fintype.card V : ℤ) - 4 ≠ 0 by omega)
    linarith
  intro i
  have ri : row G s i = row H t (σ i) := by linarith [eq i]
  have expand (A : SimpleGraph V) [DecidableRel A.Adj] (u : Finset V) (x : V) :
      row A u x = (if x ∈ u then (u.card : ℤ) - 1 -
        2 * ∑ y ∈ u, (if A.Adj x y then (1:ℤ) else 0) else 0) := by
    have entry (y : V) : w A x y = 1 - (if x = y then 1 else 0) -
        2 * (if A.Adj x y then 1 else 0) := by
      by_cases ha : A.Adj x y <;> simp [w,ha]
    by_cases hx : x ∈ u <;>
      simp only [row,hx,if_true,if_false,entry,sum_sub_distrib,← mul_sum,
        sum_const,nsmul_eq_mul,mul_one,sum_ite_eq]
  rw [expand,expand] at ri
  exact ri

lemma align (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i))
    (s t : Finset V) (h : ∀ i x, x ∈ s ↔ e i x ∈ t) (hs : Even s.card) (i : V) :
    i ∈ s ↔ σ i ∈ t := by
  have eq := recover_block G H hn σ e s t h i
  have hc : s.card = t.card :=
    Finset.card_equiv (e i).toEquiv (fun x => h i x)
  obtain ⟨k,hk⟩ := hs
  by_cases a : i ∈ s <;> by_cases b : σ i ∈ t <;>
    simp only [a,b,if_true,if_false] at eq ⊢ <;> omega

open scoped symmDiff

omit [Fintype V] in
lemma pair_odd (s u : Finset V) (hs : ¬ Even s.card) (hu : ¬ Even u.card) :
    Even (s ∆ u).card := by
  have h₁ := card_sdiff_add_card_inter s u
  have h₂ := card_sdiff_add_card_inter u s
  rw [inter_comm u] at h₂
  change Even ((s \ u) ∪ (u \ s)).card
  rw [card_union_of_disjoint (by rw [disjoint_left]; simp; tauto)]
  simp only [Nat.even_iff] at *
  omega

omit [Fintype V] in
/-- Switching flips the parity of every degree into an even block exactly
when the pivot lies inside the block, including at the pivot itself. -/
lemma flip (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (hs : Even s.card) (i x : V) :
    (∑ y ∈ s, if (switch G i).Adj x y then (1:ℤ) else 0) % 2 =
    ((∑ y ∈ s, if G.Adj x y then (1:ℤ) else 0) + if i ∈ s then 1 else 0) % 2 := by
  let f := fun y => (if (switch G i).Adj x y then (1:ℤ) else 0) -
    (if G.Adj x y then 1 else 0) - (if i = y then 1 else 0) - (if i = x then 1 else 0)
  have point (y : V) : f y % 2 = 0 := by
    by_cases h : x = y
    · subst y
      by_cases a : i = x <;> simp [f,a] <;> decide
    by_cases a : x = i <;> by_cases b : y = i <;> by_cases c : G.Adj x y <;>
      simp [f,switchAdj,h,c,a,b,eq_comm (a := i)] <;> first | omega | grind
  have sm (u : Finset V) : (∑ y ∈ u, f y) % 2 = 0 := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih => rw [sum_insert ha]; have := point a; omega
  have z := sm s
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq] at z
  obtain ⟨k,hk⟩ := hs
  by_cases a : i = x <;> by_cases b : i ∈ s <;>
    simp only [a,b,if_true,if_false,mul_one,mul_zero] at z ⊢ <;> omega

lemma refine_even (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i)) (hne : ¬ Nonempty (G ≃g H))
    (s t u v : Finset V) (h : ∀ i x, x ∈ s ↔ e i x ∈ t) (hs : Even s.card)
    (g : ∀ i x, x ∈ u ↔ e i x ∈ v) (hu : Even u.card) (sub : u ⊆ s) :
    Even (u.filter fun x => (∑ y ∈ s, if G.Adj x y then (1:ℤ) else 0) % 2 = 0).card := by
  have a := align G H hn σ e s t h hs
  have b := align G H hn σ e u v g hu
  have size := card_equiv σ a
  have ht : Even t.card := size ▸ hs
  refine even_block G H σ e hne _
    (v.filter fun x => (∑ y ∈ t, if H.Adj x y then (1:ℤ) else 0) % 2 = 0) ?_ ?_
  · intro i x
    have q : (∑ y ∈ s, if (switch G i).Adj x y then (1:ℤ) else 0) =
        ∑ y ∈ t, if (switch H (σ i)).Adj (e i x) y then (1:ℤ) else 0 := by
      refine reindexZ (e i).toEquiv s t (h i) _ _ fun y => ?_
      simp [(e i).map_rel_iff]
    have r := congrArg (fun z : ℤ => z % 2) q
    change _ % 2 = _ % 2 at r
    rw [flip G s hs i x, flip H t ht (σ i) (e i x)] at r
    simp only [mem_filter,g i x]
    apply and_congr_right
    intro _
    by_cases hi : i ∈ s
    · simp only [hi,(a i).mp hi,if_true] at r
      omega
    · have hnot := mt (a i).mpr hi
      simp only [hi,hnot,if_false] at r
      omega
  · intro x
    simp only [mem_filter,← b x]
    apply and_congr_right
    intro hx
    have hxs := sub hx
    have q := recover_block G H hn σ e s t h x
    simp only [hxs,(a x).mp hxs,if_true,size] at q
    omega

/-- All common blocks have even order and the matching respects every block. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    ∀ (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i)),
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v : V, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        (degree lo + degree hi = (Fintype.card V : ℤ) - 1)) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    (∀ s t u v : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) → Even s.card →
      (∀ i x, x ∈ u ↔ e i x ∈ v) → Even u.card → u ⊆ s →
      Even (u.filter fun x => (∑ y ∈ s, if G.Adj x y then (1:ℤ) else 0) % 2 = 0).card) →
    (∀ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) → ∀ i,
      (if i ∈ s then (s.card : ℤ) - 1 - 2 * ∑ y ∈ s, (if G.Adj i y then (1:ℤ) else 0)
          else 0) =
      (if σ i ∈ t then (t.card : ℤ) - 1 - 2 * ∑ y ∈ t, (if H.Adj (σ i) y then (1:ℤ) else 0)
          else 0)) →
    (∀ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) →
      Even s.card ∧ ∀ i, i ∈ s ↔ σ i ∈ t) →
    Nonempty (G ≃g H)

/-- Some common block has odd order. A single pivot detects every odd block,
including those with no fixed points. Every pivot that crosses a block has
zero signed internal degree on its own side. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    ∀ (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i)),
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v : V, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        (degree lo + degree hi = (Fintype.card V : ℤ) - 1)) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    (∀ s t u v : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) → Even s.card →
      (∀ i x, x ∈ u ↔ e i x ∈ v) → Even u.card → u ⊆ s →
      Even (u.filter fun x => (∑ y ∈ s, if G.Adj x y then (1:ℤ) else 0) % 2 = 0).card) →
    (∀ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) → ∀ i,
      (if i ∈ s then (s.card : ℤ) - 1 - 2 * ∑ y ∈ s, (if G.Adj i y then (1:ℤ) else 0)
          else 0) =
      (if σ i ∈ t then (t.card : ℤ) - 1 - 2 * ∑ y ∈ t, (if H.Adj (σ i) y then (1:ℤ) else 0)
          else 0)) →
    (∀ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) →
      Even s.card → ∀ i, i ∈ s ↔ σ i ∈ t) →
    (∃ a : V, ∃ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) ∧ ¬ (a ∈ s ↔ σ a ∈ t) ∧
      ∀ u v : Finset V, (∀ i x, x ∈ u ↔ e i x ∈ v) →
        (Even u.card ↔ (a ∈ u ↔ σ a ∈ v))) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R2.H2 := by
  intro h₁ h₂ V _ _ G H _ _ hn hd hext hpair
  obtain ⟨σ,cards⟩ := hd
  let e : ∀ i, switch G i ≃g switch H (σ i) := fun i => (cards i).some
  by_contra hne
  have hp := refine_even G H hn σ e hne
  have hc := align G H hn σ e
  have hr := recover_block G H hn σ e
  by_cases hall : ∀ s t : Finset V, (∀ i x, x ∈ s ↔ e i x ∈ t) → Even s.card
  · exact hne (h₁ V G H hn σ e hext hpair hp hr
      (fun s t h => ⟨hall s t h, hc s t h (hall s t h)⟩))
  push Not at hall
  obtain ⟨s,t,h,hs⟩ := hall
  have miss : ∃ a, ¬ (a ∈ s ↔ σ a ∈ t) :=
    not_forall.mp (fun ha => hs (even_block G H σ e hne s t h ha))
  obtain ⟨a,ha⟩ := miss
  refine hne (h₂ V G H hn σ e hext hpair hp hr hc ⟨a,s,t,h,ha,?_⟩)
  intro u v hu
  refine ⟨fun h₀ => hc u v hu h₀ a, ?_⟩
  intro hv
  by_contra ho
  have hi : ∀ i x, x ∈ s ∆ u ↔ e i x ∈ t ∆ v := by
    intro i x
    simp only [mem_symmDiff,h i x,hu i x]
  have bad := hc _ _ hi (pair_odd s u hs ho) a
  simp only [mem_symmDiff] at bad
  tauto

end OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3
