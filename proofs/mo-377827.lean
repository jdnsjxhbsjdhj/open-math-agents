import OMAStatements.S_mo_377827
import Mathlib

/-!
# Localizing every complete subforcing by fusion
Source: https://mathoverflow.net/questions/377827/preserving-supercompactness-in-intermediate-forcing-extensions
Credit: @Cameron-Lyons

Let V be Laver prepared at κ. The result supplies conditions
on the Boolean completion of the forcing that ensure every
regular suborder preserves supercompactness. In fact on a dense
set of cones each subforcing is equivalent to a coordinate
subforcing. Indestructibility under <κ-directed closed forcings
therefore applies on each such cone. A stronger condition forcing
failure would contradict this. The Boolean algebra argument works
even without large cardinals.

First minimize the number of coordinates sufficient to read a
given complete subalgebra C below some nonzero condition. Below
this condition, each surviving coordinate is indispensable on
every further restriction. On a front at stage i, fix two cells
with opposite i-th bits of a surviving coordinate j. Some value
in C, read on the surviving coordinates, needs j on the first
cell. The pair test gives a pure refinement on which this value
distinguishes those two cells. Directed closure handles all pairs
on the small front. Complete Boolean operations now recover the
bit from C. Fusion recovers all the bits under a single condition
q. The two algebras have equal traces on q. Projecting to their
respective least covers of q gives isomorphic cones.

Concrete example: a finite product of generalized κ-Sacks forcings
at a strongly inaccessible κ. Use pruned, downward and <κ-limit
closed perfect trees in 2^{<κ} with a club of splitting heights
on each branch, ordered by inclusion. A directed family of size
less than κ has its intersection as a lower bound. Through any
common node one builds a common branch: at a successor at least
one of the two children is common by finite directedness. Use
closure at limits. Along any common branch intersect the fewer
than κ clubs of splitting heights.

In the Boolean completion take P to be the product boxes, A(X)
the complete coordinate algebra and b(j,i) the bit of the j-th
generic branch at i. These bits completely generate A(X):
membership of the generic branch in a tree is the conjunction
of exclusion of the basic cylinders missing that tree. This gives
the tree's Boolean value since one can densely refine to lie
inside the tree or on a node outside it. Boxes below any nonzero
coordinate value are dense and <κ-directed closed.

At stage i take the front of tuples of immediate successors of
splitting nodes of rank i in each tree, numbering from zero.
These decide bit i and have size less than κ by inaccessibility.
A pure refinement keeps all these tips, hence all splitting nodes
through that rank. Intersections of small directed families of
pure refinements still keep every tip. For fusion, play the
given refinement rule, taking intersections at limits. In the
final intersection the first i+1 splitting levels stabilize for
each i < κ. Through any node one can build a branch as before,
and its stabilized splitting levels form a continuous unbounded
sequence. Thus the intersection is a condition.

For the pair test take x on coordinates X not readable without
j on the first restricted box. Below that box there are two
subboxes deciding x oppositely with identical restrictions off j.
Indeed first work in the X-subproduct. If opposite decisions
always had incompatible projections off j, the join of projections
of positive decisions would read x there. Otherwise take a common
refinement off j, leaving the remaining coordinates outside X
unchanged. Pass these refinements to the second box wherever
the two front tips agree. The j-tips are different. Refine the
second box to decide x, pass the shared refinements back, then
choose the opposite decision in the first box. In each tree
splice the chosen subtrees under their respective tips, leaving
the unused tips intact. This preserves the front and gives the
required pure refinement. All splices retain the splitting
levels through rank i and a closed unbounded tail on each branch.

This verification of the example and the application of Laver
indestructibility are in prose. Lean proves the general Boolean
criterion, including the local isomorphism and transfer of the
directed closure property.
-/


namespace OMA.S_mo_377827

open Set Cardinal

variable {K J B T H : Type} [CompleteBooleanAlgebra B] [PartialOrder T] {C D s : Set B}
  {a c d p q r x y u v z : B}

def proj (C : Set B) (x : B) : B := sInf {c ∈ C | x ≤ c}

lemma proj_mem (hC : completeSub C) : proj C x ∈ C := hC.2.2 _ fun _ h => h.1

lemma le_proj : x ≤ proj C x := le_sInf fun _ h => h.2

lemma proj_le (hy : y ∈ C) (h : x ≤ y) : proj C x ≤ y := sInf_le ⟨hy, h⟩

lemma proj_mon (hC : completeSub C) (h : x ≤ y) : proj C x ≤ proj C y :=
  proj_le (proj_mem hC) (h.trans le_proj)

lemma proj_ne (hx : x ≠ ⊥) : proj C x ≠ ⊥ := ne_bot_of_le_ne_bot hx le_proj

lemma cut_down (ha : a ≤ p) (he : p ⊓ x = p ⊓ y) : a ⊓ x = a ⊓ y := by
  rw [← inf_eq_left.2 ha, inf_assoc, he, inf_assoc]

lemma read_down (h : a ≤ p) : reads C p x → reads C a x
  | ⟨y, hy, e⟩ => ⟨y, hy, cut_down h e⟩

lemma compl_cut (he : p ⊓ x = p ⊓ y) : p ⊓ xᶜ = p ⊓ yᶜ := by
  simpa [inf_sup_left] using congrArg (p ⊓ ·ᶜ) he

lemma read_compl (hC : completeSub C) : reads C p x → reads C p xᶜ
  | ⟨y, hy, e⟩ => ⟨yᶜ, hC.1 _ hy, compl_cut e⟩

lemma cut_proj : reads C p x → p ⊓ proj C (p ⊓ x) = p ⊓ x
  | ⟨y, hy, e⟩ => by
    rw [e]
    exact le_antisymm (inf_le_inf_left _ (proj_le hy inf_le_right)) (le_inf inf_le_left le_proj)

lemma read_join (hC : completeSub C) (h : ∀ x ∈ s, reads C p x) : reads C p (sSup s) :=
  ⟨⨆ x : s, proj C (p ⊓ x), hC.2.1 _ (range_subset_iff.2 fun _ => proj_mem hC), by
    rw [sSup_eq_iSup', inf_iSup_eq, inf_iSup_eq]
    exact iSup_congr fun x => (cut_proj (h _ x.2)).symm⟩

lemma trace_complete (hC : completeSub C) : completeSub {x | reads C p x} :=
  ⟨fun _ => read_compl hC, fun _ => read_join hC, fun s hs => by
    rw [← compl_compl (sInf s), compl_sInf']
    exact read_compl hC (read_join hC (forall_mem_image.2 fun x hx => read_compl hC (hs hx)))⟩

lemma covered (ha : a ≤ sSup s) (h : ∀ u ∈ s, a ⊓ u ≤ x) : a ≤ x := by
  rw [← inf_eq_left.2 ha, inf_sSup_eq]
  exact iSup₂_le h

theorem read_front (hC : completeSub C) (hp : p ≤ sSup s) (hdec : ∀ u ∈ s, u ≤ x ∨ u ≤ xᶜ)
    (hsep : ∀ u ∈ s, ∀ v ∈ s, u ≤ x → v ≤ xᶜ → ∃ z ∈ C, separates z u v p) : reads C p x := by
  refine ⟨_, proj_mem hC, le_antisymm (le_inf inf_le_left le_proj) (le_inf inf_le_left
    (covered (inf_le_left.trans hp) fun v hv => (hdec v hv).elim inf_le_right.trans fun a => ?_))⟩
  rw [inf_right_comm]
  refine (inf_le_inf_right _ (le_proj.trans (le_compl_comm.1 (proj_le (hC.1 _ (proj_mem hC))
    (covered ((inf_le_left (b := x)).trans hp) fun u hu => ?_))))).trans (by simp)
  rcases hdec u hu with b | b
  · obtain ⟨z, hz, he⟩ := hsep u hu v hv b a
    exact (inf_le_inf_right _ inf_le_left).trans (he.elim
      (fun ⟨a, b⟩ => le_compl_comm.1 ((proj_le (hC.1 _ hz) b).trans (compl_le_compl a)))
      fun ⟨a, b⟩ => a.trans (compl_le_compl (proj_le hz b)))
  · exact (inf_le_inf inf_le_right b).trans (by simp)

def mapsInto (C D : Set B) (p : B) : Prop := ∀ x ∈ C, reads D p x

lemma maps_down (hp : mapsInto C D p) (hr : r ≤ p) : mapsInto C D r :=
  fun x hx => read_down hr (hp x hx)

lemma cone_eq (hC : completeSub C) (x : Cone C (proj C p)) : proj C (p ⊓ x) = x :=
  le_antisymm (proj_le x.2.1 inf_le_right) (le_himp_iff_left.1 (x.2.2.1.trans (proj_le
    (by rw [himp_eq, ← sSup_pair]; exact hC.2.1 _ (pair_subset (proj_mem hC) (hC.1 _ x.2.1)))
    (le_himp_iff.2 le_proj))))

lemma cone_cut_ne (hC : completeSub C) (x : Cone C (proj C p)) : p ⊓ x ≠ ⊥ := fun h =>
  x.2.2.2 (le_compl_self.1 (x.2.2.1.trans
    (proj_le (hC.1 _ x.2.1) (le_compl_iff_disjoint_right.2 (disjoint_iff.2 h)))))

def move (hC : completeSub C) (hD : completeSub D) (x : Cone C (proj C p)) : Cone D (proj D p) :=
  ⟨proj D (p ⊓ x), proj_mem hD, proj_mon hD inf_le_left, proj_ne (cone_cut_ne hC x)⟩

lemma move_cancel (hC : completeSub C) (hD : completeSub D) (h : mapsInto C D p)
    (x : Cone C (proj C p)) : move hD hC (move hC hD x) = x :=
  Subtype.ext ((congrArg (proj C) (cut_proj (h _ x.2.1))).trans (cone_eq hC x))

def coneIso (hC : completeSub C) (hD : completeSub D) (h : mapsInto C D p) (g : mapsInto D C p) :
    Cone C (proj C p) ≃o Cone D (proj D p) :=
  Equiv.toOrderIso ⟨move hC hD, move hD hC, move_cancel hC hD h, move_cancel hD hC g⟩
    (fun _ _ e => proj_mon hD (inf_le_inf_left p e)) fun _ _ e => proj_mon hC (inf_le_inf_left p e)

theorem transport (e : Cone C d ≃o Cone D a) : presentation K D a → presentation K C d
  | ⟨E, hE, hd⟩ => ⟨e ⁻¹' E, fun S hS hs hk hdir =>
      let ⟨u, hu, hu'⟩ := hE _ (image_subset_iff.2 hS) (hs.image e) (mk_image_le.trans_lt hk)
        (directedOn_image.2 (hdir.mono fun _ _ h => e.monotone h))
      ⟨e.symm u, by simpa, fun x hx => e.symm_apply_le.2 (hu' _ (mem_image_of_mem e hx))⟩,
    fun x => let ⟨y, hy, h⟩ := hd (e x); ⟨e.symm y, by simpa, e.symm_apply_le.2 h⟩⟩

lemma lower {D : Set T} (hD : dirClosed K D) (hd : D.Nonempty) (hk : #H < #K) (f : H → T)
    (I : Set H) (h : ∀ i ∈ I, f i ∈ D ∧ ∀ j ∈ I, WellOrderingRel j i → f i ≤ f j) :
    ∃ q ∈ D, ∀ i ∈ I, q ≤ f i := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact hd.imp fun q hq => ⟨hq, by simp⟩
  have : IsChain (· ≥ ·) (f '' I) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ -
    rcases trichotomous_of WellOrderingRel i j with e | rfl | e
    exacts [.inl ((h j hj).2 i hi e), .inl le_rfl, .inr ((h i hi).2 j hj e)]
  exact (hD _ (image_subset_iff.2 fun i hi => (h i hi).1) (hI.image f)
    (mk_image_le.trans_lt ((mk_set_le I).trans_lt hk)) this.directedOn).imp
    fun q ⟨hq, hl⟩ => ⟨hq, fun i hi => hl _ (mem_image_of_mem f hi)⟩

theorem simultaneous {D : Set T} (E : H → T → Prop) (hD : dirClosed K D) (hd : D.Nonempty)
    (hk : #H < #K) (hdense : ∀ i v, v ∈ D → ∃ q ∈ D, q ≤ v ∧ E i q)
    (hdown : ∀ i v q, q ≤ v → E i v → E i q) : ∃ q ∈ D, ∀ i, E i q := by
  have hw : WellFounded (@WellOrderingRel H) := IsWellFounded.wf
  have := hd.to_type
  let good i (g : ∀ j, WellOrderingRel j i → T) v := v ∈ D ∧ (∀ j h, v ≤ g j h) ∧ E i v
  let f := hw.fix (C := fun _ => T) fun i g => Classical.epsilon (good i g)
  have hf (i) : good i (fun j _ => f j) (f i) := by
    induction i using hw.induction with
    | h i ih =>
    obtain ⟨v, hv, hva⟩ := lower hD hd hk f {j | WellOrderingRel j i}
      fun j hj => ⟨(ih j hj).1, fun k _ => (ih j hj).2.1 k⟩
    obtain ⟨q, hq, hle, he⟩ := hdense i v hv
    have hex : ∃ q, good i (fun j _ => f j) q := ⟨q, hq, fun j h => hle.trans (hva j h), he⟩
    rw [show f i = _ from hw.fix_eq _ i]
    exact Classical.epsilon_spec hex
  obtain ⟨q, hq, hl⟩ := lower hD hd hk f univ fun j _ => ⟨(hf j).1, fun k _ => (hf j).2.1 k⟩
  exact ⟨q, hq, fun i => hdown i _ q (hl i trivial) (hf i).2.2⟩

lemma separates_down (h : r ≤ q) : separates x u v q → separates x u v r :=
  have g := fun w => inf_le_inf_right w h
  Or.imp (And.imp (g _).trans (g _).trans) (And.imp (g _).trans (g _).trans)

lemma carry (he : q ⊓ x = q ⊓ y) (h : q ⊓ u ≤ y) : q ⊓ u ≤ x :=
  (le_inf inf_le_left h).trans (he.ge.trans inf_le_right)

lemma separates_change (he : q ⊓ x = q ⊓ y) : separates y u v q → separates x u v q :=
  Or.imp (And.imp (carry he) (carry (compl_cut he))) (And.imp (carry (compl_cut he)) (carry he))

variable {P : Set B} {F : K → B → Set B} {A : Set J → Set B} {b : J → K → B} {X : Set J}
  {i : K} {j : J}

def minimal (C : Set B) (A : Set J → Set B) (X : Set J) (p : B) : Prop :=
  mapsInto C (A X) p ∧ ∀ j ∈ X, ∀ t : B, t ≠ ⊥ → t ≤ p → ¬ mapsInto C (A (X \ {j})) t

lemma minimal_down (hm : minimal C A X p) (hq : q ≤ p) : minimal C A X q :=
  ⟨maps_down hm.1 hq, fun j hj t ht he => hm.2 j hj t ht (he.trans hq)⟩

theorem one_pair (ht : pairTest P F A b) (hp : p ∈ P) (hm : minimal C A X p) (hu : u ∈ F i p)
    (hv : v ∈ F i p) (hj : j ∈ X) (hu' : u ≤ b j i) (hv' : v ≤ (b j i)ᶜ)
    (hq : q ∈ purePart P F i p) : ∃ r ∈ purePart P F i p, r ≤ q ∧ ∃ z ∈ C, separates z u v r := by
  obtain ⟨z, hz, hnz⟩ := not_forall₂.1 (hm.2 j hj _ (hq.2.2 _ hu) (inf_le_left.trans hq.2.1))
  obtain ⟨x, hx, he⟩ := hm.1 z hz
  obtain ⟨r, hr, hrq, hs⟩ := ht i p hp u hu v hv X j hj hu' hv' q hq x hx
    fun ⟨y, hy, e⟩ => hnz ⟨y, hy, (cut_down (inf_le_left.trans hq.2.1) he).trans e⟩
  exact ⟨r, hr, hrq, z, hz, separates_change (cut_down hr.2.1 he) hs⟩

lemma self_pure (hf : fronts P F b) (hp : p ∈ P) : p ∈ purePart P F i p :=
  let ⟨_, he, hc, _⟩ := hf.2 i p hp
  ⟨hp, le_rfl, fun u hu => by rw [inf_eq_right.2 ((le_sSup hu).trans_eq he)]; exact (hc u hu).1⟩

theorem all_bits_at (hf : fronts P F b) (ht : pairTest P F A b) (hC : completeSub C) (hp : p ∈ P)
    (hm : minimal C A X p) : ∃ q ∈ purePart P F i p, ∀ j ∈ X, reads C q (b j i) := by
  obtain ⟨-, hc, hdec, hk, hD⟩ := hf.2 i p hp
  obtain ⟨q, hq, he⟩ := simultaneous (fun (w : {w : J × F i p × F i p //
      w.1 ∈ X ∧ w.2.1.1 ≤ b w.1 i ∧ w.2.2.1 ≤ (b w.1 i)ᶜ}) r => ∃ z ∈ C, separates z w.1.2.1 w.1.2.2 r)
    hD ⟨p, self_pure hf hp⟩ ((mk_subtype_le _).trans_lt hk)
    (fun w _ => one_pair ht hp hm w.1.2.1.2 w.1.2.2.2 w.2.1 w.2.2.1 w.2.2.2)
    fun w _ _ h ⟨z, hz, hs⟩ => ⟨z, hz, separates_down h hs⟩
  exact ⟨q, hq, fun j hj => read_front hC (hq.2.1.trans_eq hc.symm) (fun u hu => (hdec u hu).2 j)
    fun u hu v hv hu' hv' => he ⟨(j, ⟨u, hu⟩, ⟨v, hv⟩), hj, hu', hv'⟩⟩

theorem match_cones [Finite J] (hK : ℵ₀ ≤ #K) (hA : coordinates A b) (hf : fronts P F b)
    (hfu : fusion P F) (ht : pairTest P F A b) (hC : completeSub C) (hc : c ≠ ⊥) :
    ∃ X q, q ≠ ⊥ ∧ q ≤ c ∧ mapsInto C (A X) q ∧ mapsInto (A X) C q := by
  obtain ⟨X, ⟨p, hp, hpc, hm1⟩, hmin⟩ := wellFounded_lt.has_min
    {X : Set J | ∃ p, p ≠ ⊥ ∧ p ≤ c ∧ mapsInto C (A X) p} ⟨univ, c, hc, le_rfl,
      fun x _ => ⟨x, hA.1 ▸ trivial, rfl⟩⟩
  have hm : minimal C A X p := ⟨hm1, fun j hj t ht htp h =>
    hmin _ ⟨t, ht, htp.trans hpc, h⟩ (sdiff_singleton_ssubset.2 hj)⟩
  obtain ⟨s, hs, hsp⟩ := hf.1 p hp
  have : ∀ i r, ∃ t, r ∈ P → t ∈ purePart P F i r ∧ (r ≤ s → ∀ j ∈ X, reads C t (b j i)) :=
    fun i r => by
      by_cases h : r ∈ P ∧ r ≤ s
      · exact (all_bits_at hf ht hC h.1 (minimal_down hm (h.2.trans hsp))).imp
          fun t ⟨h1, h2⟩ _ => ⟨h1, fun _ => h2⟩
      · exact ⟨r, fun h' => ⟨self_pure hf h', (absurd ⟨h', ·⟩ h)⟩⟩
  choose f h using this
  obtain ⟨q, hq, hqs, hstage⟩ := hfu s hs f fun i r hr => (h i r hr).1
  obtain ⟨i₀⟩ := mk_ne_zero_iff.1 (aleph0_pos.trans_le hK).ne'
  exact ⟨X, q, (hf.2 i₀ q hq).1, (hqs.trans hsp).trans hpc, maps_down hm1 (hqs.trans hsp),
    fun x hx => (hA.2 X).2.2.1 _ (trace_complete hC) (fun j hj i =>
      let ⟨r, hr, hrs, hqr⟩ := hstage i; read_down hqr ((h i r hr).2 hrs j hj)) hx⟩

end OMA.S_mo_377827

open OMA.S_mo_377827 in
theorem OMA.solution : type_of% @OMA.S_mo_377827.main := by
  intro K J B _ _ P F A b hK hA hf hfu ht C hC c hc hc0
  obtain ⟨X, q, hq, hqc, h, g⟩ := match_cones hK hA hf hfu ht hC hc0
  have hX := (hA.2 X).1
  let e := coneIso hC hX h g
  exact ⟨_, proj_mem hC, proj_ne hq, proj_le hc hqc,
    transport e ((hA.2 X).2.2.2 _ (proj_mem hX) (proj_ne hq)), X, _, proj_mem hX, proj_ne hq, ⟨e⟩⟩
