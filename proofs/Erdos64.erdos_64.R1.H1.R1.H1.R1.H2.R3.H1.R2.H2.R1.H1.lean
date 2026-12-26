import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H2.R1.H1
-- The 49-point bound is due to @animeinc in desk note 937797.
-- The octagon and neighbor lemmas are from https://github.com/lefttosolve2/open-math-agents/pull/181839

/-!
Sharpen the 49-point bound of the parent by counting ordered paths
of four steps. There are 384 per root, since each of the three turns
has four choices outside its preceding triangle.

The no-octagon condition puts all paths with the same endpoints in a
single first or last triangle. In the latter case, pair the possible
middle vertices along the triangles at each last neighbor. Each pair
with both members present forces the terminal triangle for this ordered
pair of endpoints. If two neighbors make such a demand, they must be
adjacent and at least one of them cannot have all six middle vertices.
This bounds the number of double demands by the number of spare exits.

Counting the forced directions over all roots gives at most six paths
per ordered pair on average. A path cannot return to its
root in four steps because squares are excluded. Saving the diagonal
term forces the order to be at least 65.
-/

open Finset SimpleGraph
open OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1
open scoped Classical

namespace FourStepCount

variable {V : Type} {G : SimpleGraph V}

def Apart (G : SimpleGraph V) (a b : V) : Prop := b ≠ a ∧ ¬ G.Adj a b

theorem Apart.symm {a b : V} (h : Apart G a b) : Apart G b a :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

def Leg (G : SimpleGraph V) (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ Apart G a c

theorem Leg.rev {a b c : V} (h : Leg G a b c) : Leg G c b a :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

def Path4 (G : SimpleGraph V) (x a b c y : V) : Prop :=
  Leg G x a b ∧ Leg G a b c ∧ Leg G b c y

theorem Path4.rev {x a b c y : V} (h : Path4 G x a b c y) : Path4 G y c b a x :=
  ⟨h.2.2.rev, h.2.1.rev, h.1.rev⟩

def Three (G : SimpleGraph V) (x c b : V) : Prop :=
  ∃ a, Leg G x a b ∧ Leg G a b c

theorem Three.last {x c b : V} (h : Three G x c b) : G.Adj c b := by
  obtain ⟨a, _, ha⟩ := h
  exact ha.2.1.symm

theorem Three.away {x c b : V} (h : Three G x c b) : Apart G x b := by
  obtain ⟨a, ha, _⟩ := h
  exact ha.2.2

/-- Two possible middle vertices paired in a triangle at c. -/
def Paired (G : SimpleGraph V) (x c b : V) : Prop :=
  Three G x c b ∧ ∃ d, Three G x c d ∧ G.Adj b d

theorem Paired.mate {x c b : V} (h : Paired G x c b) :
    ∃ d, Paired G x c d ∧ G.Adj b d := by
  obtain ⟨hb, d, hd, e⟩ := h
  exact ⟨d, ⟨hd, b, hb, e.symm⟩, e⟩

def Exit (G : SimpleGraph V) (x y c b : V) : Prop := Three G x c b ∧ Leg G b c y

def Double (G : SimpleGraph V) (x y c b : V) : Prop := Paired G x c b ∧ Leg G b c y

/-- c forces the orientation x to y. -/
def Sends (G : SimpleGraph V) (x c y : V) : Prop := ∃ b, Double G x y c b

def Oriented (G : SimpleGraph V) (x y : V) : Prop := ∃ c, Sends G x c y

theorem Sends.last {x c y : V} (h : Sends G x c y) : G.Adj c y := by
  obtain ⟨b, _, hb⟩ := h
  exact hb.2.1

def Close (G : SimpleGraph V) (a b : V) : Prop := a=b ∨ G.Adj a b

theorem Close.symm {a b : V} (h : Close G a b) : Close G b a := h.imp Eq.symm Adj.symm

variable [Fintype V] [DecidableRel G.Adj]

structure Rules (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  reg : ∀ v, G.degree v = 6
  sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b
  tri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  oct : ∀ p : Fin 8 ↪ V, (∀ i, G.Adj (p i) (p (i+1))) → ∃ i, G.Adj (p i) (p (i+1+1))

variable (h : Rules G) {x a b c d y u v w : V}
include h

theorem sameClass (ra : G.Adj x a) (rb : G.Adj x b) (rc : G.Adj x c)
    (ab : Close G a b) (bc : Close G b c) : Close G a c :=
  neighbor_class_trans G h.sq ra rb rc ab bc

theorem awayClass (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : Close G b c) (p : Apart G b d) : Apart G c d := by
  have n : ¬ Close G c d := fun e => (sameClass h ab ac ad bc e).elim
    (fun e' => p.1 e'.symm) p.2
  exact ⟨fun e => n (.inl e.symm), fun e => n (.inr e)⟩

theorem edgeStar (p : Path4 G x a b c y) (q : Path4 G x u v w y) :
    Close G a u ∨ Close G c w := by
  obtain ⟨⟨xa, ab, bx, xb⟩, ⟨_, bc, ca, ac⟩, _, cy, yb, by'⟩ := p
  obtain ⟨⟨xu, uv, vx, xv⟩, ⟨_, vw, wu, uw⟩, _, wy, yv, vy⟩ := q
  exact octagon_star G h.sq h.oct xa ab bc cy xu uv vw wy
    (simple_four G h.sq xa ab bc cy bx ca yb xb by')
    (simple_four G h.sq xu uv vw wy vx wu yv xv vy) xb ac by' xv uw vy

/-- The first neighbors giving the paired middle vertices are in different triangles. -/
theorem splitPair (p : Path4 G x a b c y) (q : Path4 G x u d c y)
    (bd : G.Adj b d) : ¬ Close G a u := by
  have ab := p.1.2.1
  have ud := q.1.2.1
  have ad : a ≠ d := fun e => q.1.2.2.2 (e ▸ p.1.1)
  rintro (rfl | au)
  · exact p.2.1.2.2.1 (h.sq b d c a bd.ne p.2.1.2.1 q.2.1.2.1 ab.symm ud.symm)
  · have bu : b ≠ u := fun e => p.1.2.2.2 (e.symm ▸ q.1.1)
    exact bu (h.sq a d b u ad ab bd.symm au ud.symm)

/-- Every permitted exit after one member of a pair also works for the other. -/
theorem twoPaths (m : Sends G x c y) :
    ∃ a b u d, Path4 G x a b c y ∧ Path4 G x u d c y ∧ ¬ Close G a u := by
  obtain ⟨b, ⟨⟨a, l, k⟩, d, ⟨u, l', k'⟩, bd⟩, f⟩ := m
  have p : Path4 G x a b c y := ⟨l,k,f⟩
  have q : Path4 G x u d c y :=
    ⟨l',k',k'.2.1,f.2.1,awayClass h k.2.1.symm k'.2.1.symm f.2.1 (.inr bd) f.2.2⟩
  exact ⟨a,b,u,d,p,q,splitPair h p q bd⟩

theorem force (m : Sends G x c y) (q : Path4 G x u v w y) : Close G c w := by
  obtain ⟨a,b,i,d,p,r,apart⟩ := twoPaths h m
  rcases edgeStar h p q with l|e
  · rcases edgeStar h r q with k|e
    · exact (apart (sameClass h p.1.1 q.1.1 r.1.1 l k.symm)).elim
    · exact e
  · exact e

theorem noReverse (m : Oriented G x y) : ¬ Oriented G y x := by
  obtain ⟨c,m⟩ := m
  rintro ⟨w,r⟩
  obtain ⟨a,b,u,d,p,q,apart⟩ := twoPaths h r
  exact apart (sameClass h p.1.1 m.last.symm q.1.1
    (force h m p.rev).symm (force h m q.rev))

theorem cohere (m : Sends G x c y) (r : Sends G x w y) : Close G c w := by
  obtain ⟨a,b,_,_,p,_⟩ := twoPaths h r
  exact force h m p

theorem switchExit (m : Sends G x c y) (cw : G.Adj c w) (yw : G.Adj y w) : Sends G x c w := by
  obtain ⟨b, hb, l⟩ := m
  exact ⟨b,hb,l.1,cw,(awayClass h l.2.1 cw l.1.symm (.inr yw) l.2.2.symm).symm⟩

end FourStepCount

namespace FourStepCount

theorem byWitness {α β : Type} {S : Finset α} {T : Finset β} (r : α → β → Prop)
    (give : ∀ s ∈ S, ∃ t ∈ T, r s t)
    (uniq : ∀ s ∈ S, ∀ u ∈ S, ∀ t ∈ T, r s t → r u t → s=u) :
    S.card ≤ T.card := by
  have f : ∀ s : S, ∃ t : T, r s.val t.val := by
    intro s
    obtain ⟨t, ht, e⟩ := give s.val s.property
    exact ⟨⟨t, ht⟩, e⟩
  choose g hg using f
  apply card_le_card_of_injective (f:=g)
  intro s u su
  exact Subtype.ext (uniq _ s.property _ u.property _ (g s).property (hg s) (su.symm ▸ hg u))

variable {V : Type} [Fintype V]

noncomputable def bag (p : V → Prop) : Finset V := univ.filter p

@[simp] theorem memBag {x : V} {p : V → Prop} : x ∈ bag p ↔ p x := by
  simp [bag]

theorem reverseCount (p : V → V → Prop) :
    ∑ x, (bag (p x)).card = ∑ y, (bag fun x => p x y).card := by
  simp only [bag, card_filter]
  exact sum_comm

theorem fromIndicator (p : V → Prop) : ∑ x, (if p x then 1 else 0 : ℕ) = (bag p).card := by
  simp [bag]

variable {G : SimpleGraph V} [DecidableRel G.Adj] (h : Rules G)
  {x y a b c u v : V}

include h

theorem neighbors (w : V) : (G.neighborFinset w).card = 6 := by
  rw [card_neighborFinset_eq_degree, h.reg]

theorem fourAfter (ba : G.Adj b a) : (bag fun y => Leg G b a y).card = 4 := by
  have eq : bag (fun y => Leg G b a y) =
      (G.neighborFinset a).filter (fun y => y ≠ b ∧ ¬ G.Adj b y) := by
    ext y
    simp only [memBag, Leg, Apart, mem_filter, mem_neighborFinset, ba, true_and]
  rw [eq]
  exact (three_local_counts G h.reg h.sq h.tri b a ba).2

theorem twoClose (ba : G.Adj b a) :
    (bag fun y => G.Adj b y ∧ Close G a y).card = 2 := by
  have eq : bag (fun y => G.Adj b y ∧ Close G a y) =
      (G.neighborFinset b).filter (fun y => y=a ∨ G.Adj a y) := by
    ext y
    simp only [memBag,Close,mem_filter, mem_neighborFinset, eq_comm]
  rw [eq]
  exact (three_local_counts G h.reg h.sq h.tri b a ba).1

/-- A vertex with a paired predecessor in all six directions cannot
be adjacent to another such vertex. -/
theorem notFull (ab : G.Adj a b)
    (ha : (bag (Paired G x a)).card = 6) (hb : (bag (Paired G x b)).card = 6) : False := by
  have sat {c : V} (hc : (bag (Paired G x c)).card = 6) :
      ∀ d, G.Adj c d → Three G x c d := by
    have sub : bag (Paired G x c) ⊆ G.neighborFinset c := fun d hd =>
      (G.mem_neighborFinset _ _).mpr (memBag.mp hd).1.last
    have eq := eq_of_subset_of_card_le sub (by rw [neighbors h, hc])
    intro d cd
    have hd : d ∈ bag (Paired G x c) := eq.symm ▸ (G.mem_neighborFinset c d).mpr cd
    exact (memBag.mp hd).1
  obtain ⟨u,l,_⟩ := sat ha b ab
  exact (sat hb u l.2.1.symm).away.2 l.1

/-- For each non-full sender, two extra exits are available to pay
for coincidences among forced endpoints. -/
def Light (G : SimpleGraph V) (x a : V) : Prop :=
  (bag (Paired G x a)).Nonempty ∧ (bag (Paired G x a)).card < 6

theorem paid (x a : V) :
    (bag (Paired G x a)).card + (if Light G x a then 2 else 0) ≤
      (bag (Sends G x a)).card := by
  let D := bag (Paired G x a)
  let T := bag (Sends G x a)
  have sub : D ⊆ G.neighborFinset a := fun b hb =>
    (G.mem_neighborFinset _ _).mpr (memBag.mp hb).1.last
  have small : D.card ≤ 6 := (card_le_card sub).trans (neighbors h a).le
  rcases D.eq_empty_or_nonempty with empty|some
  · have e : ¬ Light G x a := fun l => l.1.ne_empty empty
    change D.card + _ ≤ T.card
    simp [e, empty]
  by_cases tiny : D.card ≤ 2
  · obtain ⟨b,hb⟩ := some
    have ba := (memBag.mp hb).1.last.symm
    have sub' : bag (fun y => Leg G b a y) ⊆ T :=
      fun y hy => memBag.mpr ⟨b,memBag.mp hb,memBag.mp hy⟩
    have four := card_le_card sub'
    rw [fourAfter h ba] at four
    change D.card + _ ≤ T.card
    split <;> omega
  have cover : G.neighborFinset a ⊆ T := by
    intro y hy
    by_contra miss
    have ay := (G.mem_neighborFinset _ _).mp hy
    have sub' : D ⊆ bag (fun b => G.Adj a b ∧ Close G y b) := by
      intro b hb
      have ab := (memBag.mp hb).1.last
      refine memBag.mpr ⟨ab, ?_⟩
      by_contra bad
      exact miss (memBag.mpr ⟨b,memBag.mp hb,ab.symm,ay,
        fun e => bad (.inl e),fun e => bad (.inr e.symm)⟩)
    exact tiny ((card_le_card sub').trans (twoClose h ay).le)
  have six := card_le_card cover
  rw [neighbors h] at six
  change D.card + (if Light G x a then 2 else 0) ≤ T.card
  split
  · next hl =>
      have lt : D.card < (G.neighborFinset a).card := by rw [neighbors h]; exact hl.2
      obtain ⟨u,hu,notin⟩ := exists_of_ssubset (show D ⊂ G.neighborFinset a from
        ⟨sub, fun rev => lt.not_ge (card_le_card rev)⟩)
      have au := (G.mem_neighborFinset _ _).mp hu
      obtain ⟨v,av,uv⟩ := h.tri a u au
      have nmem : v ∉ D := by
        intro hv
        obtain ⟨w,hw,vw⟩ := (memBag.mp hv).mate
        have e := h.sq a v u w av.ne au uv.symm hw.1.last vw
        exact notin (memBag.mpr (e.symm ▸ hw))
      have sub'' : insert v (insert u D) ⊆ G.neighborFinset a :=
        insert_subset ((G.mem_neighborFinset _ _).mpr av) (insert_subset hu sub)
      have bound := card_le_card sub''
      have no : v ∉ insert u D := fun e => (mem_insert.mp e).elim uv.ne.symm nmem
      rw [card_insert_of_notMem no,card_insert_of_notMem notin,neighbors h] at bound
      omega
  · omega

end FourStepCount

namespace FourStepCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : Rules G) {x y a b : V}

noncomputable def sources (G : SimpleGraph V) (x y : V) :=
  bag (fun a => Sends G x a y)

def Multiple (G : SimpleGraph V) (x y : V) := 1 < (sources G x y).card

include h

theorem twoSources (x y : V) : (sources G x y).card ≤ 2 := by
  rcases (sources G x y).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨a, ha⟩ := ne
  have l := memBag.mp ha
  have sub : sources G x y ⊆ bag (fun b => G.Adj y b ∧ Close G a b) :=
    fun b hb => memBag.mpr ⟨(memBag.mp hb).last.symm,cohere h l ((memBag (p:=fun i => Sends G x i y)).mp hb)⟩
  exact (card_le_card sub).trans (twoClose h l.last.symm).le

theorem lightOr (m : Sends G x a y) (n : Sends G x b y) (ne : a ≠ b) :
    Light G x a ∨ Light G x b := by
  have six {c : V} (p : Sends G x c y) (q : ¬ Light G x c) :
      (bag (Paired G x c)).card = 6 := by
    obtain ⟨d, hd, _⟩ := p
    have sub : bag (Paired G x c) ⊆ G.neighborFinset c :=
      fun u hu => (G.mem_neighborFinset _ _).mpr (memBag.mp hu).1.last
    exact le_antisymm ((card_le_card sub).trans (neighbors h c).le)
      (le_of_not_gt (fun lt => q ⟨⟨d,memBag.mpr hd⟩,lt⟩))
  by_contra! bad
  exact notFull h ((cohere h m n).resolve_left ne) (six m bad.1) (six n bad.2)

/-- A double reception at y determines an adjacent pair of senders.
At least one is light, and the other also sends to that one. The pair
determines y by the absence of squares. -/
theorem collision (x : V) : (bag (Multiple G x)).card ≤ 2 * (bag (Light G x)).card := by
  let T := (bag (Light G x)).sigma (sources G x)
  have small : T.card ≤ 2 * (bag (Light G x)).card := by
    unfold T
    rw [card_sigma]
    calc
      _ ≤ ∑ _a ∈ bag (Light G x), 2 := sum_le_sum fun a _ => twoSources h x a
      _ = _ := by simp [Nat.mul_comm]
  apply le_trans _ small
  apply byWitness fun y (p : Σ _ : V, V) => p.1 ≠ p.2 ∧ G.Adj p.1 y ∧ G.Adj p.2 y
  · intro y hy
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp ((memBag (p:=Multiple G x)).mp hy)
    have m := memBag.mp ha
    have n := memBag.mp hb
    have ab := (cohere h m n).resolve_left ne
    rcases lightOr h m n ne with l|l
    · exact ⟨⟨a,b⟩,mem_sigma.mpr ⟨memBag.mpr l,
        memBag.mpr (switchExit h n ab.symm m.last.symm)⟩,ne,m.last,n.last⟩
    · exact ⟨⟨b,a⟩,mem_sigma.mpr ⟨memBag.mpr l,
        memBag.mpr (switchExit h m ab n.last.symm)⟩,ne.symm,n.last,m.last⟩
  · intro y _ z _ t _ p q
    exact h.sq _ _ _ _ p.1 p.2.1 p.2.2 q.2.1 q.2.2

theorem charge (x : V) :
    ∑ a, (bag (Paired G x a)).card ≤ (bag (Oriented G x)).card := by
  have lo := sum_le_sum (s:=univ) (fun a _ => paid h x a)
  rw [sum_add_distrib, reverseCount (Sends G x)] at lo
  have twice : ∑ a, (if Light G x a then 2 else 0 : ℕ) =
      2 * (bag (Light G x)).card := by
    rw [← fromIndicator, mul_sum]
    exact sum_congr rfl fun a _ => by split <;> simp
  rw [twice] at lo
  have hi : ∑ y, (sources G x y).card ≤ (bag (Oriented G x)).card +
      (bag (Multiple G x)).card := by
    rw [← fromIndicator, ← fromIndicator, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have bound := twoSources h x y
    by_cases o : Oriented G x y
    · rw [if_pos o]
      by_cases mo : Multiple G x y
      · rw [if_pos mo]; omega
      · rw [if_neg mo]; unfold Multiple at mo; omega
    · have e : sources G x y = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun a ha => o ⟨a,(memBag (p:=fun i => Sends G x i y)).mp ha⟩)
      rw [e,card_empty]
      exact Nat.zero_le _
  exact Nat.le_of_add_le_add_right
    (lo.trans (hi.trans (Nat.add_le_add_left (collision h x) _)))

theorem allCharges :
    2 * (∑ x : V, ∑ a, (bag (Paired G x a)).card) ≤ Fintype.card V * Fintype.card V := by
  have bound : (∑ x : V, (bag (Oriented G x)).card) +
      (∑ y : V, (bag fun x => Oriented G x y).card) ≤ Fintype.card V * Fintype.card V := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ : V, Fintype.card V := by
        apply sum_le_sum
        intro x _
        have dis : Disjoint (bag (Oriented G x)) (bag (fun y => Oriented G y x)) :=
          Finset.disjoint_left.mpr fun _ a b => noReverse h (memBag.mp a)
            ((memBag (p:=fun i => Oriented G i x)).mp b)
        rw [← card_union_of_disjoint dis]
        exact card_le_univ _
      _ = _ := by simp
  rw [← reverseCount (Oriented G), ← two_mul] at bound
  exact le_trans (Nat.mul_le_mul_left 2 (sum_le_sum fun x _ => charge h x)) bound

end FourStepCount

namespace FourStepCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : Rules G) {x y a b c d e : V}

/-- Only the middle vertex is needed to distinguish paths with fixed endpoints. -/
noncomputable def middles (G : SimpleGraph V) (x y : V) :=
  bag fun b => ∃ a c, Path4 G x a b c y

noncomputable def finals (G : SimpleGraph V) (x y : V) :=
  bag fun c => ∃ a b, Path4 G x a b c y

noncomputable def weight (G : SimpleGraph V) (x y : V) :=
  ∑ c, (bag (Double G x y c)).card

omit [Fintype V] [DecidableRel G.Adj] in
theorem Exit.record (p : Exit G x y c b) : ∃ a, Path4 G x a b c y := by
  obtain ⟨⟨a,l,k⟩,f⟩ := p
  exact ⟨a,l,k,f⟩

omit [DecidableRel G.Adj] in
theorem flipMiddles (G : SimpleGraph V) (x y : V) : middles G x y = middles G y x := by
  ext b
  simp only [middles,memBag]
  constructor
  · rintro ⟨a,c,p⟩
    exact ⟨c,a,p.rev⟩
  · rintro ⟨a,c,p⟩
    exact ⟨c,a,p.rev⟩

include h

theorem allWalks (x : V) : 384 ≤ ∑ y, (middles G x y).card := by
  let W := (G.neighborFinset x).sigma fun a =>
    (bag (Leg G x a)).sigma fun b =>
      (bag (Leg G a b)).sigma fun c => bag (Leg G b c)
  let U := (univ : Finset V).sigma (middles G x)
  have total : W.card = 384 := by
    unfold W
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ G.neighborFinset x, 64 := by
        apply sum_congr rfl
        intro a ha
        rw [card_sigma]
        calc
          _ = ∑ _ ∈ bag (Leg G x a), 16 := by
            apply sum_congr rfl
            intro b hb
            rw [card_sigma]
            calc
              _ = ∑ _ ∈ bag (Leg G a b), 4 := by
                apply sum_congr rfl
                intro c hc
                exact fourAfter h (memBag.mp hc).2.1
              _ = 16 := by simp [fourAfter h (memBag.mp hb).2.1]
          _ = 64 := by simp [fourAfter h ((G.mem_neighborFinset _ _).mp ha)]
      _ = 384 := by simp [neighbors h x]
  have data {a b c y : V} (q : (⟨a,b,c,y⟩ : Σ _ : V, Σ _ : V, Σ _ : V, V) ∈ W) :
      Path4 G x a b c y := by
    obtain ⟨_, e⟩ := mem_sigma.mp q
    obtain ⟨l, i⟩ := mem_sigma.mp e
    obtain ⟨k, f⟩ := mem_sigma.mp i
    exact ⟨memBag.mp l,memBag.mp k,memBag.mp f⟩
  rw [← total, ← card_sigma]
  change W.card ≤ U.card
  apply card_le_card_of_injOn (fun q => (⟨q.2.2.2,q.2.1⟩ : Σ _ : V, V))
  · rintro ⟨a,b,c,y⟩ p
    exact mem_sigma.mpr ⟨mem_univ _,memBag.mpr ⟨a,c,data p⟩⟩
  · rintro ⟨a,b,c,y⟩ hp ⟨i,j,k,z⟩ hq e
    have yz : y=z := congrArg Sigma.fst e
    have bj : b=j := congrArg (fun t : Σ _ : V, V => t.2) e
    subst z
    subst j
    have p := data hp
    have q := data hq
    have ai := h.sq b x a i p.1.2.2.1 p.1.2.1.symm p.1.1 q.1.2.1.symm q.1.1
    have ck := h.sq y b c k p.2.2.2.2.1 p.2.2.2.1.symm p.2.2.1 q.2.2.2.1.symm q.2.2.1
    subst i
    subst k
    rfl

end FourStepCount

namespace FourStepCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : Rules G) {x y a b c d e : V}

def Wide (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ a b c u v w, Path4 G x a b c y ∧ Path4 G x u v w y ∧ ¬ Close G c w

include h

theorem narrow (m : ¬ Wide G x y) : (finals G x y).card ≤ 2 := by
  rcases (finals G x y).eq_empty_or_nonempty with empty|some
  · simp [empty]
  obtain ⟨c,hc⟩ := some
  obtain ⟨a,b,p⟩ := memBag.mp hc
  have sub : finals G x y ⊆ bag (fun w => G.Adj y w ∧ Close G c w) := by
    intro w hw
    obtain ⟨u,v,q⟩ := memBag.mp hw
    exact memBag.mpr ⟨q.2.2.2.1.symm, of_not_not (fun r => m ⟨a,b,c,u,v,w,p,q,r⟩)⟩
  exact (card_le_card sub).trans (twoClose h p.2.2.2.1.symm).le

/-- With no clean octagon, either the first or the last neighbors
of all the paths lie in one triangle. -/
theorem narrowSide (x y : V) : (finals G x y).card ≤ 2 ∨ (finals G y x).card ≤ 2 := by
  by_cases m : Wide G x y
  · right
    apply narrow h
    obtain ⟨a,b,c,u,v,w,p,q,apart⟩ := m
    have same : Close G a u := (edgeStar h p q).resolve_right apart
    have all {i j k : V} (s : Path4 G x i j k y) : Close G a i := by
      rcases edgeStar h p s with e|e
      · exact e
      rcases edgeStar h q s with l|l
      · exact sameClass h p.1.1 q.1.1 s.1.1 same l
      · exact (apart (sameClass h p.2.2.2.1.symm s.2.2.2.1.symm q.2.2.2.1.symm e l.symm)).elim
    rintro ⟨i,j,k,r,s,t,p',q',bad⟩
    exact bad (sameClass h p'.rev.1.1 p.1.1 q'.rev.1.1 (all p'.rev).symm (all q'.rev))
  · exact .inl (narrow h m)

/-- The four possible middle vertices behind a fixed last neighbor
are partitioned into two pairs. Send every unpaired choice to its
missing partner, which costs no extra incidence. -/
theorem perFinal (x y c : V) (cy : G.Adj c y) :
    2 * (bag (Exit G x y c)).card ≤ 4 + (bag (Double G x y c)).card := by
  let S := bag (Exit G x y c)
  let D := bag (Double G x y c)
  let U := bag (Leg G y c)
  have sub : S ⊆ U := fun b hb => memBag.mpr (memBag.mp hb).2.rev
  have sub' : D ⊆ S := fun b hb => memBag.mpr ⟨(memBag.mp hb).1.1,(memBag.mp hb).2⟩
  have miss : (S \ D).card ≤ (U \ S).card := by
    apply byWitness (G.Adj)
    · intro b hb
      obtain ⟨bs,bd⟩ := mem_sdiff.mp hb
      have p := memBag.mp bs
      obtain ⟨u,cu,bu⟩ := h.tri c b p.1.last
      have l : Leg G y c u := ⟨cy.symm,cu,
        (awayClass h p.1.last cu cy (.inr bu) p.2.2.2).symm⟩
      have no : u ∉ S := fun us => bd (memBag.mpr ⟨⟨p.1,u,(memBag.mp us).1,bu⟩,p.2⟩)
      exact ⟨u,mem_sdiff.mpr ⟨memBag.mpr l,no⟩,bu⟩
    · intro b hb d hd u hu bu du
      have cu := (memBag.mp (mem_sdiff.mp hu).1).2.1
      exact h.sq c u b d cu.ne (memBag.mp (mem_sdiff.mp hb).1).1.last bu.symm
        (memBag.mp (mem_sdiff.mp hd).1).1.last du.symm
  have l := card_sdiff_add_card_eq_card sub
  have r := card_sdiff_add_card_eq_card sub'
  have four : U.card = 4 := fourAfter h cy.symm
  change 2 * S.card ≤ 4 + D.card
  omega

theorem oneSide (x y : V) (small : (finals G x y).card ≤ 2) :
    2 * (middles G x y).card ≤ 8 + weight G x y := by
  have sub : middles G x y ⊆ (finals G x y).biUnion (bag ∘ Exit G x y) := by
    intro b hb
    obtain ⟨a,c,p⟩ := memBag.mp hb
    exact mem_biUnion.mpr ⟨c,memBag.mpr ⟨a,b,p⟩,memBag.mpr ⟨⟨a,p.1,p.2.1⟩,p.2.2⟩⟩
  have sumle : (middles G x y).card ≤ ∑ c ∈ finals G x y, (bag (Exit G x y c)).card :=
    (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ 2 * ∑ c ∈ finals G x y, (bag (Exit G x y c)).card := Nat.mul_le_mul_left _ sumle
    _ ≤ ∑ c ∈ finals G x y, (4 + (bag (Double G x y c)).card) := by
      rw [mul_sum]
      apply sum_le_sum
      intro c hc
      obtain ⟨_,_,p⟩ := memBag.mp hc
      exact perFinal h x y c p.2.2.2.1
    _ ≤ 8 + weight G x y := by
      rw [sum_add_distrib]
      apply Nat.add_le_add
      · simp only [sum_const,smul_eq_mul]
        omega
      · exact sum_le_sum_of_subset (subset_univ _)

theorem bothSides (x y : V) :
    2 * (middles G x y).card ≤ 8 + weight G x y + weight G y x := by
  rcases narrowSide h x y with e|e
  · exact (oneSide h x y e).trans (Nat.le_add_right _ _)
  · rw [flipMiddles]
    have z := oneSide h y x e
    omega

end FourStepCount

namespace FourStepCount

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (h : Rules G)

include h

theorem fourWeights (x c : V) :
    ∑ y, (bag (Double G x y c)).card = 4 * (bag (Paired G x c)).card := by
  rw [reverseCount (fun y b => Double G x y c b)]
  calc
    _ = ∑ b : V, (if Paired G x c b then 4 else 0 : ℕ) := by
      apply sum_congr rfl
      intro b _
      by_cases p : Paired G x c b
      · simpa only [Double,p,true_and,if_true] using fourAfter h p.1.last.symm
      · simp [Double,p,bag]
    _ = _ := by rw [← fromIndicator, mul_sum]; exact sum_congr rfl fun _ _ => by split <;> simp

theorem weightSum (x : V) : ∑ y, weight G x y = 4 * ∑ c, (bag (Paired G x c)).card := by
  unfold weight
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun c _ => fourWeights h x c

theorem noDiagonal (x : V) : middles G x x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a,c,p⟩ := memBag.mp hb
  exact p.2.1.2.2.1 (h.sq b x c a p.1.2.2.1 p.2.2.1 p.2.2.2.1.symm p.1.2.1.symm p.1.1)

theorem sharpenedCount : Fintype.card V * 776 ≤ 12 * (Fintype.card V * Fintype.card V) := by
  let n := Fintype.card V
  let B := ∑ x : V, ∑ a, (bag (Paired G x a)).card
  have w : ∑ x : V, ∑ y, weight G x y = 4*B := by
    unfold B
    rw [mul_sum]
    exact sum_congr rfl fun x _ => weightSum h x
  have ch : 2*B ≤ n*n := allCharges h
  have rev : ∑ x : V, ∑ y, weight G y x = 4*B := by rw [sum_comm]; exact w
  calc
    _ = ∑ _x : V, (2 * 384 + 8) := by simp
    _ ≤ ∑ x : V, ((2 * ∑ y, (middles G x y).card) + 8) :=
      sum_le_sum fun x _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (allWalks h x)) 8
    _ ≤ ∑ x : V, ∑ y : V, (8 + weight G x y + weight G y x) := by
      apply sum_le_sum
      intro x _
      have diag : (8 : ℕ) = ∑ y : V, if x=y then (8 : ℕ) else 0 := by simp
      rw [mul_sum]
      conv_lhs => rhs; rw [diag]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro y _
      by_cases xy : x=y
      · subst y
        simp [noDiagonal h]
        omega
      · rw [if_neg xy,add_zero]
        exact bothSides h x y
    _ = n*(n*8) + 4*B + 4*B := by
      simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,w,rev,n]
    _ ≤ 12 * (Fintype.card V * Fintype.card V) := by
      rw [← mul_assoc]
      change (n*n)*8 + 4*B + 4*B ≤ 12*(n*n)
      omega

theorem orderAtLeast65 [Nonempty V] : 65 ≤ Fintype.card V := by
  have pos := Fintype.card_pos (α := V)
  have mx := sharpenedCount h
  by_contra! small
  have b := Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V ≤ 64 by omega)
  omega

end FourStepCount

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1.H1 := by
  intro V _ _ G _ _ lo hi reg sq tri oct
  have h : FourStepCount.Rules G := ⟨reg,sq,tri,oct⟩
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have order := FourStepCount.orderAtLeast65 h
  omega
