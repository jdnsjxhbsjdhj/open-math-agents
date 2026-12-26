import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
A direct proof of the semicomplete case with a nonoptimal constant.

Take vertices h and l of maximum outdegree and indegree, respectively.
Even after deleting a subgraph of small maximum degree, h reaches
every vertex and all vertices reach l. Indeed, any exceptional set
would have low internal outdegrees (or indegrees in the dual argument)
and so be small by semicompleteness, contradicting the cut hypothesis.

Reserve one of two arc-disjoint paths from l to h. In the rest of the
graph grow a sparse out-tree from h and a sparse in-tree to l. The
other path closes these trees to a strong subgraph. Its complement
still has the reserved path, and the same counting argument applies.
-/
open Finset Relation
open scoped Classical
noncomputable section
namespace TwoColours
variable {V : Type} [Fintype V]

abbrev Digraph (V : Type) := V → V → Prop
abbrev Walk (D : Digraph V) := ReflTransGen D
def rev (D : Digraph V) (a b : V) := D b a
def dif (D H : Digraph V) (a b : V) := D a b ∧ ¬ H a b
def join (D H : Digraph V) (a b : V) := D a b ∨ H a b
def nbr (D : Digraph V) (a : V) : Finset V := univ.filter (D a)
def sub (D H : Digraph V) : Prop := ∀ ⦃a b⦄, D a b → H a b
def Semi (D : Digraph V) : Prop := ∀ a b, a ≠ b → D a b ∨ D b a
def Connected (D : Digraph V) : Prop := ∀ x y, Walk D x y
def Robust (D : Digraph V) (k : ℕ) : Prop :=
  ∀ A : Finset (V × V), A.card < k → Connected (fun x y => D x y ∧ (x,y) ∉ A)
def Sparse (D : Digraph V) (r : ℕ) : Prop :=
  ∀ x, (nbr D x).card ≤ r ∧ (nbr (rev D) x).card ≤ r
def reach (D : Digraph V) (a : V) := univ.filter (Walk D a)

variable {D H J : Digraph V} {a b : V} {k r s : ℕ}
@[simp] lemma mem_nbr : b ∈ nbr D a ↔ D a b := by simp [nbr]
@[simp] lemma mem_reach : b ∈ reach D a ↔ Walk D a b := by simp [reach]

omit [Fintype V] in
lemma travel (p : Walk D a b) (f : ∀ x y, D x y → Walk H x y) : Walk H a b := by
  induction p with
  | refl => exact .refl
  | tail q e ih => exact ih.trans (f _ _ e)

omit [Fintype V] in
lemma backwards (p : Walk D a b) : Walk (rev D) b a := by
  induction p with
  | refl => exact .refl
  | tail q e ih => exact ih.head e

omit [Fintype V] in
lemma closed (p : Walk D a b) (P : V → Prop) (ha : P a)
    (f : ∀ x y, P x → D x y → P y) : P b := by
  induction p with
  | refl => exact ha
  | tail q e ih => exact f _ _ ih e

omit [Fintype V] in
lemma through (h : sub D H) (p : Walk D a b) : Walk H a b :=
  travel p fun _ _ e => .single (h e)

lemma sparseJoin (d : Sparse D r) (h : Sparse H s) : Sparse (join D H) (r+s) := by
  intro x
  have plus (P Q : Digraph V) : (nbr (join P Q) x).card ≤ (nbr P x).card + (nbr Q x).card :=
    le_trans (card_le_card (show nbr (join P Q) x ⊆ nbr P x ∪ nbr Q x by
      intro y hy
      simpa only [mem_nbr,mem_union,join] using hy)) (card_union_le _ _)
  exact ⟨(plus D H).trans (Nat.add_le_add (d x).1 (h x).1),
    (plus (rev D) (rev H)).trans (Nat.add_le_add (d x).2 (h x).2)⟩

omit [Fintype V] in
lemma reverseRobust (h : Robust D k) : Robust (rev D) k := by
  intro A hA x y
  have p := h (A.image Prod.swap) (card_image_le.trans_lt hA) y x
  apply backwards (D := rev _) (a := y) (b := x)
  apply travel p
  rintro u v ⟨e, he⟩
  exact .single ⟨e,fun hv => he (mem_image.mpr ⟨(v,u),hv,rfl⟩)⟩

-- The signed change of a potential, summed over a set of directed edges.
def weight (D : Digraph V) (f : V → ℤ) : ℤ :=
  ∑ z : V × V, if D z.1 z.2 then f z.2 - f z.1 else 0
def Flow (D : Digraph V) (x y : V) := ∀ f : V → ℤ, weight D f = f y - f x

lemma flowWalk (h : Flow D a b) : Walk D a b := by
  by_contra bad
  let f : V → ℤ := fun v => if Walk D a v then 0 else 1
  have m : weight D f ≤ 0 := by
    apply sum_nonpos
    rintro ⟨x,y⟩ _
    change (if D x y then f y - f x else 0) ≤ 0
    split
    · rename_i e
      by_cases u : Walk D a x
      · simp [f,u,u.tail e]
      · simp [f,u];split <;> omega
    · exact le_rfl
  rw [h f] at m
  have rr : Walk D a a := .refl
  simp [f,bad,rr] at m

omit [Fintype V] in
lemma lastEdge (p : Walk D a b) (ne : a ≠ b) :
    ∃ z, D z b ∧ z ≠ b ∧ Walk (fun x y => D x y ∧ x ≠ b ∧ y ≠ b) a z := by
  let F := fun x y => D x y ∧ x ≠ b ∧ y ≠ b
  let P := fun v => (v ≠ b ∧ Walk F a v) ∨ ∃ z, D z b ∧ z ≠ b ∧ Walk F a z
  have q : P b := by
    apply closed p P (.inl ⟨ne,.refl⟩)
    intro x y hx e
    rcases hx with ⟨n,t⟩|t
    · by_cases r : y = b
      · subst y; exact .inr ⟨x,e,n,t⟩
      · exact .inl ⟨r,t.tail ⟨e,n,r⟩⟩
    · exact .inr t
  exact q.resolve_left fun h => h.1 rfl

def push (D : Digraph V) (x y : V) (a b : V) := D a b ∨ (a=x ∧ b=y)

lemma pushWeight (x y : V) (h : ¬ D x y) (f : V → ℤ) :
    weight (push D x y) f = weight D f + (f y - f x) := by
  have e : (∑ z : V × V, if z = (x,y) then f y - f x else 0) = f y - f x := by simp
  unfold weight
  conv_rhs => rhs; rw [← e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  by_cases n : u = x ∧ v = y
  · rcases n with ⟨rfl,rfl⟩
    simp [push,h]
  · simp [push,n]

def arcs (D : Digraph V) := univ.filter (fun z : V × V => D z.1 z.2)
@[simp] lemma mem_arcs {z : V × V} : z ∈ arcs D ↔ D z.1 z.2 := by simp [arcs]
def size (D : Digraph V) := (arcs D).card

lemma unitPath {D : Digraph V} {a b : V} (p : Walk D a b) : ∃ P : Digraph V,
    sub P D ∧ Flow P a b ∧ Sparse P 1 ∧ ∀ v, ¬ P b v := by
  by_cases n : a = b
  · subst b
    refine ⟨fun _ _ => False,fun _ _ h => h.elim,?_,?_,fun _ e => e⟩
    · intro f; simp [weight]
    · intro x
      have e : nbr (fun _ _ : V => False) x = ∅ := by ext; simp
      exact ⟨by rw [e];simp,by change (nbr (fun _ _ : V => False) x).card ≤ 1;rw [e];simp⟩
  obtain ⟨z,e,t,q⟩ := lastEdge p n
  let D' : Digraph V := fun x y => D x y ∧ x ≠ b ∧ y ≠ b
  have smaller : size D' < size D := by
    apply card_lt_card
    constructor
    · intro u hu
      exact mem_arcs.mpr (mem_arcs.mp hu).1
    · intro inc
      have r := inc (show (z,b) ∈ arcs D from mem_arcs.mpr e)
      exact (mem_arcs.mp r).2.2 rfl
  obtain ⟨P,hP,flow,thin,last⟩ := unitPath (D:=D') q
  have nob (x : V) : ¬ P x b := fun h => (hP h).2.2 rfl
  refine ⟨push P z b,?_,?_,?_,?_⟩
  · rintro x y (h|⟨rfl,rfl⟩)
    · exact (hP h).1
    · exact e
  · intro f
    rw [pushWeight z b (nob z),flow f];ring
  · intro x
    constructor
    · by_cases r : x = z
      · subst x
        apply le_trans (card_le_card (show nbr (push P z b) z ⊆ {b} by
          intro y hy
          exact mem_singleton.mpr ((mem_nbr.mp hy).resolve_left (last y)).2))
        simp
      · have eq : nbr (push P z b) x = nbr P x := by ext; simp [push,r]
        rw [eq]; exact (thin x).1
    · by_cases r : x = b
      · subst x
        apply le_trans (card_le_card (show nbr (rev (push P z b)) b ⊆ {z} by
          intro y hy
          exact mem_singleton.mpr ((mem_nbr.mp hy).resolve_left (nob y)).1))
        simp
      · have eq : nbr (rev (push P z b)) x = nbr (rev P) x := by ext; simp [rev,push,r]
        rw [eq]; exact (thin x).2
  · rintro v (h|⟨h,_⟩)
    · exact (hP h).2.1 rfl
    · exact t h.symm
termination_by size D

-- A unit flow has at most one forward edge across a cut if none enters it.
lemma augment (hk : 2 ≤ k) (h : Robust D k) (u : Flow H a b) :
    Walk (join (dif D H) (rev H)) a b := by
  let R := join (dif D H) (rev H)
  let U := Walk R a
  have stay (x y : V) (t : U x) (e : R x y) : U y := ReflTransGen.tail t e
  have o : U a := .refl
  by_contra n
  change ¬ U b at n
  let f : V → ℤ := fun v => if U v then 0 else 1
  let cut : V × V → Prop := fun z => D z.1 z.2 ∧ U z.1 ∧ ¬ U z.2
  let S := univ.filter cut
  have count : (S.card : ℤ) = ∑ z : V × V, if cut z then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp [S]
  have le : (S.card : ℤ) ≤ weight H f := by
    rw [count]
    apply sum_le_sum
    rintro ⟨x,y⟩ _
    change (if D x y ∧ U x ∧ ¬ U y then (1 : ℤ) else 0) ≤
      (if H x y then f y - f x else 0)
    by_cases g : H x y
    · rw [if_pos g]
      by_cases t : U y
      · have w : U x := stay _ _ t (Or.inr g)
        simp [f,t,w]
      · by_cases w : U x
        · simp [f,t,w];split <;> omega
        · simp [f,t,w]
    · have w : ¬ (D x y ∧ U x ∧ ¬ U y) :=
        fun t => t.2.2 (stay _ _ t.2.1 (Or.inl ⟨t.1,g⟩))
      simp [g,w]
  rw [u f,show f b = 1 from if_neg n,show f a = 0 from if_pos o] at le
  have p := h S (by omega) a b
  apply n
  apply closed p U o
  rintro x y z ⟨e,w⟩
  by_contra ng
  exact w (mem_filter.mpr ⟨mem_univ _,e,z,ng⟩)

def combine (P Q : Digraph V) := join (dif P (rev Q)) (dif Q (rev P))

lemma weightRev (D : Digraph V) (f : V → ℤ) : weight (rev D) f = -weight D f := by
  unfold weight
  rw [← sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.prodComm V V)
  rintro ⟨x,y⟩
  simp only [rev,Equiv.prodComm_apply,Prod.swap_prod_mk]
  by_cases h : D y x <;> simp [h]

lemma weightAdd (P Q : Digraph V) (r : sub Q (join (dif D P) (rev P))) (f : V → ℤ) :
    weight (combine P Q) f = weight P f + weight Q f := by
  let T : Digraph V := fun x y => P x y ∧ Q y x
  suffices eq : weight (combine P Q) f + weight T f + weight (rev T) f =
      weight P f + weight Q f by
    rw [weightRev] at eq
    linarith
  unfold weight
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  have ex : Q x y → ¬ P x y ∨ P y x := fun h =>
    (r h).imp (fun v => v.2) id
  have ey : Q y x → ¬ P y x ∨ P x y := fun h =>
    (r h).imp (fun v => v.2) id
  simp only [combine,join,dif,T,rev]
  split_ifs <;> first | ring1 | grind

lemma weightSub (sub' : sub H D) (f : V → ℤ) :
    weight (dif D H) f + weight H f = weight D f := by
  unfold weight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases h : H x y
  · simp [dif,h,sub' h]
  · simp [dif,h]

lemma twoPaths (hk : 2 ≤ k) (h : Robust D k) (x y : V) :
    ∃ P Q : Digraph V, sub P D ∧ sub Q D ∧ Walk P x y ∧ Walk Q x y ∧
      Sparse P 1 ∧ Sparse Q 1 ∧ ∀ a b, P a b → ¬ Q a b := by
  have p : Walk D x y :=
    travel (h ∅ (by simp;omega) x y) (fun _ _ e => .single e.1)
  obtain ⟨P,hP,fp,_⟩ := unitPath p
  obtain ⟨Q,hQ,fq,_⟩ := unitPath (augment hk h fp)
  let W := combine P Q
  have ws : sub W D := by
    rintro u v (e|e)
    · exact hP e.1
    · exact ((hQ e.1).resolve_right e.2).1
  have w : Walk W x y := by
    by_contra fail
    let f : V → ℤ := fun z => if Walk W x z then 0 else 1
    have bad : weight W f ≤ 0 := by
      apply sum_nonpos
      rintro ⟨u,v⟩ _
      change (if W u v then f v - f u else 0) ≤ 0
      split
      · rename_i e
        by_cases g : Walk W x u
        · simp [f,g,g.tail e]
        · simp [f,g];split <;> omega
      · exact le_rfl
    rw [show W = combine P Q from rfl,weightAdd P Q hQ,fp f,fq f] at bad
    have rr : Walk W x x := .refl
    change f y - f x + (f y - f x) ≤ 0 at bad
    simp [f,rr,fail] at bad
  obtain ⟨A,sa,fa,ta,_⟩ := unitPath w
  have rem : Flow (dif W A) x y := by
    intro f
    have eq := weightSub sa f
    rw [fa f,show weight W f = _ from weightAdd P Q hQ f,fp f,fq f] at eq
    linarith
  obtain ⟨B,sb,fb,tb,_⟩ := unitPath (flowWalk rem)
  exact ⟨A,B,fun _ _ e => ws (sa e),fun _ _ e => ws (sb e).1,
    flowWalk fa,flowWalk fb,ta,tb,fun _ _ e t => (sb t).2 e⟩

lemma minIn (h : Robust D k) (v z : V) (ne : z ≠ v) : k ≤ (nbr (rev D) v).card := by
  by_contra! fail
  let A := (nbr (rev D) v).image (fun u => (u,v))
  have r := h A (card_image_le.trans_lt fail) z v
  have t : v ≠ v := by
    apply closed r (fun y => y ≠ v) ne
    rintro x y _ ⟨e,n⟩ rfl
    apply n
    exact mem_image.mpr ⟨x,mem_nbr.mpr e,rfl⟩
  exact t rfl

lemma smallTournament (sd : Semi D) (S : Finset V) (m : ℕ)
    (d : ∀ x ∈ S, (S ∩ nbr D x).card ≤ m) : S.card ≤ 2*m+1 := by
  let t (x y : V) : ℕ := if D x y then 1 else 0
  have e (x : V) : ∑ y ∈ S, t x y = (S ∩ nbr D x).card := by
    unfold t
    rw [← sum_filter]
    have eq : S.filter (D x) = S ∩ nbr D x := by ext; simp
    simp [eq]
  have bd : ∑ x ∈ S, ∑ y ∈ S, t x y ≤ S.card*m := by
    calc
      _ ≤ ∑ _x ∈ S, m := sum_le_sum fun x hx => (e x).trans_le (d x hx)
      _ = _ := by simp
  have bh : ∑ x ∈ S, ∑ y ∈ S, t y x ≤ S.card*m := by rw [sum_comm];exact bd
  have each (x y : V) : 1 ≤ t x y + t y x + (if x = y then 1 else 0) := by
    by_cases q : x = y
    · simp [q]
    · rcases sd x y q with h|h <;> simp [t,h] <;> try omega
  have cnt : S.card * S.card ≤
      ∑ x ∈ S, ∑ y ∈ S, (t x y + t y x + (if x = y then 1 else 0)) := by
    have z := sum_le_sum (s:=S) fun x _ =>
      sum_le_sum (s:=S) fun y _ => each x y
    simpa using z
  have diag : (∑ x ∈ S, ∑ y ∈ S, if x = y then 1 else 0) = S.card := by
    convert sum_congr (s₁:=S) (s₂:=S) (g:=fun _ => (1:ℕ)) rfl
      (fun x hx => show (∑ y ∈ S, if x = y then (1:ℕ) else 0) = 1 by simp [hx]) using 1
    simp
  simp only [sum_add_distrib] at cnt
  rw [diag] at cnt
  by_contra! hn
  nlinarith

-- An out-tree on the vertices reached so far, with at most three children per vertex.
structure Good (T A : Digraph V) (root : V) : Prop where
  allowed : sub T A
  grows : ∃ d : V → ℕ, ∀ x y, T x y → d x < d y
  src : ∀ x y, T x y → Walk T root x
  uniq : ∀ x y z, T x z → T y z → x = y
  few : ∀ x, (nbr T x).card ≤ 3

variable {T A : Digraph V} {o u w : V}

lemma Good.thin (t : Good T A o) : Sparse T 3 := by
  intro x
  refine ⟨t.few x,le_trans ?_ (by decide : 1 ≤ 3)⟩
  apply card_le_one.mpr
  intro v hv z hz
  exact t.uniq v z x ((mem_nbr (D := rev T)).mp hv) ((mem_nbr (D := rev T)).mp hz)

def insertChild (T : Digraph V) (u w : V) (B : Finset V) : Digraph V := fun x y =>
  (T x y ∧ (x ≠ u ∨ y ∉ B)) ∨ (x = u ∧ y = w) ∨ (x = w ∧ y ∈ B)

-- Attach a new vertex w to u. If u was full, move one child under w.
lemma insertGood (g : Good T A o) (ru : Walk T o u) (nw : ¬ Walk T o w) (uw : A u w)
    (B : Finset V) (child : B ⊆ nbr T u) (newArc : B ⊆ nbr A w)
    (one : B.card ≤ 1) (room : (nbr T u \ B).card ≤ 2) :
    Good (insertChild T u w B) A o ∧
      (reach T o).card < (reach (insertChild T u w B) o).card := by
  let J := insertChild T u w B
  have diff : u ≠ w := by rintro rfl; contradiction
  have noOut (z : V) : ¬ T w z := fun e => nw (g.src w z e)
  have into (z : V) : ¬ T z w := fun e => nw ((g.src z w e).tail e)
  have no : w ∉ B := fun z => into u (mem_nbr.mp (child z))
  have moves : J u w := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have carry (x y : V) (e : T x y) : Walk J x y := by
    by_cases z : x = u ∧ y ∈ B
    · rcases z with ⟨rfl,hy⟩
      exact (ReflTransGen.single (r:=J) moves).tail (Or.inr (Or.inr ⟨rfl,hy⟩))
    · exact .single (Or.inl ⟨e,by tauto⟩)
  have rw' : Walk J o w := (travel ru carry).tail moves
  obtain ⟨d,ht⟩ := g.grows
  have unique := g.uniq
  constructor
  · constructor
    · rintro x y (⟨e,_⟩|⟨rfl,rfl⟩|⟨rfl,hy⟩)
      · exact g.allowed e
      · exact uw
      · exact mem_nbr.mp (newArc hy)
    · refine ⟨fun x => if x = w then 2*d u+1 else 2*d x, ?_⟩
      rintro x y (⟨e,_⟩|⟨rfl,rfl⟩|⟨rfl,hy⟩)
      · have nx : x ≠ w := by rintro rfl; exact noOut y e
        have ny : y ≠ w := by rintro rfl; exact into x e
        simp only [if_neg nx,if_neg ny]
        exact Nat.mul_lt_mul_of_pos_left (ht x y e) (by decide)
      · simp [diff]
      · have hyw : y ≠ x := by rintro rfl; contradiction
        have le := ht u y (mem_nbr.mp (child hy))
        simp [hyw];omega
    · rintro x y (⟨e,_⟩|⟨rfl,rfl⟩|⟨rfl,hy⟩)
      · exact travel (g.src x y e) carry
      · exact travel ru carry
      · exact rw'
    · intro x y z hx hy
      have c : z ∈ B → T u z := fun t => mem_nbr.mp (child t)
      have h1 := unique x y z
      have h2 := unique x u z
      have h3 := unique y u z
      have h4 := into x
      have h5 := into y
      unfold insertChild at hx hy
      grind
    · intro x
      by_cases eq : x = u
      · subst x
        have subn : nbr J u ⊆ insert w (nbr T u \ B) := by
          intro y h
          rcases mem_nbr.mp h with ⟨e,t⟩|⟨_,rfl⟩|⟨a,_⟩
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_nbr.mpr e,t.resolve_left (not_not.mpr rfl)⟩)
          · exact mem_insert_self _ _
          · contradiction
        exact (card_le_card subn).trans ((card_insert_le _ _).trans (by omega))
      by_cases eq' : x = w
      · subst x
        have subn : nbr J w ⊆ B := by
          intro y h
          rcases mem_nbr.mp h with ⟨e,t⟩|⟨z,_⟩|⟨_,hy⟩
          · exact (noOut y e).elim
          · contradiction
          · exact hy
        exact (card_le_card subn).trans (by omega)
      have subn : nbr J x ⊆ nbr T x := by
        intro y h
        rcases mem_nbr.mp h with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
        · exact mem_nbr.mpr e
        · contradiction
        · contradiction
      exact (card_le_card subn).trans (g.few x)
  · apply card_lt_card
    constructor
    · intro x hx;exact mem_reach.mpr (travel (mem_reach.mp hx) carry)
    · exact fun h => nw (mem_reach.mp (h (mem_reach.mpr rw')))

-- Choose a deepest possible parent. No existing child can reach w
-- in one step of the available graph. At most two such children
-- can also lack the reverse edge in that graph.
lemma moveChoice (sd : Semi D) (thin : Sparse H 1) (g : Good T (dif D H) o)
    (nw : ¬ Walk T o w) (noChild : ∀ y, T u y → ¬ dif D H y w) :
    ∃ B : Finset V, B ⊆ nbr T u ∧ B ⊆ nbr (dif D H) w ∧
      B.card ≤ 1 ∧ (nbr T u \ B).card ≤ 2 := by
  by_cases cap : (nbr T u).card ≤ 2
  · exact ⟨∅,empty_subset _,empty_subset _,by simp,by simpa⟩
  have avail : ∃ y ∈ nbr T u, dif D H w y := by
    by_contra! none
    have inc : nbr T u ⊆ nbr H w ∪ nbr (rev H) w := by
      intro y hy
      have c := mem_nbr.mp hy
      have n : w ≠ y := fun e => nw (e.symm ▸ (g.src u y c).tail c)
      rcases sd w y n with e|e
      · exact mem_union_left _ (mem_nbr.mpr (by
          by_contra bad; exact none y hy ⟨e,bad⟩))
      · exact mem_union_right _ (mem_nbr.mpr (by
          change H y w
          by_contra bad; exact noChild y c ⟨e,bad⟩))
    exact cap ((card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add (thin w).1 (thin w).2)))
  obtain ⟨y,c,d⟩ := avail
  refine ⟨{y},singleton_subset_iff.mpr c,singleton_subset_iff.mpr (mem_nbr.mpr d),by simp,?_⟩
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr c),card_singleton]
  have := g.few u
  omega

lemma boundedTree (sd : Semi D) (thin : Sparse H 1) (root : V)
    (all : ∀ v, Walk (dif D H) root v) :
    ∃ T, sub T (dif D H) ∧ Sparse T 3 ∧ ∀ v, Walk T root v := by
  let choices := univ.filter (fun T : Digraph V => Good T (dif D H) root)
  have existsT : choices.Nonempty := by
    refine ⟨fun _ _ => False,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine ⟨fun _ _ e => e.elim,⟨fun _ => 0,fun _ _ e => e.elim⟩,fun _ _ e => e.elim,
      fun _ _ _ e => e.elim,?_⟩
    intro x; simp [nbr]
  obtain ⟨T,hT,best⟩ := exists_max_image choices (fun U => (reach U root).card) existsT
  have g : Good T (dif D H) root := (mem_filter.mp hT).2
  refine ⟨T,g.allowed,g.thin,?_⟩
  intro v
  apply closed (all v) (Walk T root) ReflTransGen.refl
  intro z y reachZ zy
  by_contra ny
  obtain ⟨d,up⟩ := g.grows
  let cand := (reach T root).filter (fun i => dif D H i y)
  have ec : cand.Nonempty := ⟨z,mem_filter.mpr ⟨mem_reach.mpr reachZ,zy⟩⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image cand d ec
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  have rx := mem_reach.mp h1
  have child (q : V) (e : T x q) : ¬ dif D H q y := by
    intro f
    have le := mx q (mem_filter.mpr ⟨mem_reach.mpr (rx.tail e),f⟩)
    exact (up x q e).not_ge le
  obtain ⟨B,c,f,b,l⟩ := moveChoice sd thin g ny child
  obtain ⟨ok,more⟩ := insertGood g rx ny h2 B c f b l
  exact more.not_ge (best _ (mem_filter.mpr ⟨mem_univ _,ok⟩))

-- Few vertices can escape a vertex of largest outdegree, and a small
-- exceptional set would contradict the lower bound on indegrees.
lemma king (sd : Semi D) (h : Robust D k) (lim : 5*r+1 < k)
    (thin : Sparse H r) (root : V)
    (best : ∀ v, (nbr D v).card ≤ (nbr D root).card) (v : V) :
    Walk (dif D H) root v := by
  let R := reach (dif D H) root
  let S := univ \ R
  have r0 : root ∈ R := mem_reach.mpr .refl
  have stay (x y : V) (t : x ∈ R) (e : D x y) (n : ¬ H x y) : y ∈ R :=
    mem_reach.mpr ((mem_reach.mp t).tail ⟨e,n⟩)
  have upper : (nbr D root).card ≤ R.card+r := by
    have inc : nbr D root ⊆ R ∪ nbr H root := by
      intro y hy
      by_cases hxy : H root y
      · exact mem_union_right _ (mem_nbr.mpr hxy)
      · exact mem_union_left _ (stay _ _ r0 (mem_nbr.mp hy) hxy)
    exact (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (thin root).1 _))
  have count : S.card ≤ 2*(2*r)+1 := by
    apply smallTournament sd
    intro y hy
    have off := (mem_sdiff.mp hy).2
    have low : R.card ≤ (R ∩ nbr D y).card + r := by
      have inc : R ⊆ (R ∩ nbr D y) ∪ nbr (rev H) y := by
        intro x hx
        rcases sd y x (by rintro rfl;contradiction) with e|e
        · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_nbr.mpr e⟩)
        · exact mem_union_right _ (mem_nbr.mpr (by
            change H x y
            by_contra he
            exact off (stay _ _ hx e he)))
      exact (card_le_card inc).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (thin y).2 _))
    have sum : (R ∩ nbr D y).card + (S ∩ nbr D y).card ≤ (nbr D y).card := by
      rw [← card_union_of_disjoint (by
          apply disjoint_left.mpr
          intro x h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have le := best y
    omega
  by_contra bad
  have off : v ∉ R := fun e => bad (mem_reach.mp e)
  have inc : nbr (rev D) v ⊆ S ∪ nbr (rev H) v := by
    intro x hx
    by_cases hxR : x ∈ R
    · exact mem_union_right _ (mem_nbr.mpr (by
        change H x v
        by_contra hn
        exact off (stay x v hxR ((mem_nbr (D := rev D)).mp hx) hn)))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hxR⟩)
  have high : (nbr (rev D) v).card ≤ S.card + r :=
    (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left (thin v).2 _))
  have low := minIn h v root (by rintro rfl;contradiction)
  omega

lemma reverseSparse (h : Sparse D k) : Sparse (rev D) k :=
  fun v => ⟨(h v).2,(h v).1⟩

omit [Fintype V] in
lemma reverseSemi (h : Semi D) : Semi (rev D) :=
  fun x y n => (h x y n).symm

-- The construction also works if some or all of the arcs have their inverses.
lemma decompose [Nonempty V] (sd : Semi D) (h : Robust D 37) :
    ∃ R : Digraph V, sub R D ∧ Connected R ∧ Connected (dif D R) := by
  obtain ⟨a,_,ma⟩ := exists_max_image (univ : Finset V)
    (fun v => (nbr D v).card) univ_nonempty
  obtain ⟨b,_,mb⟩ := exists_max_image (univ : Finset V)
    (fun v => (nbr (rev D) v).card) univ_nonempty
  have out (H : Digraph V) (r : ℕ) (t : Sparse H r) (k : 5*r+1 < 37) :
      ∀ v, Walk (dif D H) a v :=
    king sd h k t a (fun v => ma v (mem_univ _))
  have ins (H : Digraph V) (r : ℕ) (t : Sparse H r) (k : 5*r+1 < 37) :
      ∀ v, Walk (dif (rev D) (rev H)) b v :=
    king (reverseSemi sd) (reverseRobust h) k (reverseSparse t) b
      (fun v => mb v (mem_univ _))
  obtain ⟨P,Q,hP,hQ,p,q,sP,sQ,dis⟩ := twoPaths (by decide : 2 ≤ 37) h b a
  obtain ⟨T,tT,bT,uT⟩ := boundedTree sd sP a (out P 1 sP (by decide))
  obtain ⟨U,tU,bU,uU⟩ := boundedTree (reverseSemi sd) (reverseSparse sP) b
    (ins P 1 sP (by decide))
  let R := join (join T (rev U)) Q
  have ok : sub R (dif D P) := by
    rintro x y ((e|e)|e)
    · exact tT e
    · exact tU (a:=y) (b:=x) e
    · exact ⟨hQ e,fun g => dis _ _ g e⟩
  have sz : Sparse R 7 := sparseJoin (sparseJoin bT (reverseSparse bU)) sQ
  have rt : Connected R := by
    intro x y
    have e : Walk R x b := travel (backwards (uU x)) fun _ _ t =>
      .single (Or.inl (Or.inr t))
    have f : Walk R b a := travel q fun _ _ t => .single (Or.inr t)
    have g : Walk R a y := travel (uT y) fun _ _ t => .single (Or.inl (Or.inl t))
    exact (e.trans f).trans g
  refine ⟨R,fun _ _ e => (ok e).1,rt,?_⟩
  intro x y
  have e : Walk (dif D R) x b := backwards (ins R 7 sz (by decide) x)
  have f : Walk (dif D R) b a := travel p fun _ _ t =>
    .single ⟨hP t,fun z => (ok z).2 t⟩
  exact (e.trans f).trans (out R 7 sz (by decide) y)

end TwoColours

open TwoColours
theorem OMA.solution : OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R1.H1 := by
  refine ⟨37,by decide,?_⟩
  intro n hn D _ _ sd h
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨R,subR,red,blue⟩ := decompose (D:=D) sd h
  refine ⟨fun a b => if R a b then 0 else 1,?_⟩
  intro i x y
  fin_cases i
  · exact travel (red x y) fun _ _ e => .single ⟨subR e,if_pos e⟩
  · exact travel (blue x y) fun _ _ e => .single ⟨e.1,if_neg e.2⟩

end
