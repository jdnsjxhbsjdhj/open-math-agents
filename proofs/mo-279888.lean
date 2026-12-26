import OMAStatements.S_mo_279888

/-!
# A finite test for the unmarked isomorphism type
Source: https://mathoverflow.net/questions/279888/what-does-the-algebras-of-elementary-embeddings-look-like-in-this-forcing-extens
Credit: @Cameron-Lyons

Here is a characterization for every given pair, from its two truncated
membership tables alone. In the case of two lifts of a common ground
embedding, the answer is a list of partitions of binary words, one
per length below a power of two, modulo simultaneous bit interchange.
The length quotient is the classical Laver table. A more general test
works without assuming agreement on the ground universe. This matters
because the report of Woodin's result in Laver, arXiv:math/9204204,
p. 14 specifies equal ordinal action and does not specify which lifts
to take. The question does not determine a single table.

Local computation. Given the query y in (a applied to b)(x), put
z = <x,y>, ξ = rank(z)+1. Form the set C of all pairs <u,v> in V_ξ
with v in b(u). Both C and z lie in the cut when x,y do, since the cut
is a limit. Test z in a(C). Indeed C is defined from the full graph
of b on V_ξ, with the rank bound on pairs. Its image uses the full
graph of a applied to b on V_{a(ξ)}. This level still contains z.
Thus this test is exactly the query. For an arbitrary word, read from
its last letter back towards the first, replacing (x,y) by (C,z) for
that letter. Finish with ordinary membership. The proof below verifies
that discarding all input bits outside the cut has no effect.

Inputs from the theory of embeddings. This formula gives congruence,
and left distributivity holds by elementarity on bounded restrictions.
The identity is left neutral. Steel's theorem (Theorem 9 of the paper
cited above) says the critical points along an infinite left-associated
product of nontrivial embeddings are unbounded in the height. Thus
some finite prefix represents the identity at the cut. In particular
the identity is generated, and step is well founded: if an infinite
descending sequence existed, choose representatives of the first
element and each successive right operand. None of them could be the
identity class, since application to the identity gives the identity.
This would contradict Steel. These are precisely the facts needed for
admissible. They are external to the Lean combinatorial argument.
Compare also Van Name's finiteness proof at mathoverflow.net/a/218395.

General test. Start with the empty word. Add the two one-letter
extensions of each new class, identifying words if all their query
answers agree. Stop at the first depth n where this adds no classes
at n+1. The proof establishes termination and that this finds all
elements. Comparing two systems, try all candidate images of the two
generators among the second system's states. Require that the images
reach all its states by n and that the partitions of words through
n+1 agree. This is certificate. One can increase n freely once all
classes have been found. The extra layer checks every labelled edge.
Edge preservation implies product preservation by descent on the left
factor and word induction on the right, as proved below. The observer
lemma also gives a single finite machine for the queries at ALL lengths.
Its states represent columns of the membership matrix. No effective
presentation of arbitrary infinite input sets is presumed.

Common lifts. Assume j,k each restrict on all old sets to the same
ground map h, as when lifting on names to two target generics. For
any two such lifts a,b (of maps f,g), a applied to b extends f applied
to g: on each old V_α the graph of b there is the old graph of g
there. Applying a to this bounded graph gives its f-image and the
corresponding restriction of a applied to b. These domains cover the
old rank. Hence every word of length m has the same ordinal action
as the m-th left power of h. This argument only uses sets and their
graphs from bounded ground ranks.

Let μ_i be the critical point of the (2^i)-th power. These increase
cofinally and the m-th power has critical point μ_{v_2(m)} for m > 0,
by Laver, Theorems 11 and 12. Take N = 2^n with n least such that
μ_n is at least the cut. Every word of length N resets, no shorter
positive word does. This is uniform. It is also directly testable on
the two original tables without access to the ground. At each length
below N partition the words by their query answers. The last theorem
proves these partitions determine the abstract algebra exactly, with
just one global choice of how to name the two letters. In particular
there are no hidden identifications between levels. Sending words to
their lengths modulo N factors onto the classical table by restriction
to the ground, since all words of the same length lift the same
power and distinct residues survive there.

For example if the cut is at most the common critical point the table
is trivial. Until and including the next critical point μ_1, strictly
above μ_0, there are only the root and one or two letters. All products
of letters are the root. The choice is determined by whether the cut
sees a difference between the inputs. More generally, if the inputs
first separate just above θ (agree at θ and at no higher limit), the
two children of any fixed length-m word w split exactly for cuts
above h^(m)(θ), using left powers and the identity at length zero.
Indeed applying w to the bounded statement of agreement at θ and
failure at the next limit transports this first disagreement. Thus
whole layers of the partition computation can omit the second
child at cuts where the split is invisible.
-/

namespace OMA.S_mo_279888

open Set Order

variable {γ δ : O} {p : Point} {F G H : Pairing} {x y : Table} {N M : ℕ} {f : Table → Table}

/-! ## One query through one application -/

section

open ZFSet

lemma pair_in (lim : IsSuccLimit γ) (h : inside γ p) : succ (pair p.1 p.2).rank < γ := by
  simp only [pair,rank_pair,rank_singleton,lim.succ_lt_iff,max_lt_iff,← mem_vonNeumann]
  exact ⟨h.1,h⟩

lemma bounded (lim : IsSuccLimit γ) (h : inside γ p) (B) : inside γ (probe B p) := by
  have h := pair_in lim h
  simp only [inside,probe,mem_vonNeumann]
  exact ⟨(subset_vonNeumann.1 ZFSet.sep_subset).trans_lt h,(lt_succ _).trans h⟩

lemma probe_eq (lim : IsSuccLimit γ) (h : inside γ p) (g) :
    probe (relation g) p = probe (trace γ g) p := by
  refine Prod.ext (ZFSet.ext fun t => ?_) rfl
  simp only [probe,ZFSet.mem_sep,trace]
  refine and_congr_right fun k => ⟨?_,fun ⟨x,y,e,_,a⟩ => ⟨x,y,e,a⟩⟩
  rintro ⟨x,y,rfl,a⟩
  have k := isTransitive_vonNeumann γ _ (vonNeumann_subset_of_le (pair_in lim h).le k)
    (by simp [pair] : {x,y} ∈ pair x y)
  exact ⟨x,y,rfl,⟨isTransitive_vonNeumann γ _ k (by simp),isTransitive_vonNeumann γ _ k (by simp)⟩,a⟩

end

/-! ## Steel descent and word representatives -/

lemma admissible.unique (a : admissible γ F) (u : Built γ F x) (e : act γ x x = x) : x = one γ :=
  of_not_not fun h => a.2.2.irrefl.irrefl _ ⟨u,h,x,u,e.symm⟩

lemma admissible.right (a : admissible γ F) (u : Built γ F x) : act γ x (one γ) = one γ :=
  a.unique (.mul u .root) (by rw [← a.2.1 _ _ _ u .root .root,a.1 _ .root])

lemma scan_cons {i w} : scan γ F (i :: w) = act γ (scan γ F w) (F i) := rfl

lemma scan_in (h : ∀ i, Built γ F (H i)) : ∀ w, Built γ F (scan γ H w)
  | [] => .root
  | i :: w => .mul (scan_in h w) (h i)

lemma in_family (w) : Built γ F (scan γ F w) := scan_in .gen w

lemma admissible.on_paths (a : admissible γ F) (u : ∃ w, scan γ F w = x)
    (ne : x ≠ one γ) (v : Built γ F y) : ∃ w, scan γ F w = act γ x y := by
  induction x using a.2.2.induction generalizing y with
  | h x ih =>
    obtain ⟨w,rfl⟩ := u
    have b := @in_family γ F w
    induction v with
    | root => exact ⟨[],(a.right b).symm⟩
    | gen i => exact ⟨i :: w,rfl⟩
    | @mul y z hy hz py pz =>
      rw [a.2.1 _ _ _ b hy hz]
      by_cases h : act γ (scan γ F w) y = one γ
      · rwa [h,a.1 _ (.mul b hz)]
      exact ih _ ⟨b,ne,y,hy,rfl⟩ py h (.mul b hz)

lemma path_form (a : admissible γ F) (u : Built γ F x) : ∃ w, scan γ F w = x := by
  induction u with
  | root => exact ⟨[],rfl⟩
  | gen i => exact ⟨[i],a.1 _ (.gen i)⟩
  | @mul x y hx hy px py =>
    by_cases h : x = one γ
    · rwa [h,a.1 _ hy]
    exact a.on_paths px h hy

/-! ## Termination and bounded representatives -/

inductive Path (γ : O) (F : Pairing) : Table → Table → Prop where
  | here (a) : Path γ F a a
  | next {a b} (i : Bool) : a ≠ one γ → Path γ F (act γ a (F i)) b → Path γ F a b

lemma Path.extend (p : Path γ F x y) (h : y ≠ one γ) (i) : Path γ F x (act γ y (F i)) := by
  induction p with
  | here x => exact .next i h (.here _)
  | next j a _ ih => exact .next j a (ih h)

lemma fan_finite (a : admissible γ F) (hx : Built γ F x) : {y | Path γ F x y}.Finite := by
  induction x using a.2.2.induction with
  | h x ih =>
    by_cases ne : x = one γ
    · exact (finite_singleton x).subset fun y p => by cases p; rfl; exact absurd ne ‹_›
    refine ((finite_iUnion fun i => ih _ ⟨hx,ne,F i,.gen i,rfl⟩ (.mul hx (.gen i))).insert x).subset
      fun y p => ?_
    cases p with
    | here => exact Or.inl rfl
    | next i _ p => exact Or.inr (mem_iUnion.2 ⟨i,p⟩)

lemma from_root (a : admissible γ F) (w) :
    scan γ F w = one γ ∨ ∃ i, Path γ F (F i) (scan γ F w) := by
  induction w with
  | nil => exact .inl rfl
  | cons i w ih =>
    by_cases h : scan γ F w = one γ
    · rw [scan_cons,h,a.1 _ (.gen i)]
      exact .inr ⟨i,.here _⟩
    exact .inr ((ih.resolve_left h).imp fun _ p => p.extend h i)

lemma family_finite (a : admissible γ F) : (family γ F).Finite :=
  ((finite_iUnion fun i => fan_finite a (.gen i)).insert (one γ)).subset fun y hy => by
    obtain ⟨w,rfl⟩ := path_form a hy
    exact (from_root a w).imp_right fun h => mem_iUnion.2 h

lemma covering (a : admissible γ F) : ∃ n, covers γ F F n := by
  choose w e using fun x (h : Built γ F x) => path_form a h
  obtain ⟨n,hn⟩ := ((family_finite a).dependent_image fun x h => (w x h).length).bddAbove
  exact ⟨n,fun x h => ⟨w x h,hn ⟨x,h,rfl⟩,e x h⟩⟩

/-! ## The labelled edges determine the entire product -/

def respects (c A d B g) :=
  BijOn g (family c A) (family d B) ∧
    ∀ x y, Built c A x → Built c A y → g (act c x y) = act d (g x) (g y)

lemma respects.at_root (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G) :
    f (one γ) = one δ :=
  b.unique (q.1.mapsTo .root) (by rw [← q.2 _ _ .root .root,a.1 _ .root])

lemma respects.transport (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G)
    (h : ∀ i, f (F i) = H i) (w) : f (scan γ F w) = scan δ H w := by
  induction w with
  | nil => exact q.at_root a b
  | cons i w ih => rw [scan_cons,scan_cons,q.2 _ _ (in_family w) (.gen i),ih,h]

lemma respects.test (q : respects γ F δ G f) (a : admissible γ F) (b : admissible δ G)
    (h : ∀ i, f (F i) = H i) (u v) :
    scan γ F u = scan γ F v ↔ scan δ H u = scan δ H v := by
  rw [← q.transport a b h,← q.transport a b h,q.1.injOn.eq_iff (in_family _) (in_family _)]

lemma edge_rigidity (a : admissible γ F) (b : admissible δ G)
    (s : BijOn f (family γ F) (family δ G)) (r : f (one γ) = one δ)
    (d : ∀ x, Built γ F x → ∀ i, f (act γ x (F i)) = act δ (f x) (f (F i))) :
    respects γ F δ G f := by
  refine ⟨s,fun x y hx hy => ?_⟩
  induction x using a.2.2.induction generalizing y with
  | h x ih =>
    by_cases e : x = one γ
    · rw [e,a.1 _ hy,r,b.1 _ (s.mapsTo hy)]
    obtain ⟨w,rfl⟩ := path_form a hy
    induction w with
    | nil => rw [scan,a.right hx,r,b.right (s.mapsTo hx)]
    | cons i w pw =>
      have u := @in_family γ F w
      rw [scan_cons,a.2.1 _ _ _ hx u (.gen i),ih _ ⟨hx,e,_,u,rfl⟩ _ (.mul hx u) (.mul hx (.gen i)),
        pw u,d x hx i,d _ u i,b.2.1 _ _ _ (s.mapsTo hx) (s.mapsTo u) (s.mapsTo (.gen i))]

/-! ## Unmarked isomorphism without restrictions on the two inputs -/

lemma necessary (a : admissible γ F) (b : admissible δ G) :
    isomorphic γ F δ G → certificate γ F δ G := by
  rintro ⟨f,q⟩
  obtain ⟨n,c⟩ := covering a
  refine ⟨n,f ∘ F,fun i => q.1.mapsTo (.gen i),c,fun y hy => ?_,
    fun u v _ _ => respects.test q a b (fun _ => rfl) u v⟩
  obtain ⟨x,hx,rfl⟩ := q.1.surjOn hy
  obtain ⟨w,l,rfl⟩ := c _ hx
  exact ⟨w,l,(respects.transport q a b (H := f ∘ F) (fun _ => rfl) w).symm⟩

lemma sufficient (a : admissible γ F) (b : admissible δ G) :
    certificate γ F δ G → isomorphic γ F δ G := by
  rintro ⟨n,H,I,cv,dv,test⟩
  have small (x) (hx : Built γ F x) := Classical.epsilon_spec (cv x hx)
  let f x := scan δ H (Classical.epsilon fun w => w.length ≤ n ∧ scan γ F w = x)
  have key (w : Word) (l : w.length ≤ n+1) : f (scan γ F w) = scan δ H w :=
    (test _ w (Nat.le_succ_of_le (small _ (in_family w)).1) l).1 (small _ (in_family w)).2
  have letter (i) : f (F i) = H i := a.1 _ (.gen i) ▸ (key [i] (by simp)).trans (b.1 _ (I i))
  refine ⟨f,edge_rigidity a b ⟨fun _ _ => scan_in I _,fun x hx y hy e => (small _ hx).2.symm.trans
    (((test _ _ (Nat.le_succ_of_le (small _ hx).1) (Nat.le_succ_of_le (small _ hy).1)).2 e).trans (small _ hy).2),
    fun y hy => ?_⟩ (key [] (by simp)) fun x hx i => ?_⟩
  · obtain ⟨w,l,rfl⟩ := dv _ hy
    exact ⟨_,in_family w,key w (Nat.le_succ_of_le l)⟩
  · obtain ⟨w,l,rfl⟩ := cv x hx
    rw [key _ (Nat.le_succ_of_le l),letter]
    exact key (i :: w) (Nat.succ_le_succ l)

/-! ## What uniform reset implies about the levels -/

lemma scan_map (π : Equiv.Perm Bool) (w) : scan γ (F ∘ π) w = scan γ F (w.map π) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [scan_cons,ih]; rfl

lemma uniform.relabel (u : uniform γ F N) (π : Equiv.Perm Bool) : uniform γ (F ∘ π) N :=
  ⟨u.1,fun w a b => by rw [scan_map]; simpa using u.2 (w.map π) (by simpa) (by simpa)⟩

def shorten (N : ℕ) (w : Word) : Word := if w.length = N then [] else w

lemma uniform.shorten (h : uniform γ F N) {w : Word} (l : w.length ≤ N) :
    (shorten N w).length < N ∧ scan γ F (shorten N w) = scan γ F w := by
  unfold OMA.S_mo_279888.shorten
  split
  next e => exact ⟨h.1,((h.2 w (e ▸ h.1) l).2 e).symm⟩
  next e => exact ⟨lt_of_le_of_ne l e,rfl⟩

lemma uniform.short (u : uniform γ F N) (w) : ∃ v : Word, v.length < N ∧ scan γ F v = scan γ F w := by
  induction w with
  | nil => exact ⟨[],u.1,rfl⟩
  | cons i w ih =>
    obtain ⟨v,l,e⟩ := ih
    have := u.shorten (w := i :: v) l
    exact ⟨_,this.1,this.2.trans (by rw [scan_cons,scan_cons,e])⟩

lemma uniform.bounded_cover (u : uniform γ F N) (a : admissible γ F) : covers γ F F (N-1) := by
  intro x hx
  obtain ⟨w,rfl⟩ := path_form a hx
  obtain ⟨v,h,k⟩ := u.short w
  exact ⟨v,by omega,k⟩

lemma same_tail {u v : Word} (h : scan γ F u = scan γ F v) (w : Word) :
    scan γ F (w ++ u) = scan γ F (w ++ v) := by
  induction w with
  | nil => exact h
  | cons i w ih => simp only [List.cons_append,scan_cons,ih]

lemma uniform.separate (h : uniform γ F N) {u v : Word} (l : u.length < v.length)
    (k : v.length < N) : scan γ F u ≠ scan γ F v := by
  intro e
  let w := List.replicate (N - v.length) false
  have a : (w ++ v).length = N := by simp [w]; omega
  have c : (w ++ u).length < N := by simp [w]; omega
  have r := (h.2 _ (by omega) a.le).2 a
  rw [← same_tail e w] at r
  exact c.ne ((h.2 _ (by simp [w]; omega) c.le).1 r)

lemma uniform.length_eq (h : uniform γ F N) {u v : Word} (l : u.length < N) (k : v.length < N)
    (e : scan γ F u = scan γ F v) : u.length = v.length :=
  le_antisymm (not_lt.1 fun a => h.separate a l e.symm) (not_lt.1 fun a => h.separate a k e)

/-! ## Reconstruction from within-level comparisons -/

lemma rebuild (a : admissible γ F) (b : admissible δ G) (u : uniform γ F N) (v : uniform δ G N) :
    layers γ F δ G N → isomorphic γ F δ G := by
  rintro ⟨π,test⟩
  have d := v.relabel π
  refine sufficient a b ⟨N-1,G ∘ π,fun i => .gen _,u.bounded_cover a,fun x hx => ?_,?_⟩
  · obtain ⟨w,l,e⟩ := v.bounded_cover b x hx
    exact ⟨w.map π.symm,by simpa,by simpa [scan_map] using e⟩
  · rw [show N - 1 + 1 = N from Nat.sub_add_cancel u.1]
    intro x y lx ly
    have sx := u.shorten lx
    have sy := u.shorten ly
    rw [← sx.2,← sy.2,← (d.shorten lx).2,← (d.shorten ly).2]
    exact ⟨fun e => (test _ _ (u.length_eq sx.1 sy.1 e) sx.1).1 e,
      fun e => (test _ _ (d.length_eq sx.1 sy.1 e) sx.1).2 e⟩

/-! ## Recognizing the generators intrinsically -/

lemma grows (a : admissible γ F) (u : uniform γ F N) (hx : Built γ F x)
    (ne : x ≠ one γ) (w : Word) (l : w.length < N) (e : scan γ F w = x)
    (hy : Built γ F y) :
    act γ x y = one γ ∨ ∃ v : Word, w.length < v.length ∧ v.length < N ∧
      scan γ F v = act γ x y := by
  induction x using a.2.2.induction generalizing y w with
  | h x ih =>
    subst e
    induction hy with
    | root => exact .inl (a.right hx)
    | gen i =>
      by_cases h : (i :: w).length = N
      · exact .inl ((u.2 _ (by simp) h.le).2 h)
      · exact .inr ⟨i :: w,by simp,lt_of_le_of_ne l h,rfl⟩
    | @mul y z p q py pz =>
      rw [a.2.1 _ _ _ hx p q]
      by_cases h : act γ (scan γ F w) y = one γ
      · rwa [h,a.1 _ (.mul hx q)]
      obtain ⟨v,t,b,d⟩ := py.resolve_left h
      exact (ih _ ⟨hx,ne,y,p,rfl⟩ (.mul hx p) h v b d (.mul hx q)).imp_right
        fun ⟨v',t',b',d'⟩ => ⟨v',t.trans t',b',d'⟩

def irreducible (c A t) := ∀ y z, Built c A y → Built c A z → y ≠ one c → act c y z ≠ t

lemma generator_minimal (a : admissible γ F) (u : uniform γ F N) (i) : irreducible γ F (F i) := by
  intro y z hy hz ne h
  obtain ⟨w,rfl⟩ := path_form a hy
  obtain ⟨v,l,e⟩ := u.short w
  have pos : 0 < v.length := by cases v; exact (ne e.symm).elim; simp
  have k : [i].length < N := by simp; omega
  rw [← a.1 _ (.gen i)] at h
  rcases grows a u hy ne v l e hz with r|⟨b,t,d,c⟩
  · exact k.ne ((u.2 _ (by simp) k.le).1 (h.symm.trans r))
  · have := u.length_eq d k (c.trans h)
    simp at this
    omega

lemma irreducible_generator (a : admissible γ F) (hx : Built γ F x)
    (m : irreducible γ F x) : ∃ i, F i = x := by
  obtain ⟨w,rfl⟩ := path_form a hx
  cases w with
  | nil => exact ⟨false,of_not_not fun h => m _ _ (.gen false) .root h (a.right (.gen false))⟩
  | cons i w =>
    by_cases e : scan γ F w = one γ
    · exact ⟨i,by rw [scan_cons,e,a.1 _ (.gen i)]⟩
    exact (m _ _ (in_family _) (.gen i) e rfl).elim

/-! ## All isomorphisms respect the pair up to one swap -/

lemma respects.minimal (a : admissible γ F) (b : admissible δ G) (q : respects γ F δ G f)
    (hx : Built γ F x) : irreducible γ F x ↔ irreducible δ G (f x) := by
  refine ⟨fun p y z hy hz ne d => ?_,fun p y z hy hz ne d => p _ _ (q.1.mapsTo hy) (q.1.mapsTo hz)
    (fun e => ne (q.1.injOn hy .root (e.trans (q.at_root a b).symm)))
    ((q.2 y z hy hz).symm.trans (congrArg f d))⟩
  obtain ⟨y,k,rfl⟩ := q.1.surjOn hy
  obtain ⟨z,j,rfl⟩ := q.1.surjOn hz
  exact p y z k j (fun e => ne (e ▸ q.at_root a b)) (q.1.injOn (.mul k j) hx ((q.2 _ _ k j).trans d))

lemma same_range_pair {A B : Pairing} (ab : ∀ i, ∃ j, A i = B j)
    (ba : ∀ j, ∃ i, A i = B j) : ∃ π : Equiv.Perm Bool, ∀ i, A i = B (π i) := by
  simp only [Bool.forall_bool,Bool.exists_bool] at *
  by_cases d : A false = B false ∧ A true = B true
  exacts [⟨1,d⟩,⟨Equiv.swap false true,by simp; tauto⟩]

lemma respects.letters (a : admissible γ F) (b : admissible δ G)
    (u : uniform γ F N) (v : uniform δ G M) (q : respects γ F δ G f) :
    ∃ π : Equiv.Perm Bool, ∀ i, f (F i) = G (π i) := by
  refine same_range_pair (A := f ∘ F) (fun i => (irreducible_generator b (q.1.mapsTo (.gen i))
    ((q.minimal a b (.gen i)).1 (generator_minimal a u i))).imp fun _ => Eq.symm) fun j => ?_
  obtain ⟨x,h,k⟩ := q.1.surjOn (.gen j)
  obtain ⟨i,rfl⟩ := irreducible_generator a h ((q.minimal a b h).2 (k ▸ generator_minimal b v j))
  exact ⟨i,k⟩

/-! ## The reset length is intrinsic -/

lemma reset_unique (u : uniform γ F N) (v : uniform δ H M)
    (k : ∀ w, scan γ F w = one γ ↔ scan δ H w = one δ) : N = M := by
  have := (u.2 (List.replicate (min N M) false) (by simp [u.1,v.1]) (by simp)).symm.trans
    ((k _).trans (v.2 _ (by simp [u.1,v.1]) (by simp)))
  simp at this
  omega

lemma layer_test (a : admissible γ F) (b : admissible δ G) (u : uniform γ F N) (v : uniform δ G M) :
    isomorphic γ F δ G ↔ N = M ∧ layers γ F δ G N := by
  refine ⟨fun ⟨f,q⟩ => ?_,fun ⟨e,w⟩ => rebuild a b u (e ▸ v) w⟩
  obtain ⟨π,h⟩ := respects.letters a b u v q
  have key := respects.test q a b (H := G ∘ π) h
  exact ⟨reset_unique u (v.relabel π) (key · []),π,fun x y _ _ => key x y⟩

/-! ## Only finitely many kinds of queries -/

def column (γ : O) (F : Pairing) (p : Point) : Set Table := {A | Built γ F A ∧ A p}

lemma reduce (a : admissible γ F) :
    ∃ r : Point → Point, (r '' {p | inside γ p}).Finite ∧
      ∀ p, inside γ p → inside γ (r p) ∧ ∀ x, Built γ F x → (x (r p) ↔ x p) := by
  let pick (s : Set Table) := Classical.epsilon fun q => inside γ q ∧ column γ F q = s
  refine ⟨pick ∘ column γ F,?_,fun p hp => ?_⟩
  · rw [image_comp]
    exact ((family_finite a).powerset.subset (by rintro s ⟨p,_,rfl⟩; exact fun _ h => h.1)).image pick
  · have e := Classical.epsilon_spec
      (show ∃ q, inside γ q ∧ column γ F q = column γ F p from ⟨p,hp,rfl⟩)
    exact ⟨e.1,fun x hx => and_congr_right_iff.1 (Set.ext_iff.1 e.2 x) hx⟩

/-! ## A single machine for all lengths -/

lemma scan_domain {w} (h : scan γ F w p) : inside γ p := by
  cases w <;> exact h.1

lemma finite_observer (a : admissible γ F) (lim : IsSuccLimit γ) : observer γ F := by
  obtain ⟨r,fin,k⟩ := reduce a
  let S := r '' {p | inside γ p}
  let d i p := r (probe (F i) p)
  have dom (p) (h : p ∈ S) : inside γ p := let ⟨q,l,e⟩ := h; e ▸ (k _ l).1
  have go (i) : MapsTo (d i) S S := fun p hp => ⟨_,bounded lim (dom p hp) (F i),rfl⟩
  have read (w : Word) (p) (hp : p ∈ S) : scan γ F w p ↔ follow d w p := by
    induction w generalizing p with
    | nil => exact and_iff_right (dom p hp)
    | cons i w ih =>
      simp only [scan,follow]
      rw [← ih _ (go i hp),and_iff_right (dom p hp)]
      exact ((k _ (bounded lim (dom p hp) (F i))).2 _ (in_family _)).symm
  refine ⟨S,fin,dom,d,go,read,fun u v => ⟨fun e p hp => by rw [← read _ _ hp,← read _ _ hp,e],
    fun h => funext fun p => propext ?_⟩⟩
  by_cases hp : inside γ p
  · have t : r p ∈ S := ⟨p,hp,rfl⟩
    rw [← (k p hp).2 _ (in_family u),← (k p hp).2 _ (in_family v),read u _ t,read v _ t]
    exact h _ t
  · exact iff_of_false (hp ∘ scan_domain) (hp ∘ scan_domain)

end OMA.S_mo_279888

open OMA.S_mo_279888 in
theorem OMA.solution : type_of% @OMA.S_mo_279888.main := by
  exact ⟨fun _ _ _ _ lim h => funext fun p => propext (and_congr_right fun a => by
    simp [relation,applyAt,trace,probe_eq lim a,bounded lim a,ZFSet.vonNeumann_subset_of_le h.le a.2]),
    fun _ _ _ _ a b => ⟨family_finite a,covering a,finite_observer a,⟨necessary a b,sufficient a b⟩,
    fun _ _ => layer_test a b⟩⟩
