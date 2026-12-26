import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3

-- Credit: @a458312
-- Ordered-linkage path hypothesis by @magnusbjorklof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f547c73a2e6cec3565189ed69d66e7b11eb6a21/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R3.lean

/-!
# Proper self-minors from linked path decompositions

Assign finite labels to bags using slots, incidences and separator ranks.
Use Higman's lemma with induction on the height bound to match intervals.
An infinite sequence of such matches skips all occurrences of some vertex.
The designated linkages then give the branch sets of a proper model.
-/

/-!
A word on a finite alphabet with natural-number heights on its cuts.
We order half-open intervals by subsequence embeddings in which no
skipped cut is lower than every corresponding original cut.
-/
namespace LinkedPathMinor
variable {A : Type} {c : ℕ → A} {w : ℕ → ℕ} {V : Type} {G : SimpleGraph V} {k : ℕ}

def Fits (w : ℕ → ℕ) (c : ℕ → A) (p q : ℕ × ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ i, p.1 ≤ i → i < p.2 → q.1 ≤ f i ∧ f i < q.2 ∧ c (f i) = c i) ∧
    ∀ i j, p.1 ≤ i → i < j → j < p.2 →
      f i < f j ∧ ∀ z, f i < z → z ≤ f j → ∃ t, i < t ∧ t ≤ j ∧ w t ≤ w z

instance : IsPreorder (ℕ × ℕ) (Fits w c) where
  refl _ := ⟨id,fun _ h h' => ⟨h,h',rfl⟩,fun _ _ _ h _ => ⟨h,fun z a b => ⟨z,a,b,le_rfl⟩⟩⟩
  trans _ _ _ := by
    rintro ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨g ∘ f,fun i h t => let ⟨a,b,t⟩ := hf i h t; let ⟨a',b',t'⟩ := hg _ a b;
      ⟨a',b',t'.trans t⟩,fun i j h hij hj => ?_⟩
    obtain ⟨lt,low⟩ := ef i j h hij hj
    obtain ⟨lt',low'⟩ := eg _ _ (hf i h (hij.trans hj)).1 lt (hf j (h.trans hij.le) hj).2.1
    exact ⟨lt',fun z a b => let ⟨u,u1,u2,hu⟩ := low' z a b; let ⟨t,t1,t2,ht⟩ := low u u1 u2;
      ⟨t,t1,t2,ht.trans hu⟩⟩

def High (w : ℕ → ℕ) (d : ℕ) (p : ℕ × ℕ) : Prop :=
  ∀ z, p.1 < z → z < p.2 → d ≤ w z

def Blocks (w : ℕ → ℕ) (d : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 < p.2 ∧ High w d p}

inductive Parts (w : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil (a : ℕ) : Parts w d a a []
  | cons {a b e : ℕ} {l : List (ℕ × ℕ)} (ab : a < b) (be : b ≤ e)
      (cut : b < e → w b = d) (tail : Parts w d b e l) :
      Parts w d a e ((a,b)::l)

-- Matches of consecutive pieces paste together across a cut of height d,
-- since every target cut in between has height at least d.
theorem fit_lists {l r : List (ℕ × ℕ)} {d a e i k : ℕ}
    (rel : List.SublistForall₂ (Fits w c) l r) (hl : Parts w d a e l) (hr : Parts w d i k r)
    (hh : High w d (i,k)) : Fits w c (a,e) (i,k) := by
  induction rel generalizing a i with
  | nil =>
    cases hl
    exact ⟨id,by omega,by omega⟩
  | cons h _ ih =>
    cases hl with
    | @cons _ b _ _ _ _ cut tail =>
      cases hr with
      | cons ij jk _ rest =>
        obtain ⟨f,hf,ef⟩ := h
        obtain ⟨g,hg,eg⟩ := ih tail rest fun z hz => hh z (ij.trans hz)
        refine ⟨fun x => if x < b then f x else g x,fun x hx hx' => ?_,fun x y hx hxy hy => ?_⟩
        · dsimp only
          split_ifs with t
          · have := hf x hx t
            exact ⟨this.1,by omega,this.2.2⟩
          · have := hg x (not_lt.1 t) hx'
            exact ⟨by omega,this.2⟩
        · dsimp only
          split_ifs with tx ty ty
          · exact ef x y hx hxy ty
          · have := hf x hx tx
            have := hg y (not_lt.1 ty) hy
            exact ⟨by omega,fun z _ _ =>
              ⟨b,tx,by omega,(cut (by omega)).trans_le (hh z (by omega) (by omega))⟩⟩
          · omega
          · exact eg x y (not_lt.1 tx) hxy hy
  | cons_right _ ih =>
    cases hr with
    | cons ij _ _ rest =>
      obtain ⟨f,hf,ef⟩ := ih hl rest fun z hz => hh z (ij.trans hz)
      exact ⟨f,fun x a b => (hf x a b).imp_left ij.le.trans,ef⟩

-- Split at each internal cut of height d. The resulting pieces
-- have all their internal cuts of height at least d+1.
theorem divide (w : ℕ → ℕ) (d a e : ℕ) (ha : a < e) (h : High w d (a,e)) :
    ∃ l, Parts w d a e l ∧ ∀ x ∈ l, x ∈ Blocks w (d+1) := by
  by_cases hn : ∃ b, a < b ∧ b < e ∧ w b = d
  · obtain ⟨hb,hbe,hw⟩ := Nat.find_spec hn
    obtain ⟨l,hl,hh⟩ := divide w d _ e hbe fun z hz => h z (hb.trans hz)
    exact ⟨_,.cons hb hbe.le (fun _ => hw) hl,List.forall_mem_cons.2 ⟨⟨hb,fun z hz hz' =>
      (h z hz (hz'.trans hbe)).lt_of_ne' fun he => Nat.find_min hn hz' ⟨hz,hz'.trans hbe,he⟩⟩,hh⟩⟩
  · exact ⟨_,.cons ha le_rfl (by omega) (.nil e),List.forall_mem_singleton.2
      ⟨ha,fun z hz hz' => (h z hz hz').lt_of_ne' fun he => hn ⟨z,hz,hz',he⟩⟩⟩

theorem finite_height [Finite A] (c : ℕ → A) (w : ℕ → ℕ) {k : ℕ} (hw : ∀ i, w i ≤ k)
    (n d : ℕ) (h : k < d+n) : (Blocks w d).PartiallyWellOrderedOn (Fits w c) := by
  induction n generalizing d <;> intro f
  · obtain ⟨i,j,hij,he⟩ := Finite.wellQuasiOrdered Eq fun i => c (f i).1.1
    have := (f i).2.2 ((f i).1.1+1)
    have := hw ((f i).1.1+1)
    refine ⟨i,j,hij,fun _ => (f j).1.1,fun l _ _ => ⟨le_rfl,(f j).2.1,?_⟩,by omega⟩
    obtain rfl : l = (f i).1.1 := by omega
    exact he.symm
  · rename_i ih
    choose l part big using fun i => divide w d _ _ (f i).2.1 (f i).2.2
    obtain ⟨i,j,hij,he⟩ :=
      ((ih (d+1) (by omega)).partiallyWellOrderedOn_sublistForall₂ (Fits w c)).exists_lt big
    exact ⟨i,j,hij,fit_lists he (part i) (part j) (f j).2.2⟩

def Low (w : ℕ → ℕ) (e : ℕ) : Prop := ∀ j, e ≤ j → w e ≤ w j

theorem later_cut (w : ℕ → ℕ) (i : ℕ) : ∃ e, i < e ∧ Low w e :=
  have h := Function.argminOn_mem w _ (Set.nonempty_Ioi (a := i))
  ⟨_,h,fun _ hj => Function.argminOn_le w (Set.Ioi i) (hj.trans_lt' h)⟩

def Link (w : ℕ → ℕ) (i x y : ℕ) : Prop :=
  x < y ∧ ∀ z, x < z → z ≤ y → w (i+1) ≤ w z

-- A finite continuation stopping at a cut lowest on its entire tail.
def Can (w : ℕ → ℕ) (c : ℕ → A) (i x : ℕ) : Prop :=
  i ≤ x ∧ ∃ e, i < e ∧ Low w e ∧ ∃ f : ℕ → ℕ, f i = x ∧
    (∀ j, i ≤ j → j < e → c (f j) = c j) ∧
    ∀ j, i ≤ j → j+1 < e → Link w j (f j) (f (j+1))

-- Late intervals ending at a lowest cut have arbitrarily late matches.
theorem select [Finite A] (c : ℕ → A) (w : ℕ → ℕ) {k : ℕ} (hw : ∀ i, w i ≤ k) :
    ∃ a : ℕ, ∀ M : ℕ, ∃ g : ℕ → ℕ, StrictMono g ∧
      (∀ i, c (g i) = c i) ∧ (∀ i, Link w i (g i) (g (i+1))) ∧
      ∀ i, g i < a ∨ M ≤ g i := by
  choose e he low using later_cut w
  obtain ⟨b,hb⟩ := OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.eventual_domination
    (fun i j => Fits w c (i,e i) (j,e j)) fun f _ =>
      (finite_height c w hw (k+1) 0 (by omega)).exists_lt (f := fun n => (f n,e (f n)))
        fun _ => ⟨he _,fun _ _ _ => Nat.zero_le _⟩
  have many : ∀ i, b ≤ i → ∀ N, ∃ x, N ≤ x ∧ Can w c i x := by
    intro i hi N
    obtain ⟨q,hq,f,t,edge⟩ := hb i hi (max N i)
    have := (t i le_rfl (he i)).1
    refine ⟨f i,by omega,by omega,e i,he i,low i,f,rfl,fun j u v => (t j u v).2.2,fun j u v => ?_⟩
    obtain ⟨s,r⟩ := edge j (j+1) u (by omega) v
    exact ⟨s,fun z hz h' => by obtain ⟨l,_,_,l3⟩ := r z hz h'; rwa [show l=j+1 by omega] at l3⟩
  have hb' := he b
  refine ⟨e b,fun M => ?_⟩
  let ok (i x : ℕ) := i < e b ∧ x = i ∨ e b ≤ i ∧ M ≤ x ∧ Can w c i x
  have extend : ∀ i x, ok i x → ∃ y, ok (i+1) y ∧ Link w i x y := by
    intro i x h
    have J (h0 : i ≤ x) (h1 : e b ≤ i+1) (l : Low w (i+1)) : ∃ y, ok (i+1) y ∧ Link w i x y := by
      obtain ⟨y,hy,t⟩ := many (i+1) (by omega) (max M (x+1))
      exact ⟨y,Or.inr ⟨h1,by omega,t⟩,by omega,fun z _ _ => l z (by omega)⟩
    rcases h with ⟨hi,hx⟩ | ⟨hi,hM,ix,E,s,lo,f,fx,t,edge⟩
    · by_cases s : i+1 < e b
      · exact ⟨i+1,Or.inl ⟨s,rfl⟩,by omega,fun z _ _ => by rw [show z=i+1 by omega]⟩
      exact J (by omega) (by omega) (by rw [show i+1 = e b by omega]; exact low b)
    by_cases s' : i+1 < E
    · have u := fx ▸ edge i le_rfl s'
      have := u.1
      exact ⟨f (i+1),Or.inr ⟨by omega,by omega,by omega,E,s',lo,f,rfl,
        fun j h => t j (by omega),fun j h => edge j (by omega)⟩,u⟩
    exact J ix (by omega) (by rw [show i+1 = E by omega]; exact lo)
  choose! step good using extend
  let g : ℕ → ℕ := Nat.rec 0 step
  have hg (i : ℕ) : ok i (g i) := by
    induction i with
    | zero => exact Or.inl ⟨by omega,rfl⟩
    | succ i ih => exact (good i (g i) ih).1
  have edges (i : ℕ) : Link w i (g i) (g (i+1)) := (good i (g i) (hg i)).2
  refine ⟨g,strictMono_nat_of_lt_succ fun i => (edges i).1,fun i => ?_,edges,fun i => ?_⟩ <;>
    rcases hg i with ⟨_,h⟩ | ⟨_,_,_,E,hE,_,f,fx,t,_⟩
  · rw [h]
  · exact fx ▸ t i le_rfl hE
  all_goals omega

-- All the parameters are taken directly from the ordered-linkage hypothesis.
structure Bags (G : SimpleGraph V) (k : ℕ) where
  b : ℕ → Set V
  w : ℕ → ℕ
  s : ℕ → V → Fin k
  r : ℕ → V → Fin k
  cover : ∀ x, ∃ i, x ∈ b i
  between : ∀ i j l, i ≤ j → j ≤ l → ∀ x ∈ b i, x ∈ b l → x ∈ b j
  edge : ∀ x y, G.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i
  slots : ∀ i, Set.InjOn (s i) (b i)
  ranks : ∀ i, Set.InjOn (r (i+1)) (b i ∩ b (i+1))
  height : ∀ i, w i ≤ k
  paths : ∀ i j, i < j → w (i+1) = w j → (∀ z, i < z → z ≤ j → w j ≤ w z) →
    ∃ L : Fin k → Set V, (Pairwise fun a d => Disjoint (L a) (L d)) ∧
      ∀ x ∈ b i, x ∈ b (i+1) → ∀ y ∈ b j, y ∈ b (j-1) → r (i+1) x = r j y →
        x ∈ L (r (i+1) x) ∧ y ∈ L (r (i+1) x) ∧
        (G.induce (L (r (i+1) x))).Connected ∧
        ∀ z ∈ L (r (i+1) x), ∀ t, z ∈ b t → (t ≤ i → z = x) ∧ (j ≤ t → z = y)

namespace Bags
variable (D : Bags G k)

-- Some vertex has its whole interval of bags in a finite window
-- starting at or after a. Otherwise k+1 fresh vertices persist together.
theorem window [Infinite V] (a : ℕ) :
    ∃ v : V, ∃ M : ℕ, ∀ j, j < a ∨ M ≤ j → v ∉ D.b j := by
  by_contra! h
  obtain ⟨t,ht,hc⟩ := (Set.Finite.infinite_compl ((Set.finite_Iio a).biUnion fun i _ =>
    Set.Finite.of_injOn (Set.mapsTo_univ _ _) (D.slots i) Set.finite_univ)).exists_subset_card_eq (k+1)
  choose s hs using D.cover
  have all : (t : Set V) ⊆ D.b (t.sup s) := fun x hx => by
    obtain ⟨j,hj|hj,hm⟩ := h x (t.sup s)
    · exact (ht hx (Set.mem_biUnion hj hm)).elim
    · exact D.between _ _ _ (Finset.le_sup hx) hj _ (hs x) hm
  have := Finset.card_le_card_of_injOn (t := .univ) _ (fun _ _ => by simp) ((D.slots _).mono all)
  simp [hc] at this

-- Keep both separator ranks, both membership bits, the edge list
-- in slot coordinates, and both adjacent cut heights.
def color (i : ℕ) :
    Set.Iic k × Set.Iic k × Set (Fin k × Fin k × Fin k × Prop × Prop) × Set (Fin k × Fin k) :=
  (⟨D.w i,D.height i⟩,⟨D.w (i+1),D.height (i+1)⟩,
   {t | ∃ x ∈ D.b i, (D.s i x,D.r i x,D.r (i+1) x,x ∈ D.b (i-1),x ∈ D.b (i+1)) = t},
   {a | ∃ x ∈ D.b i, ∃ y ∈ D.b i, G.Adj x y ∧ (D.s i x,D.s i y) = a})

theorem same {i j : ℕ} (e : D.color j = D.color i) {x : V} (hx : x ∈ D.b i) :
    ∃ y ∈ D.b j, D.s j y = D.s i x ∧ D.r j y = D.r i x ∧ D.r (j+1) y = D.r (i+1) x ∧
      (y ∈ D.b (j-1) ↔ x ∈ D.b (i-1)) ∧ (y ∈ D.b (j+1) ↔ x ∈ D.b (i+1)) := by
  obtain ⟨y,hy,t⟩ : (D.s i x,D.r i x,D.r (i+1) x,x ∈ D.b (i-1),x ∈ D.b (i+1)) ∈
      (D.color j).2.2.1 := e ▸ ⟨x,hx,rfl⟩
  exact ⟨y,hy,by simpa using t⟩

end Bags

-- p i x is the copy of x in bag g(i), and L i x connects it
-- to the next copy whenever x occurs in both consecutive bags.
structure Route (D : Bags G k) where
  g : ℕ → ℕ
  p : ℕ → V → V
  L : ℕ → V → Set V
  v : V
  sm : StrictMono g
  omitted : ∀ i, v ∉ D.b (g i)
  loc : ∀ i x, x ∈ D.b i → p i x ∈ D.b (g i)
  inj : ∀ i, Set.InjOn (p i) (D.b i)
  next : ∀ i x, x ∈ D.b i → p i x ∈ D.b (g i+1) → x ∈ D.b (i+1)
  edge : ∀ i x y, x ∈ D.b i → y ∈ D.b i → G.Adj x y → G.Adj (p i x) (p i y)
  lanes : ∀ i x y, x ∈ D.b i ∩ D.b (i+1) → y ∈ D.b i ∩ D.b (i+1) → x ≠ y →
    Disjoint (L i x) (L i y)
  path : ∀ i x, x ∈ D.b i ∩ D.b (i+1) →
    p i x ∈ L i x ∧ p (i+1) x ∈ L i x ∧ (G.induce (L i x)).Connected ∧
    ∀ z ∈ L i x, ∀ t, z ∈ D.b t → (t ≤ g i → z = p i x) ∧ (g (i+1) ≤ t → z = p (i+1) x)

theorem Bags.route [Infinite V] (D : Bags G k) : Nonempty (Route D) := by
  obtain ⟨a,ha⟩ := select D.color D.w D.height
  obtain ⟨v,M,hv⟩ := D.window a
  obtain ⟨g,sm,hc,links,miss⟩ := ha M
  choose! p mem slot left right prev next using fun i x hx => D.same (hc i) (x:=x) hx
  have wh (i : ℕ) : D.w (g i+1) = D.w (i+1) := congrArg (·.2.1.1) (hc i)
  have wh' (i : ℕ) : D.w (g i) = D.w i := congrArg (·.1.1) (hc i)
  choose L disjoint good using fun i =>
    D.paths (g i) (g (i+1)) (links i).1 (by rw [wh,wh']) (wh' (i+1) ▸ (links i).2)
  refine ⟨⟨g,p,fun i x => L i (D.r (i+1) x),v,sm,fun i => hv _ (miss i),mem,
    fun i x hx y hy e => D.slots i hx hy (by rw [← slot i x hx,e,slot i y hy]),
    fun i x hx => (next i x hx).1,fun i x y hx hy xy => ?_,
    fun i x y hx hy hne => disjoint i fun e => hne (D.ranks i hx hy e),
    fun i x hx => right i x hx.1 ▸ good i _ (mem i x hx.1) ((next i x hx.1).2 hx.2) _
      (mem (i+1) x hx.2) ((prev (i+1) x hx.2).2 hx.1)
      ((right i x hx.1).trans (left (i+1) x hx.2).symm)⟩⟩
  obtain ⟨u,hu,v,hv,h,e⟩ : (D.s i x,D.s i y) ∈ (D.color (g i)).2.2.2 :=
    hc i ▸ ⟨x,hx,y,hy,xy,rfl⟩
  obtain ⟨p',q⟩ := Prod.mk.inj e
  rwa [D.slots _ (mem i x hx) hu ((slot i x hx).trans p'.symm),
    D.slots _ (mem i y hy) hv ((slot i y hy).trans q.symm)]

namespace Route
variable {D : Bags G k} (R : Route D) {i j : ℕ} {x y z : V}

def branch (x : V) : Set V :=
  {z | (∃ i, x ∈ D.b i ∧ z = R.p i x) ∨ ∃ i, x ∈ D.b i ∩ D.b (i+1) ∧ z ∈ R.L i x}

-- A copied vertex still present in a later selected bag carries the
-- same original vertex there. Intervals give all intermediate bags,
-- and the linkage can meet its far boundary only at its endpoint.
theorem carry (ij : i ≤ j) (hx : x ∈ D.b i) :
    R.p i x ∈ D.b (R.g j) → x ∈ D.b j ∧ R.p j x = R.p i x := by
  induction j, ij using Nat.le_induction with
  | base => exact fun _ => ⟨hx,rfl⟩
  | succ j ij ih =>
    intro h
    have h' := D.between _ _ _ (R.sm.monotone ij) (R.sm.monotone j.le_succ) _ (R.loc i x hx) h
    obtain ⟨hj,e⟩ := ih h'
    have nh := R.next j x hj (e ▸ D.between _ _ _ (Nat.le_succ _) (R.sm j.lt_succ_self) _ h' h)
    have link := R.path j x ⟨hj,nh⟩
    exact ⟨nh,((link.2.2.2 _ (e ▸ link.1) _ h).2 le_rfl).symm⟩

theorem point_point (hx : x ∈ D.b i) (hy : y ∈ D.b j) (e : R.p i x = R.p j y) :
    x = y := by
  rcases le_total i j with ij | ji
  · obtain ⟨h,t⟩ := R.carry ij hx (e ▸ R.loc j y hy)
    exact R.inj j h hy (t.trans e)
  · obtain ⟨h,t⟩ := R.carry ji hy (e ▸ R.loc i x hx)
    exact R.inj i hx h (e.trans t.symm)

theorem link_point (hx : x ∈ D.b i ∩ D.b (i+1)) (hy : y ∈ D.b j)
    (h : R.p j y ∈ R.L i x) : x = y := by
  have t := (R.path i x hx).2.2.2 _ h _ (R.loc j y hy)
  rcases le_or_gt j i with ji | ij
  · exact R.point_point hx.1 hy (t.1 (R.sm.monotone ji)).symm
  · exact R.point_point hx.2 hy (t.2 (R.sm.monotone ij)).symm

theorem link_link_le (ij : i < j) (hx : x ∈ D.b i ∩ D.b (i+1))
    (hy : y ∈ D.b j ∩ D.b (j+1)) (a : z ∈ R.L i x) (b : z ∈ R.L j y) : x = y := by
  obtain ⟨t,ht⟩ := D.cover z
  rcases le_total t (R.g j) with hh | hh
  · exact R.link_point hx hy.1 (((R.path j y hy).2.2.2 z b t ht).1 hh ▸ a)
  · exact (R.link_point hy hx.2
      (((R.path i x hx).2.2.2 z a t ht).2 ((R.sm.monotone ij).trans hh) ▸ b)).symm

theorem disjoint : Pairwise fun x y => Disjoint (R.branch x) (R.branch y) := by
  intro x y ne
  refine Set.disjoint_left.2 fun z a b => ne ?_
  rcases a with ⟨i,hx,rfl⟩ | ⟨i,hx,t⟩ <;> rcases b with ⟨j,hy,e⟩ | ⟨j,hy,t'⟩
  · exact R.point_point hx hy e
  · exact (R.link_point hy hx t').symm
  · exact R.link_point hx hy (e ▸ t)
  · rcases lt_trichotomy i j with ij | rfl | ji
    · exact R.link_link_le ij hx hy t t'
    · exact (Set.disjoint_left.1 (R.lanes i x y hx hy ne) t t').elim
    · exact (R.link_link_le ji hy hx t' t).symm

def point (h : x ∈ D.b i) : R.branch x := ⟨R.p i x,Or.inl ⟨i,h,rfl⟩⟩

theorem reach_link (hx : x ∈ D.b i ∩ D.b (i+1)) (h : z ∈ R.L i x) :
    (G.induce (R.branch x)).Reachable (R.point hx.1) ⟨z,Or.inr ⟨i,hx,h⟩⟩ :=
  have t := R.path i x hx
  (t.2.2.1.preconnected ⟨_,t.1⟩ ⟨z,h⟩).map
    (G.induceHomOfLE (show R.L i x ⊆ R.branch x from fun _ h => Or.inr ⟨i,hx,h⟩)).toHom

theorem along (ij : i ≤ j) (hx : x ∈ D.b i) (hy : x ∈ D.b j) :
    (G.induce (R.branch x)).Reachable (R.point hx) (R.point hy) := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j ij ih =>
    have h := D.between _ _ _ ij j.le_succ x hx hy
    exact (ih h).trans (R.reach_link ⟨h,hy⟩ (R.path j x ⟨h,hy⟩).2.1)

-- Every point of a branch is reached from the copy in the first bag of x.
theorem connected (x : V) : (G.induce (R.branch x)).Connected := by
  classical
  have hi := Nat.find_spec (D.cover x)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨R.point hi,?_⟩
  rintro ⟨z,⟨j,hj,rfl⟩ | ⟨j,hj,t⟩⟩
  · exact R.along (Nat.find_min' _ hj) hi hj
  · exact (R.along (Nat.find_min' _ hj.1) hi hj.1).trans (R.reach_link hj t)

end Route
end LinkedPathMinor

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3.H1 := by
  rintro V _ G ⟨k,b,w,s,r,cover,between,edge,slots,ranks,height,paths⟩
  let D : LinkedPathMinor.Bags G k := ⟨b,w,s,r,cover,between,edge,slots,ranks,height,paths⟩
  obtain ⟨R⟩ := D.route
  refine ⟨R.branch,⟨R.connected,R.disjoint,fun x y xy => ?_⟩,?_⟩
  · obtain ⟨i,hx,hy⟩ := edge x y xy
    exact ⟨_,Or.inl ⟨i,hx,rfl⟩,_,Or.inl ⟨i,hy,rfl⟩,R.edge i x y hx hy xy⟩
  -- Either the skipped vertex is unused or it lies on a branch
  -- together with the copy of that branch's vertex in a selected bag.
  by_cases h : ∃ x, R.v ∈ R.branch x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨i,hi⟩ := cover x
    exact Or.inr (Or.inl ⟨x,R.v,hx,R.p i x,Or.inl ⟨i,hi,rfl⟩,fun e => R.omitted i (e ▸ R.loc i x hi)⟩)
  · exact Or.inl ⟨R.v,not_exists.1 h⟩
