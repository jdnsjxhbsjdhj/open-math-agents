import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2

-- Reduction UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R2.H1.R2 of step UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight.R2.H1
-- Credit: @marksbuild

/-!
# The three-pair boundary in a minimum Frankl counterexample

H1 of the tightness reduction by perturbedmuffin, PR 121002.
The original variant is the cardinality part of K. Roos, NAW 2023,
Conjecture 3. Here we address only the empty-row step. In fact
franklEquiv proves that this step is equivalent to Frankl's whole
union-closed conjecture for families of finite sets of natural numbers.

An empty-set-free counterexample is minimized first in the number of
rows n, then in the size of its support. Call columns of frequency n/2
critical and rows not expressible as a union of two other rows generators.
Deleting one or two generators proves n even and leaves a critical column
outside any two. A pair of generators with maximum critical coverage then
forces a private critical column in each of the three generators whenever
a third adds a critical column. Compare C. Tian, arXiv:2608.25147, on
critical covers and the matching deficit in coordinate deletion.

For a column i, record the lower endpoints E of the pairs differing only
at i. There are no singleton rows, so deleting i and merging duplicates
must create a strict majority j. If e of the pairs have j in their lower
endpoints, projection gives |E| > 2e + n - 2f(j). Also e is positive.
Indeed j occurs in a row avoiding i by the half bound for i, and we can
adjoin this row to any i-pair. Thus every column has at least three pairs.

The boundary case |E|=3 has additional structure. Every new majority
is critical in the original family and occurs in just one pair. Deleting
a generator meeting a new majority from the projection forces another
new majority. The three lower endpoints form a chain R < S < T. On rows
Y avoiding i both new majorities detect exactly R union Y = T, and all
other such rows lie inside S. A generator avoiding i therefore contains
both. It follows that at least four columns must be critical.

The two remaining cases ask to exclude this boundary configuration and
the regime with four or more pairs in every direction. Both retain the
critical cover and projection constraints. Neither case is assumed as
a fact. The reverse implication is proved in necessary.
-/

namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H1_R2

section
open Finset

/-- Minimize first rows, then columns. Any resulting family still
has no empty row. All its nonempty proper subfamilies closed under
union must have a strict majority. -/
theorem minimalFamily (F : Finset (Finset ℕ)) (hf : F.Nonempty) (ze : ∅ ∉ F)
    (hu : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hc : ∀ i, 2 * (F.filter (fun X => i ∈ X)).card ≤ F.card) :
    ∃ A : Finset (Finset ℕ), A.Nonempty ∧ ∅ ∉ A ∧
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
      (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) ∧
      ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card := by
  classical
  let P (A : Finset (Finset ℕ)) := A.Nonempty ∧ ∅ ∉ A ∧
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧
    (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
  have ex₁ : ∃ n : ℕ, ∃ A, P A ∧ A.card=n := ⟨_,F,⟨hf,ze,hu,hc⟩,rfl⟩
  have ex₂ : ∃ m : ℕ, ∃ A, P A ∧ A.card=Nat.find ex₁ ∧ (A.biUnion id).card=m := by
    obtain ⟨A,h,t⟩ := Nat.find_spec ex₁
    exact ⟨_,A,h,t,rfl⟩
  obtain ⟨A,⟨h,z,u,c⟩,ha,hd⟩ := Nat.find_spec ex₂
  refine ⟨A,h,z,u,c,?_⟩
  intro B b y v l
  by_contra! r
  have p : P B := ⟨b,y,v,r⟩
  have f := Nat.find_min' ex₁ (show ∃ X, P X ∧ X.card=B.card from ⟨B,p,rfl⟩)
  have e : B.card=Nat.find ex₁ := by omega
  have g := Nat.find_min' ex₂ (show ∃ X, P X ∧ X.card=Nat.find ex₁ ∧
    (X.biUnion id).card=(B.biUnion id).card from ⟨B,p,e,rfl⟩)
  omega

end

section
open Finset

/-- Count a projection with the discarded duplicates recorded as
lower endpoints of pairs. -/
theorem projectCard (A : Finset (Finset ℕ)) (i : ℕ) :
    (A.image (fun X => X.erase i)).card + (A.filter (fun X => i ∉ X ∧ insert i X ∈ A)).card = A.card := by
  let L := A.filter (fun X => i ∉ X)
  let H := A.filter (fun X => i ∈ X)
  let U := H.image (fun X => X.erase i)
  have f : (A.image (fun X => X.erase i))=L ∪ U := by
    ext X
    constructor
    · rintro h
      obtain ⟨Y,y,rfl⟩ := mem_image.mp h
      by_cases p : i ∈ Y
      · exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨y,p⟩)))
      · rw [erase_eq_of_notMem p]
        exact mem_union.mpr (.inl (mem_filter.mpr ⟨y,p⟩))
    · intro h
      rcases mem_union.mp h with l|r
      · obtain ⟨y,p⟩ := mem_filter.mp l
        exact mem_image.mpr ⟨X,y,erase_eq_of_notMem p⟩
      · obtain ⟨Y,y,rfl⟩ := mem_image.mp r
        exact mem_image.mpr ⟨Y,(mem_filter.mp y).1,rfl⟩
  have g : (A.filter (fun X => i ∉ X ∧ insert i X ∈ A))=L ∩ U := by
    ext X
    constructor
    · intro h
      obtain ⟨x,p,t⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨x,p⟩,mem_image.mpr
        ⟨insert i X,mem_filter.mpr ⟨t,mem_insert_self _ _⟩,erase_insert p⟩⟩
    · intro h
      obtain ⟨hl,hr⟩ := mem_inter.mp h
      obtain ⟨x,p⟩ := mem_filter.mp hl
      obtain ⟨Y,y,e⟩ := mem_image.mp hr
      obtain ⟨y',q⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨x,p,by rw [←e,insert_erase q]; exact y'⟩
  have k : U.card=H.card := by
    apply card_image_of_injOn
    intro X hx Y hy e
    have q := congrArg (insert i) e
    simpa only [insert_erase (mem_filter.mp hx).2,insert_erase (mem_filter.mp hy).2] using q
  rw [f,g,card_union_add_card_inter,k,add_comm]
  exact card_filter_add_card_filter_not _

theorem projectColumn (A : Finset (Finset ℕ)) {i j : ℕ} (h : j≠i) :
    ((A.image (fun X => X.erase i)).filter (fun X => j ∈ X)).card +
      ((A.filter (fun X => i ∉ X ∧ insert i X ∈ A)).filter (fun X => j ∈ X)).card =
        (A.filter (fun X => j ∈ X)).card := by
  rw [← projectCard (A.filter (fun X => j ∈ X)) i]
  congr 2
  · ext X
    constructor
    · intro t
      obtain ⟨b,w⟩ := mem_filter.mp t
      obtain ⟨Y,y,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨y,(mem_erase.mp w).2⟩,rfl⟩
    · intro t
      obtain ⟨Y,y,rfl⟩ := mem_image.mp t
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp y).1,mem_erase.mpr ⟨h,(mem_filter.mp y).2⟩⟩
  · ext X
    simp only [mem_filter,mem_insert,h,false_or]
    tauto

end

section
open Finset

theorem noSingleton {A : Finset (Finset ℕ)} (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (i : ℕ) : {i} ∉ A := by
  intro hi
  let L := A.filter (fun X => i ∉ X)
  let H := A.filter (fun X => i ∈ X)
  have f : L.card ≤ (H.erase {i}).card := by
    apply card_le_card_of_injOn (fun X => insert i X)
    · intro X h
      obtain ⟨x,p⟩ := mem_filter.mp h
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨by simpa using u _ hi _ x,mem_insert_self _ _⟩⟩
      intro e
      have g := congrArg (fun S : Finset ℕ => S.erase i) e
      have t : X=∅ := by simpa [p] using g
      exact z (t ▸ x)
    · intro X h Y k e
      have g := congrArg (fun S : Finset ℕ => S.erase i) e
      simpa [(mem_filter.mp h).2,(mem_filter.mp k).2] using g
  have t : {i} ∈ H := mem_filter.mpr ⟨hi,mem_singleton_self _⟩
  rw [card_erase_of_mem t] at f
  have hp := card_pos.mpr (show H.Nonempty from ⟨_,t⟩)
  have l : H.card+L.card=A.card := card_filter_add_card_filter_not _
  have g : 2*H.card≤A.card := c i
  omega

theorem projectionFacts {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (i : ℕ) :
    let P := A.image (fun X => X.erase i)
    P.Nonempty ∧ ∅ ∉ P ∧ (∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P) ∧
      P.biUnion id ⊆ (A.biUnion id).erase i := by
  let P := A.image (fun X => X.erase i)
  have p : P.Nonempty := a.image _
  have e : ∅ ∉ P := by
    intro h
    obtain ⟨X,x,hx⟩ := mem_image.mp h
    by_cases q : i ∈ X
    · have h' := (erase_eq_iff_eq_insert q (notMem_empty _)).mp hx
      rw [h'] at x; exact noSingleton z u c i x
    · rw [erase_eq_of_notMem q] at hx
      exact z (hx ▸ x)
  have pu : ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P := by
    intro X x Y y
    obtain ⟨R,r,rfl⟩ := mem_image.mp x
    obtain ⟨S,s,rfl⟩ := mem_image.mp y
    exact mem_image.mpr ⟨R ∪ S,u _ r _ s,erase_union_distrib _ _ _⟩
  have sub : P.biUnion id ⊆ (A.biUnion id).erase i := by
    intro k hk
    obtain ⟨X,x,q⟩ := mem_biUnion.mp hk
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    obtain ⟨g,f⟩ := mem_erase.mp q
    exact mem_erase.mpr ⟨g,mem_biUnion.mpr ⟨Y,y,f⟩⟩
  exact ⟨p,e,pu,sub⟩

/-- Each column deletion must create a majority. The witnessing column
also occurs in the paired rows. Hence the strict inequality controls
the number of paired rows by a positive lower bound. -/
theorem projectWitness {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (i j : ℕ)
    (hj : let P := A.image (fun X => X.erase i)
          P.card < 2*(P.filter (fun X => j ∈ X)).card) :
    let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
    j ∈ A.biUnion id ∧ j≠i ∧ 0 < (E.filter (fun X => j ∈ X)).card ∧
      A.card + 2 * (E.filter (fun X => j ∈ X)).card <
        2 * (A.filter (fun X => j ∈ X)).card + E.card := by
  let P := A.image (fun X => X.erase i)
  let L := A.filter (fun X => i ∉ X)
  let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  have sub := (projectionFacts a z u c i).2.2.2
  have pc : P.card + E.card=A.card := projectCard A i
  change P.card < 2*(P.filter (fun X => j ∈ X)).card at hj
  have jP : j ∈ P.biUnion id := by
    obtain ⟨X,x⟩ := card_pos.mp (show 0<(P.filter (fun X => j ∈ X)).card by omega)
    exact mem_biUnion.mpr ⟨X,mem_filter.mp x⟩
  obtain ⟨ji,jA⟩ := mem_erase.mp (sub jP)
  have jc : (P.filter (fun X => j ∈ X)).card+(E.filter (fun X => j ∈ X)).card =
      (A.filter (fun X => j ∈ X)).card := projectColumn A ji
  have diff : A.card + 2*(E.filter (fun X => j ∈ X)).card <
      2*(A.filter (fun X => j ∈ X)).card+E.card := by omega
  refine ⟨jA,ji,?_,diff⟩
  have ci := c i
  have cj := c j
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨xa,xi,xp⟩ := mem_filter.mp x
  have f : (A.filter (fun Y => i ∈ Y)).card+L.card=A.card :=
    card_filter_add_card_filter_not _
  obtain ⟨Y,y,q⟩ : ∃ Y ∈ L, j ∈ Y := by
    by_contra! h
    have d : L ⊆ P.filter (fun Y => j ∉ Y) := by
      intro Y y
      obtain ⟨ya,yi⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨mem_image.mpr ⟨Y,ya,erase_eq_of_notMem yi⟩,h Y y⟩
    have := card_le_card d
    have v := card_filter_add_card_filter_not (s:=P) (fun Y => j ∈ Y)
    omega
  obtain ⟨ya,yi⟩ := mem_filter.mp y
  refine card_pos.mpr ⟨X ∪ Y,mem_filter.mpr ⟨mem_filter.mpr
    ⟨u _ xa _ ya,by simp [xi,yi],?_⟩,mem_union_right _ q⟩⟩
  rw [←insert_union]
  exact u _ xp _ ya

theorem deletion {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card) (i : ℕ) (hi : i ∈ A.biUnion id) :
    let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
      ∃ j ∈ A.biUnion id, j≠i ∧ 0 < (E.filter (fun X => j ∈ X)).card ∧
        A.card + 2 * (E.filter (fun X => j ∈ X)).card <
          2 * (A.filter (fun X => j ∈ X)).card + E.card := by
  let P := A.image (fun X => X.erase i)
  let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  obtain ⟨p,e,pu,sub⟩ := projectionFacts a z u c i
  have pc : P.card + E.card=A.card := projectCard A i
  have less : (P.biUnion id).card < (A.biUnion id).card :=
    lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem hi)
  obtain ⟨j,hj⟩ := small P p e pu (.inr ⟨by omega,less⟩)
  exact ⟨j,projectWitness a z u c i j hj⟩

end

section
open Finset

/-- Each column hits a generator, by minimizing the size of a row
containing that column. -/
theorem hit {A : Finset (Finset ℕ)} {i : ℕ} (h : i ∈ A.biUnion id) :
    ∃ R ∈ A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R), i ∈ R := by
  classical
  obtain ⟨X,x,p⟩ := mem_biUnion.mp h
  obtain ⟨R,r,m⟩ := exists_min_image (A.filter (fun Y => i ∈ Y)) card
    (show (A.filter (fun Y => i ∈ Y)).Nonempty from ⟨X,mem_filter.mpr ⟨x,p⟩⟩)
  obtain ⟨ra,q⟩ := mem_filter.mp r
  refine ⟨R,mem_filter.mpr ⟨ra,?_⟩,q⟩
  intro S s T t eq
  rw [←eq] at q
  rcases mem_union.mp q with l|l
  · exact .inl (eq_of_subset_of_card_le (eq ▸ subset_union_left : S ⊆ R)
      (m S (mem_filter.mpr ⟨s,l⟩)))
  · exact .inr (eq_of_subset_of_card_le (eq ▸ subset_union_right : T ⊆ R)
      (m T (mem_filter.mpr ⟨t,l⟩)))

/-- Removing two generators, possibly the same one twice, leaves
a closed family. The new strict majority misses both. -/
theorem twoRemoved {A : Finset (Finset ℕ)}
    (z : ∅ ∉ A) (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card)
    (n : 3 ≤ A.card) {R S : Finset ℕ}
    (r : R ∈ A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)) (s : S ∈ A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)) :
    ∃ j ∈ A.biUnion id, j ∉ R ∧ j ∉ S ∧ A.card ≤ 2*(A.filter (fun X => j ∈ X)).card+1 ∧
      (R=S → 2*(A.filter (fun X => j ∈ X)).card=A.card) := by
  classical
  obtain ⟨ra,rm⟩ := mem_filter.mp r
  obtain ⟨sa,sm⟩ := mem_filter.mp s
  let B := (A.erase R).erase S
  have t : B.card < A.card :=
    lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem ra)
  have f : A.card ≤ B.card+2 := by
    have := card_erase_of_mem ra
    by_cases h : S ∈ A.erase R
    · have h' : B.card=(A.erase R).card-1 := card_erase_of_mem h
      omega
    · have h' : B=A.erase R := erase_eq_of_notMem h
      rw [h']; omega
  have sub : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have ub : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B := by
    intro X x Y y
    have xa := sub x
    have ya := sub y
    obtain ⟨xs,xr,_⟩ := And.imp_right mem_erase.mp (mem_erase.mp x)
    obtain ⟨ys,yr,_⟩ := And.imp_right mem_erase.mp (mem_erase.mp y)
    exact mem_erase.mpr ⟨fun h => (sm X xa Y ya h).elim xs ys,
      mem_erase.mpr ⟨fun h => (rm X xa Y ya h).elim xr yr,u X xa Y ya⟩⟩
  obtain ⟨j,h⟩ := small B (card_pos.mp (by omega)) (fun e => z (sub e)) ub (.inl t)
  let D := B.filter (fun X => j ∈ X)
  let F := A.filter (fun X => j ∈ X)
  have df : D ⊆ F := filter_subset_filter _ sub
  have df' := card_le_card df
  have hi : B.card<2*D.card := h
  have cj : 2*F.card≤A.card := c j
  have avoid (X : Finset ℕ) (x : X ∈ A) (o : X ∉ B) : j ∉ X := by
    intro jx
    have l := card_lt_card (show D ⊂ F from
      ⟨df,fun g => o (mem_filter.mp (g (mem_filter.mpr ⟨x,jx⟩))).1⟩)
    omega
  obtain ⟨X,x⟩ := card_pos.mp (show 0<F.card by omega)
  refine ⟨j,mem_biUnion.mpr ⟨X,mem_filter.mp x⟩,
    avoid R ra (by simp [B]),avoid S sa (by simp [B]),?_,?_⟩
  · change A.card ≤ 2*F.card+1
    omega
  · intro l
    have d : B.card=A.card-1 := by unfold B; rw [←l,erase_idem,card_erase_of_mem ra]
    change 2*F.card=A.card
    omega

end

section
open Finset

/-- Choose a pair of generators with maximum critical coverage. Any
third generator adding a new critical column has a private critical
column, and each of the first two retains one, even if the cover
is not inclusion-minimal. -/
theorem criticalTriple {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card)
    (n : 3 ≤ A.card) :
    let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    ∃ R ∈ G, ∃ S ∈ G, (∀ X ∈ G, ∀ Y ∈ G,
      ((X ∪ Y) ∩ C).card ≤ ((R ∪ S) ∩ C).card) ∧
      (∃ z ∈ C, z ∉ R ∪ S) ∧
      ∀ Z ∈ G, ∀ z ∈ C, z ∉ R ∪ S → z ∈ Z →
        (∃ x ∈ C, x ∈ R ∧ x ∉ S ∪ Z) ∧ (∃ y ∈ C, y ∈ S ∧ y ∉ R ∪ Z) := by
  classical
  let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
  let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
  obtain ⟨X,x⟩ := a
  obtain ⟨i,p⟩ := nonempty_iff_ne_empty.mpr (show X ≠ ∅ from fun l => z (l ▸ x))
  obtain ⟨T,t,_⟩ := hit (show i ∈ A.biUnion id from mem_biUnion.mpr ⟨X,x,p⟩)
  have eg : G.Nonempty := ⟨T,t⟩
  have ep : (G ×ˢ G).Nonempty := eg.product eg
  obtain ⟨⟨R,S⟩,rs,mm⟩ := exists_max_image (G ×ˢ G)
    (fun p => ((p.1 ∪ p.2) ∩ C).card) ep
  obtain ⟨r,s⟩ := mem_product.mp rs
  have m (U : Finset ℕ) (u : U ∈ G) (V : Finset ℕ) (v : V ∈ G) :
      ((U ∪ V) ∩ C).card ≤ ((R ∪ S) ∩ C).card :=
    mm (U,V) (mem_product.mpr ⟨u,v⟩)
  obtain ⟨k,_,_,_,_,hk⟩ := twoRemoved z u c small n r r
  have even := hk rfl
  obtain ⟨j,ju,jr,js,le,_⟩ := twoRemoved z u c small n r s
  have half : 2*(A.filter (fun Y => j ∈ Y)).card=A.card := by have := c j; omega
  refine ⟨R,r,S,s,m,⟨j,mem_filter.mpr ⟨ju,half⟩,by simp [jr,js]⟩,?_⟩
  intro Z hZ w hw nw wz
  have privateRow (P Q : Finset ℕ) (q : Q ∈ G) (eq : P ∪ Q=R ∪ S) :
      ∃ v ∈ C, v ∈ P ∧ v ∉ Q ∪ Z := by
    by_contra! h
    have d : (R ∪ S) ∩ C ⊂ (Q ∪ Z) ∩ C := by
      constructor
      · intro v hv
        obtain ⟨g,b⟩ := mem_inter.mp hv
        rw [←eq] at g
        rcases mem_union.mp g with l|l
        · exact mem_inter.mpr ⟨h v b l,b⟩
        · exact mem_inter.mpr ⟨mem_union_left _ l,b⟩
      · intro sub
        exact nw (mem_inter.mp (sub (mem_inter.mpr ⟨mem_union_right _ wz,hw⟩))).1
    exact (not_lt_of_ge (m Q q Z hZ)) (card_lt_card d)
  exact ⟨privateRow R S s rfl,privateRow S R r (union_comm _ _)⟩

end

section
open Finset

/-- If the lower endpoints split into two missing j and one containing
j, they are a chain. All rows missing both coordinates lie inside the
middle row. The others missing i have a common trace outside the bottom. -/
theorem narrow {A : Finset (Finset ℕ)}
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) {i j : ℕ}
    (E : Finset (Finset ℕ)) (he : E=A.filter (fun X => i ∉ X ∧ insert i X ∈ A))
    (n : E.card=3) (q : (E.filter (fun X => j ∈ X)).card=1)
    (c : 2*(A.filter (fun Y => j ∈ Y)).card=A.card) :
    ∃ R S T : Finset ℕ, E={R,S,T} ∧ R ⊂ S ∧ S ⊂ T ∧
        ∃ j ∈ T, j ∉ S ∧ 2*(A.filter (fun Y => j ∈ Y)).card=A.card ∧
          ∀ Y ∈ A, i ∉ Y → (j ∈ Y ↔ R ∪ Y=T) ∧ (j ∉ Y → Y ⊆ S) := by
  let L := E.filter (fun X => j ∉ X)
  let H := E.filter (fun X => j ∈ X)
  have f : H.card+L.card=E.card := card_filter_add_card_filter_not _
  have g : H.card=1 := q
  have p : L.card=2 := by omega
  obtain ⟨T,ht⟩ := card_eq_one.mp g
  have top : T ∈ H := ht.symm ▸ mem_singleton_self _
  obtain ⟨te,jt⟩ := mem_filter.mp top
  have aux (X : Finset ℕ) (x : X ∈ E) : X ∈ A ∧ i ∉ X ∧ insert i X ∈ A := by
    rw [he] at x
    exact mem_filter.mp x
  have climb (X : Finset ℕ) (x : X ∈ E) (Y : Finset ℕ) (y : Y ∈ A) (m : i ∉ Y) :
      X ∪ Y ∈ E := by
    obtain ⟨a,b,t⟩ := aux X x
    rw [he]
    exact mem_filter.mpr ⟨u _ a _ y,by simp [b,m],by rw [←insert_union]; exact u _ t _ y⟩
  have sup (X : Finset ℕ) (x : X ∈ E) : X ⊆ T := by
    have d := aux T te
    have b : X ∪ T ∈ H := mem_filter.mpr ⟨climb _ x _ d.1 d.2.1,mem_union_right _ jt⟩
    rw [ht,mem_singleton] at b
    exact union_eq_right.mp b
  obtain ⟨P,Q,pq,h⟩ := card_eq_two.mp p
  have hP : P ∈ L := by simp [h]
  have hQ : Q ∈ L := by simp [h]
  obtain ⟨a,b⟩ := mem_filter.mp hP
  obtain ⟨d,e⟩ := mem_filter.mp hQ
  have w := aux Q d
  have k : P ∪ Q ∈ L := mem_filter.mpr ⟨climb _ a _ w.1 w.2.1,by simp [b,e]⟩
  rw [h,mem_insert,mem_singleton] at k
  obtain ⟨R,S,hL,lt⟩ : ∃ R S, L={R,S} ∧ R ⊂ S := by
    rcases k with k|k
    · exact ⟨Q,P,by rw [h,pair_comm],⟨union_eq_left.mp k,fun r => pq (Subset.antisymm r (union_eq_left.mp k))⟩⟩
    · exact ⟨P,Q,h,⟨union_eq_right.mp k,fun r => pq (Subset.antisymm (union_eq_right.mp k) r)⟩⟩
  obtain ⟨re,rj⟩ := mem_filter.mp (show R ∈ L by simp [hL])
  obtain ⟨se,sj⟩ := mem_filter.mp (show S ∈ L by simp [hL])
  refine ⟨R,S,T,?_,lt,⟨sup S se,fun r => sj (r jt)⟩,j,jt,sj,c,?_⟩
  · have eq : E = L ∪ H := by ext X; simp only [L,H,mem_union,mem_filter]; tauto
    rw [eq,hL,ht]
    ext X
    simp
  intro Y y m
  have cl := climb R re Y y m
  constructor
  · constructor
    · intro l
      have g : R ∪ Y ∈ H := mem_filter.mpr ⟨cl,mem_union_right _ l⟩
      rwa [ht,mem_singleton] at g
    · intro l
      have t : j ∈ R ∪ Y := l.symm ▸ jt
      exact (mem_union.mp t).resolve_left rj
  · intro l
    have g : R ∪ Y ∈ L := mem_filter.mpr ⟨cl,by simp [rj,l]⟩
    rw [hL,mem_insert,mem_singleton] at g
    rcases g with g|g
    · exact (union_eq_left.mp g).trans lt.1
    · exact (subset_union_right (s₁:=R) (s₂:=Y)).trans (by rw [g])

end

section
open Finset

/-- At three pairs every new majority column was critical and occurs
in just one pair. Removing a generator from the projection forces a
second such column, since the original size is even. -/
theorem twoWinners {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card) {i : ℕ}
    (n : (A.filter (fun X => i ∉ X ∧ insert i X ∈ A)).card=3)
    (even : ∃ t : ℕ, A.card=2*t) :
    let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    ∃ j ∈ C, ∃ k ∈ C, j≠k ∧ j≠i ∧ k≠i ∧
      (E.filter (fun Y => j ∈ Y)).card=1 ∧ (E.filter (fun Y => k ∈ Y)).card=1 := by
  let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
  let P := A.image (fun X => X.erase i)
  have f : P.card+E.card=A.card := projectCard A i
  have g : E.card=3 := n
  obtain ⟨t,ht⟩ := even
  have d : E ⊆ P := by
    intro X x
    obtain ⟨h,m,_⟩ := mem_filter.mp x
    exact mem_image.mpr ⟨X,h,erase_eq_of_notMem m⟩
  have r := card_le_card d
  obtain ⟨p,e,pu,_⟩ := projectionFacts a z u c i
  have win (j : ℕ) (h : P.card<2*(P.filter (fun X => j ∈ X)).card) :
      j ∈ C ∧ j≠i ∧ (E.filter (fun X => j ∈ X)).card=1 ∧
        (P.filter (fun X => j ∈ X)).card+1=t := by
    obtain ⟨ja,ji,je,b⟩ := projectWitness a z u c i j h
    change 0<(E.filter (fun X => j ∈ X)).card at je
    change A.card+2*(E.filter (fun X => j ∈ X)).card <
      2*(A.filter (fun X => j ∈ X)).card+E.card at b
    have eq : (P.filter (fun X => j ∈ X)).card+(E.filter (fun X => j ∈ X)).card =
        (A.filter (fun X => j ∈ X)).card := projectColumn A ji
    have cj := c j
    exact ⟨mem_filter.mpr ⟨ja,by omega⟩,ji,by omega,by omega⟩
  obtain ⟨j,hj⟩ := small P p e pu (.inl (by omega))
  obtain ⟨jC,ji,je,jt⟩ := win j hj
  obtain ⟨Y,y⟩ := card_pos.mp (show 0<(P.filter (fun X => j ∈ X)).card by omega)
  obtain ⟨X,x,jx⟩ := hit (show j ∈ P.biUnion id from mem_biUnion.mpr ⟨Y,mem_filter.mp y⟩)
  obtain ⟨xp,xg⟩ := mem_filter.mp x
  let B := P.erase X
  have ub : ∀ U ∈ B, ∀ V ∈ B, U ∪ V ∈ B := by
    intro U uu V vv
    obtain ⟨un,ua⟩ := mem_erase.mp uu
    obtain ⟨vn,va⟩ := mem_erase.mp vv
    exact mem_erase.mpr ⟨fun l => (xg U ua V va l).elim un vn,pu _ ua _ va⟩
  have bc : B.card=P.card-1 := card_erase_of_mem xp
  obtain ⟨k,hk⟩ := small B (card_pos.mp (by omega))
    (fun l => e (mem_erase.mp l).2) ub (.inl (by omega))
  have sub : B.filter (fun Y => k ∈ Y) ⊆ P.filter (fun Y => k ∈ Y) :=
    filter_subset_filter _ (erase_subset _ _)
  have l := card_le_card sub
  obtain ⟨kC,ki,ke,kt⟩ := win k (by omega)
  have ne : j≠k := by
    intro eq
    have kx : k ∈ X := eq ▸ jx
    have ss := card_lt_card (show B.filter (fun Y => k ∈ Y) ⊂ P.filter (fun Y => k ∈ Y)
      from ⟨sub,fun o => (mem_erase.mp (mem_filter.mp (o (mem_filter.mpr ⟨xp,kx⟩))).1).1 rfl⟩)
    omega
  exact ⟨j,jC,k,kC,ne,ji,ki,je,ke⟩

end

section
open Finset

/-- Two distinct critical columns become identical on all rows avoiding
i. On these rows each of them detects the top of the three traces. -/
theorem locked {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card) {i : ℕ}
    (n : (A.filter (fun X => i ∉ X ∧ insert i X ∈ A)).card=3)
    (even : ∃ t : ℕ, A.card=2*t) :
    let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    ∃ R S T : Finset ℕ, E={R,S,T} ∧ R ⊂ S ∧ S ⊂ T ∧
      ∃ j ∈ C, ∃ k ∈ C, j≠k ∧ j≠i ∧ k≠i ∧ j ∈ T ∧ k ∈ T ∧
        ∀ Y ∈ A, i ∉ Y → (j ∈ Y ↔ k ∈ Y) ∧ (j ∈ Y ↔ R ∪ Y=T) ∧ (j ∉ Y → Y ⊆ S) := by
  let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  obtain ⟨j,jc,k,kc,jk,ji,ki,je,ke⟩ := twoWinners a z u c small n even
  obtain ⟨R,S,T,eq,rs,st,w,_,_,_,g⟩ :=
    narrow u (i:=i) (j:=j) E rfl n je (mem_filter.mp jc).2
  have bt : T ∈ E := by simp [eq]
  have bs : S ∈ E := by simp [eq]
  have aux (v : ℕ) (h : (E.filter (fun Y => v ∈ Y)).card=1) :
      v ∈ T ∧ ∀ Y ∈ A, i ∉ Y → (v ∈ Y ↔ R ∪ Y=T) ∧ (v ∉ Y → Y ⊆ S) := by
    obtain ⟨X,x⟩ := card_pos.mp (show 0<(E.filter (fun Y => v ∈ Y)).card by omega)
    obtain ⟨xe,vx⟩ := mem_filter.mp x
    have vt : v ∈ T := by
      rw [eq,mem_insert,mem_insert,mem_singleton] at xe
      rcases xe with rfl|rfl|rfl
      · exact st.1 (rs.1 vx)
      · exact st.1 vx
      · exact vx
    have vs : v ∉ S := by
      intro vs
      have m := card_le_one.mp h.le S (mem_filter.mpr ⟨bs,vs⟩) T (mem_filter.mpr ⟨bt,vt⟩)
      exact st.2 (by rw [m])
    refine ⟨vt,?_⟩
    intro Y y yi
    obtain ⟨l,r⟩ := g Y y yi
    have s : v ∈ Y ↔ R ∪ Y=T := by
      constructor
      · intro vy
        apply l.mp
        by_contra q
        exact vs (r q vy)
      · intro m
        have h' : v ∈ R ∪ Y := m.symm ▸ vt
        exact (mem_union.mp h').resolve_left (fun f => vs (rs.1 f))
    exact ⟨s,fun nv => r (fun wy => nv (s.mpr (l.mp wy)))⟩
  obtain ⟨jt,f⟩ := aux j je
  obtain ⟨kt,h⟩ := aux k ke
  refine ⟨R,S,T,eq,rs,st,j,jc,k,kc,jk,ji,ki,jt,kt,?_⟩
  intro Y y yi
  exact ⟨(f Y y yi).1.trans (h Y y yi).1.symm,f Y y yi⟩

end

section
open Finset

/-- No two generators between them cover all critical columns. -/
theorem missed {A : Finset (Finset ℕ)}
    (z : ∅ ∉ A) (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card) (n : 3≤A.card) (even : ∃ t : ℕ, A.card=2*t) :
    let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    ∀ R ∈ G, ∀ S ∈ G, ∃ j ∈ C, j ∉ R ∪ S := by
  obtain ⟨t,ht⟩ := even
  intro G C R r S s
  obtain ⟨j,ju,jr,js,le,_⟩ := twoRemoved z u c small n r s
  have := c j
  exact ⟨j,mem_filter.mpr ⟨ju,by omega⟩,by simp [jr,js]⟩

/-- A three-pair column forces at least four critical columns. One
generator meets both locked columns. Two more critical columns can be
found outside that generator by applying the missed-column property. -/
theorem fourCritical {A : Finset (Finset ℕ)} (a : A.Nonempty) (z : ∅ ∉ A)
    (u : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (c : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (small : ∀ B : Finset (Finset ℕ), B.Nonempty → ∅ ∉ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        (B.card < A.card ∨ (B.card ≤ A.card ∧ (B.biUnion id).card < (A.biUnion id).card)) →
        ∃ j, B.card < 2 * (B.filter (fun X => j ∈ X)).card) (l : 3≤A.card)
    {i : ℕ} (n : (A.filter (fun X => i ∉ X ∧ insert i X ∈ A)).card=3)
    (even : ∃ t : ℕ, A.card=2*t) :
    4 ≤ ((A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)).card := by
  let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
  let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
  let E := A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  obtain ⟨R,S,T,eq,_,_,j,jc,k,kc,jk,_,_,jt,_,g⟩ := locked a z u c small n even
  have te : T ∈ E := by rw [show E={R,S,T} from eq]; simp
  obtain ⟨ta,ti,_⟩ := mem_filter.mp te
  let L := A.filter (fun X => i ∉ X)
  have jl : j ∈ L.biUnion id := mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨ta,ti⟩,jt⟩
  obtain ⟨X,x,jx⟩ := hit jl
  obtain ⟨xl,xg⟩ := mem_filter.mp x
  obtain ⟨xa,xi⟩ := mem_filter.mp xl
  have kx := (g X xa xi).1.mp jx
  have gx : X ∈ G := by
    refine mem_filter.mpr ⟨xa,?_⟩
    intro P p Q q f
    have d : i ∉ P ∪ Q := by rwa [f]
    exact xg _ (mem_filter.mpr ⟨p,fun b => d (mem_union_left _ b)⟩)
      _ (mem_filter.mpr ⟨q,fun b => d (mem_union_right _ b)⟩) f
  have m := missed z u c small l even
  obtain ⟨v,vc,vm⟩ := m X gx X gx
  have vx : v ∉ X := fun b => vm (mem_union_left _ b)
  obtain ⟨Y,y,vy⟩ := hit (show v ∈ A.biUnion id from (mem_filter.mp vc).1)
  obtain ⟨w,wc,wm⟩ := m X gx Y y
  have wx : w ∉ X := fun b => wm (mem_union_left _ b)
  have wv : w≠v := fun e => wm (mem_union_right _ (e.symm ▸ vy))
  have vj : v≠j := fun e => vx (e.symm ▸ jx)
  have vk : v≠k := fun e => vx (e.symm ▸ kx)
  have wj : w≠j := fun e => wx (e.symm ▸ jx)
  have wk : w≠k := fun e => wx (e.symm ▸ kx)
  have b : ({w,v,j,k} : Finset ℕ) ⊆ C := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact wc
    · exact vc
    · exact jc
    · exact kc
  have e : ({w,v,j,k} : Finset ℕ).card=4 := by simp [wv,wj,wk,vj,vk,jk]
  exact e ▸ card_le_card b

end

open Finset

/-- At the three-pair boundary there are four or more critical
columns and a pair agreeing off the deleted column. -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), A.Nonempty → ∅ ∉ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) →
    let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    let E := fun i : ℕ => A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
    (∀ R ∈ G, ∀ S ∈ G, ∃ j ∈ C, j ∉ R ∪ S) →
    (∃ R ∈ G, ∃ S ∈ G, (∀ X ∈ G, ∀ Y ∈ G,
      ((X ∪ Y) ∩ C).card ≤ ((R ∪ S) ∩ C).card) ∧
      (∃ z ∈ C, z ∉ R ∪ S) ∧
      ∀ Z ∈ G, ∀ z ∈ C, z ∉ R ∪ S → z ∈ Z →
        (∃ x ∈ C, x ∈ R ∧ x ∉ S ∪ Z) ∧ (∃ y ∈ C, y ∈ S ∧ y ∉ R ∪ Z)) →
    (∀ i ∈ A.biUnion id, ∃ j ∈ A.biUnion id, j≠i ∧ 0 < ((E i).filter (fun X => j ∈ X)).card ∧
      A.card + 2 * ((E i).filter (fun X => j ∈ X)).card <
        2 * (A.filter (fun X => j ∈ X)).card + (E i).card) →
    4 ≤ C.card →
    ∀ i ∈ A.biUnion id, (E i).card=3 →
    (∃ R S T : Finset ℕ, E i={R,S,T} ∧ R ⊂ S ∧ S ⊂ T ∧
      ∃ j ∈ C, ∃ k ∈ C, j≠k ∧ j≠i ∧ k≠i ∧ j ∈ T ∧ k ∈ T ∧
        ∀ Y ∈ A, i ∉ Y → (j ∈ Y ↔ k ∈ Y) ∧ (j ∈ Y ↔ R ∪ Y=T) ∧ (j ∉ Y → Y ⊆ S)) →
    False

/-- All directions have at least four pairs. -/
def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), A.Nonempty → ∅ ∉ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) →
    let G := A.filter (fun R => ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y=R → X=R ∨ Y=R)
    let C := (A.biUnion id).filter (fun j => 2 * (A.filter (fun X => j ∈ X)).card=A.card)
    let E := fun i : ℕ => A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
    (∀ R ∈ G, ∀ S ∈ G, ∃ j ∈ C, j ∉ R ∪ S) →
    (∃ R ∈ G, ∃ S ∈ G, (∀ X ∈ G, ∀ Y ∈ G,
      ((X ∪ Y) ∩ C).card ≤ ((R ∪ S) ∩ C).card) ∧
      (∃ z ∈ C, z ∉ R ∪ S) ∧
      ∀ Z ∈ G, ∀ z ∈ C, z ∉ R ∪ S → z ∈ Z →
        (∃ x ∈ C, x ∈ R ∧ x ∉ S ∪ Z) ∧ (∃ y ∈ C, y ∈ S ∧ y ∉ R ∪ Z)) →
    (∀ i ∈ A.biUnion id, ∃ j ∈ A.biUnion id, j≠i ∧ 0 < ((E i).filter (fun X => j ∈ X)).card ∧
      A.card + 2 * ((E i).filter (fun X => j ∈ X)).card <
        2 * (A.filter (fun X => j ∈ X)).card + (E i).card) →
    (∀ i ∈ A.biUnion id, 4 ≤ (E i).card) → False

/-- The extra conditions do not impose a stronger conjecture. -/
theorem necessary : OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2.H1 → H1 ∧ H2 := by
  intro h
  constructor <;> intro A a z u c G C E _ m
  · obtain ⟨_,_,_,_,_,⟨j,jc,_⟩,_⟩ := m
    exact (z (h A a u c ⟨j,(mem_filter.mp jc).2⟩)).elim
  · obtain ⟨_,_,_,_,_,⟨j,jc,_⟩,_⟩ := m
    exact (z (h A a u c ⟨j,(mem_filter.mp jc).2⟩)).elim

/-- In fact the two branches imply the strict majority assertion for
all nonempty union-closed families without an empty row. -/
theorem strictMajority (h₁ : H1) (h₂ : H2)
    (F : Finset (Finset ℕ)) (hf : F.Nonempty) (ze : ∅ ∉ F)
    (hu : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) :
    ∃ i, F.card < 2*(F.filter (fun X => i ∈ X)).card := by
  by_contra! h
  obtain ⟨A,a,z,u,c,small⟩ := minimalFamily F hf ze hu h
  let E := fun i : ℕ => A.filter (fun X => i ∉ X ∧ insert i X ∈ A)
  have arrows := deletion a z u c small
  have lower (i : ℕ) (hi : i ∈ A.biUnion id) : 3 ≤ (E i).card := by
    obtain ⟨j,_,_,l,d⟩ := arrows i hi
    have := c j
    unfold E
    omega
  have a' := a
  obtain ⟨X,x⟩ := a'
  obtain ⟨w,wX⟩ := nonempty_iff_ne_empty.mpr (show X ≠ ∅ from fun l => z (l ▸ x))
  have wA : w ∈ A.biUnion id := mem_biUnion.mpr ⟨X,x,wX⟩
  have l : 3 ≤ A.card := (lower w wA).trans (card_filter_le _ _)
  obtain ⟨R,r,_⟩ := hit wA
  obtain ⟨j,_,_,_,_,k⟩ := twoRemoved z u c small l r r
  have even : ∃ t : ℕ, A.card=2*t := ⟨_,(k rfl).symm⟩
  have m := missed z u c small l even
  have mt := criticalTriple a z u c small l
  by_cases e : ∃ i ∈ A.biUnion id, (E i).card=3
  · obtain ⟨i,p,q⟩ := e
    exact h₁ A a z u c m mt arrows (fourCritical a z u c small l q even) i p q
      (locked a z u c small q even)
  · apply h₂ A a z u c m mt arrows
    intro i p
    have hne : (E i).card≠3 := fun q => e ⟨i,p,q⟩
    exact lt_of_le_of_ne (lower i p) (Ne.symm hne)

/-- The assigned tight case is equivalent to the full Frankl conjecture
for finite families on the natural numbers. -/
theorem franklEquiv : OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2.H1 ↔
    ∀ A : Finset (Finset ℕ), (∃ X ∈ A, X ≠ ∅) →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
      ∃ i, A.card ≤ 2*(A.filter (fun X => i ∈ X)).card := by
  constructor
  · intro step A ex u
    obtain ⟨X,x,hX⟩ := ex
    let B := A.erase ∅
    have e : B.Nonempty := ⟨X,mem_erase.mpr ⟨hX,x⟩⟩
    have h : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B := by
      intro R r S s
      obtain ⟨p,q⟩ := mem_erase.mp r
      exact mem_erase.mpr ⟨fun g => p (union_eq_empty.mp g).1,u _ q _ (mem_erase.mp s).2⟩
    obtain ⟨l,r⟩ := necessary step
    obtain ⟨i,t⟩ := strictMajority l r B e (notMem_erase _ _) h
    have k : A.card ≤ B.card+1 := by
      unfold B
      by_cases z : ∅ ∈ A
      · rw [card_erase_of_mem z]; omega
      · rw [erase_eq_of_notMem z]; omega
    have f : B.filter (fun X => i ∈ X) ⊆ A.filter (fun X => i ∈ X) :=
      filter_subset_filter _ (erase_subset _ _)
    have := card_le_card f
    exact ⟨i,by omega⟩
  · intro frankl A a u c _
    by_contra z
    obtain ⟨X,x⟩ := a
    let B := insert (∅ : Finset ℕ) A
    have b : ∃ X ∈ B, X ≠ ∅ := ⟨X,mem_insert_of_mem x,fun l => z (l ▸ x)⟩
    have h : ∀ R ∈ B, ∀ S ∈ B, R ∪ S ∈ B := by
      intro R r S s
      rcases mem_insert.mp r with rfl|ra
      · simpa using s
      rcases mem_insert.mp s with rfl|sa
      · simpa using r
      exact mem_insert_of_mem (u _ ra _ sa)
    obtain ⟨i,t⟩ := frankl B b h
    have d : B.filter (fun X => i ∈ X)=A.filter (fun X => i ∈ X) := by
      ext Y
      simp only [B,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl|m,h⟩
        · exact (notMem_empty _ h).elim
        · exact ⟨m,h⟩
      · exact fun g => ⟨.inr g.1,g.2⟩
    rw [d,show B.card=A.card+1 from card_insert_of_notMem z] at t
    have := c i
    omega

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2.H1 := by
  intro h₁ h₂ A a u c _
  by_contra z
  obtain ⟨i,t⟩ := strictMajority h₁ h₂ A a z u
  exact (not_lt_of_ge (c i)) t

end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H1_R2
