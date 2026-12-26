import OMAReductions.R_wp_frankl_conjecture_R3

-- Credit: @Amaya12138
/-!
# Width at least three in D

Suppose there is no three-element antichain. The incomparable pair
constructed below must then lie above a nonseparated minimum W.
Pick another minimum V and put J = W ∪ V. Every member contains W
or V. The strict extensions of W missing V form a chain, since each
is incomparable with V. If any lies below J, the least such extension
supplies a separator for W. Thus [W,J] consists of its endpoints.
If V also lacks a separator, each side has an extension incomparable
with J, giving an antichain of three. Hence V is separated.

On each exclusive cell restricted to subsets of V, union with W is
injective by profile reflection and takes only the values W and J.
This permits at most four hits in total, while separation at V
requires at least m + t hits, a contradiction.

In either height case the nonminimal members cannot form a chain.
If a minimal W lacks a separator, take a cover P of W and a point in
P outside W. Some strict extension Q of W misses that point, so P and
Q are incomparable. Otherwise use the paired collisions below. Each
pair is distinguished by a nonminimal row. These two rows cannot be
comparable since the union of the smaller ends of the pairs is U,
and neither distinguishing row contains U.

Call a minimal member W separated if some point outside W belongs to
every strict D-superset of W. If all minimal members are separated,
there is a single minimal U below which BOTH exclusive cells have
strictly nested pairs indistinguishable by minimal D-supersets.

Every nonempty N-row escapes some minimal D-row. By pigeonhole one
minimal U misses two. On each separated minimal W, counting occurrences
of its separating point bounds X misses plus N misses by Y hits plus one.
Fix a minimal X-row A below U and use all minimal D-rows containing A.
Their Y hits are disjoint. Removing the top X-row absorbs the slack.
If no larger X-row has the same minimal supersets as A, the counting
argument forces coverage of all Y-rows, impossible for their top.
Interchanging X and Y gives the other pair at the same U.

A universally comparable second-level member would supply all separators
and make such collisions impossible, recovering the earlier obstruction.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1
open Classical Finset OMA.R_wp_frankl_conjecture_R3

lemma pack {α β γ : Type} (P : Finset α) (u : α) (hu : u ∈ P)
    (f : α → Finset β) (g : α → Finset γ)
    (le : ∀ i ∈ P, (f i).card ≤ (g i).card)
    (strict : (f u).card + 2 ≤ (g u).card)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (g i) (g j)) :
    (P.biUnion f).card + 2 ≤ (P.biUnion g).card := by
  have aux : ∀ S : Finset α, S ⊆ P → u ∉ S →
      ((insert u S).biUnion f).card + 2 ≤ ((insert u S).biUnion g).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; simpa using strict
    | @insert i S hi ih =>
      intro sub un
      obtain ⟨ip,sp⟩ := insert_subset_iff.mp sub
      have ui : u ≠ i := fun e => un (mem_insert.mpr (Or.inl e))
      have us : u ∉ S := fun h => un (mem_insert.mpr (Or.inr h))
      have h := ih sp us
      have dj : Disjoint (g i) ((insert u S).biUnion g) := by
        apply disjoint_left.mpr
        intro b hb h'
        obtain ⟨j,hj,hb'⟩ := mem_biUnion.mp h'
        have jp := (insert_subset_iff.mpr ⟨hu,sp⟩ : insert u S ⊆ P) hj
        have ij : i ≠ j := fun e => (show i ∉ insert u S from fun h => (mem_insert.mp h).elim ui.symm hi) (e.symm ▸ hj)
        exact disjoint_left.mp (dis i ip j jp ij) hb hb'
      rw [insert_comm,biUnion_insert,biUnion_insert (t := g),card_union_of_disjoint dj]
      have := card_union_le (f i) ((insert u S).biUnion f)
      have := le i ip
      omega
  simpa only [insert_erase hu] using aux (P.erase u) (erase_subset _ _) (notMem_erase _ _)

lemma escape {α : Type} (N D : Finset (Set α)) (T : Set α) (ht : T ∈ D)
    (big : 2 ≤ D.card) (size : D.card < N.card) (top : ∀ U ∈ D, U ⊆ T)
    (miss : ∀ C ∈ N, (∀ W ∈ D, C ⊆ W) → C = ∅) :
    ∃ U ∈ D, U ≠ T ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ U).card := by
  have ex : ∀ C ∈ N.erase ∅, ∃ W ∈ D.erase T, ¬ C ⊆ W := by
    intro C hc
    obtain ⟨ne,cn⟩ := mem_erase.mp hc
    by_contra h
    have all : ∀ W ∈ D.erase T, C ⊆ W := fun W hw => by_contra fun no => h ⟨W,hw,no⟩
    by_cases hd : (D.erase T).Nonempty
    · obtain ⟨V,hv⟩ := hd
      apply ne (miss C cn ?_)
      intro W hw
      by_cases wt : W = T
      · subst W; exact fun _ hz => top V (mem_erase.mp hv).2 (all V hv hz)
      exact all W (mem_erase.mpr ⟨wt,hw⟩)
    · have := card_erase_add_one ht; exact hd (card_pos.mp (by omega))
  by_contra no
  have one : ∀ W ∈ D.erase T, (N.filter fun C => ¬ C ⊆ W).card ≤ 1 := by
    intro W hw
    exact Nat.le_of_not_gt fun h => no ⟨W,(mem_erase.mp hw).2,(mem_erase.mp hw).1,h⟩
  have le : (N.erase ∅).card ≤ (D.erase T).card := by
    apply card_le_card_of_injective (f := fun C => ⟨(ex C C.property).choose,
      (ex C C.property).choose_spec.1⟩)
    intro C B e
    have eq := congrArg Subtype.val e
    have h := (ex C C.property).choose_spec
    have k := (ex B B.property).choose_spec
    change (ex C C.property).choose = (ex B B.property).choose at eq
    rw [← eq] at k
    exact Subtype.ext (card_le_one.mp (one _ h.1) C
      (mem_filter.mpr ⟨(mem_erase.mp C.property).2,h.2⟩) B
      (mem_filter.mpr ⟨(mem_erase.mp B.property).2,k.2⟩))
  have := card_erase_add_one ht
  have := card_le_card (show N ⊆ insert (∅ : Set α) (N.erase ∅) from by
    intro C hc
    by_cases e : C = ∅
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,hc⟩)))
  have := card_insert_le (∅ : Set α) (N.erase ∅)
  omega

lemma collide {α : Type} (N X Y D E : Finset (Set α))
    (eq : X.card = Y.card)
    (xn : X.Nonempty) (yn : Y.Nonempty)
    (xc : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X)
    (yc : ∀ A ∈ Y, ∀ B ∈ Y, A ∪ B ∈ Y)
    (cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (actX : ∀ B ∈ X, ∀ C ∈ N, B ∪ C ∈ X)
    (act : ∀ B ∈ Y, ∀ C ∈ N, B ∪ C ∈ Y)
    (minimal : ∀ W ∈ E, ∀ V ∈ D, V ⊆ W → V = W)
    (U : Set α) (hu : U ∈ E) (two : 2 ≤ (N.filter fun C => ¬ C ⊆ U).card)
    (cost : ∀ W ∈ E,
      (X.filter fun C => ¬ C ⊆ W).card + (N.filter fun C => ¬ C ⊆ W).card ≤
        (Y.filter fun C => C ⊆ W).card + 1) :
    ∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
      (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W) := by
  have c := cost U hu
  have non : (X.filter fun C => C ⊆ U).Nonempty := by
    have := card_filter_add_card_filter_not (s := X) (fun C => C ⊆ U)
    have := card_filter_le Y (fun C => C ⊆ U)
    exact card_pos.mp (by omega)
  obtain ⟨A,ha,minA⟩ := (X.filter fun C => C ⊆ U).exists_min_image
    (fun L => (X.filter fun C => C ⊆ L).card) non
  obtain ⟨ax,au⟩ := mem_filter.mp ha
  obtain ⟨M,hm,mt⟩ := top_row X xn xc
  obtain ⟨Z,hz,zt⟩ := top_row Y yn yc
  let P := E.filter fun W => A ⊆ W
  let f := fun W : Set α => (X.filter fun C => ¬ C ⊆ W).erase M
  let g := fun W : Set α => Y.filter fun C => C ⊆ W
  have up : U ∈ P := mem_filter.mpr ⟨hu,au⟩
  have dis : ∀ W ∈ P, ∀ V ∈ P, W ≠ V → Disjoint (g W) (g V) := by
    intro W hw V hv ne
    apply disjoint_left.mpr
    intro B bw bv
    obtain ⟨by',sw⟩ := mem_filter.mp bw
    have sd : ∀ Q ∈ P, B ⊆ Q → A ∪ B = Q := by
      intro Q hq sq
      obtain ⟨dq,aq⟩ := mem_filter.mp hq
      exact minimal Q dq _ (cross A ax B by')
        (Set.union_subset_iff.mpr ⟨aq,sq⟩)
    exact ne ((sd W hw sw).symm.trans (sd V hv (mem_filter.mp bv).2))
  have pay : ∀ W ∈ P, (f W).card + (N.filter fun C => ¬ C ⊆ W).card ≤ (g W).card := by
    intro W hw
    have h := cost W (mem_filter.mp hw).1
    by_cases mw : M ⊆ W
    · have sub : ∀ B ∈ X, B ⊆ W := fun B hb _ he => mw (mt B hb he)
      have empty : (X.filter fun C => ¬ C ⊆ W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro B hb
        exact (mem_filter.mp hb).2 (sub B (mem_filter.mp hb).1)
      have none : (N.filter fun C => ¬ C ⊆ W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro B hb
        exact (mem_filter.mp hb).2 (fun _ he => sub _ (actX M hm B (mem_filter.mp hb).1) (Or.inr he))
      simp [f,empty,none]
    · have := card_erase_add_one (mem_filter.mpr ⟨hm,mw⟩ : M ∈ X.filter fun C => ¬ C ⊆ W)
      unfold f g
      omega
  have le : (P.biUnion f).card + 2 ≤ (P.biUnion g).card := pack P U up f g (fun W hw => le_trans (Nat.le_add_right _ _) (pay W hw))
    (le_trans (Nat.add_le_add_left two _) (pay U up)) dis
  by_contra nonePair
  have cover : X ⊆ insert A (insert M (P.biUnion f)) := by
    intro B hb
    by_cases bm : B = M
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl bm)))
    by_cases ex : ∃ W ∈ P, ¬ B ⊆ W
    · obtain ⟨W,hw,ns⟩ := ex
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_biUnion.mpr
        ⟨W,hw,mem_erase.mpr ⟨bm,mem_filter.mpr ⟨hb,ns⟩⟩⟩))))
    have bu : B ⊆ U := by_contra fun ns => ex ⟨U,up,ns⟩
    have ba : B ⊆ A := by
      by_contra n
      apply nonePair
      refine ⟨A,ax,A ∪ B,xc A ax B hb,⟨Set.subset_union_left,
        fun h => n (fun _ e => h (Or.inr e))⟩,Set.union_subset_iff.mpr ⟨au,bu⟩,?_⟩
      ext W
      rw [mem_filter,mem_filter,Set.union_subset_iff]
      exact ⟨fun h => ⟨h.1,h.2,by_contra fun ns => ex ⟨W,mem_filter.mpr h,ns⟩⟩,
        fun h => ⟨h.1,h.2.1⟩⟩
    have low := minA B (mem_filter.mpr ⟨hb,fun _ e => au (ba e)⟩)
    have ab : A ⊆ B := by
      by_contra n
      apply not_lt_of_ge low
      apply card_lt_card
      constructor
      · intro C hC
        exact mem_filter.mpr ⟨(mem_filter.mp hC).1,fun _ e => ba ((mem_filter.mp hC).2 e)⟩
      · exact fun h => n (mem_filter.mp (h (mem_filter.mpr ⟨ax,Set.Subset.rfl⟩))).2
    exact mem_insert.mpr (Or.inl (Set.Subset.antisymm ba ab))
  have lt : (P.biUnion g).card < Y.card := by
    apply card_lt_card
    constructor
    · intro B hb
      obtain ⟨W,_,bw⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp bw).1
    · intro sub
      obtain ⟨W,hw,zw⟩ := mem_biUnion.mp (sub hz)
      have all : ∀ B ∈ Y, B ⊆ W := fun B hb _ e => (mem_filter.mp zw).2 (zt B hb e)
      by_cases wu : W = U
      · subst W
        have empty : (N.filter fun C => ¬ C ⊆ U) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro B hb
          exact (mem_filter.mp hb).2 (fun _ e => all _ (act Z hz B (mem_filter.mp hb).1) (Or.inr e))
        rw [empty,card_empty] at two
        omega
      · obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (g U).card by unfold g; omega)
        exact disjoint_left.mp (dis W hw U up wu) (mem_filter.mpr ⟨(mem_filter.mp hb).1,
          all B (mem_filter.mp hb).1⟩) hb
  have := card_le_card cover
  have := card_insert_le A (insert M (P.biUnion f))
  have := card_insert_le M (P.biUnion f)
  omega

lemma descend {α : Type} (D : Finset (Set α)) (J : Set α) (hj : J ∈ D) :
    ∃ U ∈ D, U ⊆ J ∧ ∀ V ∈ D, V ⊆ U → V = U := by
  obtain ⟨U,hu,small⟩ := (D.filter fun W => W ⊆ J).exists_min_image
    (fun W => (D.filter fun V => V ⊆ W).card) ⟨J,mem_filter.mpr ⟨hj,Set.Subset.rfl⟩⟩
  obtain ⟨du,uj⟩ := mem_filter.mp hu
  refine ⟨U,du,uj,?_⟩
  intro V hv vu
  apply Set.Subset.antisymm vu
  by_contra n
  apply not_lt_of_ge (small V (mem_filter.mpr ⟨hv,fun _ e => uj (vu e)⟩))
  apply card_lt_card
  constructor
  · intro W hw
    obtain ⟨dw,wv⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨dw,fun _ e => vu (wv e)⟩
  · exact fun h => n (mem_filter.mp (h (mem_filter.mpr ⟨du,Set.Subset.rfl⟩))).2

/-- Find a nonminimal member with no nonminimal strict predecessor. -/
lemma second_level {α : Type} (D : Finset (Set α)) (T : Set α) (ht : T ∈ D)
    (top : ∀ W ∈ D, W ⊆ T) (nl : ∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) :
    ∃ K ∈ D, (∃ L ∈ D, L ⊂ K) ∧ ¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K := by
  let S := D.filter fun K => ∃ L ∈ D, L ⊂ K
  have ne : S.Nonempty := by
    refine ⟨T,mem_filter.mpr ⟨ht,?_⟩⟩
    by_contra h
    exact nl T ht (fun W hw => by_contra fun n => h ⟨W,hw,top W hw,n⟩)
  obtain ⟨K,hk,small⟩ := S.exists_min_image (fun K => (D.filter fun U => U ⊆ K).card) ne
  obtain ⟨dk,low⟩ := mem_filter.mp hk
  refine ⟨K,dk,low,?_⟩
  rintro ⟨A,ha,B,hb,ab,bk⟩
  apply not_lt_of_ge (small B (mem_filter.mpr ⟨hb,A,ha,ab⟩))
  apply card_lt_card
  constructor
  · intro W hw
    obtain ⟨dw,wb⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨dw,fun _ e => bk.1 (wb e)⟩
  · exact fun h => bk.2 (mem_filter.mp (h (mem_filter.mpr ⟨dk,Set.Subset.rfl⟩))).2

/-- Height exactly three in D. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, U ⊂ V ∧ V ⊂ W) →
    ¬ (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- Height at least four in D. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3.H1 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count sx sy bound
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
  obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp (by omega))
    (fun W hw A ha => act W hw A (mem_filter.mp ha).1)
  have ax : ∀ B ∈ X, ∀ C ∈ N, B ∪ C ∈ X := by
    intro B hb C hc'
    obtain ⟨fb,xb,yb⟩ := mem_filter.mp hb
    obtain ⟨fc,_,yc⟩ := mem_filter.mp hc'
    exact mem_filter.mpr ⟨hc B fb C fc,Or.inl xb,fun h => Or.elim h yb yc⟩
  have ay : ∀ B ∈ Y, ∀ C ∈ N, B ∪ C ∈ Y := by
    intro B hb C hc'
    obtain ⟨fb,xb,yb⟩ := mem_filter.mp hb
    obtain ⟨fc,xc,_⟩ := mem_filter.mp hc'
    exact mem_filter.mpr ⟨hc B fb C fc,fun h => Or.elim h xb xc,Or.inl yb⟩
  have dis : Disjoint X Y := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
  have miss : ∀ C ∈ N, (∀ W ∈ D, C ⊆ W) → C = ∅ := by
    intro C cc core
    by_contra ne
    obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr ne
    have le : X ∪ Y ⊆ F.filter fun B => z ∈ B := by
      intro B hb
      have refl : (D.filter fun W => B ⊆ W) ⊆ (D.filter fun W => B ∪ C ⊆ W) := by
        intro W hw
        obtain ⟨dw,bw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨dw,Set.union_subset_iff.mpr ⟨bw,core W dw⟩⟩
      rcases mem_union.mp hb with bx|by'
      · exact mem_filter.mpr ⟨(mem_filter.mp bx).1,sx _ (ax B bx C cc) B bx refl (Or.inr hz)⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp by').1,sy _ (ay B by' C cc) B by' refl (Or.inr hz)⟩
    obtain ⟨_,xx,yy⟩ := mem_filter.mp cc
    have high := card_le_card le
    rw [card_union_of_disjoint dis] at high
    have := rare z (fun e => xx (e ▸ hz)) (fun e => yy (e ▸ hz))
    omega
  let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
  obtain ⟨J,hj,_,many⟩ := escape N D T ht (by omega) (by omega) top miss
  obtain ⟨U,du,uj,minU⟩ := descend D J hj
  have eu : U ∈ E := mem_filter.mpr ⟨du,minU⟩
  have two : 2 ≤ (N.filter fun C => ¬ C ⊆ U).card := by
    refine le_trans many (card_le_card ?_)
    intro C hc'
    obtain ⟨cn',cj⟩ := mem_filter.mp hc'
    exact mem_filter.mpr ⟨cn',fun cu => cj (fun _ e => uj (cu e))⟩
  have xc : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X := by
    intro A ha B hb
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp ha
    obtain ⟨fb,_,yb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc A fa B fb,Or.inl xa,fun h => Or.elim h ya yb⟩
  have yc : ∀ A ∈ Y, ∀ B ∈ Y, A ∪ B ∈ Y := by
    intro A ha B hb
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp ha
    obtain ⟨fb,xb,_⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc A fa B fb,fun h => Or.elim h xa xb,Or.inl ya⟩
  have cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
    intro A ha B hb
    obtain ⟨fa,xa,_⟩ := mem_filter.mp ha
    obtain ⟨fb,_,yb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc A fa B fb,Or.inl xa,Or.inr yb⟩
  have pay : ∀ W ∈ E, (∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
      (X.filter fun C => ¬ C ⊆ W).card + (N.filter fun C => ¬ C ⊆ W).card ≤
        (Y.filter fun C => C ⊆ W).card + 1 := by
    rintro W ew ⟨z,zw,sep⟩
    obtain ⟨hw,minW⟩ := mem_filter.mp ew
    obtain ⟨_,xw,yw⟩ := mem_filter.mp hw
    have low := rare z (fun e => zw (e.symm ▸ xw)) (fun e => zw (e.symm ▸ yw))
    have le : (F.filter fun A => ¬ A ⊆ W).card ≤ (F.filter fun A => z ∈ A).card := by
      apply card_le_card
      intro A ha
      obtain ⟨fa,na⟩ := mem_filter.mp ha
      have h := sep _ (act W hw A fa) ⟨Set.subset_union_left,
        fun e => na (fun _ he => e (Or.inr he))⟩
      exact mem_filter.mpr ⟨fa,Or.resolve_left h zw⟩
    have one : (D.filter fun A => A ⊆ W).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      exact (minW A (mem_filter.mp ha).1 (mem_filter.mp ha).2).trans
        (minW B (mem_filter.mp hb).1 (mem_filter.mp hb).2).symm
    let q := fun A : Set α => ¬ A ⊆ W
    have split : ∀ S : Finset (Set α), (S.filter q).card =
        ((S.filter fun A => x ∈ A).filter q).card +
        ((S.filter fun A => x ∉ A).filter q).card := by
      intro S
      have h := card_filter_add_card_filter_not (s := S.filter q) (fun A => x ∈ A)
      simpa only [filter_filter,and_comm] using h.symm
    have all : (F.filter q).card = (D.filter q).card + (Y.filter q).card +
        ((X.filter q).card + (N.filter q).card) := by
      have h := card_filter_add_card_filter_not (s := F.filter q) (fun A => y ∈ A)
      rw [filter_filter,filter_filter] at h
      have e : (F.filter q).card = ((F.filter fun A => y ∈ A).filter q).card +
          ((F.filter fun A => y ∉ A).filter q).card := by
        simpa only [filter_filter,and_comm] using h.symm
      rw [e,split,split (F.filter fun A => y ∉ A)]
      simp only [D,Y,X,N,filter_filter,and_comm]
    have py := card_filter_add_card_filter_not (s := Y) (fun A => A ⊆ W)
    have pd := card_filter_add_card_filter_not (s := D) (fun A => A ⊆ W)
    unfold q at all
    omega

  have pairs : (∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
      (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
        (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
      (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
        (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) := by
    intro sep
    have minimal : ∀ W ∈ E, ∀ V ∈ D, V ⊆ W → V = W := fun W hw => (mem_filter.mp hw).2
    constructor
    · exact collide N X Y D E (by omega) (card_pos.mp (by omega)) (card_pos.mp (by omega))
        xc yc cross ax ay minimal U eu two (fun W hw => pay W hw (sep W hw))
    · refine collide N Y X D E (by omega) (card_pos.mp (by omega)) (card_pos.mp (by omega))
        yc xc (fun A ha B hb => by rw [Set.union_comm]; exact cross B hb A ha)
        ay ax minimal U eu two ?_
      intro W hw
      have := pay W hw (sep W hw)
      have := card_filter_add_card_filter_not (s := X) (fun C => C ⊆ W)
      have := card_filter_add_card_filter_not (s := Y) (fun C => C ⊆ W)
      omega
  have distinguish : ∀ A B : Set α,
      ((D.filter fun W => A ⊆ W) ⊆ (D.filter fun W => B ⊆ W) → B ⊆ A) →
      A ⊂ B → (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W) →
      ∃ P ∈ D, A ⊆ P ∧ ¬ B ⊆ P ∧ ∃ L ∈ D, L ⊂ P := by
    intro A B reflect ab eq
    by_contra none
    apply ab.2
    apply reflect
    intro P hp
    obtain ⟨dp,ap⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨dp,?_⟩
    by_contra bp
    have ep : P ∈ E := by
      refine mem_filter.mpr ⟨dp,?_⟩
      intro L hl lp
      exact Set.Subset.antisymm lp (by_contra fun pl => none ⟨P,dp,ap,bp,L,hl,lp,pl⟩)
    have h : P ∈ E.filter fun W => A ⊆ W := mem_filter.mpr ⟨ep,ap⟩
    rw [eq] at h
    exact bp (mem_filter.mp h).2
  have forks : (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) := by
    by_cases sep : ∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V
    · obtain ⟨⟨A,ha,B,hb,ab,bu,ex⟩,⟨C,hc',G,hg,cg,gu,ey⟩⟩ := pairs sep
      obtain ⟨P,dp,ap,bp,lp⟩ := distinguish A B (sx B hb A ha) ab ex
      obtain ⟨Q,dq,cq,gq,lq⟩ := distinguish C G (sy G hg C hc') cg ey
      have join : A ∪ C = U := minU _ (cross A ha C hc')
        (Set.union_subset_iff.mpr ⟨fun _ h => bu (ab.1 h),fun _ h => gu (cg.1 h)⟩)
      have up : ¬ U ⊆ P := fun h => bp (fun _ e => h (bu e))
      have uq : ¬ U ⊆ Q := fun h => gq (fun _ e => h (gu e))
      refine ⟨P,dp,Q,dq,lp,lq,?_,?_,Or.inr ⟨U,eu,up,uq,two⟩⟩
      · intro pq
        apply uq
        rw [← join]
        exact Set.union_subset_iff.mpr ⟨fun _ h => pq (ap h),cq⟩
      · intro qp
        apply up
        rw [← join]
        exact Set.union_subset_iff.mpr ⟨ap,fun _ h => qp (cq h)⟩
    by_contra none
    apply sep
    intro W ew
    by_contra unsep
    obtain ⟨dw,mw⟩ := mem_filter.mp ew
    have wt : W ⊂ T := by
      refine ⟨top W dw,?_⟩
      intro tw
      apply nl W dw
      intro V hv
      rw [mw V hv (fun _ h => tw (top V hv h))]
    obtain ⟨P,hp,_,minP⟩ := descend (D.filter fun V => W ⊂ V) T (mem_filter.mpr ⟨ht,wt⟩)
    obtain ⟨dp,wp⟩ := mem_filter.mp hp
    obtain ⟨z,zp,zw⟩ := Set.not_subset.mp wp.2
    apply unsep
    refine ⟨z,zw,?_⟩
    intro Q dq wq
    by_contra zq
    have pq : ¬ P ⊆ Q := fun h => zq (h zp)
    have qp : ¬ Q ⊆ P := fun h => pq (by rw [minP Q (mem_filter.mpr ⟨dq,wq⟩) h])
    exact none ⟨P,dp,Q,dq,⟨W,dw,wp⟩,⟨W,dw,wq⟩,pq,qp,Or.inl ⟨W,ew,wp,wq,unsep⟩⟩
  have width : (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
    by_contra no
    have comp : ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, (¬ A ⊆ C) → (¬ C ⊆ A) →
        (¬ B ⊆ C) → (¬ C ⊆ B) → A ⊆ B ∨ B ⊆ A := by
      intro A da B db C dc ac ca bc cb
      by_cases ab : A ⊆ B
      · exact Or.inl ab
      exact Or.inr (by_contra fun ba => no ⟨A,da,B,db,C,dc,ab,ba,ac,ca,bc,cb⟩)
    have rev : ∀ W ∈ E, ∀ P ∈ D, (¬ W ⊆ P) → ¬ P ⊆ W := by
      intro W ew P dp wp pw
      exact wp (by rw [(mem_filter.mp ew).2 P dp pw])
    obtain ⟨P,dp,Q,dq,_,_,pq,qp,h⟩ := forks
    rcases h with ⟨W,ew,_,_,ns⟩ | ⟨W,ew,wp,wq,_⟩
    case inr =>
      exact no ⟨P,dp,Q,dq,W,(mem_filter.mp ew).1,pq,qp,rev W ew P dp wp,wp,rev W ew Q dq wq,wq⟩
    have dw := (mem_filter.mp ew).1
    obtain ⟨H,dh,wh⟩ : ∃ H ∈ D, ¬ W ⊆ H := by
      by_contra n
      exact nl W dw (fun H dh => by_contra fun wh => n ⟨H,dh,wh⟩)
    obtain ⟨V,dv,vh,mv⟩ := descend D H dh
    have ev : V ∈ E := mem_filter.mpr ⟨dv,mv⟩
    have wv : ¬ W ⊆ V := fun h => wh (fun _ e => vh (h e))
    have vw := rev W ew V dv wv
    let J := W ∪ V
    have dj : J ∈ D := act W dw V (mem_filter.mp dv).1
    -- Under width two, a nonseparated minimum has no intermediate
    -- member on its side of the interval ending at the join.
    have gap : ∀ A ∈ E, ∀ B ∈ E, A ∪ B = J → (¬ A ⊆ B) →
        (¬ ∃ z : α, z ∉ A ∧ ∀ R ∈ D, A ⊂ R → z ∈ R) →
        ∀ K ∈ D, A ⊆ K → K ⊆ J → K = A ∨ K = J := by
      intro A ea B eb join ab un K dk ak kj
      by_cases ka : K ⊆ A
      · exact Or.inl (Set.Subset.antisymm ka ak)
      right
      apply Set.Subset.antisymm kj
      by_contra jk
      obtain ⟨L,hl,lk,ml⟩ := descend (D.filter fun R => A ⊂ R) K (mem_filter.mpr ⟨dk,ak,ka⟩)
      obtain ⟨dl,al⟩ := mem_filter.mp hl
      obtain ⟨z,zl,za⟩ := Set.not_subset.mp al.2
      apply un
      refine ⟨z,za,?_⟩
      intro R dr ar
      by_cases br : B ⊆ R
      · have jr : J ⊆ R := join ▸ Set.union_subset_iff.mpr ⟨ar.1,br⟩
        exact jr (kj (lk zl))
      have bl : ¬ B ⊆ L := fun h => jk (by
        rw [← join]
        exact Set.union_subset_iff.mpr ⟨ak,fun _ e => lk (h e)⟩)
      rcases comp L dl R dr B (mem_filter.mp eb).1
          (fun h => ab (fun _ e => h (al.1 e))) bl (fun h => ab (fun _ e => h (ar.1 e))) br with lr|rl
      · exact lr zl
      rw [ml R (mem_filter.mpr ⟨dr,ar⟩) rl]
      exact zl
    have side : ∀ A ∈ E, ∀ B ∈ E, A ∪ B = J → (¬ A ⊆ B) → (¬ B ⊆ A) →
        (¬ ∃ z : α, z ∉ A ∧ ∀ R ∈ D, A ⊂ R → z ∈ R) →
        ∃ K ∈ D, A ⊆ K ∧ ¬ B ⊆ K ∧ ¬ K ⊆ J := by
      intro A ea B eb join ab ba un
      obtain ⟨z,zb,za⟩ := Set.not_subset.mp ba
      by_contra none
      apply un
      refine ⟨z,za,?_⟩
      intro K dk ak
      by_contra zk
      have bk : ¬ B ⊆ K := fun h => zk (h zb)
      refine none ⟨K,dk,ak.1,bk,?_⟩
      intro kj
      rcases gap A ea B eb join ab un K dk ak.1 kj with e|e
      · exact ak.2 (by rw [e])
      exact bk (by rw [e,← join]; exact Set.subset_union_right)
    have sepV : ∃ z : α, z ∉ V ∧ ∀ R ∈ D, V ⊂ R → z ∈ R := by
      by_contra nv
      obtain ⟨K,dk,wk,vk,kj⟩ := side W ew V ev rfl wv vw ns
      obtain ⟨L,dl,vl,wl,lj⟩ := side V ev W ew (Set.union_comm V W) vw wv nv
      rcases comp K dk L dl J dj kj (fun h => vk (fun _ e => h (Or.inr e)))
          lj (fun h => wl (fun _ e => h (Or.inl e))) with kl|lk
      · exact wl (fun _ e => kl (wk e))
      exact vk (fun _ e => lk (vl e))
    have small : ∀ S : Finset (Set α), S ⊆ F →
        (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
        (S.filter fun A => A ⊆ V).card ≤ 2 := by
      intro S sf reflect
      have sub : ∀ A ∈ S, ∀ B ∈ S, A ⊆ V → W ∪ A = W ∪ B → A ⊆ B := by
        intro A ha B hb av eq
        apply reflect A ha B hb
        intro R hr
        obtain ⟨dr,br⟩ := mem_filter.mp hr
        refine mem_filter.mpr ⟨dr,?_⟩
        by_cases wr : W ⊆ R
        · have t : W ∪ A ⊆ R := by rw [eq]; exact Set.union_subset_iff.mpr ⟨wr,br⟩
          exact fun _ e => t (Or.inr e)
        have vr : V ⊆ R := by
          by_contra n
          exact (comp W dw V dv R dr wr (rev W ew R dr wr) n (rev V ev R dr n)).elim wv vw
        exact fun _ e => vr (av e)
      refine le_trans (b := (insert W ({J} : Finset (Set α))).card) ?_ (by
        have := card_insert_le W ({J} : Finset (Set α))
        simpa using this)
      apply card_le_card_of_injOn (fun A => W ∪ A)
      · intro A ha
        obtain ⟨sa,av⟩ := mem_filter.mp ha
        simp only [SetLike.mem_coe,mem_insert,mem_singleton]
        exact gap W ew V ev rfl wv ns _ (act W dw A (sf sa)) Set.subset_union_left
          (Set.union_subset_iff.mpr ⟨Set.subset_union_left,fun _ e => Or.inr (av e)⟩)
      intro A ha B hb eq
      obtain ⟨sa,av⟩ := mem_filter.mp ha
      obtain ⟨sb,bv⟩ := mem_filter.mp hb
      exact Set.Subset.antisymm (sub A sa B sb av eq) (sub B sb A sa bv eq.symm)
    have := small X (filter_subset _ _) sx
    have := small Y (filter_subset _ _) sy
    have := pay V ev sepV
    have := card_filter_add_card_filter_not (s := X) (fun A => A ⊆ V)
    omega
  have branch : ∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W := by
    intro K hk low shallow
    by_contra none
    have total : ∀ W ∈ D, W ⊆ K ∨ K ⊆ W := by
      intro W hw
      by_cases wk : W ⊆ K
      · exact Or.inl wk
      exact Or.inr (by_contra fun kw => none ⟨W,hw,wk,kw⟩)
    have below : ∀ W ∈ E, W ⊂ K := by
      intro W hw
      obtain ⟨dw,mw⟩ := mem_filter.mp hw
      have nk : ¬ K ⊆ W := by
        intro kw
        obtain ⟨L,hl,lk⟩ := low
        exact lk.2 (fun _ h => (mw L hl (fun _ x => kw (lk.1 x))).symm ▸ kw h)
      exact ⟨(total W dw).resolve_right nk,nk⟩
    have sep : ∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V := by
      intro W hw
      obtain ⟨z,zk,zw⟩ := Set.not_subset.mp (below W hw).2
      refine ⟨z,zw,?_⟩
      intro V hv wv
      have kv : K ⊆ V := by_contra fun n =>
        shallow ⟨W,(mem_filter.mp hw).1,V,hv,wv,(total V hv).resolve_right n,n⟩
      exact kv zk
    obtain ⟨A,ha,B,hb,ab,bu,e⟩ := (pairs sep).1
    apply ab.2
    apply sx B hb A ha
    intro W hw
    obtain ⟨dw,aw⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨dw,?_⟩
    by_cases kw : K ⊆ W
    · exact fun _ h => kw ((below U eu).1 (bu h))
    have ew : W ∈ E := by
      refine mem_filter.mpr ⟨dw,?_⟩
      intro V hv vw
      exact Set.Subset.antisymm vw (by_contra fun n =>
        shallow ⟨V,hv,W,dw,⟨vw,n⟩,(total W dw).resolve_right kw,kw⟩)
    have h : W ∈ E.filter fun V => A ⊆ V := mem_filter.mpr ⟨ew,aw⟩
    rw [e] at h
    exact (mem_filter.mp h).2
  by_cases tall : ∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z
  · exact bad (h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound tall branch ⟨U,eu,two,pairs⟩ forks width)
  obtain ⟨K,hk,low,shallow⟩ := second_level D T ht top nl
  obtain ⟨W,hw,wk,_⟩ := branch K hk low shallow
  obtain ⟨L,hl,lk⟩ := low
  have kt : K ⊂ T := ⟨top K hk,fun tk => wk (fun _ e => tk (top W hw e))⟩
  exact bad (h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound
    ⟨L,hl,K,hk,T,ht,lk,kt⟩ tall branch ⟨U,eu,two,pairs⟩ forks width)

end OMA.R_wp_frankl_conjecture_R3_H1_R1
