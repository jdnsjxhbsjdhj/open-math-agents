import OMAStatements.S_wp_frankl_conjecture

-- Credit: @Amaya12138
/-!
# Frankl: a four-cell obstruction with two-sided union collisions

In a smallest counterexample remove an inclusion-minimal row. This gives
a column x one short of a strict majority (frequency k for 2k+1 rows).
Solve the smaller family avoiding x to obtain y. In the order neither,
x only, y only, both, the cell sizes necessarily have the form

    m+r+1, m+2r+1+t, m+r+1+t, m

where r is the frequency gap between x and y. In particular, fixing
any row in one exclusive cell, union with it cannot be injective on
the opposite cell. The two remaining tasks ask for a third abundant
column in the tied and strictly unequal cases respectively.

The both-cell D cannot have a least member, so m ≥ 3. In both cases,
two members of D whose intersection is the core of D encode each Y-row
by two unions. The pair of masks is itself unreachable in both cases.
Choose y with maximum total frequency among the eligible columns.
The D-supersets of each row then recover the inclusion order within
either exclusive cell. Only principal profiles can occur on both sides.
Counting gives |X| + |Y| < 2^(m-1) + m, so m = 4 forces r = t = 0.
At m = 4 the three non-top members of D are incomparable. Each must
contain at least four exclusive rows, forcing all seven possible
profiles to occur, four of them twice. This requires eleven rows
where only ten are available. Thus m ≥ 5 in both cases.
-/
namespace OMA.R_wp_frankl_conjecture_R3
open Classical Finset

/-- Tied columns. -/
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
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- Strict frequency gap. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t r : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m → 0 < r →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + r + 1 → X.card = m + 2*r + 1 + t → Y.card = m + r + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2*r + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- A column common to D cannot vary among the rows in Y. Indeed, if one
Y-row omits it, union with this row forces it onto every x-row. -/
lemma rigid {α : Type} (F : Finset (Set α)) (x y : α)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmax : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card)
    {B C : Set α} (hb : B ∈ F) (xb : x ∉ B) (hc' : C ∈ F) (yc : y ∈ C)
    {z : α} (hz : z ∈ B) (core : ∀ W ∈ F, x ∈ W → y ∈ W → z ∈ W) : z ∈ C := by
  by_contra hn
  apply not_lt_of_ge (hmax z)
  apply card_lt_card
  constructor
  · intro A ha
    obtain ⟨fa,xa⟩ := mem_filter.mp ha
    have hu := core (A ∪ C) (hc A fa C hc') (Or.inl xa) (Or.inr yc)
    exact mem_filter.mpr ⟨fa, Or.resolve_right hu hn⟩
  · exact fun h => xb (mem_filter.mp (h (mem_filter.mpr ⟨hb,hz⟩))).2

/-- If S lies in the common intersection, joining S loses no information on Y. -/
lemma faithful {α : Type} (F : Finset (Set α)) (x y : α)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmax : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card)
    (S : Set α) (hs : ∀ W ∈ F, x ∈ W → y ∈ W → S ⊆ W) :
    Set.InjOn (fun B => S ∪ B) (↑(F.filter fun B => x ∉ B ∧ y ∈ B) : Set (Set α)) := by
  intro B hb C hC e
  obtain ⟨fb,xb,yb⟩ := mem_filter.mp hb
  obtain ⟨fc,xc,yc⟩ := mem_filter.mp hC
  change S ∪ B = S ∪ C at e
  apply Set.Subset.antisymm
  · intro z hz
    have h : z ∈ S ∪ C := e ▸ (show z ∈ S ∪ B from Or.inr hz)
    exact Or.elim h (fun hS => rigid F x y hc hmax fb xb fc yc hz
      (fun W fw xw yw => hs W fw xw yw hS)) id
  · intro z hz
    have h : z ∈ S ∪ B := e.symm ▸ (show z ∈ S ∪ C from Or.inr hz)
    exact Or.elim h (fun hS => rigid F x y hc hmax fc xc fb yb hz
      (fun W fw xw yw => hs W fw xw yw hS)) id

/-- Two joins identify a row if their common mask is faithful. With
no row below this mask, the pair (U,V) itself is unreachable. -/
lemma pair_bound {α : Type} (D Y : Finset (Set α)) (U V : Set α)
    (hu : U ∈ D) (hv : V ∈ D) (act : ∀ B ∈ Y, ∀ W ∈ D, W ∪ B ∈ D)
    (hi : Set.InjOn (fun B => (U ∩ V) ∪ B) (↑Y : Set (Set α)))
    (gap : ℕ) (hg : gap ≤ 1) (hn : gap = 1 → ∀ B ∈ Y, ¬ B ⊆ U ∩ V) :
    Y.card + gap ≤ (D.filter fun W => U ⊆ W).card * (D.filter fun W => V ⊆ W).card := by
  let P := (D.filter fun W => U ⊆ W) ×ˢ (D.filter fun W => V ⊆ W)
  have hp : (U,V) ∈ P := mem_product.mpr ⟨mem_filter.mpr ⟨hu,Set.Subset.rfl⟩,
    mem_filter.mpr ⟨hv,Set.Subset.rfl⟩⟩
  let T := if gap = 1 then P.erase (U,V) else P
  have le : Y.card ≤ T.card := by
    apply card_le_card_of_injOn (fun B => (U ∪ B,V ∪ B))
    · intro B hb
      have mem : (U ∪ B,V ∪ B) ∈ P := mem_product.mpr ⟨mem_filter.mpr
        ⟨act B hb U hu,Set.subset_union_left⟩,mem_filter.mpr
        ⟨act B hb V hv,Set.subset_union_left⟩⟩
      change (U ∪ B,V ∪ B) ∈ T
      unfold T
      split
      · next he =>
          refine mem_erase.mpr ⟨?_,mem⟩
          intro e
          obtain ⟨e1,e2⟩ := Prod.mk.inj e
          apply hn he B hb
          intro z hz
          exact ⟨e1 ▸ (show z ∈ U ∪ B from Or.inr hz),e2 ▸ (show z ∈ V ∪ B from Or.inr hz)⟩
      · exact mem
    · intro B hb C hC e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      apply hi hb hC
      change U ∩ V ∪ B = U ∩ V ∪ C
      rw [Set.inter_union_distrib_right, Set.inter_union_distrib_right, e1, e2]
  rw [← card_product]
  change Y.card + gap ≤ P.card
  unfold T at le
  split at le
  · have := card_erase_add_one hp
    omega
  · omega

/-- A nonempty union-closed family without a least member contains
two incomparable members and their distinct join. -/
lemma fork {α : Type} (D : Finset (Set α)) (hd : D.Nonempty)
    (hc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (hn : ∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) :
    ∃ U ∈ D, ∃ V ∈ D, ¬ U ⊆ V ∧ ¬ V ⊆ U ∧ U ∪ V ∈ D := by
  obtain ⟨U,hu,hmin⟩ := D.exists_min_image (fun U => (D.filter fun A => A ⊆ U).card) hd
  have ex : ∃ V ∈ D, ¬ U ⊆ V := by
    by_contra h
    exact hn U hu (fun V hv => by_contra fun hne => h ⟨V,hv,hne⟩)
  obtain ⟨V,hv,hnot⟩ := ex
  refine ⟨U,hu,V,hv,hnot,?_,hc U hu V hv⟩
  intro h
  apply not_lt_of_ge (hmin V hv)
  apply card_lt_card
  constructor
  · intro W hw
    obtain ⟨fw,sw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨fw,fun _ hz => h (sw hz)⟩
  · exact fun sub => hnot (mem_filter.mp (sub (mem_filter.mpr ⟨hu,Set.Subset.rfl⟩))).2

lemma fork_size {α : Type} (D : Finset (Set α)) (U V : Set α)
    (hu : U ∈ D) (hv : V ∈ D) (h : ¬ U ⊆ V) (g : ¬ V ⊆ U) (hj : U ∪ V ∈ D) :
    3 ≤ D.card ∧ (D.card = 3 → ∀ W ∈ D, U ∩ V ⊆ W) := by
  let P : Finset (Set α) := {U,V,U ∪ V}
  have uv : U ≠ V := fun e => h (e ▸ Set.Subset.rfl)
  have uj : U ≠ U ∪ V := fun e => g (e.symm ▸ (show V ⊆ U ∪ V from Set.subset_union_right))
  have vj : V ≠ U ∪ V := fun e => h (e.symm ▸ (show U ⊆ U ∪ V from Set.subset_union_left))
  have cp : P.card = 3 := by
    unfold P
    rw [card_insert_of_notMem (by simp [uv,uj]),card_pair vj]
  have sub : P ⊆ D := by
    intro W hw
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hj
  refine ⟨cp ▸ card_le_card sub, ?_⟩
  intro eq W hw
  have e := eq_of_subset_of_card_le sub (by omega)
  rw [← e] at hw
  simp only [P,mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right
  · exact fun _ hz => Or.inl hz.1

/-- Among columns frequent off x, maximize total frequency. This also
prevents any column from strictly containing the support of y. -/
lemma choose_column {α : Type} (F G : Finset (Set α)) (sub : G ⊆ F)
    (ex : ∃ y : α, G.card ≤ 2 * (G.filter fun A => y ∈ A).card) :
    ∃ y : α, G.card ≤ 2 * (G.filter fun A => y ∈ A).card ∧
      ∀ z : α, ¬ (F.filter fun A => y ∈ A) ⊂ (F.filter fun A => z ∈ A) := by
  let p := fun n => ∃ y : α, G.card ≤ 2 * (G.filter fun A => y ∈ A).card ∧
    (F.filter fun A => y ∈ A).card = n
  obtain ⟨v,hv⟩ := ex
  obtain ⟨y,hy,eq⟩ := Nat.findGreatest_spec (P := p)
    (card_filter_le F (fun A => v ∈ A)) ⟨v,hv,rfl⟩
  refine ⟨y,hy,?_⟩
  intro z h
  have le : (G.filter fun A => y ∈ A) ⊆ (G.filter fun A => z ∈ A) := by
    intro A ha
    obtain ⟨ga,ya⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ga,(mem_filter.mp (h.1 (mem_filter.mpr ⟨sub ga,ya⟩))).2⟩
  have hz := hy.trans (Nat.mul_le_mul_left 2 (card_le_card le))
  have lim := Nat.le_findGreatest (P := p) (card_filter_le F (fun A => z ∈ A)) ⟨z,hz,rfl⟩
  exact not_lt_of_ge (eq.symm ▸ lim : (F.filter fun A => z ∈ A).card ≤
    (F.filter fun A => y ∈ A).card) (card_lt_card h)

/-- Relative to D, the inclusion profile of a row determines that row
inside its exclusive cell. Indeed profile inclusion reverses containment. -/
lemma profile_sub {α : Type} (F : Finset (Set α)) (x y : α)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (mx : ∀ z : α, ¬ (F.filter fun A => x ∈ A) ⊂ (F.filter fun A => z ∈ A))
    {B C : Set α} (hb : B ∈ F) (xb : x ∉ B) (fc : C ∈ F) (yc : y ∈ C)
    (e : ∀ W ∈ F, x ∈ W → y ∈ W → C ⊆ W → B ⊆ W) : B ⊆ C := by
  intro z hz
  by_contra hn
  apply mx z
  constructor
  · intro A ha
    obtain ⟨fa,xa⟩ := mem_filter.mp ha
    have hu := e (A ∪ C) (hc A fa C fc) (Or.inl xa) (Or.inr yc) Set.subset_union_right hz
    exact mem_filter.mpr ⟨fa,Or.resolve_right hu hn⟩
  · exact fun h => xb (mem_filter.mp (h (mem_filter.mpr ⟨hb,hz⟩))).2

/-- Omit the top T from each profile. Full profiles are impossible by
the cross-union collisions. Shared profiles come from cross unions in D. -/
lemma profile_count {α : Type} (X Y D : Finset (Set α)) (T : Set α)
    (ht : T ∈ D) (tx : ∀ A ∈ X, A ⊆ T) (ty : ∀ B ∈ Y, B ⊆ T)
    (cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D)
    (ix : Set.InjOn (fun A => D.filter fun W => A ⊆ W) (↑X : Set (Set α)))
    (iy : Set.InjOn (fun B => D.filter fun W => B ⊆ W) (↑Y : Set (Set α)))
    (nx : ∀ A ∈ X, ¬ ∀ W ∈ D, A ⊆ W)
    (ny : ∀ B ∈ Y, ¬ ∀ W ∈ D, B ⊆ W) :
    X.card + Y.card < 2 ^ (D.card - 1) + D.card := by
  let p := fun A : Set α => D.filter fun W => A ⊆ W
  let L := X.image p
  let R := Y.image p
  have inter : L ∩ R ⊆ D.image p := by
    intro s hs
    obtain ⟨hl,hr⟩ := mem_inter.mp hs
    obtain ⟨A,ha,ea⟩ := mem_image.mp hl
    obtain ⟨B,hb,eb⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨A ∪ B,cross A ha B hb,?_⟩
    ext W
    change W ∈ D.filter _ ↔ W ∈ s
    rw [mem_filter,Set.union_subset_iff]
    have wa : W ∈ s ↔ W ∈ D ∧ A ⊆ W := ea ▸ mem_filter
    have wb : W ∈ s ↔ W ∈ D ∧ B ⊆ W := eb ▸ mem_filter
    exact ⟨fun h => wa.mpr ⟨h.1,h.2.1⟩,fun h => ⟨(wa.mp h).1,(wa.mp h).2,(wb.mp h).2⟩⟩
  have spec : ∀ s ∈ L ∪ R, s ⊆ D ∧ T ∈ s ∧ s ≠ D := by
    intro s hs
    have aux : ∀ A : Set α, A ⊆ T → (¬ ∀ W ∈ D, A ⊆ W) →
        p A ⊆ D ∧ T ∈ p A ∧ p A ≠ D :=
      fun A at' no => ⟨filter_subset _ _,mem_filter.mpr ⟨ht,at'⟩,fun e =>
        no fun W hw => (mem_filter.mp (show W ∈ p A from e.symm ▸ hw)).2⟩
    rcases mem_union.mp hs with hl|hr
    · obtain ⟨A,ha,rfl⟩ := mem_image.mp hl
      exact aux A (tx A ha) (nx A ha)
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp hr
      exact aux B (ty B hb) (ny B hb)
  have cap : (L ∪ R).card ≤ ((D.erase T).powerset.erase (D.erase T)).card := by
    apply card_le_card_of_injOn (fun s => s.erase T)
    · intro s hs
      obtain ⟨sub,hT,ne⟩ := spec s hs
      refine mem_erase.mpr ⟨fun e => ne ?_,mem_powerset.mpr (erase_subset_erase _ sub)⟩
      exact (insert_erase hT).symm.trans ((congrArg (insert T) e).trans (insert_erase ht))
    · intro s hs t h e
      exact (insert_erase (spec s hs).2.1).symm.trans
        ((congrArg (insert T) e).trans (insert_erase (spec t h).2.1))
  have lt := lt_of_le_of_lt cap (card_erase_lt_of_mem (mem_powerset.mpr (Subset.refl _)))
  rw [card_powerset,card_erase_of_mem ht] at lt
  have le : (L ∩ R).card ≤ D.card := (card_le_card inter).trans card_image_le
  have xl : L.card = X.card := card_image_iff.mpr ix
  have yr : R.card = Y.card := card_image_iff.mpr iy
  have := card_union_add_card_inter L R
  omega

lemma top_row {α : Type} (D : Finset (Set α)) (hd : D.Nonempty)
    (dc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) :
    ∃ T ∈ D, ∀ W ∈ D, W ⊆ T := by
  obtain ⟨T,ht,hmax⟩ := D.exists_max_image (fun U => (D.filter fun A => A ⊆ U).card) hd
  refine ⟨T,ht,?_⟩
  intro W hw
  have le := hmax (T ∪ W) (dc T ht W hw)
  by_contra hn
  apply not_lt_of_ge le
  apply card_lt_card
  constructor
  · intro A ha
    obtain ⟨fa,sa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨fa,fun _ hz => Or.inl (sa hz)⟩
  · exact fun sub => hn (mem_filter.mp (sub (mem_filter.mpr ⟨hw,Set.subset_union_right⟩))).2

/-- Count proper subsets of D that contain a prescribed set R. -/
lemma capacity {β : Type} (D R : Finset β) (L : Finset (Finset β))
    (sub : R ⊆ D) (ok : ∀ S ∈ L, S ⊆ D ∧ R ⊆ S ∧ S ≠ D) :
    L.card < 2 ^ (D.card - R.card) := by
  have inj : ∀ S ∈ L, S \ R ∪ R = S := fun S h => sdiff_union_of_subset (ok S h).2.1
  have le : L.card ≤ ((D \ R).powerset.erase (D \ R)).card := by
    apply card_le_card_of_injOn (fun S => S \ R)
    · intro S hs
      refine mem_erase.mpr ⟨fun e => (ok S hs).2.2 ?_,mem_powerset.mpr ?_⟩
      · dsimp only at e; rw [← inj S hs,e,sdiff_union_of_subset sub]
      · intro W hw
        exact mem_sdiff.mpr ⟨(ok S hs).1 (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩
    · intro S hs Q hq e
      dsimp only at e; rw [← inj S hs,← inj Q hq,e]
  have lt := lt_of_le_of_lt le (card_erase_lt_of_mem (mem_powerset.mpr (Subset.refl _)))
  rwa [card_powerset,card_sdiff_of_subset sub] at lt

/-- Equality in the capacity bound forces every eligible subset to occur. -/
lemma saturated {β : Type} (D R : Finset β) (L : Finset (Finset β))
    (sub : R ⊆ D) (ok : ∀ S ∈ L, S ⊆ D ∧ R ⊆ S ∧ S ≠ D)
    (full : 2 ^ (D.card - R.card) ≤ L.card + 1) (S : Finset β)
    (s : S ⊆ D) (r : R ⊆ S) (ne : S ≠ D) : S ∈ L := by
  by_contra h
  have hi := capacity D R (insert S L) sub (by
    intro W hw
    rcases mem_insert.mp hw with rfl|hh
    · exact ⟨s,r,ne⟩
    · exact ok W hh)
  rw [card_insert_of_notMem h] at hi
  omega

/-- At least six profiles force the three non-top rows to be incomparable.
Otherwise two different profiles are unavailable by upward closure. -/
lemma star4 {α : Type} (D : Finset (Set α)) (T : Set α) (L : Finset (Finset (Set α)))
    (ht : T ∈ D) (d : D.card = 4) (many : 6 ≤ L.card)
    (spec : ∀ S ∈ L, S ⊆ D ∧ T ∈ S ∧ S ≠ D)
    (up : ∀ S ∈ L, ∀ U ∈ S, ∀ V ∈ D, U ⊆ V → V ∈ S)
    (U : Set α) (hu : U ∈ D) (V : Set α) (hv : V ∈ D) (ut : U ≠ T) (vt : V ≠ T)
    (uv : U ⊆ V) : U = V := by
  by_contra ne
  let A : Finset (Set α) := {U,T}
  have a : A ⊆ D := insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr ht⟩
  have b : A ≠ D := by
    have h : A.card = 2 := card_pair ut
    intro e
    rw [e,d] at h
    omega
  have miss : A ∉ L := fun h => by
    have := up A h U (by simp [A]) V hv uv
    simp [A,Ne.symm ne,vt] at this
  have ok : ∀ S ∈ insert A L, S ⊆ D ∧ ({T} : Finset (Set α)) ⊆ S ∧ S ≠ D := by
    intro S hs
    rcases mem_insert.mp hs with rfl|h
    · exact ⟨a,by simp [A],b⟩
    · exact ⟨(spec S h).1,singleton_subset_iff.mpr (spec S h).2.1,(spec S h).2.2⟩
  have mem := saturated D {T} (insert A L) (singleton_subset_iff.mpr ht) ok
    (by rw [card_insert_of_notMem miss,d,card_singleton]; omega)
    (D.erase V) (erase_subset _ _) (singleton_subset_iff.mpr (mem_erase.mpr ⟨vt.symm,ht⟩))
    (fun e => notMem_erase V D (e.symm ▸ hv))
  rcases mem_insert.mp mem with e|h
  · have sz := card_erase_add_one hv
    rw [e,show A.card = 2 from card_pair ut,d] at sz
    omega
  · exact notMem_erase V D (up _ h U (mem_erase.mpr ⟨ne,hu⟩) V hv uv)

/-- In the four-row star each non-top row U has to cover at least
four exclusive rows. Any element of T missing from U occurs in every
row not below U, since its union with U must then be T. -/
lemma demand4 {α : Type} (F X Y D : Finset (Set α)) (T U : Set α)
    (hu : U ∈ D) (ut : U ≠ T) (top : ∀ W ∈ D, W ⊆ T)
    (star : ∀ A ∈ D, ∀ V ∈ D, A ≠ T → V ≠ T → A ⊆ V → A = V)
    (act : ∀ A ∈ F, U ∪ A ∈ D)
    (sub : X ∪ Y ∪ D ⊆ F)
    (xy : Disjoint X Y) (dd : Disjoint (X ∪ Y) D)
    (cx : X.card = 5) (cy : Y.card = 5) (cd : D.card = 4)
    (rare : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ 9) :
    4 ≤ (X.filter fun A => A ⊆ U).card + (Y.filter fun A => A ⊆ U).card := by
  obtain ⟨z,zt,zu⟩ := Set.not_subset.mp
    (show ¬ T ⊆ U from fun h => ut (Set.Subset.antisymm (top U hu) h))
  have all : ∀ A ∈ F, ¬ A ⊆ U → z ∈ A := by
    intro A ha na
    have eq : U ∪ A = T := by
      by_contra h
      have e := star U hu _ (act A ha) ut h Set.subset_union_left
      exact na (fun _ hw => e.symm ▸ (show _ ∈ U ∪ A from Or.inr hw))
    exact Or.resolve_left (show z ∈ U ∪ A from eq.symm ▸ zt) zu
  have upper : (D.filter fun A => A ⊆ U).card ≤ 1 := by
    apply card_le_one.mpr
    have uniq : ∀ A ∈ D, A ⊆ U → A = U := by
      intro A ha h
      exact star A ha U hu (fun e => ut (Set.Subset.antisymm (top U hu) (e ▸ h))) ut h
    intro A ha B hb
    exact (uniq A (mem_filter.mp ha).1 (mem_filter.mp ha).2).trans
      (uniq B (mem_filter.mp hb).1 (mem_filter.mp hb).2).symm
  let S := X ∪ Y ∪ D
  have le : (S.filter fun A => ¬ A ⊆ U).card ≤ 9 := by
    apply le_trans _ (rare z)
    apply card_le_card
    intro A ha
    obtain ⟨sa,na⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨sub sa,all A (sub sa) na⟩
  have part := card_filter_add_card_filter_not (s := S) (fun A => A ⊆ U)
  have cs : S.card = 14 := by
    unfold S
    rw [card_union_of_disjoint dd,card_union_of_disjoint xy,cx,cy,cd]
  have sm : (S.filter fun A => A ⊆ U).card ≤
      (X.filter fun A => A ⊆ U).card + (Y.filter fun A => A ⊆ U).card + 1 := by
    unfold S
    rw [filter_union,filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) upper)
  omega

/-- The top row of each exclusive cell has profile {T}. Otherwise
all five profiles would lie among three proper supersets of {U,T}. -/
lemma top_profile4 {α : Type} (D X : Finset (Set α)) (T : Set α)
    (d : D.card = 4) (c : X.card = 5) (ht : T ∈ D)
    (closed : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X)
    (p : Set α → Finset (Set α)) (hp : ∀ A W, W ∈ p A ↔ W ∈ D ∧ A ⊆ W)
    (spec : ∀ S ∈ X.image p, S ⊆ D ∧ T ∈ S ∧ S ≠ D)
    (count : (X.image p).card = 5) : {T} ∈ X.image p := by
  obtain ⟨A,ha,top⟩ := top_row X (card_pos.mp (by omega)) closed
  have mem := mem_image_of_mem p ha
  obtain ⟨sub,hT,_⟩ := spec _ mem
  suffices p A = {T} by rwa [← this]
  apply Subset.antisymm _ (singleton_subset_iff.mpr hT)
  intro U hu
  apply mem_singleton.mpr
  by_contra ut
  have lim := capacity D {U,T} (X.image p)
    (insert_subset_iff.mpr ⟨sub hu,singleton_subset_iff.mpr ht⟩) (by
      intro S hs
      obtain ⟨s,t,n⟩ := spec S hs
      refine ⟨s,insert_subset_iff.mpr ⟨?_,singleton_subset_iff.mpr t⟩,n⟩
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hs
      exact (hp B U).mpr ⟨sub hu,fun _ hz => ((hp A U).mp hu).2 (top B hb hz)⟩)
  rw [count,d,card_pair ut] at lim
  omega

/-- Each non-top U forces all three possible profiles containing U,
including {U,T} on both sides. This exceeds the available ten rows. -/
lemma overload4 {α : Type} (D : Finset (Set α)) (T : Set α)
    (L R : Finset (Finset (Set α))) (d : D.card = 4) (ht : T ∈ D)
    (cl : L.card = 5) (cr : R.card = 5) (tl : {T} ∈ L) (tr : {T} ∈ R)
    (spec : ∀ S ∈ L ∪ R, S ⊆ D ∧ T ∈ S ∧ S ≠ D)
    (shared : ∀ S ∈ L ∩ R, ∃ A ∈ D, ∀ W, W ∈ S ↔ W ∈ D ∧ A ⊆ W)
    (top : ∀ W ∈ D, W ⊆ T)
    (star : ∀ A ∈ D, ∀ V ∈ D, A ≠ T → V ≠ T → A ⊆ V → A = V)
    (need : ∀ U ∈ D, U ≠ T →
      4 ≤ (L.filter fun S => U ∈ S).card + (R.filter fun S => U ∈ S).card) : False := by
  have force : ∀ U ∈ D, U ≠ T → ({U,T} : Finset (Set α)) ∈ L ∩ R ∧
      ∀ S ⊆ D, T ∈ S → U ∈ S → S ≠ D → S ∈ L ∪ R := by
    intro U hu ut
    let q := fun S : Finset (Set α) => U ∈ S
    have unique : ∀ S ∈ (L ∩ R).filter q, S = {U,T} := by
      intro S hs
      obtain ⟨hs,u⟩ := mem_filter.mp hs
      obtain ⟨A,ha,e⟩ := shared S hs
      have au := ((e U).mp u).2
      have at' : A ≠ T := fun h => ut (Set.Subset.antisymm (top U hu) (h ▸ au))
      have eq := star A ha U hu at' ut au
      subst A
      ext W
      rw [e,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hw,sw⟩
        by_cases wt : W = T
        · exact Or.inr wt
        · exact Or.inl (star U hu W hw ut wt sw).symm
      · rintro (rfl|rfl)
        · exact ⟨hu,Set.Subset.rfl⟩
        · exact ⟨ht,top U hu⟩
    have one : ((L ∩ R).filter q).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => (unique a ha).trans (unique b hb).symm
    have sub : ({U,T} : Finset (Set α)) ⊆ D :=
      insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr ht⟩
    have ok : ∀ S ∈ (L ∪ R).filter q, S ⊆ D ∧ ({U,T} : Finset (Set α)) ⊆ S ∧ S ≠ D := by
      intro S hs
      obtain ⟨hs,u⟩ := mem_filter.mp hs
      obtain ⟨s,t,n⟩ := spec S hs
      exact ⟨s,insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr t⟩,n⟩
    have lim := capacity D _ _ sub ok
    rw [d,card_pair ut] at lim
    have eq := card_union_add_card_inter (L.filter q) (R.filter q)
    have j : (L.filter q) ∩ (R.filter q) = (L ∩ R).filter q := by
      ext S
      simp only [mem_filter,mem_inter]
      exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
    rw [j,← filter_union] at eq
    have dem : 4 ≤ (L.filter q).card + (R.filter q).card := need U hu ut
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < ((L ∩ R).filter q).card by omega)
    refine ⟨(unique S hs) ▸ (mem_filter.mp hs).1,?_⟩
    intro P sp tp up np
    exact (mem_filter.mp (saturated D _ _ sub ok (by rw [d,card_pair ut]; omega)
      P sp (insert_subset_iff.mpr ⟨up,singleton_subset_iff.mpr tp⟩) np)).1
  have all : ∀ S ⊆ D, T ∈ S → S ≠ D → S ∈ L ∪ R := by
    intro S hs ts ne
    by_cases eq : S = {T}
    · rw [eq]; exact mem_union_left _ tl
    have extra : ∃ U ∈ S, U ≠ T := by
      by_contra h
      exact eq (Subset.antisymm (fun U hu => mem_singleton.mpr (by_contra fun n => h ⟨U,hu,n⟩))
        (singleton_subset_iff.mpr ts))
    obtain ⟨U,hu,ut⟩ := extra
    exact (force U (hs hu) ut).2 S hs ts hu ne
  have big : (D.erase T).powerset.card ≤ (L ∪ R).card + 1 := by
    apply le_trans _ (card_insert_le D (L ∪ R))
    apply card_le_card_of_injOn (fun S => insert T S)
    · intro S hs
      have sub := mem_powerset.mp hs
      by_cases eq : insert T S = D
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert.mpr (Or.inr (all _ (insert_subset_iff.mpr ⟨ht,
        fun _ h => (mem_erase.mp (sub h)).2⟩) (mem_insert_self _ _) eq))
    · intro S hs Q hq e
      have ns : T ∉ S := fun h => notMem_erase T D (mem_powerset.mp hs h)
      have nq : T ∉ Q := fun h => notMem_erase T D (mem_powerset.mp hq h)
      have h := congrArg (fun Z : Finset (Set α) => Z.erase T) e
      simpa only [erase_insert ns,erase_insert nq] using h
  rw [card_powerset,card_erase_of_mem ht,d] at big
  have common : D.card ≤ (L ∩ R).card := by
    apply card_le_card_of_injOn (fun U => ({U,T} : Finset (Set α)))
    · intro U hu
      by_cases ut : U = T
      · subst U
        simpa using (mem_inter.mpr ⟨tl,tr⟩ : ({T} : Finset (Set α)) ∈ L ∩ R)
      exact (force U hu ut).1
    · intro U _ V _ e
      change ({U,T} : Finset (Set α)) = {V,T} at e
      have a : U = V ∨ U = T := by simpa using (e ▸ (show U ∈ ({U,T} : Finset (Set α)) by simp) : U ∈ ({V,T} : Finset (Set α)))
      have b : V = U ∨ V = T := by simpa using (e.symm ▸ (show V ∈ ({V,T} : Finset (Set α)) by simp) : V ∈ ({U,T} : Finset (Set α)))
      rcases a with h|h
      · exact h
      · exact b.elim Eq.symm (fun k => h.trans k.symm)
  have := card_union_add_card_inter L R
  omega

lemma removable {α : Type} (F : Finset (Set α)) (hn : F.Nonempty)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ S ∈ F, ∀ A ∈ F.erase S, ∀ B ∈ F.erase S, A ∪ B ∈ F.erase S := by
  obtain ⟨S, hs, hmin⟩ := F.exists_min_image
    (fun S => (F.filter fun A => A ⊆ S).card) hn
  refine ⟨S, hs, ?_⟩
  intro A ha B hb
  obtain ⟨hne, ha'⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨?_, hc A ha' B (mem_erase.mp hb).2⟩
  intro he
  have hsub : A ⊆ S := he ▸ Set.subset_union_left
  apply (not_lt_of_ge (hmin A ha'))
  apply card_lt_card
  refine ⟨?_, fun h => hne (Set.Subset.antisymm hsub ?_)⟩
  · intro C hC
    obtain ⟨h1,h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, fun _ hu => hsub (h2 hu)⟩
  · exact (mem_filter.mp (h (mem_filter.mpr ⟨hs, Set.Subset.rfl⟩))).2

theorem main : H1 → H2 → type_of% @OMA.S_wp_frankl_conjecture.main := by
  intro h1 h2 α F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hc hn
    by_contra bad
    have rare : ∀ x : α, 2 * (F.filter fun A => x ∈ A).card < F.card :=
      fun x => lt_of_not_ge (fun h => bad ⟨x,h⟩)
    have two : 1 < F.card := by
      obtain ⟨A,ha,x,hx⟩ := hn
      have hp := card_pos.mpr (show (F.filter fun B => x ∈ B).Nonempty from
        ⟨A, mem_filter.mpr ⟨ha,hx⟩⟩)
      have := rare x
      omega
    obtain ⟨S,hs,he⟩ := removable F (card_pos.mp (by omega)) hc
    have en : ∃ A ∈ F.erase S, A.Nonempty := by
      by_contra no
      have small : (F.erase S).card ≤ 1 := by
        apply card_le_one.mpr
        have empty : ∀ A ∈ F.erase S, A = ∅ := fun A ha =>
          by_contra fun h => no ⟨A,ha,Set.nonempty_iff_ne_empty.mpr h⟩
        exact fun A ha B hb => (empty A ha).trans (empty B hb).symm
      rw [card_erase_of_mem hs] at small
      obtain ⟨A,ha,x,hx⟩ := hn
      have hp := card_pos.mpr (show (F.filter fun B => x ∈ B).Nonempty from
        ⟨A, mem_filter.mpr ⟨ha,hx⟩⟩)
      have := rare x
      omega
    obtain ⟨x,hx⟩ := ih (F.erase S) (erase_ssubset hs) he en
    rw [card_erase_of_mem hs] at hx
    have le := card_le_card (filter_subset_filter (fun A : Set α => x ∈ A) (erase_subset S F))
    have tight : F.card = 2 * (F.filter fun A => x ∈ A).card + 1 := by
      have := rare x
      omega
    let G := F.filter fun A => x ∉ A
    have split : (F.filter fun A => x ∈ A).card + G.card = F.card :=
      card_filter_add_card_filter_not (fun A => x ∈ A)
    have gs : G ⊂ F := ⟨filter_subset _ _, fun h => by
      have : F.card ≤ G.card := card_le_card h
      omega⟩
    have gc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
      intro A ha B hb
      obtain ⟨fa,xa⟩ := mem_filter.mp ha
      obtain ⟨fb,xb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hc A fa B fb, fun h => Or.elim h xa xb⟩
    have gn : ∃ A ∈ G, A.Nonempty := by
      by_contra no
      have empty : ∀ A ∈ G, A = ∅ := fun A ha =>
        by_contra fun h => no ⟨A,ha,Set.nonempty_iff_ne_empty.mpr h⟩
      have small : G.card ≤ 1 := card_le_one.mpr fun A ha B hb =>
        (empty A ha).trans (empty B hb).symm
      omega
    obtain ⟨y,hy,mydom⟩ := choose_column F G (filter_subset _ _) (ih G gs gc gn)
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    have pn : Y.card + N.card = G.card := by
      have h := card_filter_add_card_filter_not (s := G) (fun A => y ∈ A)
      unfold G at h
      rw [filter_filter, filter_filter] at h
      exact h
    have px : D.card + X.card = (F.filter fun A => x ∈ A).card := by
      have h := card_filter_add_card_filter_not (s := F.filter fun A => x ∈ A) (fun A => y ∈ A)
      rw [filter_filter, filter_filter] at h
      exact h
    have py : D.card + Y.card = (F.filter fun A => y ∈ A).card := by
      have h := card_filter_add_card_filter_not (s := F.filter fun A => y ∈ A) (fun A => x ∈ A)
      rw [filter_filter, filter_filter] at h
      simpa only [D,Y,and_comm] using h
    have fy : G.card ≤ 2 * Y.card := by
      unfold G at hy
      rw [filter_filter] at hy
      exact hy
    have ry := rare y
    have dx : D.card < X.card := by omega
    have dy : D.card < Y.card := by omega
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨B,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
    have xy : x ≠ y := fun e => (mem_filter.mp ha).2.2 (e ▸ (mem_filter.mp ha).2.1)
    have cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
      intro U hu V hv
      obtain ⟨fu,xu,_⟩ := mem_filter.mp hu
      obtain ⟨fv,_,yv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hc U fu V fv, Or.inl xu, Or.inr yv⟩
    have pos : 0 < D.card := card_pos.mpr ⟨_,cross A ha B hb⟩
    have left : ∀ U ∈ X, ¬ Set.InjOn (fun V => U ∪ V) (↑Y : Set (Set α)) :=
      fun U hu hi => (not_le_of_gt dy) (card_le_card_of_injOn _ (fun V hv => cross U hu V hv) hi)
    have right : ∀ V ∈ Y, ¬ Set.InjOn (fun U => U ∪ V) (↑X : Set (Set α)) :=
      fun V hv hi => (not_le_of_gt dx) (card_le_card_of_injOn _ (fun U hu => cross U hu V hv) hi)
    have mx : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card := by
      intro z
      have := rare z
      omega
    have act : ∀ B ∈ Y, ∀ W ∈ D, W ∪ B ∈ D := by
      intro C hC W hw
      obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hc W fw C (mem_filter.mp hC).1,Or.inl xw,Or.inl yw⟩
    have dc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D := by
      intro U hu V hv
      obtain ⟨fu,xu,yu⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hc U fu V (mem_filter.mp hv).1,Or.inl xu,Or.inl yu⟩
    have nl : ∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W := by
      intro U hu low
      have inj := faithful F x y hc mx U
        (fun W fw xw yw => low W (mem_filter.mpr ⟨fw,xw,yw⟩))
      exact not_le_of_gt dy (card_le_card_of_injOn _ (fun C hC => act C hC U hu) inj)
    obtain ⟨U,hu,V,hv,uv,vu,hj⟩ := fork D (card_pos.mp pos) dc nl
    obtain ⟨three,cover⟩ := fork_size D U V hu hv uv vu hj
    let t := Y.card - N.card
    have dom : ∀ z : α, ¬ (F.filter fun A => x ∈ A) ⊂ (F.filter fun A => z ∈ A) :=
      fun z h => not_lt_of_ge (mx z) (card_lt_card h)
    let p := fun L : Set α => D.filter fun W => L ⊆ W
    have sx : ∀ L ∈ X, ∀ M ∈ X, p M ⊆ p L → L ⊆ M := by
      intro L hl M hm sub
      obtain ⟨fl,_,yl⟩ := mem_filter.mp hl
      obtain ⟨fm,xm,_⟩ := mem_filter.mp hm
      exact profile_sub F y x hc mydom fl yl fm xm (fun W fw yw xw sw =>
        (mem_filter.mp (sub (mem_filter.mpr ⟨mem_filter.mpr ⟨fw,xw,yw⟩,sw⟩))).2)
    have sy : ∀ L ∈ Y, ∀ M ∈ Y, p M ⊆ p L → L ⊆ M := by
      intro L hl M hm sub
      obtain ⟨fl,xl,_⟩ := mem_filter.mp hl
      obtain ⟨fm,_,ym⟩ := mem_filter.mp hm
      exact profile_sub F x y hc dom fl xl fm ym (fun W fw xw yw sw =>
        (mem_filter.mp (sub (mem_filter.mpr ⟨mem_filter.mpr ⟨fw,xw,yw⟩,sw⟩))).2)
    have ix : Set.InjOn p (↑X : Set (Set α)) := fun L hl M hm e =>
      Set.Subset.antisymm (sx L hl M hm (subset_of_eq e.symm)) (sx M hm L hl (subset_of_eq e))
    have iy : Set.InjOn p (↑Y : Set (Set α)) := fun L hl M hm e =>
      Set.Subset.antisymm (sy L hl M hm (subset_of_eq e.symm)) (sy M hm L hl (subset_of_eq e))
    have nx : ∀ L ∈ X, ¬ ∀ W ∈ D, L ⊆ W := by
      intro L hl sub
      exact left L hl (faithful F x y hc mx L
        (fun W fw xw yw => sub W (mem_filter.mpr ⟨fw,xw,yw⟩)))
    have ny : ∀ C ∈ Y, ¬ ∀ W ∈ D, C ⊆ W := by
      intro C hC sub
      apply right C hC
      intro L hl M hm e
      apply ix hl hm
      change L ∪ C = M ∪ C at e
      ext W
      simp only [p,mem_filter]
      constructor
      · rintro ⟨hw,lw⟩
        have h := Set.union_subset_iff.mpr ⟨lw,sub W hw⟩
        rw [e] at h
        exact ⟨hw,(Set.union_subset_iff.mp h).1⟩
      · rintro ⟨hw,mw⟩
        have h := Set.union_subset_iff.mpr ⟨mw,sub W hw⟩
        rw [← e] at h
        exact ⟨hw,(Set.union_subset_iff.mp h).1⟩
    obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp pos) dc
    have lim := profile_count X Y D T ht
      (fun L hl => fun _ hz => top _ (cross L hl B hb) (Or.inl hz))
      (fun M hm => fun _ hz => top _ (cross A ha M hm) (Or.inr hz))
      cross ix iy nx ny
    let gap := (1 : ℕ)
    have bound : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
        Y.card + gap ≤ (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card := by
      intro P hp Q hq low
      apply pair_bound D Y P Q hp hq act (faithful F x y hc mx (P ∩ Q)
        (fun W fw xw yw => low W (mem_filter.mpr ⟨fw,xw,yw⟩))) gap (by exact Nat.le_refl _)
      intro _ C hC sub
      exact ny C hC (fun W hw => fun _ hz => low W hw (sub hz))
    have four : 4 ≤ D.card := by
      by_contra small
      have c3 : D.card = 3 := by omega
      have lim := bound U hu V hv (cover c3)
      have pu : (D.filter fun W => U ⊆ W).card < D.card :=
        card_lt_card (filter_ssubset.mpr ⟨V,hv,uv⟩)
      have pv : (D.filter fun W => V ⊆ W).card < D.card :=
        card_lt_card (filter_ssubset.mpr ⟨U,hu,vu⟩)
      have le4 := Nat.mul_le_mul (show (D.filter fun W => U ⊆ W).card ≤ 2 by omega)
        (show (D.filter fun W => V ⊆ W).card ≤ 2 by omega)
      unfold gap at lim
      omega
    have edge : D.card = 4 → X.card = Y.card ∧ t = 0 := by
      intro e
      rw [e] at lim
      change X.card + Y.card < 12 at lim
      unfold t
      omega
    have five : 5 ≤ D.card := by
      by_contra small
      have d : D.card = 4 := by omega
      obtain ⟨eq,zero⟩ := edge d
      unfold t at zero
      have cx : X.card = 5 := by omega
      have cy : Y.card = 5 := by omega
      let L := X.image p
      let R := Y.image p
      have cl : L.card = 5 := (card_image_iff.mpr ix).trans cx
      have cr : R.card = 5 := (card_image_iff.mpr iy).trans cy
      have shared : ∀ S ∈ L ∩ R, ∃ A ∈ D, ∀ W, W ∈ S ↔ W ∈ D ∧ A ⊆ W := by
        intro S hs
        obtain ⟨A,ha,ea⟩ := mem_image.mp (mem_inter.mp hs).1
        obtain ⟨B,hb,eb⟩ := mem_image.mp (mem_inter.mp hs).2
        refine ⟨A ∪ B,cross A ha B hb,?_⟩
        intro W
        have wa : W ∈ S ↔ W ∈ D ∧ A ⊆ W := ea ▸ mem_filter
        have wb : W ∈ S ↔ W ∈ D ∧ B ⊆ W := eb ▸ mem_filter
        rw [Set.union_subset_iff]
        exact ⟨fun h => ⟨(wa.mp h).1,(wa.mp h).2,(wb.mp h).2⟩,
          fun h => wa.mpr ⟨h.1,h.2.1⟩⟩
      have many : 6 ≤ (L ∪ R).card := by
        have sub : L ∩ R ⊆ D.image p := by
          intro S hs
          obtain ⟨A,ha,e⟩ := shared S hs
          exact mem_image.mpr ⟨A,ha,Finset.ext fun W => mem_filter.trans (e W).symm⟩
        have le : (L ∩ R).card ≤ D.card := (card_le_card sub).trans card_image_le
        have := card_union_add_card_inter L R
        omega
      have rep : ∀ S ∈ L ∪ R, ∃ A, S = p A ∧ A ⊆ T ∧ ¬ ∀ W ∈ D, A ⊆ W := by
        intro S hs
        rcases mem_union.mp hs with hl|hr
        · obtain ⟨C,hC,rfl⟩ := mem_image.mp hl
          exact ⟨C,rfl,fun _ hz => top _ (cross C hC B hb) (Or.inl hz),nx C hC⟩
        · obtain ⟨C,hC,rfl⟩ := mem_image.mp hr
          exact ⟨C,rfl,fun _ hz => top _ (cross A ha C hC) (Or.inr hz),ny C hC⟩
      have spec : ∀ S ∈ L ∪ R, S ⊆ D ∧ T ∈ S ∧ S ≠ D := by
        intro S hs
        obtain ⟨C,rfl,ct,no⟩ := rep S hs
        exact ⟨filter_subset _ _,mem_filter.mpr ⟨ht,ct⟩,fun e =>
          no fun W hw => (mem_filter.mp (show W ∈ p C from e.symm ▸ hw)).2⟩
      have star := star4 D T (L ∪ R) ht d many spec (by
        intro S hs
        obtain ⟨C,rfl,_,_⟩ := rep S hs
        intro P hp Q hq pq
        exact mem_filter.mpr ⟨hq,fun _ hz => pq ((mem_filter.mp hp).2 hz)⟩)
      have xc : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X := by
        intro P hp Q hq
        obtain ⟨fp,xp,yp⟩ := mem_filter.mp hp
        obtain ⟨fq,_,yq⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨hc P fp Q fq,Or.inl xp,fun h => Or.elim h yp yq⟩
      have yc : ∀ A ∈ Y, ∀ B ∈ Y, A ∪ B ∈ Y := by
        intro P hp Q hq
        obtain ⟨fp,xp,yp⟩ := mem_filter.mp hp
        obtain ⟨fq,xq,_⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨hc P fp Q fq,fun h => Or.elim h xp xq,Or.inl yp⟩
      have tl := top_profile4 D X T d cx ht xc p (fun _ _ => mem_filter)
        (fun S hs => spec S (mem_union_left _ hs)) cl
      have tr := top_profile4 D Y T d cy ht yc p (fun _ _ => mem_filter)
        (fun S hs => spec S (mem_union_right _ hs)) cr
      apply overload4 D T L R d ht cl cr tl tr spec shared top star
      intro W hw wt
      have count : ∀ Z : Finset (Set α), Set.InjOn p (↑Z : Set (Set α)) →
          ((Z.image p).filter fun S => W ∈ S).card = (Z.filter fun A => A ⊆ W).card := by
        intro Z iz
        rw [filter_image,card_image_of_injOn (iz.mono (show
          (↑(Z.filter fun A => W ∈ p A) : Set (Set α)) ⊆ ↑Z from fun _ h => (mem_filter.mp h).1))]
        congr 1
        ext C
        simp only [mem_filter,p,hw,true_and]
      unfold L R
      rw [count X ix,count Y iy]
      apply demand4 F X Y D T W hw wt top star _ _ _ _ cx cy d
      · intro z
        have := rare z
        omega
      · intro C hC
        obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hc W fw C hC,Or.inl xw,Or.inl yw⟩
      · exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      · exact disjoint_left.mpr fun _ l r => (mem_filter.mp r).2.1 (mem_filter.mp l).2.1
      · apply disjoint_left.mpr
        intro C cc dd
        obtain ⟨_,xx,yy⟩ := mem_filter.mp dd
        exact (mem_union.mp cc).elim (fun l => (mem_filter.mp l).2.2 yy)
          (fun r => (mem_filter.mp r).2.1 xx)
    by_cases eq : X.card = Y.card
    · unfold gap at bound
      obtain ⟨z,_,_,hz⟩ := h1 α F x y D.card t hc xy five
        (show N.card = D.card + 1 by omega)
        (show X.card = D.card + 1 + t by unfold t; omega)
        (show Y.card = D.card + 1 + t by unfold t; omega) rfl left right nl lim sx sy bound
      have := rare z
      unfold t at hz
      omega
    · unfold gap at bound
      let r := X.card - Y.card
      obtain ⟨z,_,_,hz⟩ := h2 α F x y D.card t r hc xy five
        (show 0 < r by unfold r; omega)
        (show N.card = D.card + r + 1 by unfold r; omega)
        (show X.card = D.card + 2*r + 1 + t by unfold t r; omega)
        (show Y.card = D.card + r + 1 + t by unfold t r; omega) rfl left right nl lim sx sy bound
      have := rare z
      unfold t r at hz
      omega
end OMA.R_wp_frankl_conjecture_R3
