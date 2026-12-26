import OMAReductions.R_oeis_a079104_R1_H2_R1

-- Step oeis-a079104.R1.H2.R1.H1
-- Credit: @yi908478-oss
-- Source: https://oeis.org/A079104
-- See J. Myers, The Minimum Number of Monotone Subsequences, EJC 9(2) (2002), R4.
-- This file verifies a finite lower bound in the reduction by @NotAnonymous33.

/-!
Split the ordered positions into a prefix and a suffix. Assign each suffix
position its pair of longest increasing and decreasing tail lengths, excluding
the position itself. These pairs are distinct. Count monotone quadruples by
the first suffix position used, distinguishing also the last prefix position
and how many prefix positions occur. The resulting lower bound is additive.

A table row bounds the number already counted in the prefix, the cost of
each rank pair and three counts at each gap in the value order. Each move
appends the least remaining position. A row may underestimate the actual
counts. Every move must either violate the degree hypothesis, certify a lower
bound by summing rank deficits, or point to a compatible row of the next
layer (possibly after reversing value order). Only gaps occupied by actual
remaining values need to be tracked. The numerical tables have no trusted
status. Lean checks them by kernel reduction, and the induction below proves
that acceptance implies the required lower bound.
-/

/- Standalone lemmas for the finite monotone-quadruple certificate. -/
namespace A079104

theorem suffix_rank_inj {α : Type*} [LinearOrder α]
    (R : Finset α) (i j : α → ℕ)
    (h : ∀ x ∈ R, ∀ y ∈ R, x < y → i y < i x ∨ j y < j x) :
    Set.InjOn (fun x => (i x, j x)) (R : Set α) := by
  intro x hx y hy he
  have hi : i x = i y := congrArg Prod.fst he
  have hj : j x = j y := congrArg Prod.snd he
  rcases lt_trichotomy x y with hl | heq | hg
  · have := h x hx y hy hl
    omega
  · exact heq
  · have := h y hy x hx hg
    omega

/-- Charge each suffix point to its distinct cell. A certificate threshold
    at the largest size also proves the bound at all compatible sizes. -/
theorem threshold_bound {α β : Type*} [DecidableEq β]
    (R : Finset α) (K : Finset β) (rank : α → β)
    (D : α → ℕ) (W : β → ℕ) (s m h N t L F T M : ℕ)
    (hinj : Set.InjOn rank (R : Set α)) (hmaps : ∀ x ∈ R, rank x ∈ K)
    (hbound : ∀ x ∈ R, W (rank x) ≤ D x)
    (htotal : s + ∑ x ∈ R, D x ≤ M)
    (hcard : R.card = m - h)
    (hh : h ≤ m) (hm : m ≤ N) (ht : t ≤ L)
    (hgoal : F + (N - m) * L = T)
    (hcert : T + ∑ z ∈ K, (t - W z) ≤ s + (N - h) * t) :
    F ≤ M := by
  have hpt : R.card * t ≤ (∑ x ∈ R, D x) + ∑ x ∈ R, (t - W (rank x)) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ R, t := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        have := hbound x hx
        omega
  have him : R.image rank ⊆ K := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hmaps x hx
  have he : (∑ x ∈ R, (t - W (rank x))) ≤ ∑ z ∈ K, (t - W z) := by
    calc
      _ = ∑ z ∈ R.image rank, (t - W z) := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset him
  have hsplit : N - h = R.card + (N - m) := by omega
  rw [hsplit, Nat.add_mul] at hcert
  have := Nat.mul_le_mul_left (N - m) ht
  omega

def four (x : ℕ) := (x/3).choose 4 + ((x+1)/3).choose 4 + ((x+2)/3).choose 4

theorem five_sizes (m : ℕ) (a : 13 ≤ m) (b : m ≤ 17) :
    let q := (m-1)/3
    let N := if q = 4 then 15 else 17
    let T := if q = 4 then 15 else 35
    four m + (N-m) * q.choose 3 = T := by
  interval_cases m <;> decide +kernel

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def Inc (f : α → β) (T : Finset α) : Prop :=
  ∀ y ∈ T, ∀ z ∈ T, y < z → f y < f z

def Tail (s : Finset α) (f : α → β) (x : α) (T : Finset α) : Prop :=
  T ⊆ s ∧ (∀ y ∈ T, x < y ∧ f x < f y) ∧ Inc f T

theorem Tail.chain {s T : Finset α} {f : α → β} {x : α}
    (h : Tail s f x T) : Inc f (insert x T) := by
  intro y hy z hz hyz
  rcases mem_insert.mp hy with rfl | hyt
  · rcases mem_insert.mp hz with rfl | hz
    · exact False.elim ((lt_irrefl _) hyz)
    · exact (h.2.1 _ hz).2
  · rcases mem_insert.mp hz with rfl | hz
    · exact False.elim (not_lt_of_ge (h.2.1 y hyt).1.le hyz)
    · exact h.2.2 y hyt z hz hyz

theorem Tail.size {s T : Finset α} {f : α → β} {x : α}
    (h : Tail s f x T) : (insert x T).card = T.card + 1 :=
  card_insert_of_notMem fun hx => (lt_irrefl _) (h.2.1 x hx).1

theorem maxTail (s : Finset α) (f : α → β) (x : α) :
    ∃ T, Tail s f x T ∧ ∀ U, Tail s f x U → U.card ≤ T.card := by
  classical
  let B := s.powerset.filter (Tail s f x)
  have hn : B.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [B,Tail,Inc]
  obtain ⟨T,hT,H⟩ := B.exists_max_image Finset.card hn
  refine ⟨T,(mem_filter.mp hT).2, fun U hu => H U ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr hu.1,hu⟩

noncomputable def rankLen (s : Finset α) (f : α → β) (x : α) :=
  (Classical.choose (maxTail s f x)).card

theorem rankLt (s : Finset α) (f : α → β) {x y : α}
    (hy : y ∈ s) (h : x < y) (hf : f x < f y) :
    rankLen s f y < rankLen s f x := by
  let T := Classical.choose (maxTail s f y)
  have ht : Tail s f y T := (Classical.choose_spec (maxTail s f y)).1
  have hu : Tail s f x (insert y T) := by
    refine ⟨insert_subset hy ht.1, ?_, ht.chain⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨h,hf⟩
    · exact ⟨h.trans (ht.2.1 z hz).1,hf.trans (ht.2.1 z hz).2⟩
  have k := (Classical.choose_spec (maxTail s f x)).2 _ hu
  rw [ht.size] at k
  exact k

theorem rankBound (s : Finset α) (f : α → β) {x : α} {q : ℕ}
    (hx : x ∈ s) (h : ∀ T ⊆ s, Inc f T → T.card ≤ q) :
    rankLen s f x < q := by
  have ht := (Classical.choose_spec (maxTail s f x)).1
  have hle := h _ (insert_subset hx ht.1) ht.chain
  rw [ht.size] at hle
  exact hle

theorem rankGrid (s : Finset α) (f : α → β) (hf : Function.Injective f) :
    Set.InjOn (fun x => (rankLen s f x, rankLen s (fun a => OrderDual.toDual (f a)) x))
      (s : Set α) := by
  let g := fun a => OrderDual.toDual (f a)
  have sep : ∀ x ∈ s, ∀ y ∈ s, x < y →
      (rankLen s f x, rankLen s g x) ≠ (rankLen s f y, rankLen s g y) := by
    intro x _ y hy h e
    rcases lt_or_gt_of_ne (hf.ne h.ne) with hl | hg
    · exact (rankLt s f hy h hl).ne (congrArg Prod.fst e.symm)
    · exact (rankLt s g hy h hg).ne (congrArg Prod.snd e.symm)
  intro x hx y hy e
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (sep x hx y hy h e)
  · exact h
  · exact False.elim (sep y hy x hx h e.symm)

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem cut_count (M : Finset (Finset α)) (R : Finset α) :
    (M.filter fun T => ∀ x ∈ T, x ∉ R).card +
    (∑ x ∈ R, (M.filter fun T => x ∈ T ∧ ∀ y ∈ T, y ∈ R → x ≤ y).card) ≤ M.card := by
  classical
  let D := fun (T : Finset α) (x : α) => x ∈ T ∧ ∀ y ∈ T, y ∈ R → x ≤ y
  have e (x : α) : (M.filter fun T => x ∈ T ∧ ∀ y ∈ T, y ∈ R → x ≤ y).card =
      ∑ T ∈ M, if D T x then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    simp [D]
  have a : (M.filter fun T => ∀ x ∈ T, x ∉ R).card =
      ∑ T ∈ M, if (∀ x ∈ T, x ∉ R) then (1 : ℕ) else 0 := by
    rw [← sum_filter]; simp
  rw [a, sum_congr (s₂ := R) rfl (fun x _ => e x), sum_comm, ← sum_add_distrib]
  calc
    _ ≤ ∑ _T ∈ M, (1:ℕ) := by
      refine sum_le_sum fun T _ => ?_
      rw [← sum_filter]
      by_cases h : ∀ x ∈ T, x ∉ R
      · have h0 : R.filter (D T) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hr,hx'⟩ := mem_filter.mp hx
          exact h x hx'.1 hr
        simp [h0]
        split <;> decide
      · have h1 : (R.filter (D T)).card ≤ 1 := by
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨xr,xt,mx⟩ := mem_filter.mp hx
          obtain ⟨yr,yt,my⟩ := mem_filter.mp hy
          exact le_antisymm (mx y yt yr) (my x xt xr)
        simpa [h] using h1
    _ = _ := by simp

theorem grid_cut (M : Finset (Finset α)) (R : Finset α) (f : α → β)
    (hf : Function.Injective f) (q s m h N t L F T : ℕ) (W : ℕ × ℕ → ℕ)
    (hr : R.card = m - h) (hh : h ≤ m) (hm : m ≤ N) (ht : t ≤ L)
    (hgoal : F + (N - m) * L = T)
    (up : ∀ U ⊆ R, Inc f U → U.card ≤ q)
    (down : ∀ U ⊆ R, Inc (fun x => OrderDual.toDual (f x)) U → U.card ≤ q)
    (pre : s ≤ (M.filter fun A => ∀ x ∈ A, x ∉ R).card)
    (cell : ∀ x ∈ R,
       W (rankLen R f x, rankLen R (fun a => OrderDual.toDual (f a)) x) ≤
       (M.filter fun A => x ∈ A ∧ ∀ y ∈ A, y ∈ R → x ≤ y).card)
    (cert : T + ∑ z ∈ range q ×ˢ range q, (t - W z) ≤ s + (N - h) * t) :
    F ≤ M.card := by
  refine threshold_bound R (range q ×ˢ range q) _
    (fun x => (M.filter fun A => x ∈ A ∧ ∀ y ∈ A, y ∈ R → x ≤ y).card)
    W s m h N t L F T M.card (rankGrid R f hf) ?_ cell ?_ hr hh hm ht hgoal cert
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (rankBound R f hx up),
      mem_range.mpr (rankBound R _ hx down)⟩
  · exact le_trans (Nat.add_le_add_right pre _) (cut_count M R)

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem Tail.sub {s T : Finset α} {f : α → β} {x : α}
    (h : Tail s f x T) {U : Finset α} (hu : U ⊆ T) : Tail s f x U :=
  ⟨hu.trans h.1, fun y hy => h.2.1 y (hu hy),
    fun y hy z hz => h.2.2 y (hu hy) z (hu hz)⟩

theorem Tail.away {s T : Finset α} {f : α → β} {x : α}
    (h : Tail s f x T) : x ∉ T := fun hx => (lt_irrefl _) (h.2.1 x hx).1

theorem suffix_alone (s R : Finset α) (f : α → β) (x : α)
    (hs : R ⊆ s) (hx : x ∈ R)
    (M : Finset (Finset α))
    (hM : ∀ U ⊆ s, U.card = 4 →
      (Inc f U ∨ Inc (fun a => OrderDual.toDual (f a)) U) → U ∈ M) :
    (rankLen R f x).choose 3 + (rankLen R (fun a => OrderDual.toDual (f a)) x).choose 3 ≤
      (M.filter fun U => U ⊆ R ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ R → x ≤ y).card := by
  let g := fun a => OrderDual.toDual (f a)
  let A := Classical.choose (maxTail R f x)
  let B := Classical.choose (maxTail R g x)
  have ha : Tail R f x A := (Classical.choose_spec (maxTail R f x)).1
  have hb : Tail R g x B := (Classical.choose_spec (maxTail R g x)).1
  let C := A.powersetCard 3 ∪ B.powersetCard 3
  have dis : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨atA,ct⟩ := mem_powersetCard.mp ht
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
    have u : f x < f y := (ha.2.1 y (atA hy)).2
    have v : f y < f x := (hb.2.1 y ((mem_powersetCard.mp hu).1 hy)).2
    exact (lt_asymm u v)
  have both : ∀ T ∈ C, (Tail R f x T ∨ Tail R g x T) ∧ T.card = 3 := by
    intro T h
    rcases mem_union.mp h with ha' | hb'
    · obtain ⟨u,c⟩ := mem_powersetCard.mp ha'
      exact ⟨Or.inl (ha.sub u),c⟩
    · obtain ⟨u,c⟩ := mem_powersetCard.mp hb'
      exact ⟨Or.inr (hb.sub u),c⟩
  have away (T : Finset α) (ht : T ∈ C) : x ∉ T :=
    (both T ht).1.elim (fun h => h.away) (fun h => h.away)
  have inj : Set.InjOn (fun T : Finset α => insert x T) (C : Set (Finset α)) := by
    intro T ht U hu e
    have he := congrArg (fun V : Finset α => V.erase x) e
    simpa [erase_insert (away T ht),erase_insert (away U hu)] using he
  have ce : C.card = A.card.choose 3 + B.card.choose 3 := by
    unfold C
    rw [card_union_of_disjoint dis, card_powersetCard, card_powersetCard]
  change A.card.choose 3 + B.card.choose 3 ≤ _
  rw [← ce, ← card_image_of_injOn inj]
  apply card_le_card
  intro U hu
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨h,c⟩ := both T ht
  have hm : insert x T ⊆ R :=
    insert_subset hx (h.elim (fun t => t.1) (fun t => t.1))
  have hc : (insert x T).card = 4 := by rw [card_insert_of_notMem (away T ht), c]
  have hi : Inc f (insert x T) ∨ Inc g (insert x T) :=
    h.imp (fun t => t.chain) (fun t => t.chain)
  refine mem_filter.mpr ⟨hM _ (hm.trans hs) hc hi, hm, mem_insert_self _ _, ?_⟩
  intro y hy _
  rcases mem_insert.mp hy with he | hy'
  · exact he.ge
  · exact h.elim (fun t => (t.2.1 y hy').1.le) (fun t => (t.2.1 y hy').1.le)

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem crossing_piece (s R : Finset α) (f : α → β) (x y : α)
    (hs : R ⊆ s) (hy : y ∈ R) (xy : x < y) (fxy : f x < f y)
    (k : ℕ) (hk : k ≤ 3) (C M : Finset (Finset α))
    (hC : ∀ B ∈ C, B ⊆ s ∧ B.card = k ∧ x ∈ B ∧ (∀ z ∈ B, z ≤ x) ∧ Inc f B)
    (hM : ∀ A ⊆ s, A.card = 4 → Inc f A → A ∈ M) :
    C.card * (rankLen R f y).choose (3-k) ≤
      (M.filter fun A => x ∈ A ∧ y ∈ A ∧ (∀ z ∈ A, z ≤ x ∨ y ≤ z) ∧
        (A.filter (fun z => z ≤ x)).card = k).card := by
  let T := Classical.choose (maxTail R f y)
  have ht : Tail R f y T := (Classical.choose_spec (maxTail R f y)).1
  let D := C ×ˢ T.powersetCard (3-k)
  let F := fun p : Finset α × Finset α => p.1 ∪ insert y p.2
  have bound (p) (hp : p ∈ D) (a : α) (ha : a ∈ p.1) : a ≤ x :=
    (hC _ (mem_product.mp hp).1).2.2.2.1 a ha
  have after (p) (hp : p ∈ D) : Tail R f y p.2 :=
    ht.sub (mem_powersetCard.mp (mem_product.mp hp).2).1
  have bound' (p) (hp : p ∈ D) (b : α) (hb : b ∈ insert y p.2) : y ≤ b := by
    rcases mem_insert.mp hb with h | h
    · exact h.ge
    · exact ((after p hp).2.1 b h).1.le
  have left (p) (hp : p ∈ D) : (F p).filter (fun z => z ≤ x) = p.1 := by
    ext a
    rw [mem_filter]
    constructor
    · rintro ⟨ha,hax⟩
      exact (mem_union.mp ha).resolve_right fun h => xy.not_ge ((bound' p hp a h).trans hax)
    · exact fun ha => ⟨mem_union_left _ ha,bound p hp a ha⟩
  have right (p) (hp : p ∈ D) : (F p).filter (fun z => y < z) = p.2 := by
    ext a
    rw [mem_filter]
    constructor
    · rintro ⟨ha,hya⟩
      have hb := (mem_union.mp ha).resolve_left fun h => (xy.trans hya).not_ge (bound p hp a h)
      exact (mem_insert.mp hb).resolve_left hya.ne'
    · exact fun ha => ⟨mem_union_right _ (mem_insert_of_mem ha),((after p hp).2.1 a ha).1⟩
  have inj : Set.InjOn F (D : Set (Finset α × Finset α)) := by
    intro p hp q hq he
    apply Prod.ext
    · rw [← left p hp, ← left q hq, he]
    · rw [← right p hp, ← right q hq, he]
  have de : D.card = C.card * (rankLen R f y).choose (3-k) := by
    unfold D
    rw [card_product,card_powersetCard]
    rfl
  rw [← de, ← card_image_of_injOn inj]
  apply card_le_card
  intro A ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨s1,c1,x1,_,i1⟩ := hC _ (mem_product.mp hp).1
  have t := after p hp
  have c2 := (mem_powersetCard.mp (mem_product.mp hp).2).2
  have sub : F p ⊆ s := union_subset s1 ((insert_subset hy t.1).trans hs)
  have cr : ∀ a ∈ p.1, ∀ b ∈ insert y p.2, a < b :=
    fun a ha b hb => lt_of_le_of_lt (bound p hp a ha) (lt_of_lt_of_le xy (bound' p hp b hb))
  have dis : Disjoint p.1 (insert y p.2) :=
    disjoint_left.mpr fun a ha hb => (lt_irrefl _) (cr a ha a hb)
  have sz : (F p).card = 4 := by
    unfold F
    rw [card_union_of_disjoint dis, c1, t.size,c2]
    omega
  have inc : Inc f (F p) := by
    intro a ha b hb ab
    rcases mem_union.mp ha with al | ar <;> rcases mem_union.mp hb with bl | br
    · exact i1 a al b bl ab
    · have u : f a ≤ f x := by
        rcases (bound p hp a al).eq_or_lt with e | l
        · exact le_of_eq (congrArg f e)
        · exact (i1 a al x x1 l).le
      have v : f y ≤ f b := by
        rcases (bound' p hp b br).eq_or_lt with e | l
        · exact le_of_eq (congrArg f e)
        · exact (t.chain y (mem_insert_self _ _) b br l).le
      exact lt_of_le_of_lt u (lt_of_lt_of_le fxy v)
    · exact False.elim (lt_asymm ab (cr b bl a ar))
    · exact t.chain a ar b br ab
  refine mem_filter.mpr ⟨hM _ sub sz inc,mem_union_left _ x1,
    mem_union_right _ (mem_insert_self _ _), ?_, ?_⟩
  · intro z hz
    exact (mem_union.mp hz).imp (bound p hp z) (bound' p hp z)
  · rw [left p hp,c1]

end A079104

namespace A079104
open Finset
variable {α : Type*} [LinearOrder α]

def crossGroup (M : Finset (Finset α)) (y : α) (p : α × ℕ) : Finset (Finset α) :=
  M.filter fun A => p.1 ∈ A ∧ y ∈ A ∧ (∀ z ∈ A, z ≤ p.1 ∨ y ≤ z) ∧
    (A.filter (fun z => z ≤ p.1)).card = p.2

def inSuffix (M : Finset (Finset α)) (R : Finset α) (y : α) :=
  M.filter fun U => U ⊆ R ∧ y ∈ U ∧ ∀ z ∈ U, z ∈ R → y ≤ z

def firstAt (M : Finset (Finset α)) (R : Finset α) (y : α) :=
  M.filter fun U => y ∈ U ∧ ∀ z ∈ U, z ∈ R → y ≤ z

theorem collect_groups (M : Finset (Finset α)) (R P : Finset α) (K : Finset ℕ)
    (y : α) (hy : y ∈ R) (sep : ∀ u ∈ P, ∀ v ∈ R, u < v) :
    (inSuffix M R y).card + (∑ p ∈ P ×ˢ K, (crossGroup M y p).card) ≤ (firstAt M R y).card := by
  let D := P ×ˢ K
  let G := crossGroup M y
  have hp (p : α × ℕ) (h : p ∈ D) : p.1 ∈ P := (mem_product.mp h).1
  have pair : (D : Set (α × ℕ)).PairwiseDisjoint G := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro U u v
    obtain ⟨_,ax,_,gapA,sizeA⟩ := mem_filter.mp u
    obtain ⟨_,bx,_,gapB,sizeB⟩ := mem_filter.mp v
    have ab := (gapB a.1 ax).resolve_right (sep _ (hp a ha) _ hy).not_ge
    have ba := (gapA b.1 bx).resolve_right (sep _ (hp b hb) _ hy).not_ge
    have eq := le_antisymm ab ba
    apply ne
    apply Prod.ext eq
    rw [← sizeA, ← sizeB, eq]
  have dis : Disjoint (inSuffix M R y) (D.biUnion G) := by
    apply disjoint_left.mpr
    intro U hu hw
    obtain ⟨p,hp',h⟩ := mem_biUnion.mp hw
    have up : p.1 ∈ R := (mem_filter.mp hu).2.1 (mem_filter.mp h).2.1
    exact (lt_irrefl _) (sep _ (hp p hp') _ up)
  change (inSuffix M R y).card + (∑ p ∈ D, (G p).card) ≤ _
  rw [← card_biUnion pair, ← card_union_of_disjoint dis]
  apply card_le_card
  intro U hu
  rcases mem_union.mp hu with a | b
  · obtain ⟨hm,_,h⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨hm,h⟩
  · obtain ⟨p,hp',h⟩ := mem_biUnion.mp b
    obtain ⟨hm,_,uy,gap,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,uy,fun z hz zr =>
      (gap z hz).resolve_left (sep _ (hp p hp') _ zr).not_ge⟩

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

noncomputable def beforeSets (P : Finset α) (f : α → β) (x : α) (k : ℕ) : Finset (Finset α) := by
  classical
  exact (P.powersetCard k).filter fun B => x ∈ B ∧ (∀ z ∈ B, z ≤ x) ∧ Inc f B

noncomputable def dirCost (P : Finset α) (f : α → β) (x : α) (r : ℕ) : ℕ :=
  ∑ k ∈ ({1,2,3} : Finset ℕ), (beforeSets P f x k).card * r.choose (3-k)

theorem direction_bound (s P R : Finset α) (f : α → β) (x y : α)
    (hp : P ⊆ s) (hs : R ⊆ s) (hy : y ∈ R) (xy : x < y) (fxy : f x < f y)
    (M : Finset (Finset α)) (hM : ∀ A ⊆ s, A.card = 4 → Inc f A → A ∈ M) :
    dirCost P f x (rankLen R f y) ≤
      ∑ k ∈ ({1,2,3} : Finset ℕ), (crossGroup M y (x,k)).card := by
  apply sum_le_sum
  intro k hk
  have k3 : k ≤ 3 := by simp at hk; omega
  refine crossing_piece s R f x y hs hy xy fxy k k3 (beforeSets P f x k) M ?_ hM
  intro B hB
  classical
  unfold beforeSets at hB
  obtain ⟨hb,hr⟩ := mem_filter.mp hB
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
  exact ⟨sub.trans hp,sz,hr⟩

noncomputable def weight (P : Finset α) (f : α → β) (i j : ℕ) : ℕ :=
  i.choose 3 + j.choose 3 +
    ∑ x ∈ P, min (dirCost P f x i) (dirCost P (fun a => OrderDual.toDual (f a)) x j)

theorem first_suffix_lower (s R P : Finset α) (f : α → β) (hf : Function.Injective f)
    (hp : P ⊆ s) (hs : R ⊆ s) (sep : ∀ x ∈ P, ∀ y ∈ R, x < y)
    (M : Finset (Finset α)) (hM : ∀ A ⊆ s, A.card = 4 →
      (Inc f A ∨ Inc (fun a => OrderDual.toDual (f a)) A) → A ∈ M)
    (y : α) (hy : y ∈ R) :
    weight P f (rankLen R f y) (rankLen R (fun a => OrderDual.toDual (f a)) y)
      ≤ (firstAt M R y).card := by
  let K : Finset ℕ := {1,2,3}
  have all := collect_groups M R P K y hy sep
  rw [sum_product] at all
  refine le_trans (Nat.add_le_add (suffix_alone s R f y hs hy M hM) ?_) all
  apply sum_le_sum
  intro x hx
  have xy := sep x hx y hy
  rcases lt_or_gt_of_ne (hf.ne xy.ne) with h | h
  · exact le_trans (min_le_left _ _) (direction_bound s P R f x y hp hs hy xy h M
      (fun A ha h4 z => hM A ha h4 (Or.inl z)))
  · exact le_trans (min_le_right _ _) (direction_bound s P R (fun a => OrderDual.toDual (f a))
      x y hp hs hy xy h M (fun A ha h4 z => hM A ha h4 (Or.inr z)))

end A079104

namespace A079104
open Finset
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem terminal (M : Finset (Finset α)) (S P R : Finset α) (f : α → β)
    (hf : Function.Injective f) (q s m h N t L F T : ℕ) (W : ℕ × ℕ → ℕ)
    (hr : R.card = m - h) (hh : h ≤ m) (hm : m ≤ N) (ht : t ≤ L)
    (hgoal : F + (N - m) * L = T)
    (hp : P ⊆ S) (hs : R ⊆ S) (sep : ∀ x ∈ P, ∀ y ∈ R, x < y)
    (chains : ∀ U ⊆ S, Inc f U ∨ Inc (fun x => OrderDual.toDual (f x)) U → U.card ≤ q)
    (hM : ∀ A ⊆ S, A.card = 4 →
        (Inc f A ∨ Inc (fun a => OrderDual.toDual (f a)) A) → A ∈ M)
    (pre : s ≤ (M.filter fun A => ∀ x ∈ A, x ∉ R).card)
    (dom : ∀ i < q, ∀ j < q, W (i,j) ≤ weight P f i j)
    (cert : T + ∑ z ∈ range q ×ˢ range q, (t - W z) ≤ s + (N - h) * t) :
    F ≤ M.card := by
  have up : ∀ U ⊆ R, Inc f U → U.card ≤ q :=
    fun U u v => chains U (u.trans hs) (Or.inl v)
  have down : ∀ U ⊆ R, Inc (fun x => OrderDual.toDual (f x)) U → U.card ≤ q :=
    fun U u v => chains U (u.trans hs) (Or.inr v)
  refine grid_cut M R f hf q s m h N t L F T W hr hh hm ht hgoal up down pre ?_ cert
  intro y hy
  have h := dom _ (rankBound R f hy up) _ (rankBound R _ hy down)
  exact h.trans (first_suffix_lower S R P f hf hp hs sep M hM y hy)

end A079104

namespace A079104

abbrev Layer := List (List Nat)

def capQ (q : Nat) : Nat := if q == 4 then 4 else 10
def topSize (q : Nat) : Nat := if q == 4 then 15 else 17
def minSize (q : Nat) : Nat := if q == 4 then 13 else 16
def goalQ (q : Nat) : Nat := if q == 4 then 15 else 35
def b2 (i : Nat) : Nat := i * (i-1) / 2
def b3 (i : Nat) : Nat := i * (i-1) * (i-2) / 6

def everyIdx (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i && everyIdx p i

def sumIdx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + sumIdx f i

def rowAt (a : Layer) (j : Nat) : Option Nat :=
  match a[j / 32]? with
  | none => none
  | some b => b[j % 32]?

def prefixCost (r : Nat) : Nat := r &&& 255
def digitAt (r i : Nat) : Nat := (r >>> (8+4*i)) &&& 15
def gapField (q r g slotId : Nat) : Nat := digitAt r (q*q+3*g+slotId)
def moveCode (q h r g : Nat) : Nat :=
  (r >>> (8+4*(q*q+3*(h+1))+12*g)) &&& 4095

def fieldsOK (q h r : Nat) : Bool :=
  everyIdx (fun i => Nat.ble (digitAt r i) (capQ q)) (q*q+3*(h+1))

def initOK (q r : Nat) : Bool :=
  prefixCost r == 0 &&
  everyIdx (fun i => digitAt r i == b3 (i / q) + b3 (i % q)) (q*q) &&
  everyIdx (fun t => gapField q r 0 t == 0) 3

-- Use the uncapped right hand side. The next row's fields are checked separately.
def newWeight (q h r g a b u : Nat) : Nat :=
  let i := u / q
  let j := u % q
  digitAt r u + min (a+g*i+b2 i) (b+(h-g)*j+b2 j)

def gapOK (q h r g a b dest : Nat) (mirror : Bool) (x : Nat) : Bool :=
  let onLeft := Nat.ble x g
  let old := if onLeft then x else x-1
  let z := gapField q r old 2 + (if onLeft then b else a)
  if Nat.ble (capQ q) z then true
  else
    let t := if mirror then h+1-x else x
    let l := gapField q r old 0 + (if onLeft then 0 else g)
    let v := gapField q r old 1 + (if onLeft then h-g else 0)
    Nat.ble (gapField q dest t 2) z &&
    Nat.ble (gapField q dest t (if mirror then 1 else 0)) l &&
    Nat.ble (gapField q dest t (if mirror then 0 else 1)) v

def moveOK (q h : Nat) (nxtLayer : Layer) (r g : Nat) : Bool :=
  let tag := moveCode q h r g
  let c := gapField q r g 2
  if tag == 11 then c == capQ q
  else
    let a := gapField q r g 0
    let b := gapField q r g 1
    let s := prefixCost r + c
    let w := newWeight q h r g a b
    Nat.ble (c+1) (capQ q) &&
      (if Nat.ble tag 10 then
        Nat.ble tag (capQ q) &&
        Nat.ble (goalQ q + sumIdx (fun u => tag - w u) (q*q))
                (s + (topSize q - (h+1))*tag)
       else
        match rowAt nxtLayer ((tag-12) / 2) with
        | none => false
        | some dest =>
          let mirror := (tag % 2 == 1)
          Nat.ble (prefixCost dest) s &&
          everyIdx (fun u =>
            let t := if mirror then (u%q)*q+u/q else u
            Nat.ble (digitAt dest t) (w u)) (q*q) &&
          everyIdx (gapOK q h r g a b dest mirror) (h+2))

def rowOK (q h : Nat) (nxtLayer : Layer) (r : Nat) : Bool :=
  fieldsOK q h r && everyIdx (moveOK q h nxtLayer r) (h+1)

def blockOK (q h : Nat) (nxtLayer : Layer) (b : List Nat) : Bool :=
  b.all (rowOK q h nxtLayer)

def auditFrom (q : Nat) : Nat → List Layer → Bool
  | _, [] => true
  | h, a :: rest =>
    Nat.ble (h+1) (minSize q) &&
    a.all (blockOK q h (rest.headD [])) &&
    auditFrom q (h+1) rest

def audit (q : Nat) (tables : List Layer) : Bool :=
  match rowAt (tables.headD []) 0 with
  | none => false
  | some r => (q == 4 || q == 5) && initOK q r && auditFrom q 0 tables

theorem verifyList {α : Type} (f : α → Bool) (x : α) (xs : List α)
    (hx : f x = true) (hxs : xs.all f = true) : (x::xs).all f = true := by
  simp [hx,hxs]
theorem verifyStep (q h : Nat) (a : Layer) (rest : List Layer)
    (b : Nat.ble (h+1) (minSize q) = true)
    (hx : a.all (blockOK q h (rest.headD [])) = true)
    (hxs : auditFrom q (h+1) rest = true) :
    auditFrom q h (a::rest) = true := by
  rw [auditFrom, b, hx, hxs]
  rfl

open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]
abbrev back (f : α → β) : α → βᵒᵈ := fun a => OrderDual.toDual (f a)
def lower (P : Finset α) (f : α → β) (x : α) : Finset α := P.filter (fun a => f a < f x)
noncomputable def rising (P : Finset α) (f : α → β) (k : ℕ) : Finset (Finset α) := by
  classical
  exact (P.powersetCard k).filter fun T => Inc f T
noncomputable def cnt (P : Finset α) (f : α → β) (x : α) (k : ℕ) : ℕ :=
  (rising (lower P f x) f k).card
noncomputable def gain (P : Finset α) (f : α → β) (x : α) : ℕ :=
  cnt P f x 3 + cnt P (back f) x 3
end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

private theorem w26_mono (P : Finset α) (f : α → β) (x y : α) (i : ℕ) :
    dirCost P f y i ≤ dirCost (insert x P) f y i := by
  classical
  apply sum_le_sum
  intro k _
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro T h
  unfold beforeSets at *
  obtain ⟨hk,ht⟩ := mem_filter.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hk
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (subset_insert x P),hc⟩,ht⟩

private theorem w26_extend (P : Finset α) (f : α → β) (x : α)
    (hx : ∀ a ∈ P, a < x) (k : ℕ) :
    cnt P f x k ≤ (beforeSets (insert x P) f x (k+1)).card := by
  classical
  unfold cnt rising beforeSets
  have away (T : Finset α) (ht : T ∈ (lower P f x).powersetCard k) : x ∉ T := by
    intro h
    exact lt_irrefl _ (mem_filter.mp ((mem_powersetCard.mp ht).1 h)).2
  have inj : Set.InjOn (fun T : Finset α => insert x T)
      (↑(((lower P f x).powersetCard k).filter (Inc f)) : Set (Finset α)) := by
    intro T ht U hu e
    have he := congrArg (fun V : Finset α => V.erase x) e
    simpa [erase_insert (away T (mem_filter.mp ht).1),
      erase_insert (away U (mem_filter.mp hu).1)] using he
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro U hu
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨hk,hi⟩ := mem_filter.mp ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hk
  have sub : T ⊆ P := hs.trans (filter_subset _ _)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert x sub, ?_⟩,
    mem_insert_self _ _, ?_, ?_⟩
  · rw [card_insert_of_notMem (away T hk), hc]
  · intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact le_rfl
    · exact (hx z (sub h)).le
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | h
    · rcases mem_insert.mp hb with rfl | g
      · exact (lt_irrefl _ hab).elim
      · exact (lt_asymm hab (hx _ (sub g))).elim
    · rcases mem_insert.mp hb with rfl | g
      · exact (mem_filter.mp (hs h)).2
      · exact hi a h b g hab

private theorem w26_small (P : Finset α) (f : α → β) (x : α)
    (k : ℕ) (hk : k ≤ 1) : cnt P f x k = (lower P f x).card.choose k := by
  classical
  unfold cnt rising
  rw [filter_true_of_mem, card_powersetCard]
  intro T ht a ha b hb hab
  have hc : T.card ≤ 1 := (mem_powersetCard.mp ht).2.le.trans hk
  exact (hab.ne (card_le_one.mp hc a ha b hb)).elim

private theorem w26_dir (P : Finset α) (f : α → β) (x : α)
    (hx : ∀ a ∈ P, a < x) (i : ℕ) :
    cnt P f x 2 + (lower P f x).card*i + i.choose 2 ≤ dirCost (insert x P) f x i := by
  have h0 := w26_extend P f x hx 0
  have h1 := w26_extend P f x hx 1
  have h2 := w26_extend P f x hx 2
  rw [w26_small _ _ _ _ (by decide), Nat.choose_zero_right] at h0
  rw [w26_small _ _ _ _ (by decide), Nat.choose_one_right] at h1
  have c0 := Nat.mul_le_mul_right (i.choose 2) h0
  have c1 := Nat.mul_le_mul_right i h1
  rw [one_mul] at c0
  simp only [Nat.reduceAdd] at c0 c1 h2
  simp [dirCost]
  omega

theorem weight_update (P : Finset α) (f : α → β) (x : α)
    (hx : ∀ a ∈ P, a < x) (i j : ℕ) :
    weight P f i j + min (cnt P f x 2 + (lower P f x).card*i + i.choose 2)
        (cnt P (back f) x 2 + (lower P (back f) x).card*j + j.choose 2) ≤
      weight (insert x P) f i j := by
  have h : x ∉ P := fun hx' => lt_irrefl x (hx x hx')
  unfold weight
  rw [sum_insert h, Nat.add_assoc, Nat.add_comm (min _ _) (∑ _ ∈ P, _)]
  refine Nat.add_le_add_left ?_ _
  refine Nat.add_le_add (sum_le_sum ?_) (min_le_min (w26_dir P f x hx i)
    (w26_dir P (back f) x hx j))
  intro y _
  exact min_le_min (w26_mono P f x y i) (w26_mono P (back f) x y j)

end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem lower_split (P : Finset α) (f : α → β) (hf : Function.Injective f)
    (x : α) (hx : x ∉ P) :
    (lower P f x).card + (lower P (back f) x).card = P.card := by
  have dis : Disjoint (lower P f x) (lower P (back f) x) := by
    apply disjoint_left.mpr
    intro a ha hb
    have l : f a < f x := (mem_filter.mp ha).2
    exact l.asymm (mem_filter.mp hb).2
  rw [← card_union_of_disjoint dis]
  apply congrArg Finset.card
  ext a
  constructor
  · intro ha
    exact (mem_union.mp ha).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  · intro ha
    have ne : a ≠ x := by rintro rfl; exact hx ha
    rcases lt_or_gt_of_ne (hf.ne ne) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)

private theorem g26_one (P : Finset α) (f : α → β) (x : α) :
    cnt P f x 1 = (lower P f x).card := by
  classical
  have h : rising (lower P f x) f 1 = (lower P f x).powersetCard 1 := by
    unfold rising
    apply filter_true_of_mem
    intro T ht a ha b hb hab
    have sz := (mem_powersetCard.mp ht).2
    exact (hab.ne (card_le_one.mp sz.le a ha b hb)).elim
  rw [cnt, h, card_powersetCard, Nat.choose_one_right]

/-- Old chains stay in the lower set of y. Appending x produces a disjoint
    second family, from which the original chains can be recovered by erasure. -/
private theorem g26_next (P : Finset α) (f : α → β) (x y : α)
    (hx : ∀ a ∈ P, a < x) (hxy : f x < f y) (k : ℕ) :
    cnt P f y (k+1) + cnt P f x k ≤ cnt (insert x P) f y (k+1) := by
  classical
  let A := rising (lower P f y) f (k+1)
  let B := rising (lower P f x) f k
  have old (T : Finset α) (ht : T ∈ A) : T ⊆ lower P f y :=
    (mem_powersetCard.mp (mem_filter.mp ht).1).1
  have src (T : Finset α) (ht : T ∈ B) : T ⊆ lower P f x :=
    (mem_powersetCard.mp (mem_filter.mp ht).1).1
  have away (T : Finset α) (ht : T ∈ B) : x ∉ T :=
    fun h => (lt_irrefl _) (mem_filter.mp (src T ht h)).2
  have inj : Set.InjOn (fun T : Finset α => insert x T) (B : Set (Finset α)) := by
    intro T ht U hu e
    have he := congrArg (fun V : Finset α => V.erase x) e
    simpa [erase_insert (away T ht), erase_insert (away U hu)] using he
  have dis : Disjoint A (B.image (fun T => insert x T)) := by
    apply disjoint_left.mpr
    intro V hv hv'
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv'
    exact (lt_irrefl x) (hx x (mem_filter.mp (old _ hv (mem_insert_self _ _))).1)
  change A.card + B.card ≤ (rising (lower (insert x P) f y) f (k+1)).card
  rw [← card_image_of_injOn inj, ← card_union_of_disjoint dis]
  apply card_le_card
  intro V hv
  rcases mem_union.mp hv with ho | hn
  · obtain ⟨hs,hi⟩ := mem_filter.mp ho
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp hs).2⟩,hi⟩
    intro a ha
    obtain ⟨hp,hl⟩ := mem_filter.mp (old _ ho ha)
    exact mem_filter.mpr ⟨mem_insert_of_mem hp,hl⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hn
  have info (a) (ha : a ∈ T) : a ∈ P ∧ f a < f x := mem_filter.mp (src _ ht ha)
  obtain ⟨hs,hi⟩ := mem_filter.mp ht
  have sz : (insert x T).card = k+1 := by
    rw [card_insert_of_notMem (away _ ht), (mem_powersetCard.mp hs).2]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,sz⟩,?_⟩
  · refine insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,hxy⟩) ?_
    intro a ha
    exact mem_filter.mpr ⟨mem_insert_of_mem (info a ha).1, (info a ha).2.trans hxy⟩
  · intro a ha b hb hab
    rcases mem_insert.mp hb with rfl | hb
    · rcases mem_insert.mp ha with rfl | ha
      · exact (hab.ne rfl).elim
      · exact (info a ha).2
    · rcases mem_insert.mp ha with heq | hta
      · subst a
        exact (hab.asymm (hx b (info b hb).1)).elim
      · exact hi a hta b hb hab

theorem gap_step (P : Finset α) (f : α → β) (x y : α)
    (hx : ∀ a ∈ P, a < x) (hxy : f x < f y) :
    (lower P f x).card ≤ (lower P f y).card ∧
    (lower (insert x P) f y).card = (lower P f y).card + 1 ∧
    cnt P f y 2 + (lower P f x).card ≤ cnt (insert x P) f y 2 ∧
    cnt P (back f) y 2 ≤ cnt (insert x P) (back f) y 2 ∧
    gain P f y + cnt P f x 2 ≤ gain (insert x P) f y := by
  have hnot : ¬back f x < back f y := hxy.not_gt
  have keep (k : ℕ) : cnt (insert x P) (back f) y k = cnt P (back f) y k := by
    simp only [cnt, lower, filter_insert, if_neg hnot]
  refine ⟨card_le_card ?_, ?_, ?_, (keep 2).symm.le, ?_⟩
  · intro a ha
    obtain ⟨hp,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hp,hl.trans hxy⟩
  · have nx : x ∉ lower P f y := fun h => (lt_irrefl _) (hx x (mem_filter.mp h).1)
    rw [lower, filter_insert, if_pos hxy]
    exact card_insert_of_notMem nx
  · rw [← g26_one]
    exact g26_next P f x y hx hxy 1
  · unfold gain
    rw [keep, Nat.add_right_comm]
    exact Nat.add_le_add_right (g26_next P f x y hx hxy 2) _

end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem c26_extend (P : Finset α) (f : α → β) (x : α) (last : ∀ a ∈ P, a < x)
    (T : Finset α) (h : T ∈ rising (lower P f x) f 3) :
    T ⊆ P ∧ T.card = 3 ∧ Inc f (insert x T) := by
  classical
  unfold rising at h
  obtain ⟨t,hi⟩ := mem_filter.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp t
  have vals (a : α) (ha : a ∈ T) : a ∈ P ∧ f a < f x := mem_filter.mp (sub ha)
  refine ⟨fun a ha => (vals a ha).1, sz, ?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | hat
  · rcases mem_insert.mp hb with rfl | hb
    · exact False.elim (lt_irrefl _ hab)
    · exact False.elim (lt_asymm hab (last b (vals b hb).1))
  · rcases mem_insert.mp hb with rfl | hb
    · exact (vals a hat).2
    · exact hi _ hat _ hb hab

theorem cost_grow (M : Finset (Finset α)) (S P R : Finset α) (f : α → β)
    (hp : P ⊆ S) (hs : R ⊆ S) (sep : ∀ x ∈ P, ∀ y ∈ R, x < y)
    (hM : ∀ A ⊆ S, A.card = 4 → (Inc f A ∨ Inc (back f) A) → A ∈ M)
    (x : α) (hx : x ∈ R) :
    gain P f x ≤ (M.filter fun A => x ∈ A).card ∧
    (M.filter fun A => ∀ y ∈ A, y ∉ R).card + gain P f x ≤
      (M.filter fun A => ∀ y ∈ A, y ∉ R.erase x).card := by
  classical
  let U := rising (lower P f x) f 3
  let D := rising (lower P (back f) x) (back f) 3
  have dis : Disjoint U D := by
    apply disjoint_left.mpr
    intro T hu hd
    unfold U rising at hu
    unfold D rising at hd
    obtain ⟨su,sz⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
    obtain ⟨sd,_⟩ := mem_powersetCard.mp (mem_filter.mp hd).1
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have u : f a < f x := (mem_filter.mp (su ha)).2
    have d : f x < f a := (mem_filter.mp (sd ha)).2
    exact lt_asymm u d
  have last : ∀ a ∈ P, a < x := fun a ha => sep a ha x hx
  have extn (T : Finset α) (ht : T ∈ U ∪ D) :
      T ⊆ P ∧ T.card = 3 ∧ (Inc f (insert x T) ∨ Inc (back f) (insert x T)) := by
    rcases mem_union.mp ht with hu | hd
    · obtain ⟨s,c,i⟩ := c26_extend P f x last T hu
      exact ⟨s,c,Or.inl i⟩
    · obtain ⟨s,c,i⟩ := c26_extend P (back f) x last T hd
      exact ⟨s,c,Or.inr i⟩
  have away (T : Finset α) (ht : T ∈ U ∪ D) : x ∉ T :=
    fun h => (lt_irrefl x) (last x ((extn T ht).1 h))
  have inj : Set.InjOn (fun T : Finset α => insert x T) (↑(U ∪ D) : Set (Finset α)) := by
    intro T ht V hv e
    have he := congrArg (fun A : Finset α => A.erase x) e
    simpa [erase_insert (away T ht), erase_insert (away V hv)] using he
  let F := (U ∪ D).image fun T => insert x T
  have cf : gain P f x = F.card := by
    unfold F
    rw [card_image_of_injOn inj, card_union_of_disjoint dis]
    rfl
  have fresh (A : Finset α) (ha : A ∈ F) :
      A ∈ M ∧ x ∈ A ∧ ∀ y ∈ A, y ∉ R.erase x := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨st,sz,mon⟩ := extn T ht
    have sub : insert x T ⊆ S := insert_subset (hs hx) (st.trans hp)
    have c : (insert x T).card = 4 := by rw [card_insert_of_notMem (away T ht), sz]
    refine ⟨hM _ sub c mon, mem_insert_self _ _, ?_⟩
    intro y hy hr
    obtain ⟨ne,yr⟩ := mem_erase.mp hr
    exact (lt_irrefl y) (sep y (st ((mem_insert.mp hy).resolve_left ne)) y yr)
  rw [cf]
  constructor
  · apply card_le_card
    intro A hA
    exact mem_filter.mpr ⟨(fresh A hA).1,(fresh A hA).2.1⟩
  · have sepF : Disjoint (M.filter fun A => ∀ y ∈ A, y ∉ R) F := by
      apply disjoint_left.mpr
      intro A ha hA
      exact (mem_filter.mp ha).2 x (fresh A hA).2.1 hx
    rw [← card_union_of_disjoint sepF]
    apply card_le_card
    intro A ha
    rcases mem_union.mp ha with old | newA
    · obtain ⟨hm,h⟩ := mem_filter.mp old
      exact mem_filter.mpr ⟨hm,fun y hy hr => h y hy (mem_erase.mp hr).2⟩
    · exact mem_filter.mpr ⟨(fresh A newA).1,(fresh A newA).2.2⟩

end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem atIdx {p : Nat → Bool} {n : ℕ} (ok : everyIdx p n = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [everyIdx, Bool.and_eq_true] at ok
    by_cases e : i = n
    · exact e.symm ▸ ok.1
    · exact ih ok.2 (by omega)

theorem row_good {q h j r : ℕ} {a b : Layer} (found : rowAt a j = some r)
    (ok : a.all (blockOK q h b) = true) : rowOK q h b r = true := by
  unfold rowAt at found
  split at found
  · contradiction
  · rename_i z hz
    exact List.all_eq_true.mp (List.all_eq_true.mp ok z (List.mem_of_getElem? hz))
      r (List.mem_of_getElem? found)

theorem flat_pair {q i j : ℕ} (hi : i < q) (hj : j < q) :
    i*q+j < q*q ∧ (i*q+j)/q = i ∧ (i*q+j)%q = j := by
  have hq : q > 0 := by omega
  have hd : (i*q+j)/q = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hq, Nat.div_eq_of_lt hj, Nat.add_zero]
  exact ⟨(Nat.div_lt_iff_lt_mul hq).mp (hd.symm ▸ hi : (i*q+j)/q < q), hd, by
    rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

theorem grid_sum (q : ℕ) (f : ℕ → ℕ) (hq : 0 < q) :
    (∑ z ∈ range q ×ˢ range q, f (z.1*q+z.2)) = sumIdx f (q*q) := by
  have sum_eq (n : ℕ) : (∑ x ∈ range n, f x) = sumIdx f n := by
    induction n with
    | zero => simp [sumIdx]
    | succ n ih => rw [sum_range_succ, ih, sumIdx, Nat.add_comm]
  rw [← sum_eq]
  refine sum_bij (fun z _ => z.1*q+z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hz
    simp only [mem_product,mem_range] at hz
    exact mem_range.mpr (flat_pair hz.1 hz.2).1
  · rintro ⟨i,j⟩ hz ⟨k,l⟩ hw e
    simp only [mem_product,mem_range] at hz hw
    change i*q+j = k*q+l at e
    have a := (flat_pair hz.1 hz.2).2
    have b := (flat_pair hw.1 hw.2).2
    rw [e] at a
    exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)
  · intro u hu
    refine ⟨(u/q,u%q),mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hq).mpr (mem_range.mp hu)),mem_range.mpr
      (Nat.mod_lt _ hq)⟩, ?_⟩
    exact (Nat.mul_comm _ _ ▸ Nat.div_add_mod u q : u / q * q + u % q = u)

theorem weight_back (P : Finset α) (f : α → β) (i j : ℕ) :
    weight P (back f) j i = weight P f i j := by
  unfold weight
  rw [Nat.add_comm (j.choose 3)]
  congr 1
  apply sum_congr rfl
  intro a _
  exact min_comm _ _

structure DataOK (M : Finset (Finset α)) (S : Finset α) (f : α → β) (q : ℕ) : Prop where
  inj : Function.Injective f
  deg : ∀ x ∈ S, (M.filter fun A => x ∈ A).card < capQ q
  chain : ∀ U ⊆ S, Inc f U ∨ Inc (back f) U → U.card ≤ q
  mono : ∀ A ⊆ S, A.card = 4 → (Inc f A ∨ Inc (back f) A) → A ∈ M

theorem DataOK.rev {M : Finset (Finset α)} {S : Finset α} {f : α → β} {q : ℕ}
    (d : DataOK M S f q) : DataOK M S (back f) q :=
  ⟨fun _ _ h => d.inj h, d.deg, fun U h e => d.chain U h e.symm,
    fun U h c e => d.mono U h c e.symm⟩

structure CutOK (S P R : Finset α) (h : ℕ) : Prop where
  pc : P.card = h
  rc : R.card + h = S.card
  ps : P ⊆ S
  rs : R ⊆ S
  sep : ∀ x ∈ P, ∀ y ∈ R, x < y

theorem CutOK.next {S P R : Finset α} {h : ℕ} (c : CutOK S P R h) (x : α) (hx : x ∈ R)
    (hmin : ∀ y ∈ R, x ≤ y) : CutOK S (insert x P) (R.erase x) (h+1) := by
  have xn : x ∉ P := fun u => lt_irrefl _ (c.sep _ u _ hx)
  refine ⟨by rw [card_insert_of_notMem xn, c.pc], ?_, insert_subset (c.rs hx) c.ps,
    (erase_subset x R).trans c.rs, ?_⟩
  · rw [card_erase_of_mem hx]
    have := c.rc
    have := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
    omega
  · intro a ha y hy
    obtain ⟨ne,yr⟩ := mem_erase.mp hy
    rcases mem_insert.mp ha with rfl | z
    · exact lt_of_le_of_ne (hmin y yr) ne.symm
    · exact c.sep _ z _ yr

structure Fits (P R : Finset α) (f : α → β) (q r : ℕ) : Prop where
  cell : ∀ i < q, ∀ j < q, digitAt r (i*q+j) ≤ weight P f i j
  gap : ∀ y ∈ R, let g := (lower P f y).card
    gapField q r g 0 ≤ cnt P f y 2 ∧ gapField q r g 1 ≤ cnt P (back f) y 2 ∧
      gapField q r g 2 ≤ gain P f y

theorem empty_fits (R : Finset α) (f : α → β) (q r : ℕ)
    (q5 : q ≤ 5) (ok : initOK q r = true) : prefixCost r = 0 ∧ Fits ∅ R f q r := by
  simp only [initOK,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hl,hd,hm⟩ := flat_pair hi hj
    have e := atIdx ok.1.2 _ hl
    have cb : ∀ t : ℕ, t < q → b3 t = t.choose 3 := by
      intro t ht
      have : t ≤ 4 := by omega
      interval_cases t <;> decide +kernel
    simp only [beq_iff_eq,hd,hm,cb i hi,cb j hj] at e
    simp [e,weight]
  · intro y _
    have a := beq_iff_eq.mp (atIdx ok.2 0 (by decide))
    have b := beq_iff_eq.mp (atIdx ok.2 1 (by decide))
    have c := beq_iff_eq.mp (atIdx ok.2 2 (by decide))
    simp [lower,a,b,c]

end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem gain_rev (P : Finset α) (f : α → β) (x : α) :
    gain P (back f) x = gain P f x := Nat.add_comm _ _

theorem lower_size {S P R : Finset α} {h : ℕ} (c : CutOK S P R h)
    (f : α → β) (hf : Function.Injective f) (x : α) (hx : x ∈ R) :
    (lower P f x).card + (lower P (back f) x).card = h :=
  (lower_split P f hf x (fun hp => lt_irrefl _ (c.sep _ hp _ hx))).trans c.pc

theorem gain_strict {S P R : Finset α} {M : Finset (Finset α)} {q h : ℕ}
    {f : α → β} (d : DataOK M S f q) (c : CutOK S P R h)
    (y : α) (hy : y ∈ R) : gain P f y < capQ q :=
  lt_of_le_of_lt (cost_grow M S P R f c.ps c.rs c.sep d.mono y hy).1 (d.deg y (c.rs hy))

theorem weight_next {S P R : Finset α} {q r h : ℕ}
    {f : α → β} (hf : Function.Injective f) (c : CutOK S P R h) (fit : Fits P R f q r)
    (x : α) (hx : x ∈ R) (i : ℕ) (hi : i < q) (j : ℕ) (hj : j < q) :
    let g := (lower P f x).card
    newWeight q h r g (gapField q r g 0) (gapField q r g 1) (i*q+j) ≤
      weight (insert x P) f i j := by
  obtain ⟨ha,hb,_⟩ := fit.gap x hx
  have hh := lower_size c f hf x hx
  have sub : h - (lower P f x).card = (lower P (back f) x).card := by omega
  obtain ⟨_,hd,hm⟩ := flat_pair hi hj
  simp only [newWeight,hd,hm,sub,← Nat.choose_two_right,b2]
  refine le_trans (Nat.add_le_add (fit.cell i hi j hj) (min_le_min ?_ ?_))
    (weight_update P f x (fun a u => c.sep a u x hx) i j)
  · exact Nat.add_le_add_right (Nat.add_le_add_right ha _) _
  · exact Nat.add_le_add_right (Nat.add_le_add_right hb _) _

/-- Relative to the next suffix value, the new point is either below or above.
    Only one of the two families of chains gains members. -/
theorem gap_effect {S P R : Finset α} {q r h : ℕ}
    {f : α → β} (hf : Function.Injective f) (c : CutOK S P R h) (fit : Fits P R f q r)
    (x : α) (hx : x ∈ R) (y : α) (hy : y ∈ R.erase x) :
    let g := (lower P f x).card
    let t := (lower (insert x P) f y).card
    let left := Nat.ble t g
    let old := if left then t else t-1
    gapField q r old 0 + (if left then 0 else g) ≤ cnt (insert x P) f y 2 ∧
    gapField q r old 1 + (if left then h-g else 0) ≤ cnt (insert x P) (back f) y 2 ∧
    gapField q r old 2 + (if left then gapField q r g 1 else gapField q r g 0) ≤
      gain (insert x P) f y := by
  obtain ⟨ne,yr⟩ := mem_erase.mp hy
  obtain ⟨a,b,_⟩ := fit.gap x hx
  obtain ⟨A,B,C⟩ := fit.gap y yr
  have last := fun z hz => c.sep z hz x hx
  rcases lt_or_gt_of_ne (hf.ne ne) with lt | gt
  · have keep : lower (insert x P) f y = lower P f y := by
      simp only [lower,filter_insert,if_neg lt.not_gt]
    have p := lower_size c f hf x hx
    have v := lower_size c f hf y yr
    obtain ⟨u,_,bb,aa,cc⟩ := gap_step P (back f) x y last lt
    rw [gain_rev, gain_rev] at cc
    have le : (lower P f y).card ≤ (lower P f x).card := by omega
    have eq : h-(lower P f x).card = (lower P (back f) x).card := by omega
    simp only [keep,Nat.ble_eq,le,if_true,Nat.add_zero,eq]
    exact ⟨A.trans aa,(Nat.add_le_add_right B _).trans bb,(Nat.add_le_add C b).trans cc⟩
  · obtain ⟨u,k,aa,bb,cc⟩ := gap_step P f x y last gt
    have nl : ¬ (lower P f y).card + 1 ≤ (lower P f x).card := by omega
    simp only [k,Nat.ble_eq,nl,if_false,Nat.add_zero,Nat.add_sub_cancel]
    exact ⟨(Nat.add_le_add_right A _).trans aa,B.trans bb,(Nat.add_le_add C a).trans cc⟩

theorem pass_gap {S P R : Finset α} {M : Finset (Finset α)} {q r h dest : ℕ}
    {f : α → β} (d : DataOK M S f q) (c : CutOK S P R h) (fit : Fits P R f q r)
    (x : α) (hx : x ∈ R) (nx : CutOK S (insert x P) (R.erase x) (h+1))
    (m : Bool) (y : α) (hy : y ∈ R.erase x) :
    let g := (lower P f x).card
    let t := (lower (insert x P) f y).card
    let u := if m then h+1-t else t
    gapOK q h r g (gapField q r g 0) (gapField q r g 1) dest m t = true →
    gapField q dest u (if m then 1 else 0) ≤ cnt (insert x P) f y 2 ∧
    gapField q dest u (if m then 0 else 1) ≤ cnt (insert x P) (back f) y 2 ∧
    gapField q dest u 2 ≤ gain (insert x P) f y := by
  obtain ⟨ha,hb,hc⟩ := gap_effect d.inj c fit x hx y hy
  have nc := (lt_of_le_of_lt hc (gain_strict d nx y hy)).not_ge
  intro g t u ok
  dsimp [g,t,gapOK] at ok
  rw [if_neg (by rw [Nat.ble_eq]; exact nc)] at ok
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  simp only [Nat.ble_eq] at ha hb hc
  exact ⟨ok.1.2.trans ha,ok.2.trans hb,ok.1.1.trans hc⟩

def Follows (q h dest : ℕ) (m : Bool) (w : ℕ → ℕ) (G : Bool → ℕ → Bool) : Prop :=
  everyIdx (fun u => Nat.ble (digitAt dest (if m then (u%q)*q+u/q else u)) (w u))
    (q*q) = true ∧ everyIdx (G m) (h+2) = true

theorem pass_fits {S P R : Finset α} {M : Finset (Finset α)} {q r h dest : ℕ}
    {f : α → β} (d : DataOK M S f q) (c : CutOK S P R h) (fit : Fits P R f q r)
    (x : α) (hx : x ∈ R) (nx : CutOK S (insert x P) (R.erase x) (h+1))
    (m : Bool) :
    let g := (lower P f x).card
    let a := gapField q r g 0
    let b := gapField q r g 1
    Follows q h dest m (newWeight q h r g a b) (gapOK q h r g a b dest) →
      Fits (insert x P) (R.erase x) f q dest ∨ Fits (insert x P) (R.erase x) (back f) q dest := by
  intro g a b ok
  have wt (i : ℕ) (hi : i < q) (j : ℕ) (hj : j < q) :
      digitAt dest (if m then j*q+i else i*q+j) ≤ weight (insert x P) f i j := by
    obtain ⟨hl,hd,hm⟩ := flat_pair hi hj
    have z := atIdx ok.1 _ hl
    simp only [Nat.ble_eq,hd,hm] at z
    exact z.trans (weight_next d.inj c fit x hx i hi j hj)
  have gp (y : α) (hy : y ∈ R.erase x) :=
    pass_gap d c fit x hx nx m y hy (atIdx ok.2 _ (show (lower (insert x P) f y).card < h+2 by
      have := lower_size nx f d.inj y hy
      omega))
  cases m
  · exact Or.inl ⟨wt,gp⟩
  · right
    constructor
    · intro i hi j hj
      rw [weight_back]
      exact wt j hj i hi
    · intro y hy
      have sum := lower_size nx f d.inj y hy
      have val : h+1-(lower (insert x P) f y).card = (lower (insert x P) (back f) y).card := by omega
      have z := gp y hy
      simp only [if_true,val] at z
      rw [gain_rev]
      exact ⟨z.2.1,z.1,z.2.2⟩

end A079104

namespace A079104
open Finset
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem take_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

theorem move_cases {q h r g : ℕ} {b : Layer}
    (ok : moveOK q h b r g = true) (small : gapField q r g 2 < capQ q) :
    let a := gapField q r g 0
    let c := gapField q r g 1
    let s := prefixCost r + gapField q r g 2
    let w := newWeight q h r g a c
    (∃ t ≤ capQ q, goalQ q + sumIdx (fun u => t - w u) (q*q) ≤ s + (topSize q - (h+1))*t) ∨
    ∃ j dest m, rowAt b j = some dest ∧ prefixCost dest ≤ s ∧
      Follows q h dest m w (gapOK q h r g a c dest) := by
  intro a c s w
  unfold moveOK at ok
  dsimp only at ok
  split at ok
  · rw [beq_iff_eq] at ok
    exact False.elim (small.ne ok)
  · replace ok := (take_and ok).2
    split at ok
    · simp only [Bool.and_eq_true,Nat.ble_eq] at ok
      exact Or.inl ⟨_,ok⟩
    · split at ok
      · contradiction
      · rename_i dest e
        simp only [Bool.and_eq_true,Nat.ble_eq] at ok
        exact Or.inr ⟨_,dest,_,e,ok.1.1,ok.1.2,ok.2⟩

structure SizeOK (m q : ℕ) : Prop where
  pos : 0 < q
  small : q ≤ 5
  lo : minSize q ≤ m
  hi : m ≤ topSize q
  eq : four m + (topSize q-m)*capQ q = goalQ q

def Covered (M : Finset (Finset α)) (S : Finset α) (q h : ℕ) (table : Layer) : Prop :=
  ∀ {β : Type} [LinearOrder β] (f : α → β), DataOK M S f q →
    ∀ P R, CutOK S P R h → ∀ j r, rowAt table j = some r →
    prefixCost r ≤ (M.filter fun A => ∀ y ∈ A, y ∉ R).card →
    Fits P R f q r → four S.card ≤ M.card

/-- By induction over the list of layers. An admissible row either certifies
    the bound immediately via the suffix grid, or leads to a row strictly later. -/
theorem complete (M : Finset (Finset α)) (S : Finset α) (q : ℕ) (sz : SizeOK S.card q)
    (h : ℕ) (tables : List Layer) (ok : auditFrom q h tables = true) :
    Covered M S q h (tables.headD []) := by
  induction tables generalizing h with
  | nil =>
    intro β _ f _ P R _ j r row
    simp [rowAt] at row
  | cons a tail ih =>
    intro β _ f d P R cut j r row pre fit
    rw [auditFrom, Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq] at ok
    have good := row_good row ok.1.2
    have hn := ok.1.1.trans sz.lo
    have rc := cut.rc
    have rn : R.Nonempty := card_pos.mp (by omega)
    let x := R.min' rn
    have hx : x ∈ R := min'_mem R rn
    have next := cut.next x hx (fun y hy => min'_le R y hy)
    let g := (lower P f x).card
    have gsmall : g < h+1 := by
      have : g + (lower P (back f) x).card = h := lower_size cut f d.inj x hx
      omega
    have move := atIdx (take_and good).2 g gsmall
    have gain_le : gapField q r g 2 ≤ gain P f x := (fit.gap x hx).2.2
    have small := lt_of_le_of_lt gain_le (gain_strict d cut x hx)
    have pre' := (Nat.add_le_add pre gain_le).trans
      (cost_grow M S P R f cut.ps cut.rs cut.sep d.mono x hx).2
    rcases move_cases move small with ⟨t,ht,hcert⟩ | ⟨u,dest,m,found,cs,pass⟩
    · let w := newWeight q h r g (gapField q r g 0) (gapField q r g 1)
      have cc := next.rc
      refine terminal M S (insert x P) (R.erase x) f d.inj q _ S.card (h+1) _ t _ _ _
        (fun z => w (z.1*q+z.2)) (by omega) hn sz.hi ht sz.eq next.ps next.rs next.sep
        d.chain d.mono pre' (weight_next d.inj cut fit x hx) ?_
      rw [grid_sum q (fun u => t - w u) sz.pos]
      exact hcert
    · have recov : Covered M S q (h+1) (tail.headD []) := ih (h+1) ok.2
      rcases pass_fits d cut fit x hx next m pass with straight | reflected
      · exact recov f d _ _ next u dest found (cs.trans pre') straight
      · exact recov (back f) d.rev _ _ next u dest found (cs.trans pre') reflected

theorem bound {M : Finset (Finset α)} {S : Finset α} {q : ℕ} {f : α → β}
    (d : DataOK M S f q) (sz : SizeOK S.card q)
    (tables : List Layer) (ok : audit q tables = true) : four S.card ≤ M.card := by
  unfold audit at ok
  split at ok
  · contradiction
  · rename_i r row
    obtain ⟨hh,ht⟩ := take_and ok
    obtain ⟨p,fit⟩ := empty_fits S f q r sz.small (take_and hh).2
    have init : CutOK S ∅ S 0 :=
      ⟨rfl,by simp,empty_subset _,Subset.rfl,by simp⟩
    exact complete M S q sz 0 tables ht f d ∅ S init 0 r row (p ▸ Nat.zero_le _) fit

theorem sizes (m : ℕ) (a : 13 ≤ m) (b : m ≤ 17) :
    SizeOK m ((m-1)/3) ∧
    ((m-1)/3 = 4 ∨ (m-1)/3 = 5) ∧ capQ ((m-1)/3) = ((m-1)/3).choose 3 := by
  interval_cases m <;> refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> decide +kernel

end A079104

namespace A079104

def table4_0 : List (List Nat) := [
  [0x00c000211110001000100000]
]

def table4_1 : List (List Nat) := [
  [0x00d00c000000421121001000100000]
]

def table4_2 : List (List Nat) := [
  [0x00e00f00c000000010442132101000100000]
]

def table4_3 : List (List Nat) := [
  [0x00e00e00400c000000010130444243211000100000,
   0x01401201000e002000000010442143103100100000]
]

def table4_4 : List (List Nat) := [
  [0x00c00400300400b000000010130444444444321000100001,
   0x01201000e01400c002000000010130444244213100100000,
   0x018004004003016003001001020030444144304210100000,
   0x01c00300400401a004002010010020443144204310100000,
   0x02000401e011012204002000000010442144104200310000]
]

def table4_5 : List (List Nat) := [
  [0x00c01201000400400b002000000010130444444444323100100001,
   0x00e003003003004010004002002020030140444244414320100000,
   0x016003004014004012004003010010020140444244314410100000,
   0x01c00402001a01800c204002000000010130444244214200310000,
   0x00400300300200301e003001001011140240444344424211100000,
   0x024004004003004022003001001020030340444444414210100000,
   0x026004004004003024304003001001020030444144304310410000,
   0x02a003004004004028004002010010020240444344314310100000,
   0x00b00400300400402a444004002010010020443144204410410000,
   0x02c004003003003004204004002020020030444144304420310000,
   0x00b00300300401301c444204002000000010442144104300420002]
]

def table4_6 : List (List Nat) := [
  [0x01000402402200400400b204002000000010130444444444324200310001,
   0x00b004004004003004012444004002002020030140444244414420410000,
   0x01200300300400400400b004002002020030140444444444424320100001,
   0x01a00301801600401400b004003010010020140444444444424410100001,
   0x01e00300200200400401c004004012012140140240444344424431100000,
   0x00b02000400401e00401a444004003010010020140444244314410410000,
   0x00400300300300300300c204003001001011140240444344424311310000,
   0x00e004004004003004022204004002002030040140444244414420310000,
   0x00b00300302600e004010444204002000000010130444244214300420002,
   0x00400300300200300300b003001001011140240444444444434211100002,
   0x026004004003003004024204004003020020030140444244414420310000,
   0x02800400300300300300b003001001020030340444444444424210100003,
   0x004004004004003004028304003001001020030340444444414310410000,
   0x00b003003004004003004444304003001001020030444144304410420003,
   0x02a00300400400400400b004002010010020240444444444424310100002,
   0x00b00400300400400402a444004002010010020240444344314410410000,
   0x00b003004004003003004444204004002020020030444144304420420002]
]

def table4_7 : List (List Nat) := [
  [0x00400300300300300300300b204003001001011140240444444444434311310002,
   0x00b00400400400400300400c444204004002002030040140444244414420420002,
   0x00b00300302200c00400400b444204002000000010130444444444324300420003,
   0x00b00400400400400400400b444004002002020030140444444444424420410001,
   0x01000300300300300300b00b004004011011021141444444444444444421100002,
   0x01600300300300401401200b004004013013140140240444444444434441100001,
   0x01a00300300400401401800b004004014130130140240444444444434441100001,
   0x00b01c00401a01600401000b444004003010010020140444444444424410410001,
   0x01e00300200200400400400b004004012012140140240444444444434431100002,
   0x00b00400400300300400401e444004004012012140140240444344424431410000,
   0x00b00b00300300300300401c444444014013020020030140444244414420441000,
   0x00c00400400400400402000b204004002002030040140444444444424420310001,
   0x02200400400400400400e00b204004003020020030140444444444424420310001,
   0x00b004004004003003004022444204004003020020030140444244414420420002,
   0x00400400400400300300300b304003001001020030340444444444424310410003,
   0x00b00400300400400400400b444004002010010020240444444444424410410002]
]

def table4_8 : List (List Nat) := [
  [0x00b00400400400400400400c00b444204004002002030040140444444444424420420003,
   0x00e00400400300300300300b00b204004004021021031141444444444444444431310002,
   0x00b00400400400400300300b00b444004004011011021141444444444444444421410002,
   0x01000300300300300300300b00b004004014014141141241444444444444444442100003,
   0x01200300300300200200b00b00b004004014012132142444444444444444444443100002,
   0x00b01400400300300401201000b444004004013013140140240444444444434441410001,
   0x01600300300300300300300b00b004004014131131141241444444444444444442100003,
   0x00b01800400300400401201600b444004004014130130140240444444444434441410001,
   0x00b00b00300300400400400400b444444014013020020030140444444444424420441001,
   0x00b00400400300300400400400b444004004012012140140240444444444434431410002,
   0x00c00400400300300300300b00b204004003003031041141444444444444444431310002,
   0x00b00400400400400400400e00b444204004003020020030140444444444424420420003]
]

def table4_9 : List (List Nat) := [
  [0x00b00400400400400300300300b00b444204004003003031041141444444444444444431420004,
   0x00b00400400400300300300300b00b444204004004021021031141444444444444444431420004,
   0x00b00c00400300300400400300b00b444004004014014141141241444444444444444442410003,
   0x00b00e00400300400300300b00b00b444004004014012132142444444444444444444443410002,
   0x00b00b00400400300300400e00c00b444444014014023023140140240444444444434441441001,
   0x00b01000400300400400400300b00b444004004014131131141241444444444444444442410003,
   0x00b00b00400400300400400e01000b444444014014024140140140240444444444434441441001]
]

def table4_10 : List (List Nat) := [
  [0x00b00b00400400400400400400400b00b444444014014024024141141241444444444444444442441003,
   0x00b00b00400400400400400400b00b00b444444014014024022142142444444444444444444443441002,
   0x00b00b00400400400400400400400b00b444444014014024141141141241444444444444444442441003]
]

def tables4 : List (List (List Nat)) := [table4_0, table4_1, table4_2, table4_3, table4_4, table4_5, table4_6, table4_7, table4_8, table4_9, table4_10]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checked4 : audit 4 tables4 = true := by decide +kernel
def part5_0_0 : List Nat := [0x00c000854445211141000410004100000]
def table5_0 : Layer := [part5_0_0]
def part5_1_0 : List Nat := [0x00d00c000000a85448521152100410004100000]
def table5_1 : Layer := [part5_1_0]
def part5_2_0 : List Nat := [0x00e00f00c000000010aa854a852163210410004100000]
def table5_2 : Layer := [part5_2_0]
def part5_3_0 : List Nat := [0x01001201700c000000010130aaa85aa85274321410004100000,
   0x01600e014012002000000010aa954aa621a6310631004100000]
def table5_3 : Layer := [part5_3_0]
def part5_4_0 : List Nat := [0x01401c01003300c000000010130460aaaa8aaa8585432410004100001,
   0x01200e020026016004002010010020aaa64aa931aa620853104100000,
   0x02202001a01e01c003000000010130aaa85aa952a7421741004100000,
   0x028026018024010002000000010140aaa95aa952a7421631004100000,
   0x02e02c01b01802a003001001020030aaa74aaa41a9630742104100000,
   0x03201200e017030205002000000010aaa54aa721a9410a62006310000]
def table5_4 : Layer := [part5_4_0]
def part5_5_0 : List Nat := [0x03203200f0150a700b000000010130460aaaaaaaaaaaa896543410004100005,
   0x00e08d01c0860a1016207004002020020030aaa74aaa41aa930a84206310000,
   0x02806c02402207c01e002000000010140580aaaa9aaa85a8532631004100001,
   0x01401203002e09302a408004002010010020aaa64aaa31aa720a84108410000,
   0x03c03a038036060032004000000010130460aaaa8aaa85a8532841004100001,
   0x04805104404204003e004002010010020260aaaa6aaa63aa731853104100000,
   0x0540520a004e04c04a004002002020030160aaaa5aaa72aa941853204100000,
   0x05e05c05204e058056005002002020030150aaaa5aaa72aa941963204100000,
   0x066064062036060034003000000010130470aaaa8aaa85a8532741004100001,
   0x02606a053007022068004001001011140260aaaa6aaa93aa752852114100000,
   0x07607a07207006e06c006003010010020140aaa95aaa62aa731a74104100000,
   0x02007607a074080066307003000000010130aaa85aaa52aa521a72007410000,
   0x08007807e00702207c003001001011140270aaaa6aaa93aa752742114100000,
   0x05a08601a08406e082005003010010020150aaaa5aaa62aa731964104100000,
   0x08a088086052050046206002000000010140aaa95aaa52aa521a62006310000,
   0x02c09007508e08c010003001001020030370aaaa7aaa74aa741742104100000,
   0x09403700700706e092106104011011030040aaa84aaa51aa940a85205211000,
   0x09e09c09a098017096307003001001020030aaa74aaa41aa730a73107410000,
   0x00c0a40a20a0050018205002000000010150aaaa5aaa52aa521a62006310000,
   0x0a601400e04b08300c709205002000000010aaa54aa821aa510a9300a620002]
def table5_5 : Layer := [part5_5_0]
def part5_6_0 : List Nat := [0x01820c01601401200e00c709205002000000010150aaaa5aaa52aa621a9300a620002,
   0x02602402202011d01c04e90a207004002020020030aaa74aaa41aaa30aa520a620002,
   0x01a1de10f11202a1da00b003001001020030370aaaaaaaaaaaa7aa852742104100003,
   0x03802400600600708e03480a408014012020020030aaa74aaa41aaa30aa720a841000,
   0x00b0380420600ae1df032aaa408004002010010020aaa64aaa31aa820aa510a720004,
   0x04e0a304c04a048046044207004002020020030380aaaa7aaa74aaa41a84206310000,
   0x00c0920580560540ee0502050020000000101506a0aaaaaaaa85aa632a62006310001,
   0x05e00700500700905c05a008006013130130140270aaaa6aaa93aaa62a97414100000,
   0x06002000600500500604040a207205022040040050aaa94aaa61aaa50aa9408532000,
   0x07c0d207e0c80761a000b002000000010140580aaaaaaaaaaaa8a9643631004100006,
   0x00b19206206210e01c158aaa307003000000010130aaa85aaa52aa621aa300a720003,
   0x06809000700507a0780760040020020121402706a0aaaaaaaaa6aaa73853214100001,
   0x0880bc00708408210407e0050030030200301605a0aaaa9aaaa5aaa52964204100001,
   0x06c08e03608c00706808a409004001001011140260aaaa6aaa93aa852a83118410000,
   0x09409205810009008607c207002000000010140580aaaa9aaa85aa632a62006310001,
   0x03210203a09e09a098096408004002010010020270aaaa6aaa63aa831a84108410000,
   0x0aa0a80a60a41f00a201a308003001001020030370aaaa7aaa74aa841a73107410000,
   0x0ae0640070060060070ac40a006004012140140150aaaa5aaa72aaa61aa6318410000,
   0x0b210500700500600603d60a207205022030030040aaa84aaa51aaa40aa930a632000,
   0x0dc0d00ca0b80c00b400b004000000010130460aaaaaaaaaaaa8a9643841004100005,
   0x0e00d00ca0b80c015000b003000000010130470aaaaaaaaaaaa8a9643741004100005,
   0x0c20ba00700507a0780c8005002002012140260590aaaa9aaaa6aaa73963214100001,
   0x0c40bc0070840820ce0ca007003003020030150480aaaa8aaaa5aaa52a74204100001,
   0x0be0e20d80d61520d40d0008004010010020140470aaaa8aaa95aa842a84104100001,
   0x0e40be0e20da06e0660dc409004000000010130460aaaa8aaa85aa632a72008410001,
   0x09c01d05a0ec0ea0f00e60040020100100202608a0aaaaaaaa96aa842853104100002,
   0x0f41cf0080070060ea0f00050030110110212604a0aaaa8aaaa5aaa63964214100000,
   0x0fa0080060060080f80f6006004012012140150390aaaa7aaaa4aaa72a75314100000,
   0x0fe00700500700805c0fc007005013130130140380aaaa7aaa94aaa62a86414100000,
   0x0e809205810009008607c206002000000010140590aaaa9aaa85aa632a62006310001,
   0x08010203a09e09a09809c409004002010010020260aaaa6aaa63aa831a84108410000,
   0x12414810a1081061040b00040020020200301607a0aaaaaaaaa5aaa52853204100001]
def part5_6_1 : List Nat := [0x02c00700600600602a1100050030030210313704a0aaaa8aaaa5aaa74964314100000,
   0x052006005005006008112006004004022250260380aaaa7aaaa4aaa93a75424100000,
   0x01c02e1181161140540ee206003001001011150280aaaa6aaaa3aa852a73116310000,
   0x10e07012212020211e11a208004002002030040170aaaa5aaa82aaa51a84206310000,
   0x12e12c12a12812602c124409004002002020030160aaaa5aaa72aaa41a84208410000,
   0x1381360581081341321300050020020200301506a0aaaaaaaaa5aaa52963204100001,
   0x13c00700600600602a13a006003003021031370490aaaa8aaaa5aaa74a74314100000,
   0x10c14603e14414214013e50a005003010010020150aaaa5aaa62aa831a95109410000,
   0x14a00800600600702f148209206012012030040160aaaa5aaa82aaa51aa6306321000,
   0x0b614e14c12812602c13850a005002002020030150aaaa5aaa72aaa41a94209410000,
   0x0660de0080060050c01500040010010111314707a0aaaaaaaaa8aa865852114100002,
   0x06a0bc0070840820ce0cc006003003020030150490aaaa8aaaa5aaa52a74204100001,
   0x0c60e20d80d61520d40d2007004010010020140480aaaa8aaa95aa842a84104100001,
   0x1581560e215406e0660e0307003000000010130470aaaa8aaa85aa632a72007410001,
   0x08a1601d70061a215c15a0040010010111402608a0aaaaaaaaa6aa863852114100002,
   0x164007007006005194160108105011011021150270aaaa6aaaa3aaa62aa5215211000,
   0x17217016e16c16a168166006003010010020140590aaaa9aaa95aa842a74104100001,
   0x17a178176008006168174006004011011021260380aaaa7aaaa4aaa63a75214100000,
   0x18017e00600600816c17c008005012012140150270aaaa6aaaa3aaa72a96314100000,
   0x18400700500700905c182009006013130130140260aaaa6aaa93aaa62aa7414100000,
   0x18a12c18812004d11e186309005002002030040160aaaa5aaa82aaa51a94207410000,
   0x19206419018e18c17a17260a006003010010020140aaa95aaa62aa831aa510a410000,
   0x196007007006005194162107105011011021150280aaaa6aaaa3aaa62a95215211000,
   0x06207407219e19c20619830a006003020020030150aaaa5aaa72aaa41aa5207410000,
   0x1aa1601a40061a215c1a00030010010111402709a0aaaaaaaaa6aa863742114100002,
   0x1a60060050050050071a8106104104021031160290aaaa6aaaa3aaa72a86315211000,
   0x1b41b21b01ae0071ac1aa308003001001011140270aaaa6aaa93aa852a73117410000,
   0x13e1701be1bc1ba1b81b60050030100100201506a0aaaaaaaa95aa842964104100001,
   0x1c21420060060081bc1c0007005012012140150280aaaa6aaaa3aaa72a86314100000,
   0x1cc1ca1c81c619c20619a209005003020020030160aaaa5aaa72aaa41a95206310000,
   0x15e1d80061d21d01ce0f240a206012010010020150aaaa5aaa62aa831aa5108531000,
   0x02815e1d81d41d601c0e880a206002000000010140aaa95aaa52aa621a9300a620002]
def part5_6_2 : List Nat := [0x1dc02f00700600602a1da0040020020210313706a0aaaaaaaaa7aaa74853214100000,
   0x03c0060060050071040300050030030222502605a0aaaa9aaaa6aaa93964324100000,
   0x1e40070080071e21e01de107105011011030040380aaaa7aaa84aaa51a95205211000,
   0x1ea0080080071e81e01e6106104011011030040490aaaa8aaa84aaa51a85205211000,
   0x1ee1ec0eb00700817a1ea70a106104011011030040aaa84aaa51aaa40aa620a521001,
   0x0aa0a80a60a41f00a20a0307003001001020030380aaaa7aaa74aa841a73107410000,
   0x1f61f40080070050061f2409105103103031050060aaaa4aaa71aaa60aa6408521000,
   0x1fc1fa0080060060071f840a106104021021040050aaa94aaa61aaa50aa7308521000,
   0x20001e0060060070071fe60a307013011011030040aaa84aaa51aaa40aa620a741000,
   0x00b20001e0f70fd01c0aaaaa307003001001020030aaa74aaa41aa830aa410a720003,
   0x20407012212020211e11c207004002002030040180aaaa5aaa82aaa51a84206310000,
   0x2081ca1c81c619c2061c4208005003020020030170aaaa5aaa72aaa41a95206310000,
   0x0100160061d21d01ce20a409206012010010020160aaaa5aaa62aa831aa5108531000,
   0x00b20e02607707f167018aaa709205002000000010aaa54aa921aa610aa400a930009]
def table5_6 : Layer := [part5_6_0, part5_6_1, part5_6_2]
def part5_7_0 : List Nat := [0x00e10001801601401201000c7092050020000000101506a0aaaaaaaa85aa732a9300a620003,
   0x02406a02202001e01c01201a70a2060030010010111602a0aaaa6aaaa3aa952aa411a620002,
   0x00b030052006456454452026aaa409206012010010020160aaaa5aaa62aa931aa610a841004,
   0x04049407603a0382e703403270a207004002002040050190aaaa5aaa92aaa61aa520a620002,
   0x04e49844e04a00704604404270a208005003030030040180aaaa5aaa82aaa51aa630a620002,
   0x05405200900500700700705090a409206022020020030170aaaa5aaa72aaa41aa820a842002,
   0x00b00605405804e04002400eaaa709205002000000010150aaaa5aaa52aa721aa400a930009,
   0x05c1e41e01da05e1d805a00b308003001001020030370aaaaaaaaaaaa7aa952a73107410003,
   0x06c06a02202001e01c06806680a206003001001011150280aaaa6aaaa3aa952aa411a620002,
   0x00b2a900800500600600606eaaa60a307023021021040050aaa94aaa61aaa50aa930aa52003,
   0x00b2f3008007005005006070aaa40a207205032050050060aaaa4aaa71aaa60aaa50a842002,
   0x00b073007005005005006074aaa60a408024022040040050aaa94aaa61aaa50aaa40aa62002,
   0x00b00600500600600600707aaaa90a217014012030030040aaa84aaa51aaa40aa830aa51004,
   0x00b0040060060060050060ceaaa90a207004002020020030aaa74aaa41aaa30aa620a93000b,
   0x00b00500705404e0400241b8aaa80a206002000000010140aaa95aaa52aa721aa400a93000a,
   0x08200700600500516e07200b0050030030220323706a0aaaaaaaaaaaaaaaaa5964324100003,
   0x08600800700600600600808440a0050030030210313704a0aaaa8aaaa5aaa74a95318410000,
   0x08a02200600600600500708850a308013011011021160290aaaa6aaaa3aaa62aa6219641000,
   0x08c00600500500600807200b0050030030222502605a0aaaaaaaaaaaa9aaaa4964324100005,
   0x00b0801760981d61ce1c808eaaa408004002010010020270aaaa6aaa63aa931aa510a720004,
   0x08007a00600600700800809a80a408014012020020030390aaaa7aaa74aaa41aa720a841000,
   0x0a20a000700600600500809e50a108105021021031160280aaaa6aaaa3aaa72aa8319521000,
   0x00b005006005005005006080aaa80a408014012020020030aaa74aaa41aaa30aa820aa51008,
   0x0a80a60070050060070080a460a208206022030030040280aaaa6aaa83aaa51aa930a632000,
   0x0aa00800700600500730c08c40a0040030030222502605a0aaaa9aaaa6aaa93a85328410000,
   0x0580ae0080050060070070ac80a309307023030030040170aaaa5aaa82aaa51aaa30a742000,
   0x0b000700600500600600800740a2072050220400400505a0aaaa9aaa94aaa61aa9408532000,
   0x00b0060070050050050060b2aaa80a408024022030030040aaa84aaa51aaa40aaa30aa62004,
   0x0b40610cc4481180b60c000b207004002020020030380aaaaaaaaaaaa7aaa52a84206310003,
   0x0c20070070060060060b60c02080050030210210313806a0aaaaaaaaa7aaa74a95316310000,
   0x0c800700600500500731d0c42090060040220222602705a0aaaa9aaaa6aaa93aa6426310000,
   0x0bc0070060050060070080ca20a0070050232502502605a0aaaa9aaaa6aaa93aa7526310000]
def part5_7_1 : List Nat := [0x0b00070060050060060080cc40a2082060220400400503a0aaaa7aaa94aaa61aa9408532000,
   0x0ce07a09c0780bc0c80c20b490a207004002020020030380aaaa7aaa74aaa41aa520a620002,
   0x00c1a60c60e61a20dc0d000b2050020000000101506a0aaaaaaaaaaaa8aa743a62006310007,
   0x0070090070060050060070d260a006004004022250260380aaaa7aaaa4aaa93aa642a410000,
   0x0d61a40e40e20060e00de0dc2070040020020121502907a0aaaaaaaaa6aaa83a84216310001,
   0x0d82d40f00080ee0ec2fa0e62080050030030300401806a0aaaaaaaaa5aaa62a95306310001,
   0x0fc0fe0fa0f80f60f440e0c62090060040200200301605a0aaaa9aaaa5aaa52aa6206310001,
   0x10a0070060091081061041020080060131301301402709a0aaaaaaaaa6aaa73a97414100002,
   0x09400600500600600600810c0080060141311311415906a0aaaaaaaaa7aaa95a97524100001,
   0x1121103de00600700909410a80a008006013130130140270aaaa6aaa93aaa62aa841a410000,
   0x00b0730070070050050060b0aaa40a207205022040040050aaa94aaa61aaa50aaa40a842004,
   0x00b12011e11c4180ba04c114aaa30a006003020020030150aaaa5aaa72aaa41aa620a720003,
   0x00b1200070060092c60903b6aaa60a016013020020030150aaaa5aaa72aaa41aa820aa41000,
   0x12a00700800800600522a27c3080040010010111314707a0aaaaaaaaa8aa965a83117410002,
   0x13213000900800600812e12c40a0040020020121402706a0aaaaaaaaa6aaa73a84218410001,
   0x14013e13c00813a13813613460a006003003020030150490aaaa8aaaa5aaa52aa520a410001,
   0x00b1a01464282a6007007142aaa409004001001011140260aaaa6aaa93aa952aa411a720004,
   0x14c00900900800600812e14a3090050020020121502705a0aaaa9aaaa6aaa83a94217410001,
   0x15207600600700700600714e60a409014012012040050180aaaa5aaa92aaa61aa730a741000,
   0x1560ae00700500600600715460a30a307023040040050170aaaa5aaa92aaa61aaa40a742000,
   0x15a11e00600600600700840c90a60a016013030030040160aaaa5aaa82aaa51aa830aa41000,
   0x12c1a200600500715e15c00b0040020020121402706a0aaaaaaaaaaaa9aaa84853214100007,
   0x12e00600600500600500700b0050030030131412618a0aaaaaaaaaaaaaaaaa6964324100003,
   0x0080060050040050060070070060040040141425806a09a0aaaaaaaaaaaaaa7a75434100002,
   0x1601a60c62d216616416800b206002000000010140580aaaaaaaaaaaa8aa743a62006310006,
   0x17421600717016e16c16a00b0050030030200301605a0aaaaaaaaaaaa8aaa63964204100006,
   0x00b0801760981d61ce1c8096aaa409004002010010020260aaaa6aaa63aa931aa510a720004,
   0x20000600500600500833017a0070050050220323704907a0aaaaaaaaa8aaaa5a86424100001,
   0x1620060060050080082dc10c0080060060232502603806a0aaaaaaaaa7aaaa4a97524100001,
   0x1861841821800060061641682070030010010111415909a0aaaaaaaaa9aa965a73116310002,
   0x19018e18c00813a18a30c17450a0050030030200301605a0aaaa9aaaa5aaa52a95209410001,
   0x14214819819600741e1941924090040010010111402608a0aaaaaaaaa6aa963a83118410002]
def part5_7_2 : List Nat := [0x19e14400700600500500719a50a107104104031041170290aaaa6aaaa3aaa82aa7419521000,
   0x1a000700600600600500714880a409014011011021150270aaaa6aaaa3aaa62aa621a841000,
   0x0d41a40e40e20060e00de1a22080040020020121502806a0aaaaaaaaa6aaa83a84216310001,
   0x1b21b60061ae1ac1aa1841a640a207012010010020150590aaaa9aaa95aa942aa5108531001,
   0x1b81b21b62921b01b418616090a207002000000010140580aaaa9aaa85aa732a9300a620003,
   0x08e1d01bc1c41c21be1c61ba4080040020100100202709a0aaaaaaaa96aa942a84108410002,
   0x1c80901240080080071be1c64090050030110110212704a0aaaa8aaaa5aaa63a95218410000,
   0x1ce2c61260070070071cc1ca40a0060040120121501603a0aaaa7aaaa4aaa82aa6318410000,
   0x0961d01bc1c41c21be1c01ba4090040020100100202608a0aaaaaaaa96aa942a84108410002,
   0x1d62d00070060070071d41d240a007005013140140150390aaaa7aaaa4aaa72aa7418410000,
   0x05c1e41e01da05e1d80be00b307003001001020030380aaaaaaaaaaaa7aa952a73107410003,
   0x0600080080070060061d80be3080040020020210313806a0aaaaaaaaa7aaa74a84217410000,
   0x0621de0070070060071dc1da40a1061041040310500603a0aaaa7aaaa4aaa71aa7408521000,
   0x0641de0070060060081e21e040a107105021021040050390aaaa7aaa94aaa61aa8308521000,
   0x1e81ee0060070070070081e460a308013011011030040380aaaa7aaa84aaa51aa620a741000,
   0x00b1e81ee1e61ec48006005caaa307003001001020030370aaaa7aaa74aa941aa410a720003,
   0x1f40090070060060071f21f040a0060040121401401506a0aaaaaaaaa5aaa72aa6318410001,
   0x00b1f60080070060050061f4aaa40a006004012140140150aaaa5aaa72aaa61aa731a720004,
   0x26a33200710c16e15e1fa00b0040020020200301607a0aaaaaaaaaaaa8aaa63853204100008,
   0x00b00600700600400500608daaa60a207205022030030040aaa84aaa51aaa40aaa30a942006,
   0x12824400700500400400b00b005001001011131461aaaaaaaaaaaaaaaaaa976952114100009,
   0x00b20e20c3ec17c31a086204aaa50a005002002020030150aaaa5aaa72aaa41aa520a720005,
   0x21000700600500700907200b006003003013140260590aaaaaaaaaaaa9aaa84a74314100005,
   0x1720060050050050070e921220a2070120120221502705a0aaaa9aaaa6aaa83aa6316321001,
   0x21800600500500600700821630a308013013030040160490aaaa8aaaa5aaa62aa7307431001,
   0x22822622423222222021e21a80a008004010010020140470aaaa8aaa95aa942aa510a410001,
   0x22a00600600500400700700b0050020020121324707a0aaaaaaaaaaaaaaaa96963224100006,
   0x1fc36400900800600812e22c50a005002002012140260590aaaa9aaaa6aaa73a94219410001,
   0x23013e13c00813a13813622e70a007003003020030150480aaaa8aaaa5aaa52aa520a410001,
   0x23422622423222222021e21c70a007004010010020140480aaaa8aaa95aa942aa510a410001,
   0x22c21200700500815e23600b005002002012140260590aaaaaaaaaaaa9aaa84963214100006,
   0x22e21600724024223e23a00b007003003020030150480aaaaaaaaaaaa8aaa63a74204100005]
def part5_7_3 : List Nat := [0x13421600724024223e23c00b006003003020030150490aaaaaaaaaaaa8aaa63a74204100005,
   0x13600700600700700615e16a0070040040210311516a09a0aaaaaaaaaaaaa85a85314100002,
   0x21a27e24c24a24825024400b008004010010020140470aaaaaaaaaaaa8aa953a84104100005,
   0x21c27e24c24a24825024600b007004010010020140480aaaaaaaaaaaa8aa953a84104100005,
   0x21e00700a0090070072502520080050110110211415908a0aaaaaaaaa9aaa75a95214100002,
   0x25a00800600600a39e25825400a0070130131401502705a0aaaa9aaaa6aaa83aa7414100001,
   0x2660080052642622603a225c00a008014130130140260590aaaa9aaaa6aaa73aa8414100001,
   0x20213e37000700826e30c26840a007003003030040160490aaaa8aaaa5aaa62aa5308410001,
   0x27221a27e26827a22a12800b409004000000010130460aaaaaaaaaaaa8aa743a72008410005,
   0x2780060060060060052762741091060110110211414807a0aaaaaaaaa8aaa75aa5215211002,
   0x27037627e36e27a22a27c00b307003000000010130470aaaaaaaaaaaa8aa743a72007410005,
   0x28822637428628428228027e30a007004020020030150480aaaa8aaaa5aaa52aa6207410001,
   0x00b22800828820214c12a272aaa409004000000010130460aaaa8aaa85aa732aa300a720005,
   0x1ba0253da43643228a00500b0040020100100202608a0aaaaaaaaaaaa9aa95385310410000a,
   0x1b807c1b62921b01b418616080a206002000000010140590aaaa9aaa85aa732a9300a620003,
   0x2980070060060052963ba00b0060040120120222604a0aaaaaaaaaaaa8aaa94a75324100002,
   0x2a000700600600943c3ce29a0070050130131401503909a0aaaaaaaaa7aaa83a86414100002,
   0x0660882f82f60072f42a200b206003001001011150280aaaaaaaaaaaa6aa963a73116310002,
   0x2ac4530090080062aa2a800b0050030110110212604a0aaaaaaaaaaaa8aaa74964214100004,
   0x2b42b20061ae2b02ae1841a840a2060120100100201506a0aaaaaaaa95aa942aa5108531001,
   0x2ba2b81240080080073402ac50a0050030110110212604a0aaaa8aaaa5aaa63a95219410000,
   0x2c20080060062c02be2bc00b006004012012140150390aaaaaaaaaaaa7aaa83a75314100003,
   0x2c400600500500600600817a0070050130131411516a08a0aaaaaaaaa9aaaa5a86424100001,
   0x2c82c60920070070082c42c260a006004012012140150390aaaa7aaaa4aaa72aa631a410000,
   0x2ce0070050080092cc2ca00b007005013130130140380aaaaaaaaaaaa7aaa73a86414100003,
   0x0da2d00070060070080942ce70a007005013130130140380aaaa7aaa94aaa62aa741a410000,
   0x2d62d40f00080ee0ec2fa2d22090050030030300401705a0aaaa9aaaa5aaa62a95306310001,
   0x0801760060060080081781d080a409014012020020030270aaaa6aaa73aaa41aa720a841000,
   0x30c32a00700700700615e00b0050030030210311617a0aaaaaaaaaaaaaaaa85964314100002,
   0x2da0070060060050092d800b0060040040220323704a0aaaaaaaaaaaa8aaaa5a75424100001,
   0x1620060060050080082dc17e0070050050232502603808a0aaaaaaaaa7aaaa4a86524100001,
   0x2de0060060050060070090072082062060220400501807a0aaaaaaaaa5aaa72aa8406322001]
def part5_7_4 : List Nat := [0x00b2ea2e844c3583563502e0aaa50a005003010010020150aaaa5aaa62aa931aa610a720005,
   0x00b07e07615003c03e30a2ecaaa208004002002030040170aaaa5aaa82aaa51aa520a620002,
   0x08400700600600616c07200b0050030030210313704a0aaaaaaaaaaaa8aaa85964314100004,
   0x0d20060050050070082f200b006004004022250260380aaaaaaaaaaaa7aaaa4a75424100003,
   0x0070060060050050050062a43081051031031131512903a0aaaa7aaaa4aaaa3aa6427421100,
   0x2a61440070060050050082f63091061041040310411802a0aaaa6aaaa3aaa82aa7417421000,
   0x0e80a00070060060050092f830a1071050210210311702a0aaaa6aaaa3aaa72aa8317421000,
   0x2ec3023002082fe3062fa0ea2080040020020300401708a0aaaaaaaaa5aaa62a84206310001,
   0x30814e3002082fe3062fc3042070040020020300401809a0aaaaaaaaa5aaa62a84206310001,
   0x30a0080070060060061772ee2080050030030310414905a0aaaa9aaaa6aaa84a95316310000,
   0x17c03c00700700500600720840a207205205032060070190aaaa5aaaa2aaa81aa9508532000,
   0x1fe1500080050050060081f840a208206022022050060190aaaa5aaaa2aaa71aa9408532000,
   0x31831631431231030e30c26a4090040020020200301607a0aaaaaaaaa5aaa52a84208410001,
   0x31a00900700600500600720640a006004004022260270390aaaa7aaaa4aaa93aa6428410000,
   0x31e31c00700700500600731260a207205205032050060180aaaa5aaaa2aaa71aa950a632000,
   0x32231c00800500500600732060a208206022022040050180aaaa5aaa92aaa61aa940a632000,
   0x32407e00600700700700831680a409014012012030040170aaaa5aaa82aaa51aa730a841000,
   0x00b3243261fe17c31a086318aaa409004002002020030160aaaa5aaa72aaa41aa520a720004,
   0x18833200810c16e15e32800b0050020020200301506a0aaaaaaaaaaaa8aaa63963204100007,
   0x33632a00700700700615e00b0060030030210311516a0aaaaaaaaaaaaaaaa85a74314100002,
   0x20000700600600500933032e0070040040220323704909a0aaaaaaaaa8aaaa5a85424100001,
   0x32c00700600600830632a33220a2070120120300401606a0aaaaaaaaa5aaa62aa6306321001,
   0x20418e33c33a33818a33618850a0050020020200301506a0aaaaaaaaa5aaa52a94209410001,
   0x33e00700600600600907200b006003003021031370490aaaaaaaaaaaa8aaa85a74314100004,
   0x08600800700600600600833e60a006003003021031370490aaaa8aaaa5aaa74aa531a410000,
   0x2e034a3483463443423402b650a0050030100100201506a0aaaaaaaa95aa942a95109410001,
   0x35029e34e2e22e20071be34c50a0060040110110212703a0aaaa7aaaa4aaa63aa6219410000,
   0x3564403d600700700734435250a007005012012150160290aaaa6aaaa3aaa82aa7319410000,
   0x3581100090060070070092e450a008006013140140150280aaaa6aaaa3aaa72aa8419410000,
   0x00b2e800700600935a09034aaaa50a015013020020030160aaaa5aaa72aaa41aa820a941000,
   0x35c00700600600830632a3342092060120120300401607a0aaaaaaaaa5aaa62aa6306321001,
   0x00b35e00800600600700835caaa209206012012030040160aaaa5aaa82aaa51aa730a631002]
def part5_7_5 : List Nat := [0x36231c00800500500600736070a209206022022040050170aaaa5aaa92aaa61aa940a632000,
   0x00b20c00600700700700818eaaa50a015012012030040160aaaa5aaa82aaa51aa730a941000,
   0x12827400700500400723800b0040010010111314707a0aaaaaaaaaaaaaaa976852114100009,
   0x36c00700600600643436a3660090060120120222603806a0aaaaaaaaa7aaa94aa6324100001,
   0x24e37237000700826e3e436e30a0060030030300401604a0aaaa8aaaa5aaa62aa5307410001,
   0x37800800600700800700737660a308013010010020140480aaaa8aaa95aa942aa510a741001,
   0x00b37837a28824e14c12a270aaa307003000000010130470aaaa8aaa85aa732aa300a720004,
   0x19237e04100500628a00500b0040010010111402608a0aaaaaaaaaaaa9aa97485211410000a,
   0x19406b00600500500528a00b0040020020121412618a0aaaaaaaaaaaaaaaa96853224100004,
   0x00b37c0520064564544522b4aaa40a206012010010020150aaaa5aaa62aa931aa610a841004,
   0x38400738200700638638037e1081050110110211502708a0aaaaaaaaa6aaa73aa5215211002,
   0x38800738200700638638000b107105011011021150280aaaaaaaaaaaa6aaa73a95215211002,
   0x38c38a00700700700600838490a108105011011021150270aaaa6aaaa3aaa62aa621a521001,
   0x38e3a625c25439239039600b006003010010020140590aaaaaaaaaaaa8aa953a74104100006,
   0x39800800a0090070073903960070040110110211415909a0aaaaaaaaa9aaa75a85214100002,
   0x39c00700600600643436a3680080050120120222603807a0aaaaaaaaa7aaa94a96324100001,
   0x3a000800600600a39e2582560090060130131401502706a0aaaaaaaaa6aaa83aa7414100001,
   0x3940080052642623a43a225e00a0070141301301402606a0aaaaaaaaa6aaa73aa8414100001,
   0x3ac0070050073aa0084043a630a3080130200200301505a0aaaa9aaaa5aaa52aa7207431001,
   0x3b83b61223b43b23b03ae38e60a006003010010020140590aaaa9aaa95aa942aa510a410001,
   0x3c00083be3bc0073f03ba00b006004011011021260380aaaaaaaaaaaa7aaa74a75214100003,
   0x3c40060050050050050073c210a1081151311311413804a0aaaa8aaaa5aaa94aaa525211100,
   0x3c600600500500500500600840a409014021021031270390aaaa7aaaa4aaa73aa8318531000,
   0x29c29e34e2e22e20073ae3c060a006004011011021260380aaaa7aaaa4aaa63aa621a410000,
   0x3d20090070073d043c3cc3ca0080050120121401502709a0aaaaaaaaa6aaa83a96314100002,
   0x3d400600600500500600600950a50a015022022150160280aaaa6aaaa3aaa82aa9419631000,
   0x2903d83d60070070082c43d280a008005012012140150270aaaa6aaaa3aaa72aa731a410000,
   0x10e0070060091081063dc3da0090060131301301402608a0aaaaaaaaa6aaa73aa7414100002,
   0x3e23e03de00600700909410e90a009006013130130140260aaaa6aaa93aaa62aa841a410000,
   0x3ea3163e83e62fe3063e426c3090050020020300401607a0aaaaaaaaa5aaa62a94207410001,
   0x3ec15000800500500600720a50a209206022022050060180aaaa5aaaa2aaa71aa9409632000,
   0x00b2943ee15003c03e2d63eaaaa309005002002030040160aaaa5aaa82aaa51aa520a720003]
def part5_7_6 : List Nat := [0x3f43d83d60070070072c43f260a008005012012150160280aaaa6aaaa3aaa82aa731a410000,
   0x3f81100090060070070093f660a009006013140140150270aaaa6aaaa3aaa72aa841a410000,
   0x15a0ae0080050060070073fa90a30a307023030030040160aaaa5aaa82aaa51aaa30a742000,
   0x00b3fe3fc15635835629c3b8aaa60a006003010010020140aaa95aaa62aa931aa610a720006,
   0x0080060050050050050064001081060120120221516a07a0aaaaaaaaa8aaa95aa6325211001,
   0x40238a00700700700600838880a107105011011021150280aaaa6aaaa3aaa62aa621a521001,
   0x11440c15840a4084064043a830a0060030200200301506a0aaaaaaaaa5aaa52aa5207410001,
   0x4164142e603641241040e0f22090050030200200301607a0aaaaaaaaa5aaa52a95206310001,
   0x0ba00900600500500731d11820a007005022022260270390aaaa7aaaa4aaa93aa7426310000,
   0x41800800600500600600711a30a009006023250250260380aaaa7aaaa4aaa93aa8527410000,
   0x02c37e00700500515c00400b0030010010111402709a0aaaaaaaaaaaa9aa97474211410000b,
   0x00900600500500500607200b0050030030131425806a0aaaaaaaaaaaaaaaaa7964334100003,
   0x41a00600500600600807f0071071051050210311602909a0aaaaaaaaa6aaa83a97315211002,
   0x41c32b00700600600500741a70a106104104021031160290aaaa6aaaa3aaa72aa731a521001,
   0x41a00600500600600835f00b106104104021031160290aaaaaaaaaaaa6aaa83a86315211002,
   0x42442242019c00741e19402c3080030010010111402709a0aaaaaaaaa6aa963a73117410002,
   0x06000700600600500500722a3090040020020121415906a0aaaaaaaaa7aaa85a84227410001,
   0x42614400700600500500719c40a1061041040310411702a0aaaa6aaaa3aaa82aa7418521000,
   0x4280a000700600600500821440a107105021021031160290aaaa6aaaa3aaa72aa8318521000,
   0x42a42c00600600600500742260a308013011011021150280aaaa6aaaa3aaa62aa621a741000,
   0x00b42a42c0e82a6007060424aaa308003001001011140270aaaa6aaa93aa952aa411a720003,
   0x2b63a625c25628c43042e00b0050030100100201506a0aaaaaaaaaaaa8aa953964104100007,
   0x34000800a00900700743000b0060040110110211516a0aaaaaaaaaaaaaaaa75a75214100002,
   0x28e00700600600643439a4320070050120120222603908a0aaaaaaaaa7aaa94a86324100001,
   0x43800800600600a39e3544360080060130131401502807a0aaaaaaaaa6aaa83a97414100001,
   0x3c80080052642623a43a243a0090070141301301402707a0aaaaaaaaa6aaa73aa8414100001,
   0x43e0090070073d043c3ce00b007005012012140150280aaaaaaaaaaaa6aaa83a86314100002,
   0x4424403d60070070082c443e70a007005012012140150280aaaa6aaaa3aaa72aa731a410000,
   0x0b84142e60364124104464442080050030200200301708a0aaaaaaaaa5aaa52a95206310001,
   0x44a00800600500600700844820a008006023250250260390aaaa7aaaa4aaa93aa8526310000,
   0x44c04a0070050060060072e650a309307023040040050180aaaa5aaa92aaa61aaa409642000,
   0x1162e800600600600700841470a50a015013030030040170aaaa5aaa82aaa51aa830a841000]
def part5_7_7 : List Nat := [0x00b45044e04a44a0ba04c416aaa209005003020020030160aaaa5aaa72aaa41aa620a620002,
   0x45200700500600600500702840a2070130110110212703a0aaaa7aaaa4aaa63aa6218531000,
   0x45400900600600600600702a40a208014012012150160290aaaa6aaaa3aaa82aa7318531000,
   0x45600800600600600600702e40a209015013140140150280aaaa6aaaa3aaa72aa8418531000,
   0x45a45044e04a00704604445880a209005003030030040170aaaa5aaa82aaa51aa630a620002,
   0x45e07e07603a0382e703445c80a208004002002040050180aaaa5aaa92aaa61aa520a620002,
   0x00b052009005007007007050aaa40a206022020020030160aaaa5aaa72aaa41aa820a842002,
   0x46008b00600600507228a00b0040020020210313706a0aaaaaaaaaaaaaaaa85853214100006,
   0x46200800800700600630c46040a0040020020210313706a0aaaaaaaaa7aaa74a84218410000,
   0x46a00746800811d46646400b107105011011030040380aaaaaaaaaaaa7aaa62a95205211003,
   0x46e00700600600600647846c1071050120120310414907a0aaaaaaaaa8aaa84a96315211000,
   0x36c0060050050050070084701091070130130323703806a0aaaaaaaaa7aaaa4aa7425211000,
   0x47447200700800822046e46a80a107105011011030040380aaaa7aaa84aaa51aa620a521001,
   0x47600700800711d47846c00b106104011011030040490aaaaaaaaaaaa7aaa62a85205211004,
   0x39c00600500500500700847a1081060130130323703807a0aaaaaaaaa7aaaa4aa7425211000,
   0x47c1f30080080083b046e47670a106104011011030040490aaaa8aaa84aaa51aa620a521001,
   0x00b47e0060060060060071f3aaa70a116114021021040050aaa94aaa61aaa50aa930aa52002,
   0x00b00547e00600600600647caaa70a106104011011030040aaa84aaa51aaa40aa720a831008,
   0x4800080070060050071ea08c3090050030030222602705a0aaaa9aaaa6aaa93a95327410000,
   0x4840090080070060072d14824091051031030310500606a0aaaaaaaaa4aaa71aa6408521000,
   0x00700700600600600500600990a60a115113113041060070aaaa4aaa81aaa70aa950aa52001,
   0x00b10d008008008005006484aaa409105103103031050060aaaa4aaa71aaa60aa740a831004,
   0x48a1de00800600600848848640a1061040210210400505a0aaaa9aaa94aaa61aa7308521000,
   0x00b0070060060050050061deaaa70a116114031031050060aaaa4aaa71aaa60aaa40aa52001,
   0x00b48e48c00800600600748aaaa40a106104021021040050aaa94aaa61aaa50aa830a831004,
   0x1e849200600700700700849060a3070130110110300404a0aaaa8aaa84aaa51aa620a741000,
   0x00b28b2a90050060060061e8aaa60a307013011011030040aaa84aaa51aaa40aa720aa51006,
   0x03e0070060060050060072f02090060040040323703804a0aaaa8aaaa5aaaa4aa6426310000,
   0x49649407615003c03e30a30890a207004002002030040180aaaa5aaa82aaa51aa520a620002,
   0x04c0080070060060060b60482090060040210210313804a0aaaa8aaaa5aaa74aa6316310000,
   0x00b49844e04a44a0ba04c0b8aaa208005003020020030170aaaa5aaa72aaa41aa620a620002,
   0x0260500061ae2b02ae1841a84092060120100100201607a0aaaaaaaa95aa942aa5108531001]
def part5_7_8 : List Nat := [0x00b05400500605640f49a100aaa70a215012010010020160aaaa5aaa62aa931aa610aa51004,
   0x00b00b002003003004004005aaaaaa719215012010010020aaa64aaa31aa920aa710aa61010]
def table5_7 : Layer := [part5_7_0, part5_7_1, part5_7_2, part5_7_3, part5_7_4, part5_7_5, part5_7_6, part5_7_7, part5_7_8]
def part5_8_0 : List Nat := [0x01400d04403402801200800600b7092050020000000101506a0aaaaaaaaaaaa8aa843a9300a620009,
   0x00b00500701c04201000e00c014aaa7092050020000000101506a0aaaaaaaa85aa832aa400a93000a,
   0x00c06e00801f00900700600800b70a2060030010010111516a0aaaaaaaaaaaaaaaa65aa411a620004,
   0x00e17a00a02602400701802202070a2070040020020121602a07a0aaaaaaaaa6aaa83aa521a620003,
   0x01018029c29a29800908202c02870a2080050030030400501906a0aaaaaaaaa5aaa72aa630a620003,
   0x0421ca1ce1cc03c03a0b603803470a2090060040300300401806a0aaaaaaaaa5aaa62aa730a620003,
   0x0462a800800500700800800804490a40a2070220200200301706a0aaaaaaaaa5aaa52aa820a842003,
   0x0520f406205c05404a01604800b70a2060030010010111602a0aaaaaaaaaaaa6aaa63aa411a620004,
   0x00600700700600600500500604c80a3081051031031131612a03a0aaaa7aaaa4aaaa3aa742a731102,
   0x04e05a05805600800600600805480a3091061041040410511902a0aaaa6aaaa3aaa92aa851a731002,
   0x05006005805e00600600600905c80a30a1071050310310411802a0aaaa6aaaa3aaa82aa941a731002,
   0x00b064009005006006005007062aaa50a3080230210210311702a0aaaa6aaaa3aaa72aa931a952002,
   0x00b00500706806604e007007052aaa70a2060030010010111602a0aaaa6aaaa3aaa52aa511a930009,
   0x00b07400900624244428a06e06aaaa4092060120100100201607a0aaaaaaaa95aaa42aa610a841005,
   0x07800700500600600600707600b40a2070130110110212703a0aaaaaaaaaaaa7aaa74aa6218531003,
   0x07c00900600600600700807a00b40a208014012012150160290aaaaaaaaaaaa6aaa93aa7318531002,
   0x07e00600800700500500600400b3080030010010111402709a0aaaaaaaaaaaa9aaa74a7311741000b,
   0x02a00800600600600700708000b40a209015013140140150280aaaaaaaaaaaa6aaa83aa8418531002,
   0x00b00b004005004006006006074aaaaaa419216022020020030170aaaa5aaa72aaa41aa920aa72008,
   0x08e4860fa0a009a0bd08202c00b70a207004002002040050190aaaaaaaaaaaa5aaa72aa520a620003,
   0x09200900700700700600600709070a2080050030030410515a06a0aaaaaaaaa7aaa94aa631a620002,
   0x08600900700500800909809609420a0090070242502502603909a0aaaaaaaaa7aaaa4aa9626310001,
   0x0880a609e00900900500700809a90a40a2072052050420800901a0aaaa5aaaa2aaaa1aaa60a842002,
   0x0a423809e00a0050050070080a090a40a2082060320320700801a0aaaa5aaaa2aaa91aaa50a842002,
   0x00b0a609e00900900500700809caaa40a2072052050420700801a0aaaa5aaaa2aaa91aaa60a842002,
   0x0065dc0070070060050060070a890a2090060040040323703804a0aaaa8aaaa5aaaa4aa742a620002,
   0x00b0b40b20b00ae0ac00609208eaaa70a207004002002040050190aaaa5aaa92aaa61aa620a930009,
   0x0be14c59e08d03c03a0b603803670a2080050030300300401809a0aaaaaaaaa5aaa62aa630a620003,
   0x0080090070070060060060070c070a2090060040310310414a05a0aaaa9aaaa6aaa84aa741a620002,
   0x0070080070070050050060070c270a20a0070050320323803904a0aaaa8aaaa5aaaa4aa852a620002,
   0x0c80080070070070071620c400b2090060040210210313804a0aaaaaaaaaaaa8aaa85aa6316310004,
   0x00b0cc0ca00800500600600708daaa50a309307033050050060190aaaa5aaaa2aaa71aaa50a953002]
def part5_8_1 : List Nat := [0x00b0d20d00080070070061240c8aaa2090060040210210313804a0aaaa8aaaa5aaa74aa731a620002,
   0x00b0060d80d60d40060070080beaaa70a208005003030030040180aaaa5aaa82aaa51aa730a930009,
   0x0460da00800500700800800800890a4092060220200200301607a0aaaaaaaaa5aaa52aa820a842003,
   0x00b00b0070050040050050060daaaaaaa409216032030030040170aaaa5aaa82aaa51aaa30aa73006,
   0x00b004005005004005005005046aaa90a409205022020020030170aaaa5aaa72aaa41aa920aa5200a,
   0x00b006005006006005006006009aaa70a2180150131501501602a0aaaa6aaaa3aaa82aa941aa51004,
   0x00b00500700600400500500601caaa80a309206022030030040170aaaa5aaa82aaa51aaa30aa52008,
   0x0dc00800800700600600500b00b309004002002021031371aaaaaaaaaaaaaaaaaaa85a84217410006,
   0x00b0aa2e92fa3000de2e80dc00baaa307003001001020030370aaaaaaaaaaaa7aaa52aa410a720006,
   0x0de00800700600500700800700b30a0060040040232602705a0aaaaaaaaaaaa9aaaa4aa6427410003,
   0x00b0080080090080070062e80dcaaa3080040020020110313806a0aaaaaaaaa7aaa74aa521a720003,
   0x00b0ea0e80070070060070090e6aaa40a1061041040310500603a0aaaa7aaaa4aaa71aa840a831004,
   0x00b0e20e80080070070080ee0ecaaa40a107105021021040050390aaaa7aaa94aaa61aa930a831004,
   0x0f60f406205c05404a0160f200b80a206003001001011150280aaaaaaaaaaaa6aaa63aa411a620004,
   0x00600700700700700600600602080a2070040020020121516a07a0aaaaaaaaa8aaa85aa522a620003,
   0x00b0060050060070070060070f4aaa80a216013011011021160290aaaa6aaaa3aaa62aa721aa51004,
   0x00b00400600605004e0060060f6aaa80a206003001001011150280aaaa6aaaa3aaa52aa511a93000a,
   0x00b0070080050060060070082c1aaa60a3070230210210400505a0aaaa9aaa94aaa61aa930aa52003,
   0x00b008008007005006007008007aaa40a2072050320500500606a0aaaaaaaaa4aaa71aaa50a842002,
   0x10c00600500600600500500b00b006004004012031261491aaaaaaaaaaaaaaaaaaaa7a75424100008,
   0x00b007007006006006006008007aaa60a4080240220400400505a0aaaa9aaa94aaa61aaa40aa62002,
   0x00b0fc0cc0060060060060080faaaa60a409024022022050060190aaaa5aaaa2aaa71aaa40aa62002,
   0x00b1000080070050060070080feaaa40a2082060320500500603a0aaaa7aaaa4aaa71aaa50a842002,
   0x00b006006006007006007008102aaa90a217014012030030040390aaaa7aaa84aaa51aa830aa51004,
   0x00b00600500600910600806e00daaa80a2160120100100201505a0aaaa9aaa95aaa42aa610aa51005,
   0x00b00b006007008008007009486aaaaaa218014012012040050180aaaa5aaa92aaa61aa830aa51004,
   0x00b00500600500600600700710aaaa80a408014012020020030270aaaa6aaa73aaa41aa820aa51008,
   0x08a00800700600600500800800b50a0050030030220323706a0aaaaaaaaaaaaaaaaa5a95329410003,
   0x08a0080070060070060084b600b40a0050030030210313704a0aaaaaaaaaaaa8aaa85a95318410004,
   0x00b00700700700700600600708aaaa40a005003003021031370490aaaa8aaaa5aaa74aa631a720004,
   0x11000800600700700600710e00b50a308013011011021160290aaaaaaaaaaaa6aaa73aa6219641002,
   0x00b112008006006006005007110aaa50a308013011011021160290aaaa6aaaa3aaa62aa721a951005]
def part5_8_2 : List Nat := [0x11400800700600500600700700b3090040030030222502605a0aaaaaaaaaaaa9aaaa4a85327410005,
   0x00b10a1281202be2ac2b62c0116aaa4080040020100100202709a0aaaaaaaa96aaa42aa510a720006,
   0x12200800600600700700600810490a50a0150130210210312804a0aaaa8aaaa5aaa73aa831a941000,
   0x00b00800700600500500600759baaa40a4090240320321601703a0aaaa7aaaa4aaa92aaa51a852000,
   0x00700900700600700700700812670a0080060141311311415906a0aaaaaaaaa7aaa95aa852a410001,
   0x00b10a1281202be2ac2b611a116aaa4090040020100100202608a0aaaaaaaa96aaa42aa510a720006,
   0x00b0070cc007005006006008120aaa60a208206032040040050290aaaa6aaa93aaa61aaa40a942004,
   0x10a0da00600600800800800800b80a408014012020020030390aaaaaaaaaaaa7aaa52aa720a841003,
   0x00b00700700600600600600812aaaa60a4090240220400400503a0aaaa7aaa94aaa61aaa40aa62002,
   0x13012e00700700700600812c00b50a108105021021031160280aaaaaaaaaaaa6aaa83aa8319521002,
   0x00b00600600600600600600712eaaa80a117115031031041170290aaaa6aaaa3aaa82aaa41aa52001,
   0x00b134198007006006005007130aaa50a108105021021031160280aaaa6aaaa3aaa72aa931a831005,
   0x11513800700600700800913600b60a208206022030030040280aaaaaaaaaaaa6aaa62aa930a632002,
   0x00b00b006006005006006007138aaaaaa218216032040040050290aaaa6aaa93aaa61aaa40aa63002,
   0x00b00613a006005006006007115aaa60a208206022030030040280aaaa6aaa83aaa51aaa30a942006,
   0x00b006007006006005006007114aaa40a0040030030222502605a0aaaa9aaaa6aaa93aa632a720004,
   0x01c13800800600700700813c00780a3093070230300300401708a0aaaaaaaaa5aaa62aaa30a742001,
   0x00b00b006006005006006007138aaaaaa319317033040040050170aaaa5aaa92aaa61aaa40aa73003,
   0x00b00700700700500600600816caaa40a2072050220400400503a0aaaa7aaa94aaa61aaa40a842004,
   0x00b0060070050050060060070daaaa80a4080240220300300404a0aaaa8aaa84aaa51aaa30aa62004,
   0x14610212a0fe14414214013e00b90a207004002020020030380aaaaaaaaaaaa7aaa52aa520a620005,
   0x1400080060060060051bc0c400b2090060040220220323806a0aaaaaaaaaaaaaaaaa5aa6426310003,
   0x00b14c59e0bc08659c59a124148aaa2080050030200200301708a0aaaaaaaaa5aaa52aa620a620003,
   0x00b15215000700600600700914eaaa20a007005022022260270390aaaa7aaaa4aaa93aa842a620002,
   0x00600800700700500600700815490a20a0070050232502502605a0aaaa9aaaa6aaa93aa852a620002,
   0x0dc0080080070060060e015600b3080040020020210313806a0aaaaaaaaaaaaaaaa85a84217410006,
   0x13e0070060060060060c415800b2080050030210210313806a0aaaaaaaaaaaaaaaa85a95316310006,
   0x00715a00700700700700614013e90a2080050030210210313806a0aaaaaaaaa7aaa74aa631a620002,
   0x15c00700600500500700800700b2090060040220222602705a0aaaaaaaaaaaa9aaaa4aa6426310005,
   0x16a1ac00816816616416216000b2090060040200200301605a0aaaaaaaaaaaa8aaa63aa6206310006,
   0x00600900700700600600716f15c90a2090060040220222602705a0aaaa9aaaa6aaa93aa742a620002,
   0x15400700600500600700700600b20a0070050232502502605a0aaaaaaaaaaaa9aaaa4aa7526310005]
def part5_8_3 : List Nat := [0x16c00700600500600700700800b40a2082060220400400503a0aaaaaaaaaaaa7aaa72aa9408532003,
   0x00b004006006006006006007146aaa90a207004002020020030380aaaa7aaa74aaa41aa620a93000b,
   0x00600500600500400400300b00b2060030010010111516a1aaaaaaaaaaaaaaaaaaa76a7311631000d,
   0x00700900700600600700817000b60a006004004022250260380aaaaaaaaaaaa7aaaa4aa642a410003,
   0x00b17a00a178176007018174172aaa2080040020020121502806a0aaaaaaaaa6aaa83aa521a620003,
   0x17c17a00a17817600701817402090a2070040020020121502907a0aaaaaaaaa6aaa83aa521a620003,
   0x00b18029c29a2981aa02e47e17eaaa2080050030030300401806a0aaaaaaaaa5aaa62aa630a620003,
   0x00b005007006005006006007182aaa70a007005013130130140380aaaa7aaa94aaa62aa841a720007,
   0x02000700800700500713b00600b2070040020020121502907a0aaaaaaaaaaaa9aaa94a84216310008,
   0x17400800700600600600600b00b208005003003013151281aaaaaaaaaaaaaaaaaaaa6a95326310003,
   0x01800700600600500500600700b2090060040040141526a07a0aaaaaaaaaaaaaaaaa8aa6436310002,
   0x18400700600600500500700800840a2082062060320421802a06a0aaaaaaaaa6aaaa3aaa518532001,
   0x18a00800600500500500718818640a2092070220220321702a06a0aaaaaaaaa6aaaa3aa9418532001,
   0x17e00800800646019219018c00b2080050030030300401806a0aaaaaaaaaaaa8aaa73a95306310007,
   0x00b19a198196007007006009194aaa30a1071050210210311702a0aaaa6aaaa3aaa72aa931a731003,
   0x1a41a24960081a819e19c00500b2080040020020300401708a0aaaaaaaaaaaa8aaa73a84206310009,
   0x1a00080060060060060091921a620a0070050050320424905a09a0aaaaaaaaa9aaaa6aa7526310001,
   0x1aa0070060060050080084801a820a0080060060333703804a08a0aaaaaaaaa8aaaa5aa8636310001,
   0x15e0080070060060070070090c650a30a3080230230500601905a0aaaa9aaaa5aaa82aaa509642001,
   0x1b60930081c61be1b01ae00600b2090050030200200301607a0aaaaaaaaaaaa8aaa63a95206310008,
   0x1b200900700600600614a1bc1b820a0080060220220323804a08a0aaaaaaaaa8aaaa5aa8426310001,
   0x1b41c40070060060090b81c21be20a0090070230232602703a07a0aaaaaaaaa7aaaa4aa9526310001,
   0x1c80090070050080090980961c620a00a0080242502502603907a0aaaaaaaaa7aaaa4aaa626310001,
   0x03e00800700600600600700800860a40a4090240400400501805a0aaaa9aaaa5aaa72aaa40a752001,
   0x00b1ca1ce1cc1c81b41b21e616aaaa2090060040200200301605a0aaaa9aaaa5aaa52aa720a620003,
   0x01c1ca0070060070080080091ac80a60a0160140300300401705a0aaaa9aaaa5aaa62aa930a941001,
   0x00b00700500600901e00806e00daaa70a2150120100100201606a0aaaaaaaa95aaa42aa610aa51005,
   0x1d000500400700700700800400b0080060131301301402709a0aaaaaaaaaaaa9aaa84a9741410000b,
   0x1d600700500800800700700800b0090070141311311412719a0aaaaaaaaaaaaaaaaa6aa8524100004,
   0x1d400700500600600600900a00b00a0080151321321425906a0aaaaaaaaaaaaaaaaa7aa9634100003,
   0x1d200600500500500800900900b00a0090161331334704805a0aaaaaaaaaaaa9aaaa6aaa744100003,
   0x1821d80090070091d21d41d61d080a0080060131301301402709a0aaaaaaaaa6aaa73aa841a410002]
def part5_8_4 : List Nat := [0x12600600500700900900900800b0070060040211301403806a0aaaaaaaaaaaaaaaaa5a87524100007,
   0x1e01de0090070091d21d41dc1da90a0090060131301301402608a0aaaaaaaaa6aaa73aa841a410002,
   0x00b0070070070060070070081d8aaa80a018016023140140150280aaaa6aaaa3aaa72aaa51aa41000,
   0x00b004007006005005006006182aaa80a008006013130130140270aaaa6aaa93aaa62aa941a720008,
   0x00b1ee1ec1ea23e1ba0ce1e41e2aaa30a0060030200200301506a0aaaaaaaaa5aaa52aa620a720004,
   0x00b1f20070060060050060070baaaa70a50a015013030030040170aaaa5aaa82aaa51aa930aa51007,
   0x14e0090060060060085b81f400b20a007005022022260270390aaaaaaaaaaaa7aaaa4aa7426310003,
   0x1f600800600500700700709600b30a009006023250250260380aaaaaaaaaaaa7aaaa4aa8527410003,
   0x00b0080090080050060060071f8aaa60a308307033040040060180aaaa5aaaa2aaa71aaa50aa53003,
   0x00b0070080060060060060071ecaaa90a60a026023040040050170aaaa5aaa92aaa61aaa40aa72003,
   0x00b00b0050060060060070081eeaaaaaa31a016013030030040160aaaa5aaa82aaa51aa930aa51006,
   0x1fe1fc00800600700700813c1fa90a30a3080230300300401605a0aaaa9aaaa5aaa62aaa30a742001,
   0x00800800700500600600600720070a30a3080230310310412804a0aaaa8aaaa5aaa83aaa41a742000,
   0x0070080070060050050060071b380a40a4090240320321701803a0aaaa7aaaa4aaaa2aaa51a852000,
   0x20200600800700500500600600b40a0040010010111314607a0aaaaaaaaaaaaaaaa76a83118410009,
   0x00b0070070080080060060083e6aaa3080040010010111314707a0aaaaaaaaa8aaa65aa411a720005,
   0x20400800800700500700800700b40a0040020020121402706a0aaaaaaaaaaaa9aaa84a84218410007,
   0x23000800700600600600600600b30a0050030030131412618a0aaaaaaaaaaaaaaaaa6a95327410003,
   0x00700700600600600600700800880a40a0140120120221502806a0aaaaaaaaa6aaa83aa731a841001,
   0x00b007008009008006007226204aaa40a0040020020121402706a0aaaaaaaaa6aaa73aa521a720005,
   0x21421222000820e20c20a20800b60a006003003020030150490aaaaaaaaaaaa8aaa63aa520a410005,
   0x21800900800700700700710c21660a0070040040210311516a09a0aaaaaaaaaaaaa85aa631a410002,
   0x00800900700600600600846421a60a0070050050220323704a07a0aaaaaaaaa8aaaa5aa742a410001,
   0x21000a00700700600800831421c50a0080060060232602703906a0aaaaaaaaa7aaaa4aa8529410001,
   0x00722200700600600700700922090a30a3080230230400501704a0aaaa8aaaa5aaa72aaa40a742001,
   0x00b224007007007008008009212aaa60a016013013030040160490aaaa8aaaa5aaa62aa830aa41001,
   0x00b006224008007210008218214aaa60a006003003020030150490aaaa8aaaa5aaa52aa620a720007,
   0x00b00700822a22800700722607eaaa4090040010010111402608a0aaaaaaaaa6aaa63aa411a720006,
   0x00600600600600600500600700a90a70a1161141140410511802a0aaaa6aaaa3aaa92aaa51aa52001,
   0x00b005006005005005005006008aaa80a409024021021031160280aaaa6aaaa3aaa72aa931aa62004,
   0x00700700600700700600700800780a4090140110110211502708a0aaaaaaaaa6aaa73aa621a841002,
   0x22e00900900800600713b22c00b3090050020020121502705a0aaaaaaaaaaaa9aaa94a94217410006]
def part5_8_5 : List Nat := [0x00b23400823200900600723022eaaa3090050020020121502705a0aaaa9aaaa6aaa83aa521a720004,
   0x2364860070070070070081f000760a4090140120120400501809a0aaaaaaaaa5aaa72aa730a741001,
   0x00b23809e00a0050050070080a2aaa40a208206032032060070190aaaa5aaaa2aaa81aaa50a842002,
   0x00b23a0b0006007007006007236aaa60a409014012012040050180aaaa5aaa92aaa61aa830aa51006,
   0x23c13800700600600700700900760a30a3070230400400501708a0aaaaaaaaa5aaa72aaa40a742001,
   0x00b00700800700500500500623caaa60a30a307023040040050170aaaa5aaa92aaa61aaa40aa52006,
   0x23c1ea00700600600700700900860a30a3080230400400501706a0aaaaaaaaa5aaa72aaa40a742001,
   0x00b004007008005005005006040aaa90a30a006013030030040160aaaa5aaa82aaa51aa930aa51009,
   0x00700400400300400400400b00b0050030030131412716a0aaaaaaaaaaaaaaaaaaaa796432410000d,
   0x10c00600500600500500600b00b0060040040120321526a0aaaaaaaaaaaaaaaaaaaa8a75424100008,
   0x01400d04442429424007520200b80a206002000000010140580aaaaaaaaaaaa8aa843a9300a620008,
   0x00700a00700700600800846612670a0070050050232502603806a0aaaaaaaaa7aaaa4aa752a410001,
   0x07500600600600500400600500b2080040020020121425909a0aaaaaaaaaaaaaaaa97a84226310007,
   0x24800800700600500813b15800b2090050030030131502806a0aaaaaaaaaaaa9aaa94a95316310006,
   0x20200600700600500400500400b2070030010010111415809a0aaaaaaaaaaaaaaaa76a7311631000b,
   0x21600500500600500500600400b0060040040210311515a09a0aaaaaaaaaaaaaaaa96a7531410000b,
   0x25000600500500500500600b00b0070050050220321627a0aaaaaaaaaaaaaaaaaaaa8a86424100007,
   0x17000600500500400800800600b0070050050230333704908a0aaaaaaaaaaaaaaaaa6a86534100006,
   0x24e00600500400800900900700b0090070070242502603907a0aaaaaaaaaaaaaaaaa5aa8624100006,
   0x00b00800600600600500700824caaa20a2070120120221502705a0aaaa9aaaa6aaa83aa731a631003,
   0x25825626e00725425225021600b50a0050030030200301605a0aaaaaaaaaaaa8aaa63a95209410006,
   0x00b00613a005005006006007128aaa80a409024022030030040280aaaa6aaa83aaa51aaa30aa62004,
   0x00700700600600600600600700880a40a0150130210210313905a0aaaa9aaaa6aaa74aa831a841000,
   0x21a00600600600600900800700b0070050030120311504907a0aaaaaaaaaaaaaaaaa6a86424100008,
   0x00b25a09e008008005006007145aaa40a207205205032060070190aaaa5aaaa2aaa81aaa50a842004,
   0x12600500500400700700700500b0070050050232502603808a0aaaaaaaaaaaaaaaaa5a86524100009,
   0x00900700600600600600600700630a1071051050310411715a09a0aaaaaaaaa9aaa95aa8417421002,
   0x25c00800600700700600600800730a1081060210210311615a09a0aaaaaaaaa9aaa85aa8317421002,
   0x06e00700600600600600600700640a2070130110110211515a09a0aaaaaaaaa9aaa75aa6218531002,
   0x00c06e0082a400900700607520280a2070030010010111415909a0aaaaaaaaa9aaa65aa411a620004,
   0x2642564c44c021c26010c25e00b50a0050020020200301506a0aaaaaaaaaaaa8aaa63a94209410007,
   0x26a0090070070060060084a226650a0070040040220323804a08a0aaaaaaaaa8aaaa5aa6429410001]
def part5_8_6 : List Nat := [0x03022200700600600700700926e80a30a3080230230400501805a0aaaa9aaaa5aaa72aaa40a742001,
   0x00b2720070070070080081f0256aaa50a0150120120300401605a0aaaa9aaaa5aaa62aa730a941001,
   0x00b27427215e00821026a103258aaa50a0050030030200301605a0aaaa9aaaa5aaa52aa620a720006,
   0x07e00727600800500600700400b4090040010010111402608a0aaaaaaaaaaaa9aaa74a8311841000a,
   0x22600800800700600600500700b3090040020020121412618a0aaaaaaaaaaaaaaaa96a84227410004,
   0x20600a00700600600600808000850a1081051050310411702908a0aaaaaaaaa6aaa93aa8419521002,
   0x13012e00700700700600812c27650a1091060210210311602808a0aaaaaaaaa6aaa83aa8319521002,
   0x20600a00700600600600808000b50a107104104031041170290aaaaaaaaaaaa6aaa93aa7419521002,
   0x27800a00700600600600808000740a1061041040310411702a09a0aaaaaaaaa6aaa93aa7418521002,
   0x00b006008007006005005007206aaa50a107104104031041170290aaaa6aaaa3aaa82aa841a831005,
   0x00b004005005005005005005007aaa80a409014011011021150270aaaa6aaaa3aaa62aa721aa51008,
   0x17227e18600800527c13b27a00b2080040020020121502806a0aaaaaaaaaaaa9aaa94a84216310007,
   0x28000700600600600600700827e60a40a0140120120221602906a0aaaaaaaaa6aaa93aa731a741001,
   0x28600800624628428200700600b40a207012010010020150590aaaaaaaaaaaa8aaa53aa5108531006,
   0x06a00700524628400800700500b4092060120100100201506a0aaaaaaaaaaaa8aaa53aa5108531007,
   0x28a00700600600600500700828840a2090140120120222703a07a0aaaaaaaaa7aaa94aa7328531001,
   0x29000900600600600700828e28c40a20a0150130131501602906a0aaaaaaaaa6aaa93aa8418531001,
   0x24200800600600700700707229240a20a0160141401401502806a0aaaaaaaaa6aaa83aa9518531001,
   0x29e46229c29a2980090825c829480a2090050030030400501805a0aaaa9aaaa5aaa72aa630a620003,
   0x00b2a200900624229028a06e286aaa40a207012010010020150590aaaa9aaa95aaa42aa610a841005,
   0x24417a00a1781760070180222a680a2080040020020121602906a0aaaaaaaaa6aaa83aa521a620003,
   0x00b2a8008005007008008008044aaa40a2070220200200301605a0aaaa9aaaa5aaa52aa820a842003,
   0x00b00400601c42c29e24400c014aaa80a206002000000010140580aaaa9aaa85aa832aa400a93000b,
   0x1162dc2b02ae2da2d800700500b4080040020100100202608a0aaaaaaaaaaaa9aaa53a8410841000a,
   0x1151380070060070080091362b060a2092070220300300402808a0aaaaaaaaa6aaa62aa930a632002,
   0x2b613d0080070070062b42b200b40a0060040120120222704a0aaaaaaaaaaaa8aaa94aa6328410002,
   0x11a10400800800700700600700b40a0050030110110212618a0aaaaaaaaaaaaaaaa75a95218410004,
   0x2ac43800800700700811e2ba2b840a0070050130131501603a09a0aaaaaaaaa7aaa93aa7418410002,
   0x2be1d800700600800811e2bc2ae40a0080060141401401503909a0aaaaaaaaa7aaa83aa8518410002,
   0x2c01042000090080071180f800b4090050030110110212704a0aaaaaaaaaaaa8aaa74a95218410004,
   0x00b2c62c42c20070080072b62c0aaa4090050030110110212704a0aaaa8aaaa5aaa63aa621a720004,
   0x2ce4561b30070070082ca2c800b40a0060040120121501603a0aaaaaaaaaaaa7aaa93aa6318410003]
def part5_8_7 : List Nat := [0x2d20090070060060060070072d040a0070050130131511617a09a0aaaaaaaaaaaaaa5aa7428410001,
   0x00b2aa2d62d40070070072d22ceaaa40a0060040120121501603a0aaaa7aaaa4aaa82aa731a720004,
   0x10a1280070070082e00092de2dc80a4090140120200200302708a0aaaaaaaaa6aaa52aa720a841002,
   0x2e445e00700600700811e2e200b40a007005013140140150390aaaaaaaaaaaa7aaa83aa7418410003,
   0x00900800700600600600700700840a0080060141411411516a08a0aaaaaaaaa9aaaa5aa8528410001,
   0x00b1322e60070060060070092e4aaa40a007005013140140150390aaaa7aaaa4aaa72aa841a720004,
   0x2e80080070060060050e40e000b3090050030030220323806a0aaaaaaaaaaaaaaaaa5a95327410003,
   0x0e62ee0070070060072ec2ea00b40a1061041040310500603a0aaaaaaaaaaaa7aaa82aa7408521003,
   0x00900800700700600600700700740a1071051050320510616a09a0aaaaaaaaaaaaaa4aa8518521000,
   0x00b0070070060080060070092eeaaa70a1161140110310500603a0aaaa7aaaa4aaa71aaa40aa52001,
   0x0ec2ee0070070072f42f22f000b40a107105021021040050390aaaaaaaaaaaa7aaa72aa8308521003,
   0x0ee0090070060060060070082f640a1081060220220410515a08a0aaaaaaaaa9aaa94aa9418521000,
   0x0aa2e90060070070070082f800b60a308013011011030040380aaaaaaaaaaaa7aaa62aa620a741003,
   0x00b2fe2fc00800600600700a2faaaa40a1071050310310500603a0aaaa7aaaa4aaa71aa940a831003,
   0x00b0070070060060060070080aaaaa60a307013011011030040380aaaa7aaa84aaa51aa720aa51006,
   0x0de00700600600500600600500b30a0060040040232612719a0aaaaaaaaaaaaaaaaa6aa6437410002,
   0x00b0ea0f0008007006007009300aaa40a1061041040410600703a0aaaa7aaaa4aaa81aa850a831003,
   0x00b0070080050060060070082e9aaa60a308023021021040050390aaaa7aaa94aaa61aa930aa52003,
   0x30200800600600600600700600b40a0060040121401401506a0aaaaaaaaaaaa8aaa83aa6318410007,
   0x23000900700600800600600800b40a0050040120111411516a0aaaaaaaaaaaaaaaa95a96328410002,
   0x00b008008007006006007230302aaa40a0060040121401401506a0aaaaaaaaa5aaa72aa731a720005,
   0x00b00b004005005004005005008aaaaaa41a016014022150150160aaaa5aaa82aaa71aaa41aa51008,
   0x1430a200800600600730630400b40a208206022022050060190aaaaaaaaaaaa5aaa82aa9408532001,
   0x00600400400400400400200b00b0050030030210311617a1aaaaaaaaaaaaaaaaaaa9696431410000f,
   0x00b006007008007006007226204aaa50a005002002012140260590aaaa9aaaa6aaa73aa521a720006,
   0x00b30a0cc009006006006008143aaa40a208206022022050060190aaaa5aaaa2aaa71aaa40a842004,
   0x00700900700700600600837221a70a0070040040220323704907a0aaaaaaaaa8aaaa5aa642a410001,
   0x00b39832a31200800700826830caaa40a007003003030040160490aaaa8aaaa5aaa62aa630a720005,
   0x00b27427231831626226a103264aaa50a0050020020200301506a0aaaaaaaaa5aaa52aa520a720006,
   0x31a00900700600600700810100b40a006004004022260270390aaaaaaaaaaaa7aaaa4aa6428410003,
   0x14500a00700700500700831c00840a2072052050320600701908a0aaaaaaaaa5aaa92aa9508532001,
   0x32216e00800600600700831e00750a2092060220220500601809a0aaaaaaaaa5aaa82aa9409632001]
def part5_8_8 : List Nat := [0x00b00b007005005005006006272aaaaaa50a025022022040050170aaaa5aaa92aaa61aaa40aa72005,
   0x00b00b004005005005005005274aaaaaa51a015012012030040160aaaa5aaa82aaa51aa830aa5100a,
   0x20400800700600500700810c00b60a006003003013140260590aaaaaaaaaaaa9aaa84aa531a410005,
   0x24c00600500500500600700600b20a2070120120221502705a0aaaaaaaaaaaa9aaa94aa6316321006,
   0x32612e00700700700600832400b40a107105021021031160290aaaaaaaaaaaa6aaa83aa8318521002,
   0x32800600500500700700700700b30a308013013030040160490aaaaaaaaaaaa8aaa73aa7307431005,
   0x00b398007006006006007008328aaa30a308013013030040160490aaaa8aaaa5aaa62aa830a741004,
   0x33a33835633c33433233032c00b80a008004010010020140470aaaaaaaaaaaa8aaa53aa510a410005,
   0x33e33835633c33433233032e00b70a007004010010020140480aaaaaaaaaaaa8aaa53aa510a410005,
   0x34434200800a00900800735a34070a0080050110110211415908a0aaaaaaaaa9aaa75aa621a410002,
   0x34a41200800700700600941c34670a0090060120120222703906a0aaaaaaaaa7aaa94aa732a410001,
   0x3363b23540070070094d255634c70a00a0070130131501602805a0aaaa9aaaa6aaa93aa841a410001,
   0x00b358007006007007007008356aaa40a409024030030040160490aaaa8aaaa5aaa62aaa30a852001,
   0x00b41600700600a36a00a4ca338aaa70a017014020020030150480aaaa8aaaa5aaa52aa820aa41001,
   0x00b00535c00636833634a34433aaaa80a008004010010020140470aaaa8aaa95aaa42aa610a720009,
   0x0dc00700600600500500600700b3090040020020121314706a0aaaaaaaaaaaaaaaa96a84227410006,
   0x20400900900800600700935e00b50a005002002012140260590aaaaaaaaaaaa9aaa84a94219410006,
   0x36221222000820e20c20a36000b70a007003003020030150480aaaaaaaaaaaa8aaa63aa520a410005,
   0x00b005007007006007007218362aaa70a007003003020030150480aaaa8aaaa5aaa52aa620a720008,
   0x3683d000900600800900a55a36470a00a0080141401401502705a0aaaa9aaaa6aaa83aa951a410001,
   0x00b00536c00736833634a34433eaaa70a007004010010020140480aaaa8aaa95aaa42aa610a720008,
   0x35e00500500400500500400b00b006003003013141261591aaaaaaaaaaaaaaaaaaaa7a7432410000b,
   0x00600400400300300300200b00b0050020020121324717a1aaaaaaaaaaaaaaaaaaaa9963224100010,
   0x36000600500700600500500b00b008004004021031151481aaaaaaaaaaaaaaaaaaa96a85314100009,
   0x20800600500700600500500b00b007004004021031151491aaaaaaaaaaaaaaaaaaa96a85314100009,
   0x20a00600500600500500800700b0080050050220321526a09a0aaaaaaaaaaaaaaaaa8a96424100006,
   0x37000700600400900900a36e00b00a0070070242502603806a0aaaaaaaaaaaaaaaaa5aa8624100005,
   0x37200600500500500800900800b0090060060230333704907a0aaaaaaaaaaaaaaaaa6aa7534100005,
   0x32c00637637400700500500b00b009005011011021141471aaaaaaaaaaaaaaaaaaa86a95214100009,
   0x32e00637637400700500500b00b008005011011021141481aaaaaaaaaaaaaaaaaaa86a95214100009,
   0x37e00700600600537c37a37800b00a0070130130232603806a0aaaaaaaaaaaaaaaaa5aa7424100005,
   0x38800800500538638438238000b00a0080140141401502705a0aaaaaaaaaaaa9aaa94aa8514100005]
def part5_8_9 : List Nat := [0x39400900539239038e38c38a00b00a009015130130140260590aaaaaaaaaaaa9aaa84aa9414100005,
   0x00b39832a3123100083e458430eaaa30a0060030030300401604a0aaaa8aaaa5aaa62aa630a720004,
   0x39c00700600600600537839a00b0090060120120221425908a0aaaaaaaaaaaaaaaaa7aa6324100006,
   0x3400063a000700600539a39e00b0080050110110211415908a0aaaaaaaaaaaaaaaa86a9521410000a,
   0x3a80080060063a63a437a3a200b00a0070130131401502705a0aaaaaaaaaaaa9aaa94aa7414100006,
   0x3ae0070050053a63ac37a3aa00b0090060130131401502706a0aaaaaaaaaaaa9aaa94aa7414100007,
   0x3b000700600500800800800900b00a0070140141411512719a0aaaaaaaaaaaaaaaaa6aa8524100003,
   0x00b3b235400700700a46c3b03a8aaa00a0070130131401502705a0aaaa9aaaa6aaa83aa841a410001,
   0x3bc0080053ba3b83b63b438a00b00a008014130130140260590aaaaaaaaaaaa9aaa84aa8414100006,
   0x3c00070053ba3b83b63b43be00b00a0070141301301402606a0aaaaaaaaaaaa9aaa84aa8414100007,
   0x3c400700500600600600a3b63c200a00a0161321321425906a09a0aaaaaaaaaaaaaa7aaa634100002,
   0x3c80070050050050090093b83c600a00a0171331334704805a08a0aaaaaaaaa9aaaa6aaa744100002,
   0x3cc0070050050080090090093ca00a00a0181344604604705908a0aaaaaaaaa9aaaa6aaa844100002,
   0x00b3d03540063cc3c83c45343bcaaa00a008014130130140260590aaaa9aaaa6aaa73aa941a410001,
   0x30c2125160073083d83d63d200b40a007003003030040160490aaaaaaaaaaaa8aaa73aa5308410005,
   0x2643284aa0083de3dc3da00600b4090040020020200301607a0aaaaaaaaaaaa8aaa63a84208410008,
   0x2703285860080070073e000600b3090050020020300401607a0aaaaaaaaaaaa8aaa73a94207410008,
   0x3e400800600600600600700800730a0080050050320424905a08a0aaaaaaaaa9aaaa6aa7527410001,
   0x00b00d0443fc30e3ee0753e600baaa307003000000010130470aaaaaaaaaaaa8aa843aa300a720008,
   0x00b33a0073fc30c22e07520200baaa409004000000010130460aaaaaaaaaaaa8aa843aa300a720009,
   0x3f200500600600500500600500b1091060110110211414807a0aaaaaaaaaaaaaaaa86aa5215211009,
   0x00800600500500500400500b00b10a107012012022142481aaaaaaaaaaaaaaaaaaaa8aa6325211006,
   0x00b0080060060060060060083f2aaa1091060110110211414807a0aaaaaaaaa8aaa75aa621a521003,
   0x3ee0080070060050073ea3f400b30a0060030030131502705a0aaaaaaaaaaaa9aaa94aa5317410005,
   0x3e600600800700500500600600b3080040010010111314707a0aaaaaaaaaaaaaaaa76a83117410009,
   0x3fc3380083ec3f03fa3f83f600b30a007004020020030150480aaaaaaaaaaaa8aaa63aa6207410005,
   0x4000090070070070070073f83fe30a0080050210210311516a09a0aaaaaaaaaaaaa85aa7317410002,
   0x4040090070060060060091bc40230a0090060220220323804a07a0aaaaaaaaa8aaaa5aa8427410001,
   0x40a00a0070060060080091e840630a00a0070230232602703906a0aaaaaaaaa7aaaa4aa9527410001,
   0x41000900700500700800809640c30a00a0080242502502603806a0aaaaaaaaa7aaaa4aaa627410001,
   0x00b41651241441040a4044003fcaaa30a007004020020030150480aaaa8aaaa5aaa52aa720a720004,
   0x00800500500400400400400b00b0050030020120222616a0aaaaaaaaaaaaaaaaaaaa896432410000c]
def part5_8_10 : List Nat := [0x41a00600500500400937a00700b0080060130130232603908a0aaaaaaaaaaaaaaaaa5a97424100007,
   0x42041e00800700700600941c34870a0070050120120222603908a0aaaaaaaaa7aaa94aa732a410001,
   0x00b00424a006006006006007422aaa80a008005012012140150270aaaa6aaaa3aaa72aa831a720008,
   0x42c1ca1ce1cc03c42a42803842480a20a0060040300300401705a0aaaa9aaaa5aaa62aa730a620003,
   0x00b00b00500600700700600758eaaaaaa319015012012040050170aaaa5aaa92aaa61aa830aa51006,
   0x00900600500500500500600b00b0080060140140242628a0aaaaaaaaaaaaaaaaaaaa9a97544100004,
   0x42013d00800700700600956a00b60a0060040120120222604a0aaaaaaaaaaaa8aaa94aa632a410002,
   0x2b800500400400700700700400b0070050130131401503909a0aaaaaaaaaaaaaaaa94a8641410000b,
   0x00b006432007007007006007430aaa60a006004011011021260380aaaa7aaaa4aaa63aa721a720006,
   0x00b432007006007007006008434aaa60a016014021021031270390aaaa7aaaa4aaa73aa931aa41000,
   0x43a43800800700700911e5802b870a0070050130131401503909a0aaaaaaaaa7aaa83aa741a410002,
   0x0f210e32400800600600600b00b207004002002012151281aaaaaaaaaaaaaaaaaaa96a84226310004,
   0x00700600600500500500600700b3081051031031131512903a0aaaaaaaaaaaa7aaaa4aa6427421103,
   0x00b44005843e00700600600843caaa3091061041040310411802a0aaaa6aaaa3aaa82aa841a731003,
   0x0f800600600600500500500b00b0060040120120222614a1aaaaaaaaaaaaaaaaaaaa7a75324100008,
   0x44200600500500500500600b00b0070050130130232628a0aaaaaaaaaaaaaaaaaaaa9a86434100006,
   0x2a01042000090080074420f800b50a0050030110110212604a0aaaaaaaaaaaa8aaa74a95219410004,
   0x28a00700600600600500700800740a2080140120120222703a08a0aaaaaaaaa7aaa94aa7328531001,
   0x44400900600600600700828e07040a2090150130131501602907a0aaaaaaaaa6aaa93aa8418531001,
   0x00b006005005006007007007007aaa80a2160220200200301606a0aaaaaaaaa5aaa52aa820aa62003,
   0x00b2a200900624244428a06e06aaaa40a2060120100100201506a0aaaaaaaa95aaa42aa610a841005,
   0x06c4524dc44e44c44a44844600b50a0050030100100201506a0aaaaaaaaaaaa8aaa53a95109410007,
   0x00b008006006007007006008104aaa50a0150130210210312704a0aaaa8aaaa5aaa73aa831a941000,
   0x00b0070080080070070064682a0aaa50a0050030110110212604a0aaaa8aaaa5aaa63aa621a720005,
   0x45400600500500600600600b00b007005013013141151391aaaaaaaaaaaaaaaaaaaa6a86424100006,
   0x2cc00600500500600600800800b0080060140141421526a08a0aaaaaaaaaaaaaaaaa8a97534100004,
   0x00900600500500500700800700b0090070150151435805907a0aaaaaaaaaaaaaaaaa7aa8644100004,
   0x45845659b0070070092cc45400b60a006004012012140150390aaaaaaaaaaaa7aaa83aa631a410003,
   0x00800900700600600600700821a60a0070050130131411516a07a0aaaaaaaaa8aaaa5aa742a410001,
   0x00b45a007007006006007009456aaa60a0160140220221501603a0aaaa7aaaa4aaa82aa941aa41000,
   0x00b00645a007006006006008458aaa60a006004012012140150390aaaa7aaaa4aaa72aa731a720006,
   0x45c00600500700700600600b00b008006014131131141381aaaaaaaaaaaaaaaaaaaa6a97524100006]
def part5_8_11 : List Nat := [0x1d400600500600600600800800b0090070151321321425907a0aaaaaaaaaaaaaaaaa7aa8634100004,
   0x18245e0070060080091d445c00b70a007005013130130140380aaaaaaaaaaaa7aaa73aa741a410003,
   0x00b00700700700600700700845eaaa60a016015023140140150390aaaa7aaaa4aaa72aaa51aa41000,
   0x03201a0c600746019219018e00b2090050030030300401705a0aaaaaaaaaaaa8aaa73a95306310006,
   0x03000800700700700700700901a70a50a0150130130400501805a0aaaa9aaaa5aaa72aa840a841001,
   0x00b46229c29a2981aa1a047e032aaa2090050030030300401705a0aaaa9aaaa5aaa62aa630a620003,
   0x46400600500500500600600b00b0070050050230333714a1aaaaaaaaaaaaaaaaaaaa8a86534100005,
   0x16d00900700700600600846400b60a0060040040220323704a0aaaaaaaaaaaa8aaaa5aa642a410001,
   0x46600600600500700700600b00b008006006024251261381aaaaaaaaaaaaaaaaaaaa7a97634100004,
   0x00b138007006005006007009007aaa2082062060220400501807a0aaaaaaaaa5aaa72aa940a632003,
   0x00b0464724704504d44ce46806caaa50a0050030100100201506a0aaaaaaaa95aaa42aa610a720006,
   0x00700800700500700600600747460a1091071141111411513904a0aaaa8aaaa5aaaa4aaa62a521100,
   0x47a1d800900700800947847600b50a008006013140140150280aaaaaaaaaaaa6aaa83aa8419410002,
   0x08413800700600600700747c00850a3093070230400400501807a0aaaaaaaaa5aaa72aaa409642001,
   0x00b00b5c2005005006006007472aaaaaa50a025023030030040170aaaa5aaa82aaa51aaa30aa72005,
   0x00b00b004005005005006006046aaaaaa51a015013020020030160aaaa5aaa72aaa41aa920aa5100a,
   0x00b48610848448208c02e47e1a4aaa2080040020020300401708a0aaaaaaaaa5aaa62aa520a620003,
   0x48800800700600600619019c00b2080050030030310414905a0aaaaaaaaaaaa9aaa95a95316310005,
   0x0a800700600600500700848a00b2090060040040323703804a0aaaaaaaaaaaa8aaaa5aa6426310004,
   0x17000600500500600600600b00b007005005023251261381aaaaaaaaaaaaaaaaaaaa7a86534100006,
   0x01600700600600500500648c00b2080050030030131526a07a0aaaaaaaaaaaaaaaaa8a95336310003,
   0x43c00a00700600600649048e00b3091061041040310411802a0aaaaaaaaaaaa6aaa93aa7417421002,
   0x19412e00700700700649232400b30a1071050210210311702a0aaaaaaaaaaaa6aaa83aa8317421002,
   0x47e1f047c00800700700719c00b2090050030030310411718a0aaaaaaaaaaaaaaaa95a95316310002,
   0x49e1f031e00800700700719c00b2080050030030310411819a0aaaaaaaaaaaaaaaa95a95316310002,
   0x08c00800600600500800948000b20a0070050050333703804a0aaaaaaaaaaaa8aaaa5aa7536310001,
   0x49816e00800600600730630449640a2092070220220500601908a0aaaaaaaaa5aaa82aa9408532001,
   0x2361080070070070070081f01a260a40a0140120120400501808a0aaaaaaaaa5aaa72aa730a741001,
   0x49a00700800700600719c00400b2070040020020300401809a0aaaaaaaaaaaa8aaa73a8420631000a,
   0x02e00800700600600648049c00b2090060040040320424905a0aaaaaaaaaaaa9aaaa6aa6426310001,
   0x4a048610848448208c02e49e49a90a2070040020020300401809a0aaaaaaaaa5aaa62aa520a620003,
   0x00749400800800700600602e48890a2080050030030310414905a0aaaa9aaaa6aaa84aa631a620002]
def part5_8_12 : List Nat := [0x2681f00090070070070073da00b40a0050030030210311617a0aaaaaaaaaaaaaaaa85a95318410002,
   0x4a40090070070060060084a200b40a0060040040220323804a0aaaaaaaaaaaa8aaaa5aa6428410001,
   0x4a800a0070070060080084a626c40a0070050050232602703a09a0aaaaaaaaa7aaaa4aa7528410001,
   0x15516e00700700500700700a00860a2072052050320500601807a0aaaaaaaaa5aaa82aa950a632001,
   0x4ac16e0080060060070083204aa60a2092070220220400501807a0aaaaaaaaa5aaa72aa940a632001,
   0x4b04b40070070070080081f032880a4090140120120300401707a0aaaaaaaaa5aaa62aa730a841001,
   0x00b4b04b44ae4b24a84a4268264aaa4090040020020200301607a0aaaaaaaaa5aaa52aa520a720005,
   0x00b00700700700600500600731aaaa40a006004004022260270390aaaa7aaaa4aaa93aa742a720004,
   0x00b00600600600800500600716eaaa90a217215012032050060180aaaa5aaaa2aaa71aaa50aa63002,
   0x00b006008007007004006006155aaa60a207205205032050060180aaaa5aaaa2aaa71aaa50a942006,
   0x4ac16e00800600600700832000760a2082060220220400501809a0aaaaaaaaa5aaa72aa940a632001,
   0x00b0070cc0070050050060074acaaa60a208206022022040050180aaaa5aaa92aaa61aaa40a942006,
   0x00b0050070050060060050064b0aaa80a409014012012030040170aaaa5aaa82aaa51aa830aa51008,
   0x00b0070cc0050060060060074b4aaa80a409024022022040050180aaaa5aaa92aaa61aaa40aa62004,
   0x25e00500400500500400300b00b0060030030210311516a1aaaaaaaaaaaaaaaaaaa96a7431410000d,
   0x01f00700600600700600600800b20a1070130130310411616a0aaaaaaaaaaaaaaaa95aa7416321002,
   0x00b4bc00800700700800901f4b8aaa20a2070120120300401606a0aaaaaaaaa5aaa62aa730a631003,
   0x21a00500500400400600600400b0070040040220323704909a0aaaaaaaaaaaaaaaaa6a8542410000a,
   0x37200600500500500600600b00b008005005023033371491aaaaaaaaaaaaaaaaaaaa8a96534100005,
   0x4b800600500500700700800600b20a2070120120300401606a0aaaaaaaaaaaa8aaa73aa6306321007,
   0x4be00600500500600600700500b2092060120120300401607a0aaaaaaaaaaaa8aaa73aa6306321008,
   0x1031f000900700700700710c00b50a0060030030210311516a0aaaaaaaaaaaaaaaa85aa5319410002,
   0x26200a00700700600800831421e50a0080050050232602703908a0aaaaaaaaa7aaaa4aa7529410001,
   0x1554c200700700500700700a4c070a2092062060320500601806a0aaaaaaaaa5aaa82aaa50a632001,
   0x4c84c60080060060070085064c470a20a2070220220400501706a0aaaaaaaaa5aaa72aa940a632001,
   0x08a00800700600700600810c00b60a006003003021031370490aaaaaaaaaaaa8aaa85aa531a410004,
   0x4684ca00800a00900800744800b50a0060040110110211516a0aaaaaaaaaaaaaaaa75aa6219410002,
   0x4ce41e00800700700600946a4cc50a0070050120120222703a08a0aaaaaaaaa7aaa94aa7329410001,
   0x4d411c00a0070070094d23504d050a0080060130131501602907a0aaaaaaaaa6aaa93aa8419410001,
   0x4505760090060080094da4d84d650a0090070141401401502807a0aaaaaaaaa6aaa83aa9519410001,
   0x01c1fc00800600700700813c4dc80a30a3080230300300401706a0aaaaaaaaa5aaa62aaa30a742001,
   0x00b4720070071c44e04de4ca452aaa50a0150130200200301606a0aaaaaaaaa5aaa52aa820a941001]
def part5_8_13 : List Nat := [0x4ea4344ec4e84e60084e44e200b50a0060040110110212703a0aaaaaaaaaaaa7aaa74aa6219410003,
   0x0060080070050060060060074ec90a40a4090240310310412803a0aaaa7aaaa4aaa83aaa41a852000,
   0x00b4f04324ee0070080060084eaaaa50a0060040110110212703a0aaaa7aaaa4aaa63aa721a720005,
   0x4fa5b45824f60080094f44f200b50a007005012012150160290aaaaaaaaaaaa6aaa93aa7319410002,
   0x53c00700600500800800800b00b009007014014141151281aaaaaaaaaaaaaaaaaaaa6aa8524100003,
   0x00b5025004fe0070070070094faaaa50a007005012012150160290aaaa6aaaa3aaa82aa831a720005,
   0x00b13250000800600600600847aaaa50a008006013140140150280aaaa6aaaa3aaa72aa941a720005,
   0x00b0070060060060060060074baaaa50a0170150220222702803a0aaaa7aaaa4aaa93aaa42a941000,
   0x00b50400800700700800901f4beaaa2092060120120300401607a0aaaaaaaaa5aaa62aa730a631003,
   0x00b00b006006006006006007504aaaaaa219116022022040050170aaaa5aaa92aaa61aaa40aa62004,
   0x4c816e00800600600700850600870a2092060220220400501708a0aaaaaaaaa5aaa72aa940a632001,
   0x00b0050080070050050050064c8aaa70a209206022022040050170aaaa5aaa92aaa61aaa40a942007,
   0x00b007006006006006007008009aaa50a0150120120221502705a0aaaa9aaaa6aaa83aa731a941001,
   0x50c00700600600550a50841800b0090060120120222603806a0aaaaaaaaaaaaaaaaa5aa6324100007,
   0x51000600600600500937850e00b0080050120120222603807a0aaaaaaaaaaaaaaaaa5a96324100008,
   0x53800700600600500700600b00b009006013013023261381aaaaaaaaaaaaaaaaaaaa7aa7434100004,
   0x00741200800700700600953850c90a0090060120120222603806a0aaaaaaaaa7aaa94aa732a410001,
   0x30e5145160073083d83d63d400b30a0060030030300401604a0aaaaaaaaaaaa8aaa73aa5307410005,
   0x51800800700600600700700851660a30a3080230230500601804a0aaaa8aaaa5aaa82aaa50a742001,
   0x51a00700700700700700700951490a60a0160130130400501704a0aaaa8aaaa5aaa72aa840aa41001,
   0x3e800800700600600600700800870a40a4090240400400501704a0aaaa8aaaa5aaa72aaa40a852001,
   0x00d00700600800800700700600b60a308013010010020140480aaaaaaaaaaaa8aaa53aa510a741005,
   0x00b00600600500700800700700daaa60a307013010010020140480aaaa8aaa95aaa42aa610aa51007,
   0x00b006007005006007007007044aaa60a308023020020030150490aaaa8aaaa5aaa52aa820aa52004,
   0x00b00b0040050040060060062a2aaaaaa41a216022020020030160aaaa5aaa72aaa41aa920aa72008,
   0x3f200500500500500600700400b1081050110110211502708a0aaaaaaaaaaaa9aaa84aa521521100a,
   0x52200600600600500600600600b1081060120120221512719a0aaaaaaaaaaaaaaaaa6aa6325211004,
   0x51e00600500500500500700700520a20a1161311311412703909a0aaaaaaaaa7aaaa4aaa526322102,
   0x00751c0075200070060085223f290a1081050110110211502708a0aaaaaaaaa6aaa73aa621a521003,
   0x00800600500500500500600700b1091070130130231526a07a0aaaaaaaaaaaaaaaaa8aa7435211003,
   0x52451c00752000700600852200b80a107105011011021150280aaaaaaaaaaaa6aaa73aa621a521003,
   0x00b00600600600600600500751caaa80a117115021021031160280aaaa6aaaa3aaa72aa931aa52002]
def part5_8_14 : List Nat := [0x00b003006005005005004005007aaa90a108105011011021150270aaaa6aaaa3aaa62aa721a83100a,
   0x5325301fa52e52c52a52852600b60a006003010010020140590aaaaaaaaaaaa8aaa53aa510a410006,
   0x35a00600600600500537800700b0080050120120221425909a0aaaaaaaaaaaaaaaaa7a96324100007,
   0x3ce00700500500500a37a37800b0090060130130232603807a0aaaaaaaaaaaaaaaaa5aa7424100006,
   0x00b3d03540063cc3c85405343c0aaa00a0070141301301402606a0aaaaaaaaa6aaa73aa941a410001,
   0x52600600700600600500700500b0070040110110211415909a0aaaaaaaaaaaaaaaa86a8521410000b,
   0x3444ca00800a00900800735a52670a0070040110110211415909a0aaaaaaaaa9aaa75aa621a410002,
   0x41c00700600600500700600b00b008006013013023261391aaaaaaaaaaaaaaaaaaaa7a97434100004,
   0x35253a00800700700600953851080a0080050120120222603807a0aaaaaaaaa7aaa94aa732a410001,
   0x46c00700500500600600900a00b00a0080150151421526a07a0aaaaaaaaaaaaaaaaa8aa9634100002,
   0x53653e00a00700700a46c3b03ae90a0090060130131401502706a0aaaaaaaaa6aaa83aa841a410001,
   0x53400700500800800800838a00b00a0080151311311412618a0aaaaaaaaaaaaaaaaa6aa9524100003,
   0x54000700500600600600a3b600b00a0090161321321425906a0aaaaaaaaaaaaaaaaa7aaa634100002,
   0x54400600500754200700700600b30a3080130200200301505a0aaaaaaaaaaaa8aaa63aa7207431006,
   0x1e254c00840c40654a54854600b30a0060030200200301506a0aaaaaaaaaaaa8aaa63aa5207410007,
   0x54e00600600500500700700700730a30a0160230232602703907a0aaaaaaaaa7aaaa4aaa527431001,
   0x00b2a800700600754e0081e4544aaa30a3080130200200301505a0aaaa9aaaa5aaa52aa820a741004,
   0x5504ca00800a00900800752852660a0070040110110211415a09a0aaaaaaaaa9aaa75aa621a410002,
   0x55453a00800700700600941c55260a0080050120120222703907a0aaaaaaaaa7aaa94aa732a410001,
   0x55853e00a0070070094d255634e60a0090060130131501602806a0aaaaaaaaa6aaa93aa841a410001,
   0x55c3d000900600800900a55a36660a00a0070141401401502706a0aaaaaaaaa6aaa83aa951a410001,
   0x00b47200700700a55e00a4ca530aaa60a0160130200200301505a0aaaa9aaaa5aaa52aa820aa41001,
   0x00b56247256055c558554550532aaa60a006003010010020140590aaaa9aaa95aaa42aa610a720007,
   0x56a00700600600600600600b00b007005012012022261381aaaaaaaaaaaaaaaaaaaa7a86324100006,
   0x47400600500500600600800800b10a1081151151411513904a0aaaaaaaaaaaa8aaaa5aaa625211103,
   0x56400600500600600600856800b10a1091161311311413804a0aaaaaaaaaaaa8aaaa5aaa525211103,
   0x4304344ec4e84e60084e456a00b60a006004011011021260380aaaaaaaaaaaa7aaa74aa621a410003,
   0x56c00600500600600600700800b10a1081151311311413804a0aaaaaaaaaaaa8aaaa5aaa525211104,
   0x00b00800600500600600600756caaa10a1081151311311413804a0aaaa8aaaa5aaa94aaa52a521101,
   0x00b007006005005005005006008aaa40a409014021021031270390aaaa7aaaa4aaa73aa931a841004,
   0x18257635400646e57457257056e90a0090070141301301402707a0aaaaaaaaa6aaa73aa941a410001,
   0x57a00600500500700857800400b0080050120121401502709a0aaaaaaaaaaaa9aaa94a9631410000b]
def part5_8_15 : List Nat := [0x57e0070060060070070073aa00b0090060130131411512719a0aaaaaaaaaaaaaaaaa6aa7424100004,
   0x58000700600600700700700b00b008006013013141151281aaaaaaaaaaaaaaaaaaaa6a97424100004,
   0x00a00600500500500800800900b00a0080150151435805906a0aaaaaaaaaaaaaaaaa7aa9644100003,
   0x4223965824f600800a4f857e57a80a0080050120121401502709a0aaaaaaaaa6aaa83aa731a410002,
   0x00b006006005005005006006009aaa50a50a015022022150160280aaaa6aaaa3aaa82aaa41a941005,
   0x00b009007006005005006007582aaa50a50a025032032160170290aaaa6aaaa3aaa92aaa51a962000,
   0x00b24a007007006006007009396aaa80a018015022022150160280aaaa6aaaa3aaa82aaa41aa41000,
   0x1da00600400800800800900500b0090060131301301402608a0aaaaaaaaaaaa9aaa84aa741410000a,
   0x1dc00700500800800700700900b00a0070141311311412618a0aaaaaaaaaaaaaaaaa6aa8524100004,
   0x00b007007006005006006007009aaa60a60a026033150150160280aaaa6aaaa3aaa82aaa61aa62000,
   0x00b0060070070060070070081deaaa90a019016023140140150270aaaa6aaaa3aaa72aaa51aa41000,
   0x00b0040060060050050050061e0aaa90a009006013130130140260aaaa6aaa93aaa62aa941a720009,
   0x58400a0090070070070073d400b30a0060030030310411617a0aaaaaaaaaaaaaaaa95aa5317410002,
   0x3e200a00700700500700731c00850a2092062060320600701907a0aaaaaaaaa5aaa92aaa509632001,
   0x58816e00800600600700831e58650a20a2070220220500601807a0aaaaaaaaa5aaa82aa9409632001,
   0x00b58e42e58c58a08c02e584270aaa3090050020020300401607a0aaaaaaaaa5aaa62aa520a720004,
   0x00b5660cc008005005006007322aaa50a209206022022050060180aaaa5aaaa2aaa71aaa40a942005,
   0x00b00800900600600600600742eaaa80a50a025022022050060180aaaa5aaaa2aaa71aaa40aa72003,
   0x4e400600500500500500600700b0080060130130232628a09a0aaaaaaaaaaaaaaaaa9a97434100005,
   0x5903965824f60080094f458000b60a008005012012150160280aaaaaaaaaaaa6aaa93aa731a410002,
   0x00b592500165007007006008590aaa60a008005012012150160280aaaa6aaaa3aaa82aa831a720006,
   0x5941d800900700800900a55a1d060a0090060131401401502709a0aaaaaaaaa6aaa83aa841a410002,
   0x00b006596007006006006007594aaa60a009006013140140150270aaaa6aaaa3aaa72aa941a720006,
   0x04013800800600700700813c1fa90a30a3070230300300401607a0aaaaaaaaa5aaa62aaa30a742001,
   0x00b00b006005005005006006472aaaaaa60a026023030030040160aaaa5aaa82aaa51aaa30aa72006,
   0x00b00b003004004005005005562aaaaaa61a016013020020030150aaaa5aaa72aaa41aa920aa5100c,
   0x00700500500500400500500500b1081060120120221516a07a0aaaaaaaaaaaaaaaaa6aa6325211008,
   0x00b004006005005005004006524aaa80a107105011011021150280aaaa6aaaa3aaa62aa721a831009,
   0x1e400900800700700700754800b30a0070040210210311516a0aaaaaaaaaaaaaaaa85aa6317410002,
   0x0ce0090070060060060091bc59830a0080050220220323804a09a0aaaaaaaaa8aaaa5aa7427410001,
   0x1ba00a0070060060080091e840830a0090060230232602703908a0aaaaaaaaa7aaaa4aa8527410001,
   0x23e00900700500700800809640e30a00a0070242502502603808a0aaaaaaaaa7aaaa4aa9627410001]
def part5_8_16 : List Nat := [0x0401ec00700700700800800954c90a60a0160130300300401606a0aaaaaaaaa5aaa62aa830aa41001,
   0x1e60090080080080070071ae00b20a0060040210210311617a0aaaaaaaaaaaaaaaa85aa6316310002,
   0x59a00900700600600614a1bc00b20a0070050220220323804a0aaaaaaaaaaaa8aaaa5aa7426310001,
   0x59c4e00070060060090b81c21c020a0080060230232602703a09a0aaaaaaaaa7aaaa4aa8526310001,
   0x0ba4720070070070080081f009370a50a0150130300300401707a0aaaaaaaaa5aaa62aa830a841001,
   0x00b5a059e0bc08659c59a1e61b6aaa2090050030200200301607a0aaaaaaaaa5aaa52aa620a620003,
   0x00b5a20070070050060060071f6aaa30a009006023250250260380aaaa7aaaa4aaa93aa952a720003,
   0x00801e00700600600600850500770a1061041040210311602909a0aaaaaaaaa6aaa83aa731a521003,
   0x00b004006006005005004006008aaa70a106104104021031160290aaaa6aaaa3aaa72aa831a831008,
   0x2e800700600600500500600700b30a0050030030131425906a0aaaaaaaaaaaaaaaaa7a95337410003,
   0x5a412e00700700700600832400840a1081060210210311602909a0aaaaaaaaa6aaa83aa8318521002,
   0x5a60080060070070060075ae00660a3080130110110211502809a0aaaaaaaaa6aaa73aa621a741002,
   0x00b5a65ac5aa5a80072e822607eaaa3080030010010111402709a0aaaaaaaaa6aaa63aa411a720005,
   0x00b132058007007005005007278aaa40a1061041040310411702a0aaaa6aaaa3aaa82aa841a831004,
   0x00b19a198008006006005008326aaa40a107105021021031160290aaaa6aaaa3aaa72aa931a831004,
   0x00b0060070050060060050065a6aaa60a308013011011021150280aaaa6aaaa3aaa62aa721aa51006,
   0x00b0070080050060060050075acaaa60a308023021021031160290aaaa6aaaa3aaa72aa931aa52003,
   0x44600500500500500400300b00b0060040110110211516a1aaaaaaaaaaaaaaaaaaa86a7521410000d,
   0x44800600600600500500700b00b0070050120120221526a0aaaaaaaaaaaaaaaaaaaa8a86324100008,
   0x3480060050050050085b000600b0070050120120222603908a0aaaaaaaaaaaaaaaaa5a86324100009,
   0x00900600500500500600700700b0090070140140242628a09a0aaaaaaaaaaaaaaaaa9aa8544100003,
   0x4fc0070050050083ac37a5b200b0080060130131401502807a0aaaaaaaaaaaa9aaa94a97414100008,
   0x57c11c00a00700700a46c53c4fc80a0080060130131401502807a0aaaaaaaaa6aaa83aa841a410001,
   0x56e0070053ba3b83b63b43be00b0090070141301301402707a0aaaaaaaaaaaa9aaa84aa8414100008,
   0x4f800700500500600600943600b0090070140141421526a07a0aaaaaaaaaaaaaaaaa8aa8534100003,
   0x5b65b45824f600800a4f858000b70a007005012012140150280aaaaaaaaaaaa6aaa83aa731a410002,
   0x00b5000070070060060070095b4aaa70a017015022022150160290aaaa6aaaa3aaa82aaa41aa41000,
   0x00b0055000070060060060075b6aaa70a007005012012140150280aaaa6aaaa3aaa72aa831a720007,
   0x1480080071c61be1b01ae00500b2080050030200200301708a0aaaaaaaaaaaa8aaa63a95206310009,
   0x1240090080080080070071ae00b2090060040210210311718a0aaaaaaaaaaaaaaaa85aa6316310002,
   0x5ba00800600500700800909600b20a008006023250250260390aaaaaaaaaaaa7aaaa4aa8526310003,
   0x00b5be5bc0070050060070085baaaa20a008006023250250260390aaaa7aaaa4aaa93aa952a620002]
def part5_8_17 : List Nat := [0x00b5c00cc007005005006007084aaa50a309307023040040050180aaaa5aaa92aaa61aaa40a952005,
   0x00b5c20cc00600600600600759eaaa70a50a025023040040050180aaaa5aaa92aaa61aaa40aa72002,
   0x00b00b0060070070071520d25a0aaaaaa219015013030030040170aaaa5aaa82aaa51aa930aa51004,
   0x00b007007005006006005007078aaa40a2070130110110212703a0aaaa7aaaa4aaa63aa721a841004,
   0x00b5c400900600600600600707caaa40a208014012012150160290aaaa6aaaa3aaa82aa831a841004,
   0x00b13200800600600600600702aaaa40a209015013140140150280aaaa6aaaa3aaa72aa941a841004,
   0x5c614c59e0bc03c03a0b603842680a2090050030300300401708a0aaaaaaaaa5aaa62aa630a620003,
   0x00b00523a0080d40050060075c6aaa80a209005003030030040170aaaa5aaa82aaa51aa730a93000a,
   0x5ca4861084844820bd0825c829680a2080040020020400501809a0aaaaaaaaa5aaa72aa520a620003,
   0x00b0050b20b00ae0ac0060075caaaa80a208004002002040050180aaaa5aaa92aaa61aa620a93000a,
   0x0dc00800800700600600800800b40a0040020020210313706a0aaaaaaaaaaaaaaaa85a84218410006,
   0x00b0070070080070060061030dcaaa40a0040020020210313706a0aaaaaaaaa7aaa74aa521a720004,
   0x5d000600600600600600500b00b108106012012031041381aaaaaaaaaaaaaaaaaaa95aa6315211006,
   0x5ce00600500500500500900800b1091070130130320424907a0aaaaaaaaaaaaaaaaa6aa7425211003,
   0x5cc00600500500500700700600b20a20a1161311311501604a0aaaaaaaaaaaa8aaa93aaa516322103,
   0x5d65d40075d20081f95ce5d000b80a107105011011030040380aaaaaaaaaaaa7aaa62aa620a521004,
   0x5d000600500500600500700600b1071050120120310414907a0aaaaaaaaaaaaaaaa95a96315211007,
   0x0080090070070070060064b55d070a1071050120120310414907a0aaaaaaaaa8aaa84aa731a521001,
   0x50c00500500500500600700600b1091070130130323703806a0aaaaaaaaaaaaaaaaa5aa7425211006,
   0x00b0070060060060060070095d4aaa80a117115021021040050390aaaa7aaa94aaa61aa930aa52002,
   0x00b0040070060060060060075d6aaa80a107105011011030040380aaaa7aaa84aaa51aa720a831009,
   0x5d62310070080070094b55d000b70a106104011011030040490aaaaaaaaaaaa7aaa62aa620a521005,
   0x4b500600500500500500800600b1081060130130320424908a0aaaaaaaaaaaaaaaaa6aa7425211004,
   0x00800500400400400600600500b1081060130130323703807a0aaaaaaaaaaaaaaaaa5aa7425211007,
   0x00b0050070060060060070085d6aaa70a106104011011030040490aaaa8aaa84aaa51aa720a831008,
   0x00b00b005004004004004005007aaaaaa70a126124031031050060aaaa4aaa71aaa60aaa40aa83009,
   0x00b0080070070070050070de114aaa3090050030030222602705a0aaaa9aaaa6aaa93aa632a720003,
   0x18300700600600500600700500b4091051031030310500606a0aaaaaaaaaaaa7aaa82aa6408521006,
   0x00b0ea00800800800600745f183aaa4091051031030310500606a0aaaaaaaaa4aaa71aa740a831004,
   0x5d823100700600600700800700b40a1061040210210400505a0aaaaaaaaaaaa7aaa72aa7308521005,
   0x5da00900700600600600700800b40a1071050220220410515a0aaaaaaaaaaaa9aaa94aa8418521000,
   0x00b4b70e80080070070085da5d8aaa40a1061040210210400505a0aaaa9aaa94aaa61aa830a831004]
def part5_8_18 : List Nat := [0x00b00b0070050050050050060e8aaaaaa70a126124041041060070aaaa4aaa81aaa70aaa50aa83005,
   0x00b00b0050060060050050064b7aaaaaa41a116114031031050060aaaa4aaa71aaa60aaa40aa62008,
   0x0aa00700600700700700700700b60a3070130110110300404a0aaaaaaaaaaaa7aaa62aa620a741004,
   0x00b00b005005006006006007007aaaaaa3170230210210400504a0aaaa8aaa94aaa61aa930aa72003,
   0x00b5de006007008008007009486aaa90a217014012012040050190aaaa5aaa92aaa61aa830aa51004,
   0x00b0045de0b00a40880060074a0aaa90a207004002002030040180aaaa5aaa82aaa51aa620a93000b,
   0x00b00b0060070070071520d214caaaaaa218015013030030040180aaaa5aaa82aaa51aa930aa51004,
   0x00b00600500500600600500606faaa70a2160130110110212803a0aaaa7aaaa4aaa63aa721aa51004]
def table5_8 : Layer := [part5_8_0, part5_8_1, part5_8_2, part5_8_3, part5_8_4, part5_8_5, part5_8_6, part5_8_7, part5_8_8, part5_8_9, part5_8_10, part5_8_11, part5_8_12, part5_8_13, part5_8_14, part5_8_15, part5_8_16, part5_8_17, part5_8_18]
def part5_9_0 : List Nat := [0x00b006007008009008006008007006aaa4081040020010010111405909a0aaaaaaaaa9aaa65aa511a83000a,
   0x00b00500700701201000600700e00caaa70a2070040020020121602a07a0aaaaaaaaa6aaa83aa621a93000a,
   0x00b00601e01c01a018007008040014aaa70a2080050030030400501906a0aaaaaaaaa5aaa72aa730a93000a,
   0x02000900700700700500700800600b70a2080050030030131602a07a0aaaaaaaaaaaa9aaaa4aa631a620009,
   0x00b00400500601501402000600500baaa709205002000000010140580aaaaaaaaaaaa8aa943aa400a930010,
   0x00700800700700700600600600700b70a2080050030030131526a07a0aaaaaaaaaaaaaaaaa8aa633a620005,
   0x00700800700700600600600600700b70a2090060040040141526a07a0aaaaaaaaaaaaaaaaa8aa743a620004,
   0x02200700700700700700700800700b70a50a0150130130400501805a0aaaaaaaaaaaa8aaa83aa840a841006,
   0x00b005008009006006006007009021aaa80a3090060120300300401705a0aaaa9aaaa5aaa62aaa30aa51009,
   0x00b00800700700700900800800a009aaa60a1160140130110301702a07a0aaaaaaaaa6aaa83aa941aa51004,
   0x00c15400802a00800600702400600b70a2070040020020121502907a0aaaaaaaaaaaa9aaa94aa521a62000a,
   0x00e02800800800700600600600b00b70a208005003003013161291aaaaaaaaaaaaaaaaaaaa6aa632a620005,
   0x00615600800800700600600802600890a40a2082062060420521a02a07a0aaaaaaaaa6aaaa3aaa61a842003,
   0x02e15a00900800600600600802c02a90a40a2092070320320421902a07a0aaaaaaaaa6aaaa3aaa51a842003,
   0x0140a004e1de00800703403203000b70a2080050030030400501906a0aaaaaaaaaaaa8aaa83aa630a620009,
   0x00b03c00800600600600700703a00baaa40a209015013140140150280aaaaaaaaaaaa6aaa83aa941a841006,
   0x0401170360c003e00700700800b00b70a208005003003041051191aaaaaaaaaaaaaaaaaaaa5aa631a620004,
   0x00804400900800700700604204200b90a2090060040040320424905a0aaaaaaaaaaaa9aaaa6aa742a620003,
   0x00b006008009006006006007009022aaa70a30a0050130130400501805a0aaaa9aaaa5aaa72aa940aa51008,
   0x00b05004e1de0381ce16004804600baaa2090050030030300401705a0aaaaaaaaaaaa8aaa73aa630a620008,
   0x01512217800805a05805605405200b70a2090060040300300401806a0aaaaaaaaaaaa8aaa73aa730a620009,
   0x00700800700600600600600700400b70a2080050030300300401809a0aaaaaaaaaaaa8aaa73aa630a62000c,
   0x06211600a00900800800700700800b70a2090060040310310411718a0aaaaaaaaaaaaaaaa95aa741a620004,
   0x0083be0080070060060080080b000670a20a0080060330333803904a09a0aaaaaaaaa8aaaa5aa963a620003,
   0x00700800800700500700800800800770a20a0090070343703703804a08a0aaaaaaaaa8aaaa5aaa73a620003,
   0x00b007007006005006006006008008aaa60a40a4090240400400501805a0aaaa9aaaa5aaa72aaa40aa62007,
   0x00b004007008006006006006008007aaa90a30a0060130300300401606a0aaaaaaaaa5aaa62aa930aa5100a,
   0x00b00601e009007007008009062015aaa70a2090060040300300401806a0aaaaaaaaa5aaa62aa830a93000a,
   0x00600700700500700800700700700b90a40a207022020020030150490aaaaaaaaaaaa8aaa63aa820a842008,
   0x00b00400600800600600700700800daaa90a4090050120200200301606a0aaaaaaaaa5aaa52aa920aa5100b,
   0x06c02800907c07400700600600b00b70a2070040020020121612a1aaaaaaaaaaaaaaaaaaa96aa522a620006,
   0x00600700700700600500600700700b80a3091061041041141612a03a0aaaaaaaaaaaa7aaaa4aa852a731104]
def part5_9_1 : List Nat := [0x00600700700600600500600700700b80a3081051031031131612a03a0aaaaaaaaaaaa7aaaa4aa742a731105,
   0x00b00506808800800800500500706eaaa80a3091061041040410511902a0aaaa6aaaa3aaa92aa951aa41009,
   0x00b005084082007005005005007070aaa80a30a1071050310310411802a0aaaa6aaaa3aaa82aaa41aa4100a,
   0x00b00500708c08a06e00700706c00baaa70a2060030010010111602a0aaaaaaaaaaaa6aaa63aa511a93000b,
   0x06e07807a06a00800700707607400b80a3091061041040410511902a0aaaaaaaaaaaa6aaaa3aa851a731004,
   0x00b00800900800500500600600706aaaa70a50a5091341340710811a02a0aaaa6aaaa3aaaa2aaa81aa74003,
   0x00b00700800600600800600600707aaaa90a70a1261240210510611902a0aaaa6aaaa3aaaa2aaa61aa83003,
   0x00b00b006007007007006006007078aaaaaa3191161141140510611a02a0aaaa6aaaa3aaaa2aaa61aa62005,
   0x07008007a07e00700700707b07c00b80a30a1071050310310411802a0aaaaaaaaaaaa6aaa93aa941a731004,
   0x00b00700800700500600600600707eaaa80a60a60a1350610610711a02a0aaaa6aaaa3aaaa2aaa71aa84003,
   0x00b00b006007007006006006008080aaaaaa31a1171150410410511902a0aaaa6aaaa3aaa92aaa51aa62005,
   0x00b07200900600700700600808600baaa50a3080230210210311702a0aaaaaaaaaaaa6aaa83aa931a952004,
   0x00b00b005005005005005005006072aaaaaa51a3180330310310411802a0aaaa6aaaa3aaa82aaa41aa83007,
   0x00b00506808800800500500500708aaaa80a30a1071050410410511a02a0aaaa6aaaa3aaa92aaa51aa41009,
   0x00b00b00500600400500500500508caaaaaa50a3080330310310411902a0aaaa6aaaa3aaa82aaa41aa63009,
   0x00b0070070050081d600800700500baaa4092060120100100201506a0aaaaaaaaaaaa8aaa53aa610a84100b,
   0x00b00d09200834233c23400800600baaa50a0050030100100201506a0aaaaaaaaaaaa8aaa53aa610a72000c,
   0x00b008007006007007006006007006aaa30a2060120110110211515a09a0aaaaaaaaa9aaa75aa721a741006,
   0x09400700500500500600700700500b40a2090150130131501602907a0aaaaaaaaaaaa9aaaa4aa8418531008,
   0x09600700600600600600600600b00b40a20a017015141141151281aaaaaaaaaaaaaaaaaaaa6aaa628531003,
   0x00b006007005006006007007008006aaa70a4081130210200200301707a0aaaaaaaaa5aaa52aa920aa62009,
   0x00800700600600600500500500b00b40a2080140120120222713a1aaaaaaaaaaaaaaaaaaaa7aa7328531006,
   0x00b00700700600700700600700800baaa40a2070130110110212703a0aaaaaaaaaaaa7aaa74aa721a841007,
   0x09800800600600600600600600b00b40a209015013013151161291aaaaaaaaaaaaaaaaaaaa6aa8428531004,
   0x00b09a00900600700700700809800baaa40a208014012012150160290aaaaaaaaaaaa6aaa93aa831a841006,
   0x00b00500600800700500500600400baaa3080030010010111402608a0aaaaaaaaaaaa9aaa74aa411a72000e,
   0x03a00900700700700700600600b00b40a107005004031041151281aaaaaaaaaaaaaaaaaaaa6aa8528521004,
   0x09e00a00800700700600600909c00b70a2090060040040420525a06a0aaaaaaaaaaaaaaaaa7aa742a620003,
   0x00b0a200900700600600700715c008aaa50a3093070230400400501807a0aaaaaaaaa5aaa72aaa40a952006,
   0x00b0ac0aa0080060080090a80a60a4aaa20a0090070242502502603909a0aaaaaaaaa7aaaa4aaa62a620003,
   0x00b0050080090080070040050060aeaaa90a40a2072052050420800901a0aaaa5aaaa2aaaa1aaa60aa5200b,
   0x00b00700700700700700600719e00baaa40a005003003021031370490aaaaaaaaaaaa8aaa85aa631a720008]
def part5_9_2 : List Nat := [0x0070e300800700700600800a0b000b90a1090060050050333703804a0aaaaaaaaaaaa8aaaa5aa853a520003,
   0x00b0ba0b80ce0cc0ca00809e04000baaa70a207004002002040050190aaaaaaaaaaaa5aaa72aa620a93000a,
   0x02000900700700700600600600700b70a2080050030030410515a06a0aaaaaaaaaaaaaaaaa5aa631a620008,
   0x00b005007007007007006006007020aaa70a1070040030030310515a06a0aaaaaaaaa7aaa84aa731a830008,
   0x0a400700600400700700800800500b20a0090070242502502603909a0aaaaaaaaaaaaaaaaa5aa962631000a,
   0x0a600900700500700700700700b00b20a009007024251251261381aaaaaaaaaaaaaaaaaaaa7aa9636310004,
   0x0a800800700500600600600800800b20a00a0090262522522628a09a0aaaaaaaaaaaaaaaaa9aaa846310003,
   0x0ae0660be0090090060080ab0bc00b90a40a2072052050420800901a0aaaaaaaaaaaa5aaaa2aaa60a842003,
   0x00b0660be0090090060080ab03e00baaa40a2072052050420700801a0aaaaaaaaaaaa5aaaa2aaa60a842003,
   0x00b00b0080060060070050070080beaaaaaa90a2272250220520800901a0aaaa5aaaa2aaaa1aaa70aa94004,
   0x0c20c60be00a0060060080ab0c000b90a40a2082060320320700801a0aaaaaaaaaaaa5aaaa2aaa50a842003,
   0x00b0c60be00a0060060080ab0c400baaa40a208206032032060070190aaaaaaaaaaaa5aaa92aaa50a842003,
   0x00b0050b60b60080040040050060c2aaa90a40a2082060320320700801a0aaaa5aaaa2aaa91aaa50aa5200b,
   0x00b00b006007007007005006007066aaaaaa41a2172152150520800901a0aaaa5aaaa2aaaa1aaa70aa73006,
   0x00610500700700600600700803200b90a2090060040040323703804a0aaaaaaaaaaaa8aaaa5aa742a620006,
   0x00b00700700600700700700800800baaa60a307013011011030040380aaaaaaaaaaaa7aaa62aa720aa51009,
   0x00b0060b40c800a0090040060070caaaa90a40a2072052050520900a01a0aaaa5aaaa2aaaa1aaa70aa52009,
   0x00b0060b60c800a0040040060070ccaaa90a40a2082060420420800901a0aaaa5aaaa2aaaa1aaa60aa52009,
   0x00b00b0070080040050050060060ceaaaaaa60a4090340320320600701a0aaaa5aaaa2aaa81aaa50aa73009,
   0x00b00b0040040050050050050060b8aaaaaa90a2270240220220600701a0aaaa5aaaa2aaa81aaa40aa8200b,
   0x00b00b0020040040050050040050baaaaaaa71a2170140120120500601a0aaaa5aaaa2aaa71aa930aa61010,
   0x0093bc0080070070070060090d000b70a20a0070050320320424a05a0aaaaaaaaaaaa9aaaa6aa852a620003,
   0x0bf00800700500500600600700b00b20a00a0080250252622729a0aaaaaaaaaaaaaaaaaaaa9aaa746310003,
   0x00b0070070060060070070080d2021aaa70a50a0150130300300401707a0aaaaaaaaa5aaa62aa930aa51008,
   0x00b0b100a0080060070070080e20d4aaa50a30a3080330500500601907a0aaaaaaaaa5aaa82aaa50a953003,
   0x00b00601e01c0d8007008009062007aaa70a2080050030300300401809a0aaaaaaaaa5aaa62aa730a93000a,
   0x00800900700700700700600700800b70a2090060040310310414a05a0aaaaaaaaaaaa9aaa95aa741a620007,
   0x00700800700700600600700700800b70a20a0070050320323803904a0aaaaaaaaaaaa8aaaa5aa852a620006,
   0x0da00800600600600500600500b00b20a0070050220220323814a1aaaaaaaaaaaaaaaaaaaa8aa7426310008,
   0x0dc00700700500500700700700600b50a30a3080230230500601905a0aaaaaaaaaaaa8aaa93aaa509642006,
   0x00b0d60e00080070070071340da00baaa2090060040210210313804a0aaaaaaaaaaaa8aaa85aa731a620006,
   0x00b00b00b00600600500600600700aaaaaaaaaa3293270530700700801a0aaaa5aaaa2aaa91aaa70aaa5005]
def part5_9_3 : List Nat := [0x00b00b0060070080050060060070b1aaaaaa51a2180140420400600701a0aaaa5aaaa2aaa81aaa60aa84006,
   0x00b0ea0e800700700700600918a0e4aaa30a0080050220220323804a09a0aaaaaaaaa8aaaa5aa842a720004,
   0x00b0060070060060060060070070e0aaa80a60a0260240410410513a04a0aaaa8aaaa5aaa94aaa51aa72002,
   0x00b00b0060060060060060060080d6aaaaaa2190160140310310413904a0aaaa8aaaa5aaa84aaa41aa51004,
   0x00b00b0080090080040050060060d8aaaaaa50a3093070430700700801a0aaaa5aaaa2aaa91aaa70aa63009,
   0x00b00b00600700400400500600601caaaaaa70a50a0350330600600701a0aaaa5aaaa2aaa81aaa60aa83009,
   0x00b00b00b00400500500500500601eaaaaaaaaa2280250230500500601a0aaaa5aaaa2aaa71aaa50aa8200b,
   0x00b006008006006006006007009007aaa80a4080140220300300401707a0aaaaaaaaa5aaa62aaa30aa62007,
   0x00b00800800900800700600700700baaa3080040020020110313706a0aaaaaaaaaaaaaaaa85aa521a720009,
   0x00b10500900800700600700910700baaa30a0060040040232602705a0aaaaaaaaaaaa9aaaa4aa742a720005,
   0x00700700600500500400500400b00b30a0060040040230333816a1aaaaaaaaaaaaaaaaaaaa8aa6437410009,
   0x00b00b0050060060060060060090ecaaaaaa41a1171150310310500603a0aaaa7aaaa4aaa71aaa40aa62008,
   0x00800700600600500500500b00b00b30a007005005024034382aaaaaaaaaaaaaaaaaaaaaaaaaa7547410006,
   0x00b0500f00070070070070ee03d00baaa40a1061041040310500603a0aaaaaaaaaaaa7aaa82aa840a831007,
   0x00b00b0070060060070060070080f0aaaaaa70a1261240210410600703a0aaaa7aaaa4aaa81aaa50aa83005,
   0x00b00b005006007007005006009050aaaaaa4191151131130410600703a0aaaa7aaaa4aaa81aaa50aa62007,
   0x00b0ec0f00080080082080f40f200baaa40a107105021021040050390aaaaaaaaaaaa7aaa72aa930a831007,
   0x00b0090080070060060070070080f8aaa40a1081060220220410515a08a0aaaaaaaaa9aaa94aaa41a831004,
   0x00b00b0070060060060060070080faaaaaaa70a1261241240610800903a0aaaa7aaaa4aaaa1aaa70aa83004,
   0x0fc02800907c07400700600600b00b80a207004002002012151281aaaaaaaaaaaaaaaaaaa96aa522a620006,
   0x00b00600600600700700600802800baaa80a216013011011021160290aaaaaaaaaaaa6aaa73aa721aa51006,
   0x00b00400600607006e0060070fc00baaa80a206003001001011150280aaaaaaaaaaaa6aaa63aa511a93000c,
   0x0fe00900700600600600600500b00b40a0060040120120222614a1aaaaaaaaaaaaaaaaaaaa7aa6328410008,
   0x00b10204300600700700700910000baaa60a409024022022050060190aaaaaaaaaaaa5aaa82aaa40aa62003,
   0x00b00b005006005005005006007102aaaaaa61a4190340320320600701a0aaaa5aaaa2aaa81aaa50aa93008,
   0x00b10600800700600700700810400baaa40a2082060320500500603a0aaaaaaaaaaaa7aaa82aaa50a842005,
   0x00b00b006006006005006006008106aaaaaa3192172160320500500703a0aaaa7aaaa4aaa71aaa50aa73006,
   0x00b00700600700700700800900900baaa60a115013012030030040390aaaaaaaaaaaa7aaa62aa830aa51007,
   0x00800800700700700700700800900b90a50a0150130210210312704a0aaaaaaaaaaaa8aaa84aa831a941004,
   0x00b006006006007007007007009009aaa80a2190150130131601702a06a0aaaaaaaaa6aaaa3aa941aa51005,
   0x00b1020b1006007007007009100108aaa60a40a0240220220500601908a0aaaaaaaaa5aaa82aaa40aa62003,
   0x00b005006005006007008008008006aaa80a4080140120200200302708a0aaaaaaaaa6aaa52aa820aa5100a]
def part5_9_4 : List Nat := [0x00700800600600600700600800b00b50a006004004012031151490aaaaaaaaaaaaaaaaaaaa7aa6429410008,
   0x10a00700600600600600600600b00b50a309014012012022161291aaaaaaaaaaaaaaaaaaaa6aa7329641004,
   0x00b00800800600700700600710a00baaa50a308013011011021160290aaaaaaaaaaaa6aaa73aa721a951007,
   0x00b00b004004004005005005006008aaaaaa51a3180230210210311702a0aaaa6aaaa3aaa72aaa31aa8200a,
   0x00700900800700700500600800700b80a2080040030030222502605a0aaaaaaaaaaaa9aaaa4aa632a620008,
   0x00b0060070081ee20611800600400baaa4080040020100100202608a0aaaaaaaaaaaa9aaa53aa510a72000e,
   0x02400800600600600500500500b00b40a0070050130130232729a0aaaaaaaaaaaaaaaaaaaa9aa7438410006,
   0x00b00800800800700700700600600baaa40a0050030110110212618a0aaaaaaaaaaaaaaaa75aa621a720008,
   0x00b1c400800800700700800a11010eaaa80a0180160230231501602907a0aaaaaaaaa6aaa93aaa51aa41001,
   0x1ea00900700600800600600800800b40a0090070150121421526a08a0aaaaaaaaaaaaaaaaa8aa9638410003,
   0x00b00700900700500700700811a008aaa60a2082060320400400502908a0aaaaaaaaa6aaa72aaa40a942006,
   0x00b004005005005005005005006008aaa90a50a0150130210210312804a0aaaa8aaaa5aaa73aa931aa51009,
   0x00b11603600a00919c0080080b900baaa2090060040210210311718a0aaaaaaaaaaaaaaaa85aa731a620004,
   0x00700a00700700800900900900800b70a0070050040211301403806a0aaaaaaaaaaaaaaaaa5aa752a410007,
   0x00b006008006006007007008009007aaa80a4090240220300300402808a0aaaaaaaaa6aaa62aaa30aa62006,
   0x00b00700700600600600700700800baaa60a4090240220400400503a0aaaaaaaaaaaa7aaa72aaa40aa62005,
   0x11c00a00700600600600600600b00b50a109106022022032161281aaaaaaaaaaaaaaaaaaaa6aa9429521004,
   0x00b00600700600600600600800a008aaa80a1171150310310411702908a0aaaaaaaaa6aaa93aaa41aa52003,
   0x00b12016500700700700600811c008aaa50a1081050210210311602808a0aaaaaaaaa6aaa83aa931a831007,
   0x00b00b00500600600700600600703caaaaaa41a016014013040050160290aaaa6aaaa3aaa82aaa51aa51008,
   0x00b00b004005005005005005005120aaaaaa51a118115031031041170290aaaa6aaaa3aaa82aaa41aa6200a,
   0x00900900700600700700600600b00b60a209207023031031041281aaaaaaaaaaaaaaaaaaa95aaa41a632004,
   0x00b00b00600600800700700700a008aaaaaa2182160120300400501707a0aaaaaaaaa5aaa72aaa40aa63004,
   0x00b00b005005005005006006007025aaaaaa90a227024041040040060290aaaa6aaaa3aaa61aaa40aa93008,
   0x00900a00800600800800700700700b80a30a2070230210210410616a0aaaaaaaaaaaaaaaa94aaa41a742002,
   0x00600900700700700700600800700b90a2080050030210210313806a0aaaaaaaaaaaaaaaa85aa631a620008,
   0x00700a00800700600600600900800b90a2090060040220220323806a0aaaaaaaaaaaaaaaaa5aa742a620005,
   0x0082132150070060060090b021700b90a1090060050220222602804a0aaaaaaaaaaaa8aaaa4aa842a520005,
   0x00803f0080070060080080bf17500b80a1090070060232502502704a0aaaaaaaaaaaa8aaaa4aa952a520005,
   0x00b00300600600600600700700600baaa90a207004002020020030380aaaaaaaaaaaa7aaa52aa620a93000e,
   0x00b06000800819618017a0b900500baaa2080050030200200301708a0aaaaaaaaaaaa8aaa63aa620a62000b,
   0x06400800700500500500600b00b00b20a009007024024034382aaaaaaaaaaaaaaaaaaaaaaaaaa9646310004]
def part5_9_5 : List Nat := [0x00b00b00700700803f0c53bc116060aaaaaa2180150130300300401808a0aaaaaaaaa5aaa62aa930aa51005,
   0x00b1300e800700600600812e12c00baaa20a007005022022260270390aaaaaaaaaaaa7aaaa4aa842a620005,
   0x00b0060070060060060060070070e8aaa90a70a0270250420422802903a0aaaa7aaaa4aaaa3aaa62aa72002,
   0x00b00b006007006006006007008130aaaaaa21a0170150320322702803a0aaaa7aaaa4aaaa3aaa52aa51004,
   0x00800900700700500700700800700b60a1080060050232502502605a0aaaaaaaaaaaa9aaaa4aa852a520007,
   0x00700600500500400400400400b00b3090050030030220323816a1aaaaaaaaaaaaaaaaaaaa8a9532741000c,
   0x00700600500600500500500400b00b2090060040020120312816a1aaaaaaaaaaaaaaaaaaaa7aa642631000c,
   0x00b00b006006007006006006008009aaaaaa2180150130310310413906a0aaaaaaaaa7aaa84aa941aa51004,
   0x00600900700700600600700800700b90a2090060040220222602705a0aaaaaaaaaaaa9aaaa4aa742a620007,
   0x00b0080080070060060070070090dcaaa50a30a3080230230500601905a0aaaa9aaaa5aaa82aaa50a952006,
   0x13200800600700700600500400b00b20a0070050210210311615a1aaaaaaaaaaaaaaaaaaa96aa731631000b,
   0x1340080060060060060050de00b00b20a0080060220220321627a0aaaaaaaaaaaaaaaaaaaa8aa8426310007,
   0x13a0090060050050051381360de00b20a0090070230230333804a08a0aaaaaaaaaaaaaaaaa6aa9536310006,
   0x14614400700500514214013e13c00b20a00a0080240242602703a07a0aaaaaaaaaaaaaaaaa5aaa626310006,
   0x15000900700500a14e14c14a14800b20a00a0090252502502603907a0aaaaaaaaaaaaaaaaa5aaa726310006,
   0x00b12217819a15014613a13413200baaa2090060040200200301605a0aaaaaaaaaaaa8aaa63aa720a620008,
   0x00b00700700700600600700700800baaa40a2070030220400400503a0aaaaaaaaaaaa7aaa72aaa40a842007,
   0x00b00600700700800600700700a008aaa90a2172150120320500601807a0aaaaaaaaa5aaa82aaa50aa63003,
   0x00700900600600500700800900600b60a0070050050230312603808a0aaaaaaaaaaaaaaaaa6aa753a410006,
   0x00b15400902a15800600802415200baaa2080040020020121502806a0aaaaaaaaaaaa9aaa94aa521a620009,
   0x00702800800800700600600600b00b90a208005003003013151281aaaaaaaaaaaaaaaaaaaa6aa632a620005,
   0x00b156008008007006006008026158aaa40a2082062060420521902a06a0aaaaaaaaa6aaaa3aaa61a842003,
   0x00b15a00900800600600600802c02aaaa40a2092070320320421802a06a0aaaaaaaaa6aaaa3aaa51a842003,
   0x00b006006006007007006008028154aaa90a2170140120120221602906a0aaaaaaaaa6aaa93aa831aa51005,
   0x00b003006006006006005006007006aaa90a2070040020020121502907a0aaaaaaaaa6aaa83aa621a93000c,
   0x00b0a004e1de0081ce16004803000baaa2080050030030300401806a0aaaaaaaaaaaa8aaa73aa630a620009,
   0x00b00b0070070080080080091170a0aaaaaa2180150130130400501906a0aaaaaaaaa5aaa72aa940aa51005,
   0x00b00500700600500600600719e007aaa60a0060050131301301402707a0aaaaaaaaa6aaa73aa841a72000a,
   0x00b007007007006005005007008008aaa40a2082062060320421802a06a0aaaaaaaaa6aaaa3aaa51a842005,
   0x15e00700600500500500700700500b40a2092070220220321702a06a0aaaaaaaaaaaa9aaaa4aa9418532007,
   0x11e00700600600600500600600b00b40a20a2080230230331712a1aaaaaaaaaaaaaaaaaaaa6aaa528532003,
   0x00b16200800700600600500711e15eaaa40a2092070220220321702a06a0aaaaaaaaa6aaaa3aaa41a842005]
def part5_9_6 : List Nat := [0x03000600500500500500500300b00b2090060040040310411816a1aaaaaaaaaaaaaaaaaaaa6aa641631000d,
   0x04600700600500600600500400b00b20a0060040040310411715a1aaaaaaaaaaaaaaaaaaaa6aa641631000b,
   0x04800800600600600600500600b00b20a0070050050320421728a0aaaaaaaaaaaaaaaaaaaa8aa7526310007,
   0x16000700600600500500904a00600b20a0080060060330434905a09a0aaaaaaaaaaaaaaaaa7aa8636310006,
   0x00b16816516600800800716411e00baaa30a1071050210210311702a0aaaaaaaaaaaa6aaa83aa931a731005,
   0x00b006007007005005005006007166aaa80a60a60a1350510510611a02a0aaaa6aaaa3aaaa2aaa61aa84004,
   0x00b00b006006006006006006007165aaaaaa80a1271250410410511802a0aaaa6aaaa3aaa92aaa51aa83004,
   0x00b00b006006006006006006008168aaaaaa31a1171150310310411702a0aaaa6aaaa3aaa82aaa41aa62006,
   0x16a00700600500500500600600b00b2090060040040320421715a0aaaaaaaaaaaaaaaaaaaa8aa642631000a,
   0x16c00600600500400400600600b00b20a0070050050330434905a0aaaaaaaaaaaaaaaaaaaa7aa7536310009,
   0x00b17000800700700700600904216eaaa20a0070050050320424905a09a0aaaaaaaaa9aaaa6aa852a620003,
   0x00800700600600600600600700400b60a40a0140120120400501808a0aaaaaaaaaaaa8aaa83aa730a741009,
   0x00b01610835635417616c16a00500baaa2080040020020300401708a0aaaaaaaaaaaa8aaa73aa520a62000b,
   0x16e00600600500500500600600500b20a0070050050320424905a09a0aaaaaaaaaaaaaaaaa7aa752631000a,
   0x17600600600500400700700700500b20a0080060060333703804a08a0aaaaaaaaaaaaaaaaa6aa8636310009,
   0x00b05c0080070070060080080b0176aaa20a0080060060333703804a08a0aaaaaaaaa8aaaa5aa963a620003,
   0x02100700700600800800800800800b80a60a0160140300300401705a0aaaaaaaaaaaa8aaa73aa930a941006,
   0x0b900700600500500500500600b00b20a0070050220220321627a0aaaaaaaaaaaaaaaaaaaa8aa7426310009,
   0x17a00700600500500500812400b00b20a0080060230230333804a0aaaaaaaaaaaaaaaaaaaa6aa8536310008,
   0x00b12612a00800700700706418a17caaa20a0080060220220323804a08a0aaaaaaaaa8aaaa5aa942a620003,
   0x00b1280e60080060060090bf192180aaa20a0090070230232602703a07a0aaaaaaaaa7aaaa4aaa52a620003,
   0x00b1860920d419618017a0b900600baaa2090050030200200301607a0aaaaaaaaaaaa8aaa63aa620a62000a,
   0x17c0080060050050051240b700600b20a0080060220220323804a08a0aaaaaaaaaaaaaaaaa6aa8426310009,
   0x00b17e0e60080060060080090c7188aaa30a0090060230232602703908a0aaaaaaaaa7aaaa4aa952a720004,
   0x18a00800700600600500700600b00b20a0080060230230333814a1aaaaaaaaaaaaaaaaaaaa8aa8536310005,
   0x18000900600500500919018e18c00b20a0090070230232602703a07a0aaaaaaaaaaaaaaaaa5aa9526310008,
   0x1820070060040040070080b700500b20a0080060230232602703a09a0aaaaaaaaaaaaaaaaa5aa852631000a,
   0x19200900700500500700700700b00b20a0090070240242612713a1aaaaaaaaaaaaaaaaaaaa7aa9636310004,
   0x00b007007007006009008008009009aaa50a0190170230302602703a07a0aaaaaaaaa7aaaa4aaa62a941001,
   0x19600800600500800918419400700b20a00a0080242502502603907a0aaaaaaaaaaaaaaaaa5aaa626310008,
   0x00b05e1980080060080090a80a6196aaa20a00a0080242502502603907a0aaaaaaaaa7aaaa4aaa62a620003,
   0x00b00b00700700705e1281261a4122aaaaaa2190160140300300401705a0aaaa9aaaa5aaa62aaa30aa51005]
def part5_9_7 : List Nat := [0x00b00900900800600700700700a19aaaa60a40a4090340500500601905a0aaaa9aaaa5aaa82aaa50aa63003,
   0x00b0a2009006006007007008036178aaa80a60a0260240400400501805a0aaaa9aaaa5aaa72aaa40aa72003,
   0x00700900600500700700700800400b60a0080060131301301402709a0aaaaaaaaaaaa9aaa84aa841a41000b,
   0x00600900700600600600800900900b80a00a0090161331334704805a0aaaaaaaaaaaa9aaaa6aaa74a410003,
   0x00700a00700600600600600900a00b70a0090070151321321425906a0aaaaaaaaaaaaaaaaa7aa963a410003,
   0x19e11200800600800800800800800b80a0090070141311311412719a0aaaaaaaaaaaaaaaaa6aa952a410004,
   0x00b007008007007008008009112009aaa80a0180160231401401502809a0aaaaaaaaa6aaa83aaa51aa41002,
   0x0051a000600500800800800900500b90a0090060131301301402608a0aaaaaaaaaaaa9aaa84aa841a41000a,
   0x00711200800600800800800800900b90a00a0070141311311412618a0aaaaaaaaaaaaaaaaa6aa952a410004,
   0x00b0060080070070080080091121a0aaa90a0190160231401401502708a0aaaaaaaaa6aaa83aaa51aa41002,
   0x00b004006006005006006006007005aaa90a0090060131301301402608a0aaaaaaaaa6aaa73aa941a72000b,
   0x00b0600920d419618017a1a200700baaa30a0060030200200301506a0aaaaaaaaaaaa8aaa63aa620a72000a,
   0x00b0d200a0090080080070071a200baaa30a0070040210210311516a0aaaaaaaaaaaaaaaa85aa731a720005,
   0x00b1a403600a00919c0080080b900baaa20a0060040210210311617a0aaaaaaaaaaaaaaaa85aa731a620004,
   0x0c700900700500500700700700b00b30a00a007024024261271391aaaaaaaaaaaaaaaaaaaa7aa9637410004,
   0x00b00800900800500700700700a0d4aaa60a30a3080330500500601806a0aaaaaaaaa5aaa82aaa50aa53004,
   0x00b00700800600600700700700a092aaa90a60a0260230400400501706a0aaaaaaaaa5aaa72aaa40aa72004,
   0x00b00b0060060070070080090d2060aaaaaa31a0160130300300401606a0aaaaaaaaa5aaa62aa930aa51007,
   0x0d200900700700900700700700800b60a40a0150130110310411616a0aaaaaaaaaaaaaaaa95aa841a741002,
   0x00b00b003003004004004005005007aaaaaa71a51a025023040040050180aaaa5aaa92aaa61aaa40aa8200e,
   0x12c00800600500500700700600b00b20a008006023023261271391aaaaaaaaaaaaaaaaaaaa7aa8536310006,
   0x00b1a60070070050070070070a600baaa30a009006023250250260380aaaaaaaaaaaa7aaaa4aa952a720006,
   0x00b00800900800500700700700a007aaa60a3083070330400400601808a0aaaaaaaaa5aaa82aaa50aa53004,
   0x0071a800700500700700700800700b90a30a3070230300300401605a0aaaaaaaaaaaa8aaa73aaa30a742006,
   0x00b00b0060060050060070070091a8aaaaaa31a3180330400400501705a0aaaa9aaaa5aaa72aaa40aa73004,
   0x00b004006005005005005006007007aaa90a30a3080230300300401605a0aaaa9aaaa5aaa62aaa30aa5200a,
   0x00800800700600600600600700700b70a30a3080230310310412804a0aaaaaaaaaaaa8aaa94aaa41a742004,
   0x00500600600700600500400500500b80a2070030010010111314607a0aaaaaaaaaaaaaaaa76aa411a62000d,
   0x00b00600700800700500600700600baaa40a004002002012140260590aaaaaaaaaaaa9aaa84aa521a72000b,
   0x00b00600800700600600600703a007aaa50a1071041040310411702908a0aaaaaaaaa6aaa93aa841a831007,
   0x1aa1b200700600700700600500b00b60a007004004021031151491aaaaaaaaaaaaaaaaaaa96aa631a410009,
   0x00800900700600600600600800700b60a0080050050220321526a09a0aaaaaaaaaaaaaaaaa8aa742a410006]
def part5_9_8 : List Nat := [0x1ac00a00700600600500800900800b60a0090060060230333804a07a0aaaaaaaaaaaaaaaaa6aa853a410005,
   0x1b029000800700500900900a1ae00b60a00a0070070242602703906a0aaaaaaaaaaaaaaaaa5aa962a410005,
   0x00b006007007007005007007107172aaa50a0080060060232602703906a0aaaaaaaaa7aaaa4aa952a720006,
   0x00b0080070070070090090091b200baaa60a016013013030040160490aaaaaaaaaaaa8aaa73aa830aa41005,
   0x00b0060080080071b01ac0081aa00baaa60a006003003020030150490aaaaaaaaaaaa8aaa63aa620a72000b,
   0x00700800600500600600500600400b50a0060040040210311515a09a0aaaaaaaaaaaaaaaa96aa631941000b,
   0x00b005007006006007006006007006aaa60a0070040040210311516a09a0aaaaaaaaaaaaa85aa731a720008,
   0x00700900600600600700900800700b60a0070040030120311504907a0aaaaaaaaaaaaaaaaa6aa642a410008,
   0x17200a00700600500800800900800b50a0080060060232602703906a0aaaaaaaaaaaaaaaaa5aa8529410007,
   0x00700800600600500700700700500b50a0080050050232602703908a0aaaaaaaaaaaaaaaaa5aa7529410009,
   0x0071b60070060060070070081b400b90a30a3080230230400501704a0aaaaaaaaaaaa8aaa83aaa40a742005,
   0x00b00b0060060050050070070081b6aaaaaa31a3180330330500601804a0aaaa8aaaa5aaa82aaa50aa73004,
   0x00b00b006005005005006006007008aaaaaa60a0260230230400501704a0aaaa8aaaa5aaa72aaa40aa72007,
   0x00b00800800900800600600600600baaa3090040020020121412618a0aaaaaaaaaaaaaaaa96aa522a720007,
   0x00b00600800700700600600703a007aaa50a1081051050410511802a08a0aaaaaaaaa6aaaa3aa951a831006,
   0x00b1ba07a00700600600600811e008aaa50a1091060310310411702908a0aaaaaaaaa6aaa93aaa41a831006,
   0x15200700600500500500500400b00b30a0060030030131512715a1aaaaaaaaaaaaaaaaaaaa7aa532741000b,
   0x00b15400802a00900600702415200baaa3090050020020121502705a0aaaaaaaaaaaa9aaa94aa521a720009,
   0x00b00900800800900800600600700baaa30a0050030020111411516a0aaaaaaaaaaaaaaaa95aa632a720006,
   0x00b00700800700600600500700902aaaa50a20a2070320320421802a05a0aaaa9aaaa6aaaa3aaa51a942004,
   0x00b00b005006006006005007008154aaaaaa3190150120120221602805a0aaaa9aaaa6aaa93aa831aa51007,
   0x00b0b20090060070070070080d2008aaa60a4090140120120400501808a0aaaaaaaaa5aaa72aa830aa51007,
   0x00b00b0060070070050050060070c6aaaaaa41a2182160420420700801a0aaaa5aaaa2aaa91aaa60aa73006,
   0x00b00b0040050040040060050060b2aaaaaa61a219024022020050060190aaaa5aaaa2aaa71aaa40aa8200c,
   0x00b007008007005006006007009008aaa60a30a3070230400400501706a0aaaaaaaaa5aaa72aaa40aa52007,
   0x00b1c01be0080060070080080671bcaaa30a00a0070242502502603808a0aaaaaaaaa7aaaa4aaa62a720004,
   0x0201ca00800800700600802400700b80a2090050030030131602906a0aaaaaaaaaaaa9aaaa4aa631a620008,
   0x00b1c40080060060070070070961c2aaa40a20a0160141401401502806a0aaaaaaaaa6aaa83aaa51a841005,
   0x00b0040060061c600700500700e00caaa80a2080040020020121602906a0aaaaaaaaa6aaa83aa621a93000b,
   0x1c800800600600700700800800600b40a20a0170151401401502806a0aaaaaaaaaaaa9aaa94aaa518531006,
   0x00b1ca00800800700600802400700baaa2090050030030131502806a0aaaaaaaaaaaa9aaa94aa631a620008,
   0x00b00b005005005005005006006320aaaaaa80a028025032032160170290aaaa6aaaa3aaa92aaa51aa72008]
def part5_9_9 : List Nat := [0x00b00800600600600500600700600baaa20a2070120120221502705a0aaaaaaaaaaaa9aaa94aa731a631008,
   0x00600a00700700500800900900700b90a0090070070242502603907a0aaaaaaaaaaaaaaaaa5aa962a410006,
   0x00800800600600600600500600b00b50a0070050050220321627a0aaaaaaaaaaaaaaaaaaaa8aa7429410007,
   0x1ac00900600600500500800800600b50a0080060060230333804a08a0aaaaaaaaaaaaaaaaa6aa8539410006,
   0x1b000a00700700500800900900700b50a0090070070242602703a07a0aaaaaaaaaaaaaaaaa5aa9629410006,
   0x00b00800700700700800800800800baaa50a0150120120300401605a0aaaaaaaaaaaa8aaa73aa730a941006,
   0x00b0070080080071b01ac00800700baaa50a0050030030200301605a0aaaaaaaaaaaa8aaa63aa620a72000b,
   0x00b00b006006006006005006007174aaaaaa41a2172152150420700801a0aaaa5aaaa2aaa91aaa60aa73008,
   0x00b009008007007007007006008007aaa30a1081060210210311615a09a0aaaaaaaaa9aaa85aa931a731005,
   0x00600600500500500500500300b00b50a0060030030210311516a1aaaaaaaaaaaaaaaaaaa96aa531941000d,
   0x00700800600600500500700700500b50a0080050050230333804a09a0aaaaaaaaaaaaaaaaa6aa7539410007,
   0x00b006007007007005007007107007aaa50a0080050050232602703908a0aaaaaaaaa7aaaa4aa852a720006,
   0x00b0070080dc00817200700700600baaa4090040020020200301506a0aaaaaaaaaaaa8aaa63aa520a72000c,
   0x00700800600600500500700700500b50a0070040040220323804a08a0aaaaaaaaaaaaaaaaa6aa6429410009,
   0x00b00900900900800700700700700baaa40a0050030030210311617a0aaaaaaaaaaaaaaaa85aa631a720006,
   0x00b006007007006006006007008007aaa50a0070040040220323804a08a0aaaaaaaaa8aaaa5aa742a720006,
   0x00700700600500400600700700400b40a0070050050232602703a09a0aaaaaaaaaaaaaaaaa5aa752841000a,
   0x00700800700500500700700700600b80a30a3080230230400501805a0aaaaaaaaaaaa8aaa83aaa40a742006,
   0x00b0160080dc35400700716a00600baaa3090050020020300401607a0aaaaaaaaaaaa8aaa73aa520a72000b,
   0x00b00b007006006006006007008008aaaaaa50a0250220220400501705a0aaaa9aaaa5aaa72aaa40aa72006,
   0x00b00b004005006006005006007007aaaaaa51a0150120120300401605a0aaaa9aaaa5aaa62aa830aa5100b,
   0x00800800600600600500600700400b50a1091060210210311602808a0aaaaaaaaaaaa9aaa94aa831952100a,
   0x00b03c07a00700700600600803a007aaa40a1061041040310411702a09a0aaaaaaaaa6aaa93aa841a831006,
   0x15200600500500400500400300b00b2090050030030131512816a1aaaaaaaaaaaaaaaaaaaa7a9532631000d,
   0x00800600600500500400600600b00b20a0070050050151536a07a0aaaaaaaaaaaaaaaaaaaa9aa7546310008,
   0x00800700600600600500600700600b60a40a0140120120221602906a0aaaaaaaaaaaa9aaaa4aa731a741007,
   0x00b006006006006006005007008008aaa60a40a0140120120221602906a0aaaaaaaaa6aaa93aa831aa51007,
   0x1d400700600600600500700700500b40a20a0150130130232703a07a0aaaaaaaaaaaaaaaaa5aa8428531006,
   0x1d600800600600600700800800600b40a20a0160140141501602906a0aaaaaaaaaaaa9aaaa4aa9518531006,
   0x00b0fd0070061c81d61d400700600baaa40a207012010010020150590aaaaaaaaaaaa8aaa53aa610a84100a,
   0x00800600500500500500600600500b40a2090140120120222703a07a0aaaaaaaaaaaaaaaaa5aa7328531008,
   0x00b007007006006006006007008008aaa40a2080140120120222703a07a0aaaaaaaaa7aaa94aa832a841005]
def part5_9_10 : List Nat := [0x1d800800600600600700700800600b40a20a0150130131501602906a0aaaaaaaaaaaa9aaaa4aa8418531007,
   0x08100800600600600600600600b00b40a20a016014014151161291aaaaaaaaaaaaaaaaaaaa6aa9528531003,
   0x00b1da0090060070070070080811d8aaa40a20a0150130131501602906a0aaaaaaaaa6aaa93aa941a841005,
   0x1c200700600500700700700700600b40a20a0160141401401502806a0aaaaaaaaaaaa9aaa94aa9518531007,
   0x01405004e1de0381ce03404804600b80a2090050030030400501805a0aaaaaaaaaaaa8aaa83aa630a620008,
   0x1dc0160083560080060070b300400b80a2080040020020400501809a0aaaaaaaaaaaa8aaa83aa520a62000c,
   0x00b008009008008005007008009038aaa50a3093073070430700801a05a0aaaa9aaaa5aaaa2aaa70a953003,
   0x00b1e00090080060060070080c41deaaa50a30a3080330330600701a05a0aaaa9aaaa5aaa92aaa60a953003,
   0x00b00900900600700700700700a04eaaa70a50a0250230230500601905a0aaaa9aaaa5aaa82aaa50aa72003,
   0x00b0050080081e20080060073c4014aaa80a2090050030030400501805a0aaaa9aaaa5aaa72aa730a93000b,
   0x00b0070080080070070060080fe00baaa50a0050030110110212604a0aaaaaaaaaaaa8aaa74aa621a720009,
   0x00b00b0050050050060070070070fdaaaaaa41a2160220200200301605a0aaaa9aaaa5aaa52aa920aa72009,
   0x00700900800700700700700700800790a30a1081060310310411715a09a0aaaaaaaaa9aaa95aaa41a731004,
   0x00c15400902a15800600802415200b80a2080040020020121602906a0aaaaaaaaaaaa9aaa94aa521a620009,
   0x00b00b00500600600600600700800faaaaaa31a2170220300300401605a0aaaa9aaaa5aaa62aaa30aa72007,
   0x00b00b0050060060050050060081e4aaaaaa41a0160140220221601703a0aaaa7aaaa4aaa92aaa41aa51008,
   0x00b1140f61ec0070070081ea1e81e6aaa40a0070050130131501603a09a0aaaaaaaaa7aaa93aa841a720006,
   0x1ee00900600500700700800700500b40a0080060141401401503909a0aaaaaaaaaaaaaaaa94aa851841000a,
   0x00700700600500600600600600400b60a2092070220300300402808a0aaaaaaaaaaaa9aaa73aa930a63200a,
   0x1f000900600600600500600600b00b40a0070050130130232714a1aaaaaaaaaaaaaaaaaaaa7aa7438410006,
   0x00900800700600600500600600b00b40a0080060140140242729a0aaaaaaaaaaaaaaaaaaaa9aa8548410004,
   0x00b1f41f20080070070060091f000baaa40a0060040120120222704a0aaaaaaaaaaaa8aaa94aa732a720006,
   0x1e600900600500500700700700400b40a0070050130131401503909a0aaaaaaaaaaaaaaaa94aa741841000b,
   0x1e83c200700600600700700700b00b40a0080060140141511613a1aaaaaaaaaaaaaaaaaaaa6aa8528410005,
   0x1f800a00700600700700700700b00b40a009007015141141151391aaaaaaaaaaaaaaaaaaaa6aa9628410005,
   0x00b03c0f60080060070080fb1f81eeaaa40a0080060141401401503909a0aaaaaaaaa7aaa83aa951a720006,
   0x00b1fa1fc1fe0080080070240fe00baaa4090050030110110212704a0aaaaaaaaaaaa8aaa74aa621a720008,
   0x00b0060070070050060060060071feaaa70a30a3080330410410512a04a0aaaa8aaaa5aaa93aaa51aa53004,
   0x00b0050070060060060060060071fcaaa90a50a0250230310310412904a0aaaa8aaaa5aaa83aaa41aa72004,
   0x00b00b0040050060060060050071faaaaaaa4190150130210210312804a0aaaa8aaaa5aaa73aa931aa51008,
   0x20234a00700600600700700600b00b40a0070050130131511613a1aaaaaaaaaaaaaaaaaaaa6aa7428410006,
   0x20400900700600600600600700700b40a0080060140141521627a09a0aaaaaaaaaaaaaaaaa8aa8538410004]
def part5_9_11 : List Nat := [0x00800900700600600600600800800b60a0080060140141421526a08a0aaaaaaaaaaaaaaaaa8aa853a410004,
   0x00b1e40ef10c00800800820420200baaa40a0060040120121501603a0aaaaaaaaaaaa7aaa93aa731a720007,
   0x00700700600500500500500500400b40a0070050130131511617a09a0aaaaaaaaaaaaaaaaa6aa742841000a,
   0x00b008008007006006006007007007aaa40a0070050130131511617a09a0aaaaaaaaaaaaaa5aa842a720005,
   0x00b00600800700500500500600710caaa80a40a4090340420421801903a0aaaa7aaaa4aaaa2aaa61aa63004,
   0x00b00b0070060060060060070080efaaaaaa60a0260240320321701803a0aaaa7aaaa4aaaa2aaa51aa72004,
   0x11800800600500500400700600b00b40a0070050130130232704a0aaaaaaaaaaaaaaaaaaaa5aa742841000a,
   0x20600900600500500700800700500b40a0080060140141501603a09a0aaaaaaaaaaaaaaaaa4aa851841000a,
   0x00600700500600700700600600400b80a4090140120200200302708a0aaaaaaaaaaaa9aaa63aa720a84100a,
   0x00800800600600700700700600600b80a40a0150130210210312719a0aaaaaaaaaaaaaaaa85aa831a841004,
   0x00800800700700600600700800800b80a40a0170150230232702804a0aaaaaaaaaaaa8aaaa4aaa52a841002,
   0x05100a00700600700700700600b00b40a008006014141141151391aaaaaaaaaaaaaaaaaaaa6aa8528410006,
   0x00b03c0f60070070070071ea05100baaa40a007005013140140150390aaaaaaaaaaaa7aaa83aa841a720007,
   0x00b00b0070060060050060070070f6aaaaaa70a0270250331601601703a0aaaa7aaaa4aaa92aaa61aa72004,
   0x00b00900800800900700600800700baaa3090050030020120323806a0aaaaaaaaaaaaaaaa95aa632a720006,
   0x03d00900700600600600600600b00b40a1071051050320510613a1aaaaaaaaaaaaaaaaaaaa5aa8518521006,
   0x0ee00800700700500600600700600b40a1081061060330520626a09a0aaaaaaaaaaaaaaaaa7aa9628521003,
   0x00b00700700700900700700900a00baaa70a1161140110310500603a0aaaaaaaaaaaa7aaa82aaa40aa52004,
   0x0f200a00700600600600600600b00b40a108106022022041051391aaaaaaaaaaaaaaaaaaaa5aa9418521006,
   0x0f400900700600600600600800700b40a1091070230230420525a08a0aaaaaaaaaaaaaaaaa7aaa528521003,
   0x20800800700500500500700800700b40a10a1080240240434904a07a0aaaaaaaaaaaaaaaaa6aaa638521003,
   0x0f800800600500500600600600500b40a1081060220220410515a08a0aaaaaaaaaaaaaaaaa5aa9418521008,
   0x00800700600600600600600500b00b60a309014012012031041381aaaaaaaaaaaaaaaaaaa95aa731a741006,
   0x00b21020e00800700700820c20a00baaa40a1071050310310500603a0aaaaaaaaaaaa7aaa82aa940a831006,
   0x00b00b00700600600600600700820eaaaaaa80a1271250510510700803a0aaaa7aaaa4aaa91aaa60aa83004,
   0x00b00b005006006005005006009210aaaaaa41a1171150410410600703a0aaaa7aaaa4aaa81aaa50aa62007,
   0x00b0500fa0080070060080f71a700baaa40a1061041040410600703a0aaaaaaaaaaaa7aaa92aa850a831006,
   0x00b00600700600600600600700500baaa40a0060040121401401506a0aaaaaaaaaaaa8aaa83aa731a72000b,
   0x21200a00700600600700700700b00b40a209207023023051061191aaaaaaaaaaaaaaaaaaaa5aaa518532002,
   0x21400700700600600600600700700b40a20a2080240240520626a07a0aaaaaaaaaaaaaaaaa7aaa628532001,
   0x1ce00800700600500800900900700b30a00a0070070343703804a07a0aaaaaaaaaaaaaaaaa6aa9737410005,
   0x00b00b006006006005005006007216aaaaaa41a2182160320320600701a0aaaa5aaaa2aaa81aaa50aa73008]
def part5_9_12 : List Nat := [0x00b05021a1d00081ce16004804600baaa40a007003003030040160490aaaaaaaaaaaa8aaa73aa630a720009,
   0x00b05021a1d00381ce16004821800baaa30a0060030030300401604a0aaaaaaaaaaaa8aaa73aa630a720008,
   0x00b007008008007005007007008038aaa60a30a3073070430700801a04a0aaaa8aaaa5aaaa2aaa70aa53004,
   0x00b0070080080050050070070091d0aaa60a30a3080330330600701904a0aaaa8aaaa5aaa92aaa60aa53004,
   0x10700900700700500700700700b00b50a009006006024261271391aaaaaaaaaaaaaaaaaaaa7aa8639410004,
   0x00b006008008007005007007009008aaa70a2092062060420600701906a0aaaaaaaaa5aaa92aaa60a942006,
   0x00b00600900800500500700721c0dcaaa70a20a2070320320500601806a0aaaaaaaaa5aaa82aaa50a942006,
   0x00b00700700700600600700710700baaa40a006004004022260270390aaaaaaaaaaaa7aaaa4aa742a720007,
   0x03e00900700700600700700700b00b40a208206206033061071191aaaaaaaaaaaaaaaaaaaa5aaa618532002,
   0x21c00a00700600600700700700600b50a20a2070230230510611819a0aaaaaaaaaaaaaaaaa5aaa519632002,
   0x11a00a00700600600700700700600b60a2092070230230410511819a0aaaaaaaaaaaaaaaaa5aaa51a632002,
   0x00b1b80b100800600600700821c007aaa50a2092060220220500601809a0aaaaaaaaa5aaa82aaa40a942006,
   0x11e00a00700600600600700700b00b30a108106022022032161291aaaaaaaaaaaaaaaaaaaa6aa9427421004,
   0x00b16816500800700700600811e00baaa40a107105021021031160290aaaaaaaaaaaa6aaa83aa931a831006,
   0x00700800800600600700700700700b80a309004012012030040160490aaaaaaaaaaaa8aaa73aa730a741008,
   0x00b00600700600600600700700921aaaa90a60a0260230230500601804a0aaaa8aaaa5aaa82aaa50aa72004,
   0x00724800722222000700600500b00b80a009005011011021141471aaaaaaaaaaaaaaaaaaa86aa621a410009,
   0x22624800722222000700600500b00b70a008005011011021141481aaaaaaaaaaaaaaaaaaa86aa621a410009,
   0x22e22c00700700700600622a22800b70a0090060120120221425a08a0aaaaaaaaaaaaaaaaa7aa732a410006,
   0x23429200900700700623223022a00b70a00a0070130130232703906a0aaaaaaaaaaaaaaaaa5aa842a410005,
   0x24229424000700723c23a23823600b70a00a0080140141501602805a0aaaaaaaaaaaa9aaaa4aa951a410005,
   0x00b00521e0070060060070081e8244aaa70a00a0070130131501602805a0aaaa9aaaa6aaa93aa941a720008,
   0x00b30000800725c24c24a00a24800baaa70a017014020020030150480aaaaaaaaaaaa8aaa63aa820aa41005,
   0x00b00400700622424223400700700baaa80a008004010010020140470aaaaaaaaaaaa8aaa53aa610a72000d,
   0x2242be24e00625825625425225000b70a00a0090151401401502705a0aaaaaaaaaaaa9aaa94aaa51a410005,
   0x00b00525e00722424223422e22600baaa70a007004010010020140480aaaaaaaaaaaa8aaa53aa610a72000c,
   0x00724800626000700700500800700b70a0080050110110211415908a0aaaaaaaaaaaaaaaa86aa621a41000a,
   0x00b007007007008008007007009248aaa80a0180150210210311515a08a0aaaaaaaaa9aaa85aa931aa41002,
   0x00b005007006007007006006007007aaa70a0070040110110211415908a0aaaaaaaaa9aaa75aa721a720009,
   0x11831e00800700700600a26426200b70a0090060120120222703906a0aaaaaaaaaaaaaaaaa5aa732a410007,
   0x00700a00600600600500800900600b70a0070050120120222603908a0aaaaaaaaaaaaaaaaa5aa732a410009,
   0x00b0050070060060060050071f0118aaa70a0090060120120222703906a0aaaaaaaaa7aaa94aa832a720008]
def part5_9_13 : List Nat := [0x2442cc27600700726c26a23026800b70a00a0070130131501602805a0aaaaaaaaaaaa9aaaa4aa841a410006,
   0x2742d000900700700926a27227000b60a0090060130131501602806a0aaaaaaaaaaaa9aaaa4aa841a410007,
   0x26e11000900700700800800800b00b50a009007014014151161291aaaaaaaaaaaaaaaaaaaa6aa9529410003,
   0x00b004007006006006005007007007aaa80a0080050120120222603807a0aaaaaaaaa7aaa94aa832a720009,
   0x00b007007006006008007008009276aaa70a70a0270330301501602805a0aaaa9aaaa6aaa93aaa61aa62001,
   0x00b00800700600700700700800800baaa40a409024030030040160490aaaaaaaaaaaa8aaa73aaa30a852005,
   0x00b00b006006005006006007008008aaaaaa41a4190340400400501704a0aaaa8aaaa5aaa72aaa40aa83005,
   0x00700a00700700700600500900700b70a0080050120120221425909a0aaaaaaaaaaaaaaaaa7aa732a410007,
   0x00b00b004005005006006006007007aaaaaa80a028024030030040160490aaaa8aaaa5aaa62aaa30aa72009,
   0x00600700600500500500500400b00b50a006003003013141261591aaaaaaaaaaaaaaaaaaaa7aa532941000b,
   0x0071b200700600700700600500b00b70a008004004021031151481aaaaaaaaaaaaaaaaaaa96aa631a410009,
   0x00b00500700700617200700700700baaa70a007003003020030150480aaaaaaaaaaaa8aaa63aa620a72000c,
   0x2822da00900600a27e27c27a27800b70a00a0080141401401502705a0aaaaaaaaaaaa9aaa94aa951a410006,
   0x2822da00800600900909028628400b60a00a0070141401401502706a0aaaaaaaaaaaa9aaa94aa951a410007,
   0x00b00528c0070060070070073a2282aaa70a00a0080141401401502705a0aaaa9aaaa6aaa83aaa51a720008,
   0x00b00700700700600600800800a28eaaa70a01a0170230232702803a06a0aaaaaaaaa7aaaa4aaa52aa41001,
   0x00b00b00500500500600600600725eaaaaaa70a0270240300300401604a0aaaa8aaaa5aaa62aaa30aa72008,
   0x17500600500400600600600500b00b00a0080080252512613816a1aaaaaaaaaaaaaaaaaaaa8aa973410000b,
   0x00b29000800700500900900a17500baaa00a0070070242502603806a0aaaaaaaaaaaaaaaaa5aa962a410005,
   0x00700a00700600600500800900800b70a0080050050230333704907a0aaaaaaaaaaaaaaaaa6aa753a410005,
   0x29600600400400600600500400b00b10a10a1161161411512715a1aaaaaaaaaaaaaaaaaaaa7aaa625211109,
   0x2a400600400600600600500400b00b10a10a117131131141261591aaaaaaaaaaaaaaaaaaaa7aaa525211109,
   0x22a00600400400400700600500b00b00a0070140140241413816a1aaaaaaaaaaaaaaaaaaaa8aa853410000b,
   0x23000700500500700600600800b00b00a0080150150221522729a0aaaaaaaaaaaaaaaaaaaa9aa9634100008,
   0x23200700500500500500800700b00b00a00a0160160262638a09a0aaaaaaaaaaaaaaaaaaaaaaaa754100007,
   0x00b29200900700700623223022a00baaa00a0070130130232603806a0aaaaaaaaaaaaaaaaa5aa842a410005,
   0x29600700500500800700700500b00b00a0090150151411512715a1aaaaaaaaaaaaaaaaaaaa7aa962410000a,
   0x29800700500500600600600900b00b00a00a0160161421522729a0aaaaaaaaaaaaaaaaaaaa9aaa734100007,
   0x29e00700500500500529c29a00b00b00a00a0170171431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa844100006,
   0x23e00700500500400a2a22a000900b00a00a0180181445805906a09a0aaaaaaaaaaaaaaaaa8aaa954100006,
   0x00b29424000700723e29e29829600baaa00a0080140141401502705a0aaaaaaaaaaaa9aaa94aa951a410005,
   0x2a400700500900900800700500b00b00a009015131131141261591aaaaaaaaaaaaaaaaaaaa7aa952410000a]
def part5_9_14 : List Nat := [0x2a80070050060060060062a600b00b00a00a0171321321422628a0aaaaaaaaaaaaaaaaaaaa9aaa634100007,
   0x2ae0070050050050052ac2ac2aa00b00a00a0181331331435906a09a0aaaaaaaaaaaaaaaaa8aaa744100006,
   0x2b60070050050052b42b42b22b000b00a00a0191341344704805a08a0aaaaaaaaaaaaaaaaa7aaa844100006,
   0x25a0070050052bc2bc2bc2ba2b800b00a00a01a1354604604705908a0aaaaaaaaaaaaaaaaa7aaa944100006,
   0x00b2be24e00625a2b62ae2a82a400baaa00a009015130130140260590aaaaaaaaaaaa9aaa84aaa41a410005,
   0x00b32000800700700700800a2c22c0aaa80a0180150220221501602809a0aaaaaaaaa6aaa93aaa41aa41002,
   0x00b00b00600600700700700700a050aaaaaa31a0160130130400501704a0aaaa8aaaa5aaa72aa940aa51007,
   0x22800500400400400300400300b00b00a0070130130231435918a1aaaaaaaaaaaaaaaaaaaaaaa743410000e,
   0x00722c00700700700600622a22800b90a0090060120120221425908a0aaaaaaaaaaaaaaaaa7aa732a410006,
   0x00700400300300300300300200b00b0090060120120221425918a1aaaaaaaaaaaaaaaaaaaa9aa6324100012,
   0x2c400500400500500500500500400b10a10a1171311311412616a09a0aaaaaaaaaaaaaaaaa7aaa52521110a,
   0x2c600600500400700700600500b00b00a0080140141411512715a1aaaaaaaaaaaaaaaaaaaa7aa852410000b,
   0x2ca00700500500500500a2c800b00b00a00a0160161431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa744100007,
   0x26c00700500500400900a00a00800b00a00a0170171445805906a09a0aaaaaaaaaaaaaaaaa8aaa854100007,
   0x00b2cc27600700726c2ca2302c600baaa00a0070130131401502705a0aaaaaaaaaaaa9aaa94aa841a410006,
   0x27000600400400600600500400b00b00a0070140141411512716a1aaaaaaaaaaaaaaaaaaaa7aa852410000d,
   0x2ce00700500500500500900900b00b00a0090160161431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa744100008,
   0x1e62d000900700726c2ce23027000b90a0090060130131401502706a0aaaaaaaaaaaa9aaa94aa841a410007,
   0x19e11000900700700800800800900b90a00a0070140141411512719a0aaaaaaaaaaaaaaaaa6aa952a410003,
   0x00b00b00800800700700800a1102ccaaaaaa01a0170230231501602805a0aaaa9aaaa6aaa93aaa51aa41001,
   0x2880070050060060060062d200b00b00a0090161321321422628a0aaaaaaaaaaaaaaaaaaaa9aaa634100008,
   0x2d40070050050050052ac29a2d200b00a00a0171331331435906a09a0aaaaaaaaaaaaaaaaa8aaa744100007,
   0x2d80070050040042b22b22b22d600b00a00a0181341344704805a08a0aaaaaaaaaaaaaaaaa7aaa844100007,
   0x28000700500400a2ba2ba2ba00a00b00a00a0191354604604705908a0aaaaaaaaaaaaaaaaa7aaa944100007,
   0x00b2da2760062802d82d42882a400baaa00a008014130130140260590aaaaaaaaaaaa9aaa84aa941a410006,
   0x28400600400600600600500400b00b00a0080151311311412616a1aaaaaaaaaaaaaaaaaaaa7aa952410000d,
   0x00b2da0090062802d82d428828400baaa00a0070141301301402606a0aaaaaaaaaaaa9aaa84aa941a410007,
   0x2dc00600400500500500800800600b00a00a0161321321425906a09a0aaaaaaaaaaaaaaaaa8aaa63410000b,
   0x00b2de00800600700700700a2d42dcaaa00a00a0161321321425906a09a0aaaaaaaaaaaaaa7aaa63a410002,
   0x2e000600500400400800900900700b00a00a0171331334704805a08a0aaaaaaaaaaaaaaaaa7aaa74410000a,
   0x00b2e20080060060060090092d82e0aaa00a00a0171331334704805a08a0aaaaaaaaa9aaaa6aaa74a410002,
   0x2e400600500400800800900900700b00a00a0181344604604705908a0aaaaaaaaaaaaaaaaa7aaa84410000a]
def part5_9_15 : List Nat := [0x00b0090080060050080090090092e4aaa00a00a0181344604604705908a0aaaaaaaaa9aaaa6aaa84a410002,
   0x0071cc00800600600600a23022a00b90a0090060130130232603807a0aaaaaaaaaaaaaaaaa5aa842a410006,
   0x00b00b00800800700800900a1122daaaaaaa01a0170241401401502705a0aaaa9aaaa6aaa83aaa51aa41001,
   0x04600900600600700600600500b00b40a008004004031041161491aaaaaaaaaaaaaaaaaaaa6aa6418410009,
   0x21800900600600700600600500b00b30a0070040040310411614a1aaaaaaaaaaaaaaaaaaaa6aa6417410009,
   0x04800800700600600600600700b00b30a0080050050320421627a0aaaaaaaaaaaaaaaaaaaa8aa7527410006,
   0x16000800700600500500800800700b30a0090060060330434905a08a0aaaaaaaaaaaaaaaaa7aa8637410005,
   0x00700700600600500500500500b00b40a0060040040220321627a0aaaaaaaaaaaaaaaaaaaa8aa6428410009,
   0x00700700600600500500700700b00b40a0070050050230333804a0aaaaaaaaaaaaaaaaaaaa6aa7538410008,
   0x17200800600600500700800800500b40a0080060060242602703a09a0aaaaaaaaaaaaaaaaa5aa8628410008,
   0x16a00700600600500500500500b00b30a0070040040320421627a0aaaaaaaaaaaaaaaaaaaa8aa6427410009,
   0x00b1af00900800700500700703e008aaa50a2092062060320600701907a0aaaaaaaaa5aaa92aaa50a942006,
   0x00b008007007007006006007008007aaa30a0080050050320424905a08a0aaaaaaaaa9aaaa6aa852a720004,
   0x00b00600600800700600500600500baaa3080040010010111314707a0aaaaaaaaaaaaaaaa76aa411a72000c,
   0x00b005006006005006006006007008aaa70a40a4090240400400501704a0aaaa8aaaa5aaa72aaa40aa62008,
   0x00800700600600500500500500b00b30a0080050050151522729a0aaaaaaaaaaaaaaaaaaaa9aa7537410007,
   0x2ec00a00800500900a2ea2e82e600b30a00a0090252502502603806a0aaaaaaaaaaaaaaaaa5aaa727410005,
   0x00b00900800800700600700800700baaa30a0060030030131502705a0aaaaaaaaaaaa9aaa94aa631a720008,
   0x2f424c00800500500a2f22f02ee00b30a00a0080240242602703906a0aaaaaaaaaaaaaaaaa5aaa627410005,
   0x00500900600600600600700800500b90a1081050110110211402707a0aaaaaaaaaaaa9aaa84aa621a52100a,
   0x00700700600500500500500400b00b30a0070040040141512715a1aaaaaaaaaaaaaaaaaaaa7aa642741000a,
   0x13200a00600700700700600500b00b30a008005021021031151481aaaaaaaaaaaaaaaaaaa96aa7317410009,
   0x2f80090070060060060062f600700b30a0090060220220321526a09a0aaaaaaaaaaaaaaaaa8aa8427410006,
   0x2fe00a0070060060052fc2fa2f600b30a00a0070230230333804a07a0aaaaaaaaaaaaaaaaa6aa9537410005,
   0x00b30017819a2ec2f42fe2f813200baaa30a007004020020030150480aaaaaaaaaaaa8aaa63aa720a720008,
   0x30200800600600600600500500400b30a0080050210210311516a09a0aaaaaaaaaaaaaaaa96aa731741000b,
   0x00b30400a0080080080070071a2302aaa30a0080050210210311516a09a0aaaaaaaaaaaaa85aa831a720005,
   0x3060090060060060050072f600700b30a0090060220220323804a07a0aaaaaaaaaaaaaaaaa6aa8427410008,
   0x00b30a30800700700700600913a306aaa30a0090060220220323804a07a0aaaaaaaaa8aaaa5aa942a720004,
   0x31200a00700500500831030e30c00b30a00a0070230232602703906a0aaaaaaaaaaaaaaaaa5aa9527410007,
   0x18800800600500500700700700500b30a0090060230232602703908a0aaaaaaaaaaaaaaaaa5aa8527410009,
   0x00b3163140080060060080090c7312aaa30a00a0070230232602703906a0aaaaaaaaa7aaaa4aaa52a720004]
def part5_9_16 : List Nat := [0x31a00900700500700800931800700b30a00a0080242502502603806a0aaaaaaaaaaaaaaaaa5aaa627410007,
   0x1bc00700600400700700700700500b30a00a0070242502502603808a0aaaaaaaaaaaaaaaaa5aa9627410009,
   0x00b26631c00800600700800806731aaaa30a00a0080242502502603806a0aaaaaaaaa7aaaa4aaa62a720004,
   0x00b0060070070070070060091f631eaaa90a0190160220220322703906a0aaaaaaaaa7aaaa4aaa42aa41001,
   0x00b00700800700500600700700919aaaa70a40a4090340500500601804a0aaaa8aaaa5aaa82aaa50aa63004,
   0x00b00b0060060060070080090d2300aaaaaa31a017014030030040160490aaaa8aaaa5aaa62aaa30aa51007,
   0x26200500400400400500500400b00b00a0070130130232613816a1aaaaaaaaaaaaaaaaaaaa8aa743410000d,
   0x0071cc00700600600500900a00700b80a0080060130130232603908a0aaaaaaaaaaaaaaaaa5aa842a410007,
   0x1f01f600700700700600700700b00b60a008006013013023261391aaaaaaaaaaaaaaaaaaaa7aa843a410004,
   0x00b0070070070070070060091f600aaaa70a0170150220220322703a08a0aaaaaaaaa7aaaa4aaa42aa41001,
   0x00b0050070060060060050071f0007aaa60a0060040120120222603908a0aaaaaaaaa7aaa94aa732a720008,
   0x00b00432000600600600600719e006aaa80a0080050120121401502709a0aaaaaaaaa6aaa83aa831a72000a,
   0x01512217819a05a32832632432200b80a20a0060040300300401705a0aaaaaaaaaaaa8aaa73aa730a620008,
   0x00706000700700700700700800500b80a2090050030300300401708a0aaaaaaaaaaaa8aaa73aa630a62000b,
   0x0081260080070070070060090d016e80a20a0080060320320424a05a09a0aaaaaaaaa9aaaa6aa952a620003,
   0x0071280080070060060080080b017680a20a0090070330333803904a08a0aaaaaaaaa8aaaa5aaa63a620003,
   0x00b005008008007007007008062015aaa80a20a0060040300300401705a0aaaa9aaaa5aaa62aa830a93000b,
   0x00b00800900600700700700700a008aaa80a50a0250220220500601807a0aaaaaaaaa5aaa82aaa40aa72004,
   0x00b00632c0070070070060080fe00baaa60a006004011011021260380aaaaaaaaaaaa7aaa74aa721a720009,
   0x00b00b00600500500600600600732caaaaaa60a0260240310310412803a0aaaa7aaaa4aaa83aaa41aa72005,
   0x00b32c0070070080080070091f600baaa60a016014021021031270390aaaaaaaaaaaa7aaa84aa931aa41003,
   0x00a00600500400400400500500b00b00a0080150151431536a17a1aaaaaaaaaaaaaaaaaaaaaaa964410000a,
   0x00b0070080070070070080093c2009aaa70a0170150230231501603a09a0aaaaaaaaa7aaa93aaa51aa41002,
   0x00b00500700700600600700719e006aaa70a0070050130131401503909a0aaaaaaaaa7aaa83aa841a720009,
   0x00b33207a33400700700633032e00baaa3091061041040310411802a0aaaaaaaaaaaa6aaa93aa841a731005,
   0x00b007008007005005005006007334aaa70a50a5091341340610711a02a0aaaa6aaaa3aaaa2aaa71aa74004,
   0x00b00b006006006006005006007332aaaaaa3191161141140410511902a0aaaa6aaaa3aaa92aaa51aa62006,
   0x00800800600600600500500600b00b50a0070050130130232628a0aaaaaaaaaaaaaaaaaaaa9aa7439410006,
   0x00b336009006007007007008081094aaa40a2090150130131501602907a0aaaaaaaaa6aaa93aa941a841005,
   0x00600700500600600500500300b00b50a0060040110110211516a1aaaaaaaaaaaaaaaaaaa86aa621941000d,
   0x00800800600600600600500700b00b50a0070050120120221526a0aaaaaaaaaaaaaaaaaaaa8aa7329410008,
   0x2341cc00700600600500908e00700b50a0080060130130232703a08a0aaaaaaaaaaaaaaaaa5aa8429410007]
def part5_9_17 : List Nat := [0x33c2d000800600600909033a33800b50a0090070140141501602907a0aaaaaaaaaaaa9aaaa4aa9519410007,
   0x3422da00800600900909034033e00b50a00a0080151401401502807a0aaaaaaaaaaaa9aaa94aaa519410007,
   0x00b3483460080060070080fb344282aaa50a0090070141401401502807a0aaaaaaaaa6aaa83aaa51a720006,
   0x00b09200700600920000900800700baaa50a0150130200200301606a0aaaaaaaaaaaa8aaa63aa820a941007,
   0x19e34a00700600600700700600b00b60a007005013013141151391aaaaaaaaaaaaaaaaaaaa6aa742a410006,
   0x00b34c00700700700700800934a00baaa60a0160140220221501603a0aaaaaaaaaaaa7aaa93aa941aa41003,
   0x00b00634c00700700700700819e00baaa60a006004012012140150390aaaaaaaaaaaa7aaa83aa731a720009,
   0x00b00b00600500500500500600734caaaaaa60a0260240320321601703a0aaaa7aaaa4aaa92aaa51aa72006,
   0x00700a00700600700700700600b00b70a008006014131131141381aaaaaaaaaaaaaaaaaaaa6aa852a410006,
   0x00b00700700700600700800800a00baaa60a016015023140140150390aaaaaaaaaaaa7aaa83aaa51aa41003,
   0x1ce00800600600500900a04c00700b20a0090070070343703804a08a0aaaaaaaaaaaaaaaaa6aa9736310006,
   0x00b00b007007008008008009117050aaaaaa2190150130130400501805a0aaaa9aaaa5aaa72aa940aa51005,
   0x00700800700600600500600600b00b60a0070050050230333714a1aaaaaaaaaaaaaaaaaaaa8aa753a410005,
   0x00700900700700500700700700b00b70a008006006024251261381aaaaaaaaaaaaaaaaaaaa7aa863a410004,
   0x00b00800900800800800700700800baaa50a0060040110110211516a0aaaaaaaaaaaaaaaa75aa721a720007,
   0x34e1f600700700700600700700b00b50a0080060130130232713a1aaaaaaaaaaaaaaaaaaaa7aa8439410004,
   0x00700a00800600600700700900a00b80a00a0080150151421526a07a0aaaaaaaaaaaaaaaaa8aaa63a410002,
   0x00600900800600500800900900900b90a00a00a0181344704704805a0aaaaaaaaaaaa9aaaa6aaa84a410002,
   0x00b005008007005006006007009008aaa80a30a3080330400400501806a0aaaaaaaaa5aaa72aaa40aa53006,
   0x00b00b008006006007007007009092aaaaaa50a0250230300300401605a0aaaa9aaaa5aaa62aaa30aa72006,
   0x00700800700500800600600800800b60a1091071141111411513904a0aaaaaaaaaaaa8aaaa5aaa62a521104,
   0x1f811200800600800800800800b00b50a009007014141141151281aaaaaaaaaaaaaaaaaaaa6aa9529410004,
   0x35000900700600600600600800900b50a00a0080151421421526a07a0aaaaaaaaaaaaaaaaa8aaa639410003,
   0x00b03c3520080070070073501f800baaa50a008006013140140150280aaaaaaaaaaaa6aaa83aa941a720007,
   0x15c00800700600700700700700600b50a30a3080230210410511818a0aaaaaaaaaaaaaaaaa5aaa519642002,
   0x00b1170360e229100800700816a00baaa2090050030030310411718a0aaaaaaaaaaaaaaaa95aa631a620004,
   0x0b000700600600500800700600b00b20a0080060060340413814a1aaaaaaaaaaaaaaaaaaaa8aa8646310005,
   0x00b0660be0090090060080ab03e354aaa40a2082062060420700801a08a0aaaaaaaaa5aaaa2aaa60a842003,
   0x00b3580be00a0060060080ab0c4356aaa40a2092070320320600701a08a0aaaaaaaaa5aaa92aaa50a842003,
   0x00b00800700735a00900900a117016aaa90a2170140120120400501808a0aaaaaaaaa5aaa72aa830aa51005,
   0x00735c00800800700700600816a00b90a2080050030030310414905a0aaaaaaaaaaaa9aaa95aa631a620007,
   0x03200700600600500600600500b00b20a0070050050333713814a1aaaaaaaaaaaaaaaaaaaa8aa7536310008]
def part5_9_18 : List Nat := [0x00700600500500400400400400b00b2090060040040141536a17a1aaaaaaaaaaaaaaaaaaaaaaa644631000a,
   0x32e00900700600600600700700b00b30a1071051050320421812a1aaaaaaaaaaaaaaaaaaaa6aa8527421004,
   0x33000700700600500500600600b00b30a1081061060330431829a0aaaaaaaaaaaaaaaaaaaa8aa9637421003,
   0x16400800700600600500600600600b30a1091070230230331728a09a0aaaaaaaaaaaaaaaaa8aaa537421003,
   0x00b00b00600600700700600600735caaaaaa2180150130130410514a05a0aaaa9aaaa6aaa94aa941aa51004,
   0x35e00700600500500600700700400b40a2092070220220500601908a0aaaaaaaaaaaa8aaa93aa9408532009,
   0x00b2160b100900600600721421235eaaa40a2092070220220500601908a0aaaaaaaaa5aaa82aaa40a842005,
   0x0060160083560080060070b300400b90a2070040020020300401809a0aaaaaaaaaaaa8aaa73aa520a62000c,
   0x04200800600600500500600600b00b20a0070050050330434915a1aaaaaaaaaaaaaaaaaaaa9aa7536310006,
   0x0611170360e22910080070080b300b90a2080050030030310411819a0aaaaaaaaaaaaaaaa95aa631a620004,
   0x00b0040080ce0c20ae007008061006aaa90a2070040020020300401809a0aaaaaaaaa5aaa62aa620a93000c,
   0x36000800700600600500600600b00b40a0070050050230333814a1aaaaaaaaaaaaaaaaaaaa8aa7538410005,
   0x00b00800800700700600600836000baaa40a0060040040220323804a0aaaaaaaaaaaa8aaaa5aa742a720005,
   0x36200900700700500700700700b00b40a0080060060242612713a1aaaaaaaaaaaaaaaaaaaa7aa8638410004,
   0x00b105364007007006007008362007aaa40a0070050050232602703a09a0aaaaaaaaa7aaaa4aa852a720005,
   0x00800800600500500600700700500b60a2092070220220400501807a0aaaaaaaaaaaa8aaa83aa940a632008,
   0x00b00700900700600600700711a008aaa60a2082060220220400501807a0aaaaaaaaa5aaa72aaa40a942007,
   0x00b1b80b10080060060070082120dcaaa60a2092070320320500601907a0aaaaaaaaa5aaa82aaa50a942005,
   0x00b005007006006006006007009007aaa80a4090140120120300401707a0aaaaaaaaa5aaa62aa830aa51009,
   0x00b00700900800800500700803e008aaa60a2082062060420600701a07a0aaaaaaaaa5aaa92aaa60a942005,
   0x00b00700900600600700700700a008aaa80a4090240220210300501807a0aaaaaaaaa5aaa72aaa40aa62005,
   0x19e00900600600600700600500b00b40a0060040030120311614a1aaaaaaaaaaaaaaaaaaaa6aa6428410008,
   0x00b36600700600600700700800600baaa20a2070120120300401606a0aaaaaaaaaaaa8aaa73aa730a631009,
   0x00b00700700600600600700800900baaa50a0170150220222702803a0aaaaaaaaaaaa7aaaa4aaa42a941003,
   0x00b00b00600600600600700700a366aaaaaa21a2170220220400501706a0aaaaaaaaa5aaa72aaa40aa62005,
   0x00b00800600600600600600700500baaa2092060120120300401607a0aaaaaaaaaaaa8aaa73aa730a63100a,
   0x00700800700600500700700700600b70a2092062060320500601806a0aaaaaaaaaaaa8aaa93aaa50a632007,
   0x00b00b007007007006007007009008aaaaaa2192162160420600701906a0aaaaaaaaa5aaa92aaa60aa63003,
   0x0081a800700500500700700800600b70a20a2070220220400501706a0aaaaaaaaaaaa8aaa83aa940a632007,
   0x00b00b00700700600600700700a1a8aaaaaa21a2170320320500601806a0aaaaaaaaa5aaa82aaa50aa63003,
   0x00b005008007005005006007009008aaa70a2092060220220400501706a0aaaaaaaaa5aaa72aaa40a942008,
   0x00b009007007008008007007009009aaa50a0160140210210311515a09a0aaaaaaaaa9aaa85aa931a941002]
def part5_9_19 : List Nat := [0x11800a00600600600500800900600b50a0070050120120222703a08a0aaaaaaaaaaaaaaaaa5aa7329410009,
   0x00b36a36800700700700600934e118aaa50a0070050120120222703a08a0aaaaaaaaa7aaa94aa832a720006,
   0x36e10e0080060060082ce08e36c00b50a0080060130131501602907a0aaaaaaaaaaaa9aaaa4aa8419410008,
   0x1ea00a00800600600700700800900b50a00a0080150151521627a08a0aaaaaaaaaaaaaaaaa8aaa639410002,
   0x00b3743723700070070081ea26e36eaaa50a0080060130131501602907a0aaaaaaaaa6aaa93aa941a720006,
   0x2823ae00700500800800908e00700b50a0090070141401401502807a0aaaaaaaaaaaa9aaa94aa9519410008,
   0x34411200800600800800800800b00b50a00a008015141141151281aaaaaaaaaaaaaaaaaaaa6aaa629410003,
   0x0fb00900800600700700700900900b50a00a0090161421421526a07a0aaaaaaaaaaaaaaaaa8aaa739410002,
   0x00700800700500700700700700600b80a30a3080230300300401706a0aaaaaaaaaaaa8aaa73aaa30a742007,
   0x00b008007007007007006008009008aaa50a0170150220220323904a09a0aaaaaaaaa8aaaa5aaa42a941001,
   0x00b17e007007006006008008378009aaa50a0180160230232702803a08a0aaaaaaaaa7aaaa4aaa52a941001,
   0x37a1f600700700700600600600b00b50a0070050120120222713a1aaaaaaaaaaaaaaaaaaaa7aa7329410006,
   0x00900900700600600600600600700b50a0080060130130232628a09a0aaaaaaaaaaaaaaaaa9aa8439410005,
   0x00700800700600600600600800800b60a10a1081151151511613a04a0aaaaaaaaaaaa8aaaa5aaa72a521103,
   0x00837e00700600600600600837c00b60a10a1091161411411513904a0aaaaaaaaaaaa8aaaa5aaa62a521103,
   0x00b38032c38200800800700937a00baaa50a0060040110110212703a0aaaaaaaaaaaa7aaa74aa721a720008,
   0x00600800700600600600600700800b90a40a4090240310310412803a0aaaaaaaaaaaa7aaa94aaa41a852003,
   0x00b005007006005005005006006382aaa90a40a4090340410410512a03a0aaaa7aaaa4aaa93aaa51aa63005,
   0x00b00b004005005005005005006380aaaaaa51a0160140210210312803a0aaaa7aaaa4aaa73aaa31aa5100a,
   0x3843c200900700700700800800b00b50a008006013013151161291aaaaaaaaaaaaaaaaaaaa6aa8429410004,
   0x20400a00700600600600600800900b50a0090070140141521627a08a0aaaaaaaaaaaaaaaaa8aa9539410003,
   0x00700800700600500500700800800b70a20a20a2171421422702803a0aaaaaaaaaaaa7aaaa4aaa72a632102,
   0x00800a00700600600600600900a00b70a0090070140141421526a07a0aaaaaaaaaaaaaaaaa8aa953a410003,
   0x00b38835238600800800820438400baaa50a007005012012150160290aaaaaaaaaaaa6aaa93aa831a720007,
   0x1e610e0080060060082ce08e36c00b80a0080060130131401502807a0aaaaaaaaaaaa9aaa94aa841a410008,
   0x00b00b008007005005005006007386aaaaaa50a50a0350420421801902a0aaaa6aaaa3aaaa2aaa61aa73005,
   0x00b00b007006006005007006007352aaaaaa70a0270250320301601702a0aaaa6aaaa3aaa92aaa51aa72005,
   0x00b00b004005005005005005006388aaaaaa51a0170150220221601702a0aaaa6aaaa3aaa92aaa41aa5100a,
   0x00b00b00600600600600700700a008aaaaaa2191160220220400501707a0aaaaaaaaa5aaa72aaa40aa62005,
   0x00900a00700600600700700700600b70a20a2070230230410511718a0aaaaaaaaaaaaaaaaa5aaa51a632002,
   0x26400600500400400500500b00b00b00a008014014024262382aaaaaaaaaaaaaaaaaaaaaaaaaa854410000a,
   0x00a00600500500400400700600b00b00a0090150150252638a09a0aaaaaaaaaaaaaaaaaaaaaaa9654100009]
def part5_9_20 : List Nat := [0x00731e00800700700600a26426200b90a0090060120120222603806a0aaaaaaaaaaaaaaaaa5aa732a410007,
   0x00800500400400300500400300b00b0090060130130232613817a1aaaaaaaaaaaaaaaaaaaa8aa743410000f,
   0x00738a00700600600600922a00800b80a0080050120120222603807a0aaaaaaaaaaaaaaaaa5aa732a410008,
   0x00b00b00700600600700700700a178aaaaaa70a0270240400400501704a0aaaa8aaaa5aaa72aaa40aa72004,
   0x00800700700700700700800800900b90a60a0160130130400501704a0aaaaaaaaaaaa8aaa83aa840aa41005,
   0x38c00800700600600700700700700b60a30a3080230230500601804a0aaaaaaaaaaaa8aaa93aaa50a742005,
   0x00b00600700700500500600700838caaa60a30a3080230230500601804a0aaaa8aaaa5aaa82aaa50aa52007,
   0x00b004005005006006006006007008aaa90a60a0160130130400501704a0aaaa8aaaa5aaa72aa940aa5100a,
   0x00b00600600600700700600800a008aaa80a1171150210210311602808a0aaaaaaaaa6aaa83aa931aa52004,
   0x00b007006005006006006007007005aaa20a20a1161311311412703909a0aaaaaaaaa7aaaa4aaa52a632104,
   0x00500700700600600600600700700590a20a20a1161411411512803a09a0aaaaaaaaa7aaaa4aaa62a632103,
   0x00700a00700700700600600600600b80a1081060120120221512719a0aaaaaaaaaaaaaaaaa6aa732a521005,
   0x00b00400600500600600500600700baaa80a107105011011021150280aaaaaaaaaaaa6aaa73aa721a83100b,
   0x00700900600700700600500700500b60a0070040110110211415909a0aaaaaaaaaaaaaaaa86aa621a41000b,
   0x22e00a00700700700600500900700b60a0080050120120221425a09a0aaaaaaaaaaaaaaaaa7aa732a410007,
   0x2341cc00800600600600a27226200b60a0090060130130232703907a0aaaaaaaaaaaaaaaaa5aa842a410006,
   0x3922cc00900600600926a39038e00b60a00a0070140141501602806a0aaaaaaaaaaaa9aaaa4aa951a410006,
   0x3982da00900600a27e27c39639400b60a00a0080151401401502706a0aaaaaaaaaaaa9aaa94aaa51a410006,
   0x00b09200700700a14400a00900900baaa60a0160130200200301505a0aaaaaaaaaaaa8aaa63aa820aa41006,
   0x00b00609200839839223422e00700baaa60a006003010010020140590aaaaaaaaaaaa8aaa53aa610a72000c,
   0x00b11200900600900900800828800baaa00a0080151311311412618a0aaaaaaaaaaaaaaaaa6aaa52a410003,
   0x00b00400700600500500600719e1e6aaa90a0090060130131401502706a0aaaaaaaaa6aaa83aa941a72000a,
   0x0071f600700700700600700700b00b80a009006013013023261381aaaaaaaaaaaaaaaaaaaa7aa843a410004,
   0x00b0070070070070070060091f638aaaa80a0180150220220322703907a0aaaaaaaaa7aaaa4aaa42aa41001,
   0x3b211000900700700800800800b00b80a009007014014141151281aaaaaaaaaaaaaaaaaaaa6aa952a410003,
   0x00b00700800800700700800a1102d0aaa90a0190160230231501602806a0aaaaaaaaa6aaa93aaa51aa41001,
   0x00b39a00800600700700700a2d400baaa00a0090161321321425906a0aaaaaaaaaaaaaaaaa7aaa63a410002,
   0x39c00600600500500700700700600b30a30a0170240242602703907a0aaaaaaaaaaaaaaaaa5aaa627431006,
   0x00b00f00700600739c00700700600baaa30a3080130200200301505a0aaaaaaaaaaaa8aaa63aa820a741009,
   0x00700600500500500500500300b00b30a0070040210210311516a1aaaaaaaaaaaaaaaaaaa96aa631741000d,
   0x1a200800600600600500500600b00b30a0080050220220321526a0aaaaaaaaaaaaaaaaaaaa8aa7427410008,
   0x17a00800600500500500700700500b30a0090060230230333804a09a0aaaaaaaaaaaaaaaaa6aa8537410007]
def part5_9_21 : List Nat := [0x00700700600600700700700800600b90a60a0160130300300401606a0aaaaaaaaaaaa8aaa73aa830aa41007,
   0x00b007007006006006007007007007aaa30a30a0160230232602703907a0aaaaaaaaa7aaaa4aaa52a741004,
   0x00b006008007007007007006008007aaa60a0070040110110211415a09a0aaaaaaaaa9aaa75aa721a720008,
   0x11838a00700600600600939e00800b60a0080050120120222703907a0aaaaaaaaaaaaaaaaa5aa732a410008,
   0x00b0062460070070070060081f0118aaa60a0080050120120222703907a0aaaaaaaaa7aaa94aa832a720007,
   0x1e811000900700700800800800b00b60a00a007014014151161281aaaaaaaaaaaaaaaaaaaa6aa952a410003,
   0x00b28a3a00080070070071ea1e8274aaa60a0090060130131501602806a0aaaaaaaaa6aaa93aa941a720007,
   0x3a211200900700800800800800900b60a00a0070141411411512719a0aaaaaaaaaaaaaaaaa6aa952a410003,
   0x00b00615a0080060070070083a2282aaa60a00a0070141401401502706a0aaaaaaaaa6aaa83aaa51a720007,
   0x00b00700700700600600800800a00aaaa60a0190160230232702803a07a0aaaaaaaaa7aaaa4aaa52aa41001,
   0x00b005007006005006006006008008aaa90a30a3080330400400501705a0aaaa9aaaa5aaa72aaa40aa53007,
   0x00b00b003005005005005005006006aaaaaa61a0160130200200301505a0aaaa9aaaa5aaa52aa920aa5100d,
   0x00b3a60070050060060060083a400baaa10a1091161311311413804a0aaaaaaaaaaaa8aaaa5aaa52a521104,
   0x00b00b0050060060040040050061b8aaaaaa51a219216032032060070190aaaa5aaaa2aaa81aaa50aa7300a,
   0x3a400600500500500500600500b00b10a10a1171321321423814a1aaaaaaaaaaaaaaaaaaaa8aaa635211107,
   0x0fe1f600700700700600600600b00b60a007005012012022261381aaaaaaaaaaaaaaaaaaaa7aa732a410006,
   0x00b00800600500600600600700800baaa10a1081151311311413804a0aaaaaaaaaaaa8aaaa5aaa52a521105,
   0x0073ae0080053763ac3aa3a828400b90a0090070141301301402707a0aaaaaaaaaaaa9aaa84aa941a410008,
   0x19e11200900600900900800800900b90a00a0080151311311412719a0aaaaaaaaaaaaaaaaa6aaa52a410003,
   0x00739a00800600700700700a3aa00b90a00a0090161321321425a06a0aaaaaaaaaaaaaaaaa7aaa63a410002,
   0x0062e20080060060060090093b000b90a00a00a0171331334804905a0aaaaaaaaaaaa9aaaa6aaa74a410002,
   0x00b00700800800700800900a1123aeaaa90a0190170241401401502807a0aaaaaaaaa6aaa83aaa51aa41001,
   0x00900500400400400400400400b00b00a0070140141421522729a0aaaaaaaaaaaaaaaaaaaa9aa853410000d,
   0x0062c000600600600700800900400b80a0080050120121401502709a0aaaaaaaaaaaa9aaa94aa731a41000b,
   0x00b0051c40070060060070073b21e6aaa80a0080060130131401502807a0aaaaaaaaa6aaa83aa941a720009,
   0x19e2c200900700700800800800900b80a0090060130131411512719a0aaaaaaaaaaaaaaaaa6aa842a410004,
   0x3b23c200900700700800800800b00b60a008006013013141151281aaaaaaaaaaaaaaaaaaaa6aa842a410004,
   0x00b009007006006006007007009006aaa50a50a0250320321601702909a0aaaaaaaaa6aaaa3aaa51a962002,
   0x00b0d200a00a00900700700716a00baaa30a0060030030310411617a0aaaaaaaaaaaaaaaa95aa631a720005,
   0x02200800600500500600700700500b50a20a2070220220500601807a0aaaaaaaaaaaa8aaa93aa9409632008,
   0x00b1b80b100800600600700821c022aaa50a20a2070220220500601807a0aaaaaaaaa5aaa82aaa40a942006,
   0x00b1d23b400900800600800803e354aaa50a2092062060420700801a07a0aaaaaaaaa5aaaa2aaa60a942004]
def part5_9_22 : List Nat := [0x00b3b63b40090060060080090c40dcaaa50a20a2070320320600701907a0aaaaaaaaa5aaa92aaa50a942004,
   0x00b00b0060060070070070080d2016aaaaaa3190150120120400501707a0aaaaaaaaa5aaa72aa830aa51007,
   0x00b3b835213b0070070072043b200baaa60a008005012012150160280aaaaaaaaaaaa6aaa93aa831a720008,
   0x00b00b0030050050040040050053b8aaaaaa61a018015022022160170290aaaa6aaaa3aaa92aaa41aa5100c,
   0x00b0063ba0070060070070083a2007aaa60a0090060131401401502709a0aaaaaaaaa6aaa83aa941a720008,
   0x00b00b0050050050050060060073baaaaaaa90a029026033160160170290aaaa6aaaa3aaa92aaa61aa72006,
   0x0e400700600500500500600600400b30a0080050220220323804a09a0aaaaaaaaaaaaaaaaa6aa742741000a,
   0x00b3bc12a00800700700706418a00baaa20a0070050220220323804a0aaaaaaaaaaaa8aaaa5aa842a620003,
   0x00b3be0aa0080060060090bf192182aaa20a0080060230232602703a09a0aaaaaaaaa7aaaa4aa952a620003,
   0x00b09d0b1006007007007008036092aaa70a50a0250230400400501807a0aaaaaaaaa5aaa72aaa40aa72003,
   0x00b00b00700700803f0c53bc1a4186aaaaaa2190150130300300401707a0aaaaaaaaa5aaa62aa930aa51005,
   0x00b00b0050060060050060060061a6aaaaaa31a019016033260260270390aaaa7aaaa4aaaa3aaa62aa51006,
   0x00b3c016500800700700600811e008aaa40a1081060210210311602909a0aaaaaaaaa6aaa83aa931a831006,
   0x00b006007006006006006007008005aaa60a3080130110110211502809a0aaaaaaaaa6aaa73aa721aa51008,
   0x00b07807a00800700600600832e007aaa40a1071051050410511802a09a0aaaaaaaaa6aaaa3aa951a831005,
   0x00b1ba07a00800700700600811e008aaa40a1081060310310411702a09a0aaaaaaaaa6aaa93aaa41a831005,
   0x00b007008005006006006007009006aaa60a3080230210210311602909a0aaaaaaaaa6aaa83aa931aa52005,
   0x00800700600600600600600600b00b60a309014012012022151281aaaaaaaaaaaaaaaaaaaa6aa732a741004,
   0x00900500400400400400400b00b00b009007014014024262392aaaaaaaaaaaaaaaaaaaaaaaaaa854410000c,
   0x36c00500400400500500500300b00b0090070140141411512817a1aaaaaaaaaaaaaaaaaaaa7aa852410000f,
   0x00b35200800700700700800a3c200baaa70a017015022022150160290aaaaaaaaaaaa6aaa93aaa41aa41002,
   0x00b0053520070070070070083b200baaa70a007005012012140150280aaaaaaaaaaaa6aaa83aa831a720009,
   0x12e00700600500500600600600b00b20a0090070240242622729a0aaaaaaaaaaaaaaaaaaaa9aa9646310005,
   0x00b32a0aa0070060070080090a600baaa20a008006023250250260390aaaaaaaaaaaa7aaaa4aa952a620005,
   0x00b00b0060060060050060070070aaaaaaaa80a0280260432702702803a0aaaa7aaaa4aaaa3aaa72aa72002,
   0x00b00b00600700600500600700732aaaaaaa21a0180160332602602703a0aaaa7aaaa4aaaa3aaa62aa51004,
   0x00b00b0050050050040050050060a2aaaaaa51a319317033050050060190aaaa5aaaa2aaa71aaa50aa8300a,
   0x00b00b00400500400400500600609daaaaaa71a51a035033050050060190aaaa5aaaa2aaa71aaa50aaa3009,
   0x00b00b00500500500500500600609aaaaaaa41a2180240220221601702a0aaaa6aaaa3aaa92aaa41aa72008,
   0x00b0050080080d8007007008062007aaa80a2090050030300300401708a0aaaaaaaaa5aaa62aa730a93000b,
   0x3c41170360e229100700700804600b80a2090050030030410511819a0aaaaaaaaaaaaaaaaa5aa631a620004,
   0x00b0050b20ce0c23c60070083c41dcaaa80a2080040020020400501809a0aaaaaaaaa5aaa72aa620a93000b]
def part5_9_23 : List Nat := [0x00b00800700600600600700700600baaa20a20a1161311311501604a0aaaaaaaaaaaa8aaa93aaa51a632105,
   0x00700a00700600600600600900800b80a1091070130130320424907a0aaaaaaaaaaaaaaaaa6aa842a521004,
   0x00800a00700600600600600900700b70a1071050120120310413807a0aaaaaaaaaaaaaaaa95aa731a521007,
   0x00600800700600600600700800700b90a20a20a1161411411601704a0aaaaaaaaaaaa8aaaa3aaa61a632104,
   0x00b00700700600700700800900a00baaa80a117115021021040050390aaaaaaaaaaaa7aaa72aa930aa52005,
   0x00b00500700600600600600700700baaa70a106104011011030040380aaaaaaaaaaaa7aaa62aa720a83100c,
   0x00b19f00800700700700700800700baaa40a1061040210210400505a0aaaaaaaaaaaa7aaa72aa830a831009,
   0x00b00900800700600600700700800baaa40a1071050220220410515a0aaaaaaaaaaaa9aaa94aa941a831004,
   0x00b00b006006006006006006007105aaaaaa2190160140140423803904a0aaaa8aaaa5aaaa4aaa52aa51004,
   0x00b00b004004004004004005005008aaaaaa90a2270240220220500601a0aaaa5aaaa2aaa71aaa40aa8200d]
def table5_9 : Layer := [part5_9_0, part5_9_1, part5_9_2, part5_9_3, part5_9_4, part5_9_5, part5_9_6, part5_9_7, part5_9_8, part5_9_9, part5_9_10, part5_9_11, part5_9_12, part5_9_13, part5_9_14, part5_9_15, part5_9_16, part5_9_17, part5_9_18, part5_9_19, part5_9_20, part5_9_21, part5_9_22, part5_9_23]
def part5_10_0 : List Nat := [0x00b00400600500600600500600600400baaa60a1060030020020110502906a0aaaaaaaaaaaa9aaa94aa621a830011,
   0x00b00600700600600600600600500b00baaa50a106004003003012161291aaaaaaaaaaaaaaaaaaaa6aa732a83000c,
   0x00b005007008007007005005007008006aaa90a40a2082062060520621a02a07a0aaaaaaaaa6aaaa3aaa71aa5200a,
   0x00b00500700800700500500500700c006aaa90a40a2092070420420521a02a07a0aaaaaaaaa6aaaa3aaa61aa5200a,
   0x00b00600800700700700600700800600baaa50a1070040030030400501805a0aaaaaaaaaaaa8aaa83aa730a830010,
   0x00b00400500600700700600700800500baaa90a2170140120120400501707a0aaaaaaaaaaaa8aaa83aa830aa5100d,
   0x00b00b008009008008005007007009007aaaaaa50a3093073070530900a01a06a0aaaaaaaaa5aaaa2aaa80aa6300a,
   0x00b00b008009008005005007007048007aaaaaa50a30a3080430430800901a06a0aaaaaaaaa5aaaa2aaa70aa6300a,
   0x00b00b006007005005007007007008007aaaaaa70a50a0350330300600701a06a0aaaaaaaaa5aaa92aaa60aa8300a,
   0x00b00b00b005005005008006007008007aaaaaaaaa2280250230200500601a06a0aaaaaaaaa5aaa82aaa50aa8200c,
   0x00b00600800700700700800800800600baaa50a1070040030030110502906a0aaaaaaaaaaaa9aaa94aa731a83000e,
   0x00b00700800800700700700700800600baaa50a20a0050120120400501805a0aaaaaaaaaaaa8aaa83aa940a94100d,
   0x00800900700700700600600500500b00b70a2090060040030130222729a0aaaaaaaaaaaaaaaaaaaa9aa743a62000a,
   0x00600800800800700600600700700b00b90a40a2092072070430531912a1aaaaaaaaaaaaaaaaaaaa6aaa72a842005,
   0x00b00600600700700700700600600b00baaa80a217014012012022161291aaaaaaaaaaaaaaaaaaaa6aa832aa51007,
   0x00504200800700600600500800800700b90a40a2092070320320421802a05a0aaaaaaaaaaaa9aaaa4aaa51a842009,
   0x00601d00800800600600600700700b00b90a40a20a2080330330431812a1aaaaaaaaaaaaaaaaaaaa6aaa62a842005,
   0x00b004006006006005005005006006005aaa90a40a2092070320320421902a07a0aaaaaaaaa6aaaa3aaa51aa5200c,
   0x00500600600600500600500500300b00b70a2090060040040310411816a1aaaaaaaaaaaaaaaaaaaa6aa741a62000f,
   0x00801200700700700600700700600b00b70a20a0070050050320511814a1aaaaaaaaaaaaaaaaaaaa8aa852a62000a,
   0x00808600800700700600600800800b00b70a20a0080060060430535a06a0aaaaaaaaaaaaaaaaaaaa8aa963a620008,
   0x00b00900900700700900800800800700baaa70a50a0250230210410511817a0aaaaaaaaaaaaaaaaa5aaa51aa72004,
   0x00b00800800800700500800800800800baaa50a3093073070430700801a04a0aaaaaaaaaaaa8aaaa3aaa70a953008,
   0x00b01200800800700800700700700b00baaa40a107005004031041151281aaaaaaaaaaaaaaaaaaaa6aa952a831008,
   0x00b00b006007007007007008008012005aaaaaa31a0160140130400501602909a0aaaaaaaaa6aaa93aaa51aa5100a,
   0x00b01604600900900700800900900b00baaa40a208206206033061071191aaaaaaaaaaaaaaaaaaaa5aaa61a842004,
   0x00b00601404a04801800700700700b00baaa70a208005003003041051191aaaaaaaaaaaaaaaaaaaa5aa731a93000b,
   0x00801c00900800800700600700600b00b90a10a0070050040230434915a1aaaaaaaaaaaaaaaaaaaa9aa853a520007,
   0x00b00b00700700700700700700901c00baaaaaa2190160140140420524a05a0aaaaaaaaaaaa9aaaa6aaa52aa51005,
   0x00601200700600600700600600500b00b80a20a006004004031041161491aaaaaaaaaaaaaaaaaaaa6aa741a62000d,
   0x00801e00800700700700600600700b00b80a20a0070050050320421627a0aaaaaaaaaaaaaaaaaaaa8aa852a620009,
   0x02000700600600500400500400b00b00b20a00a0080080350454925a2aaaaaaaaaaaaaaaaaaaaaaaaaaa85631000b]
def part5_10_1 : List Nat := [0x02200800600600500500500500b00b00b20a00a0090090363723824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa95631000a,
   0x00b00800800600700700700800800700baaa70a50a0250230230500601905a0aaaaaaaaaaaa8aaa93aaa50aa72008,
   0x00b00b00700800800805308601e01200baaaaaa2190150130130400500703a0aaaaaaaaaaaa7aaa82aa940aa5100a,
   0x00500600600600600600500500300b00b70a20a0070050310310411816a1aaaaaaaaaaaaaaaaaaaa6aa841a62000f,
   0x00801500700700600600600600500b00b70a20a0080060320320421829a0aaaaaaaaaaaaaaaaaaaa8aa952a62000a,
   0x00706a00700700500500500800800b00b70a20a0090070330330434a05a0aaaaaaaaaaaaaaaaaaaa7aaa63a620009,
   0x00704900800700500500800900900600b70a20a00a0080340343803904a09a0aaaaaaaaaaaaaaaaa6aaa73a620009,
   0x00808400900800500800900a00a00700b70a20a00a0090353703703804a08a0aaaaaaaaaaaaaaaaa6aaa83a620008,
   0x00b00b007007007007006008008008007aaaaaa21a0180160160433803904a08a0aaaaaaaaa8aaaa5aaa73aa51005,
   0x00b00b008008008006008009009017028aaaaaa21a01a0180342602602703a07a0aaaaaaaaa7aaaa4aaa72aa51005,
   0x00b00400600600600700700700800500baaa90a1180140130300300401606a0aaaaaaaaaaaa8aaa73aa930aa5100d,
   0x00b00500800800700700700700700600baaa70a2090060040310310411718a0aaaaaaaaaaaaaaaa95aa841a93000b,
   0x00b00a00800800600600600600b00b00baaa20a009007024024034382aaaaaaaaaaaaaaaaaaaaaaaaaaa64a620006,
   0x00b00b008008008008006008009016007aaaaaa3182162152150520800901a08a0aaaaaaaaa5aaaa2aaa70aa73007,
   0x00b00b00b00400500500600500500602aaaaaaaaaa3291261240210610711a02a0aaaa6aaaa3aaaa2aaa71aa9300c,
   0x00b00800900800600600600700800900baaa70a50a5091341340710811a02a0aaaaaaaaaaaa6aaaa3aaa81aa74005,
   0x00b00500600603800700600500500b00baaa70a2070040020020121612a1aaaaaaaaaaaaaaaaaaa96aa622a93000d,
   0x00b00502a02c00800800600600802e00baaa80a3091061041040410511902a0aaaaaaaaaaaa6aaaa3aa951aa4100b,
   0x00b00503601000700600600500803000baaa80a30a1071050310310411802a0aaaaaaaaaaaa6aaa93aaa41aa4100c,
   0x00b00b00500600500600600600700800baaaaaa51a3180330310310411802a0aaaaaaaaaaaa6aaa93aaa41aa83009,
   0x02e03203400800800700700800800b00b80a30a1071051050420521912a1aaaaaaaaaaaaaaaaaaaa6aa962a731006,
   0x00700800800800700600600700b00b00b80a30a108106106043053192aaaaaaaaaaaaaaaaaaaaaaa8aaa73a731005,
   0x00b00b007007007007006007008032006aaaaaa3191161141140510611902a09a0aaaaaaaaa6aaaa3aaa61aa62007,
   0x00b007008007007009008008008034008aaa90a70a1260240210310601902a08a0aaaaaaaaa6aaaa3aaa61aa83005,
   0x03003303400800700700700800800b00b80a30a1081060320320421812a1aaaaaaaaaaaaaaaaaaaa6aaa52a731006,
   0x00b00700800700600600600700800800baaa80a60a60a1350610610711a02a0aaaaaaaaaaaa6aaaa3aaa71aa84005,
   0x00b00b00700700700700700703503300baaaaaa2191161150410410511902a0aaaaaaaaaaaa6aaaa3aaa51aa62007,
   0x00b00b00b005004004005005005006010aaaaaaaaa80a1371350610610711a02a0aaaa6aaaa3aaaa2aaa71aaa400b,
   0x00b00b00b004004004005005005006036aaaaaaaaa32a1271250510510611a02a0aaaa6aaaa3aaaa2aaa61aa9300d,
   0x00b00800800600700700600600600b00baaa50a3090240220220321712a1aaaaaaaaaaaaaaaaaaaa6aaa42a952006,
   0x00b00b00500600500500500500500702caaaaaa90a70a1361340310710811a02a0aaaa6aaaa3aaaa2aaa81aaa400a,
   0x00b00502a02c00800600600600803800baaa80a30a1071050410410511a02a0aaaaaaaaaaaa6aaaa3aaa51aa4100b]
def part5_10_2 : List Nat := [0x00b00b00500600500500500500600600baaaaaa50a3080330310310411902a0aaaaaaaaaaaa6aaa93aaa41aa6300b,
   0x03a09900700600900700600600b00b00b50a00a008015012022152282aaaaaaaaaaaaaaaaaaaaaaa9aaa63941000a,
   0x03c00900800600700600600900900b00b50a00a00a0170131431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa849410008,
   0x00b00800800600600700700700800700baaa70a50a0250230300300401605a0aaaaaaaaaaaa8aaa73aaa30aa7200a,
   0x00b00700700500600600600700700500baaa40a2090150130131501602907a0aaaaaaaaaaaa9aaaa4aa941a84100c,
   0x00b00700800700600700700700700b00baaa40a20a017015141141151281aaaaaaaaaaaaaaaaaaaa6aaa62a841007,
   0x00b00c00800600700700600600600b00baaa40a209015013013151161291aaaaaaaaaaaaaaaaaaaa6aa942a841008,
   0x00b00b00500600500600600600700c00baaaaaa41a2180240220221601702a0aaaaaaaaaaaa6aaaa3aaa41aa7200a,
   0x00800a00700700700500500600500b00b70a1090060050050330535a16a1aaaaaaaaaaaaaaaaaaaaaaa853a520009,
   0x00b00500700700700700600600700800baaa70a2090060040040420525a06a0aaaaaaaaaaaaaaaaa7aa842a93000a,
   0x00b00b00600700700700700801200600baaaaaa2180150130130400501906a0aaaaaaaaaaaa8aaa83aa940aa5100b,
   0x00b00b005006007005006006007008008aaaaaa51a3190160330500500601905a0aaaa9aaaa5aaa82aaa50aa8300b,
   0x00b03e00700700500700700800800500baaa20a0090070242502502603909a0aaaaaaaaaaaaaaaaa5aaa62a62000c,
   0x00b01704000800600800800800800b00baaa20a009007024251251261381aaaaaaaaaaaaaaaaaaaa7aaa63a620006,
   0x00b00900900800600700700700800800baaa20a00a0090262522522628a09a0aaaaaaaaaaaaaaaaa9aaa84a620005,
   0x00b008008007007006009008009040007aaa80a70a0270260430402702803a09a0aaaaaaaaa7aaaa4aaa72aa72003,
   0x00b00b00800800800600800900901703eaaaaaa21a0190170342602602703a09a0aaaaaaaaa7aaaa4aaa72aa51005,
   0x00b00500800900800700500700703f005aaa90a40a2072052050420800901a09a0aaaaaaaaa5aaaa2aaa60aa5200c,
   0x00801c00800700700600900800700b00b70a10a0070060040240412814a1aaaaaaaaaaaaaaaaaaaa8aa964a520007,
   0x00b00b005006005005007006006008005aaaaaa60a1180240220200400601908a0aaaaaaaaa5aaa72aaa40aa8200d,
   0x00b00b00b004005005005004006007044aaaaaaaaa42a2272252250720a00a01a0aaaa5aaaa2aaaa1aaa90aaa400d,
   0x00b00b00b00400500600400400600701aaaaaaaaaa32a2270230420420800a01a0aaaa5aaaa2aaaa1aaa60aaa400d,
   0x00b00b00600500600600600700701400baaaaaa70a1260230220220500701a0aaaaaaaaaaaa5aaa82aaa40aa8200b,
   0x00b00b00300400500500500500500600baaaaaa71a2170140120120500601a0aaaaaaaaaaaa5aaa82aa930aa61011,
   0x03f01604600900900600800900900b00b90a40a2082062060430810911a1aaaaaaaaaaaaaaaaaaaa5aaa71a842004,
   0x00b00b008007007009006008009046008aaaaaa90a2272250220520800901a08a0aaaaaaaaa5aaaa2aaa70aa94005,
   0x04801d04600900700700800900900b00b90a40a2092070330330710811a1aaaaaaaaaaaaaaaaaaaa5aaa61a842004,
   0x00b00501a00e00900500500708f048005aaa90a40a2082060320320700801a09a0aaaaaaaaa5aaaa2aaa50aa5200b,
   0x00b01d04600900700700800900900b00baaa40a209207033033061071191aaaaaaaaaaaaaaaaaaaa5aaa61a842004,
   0x00b00b00800800800600600804101d007aaaaaa3192172160420420600801a09a0aaaaaaaaa5aaa92aaa60aa73007,
   0x00b00b00b00700400400500500600700eaaaaaaaaa90a2372350320720a00a01a0aaaa5aaaa2aaaa1aaa90aaa500b,
   0x00b00604400e00a00900500800901800baaa90a40a2072052050520900a01a0aaaaaaaaaaaa5aaaa2aaa70aa5200a]
def part5_10_3 : List Nat := [0x00b00601a00e00a00500500808f04800baaa90a40a2082060420420800901a0aaaaaaaaaaaa5aaaa2aaa60aa5200a,
   0x00b00b00700800500500500700704a005aaaaaa60a4090340320320600701a09a0aaaaaaaaa5aaa92aaa50aa7300a,
   0x00800900800700600600600600600b00b70a20a0080060330330434a15a1aaaaaaaaaaaaaaaaaaaa9aa963a620008,
   0x00b00800900700700a00700700700800baaa60a30a0150130110310411616a0aaaaaaaaaaaaaaaa95aa941aa51008,
   0x00b00700700700500600700700700500baaa50a30a3080330500500601806a0aaaaaaaaaaaa8aaa93aaa50a95300a,
   0x00b00b00600700700700700700904c00baaaaaa2190160140310310413904a0aaaaaaaaaaaa8aaa95aaa41aa51008,
   0x00b00b008009008005006007007052006aaaaaa50a3093070430700700801a08a0aaaaaaaaa5aaaa2aaa70aa6300a,
   0x00b04c00800700700700600600600b00baaa20a0070050220220323814a1aaaaaaaaaaaaaaaaaaaa8aa842a62000a,
   0x00b00700800700600600700800800600baaa50a2092070220220500601805a0aaaaaaaaaaaa8aaa93aaa50a94200b,
   0x04e00600500400400400600500300b00b20a00a0080240240341614a18a1aaaaaaaaaaaaaaaaaaaa9aaa64631000e,
   0x00b00600700600600700700700700800baaa80a60a0260240410410513a04a0aaaaaaaaaaaa8aaaa5aaa51aa72006,
   0x00b01d00900800600800700800800700baaa40a3093080330310510611918a0aaaaaaaaaaaaaaaaa5aaa61a853004,
   0x00b00600600600500500500600600400baaa30a0080050220220323804a09a0aaaaaaaaaaaaaaaaa6aa842a72000d,
   0x00b00b00700700700600600800904008eaaaaaa90a0290260430432802903a07a0aaaaaaaaa7aaaa4aaa72aa72003,
   0x00b007007007007007007009008040007aaa90a70a0270250420420502903a09a0aaaaaaaaa7aaaa4aaa62aa72004,
   0x00b00b00600700600600600600804c006aaaaaa31a0180150320320423904a09a0aaaaaaaaa8aaaa5aaa52aa51007,
   0x00b00b00500600600600600705402400baaaaaa41a1171150310310500603a0aaaaaaaaaaaa7aaa82aaa40aa6200b,
   0x00b09700800700900600600600700600baaa30a1081060030230420626a09a0aaaaaaaaaaaaaaaaa7aaa52a731007,
   0x00b00b00700600600800600700801400baaaaaa70a1261240210410600703a0aaaaaaaaaaaa7aaa92aaa50aa83008,
   0x00b02401400700600600700700600b00baaa40a108106022022041051391aaaaaaaaaaaaaaaaaaaa5aaa41a83100a,
   0x00b05400800700600600600600800700baaa40a1091070230230420525a08a0aaaaaaaaaaaaaaaaa7aaa52a831007,
   0x00b00b00700700700600a0080080a4007aaaaaa70a0270250330301601703a09a0aaaaaaaaa7aaaa3aaa61aa72006,
   0x00b00600700600500500600600600500baaa40a1081060220220410515a08a0aaaaaaaaaaaaaaaaa5aaa41a83100c,
   0x00b00800800700700700600800800800baaa70a60a1251241240610800903a0aaaaaaaaaaaa7aaaa2aaa70aa83007,
   0x00b00500600600600600500500500b00baaa50a106003002002012151281aaaaaaaaaaaaaaaaaaa96aa622a83000e,
   0x00b00700700600700700600600500b00baaa40a006004012012022261381aaaaaaaaaaaaaaaaaaaa7aa732a72000c,
   0x00b04a00a00700700700700800800b00baaa60a40a025023023051061191aaaaaaaaaaaaaaaaaaaa5aaa51aa62004,
   0x00b00b00500600500600600700704a007aaaaaa61a4190340320320600701a08a0aaaaaaaaa5aaa92aaa50aa93009,
   0x00501d00800700600700700700600b00b90a30a208207023041041061291aaaaaaaaaaaaaaaaaaaa5aaa51a742008,
   0x00b00b00600700700600700700701d00baaaaaa3192172160320500500703a0aaaaaaaaaaaa7aaa82aaa50aa73009,
   0x00b00700700500600600600700700500baaa60a40a0240220220500601908a0aaaaaaaaaaaa8aaa93aaa40aa6200b,
   0x00b00700700600700700600600600b00baaa50a309014012012022161291aaaaaaaaaaaaaaaaaaaa6aa832a951009]
def part5_10_4 : List Nat := [0x00b00600800700600600600700806b00baaa80a40a4090340420421801903a0aaaaaaaaaaaa7aaaa3aaa61aa63007,
   0x00b00600800700600600800901700700baaa80a0180160230231501602907a0aaaaaaaaaaaa9aaaa4aaa51aa41008,
   0x00b00700900800700700800900900800baaa80a0190170240241511612819a0aaaaaaaaaaaaaaaaa6aaa62aa41003,
   0x00b00700900800700900900900900900baaa80a0190170241411411512718a0aaaaaaaaaaaaaaaaa6aaa62aa41003,
   0x00b00b005007006006006007008058005aaaaaa41a0170150230231601703a09a0aaaaaaaaa7aaaa3aaa51aa5100a,
   0x00b00800800800800800800800800800baaa80a1180150140310310411818a0aaaaaaaaaaaaaaaa95aaa41aa51006,
   0x00b00500700600600600500600700600baaa40a0070050120120222703906a0aaaaaaaaaaaaaaaaa5aa832a72000e,
   0x00b00600800700600800700700700500baaa60a2092070230210410511819a0aaaaaaaaaaaaaaaaa5aaa51a942008,
   0x00b00600800700600600600600600b00baaa50a109106022022032161281aaaaaaaaaaaaaaaaaaaa6aaa42a831009,
   0x00b05a03400800700700700700700b00baaa30a108106022022032161291aaaaaaaaaaaaaaaaaaaa6aaa42a731007,
   0x00b00b004005005005005005006006004aaaaaa51a1181150310310411702908a0aaaaaaaaa6aaa93aaa41aa6200c,
   0x00b00b00700700708407206a01502400baaaaaa2190160140300300401705a0aaaaaaaaaaaa8aaa73aaa30aa5100a,
   0x01b00700600500500400500400b00b00b20a00a0080250250353824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa75631000c,
   0x00b00b00700800700700700700a04c062aaaaaa21a0180160320320423904a08a0aaaaaaaaa8aaaa5aaa52aa51005,
   0x00b00b00800800800600600904701c066aaaaaa21a0190170330332702803a07a0aaaaaaaaa7aaaa4aaa62aa51005,
   0x00b007007007007007007007008040055aaa90a70a0270250420420523a04a08a0aaaaaaaaa8aaaa5aaa62aa72003,
   0x00b05b04000700600600700700700b00baaa20a008006023023261271391aaaaaaaaaaaaaaaaaaaa7aa953a620008,
   0x00b00900800700600600600600600b00baaa20a0090070240242622729a0aaaaaaaaaaaaaaaaaaaa9aaa64a620007,
   0x00b00b00700700700600600800905b00baaaaaa21a0170150320322702803a0aaaaaaaaaaaa7aaaa4aaa52aa51007,
   0x00b02408800700800800700600500b00baaa20a007005021021031151481aaaaaaaaaaaaaaaaaaa96aa831a62000c,
   0x00b01502600700700700700604e00b00baaa20a0080060220220321627a0aaaaaaaaaaaaaaaaaaaa8aa942a620009,
   0x06800800600500500500500500b00b00b20a00a0090250250353824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa75631000a,
   0x05600800600500500500500b00b00b00b20a00a00a026026036383aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa866310009,
   0x00b06a05c00800600600605606804e00baaa20a0090070230230333804a08a0aaaaaaaaaaaaaaaaa6aaa53a620008,
   0x06c00700600400400600600600400b00b20a00a0090250252612713a17a1aaaaaaaaaaaaaaaaaaaa8aaa73631000d,
   0x05e00900700500500600600600b00b00b20a00a00a0260262622723a2aaaaaaaaaaaaaaaaaaaaaaaaaaa846310009,
   0x06e00900700500500500500800b00b00b20a00a00a0270272632739a0aaaaaaaaaaaaaaaaaaaaaaaaaaa956310008,
   0x07000800700500500500900900800b00b20a00a00a0280282648a08a09a0aaaaaaaaaaaaaaaaaaaaaaaaa66310008,
   0x00b00700800700600600800900900700baaa60a01a0170240242702803a07a0aaaaaaaaaaaaaaaaa5aaa62a941006,
   0x00b07210000900600607006e05e06c00baaa20a00a0080240242602703a07a0aaaaaaaaaaaaaaaaa5aaa62a620008,
   0x07400700600400600600600600400b00b20a00a00a0262512512613917a1aaaaaaaaaaaaaaaaaaaa8aaa83631000d,
   0x07600900700500600600600600b00b00b20a00a00a027252252262392aaaaaaaaaaaaaaaaaaaaaaaaaaa946310009]
def part5_10_5 : List Nat := [0x07c00900700500500500507a07800b00b20a00a00a0282532532638a09a0aaaaaaaaaaaaaaaaaaaaaaaaa56310008,
   0x08200800700500500500a08007e00b00b20a00a00a0292542547a07a08a0aaaaaaaaaaaaaaaaaaaaaaaaa66310008,
   0x00b0840fa00900600a08207c07607400baaa20a00a0090252502502603907a0aaaaaaaaaaaaaaaaa5aaa72a620008,
   0x00500700600600600500500500400b00b80a2090050030030131512715a1aaaaaaaaaaaaaaaaaaaa7aa632a62000e,
   0x00b00400500600700700600700800700baaa90a2170140120120221602805a0aaaaaaaaaaaa9aaaa4aa831aa5100b,
   0x00b00b006007007007006006007008007aaaaaa41a2182162160520621a02a06a0aaaaaaaaa6aaaa3aaa71aa73007,
   0x00b00700800700700500500800800600baaa40a2082062060420521902a06a0aaaaaaaaaaaa9aaaa4aaa61a842009,
   0x00b00b006008007006007008008033042aaaaaa41a0190170320400501702906a0aaaaaaaaa6aaaa3aaa61aa72007,
   0x00b00800800700600800700700700600baaa50a30a3080230210410511818a0aaaaaaaaaaaaaaaaa5aaa51a952007,
   0x00b00700700600500500500700700500baaa40a2092070220220321702a06a0aaaaaaaaaaaa9aaaa4aaa41a84200b,
   0x00b08600800700700600600902000700baaa20a0080060060330434905a08a0aaaaaaaaaaaaaaaaa7aa963a620008,
   0x00b00b005006006005005005007007007aaaaaa41a2192170320320421802a06a0aaaaaaaaa6aaaa3aaa51aa73009,
   0x00803500800800700700700600600600b80a20a1080050130130321728a09a0aaaaaaaaaaaaaaaaa8aaa53a631006,
   0x00b00600700700600600600600700800baaa80a60a60a1350510510611a02a0aaaaaaaaaaaa6aaaa3aaa61aa84006,
   0x00b00b00600700700700700603505a00baaaaaa31a1171150310310411702a0aaaaaaaaaaaa6aaa93aaa41aa62008,
   0x00500800700600600500500600600b00b90a2090060040040320421615a0aaaaaaaaaaaaaaaaaaaa8aa742a62000c,
   0x00b00700700600600500500600600b00baaa20a0070050050330434905a0aaaaaaaaaaaaaaaaaaaa7aa853a62000b,
   0x00500700700600800500500600600500b80a20a0070050020320424905a09a0aaaaaaaaaaaaaaaaa7aa852a62000c,
   0x00b00b007007007007007007008009007aaaaaa21a0170150150420524a05a09a0aaaaaaaaa9aaaa6aaa62aa51005,
   0x00b00600700700600500700700700600baaa40a0080060060232602703906a0aaaaaaaaaaaaaaaaa5aa952a72000c,
   0x00b00b007008008008005007008016007aaaaaa41a2172152150420700800a08a0aaaaaaaaa4aaaa1aaa60aa73009,
   0x00500700700600700500700700700500b80a20a0080060030333703804a08a0aaaaaaaaaaaaaaaaa6aa963a62000b,
   0x00b00800800600600700700802608800baaa80a60a0260240400400501704a0aaaaaaaaaaaa8aaa83aaa40aa72008,
   0x00b06200700700500500500801b00500baaa20a0080060230230333804a09a0aaaaaaaaaaaaaaaaa6aa953a62000a,
   0x00b06205500700600600601b01b00600baaa20a0080060220220323804a08a0aaaaaaaaaaaaaaaaa6aa942a62000b,
   0x00b00b00700800700600600800901c050aaaaaa31a0180160330332702803a08a0aaaaaaaaa7aaaa4aaa62aa51006,
   0x00b06608e00800600600900f08c08a00baaa20a0090070230232602703a07a0aaaaaaaaaaaaaaaaa5aaa52a62000a,
   0x00b05000700700500500700801b00500baaa20a0080060230232602703a09a0aaaaaaaaaaaaaaaaa5aa952a62000c,
   0x06400800600500500500500700600b00b20a00a00a0272532532638a09a0aaaaaaaaaaaaaaaaaaaaaaaa95631000a,
   0x00b00b00600600700804906201500500baaaaaa2190150130300300401707a0aaaaaaaaaaaa8aaa73aa930aa5100c,
   0x00b05000700700500500700700700500baaa30a0090060230232602703908a0aaaaaaaaaaaaaaaaa5aa952a72000c,
   0x00b04c04000800700700600700700b00baaa20a0080060230230333814a1aaaaaaaaaaaaaaaaaaaa8aa953a620007]
def part5_10_6 : List Nat := [0x08a00600500400400500500500300b00b20a00a0080240242612713a17a1aaaaaaaaaaaaaaaaaaaa8aaa63631000f,
   0x08c00800600500500500500500b00b00b20a00a0090250252622723a2aaaaaaaaaaaaaaaaaaaaaaaaaaa74631000b,
   0x00f00800600500500500500600b00b00b20a00a00a0260262632739a0aaaaaaaaaaaaaaaaaaaaaaaaaaa85631000a,
   0x00b01c04000800600600800800800b00baaa20a0090070240242612713a1aaaaaaaaaaaaaaaaaaaa7aaa63a620006,
   0x09000800600500500500500500b00b00b20a00a00a026252252262392aaaaaaaaaaaaaaaaaaaaaaaaaaa84631000b,
   0x00b0280d200800500800906409000700baaa20a00a0080242502502603907a0aaaaaaaaaaaaaaaaa5aaa62a62000a,
   0x00b00b00b0070070060080080090400d2aaaaaaaaa02a0280442702702803a07a0aaaaaaaaa7aaaa4aaa82aa72003,
   0x00b00800800700600700700800809200baaa60a40a4090340500500601804a0aaaaaaaaaaaa8aaa93aaa50aa63008,
   0x00b00900800800600600700700700700baaa30a10a1081251252712813a19a0aaaaaaaaaaaaaaaaa7aaa83a731104,
   0x00b00600700600700800700600600500baaa40a0060040030110311412719a0aaaaaaaaaaaaaaaaa6aa742a72000c,
   0x00b00500700600600700700800800500baaa90a0190160231401401502708a0aaaaaaaaaaaa9aaa94aaa51aa4100a,
   0x00b00800700700600600600500600b00baaa30a0080050220220321526a0aaaaaaaaaaaaaaaaaaaa8aa842a72000b,
   0x00b00b00700800800800800800801500baaaaaa21a0160140310310411717a0aaaaaaaaaaaaaaaa95aaa41aa51006,
   0x00b00b00600700700600700800801200baaaaaa31a017016023150150170390aaaaaaaaaaaa7aaa93aaa61aa51009,
   0x00b00b00600600600800700700800600baaaaaa21a2170320300400501705a0aaaaaaaaaaaa8aaa83aaa40aa63009,
   0x00b00400600600500600600500400b00baaa60a007004004021031151491aaaaaaaaaaaaaaaaaaa96aa731a72000f,
   0x00b00500700600600500500700700600baaa50a0080060060230333804a07a0aaaaaaaaaaaaaaaaa6aa953a72000b,
   0x00701700700600500700700700500b00b60a00a0080070242612612915a1aaaaaaaaaaaaaaaaaaaa7aaa63a41000b,
   0x00b00600800700700500700800800700baaa50a0090070070242602703906a0aaaaaaaaaaaaaaaaa5aaa62a72000b,
   0x00b00600700600600700700600500b00baaa60a017014014031041161491aaaaaaaaaaaaaaaaaaaa6aa941aa41009,
   0x00500700600600600600600600500b00b90a30a3090240240410511714a1aaaaaaaaaaaaaaaaaaaa6aaa51a742009,
   0x00b00b00600600600600700700700700baaaaaa31a3180330330500601804a0aaaaaaaaaaaa8aaa93aaa50aa73008,
   0x00b00b005006006005005006007058006aaaaaa51a2192160320320600701907a0aaaaaaaaa5aaa92aaa50aa7300b,
   0x00b00b005006006006006006007033006aaaaaa41a1181160410410511802a08a0aaaaaaaaa6aaaa3aaa51aa62009,
   0x00b00700700700500700700700700500baaa30a00a0070242502502603808a0aaaaaaaaaaaaaaaaa5aaa62a72000c,
   0x00b00b00b007007006007008008009007aaaaaaaaa02a0270442702702803a08a0aaaaaaaaa7aaaa4aaa82aa72004,
   0x00b00b006007007005007008008017007aaaaaa31a01a0170342602602703908a0aaaaaaaaa7aaaa4aaa72aa51007,
   0x00b00700700600600700700700700600baaa40a20a0160141401401502806a0aaaaaaaaaaaa9aaa94aaa51a84100b,
   0x00b00b008007006006007007007007007aaaaaa40a0180260230301501602906a0aaaaaaaaa6aaa93aaa61aa72009,
   0x00b00b006007006005005005007007006aaaaaa40a2092070420420521a02a06a0aaaaaaaaa6aaaa3aaa61aa5200b,
   0x00b04200800600600700700800800600baaa40a20a0170151401401502806a0aaaaaaaaaaaa9aaa94aaa51a84100a,
   0x00b00b00600600700700600700800600baaaaaa2190150130130231602906a0aaaaaaaaaaaa9aaaa4aa941aa5100a]
def part5_10_7 : List Nat := [0x00b00600800700700700600900a00800baaa80a0180160230230332703907a0aaaaaaaaaaaaaaaaa5aaa52aa41006,
   0x00705300900800700500900a02200800b80a20a0090070070343703804a07a0aaaaaaaaaaaaaaaaa6aaa73a620008,
   0x00b00700800800600600800800809200baaa60a30a3080330330600701904a0aaaaaaaaaaaa8aaaa3aaa60aa53008,
   0x00b00b006007007007005007007016007aaaaaa51a2192162160520800901a07a0aaaaaaaaa5aaaa2aaa70aa73009,
   0x00b00700700600600600500700700500baaa40a20a0150130130232703a07a0aaaaaaaaaaaaaaaaa5aa942a84100a,
   0x00b09400800600600600700800800600baaa40a20a0160140141501602906a0aaaaaaaaaaaa9aaaa4aaa51a84100a,
   0x00b09400800600600600700700800600baaa40a20a0150130131501602906a0aaaaaaaaaaaa9aaaa4aa941a84100b,
   0x00b00b005006006006006007007032094aaaaaa41a21a0250230231601702a06a0aaaaaaaaa6aaaa3aaa51aa72009,
   0x00b00200400500500500400500500200baaa80a2080040020020400501809a0aaaaaaaaaaaa8aaa83aa620a930014,
   0x00b00800800800600600800800800700baaa50a30a3080330330600701a05a0aaaaaaaaaaaa8aaaa3aaa60a953008,
   0x00b00b006007007005005007007008008aaaaaa51a31a3180430430700801a05a0aaaa9aaaa5aaaa2aaa70aa84008,
   0x00b00b007008007005005006007008007aaaaaa50a30a3080430430800901a05a0aaaa9aaaa5aaaa2aaa70aa6300b,
   0x00b00b00500600600600600700802500baaaaaa41a0160140220221601703a0aaaaaaaaaaaa7aaaa3aaa41aa5100b,
   0x00b00500700600500500600700700500baaa40a0070050130131401502706a0aaaaaaaaaaaa9aaa94aa841a72000f,
   0x00b0580a400800600600700700700b00baaa40a008006014014151161281aaaaaaaaaaaaaaaaaaaa6aa952a720009,
   0x00b00800800800600900700700800700baaa40a0090070150121421526a08a0aaaaaaaaaaaaaaaaa8aaa63a720007,
   0x00b006008007006006006007008008006aaa90a50a50a0350430431801903a09a0aaaaaaaaa7aaaa3aaa71aa73006,
   0x00b00600700700500700700700700400baaa40a0080060141401401503909a0aaaaaaaaaaaaaaaa94aa951a72000e,
   0x00b00700700700600600500600600b00baaa40a007005013013023261391aaaaaaaaaaaaaaaaaaaa7aa843a72000a,
   0x00b00b00700600600600600600700700baaaaaa60a0260240320320422904a0aaaaaaaaaaaa8aaaa4aaa52aa72006,
   0x00b00b00500600600600600500700700baaaaaa41a0160140220220322804a0aaaaaaaaaaaa8aaaa4aaa42aa5100a,
   0x00b09600800800800800800800800b00baaa60a017015022022032271391aaaaaaaaaaaaaaaaaaaa7aaa42aa41004,
   0x00b0120a400800600700700700700b00baaa40a009007014141141151281aaaaaaaaaaaaaaaaaaaa6aaa52a720009,
   0x00b00b00400500600600600600700700baaaaaa4190150130210210312804a0aaaaaaaaaaaa8aaa84aa931aa5100c,
   0x00b00500700600600700700600700700baaa90a50a0250230310310412904a0aaaaaaaaaaaa8aaa94aaa41aa72008,
   0x00b00600700700500600600600700700baaa70a30a3080330410410512a04a0aaaaaaaaaaaa8aaaa4aaa51aa53008,
   0x00b00700700700600600800800800600baaa50a0190170240242702803a08a0aaaaaaaaaaaaaaaaa5aaa62a941007,
   0x00b02509600700700700700700600b00baaa40a0070050130131511613a1aaaaaaaaaaaaaaaaaaaa6aa842a72000a,
   0x00b00800800700600600600600700700baaa40a0080060140141521627a08a0aaaaaaaaaaaaaaaaa8aa953a720008,
   0x00b00600700700500500700700700400baaa40a0080060140141501603a09a0aaaaaaaaaaaaaaaaa4aa951a72000e,
   0x00b00700800700600600600700800700baaa40a10a1080240240434904a07a0aaaaaaaaaaaaaaaaa6aaa63a831007,
   0x00b05a01f00800600600700700600b00baaa40a1081060320320510613a1aaaaaaaaaaaaaaaaaaaa5aaa51a831009]
def part5_10_8 : List Nat := [0x00b08f00800800600600700700800700baaa40a1091070330330520626a09a0aaaaaaaaaaaaaaaaa7aaa62a831006,
   0x00b00b00700700700600600800801f00baaaaaa80a1271250510510700803a0aaaaaaaaaaaa7aaaa2aaa60aa83007,
   0x00b00b00600700700600600708f05a00baaaaaa41a1171150410410600703a0aaaaaaaaaaaa7aaa92aaa50aa6200a,
   0x00b09801d00800700700700800800b00baaa40a209207023023051061191aaaaaaaaaaaaaaaaaaaa5aaa51a842006,
   0x00b00700800700600600600600700700baaa40a20a2080240240520626a07a0aaaaaaaaaaaaaaaaa7aaa62a842005,
   0x00b00b006007007006006007007098007aaaaaa41a2182160320320600701a08a0aaaaaaaaa5aaa92aaa50aa73009,
   0x00b01208800700600700700600500b00baaa30a0070040040310411614a1aaaaaaaaaaaaaaaaaaaa6aa741a72000c,
   0x00b00600700600700700700800808800baaa90a60a0260230230500601804a0aaaaaaaaaaaa8aaa93aaa50aa72008,
   0x00b05800900800600600700700700600baaa50a20a2070230230510611819a0aaaaaaaaaaaaaaaaa5aaa51a942007,
   0x00b00b00b0060060050050070070a409aaaaaaaaaa02a0270330331701802a05a0aaaa9aaaa6aaaa3aaa61aa72008,
   0x00600800700500500600600600500b00b80a10a10a1161161511612815a1aaaaaaaaaaaaaaaaaaaa7aaa72a521109,
   0x0060e400700500600600600600500b00b80a10a10a1171411411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62a521109,
   0x00b0050a200800500800803c11409e00baaa70a00a0090151401401502705a0aaaaaaaaaaaa9aaa94aaa51a72000c,
   0x00b00400600500600600600500400b00baaa70a008005011011021141481aaaaaaaaaaaaaaaaaaa86aa721a720010,
   0x00500800600500500400400400300b00b70a00a0070130130231435918a1aaaaaaaaaaaaaaaaaaaaaaa843a41000e,
   0x00709900700500500500700600500b00b70a00a0070140140241413816a1aaaaaaaaaaaaaaaaaaaa8aa953a41000b,
   0x00b00600700700700700700600900800baaa90a0190160220220321525a08a0aaaaaaaaaaaaaaaaa7aaa42aa41006,
   0x00b00500700600600600500500600500baaa60a0080050120120221425a08a0aaaaaaaaaaaaaaaaa7aa832a72000d,
   0x03a0a600800600600900700600800b00b70a00a0080150150221522729a0aaaaaaaaaaaaaaaaaaaa9aaa63a410008,
   0x00700a00800600600600600800700b00b70a00a00a0160160262638a09a0aaaaaaaaaaaaaaaaaaaaaaaa75a410007,
   0x00b00505500700600600500703a00700baaa50a0080060130130232703906a0aaaaaaaaaaaaaaaaa5aa942a72000c,
   0x0a80aa00800600600800800800600b00b70a00a0090150151511612815a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000a,
   0x1120e200900700600700700700b00b00b70a00a00a016016152162282aaaaaaaaaaaaaaaaaaaaaaa9aaa73a410007,
   0x03c0b600900700600600600a00a00b00b70a00a00a0170171531637a08a0aaaaaaaaaaaaaaaaaaaaaaaa84a410006,
   0x00800a00800600600500900a00a00b00b70a00a00a0180181546a06a07a0aaaaaaaaaaaaaaaaaaaa9aaa95a410006,
   0x00b0b200800600600500a0b00ae00900baaa00a00a0180181445805906a09a0aaaaaaaaaaaaaaaaa8aaa95a410006,
   0x00b00700700700600600800900900800baaa80a80a0280340341601702905a0aaaaaaaaaaaa9aaaa4aaa71aa62005,
   0x00b0050a000800600600803c1120a800baaa70a00a0080140141501602805a0aaaaaaaaaaaa9aaaa4aaa51a72000c,
   0x00b00509a00700600600703c03a0a800baaa70a00a0070130131501602805a0aaaaaaaaaaaa9aaaa4aa941a72000d,
   0x00b00b005006006006006006007007007aaaaaa80a0280250320320422903a07a0aaaaaaaaa7aaaa4aaa52aa72007,
   0x00b00600700600800800700600900700baaa70a0180150210210311514808a0aaaaaaaaaaaaaaaa96aa931aa41009,
   0x00b00600700700700700600800900800baaa70a01a0170230230333904a07a0aaaaaaaaaaaaaaaaa6aaa53aa41005]
def part5_10_9 : List Nat := [0x00b00700800800700700900900a0aa00baaa70a01a0180240242702803a06a0aaaaaaaaaaaaaaaaa5aaa62aa41005,
   0x00b00700600700600800800900909600baaa90a90a0290351501501602805a0aaaaaaaaaaaa9aaaa4aaa61aa62005,
   0x09e0e400800600900900800800600b00b70a00a00a0161411411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000a,
   0x1140e600900700700700700700900b00b70a00a00a0171421421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a410007,
   0x03c0ea0090070060060060bc0ba00b00b70a00a00a0181431431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa84a410006,
   0x0080d400800600500500a0c20c000900b70a00a00a0191441445905a06a09a0aaaaaaaaaaaaaaaaa8aaa95a410006,
   0x0080d000800600500a00a0c80c600900b70a00a00a01a1455805805906a09a0aaaaaaaaaaaaaaaaa8aaaa5a410006,
   0x00b0d000a0070050ca0ca0ca0ce0cc00baaa00a00a01a1354604604705908a0aaaaaaaaaaaaaaaaa7aaa94a410006,
   0x00b00700800800600800900900900800baaa70a01a0190252602602703906a0aaaaaaaaaaaaaaaaa5aaa72aa41005,
   0x00b00b00500500500600600600700600baaaaaa70a0270240300300401604a0aaaaaaaaaaaa8aaa73aaa30aa7200c,
   0x00500700600500600600600600600500b80a10a10a1171411411512716a09a0aaaaaaaaaaaaaaaaa7aaa62a52110a,
   0x00711000600500500500600500400b00b60a00a0070130130232613816a1aaaaaaaaaaaaaaaaaaaa8aa843a41000d,
   0x00700a00700500500500600500b00b00b70a00a008014014024262382aaaaaaaaaaaaaaaaaaaaaaaaaa954a41000a,
   0x00b00b006007007005007008008017028aaaaaa31a01a0180342602602703906a0aaaaaaaaa7aaaa4aaa72aa51007,
   0x0a80aa00700600600700700700500b00b70a00a0080140141511612815a1aaaaaaaaaaaaaaaaaaaa7aa952a41000b,
   0x03c0b400800600600600600900900b00b60a00a0090160161531637a08a0aaaaaaaaaaaaaaaaaaaaaaaa74a410007,
   0x0070d800800600600500900a00a00800b70a00a00a0170171445805906a09a0aaaaaaaaaaaaaaaaa8aaa85a410007,
   0x00b05811c00800700700700800800b00baaa50a009007014014151161291aaaaaaaaaaaaaaaaaaaa6aaa52a720008,
   0x0070aa00600500500600600600400b00b60a00a0070140141411512716a1aaaaaaaaaaaaaaaaaaaa7aa952a41000d,
   0x03a0a600800600600800600600b00b00b60a00a008015015022162282aaaaaaaaaaaaaaaaaaaaaaa9aaa63a410009,
   0x00b00509a00700600600703c03a00700baaa60a0090060130131501602806a0aaaaaaaaaaaa9aaaa4aa941a72000d,
   0x00b00700700600600a00800800800700baaa70a70a0270330301501602805a0aaaaaaaaaaaa9aaaa4aaa61aa62006,
   0x0070e400700600800800700700500b00b70a00a0090151411411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000b,
   0x03a0e000800600700700700600800b00b70a00a00a0161421421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a410008,
   0x03c0f000800600600600600a00a00b00b60a00a00a0171431431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa84a410007,
   0x00800a00800600500500900a00a00800b60a00a00a0181441445905a06a09a0aaaaaaaaaaaaaaaaa8aaa95a410007,
   0x00b0dc00900600500a0ca0ca0ce00a00baaa00a00a0191354604604705908a0aaaaaaaaaaaaaaaaa7aaa94a410007,
   0x00b0060a200700500700700803a00700baaa50a0090070141401401502705a0aaaaaaaaaaaa9aaa94aaa51a72000d,
   0x0070e400600500700700600600400b00b60a00a0080151311311412616a1aaaaaaaaaaaaaaaaaaaa7aaa52a41000d,
   0x03a0e000800600600600600600700b00b60a00a0090161421421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a410009,
   0x00b0e00080060070070070060da00b00baaa00a0090161321321422628a0aaaaaaaaaaaaaaaaaaaa9aaa63a410008,
   0x00b00b004005005005005006006006005aaaaaa61a0190160230231601702906a0aaaaaaaaa6aaaa3aaa51aa5100d]
def part5_10_10 : List Nat := [0x00b00b00b006006005007007007008042aaaaaaaaa02a0280341601601702905a0aaaa9aaaa6aaaa3aaa71aa72008,
   0x00b00600700700600600800800900800baaa70a01a0170230232702803a06a0aaaaaaaaaaaaaaaaa5aaa52aa41007,
   0x00b00700900800800600900a00a01700baaa80a01a0170170342602703905a0aaaaaaaaaaaa9aaaa5aaa72aa41004,
   0x00b00b00800800700700600a0a609900baaaaaa01a0170230230332703906a0aaaaaaaaaaaaaaaaa5aaa52aa41005,
   0x00b00b00900900700700a0b60e20aa00baaaaaa01a0180240241501602805a0aaaaaaaaaaaa9aaaa4aaa61aa41005,
   0x00b0aa00800600600900800800600b00baaa00a0090150151411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000a,
   0x00b0e200900700600700700700900b00baaa00a00a0160161421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a410007,
   0x0ba00600500500400400400400b00b00b00a00a0190151351455926a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96410000d,
   0x0ac00700500500400400300b00b00b00b00a00a01a01a1461566a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7410000c,
   0x00b0b60090070060060060ac0ba00b00baaa00a00a0170171431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa84a410006,
   0x0ae00700500500400500500400b00b00b00a00a01a01a1465825926a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7410000c,
   0x0b000700500500400400400b00b00b00b00a00a01a01a147583593aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8410000b,
   0x00b0e409600600a00a00900800600b00baaa00a009015131131141261591aaaaaaaaaaaaaaaaaaaa7aaa52a41000a,
   0x0b800600400400400400300200b00b00b00a00a0191341341442648a2aaaaaaaaaaaaaaaaaaaaaaaaaaa85410000f,
   0x00b0e60090070080080070070b800b00baaa00a00a0171321321422628a0aaaaaaaaaaaaaaaaaaaa9aaa63a410007,
   0x0e800600400400400400500500300b00b00a00a0191341341445916a19a1aaaaaaaaaaaaaaaaaaaaaaaa85410000f,
   0x0be00700500400400400500500b00b00b00a00a01a1351351455926a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96410000b,
   0x00b0ea0090070060060060be0be0e800baaa00a00a0181331331435906a09a0aaaaaaaaaaaaaaaaa8aaa74a410006,
   0x0ec00600500400400700700600400b00b00a00a01a1351354714815a18a1aaaaaaaaaaaaaaaaaaaaaaaa95410000e,
   0x0ee00700500400400600600500b00b00b00a00a01a1361364724825a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6410000b,
   0x0c400700600500500400400b00b00b00b00a00a01a137137473483aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7410000a,
   0x00b0d400a0070060060c40c40ee0ec00baaa00a00a0191341344704805a08a0aaaaaaaaaaaaaaaaa7aaa84a410006,
   0x0cc00600500400700700700600400b00b00a00a01a1364614614715918a1aaaaaaaaaaaaaaaaaaaaaaaaa5410000e,
   0x0ce00700500400600600600500b00b00b00a00a01a137462462472592aaaaaaaaaaaaaaaaaaaaaaaaaaaa6410000b,
   0x0ca00700600500400400400b00b00b00b00a00a01a138463463473aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7410000a,
   0x00b00b00a0090070d00d40ea0e60e400baaaaaa01a0190251401401502705a0aaaaaaaaaaaa9aaa94aaa51aa41005,
   0x00b00500600600600600700700800400baaa80a0180150220221501602809a0aaaaaaaaaaaa9aaaa4aaa41aa4100b,
   0x00b00700800800700700800800800800baaa80a0190160230231511612819a0aaaaaaaaaaaaaaaaa6aaa52aa41004,
   0x00b00700600500600600600500500400baaa10a10a1171311311412616a09a0aaaaaaaaaaaaaaaaa7aaa52a52110b,
   0x00b0aa00700600600800700700500b00baaa00a0080140141411512715a1aaaaaaaaaaaaaaaaaaaa7aa952a41000b,
   0x09c00600500400400400300300b00b00b00a00a0180181451556a27a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96410000e,
   0x00b0b400800600600600600a09c00b00baaa00a00a0160161431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa74a410007]
def part5_10_11 : List Nat := [0x00b00b0090080070070090b40170aa00baaaaaa01a0170230231501602805a0aaaaaaaaaaaa9aaaa4aaa51aa41006,
   0x03c0b400800600600600600900900b00b50a00a0090160161431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa749410008,
   0x00b00600800800700700900a0170aa00baaa90a0190160230231501602806a0aaaaaaaaaaaa9aaaa4aaa51aa41007,
   0x0da00500400300300300700400300b00b00a00a0181341341442616a19a1aaaaaaaaaaaaaaaaaaaaaaaa854100010,
   0x00b0f00080060060060060be0ba0da00baaa00a00a0171331331435906a09a0aaaaaaaaaaaaaaaaa8aaa74a410007,
   0x0f200600400400400600600500400b00b00a00a0191351354714815a18a1aaaaaaaaaaaaaaaaaaaaaaaa95410000f,
   0x00b0de0090060050050c40c40ee0f200baaa00a00a0181341344704805a08a0aaaaaaaaaaaaaaaaa7aaa84a410007,
   0x00b00b00900800700a0de0f00e00e400baaaaaa01a0170241401401502705a0aaaaaaaaaaaa9aaa94aaa51aa41006,
   0x00b0f400700500600600600800800600baaa00a00a0161321321425906a09a0aaaaaaaaaaaaaaaaa8aaa63a41000b,
   0x00b00b00800800700700700700900a0f4aaaaaa01a01a0261421421525a06a09a0aaaaaaaaaaaaaa7aaa73aa41002,
   0x00b0f600700500500500800900900700baaa00a00a0171331334704805a08a0aaaaaaaaaaaaaaaaa7aaa74a41000a,
   0x00b00b0080080070070070090090090f6aaaaaa01a01a0271431434804905a08a0aaaaaaaaa9aaaa6aaa84aa41002,
   0x00b00900700500500800800900900700baaa00a00a0181344604604705908a0aaaaaaaaaaaaaaaaa7aaa84a41000a,
   0x0f800800700500700700700600500b00b30a00a00a0262512512613816a1aaaaaaaaaaaaaaaaaaaa8aaa83741000b,
   0x06000900800500600600600600b00b00b30a00a00a027252252262382aaaaaaaaaaaaaaaaaaaaaaaaaaa947410008,
   0x07c00900800600600600600800700b00b30a00a00a0282532532638a09a0aaaaaaaaaaaaaaaaaaaaaaaaa57410007,
   0x00b0fc0fa00900600900a07c0600f800baaa30a00a0090252502502603806a0aaaaaaaaaaaaaaaaa5aaa72a720008,
   0x0fe00800700500500700700600500b00b30a00a0090250252612713916a1aaaaaaaaaaaaaaaaaaaa8aaa73741000b,
   0x05e00900800500500600600600b00b00b30a00a00a026026262272392aaaaaaaaaaaaaaaaaaaaaaaaaaa847410008,
   0x06e00900800600600600600700b00b00b30a00a00a0270272632739a0aaaaaaaaaaaaaaaaaaaaaaaaaaa957410007,
   0x00b10210000900600600a06e05e0fe00baaa30a00a0080240242602703906a0aaaaaaaaaaaaaaaaa5aaa62a720008,
   0x10600700600500500400700500400b00b30a00a0080240240341514a17a1aaaaaaaaaaaaaaaaaaaa9aaa64741000c,
   0x00b10802600700700700700610600700baaa30a0090060220220321526a09a0aaaaaaaaaaaaaaaaa8aa942a720009,
   0x06800800700500500500600500b00b00b30a00a0090250250353824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa757410009,
   0x05600800700500500500500b00b00b00b30a00a00a026026036383aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa867410008,
   0x00b10405c00800600600605606810600baaa30a00a0070230230333804a07a0aaaaaaaaaaaaaaaaa6aaa53a720008,
   0x00b00b00600700708407206a10802400baaaaaa31a017014030030040160490aaaaaaaaaaaa8aaa73aaa30aa5100b,
   0x00b10a00700600700700600500500400baaa30a0080050210210311516a09a0aaaaaaaaaaaaaaaa96aa831a72000e,
   0x00b00b00600700600700700700700810aaaaaaa31a0180150310310411616a09a0aaaaaaaaaaaaa95aaa41aa51008,
   0x00b05005500700600600600701b00700baaa30a0090060220220323804a07a0aaaaaaaaaaaaaaaaa6aa942a72000b,
   0x00b00b006007007007007007008008055aaaaaa90a0290260420420523a04a07a0aaaaaaaaa8aaaa5aaa62aa72004,
   0x00b00b00600700600600600600804c050aaaaaa31a0190160320320423904a07a0aaaaaaaaa8aaaa5aaa52aa51007]
def part5_10_12 : List Nat := [0x10c00700600400400600600500400b00b30a00a0080240242612713916a1aaaaaaaaaaaaaaaaaaaa8aaa63741000d,
   0x08c00800700500500600600500b00b00b30a00a009025025262272392aaaaaaaaaaaaaaaaaaaaaaaaaaa74741000a,
   0x00f00800700500500500500600b00b00b30a00a00a0260262632739a0aaaaaaaaaaaaaaaaaaaaaaaaaaa857410009,
   0x00b10e08e00800600600800f08c10c00baaa30a00a0070230232602703906a0aaaaaaaaaaaaaaaaa5aaa52a72000a,
   0x00b00b00b00700700600600800804008eaaaaaaaaa02a0270430432802903a06a0aaaaaaaaa7aaaa4aaa72aa72004,
   0x00b00b00600700700600600800801c10eaaaaaa31a01a0170330332702803a06a0aaaaaaaaa7aaaa4aaa62aa51007,
   0x09000800700500600600600500b00b00b30a00a00a026252252262382aaaaaaaaaaaaaaaaaaaaaaaaaaa84741000a,
   0x00b0280d200800500700800909000700baaa30a00a0080242502502603806a0aaaaaaaaaaaaaaaaa5aaa62a72000a,
   0x00b00b00b0070070060070080080090d2aaaaaaaaa02a0280442702702803a06a0aaaaaaaaa7aaaa4aaa82aa72004,
   0x00b00500700700700700600900a11000baaa90a0190160220220322703906a0aaaaaaaaaaaaaaaaa5aaa42aa41007,
   0x00b00b005005005005005006007007005aaaaaa80a0280250320321601702909a0aaaaaaaaa6aaaa3aaa51aa7200a,
   0x00602400700600700700600600400b00b80a20a0070050310310411715a1aaaaaaaaaaaaaaaaaaaa6aa841a62000d,
   0x00801500800700700700600600600b00b80a20a0080060320320421728a0aaaaaaaaaaaaaaaaaaaa8aa952a620009,
   0x00706a00800700600600600902000600b80a20a0090070330330434a05a09a0aaaaaaaaaaaaaaaaa7aaa63a620008,
   0x00707200900800500500900a02200700b80a20a00a0080340343803904a08a0aaaaaaaaaaaaaaaaa6aaa73a620008,
   0x00b00b00700700700600700800801700baaaaaa21a0180160332602602703a0aaaaaaaaaaaa7aaaa4aaa62aa51007,
   0x00b00b00600600600700700600709600baaaaaa60a0260240310310412803a0aaaaaaaaaaaa7aaa94aaa41aa72008,
   0x00b03203400800700700600700700b00baaa30a1071051050320421812a1aaaaaaaaaaaaaaaaaaaa6aa952a731007,
   0x00b00800800700700600600600600b00baaa30a1081061060330431829a0aaaaaaaaaaaaaaaaaaaa8aaa63a731006,
   0x00b00b00600700700700600600803200baaaaaa3191161141140410511902a0aaaaaaaaaaaa6aaaa3aaa51aa62008,
   0x00b00700800700600600600600700800baaa70a50a5091341340610711a02a0aaaaaaaaaaaa6aaaa3aaa71aa74006,
   0x00b00b005006006006006007007032007aaaaaa41a2190250230231601702a07a0aaaaaaaaa6aaaa3aaa51aa72009,
   0x00600700600500500600600500400b00b50a00a0080150151511612917a1aaaaaaaaaaaaaaaaaaaa7aaa62941000e,
   0x11201700800600600600600600b00b00b50a00a009016016152162292aaaaaaaaaaaaaaaaaaaaaaa9aaa739410009,
   0x00b0d60a000800600600803c11200600baaa50a0090070140141501602907a0aaaaaaaaaaaa9aaaa4aaa51a72000c,
   0x00600700600500600600600500400b00b50a00a0090161411411512817a1aaaaaaaaaaaaaaaaaaaa7aaa62941000e,
   0x1140e000800600600600600600b00b00b50a00a00a017142142152282aaaaaaaaaaaaaaaaaaaaaaa9aaa739410009,
   0x00b1160a200800500800803c11400600baaa50a00a0080151401401502807a0aaaaaaaaaaaa9aaa94aaa51a72000c,
   0x00b01211800800600800800800800b00baaa50a00a008015141141151281aaaaaaaaaaaaaaaaaaaa6aaa62a720008,
   0x00b00b0060070070060070080081180a2aaaaaa90a0290270341601601702a07a0aaaaaaaaa6aaaa3aaa71aa72006,
   0x00b00b004006006005006007007012006aaaaaa51a0190170241501501602907a0aaaaaaaaa6aaa93aaa61aa5100b,
   0x00b00700700700700700700700700b00baaa60a0170150230231511613a1aaaaaaaaaaaaaaaaaaaa6aaa52aa41006]
def part5_10_13 : List Nat := [0x00b00b00600600600600600700700700baaaaaa60a0260240320321601703a0aaaaaaaaaaaa7aaaa3aaa51aa72009,
   0x00b0070a400700700700600700600b00baaa50a0080060130130232713a1aaaaaaaaaaaaaaaaaaaa7aa943a720009,
   0x00b00700800700600600600600700700baaa50a00a0080151421421526a07a0aaaaaaaaaaaaaaaaa8aaa63a720008,
   0x00b00b0070060060060090070080a400baaaaaa70a0270250320301601702a0aaaaaaaaaaaa6aaaa3aaa51aa72007,
   0x00b00700800700700500700800800500baaa40a2082062060420700801a07a0aaaaaaaaaaaa8aaaa3aaa60a84200b,
   0x00b11a00800700500500700800800500baaa40a2092070320320600701a08a0aaaaaaaaaaaa8aaaa3aaa50a84200b,
   0x00b00b00700800800600600804101d11aaaaaaa41a2192170420420700801a08a0aaaaaaaaa5aaaa2aaa60aa73007,
   0x00b00b006007007006006007008009006aaaaaa41a2192171521521801902a09a0aaaaaaaaa6aaaa3aaa81aa73105,
   0x00b00b00600600700700600600700800baaaaaa2180150130130410514a05a0aaaaaaaaaaaa9aaaa5aa941aa51009,
   0x00b00700700600500500600700700400baaa40a2092070220220500601908a0aaaaaaaaaaaa8aaa93aaa40a84200d,
   0x00b00700700700700600500600600b00baaa40a0070050050230333814a1aaaaaaaaaaaaaaaaaaaa8aa853a720009,
   0x00b00700800700700600700700700b00baaa40a0080060060242612713a1aaaaaaaaaaaaaaaaaaaa7aa963a720008,
   0x00b00b007006006006006007008008006aaaaaa70a0270250250432802903a09a0aaaaaaaaa7aaaa4aaa72aa72005,
   0x00b00b00600600600600600700700500baaaaaa21a2170220220400501706a0aaaaaaaaaaaa8aaa83aaa40aa6200b,
   0x00b00b0060060060060060060070a4007aaaaaa70a0270250320320422903a08a0aaaaaaaaa7aaaa4aaa52aa72006,
   0x00b00b004005005005005005006007005aaaaaa51a0170150220220322803a08a0aaaaaaaaa7aaaa4aaa42aa5100b,
   0x00600700600400400500500500300b00b50a0090070140141411512817a1aaaaaaaaaaaaaaaaaaaa7aa952941000f,
   0x00b0d609a00700600600703c03a00600baaa50a0080060130131501602907a0aaaaaaaaaaaa9aaaa4aa941a72000d,
   0x00b00b008007006006006007008008007aaaaaa60a60a0360430431801902a07a0aaaaaaaaa6aaaa3aaa71aa83006,
   0x00b00b00700700700600600800811c09aaaaaaa80a0280260330331701802a07a0aaaaaaaaa6aaaa3aaa61aa72006,
   0x00b00b0040060060050050070070580d6aaaaaa51a0180160230231601702a07a0aaaaaaaaa6aaaa3aaa51aa5100b,
   0x00600a00700600500900900a00a00b00b90a00a00a0191354704704805a0aaaaaaaaaaaaaaaaaaaa7aaa94a410009,
   0x00b00700800700700700700700700b00baaa50a0190170240242712813a1aaaaaaaaaaaaaaaaaaaa7aaa63a941004,
   0x00b00709600700700700600600600b00baaa50a0070050120120222713a1aaaaaaaaaaaaaaaaaaaa7aa832a72000b,
   0x00700800700600600600600600600b00b60a10a10a1171421421523914a1aaaaaaaaaaaaaaaaaaaa8aaa73a521107,
   0x00b00b00700700600700700700800800baaaaaa11a1191261511511613a04a0aaaaaaaaaaaa8aaaa5aaa72aa52104,
   0x00b00b00400500500600600500600700baaaaaa51a0160140210210312803a0aaaaaaaaaaaa7aaa84aaa31aa5100d,
   0x00b00500700600500600600600700700baaa90a40a4090340410410512a03a0aaaaaaaaaaaa7aaaa4aaa51aa63008,
   0x00b0250a400800700700700700700b00baaa50a008006013013151161291aaaaaaaaaaaaaaaaaaaa6aa942a720009,
   0x00b00b00800700600600600700711e00baaaaaa50a50a0350420421801902a0aaaaaaaaaaaa6aaaa3aaa61aa73007,
   0x00b00b00400600600500500600702500baaaaaa51a0170150220221601702a0aaaaaaaaaaaa6aaaa3aaa41aa5100c,
   0x00b00500700600600600600800900700baaa80a0180150220220322703907a0aaaaaaaaaaaaaaaaa5aaa42aa41008]
def part5_10_14 : List Nat := [0x00b00600700700500500700700700600baaa60a30a3080230230500601804a0aaaaaaaaaaaa8aaa93aaa50aa5200b,
   0x0070aa00700500500700700600500b00b60a00a0080150151511612816a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000c,
   0x11201700800600600700700600b00b00b60a00a009016016152162282aaaaaaaaaaaaaaaaaaaaaaa9aaa73a410008,
   0x00b0060a000800600600803c11200700baaa60a00a0070140141501602806a0aaaaaaaaaaaa9aaaa4aaa51a72000c,
   0x0070e400700500700700700600500b00b60a00a0090161411411512716a1aaaaaaaaaaaaaaaaaaaa7aaa62a41000c,
   0x1140e000800600700700700600800b00b60a00a00a0171421421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a410008,
   0x00b0060a200800500800803c11400700baaa60a00a0080151401401502706a0aaaaaaaaaaaa9aaa94aaa51a72000c,
   0x00b00b00800800700700700700900a00baaaaaa01a0190261421421525a06a0aaaaaaaaaaaaaaaaa7aaa73aa41002,
   0x00b00700700600500500700700700600baaa30a30a0170240242602703907a0aaaaaaaaaaaaaaaaa5aaa62a741009,
   0x00700900600500500500500500b00b00b60a00a007014014024272392aaaaaaaaaaaaaaaaaaaaaaaaaa954a41000b,
   0x00b00b0060060060060060070080a409aaaaaaa90a0290260330331701802a06a0aaaaaaaaa6aaaa3aaa61aa72007,
   0x00b00603300800600700700700700600baaa60a00a0070141411411512719a0aaaaaaaaaaaaaaaaa6aaa52a720009,
   0x00b00800700500600600600600600b00baaa10a10a1171321321423814a1aaaaaaaaaaaaaaaaaaaa8aaa63a521108,
   0x00b00b00700600600600600600800800baaaaaa11a1191261411411513904a0aaaaaaaaaaaa8aaaa5aaa62aa52105,
   0x0060e000700600600600600600600b00b90a00a0090161321321422729a0aaaaaaaaaaaaaaaaaaaa9aaa63a41000a,
   0x0060f000800600600600600a0ba00b00b90a00a00a0171331331435a06a0aaaaaaaaaaaaaaaaaaaa8aaa74a410008,
   0x0060de00700600500500900a00a00b00b90a00a00a0181341344804905a0aaaaaaaaaaaaaaaaaaaa7aaa84a410009,
   0x00b00600800700600800800909900700baaa90a0190170241401401502807a0aaaaaaaaaaaa9aaa94aaa51aa41008,
   0x00600900800600500500800800700b00b90a00a00a0181341344814915a1aaaaaaaaaaaaaaaaaaaa9aaa85a410007,
   0x00b0060a400700700700700700700b00baaa60a008006013013141151281aaaaaaaaaaaaaaaaaaaa6aa942a72000a,
   0x00b00b00b007007008006008008046008aaaaaaaaa2292260220520800901a07a0aaaaaaaaa5aaaa2aaa70aa94006,
   0x00b00b00600700700500500700701d007aaaaaa51a21a2170420420700801a07a0aaaaaaaaa5aaaa2aaa60aa73009,
   0x00b00b00300500500500500500600600baaaaaa61a018015022022160170290aaaaaaaaaaaa6aaaa3aaa41aa5100e,
   0x00b00b00500600600500700700701f006aaaaaa90a0290260331601601702909a0aaaaaaaaa6aaaa3aaa61aa72008,
   0x00b00b00700800700700700700a04c00baaaaaa21a0170150320320423904a0aaaaaaaaaaaa8aaaa5aaa52aa51005,
   0x00b00b00800800800600600904701c050aaaaaa21a0180160330332702803a09a0aaaaaaaaa7aaaa4aaa62aa51005,
   0x00b00b00500600600600600600705a005aaaaaa41a1181160310310411702a09a0aaaaaaaaa6aaa93aaa41aa6200a,
   0x00b0a400800800700700800800800b00baaa70a018016023023151161291aaaaaaaaaaaaaaaaaaaa6aaa52aa41004,
   0x00b00500800812000800600600600500baaa80a2090050030030410511819a0aaaaaaaaaaaaaaaaa5aa731a93000c,
   0x00b00b00900a009008005007008018005aaaaaa40a2082062060520900a01a09a0aaaaaaaaa5aaaa2aaa70aa5200b]
def table5_10 : Layer := [part5_10_0, part5_10_1, part5_10_2, part5_10_3, part5_10_4, part5_10_5, part5_10_6, part5_10_7, part5_10_8, part5_10_9, part5_10_10, part5_10_11, part5_10_12, part5_10_13, part5_10_14]
def part5_11_0 : List Nat := [0x00b00500700800900600600700600600b00baaa90a40a2090050230230511712a1aaaaaaaaaaaaaaaaaaaa6aaa52aa5200c,
   0x00b00b00b00700500500700600800900c006aaaaaaaaa90a2372350320620a00a01a09a0aaaaaaaaa5aaaa2aaa80aaa500c,
   0x00b00b00b00500500500600600600700800baaaaaaaaa80a1371350610610711a02a0aaaaaaaaaaaa6aaaa3aaa71aaa400d,
   0x00b00b00800900900900900800900800b00baaaaaa21a016014014041051061291aaaaaaaaaaaaaaaaaaaa5aaa51aa5100c,
   0x00b00b00700600700800800700800800b00baaaaaa70a1270240220220510711a1aaaaaaaaaaaaaaaaaaaa5aaa51aa8200b,
   0x00b00b00a00a00a00a00800800900a00700baaaaaa3192171161150420510810a18a0aaaaaaaaaaaaaaaaa4aaa71aa73008,
   0x00b00600a00c00a00900600800900900b00baaa90a40a2082062060530910a11a1aaaaaaaaaaaaaaaaaaaa5aaa81aa5200b,
   0x00b00b00b00500600700500500700800e005aaaaaaaaa32a2270230420420800a01a09a0aaaaaaaaa5aaaa2aaa60aaa400e,
   0x00b00700900900800900700a00900900b00baaa80a11a0170150140330512813a1aaaaaaaaaaaaaaaaaaaa7aaa63aa51008,
   0x00b00b00800800800800900700700800b00baaaaaa2190170150150220520727a0aaaaaaaaaaaaaaaaaaaa7aaa62aa5100a,
   0x00600900800700700500500500500b00b00b80a20a00a0080050350454925a2aaaaaaaaaaaaaaaaaaaaaaaaaaa85a62000d,
   0x00700a00900800700500600600600b00b00b80a20a00a0090060363723824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa95a62000c,
   0x00b00b00600700600800800700700600b00baaaaaa21a017015031031041061391aaaaaaaaaaaaaaaaaaaa5aaa41aa5100e,
   0x00b00700700700700700700700700700600baaa80a60a0280260420420521726a09a0aaaaaaaaaaaaaaaaa8aaa62aa72009,
   0x00b00b00700800700500800900a01000800baaaaaa21a01a0180342602602703906a0aaaaaaaaaaaaaaaaa5aaa72aa5100c,
   0x00b00b00b00500500500800600600700800baaaaaaaaa3291261240210610711a02a0aaaaaaaaaaaa6aaaa3aaa71aa9300e,
   0x00b00b00500600500500700600600800900baaaaaa90a70a1361340310710811a02a0aaaaaaaaaaaa6aaaa3aaa81aaa400c,
   0x00b00500800900800700600600700700b00baaa80a30a1071051050420521912a1aaaaaaaaaaaaaaaaaaaa6aaa62aa4100d,
   0x00b00500700800700600600600600600b00baaa80a30a1081060320320421812a1aaaaaaaaaaaaaaaaaaaa6aaa52aa4100e,
   0x00b00600800800800900800800900800b00baaa90a2191170150140220510712a1aaaaaaaaaaaaaaaaaaaa6aaa62aa62009,
   0x00b00700800700800900800800800800b00baaa90a70a1270240220320511812a1aaaaaaaaaaaaaaaaaaaa6aaa62aa83007,
   0x00b00b00b00400500500500500500700700baaaaaaaaa32a1271250510510611a02a0aaaaaaaaaaaa6aaaa3aaa61aa9300f,
   0x00b00500800900800600600600700700b00baaa80a30a1081060420420521a12a1aaaaaaaaaaaaaaaaaaaa6aaa62aa4100d,
   0x00b00600800700500900700600500500b00baaa50a00a0080150120221522729a0aaaaaaaaaaaaaaaaaaaa9aaa63a72000f,
   0x00b00700900800600800500500700700b00baaa50a00a0090160131431536a07a0aaaaaaaaaaaaaaaaaaaa9aaa74a72000d,
   0x00b00b00700700600500700800900900500baaaaaa11a0190170342602602703a09a0aaaaaaaaaaaaaaaaa5aaa72aa5100d,
   0x00b00800800800800700a00900800800b00baaa80a70a0280260430410512813a1aaaaaaaaaaaaaaaaaaaa7aaa73aa72006,
   0x00b00b00500800700700800800800800700baaaaaa41a0190170220400501602905a0aaaaaaaaaaaa9aaaa4aaa61aa7200d,
   0x00b00b00b00500600600600500700800a00baaaaaaaaa42a2272252250720a00a01a0aaaaaaaaaaaa5aaaa2aaa90aaa400e,
   0x00b00b00800800800a00700900900900b00baaaaaa90a2282260230530810911a1aaaaaaaaaaaaaaaaaaaa5aaa81aa94006,
   0x00b00600e00c00a00600600800900900b00baaa90a40a2092070330330710811a1aaaaaaaaaaaaaaaaaaaa5aaa61aa5200b,
   0x00b00b00800900600600600700800800b00baaaaaa60a40a0350330330610711a1aaaaaaaaaaaaaaaaaaaa5aaa61aa7300a]
def part5_11_1 : List Nat := [0x00b00b00800900800900900800800800b00baaaaaa21a0170150320320423914a1aaaaaaaaaaaaaaaaaaaa8aaa52aa51009,
   0x00b00700700600500500400700500300b00baaa20a00a0080240240341614a18a1aaaaaaaaaaaaaaaaaaaa9aaa64a620010,
   0x00b00b00600600600600600900800f00500baaaaaa21a0180160320320402803a07a0aaaaaaaaaaaaaaaaa5aaa52aa5100e,
   0x00b00800a00a00900600700700800800b00baaa70a40a3093080440710710811a1aaaaaaaaaaaaaaaaaaaa5aaa81aa6300a,
   0x00b00700800900700700700600600800600baaa60a30a1090140230230520625a08a0aaaaaaaaaaaaaaaaa7aaa62aa5200b,
   0x00b00d00900800600600600500b00b00b00baaa20a00a00a026026036383aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa86a62000b,
   0x00b00b00600900800700700800900900600baaaaaa41a0180160230230610711919a0aaaaaaaaaaaaaaaaa5aaa61aa5100c,
   0x00b00b00800900800800800900900800b00baaaaaa31a1181160320320410712a1aaaaaaaaaaaaaaaaaaaa5aaa51aa6200a,
   0x00b00b00600700700700700700900900700baaaaaa90a0290270430430533a04a07a0aaaaaaaaaaaaaaaaa6aaa73aa72008,
   0x00b01a01200900600600700700700b00b00baaa20a00a00a026026262272392aaaaaaaaaaaaaaaaaaaaaaaaaaa84a62000b,
   0x00b01001600900600700700700700b00b00baaa30a00a00a027252252262382aaaaaaaaaaaaaaaaaaaaaaaaaaa94a72000b,
   0x00b00b00700700700700700600f00f00600baaaaaa21a0180160320320423904a08a0aaaaaaaaaaaaaaaaa6aaa52aa5100c,
   0x00b00a00900800600500500500700600b00baaa20a00a00a0272532532638a09a0aaaaaaaaaaaaaaaaaaaaaaaa95a62000c,
   0x00b00b00700800700600600900d00f00700baaaaaa21a0190170330332702803a07a0aaaaaaaaaaaaaaaaa5aaa62aa5100c,
   0x00b01800900800600600500600600b00b00baaa20a00a0090250250353824a2aaaaaaaaaaaaaaaaaaaaaaaaaaa75a62000c,
   0x00b00b00700800700600600600d01800700baaaaaa21a0190170330330433904a08a0aaaaaaaaaaaaaaaaa6aaa63aa5100a,
   0x00b01400800700500500700700600400b00baaa20a00a0090250252612713a17a1aaaaaaaaaaaaaaaaaaaa8aaa73a62000f,
   0x00b01e01c00900600600600600800b00b00baaa20a00a00a0270272632739a0aaaaaaaaaaaaaaaaaaaaaaaaaaa95a62000a,
   0x00b02000a00800600600500900900800b00baaa20a00a00a0280282648a08a09a0aaaaaaaaaaaaaaaaaaaaaaaaa6a62000a,
   0x00b00b00900a00900600602001e01a01400baaaaaa21a01a0180340342702803a07a0aaaaaaaaaaaaaaaaa5aaa72aa5100a,
   0x00b02200800700500700700700600400b00baaa20a00a00a0262512512613917a1aaaaaaaaaaaaaaaaaaaa8aaa83a62000f,
   0x00b02401600900600700700700700b00b00baaa20a00a00a027252252262392aaaaaaaaaaaaaaaaaaaaaaaaaaa94a62000b,
   0x02600700600400400400400200200b00b00b20a00a00a02a2552552658a29a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa76310011,
   0x02800700600500400400400300b00b00b00b20a00a00a02a2562562668a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa86310010,
   0x00b02a01c00900600600600602802600b00baaa20a00a00a0282532532638a09a0aaaaaaaaaaaaaaaaaaaaaaaaa5a62000a,
   0x02c00700600500400400300300300b00b00b20a00a00a02a2562567a27a28a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa86310010,
   0x02e00800600500400400300300b00b00b00b20a00a00a02a2572577a37a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9631000f,
   0x00b03000a00800600500500a02e02c00b00baaa20a00a00a0292542547a07a08a0aaaaaaaaaaaaaaaaaaaaaaaaa6a62000a,
   0x00b00b00900a00900600a03002a02402200baaaaaa21a01a0190352602602703a07a0aaaaaaaaaaaaaaaaa5aaa82aa5100a,
   0x00b00b00700800700700600600900900700baaaaaa21a0180160160430534a05a08a0aaaaaaaaaaaaaaaaa7aaa73aa5100a,
   0x00b00600600600600800700700700600b00baaa80a60a0270240210410511714a1aaaaaaaaaaaaaaaaaaaa6aaa51aa7200c,
   0x00b00700700600400400600600500300b00baaa20a00a0080240242612713a17a1aaaaaaaaaaaaaaaaaaaa8aaa63a620011]
def part5_11_2 : List Nat := [0x00b00f00900800500500600600600b00b00baaa20a00a009025025262272392aaaaaaaaaaaaaaaaaaaaaaaaaaa74a62000d,
   0x00b00600800700700600600900a00900700baaa90a60a0270260330331701903a06a0aaaaaaaaaaaaaaaaa5aaa72aa7200a,
   0x00b01000900800500600600600600b00b00baaa20a00a00a026252252262382aaaaaaaaaaaaaaaaaaaaaaaaaaa84a62000d,
   0x00b00600800700600800600600600500b00baaa60a30a3090340310510611814a1aaaaaaaaaaaaaaaaaaaa6aaa61aa5300c,
   0x00b00b00500600600600600700700700600baaaaaa41a21a0250230231601702a06a0aaaaaaaaaaaa9aaaa4aaa51aa7200e,
   0x00b00600700700700900900800700700b00baaa90a60a0270250310310411813a1aaaaaaaaaaaaaaaaaaaa6aaa52aa6200a,
   0x00b00b00700800800800900800800800600baaaaaa41a2181150230220410710a19a0aaaaaaaaaaaaaaaaa4aaa61aa7300a,
   0x00b00b00500600600500500700800800700baaaaaa80a0280260330331701802a05a0aaaaaaaaaaaa9aaaa4aaa61aa7200d,
   0x00b00a00700600500400400400400b00b00baaa00a00a0180181451556a27a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96a41000e,
   0x00b00400700700500600600600600400b00baaa70a00a00a0161411411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62a720011,
   0x00b00b00500600600600600800900900700baaaaaa90a0290270340341701802a05a0aaaaaaaaaaaa9aaaa4aaa71aa7200c,
   0x00b00b00500600600600700800900900700baaaaaa90a0290270341601601702905a0aaaaaaaaaaaa9aaaa4aaa71aa7200c,
   0x00b00b00700700700700900800800800b00baaaaaa70a0280260330310411712a1aaaaaaaaaaaaaaaaaaaa6aaa62aa72009,
   0x00b00b00900900700700a00800700800b00baaaaaa01a0180250250321622829a0aaaaaaaaaaaaaaaaaaaa9aaa73aa41008,
   0x00b00400700700500500600600600400b00baaa70a00a0080140141511612815a1aaaaaaaaaaaaaaaaaaaa7aaa52a720011,
   0x00b00700900800700700900900900700b00baaa70a01a0170240241511612815a1aaaaaaaaaaaaaaaaaaaa7aaa62aa4100a,
   0x00b03200800600600500500400b00b00b00baaa00a00a01a01a1461566a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000c,
   0x00b03400800600600500600600500b00b00baaa00a00a01a01a1465825926a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000c,
   0x00b03600800700600500500500b00b00b00baaa00a00a01a01a147583593aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a41000b,
   0x00b00b00900900700700700a03603400900baaaaaa01a01a0280281545905a06a09a0aaaaaaaaaaaaaaaaa8aaaa5aa41006,
   0x00b00b00900900700700700700a00a00b00baaaaaa01a0190260261531636a07a0aaaaaaaaaaaaaaaaaaaa9aaa84aa41007,
   0x00b00b00a00900700700700703203800b00baaaaaa01a01a0270271531636a07a0aaaaaaaaaaaaaaaaaaaa9aaa94aa41006,
   0x00b01800700500400400400400300b00b00baaa00a00a0191341341442648a2aaaaaaaaaaaaaaaaaaaaaaaaaaa85a41000f,
   0x00703800800600600500500500500b00b00b70a00a00a0190151351455926a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96a41000d,
   0x00703c00800600500500500400b00b00b00b70a00a00a01a1461461566a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000c,
   0x00b03c00a00700500500500600600b00b00baaa00a00a01a1351351455926a2aaaaaaaaaaaaaaaaaaaaaaaaaaa96a41000b,
   0x00704a00800600500500600600500b00b00b70a00a00a01a1461465925a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000c,
   0x00804000800700500500500500b00b00b00b70a00a00a01a1471475935a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a41000b,
   0x00b04000a00700600600600600b00b00b00baaa00a00a01a137137473483aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000a,
   0x00704600800600500600600600500b00b00b70a00a00a01a1475825825926a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000c,
   0x00804400800700500500500500b00b00b00b70a00a00a01a148583583593aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a41000b,
   0x00b04400a00700600600600600b00b00b00baaa00a00a01a138463463473aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7a41000a]
def part5_11_3 : List Nat := [0x00b04200800600500800800800700500b00baaa00a00a01a1364614614715918a1aaaaaaaaaaaaaaaaaaaaaaaaa5a41000e,
   0x00b04600a00700500700700700600b00b00baaa00a00a01a137462462472592aaaaaaaaaaaaaaaaaaaaaaaaaaaa6a41000b,
   0x00b00b04800a00700604404404404604200baaaaaa01a01a02a1454704704805a08a0aaaaaaaaaaaaaaaaa7aaaa4aa41006,
   0x00b00b00b00700700600700800900900700baaaaaaaaa02a0280442702702803a06a0aaaaaaaaaaaaaaaaa5aaa82aa7200a,
   0x00b00b03a00a00700700704004004a03e00baaaaaa01a01a0291441444804905a08a0aaaaaaaaaaaaaaaaa7aaa94aa41006,
   0x00b00b00400500500500500600700700400baaaaaa51a0180160230231601702a07a0aaaaaaaaaaaa9aaaa4aaa51aa51011,
   0x00b00b00900800700700600900a00a00800baaaaaa01a01a0270271545905a06a09a0aaaaaaaaaaaaaaaaa8aaa95aa41007,
   0x00b00900600500400400400800500300b00baaa00a00a0181341341442616a19a1aaaaaaaaaaaaaaaaaaaaaaaa85a410010,
   0x00b00b00a00900700600a04404404600a00baaaaaa01a01a0291454704704805a08a0aaaaaaaaaaaaaaaaa7aaaa4aa41007,
   0x00b00b00a00900700600604004004a00a00baaaaaa01a01a0281441444804905a08a0aaaaaaaaaaaaaaaaa7aaa94aa41007,
   0x00b00b00900900700800800800700900b00baaaaaa01a0190261421421522728a0aaaaaaaaaaaaaaaaaaaa9aaa73aa41008,
   0x00b00b00a00900700700800800800900b00baaaaaa01a01a0260261521622829a0aaaaaaaaaaaaaaaaaaaa9aaa83aa41007,
   0x00b00b00900800700a00a00900900700b00baaaaaa01a0180251411411512715a1aaaaaaaaaaaaaaaaaaaa7aaa62aa4100a,
   0x00b00b00a00900700900900800801800b00baaaaaa01a01a0271421421522728a0aaaaaaaaaaaaaaaaaaaa9aaa73aa41007,
   0x00b04c00700500400400400600500400b00baaa00a00a0191341341445916a19a1aaaaaaaaaaaaaaaaaaaaaaaa85a41000f,
   0x00b00b00a00900700700700703c03c04c00baaaaaa01a01a0281431431535a06a09a0aaaaaaaaaaaaaaaaa8aaa84aa41006,
   0x00b03e00800600500500800800700500b00baaa00a00a01a1351354714815a18a1aaaaaaaaaaaaaaaaaaaaaaaa95a41000e,
   0x00b04a00a00700500500700700600b00b00baaa00a00a01a1361364724825a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6a41000b,
   0x00b00b00900900700700700703c03800900baaaaaa01a01a0271431431535a06a09a0aaaaaaaaaaaaaaaaa8aaa84aa41007,
   0x00b00a00700500400400700700600400b00baaa00a00a0191351354714815a18a1aaaaaaaaaaaaaaaaaaaaaaaa95a41000f,
   0x00b00b00800700600600600600800800600baaaaaa01a01a0261421421525a06a09a0aaaaaaaaaaaaaaaaa8aaa73aa4100b,
   0x00b00b00800700600600600800900900700baaaaaa01a01a0271431434804905a08a0aaaaaaaaaaaaaaaaa7aaa84aa4100a,
   0x00b02204e00800500700700700700500b00baaa30a00a00a0262512512613816a1aaaaaaaaaaaaaaaaaaaa8aaa83a72000e,
   0x00b00b00b00700700600900a01c01604e00baaaaaaaaa02a0290452702702803a06a0aaaaaaaaaaaaaaaaa5aaa92aa72008,
   0x00b00b00700900800600900a02a01002200baaaaaa31a01a0190352602602703906a0aaaaaaaaaaaaaaaaa5aaa82aa5100b,
   0x00b01405000800500500700700700500b00baaa30a00a0090250252612713916a1aaaaaaaaaaaaaaaaaaaa8aaa73a72000e,
   0x00b00b00b00700700600600a01c01205000baaaaaaaaa02a0280440442802903a06a0aaaaaaaaaaaaaaaaa5aaa82aa72008,
   0x00b00b00700900800600600a00d01a01400baaaaaa31a01a0180340342702803a06a0aaaaaaaaaaaaaaaaa5aaa72aa5100b,
   0x00b00b00600700700600600600900f00700baaaaaa31a01a0170330330433904a07a0aaaaaaaaaaaaaaaaa6aaa63aa5100b,
   0x00b00700700700500500500700600400b00baaa30a00a0080240240341514a17a1aaaaaaaaaaaaaaaaaaaa9aaa64a72000f,
   0x00b00b00600700700700700600600700500baaaaaa31a0190160320320421626a09a0aaaaaaaaaaaaaaaaa8aaa52aa5100c,
   0x00b00b00400500500600600500500400300baaaaaa31a0180150310310411616a09a0aaaaaaaaaaaaaaaaa6aaa41aa51011]
def part5_11_4 : List Nat := [0x00b00700700700500500600600600400b00baaa30a00a0080240242612713916a1aaaaaaaaaaaaaaaaaaaa8aaa63a720010,
   0x00b00b00600700600500500800900f00700baaaaaa31a01a0170330332702803a06a0aaaaaaaaaaaaaaaaa5aaa62aa5100d,
   0x00b00400700600600600500600600500b00baaa90a01a0170230230332713916a1aaaaaaaaaaaaaaaaaaaa8aaa53aa4100d,
   0x00b00700900800600600600600600b00b00baaa50a00a009016016152162282aaaaaaaaaaaaaaaaaaaaaaa9aaa73a72000e,
   0x00b00700900800600600600600600500b00baaa50a00a00a0171421421522729a0aaaaaaaaaaaaaaaaaaaa9aaa73a72000e,
   0x00b00b00400500500500600600700700400baaaaaa51a01a0180251501501602907a0aaaaaaaaaaaa9aaaa4aaa61aa51011,
   0x00b00b00600700700700800800800800b00baaaaaa90a02a0280351611611712a1aaaaaaaaaaaaaaaaaaaa6aaa82aa72008,
   0x00b00b00500600600500500700700700400baaaaaa41a2192170420420700801a08a0aaaaaaaaaaaa8aaaa3aaa60aa7300f,
   0x00b00b00700700700700700800800800b00baaaaaa80a0290270340341711812a1aaaaaaaaaaaaaaaaaaaa6aaa72aa72008,
   0x00b00b00800700600600600700700700b00baaaaaa50a50a0360430431811912a1aaaaaaaaaaaaaaaaaaaa6aaa72aa73009,
   0x00b00b00700800700500500600700700500baaaaaa50a30a3090430430810911a19a0aaaaaaaaaaaaaaaaa5aaa71aa6300c]
def table5_11 : Layer := [part5_11_0, part5_11_1, part5_11_2, part5_11_3, part5_11_4]
def part5_12_0 : List Nat := [0x00b00b00b00700700800800700900a00a00b00baaaaaaaaa90a2380340330630a10a11a1aaaaaaaaaaaaaaaaaaaa5aaa91aaa500d,
   0x00b00b00b00600700800600600800900900b00baaaaaaaaa32a2280240430430810a11a1aaaaaaaaaaaaaaaaaaaa5aaa71aaa400f,
   0x00b00b00900a00900600700700700700b00b00baaaaaa21a01a01a036262262272392aaaaaaaaaaaaaaaaaaaaaaaaaaa94aa5100e,
   0x00b00b00b00900800700700800800800b00b00baaaaaaaaa02a02a0460462822923a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa4aa7200b,
   0x00b00b00700800700500500700700600500b00baaaaaa21a01a0190350352712813a16a1aaaaaaaaaaaaaaaaaaaa8aaa83aa51011,
   0x00b00b00b00900800700800800800800b00b00baaaaaaaaa02a02a0472722722823a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa4aa7200b,
   0x00b00b00a00900800700700600800600b00b00baaaaaa01a01a0190340340442724a2aaaaaaaaaaaaaaaaaaaaaaaaaaa85aa4100e,
   0x00b00b00a00c00a00700700800800700b00b00baaaaaa21a01a01a0360362722823a2aaaaaaaaaaaaaaaaaaaaaaaaaaa94aa5100d,
   0x00b00b00b00900800700900800800800700b00baaaaaaaaa02a02a0470432732838a09a0aaaaaaaaaaaaaaaaaaaaaaaaa5aa7200a,
   0x00b00b00a00c00a00700700700700800b00b00baaaaaa21a01a01a0370372732839a0aaaaaaaaaaaaaaaaaaaaaaaaaaaa5aa5100c,
   0x00b00b00900a00900700700600900900800b00baaaaaa21a01a01a0380382748a08a09a0aaaaaaaaaaaaaaaaaaaaaaaaa6aa5100c,
   0x00b00b00700800700500700700700600500b00baaaaaa21a01a01a0362612612713916a1aaaaaaaaaaaaaaaaaaaa8aaa93aa51011,
   0x00b00b00a00e00a00700800800800700b00b00baaaaaa21a01a01a0372622622723a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa4aa5100d,
   0x00b01000700700500400400400200200b00b00baaa20a00a00a02a2552552658a29a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7a620013,
   0x00b01200800700500400400400300b00b00b00baaa20a00a00a02a2562562668a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a620012,
   0x00b00b00a01400a00700700700701201000b00baaaaaa21a01a01a0382632632738a09a0aaaaaaaaaaaaaaaaaaaaaaaaa5aa5100c,
   0x00b01600800700500400400300300300b00b00baaa20a00a00a02a2562567a27a28a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa8a620012,
   0x00b01800900800600400400300300b00b00b00baaa20a00a00a02a2572577a37a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9a620011,
   0x00b00b00900a00900700600600a01801600b00baaaaaa21a01a01a0392642647a07a08a0aaaaaaaaaaaaaaaaaaaaaaaaa6aa5100c,
   0x00b00b00a00900700700600600500b00b00b00baaaaaa01a01a02a02a1561666a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7aa4100c,
   0x00b00b00a00900700700600700700600b00b00baaaaaa01a01a02a02a1565925a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7aa4100c,
   0x00b00b00a00900800800600600600b00b00b00baaaaaa01a01a02a02a1575935a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aa4100b,
   0x00b00b00a00900700700600600600600b00b00baaaaaa01a01a0290251451555a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6aa4100d,
   0x00b00b00b00800800800800800a01e02200900baaaaaaaaa13a13a1492642645a05a06a09a0aaaaaaaaaaaaaaaaa8aaaa5aaa4106,
   0x00b00b01c01c00800700700600800700b00b00baaaaaa01a01a02a1451451555a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6aa4100b,
   0x00b00b00a00900700600600900900800500b00baaaaaa01a01a02a1451454814915a18a1aaaaaaaaaaaaaaaaaaaaaaaaa5aa4100e,
   0x00b00b01e01e00800700700700700b00b00b00baaaaaa01a01a02a147147483493aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7aa4100a,
   0x00b00b00a00900700600900900900800500b00baaaaaa01a01a02a1464714714815a18a1aaaaaaaaaaaaaaaaaaaaaaaaa5aa4100e,
   0x00b00b02002000800700700700700b00b00b00baaaaaa01a01a02a148473473483aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7aa4100a,
   0x00b00b01a01a00800700900900900800b00b00baaaaaa01a01a02a1474724724825a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6aa4100b,
   0x00b00b00b00800800800700a00a01a01a00900baaaaaaaaa13a13a14a2655905905a06a09a0aaaaaaaaaaaaaaaaa8aaaa5aaa4106,
   0x00b00b02202200800700700900900800b00b00baaaaaa01a01a02a1461464824925a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa6aa4100b]
def part5_12_1 : List Nat := [0x00b00b00900800600500500500700600400b00baaaaaa01a01a0291441441545a16a19a1aaaaaaaaaaaaaaaaaaaaaaaa95aa4100f,
   0x00b00b00b00700700600800800800700600b00baaaaaaaaa02a02a0462712712813a16a1aaaaaaaaaaaaaaaaaaaa8aaaa3aa7200e,
   0x00b00b00b00700700600600800800700600b00baaaaaaaaa02a0290450452812913a16a1aaaaaaaaaaaaaaaaaaaa8aaa93aa7200e]
def table5_12 : Layer := [part5_12_0, part5_12_1]
def part5_13_0 : List Nat := [0x00b00b00b00b00900900800800a00a00900b00b00baaaaaaaaaaaa14a14a1661663a23a24a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaa510c,
   0x00b00b00b00b00800800700900900900800b00b00baaaaaaaaaaaa14a14a1673923923a24a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaa510d,
   0x00b00b00700800700600400400400200200b00b00baaaaaa21a01a01a03a2652652758a29a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7aa51015,
   0x00b00b00800900800600500500500300b00b00b00baaaaaa21a01a01a03a2662662768a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aa51014,
   0x00b00b00b00b00900900800800800800800b00b00baaaaaaaaaaaa14a14a1683933933a39a0aaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaa510c,
   0x00b00b00800900800600500500300300300b00b00baaaaaa21a01a01a03a2662667a27a28a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa8aa51014,
   0x00b00b00900a00900700500500300300b00b00b00baaaaaa21a01a01a03a2672677a37a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aa51013,
   0x00b00b00b00a00a00900800a00a00a00900b00b00baaaaaaaaa13a13a14a2675925925a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7aaa410b,
   0x00b00b00b00a00a00900800800800900800b00b00baaaaaaaaa13a13a14a2652652756a27a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7aaa410b,
   0x00b00b00b00a00a00a00800800900900b00b00b00baaaaaaaaa13a13a14a2672675a35a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaa410a,
   0x00b00b00b00a00a00a00800900900900b00b00b00baaaaaaaaa13a13a14a2685935935a3aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaa410a,
   0x00b00b00b00a00a00900800800a00a00900b00b00baaaaaaaaa13a13a14a2662665a25a26a2aaaaaaaaaaaaaaaaaaaaaaaaaaaa7aaa410b]
def table5_13 : Layer := [part5_13_0]
def tables5 : List Layer := [table5_0, table5_1, table5_2, table5_3, table5_4, table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_0_0 : (blockOK 5 0 table5_1) part5_0_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_0 : table5_0.all (blockOK 5 0 table5_1) = true :=
  (verifyList (blockOK 5 0 table5_1) part5_0_0 _ testpart5_0_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_1_0 : (blockOK 5 1 table5_2) part5_1_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_1 : table5_1.all (blockOK 5 1 table5_2) = true :=
  (verifyList (blockOK 5 1 table5_2) part5_1_0 _ testpart5_1_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_2_0 : (blockOK 5 2 table5_3) part5_2_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_2 : table5_2.all (blockOK 5 2 table5_3) = true :=
  (verifyList (blockOK 5 2 table5_3) part5_2_0 _ testpart5_2_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_3_0 : (blockOK 5 3 table5_4) part5_3_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_3 : table5_3.all (blockOK 5 3 table5_4) = true :=
  (verifyList (blockOK 5 3 table5_4) part5_3_0 _ testpart5_3_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_4_0 : (blockOK 5 4 table5_5) part5_4_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_4 : table5_4.all (blockOK 5 4 table5_5) = true :=
  (verifyList (blockOK 5 4 table5_5) part5_4_0 _ testpart5_4_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_5_0 : (blockOK 5 5 table5_6) part5_5_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_5 : table5_5.all (blockOK 5 5 table5_6) = true :=
  (verifyList (blockOK 5 5 table5_6) part5_5_0 _ testpart5_5_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_6_0 : (blockOK 5 6 table5_7) part5_6_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_6_1 : (blockOK 5 6 table5_7) part5_6_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_6_2 : (blockOK 5 6 table5_7) part5_6_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_6 : table5_6.all (blockOK 5 6 table5_7) = true :=
  (verifyList (blockOK 5 6 table5_7) part5_6_0 _ testpart5_6_0 (verifyList (blockOK 5 6 table5_7) part5_6_1 _ testpart5_6_1 (verifyList (blockOK 5 6 table5_7) part5_6_2 _ testpart5_6_2 rfl)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_0 : (blockOK 5 7 table5_8) part5_7_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_1 : (blockOK 5 7 table5_8) part5_7_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_2 : (blockOK 5 7 table5_8) part5_7_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_3 : (blockOK 5 7 table5_8) part5_7_3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_4 : (blockOK 5 7 table5_8) part5_7_4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_5 : (blockOK 5 7 table5_8) part5_7_5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_6 : (blockOK 5 7 table5_8) part5_7_6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_7 : (blockOK 5 7 table5_8) part5_7_7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_7_8 : (blockOK 5 7 table5_8) part5_7_8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_7 : table5_7.all (blockOK 5 7 table5_8) = true :=
  (verifyList (blockOK 5 7 table5_8) part5_7_0 _ testpart5_7_0 (verifyList (blockOK 5 7 table5_8) part5_7_1 _ testpart5_7_1 (verifyList (blockOK 5 7 table5_8) part5_7_2 _ testpart5_7_2 (verifyList (blockOK 5 7 table5_8) part5_7_3 _ testpart5_7_3 (verifyList (blockOK 5 7 table5_8) part5_7_4 _ testpart5_7_4 (verifyList (blockOK 5 7 table5_8) part5_7_5 _ testpart5_7_5 (verifyList (blockOK 5 7 table5_8) part5_7_6 _ testpart5_7_6 (verifyList (blockOK 5 7 table5_8) part5_7_7 _ testpart5_7_7 (verifyList (blockOK 5 7 table5_8) part5_7_8 _ testpart5_7_8 rfl)))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_0 : (blockOK 5 8 table5_9) part5_8_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_1 : (blockOK 5 8 table5_9) part5_8_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_2 : (blockOK 5 8 table5_9) part5_8_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_3 : (blockOK 5 8 table5_9) part5_8_3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_4 : (blockOK 5 8 table5_9) part5_8_4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_5 : (blockOK 5 8 table5_9) part5_8_5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_6 : (blockOK 5 8 table5_9) part5_8_6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_7 : (blockOK 5 8 table5_9) part5_8_7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_8 : (blockOK 5 8 table5_9) part5_8_8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_9 : (blockOK 5 8 table5_9) part5_8_9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_10 : (blockOK 5 8 table5_9) part5_8_10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_11 : (blockOK 5 8 table5_9) part5_8_11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_12 : (blockOK 5 8 table5_9) part5_8_12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_13 : (blockOK 5 8 table5_9) part5_8_13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_14 : (blockOK 5 8 table5_9) part5_8_14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_15 : (blockOK 5 8 table5_9) part5_8_15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_16 : (blockOK 5 8 table5_9) part5_8_16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_17 : (blockOK 5 8 table5_9) part5_8_17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_8_18 : (blockOK 5 8 table5_9) part5_8_18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_8 : table5_8.all (blockOK 5 8 table5_9) = true :=
  (verifyList (blockOK 5 8 table5_9) part5_8_0 _ testpart5_8_0 (verifyList (blockOK 5 8 table5_9) part5_8_1 _ testpart5_8_1 (verifyList (blockOK 5 8 table5_9) part5_8_2 _ testpart5_8_2 (verifyList (blockOK 5 8 table5_9) part5_8_3 _ testpart5_8_3 (verifyList (blockOK 5 8 table5_9) part5_8_4 _ testpart5_8_4 (verifyList (blockOK 5 8 table5_9) part5_8_5 _ testpart5_8_5 (verifyList (blockOK 5 8 table5_9) part5_8_6 _ testpart5_8_6 (verifyList (blockOK 5 8 table5_9) part5_8_7 _ testpart5_8_7 (verifyList (blockOK 5 8 table5_9) part5_8_8 _ testpart5_8_8 (verifyList (blockOK 5 8 table5_9) part5_8_9 _ testpart5_8_9 (verifyList (blockOK 5 8 table5_9) part5_8_10 _ testpart5_8_10 (verifyList (blockOK 5 8 table5_9) part5_8_11 _ testpart5_8_11 (verifyList (blockOK 5 8 table5_9) part5_8_12 _ testpart5_8_12 (verifyList (blockOK 5 8 table5_9) part5_8_13 _ testpart5_8_13 (verifyList (blockOK 5 8 table5_9) part5_8_14 _ testpart5_8_14 (verifyList (blockOK 5 8 table5_9) part5_8_15 _ testpart5_8_15 (verifyList (blockOK 5 8 table5_9) part5_8_16 _ testpart5_8_16 (verifyList (blockOK 5 8 table5_9) part5_8_17 _ testpart5_8_17 (verifyList (blockOK 5 8 table5_9) part5_8_18 _ testpart5_8_18 rfl)))))))))))))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_0 : (blockOK 5 9 table5_10) part5_9_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_1 : (blockOK 5 9 table5_10) part5_9_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_2 : (blockOK 5 9 table5_10) part5_9_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_3 : (blockOK 5 9 table5_10) part5_9_3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_4 : (blockOK 5 9 table5_10) part5_9_4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_5 : (blockOK 5 9 table5_10) part5_9_5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_6 : (blockOK 5 9 table5_10) part5_9_6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_7 : (blockOK 5 9 table5_10) part5_9_7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_8 : (blockOK 5 9 table5_10) part5_9_8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_9 : (blockOK 5 9 table5_10) part5_9_9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_10 : (blockOK 5 9 table5_10) part5_9_10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_11 : (blockOK 5 9 table5_10) part5_9_11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_12 : (blockOK 5 9 table5_10) part5_9_12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_13 : (blockOK 5 9 table5_10) part5_9_13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_14 : (blockOK 5 9 table5_10) part5_9_14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_15 : (blockOK 5 9 table5_10) part5_9_15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_16 : (blockOK 5 9 table5_10) part5_9_16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_17 : (blockOK 5 9 table5_10) part5_9_17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_18 : (blockOK 5 9 table5_10) part5_9_18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_19 : (blockOK 5 9 table5_10) part5_9_19 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_20 : (blockOK 5 9 table5_10) part5_9_20 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_21 : (blockOK 5 9 table5_10) part5_9_21 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_22 : (blockOK 5 9 table5_10) part5_9_22 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_9_23 : (blockOK 5 9 table5_10) part5_9_23 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_9 : table5_9.all (blockOK 5 9 table5_10) = true :=
  (verifyList (blockOK 5 9 table5_10) part5_9_0 _ testpart5_9_0 (verifyList (blockOK 5 9 table5_10) part5_9_1 _ testpart5_9_1 (verifyList (blockOK 5 9 table5_10) part5_9_2 _ testpart5_9_2 (verifyList (blockOK 5 9 table5_10) part5_9_3 _ testpart5_9_3 (verifyList (blockOK 5 9 table5_10) part5_9_4 _ testpart5_9_4 (verifyList (blockOK 5 9 table5_10) part5_9_5 _ testpart5_9_5 (verifyList (blockOK 5 9 table5_10) part5_9_6 _ testpart5_9_6 (verifyList (blockOK 5 9 table5_10) part5_9_7 _ testpart5_9_7 (verifyList (blockOK 5 9 table5_10) part5_9_8 _ testpart5_9_8 (verifyList (blockOK 5 9 table5_10) part5_9_9 _ testpart5_9_9 (verifyList (blockOK 5 9 table5_10) part5_9_10 _ testpart5_9_10 (verifyList (blockOK 5 9 table5_10) part5_9_11 _ testpart5_9_11 (verifyList (blockOK 5 9 table5_10) part5_9_12 _ testpart5_9_12 (verifyList (blockOK 5 9 table5_10) part5_9_13 _ testpart5_9_13 (verifyList (blockOK 5 9 table5_10) part5_9_14 _ testpart5_9_14 (verifyList (blockOK 5 9 table5_10) part5_9_15 _ testpart5_9_15 (verifyList (blockOK 5 9 table5_10) part5_9_16 _ testpart5_9_16 (verifyList (blockOK 5 9 table5_10) part5_9_17 _ testpart5_9_17 (verifyList (blockOK 5 9 table5_10) part5_9_18 _ testpart5_9_18 (verifyList (blockOK 5 9 table5_10) part5_9_19 _ testpart5_9_19 (verifyList (blockOK 5 9 table5_10) part5_9_20 _ testpart5_9_20 (verifyList (blockOK 5 9 table5_10) part5_9_21 _ testpart5_9_21 (verifyList (blockOK 5 9 table5_10) part5_9_22 _ testpart5_9_22 (verifyList (blockOK 5 9 table5_10) part5_9_23 _ testpart5_9_23 rfl))))))))))))))))))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_0 : (blockOK 5 10 table5_11) part5_10_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_1 : (blockOK 5 10 table5_11) part5_10_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_2 : (blockOK 5 10 table5_11) part5_10_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_3 : (blockOK 5 10 table5_11) part5_10_3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_4 : (blockOK 5 10 table5_11) part5_10_4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_5 : (blockOK 5 10 table5_11) part5_10_5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_6 : (blockOK 5 10 table5_11) part5_10_6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_7 : (blockOK 5 10 table5_11) part5_10_7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_8 : (blockOK 5 10 table5_11) part5_10_8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_9 : (blockOK 5 10 table5_11) part5_10_9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_10 : (blockOK 5 10 table5_11) part5_10_10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_11 : (blockOK 5 10 table5_11) part5_10_11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_12 : (blockOK 5 10 table5_11) part5_10_12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_13 : (blockOK 5 10 table5_11) part5_10_13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_10_14 : (blockOK 5 10 table5_11) part5_10_14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_10 : table5_10.all (blockOK 5 10 table5_11) = true :=
  (verifyList (blockOK 5 10 table5_11) part5_10_0 _ testpart5_10_0 (verifyList (blockOK 5 10 table5_11) part5_10_1 _ testpart5_10_1 (verifyList (blockOK 5 10 table5_11) part5_10_2 _ testpart5_10_2 (verifyList (blockOK 5 10 table5_11) part5_10_3 _ testpart5_10_3 (verifyList (blockOK 5 10 table5_11) part5_10_4 _ testpart5_10_4 (verifyList (blockOK 5 10 table5_11) part5_10_5 _ testpart5_10_5 (verifyList (blockOK 5 10 table5_11) part5_10_6 _ testpart5_10_6 (verifyList (blockOK 5 10 table5_11) part5_10_7 _ testpart5_10_7 (verifyList (blockOK 5 10 table5_11) part5_10_8 _ testpart5_10_8 (verifyList (blockOK 5 10 table5_11) part5_10_9 _ testpart5_10_9 (verifyList (blockOK 5 10 table5_11) part5_10_10 _ testpart5_10_10 (verifyList (blockOK 5 10 table5_11) part5_10_11 _ testpart5_10_11 (verifyList (blockOK 5 10 table5_11) part5_10_12 _ testpart5_10_12 (verifyList (blockOK 5 10 table5_11) part5_10_13 _ testpart5_10_13 (verifyList (blockOK 5 10 table5_11) part5_10_14 _ testpart5_10_14 rfl)))))))))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_11_0 : (blockOK 5 11 table5_12) part5_11_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_11_1 : (blockOK 5 11 table5_12) part5_11_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_11_2 : (blockOK 5 11 table5_12) part5_11_2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_11_3 : (blockOK 5 11 table5_12) part5_11_3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_11_4 : (blockOK 5 11 table5_12) part5_11_4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_11 : table5_11.all (blockOK 5 11 table5_12) = true :=
  (verifyList (blockOK 5 11 table5_12) part5_11_0 _ testpart5_11_0 (verifyList (blockOK 5 11 table5_12) part5_11_1 _ testpart5_11_1 (verifyList (blockOK 5 11 table5_12) part5_11_2 _ testpart5_11_2 (verifyList (blockOK 5 11 table5_12) part5_11_3 _ testpart5_11_3 (verifyList (blockOK 5 11 table5_12) part5_11_4 _ testpart5_11_4 rfl)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_12_0 : (blockOK 5 12 table5_13) part5_12_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_12_1 : (blockOK 5 12 table5_13) part5_12_1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_12 : table5_12.all (blockOK 5 12 table5_13) = true :=
  (verifyList (blockOK 5 12 table5_13) part5_12_0 _ testpart5_12_0 (verifyList (blockOK 5 12 table5_13) part5_12_1 _ testpart5_12_1 rfl))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem testpart5_13_0 : (blockOK 5 13 []) part5_13_0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem donetable5_13 : table5_13.all (blockOK 5 13 []) = true :=
  (verifyList (blockOK 5 13 []) part5_13_0 _ testpart5_13_0 rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem all5 : auditFrom 5 0 tables5 = true :=
  (verifyStep 5 0 table5_0 [table5_1, table5_2, table5_3, table5_4, table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_0
  (verifyStep 5 1 table5_1 [table5_2, table5_3, table5_4, table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_1
  (verifyStep 5 2 table5_2 [table5_3, table5_4, table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_2
  (verifyStep 5 3 table5_3 [table5_4, table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_3
  (verifyStep 5 4 table5_4 [table5_5, table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_4
  (verifyStep 5 5 table5_5 [table5_6, table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_5
  (verifyStep 5 6 table5_6 [table5_7, table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_6
  (verifyStep 5 7 table5_7 [table5_8, table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_7
  (verifyStep 5 8 table5_8 [table5_9, table5_10, table5_11, table5_12, table5_13] rfl donetable5_8
  (verifyStep 5 9 table5_9 [table5_10, table5_11, table5_12, table5_13] rfl donetable5_9
  (verifyStep 5 10 table5_10 [table5_11, table5_12, table5_13] rfl donetable5_10
  (verifyStep 5 11 table5_11 [table5_12, table5_13] rfl donetable5_11
  (verifyStep 5 12 table5_12 [table5_13] rfl donetable5_12
  (verifyStep 5 13 table5_13 [] rfl donetable5_13
  rfl))))))))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checked5 : audit 5 tables5 = true := by
  unfold audit
  change (true && auditFrom 5 0 tables5) = true
  rw [all5]
  rfl
end A079104

open A079104 in
theorem OMA.solution : OMA.R_oeis_a079104_R1_H2_R1.H1 := by
  intro n σ S ha hb q M deg chains _ _
  obtain ⟨sz,choice,eq⟩ := sizes S.card ha hb
  have d : DataOK M S σ q := by
    refine ⟨σ.injective, ?_, chains, ?_⟩
    · intro x hx
      rw [eq]
      exact deg x hx
    · intro A sub fourA mono
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨sub,fourA⟩,mono⟩
  rcases choice with e | e
  · exact bound d sz tables4 (by change audit ((S.card-1)/3) tables4 = true; rw [e]; exact checked4)
  · exact bound d sz tables5 (by change audit ((S.card-1)/3) tables5 = true; rw [e]; exact checked5)
