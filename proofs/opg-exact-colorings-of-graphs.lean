import OMAStatements.S_opg_exact_colorings_of_graphs
import Mathlib

-- A proof of Erickson's conjecture on exact colorings of graphs
-- Credit: @Valdemar1703
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Exact colorings by induction on a finite palette

The diagonal of a finite core gives the colors to an infinite monochromatic
tail. The tail has color none. Thus a core using U other colors and avoiding
V on every restriction refutes P (U+1) (V+1). Disjoint unions add the two
counts, which lets us strip off a whole rainbow clique and recurse.

Write T(j) = j(j+1)/2. Express the two counts as
  U = T(n) - p = n.choose 2 + u,
  V = T(k) - q = k.choose 2 + v,
where 1 ≤ u ≤ n and 1 ≤ v ≤ k. Link colors, cyclic sums, two-vertex
groups, paths and a special vertex handle the elementary ranges. In
particular, the gap left by recursion satisfies u-v ≥ k-1. Placing the
two-vertex groups in columns gives a second separation bound. Sparse
four-sets treat the unbounded range.

The proof of all_cores isolates three construction lemmas. Below, we
prove H1 by a chain of four-vertex windows at the two smallest target
deficits, H2 by periodic labels and H3 by several layers of random
permutations. For the last two designs the restrictive count is
needed on sets of just one size. The final theorem combines all parts.
The induction and case split were also proposed separately as R3 at
https://github.com/lefttosolve2/open-math-agents/pull/371455

Infinite Ramsey lemmas from @Air-crypto. Sparse four-set estimates and
repainting from @treybeathard-jpg. Both groups of lemmas are credited
inline. See also Žarko Ranđelović, https://arxiv.org/abs/2512.04233 and
the project notes of @DTitovAI, @brennanmceachran, @samuelkahessay,
@Ho2ru and @Cameron-Lyons on finite cores and triangular deficits.
-/

-- Credit: @Air-crypto (the following three lemmas in R2)
open Filter
open scoped Sym2
namespace EricksonCore

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L23-L56 (via LTS Wiki)
lemma stableTail {c : ℕ} (col : Sym2 ℕ → Fin c) (A : Finset ℕ) :
    ∃ (d : Fin c) (label : ℕ → Fin c) (T : Set ℕ), T.Infinite ∧ Disjoint (A : Set ℕ) T ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x, y) = d) ∧
      (∀ x ∈ A, ∀ y ∈ T, col s(x, y) = label x) := by
  classical
  have hrow (x : ℕ) : ∃ k : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, col s(x,y) = k :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose label hlabel using hrow
  obtain ⟨d, hd⟩ : ∃ d : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, label y = d :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  let P (y : ℕ) := label y = d ∧ y ∉ A ∧ ∀ x ∈ A, col s(x,y) = label x
  have hP : ∀ᶠ y in (hyperfilter ℕ).toFilter, P y :=
    hd.and ((show ∀ᶠ y in (hyperfilter ℕ).toFilter, y ∉ A from A.finite_toSet.compl_mem_hyperfilter).and
      ((eventually_all_finset A).mpr (fun x _ => hlabel x)))
  have hNext (B : Finset ℕ) (hB : ∀ x ∈ B, P x) :
      ∃ y, P y ∧ ∀ x ∈ B, x < y ∧ col s(x,y) = d := by
    have ev (x : ℕ) (hx : x ∈ B) :
        ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y ∧ col s(x,y) = d :=
      (show ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y from
        Nat.hyperfilter_le_atTop (eventually_gt_atTop x)).and
        ((hB x hx).1 ▸ hlabel x)
    exact (hP.and ((eventually_all_finset B).mpr ev)).exists
  obtain ⟨f, hf, hrel⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => x < y ∧ col s(x,y) = d) hNext
  have hmono : StrictMono f := fun _ _ hij => (hrel _ _ hij).1
  refine ⟨d, label, Set.range f, Set.infinite_range_of_injective hmono.injective, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hx ⟨i, hi⟩ => (hf i).2.1 (hi ▸ hx))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg f h)) with hij | hji
    · exact (hrel _ _ hij).2
    · rw [Sym2.eq_swap]
      exact (hrel _ _ hji).2
  · rintro x hx _ ⟨i,rfl⟩
    exact (hf i).2.2 x hx


/-- A finite set adjoined to a stabilized infinite set sees the marked-base, cross,
and internal colours. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L61-L82 (via LTS Wiki)
lemma colors_union {c : ℕ} (col : Sym2 ℕ → Fin c) (T : Set ℕ) (A : Set ℕ)
    (d : Fin c) (lab : ℕ → Fin c) (hT : T.Infinite) (hdis : Disjoint A T)
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x,y) = d)
    (hcross : ∀ x ∈ A, ∀ y ∈ T, col s(x,y) = lab x) :
    {k | ∃ x ∈ A ∪ T, ∃ y ∈ A ∪ T, x ≠ y ∧ col s(x,y) = k} =
      ({d} : Set (Fin c)) ∪ (lab '' A) ∪ {k | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ col s(x,y) = k} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    rcases hx with hxa | hxt <;> rcases hy with hya | hyt
    · exact Or.inr ⟨x, hxa, y, hya, hne, rfl⟩
    · exact Or.inl (Or.inr ⟨x,hxa,(hcross x hxa y hyt).symm⟩)
    · exact Or.inl (Or.inr ⟨y,hya,by rw [Sym2.eq_swap, hcross y hya x hxt]⟩)
    · exact Or.inl (Or.inl (hmono x hxt y hyt hne))
  · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, y, hy, hne, hcol⟩)
    · obtain ⟨x, hx⟩ := hT.nonempty
      obtain ⟨y,hy,hyx⟩ := hT.nontrivial.exists_ne x
      exact ⟨x,Or.inr hx,y,Or.inr hy,Ne.symm hyx,hmono x hx y hy (Ne.symm hyx)⟩
    · obtain ⟨y,hy⟩ := hT.nonempty
      exact ⟨x,Or.inl hx,y,Or.inr hy,fun e => Set.disjoint_left.mp hdis hx (e ▸ hy),hcross x hx y hy⟩
    · exact ⟨x,Or.inl hx,y,Or.inl hy,hne,hcol⟩


open OMA.S_opg_exact_colorings_of_graphs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L87-L132 (via LTS Wiki)
lemma twoColorsFromTail {c : ℕ} (hc : 2 ≤ c) : P c 2 := by
  classical
  intro col hcol
  choose x hx y hy hne hedge using (fun k : Fin c => show k ∈ colorsOn col Set.univ by rw [hcol]; trivial)
  let A : Finset ℕ := Finset.univ.image x ∪ Finset.univ.image y
  obtain ⟨d, lab, T, hT, hd, hm, hl⟩ := stableTail col A
  have hsub (B : Set ℕ) (hB : B ⊆ A) :
      colorsOn col (B ∪ T) = ({d} : Set (Fin c)) ∪ lab '' B ∪ colorsOn col B :=
    colors_union col T B d lab hT (hd.mono_left hB) hm (fun z h => hl z (hB h))
  have one_pair (k : Fin c) (hk : k ≠ d) :
      ({d,k} : Set (Fin c)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hk]), Set.ncard_singleton]
  by_cases h : ∃ z ∈ A, lab z ≠ d
  · obtain ⟨z,hz,hne⟩ := h
    refine ⟨{z} ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub {z} (Set.singleton_subset_iff.mpr hz)]
    have he : colorsOn col {z} = ∅ := by simp [colorsOn]
    simpa [he, Set.union_comm ({d} : Set (Fin c))] using one_pair (lab z) hne
  · push Not at h
    obtain ⟨k,hk⟩ : ∃ k : Fin c, k ≠ d := by
      let : Nontrivial (Fin c) := Fin.nontrivial_iff_two_le.mpr hc
      exact exists_ne d
    have hxA : x k ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hyA : y k ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    let B : Set ℕ := {x k,y k}
    have hBA : B ⊆ A := by
      intro z hz
      simp [B] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcolB : colorsOn col B = {k} := by
      ext u
      simp only [colorsOn, Set.mem_ofPred_eq, B, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu | hu, v, hv | hv, huv, he⟩ <;> subst u <;> subst v
        · exact (huv rfl).elim
        · exact he.symm.trans (hedge k)
        · rw [Sym2.eq_swap, hedge k] at he
          exact he.symm
        · exact (huv rfl).elim
      · intro heq
        subst u
        exact ⟨x k, Or.inl rfl, y k, Or.inr rfl, hne k, hedge k⟩
    have hlB : lab '' B = {d} := by simp [B, Set.image_insert_eq, h _ hxA, h _ hyA]
    refine ⟨B ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub B hBA, hcolB, hlB, Set.union_self]
    simpa [Set.union_comm ({d} : Set (Fin c))] using one_pair k hk

open Finset

section Core

variable {X Y A B : Type} [DecidableEq A] [DecidableEq B]

lemma palette_mem (f : Sym2 X → Option A) (S : Finset X) (a : A) :
    a ∈ eraseNone (S.sym2.image f) ↔ ∃ x ∈ S, ∃ y ∈ S, f s(x,y) = some a := by
  rw [mem_eraseNone, mem_image]
  constructor
  · rintro ⟨e, he, hf⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp he
      exact ⟨x, hx, y, hy, hf⟩
  · rintro ⟨x, hx, y, hy, hf⟩
    exact ⟨s(x,y), mk_mem_sym2_iff.mpr ⟨hx,hy⟩, hf⟩

lemma palette_mono (f : Sym2 X → Option A) {S T : Finset X} (h : S ⊆ T) :
    eraseNone (S.sym2.image f) ⊆ eraseNone (T.sym2.image f) :=
  eraseNone.monotone (image_mono f (sym2_mono h))

lemma palette_bound (f : Sym2 X → Option A) (S : Finset X) :
    (eraseNone (S.sym2.image f)).card ≤ (S.card+1).choose 2 := by
  rw [← card_sym2]
  exact (card_eraseNone_le _).trans card_image_le

/-- Two cores can be juxtaposed without introducing any further color.
The sum works for every selected set, without an endpoint condition. -/
lemma direct_sum (f : Sym2 X → Option A) (g : Sym2 Y → Option B) :
    ∃ h : Sym2 (X ⊕ Y) → Option (A ⊕ B), ∀ S : Finset (X ⊕ Y),
      (eraseNone (S.sym2.image h)).card =
        (eraseNone (S.toLeft.sym2.image f)).card +
        (eraseNone (S.toRight.sym2.image g)).card := by
  let t : X ⊕ Y → X ⊕ Y → Option (A ⊕ B)
    | .inl x, .inl y => (f s(x,y)).map Sum.inl
    | .inr x, .inr y => (g s(x,y)).map Sum.inr
    | _, _ => none
  have ht (x y) : t x y = t y x := by
    cases x <;> cases y <;> simp only [t, Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  suffices eraseNone (S.sym2.image h) =
      (eraseNone (S.toLeft.sym2.image f)).disjSum (eraseNone (S.toRight.sym2.image g)) by
    rw [this, card_disjSum]
  ext c
  cases c with
  | inl a =>
    rw [mem_disjSum, palette_mem]
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
      exists_eq_right, palette_mem, mem_toLeft]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      cases x <;> cases y <;> simp [h, t] at he
      exact ⟨_,hx,_,hy,he⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨_,hx,_,hy,by simp [h, t, he]⟩
  | inr b =>
    rw [mem_disjSum, palette_mem]
    simp only [Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
      exists_eq_right, palette_mem, mem_toRight]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      cases x <;> cases y <;> simp [h, t] at he
      exact ⟨_,hx,_,hy,he⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨_,hx,_,hy,by simp [h, t, he]⟩

/-- No positive colors are charged between different components. The
first component in this lemma has spectrum consisting of triangular numbers. -/
lemma remove_triangle {u v n k : ℕ} (hkv : v < k) (hu : u < v+k-1)
    (ih : ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ v) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨Y, B, iY, dB, g, hg, hav⟩ := ih
  classical
  let f : Sym2 (Fin (n-1)) → Option (Sym2 (Fin (n-1))) := some
  obtain ⟨h,hh⟩ := direct_sum f g
  have hr (S : Finset (Fin (n-1))) :
      (eraseNone (S.sym2.image f)).card = (S.card+1).choose 2 := by
    simp [f, card_sym2]
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [hh, toLeft_univ, toRight_univ, hr, card_univ, Fintype.card_fin, hg]
    cases n with
    | zero => rfl
    | succ n => rfl
  · intro S eq
    rw [hh, hr] at eq
    have le := card_le_card (palette_mono g (subset_univ S.toRight))
    rw [hg] at le
    rcases lt_trichotomy (S.toLeft.card+1) k with hlt | he | hgt
    · have h₀ := Nat.choose_le_choose 2 (show S.toLeft.card+1 ≤ k-1 by omega)
      have h₁ : k.choose 2 = k-1 + (k-1).choose 2 := by
        simpa [Nat.choose_one_right, Nat.sub_add_cancel (show 1 ≤ k by omega)] using
          Nat.choose_succ_succ (k-1) 1
      omega
    · rw [he] at eq
      exact hav _ (Nat.add_left_cancel eq)
    · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ S.toLeft.card+1 by omega)
      have h₁ : (k+1).choose 2 = k + k.choose 2 := by
        simpa using Nat.choose_succ_succ k 1
      omega

/-- The diagonal stores the color of links to an infinite monochromatic
tail. Every infinite set witnesses that color at each of its core vertices. -/
lemma expand_core {U V : ℕ} (H : ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V) :
    ¬ P (U+1) (V+1) := by
  obtain ⟨X,A,iX,dA,f,hU,hV⟩ := H
  classical
  let L (S : Finset X) := insertNone (eraseNone (S.sym2.image f))
  let C := L univ
  have hc : C.card = U+1 := by simp only [C, L, card_insertNone, hU]
  let e := Finset.equivFinOfCardEq hc
  let g : Option A → Fin (U+1) := fun c => if h : c ∈ C then e ⟨c,h⟩ else 0
  have hg : Set.InjOn g ↑C := by
    intro a ha b hb he
    change a ∈ C at ha
    change b ∈ C at hb
    simp only [g, dif_pos ha, dif_pos hb] at he
    exact congrArg Subtype.val (e.injective he)
  let i : X ↪ ℕ := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
  let p (x : ℕ) : Option X := if h : x ∈ Set.range i then some h.choose else none
  have pi (x : X) : p (i x) = some x := by
    have h : i x ∈ Set.range i := ⟨x,rfl⟩
    simp only [p, dif_pos h, i.injective h.choose_spec]
  have po (x : ℕ) (hx : x ∉ Set.range i) : p x = none := dif_neg hx
  let link : Option X → Option X → Option A
    | some x, some y => f s(x,y)
    | none, some x => f s(x,x)
    | some x, none => f s(x,x)
    | none, none => none
  have symm (x y) : link x y = link y x := by
    cases x <;> cases y <;> simp only [link, Sym2.eq_swap]
  let col : Sym2 ℕ → Fin (U+1) :=
    Sym2.lift ⟨fun x y => g (link (p x) (p y)), fun x y => congrArg g (symm _ _)⟩
  let core (T : Set ℕ) := univ.filter (fun x => i x ∈ T)
  have hcT (T : Set ℕ) (hT : T.Infinite) :
      (colorsOn col T).ncard = (eraseNone ((core T).sym2.image f)).card + 1 := by
    obtain ⟨a,ha,b,hb,hab⟩ := (hT.sdiff (Set.finite_range i)).nontrivial
    have cover (x : ℕ) (hx : x ∈ T) :
        p x = none ∨ ∃ u ∈ core T, p x = some u := by
      by_cases h : x ∈ Set.range i
      · obtain ⟨u,rfl⟩ := h
        exact Or.inr ⟨u,mem_filter.mpr ⟨mem_univ _,hx⟩,pi u⟩
      exact Or.inl (po _ h)
    have mem (x y : X) (hx : x ∈ core T) (hy : y ∈ core T) : f s(x,y) ∈ L (core T) := by
      cases h : f s(x,y) with
      | none => exact none_mem_insertNone
      | some z => exact some_mem_insertNone.mpr ((palette_mem _ _ _).mpr ⟨x,hx,y,hy,h⟩)
    have eq : colorsOn col T = g '' (L (core T) : Set (Option A)) := by
      ext k
      constructor
      · rintro ⟨x,hx,y,hy,_,rfl⟩
        refine ⟨link (p x) (p y), ?_, rfl⟩
        change link (p x) (p y) ∈ L (core T)
        rcases cover _ hx with h|⟨u,hu,h⟩ <;> rcases cover _ hy with j|⟨v,hv,j⟩ <;> rw [h,j]
        · exact none_mem_insertNone
        · exact mem _ _ hv hv
        · exact mem _ _ hu hu
        · exact mem _ _ hu hv
      · rintro ⟨z,hz,rfl⟩
        change z ∈ L (core T) at hz
        cases z with
        | none =>
          refine ⟨a,ha.1,b,hb.1,hab,?_⟩
          change g (link (p a) (p b)) = _
          rw [po _ ha.2, po _ hb.2]
        | some z =>
          obtain ⟨x,hx,y,hy,he⟩ := (palette_mem f (core T) z).mp (some_mem_insertNone.mp hz)
          by_cases h : x = y
          · subst y
            refine ⟨i x,(mem_filter.mp hx).2,a,ha.1,fun j => ha.2 ⟨_,j⟩,?_⟩
            change g (link (p (i x)) (p a)) = _
            rw [pi, po _ ha.2]
            exact congrArg g he
          · refine ⟨i x,(mem_filter.mp hx).2,i y,(mem_filter.mp hy).2,i.injective.ne h,?_⟩
            change g (link (p (i x)) (p (i y))) = _
            rw [pi,pi]
            exact congrArg g he
    have sub : (L (core T) : Set (Option A)) ⊆ ↑C :=
      Finset.coe_subset.mpr (insertNone.monotone (palette_mono f (subset_univ _)))
    rw [eq, (hg.mono sub).ncard_image, Set.ncard_coe_finset]
    exact card_insertNone _
  intro hp
  have full : colorsOn col Set.univ = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    have he : core Set.univ = univ := by simp [core]
    rw [hcT _ Set.infinite_univ, he, hU, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain ⟨T,ht,he⟩ := hp col full
  rw [hcT T ht] at he
  exact hV _ (Nat.succ.inj he)

end Core

section Decorations

variable {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]

lemma mem_edges (a : Sym2 X → A) (S : Finset X) (c : A) :
    c ∈ (S.sym2.filter fun e => ¬e.IsDiag).image a ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a s(x,y) = c := by
  rw [mem_image]
  constructor
  · rintro ⟨e,he,hc⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      exact ⟨x,he.1.1,y,he.1.2,he.2,hc⟩
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact ⟨s(x,y), mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,
      fun h => hxy (Sym2.mk_isDiag_iff.mp h)⟩, rfl⟩

lemma count_edges (S : Finset X) :
    (S.sym2.filter fun e => ¬e.IsDiag).card = S.card.choose 2 := by
  have hd : (S.sym2.filter Sym2.IsDiag) = S.image Sym2.diag := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image]
      constructor
      · rintro ⟨⟨hx,_⟩,rfl⟩
        exact ⟨_,hx,rfl⟩
      · rintro ⟨z,hz,he⟩
        have h : s(x,y).IsDiag := by rw [← he]; exact Sym2.mk_isDiag_iff.mpr rfl
        have h' : s(x,y) ∈ S.sym2 := by rw [← he]; exact mk_mem_sym2_iff.mpr ⟨hz,hz⟩
        exact ⟨mk_mem_sym2_iff.mp h', Sym2.mk_isDiag_iff.mp h⟩
  have h := card_filter_add_card_filter_not (s := S.sym2) Sym2.IsDiag
  have step : (S.card+1).choose 2 = S.card + S.card.choose 2 := by
    simpa using Nat.choose_succ_succ S.card 1
  rw [hd, card_image_of_injective _ Sym2.diag_injective, card_sym2, step] at h
  exact Nat.add_left_cancel h

/-- Distinguish the colors of the internal edges from all link colors.
Links may be blank, and a color may be repeated in either palette. -/
lemma decorate (a : Sym2 X → A) (b : X → Option B) :
    ∃ h : Sym2 X → Option (A ⊕ B), ∀ S : Finset X,
      (eraseNone (S.sym2.image h)).card =
        ((S.sym2.filter fun e => ¬e.IsDiag).image a).card +
        (eraseNone (S.image b)).card := by
  let t (x y : X) := if x = y then (b x).map (Sum.inr : B → A ⊕ B)
    else some (Sum.inl (a s(x,y)))
  have ht (x y : X) : t x y = t y x := by
    by_cases h : x = y
    · subst y; rfl
    simp only [t, if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  suffices eraseNone (S.sym2.image h) =
      ((S.sym2.filter fun e => ¬e.IsDiag).image a).disjSum (eraseNone (S.image b)) by
    rw [this, card_disjSum]
  ext c
  rw [palette_mem, mem_disjSum]
  cases c with
  | inl c =>
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
      exists_eq_right, mem_edges]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      by_cases hxy : x = y
      · simp [h,t,hxy] at he
      · exact ⟨x,hx,y,hy,hxy,by simpa [h,t,hxy] using he⟩
    · rintro ⟨x,hx,y,hy,hxy,he⟩
      exact ⟨x,hx,y,hy,by simp [h,t,hxy,he]⟩
  | inr c =>
    simp only [Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
      exists_eq_right, mem_eraseNone, mem_image]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      by_cases hxy : x = y
      · exact ⟨x,hx,by simpa [h,t,hxy] using he⟩
      · simp [h,t,hxy] at he
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,x,hx,by simp [h,t,he]⟩

end Decorations

lemma next_triangle (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  simpa using Nat.choose_succ_succ n 1

/-- A surjection on the links realizes any chosen number of link colors.
On a selection missing d vertices it has lost at most d colors. -/
lemma link_budget {n u : ℕ} (h : 0 < u) (hu : u ≤ n) :
    ∃ b : Fin n → Fin u, univ.image b = univ ∧
      ∀ S : Finset (Fin n), S.card + u ≤ n + (S.image b).card := by
  let b : Fin n → Fin u := fun x => ⟨x.val % u, Nat.mod_lt _ h⟩
  have full : univ.image b = univ := by
    refine image_univ_of_surjective ?_
    intro x
    exact ⟨⟨x.val,lt_of_lt_of_le x.isLt hu⟩, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  refine ⟨b,full,fun S => ?_⟩
  have sub := subset_univ S
  have eq := congrArg (image b) (union_sdiff_of_subset sub)
  rw [image_union, full] at eq
  have hi := card_union_le (S.image b) ((univ \ S).image b)
  rw [eq,card_univ,Fintype.card_fin] at hi
  have hl : ((univ \ S).image b).card ≤ (univ \ S).card := card_image_le
  rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin] at hl
  have hs := card_le_univ S
  rw [Fintype.card_fin] at hs
  omega

lemma unequal_remainders {n k u v : ℕ} (hu : 0 < u) (hun : u ≤ n)
    (hv : 0 < v) (hvk : v ≤ k) (gap : n+v < k+u ∨ u < v) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨b,hb,hb'⟩ := link_budget hu hun
  obtain ⟨h,hh⟩ := decorate (id : Sym2 (Fin n) → _) (some ∘ b)
  have he (S : Finset (Fin n)) :
      (eraseNone (S.sym2.image h)).card = S.card.choose 2 + (S.image b).card := by
    rw [hh, image_id, count_edges, ← image_image, eraseNone_image_some]
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [he, hb, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  · intro S eq
    rw [he] at eq
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · have h₁ := Nat.choose_le_choose 2 (show S.card+1 ≤ k by omega)
      rw [next_triangle] at h₁
      have h₂ : (S.image b).card ≤ S.card := card_image_le
      omega
    · have h₁ := hb' S
      have h₂ := card_le_univ (S.image b)
      rw [Fintype.card_fin] at h₂
      rw [heq] at eq
      omega
    · have h₁ := Nat.choose_le_choose 2 (show k+1 ≤ S.card by omega)
      rw [next_triangle] at h₁
      have h₂ := card_pos.mpr ((card_pos.mp (show 0 < S.card by omega)).image b)
      omega

/-- Distinct edges through any vertex have distinct sums. Consequently
no induced subgraph sees exactly two internal colors. -/
lemma sum_edges {B : ℕ} [NeZero B] (hB : 2 < B) :
    let a : Sym2 (ZMod B) → ZMod B := Sym2.add
    ((univ.sym2.filter fun e => ¬e.IsDiag).image a).card = B ∧
      ∀ S : Finset (ZMod B), ((S.sym2.filter fun e => ¬e.IsDiag).image a).card ≠ 2 := by
  intro a
  constructor
  · have all : (univ.sym2.filter fun e => ¬e.IsDiag).image a = univ := by
      apply eq_univ_of_forall
      intro c
      rw [mem_edges]
      by_cases h : c = 0
      · have hne : (1 : ZMod B) ≠ -1 := by
          intro he
          have hz : ((2 : ℕ) : ZMod B) = 0 := by
            rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
            exact eq_neg_iff_add_eq_zero.mp he
          exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hB
            ((ZMod.natCast_eq_zero_iff 2 B).mp hz)
        exact ⟨1,mem_univ _, -1,mem_univ _,hne, (add_neg_cancel _).trans h.symm⟩
      exact ⟨c,mem_univ _,0,mem_univ _,h, add_zero _⟩
    rw [all,card_univ,ZMod.card]
  · intro S eq
    by_cases h : 2 < S.card
    · obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
      refine (show 2 < ((S.sym2.filter fun e => ¬e.IsDiag).image a).card from ?_).ne' eq
      rw [two_lt_card_iff]
      refine ⟨x+y,x+z,y+z, (mem_edges _ _ _).mpr ⟨_,hx,_,hy,hxy,rfl⟩,
        (mem_edges _ _ _).mpr ⟨_,hx,_,hz,hxz,rfl⟩,
        (mem_edges _ _ _).mpr ⟨_,hy,_,hz,hyz,rfl⟩, ?_, ?_, ?_⟩
      · exact fun he => hyz (add_left_cancel he)
      · rw [add_comm x y]; exact fun he => hxz (add_left_cancel he)
      · exact fun he => hxy (add_right_cancel he)
    · have h₀ := card_image_le (s := S.sym2.filter fun e => ¬e.IsDiag) (f := a)
      have h₁ := Nat.choose_le_choose 2 (le_of_not_gt h)
      rw [Nat.choose_self] at h₁
      rw [count_edges,eq] at h₀
      omega

lemma two_or_three {B d : ℕ} (hB : 2 < B) (o : Option Unit)
    (ho : (eraseNone {o}).card = d) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = B + d ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ 2 + d := by
  have : NeZero B := ⟨by omega⟩
  obtain ⟨h,h'⟩ := decorate (Sym2.add : Sym2 (ZMod B) → ZMod B) (fun _ => o)
  obtain ⟨hf,ha⟩ := sum_edges hB
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [h', hf, image_const univ_nonempty, ho]
  · intro S eq
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      have hle := palette_bound h ∅
      simp only [card_empty, show (0+1).choose 2 = 0 from rfl] at hle
      omega
    · rw [h', image_const hS, ho] at eq
      exact ha _ (Nat.add_right_cancel eq)

/-- A special vertex with a fresh link and a prescribed edge palette.
If at least one ordinary vertex is present, it contributes either nothing
or at least two colors. -/
lemma star_palette {X A : Type} [DecidableEq X] [DecidableEq A] (b : X → A) :
    ∃ h : Sym2 (Option X) → Option (Sym2 X ⊕ Option A), ∀ S : Finset (Option X),
      (eraseNone (S.sym2.image h)).card =
        ((eraseNone S).card+1).choose 2 +
          if none ∈ S then ((eraseNone S).image b).card + 1 else 0 := by
  let t : Option X → Option X → Option (Sym2 X ⊕ Option A)
    | some x, some y => some (.inl s(x,y))
    | some x, none => some (.inr (some (b x)))
    | none, some x => some (.inr (some (b x)))
    | none, none => some (.inr none)
  have ht (x y) : t x y = t y x := by
    cases x <;> cases y <;> simp only [t, Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  let E := if none ∈ S then insertNone ((eraseNone S).image b) else ∅
  have eq : eraseNone (S.sym2.image h) = (eraseNone S).sym2.disjSum E := by
    ext c
    rw [palette_mem]
    cases c with
    | inl c =>
      rw [inl_mem_disjSum]
      constructor
      · rintro ⟨x,hx,y,hy,he⟩
        cases x <;> cases y <;> simp [h,t] at he
        rw [← he, mk_mem_sym2_iff, mem_eraseNone, mem_eraseNone]
        exact ⟨hx,hy⟩
      · induction c using Sym2.inductionOn with
        | _ x y =>
          rw [mk_mem_sym2_iff, mem_eraseNone, mem_eraseNone]
          exact fun hc => ⟨_,hc.1,_,hc.2,rfl⟩
    | inr c =>
      rw [inr_mem_disjSum]
      constructor
      · rintro ⟨x,hx,y,hy,he⟩
        cases x <;> cases y <;> simp [h,t] at he
        · simp [E,hx,← he]
        · simp only [E,if_pos hx,← he,some_mem_insertNone,mem_image]
          exact ⟨_,mem_eraseNone.mpr hy,rfl⟩
        · simp only [E,if_pos hy,← he,some_mem_insertNone,mem_image]
          exact ⟨_,mem_eraseNone.mpr hx,rfl⟩
      · intro hc
        by_cases hn : none ∈ S
        · simp only [E,if_pos hn] at hc
          cases c with
          | none => exact ⟨_,hn,_,hn,rfl⟩
          | some c =>
            obtain ⟨x,hx,rfl⟩ := mem_image.mp (some_mem_insertNone.mp hc)
            exact ⟨_,mem_eraseNone.mp hx,_,hn,rfl⟩
        · simp [E,hn] at hc
  rw [eq,card_disjSum,card_sym2]
  by_cases hn : none ∈ S <;> simp [E,hn]

lemma first_remainder {n k u : ℕ} (hk : 2 ≤ k) (hu : 1 < u) (hun : u ≤ n) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + 1 := by
  obtain ⟨b,hb,_⟩ := link_budget (show 0 < u-1 by omega) (show u-1 ≤ n-1 by omega)
  obtain ⟨h,hh⟩ := star_palette b
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have all : eraseNone (univ : Finset (Option (Fin (n-1)))) = univ := by ext; simp
    rw [hh,all,if_pos (mem_univ _),hb,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel (show 1 ≤ u by omega)]
  · intro S eq
    rw [hh] at eq
    let T := eraseNone S
    change (T.card+1).choose 2 + (if none ∈ S then (T.image b).card + 1 else 0) = _ at eq
    rcases lt_trichotomy (T.card+1) k with hlt | he | hgt
    · have h₀ := Nat.choose_le_choose 2 (show T.card+1+1 ≤ k by omega)
      rw [next_triangle] at h₀
      have h₁ : (T.image b).card ≤ T.card := card_image_le
      split at eq <;> omega
    · have h₁ := card_pos.mpr ((card_pos.mp (show 0 < T.card by omega)).image b)
      rw [he] at eq
      split at eq <;> omega
    · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ T.card+1 by omega)
      rw [next_triangle] at h₀
      omega

section Twins

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Make two vertices for each position. The projection forgets the second
coordinate. Pairs in C are blank and pairs in D may reveal a second color.
Every designated second color occurs when both twins at every position are
used. No claim is made that every subset meets its upper bound. -/
lemma double_core (C D : Finset (Sym2 X)) (hd : Disjoint C D) :
    ∃ h : Sym2 (X × Bool) → Option (Sym2 X ⊕ Sym2 X),
      (eraseNone (univ.sym2.image h)).card + C.card =
        (Fintype.card X+1).choose 2 + D.card ∧
      ∀ S : Finset (X × Bool),
        let W := (S.image Prod.fst).sym2
        let r := (eraseNone (S.sym2.image h)).card
        W.card ≤ r + (W ∩ C).card ∧ r + (W ∩ C).card ≤ W.card + (W ∩ D).card := by
  let t (x y : X × Bool) : Option (Sym2 X ⊕ Sym2 X) :=
    if s(x.1,y.1) ∈ C then none
    else if s(x.1,y.1) ∈ D ∧ x.2 = true ∧ y.2 = true then some (.inr s(x.1,y.1))
    else some (.inl s(x.1,y.1))
  have ht (x y) : t x y = t y x := by
    simp only [t, Sym2.eq_swap (a := x.1) (b := y.1), and_comm (a := x.2 = true)]
  let h := Sym2.lift ⟨t, ht⟩
  let W (S : Finset (X × Bool)) := (S.image Prod.fst).sym2
  let P' (S : Finset (X × Bool)) := eraseNone (S.sym2.image h)
  let forget : Sym2 X ⊕ Sym2 X → Sym2 X := Sum.elim id id
  have upper (S : Finset (X × Bool)) : P' S ⊆ (W S \ C).disjSum (W S ∩ D) := by
    intro c hc
    obtain ⟨x,hx,y,hy,he⟩ := (palette_mem h S c).mp hc
    have hw : s(x.1,y.1) ∈ W S :=
      mk_mem_sym2_iff.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
    change t x y = some c at he
    unfold t at he
    split at he
    · contradiction
    · rename_i hn
      split at he
      · rename_i hz
        rw [← Option.some.inj he, inr_mem_disjSum]
        exact mem_inter.mpr ⟨hw,hz.1⟩
      · rw [← Option.some.inj he, inl_mem_disjSum]
        exact mem_sdiff.mpr ⟨hw,hn⟩
  have lower (S : Finset (X × Bool)) : W S \ C ⊆ (P' S).image forget := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hw,hc⟩ := mem_sdiff.mp he
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      by_cases hz : s(x.1,y.1) ∈ D ∧ x.2 = true ∧ y.2 = true
      · exact mem_image.mpr ⟨Sum.inr _, (palette_mem h S _).mpr
          ⟨x,hx,y,hy,by simp only [h,Sym2.lift_mk,t,if_neg hc,if_pos hz]⟩, rfl⟩
      · exact mem_image.mpr ⟨Sum.inl _, (palette_mem h S _).mpr
          ⟨x,hx,y,hy,by simp only [h,Sym2.lift_mk,t,if_neg hc,if_neg hz]⟩, rfl⟩
  refine ⟨h,?_,?_⟩
  · have full : W univ = univ := by
      have ep : Function.Surjective (Prod.fst : X × Bool → X) := fun x => ⟨(x,true),rfl⟩
      unfold W
      rw [image_univ_of_surjective ep, sym2_univ]
    have eq : P' univ = (univ \ C).disjSum D := by
      apply Subset.antisymm
      · simpa only [full, univ_inter] using upper univ
      · intro c hc
        rw [mem_disjSum] at hc
        rcases hc with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
        · induction e using Sym2.inductionOn with
          | _ x y =>
            exact (palette_mem h _ _).mpr ⟨(x,false),mem_univ _,(y,false),mem_univ _,
              by simp [h,t,(mem_sdiff.mp he).2]⟩
        · induction e using Sym2.inductionOn with
          | _ x y =>
            have hn := disjoint_right.mp hd he
            exact (palette_mem h _ _).mpr ⟨(x,true),mem_univ _,(y,true),mem_univ _,
              by simp [h,t,hn,he]⟩
    have hc : (univ : Finset (Sym2 X)).card = (Fintype.card X+1).choose 2 := by
      rw [← sym2_univ, card_sym2, card_univ]
    have ht' := card_sdiff_add_card (univ : Finset (Sym2 X)) C
    rw [union_eq_left.mpr (subset_univ _),hc] at ht'
    change (P' univ).card + _ = _
    rw [eq,card_disjSum]
    omega
  · intro S
    have h₀ : (W S \ C).card ≤ (P' S).card := (card_le_card (lower S)).trans card_image_le
    have h₁ := card_le_card (upper S)
    rw [card_disjSum] at h₁
    have h₂ := card_sdiff_add_card_inter (W S) C
    change (W S).card ≤ (P' S).card + (W S ∩ C).card ∧
      (P' S).card + (W S ∩ C).card ≤ (W S).card + (W S ∩ D).card
    omega

omit [Fintype X] in
lemma marked_pairs (S D : Finset X) (p : X → X)
    (hi : Set.InjOn (fun x => s(x,p x)) (↑D : Set X)) :
    (S.sym2 ∩ D.image (fun x => s(x,p x))).card =
      (D.filter (fun x => x ∈ S ∧ p x ∈ S)).card := by
  let W := D.filter (fun x => x ∈ S ∧ p x ∈ S)
  have he : S.sym2 ∩ D.image (fun x => s(x,p x)) = W.image (fun x => s(x,p x)) := by
    ext e
    simp only [W, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨he,x,hx,rfl⟩
      exact ⟨x, ⟨hx,mk_mem_sym2_iff.mp he⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨mk_mem_sym2_iff.mpr h, x,hx,rfl⟩
  rw [he,card_image_of_injOn (hi.mono (show (↑W : Set X) ⊆ ↑D from
    fun _ hx => (mem_filter.mp hx).1))]

/-- It suffices to rule out the interval between a guaranteed base
and the value with every available extra color. The blank positions
are C and the possible extra colors correspond to arrows out of D. -/
lemma arrow_test {U V : ℕ} (C D : Finset X) (p : X → X)
    (hn : ∀ x ∈ D, p x ≠ x)
    (hi : Set.InjOn (fun x => s(x,p x)) (↑D : Set X))
    (hf : U + C.card = (Fintype.card X+1).choose 2 + D.card)
    (ha : ∀ M : Finset X, (M.card+1).choose 2 ≤ V + (M ∩ C).card →
        V + (M ∩ C).card ≤ (M.card+1).choose 2 +
          (D.filter (fun x => x ∈ M ∧ p x ∈ M)).card → False) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V := by
  let C' := C.image Sym2.diag
  let D' := D.image (fun x => s(x,p x))
  have hd : Disjoint C' D' := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he'
    obtain ⟨y,_,he⟩ := mem_image.mp he
    exact hn x hx (Sym2.mk_isDiag_iff.mp
      (show s(x,p x).IsDiag by rw [← he]; exact Sym2.mk_isDiag_iff.mpr rfl)).symm
  obtain ⟨h,hf',ha'⟩ := double_core C' D' hd
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have hc : C'.card = C.card := card_image_of_injective C Sym2.diag_injective
    have hg : D'.card = D.card := card_image_of_injOn hi
    rw [hc,hg,← hf] at hf'
    exact Nat.add_right_cancel hf'
  · intro S eq
    obtain ⟨l,r⟩ := ha' S
    let M := S.image Prod.fst
    have hc : (M.sym2 ∩ C').card = (M ∩ C).card := by
      have hw : (C.filter (fun x => x ∈ M ∧ id x ∈ M)) = M ∩ C := by
        ext; simp [and_comm]
      rw [← hw]
      exact marked_pairs M C id Sym2.diag_injective.injOn
    have hg : (M.sym2 ∩ D').card =
        (D.filter (fun x => x ∈ M ∧ p x ∈ M)).card := marked_pairs M D p hi
    rw [card_sym2,eq,hc] at l
    rw [card_sym2,eq,hc,hg] at r
    exact ha M l r

end Twins

lemma interval_count {N a b : ℕ} (h : b ≤ N) :
    ((univ : Finset (Fin N)).filter fun i => a ≤ i.val ∧ i.val < b).card = b-a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.ext he
  · intro j hj
    have hh := mem_Ico.mp hj
    exact ⟨⟨j,lt_of_lt_of_le hh.2 h⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

lemma arrow_injective {N : ℕ} {D : Finset (Fin N)} (p : Fin N → Fin N)
    (hp : ∀ i ∈ D, (p i).val < i.val) :
    Set.InjOn (fun i => s(i,p i)) (↑D : Set (Fin N)) := by
  intro i hi j hj eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.1
  · have h₁ := hp i hi
    have h₂ := hp j hj
    have e₁ := congrArg Fin.val h.1
    have e₂ := congrArg Fin.val h.2
    omega

/-- Equal triangular remainders. Make one path on k positions. The final
v arrows have to contribute, forcing their endpoints. Every earlier selected
position except the first is a control and forces its own predecessor. -/
lemma diagonal_path {n k v : ℕ} (hkn : k < n) (hv : 0 < v) (hv' : v < k) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + v ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  let q := k-v
  let C := (univ : Finset (Fin (n-1))).filter fun i => 1 ≤ i.val ∧ i.val < q
  let D := (univ : Finset (Fin (n-1))).filter fun i => 1 ≤ i.val ∧ i.val < k
  let p : Fin (n-1) → Fin (n-1) := fun i => ⟨i.val-1, by omega⟩
  have hq : q+v = k := by unfold q; omega
  have ccard : C.card = q-1 := interval_count (by omega)
  have dcard : D.card = k-1 := interval_count (by omega)
  have cd : C ⊆ D := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,hx'.1,by omega⟩
  have hp (i) (hi : i ∈ D) : (p i).val < i.val := by
    have := (mem_filter.mp hi).2.1
    change i.val-1 < i.val
    omega
  refine arrow_test C D p (fun i hi he => (hp i hi).ne (congrArg Fin.val he))
    (arrow_injective _ hp) ?_ ?_
  · rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    omega
  intro M low high
  let A := D.filter (fun x => x ∈ M ∧ p x ∈ M)
  let W := (M ∩ C) ∪ (D \ C)
  have sub : A ⊆ W := by
    intro x hx
    obtain ⟨hd,hm,_⟩ := mem_filter.mp hx
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hm,hc⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,hc⟩)
  have wle : W.card ≤ (M ∩ C).card + v := by
    have h := card_union_le (M ∩ C) (D \ C)
    rw [card_sdiff_of_subset cd,show D.card - C.card = v by omega] at h
    exact h
  have ale := (card_le_card sub).trans wle
  have cle : (M ∩ C).card ≤ C.card := card_le_card inter_subset_right
  change _ ≤ (M.card+1).choose 2 + A.card at high
  rcases lt_trichotomy (M.card+1) k with hlt | he | hgt
  · have h₀ := Nat.choose_le_choose 2 (show M.card+1+1 ≤ k by omega)
    rw [next_triangle] at h₀
    omega
  · rw [he] at high
    have eq : A = W := eq_of_subset_of_card_le sub (by omega)
    have fill (j : ℕ) (x : Fin (n-1)) (hx : x.val < k) (hj : k ≤ x.val+j) : x ∈ M := by
      induction j generalizing x with
      | zero => omega
      | succ j ih =>
        by_cases h : q ≤ x.val
        · have hd : x ∈ D := mem_filter.mpr ⟨mem_univ _,by omega,hx⟩
          have hc : x ∉ C := fun hx' => h.not_gt (mem_filter.mp hx').2.2
          have ha : x ∈ A := eq.symm ▸ (show x ∈ W from
            mem_union_right _ (mem_sdiff.mpr ⟨hd,hc⟩))
          exact (mem_filter.mp ha).2.1
        · let y : Fin (n-1) := ⟨x.val+1,by omega⟩
          have hy : y.val = x.val+1 := rfl
          have hym := ih y (by omega) (by omega)
          have ha : y ∈ A := by
            rw [eq]
            by_cases hc : y ∈ C
            · exact mem_union_left _ (mem_inter.mpr ⟨hym,hc⟩)
            · exact mem_union_right _
                (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,hc⟩)
          have ep : p y = x := Fin.ext rfl
          exact ep ▸ (mem_filter.mp ha).2.2
    have inc : ((univ : Finset (Fin (n-1))).filter fun i => 0 ≤ i.val ∧ i.val < k) ⊆ M :=
      fun x hx => fill k x (mem_filter.mp hx).2.2 (by omega)
    have := card_le_card inc
    rw [interval_count (by omega)] at this
    omega
  · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ M.card+1 by omega)
    rw [next_triangle] at h₀
    omega

/-- Lay out N positions in rows of L, with d full rows available and
at most t more positions. A set of columns has a corresponding capacity. -/
lemma columns_bound {L N d t : ℕ} (h : N ≤ L*d+t) (M : Finset (Fin N)) :
    M.card ≤ (M.image (fun i => i.val % L)).card * d + t := by
  let R := M.image (fun i => i.val % L)
  let T := (R ×ˢ range d).disjSum (range t)
  let f (i : Fin N) : (ℕ × ℕ) ⊕ ℕ :=
    if i.val < L*d then .inl (i.val % L,i.val / L) else .inr (i.val - L*d)
  have cmap : Set.MapsTo f (↑M : Set (Fin N)) (↑T : Set ((ℕ × ℕ) ⊕ ℕ)) := by
    intro x hx
    change f x ∈ T
    unfold f
    split
    · rename_i hlt
      exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_image_of_mem _ hx,
        mem_range.mpr (Nat.div_lt_of_lt_mul hlt)⟩)
    · exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
  let recover : (ℕ × ℕ) ⊕ ℕ → ℕ := Sum.elim (fun p => p.1 + L*p.2) (fun j => j + L*d)
  have cancel (x) : recover (f x) = x.val := by
    unfold f
    split
    · exact Nat.mod_add_div _ _
    · exact Nat.sub_add_cancel (by omega)
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext ((cancel i).symm.trans ((congrArg recover e).trans (cancel j)))
  have ht := card_le_card_of_injOn f cmap hi.injOn
  simpa only [T,R,card_disjSum,card_product,card_range] using ht

/-- Each column that is met contains a first selected point, which cannot
supply an arrow to a selected predecessor. -/
lemma column_starts {N L : ℕ} (hL : 0 < L) (M : Finset (Fin N))
    (p : Fin N → Fin N) (hp : ∀ i, (p i).val = i.val-L)
    (A : Finset (Fin N)) (ha : ∀ i ∈ A, i ∈ M ∧ L ≤ i.val ∧ p i ∈ M) :
    A.card + (M.image (fun i => i.val % L)).card ≤ M.card := by
  let key (i : Fin N) := i.val % L
  have sub : M.image key ⊆ (M \ A).image key := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    let W := M.filter (fun i => key i = z)
    have hw : W.Nonempty := ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    let y := W.min' hw
    have hy : y ∈ M ∧ key y = z := mem_filter.mp (W.min'_mem hw)
    have hn : y ∉ A := by
      intro h
      obtain ⟨_,h₁,h₂⟩ := ha _ h
      have hk : key (p y) = key y := by unfold key; rw [hp, ← Nat.mod_eq_sub_mod h₁]
      have hpy := W.min'_le (p y) (mem_filter.mpr ⟨h₂,hk.trans hy.2⟩)
      change y.val ≤ (p y).val at hpy
      rw [hp] at hpy
      omega
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy.1,hn⟩,hy.2⟩
  have h₀ : (M.image key).card ≤ (M \ A).card := (card_le_card sub).trans card_image_le
  have h₁ := card_sdiff_add_card_eq_card (show A ⊆ M from fun i hi => (ha i hi).1)
  change A.card + (M.image key).card ≤ M.card
  omega

/-- The extra colors are the edges of disjoint paths. Small separation
between the two triangular indices forces a selected set of the critical
size to hit too many paths, giving too few internal edges. -/
lemma forest_gap {n k p q u v : ℕ} (hn : u+p = n) (hk : v+q = k)
    (hu : 0 < u) (hv : 0 < v) (hq : 2 ≤ q) (hp : q ≤ p)
    (gap : n < k + (p-q)*((k-2)/(q-1))) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  let d := (k-2)/(q-1)
  let t := (k-2)%(q-1)
  let L := p-1
  have hL : 0 < L := by unfold L; omega
  have div : (q-1)*d+t = k-2 := Nat.div_add_mod _ _
  have cap : n-1 ≤ L*d+t := by
    have e : L = (p-q) + (q-1) := by unfold L; omega
    change n < k+(p-q)*d at gap
    rw [e,Nat.add_mul]
    omega
  let D := (univ : Finset (Fin (n-1))).filter fun i => L ≤ i.val ∧ i.val < n-1
  let prev : Fin (n-1) → Fin (n-1) := fun i => ⟨i.val-L,by omega⟩
  have dcard : D.card = u := by
    have e : D.card = n-1-L := interval_count (le_refl _)
    unfold L at e
    omega
  have lt (i) (hi : i ∈ D) : (prev i).val < i.val := by
    have := (mem_filter.mp hi).2.1
    change i.val-L < i.val
    omega
  refine arrow_test ∅ D prev (fun i hi he => (lt i hi).ne (congrArg Fin.val he))
    (arrow_injective _ lt) ?_ ?_
  · rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ n by omega),dcard,card_empty,add_zero]
  intro M low high
  simp only [inter_empty,card_empty,add_zero] at low high
  let A := D.filter (fun x => x ∈ M ∧ prev x ∈ M)
  let R := M.image (fun i => i.val % L)
  have he : A.card + R.card ≤ M.card := by
    refine column_starts hL M prev (fun _ => rfl) A ?_
    intro i hi
    obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨h₁,(mem_filter.mp hd).2.1,h₂⟩
  change k.choose 2 + v ≤ (M.card+1).choose 2 + A.card at high
  rcases lt_trichotomy (M.card+1) k with hlt | eq | hgt
  · have h₀ := Nat.choose_le_choose 2 (show M.card+1+1 ≤ k by omega)
    rw [next_triangle] at h₀
    omega
  · rw [eq] at high
    have h₀ : M.card ≤ R.card*d+t := columns_bound cap M
    have h₁ := Nat.mul_le_mul_right d (show R.card ≤ q-1 by omega)
    omega
  · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ M.card+1 by omega)
    rw [next_triangle] at h₀
    omega

-- Credit: @treybeathard-jpg (sparse families and repainting, as detailed below)
/-!
## Sparse squares

The following counting and painting lemmas are due to @treybeathard-jpg,
from R2.H2.R1.H3.R2, inspired by Žarko Ranđelović (arXiv:2512.04233).
We use their intermediate estimates on four-sets directly, with a different
interface to the core and the triangular indices.
-/

namespace Sparse

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L12-L32 (via LTS Wiki)
lemma binom_ratio (D M l : ℕ) (h : D ≤ M) :
    D.choose l * M^l ≤ M.choose l * D^l := by
  induction l with
  | zero => simp
  | succ j ih =>
    have h' : (D-j)*M ≤ (M-j)*D := by
      by_cases hd : D ≤ j
      · simp [Nat.sub_eq_zero_of_le hd]
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm D M]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      D.choose (j+1)*M^(j+1)*(j+1)
        = D.choose j*M^j*((D-j)*M) := by
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq D j, pow_succ M]
          ring
      _ ≤ M.choose j*D^j*((M-j)*D) := Nat.mul_le_mul ih h'
      _ = M.choose (j+1)*D^(j+1)*(j+1) := by
          symm
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq M j, pow_succ D]
          ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L34-L48 (via LTS Wiki)
private theorem choose_le_eleven_fourths {n r : ℕ} (hr : 0 < r) :
    (n.choose r : ℝ) ≤ ((11/4) * n / r) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hTaylor : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (11/4) ^ r := by
    calc
      _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
      _ = Real.exp 1 ^ r := by simp [← Real.exp_nat_mul]
      _ ≤ (11/4) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 11/4 from Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc
    _ ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n : ℝ) / r) ^ r * (11/4) ^ r := mul_le_mul_of_nonneg_left hTaylor (by positivity)
    _ = ((11/4) * n / r) ^ r := by rw [← mul_pow]; congr 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L50-L58 (via LTS Wiki)
private theorem choose_four_le_scaled (s N : ℕ) (hSN : s ≤ N) (hN : 0 < N) :
    (s.choose 4 : ℝ) ≤ (s / (N : ℝ)) ^ 4 * (N.choose 4 : ℝ) := by
  have h : (s.choose 4 : ℝ) * (N : ℝ)^4 ≤ (N.choose 4 : ℝ) * (s : ℝ)^4 := by
    exact_mod_cast binom_ratio s N 4 hSN
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow]
  calc
    _ ≤ ((N.choose 4 : ℝ) * (s : ℝ)^4) / (N : ℝ)^4 := (le_div_iff₀ (pow_pos hpos 4)).mpr h
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L60-L123 (via LTS Wiki)
theorem union_arithmetic {k N : ℕ} (hk : 4 ≤ k) (hN : 112 * (k+1) ≤ N) :
    let l := (k+2)/2
    2 * N.choose (k+1) * (2*N).choose l * ((k+1).choose 4)^l < (N.choose 4)^l := by
  let s := k + 1
  let l := (k + 2) / 2
  change 2 * N.choose s * (2 * N).choose l * (s.choose 4)^l < (N.choose 4)^l
  have hs : 0 < s := by omega
  have hl : 0 < l := by omega
  have hl3 : 3 ≤ l := by omega
  have hs2l : s ≤ 2 * l := by omega
  have hSN : s ≤ N := by omega
  let x : ℝ := N / s
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : (112 : ℝ) ≤ x := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hA : (N.choose s : ℝ) ≤ ((11/4)*x)^s := by
    simpa [x, mul_div_assoc] using (choose_le_eleven_fourths (n:=N) hs)
  have hB : ((2*N).choose l : ℝ) ≤ (11*x)^l := by
    refine (choose_le_eleven_fourths (n:=2*N) hl).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hr : (s : ℝ) ≤ 2 * l := by exact_mod_cast hs2l
    push_cast
    change (11/4) * (2 * (N : ℝ)) / l ≤ 11 * ((N : ℝ) / s)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlR hsR).mpr
    exact (show (11/4) * (2 * (N : ℝ)) * (s : ℝ) ≤ (11 * (N : ℝ)) * l by
      nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N : ℝ) from hNR.le)])
  have hC : (s.choose 4 : ℝ) ≤ (1/x)^4 * (N.choose 4 : ℝ) := by
    simpa [x, div_div_eq_mul_div] using choose_four_le_scaled s N hSN (by omega)
  have hpow : ((11/4)*x)^s ≤ ((11/4)*x)^(2*l) := by
    apply pow_le_pow_right₀ _ hs2l
    linarith
  have hconstant : ((1331/16) : ℝ) / x ≤ 3 / 4 := by
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hquarter : (3/4 : ℝ)^l ≤ 27/64 := by
    calc
      _ ≤ (3/4 : ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl3
      _ = _ := by norm_num
  have hD : (0 : ℝ) < N.choose 4 := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ N)
  have hreal :
      2 * (N.choose s : ℝ) * ((2*N).choose l : ℝ) * (s.choose 4 : ℝ)^l
        < (N.choose 4 : ℝ)^l := by
    calc
      _ ≤ 2 * ((11/4)*x)^(2*l) * (11*x)^l * ((1/x)^4 * (N.choose 4 : ℝ))^l := by
        gcongr
        exact hA.trans hpow
      _ = 2 * (((11/4)*x)^2 * (11*x) * ((1/x)^4 * (N.choose 4 : ℝ)))^l := by
        rw [pow_mul, mul_pow (((11/4)*x)^2 * (11*x)), mul_pow (((11/4)*x)^2) (11*x)]
        ac_rfl
      _ = 2 * (((1331/16)/x) * (N.choose 4 : ℝ))^l := by
        congr 2
        field_simp
        ring
      _ = (2 * ((1331/16)/x)^l) * (N.choose 4 : ℝ)^l := by rw [mul_pow, mul_assoc]
      _ < _ := by
        apply (mul_lt_iff_lt_one_left (pow_pos hD _)).mpr
        have H := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1331/16)/x) hconstant l).trans hquarter
        linarith
  exact_mod_cast hreal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L130-L154 (via LTS Wiki)
lemma cutoff_count {k N l : ℕ} (_hk : 4 ≤ k) (hN : k+1 ≤ N) (hl : l ≤ 2*N)
    (hM : 2*N ≤ N.choose 4)
    (bound : 2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    2*(N.choose (k+1)*(((k+1).choose 4).choose l*((N.choose 4-l).choose (2*N-l))))
      < (N.choose 4).choose (2*N) := by
  let M := N.choose 4
  let D := (k+1).choose 4
  let R := (M-l).choose (2*N-l)
  let A := N.choose (k+1)
  have hR : 0 < R := Nat.choose_pos (Nat.sub_le_sub_right hM l)
  have hC : 0 < M.choose l := Nat.choose_pos (hl.trans hM)
  have hrat := binom_ratio D M l (Nat.choose_le_choose 4 hN)
  have hQ : 0 < (2*N).choose l := Nat.choose_pos hl
  change 2*A*(2*N).choose l*D^l < M^l at bound
  change 2*(A*(D.choose l*R)) < M.choose (2*N)
  apply Nat.lt_of_mul_lt_mul_right (a := (2*N).choose l*M^l)
  calc
    _ = 2*A*(2*N).choose l * (D.choose l * M^l) * R := by ring
    _ ≤ 2*A*(2*N).choose l * (M.choose l * D^l) * R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat)
    _ = 2*A*(2*N).choose l * D^l * (M.choose l * R) := by ring
    _ < M^l * (M.choose l * R) :=
      Nat.mul_lt_mul_of_pos_right bound (Nat.mul_pos hC hR)
    _ = M.choose (2*N)*((2*N).choose l * M^l) := by
      rw [← mul_assoc (M.choose (2*N)), Nat.choose_mul hl, mul_comm (M^l)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L157-L214 (via LTS Wiki)
theorem dense_count {k N : ℕ} (_hk : 4 ≤ k) (hN : k + 1 ≤ N)
    (hM : 2*N ≤ N.choose 4)
    (bound : let l := (k+2)/2
             2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2*(samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
      k < 2*(B.filter (· ⊆ S)).card)).card < samples.card := by
  intro U samples
  let l := (k+2)/2
  let sets := (univ : Finset (Fin N)).powersetCard (k+1)
  let extensions := fun A : Finset (Finset (Fin N)) =>
    ((U \ A).powersetCard (2*N-l)).image (fun B => A ∪ B)
  let offenders := fun S : Finset (Fin N) =>
    ((S.powersetCard 4).powersetCard l).biUnion extensions
  have hU : U.card = N.choose 4 := by simp [U]
  have hsets : sets.card = N.choose (k+1) := by simp [sets]
  have hsamples : samples.card = (N.choose 4).choose (2*N) := by
    rw [show samples = U.powersetCard (2*N) from rfl, card_powersetCard,hU]
  have sub : samples.filter (fun B => ∃ S ∈ sets, k < 2*(B.filter (· ⊆ S)).card)
      ⊆ sets.biUnion offenders := by
    intro B hb
    obtain ⟨hB,S,hS,hlarge⟩ := mem_filter.mp hb
    obtain ⟨hbu,hbs⟩ := mem_powersetCard.mp hB
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq
      (show l ≤ (B.filter (· ⊆ S)).card by dsimp [l]; omega)
    have hab := hA.trans (filter_subset _ _)
    apply mem_biUnion.mpr
    refine ⟨S,hS,mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_,ha⟩,?_⟩⟩
    · intro X hX
      obtain ⟨hxb,hxs⟩ := mem_filter.mp (hA hX)
      exact mem_powersetCard.mpr ⟨hxs,(mem_powersetCard.mp (hbu hxb)).2⟩
    · refine mem_image.mpr ⟨B \ A,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hab⟩
      · exact sdiff_subset_sdiff hbu Subset.rfl
      · rw [card_sdiff_of_subset hab,hbs,ha]
  have single (S) (hs : S ∈ sets) :
      (offenders S).card ≤ ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) := by
    let choices := (S.powersetCard 4).powersetCard l
    have hcs : choices.card = ((k+1).choose 4).choose l := by
      simp [choices,(mem_powersetCard.mp hs).2]
    calc
      _ ≤ ∑ A ∈ choices, (extensions A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ choices, (N.choose 4-l).choose (2*N-l) := by
        apply sum_le_sum
        intro A hA
        obtain ⟨has,ha⟩ := mem_powersetCard.mp hA
        have hau : A ⊆ U := has.trans (powersetCard_mono (subset_univ _))
        exact card_image_le.trans (by rw [card_powersetCard,card_sdiff_of_subset hau,hU,ha])
      _ = _ := by simp [hcs]
  rw [hsamples]
  apply lt_of_le_of_lt _ (cutoff_count (l:=l) _hk hN (by dsimp [l]; omega) hM bound)
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (sets.biUnion offenders).card := card_le_card sub
    _ ≤ ∑ S ∈ sets, (offenders S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ sets, ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) :=
        sum_le_sum single
    _ = _ := by simp [hsets]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L222-L225 (via LTS Wiki)
private theorem clash_mem {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {p : Finset V × Finset V} :
    p ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ 2 ≤ (p.1 ∩ p.2).card := by
  simp only [mem_filter, mem_offDiag, and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L228-L260 (via LTS Wiki)
private theorem extract_linear {V : Type*} [DecidableEq V] (B : Finset (Finset V)) :
    ∃ C ⊆ B, 2 * B.card ≤ 2 * C.card + (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ∧
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases good : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1
    · exact ⟨B, Subset.rfl, Nat.le_add_right _ _, good⟩
    · push Not at good
      obtain ⟨X, hX, Y, hY, hXY, hb⟩ := good
      obtain ⟨C, hC, hc, hlin⟩ := ih (B.erase X) (Finset.erase_ssubset hX)
      refine ⟨C, hC.trans (Finset.erase_subset X B), ?_, hlin⟩
      have hsub : ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := by
        intro p hp
        obtain ⟨hp₁, hp₂, hne, hcap⟩ := clash_mem.mp hp
        exact clash_mem.mpr ⟨mem_of_mem_erase hp₁, mem_of_mem_erase hp₂, hne, hcap⟩
      have hXYcl : (X,Y) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := clash_mem.mpr ⟨hX,hY,hXY,hb⟩
      have hb' : 2 ≤ (X ∩ Y).card := hb
      have hYXcl : (Y,X) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        clash_mem.mpr ⟨hY,hX,hXY.symm,by simpa only [inter_comm Y X] using hb'⟩
      have hXYnew : (X,Y) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).1
      have hYXnew : (Y,X) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).2.1
      have hne : (X,Y) ≠ (Y,X) := fun h => hXY (congrArg Prod.fst h)
      have hsub' : insert (X,Y) (insert (Y,X) (((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)))) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        insert_subset_iff.mpr ⟨hXYcl,insert_subset_iff.mpr ⟨hYXcl,hsub⟩⟩
      have hlt := card_le_card hsub'
      rw [card_insert_of_notMem (by simp [hne,hXYnew]),
        card_insert_of_notMem hYXnew] at hlt
      have hp := Finset.card_erase_of_mem hX
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨X,hX⟩
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L264-L302 (via LTS Wiki)
private theorem partners_bound {N : ℕ} (X : Finset (Fin N)) (hX : X.card = 4) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).card ≤ 3 * N ^ 2 := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let Qs := X.powersetCard 2
  let choices (Q : Finset (Fin N)) :=
    ((univ : Finset (Fin N)).powersetCard 2).image (fun R => Q ∪ R)
  change (U.filter _).card ≤ _
  have hsub : U.filter (fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card) ⊆ Qs.biUnion choices := by
    intro Y hY
    obtain ⟨hYu, _, hcut⟩ := mem_filter.mp hY
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hcut
    have hQX : Q ⊆ X := fun a ha => (mem_inter.mp (hQ ha)).1
    have hQY : Q ⊆ Y := fun a ha => (mem_inter.mp (hQ ha)).2
    have hYc : Y.card = 4 := (mem_powersetCard.mp hYu).2
    have hR : (Y \ Q).card = 2 := by
      rw [card_sdiff_of_subset hQY, hYc, hQc]
    refine mem_biUnion.mpr ⟨Q, mem_powersetCard.mpr ⟨hQX,hQc⟩,?_⟩
    exact mem_image.mpr ⟨Y \ Q, mem_powersetCard.mpr ⟨subset_univ _,hR⟩,
      union_sdiff_of_subset hQY⟩
  calc
    _ ≤ (Qs.biUnion choices).card := card_le_card hsub
    _ ≤ ∑ Q ∈ Qs, (choices Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ Qs, N.choose 2 := by
      apply sum_le_sum
      intro Q _
      have h := card_image_le (s := (univ : Finset (Fin N)).powersetCard 2)
        (f := fun R => Q ∪ R)
      simpa using h
    _ = 6 * N.choose 2 := by simp [Qs, sum_const, hX, smul_eq_mul,
      show Nat.choose 4 2 = 6 by decide]
    _ ≤ 3 * N^2 := by
      have h : 2 * N.choose 2 = N * (N-1) := by
        simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose N 2).symm
      have hle := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      rw [← h, ← pow_two] at hle
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L305-L331 (via LTS Wiki)
private theorem total_clashes {N : ℕ} :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ U.card * (3 * N ^ 2) := by
  classical
  dsimp only
  let U := (univ : Finset (Fin N)).powersetCard 4
  let row (X : Finset (Fin N)) :=
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).image (fun Y => (X,Y))
  change (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ _
  have hrs : ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = U.biUnion row := by
    ext p
    rcases p with ⟨X,Y⟩
    rw [clash_mem]
    simp only [mem_biUnion, row, mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hn,hc⟩
      exact ⟨X,hx,Y,⟨hy,hn,hc⟩,rfl,rfl⟩
    · rintro ⟨_, hx, _,⟨hy,hn,hc⟩,rfl,rfl⟩
      exact ⟨hx,hy,hn,hc⟩
  calc
    _ = (U.biUnion row).card := congrArg card hrs
    _ ≤ ∑ X ∈ U, (row X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ U, 3 * N ^ 2 := by
      apply sum_le_sum
      intro X hX
      exact card_image_le.trans (partners_bound X (mem_powersetCard.mp hX).2)
    _ = _ := by simp [sum_const, smul_eq_mul, U]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L334-L369 (via LTS Wiki)
private theorem pair_in_samples {A : Type*} [DecidableEq A] (U : Finset A)
    (K : ℕ) {X Y : A} (hX : X ∈ U) (hY : Y ∈ U) (hne : X ≠ Y) :
    ((U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B).card ≤
      (U.card - 2).choose (K - 2) := by
  classical
  let S := (U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B
  let T := (U \ {X,Y}).powersetCard (K-2)
  have hi : Set.InjOn (fun B : Finset A => B \ {X,Y}) (↑S) := by
    intro B hB C hC eq
    have hB' := (mem_filter.mp hB).2
    have hC' := (mem_filter.mp hC).2
    ext z
    by_cases h : z ∈ ({X,Y} : Finset A)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl|rfl <;> simp [hB',hC']
    · have eq' : B \ {X,Y} = C \ {X,Y} := eq
      simpa [h] using (show z ∈ B \ {X,Y} ↔ z ∈ C \ {X,Y} by rw [eq'])
  have hsub : S.image (fun B : Finset A => B \ {X,Y}) ⊆ T := by
    intro Z hZ
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hZ
    obtain ⟨hB',hbX,hbY⟩ := mem_filter.mp hB
    obtain ⟨hsub,hBc⟩ := mem_powersetCard.mp hB'
    have hpair : ({X,Y} : Finset A) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    exact mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, by
      simp [card_sdiff_of_subset hpair, hBc, hne]⟩
  have hn : ({X,Y} : Finset A) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hTc : T.card = (U.card-2).choose (K-2) := by
    simp [T, card_sdiff_of_subset hn, hne]
  rw [← hTc, ← card_image_of_injOn hi]
  exact card_le_card hsub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L372-L399 (via LTS Wiki)
private theorem clash_sum {V : Type*} [DecidableEq V] (U : Finset (Finset V)) (K : ℕ) :
    (∑ B ∈ U.powersetCard K, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) ≤
      (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * (U.card-2).choose (K-2) := by
  classical
  let S := U.powersetCard K
  have sf (B : Finset (Finset V)) (hB : B ∈ S) :
      ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B) := by
    have hsub := (mem_powersetCard.mp hB).1
    ext p
    rw [clash_mem, mem_filter, clash_mem]
    exact ⟨fun h => ⟨⟨hsub h.1,hsub h.2.1,h.2.2⟩,h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩⟩
  calc
    (∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) =
        ∑ B ∈ S, ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro B hB
      rw [sf B hB, sum_boole]
      simp
    _ = ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), ∑ B ∈ S, if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 :=
      sum_comm
    _ ≤ ∑ _p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), (U.card-2).choose (K-2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2,hne,_⟩ := clash_mem.mp hp
      rw [sum_boole]
      exact pair_in_samples U K h1 h2 hne
    _ = _ := by simp [sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L402-L411 (via LTS Wiki)
private theorem pair_choose_identity (M K : ℕ) (hK : 2 ≤ K) :
    M * (M-1) * (M-2).choose (K-2) = K * (K-1) * M.choose K := by
  have eq := congrArg (2 * ·) (Nat.choose_mul (n := M) (k := K) (s := 2) hK)
  have h (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  calc
    _ = 2 * (M.choose 2 * (M-2).choose (K-2)) := by rw [← h]; ring
    _ = 2 * (M.choose K * K.choose 2) := eq.symm
    _ = _ := by rw [← h K]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L413-L445 (via LTS Wiki)
private theorem choose4_lower {N : ℕ} (hN : 650 ≤ N) :
    24 * N ^ 3 < N.choose 4 - 1 := by
  have eq : 24 * N.choose 4 = N * (N-1) * (N-2) * (N-3) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using (Nat.descFactorial_eq_factorial_mul_choose N 4).symm
  have hprod : 199^3 * N^4 ≤ (200^3 * 24) * N.choose 4 := by
    calc
      _ = N*(199*N)*(199*N)*(199*N) := by ring
      _ ≤ N*(200*(N-1))*(200*(N-2))*(200*(N-3)) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
        · omega
      _ = _ := by
        rw [show (200 : ℕ)^3 * 24 * N.choose 4 = 200^3 * (24 * N.choose 4) by ring, eq]
        ring
  have hprod' : 199^3 * N^4 ≤ 199^3 * (25*N.choose 4) := by
    refine hprod.trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have lower : N^4 ≤ 25*N.choose 4 := Nat.le_of_mul_le_mul_left hprod' (by decide)
  have hn3 : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  have hstrict : 25*(24*N^3+1) < N^4 := by
    calc
      _ ≤ 25*(25*N^3) := by
        apply Nat.mul_le_mul_left
        omega
      _ = (25*25)*N^3 := by ring
      _ < N*N^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = N^4 := by ring
  have h := hstrict.trans_le lower
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L448-L512 (via LTS Wiki)
theorem collisions {N : ℕ} (hN : 650 ≤ N) :
    let U := (Finset.univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2 * (samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)).card
      < samples.card := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let S := U.powersetCard (2*N)
  let bad := S.filter fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1
  let M := U.card
  let K := 2*N
  let A := M.choose K
  let R := (M-2).choose (K-2)
  change 2 * bad.card < S.card
  have hS : S.card = A := card_powersetCard _ _
  have hM : M = N.choose 4 := by simp [M,U]
  have lower : 24 * N^3 < M-1 := hM ▸ choose4_lower hN
  have hK : 2 ≤ K := by dsimp [K]; omega
  have h3 : N ≤ N^3 := by
    calc
      N = N * 1 := by ring
      _ ≤ N * N^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = N^3 := by ring
  have hKM : K ≤ M := by dsimp [K]; omega
  have hA : 0 < A := Nat.choose_pos hKM
  have per_bd (B : Finset (Finset (Fin N))) (hB : B ∈ bad) : N ≤ (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := by
    obtain ⟨hBS, hbad⟩ := mem_filter.mp hB
    have hBc : B.card = 2*N := (mem_powersetCard.mp hBS).2
    obtain ⟨C,hsub,hcl,hlin⟩ := extract_linear B
    have hnot : C.card < 3*N/2 := by
      by_contra! h
      exact hbad ⟨C,mem_powerset.mpr hsub,h,hlin⟩
    omega
  have markov : bad.card * N ≤ M*(3*N^2)*R := by
    calc
      _ = ∑ _B ∈ bad, N := by simp [sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ bad, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := sum_le_sum per_bd
      _ ≤ ∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * R := clash_sum U K
      _ ≤ _ := Nat.mul_le_mul_right _ total_clashes
  have scale : ((M-1)*N) * bad.card ≤ (12*N^4) * A := by
    calc
      _ = (M-1)*(bad.card*N) := by ring
      _ ≤ (M-1)*(M*(3*N^2)*R) := Nat.mul_le_mul_left _ markov
      _ = (3*N^2)*(M*(M-1)*R) := by ring
      _ = (3*N^2)*(K*(K-1)*A) := by rw [pair_choose_identity M K hK]
      _ ≤ (3*N^2)*(K*K*A) := by
        gcongr
        exact Nat.sub_le _ _
      _ = (12*N^4)*A := by dsimp [K]; ring
  have strict : 24 * N^4 < (M-1)*N := by
    calc
      _ = (24*N^3)*N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right lower (by omega)
  rw [hS]
  by_contra! h
  have impossible : ((M-1)*N)*A ≤ (24*N^4)*A := calc
    _ ≤ ((M-1)*N)*(2*bad.card) := Nat.mul_le_mul_left _ h
    _ = 2*(((M-1)*N)*bad.card) := by ring
    _ ≤ 2*((12*N^4)*A) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right strict hA)) impossible

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L557-L572 (via LTS Wiki)
lemma paint_choice {n c h w : ℕ} (hn : 5 ≤ n) (hl : h+(n-1).choose 2 < c)
    (hu : c ≤ h+n.choose 2) (hw : w=1 ∨ w=2) :
    ∃ N b : ℕ, n ≤ N ∧ b ≤ 3*N/2 ∧ c+w*b = h+N.choose 2 := by
  have h0 : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have he := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,add_comm] at he
    exact he
  rcases hw with rfl|rfl
  · exact ⟨n,h+n.choose 2-c,le_rfl,by omega,by omega⟩
  · by_cases e : (h+n.choose 2-c)%2=0
    · exact ⟨n,(h+n.choose 2-c)/2,le_rfl,by omega,by omega⟩
    · have h1 : (n+1).choose 2 = n.choose 2 + n := by
        simpa [add_comm] using Nat.choose_succ_succ n 1
      have h2 : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
        exact (Nat.choose_succ_succ (n+1) 1).trans (by rw [Nat.choose_one_right,add_comm])
      exact ⟨n+2,(h+(n+2).choose 2-c)/2,by omega,by omega,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L592-L631 (via LTS Wiki)
theorem sparse_family {k N b : ℕ} (hk : 5 ≤ k) (hN : 112*(k+1) ≤ N)
    (hb : b ≤ 3*N/2) :
    ∃ B : Finset (Finset (Fin N)), B.card = b ∧
      (∀ X ∈ B, X.card = 4) ∧ (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) ∧
      ∀ S : Finset (Fin N), S.card = k+1 → 2*(B.filter (· ⊆ S)).card ≤ k := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let samples := U.powersetCard (2*N)
  let excess := samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
    k < 2*(B.filter (· ⊆ S)).card)
  let clashes := samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)
  have hc : 2*clashes.card < samples.card := collisions (by omega)
  have hM : 2*N ≤ N.choose 4 := by
    by_contra! hsmall
    have : samples.card = 0 := by simp [samples,U,Nat.choose_eq_zero_of_lt hsmall]
    omega
  have he : 2*excess.card < samples.card := dense_count (by omega : 4 ≤ k)
    (by omega : k+1 ≤ N) hM (union_arithmetic (by omega) hN)
  have hbad : ¬ samples ⊆ clashes ∪ excess := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨A,ha,hgood⟩ := not_subset.mp hbad
  have useful : ∃ C ∈ A.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
    by_contra bad
    exact hgood (mem_union_left _ (mem_filter.mpr ⟨ha,bad⟩))
  obtain ⟨C,hcA,hsize,hl⟩ := useful
  obtain ⟨B,hbc,hbe⟩ := exists_subset_card_eq (hb.trans hsize)
  have hba : B ⊆ A := hbc.trans (mem_powerset.mp hcA)
  refine ⟨B,hbe,?_,fun X hx Y hy => hl X (hbc hx) Y (hbc hy),?_⟩
  · intro X hx
    exact (mem_powersetCard.mp ((mem_powersetCard.mp ha).1 (hba hx))).2
  · intro S hs
    by_contra! hgt
    have hsub : B.filter (· ⊆ S) ⊆ A.filter (· ⊆ S) := filter_subset_filter _ hba
    have hlarge := lt_of_lt_of_le hgt (Nat.mul_le_mul_left 2 (card_le_card hsub))
    exact hgood (mem_union_right _ (mem_filter.mpr
      ⟨ha,S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hlarge⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L662-L736 (via LTS Wiki)
private theorem exists_repaint {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (left right : ι ↪ α) (separate : ∀ i j, left i ≠ right j) :
    ∃ paint : α → α, ∀ S : Finset α,
      (S.image paint).card = S.card - (univ.filter (fun i => left i ∈ S ∧ right i ∈ S)).card := by
  classical
  let paint (x : α) : α := if h : ∃ j, right j = x then left h.choose else x
  let doubleHits (S : Finset α) : Finset ι :=
    univ.filter (fun j => left j ∈ S ∧ right j ∈ S)
  let retained (S : Finset α) : Finset α := S \ (doubleHits S).image right

  have repaint_left (j : ι) : paint (left j) = left j := by
      have h : ¬ ∃ i, right i = left j := fun ⟨i, hi⟩ => separate j i hi.symm
      simp [paint, h]

  have repaint_right (j : ι) : paint (right j) = left j := by
      let h : ∃ i, right i = right j := ⟨j, rfl⟩
      dsimp only [paint]
      rw [dif_pos h, right.injective h.choose_spec]

  have repaint_unmatched {x : α} (h : ∀ j, right j ≠ x) : paint x = x := by
      simp [paint, not_exists.mpr h]

  have retained_image (S : Finset α) :
        (retained S).image (paint) = S.image (paint) := by
      refine Subset.antisymm (image_subset_image (sdiff_subset)) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      by_cases hr : x ∈ retained S
      · exact mem_image.mpr ⟨x, hr, rfl⟩
      · have hd : x ∈ (doubleHits S).image right := by
          by_contra notmem
          exact hr (mem_sdiff.mpr ⟨hx, notmem⟩)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
        have hleft : left i ∈ S := (mem_filter.mp hi).2.1
        have hkeep : left i ∈ retained S := by
          refine mem_sdiff.mpr ⟨hleft, ?_⟩
          rintro hbad
          obtain ⟨j, hj, hbad⟩ := mem_image.mp hbad
          exact separate i j hbad.symm
        exact mem_image.mpr ⟨left i, hkeep, by rw [repaint_left, repaint_right]⟩

  have injective_retained (S : Finset α) :
        Set.InjOn (paint) (retained S) := by
      intro x hx y hy equal
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      by_cases ex : ∃ i, right i = x
      · obtain ⟨i, rfl⟩ := ex
        rw [repaint_right] at equal
        by_cases ey : ∃ j, right j = y
        · obtain ⟨j, rfl⟩ := ey
          rw [repaint_right] at equal
          rw [left.injective equal]
        · rw [repaint_unmatched (not_exists.mp ey)] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hyS, hxS⟩
          exact False.elim ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨i, hits, rfl⟩))
      · rw [repaint_unmatched (not_exists.mp ex)] at equal
        by_cases ey : ∃ i, right i = y
        · obtain ⟨i, rfl⟩ := ey
          rw [repaint_right] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hxS, hyS⟩
          exact False.elim ((mem_sdiff.mp hy).2 (mem_image.mpr ⟨i, hits, rfl⟩))
        · rwa [repaint_unmatched (not_exists.mp ey)] at equal

  have palette_card (S : Finset α) :
        (S.image (paint)).card = S.card - (doubleHits S).card := by
      rw [← retained_image S, card_image_of_injOn (injective_retained S)]
      have subset : (doubleHits S).image right ⊆ S := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hi).2.2
      change (S \ (doubleHits S).image right).card = _
      rw [card_sdiff_of_subset subset, card_image_of_injective _ right.injective]

  exact ⟨paint, palette_card⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L738-L868 (via LTS Wiki)
theorem exists_internal_palette {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hf : ∀ X ∈ B, X.card = 4)
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1)
    {w : ℕ} (hw : w ≤ 2) :
    ∃ paint : Finset V → Finset V, ∀ S : Finset V,
      (((S.powersetCard 2).image paint).card =
        S.card.choose 2 - w * (B.filter (· ⊆ S)).card) ∧
      w * (B.filter (· ⊆ S)).card ≤ S.card.choose 2 := by
  classical
  let standardEdge : Fin 2 × Bool → Finset (Fin 4)
    | (0, false) => {0,1}
    | (0, true) => {2,3}
    | (1, false) => {0,2}
    | (1, true) => {1,3}

  have standard_injective : Function.Injective standardEdge := by
      intro x y h
      revert h
      revert y x
      decide

  have standard_size (p : Fin 2 × Bool) : (standardEdge p).card = 2 := by
      revert p
      decide

  have standard_cover (j : Fin 2) :
        standardEdge (j,false) ∪ standardEdge (j,true) = univ := by
      revert j
      decide

  let vertices (X : ↥B) : Fin 4 ↪ V :=
    (Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩

  have vertices_mem (X : ↥B) (i : Fin 4) : vertices X i ∈ X.val := by
      exact ((Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V))
        (by simpa using hf X.val X.property)).symm i).property

  have vertices_surj (X : ↥B) {v : V} (hv : v ∈ X.val) : ∃ i, vertices X i = v := by
      let e := Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)
      refine ⟨e ⟨v,hv⟩, ?_⟩
      change (e.symm (e ⟨v,hv⟩)).val = v
      rw [e.symm_apply_apply]

  let pairEdge (X : ↥B) (p : Fin 2 × Bool) : Finset V :=
    (standardEdge p).map (vertices X)

  have pair_subset (X : ↥B) (p : Fin 2 × Bool) : pairEdge X p ⊆ X.val := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact vertices_mem X i

  have pair_size (X : ↥B) (p : Fin 2 × Bool) : (pairEdge X p).card = 2 := by
      change ((standardEdge p).map (vertices X)).card = 2
      rw [card_map, standard_size]

  have pair_cover (X : ↥B) (j : Fin 2) :
        pairEdge X (j,false) ∪ pairEdge X (j,true) = X.val := by
      refine Subset.antisymm (union_subset (pair_subset X _) (pair_subset X _)) ?_
      intro v hv
      obtain ⟨i, rfl⟩ := vertices_surj X hv
      have hi : i ∈ standardEdge (j,false) ∪ standardEdge (j,true) := by rw [standard_cover]; exact mem_univ _
      exact mem_union.mpr ((mem_union.mp hi).imp (fun h => mem_map.mpr ⟨i,h,rfl⟩) (fun h => mem_map.mpr ⟨i,h,rfl⟩))

  have pair_unique {X Y : ↥B} {p q : Fin 2 × Bool} (eq : pairEdge X p = pairEdge Y q) : X = Y ∧ p = q := by
      have hXY : X.val = Y.val := by
        by_contra ne
        have hs : pairEdge X p ⊆ X.val ∩ Y.val := subset_inter
          (pair_subset X p) (eq ▸ pair_subset Y q)
        have hc := (card_le_card hs).trans (hp X.val X.property Y.val Y.property ne)
        rw [pair_size] at hc
        omega
      have hXY' : X = Y := Subtype.ext hXY
      subst Y
      exact ⟨rfl, standard_injective (Finset.map_injective (vertices X) eq)⟩

  let pairedSide (other : Bool) : (↥B × Fin w) ↪ Finset V :=
    ⟨fun i => pairEdge i.1 (Fin.castLE hw i.2, other), by
      intro i j eq
      obtain ⟨h1,h2⟩ := pair_unique eq
      exact Prod.ext h1 (Fin.ext (congrArg (fun p : Fin 2 × Bool => p.1.val) h2))⟩

  have pairedSide_separate (i j : ↥B × Fin w) :
        pairedSide false i ≠ pairedSide true j := by
      intro eq
      obtain ⟨_, h⟩ := pair_unique eq
      cases congrArg Prod.snd h

  let doubleHits (S : Finset V) : Finset (↥B × Fin w) :=
    univ.filter (fun i => pairedSide false i ∈ S.powersetCard 2 ∧
      pairedSide true i ∈ S.powersetCard 2)

  have hits_iff (S : Finset V) (i : ↥B × Fin w) :
        i ∈ doubleHits S ↔ i.1.val ⊆ S := by
      dsimp only [doubleHits]
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_powersetCard]
      change (pairEdge i.1 (Fin.castLE hw i.2,false) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,false)).card = 2) ∧
        (pairEdge i.1 (Fin.castLE hw i.2,true) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,true)).card = 2) ↔ _
      simp only [pair_size, and_true]
      rw [← union_subset_iff, pair_cover]

  have hits_count (S : Finset V) :
        (doubleHits S).card =
          (B.filter (· ⊆ S)).card*w := by
      let e : ↥(doubleHits S) ≃
          ↥(B.filter (· ⊆ S)) × Fin w :=
        { toFun := fun i => (⟨i.val.1.val, mem_filter.mpr ⟨i.val.1.property, (hits_iff S i.val).mp i.property⟩⟩, i.val.2)
          invFun := fun j => ⟨(⟨j.1.val,(mem_filter.mp j.1.property).1⟩,j.2),
            (hits_iff S _).mpr (mem_filter.mp j.1.property).2⟩
          left_inv := by intro i; rfl
          right_inv := by intro i; rfl }
      have counts := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at counts
      exact counts

  obtain ⟨paint, hpaint⟩ := exists_repaint (pairedSide false) (pairedSide true) pairedSide_separate
  refine ⟨paint, fun S => ⟨?_, ?_⟩⟩
  · rw [hpaint (S.powersetCard 2)]
    change (S.powersetCard 2).card - (doubleHits S).card = _
    rw [hits_count, card_powersetCard, Nat.mul_comm w]
  · have hsub : (doubleHits S).image (pairedSide true) ⊆ S.powersetCard 2 := by
      intro edge he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2.2
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ (pairedSide true).injective, hits_count,
      card_powersetCard, Nat.mul_comm ((B.filter (· ⊆ S)).card)] at hcard
    exact hcard

end Sparse

lemma edge_image {X A : Type} [DecidableEq X] [DecidableEq A] (L : Finset X → A) :
    ∃ a : Sym2 X → A, ∀ S : Finset X,
      ((S.sym2.filter fun e => ¬e.IsDiag).image a) = (S.powersetCard 2).image L := by
  let a := Sym2.lift ⟨fun x y => L {x,y}, fun x y => congrArg L (pair_comm x y)⟩
  refine ⟨a, fun S => ?_⟩
  ext c
  rw [mem_edges, mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact ⟨{x,y}, mem_powersetCard.mpr ⟨show ({x,y} : Finset X) ⊆ S from insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy⟩,rfl⟩
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact ⟨x,hs (by simp),y,hs (by simp),hxy,rfl⟩

/-- Use a common link or a blank link so the first dangerous loss is
odd. A sparse system of four-sets then rules out every larger size.
The counting argument follows @treybeathard-jpg's EricksonTail.avoid. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L1013-L1072 (via LTS Wiki)
lemma distant {n k u v : ℕ} (hfar : 112*(k+2) ≤ n+1)
    (hu : 2 ≤ u) (hun : u ≤ n) (hv : 2 ≤ v) (hq : v+2 ≤ k) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨d,o,hd,ho,odd⟩ : ∃ (d : ℕ) (o : Option Unit), d ≤ 1 ∧
      (eraseNone {o}).card = d ∧ Odd (k-v+d) := by
    by_cases h : (k-v)%2 = 0
    · exact ⟨1,some (),by decide,by decide,(k-v)/2,by omega⟩
    · exact ⟨0,none,by decide,by decide,(k-v)/2,by omega⟩
  obtain ⟨N,b,hN,hb,eq⟩ := Sparse.paint_choice (n := n+1) (c := n.choose 2 + u)
    (h := d) (w := 2) (by omega) (by simp; omega) (by rw [next_triangle]; omega) (by omega)
  obtain ⟨B,hB,hf,hp,hs⟩ := Sparse.sparse_family (k := k+1) (by omega)
    (show 112*(k+1+1) ≤ N by omega) hb
  obtain ⟨L,counts⟩ := Sparse.exists_internal_palette B hf hp (le_refl 2)
  obtain ⟨a,ha⟩ := edge_image L
  obtain ⟨h,hh⟩ := decorate a (fun _ => o)
  have hc (S : Finset (Fin N)) (hn : S.Nonempty) :
      (eraseNone (S.sym2.image h)).card + 2 * (B.filter (· ⊆ S)).card =
        S.card.choose 2 + d := by
    rw [hh,ha,image_const hn,ho,(counts S).1]
    have := (counts S).2
    omega
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have : 0 < N := by omega
    have hu' := hc univ (card_pos.mp (by simpa using this))
    have full : B.filter (· ⊆ (univ : Finset (Fin N))) = B := by simp
    rw [full,hB,card_univ,Fintype.card_fin] at hu'
    omega
  · intro S eqS
    have pos : 0 < S.card := by
      by_contra! hle
      have bd := palette_bound h S
      rw [eqS,show S.card = 0 by omega] at bd
      change k.choose 2 + v ≤ 0 at bd
      omega
    have he := hc S (card_pos.mp pos)
    rw [eqS] at he
    rcases lt_trichotomy S.card (k+1) with lt | same | gt
    · have hsmall := Nat.choose_le_choose 2 (show S.card ≤ k by omega)
      omega
    · rw [same,next_triangle] at he
      obtain ⟨z,hz⟩ := odd
      omega
    · obtain ⟨T,ts,ht⟩ := exists_subset_card_eq (s := S) (n := k+1+1) gt
      have hg := card_le_card (palette_mono h ts)
      have ht' := hc T (card_pos.mp (by omega))
      have ht'' := hs T ht
      rw [eqS] at hg
      rw [ht,next_triangle,next_triangle] at ht'
      omega

/-- A design uses one distinct pair of edges per row. Matching the two
colors of a row loses a color exactly when both edges are present. Only
one cardinality needs the full design bound. -/
lemma design_suffices {n k p q u v : ℕ} (hn : u+p = n) (hk : v+q = k)
    (_hv : 2 ≤ v) (hq : 2 ≤ q)
    (H : ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨w,_,hw,ℓ,hl,L,R,he,hd,hS⟩ := H
  obtain ⟨paint,hpaint⟩ := Sparse.exists_repaint L R hd
  obtain ⟨a,ha⟩ := edge_image paint
  obtain ⟨h,hh⟩ := decorate a (some ∘ ℓ)
  let hits (S : Finset (Fin (n+1))) := univ.filter fun i => L i ⊆ S ∧ R i ⊆ S
  have hc (S) : (eraseNone (S.sym2.image h)).card + (hits S).card =
      S.card.choose 2 + (S.image ℓ).card := by
    have eq : univ.filter (fun i => L i ∈ S.powersetCard 2 ∧ R i ∈ S.powersetCard 2) =
        hits S := by
      ext i
      simp only [hits,mem_filter,mem_powersetCard,(he i).1,(he i).2,and_true]
    have sub : (hits S).image L ⊆ S.powersetCard 2 := by
      rintro _ hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hi).2.1,(he i).1⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ L.injective,card_powersetCard] at le
    rw [hh,ha,hpaint,eq,card_powersetCard,← image_image,eraseNone_image_some]
    omega
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have full := hc univ
    have hu : hits univ = univ := by simp [hits]
    rw [hu,image_univ_of_surjective hl,card_univ,card_univ,card_univ,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,next_triangle] at full
    omega
  · intro S eq
    have hc' := hc S
    rw [eq] at hc'
    have h₀ : (S.image ℓ).card ≤ w := by simpa using card_le_univ (S.image ℓ)
    rcases lt_trichotomy S.card (k+1) with lt | same | gt
    · have hsmall := Nat.choose_le_choose 2 (show S.card ≤ k by omega)
      omega
    · have he' : (hits S).card < q + (S.image ℓ).card := (hS S).2 same
      rw [same,next_triangle] at hc'
      omega
    · obtain ⟨T,ts,ht⟩ := exists_subset_card_eq (s := S) (n := k+1+1) gt
      have hg := card_le_card (palette_mono h ts)
      have ht' := hc T
      have small : (hits T).card ≤ T.card := (hS T).1
      have pos := card_pos.mpr ((card_pos.mp (show 0 < T.card by omega)).image ℓ)
      rw [eq] at hg
      rw [ht,next_triangle,next_triangle] at ht'
      omega

/-- The two top values of a triangular interval, after the small cases
and the automatic link-color construction. -/
def H1 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → q ≤ 1 → 0 < v → v ≤ u → q ≤ p →
    4 ≤ k.choose 2 + v → k.choose 2 + v < n.choose 2 + u →
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v

/-- A design of single losses for small v. Consecutive four-vertex
windows with periodic link colors are a candidate here. -/
def H2 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → 2 ≤ q → 2 ≤ v → q ≤ p →
    v+k-1 ≤ u → (v+1)^2 < 12*(k+1) →
    ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)

/-- The remaining bounded-ratio design problem. Both the separation
of the triangular indices and the column capacity bound are required
of the input. All quantification after the parameters is finite. -/
def H3 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → 2 ≤ q → 13 ≤ v → q ≤ p →
    v+k-1 ≤ u → k+(p-q)*((k-2)/(q-1)) ≤ n →
    n+1 < 112*(k+2) → 12*(k+1) ≤ (v+1)^2 →
    ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)

lemma coordinates {U : ℕ} (h : 0 < U) :
    ∃ n u p : ℕ, U = n.choose 2 + u ∧ 0 < u ∧ u+p = n := by
  have hex : ∃ j : ℕ, U ≤ (j+1).choose 2 :=
    ⟨U, by rw [next_triangle]; omega⟩
  let n := Nat.find hex
  have hu : U ≤ (n+1).choose 2 := Nat.find_spec hex
  rw [next_triangle] at hu
  have hl : n.choose 2 < U := by
    by_cases hz : n = 0
    · rw [hz]; exact h
    · have hp := Nat.find_min hex (m := n-1) (show n-1 < n by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hp
      omega
  exact ⟨n,U-n.choose 2,n-(U-n.choose 2),by omega,by omega,by omega⟩

lemma all_cores (h₁ : H1) (h₂ : H2) (h₃ : H3) (U V : ℕ) (hv : 2 ≤ V) (hlt : V < U) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V := by
  induction U using Nat.strong_induction_on generalizing V with
  | h U ih =>
    by_cases e : V = 2
    · subst V
      exact two_or_three (B := U) (d := 0) hlt none (by decide)
    by_cases e' : V = 3
    · subst V
      have h := two_or_three (B := U-1) (d := 1) (by omega) (some ()) (by decide)
      rw [Nat.sub_add_cancel (show 1 ≤ U by omega)] at h
      exact h
    obtain ⟨n,u,p,rfl,hu,hn⟩ := coordinates (show 0 < U by omega)
    obtain ⟨k,v,q,rfl,hv',hk⟩ := coordinates (show 0 < V by omega)
    have hK : 2 ≤ k := by
      by_contra! h
      have := Nat.choose_le_choose 2 (show k ≤ 2 by omega)
      rw [Nat.choose_self] at this
      omega
    by_cases gap : n+v < k+u ∨ u < v
    · exact unequal_remainders hu (by omega) hv' (by omega) gap
    have pq : q ≤ p := by omega
    by_cases top : q ≤ 1
    · exact h₁ n k p q u v hn hk top hv' (by omega) pq (by omega) hlt
    by_cases diag : u = v
    · subst u
      have kn : k < n := by
        by_contra! h
        have := Nat.choose_le_choose 2 h
        omega
      exact diagonal_path kn hv' (by omega)
    by_cases unit : v = 1
    · subst v
      exact first_remainder hK (by omega) (by omega)
    by_cases close : u < v+k-1
    · have nc := Nat.choose_pos (show 2 ≤ n by omega)
      exact remove_triangle (by omega) close (ih u (by omega) v (by omega) (by omega))
    by_cases short : n < k + (p-q)*((k-2)/(q-1))
    · exact forest_gap hn hk hu hv' (by omega) pq short
    by_cases far : 112*(k+2) ≤ n+1
    · exact distant far (by omega) (by omega) (by omega) (by omega)
    apply design_suffices hn hk (by omega) (by omega)
    by_cases small : (v+1)^2 < 12*(k+1)
    · exact h₂ n k p q u v hn hk (by omega) (by omega) pq (by omega) small
    · have hbig : 13 ≤ v := by
        by_contra! hle
        have hsq := Nat.mul_le_mul_right v (show v ≤ 12 by omega)
        nlinarith [show v+2 ≤ k by omega, le_of_not_gt small]
      exact h₃ n k p q u v hn hk (by omega) hbig pq (by omega)
        (le_of_not_gt short) (lt_of_not_ge far) (le_of_not_gt small)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_exact_colorings_of_graphs.main := by
  intro h₁ h₂ h₃ c m hm hmc
  constructor
  · intro hp
    by_contra! h
    have bad := expand_core (all_cores h₁ h₂ h₃ (c-1) (m-1) (by omega) (by omega))
    rw [Nat.sub_add_cancel (show 1 ≤ c by omega),Nat.sub_add_cancel hm] at bad
    exact bad hp
  -- Positive cases as in @Air-crypto's R2.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-exact-colorings-of-graphs.R2.lean (via LTS Wiki)
  · rintro (rfl | rfl | rfl)
    · intro col _
      obtain ⟨d, _, T, hT, _, hmono, _⟩ := stableTail col ∅
      refine ⟨T, hT, ?_⟩
      have h : colorsOn col T = {d} := by
        ext k
        simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, y, hy, hne, rfl⟩
          exact hmono x hx y hy hne
        · intro hk
          subst k
          obtain ⟨x,hx,y,hy,hne⟩ := hT.nontrivial
          exact ⟨x,hx,y,hy,hne,hmono x hx y hy hne⟩
      rw [h, Set.ncard_singleton]
    · exact twoColorsFromTail hmc
    · intro col hcol
      refine ⟨Set.univ, Set.infinite_univ, ?_⟩
      rw [hcol, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end EricksonCore

section

-- Credit: @Valdemar1703
-- Related reduction: https://github.com/lefttosolve2/open-math-agents/pull/371455
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Avoiding either of the two largest counts in a triangular interval

Use blank links for a deficit of one and one common link color for a
deficit of zero. It now suffices to avoid one less than a triangular
number on the internal edges. A chain of four-vertex windows handles
every required total loss, with wrap at the end in one case.
-/

open Finset
open EricksonCore

namespace ColorDeficits

-- Credit: @treybeathard-jpg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L662-L736 (via LTS Wiki)
private theorem exists_repaint {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (left right : ι ↪ α) (separate : ∀ i j, left i ≠ right j) :
    ∃ paint : α → α, ∀ S : Finset α,
      (S.image paint).card = S.card - (univ.filter (fun i => left i ∈ S ∧ right i ∈ S)).card := by
  classical
  let paint (x : α) : α := if h : ∃ j, right j = x then left h.choose else x
  let doubleHits (S : Finset α) : Finset ι :=
    univ.filter (fun j => left j ∈ S ∧ right j ∈ S)
  let retained (S : Finset α) : Finset α := S \ (doubleHits S).image right

  have repaint_left (j : ι) : paint (left j) = left j := by
      have h : ¬ ∃ i, right i = left j := fun ⟨i, hi⟩ => separate j i hi.symm
      simp [paint, h]

  have repaint_right (j : ι) : paint (right j) = left j := by
      let h : ∃ i, right i = right j := ⟨j, rfl⟩
      dsimp only [paint]
      rw [dif_pos h, right.injective h.choose_spec]

  have repaint_unmatched {x : α} (h : ∀ j, right j ≠ x) : paint x = x := by
      simp [paint, not_exists.mpr h]

  have retained_image (S : Finset α) :
        (retained S).image (paint) = S.image (paint) := by
      refine Subset.antisymm (image_subset_image (sdiff_subset)) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      by_cases hr : x ∈ retained S
      · exact mem_image.mpr ⟨x, hr, rfl⟩
      · have hd : x ∈ (doubleHits S).image right := by
          by_contra notmem
          exact hr (mem_sdiff.mpr ⟨hx, notmem⟩)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
        have hleft : left i ∈ S := (mem_filter.mp hi).2.1
        have hkeep : left i ∈ retained S := by
          refine mem_sdiff.mpr ⟨hleft, ?_⟩
          rintro hbad
          obtain ⟨j, hj, hbad⟩ := mem_image.mp hbad
          exact separate i j hbad.symm
        exact mem_image.mpr ⟨left i, hkeep, by rw [repaint_left, repaint_right]⟩

  have injective_retained (S : Finset α) :
        Set.InjOn (paint) (retained S) := by
      intro x hx y hy equal
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      by_cases ex : ∃ i, right i = x
      · obtain ⟨i, rfl⟩ := ex
        rw [repaint_right] at equal
        by_cases ey : ∃ j, right j = y
        · obtain ⟨j, rfl⟩ := ey
          rw [repaint_right] at equal
          rw [left.injective equal]
        · rw [repaint_unmatched (not_exists.mp ey)] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hyS, hxS⟩
          exact False.elim ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨i, hits, rfl⟩))
      · rw [repaint_unmatched (not_exists.mp ex)] at equal
        by_cases ey : ∃ i, right i = y
        · obtain ⟨i, rfl⟩ := ey
          rw [repaint_right] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hxS, hyS⟩
          exact False.elim ((mem_sdiff.mp hy).2 (mem_image.mpr ⟨i, hits, rfl⟩))
        · rwa [repaint_unmatched (not_exists.mp ey)] at equal

  have palette_card (S : Finset α) :
        (S.image (paint)).card = S.card - (doubleHits S).card := by
      rw [← retained_image S, card_image_of_injOn (injective_retained S)]
      have subset : (doubleHits S).image right ⊆ S := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hi).2.2
      change (S \ (doubleHits S).image right).card = _
      rw [card_sdiff_of_subset subset, card_image_of_injective _ right.injective]

  exact ⟨paint, palette_card⟩

/-- A position on the N-cycle. Only the very last window can wrap. -/
def pos (N : ℕ) [NeZero N] (x : ℕ) : Fin N := ⟨x%N,Nat.mod_lt _ (NeZero.pos _)⟩

lemma pos_id {N : ℕ} [NeZero N] (i : Fin N) : pos N i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma pos_val {N : ℕ} [NeZero N] {x : ℕ} (h : x < 2*N) :
    (pos N x).val = if x < N then x else x-N := by
  change x%N = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (show x ≥ N by omega),Nat.mod_eq_of_lt (by omega : x-N < N)]

def edge (N : ℕ) [NeZero N] (z : ℕ × ℕ) : Finset (Fin N) :=
  {pos N z.1, pos N (z.1+z.2)}

def valid (N : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 < N ∧ 1 ≤ z.2 ∧ z.2 ≤ 3 ∧ (z.1+z.2 < N ∨ 6 ≤ N) ∧ (z.2 = 3 → z.1%2 = 0)

lemma is_edge {N : ℕ} [NeZero N] {x : ℕ × ℕ} (h : valid N x) :
    (edge N x).card = 2 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
  apply card_pair
  intro e
  have he := congrArg Fin.val e
  rw [pos_val (by omega), pos_val (by omega)] at he
  split_ifs at he <;> omega

/-- Two such descriptions cannot give the same undirected edge in opposite
orientations. The sole length ambiguity at N=6 is excluded by parity. -/
lemma unique_edge {N : ℕ} [NeZero N] {x y : ℕ × ℕ} (hx : valid N x)
    (hy : valid N y) (eq : edge N x = edge N y) : x = y := by
  have ha : pos N x.1 ∈ edge N y := eq ▸ (show pos N x.1 ∈ edge N x by simp [edge])
  have hb : pos N (x.1+x.2) ∈ edge N y :=
    eq ▸ (show pos N (x.1+x.2) ∈ edge N x by simp [edge])
  have hc : pos N y.1 ∈ edge N x := by rw [eq]; simp [edge]
  obtain ⟨a,b,c,d,e⟩ := hx
  obtain ⟨f,g,h,i,j⟩ := hy
  have va : (pos N x.1).val = x.1 := Nat.mod_eq_of_lt a
  have vb : (pos N y.1).val = y.1 := Nat.mod_eq_of_lt f
  have vc := pos_val (by omega : x.1+x.2 < 2*N)
  have vd := pos_val (by omega : y.1+y.2 < 2*N)
  simp only [edge, mem_insert, mem_singleton, Fin.ext_iff, va, vb, vc, vd] at ha hb hc
  apply Prod.ext <;> split_ifs at ha hb hc <;> omega

/-- Group the row indices in pairs, appending a final odd row to
the preceding pair. -/
def base (D i : ℕ) := if i+1 = D ∧ i%2 = 0 then i-2 else i-i%2

lemma shape {D i : ℕ} (hd : 2 ≤ D) (hi : i < D) :
    let a := base D i
    a%2 = 0 ∧ a+1 < D ∧ a ≤ i ∧ i ≤ a+2 ∧ (i = a+2 → i+1 = D) := by
  unfold base
  split <;> dsimp <;> omega

lemma base_even {D a : ℕ} (ha : a%2 = 0) (h : a+1 < D) :
    base D a = a ∧ base D (a+1) = a := by
  unfold base
  split_ifs <;> omega

/-- Use lengths 2 and 2, then 3 and 1, then optionally 1 and 1. -/
def first (D i : ℕ) : ℕ × ℕ :=
  (base D i, if i = base D i then 2 else if i = base D i+1 then 3 else 1)

def second (D i : ℕ) : ℕ × ℕ :=
  (if i = base D i+2 then base D i+2 else base D i+1, if i = base D i then 2 else 1)

lemma codes {N D i : ℕ} (hd : 2 ≤ D) (fit : D+3 ≤ N ∨ D = N ∧ 6 ≤ N)
    (hi : i < D) : valid N (first D i) ∧ valid N (second D i) := by
  have := shape hd hi
  simp only [valid,first,second]
  split_ifs <;> omega

lemma codes_distinct {D i j : ℕ} (hd : 2 ≤ D) (hi : i < D) (hj : j < D) :
    (first D i = first D j → i = j) ∧ (second D i = second D j → i = j) ∧
      first D i ≠ second D j := by
  have := shape hd hi
  have := shape hd hj
  refine ⟨?_,?_,?_⟩ <;> intro he <;>
    simp only [first,second,Prod.mk.injEq] at he <;>
    split_ifs at he <;> omega

section Rows

variable {N D : ℕ} [NeZero N]

def full (S : Finset (Fin N)) (a : ℕ) : Prop :=
  pos N a ∈ S ∧ pos N (a+1) ∈ S ∧ pos N (a+2) ∈ S ∧ pos N (a+3) ∈ S

lemma completes {i : ℕ} (S : Finset (Fin N)) (hd : 2 ≤ D) (hi : i < D) :
    edge N (first D i) ⊆ S ∧ edge N (second D i) ⊆ S ↔ full S (base D i) := by
  let a := base D i
  have hh : a ≤ i ∧ i ≤ a+2 := ⟨(shape hd hi).2.2.1,(shape hd hi).2.2.2.1⟩
  have hcase : i = a ∨ i = a+1 ∨ i = a+2 := by omega
  change i = base D i ∨ i = base D i+1 ∨ i = base D i+2 at hcase
  rcases hcase with h|h|h
  · have h' : i ≠ base D i+2 := by omega
    simp only [first,second,if_pos h,if_neg h',edge,insert_subset_iff,singleton_subset_iff,
      full,Nat.add_assoc]
    tauto
  · have h' : i ≠ base D i+2 := by omega
    have h'' : i ≠ base D i := by omega
    simp only [first,second,if_pos h,if_neg h',if_neg h'',edge,insert_subset_iff,
      singleton_subset_iff,full,Nat.add_assoc]
    tauto
  · have h' : i ≠ base D i+1 := by omega
    have h'' : i ≠ base D i := by omega
    simp only [first,second,if_pos h,if_neg h',if_neg h'',edge,insert_subset_iff,
      singleton_subset_iff,full,Nat.add_assoc]
    tauto

lemma index_mem_next {i : ℕ} {S : Finset (Fin N)} (hd : 2 ≤ D) (hi : i < D)
    (hf : full S (base D i)) : pos N i ∈ S ∧ pos N (i+1) ∈ S := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hf
  have hh := shape hd hi
  rcases (show i = base D i ∨ i = base D i+1 ∨ i = base D i+2 by omega) with e | e | e
  · rw [e]; exact ⟨h₀,h₁⟩
  · rw [e]; exact ⟨h₁,h₂⟩
  · rw [e]; exact ⟨h₂,h₃⟩

lemma all_if_successors {S : Finset (Fin N)} (hs : S.Nonempty)
    (step : ∀ i ∈ S, pos N (i.val+1) ∈ S) : S = univ := by
  have forward (x : Fin N) (hx : x ∈ S) (t : ℕ) (ht : x.val+t < N) :
      pos N (x.val+t) ∈ S := by
    induction t with
    | zero => simpa [pos_id] using hx
    | succ t ih =>
      have h := step _ (ih (by omega))
      have he : (pos N (x.val+t)).val = x.val+t := Nat.mod_eq_of_lt (by omega)
      rw [he] at h
      exact h
  obtain ⟨x,hx⟩ := hs
  have last : pos N (N-1) ∈ S := by
    have h := forward x hx (N-1-x.val) (by omega)
    rw [show x.val+(N-1-x.val) = N-1 by omega] at h
    exact h
  have zero := step _ last
  have hn : 0 < N := NeZero.pos N
  have lastval : (pos N (N-1)).val = N-1 := Nat.mod_eq_of_lt (show N-1 < N by omega)
  rw [lastval,Nat.sub_add_cancel (show 1 ≤ N by omega)] at zero
  have zval : (pos N N).val = 0 := Nat.mod_self _
  apply eq_univ_of_forall
  intro y
  have h := forward _ zero y.val (by omega)
  rwa [zval,zero_add,pos_id] at h

/-- Row i charges vertex i. If the bound by the size of the selected
set is attained, each selected vertex forces its successor. -/
lemma loss_bounds (hd : 2 ≤ D) (hN : D ≤ N)
    (S : Finset (Fin N)) (A : Finset (Fin D))
    (ha : ∀ i, i ∈ A ↔ full S (base D i.val)) :
    A.card ≠ 1 ∧ A.card ≤ S.card ∧ (A.card = S.card → S.Nonempty → S = univ) := by
  let incl (i : Fin D) : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt hN⟩
  have hp (i : Fin D) : pos N i.val = incl i :=
    Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hN))
  have sub : A.image incl ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← hp]
    exact (index_mem_next hd i.isLt ((ha i).mp hi)).1
  have inj : Function.Injective incl := fun _ _ he =>
    Fin.ext (congrArg (@Fin.val N) he)
  have size := card_image_of_injective A inj
  refine ⟨?_,size.ge.trans (card_le_card sub),?_⟩
  · intro one
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
    have h := (ha i).mp hi
    have st := shape hd i.isLt
    obtain ⟨e₀,e₁⟩ := base_even st.1 st.2.1
    let x : Fin D := ⟨base D i.val,by omega⟩
    let y : Fin D := ⟨base D i.val+1,st.2.1⟩
    have hx : x ∈ A := (ha x).mpr (by change full S (base D (base D i.val)); rwa [e₀])
    have hy : y ∈ A := (ha y).mpr (by change full S (base D (base D i.val+1)); rwa [e₁])
    have he := (card_le_one.mp one.le) x hx y hy
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (congrArg Fin.val he)
  · intro eq ne
    have whole := eq_of_subset_of_card_le sub (by omega)
    refine all_if_successors ne ?_
    intro x hx
    rw [← whole] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (index_mem_next hd i.isLt ((ha i).mp hi)).2

end Rows

lemma chain {N D k U V σ : ℕ} (hk : 3 ≤ k)
    (hd : 2 ≤ D) (fit : D+3 ≤ N ∨ D = N ∧ 6 ≤ N)
    (b : Option Unit) (hb : (eraseNone {b}).card = σ)
    (hu : N.choose 2 + σ = U + D) (hv : V+1 = (k+1).choose 2 + σ)
    (hpos : 0 < V) (hlt : V < U) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V := by
  have : NeZero N := ⟨by omega⟩
  let L : Fin D ↪ Finset (Fin N) := ⟨fun i => edge N (first D i.val), by
    intro i j eq
    exact Fin.ext ((codes_distinct hd i.isLt j.isLt).1
      (unique_edge (codes hd fit i.isLt).1 (codes hd fit j.isLt).1 eq))⟩
  let R : Fin D ↪ Finset (Fin N) := ⟨fun i => edge N (second D i.val), by
    intro i j eq
    exact Fin.ext ((codes_distinct hd i.isLt j.isLt).2.1
      (unique_edge (codes hd fit i.isLt).2 (codes hd fit j.isLt).2 eq))⟩
  have sep (i j) : L i ≠ R j := fun eq => (codes_distinct hd i.isLt j.isLt).2.2
    (unique_edge (codes hd fit i.isLt).1 (codes hd fit j.isLt).2 eq)
  obtain ⟨paint,hpaint⟩ := exists_repaint L R sep
  obtain ⟨a,ha⟩ := edge_image paint
  obtain ⟨f,hf⟩ := decorate a (fun _ => b)
  let hits (S : Finset (Fin N)) :=
    univ.filter (fun i => L i ∈ S.powersetCard 2 ∧ R i ∈ S.powersetCard 2)
  have he (S) (i : Fin D) : i ∈ hits S ↔ full S (base D i.val) := by
    have hl : (L i).card = 2 := is_edge (codes hd fit i.isLt).1
    have hr : (R i).card = 2 := is_edge (codes hd fit i.isLt).2
    simp only [hits,mem_filter,mem_univ,true_and,mem_powersetCard,hl,hr,and_true]
    exact completes S hd i.isLt
  have count (S) (ne : S.Nonempty) :
      (eraseNone (S.sym2.image f)).card + (hits S).card = S.card.choose 2 + σ := by
    have sub : (hits S).image L ⊆ S.powersetCard 2 := by
      intro e he'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
      exact (mem_filter.mp hi).2.1
    have cap := card_le_card sub
    rw [card_image_of_injective _ L.injective,card_powersetCard] at cap
    rw [hf,ha,hpaint,card_powersetCard,image_const ne,hb]
    change S.card.choose 2 - (hits S).card + σ + (hits S).card = _
    omega
  have globe : (eraseNone (univ.sym2.image f)).card = U := by
    have all : hits univ = univ := by
      apply eq_univ_of_forall
      intro i
      exact (he _ i).mpr (by simp [full])
    have nh : 0 < (univ : Finset (Fin N)).card := by
      rw [card_univ,Fintype.card_fin]; omega
    have ht := count _ (card_pos.mp nh)
    rw [all,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at ht
    omega
  refine ⟨_,_,inferInstance,inferInstance,f,globe,?_⟩
  intro S eq
  have ne : S.Nonempty := by
    refine card_pos.mp ?_
    by_contra! h
    have lim := palette_bound f S
    rw [eq,show S.card = 0 by omega] at lim
    change V ≤ 0 at lim
    omega
  have ct := count S ne
  rw [eq] at ct
  obtain ⟨one,le,all⟩ := loss_bounds hd (show D ≤ N by omega) S (hits S) (he S)
  have strict : (hits S).card < S.card := by
    refine lt_of_le_of_ne le ?_
    intro h
    rw [all h ne,globe] at eq
    omega
  rw [next_triangle] at hv
  rcases lt_trichotomy S.card (k+1) with lo | same | hi
  · have := Nat.choose_le_choose 2 (show S.card ≤ k by omega)
    omega
  · rw [same,next_triangle] at ct
    omega
  · have bound := Nat.choose_le_choose 2 (show k+1 ≤ S.card-1 by omega)
    rw [next_triangle] at bound
    have step := next_triangle (S.card-1)
    rw [Nat.sub_add_cancel (show 1 ≤ S.card by omega)] at step
    omega

end ColorDeficits

open ColorDeficits

theorem resolvedCase1 : EricksonCore.H1 := by
  intro n k p q u v hn hk hq hv hu hp hv4 hlt
  have hk3 : 3 ≤ k := by
    by_contra! h
    have := Nat.choose_le_choose 2 (show k ≤ 2 by omega)
    rw [Nat.choose_self] at this
    omega
  have kn : k < n := by
    by_contra! h
    have he := Nat.choose_le_choose 2 h
    omega
  obtain ⟨b,hb⟩ : ∃ b : Option Unit, (eraseNone {b}).card = 1-q := by
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact ⟨some (),by decide⟩
    · exact ⟨none,by decide⟩
  have goal : k.choose 2 + v + 1 = (k+1).choose 2 + (1-q) := by rw [next_triangle]; omega
  by_cases e : p = q
  · refine chain (N := n+2) (D := n+2) hk3 (by omega) (by omega) b hb ?_ goal (by omega) hlt
    rw [next_triangle,next_triangle]
    omega
  · refine chain (N := n+1) (D := p+1-q) hk3 (by omega) (by omega) b hb ?_ goal (by omega) hlt
    rw [next_triangle]
    omega

end

section

-- Credit: @Valdemar1703
-- Related reduction: https://github.com/lefttosolve2/open-math-agents/pull/371455
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Four consecutive positions and periodic link colors

A row pairs the edge of length three in its interval with the middle
edge. It is counted precisely when all four positions are selected.

The loss of starts in passing from length i to length i+1 decreases
with i. If the selection sees h colors and misses a color, no run
has length greater than h. Thus the first three losses sum to at least
3/h of the size of the selection when h ≥ 3.
-/

open Finset
namespace ColorWindows

/-- Starting positions for full intervals of length d + 1 in S. -/
def starts (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  S.filter (fun x => ∀ j ∈ range (d+1), x+j ∈ S)

lemma mem_starts {x d : ℕ} {S : Finset ℕ} :
    x ∈ starts S d ↔ ∀ j ≤ d, x+j ∈ S := by
  constructor
  · intro hx j hj
    exact (mem_filter.mp hx).2 j (mem_range.mpr (by omega))
  · intro h
    exact mem_filter.mpr ⟨by simpa using h 0 (Nat.zero_le _),
      fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))⟩

lemma starts_zero (S : Finset ℕ) : starts S 0 = S := by
  ext x
  simp [mem_starts]

lemma shorter (S : Finset ℕ) {a b : ℕ} (h : a ≤ b) : starts S b ⊆ starts S a :=
  fun _ hx => mem_starts.mpr fun j hj => mem_starts.mp hx j (hj.trans h)

lemma advance {S : Finset ℕ} {d x : ℕ} (hx : x ∈ starts S (d+1)) :
    x+1 ∈ starts S d := by
  rw [mem_starts]
  intro j hj
  rw [add_assoc]
  exact mem_starts.mp hx (1+j) (by omega)

lemma shrink (S : Finset ℕ) (d : ℕ) (hn : (starts S d).Nonempty) :
    (starts S (d+1)).card < (starts S d).card := by
  apply card_lt_card
  refine ⟨shorter S (by omega),?_⟩
  intro sub
  let z := (starts S d).max' hn
  have hz : z ∈ starts S d := max'_mem _ _
  have ge : z+1 ≤ z := le_max' _ _ (advance (sub hz))
  omega

lemma last_three (S : Finset ℕ) (h : 3 ≤ S.card) :
    (starts S 3).card + 3 ≤ S.card := by
  by_cases hn : (starts S 3).Nonempty
  · have h₀ := shrink S 0 (hn.mono (shorter S (by decide)))
    have h₁ := shrink S 1 (hn.mono (shorter S (by decide)))
    have h₂ := shrink S 2 (hn.mono (shorter S (by decide)))
    rw [starts_zero] at h₀
    norm_num at h₀ h₁ h₂
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

/-- Shifting a lost start by one gives a start lost one step earlier. -/
lemma losses (S : Finset ℕ) (d : ℕ) :
    (starts S (d+1) \ starts S (d+2)).card ≤
      (starts S d \ starts S (d+1)).card := by
  refine card_le_card_of_injOn Nat.succ ?_ Nat.succ_injective.injOn
  intro x hx
  obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨advance hy,fun h => hz (mem_starts.mpr ?_)⟩
  rintro (_|j) hj
  · exact mem_starts.mp hy 0 (by omega)
  · rw [show x+j.succ = x.succ+j by omega]
    exact mem_starts.mp h j (by omega)

lemma run_bound {h : ℕ} {S : Finset ℕ} (hh : 3 ≤ h) (he : starts S h = ∅) :
    3*S.card ≤ h*(S.card-(starts S 3).card) := by
  let D (i : ℕ) := (starts S i \ starts S (i+1)).card
  have step (i : ℕ) : D i + (starts S (i+1)).card = (starts S i).card :=
    card_sdiff_add_card_eq_card (shorter S (by omega))
  have dec : Antitone D := antitone_nat_of_succ_le (losses S)
  let a := S.card-(starts S 3).card
  have da (i : ℕ) (hi : 3 ≤ i) : 3*D i ≤ a := by
    have h₀ := step 0
    rw [starts_zero] at h₀
    have h₁ := step 1
    have h₂ := step 2
    norm_num at h₀ h₁ h₂
    have := dec (show 2 ≤ i by omega)
    have := dec (show 1 ≤ i by omega)
    have := dec (show 0 ≤ i by omega)
    unfold a
    omega
  have aux (i : ℕ) (hi : 3 ≤ i) : 3*S.card ≤ i*a + 3*(starts S i).card := by
    induction i, hi using Nat.le_induction with
    | base => unfold a; omega
    | succ i hi ih =>
      rw [Nat.succ_mul i a]
      have := da i hi
      have := step i
      omega
  simpa only [he,card_empty,mul_zero,add_zero] using aux h hh

/-- A missed residue gives a bound on the longest run. -/
lemma missing_label (S : Finset ℕ) {w : ℕ}
    (lt : (S.image (fun i => i%w)).card < w) :
    starts S (S.image (fun i => i%w)).card = ∅ := by
  let A := S.image (fun i => i%w)
  apply eq_empty_of_forall_notMem
  intro x hx
  have sub : Set.MapsTo (fun j => (x+j)%w) (↑(range (A.card+1)) : Set ℕ) ↑A := by
    intro j hj
    exact mem_image.mpr ⟨x+j, mem_starts.mp hx j (Nat.le_of_lt_succ (mem_range.mp hj)), rfl⟩
  have inj : Set.InjOn (fun j => (x+j)%w) (↑(range (A.card+1)) : Set ℕ) := by
    intro i hi j hj eq
    have le : A.card < w := lt
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact (Nat.ModEq.add_left_cancel' x (show x+i ≡ x+j [MOD w] from eq)).eq_of_lt_of_lt
      (by omega) (by omega)
  have := card_le_card_of_injOn _ sub inj
  rw [card_range] at this
  omega

lemma avoid (S : Finset ℕ) {v q : ℕ} (hv : 2 ≤ v) (hq : 2 ≤ q)
    (size : S.card = v+q+1) (small : (v+1)^2 < 12*S.card) :
    (starts S 3).card < q + (S.image (fun i => i%(v-1))).card := by
  let h := (S.image (fun i => i%(v-1))).card
  change _ < q + h
  by_cases lt : h < v-1
  · have he : starts S h = ∅ := missing_label S lt
    by_cases hh : 3 ≤ h
    · have h₀ := run_bound hh he
      let d := S.card - (starts S 3).card
      have h₁ : 12*S.card ≤ (h+d)^2 := by
        change 3*S.card ≤ h*d at h₀
        have square : 2*h*d ≤ h^2+d^2 := by
          exact_mod_cast (show 2*(h:ℤ)*d ≤ (h:ℤ)^2+(d:ℤ)^2 by
            nlinarith [sq_nonneg ((h:ℤ)-d)])
        nlinarith only [h₀,square]
      by_contra! h₂
      have hd : h+d ≤ v+1 := by
        unfold d
        have := last_three S (by omega)
        omega
      exact small.not_ge (h₁.trans (Nat.pow_le_pow_left hd 2))
    · have h₀ := shorter S (show h ≤ 3 by omega)
      rw [he] at h₀
      have := card_le_card h₀
      rw [card_empty] at this
      omega
  · have := last_three S (by omega)
    omega

lemma ordered_pair {n : ℕ} {a b c d : Fin n} (hab : a.val < b.val) (hcd : c.val < d.val)
    (eq : ({a,b} : Finset (Fin n)) = {c,d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c,d} : Finset (Fin n)) := eq ▸ (show a ∈ ({a,b} : Finset (Fin n)) by simp)
  have hb : b ∈ ({c,d} : Finset (Fin n)) := eq ▸ (show b ∈ ({a,b} : Finset (Fin n)) by simp)
  have hc : c ∈ ({a,b} : Finset (Fin n)) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at ha hb hc
  omega

end ColorWindows

open ColorWindows

theorem resolvedCase2 : EricksonCore.H2 := by
  intro n k p q u v hn hk hq hv _ hu small
  have w : 0 < v-1 := by omega
  let ℓ : Fin (n+1) → Fin (v-1) := fun x => ⟨x.val%(v-1),Nat.mod_lt _ w⟩
  have onto : Function.Surjective ℓ := by
    intro i
    exact ⟨⟨i.val,by omega⟩, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  let a (i : Fin (p+(v-1))) : Fin (n+1) := ⟨i.val,by omega⟩
  let b (i : Fin (p+(v-1))) : Fin (n+1) := ⟨i.val+1,by omega⟩
  let c (i : Fin (p+(v-1))) : Fin (n+1) := ⟨i.val+2,by omega⟩
  let d (i : Fin (p+(v-1))) : Fin (n+1) := ⟨i.val+3,by omega⟩
  have ad (i) : (a i).val < (d i).val := by simp [a,d]
  have bc (i) : (b i).val < (c i).val := by simp [b,c]
  let L : Fin (p+(v-1)) ↪ Finset (Fin (n+1)) :=
    ⟨fun i => {a i,d i},by
      intro i j he
      have hh := (ordered_pair (ad i) (ad j) he).1
      exact Fin.ext (congrArg (@Fin.val (n+1)) hh)⟩
  let R : Fin (p+(v-1)) ↪ Finset (Fin (n+1)) :=
    ⟨fun i => {b i,c i},by
      intro i j he
      have hh := congrArg Fin.val (ordered_pair (bc i) (bc j) he).1
      exact Fin.ext (Nat.add_right_cancel (show i.val+1 = j.val+1 from hh))⟩
  refine ⟨v-1,w,by omega,ℓ,onto,L,R,?_,?_,?_⟩
  · intro i
    exact ⟨card_pair (fun he => (ad i).ne (congrArg Fin.val he)),
      card_pair (fun he => (bc i).ne (congrArg Fin.val he))⟩
  · intro i j he
    obtain ⟨h₁,h₂⟩ := ordered_pair (ad i) (bc j) he
    simp only [a,b,c,d,Fin.mk.injEq] at h₁ h₂
    omega
  intro S
  let E := univ.filter (fun i => L i ⊆ S ∧ R i ⊆ S)
  let A := S.image Fin.val
  have hs : A.card = S.card := card_image_of_injective _ Fin.val_injective
  have hits : E.card ≤ (starts A 3).card := by
    refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro i hi
    obtain ⟨hl,hr⟩ := (mem_filter.mp hi).2
    have ha : a i ∈ S := hl (show a i ∈ ({a i,d i} : Finset (Fin (n+1))) by simp)
    have hd : d i ∈ S := hl (show d i ∈ ({a i,d i} : Finset (Fin (n+1))) by simp)
    have hb : b i ∈ S := hr (show b i ∈ ({b i,c i} : Finset (Fin (n+1))) by simp)
    have hc : c i ∈ S := hr (show c i ∈ ({b i,c i} : Finset (Fin (n+1))) by simp)
    apply mem_starts.mpr
    intro j hj
    interval_cases j
    · exact mem_image.mpr ⟨a i,ha,rfl⟩
    · exact mem_image.mpr ⟨b i,hb,rfl⟩
    · exact mem_image.mpr ⟨c i,hc,rfl⟩
    · exact mem_image.mpr ⟨d i,hd,rfl⟩
  constructor
  · exact hits.trans ((card_le_card (show starts A 3 ⊆ A from filter_subset _ _)).trans hs.le)
  · intro size
    have me : (A.image (fun i => i%(v-1))).card = (S.image ℓ).card := by
      have he : A.image (fun i => i%(v-1)) = (S.image ℓ).image Fin.val := by
        unfold A; rw [image_image,image_image]; rfl
      rw [he,card_image_of_injective _ Fin.val_injective]
    have bound := avoid A hv hq (by omega) (by rwa [hs,size])
    rw [me] at bound
    exact lt_of_le_of_lt hits bound

end

section

-- Credit: @Valdemar1703
-- Related reduction: https://github.com/lefttosolve2/open-math-agents/pull/371455
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Exact colorings in the remaining range

Choose disjoint squares in several independent permutations, with
two available matchings per square. Count obstructions to the matching
choice by intersecting edges. Count dense selections by three finite
union bounds and a mean estimate for sampling without replacement.

Each leaf of a numerical certificate supplies a contradiction
by a nonnegative linear combination of necessary inequalities for a putative failure. The
finite checks use the kernel. A separate paper argument, with a
different numerical certificate, is available at
https://github.com/Valdemar1703/open-math-agents/tree/55e57342f95a7820c78035f92a4c570041582767/research/opg-exact-colorings-of-graphs/ExactColors/

See the credits above for earlier work on the conjecture, including
the project notes by @brennanmceachran and @Ho2ru on permutation
layers and earlier proposed computer-assisted arguments.
-/

open Finset
open EricksonCore

namespace ColorLayers

noncomputable section

open scoped Classical BigOperators

variable {D H L P s q j t e r h N : ℕ}

/-! ## Finite probability -/

section
variable {Ω ι : Type} [Fintype Ω]

def pr (A : Ω → Prop) : ℝ :=
  (∑ x, if A x then (1:ℝ) else 0) / Fintype.card Ω

lemma pr_card (A : Ω → Prop) [Fintype {x // A x}] :
    pr A = (Fintype.card {x // A x} : ℝ) / Fintype.card Ω := by
  rw [pr, sum_boole, Fintype.card_subtype]

lemma pr_congr {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) : pr A = pr B := by
  rw [show A = B from funext fun x => propext (h x)]

lemma pr_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : pr A ≤ pr B := by
  rw [pr, pr, sum_boole, sum_boole]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (fun x hx =>
      mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩))) (by positivity)

lemma pr_cover {A : Ω → Prop} (I : Finset ι) (B : ι → Ω → Prop)
    (h : ∀ x, A x → ∃ i ∈ I, B i x) : pr A ≤ ∑ i ∈ I, pr (B i) := by
  unfold pr
  rw [← sum_div, sum_comm (s := I)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  rw [sum_boole]
  split_ifs with ha
  · obtain ⟨i,hi,hb⟩ := h x ha
    exact_mod_cast card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,hb⟩⟩
  · positivity

lemma pr_many {A : Ω → Prop} (I : Finset ι) (B : ι → Ω → Prop) {z : ℝ}
    (h : ∀ x, A x → ∃ i ∈ I, B i x) (hb : ∀ i ∈ I, pr (B i) ≤ z) :
    pr A ≤ I.card * z := by
  refine (pr_cover I B h).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul I (fun i => pr (B i)) z hb

lemma pr_or (A B : Ω → Prop) : pr (fun x => A x ∨ B x) ≤ pr A + pr B := by
  unfold pr
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases a : A x <;> by_cases b : B x <;> simp [a,b]

lemma pr_avoid [Nonempty Ω] (A : Ω → Prop) (h : pr A < 1) : ∃ x, ¬ A x := by
  by_contra! h'
  have k : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [pr,h',k] at h

lemma pr_pi [Fintype ι] [DecidableEq ι] (A : ι → Ω → Prop) :
    pr (fun f : ι → Ω => ∀ i, A i (f i)) = ∏ i, pr (A i) := by
  unfold pr
  rw [prod_div_distrib, Fintype.prod_sum, Fintype.card_fun]
  simp only [prod_boole, mem_univ, forall_const, prod_const, card_univ, Nat.cast_pow]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases a : ∀ i, A i (x i) <;> simp [a]

end

section
variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ]

lemma pr_equiv (A : Ω → Prop) (b : Equiv.Perm Ω) :
    pr (fun x => A (b x)) = pr A := by
  unfold pr
  exact congrArg (· / (Fintype.card Ω : ℝ)) (Equiv.sum_comp b (fun x => if A x then (1:ℝ) else 0))

lemma pr_mix [Nonempty Ω] [Nonempty Γ] (A : Ω → Prop) (b : Γ → Equiv.Perm Ω)
    {z : ℝ} (h : ∀ x, pr (fun y => A (b y x)) ≤ z) : pr A ≤ z := by
  have hh : (∑ y, pr (fun x => A (b y x))) =
      (∑ x, pr (fun y => A (b y x))) * Fintype.card Γ / Fintype.card Ω := by
    have hg : (Fintype.card Γ : ℝ) ≠ 0 := by positivity
    unfold pr
    rw [← sum_div, ← sum_div, sum_comm, div_mul_cancel₀ _ hg]
  have hg : (0:ℝ) < Fintype.card Γ := by positivity
  simp only [pr_equiv A, sum_const, card_univ, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hg
  rw [hh]
  have hsum : (∑ x, pr (fun y => A (b y x))) ≤ Fintype.card Ω * z := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun x _ => h x) :
        (∑ x, pr (fun y => A (b y x))) ≤ ∑ _x : Ω, z)
  have ho' : (0:ℝ) < Fintype.card Ω := by positivity
  rw [div_le_iff₀ ho']
  exact (mul_le_mul_of_nonneg_right hsum hg.le).trans_eq (by ring)

lemma pr_slice [Fintype ι] [DecidableEq ι] [Group Γ]
    (A : (ι → Γ) → Prop) (i : ι) {z : ℝ}
    (h : ∀ a : ι → Γ, pr (fun y => A (Function.update a i y)) ≤ z) : pr A ≤ z := by
  apply pr_mix A (fun y : Γ => Equiv.mulLeft (Function.update 1 i y))
  intro a
  refine le_trans (le_of_eq ?_) (h a)
  rw [← pr_equiv (fun y => A (Function.update a i y)) (Equiv.mulRight (a i))]
  refine pr_congr fun y => iff_of_eq (congrArg A ?_)
  change (Function.update (1 : ι → Γ) i y * a) = Function.update a i (y * a i)
  ext w
  by_cases hw : w = i <;> simp [hw]

lemma pr_emb [Fintype ι] (f : ι ↪ Fin D) (A : (ι ↪ Fin D) → Prop) :
    pr (fun σ : Equiv.Perm (Fin D) => A (σ • f)) ≤ pr A := by
  have : Nonempty (ι ↪ Fin D) := ⟨f⟩
  choose g hg using fun u : ι ↪ Fin D => Equiv.Perm.exists_smul_eq_embedding f u
  apply pr_mix _ (fun u => Equiv.mulRight (g u))
  intro σ
  refine le_of_eq (Eq.trans ?_ (pr_equiv A (MulAction.toPerm σ)))
  refine pr_congr fun u => ?_
  change A ((σ * g u) • f) ↔ A (σ • u)
  rw [mul_smul,hg]

end

abbrev Shuffle (D : ℕ) := Equiv.Perm (Fin D)

lemma into_count {ι : Type} [Fintype ι] (X : Finset (Fin D)) :
    Fintype.card {g : ι ↪ Fin D // ∀ i, g i ∈ X} ≤ X.card.descFactorial (Fintype.card ι) := by
  let F : {g : ι ↪ Fin D // ∀ i, g i ∈ X} → (ι ↪ X) := fun g =>
    ⟨fun i => ⟨g.val i, g.property i⟩, fun _ _ h => g.val.injective (congrArg Subtype.val h)⟩
  have hinj : Function.Injective F := by
    intro g g' h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg (fun u : ι ↪ X => (u i).val) h
  simpa only [Fintype.card_embedding_eq, Fintype.card_coe] using Fintype.card_le_of_injective F hinj

lemma pr_maps {ι : Type} [Fintype ι] (f : ι ↪ Fin D) (X : Finset (Fin D)) :
    pr (fun σ : Shuffle D => ∀ i, σ (f i) ∈ X) ≤
      (X.card.descFactorial (Fintype.card ι) : ℝ) / D.descFactorial (Fintype.card ι) := by
  refine (pr_emb f (fun g => ∀ i, g i ∈ X)).trans ?_
  rw [pr_card]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (into_count (ι := ι) X)) (by positivity)

lemma pr_inside (W X : Finset (Fin D)) :
    pr (fun σ : Shuffle D => ∀ i ∈ W, σ i ∈ X) ≤
      (X.card.descFactorial W.card : ℝ) / D.descFactorial W.card := by
  let f : W ↪ Fin D := Function.Embedding.subtype (fun i => i ∈ W)
  have he := pr_maps f X
  rw [Fintype.card_coe] at he
  refine le_trans (pr_mono ?_) he
  intro σ h i
  exact h i i.property

/-- Older layers give at most one partner per vertex per layer. -/
def linked (g : Fin D → Fin j → Fin D) (x y : Fin D) : Prop := ∃ i, g x i = y

lemma wedge_count (g : Fin D → Fin j → Fin D) :
    Fintype.card {f : Fin 3 ↪ Fin D // linked g (f 0) (f 1) ∧ linked g (f 0) (f 2)} ≤
      D * j.descFactorial 2 := by
  let A (f : Fin 3 ↪ Fin D) := linked g (f 0) (f 1) ∧ linked g (f 0) (f 2)
  have he (f : {f // A f}) : ∃ t : Fin 2 ↪ Fin j,
      g (f.val 0) (t 0) = f.val 1 ∧ g (f.val 0) (t 1) = f.val 2 := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := f.property
    have ne : u ≠ v := by
      intro h
      exact (by decide : (1:Fin 3) ≠ 2) (f.val.injective (hu.symm.trans ((congrArg _ h).trans hv)))
    have hinj : Function.Injective ![u,v] := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [ne,Ne.symm ne]
    exact ⟨⟨_,hinj⟩,hu,hv⟩
  choose t ht using he
  let F (f : {f // A f}) : Fin D × (Fin 2 ↪ Fin j) := (f.val 0,t f)
  have hf : Function.Injective F := by
    intro a b h
    have h₀ : a.val 0 = b.val 0 := congrArg Prod.fst h
    have h₁ : t a = t b := congrArg Prod.snd h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact h₀
    · exact (ht a).1.symm.trans (by rw [h₀,h₁,(ht b).1]; rfl)
    · exact (ht a).2.symm.trans (by rw [h₀,h₁,(ht b).2]; rfl)
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_embedding_eq]
    using Fintype.card_le_of_injective F hf

abbrev Cell := Bool × Bool

def wedge (g : Fin D → Fin j → Fin D) (f : Cell ↪ Fin D) (σ : Shuffle D) (p : Cell) :=
  linked g (σ (f p)) (σ (f (p.1,!p.2))) ∧ linked g (σ (f p)) (σ (f (!p.1,p.2)))

def risk (D j : ℕ) : ℝ := (j.descFactorial 2 : ℝ) / (((D:ℝ)-1)*(D-2))

lemma pr_wedge (hD : 30 ≤ D) (g : Fin D → Fin j → Fin D) (f : Cell ↪ Fin D) (p : Cell) :
    pr (fun σ => wedge g f σ p) ≤ risk D j := by
  let v : Fin 3 → Cell := ![p,(p.1,!p.2),(!p.1,p.2)]
  have hv : Function.Injective v := by
    rcases p with ⟨p,q⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [v]
  let w := Function.Embedding.trans (⟨v,hv⟩ : Fin 3 ↪ Cell) f
  let A (u : Fin 3 ↪ Fin D) := linked g (u 0) (u 1) ∧ linked g (u 0) (u 2)
  have he : pr (fun σ => wedge g f σ p) ≤ pr A := pr_emb w A
  refine he.trans ?_
  unfold A
  rw [pr_card]
  simp only [Fintype.card_embedding_eq,Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (wedge_count g)) (by positivity)).trans ?_
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  simp only [risk, Nat.descFactorial_succ D, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Nat.cast_mul, Nat.cast_sub (show 2 ≤ D by omega), Nat.cast_sub (show 1 ≤ D by omega),
    Nat.cast_ofNat,Nat.cast_one]
  rw [show ((D:ℝ)-2)*((D-1)*D) = D*((D-1)*(D-2)) by ring, mul_div_mul_left _ _ hd.ne']

/-! ## Avoiding repeated edges

On a square use either the two rows or the two columns. If both choices
fail, a previously used row and a previously used column meet in a corner. -/

def side (u : Cell ↪ Fin D) (d b : Bool) : Finset (Fin D) :=
  if d then {u (b,false),u (b,true)} else {u (false,b),u (true,b)}

lemma side_card (u : Cell ↪ Fin D) (d b : Bool) : (side u d b).card = 2 := by
  cases d <;> apply card_pair <;> simp

lemma side_mem (u : Cell ↪ Fin D) (p : Cell) (d : Bool) :
    u p ∈ side u d (if d then p.1 else p.2) := by
  rcases p with ⟨a,b⟩
  cases d <;> cases a <;> cases b <;> simp [side]

lemma free_side (B : Finset (Fin D) → Prop) (g : Fin D → Fin j → Fin D)
    (hB : ∀ E, B E → ∀ x ∈ E, ∀ y ∈ E, x ≠ y → linked g x y)
    (f : Cell ↪ Fin D) (σ : Shuffle D) (hw : ∀ p, ¬wedge g f σ p) :
    ∃ d, ∀ b, ¬ B (side (f.trans σ.toEmbedding) d b) := by
  by_contra! h
  obtain ⟨r,hr⟩ := h true
  obtain ⟨c,hc⟩ := h false
  let u := f.trans σ.toEmbedding
  apply hw (r,c)
  constructor
  · exact hB _ hr _ (side_mem u (r,c) true) _ (side_mem u (r,!c) true)
      (u.injective.ne (by simp))
  · exact hB _ hc _ (side_mem u (r,c) false) _ (side_mem u (!r,c) false)
      (u.injective.ne (by simp))

abbrev Row (D : ℕ) := Fin (D/4)

def layout (D : ℕ) : (Row D × Cell) ↪ Fin D :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Row, Cell, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact Nat.div_mul_le_self D 4))

def boxAt (u : Row D) : Cell ↪ Fin D :=
  ⟨fun p => layout D (u,p), fun _ _ h => congrArg Prod.snd ((layout D).injective h)⟩

def tile (σ : Shuffle D) (u : Row D) : Cell ↪ Fin D := (boxAt u).trans σ.toEmbedding

def arc (σ : Shuffle D) (d : Row D → Bool) (x : Row D × Bool) :=
  side (tile σ x.1) (d x.1) x.2

lemma arc_corner (σ : Shuffle D) (d : Row D → Bool) (x : Row D × Bool)
    (a : Fin D) (ha : a ∈ arc σ d x) :
    ∃ p : Cell, a = σ (layout D (x.1,p)) ∧ x.2 = if d x.1 then p.1 else p.2 := by
  unfold arc side at ha
  split_ifs at ha with h
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha
    · exact ⟨(x.2,false),ha,by simp [h]⟩
    · exact ⟨(x.2,true),ha,by simp [h]⟩
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha
    · exact ⟨(false,x.2),ha,by simp [h]⟩
    · exact ⟨(true,x.2),ha,by simp [h]⟩

lemma arc_unique {σ : Shuffle D} {d : Row D → Bool} {x y : Row D × Bool}
    {a : Fin D} (hx : a ∈ arc σ d x) (hy : a ∈ arc σ d y) : x = y := by
  obtain ⟨p,hp,hx'⟩ := arc_corner σ d x a hx
  obtain ⟨p',hp',hy'⟩ := arc_corner σ d y a hy
  have he := (layout D).injective (σ.injective (hp.symm.trans hp'))
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (by rw [hx',hy',h₁,h₂])

lemma arc_partner (σ : Shuffle D) (d : Row D → Bool) (a : Fin D) :
    ∃ b, ∀ x, a ∈ arc σ d x → ∀ y ∈ arc σ d x, a ≠ y → b = y := by
  by_cases h : ∃ x, a ∈ arc σ d x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨u,v,_,he⟩ := card_eq_two.mp (show (arc σ d x).card = 2 from side_card _ _ _)
    refine ⟨if a = u then v else u, fun z hz => ?_⟩
    have hh := arc_unique hz hx
    subst z
    rw [he] at hx ⊢
    simp only [mem_insert,mem_singleton] at hx ⊢
    intro y hy hn
    split_ifs <;> grind
  · exact ⟨a, fun x hx => (h ⟨x,hx⟩).elim⟩

abbrev Draw (t D : ℕ) := Fin t → Shuffle D

abbrev Choice (t D : ℕ) := Fin t → Row D → Bool

def separated (a : Draw t D) (d : Choice t D) (j : ℕ) : Prop :=
  ∀ i : Fin t, i.val < j → ∀ k : Fin t, k.val < i.val →
    ∀ x y, arc (a i) (d i) x ≠ arc (a k) (d k) y

def works (a : Draw t D) (j : ℕ) : Prop := ∃ d, separated a d j

lemma prior (a : Draw t D) (i : Fin t) (σ : Shuffle D)
    (h : works (Function.update a i σ) i.val) : works a i.val := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun u hu v hv => ?_⟩
  have h₁ : u ≠ i := Fin.ne_of_lt hu
  have h₂ : v ≠ i := Fin.ne_of_lt (lt_trans hv hu)
  simpa only [Function.update_of_ne h₁,Function.update_of_ne h₂] using hd u hu v hv

lemma extend (a : Draw t D) (i : Fin t) (σ : Shuffle D) (d : Choice t D)
    (hd : separated a d i.val)
    (g : Fin D → Fin i.val → Fin D)
    (hg : ∀ x (k : Fin i.val) y, x ∈ arc (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) y →
      ∀ z ∈ arc (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) y, x ≠ z → g x k = z)
    (hw : ∀ u p, ¬wedge g (boxAt u) σ p) :
    works (Function.update a i σ) (i.val+1) := by
  let B (E : Finset (Fin D)) := ∃ k : Fin t, k.val < i.val ∧ ∃ y, E = arc (a k) (d k) y
  have hb : ∀ E, B E → ∀ x ∈ E, ∀ z ∈ E, x ≠ z → linked g x z := by
    rintro E ⟨k,hk,y,rfl⟩ x hx z hz hn
    exact ⟨⟨k.val,hk⟩,hg x ⟨k.val,hk⟩ y hx z hz hn⟩
  choose c hc using fun u : Row D => free_side B g hb (boxAt u) σ (hw u)
  refine ⟨Function.update d i c,fun u hu v hv x y => ?_⟩
  have hv' : v.val < i.val := by omega
  have nv : v ≠ i := Fin.ne_of_lt hv'
  rw [Function.update_of_ne nv,Function.update_of_ne nv]
  by_cases hh : u = i
  · subst u
    rw [Function.update_self,Function.update_self]
    exact fun e => hc x.1 x.2 ⟨v,hv',y,e⟩
  · rw [Function.update_of_ne hh,Function.update_of_ne hh]
    exact hd u (by omega) v hv x y

lemma step_risk (hD : 30 ≤ D) (i : Fin t) :
    pr (fun a : Draw t D => works a i.val ∧ ¬works a (i.val+1)) ≤
      ((D/4:ℕ) : ℝ) * 4 * risk D i.val := by
  apply pr_slice _ i
  intro a
  obtain ⟨d,hd⟩ : ∃ d, works a i.val → separated a d i.val := by
    by_cases hw : works a i.val
    · obtain ⟨d,hd⟩ := hw
      exact ⟨d,fun _ => hd⟩
    · exact ⟨fun _ _ => false,fun h => (hw h).elim⟩
  choose g hg using fun (x : Fin D) (k : Fin i.val) =>
    arc_partner (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) x
  let B (u : Row D × Cell) (σ : Shuffle D) := wedge g (boxAt u.1) σ u.2
  have hc : ((univ : Finset (Row D × Cell)).card : ℝ) = ((D/4:ℕ) : ℝ) * 4 := by
    simp [Fintype.card_prod,Row,Cell]
  rw [← hc]
  refine pr_many univ B ?_ (fun u _ => pr_wedge hD g (boxAt u.1) u.2)
  rintro σ ⟨hs,hf⟩
  by_contra! h
  exact hf (extend a i σ d (hd (prior a i σ hs)) g hg (fun u p => h (u,p) (mem_univ _)))

lemma fails_before {a : Draw t D} {m : ℕ} (hm : m ≤ t) (h : ¬works a m) :
    ∃ i : Fin t, works a i.val ∧ ¬works a (i.val+1) := by
  induction m with
  | zero => exact (h ⟨fun _ _ => false, fun i hi => by omega⟩).elim
  | succ m ih =>
    by_cases hw : works a m
    · exact ⟨⟨m,hm⟩,hw,h⟩
    · exact ih (by omega) hw

def edgeBudget (t : ℕ) : ℝ := if t = 1 then 0 else 1/3

lemma edge_failure (hD : 30 ≤ D) (ht : 1 ≤ t) (ht' : t ≤ 4) :
    pr (fun a : Draw t D => ¬works a t) ≤ edgeBudget t := by
  let B (i : Fin t) (a : Draw t D) := works a i.val ∧ ¬works a (i.val+1)
  have hc : ∀ a : Draw t D, ¬works a t → ∃ i ∈ univ, B i a := by
    intro a h
    obtain ⟨i,hi⟩ := fails_before le_rfl h
    exact ⟨i,mem_univ _,hi⟩
  refine (pr_cover univ B hc).trans ((sum_le_sum (fun i _ => step_risk hD i)).trans ?_)
  let den : ℝ := ((D:ℝ)-1)*(D-2)
  have hd : (30:ℝ) ≤ D := by exact_mod_cast hD
  have hp : 0 < den := mul_pos (by linarith) (by linarith)
  have hf : ((D/4:ℕ) : ℝ) * 4 ≤ (D:ℝ) := by exact_mod_cast Nat.div_mul_le_self D 4
  have he : (∑ i : Fin t, (i.val.descFactorial 2 : ℝ)) ≤ if t = 1 then 0 else 8 := by
    interval_cases t <;> norm_num [Fin.sum_univ_succ,Nat.descFactorial]
  change (∑ i : Fin t, _ * ((i.val.descFactorial 2 : ℝ) / den)) ≤ _
  rw [← mul_sum, ← sum_div, ← mul_div_assoc, div_le_iff₀ hp]
  refine (mul_le_mul hf he (by positivity) (by positivity)).trans ?_
  unfold edgeBudget den
  split_ifs
  · simp
  · nlinarith [sq_nonneg ((D:ℝ)-30)]

/-! ## Counting occupied positions -/

abbrev Squares (t D : ℕ) := Fin t × Row D

def positions (I : Finset (Squares t D)) (i : Fin t) : Finset (Fin D) :=
  (((univ.filter fun r : Row D => (i,r) ∈ I) ×ˢ (univ : Finset Cell))).map (layout D)

def inside (I : Finset (Squares t D)) (X : Finset (Fin D)) (a : Draw t D) :=
  ∀ i, ∀ u ∈ positions I i, a i u ∈ X

lemma positions_card (I : Finset (Squares t D)) :
    ∑ i, (positions I i).card = 4*I.card := by
  have he : (∑ i : Fin t, (univ.filter fun r : Row D => (i,r) ∈ I).card) = I.card := by
    simp only [card_filter]
    rw [← Fintype.sum_prod_type (fun k : Squares t D => if k ∈ I then (1:ℕ) else 0), sum_boole]
    simp
  simp only [positions, card_map, card_product, card_univ, Cell, Fintype.card_prod,
    Fintype.card_bool, ← sum_mul, he]
  omega

lemma inside_iff {I : Finset (Squares t D)} {X : Finset (Fin D)} {a : Draw t D} :
    inside I X a ↔ ∀ w ∈ I, ∀ p : Cell, tile (a w.1) w.2 p ∈ X := by
  constructor
  · intro h w hw p
    have hu : layout D (w.2,p) ∈ positions I w.1 :=
      mem_map.mpr ⟨_,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ p⟩,rfl⟩
    exact h _ _ hu
  · intro h i u hu
    obtain ⟨⟨r,p⟩,hr,rfl⟩ := mem_map.mp hu
    exact h (i,r) (mem_filter.mp (mem_product.mp hr).1).2 p

lemma inside_size {I : Finset (Squares t D)} {X : Finset (Fin D)} {a : Draw t D}
    (hi : inside I X a) : 4*I.card ≤ t * X.card := by
  rw [← positions_card]
  have h (i : Fin t) : (positions I i).card ≤ X.card :=
    card_le_card_of_injOn (a i) (fun u hu => hi i u hu) (a i).injective.injOn
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

lemma pr_positions (I : Finset (Squares t D)) (X : Finset (Fin D)) :
    pr (inside I X) ≤ ∏ i, (X.card.descFactorial (positions I i).card : ℝ) /
      D.descFactorial (positions I i).card := by
  unfold inside
  rw [pr_pi (fun i (σ : Shuffle D) => ∀ u ∈ positions I i, σ u ∈ X)]
  exact prod_le_prod (fun i _ => by unfold pr; positivity) (fun i _ => pr_inside _ _)

/-! ## A single mean for the falling factorials -/

lemma mean_product {ι : Type} (I : Finset ι) (f : ι → ℝ) (hI : 0 < I.card)
    (hf : ∀ i ∈ I, 0 ≤ f i) {y : ℝ} (hs : ∑ i ∈ I, f i ≤ I.card * y) :
    ∏ i ∈ I, f i ≤ y ^ I.card := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast hI
  have h := Real.geom_mean_le_arith_mean I (fun _ => 1) f
    (by intros; norm_num) (by simpa using hc) hf
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hp := prod_nonneg hf
  have hk := h.trans ((div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hs))
  simpa only [Real.rpow_inv_natCast_pow hp hI.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg hp _) hk I.card

def center (t e : ℕ) : ℝ := 2*(e:ℝ)/t - 1/2

def V (t D e X : ℕ) : ℝ := (((X:ℝ)-center t e)/(D-center t e))^(4*e)

lemma V_nonneg (t D e X : ℕ) : 0 ≤ V t D e X := by
  rw [V,pow_mul]
  positivity

lemma center_lt {X : ℕ} (ht : 0 < t) (hx : 4*e ≤ t*X) : center t e < X := by
  have he : 4*(e:ℝ) ≤ t*(X:ℝ) := by exact_mod_cast hx
  have hh : (0:ℝ) < t := by exact_mod_cast ht
  unfold center
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hh]
  nlinarith

lemma index_sum (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ) = ((n:ℝ)^2-n)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

def steps (m : Fin t → ℕ) : Finset (Σ _ : Fin t, ℕ) := univ.sigma fun i => range (m i)

lemma mean_index (m : Fin t → ℕ) (ht : 0 < t) (hs : ∑ i, m i = 4*e) :
    ((steps m).card:ℝ) * center t e ≤ ∑ u ∈ steps m, (u.2:ℝ) := by
  have hm : (∑ i, (m i:ℝ)) = 4*(e:ℝ) := by exact_mod_cast hs
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin t => (1:ℝ)) (fun i => (m i:ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hm] at h
  simp only [steps,card_sigma,card_range,hs,sum_sigma,index_sum,←sum_div,sum_sub_distrib,
    hm, Nat.cast_mul,Nat.cast_ofNat,center]
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  field_simp
  nlinarith

lemma tangent {x d z u : ℝ} (hxd : x ≤ d) (hu : u < x) (hz : z < x) :
    (x-u)/(d-u) ≤ (x-z)/(d-z) - (d-x)/(d-z)^2*(u-z) := by
  have hd : 0 < d-u := by linarith
  have he : 0 < d-z := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxd) (sq_nonneg (u-z))]

lemma tangent_product {ι : Type} (I : Finset ι) (f : ι → ℝ) (hi : 0 < I.card)
    {x d z : ℝ} (hxd : x ≤ d) (hf : ∀ i ∈ I, f i < x)
    (hz : z < x) (hm : I.card * z ≤ ∑ i ∈ I, f i) :
    (∏ i ∈ I, (x-f i)/(d-f i)) ≤ ((x-z)/(d-z))^I.card := by
  apply mean_product _ _ hi
  · intro i h
    exact div_nonneg (sub_nonneg.mpr (hf i h).le) (sub_nonneg.mpr ((hf i h).le.trans hxd))
  refine (sum_le_sum (s := I) (fun i h => tangent hxd (hf i h) hz)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul]
  exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hxd) (sq_nonneg _))
    (sub_nonneg.mpr hm))

lemma falling_product {X m : ℕ} (hm : m ≤ X) (hX : X ≤ D) :
    (X.descFactorial m:ℝ) / D.descFactorial m =
      ∏ u ∈ range m, ((X:ℝ)-u)/(D-u) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun u hu => ?_
  have h := (mem_range.mp hu).le.trans hm
  rw [Nat.cast_sub h,Nat.cast_sub (h.trans hX)]

lemma fall_bound (m : Fin t → ℕ) {X : ℕ} (he : 0 < e) (ht : 0 < t)
    (hs : ∑ i, m i = 4*e) (hx : 4*e ≤ t*X) (hX : X ≤ D) :
    (∏ i, (X.descFactorial (m i):ℝ) / D.descFactorial (m i)) ≤ V t D e X := by
  by_cases hm : ∀ i, m i ≤ X
  · have hc : (steps m).card = 4*e := by simp [steps, hs]
    have hf : ∀ u ∈ steps m, (u.2:ℝ) < X := by
      intro u hu
      exact_mod_cast lt_of_lt_of_le (mem_range.mp (mem_sigma.mp hu).2) (hm u.1)
    have hb := tangent_product (steps m) (fun u => (u.2:ℝ)) (by rw [hc]; positivity)
      (Nat.cast_le.mpr hX) hf (center_lt ht hx) (mean_index m ht hs)
    rw [hc, steps, prod_sigma] at hb
    refine le_trans (le_of_eq ?_) hb
    exact prod_congr rfl fun i _ => falling_product (hm i) hX
  · push Not at hm
    obtain ⟨i,hi⟩ := hm
    have hz : X.descFactorial (m i) = 0 := Nat.eq_zero_of_not_pos
      (fun h => hi.not_ge (Nat.descFactorial_pos.mp h))
    rw [prod_eq_zero (mem_univ i) (by simp [hz])]
    exact V_nonneg _ _ _ _

lemma inside_bound (I : Finset (Squares t D)) (X : Finset (Fin D))
    (he : I.card = e) (he' : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*X.card) :
    pr (inside I X) ≤ V t D e X.card := by
  refine (pr_positions I X).trans (fall_bound _ he' ht ?_ hx ?_)
  · rw [← he, ← positions_card]
  · simpa using X.card_le_univ

/-! ## Three ways to count the same obstruction -/

def slots (c : Fin D → Fin H) (C : Finset (Fin H)) := univ.filter fun u => c u ∈ C

def equalSize (c : Fin D → Fin H) (L : ℕ) :=
  ∀ C, (slots c C).card = L * C.card

def small (J : Finset (Squares t D)) (U : Finset (Fin D)) (s : ℕ) (a : Draw t D) :=
  ∃ X ⊆ U, X.card ≤ s ∧ inside J X a

def clustered (J : Finset (Squares t D)) (c : Fin D → Fin H) (h s : ℕ) (a : Draw t D) :=
  ∃ C ∈ univ.powersetCard h, small J (slots c C) s a

def bad (I : Finset (Squares t D)) (c : Fin D → Fin H) (e h s : ℕ) (a : Draw t D) :=
  ∃ J ∈ I.powersetCard e, clustered J c h s a

lemma bad_size {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) {a : Draw t D} (hb : bad I c e h s a) :
    e ≤ I.card ∧ 4*e ≤ t*s ∧ 4*e ≤ t*(L*h) := by
  obtain ⟨J,hJ,C,hC,X,hX,hs,hi⟩ := hb
  obtain ⟨hj,rfl⟩ := mem_powersetCard.mp hJ
  obtain ⟨_,rfl⟩ := mem_powersetCard.mp hC
  exact ⟨card_le_card hj, (inside_size hi).trans (Nat.mul_le_mul_left _ hs),
    (inside_size hi).trans (Nat.mul_le_mul_left _ ((card_le_card hX).trans_eq (hc C)))⟩

lemma pr_small (J : Finset (Squares t D)) (U : Finset (Fin D))
    (hJ : J.card = e) (he : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*s) (hs : s ≤ U.card) :
    pr (small J U s) ≤ (U.card.choose s:ℝ) * V t D e s := by
  rw [← card_powersetCard]
  refine pr_many (U.powersetCard s) (inside J) ?_ ?_
  · rintro a ⟨X,hX,hx',hi⟩
    obtain ⟨Y,hY,hu,hy⟩ := exists_subsuperset_card_eq hX hx' hs
    exact ⟨Y,mem_powersetCard.mpr ⟨hu,hy⟩,fun i u p => hY (hi i u p)⟩
  · intro Y hY
    have hh := (mem_powersetCard.mp hY).2
    rw [← hh]
    exact inside_bound J Y hJ he ht (by rw [hh]; exact hx)

/-- Any one of these three tests suffices. -/
def fits (t D P H L e h s : ℕ) (z : ℝ) :=
  (P.choose e:ℝ) * ((H.choose h:ℝ) * V t D e (L*h)) ≤ z ∨
  s ≤ L*h ∧ (P.choose e:ℝ) * ((H.choose h:ℝ) * (((L*h).choose s:ℝ) * V t D e s)) ≤ z ∨
  s ≤ D ∧ (P.choose e:ℝ) * ((D.choose s:ℝ) * V t D e s) ≤ z

lemma pr_bad {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) (hp : I.card = P)
    (he : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*s) (hy : 4*e ≤ t*(L*h))
    {z : ℝ} (hf : fits t D P H L e h s z) :
    pr (bad I c e h s) ≤ z := by
  have hj {v : ℝ} (hbound : ∀ J ∈ I.powersetCard e, pr (clustered J c h s) ≤ v) :
      pr (bad I c e h s) ≤ (P.choose e:ℝ) * v := by
    rw [← hp, ← card_powersetCard]
    exact pr_many _ (fun J => clustered J c h s) (fun _ ha => ha) hbound
  have hC (J : Finset (Squares t D)) {v : ℝ}
      (hv : ∀ C, C.card = h → pr (small J (slots c C) s) ≤ v) :
      pr (clustered J c h s) ≤ (H.choose h:ℝ) * v := by
    have hu : ((univ : Finset (Fin H)).powersetCard h).card = H.choose h := by simp
    rw [← hu]
    exact pr_many _ (fun C => small J (slots c C) s) (fun _ ha => ha)
      (fun C hC => hv C (mem_powersetCard.mp hC).2)
  rcases hf with hf | ⟨hs,hf⟩ | ⟨hs,hf⟩
  · refine le_trans (hj fun J hJ => hC J ?_) hf
    intro C hh
    have hy' : (slots c C).card = L*h := by rw [hc C,hh]
    have hb := inside_bound J (slots c C) (mem_powersetCard.mp hJ).2 he ht (by rw [hy']; exact hy)
    rw [hy'] at hb
    refine le_trans (pr_mono ?_) hb
    rintro a ⟨X,hX,_,hi⟩ i u p
    exact hX (hi i u p)
  · refine le_trans (hj fun J hJ => hC J ?_) hf
    intro C hh
    have hy' : (slots c C).card = L*h := by rw [hc C,hh]
    rw [← hy']
    exact pr_small J _ (mem_powersetCard.mp hJ).2 he ht hx (by omega)
  · refine le_trans (hj fun J hJ => ?_) hf
    have hb := pr_small J univ (mem_powersetCard.mp hJ).2 he ht hx (by simpa using hs)
    rw [card_univ,Fintype.card_fin] at hb
    refine le_trans (pr_mono ?_) hb
    rintro a ⟨C,_,X,_,hX,hi⟩
    exact ⟨X,subset_univ _,hX,hi⟩

def rho (t : ℕ) : ℝ := if t = 1 then 5/6 else 4/5

def factor (H h : ℕ) : ℝ := if h < H then 4 else 1

def cost (t H h e : ℕ) := (rho t)^e / factor H h

lemma cost_nonneg (t H h e : ℕ) : 0 ≤ cost t H h e := by
  unfold cost factor rho
  split_ifs <;> positivity

def bounds (t D P H L s q : ℕ) : Prop :=
  ∀ h e : ℕ, 1 ≤ h → h ≤ H → e = q+h → e ≤ P → 4*e ≤ t*s → 4*e ≤ t*(L*h) →
    fits t D P H L e h s (cost t H h e)

/-- The last term, without a divisor of four, is covered by the entire
geometric tail starting at that index. -/
lemma total_cost (hH : 0 < H) (hq : 2 ≤ q) (t : ℕ) :
    edgeBudget t + (∑ i ∈ range H, cost t H (i+1) (q+(i+1))) < 1 := by
  let g (i : ℕ) := rho t ^ (q+(i+1)) / (4*(1-rho t))
  have hr : 3/4 ≤ rho t ∧ rho t < 1 := by unfold rho; split <;> norm_num
  have hp : 0 ≤ rho t := by linarith
  have hd : 0 < 4*(1-rho t) := by linarith
  have hb : ∑ i ∈ range H, cost t H (i+1) (q+(i+1)) ≤ g 0 := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hH]
    rw [sum_range_succ]
    have hfirst : ∑ i ∈ range (H-1), cost t H (i+1) (q+(i+1)) = g 0 - g (H-1) := by
      rw [← sum_range_sub']
      refine sum_congr rfl fun i hi => ?_
      have hh := mem_range.mp hi
      simp only [cost,factor, if_pos (show i+1 < H by omega),g,
        ← Nat.add_assoc q (i+1) 1, pow_succ (rho t) (q+(i+1))]
      have hn : 1 - rho t ≠ 0 := by linarith
      field_simp
    rw [hfirst,sub_add,sub_le_self_iff,sub_nonneg]
    simp only [cost,factor,if_neg (show ¬H-1+1 < H by omega),div_one,g]
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have he : g 0 ≤ rho t ^ 3 / (4*(1-rho t)) :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp hr.2.le (by omega)) hd.le
  refine lt_of_le_of_lt (add_le_add_right (hb.trans he) _) ?_
  unfold edgeBudget rho
  split <;> norm_num

lemma pick {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) (hp : I.card = P)
    (ht : 1 ≤ t) (ht' : t ≤ 4) (hD : 30 ≤ D) (hH : 0 < H) (hq : 2 ≤ q)
    (hb : bounds t D P H L s q) :
    ∃ a : Draw t D, works a t ∧ ∀ h, 1 ≤ h → h ≤ H → ¬ bad I c (q+h) h s a := by
  let U (a : Draw t D) := ∃ h, 1 ≤ h ∧ h ≤ H ∧ bad I c (q+h) h s a
  let B (i : ℕ) := bad I c (q+(i+1)) (i+1) s
  have hu : pr U ≤ ∑ i ∈ range H, cost t H (i+1) (q+(i+1)) := by
    have hu' : ∀ a, U a → ∃ i ∈ range H, B i a := by
      rintro a ⟨h,hh,hh',ha⟩
      exact ⟨h-1,mem_range.mpr (by omega),by simpa only [B,Nat.sub_add_cancel hh] using ha⟩
    refine (pr_cover (range H) B hu').trans (sum_le_sum fun i hi => ?_)
    by_cases hw : ∃ a, B i a
    · obtain ⟨a,ha⟩ := hw
      obtain ⟨h₁,h₂,h₃⟩ := bad_size hc ha
      rw [hp] at h₁
      exact pr_bad hc hp (by omega) ht h₂ h₃
        (hb _ _ (by omega) (mem_range.mp hi) rfl h₁ h₂ h₃)
    · push Not at hw
      have hz : pr (B i) = 0 := by simp [pr,hw]
      rw [hz]
      exact cost_nonneg _ _ _ _
  have hbad : pr (fun a : Draw t D => ¬works a t ∨ U a) < 1 :=
    lt_of_le_of_lt ((pr_or (fun a : Draw t D => ¬works a t) U).trans
      (add_le_add (edge_failure hD ht ht') hu)) (total_cost hH hq t)
  obtain ⟨a,ha⟩ := pr_avoid _ hbad
  exact ⟨a, of_not_not fun h => ha (Or.inl h),
    fun h hh hh' hw => ha (Or.inr ⟨h,hh,hh',hw⟩)⟩

/-! ## Recovering the vertex coloring and two lists of edges -/

def design (N P H s q : ℕ) :=
  ∃ c : Fin N → Fin H, Function.Surjective c ∧
    ∃ A B : Fin P ↪ Finset (Fin N),
      (∀ i, (A i).card = 2 ∧ (B i).card = 2) ∧ (∀ i j, A i ≠ B j) ∧
      ∀ S : Finset (Fin N),
        let e := (univ.filter fun i => A i ⊆ S ∧ B i ⊆ S).card
        e ≤ S.card ∧ (S.card = s → e < q + (S.image c).card)

lemma labels (hD : D = L*H) (hL : 0 < L) :
    ∃ c : Fin D → Fin H, equalSize c L ∧ Function.Surjective c := by
  let f : Fin D ≃ Fin H × Fin L :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod,hD,mul_comm])
  refine ⟨fun x => (f x).1, ?_, ?_⟩
  · intro C
    have hu : slots (fun x => (f x).1) C = (C ×ˢ univ).map f.symm.toEmbedding := by
      ext x
      simp only [slots,mem_filter,mem_univ,true_and,Finset.mem_map,mem_product,and_true,
        Equiv.toEmbedding_apply]
      constructor
      · intro hx
        exact ⟨f x,hx,f.symm_apply_apply x⟩
      · rintro ⟨u,hu,rfl⟩
        simpa
    rw [hu,card_map,card_product,card_univ,Fintype.card_fin,mul_comm]
  · exact fun a => ⟨f.symm (a,⟨0,hL⟩),by simp⟩

def rowEdge (a : Draw t D) (d : Choice t D) (w : Squares t D) (b : Bool) :=
  arc (a w.1) (d w.1) (w.2,b)

lemma rowEdge_injective {a : Draw t D} {d : Choice t D} (hd : separated a d t)
    {w w' : Squares t D} {b b' : Bool} (he : rowEdge a d w b = rowEdge a d w' b') :
    w = w' ∧ b = b' := by
  obtain ⟨u,r⟩ := w
  obtain ⟨v,l⟩ := w'
  change arc (a u) (d u) (r,b) = arc (a v) (d v) (l,b') at he
  rcases lt_trichotomy u v with h | h | h
  · exact (hd v v.isLt u h _ _ he.symm).elim
  · subst v
    have hc : (arc (a u) (d u) (r,b)).card = 2 := side_card _ _ _
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (arc (a u) (d u) (r,b)).card by omega)
    have hy : x ∈ arc (a u) (d u) (l,b') := he ▸ hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (arc_unique hx hy)
    exact ⟨rfl,rfl⟩
  · exact (hd u u.isLt v h _ _ he).elim

lemma active_count (a : Draw t D) (d : Choice t D) (f : Fin P ↪ Squares t D)
    (g : Fin D ↪ Fin N) (S : Finset (Fin N)) (J : Finset (Fin P))
    (hJ : ∀ i ∈ J, ∀ b, (rowEdge a d (f i) b).map g ⊆ S) :
    inside (J.map f) (S.preimage g g.injective.injOn) a := by
  rw [inside_iff]
  intro w hw p
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
  apply mem_preimage.mpr
  let r := f i
  let y := d r.1 r.2
  exact hJ i hi (if y then p.1 else p.2)
    (mem_map.mpr ⟨_,side_mem (tile (a r.1) r.2) p y,rfl⟩)

lemma good_counts (a : Draw t D) (f : Fin P ↪ Squares t D)
    (g : Fin D ↪ Fin N) (c : Fin D → Fin H) (l : Fin N → Fin H)
    (he : ∀ x, l (g x) = c x)
    (hc : ∀ h, 1 ≤ h → h ≤ H → ¬ bad (univ.map f) c (q+h) h s a)
    (ht : t ≤ 4) (hs : 0 < s) (S : Finset (Fin N)) (J : Finset (Fin P))
    (hi : inside (J.map f) (S.preimage g g.injective.injOn) a) :
    J.card ≤ S.card ∧ (S.card = s → J.card < q + (S.image l).card) := by
  let X := S.preimage g g.injective.injOn
  have hx : X.card ≤ S.card :=
    card_le_card_of_injOn g (fun _ hu => mem_preimage.mp hu) g.injective.injOn
  constructor
  · have hh := (inside_size hi).trans (Nat.mul_le_mul ht hx)
    rw [card_map] at hh
    omega
  · intro hS
    by_contra! hJ
    have ha : 1 ≤ (S.image l).card := card_pos.mpr
      ((card_pos.mp (by omega : 0 < S.card)).image l)
    have hb : (S.image l).card ≤ H := by simpa using (S.image l).card_le_univ
    obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq
      (show q + (S.image l).card ≤ (J.map f).card by rw [card_map]; exact hJ)
    have hu : J.map f ⊆ univ.map f := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    apply hc _ ha hb
    refine ⟨T,mem_powersetCard.mpr ⟨hT.trans hu,hT'⟩,
      S.image l,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, X,?_,hx.trans_eq hS,?_⟩
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨g u,mem_preimage.mp hu,he u⟩⟩
    · exact inside_iff.mpr fun w hw p => inside_iff.mp hi w (hT hw) p

theorem random_design (hd : D = L*H) (hD : 30 ≤ D) (hn : D ≤ N)
    (hH : 0 < H) (hL : 0 < L) (hq : 2 ≤ q) (hs : 0 < s) (ht : 1 ≤ t) (ht' : t ≤ 4)
    (hp : P ≤ t*(D/4)) (hb : bounds t D P H L s q) : design N P H s q := by
  obtain ⟨c,hc,sc⟩ := labels hd hL
  let g := Fin.castLEEmb hn
  let l := Function.extend g c (fun _ => ⟨0,hH⟩)
  have he (x) : l (g x) = c x := g.injective.extend_apply _ _ x
  have sl : Function.Surjective l := by
    intro b
    obtain ⟨x,rfl⟩ := sc b
    exact ⟨g x,he x⟩
  let f : Fin P ↪ Squares t D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Squares,Row,Fintype.card_prod] using hp))
  have hi : (univ.map f).card = P := by simp
  obtain ⟨a,⟨d,hd'⟩,ha⟩ := pick hc hi ht ht' hD hH hq hb
  let F (b : Bool) : Fin P ↪ Finset (Fin N) := ⟨fun i => (rowEdge a d (f i) b).map g, by
    intro i j h
    exact f.injective (rowEdge_injective hd' (map_injective g h)).1⟩
  refine ⟨l,sl,F true,F false,?_,?_,?_⟩
  · have hh (i : Fin P) (b : Bool) : (F b i).card = 2 := by
      change ((rowEdge a d (f i) b).map g).card = 2
      rw [card_map]
      exact side_card _ _ _
    exact fun i => ⟨hh i true,hh i false⟩
  · intro i j h
    exact (by decide : true ≠ false) (rowEdge_injective hd' (map_injective g h)).2
  · intro S
    refine good_counts a f g c l he ha ht' hs S _ (active_count a d f g S _ ?_)
    intro i hi b
    cases b
    · exact (mem_filter.mp hi).2.2
    · exact (mem_filter.mp hi).2.1

/-! ## Binomial estimates

The two adjacent terms together dominate the term of an interior
index. We keep this gain twice, for the selection of squares and for
one further selection. -/

variable {n k u v b : ℕ}

lemma adjacent (hk : 0 < k) (hn : k < n) :
    n.choose k ^ 2 ≤ 4 * n.choose (k-1) * n.choose (k+1) := by
  have ha : n.choose k * k ≤ n.choose (k-1) * (2*(n-k)) := by
    have h := Nat.choose_succ_right_eq n (k-1)
    rw [Nat.sub_add_cancel hk] at h
    exact h.le.trans (Nat.mul_le_mul_left _ (by omega))
  have hb : n.choose k * (n-k) ≤ n.choose (k+1) * (2*k) := by
    rw [← Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k*(n-k) from Nat.mul_pos hk (Nat.sub_pos_of_lt hn))
  calc
    _ = n.choose k * k * (n.choose k * (n-k)) := by ring
    _ ≤ _ := Nat.mul_le_mul ha hb
    _ = _ := by ring

def bonus (H h : ℕ) : ℝ := if h < H then 2 else 1

lemma bonus_pos (H h : ℕ) : 0 < bonus H h := by unfold bonus; split <;> norm_num

lemma bonus_sq (H h : ℕ) : bonus H h * bonus H h = factor H h := by
  unfold bonus factor
  split <;> norm_num

lemma tilted {x : ℝ} (hx : 0 < x) (hkn : k ≤ n) (hi : h < H → 0 < k ∧ k < n) :
    bonus H h * (n.choose k:ℝ) * x^k ≤ (1+x)^n := by
  let f (i : ℕ) := x^i * (n.choose i:ℝ)
  have he : (1+x)^n = ∑ i ∈ range (n+1), f i := by
    rw [add_comm,add_pow]
    simp only [one_pow,mul_one,f]
  have hp (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  rw [he,bonus]
  split_ifs with h
  · obtain ⟨hk,hn⟩ := hi h
    have hm : f k ^ 2 ≤ 4 * f (k-1) * f (k+1) := by
      have ha : (n.choose k:ℝ)^2 ≤ 4 * (n.choose (k-1):ℝ) * n.choose (k+1) := by
        exact_mod_cast adjacent hk hn
      have hpow : (x^k)^2 = x^(k-1)*x^(k+1) := by
        rw [← pow_mul,← pow_add,show k*2 = k-1+(k+1) by omega]
      unfold f
      rw [mul_pow,hpow]
      exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)
    have hsum : f k ≤ f (k-1)+f (k+1) := by
      nlinarith [hp k,hp (k-1),hp (k+1),sq_nonneg (f (k-1)-f (k+1))]
    have hs : ({k-1,k,k+1}:Finset ℕ) ⊆ range (n+1) := by
      intro i hi'
      simp only [mem_insert,mem_singleton] at hi'
      rw [mem_range]
      omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hp i))
    rw [sum_insert (by simp; omega),sum_insert (by simp),sum_singleton]
    have hf : f k = x^k * n.choose k := rfl
    nlinarith only [hf,hsum]
  · have hh := single_le_sum (s := range (n+1)) (f := f) (fun i _ => hp i)
      (mem_range.mpr (show k < n+1 by omega))
    simpa only [one_mul,mul_comm (n.choose k:ℝ)] using hh

/-! ## Certified linear bounds

Use the logarithm scaled by 2^28. A dyadic approximation, squared
twelve times with downward rounding, gives certified upper bounds.
All computations required from the kernel in the certificate use
only integers. -/

def lg (x : ℝ) : ℝ := 268435456 * Real.log x

lemma lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  simp only [lg,Real.log_mul hx.ne' hy.ne',mul_add]

lemma lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x - lg y := by
  simp only [lg,Real.log_div hx.ne' hy.ne',mul_sub]

lemma lg_pow (x : ℝ) (n : ℕ) : lg (x^n) = n*lg x := by
  rw [lg,lg,Real.log_pow]
  ring

lemma lg_mono {x y : ℝ} (hx : 0 < x) (hh : x ≤ y) : lg x ≤ lg y :=
  mul_le_mul_of_nonneg_left (Real.log_le_log hx hh) (by norm_num)

lemma lg_sub {x : ℝ} (hx : 0 < x) : lg x ≤ 268435456 * (x-1) :=
  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (by norm_num)

lemma lg_one : lg 1 = 0 := by simp [lg]

def rounds (z : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 => let r := rounds z j; r*r / 1099511627776

def power (w : ℤ) := rounds (1099511627776+w).toNat 12

def valW (w : ℤ) : ℝ := (power w:ℝ) / 1099511627776

lemma rounds_le (z j : ℕ) :
    (rounds z j:ℝ) / 1099511627776 ≤ ((z:ℝ) / 1099511627776) ^ (2^j) := by
  induction j with
  | zero => simp [rounds]
  | succ j ih =>
    rw [pow_succ, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih 2)
    have h : (rounds z (j+1):ℝ) * 1099511627776 ≤ (rounds z j:ℝ) * rounds z j := by
      exact_mod_cast Nat.div_mul_le_self (rounds z j * rounds z j) 1099511627776
    nlinarith only [h]

lemma power_bound {w : ℤ} (hw : 0 < valW w) : lg (valW w) ≤ w := by
  let z := (1099511627776+w).toNat
  have he : valW w ≤ ((z:ℝ)/1099511627776)^(2^12:ℕ) := rounds_le z 12
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at he
    norm_num at he
    exact hw.not_ge he
  have h : (z:ℝ) = 1099511627776 + (w:ℝ) := by
    have hh : (z:ℤ) = 1099511627776+w := Int.toNat_of_nonneg (by unfold z at hz; omega)
    exact_mod_cast hh
  have hp := lg_mono hw he
  rw [lg_pow] at hp
  have hu := lg_sub (show 0 < (z:ℝ)/1099511627776 by positivity)
  have ht := hp.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [h] at ht
  norm_num at ht
  linarith

def binOK (a b : ℕ) (u v : ℤ) : Bool :=
  decide (a * 1099511627776 * power v + b * 1099511627776 ^ 2 ≤ a * power u * power v)

lemma valW_nonneg (w : ℤ) : 0 ≤ valW w := by unfold valW; positivity

lemma bin_bound {a b : ℕ} {u v : ℤ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (h : binOK a b u v = true) :
    0 < valW v ∧ 1 + ((b:ℝ)/a)/valW v ≤ valW u := by
  have hw := of_decide_eq_true h
  have he : a * valW v + b ≤ a * valW u * valW v := by
    have hc : (a:ℝ) * 1099511627776 * power v + b * (1099511627776:ℝ)^2 ≤
        (a:ℝ) * power u * power v := by exact_mod_cast hw
    unfold valW
    linarith only [hc]
  have hv : 0 < valW v := by
    by_contra! hz
    rw [le_antisymm hz (valW_nonneg v)] at he
    linarith
  refine ⟨hv,?_⟩
  field_simp
  linarith only [he]

lemma choose_pos (hn : k ≤ n) : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn

lemma bin_cost {a b h₀ : ℕ} {u v : ℤ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (h : binOK a b u v = true) (hn : k ≤ n) (hi : h₀ < H → 0 < k ∧ k < n) :
    lg (bonus H h₀) + lg (n.choose k) + k * lg ((b:ℝ)/a) ≤ (u:ℝ)*n + (v:ℝ)*k := by
  obtain ⟨hv,hu⟩ := bin_bound ha hb h
  have hb' : (0:ℝ) < b/a := by positivity
  have ht := div_pos hb' hv
  have h₁ := lg_mono (mul_pos (mul_pos (bonus_pos H h₀) (choose_pos hn)) (pow_pos ht k))
    (tilted ht hn hi)
  have h₂ := lg_mono (by positivity) hu
  have h₃ := power_bound (lt_of_lt_of_le (by positivity) hu)
  rw [lg_mul (mul_pos (bonus_pos H h₀) (choose_pos hn)) (pow_pos ht k),
    lg_mul (bonus_pos H h₀) (choose_pos hn), lg_pow, lg_pow,
    lg_div hb' hv] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left (h₂.trans h₃) (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (power_bound hv) (Nat.cast_nonneg (α := ℝ) k)]

lemma plain_cost {u v : ℤ} (h : binOK 1 1 u v = true) (hn : k ≤ n) :
    lg (n.choose k) ≤ (u:ℝ)*n + (v:ℝ)*k := by
  have hh := bin_cost (H := 0) (h₀ := 0) (by norm_num) (by norm_num) h hn (by omega)
  simpa [bonus,lg_one] using hh

lemma bonus_cost {h₀ : ℕ} {u v : ℤ} (h : binOK 1 1 u v = true) (hn : k ≤ n)
    (hi : h₀ < H → 0 < k ∧ k < n) :
    lg (bonus H h₀) + lg (n.choose k) ≤ (u:ℝ)*n + (v:ℝ)*k := by
  simpa [lg_one] using bin_cost (by norm_num) (by norm_num) h hn hi

def quotOK (a b W k : ℕ) (u v : ℤ) : Bool :=
  decide (0 < a ∧ a < b ∧ 0 < W ∧ 0 < k ∧
    1073741824 * W * 1099511627776 ≤ power u * k * a ∧
    1073741824 * W * 1099511627776 ≤ power v * k * b)

lemma end_cost {a W k : ℕ} {u : ℤ}
    (ha : 0 < (a:ℝ)) (hw : 0 < (W:ℝ)) (hk : 0 < (k:ℝ))
    (h : 1073741824 * W * 1099511627776 ≤ power u * k * a) :
    lg (1073741824 * (W:ℝ) / (k*a)) ≤ u := by
  have he : 1073741824 * (W:ℝ) / (k*a) ≤ valW u := by
    unfold valW
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [← mul_assoc (power u : ℝ)]
    exact_mod_cast h
  have hp : (0:ℝ) < 1073741824 * (W:ℝ) / (k*a) := by positivity
  exact (lg_mono hp he).trans (power_bound (hp.trans_le he))

lemma ratio_line {X Y E W k a u : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (he : 0 < E) (hw : 0 < W)
    (hk : 0 < k) (ha : 0 < a) (hu : lg (1073741824*W/(k*a)) ≤ u) :
    4*E*lg (X/Y) ≤ k*X-1073741824*E + 4*E*u +
      (a*E-W*Y)*(1073741824*E/(W*Y)) := by
  have h₁ : 0 < k*X/(1073741824*E) := by positivity
  have h₂ : 0 < 1073741824*W/(k*a) := by positivity
  have h₃ : 0 < a*E/(W*Y) := by positivity
  have hprod : lg (X/Y) = lg (k*X/(1073741824*E)) +
      lg (1073741824*W/(k*a)) + lg (a*E/(W*Y)) := by
    rw [← lg_mul h₁ h₂,← lg_mul (mul_pos h₁ h₂) h₃]
    congr 1
    field_simp
  rw [hprod]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (lg_sub h₁) hu)
    (lg_sub h₃)) (by positivity : 0 ≤ 4*E)).trans_eq ?_
  field_simp
  ring

lemma ratio_cost {a b W k : ℕ} {u v : ℤ} {X Y E : ℝ}
    (h : quotOK a b W k u v = true) (hx : 0 < X) (hy : 0 < Y) (he : 0 < E)
    (hl : a*E ≤ W*Y) (hr : W*Y ≤ b*E) :
    ((b:ℝ)-a)*(4*E*lg (X/Y)) ≤
      ((b:ℝ)-a)*(k*X-1073741824*E) + 4*((b*E-W*Y)*u+(W*Y-a*E)*v) := by
  obtain ⟨ha,hb,hw,hk,h₁,h₂⟩ := of_decide_eq_true h
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast lt_trans ha hb
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hw
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl' := mul_le_mul_of_nonneg_left
    (ratio_line hx hy he hw' hk' ha' (end_cost ha' hw' hk' h₁)) (sub_nonneg.mpr hr)
  have hr' := mul_le_mul_of_nonneg_left
    (ratio_line hx hy he hw' hk' hb' (end_cost hb' hw' hk' h₂)) (sub_nonneg.mpr hl)
  apply le_of_mul_le_mul_left _ he
  linear_combination hl' + hr'

def entryCost (H h n k : ℕ) : ℝ := lg (bonus H h) + lg (n.choose k)

def mainCost (H h P e : ℕ) (r : ℝ) : ℝ := entryCost H h P e + e * lg r

def tailCost (e : ℕ) (X Y : ℝ) := 4*(e:ℝ)*lg (X/Y)

lemma over_cost {P n k : ℕ} {C X Y r : ℝ}
    (hr : 0 < r) (hp : e ≤ P) (hk : k ≤ n) (hc : 0 < C) (hx : 0 < X) (hy : 0 < Y)
    (hbad : (1/r)^e / factor H h <
      (P.choose e:ℝ)*((n.choose k:ℝ)*(C*(X/Y)^(4*e)))) :
    0 < mainCost H h P e r + entryCost H h n k + lg C + tailCost e X Y := by
  rw [← bonus_sq] at hbad
  have hh := bonus_pos H h
  have ha := choose_pos hp
  have hb := choose_pos hk
  have ht := div_pos hx hy
  have hl : lg ((1/r)^e / (bonus H h * bonus H h)) <
      lg ((P.choose e:ℝ)*((n.choose k:ℝ)*(C*(X/Y)^(4*e)))) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hbad) (by norm_num)
  rw [lg_div (by positivity) (mul_pos hh hh), lg_pow, lg_div (by norm_num) hr, lg_one,
    lg_mul hh hh, lg_mul ha (by positivity), lg_mul hb (by positivity),
    lg_mul hc (by positivity), lg_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
  unfold mainCost entryCost tailCost
  linarith only [hl]

lemma over_pair {P n k : ℕ} {X Y r : ℝ}
    (hr : 0 < r) (hp : e ≤ P) (hk : k ≤ n) (hx : 0 < X) (hy : 0 < Y)
    (hbad : (1/r)^e / factor H h < (P.choose e:ℝ)*((n.choose k:ℝ)*(X/Y)^(4*e))) :
    0 < mainCost H h P e r + entryCost H h n k + tailCost e X Y := by
  have hh := over_cost (H := H) (h := h) hr hp hk (by norm_num : (0:ℝ) < 1)
    hx hy (by rwa [one_mul])
  simpa only [lg_one, add_zero] using hh

lemma entry_bound {h₀ : ℕ} {u v : ℤ} (h : binOK 1 1 u v = true) (hn : k ≤ n)
    (hi : h₀ < H → 0 < k ∧ k < n) :
    entryCost H h₀ n k ≤ (u:ℝ)*n + (v:ℝ)*k := bonus_cost h hn hi

lemma main_bound {a b : ℕ} {u v : ℤ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (hbin : binOK a b u v = true) (hn : e ≤ P) (hi : h < H → 0 < e ∧ e < P) :
    mainCost H h P e (b/(a:ℝ)) ≤ (u:ℝ)*P + (v:ℝ)*e := bin_cost ha hb hbin hn hi

/-! The second estimate is useful even if the classes have fewer
than s places. The extra witness condition pays for missing places
by passing from the first containment factor to the second. -/

def slotOK (b W : ℕ) (v : ℤ) := decide (1099511627776 * b^4 ≤ power v * (b+W)^4)

lemma slot_gain {b W : ℕ} {v : ℤ} (hb : 0 < (b:ℝ)) (hw : 0 < (W:ℝ))
    (h : slotOK b W v = true) : -(4 * lg (1 + (W:ℝ)/b)) ≤ v := by
  have ht : 0 < 1+(W:ℝ)/b := by positivity
  have hv : 1 / (1 + (W:ℝ)/b)^4 ≤ valW v := by
    have hh : (1099511627776:ℝ) * (b:ℝ)^4 ≤ power v * ((b:ℝ)+W)^4 := by
      exact_mod_cast of_decide_eq_true h
    unfold valW
    rw [show 1 + (W:ℝ)/b = (b+W)/b by field_simp, div_pow, one_div, inv_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    rwa [mul_comm]
  have hp := lg_mono (by positivity) hv
  rw [lg_div (by norm_num) (pow_pos ht _),lg_one,lg_pow, Nat.cast_ofNat,zero_sub] at hp
  exact hp.trans (power_bound (lt_of_lt_of_le (by positivity) hv))

lemma slot_ratio {X Y E b W : ℝ} (hb : 0 < b) (hw : 0 < W) (he : 0 < E)
    (hx : 0 < X) (hxy : X < Y) (hy : W*Y ≤ b*E) :
    4*E*lg (X/Y) ≤ (Y-X)*(-(4 * lg (1+W/b))) := by
  have hy' := hx.trans hxy
  have h₁ := lg_sub (div_pos hx hy')
  have h₂ := lg_sub (show 0 < 1+W/b by positivity)
  have he' : E * (X/Y-1) + (Y-X)*(1+W/b-1) ≤ 0 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hxy.le)]
  linarith only [mul_le_mul_of_nonneg_left h₁ he.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy.le),he']

lemma slot_bound {M b W : ℕ} {u v : ℤ} {Z c : ℝ}
    (hb : 0 < (b:ℝ)) (hw : 0 < (W:ℝ)) (he : 0 < (e:ℝ))
    (hx : c < M) (hms : M < s) (hz : 0 < Z)
    (hy : W*((s:ℝ)-c) ≤ b*(e:ℝ))
    (hbin : binOK 1 1 u v = true) (h : slotOK b W v = true) :
    tailCost e (M-c) Z ≤ u*(M:ℝ)+v*(s:ℝ)+tailCost e (s-c) Z := by
  have hxy : (M:ℝ) - c < s - c := sub_lt_sub_right (Nat.cast_lt.mpr hms) _
  have hx' := sub_pos.mpr hx
  have hh := (slot_ratio hb hw he hx' hxy hy).trans
    (mul_le_mul_of_nonneg_left (slot_gain hb hw h) (sub_nonneg.mpr hxy.le))
  rw [lg_div hx' (hx'.trans hxy)] at hh
  have hm := plain_cost hbin (le_refl M)
  rw [Nat.choose_self,Nat.cast_one,lg_one] at hm
  unfold tailCost
  rw [lg_div hx' hz,lg_div (hx'.trans hxy) hz]
  linarith only [hh,hm]

/-! ## Integer linear combinations for two, three or four layers

The coordinates of a linear form correspond in order to the requested
number of squares, number of labels, deficit, constant one, number of
omitted labels, number of active vertices, number in selected classes
and total number of squares. -/

structure Point where
  H : ℕ
  q : ℕ
  h : ℕ
  U : ℕ
  P : ℕ
  L : ℕ

def Point.count (x : Point) := x.q+x.h
def Point.size (x : Point) := x.H+x.q+x.U+2
def Point.active (x : Point) := x.L*x.H
def Point.M (x : Point) := x.L*x.h

structure Lin where
  e : ℤ
  H : ℤ
  q : ℤ
  i : ℤ
  U : ℤ
  D : ℤ
  M : ℤ
  P : ℤ

namespace Lin

def zeroL : Lin := ⟨0,0,0,0,0,0,0,0⟩
def ee : Lin := ⟨1,0,0,0,0,0,0,0⟩
def hh : Lin := ⟨0,1,0,0,0,0,0,0⟩
def qq : Lin := ⟨0,0,1,0,0,0,0,0⟩
def ii : Lin := ⟨0,0,0,1,0,0,0,0⟩
def uu : Lin := ⟨0,0,0,0,1,0,0,0⟩
def dd : Lin := ⟨0,0,0,0,0,1,0,0⟩
def mm : Lin := ⟨0,0,0,0,0,0,1,0⟩
def pp : Lin := ⟨0,0,0,0,0,0,0,1⟩

instance : Add Lin := ⟨fun a b =>
  ⟨a.e+b.e,a.H+b.H,a.q+b.q,a.i+b.i,a.U+b.U,a.D+b.D,a.M+b.M,a.P+b.P⟩⟩

instance : Sub Lin := ⟨fun a b =>
  ⟨a.e-b.e,a.H-b.H,a.q-b.q,a.i-b.i,a.U-b.U,a.D-b.D,a.M-b.M,a.P-b.P⟩⟩

def times (z : ℤ) (a : Lin) : Lin := ⟨z*a.e,z*a.H,z*a.q,z*a.i,z*a.U,z*a.D,z*a.M,z*a.P⟩

def smallH := ee-qq
def sizeS := hh+qq+uu+times 2 ii

def eval (x : Point) (v : Lin) : ℝ :=
  v.e*(x.count:ℝ) + v.H*(x.H:ℝ) + v.q*(x.q:ℝ) + v.i +
    v.U*(x.U:ℝ) + v.D*(x.active:ℝ) + v.M*(x.M:ℝ) + v.P*(x.P:ℝ)

variable (x : Point)

lemma plus (a b : Lin) : eval x (a+b) = eval x a + eval x b := by
  change eval x ⟨a.e+b.e,a.H+b.H,a.q+b.q,a.i+b.i,a.U+b.U,a.D+b.D,a.M+b.M,a.P+b.P⟩ = _
  simp only [eval,Int.cast_add]
  ring

lemma minus (a b : Lin) : eval x (a-b) = eval x a - eval x b := by
  change eval x ⟨a.e-b.e,a.H-b.H,a.q-b.q,a.i-b.i,a.U-b.U,a.D-b.D,a.M-b.M,a.P-b.P⟩ = _
  simp only [eval,Int.cast_sub]
  ring

lemma scalar (z : ℤ) (a : Lin) : eval x (times z a) = (z:ℝ) * eval x a := by
  simp only [eval,times,Int.cast_mul]
  ring

lemma e0 : eval x zeroL = 0 := by simp [eval,zeroL]
lemma eE : eval x ee = x.count := by simp [eval,ee]
lemma eH : eval x hh = x.H := by simp [eval,hh]
lemma eQ : eval x qq = x.q := by simp [eval,qq]
lemma eI : eval x ii = 1 := by simp [eval,ii]
lemma eU : eval x uu = x.U := by simp [eval,uu]
lemma eD : eval x dd = x.active := by simp [eval,dd]
lemma eM : eval x mm = x.M := by simp [eval,mm]
lemma eP : eval x pp = x.P := by simp [eval,pp]
lemma eh : eval x smallH = x.h := by simp [smallH,minus,eE,eQ,Point.count]
lemma eS : eval x sizeS = x.size := by simp [sizeS,plus,scalar,eH,eQ,eU,eI,Point.size]

def negative (v : Lin) : Bool :=
  decide (v.e < 0 ∧ v.H ≤ 0 ∧ v.q ≤ 0 ∧ v.i ≤ 0 ∧ v.U ≤ 0 ∧ v.D ≤ 0 ∧ v.M ≤ 0 ∧ v.P ≤ 0)

lemma negative_eval {v : Lin} (h : negative v = true) (he : 0 < x.count) : eval x v < 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := of_decide_eq_true h
  unfold eval
  have hc (z : ℤ) (hz : z ≤ 0) (n : ℕ) : (z:ℝ)*n ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) (by positivity)
  have he' : (v.e:ℝ)*x.count < 0 :=
    mul_neg_of_neg_of_pos (by exact_mod_cast h₁) (by positivity)
  linarith only [he', hc _ h₂ x.H,hc _ h₃ x.q,(show (v.i:ℝ) ≤ 0 by exact_mod_cast h₄),
    hc _ h₅ x.U,hc _ h₆ x.active,hc _ h₇ x.M,hc _ h₈ x.P]

end Lin

open Lin

structure Zone (x : Point) (t : ℕ) : Prop where
  low : 1 ≤ t
  high : t ≤ 4
  hq : 2 ≤ x.q
  hh : 1 ≤ x.h
  hhH : x.h ≤ x.H
  hc : x.q + x.H ≤ x.P
  hd : x.size < x.active
  hs : 4*x.count ≤ t*x.size
  hm : 4*x.count ≤ t*x.M
  hr : 2 ≤ t → x.active ≤ 112*(x.size+1)
  hl : 3 ≤ x.L
  reg : t = 4 → x.U = 0 ∧ 12 ≤ x.H ∧ 2*x.size ≤ x.active+x.H+1 ∧
    x.active ≤ 4*x.P+3 ∧ x.P+x.q+3 ≤ x.active ∧
    x.P ≤ x.H+x.q+x.L*(x.q-1)
  trunc : 2 ≤ t → t < 4 → 10 ≤ x.H ∧ 2*x.U+2*x.q ≤ x.H ∧
    (t-1)*x.active ≤ 4*x.P+(t-1)*3 ∧ x.P+x.q+2*x.U ≤ 2*x.H ∧
    x.P ≤ x.H+x.q+2*(x.q-1)

variable {x : Point} {a l r : ℕ}

lemma Zone.hpos (z : Zone x t) : 0 < x.count := (Nat.add_pos_right x.q z.hh)

lemma Zone.hP (z : Zone x t) : x.count ≤ x.P :=
  (Nat.add_le_add_left z.hhH x.q).trans z.hc

lemma Zone.hM (z : Zone x t) : x.M ≤ x.active := Nat.mul_le_mul_left x.L z.hhH

lemma Zone.left (z : Zone x t) : center t x.count < x.M :=
  center_lt (by have := z.low; omega) z.hm

lemma Zone.right (z : Zone x t) : center t x.count < x.size :=
  center_lt (by have := z.low; omega) z.hs

def shift (t : ℕ) (u : Lin) := times 6 u + times 3 ii - times (↑(12/t:ℕ)) ee

lemma eval_shift (z : Zone x t) (u : Lin) :
    eval x (shift t u) = 6*(eval x u-center t x.count) := by
  have ht := z.low
  have ht' := z.high
  simp only [shift,minus,plus,scalar,eI,eE,center,Int.cast_natCast,Int.cast_ofNat]
  interval_cases t <;> norm_num <;> ring

def scaled (x : Point) (t : ℕ) := 24576*((x.active:ℝ)-center t x.count)

structure Box (x : Point) (t a b l r : ℕ) : Prop where
  left : a*(x.count:ℝ) ≤ scaled x t
  right : scaled x t ≤ b*(x.count:ℝ)
  low : l ≤ min x.L 1024
  high : min x.L 1024 ≤ r

lemma Box.lower (y : Box x t a b l r) : l ≤ x.L := y.low.trans (min_le_left _ _)
lemma Box.upper (y : Box x t a b l r) (hr : r < 1024) : x.L ≤ r := by
  have := y.high
  omega

inductive Gap
  | deficit | one | labels | occupied | available | classes | cutoff | width | noOmit
  | capacity | total | growth | lowL | lowM | highM | lowRest | highRest | complement
  | left | right | small

def gap (t a b l r : ℕ) : Gap → Lin
  | .deficit => qq - times 2 ii
  | .one => smallH - ii
  | .labels => hh - times (if t < 4 then 10 else 12) ii
  | .occupied => times t sizeS - times 4 ee
  | .available => times t mm - times 4 ee
  | .classes => dd - mm
  | .cutoff => times 112 (sizeS+ii) - dd
  | .width => if t < 4 then hh - times 2 uu - times 2 qq else dd+hh+ii-times 2 sizeS
  | .noOmit => if t < 4 then zeroL else zeroL-uu
  | .capacity => times 4 pp - times (if t < 4 then ↑(t-1:ℕ) else 1) (dd-times 3 ii)
  | .total => (if t < 4 then times 2 hh - qq - times 2 uu else dd - qq - times 3 ii) - pp
  | .growth => if r < 1024 then hh+qq+times (if t < 4 then 2 else ↑r) (qq-ii)-pp else zeroL
  | .lowL => dd - times l hh
  | .lowM => mm - times l smallH
  | .highM => if r < 1024 then times r smallH - mm else zeroL
  | .lowRest => dd-mm-times l (hh-smallH)
  | .highRest => if r < 1024 then times r (hh-smallH) - (dd-mm) else zeroL
  | .complement => if r < 1024 ∧ ¬t < 4 then hh+qq+times r ee-mm-times l ii-pp else zeroL
  | .left => times 4096 (shift t dd) - times a ee
  | .right => times b ee - times 4096 (shift t dd)
  | .small => times 64 ee - hh

set_option maxHeartbeats 850000 in
lemma gap_ok (z : Zone x t) (ht : 2 ≤ t) (y : Box x t a b l r) (hs : x.H ≤ 64*x.count) (g : Gap) :
    0 ≤ eval x (gap t a b l r g) := by
  have tr : ¬t < 4 → t = 4 := fun h => le_antisymm z.high (le_of_not_gt h)
  have hq : 1 ≤ x.q := le_trans (by decide) z.hq
  have hL : (l:ℝ) ≤ x.L := by exact_mod_cast y.lower
  have hR (h : r < 1024) : (x.L:ℝ) ≤ r := by exact_mod_cast y.upper h
  have hc : (x.h:ℝ) ≤ x.H := by exact_mod_cast z.hhH
  cases g <;> simp only [gap] <;> (try split_ifs with h₁) <;>
    simp only [eval_shift z,plus,minus,scalar,e0,eE,eH,eQ,eI,eU,eD,eM,eP,eh,eS,
      Int.cast_natCast,Int.cast_ofNat,Int.cast_one,mul_one,one_mul,sub_nonneg]
  · exact_mod_cast z.hq
  · exact_mod_cast z.hh
  · exact_mod_cast (z.trunc ht h₁).1
  · exact_mod_cast (z.reg (tr h₁)).2.1
  · exact_mod_cast z.hs
  · exact_mod_cast z.hm
  · exact_mod_cast z.hM
  · exact_mod_cast z.hr ht
  · rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (z.trunc ht h₁).2.1
  · exact_mod_cast (z.reg (tr h₁)).2.2.1
  · exact le_rfl
  · simp [(z.reg (tr h₁)).1]
  · have hh := (z.trunc ht h₁).2.2.1
    rw [mul_sub, sub_le_iff_le_add]
    exact_mod_cast hh
  · rw [sub_le_iff_le_add]
    exact_mod_cast (z.reg (tr h₁)).2.2.2.1
  · rw [le_sub_iff_add_le, le_sub_iff_add_le,add_right_comm]
    exact_mod_cast (z.trunc ht h₁).2.2.2.1
  · rw [le_sub_iff_add_le,le_sub_iff_add_le,add_right_comm]
    exact_mod_cast (z.reg (tr h₁)).2.2.2.2.1
  · rename_i h₂
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
    exact_mod_cast (z.trunc ht h₂).2.2.2.2
  · rename_i h₂
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
    exact_mod_cast ((z.reg (tr h₂)).2.2.2.2.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (y.upper h₁)) _))
  · exact le_rfl
  · exact_mod_cast Nat.mul_le_mul_right x.H y.lower
  · exact_mod_cast Nat.mul_le_mul_right x.h y.lower
  · exact_mod_cast Nat.mul_le_mul_right x.h (y.upper h₁)
  · exact le_rfl
  · simp only [Point.active,Point.M,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hc)]
  · simp only [Point.active,Point.M,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (hR h₁) (sub_nonneg.mpr hc)]
  · exact le_rfl
  · have hh := (z.reg (tr h₁.2)).2.2.2.2.2
    have hu : (x.P:ℝ) ≤ x.H + (x.q:ℝ) + x.L*((x.q:ℝ)-1) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
      exact_mod_cast hh
    simp only [Point.M,Point.count,Nat.cast_mul,Nat.cast_add]
    nlinarith only [hu,hL,mul_le_mul_of_nonneg_right (hR h₁.1)
      (by positivity : 0 ≤ (x.q:ℝ)+x.h)]
  · exact le_rfl
  · have h := y.left
    unfold scaled at h
    linarith only [h]
  · have h := y.right
    unfold scaled at h
    linarith only [h]
  · exact_mod_cast hs

def meets (x : Point) (t : ℕ) :=
  fits t x.active x.P x.H x.L x.count x.h x.size (cost t x.H x.h x.count)

def invRate (t : ℕ) : ℝ := if t = 1 then 6/5 else 5/4

def pay (x : Point) (t : ℕ) := mainCost x.H x.h x.P x.count (invRate t)

def labelsCost (x : Point) := entryCost x.H x.h x.H x.h

def containCost (x : Point) (t : ℕ) (v : ℝ) :=
  tailCost x.count (v-center t x.count) (x.active-center t x.count)

structure Excess (x : Point) (t : ℕ) : Prop where
  classes : 0 < pay x t + labelsCost x + containCost x t x.M
  slots : t ≠ 1 → x.size ≤ x.M → 0 < pay x t + labelsCost x + lg (x.M.choose x.size) +
    containCost x t x.size
  all : t ≠ 1 → 0 < pay x t + entryCost x.H x.h x.active x.size + containCost x t x.size

lemma excess (z : Zone x t) (h : ¬meets x t) : Excess x t := by
  have hD : 0 < (x.active:ℝ)-center t x.count :=
    sub_pos.mpr (lt_trans z.right (Nat.cast_lt.mpr z.hd))
  have hr : cost t x.H x.h x.count = (1/(invRate t))^x.count / factor x.H x.h := by
    unfold cost rho invRate
    split <;> norm_num
  have hh : 0 < invRate t := by unfold invRate; split <;> norm_num
  refine ⟨?_,fun _ hs => ?_,fun _ => ?_⟩
  · exact over_pair hh z.hP z.hhH (sub_pos.mpr z.left) hD
      (by rw [← hr]; exact lt_of_not_ge (fun he => h (Or.inl he)))
  · have hc := choose_pos hs
    exact over_cost hh z.hP z.hhH hc (sub_pos.mpr z.right) hD
      (by rw [← hr]; exact lt_of_not_ge (fun he => h (Or.inr (Or.inl ⟨hs,he⟩))))
  · exact over_pair hh z.hP z.hd.le (sub_pos.mpr z.right) hD
      (by rw [← hr]; exact lt_of_not_ge (fun he => h (Or.inr (Or.inr ⟨z.hd.le,he⟩))))

structure Cut where
  mode : ℕ
  p0 : ℤ
  p1 : ℤ
  h0 : ℤ
  h1 : ℤ
  s0 : ℤ
  s1 : ℤ
  k : ℕ
  u : ℤ
  v : ℤ

namespace Cut

def indices (w : Cut) : Lin := if w.mode = 0 then mm else sizeS

def menu (w : Cut) : Lin :=
  times w.p0 pp + times w.p1 ee +
    (if w.mode = 2 then zeroL else times w.h0 hh + times w.h1 smallH) +
    (if w.mode = 0 then zeroL else times w.s0 (if w.mode = 1 then mm else dd) + times w.s1 sizeS)

def valid (w : Cut) (t a b : ℕ) : Bool :=
  decide (w.mode ≤ 2 ∧ (t = 1 → w.mode = 0)) &&
    binOK (if t = 1 then 5 else 4) (if t = 1 then 6 else 5) w.p0 w.p1 &&
    (decide (w.mode = 2) || binOK 1 1 w.h0 w.h1) &&
    (decide (w.mode = 0) || binOK 1 1 w.s0 w.s1) &&
    (decide (w.mode ≠ 1) || slotOK b 24576 w.s1) &&
    quotOK a b 24576 w.k w.u w.v

def line (w : Cut) (t a b : ℕ) : Lin :=
  times (↑b-(a:ℤ)) (times 6 w.menu + times w.k (shift t w.indices) - times 6442450944 ee)
  + times (24*w.u) (times b ee - times 4096 (shift t dd))
  + times (24*w.v) (times 4096 (shift t dd) - times a ee)

lemma indices_pos (z : Zone x t) (w : Cut) : center t x.count < eval x w.indices := by
  unfold indices
  split
  · rw [eM]; exact z.left
  · rw [eS]; exact z.right

lemma menu_pos (z : Zone x t) (y : Box x t a b l r) (h : Excess x t)
    {w : Cut} (hv : w.valid t a b = true) :
    0 < eval x w.menu + containCost x t (eval x w.indices) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hm,hm'⟩,hp⟩,hh⟩,hs⟩,h₁⟩,hc⟩ := hv
  have hb : (0:ℝ) < b := by
    obtain ⟨aa,ab,_⟩ := of_decide_eq_true hc
    exact_mod_cast lt_trans aa ab
  have hP : pay x t ≤ w.p0*(x.P:ℝ) + w.p1*(x.count:ℝ) := by
    have hu := z.hc
    have he := z.hpos
    have ha : (0:ℝ) < (↑(if t = 1 then 5 else 4 : ℕ) : ℝ) := by split <;> norm_num
    have hb' : (0:ℝ) < (↑(if t = 1 then 6 else 5 : ℕ) : ℝ) := by split <;> norm_num
    have h' := main_bound (H := x.H) (h := x.h) ha hb' hp z.hP
      (fun hi => ⟨he,by unfold Point.count; omega⟩)
    by_cases h : t = 1 <;> simpa [pay,invRate,h] using h'
  have hH (ha : w.mode ≠ 2) : labelsCost x ≤ w.h0*(x.H:ℝ) + w.h1*(x.h:ℝ) :=
    entry_bound (hh.resolve_left ha) z.hhH (fun h => ⟨z.hh,h⟩)
  rcases (by omega : w.mode = 0 ∨ w.mode = 1 ∨ w.mode = 2) with hw | hw | hw
  · simp [menu,hw,indices,plus,scalar,e0,eP,eE,eH,eh,eM]
    linarith only [h.classes,hP,hH (by omega)]
  · have hs' := hs.resolve_left (by omega)
    simp [menu,hw,indices,plus,scalar,eP,eE,eH,eh,eM,eS]
    by_cases hsm : x.size ≤ x.M
    · have he := plain_cost hs' hsm
      linarith only [h.slots (by omega) hsm,hP,hH (by omega),he]
    · have hm' : (24576:ℕ)*((x.size:ℝ)-center t x.count) ≤ (b:ℝ)*x.count := by
        have hr := y.right
        unfold scaled at hr
        have hl : (x.size:ℝ) < x.active := by exact_mod_cast z.hd
        norm_num
        linarith only [hr,hl]
      have hd := sub_pos.mpr (lt_trans z.right (Nat.cast_lt.mpr z.hd))
      have he := slot_bound hb (by norm_num : (0:ℝ) < (24576:ℕ))
        (Nat.cast_pos.mpr z.hpos) z.left (lt_of_not_ge hsm) hd hm' hs' (h₁.resolve_left (by omega))
      change containCost x t x.M ≤ _ + containCost x t x.size at he
      linarith only [h.classes,hP,hH (by omega),he]
  · have he := entry_bound (H := x.H) (h₀ := x.h) (hs.resolve_left (by omega))
      z.hd.le (fun _ => ⟨by unfold Point.size; omega,z.hd⟩)
    simp [menu,hw,indices,plus,scalar,e0,eP,eE,eD,eS]
    linarith only [h.all (by omega),hP,he]

lemma line_pos (z : Zone x t) (y : Box x t a b l r) (h : Excess x t)
    {w : Cut} (hv : w.valid t a b = true) : 0 < eval x (w.line t a b) := by
  have hv' := menu_pos z y h hv
  have hq : quotOK a b 24576 w.k w.u w.v = true := (Bool.and_eq_true _ _ |>.mp hv).2
  have hab : (a:ℝ) < b := by exact_mod_cast (of_decide_eq_true hq).2.1
  have hd := sub_pos.mpr (lt_trans z.right (Nat.cast_lt.mpr z.hd))
  have hl := y.left
  have hr := y.right
  unfold scaled at hl hr
  have ht := ratio_cost hq (sub_pos.mpr (indices_pos z w)) hd (Nat.cast_pos.mpr z.hpos)
    (by simpa only [Nat.cast_ofNat] using hl) (by simpa only [Nat.cast_ofNat] using hr)
  unfold containCost tailCost at hv'
  simp only [line,plus,minus,scalar,eE,eval_shift z,eD,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat]
  norm_num only [Nat.cast_ofNat] at ht
  have hp := mul_pos (sub_pos.mpr hab) hv'
  linarith only [hp,ht]

end Cut

/-! ## Certificate verification

Each leaf gives nonnegative integer multipliers of elementary
inequalities and of cuts justified by the preceding estimates. The
resulting linear form has a strictly negative first coefficient and
no positive coefficients. The implications are uniform in the tree. -/

variable {ι : Type}

def combine (f : ι → Lin) : List (ι × ℕ) → Lin
  | [] => zeroL
  | (u,k)::us => times k (f u) + combine f us

lemma combine_ok {f : ι → Lin} {us : List (ι × ℕ)}
    (h : ∀ p ∈ us, 0 ≤ eval x (f p.1)) : 0 ≤ eval x (combine f us) := by
  induction us with
  | nil => simp only [combine,e0,le_refl]
  | cons p us ih =>
    obtain ⟨i,k⟩ := p
    rw [combine, plus, scalar]
    exact add_nonneg (mul_nonneg (by simp) (h (i,k) (by simp)))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

inductive Sheet (ι : Type)
  | leaf (gs : List (ι × ℕ)) (cs : List (Cut × ℕ))
  | classes (m : ℕ) (u v : Sheet ι)
  | bound (m : ℕ) (u v : Sheet ι)

def Sheet.ok (t : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ι → Lin)
    (a b l r : ℕ) : Sheet ι → Bool
  | .leaf gs cs =>
    cs.all (fun c => c.1.valid t a b) &&
      (combine (F a b l r) gs + combine (fun w : Cut => w.line t a b) cs).negative
  | .classes m u v => u.ok t F a b l m && v.ok t F a b (m+1) r
  | .bound m u v => u.ok t F a m l r && v.ok t F m b l r

lemma Sheet.impossible (z : Zone x t) (h : Excess x t)
    {F : ℕ → ℕ → ℕ → ℕ → ι → Lin}
    (ho : ∀ a b l r, Box x t a b l r → ∀ g, 0 ≤ eval x (F a b l r g))
    (y : Box x t a b l r) {w : Sheet ι} (hw : w.ok t F a b l r = true) : False := by
  induction w generalizing a b l r with
  | leaf gs cs =>
    rw [ok,Bool.and_eq_true,List.all_eq_true] at hw
    have hu := negative_eval x hw.2 z.hpos
    rw [plus] at hu
    apply hu.not_ge
    refine add_nonneg (combine_ok (fun p _ => ho a b l r y p.1)) (combine_ok ?_)
    exact fun p hp => (Cut.line_pos z y h (hw.1 p hp)).le
  | classes m u v ihu ihv =>
    rw [ok,Bool.and_eq_true] at hw
    rcases le_or_gt (min x.L 1024) m with hL | hL
    · exact ihu ⟨y.left,y.right,y.low,hL⟩ hw.1
    · exact ihv ⟨y.left,y.right,hL,y.high⟩ hw.2
  | bound m u v ihu ihv =>
    rw [ok,Bool.and_eq_true] at hw
    rcases le_total (scaled x t) (m*(x.count:ℝ)) with hm | hm
    · exact ihu ⟨y.left,hm,y.low,y.high⟩ hw.1
    · exact ihv ⟨hm,y.right,y.low,y.high⟩ hw.2

def chart2 : Sheet Gap :=
  .bound 340535
   (.bound 91482
     (.bound 47416
       (.leaf [(.deficit,34644),(.labels,66353),(.occupied,212123),(.width,203462),(.total,17322),(.lowL,231353),(.lowRest,17322),(.right,11)]
         [])
       (.leaf [(.deficit,1370985885111278),(.total,715304911353414),(.growth,373053621911812),(.highM,90431482810644),(.lowRest,1436970803123068)]
         [ (⟨0,292432356,-122380423,292432356,-182271765,0,0,536870912,9652396,-166746088⟩,5),
          (⟨1,292432356,-122380423,292432356,-182271765,343180764,-255464858,851746543,-114233083,-290611691⟩,9)]))
     (.leaf [(.total,26705396391803),(.growth,8306822700156925),(.highM,16153299924557674),(.lowRest,5564587196496420)]
       [ (⟨0,237280250,-34262827,237280250,-94158970,0,0,536870912,-166746088,-519461020⟩,19),
        (⟨0,129021152,189511299,129021152,129602966,0,0,536870912,-166746088,-519461020⟩,8)]))
   (.leaf [(.deficit,524348861532083840),(.total,2279911246726320),(.growth,103853519040261968),(.highM,2512809522289383424),(.lowRest,71515590606900952)]
     [ (⟨0,4226403,1172754439,4226403,1112792542,0,0,536870912,-519461020,-1224550476⟩,128),
      (⟨0,60549333,428889242,60549333,368967868,0,0,536870912,-519461020,-1224550476⟩,55)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma chart2_checked : chart2.ok 2 (gap 2) 24576 4718592 3 3 = true := by
  decide +kernel

def chart3 : Sheet Gap :=
  .bound 278046
   (.bound 67494
     (.leaf [(.deficit,85834686558370464),(.labels,84465896713014736),(.capacity,7576380454451875),(.total,221028372126037632),(.lowL,231649625425432384),(.lowRest,163854315155124256)]
       [ (⟨1,385762738,-252915626,438291566,-379760564,304524294,-200285374,1103684936,101462591,-278539858⟩,1024),
        (⟨1,336967669,-186931035,389026757,-317070765,330388375,-237575703,1004679319,126694416,-253316754⟩,673)])
     (.bound 136991
       (.bound 96156
         (.leaf [(.deficit,550753157530233344),(.capacity,93170421994797440),(.total,364261929778958144),(.growth,715938705286478848),(.highM,219350983106725120),(.lowRest,998812639093690112)]
           [ (⟨0,283564128,-108905712,330117748,-237193517,0,0,606235143,-117737921,-212731855⟩,8192),
            (⟨1,283564128,-108905712,330117748,-237193517,335209579,-244357920,915246721,-228295994,-323280374⟩,6313)])
         (.leaf [(.capacity,32644464300786),(.total,1600381077339),(.growth,177769950215734),(.highM,109087675021804),(.lowRest,87789182406973),(.left,1233798327)]
           [ (⟨0,186081025,59901273,323236083,-227420679,0,0,790482410,-283951950,-378934256⟩,1)]))
       (.leaf [(.capacity,113723479394069),(.total,11292811742872),(.growth,623672683207396),(.highM,377458493439619),(.lowRest,314136108101424),(.left,112058872)]
         [ (⟨0,186081025,59901273,323236083,-227420679,0,0,790482410,-378934256,-568870121⟩,1)])))
   (.leaf [(.available,7032997429406930),(.capacity,8879450393667609),(.total,502980516020777),(.growth,40978590198129112),(.highM,25965134198124124),(.lowRest,17200860144913376)]
     [ (⟨0,186081025,59901273,323236083,-227420679,0,0,790482410,-568870121,-1328283759⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma chart3_checked : chart3.ok 3 (gap 3) 16384 4718592 3 3 = true := by
  decide +kernel

def chart4 : Sheet Gap :=
  .classes 55
   (.classes 12
     (.bound 1494900
       (.classes 6
         (.classes 4
           (.classes 3
             (.bound 135534
               (.bound 40810
                 (.leaf [(.labels,184892307073255),(.noOmit,3545672241561282),(.total,1751608113842948),(.lowL,684012679169322),(.lowRest,719991920998821)]
                   [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,165150926,-157054402⟩,1),
                    (⟨1,525078965,-424023976,356270266,-273431578,544201272,-506025035,1351945133,124226160,-197967177⟩,7),
                    (⟨2,525078965,-424023976,0,0,306373450,-203005659,1351945133,124226160,-197967177⟩,12)])
                 (.bound 74372
                   (.bound 55092
                     (.leaf [(.labels,11118827701567),(.noOmit,80197730133575),(.total,16117398607303),(.growth,43005161176),(.lowL,11772608141636),(.lowRest,27913494998615),(.right,346501665)]
                       [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,-157054402,-237591351⟩,1)])
                     (.leaf [(.labels,229549120474609),(.noOmit,1585588616577174),(.total,90652992663001),(.growth,212055227024137),(.lowRest,906295996757631),(.complement,67276295402790)]
                       [ (⟨0,152027447,132959121,257019604,-126964519,0,0,789506835,-134139157,-214677153⟩,1),
                        (⟨1,152027447,132959121,257019604,-126964519,380990839,-306526588,991583916,-195305114,-275838629⟩,20)]))
                   (.bound 100399
                     (.leaf [(.labels,158041465531967),(.noOmit,1752809954711956),(.growth,235395717711684),(.lowRest,1323637590410897),(.complement,649061813076629)]
                       [ (⟨0,186081025,59901273,323236083,-227420679,0,0,704095817,-183948464,-264482196⟩,9),
                        (⟨1,207312636,19000545,243004795,-103839386,328625284,-235082953,823421105,-225965084,-306495738⟩,19)])
                     (.leaf [(.deficit,441524136929010),(.noOmit,1450908269084832),(.lowL,187823364126358),(.lowRest,944731567866565),(.complement,980704684008336),(.left,1717384878)]
                       [ (⟨0,181717611,68699234,182428678,7353858,0,0,435110892,-135304069,-215840710⟩,12),
                        (⟨1,181717611,68699234,182428678,7353858,290206938,-178912219,701617670,-263535967,-344063214⟩,13)]))))
               (.bound 450122
                 (.leaf [(.noOmit,731594822291313),(.highM,92153203977793856),(.lowRest,49963914861953664),(.complement,74945872292930496)]
                   [ (⟨0,46624484,506264941,46624484,446339352,0,0,429496730,-212355273,-534447886⟩,11),
                    (⟨0,151610898,133923468,151610898,74018163,0,0,429496730,-212355273,-534447886⟩,256)])
                 (.leaf [(.deficit,453238939841313),(.noOmit,55893171102520),(.highM,2514438123759934),(.lowRest,93530981919291),(.complement,140296472878936),(.left,1647872209)]
                   [ (⟨0,13464312,856786025,13464312,796841340,0,0,429496730,-534447886,-856446076⟩,1)])))
             (.bound 135534
               (.bound 40810
                 (.leaf [(.labels,4133354584219628),(.noOmit,101187979085843824),(.total,54160137929073056),(.lowL,15622786358232160),(.lowRest,14247773450064880)]
                   [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,165150926,-157054402⟩,256),
                    (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,165150926,-157054402⟩,94),
                    (⟨2,1856119666,-1792923386,0,0,270884945,-149112978,1826952883,43392717,-278776936⟩,135)])
                 (.bound 74372
                   (.leaf [(.labels,26338845853751),(.noOmit,189078001387468),(.total,27165138012547),(.growth,11428285061984),(.lowL,6771345788162),(.lowRest,66212611414108),(.right,255111167)]
                     [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,-157054402,-318121768⟩,1)])
                   (.leaf [(.labels,1038853478307344),(.noOmit,7786773498106588),(.lowL,804119718922460),(.lowRest,2474211999002778),(.complement,1671921044057452)]
                     [ (⟨1,153587820,129364081,184375493,3421398,290206938,-178912219,688782195,-178046715,-339108489⟩,15),
                      (⟨0,108012369,248503260,219249025,-62672026,0,0,662244200,-167501347,-328564666⟩,3),
                      (⟨1,108012369,248503260,219249025,-62672026,290206938,-178912219,970349070,-270029060,-431077358⟩,17)])))
               (.bound 450122
                 (.bound 246996
                   (.leaf [(.deficit,583562782492184),(.noOmit,4763056438926142),(.capacity,122844574898546),(.growth,869410758018678),(.lowRest,2484797511172640),(.complement,1972432012574603)]
                     [ (⟨0,139426312,163054873,139426312,103147981,0,0,306783378,-122047929,-283119680⟩,9),
                      (⟨1,139426312,163054873,139426312,103147981,241818639,-101845229,545464542,-276503438,-437552560⟩,16)])
                   (.leaf [(.noOmit,1815767782838),(.highM,255692825148641),(.lowRest,40005675090655),(.complement,80011350181310),(.left,2163416885)]
                     [ (⟨0,64160162,411459020,64160162,351538596,0,0,306783378,-283119680,-444167003⟩,1)]))
                 (.leaf [(.noOmit,21989108725477),(.capacity,30516220339293),(.highM,1589291647305217),(.lowRest,98262721780726),(.complement,257557884240039),(.left,4077240083)]
                   [ (⟨0,18106541,774863205,18106541,714922984,0,0,306783378,-444167003,-766191645⟩,1)]))))
           (.bound 135534
             (.bound 40810
               (.leaf [(.labels,372195532448858),(.noOmit,7225182408817656),(.total,3605187866680308),(.lowL,841388508634351),(.lowRest,832971984215628)]
                 [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,165150926,-157054402⟩,14),
                  (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,165150926,-157054402⟩,8),
                  (⟨2,1856119666,-1792923386,0,0,245992435,-108835823,2147483648,1,-322156938⟩,9)])
               (.bound 74372
                 (.leaf [(.labels,159326633028268),(.noOmit,1112592167886424),(.total,201724314541537),(.lowL,83786913234534),(.lowRest,209651264851930),(.right,3301332463)]
                   [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,-157054402,-318121768⟩,3),
                    (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,-157054402,-318121768⟩,2)])
                 (.leaf [(.labels,68797904078223096),(.noOmit,427203301506204032),(.total,12030055898155738),(.growth,24648707399978540),(.lowL,5210365053191602),(.lowRest,109135439366223152)]
                   [ (⟨1,64717579,408846213,135928470,111866187,290206938,-178912219,807879685,-220851194,-381906697⟩,1024),
                    (⟨2,64717579,408846213,0,0,105029051,197701390,807879685,-220851194,-381906697⟩,517)])))
             (.bound 450122
               (.bound 246996
                 (.bound 182965
                   (.leaf [(.labels,7189432573743854),(.noOmit,62393785338700888),(.growth,10576808378027262),(.highM,5228593976278327),(.lowRest,19200426752668584),(.right,67902190474)]
                     [ (⟨1,80850981,340647744,127855851,132667537,262199705,-135319684,625839292,-313391554,-393915702⟩,256),
                      (⟨1,134139945,176298324,195328035,-18182805,153298688,70123084,721493912,-351559671,-432081023⟩,117)])
                   (.leaf [(.deficit,338771549848875456),(.noOmit,1775997699916888832),(.growth,621665939482153728),(.highM,483486238185746176),(.lowRest,632894386612136192)]
                     [ (⟨0,132421988,180688593,153314887,70085853,0,0,234025781,-129928758,-210467666⟩,3332),
                      (⟨0,117731902,220170077,148587339,81077475,0,0,276704590,-174890615,-255426229⟩,1803),
                      (⟨1,117731902,220170077,148587339,81077475,198610864,-24496343,588771099,-377531821,-458052590⟩,8192)]))
                 (.classes 5
                   (.leaf [(.noOmit,20133952044576920),(.capacity,3450002318134003),(.growth,8373293630523006),(.lowRest,17320826476759958),(.complement,29840087020722008)]
                     [ (⟨0,127955061,192314270,151966983,73193719,0,0,264441754,-243260955,-404314117⟩,128),
                      (⟨1,127955061,192314270,151966983,73193719,176570014,19368344,632363197,-477217821,-638236706⟩,25)])
                   (.leaf [(.noOmit,6868405261397887),(.capacity,495398011921388),(.growth,1096259996201032),(.lowRest,2083129150953150),(.complement,2512516197735916)]
                     [ (⟨0,77676995,353066591,97850970,220521957,0,0,246109099,-223979016,-385035003⟩,3),
                      (⟨1,77676995,353066591,97850970,220521957,216141012,-57078800,458308872,-390837041,-551868581⟩,14)])))
               (.leaf [(.noOmit,48306557038713),(.capacity,269808176113005),(.growth,407266363376642),(.lowRest,405372764997194),(.complement,1122471652518308),(.left,247350111)]
                 [ (⟨0,64160162,411459020,71597228,318214161,0,0,236021091,-373803847,-695849105⟩,1)]))))
         (.bound 135534
           (.bound 40810
             (.leaf [(.classes,55808886967840),(.width,79834109336626),(.noOmit,1574964507204),(.total,33356849152640),(.lowL,18512577172371),(.lowRest,1019581570456)]
               [ (⟨1,186081025,59901273,323236083,-227420679,323236083,-227420679,1160798142,165150926,-157054402⟩,1)])
             (.leaf [(.labels,2238481519468216),(.noOmit,12950795071097398),(.total,1041457126148736),(.lowL,668905846838776),(.lowRest,1899834963888691)]
               [ (⟨1,186081025,59901273,323236083,-227420679,290206938,-178912219,1160798142,-157054402,-479163019⟩,3),
                (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,-157054402,-479163019⟩,1),
                (⟨1,56368492,450269443,247062056,-110615587,142643300,95275951,1054481953,-131272352,-453388523⟩,16)]))
           (.bound 450122
             (.classes 9
               (.bound 246996
                 (.leaf [(.labels,1209182797815707),(.noOmit,9268624733365544),(.growth,810945590767330),(.highM,305757616173455),(.lowRest,1854373610667698),(.right,3604019982)]
                   [ (⟨1,45233324,515115633,88541657,252286827,241818639,-101845229,600933776,-302493745,-463539058⟩,7),
                    (⟨1,69366778,387795287,158957288,57291398,122342112,147471842,709949194,-347231041,-508269800⟩,12)])
                 (.classes 7
                   (.leaf [(.noOmit,7224056895116468),(.capacity,234225103028820),(.lowL,826541394802822),(.lowRest,998643178399910),(.complement,2880483052366354)]
                     [ (⟨0,64334277,410640729,86213525,260668256,0,0,229770990,-205543300,-366601987⟩,10),
                      (⟨1,132876857,179521902,189787417,-7361030,123425502,144522123,698386687,-503863993,-664878974⟩,7)])
                   (.leaf [(.labels,18291761952121412),(.noOmit,3684715198945411584),(.growth,964269719843447680),(.highM,714794416436910848),(.lowRest,777023788937002752)]
                     [ (⟨0,66398916,401083966,82654436,273860417,0,0,214881485,-187562285,-348623608⟩,357),
                      (⟨0,97799754,280602977,158403803,58531516,0,0,179596403,-139418965,-300487341⟩,4096),
                      (⟨1,97799754,280602977,158403803,58531516,109795288,183244764,624617156,-473910786,-634930155⟩,3741)])))
               (.leaf [(.labels,42883443496513816),(.noOmit,358712317693459776),(.growth,26611319240583996),(.highM,11413809166207100),(.lowRest,48390517839312752)]
                 [ (⟨0,66705809,399685883,126465616,136352327,0,0,145557479,78085717,-244091995⟩,3),
                  (⟨1,66705809,399685883,126465616,136352327,97127345,222898483,553052525,-280210982,-602283714⟩,128),
                  (⟨1,39224098,556481815,101611325,208401368,144914027,89800152,620459063,-311074544,-633138232⟩,127)]))
             (.bound 820297
               (.classes 9
                 (.classes 7
                   (.leaf [(.noOmit,21190805762819),(.capacity,92934282276850),(.growth,110901879811542),(.lowRest,106169142601141),(.complement,421814897526628),(.left,2464073173)]
                     [ (⟨0,62938179,417257980,85219340,264305956,0,0,228177319,-364734278,-525769991⟩,1)])
                   (.leaf [(.noOmit,360001748039),(.capacity,87023449276239),(.growth,99979070489783),(.lowRest,75126295976329),(.complement,351670508303710),(.left,4334467898)]
                     [ (⟨0,46462610,507282253,67085742,338043199,0,0,191997840,-318406267,-479448767⟩,1)]))
                 (.bound 607646
                   (.leaf [(.noOmit,1420532854286897920),(.capacity,26311486528323904),(.growth,245162238890438368),(.highM,153463238126323648),(.lowRest,211722681076954144),(.complement,49946167133415600)]
                     [ (⟨0,50812866,481004874,108146568,188186770,0,0,131661779,-217164254,-297695847⟩,2048),
                      (⟨1,50812866,481004874,108146568,188186770,89500160,248890201,549536858,-600572802,-681076307⟩,1881)])
                   (.leaf [(.noOmit,1190512823650),(.capacity,29947101998139),(.growth,35039396384016),(.lowRest,30006799542640),(.complement,145076358931968),(.left,1881730274)]
                     [ (⟨0,46348896,507998847,93080311,236468070,0,0,136289543,-306966470,-387491531⟩,1)])))
               (.leaf [(.noOmit,13059178054258),(.capacity,119418098068356),(.growth,167670278626785),(.lowRest,117984011770929),(.complement,459580723747399),(.left,3391731173)]
                 [ (⟨0,33728339,599835044,45848670,451244520,0,0,139466115,-393674101,-554705658⟩,1)])))))
       (.bound 16488363
         (.bound 4964721
           (.classes 6
             (.leaf [(.deficit,663910273337768),(.noOmit,25218908185815),(.growth,113208079488993),(.highM,4014138047218988),(.lowRest,75472052992663),(.left,3630065789)]
               [ (⟨0,4226403,1172754439,4226403,1112792542,0,0,195225786,-644940670,-966906982⟩,1)])
             (.leaf [(.noOmit,252107607605902),(.capacity,1128453995146484),(.growth,1345858175340100),(.lowRest,816414658020216),(.complement,3797024150046704),(.left,10165686797)]
               [ (⟨0,18106541,774863205,15366435,760384346,0,0,209488770,-663857692,-985818462⟩,1)]))
           (.leaf [(.noOmit,49647714990661),(.growth,239660813212976),(.highM,6262900679591624),(.lowRest,140234287580603),(.complement,102208232496044),(.small,263035228676229)]
             [ (⟨0,4226403,1172754439,4226403,1112792542,0,0,93368854,-769065579,-1090995515⟩,1)]))
         (.leaf [(.noOmit,10197449),(.capacity,22852600),(.highM,9317108),(.complement,101607849),(.left,515),(.small,111805298)]
           [])))
     (.bound 1494900
       (.bound 135534
         (.bound 40810
           (.leaf [(.labels,889721749423),(.classes,4622942956774),(.width,114756807559438),(.noOmit,1574964507204),(.total,35844282419576),(.lowL,11653139363726),(.highRest,623078507498)]
             [ (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,165150926,-157054402⟩,1)])
           (.leaf [(.labels,2040703584855006),(.noOmit,13427232393431018),(.total,2107309609330296),(.lowL,339842421612514),(.lowRest,920048403518166),(.right,32073146308)]
             [ (⟨1,186081025,59901273,323236083,-227420679,290206938,-178912219,1160798142,-157054402,-479163019⟩,5),
              (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,-157054402,-479163019⟩,14)]))
         (.classes 26
           (.classes 18
             (.bound 450122
               (.leaf [(.labels,28715315665090652),(.noOmit,215041345826970400),(.total,2060523564098180),(.growth,8031405206123315),(.highM,2743893243837354),(.lowRest,21823728547367712)]
                 [ (⟨1,16466606,801195566,39415153,495150696,216141012,-57078800,636354746,-317863094,-639924794⟩,3),
                  (⟨1,37462844,569722315,131268872,123752163,93071623,236497727,637115267,-318183622,-640245229⟩,128)])
               (.bound 820297
                 (.classes 15
                   (.leaf [(.labels,189850923658012),(.noOmit,9243589510828668),(.capacity,131313549492443),(.growth,1309002900990469),(.highM,875631110164320),(.lowRest,978527451506661)]
                     [ (⟨0,38848671,559257097,98997931,216784791,0,0,112010939,-173782109,-334845799⟩,4),
                      (⟨1,38848671,559257097,98997931,216784791,76739906,296899255,534798177,-593278967,-754281197⟩,5)])
                   (.leaf [(.labels,490988634735470),(.noOmit,16117109352152032),(.capacity,146040619386304),(.growth,1760237129426708),(.highM,1234223203190708),(.lowRest,1329848597858371)]
                     [ (⟨0,39117899,557264366,100939967,210537866,0,0,110287713,-169620933,-330685232⟩,4),
                      (⟨1,39117899,557264366,100939967,210537866,77108987,295417625,508429989,-579713597,-740717814⟩,9)]))
                 (.classes 15
                   (.leaf [(.noOmit,5560197160505),(.capacity,150424144746514),(.growth,141098158512213),(.lowRest,67573645441810),(.complement,564601172155093),(.left,7009609317)]
                     [ (⟨0,24321108,692453254,41307718,481585593,0,0,154810711,-421683403,-582710856⟩,1)])
                   (.leaf [(.noOmit,1031058455869981312),(.capacity,26901645350231064),(.growth,52957040015043888),(.lowRest,98803433377791344),(.complement,163446664820078496)]
                     [ (⟨0,33728339,599835044,105521665,196182747,0,0,94155793,-288246330,-449293332⟩,512),
                      (⟨1,33728339,599835044,105521665,196182747,59691465,373244526,573156728,-772862744,-933838746⟩,269)]))))
             (.classes 22
               (.bound 450122
                 (.leaf [(.labels,5630537514424949),(.noOmit,35100535597386212),(.total,108217084743352),(.growth,605805732888734),(.highM,12338169880304),(.lowRest,2267572349048134)]
                   [ (⟨1,15281322,821862111,84140632,268293961,96250115,225799270,899028314,-410592478,-732627008⟩,11),
                    (⟨2,15281322,821862111,0,0,25333089,621054090,899028314,-410592478,-732627008⟩,4)])
                 (.bound 820297
                   (.leaf [(.labels,183982514060553),(.noOmit,1830081386200184),(.capacity,2478886536128),(.growth,88975616911695),(.highM,48908300219942),(.lowRest,122350156896791),(.right,1309256838)]
                     [ (⟨1,32323024,611982843,99778692,214261268,73834195,308784325,511914159,-581545890,-742549838⟩,1)])
                   (.leaf [(.noOmit,3417896963535246336),(.capacity,56279819407327440),(.growth,121522715082899328),(.lowRest,239739608251052064),(.complement,309530221513802240)]
                     [ (⟨0,25850673,675293683,89423841,249159526,0,0,81462560,-249384432,-410437128⟩,1024),
                      (⟨1,25850673,675293683,89423841,249159526,55929843,392671711,517950421,-745694462,-906674444⟩,927)])))
               (.bound 450122
                 (.leaf [(.labels,583921890464743),(.noOmit,3102325082176240),(.total,54728408501572),(.lowL,46387731297180),(.lowRest,128726756149730),(.right,1875634079)]
                   [ (⟨1,15196182,823406002,165807792,42197347,44630439,459102803,1172070092,-481755958,-803769638⟩,1)])
                 (.bound 820297
                   (.leaf [(.labels,189695914785164),(.noOmit,2028121703570963),(.capacity,8850804554939),(.growth,91798036657519),(.highM,56475126379137),(.lowRest,109465258496726),(.right,670318727)]
                     [ (⟨1,20519358,740038625,93687801,234400154,69840880,325799886,582464856,-616185224,-777184097⟩,1)])
                   (.leaf [(.labels,96938994481386),(.noOmit,38195747411173264),(.capacity,484040585950129),(.growth,3350335713948970),(.highM,2338517206816452),(.lowRest,2029219999221205)]
                     [ (⟨0,19831648,749544011,73572720,309873621,0,0,75302891,-228283278,-389339066⟩,6),
                      (⟨1,19831648,749544011,73572720,309873621,56478041,389768835,466787910,-717794541,-878778610⟩,11)])))))
           (.bound 450122
             (.leaf [(.labels,589221685703365),(.noOmit,3157468543704738),(.total,61259930011685),(.lowL,35494191609384),(.lowRest,121395063902183),(.right,1446968385)]
               [ (⟨1,15327751,821023714,232689292,-86289929,37177685,511991216,1145436471,-475588459,-797603945⟩,1)])
             (.classes 38
               (.classes 32
                 (.leaf [(.labels,594930499609686912),(.noOmit,10224949017883785216),(.capacity,62683383727185640),(.growth,500823514648507072),(.highM,320343897519389376),(.lowRest,451601391720655936)]
                   [ (⟨0,19363301,756200979,67809003,334787010,0,0,74986247,-66072909,-388208332⟩,5),
                    (⟨1,19363301,756200979,67809003,334787010,59884888,372275501,424097153,-531053403,-853052588⟩,2048)])
                 (.leaf [(.labels,497796236604403840),(.noOmit,6525114463159258112),(.capacity,28816792614329136),(.growth,229856624859911904),(.highM,149663692373703616),(.lowRest,233277653217995328)]
                   [ (⟨1,14925102,828378274,69385758,327792792,58761748,377941817,462821335,-554497320,-876489636⟩,1024),
                    (⟨2,14925102,828378274,0,0,12296973,821792144,462821335,-554497320,-876489636⟩,139)]))
               (.leaf [(.labels,835433470244419200),(.noOmit,5762671497333624832),(.growth,50353559905399360),(.highM,11000603951855820),(.lowRest,175789778650628480),(.right,1771512306692)]
                 [ (⟨1,8645236,978238875,64601680,349467516,56743432,388372599,520702255,-586112621,-908095674⟩,512),
                  (⟨2,8645236,978238875,0,0,11167762,848237019,520702255,-586112621,-908095674⟩,331)])))))
       (.bound 16488363
         (.bound 4964721
           (.classes 26
             (.leaf [(.noOmit,3967048077319),(.capacity,340584465602905),(.growth,420224622001615),(.lowRest,200048369667416),(.complement,1323039025682292),(.left,13286057079)]
               [ (⟨0,18106541,774863205,40991457,483811800,0,0,72968238,-380887847,-702931526⟩,1)])
             (.classes 38
               (.classes 32
                 (.bound 2724291
                   (.leaf [(.noOmit,79298234565988155392),(.capacity,1294194773545832448),(.growth,2248117741494777856),(.lowRest,3872326343206789632),(.complement,6469496299422182400)]
                     [ (⟨0,17550777,783518709,82226570,275478800,0,0,58538373,-321759205,-482801504⟩,16384),
                      (⟨1,17550777,783518709,82226570,275478800,40569196,486809085,501062698,-897783571,-1058741478⟩,10881)])
                   (.leaf [(.noOmit,111071408629517),(.capacity,447097188698581),(.growth,302044051302289),(.lowRest,88868744476426),(.complement,1729430662776632),(.left,13920563764)]
                     [ (⟨0,9820626,943398330,19111657,699902821,0,0,127001513,-690598257,-851586517⟩,1)]))
                 (.bound 2724291
                   (.leaf [(.noOmit,61661368371794224),(.capacity,752481911869692),(.growth,1263782525103790),(.lowRest,2245013294108694),(.complement,3337599818732140)]
                     [ (⟨0,13300644,860154156,66392518,341193309,0,0,54483105,-302493201,-463538324⟩,7),
                      (⟨1,13300644,860154156,66392518,341193309,41511332,480160645,448288511,-867932246,-1028894526⟩,9)])
                   (.leaf [(.noOmit,49144669027297),(.capacity,435476366751534),(.growth,266613172001081),(.lowRest,65886045972363),(.complement,1633660037017414),(.left,16902717134)]
                     [ (⟨0,8125157,995169987,16724590,736947736,0,0,122774156,-681516726,-842506317⟩,1)])))
               (.classes 46
                 (.bound 2724291
                   (.leaf [(.noOmit,1816863199734136064),(.capacity,15021197174159676),(.growth,65283594598695640),(.highM,37645165557128264),(.lowRest,53886179273510360),(.complement,28068024459409080)]
                     [ (⟨0,10927978,914136492,63138992,356377511,0,0,45906441,-256525864,-417577721⟩,155),
                      (⟨1,10927978,914136492,63138992,356377511,35489058,525338663,436728445,-860924768,-1021888075⟩,256)])
                   (.leaf [(.noOmit,19037239832807),(.capacity,164470523720662),(.growth,139773021033240),(.lowRest,38291007395192),(.complement,669160864337295),(.left,8224205455)]
                     [ (⟨0,9820626,943398330,49497802,428800186,0,0,51211496,-446921907,-607945868⟩,1)]))
                 (.bound 2724291
                   (.leaf [(.labels,1521502789648716),(.noOmit,98185410146690672),(.capacity,542771848610270),(.growth,3658897944931452),(.highM,2535610927325774),(.lowRest,2407228495309346)]
                     [ (⟨0,9836421,942958615,66213331,342012277,0,0,39798219,-218206046,-379263517⟩,7),
                      (⟨1,9836421,942958615,66213331,342012277,29706575,576055871,447481760,-867449109,-1028411460⟩,13)])
                   (.leaf [(.noOmit,52927388437135613952),(.capacity,580238159704659712),(.growth,841717259449347200),(.lowRest,1335953246400475904),(.complement,2460487697073465856)]
                     [ (⟨0,9021761,966595584,60751939,367965725,0,0,39434902,-376802569,-537836803⟩,4096),
                      (⟨1,9021761,966595584,60751939,367965725,30574250,567881590,432073241,-1019014061,-1179954205⟩,3937)])))))
           (.leaf [(.noOmit,171100389232569),(.capacity,1093085907276929),(.growth,1252205972521980),(.lowRest,426564443010713),(.complement,3661632260677493),(.left,27885996093)]
             [ (⟨0,5357019,1108486583,6658762,989428651,0,0,56653043,-635037605,-957006811⟩,1)]))
         (.leaf [(.noOmit,771493),(.capacity,2667620),(.lowRest,939498),(.complement,11441975),(.left,39)]
           []))))
   (.classes 239
     (.bound 1494900
       (.bound 135534
         (.bound 40810
           (.leaf [(.labels,148628373450),(.classes,6694773636958),(.width,116027253346821),(.noOmit,1574964507204),(.total,38385173994342),(.lowL,2760018852047),(.highRest,154017612917)]
             [ (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,165150926,-157054402⟩,1)])
           (.leaf [(.labels,114981566059959),(.classes,3657196783013),(.noOmit,769417213090859),(.total,120994213000091),(.lowL,4213853197501),(.lowRest,11578982144478),(.right,1278438207)]
             [ (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,-157054402,-479163019⟩,1)]))
         (.leaf [(.one,9017760919889666),(.labels,1912282663486721),(.noOmit,14274153097277966),(.total,46959069519170),(.lowL,215934824948803),(.lowRest,109025975653226),(.right,108709274)]
           [ (⟨1,4460158,1158171105,246606270,-109857773,12069944,826912552,921889457,-417330567,-1061301273⟩,1)]))
       (.bound 16488363
         (.classes 115
           (.classes 80
             (.classes 66
               (.bound 4964721
                 (.bound 2724291
                   (.leaf [(.labels,3101079114826472448),(.noOmit,23295110994070315008),(.growth,217161101649933888),(.highM,59069005774987656),(.lowRest,507264801779068160),(.right,10190514180737)]
                     [ (⟨1,7448742,1018863828,47315653,442031928,48945392,432098701,416213168,-848019290,-1008984488⟩,735),
                      (⟨1,11210978,907125090,101734739,208009885,19428081,695331870,541681376,-918689951,-1079644794⟩,2048)])
                   (.bound 3677682
                     (.leaf [(.noOmit,1537108716510767872),(.capacity,10045033488847686),(.growth,16795864626185824),(.lowRest,31265417842854680),(.complement,42852273239360120)]
                       [ (⟨0,7544339,1015389421,60009392,371653230,0,0,33137174,-330111014,-410634503⟩,193),
                        (⟨1,7544339,1015389421,60009392,371653230,25575249,618375823,431204810,-1018474486,-1098947546⟩,256)])
                     (.leaf [(.noOmit,1794757330609),(.capacity,69071890802617),(.growth,56994134072637),(.lowRest,12526776818029),(.complement,273989242374162),(.left,4160169427)]
                       [ (⟨0,6850486,1041660449,47748018,439366572,0,0,36870323,-439279245,-519794733⟩,1)])))
                 (.leaf [(.noOmit,130297080252984),(.capacity,2043451288990697),(.growth,939710700762614),(.lowRest,168040904415340),(.complement,7670825319559375),(.left,78734826040)]
                   [ (⟨0,4431958,1159889730,9682378,887327240,0,0,111489191,-816643595,-1138559591⟩,1)]))
               (.bound 4964721
                 (.bound 2724291
                   (.leaf [(.labels,739563100977495552),(.noOmit,5565943269522058240),(.growth,42907273956540872),(.highM,13085795006001328),(.lowRest,100569106903375984),(.right,2055407672014)]
                     [ (⟨1,5272689,1112792542,43612168,465824031,47161068,442990291,475551244,-883767413,-1044727373⟩,109),
                      (⟨1,7886617,1003295992,93915978,233626329,17711875,721042215,555041719,-925224982,-1086178868⟩,512)])
                   (.bound 3677682
                     (.leaf [(.noOmit,101527635960906752),(.capacity,434809602493628),(.growth,2809460868704898),(.highM,2076040538245166),(.lowRest,1682563311656429),(.right,5162533172)]
                       [ (⟨0,7655826,1011391940,61127337,366116759,0,0,32552939,-325337487,-405861326⟩,7),
                        (⟨1,7655826,1011391940,61127337,366116759,25038477,624345593,419490809,-1011088178,-1091561780⟩,17)])
                     (.classes 73
                       (.leaf [(.noOmit,62563609683707264),(.capacity,521233830931805),(.growth,615452427074285),(.lowRest,1022788621190937),(.complement,1966885795037131)]
                         [ (⟨0,5661993,1093455789,39966324,491138871,0,0,38309696,-449555108,-530069843⟩,2),
                          (⟨1,5661993,1093455789,39966324,491138871,34431850,534000893,365928301,-1054928162,-1135398549⟩,9)])
                       (.leaf [(.noOmit,6906525609484037120),(.capacity,51385503279179272),(.growth,55795555862405792),(.lowRest,100683035720306704),(.complement,193276218600524352)]
                         [ (⟨0,5361034,1108283249,36563567,516778627,0,0,39588048,-458362657,-538876747⟩,21),
                          (⟨1,5361034,1108283249,36563567,516778627,36341854,518525468,354845716,-1046680502,-1127151493⟩,1024)]))))
                 (.leaf [(.noOmit,63128033333232),(.capacity,573517256110558),(.growth,456640815529162),(.lowRest,83355049032535),(.complement,2270950457105490),(.left,25104337748)]
                   [ (⟨0,5357019,1108486583,40410676,487941750,0,0,33137346,-491153482,-813164846⟩,1)])))
             (.classes 96
               (.bound 4964721
                 (.bound 2724291
                   (.leaf [(.labels,163704476904190048),(.noOmit,1072882221474999168),(.growth,4062855649872598),(.highM,525637355916503),(.lowRest,15481342338197724),(.right,358667837932)]
                     [ (⟨1,3927866,1192589552,40181539,489586304,45492771,453520253,545257440,-920454803,-1081409388⟩,45),
                      (⟨2,3927866,1192589552,0,0,5882482,1023122927,545257440,-920454803,-1081409388⟩,64)])
                   (.classes 88
                     (.leaf [(.noOmit,113980361285026240),(.capacity,509400849403997),(.growth,734047629779693),(.lowRest,1550314256252433),(.complement,2316639726482841),(.right,2158597268)]
                       [ (⟨0,6546861,1053993856,58115952,381243918,0,0,31384620,-315529113,-476572324⟩,3),
                        (⟨1,6546861,1053993856,58115952,381243918,23965450,636654789,422756976,-1013168213,-1174109213⟩,8)])
                     (.leaf [(.labels,124540200628938240),(.noOmit,4482539330268779520),(.capacity,12149622666248084),(.growth,87559402660662336),(.highM,60317827959919096),(.lowRest,58587816627988120)]
                       [ (⟨0,5670014,1093071380,77489839,293895150,0,0,21369645,-212381651,-373439975⟩,243),
                        (⟨1,5670014,1093071380,77489839,293895150,14005264,785986969,516312480,-1066781641,-1227714787⟩,256)])))
                 (.classes 88
                   (.leaf [(.noOmit,7277804429348),(.capacity,526063095269058),(.growth,400545005187903),(.lowRest,67493224028990),(.complement,2048036221042830),(.left,26091550928)]
                     [ (⟨0,4874776,1134076965,43549486,466242477,0,0,30491686,-468827559,-790845464⟩,1)])
                   (.leaf [(.noOmit,17624051177638744064),(.capacity,143331360872260112),(.growth,155563277643438560),(.lowRest,218939038956332928),(.complement,544201218658537344)]
                     [ (⟨0,4363456,1164109886,40878919,484607810,0,0,29122797,-456502759,-778524275⟩,155),
                      (⟨1,4363456,1164109886,40878919,484607810,25340542,620971282,374582768,-1141666831,-1463487595⟩,256)])))
               (.bound 4964721
                 (.leaf [(.labels,868279744357279872),(.noOmit,6675553382752642048),(.growth,36069823340209424),(.highM,8719134125397068),(.lowRest,82888721337629488),(.right,1168265074171)]
                   [ (⟨0,5778273,1087934979,75990959,299924838,0,0,20563270,-40974794,-363118068⟩,35),
                    (⟨1,5778273,1087934979,75990959,299924838,14180160,782564924,469766976,-880484970,-1202382269⟩,256)])
                 (.classes 105
                   (.bound 9047658
                     (.leaf [(.noOmit,137653800287926592),(.capacity,755409361682068),(.growth,983693278588683),(.lowRest,1576969244118776),(.complement,3029493769752900)]
                       [ (⟨0,4363456,1164109886,51344537,418011176,0,0,23558744,-399610098,-560640976⟩,4),
                        (⟨1,4363456,1164109886,51344537,418011176,18584727,707679283,415878633,-1169710487,-1330628537⟩,5)])
                     (.leaf [(.noOmit,122667002258788),(.capacity,1351101131646428),(.growth,432623567661452),(.lowRest,62309960750608),(.complement,5214533886094709),(.left,51312390173)]
                       [ (⟨0,2689842,1294958729,6142826,1011356515,0,0,115450011,-986976080,-1147920925⟩,1)]))
                   (.bound 9047658
                     (.leaf [(.noOmit,3625281438907699200),(.capacity,16683239747607080),(.growth,22546448425503800),(.lowRest,37774492690103976),(.complement,66988995690197112)]
                       [ (⟨0,4016655,1186538151,52013555,414189481,0,0,21381150,-373584407,-534619098⟩,99),
                        (⟨1,4016655,1186538151,52013555,414189481,16720741,737011503,418973798,-1171698793,-1332616552⟩,128)])
                     (.leaf [(.noOmit,14637080113104),(.capacity,1338685817424322),(.growth,404368058967759),(.lowRest,54185693723380),(.complement,5074230917287693),(.left,55533543217)]
                       [ (⟨0,2446422,1320573791,5609851,1036010237,0,0,114545139,-984865747,-1145810901⟩,1)]))))))
           (.classes 166
             (.bound 4964721
               (.leaf [(.labels,3636469541589268992),(.noOmit,28043240007583600640),(.growth,106517139156856608),(.highM,36675356748881344),(.lowRest,289035197372873984),(.right,4561921639185)]
                 [ (⟨1,2340872,1332479898,28497413,587832294,40572717,486783969,441327230,-863734430,-1185636637⟩,21),
                  (⟨1,3944012,1191479110,81129691,279660837,13452625,797080513,498581135,-896451902,-1218344522⟩,1024)])
               (.bound 9047658
                 (.classes 138
                   (.classes 126
                     (.leaf [(.noOmit,3676448244987050496),(.capacity,14412055231473456),(.growth,19894805492800544),(.lowRest,34691751893918976),(.complement,57430676333257848)]
                       [ (⟨0,3641120,1213104364,50880654,420687687,0,0,19750889,-352301500,-513339309⟩,89),
                        (⟨1,3641120,1213104364,50880654,420687687,15544312,757202910,415145036,-1169237061,-1330155181⟩,128)])
                     (.leaf [(.noOmit,522524576567786816),(.capacity,1757909342526543),(.growth,2465843479697890),(.lowRest,4464575474481947),(.complement,6949047969567223)]
                       [ (⟨0,3289338,1240585649,49354693,429651472,0,0,18339130,-332400129,-493440854⟩,11),
                        (⟨1,3289338,1240585649,49354693,429651472,14572288,775039488,409833048,-1165783802,-1326702428⟩,18)]))
                   (.classes 151
                     (.leaf [(.labels,311148784027592576),(.noOmit,270448297490016141312),(.capacity,624385354278321664),(.growth,3890872269392515072),(.highM,2820362201065454080),(.lowRest,2168767600671277056)]
                       [ (⟨0,3491568,1224450169,67232463,337380156,0,0,14782148,-274536912,-435586115⟩,8085),
                        (⟨1,3491568,1224450169,67232463,337380156,10266480,871296601,476327026,-1206100820,-1367013539⟩,8192)])
                     (.leaf [(.labels,54017153731244672),(.noOmit,16595573476347193344),(.capacity,34440766497789340),(.growth,214056598606797472),(.highM,157354253701660064),(.lowRest,120446370569659392)]
                       [ (⟨0,3333842,1236951768,64153710,351568949,0,0,14626602,-271698023,-432747642⟩,407),
                        (⟨1,3333842,1236951768,64153710,351568949,10424127,867123349,455894891,-1194344821,-1355259263⟩,512)])))
                 (.classes 138
                   (.leaf [(.noOmit,27919317919641),(.capacity,252556566610682),(.growth,187452277036317),(.lowRest,23003135203340),(.complement,981455855197980),(.left,12068758481)]
                     [ (⟨0,2928991,1271948048,32961398,546473262,0,0,21873816,-540731232,-701741457⟩,1)])
                   (.classes 151
                     (.leaf [(.cutoff,386932144591627),(.noOmit,43343457995895320),(.capacity,202008652617234),(.growth,183232225466335),(.lowRest,327535337886467),(.complement,745426937861562),(.left,14213595454)]
                       [ (⟨0,2543817,1310032967,28117739,591627882,0,0,23875526,-564224600,-725231382⟩,1)])
                     (.leaf [(.cutoff,326284734926289),(.noOmit,36552683040450120),(.capacity,131513069303953),(.growth,665788452213398),(.highM,531548044327771),(.lowRest,258213030335116),(.left,11627804433)]
                       [ (⟨0,2933043,1271574530,45468566,453675617,0,0,17493153,-480768940,-641787950⟩,1)])))))
             (.bound 4964721
               (.leaf [(.labels,3473195783091436544),(.noOmit,23767245979788177408),(.growth,46035429210883328),(.highM,8298483435355735),(.lowRest,166056444832609280),(.right,2868710442014)]
                 [ (⟨1,1336064,1483713699,41742845,478548300,13857486,788911046,726807178,-997536712,-1319399715⟩,512),
                  (⟨2,1336064,1483713699,0,0,2633064,1240751999,726807178,-997536712,-1319399715⟩,185)])
               (.bound 9047658
                 (.classes 199
                   (.classes 182
                     (.leaf [(.labels,306325453616887040),(.noOmit,33642817728482148352),(.capacity,58628841444103960),(.growth,382228941242880896),(.highM,283897620014443136),(.lowRest,223042301038720768)]
                       [ (⟨0,3309568,1238927790,67143164,337783553,0,0,13977008,-259506421,-420557826⟩,749),
                        (⟨1,3309568,1238927790,67143164,337783553,9824574,883338937,457626337,-1195361277,-1356275569⟩,1024)])
                     (.leaf [(.labels,194293499257283648),(.cutoff,5026953187525811),(.noOmit,1016650316750022400),(.growth,1755736839163760),(.lowL,260900302038145),(.lowRest,6588191294710419)]
                       [ (⟨0,2774987,1286540797,75623428,301419034,0,0,15135091,-280869239,-441917515⟩,9),
                        (⟨1,2774987,1286540797,75623428,301419034,9429400,894567169,529020683,-1234234586,-1395143183⟩,13)]))
                   (.leaf [(.labels,207675193345317440),(.cutoff,5316263213277741),(.noOmit,988401811284051328),(.growth,617118076471128),(.lowL,873003969282391),(.lowRest,5130494073696288)]
                     [ (⟨1,1519406,1449057168,23357870,643860365,28924365,583620920,463357702,-1198698678,-1359612481⟩,7),
                      (⟨2,1519406,1449057168,0,0,2296203,1277709487,463357702,-1198698678,-1359612481⟩,5)]))
                 (.classes 199
                   (.classes 182
                     (.leaf [(.cutoff,4032186705305875),(.noOmit,2157605199010906112),(.capacity,5125235802572948),(.growth,27856327483068480),(.highM,21520882689715828),(.lowRest,13760395287311486)]
                       [ (⟨0,2933043,1271574530,47607404,440230970,0,0,16798896,-469902976,-630923578⟩,21),
                        (⟨1,2933043,1271574530,47607404,440230970,13405871,798039337,395828144,-1317380219,-1478276657⟩,32)])
                     (.leaf [(.labels,61997907618360440),(.cutoff,2002130042098302),(.noOmit,267061071150950336),(.growth,116841048846211),(.lowL,383805661421560),(.lowRest,1419884377731002),(.left,10570391819)]
                       [ (⟨1,1865378,1393744547,20147225,685204780,31052651,563467876,394974990,-1316801712,-1477698235⟩,1)]))
                   (.leaf [(.one,31706465773),(.labels,5055452668),(.cutoff,280261601),(.noOmit,31397035093),(.growth,7735767),(.lowL,174565351),(.lowRest,7735767),(.left,3671)]
                     []))))))
         (.leaf [(.noOmit,147685403479225),(.capacity,3691619367788370),(.growth,3842775936033086),(.lowRest,451353481828281),(.complement,12663862512104522),(.left,141290684752)]
           [ (⟨0,1604923,1434296503,8688860,916913354,0,0,13068890,-563561797,-1207447746⟩,1)])))
     (.bound 1494900
       (.bound 135534
         (.bound 40810
           (.leaf [(.classes,7300321713765),(.width,116329090600029),(.noOmit,1574964507204),(.total,38988848500759),(.lowL,491266896280),(.lowM,155891183306)]
             [ (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,165150926,-157054402⟩,1)])
           (.leaf [(.labels,114818759324667),(.classes,13553618443982),(.noOmit,770436415107729),(.total,122013415016961),(.lowL,986800726423),(.lowRest,2701762500378),(.right,1271543414)]
             [ (⟨2,186081025,59901273,0,0,115644515,166181705,1160798142,-157054402,-479163019⟩,1)]))
         (.leaf [(.labels,4196857307679788),(.classes,4279587902518),(.noOmit,22174988148824484),(.total,132664806766560),(.lowL,18039675476860),(.lowRest,91843013925241),(.right,178080705)]
           [ (⟨2,4480300,1156950212,0,0,5051699,1064449209,1642556060,-572304698,-1216184604⟩,1)]))
       (.leaf [(.labels,21835346532282853752832),(.cutoff,521041638685792796672),(.noOmit,97186860826686797119488),(.total,33180041148060307456),(.lowL,137224457617677107200),(.lowRest,365253657177489014784)]
         [ (⟨1,1099570,1536197374,23357870,643860365,29170658,581218247,649793564,-967497065,-2254418514⟩,6359),
          (⟨1,1295303,1492062156,79623645,285482553,9128678,903426008,808613074,-1026141506,-2312994254⟩,16384)])))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
lemma chart4_checked : chart4.ok 4 (gap 4) 12288 181862400 3 1024 = true := by
  decide +kernel

/-! ## The one-layer comparisons

Only the class bound is needed. We use the right endpoint of a class
size interval in the ratio of falling factorials. -/

inductive Solo
  | deficit | size | slots | noOmit | tight | fits | growth
  | low | high | upper | regime | left | right

def soloRow (d A B a b _l _r : ℕ) : Solo → Lin
  | .deficit => qq - times 2 ii
  | .size => sizeS - times 4 ee
  | .slots => mm - times 4 ee
  | .noOmit => zeroL - uu
  | .tight => times 4 pp - times (↑(A-1:ℕ)) hh - ii
  | .fits => dd - times 4 pp
  | .growth => times d (hh + times 112 qq - times 111 ii - pp) + times 111 qq + times 334 ii
  | .low => dd - times B hh
  | .high => times B hh - dd
  | .upper => times B smallH - mm
  | .regime => if d = 3 then times 10 (qq-ii) - hh else hh - times 10 (qq-ii)
  | .left => times 4096 (shift 1 dd) - times a ee
  | .right => times b ee - times 4096 (shift 1 dd)

structure OneBox (x : Point) (d A B : ℕ) : Prop where
  noExtra : x.U = 0
  upper : x.L = B
  cap : (A-1)*x.H < 4*x.P
  full : 4*x.P ≤ x.active
  grow : d*(111+x.P) ≤ d*(x.H+112*x.q)+111*x.q+334
  side : if d = 3 then x.H ≤ 10*(x.q-1) else 10*(x.q-1) ≤ x.H

variable {d A B : ℕ}

lemma soloRow_ok (z : Zone x 1) (u : OneBox x d A B) (y : Box x 1 a b l r) (g : Solo) :
    0 ≤ eval x (soloRow d A B a b l r g) := by
  have hq : 1 ≤ x.q := le_trans (by decide) z.hq
  cases g <;> simp only [soloRow] <;> (try split_ifs with h₁) <;>
    simp only [eval_shift z,plus,minus,scalar,e0,eE,eH,eQ,eI,eU,eD,eM,eP,eh,eS,
      Int.cast_natCast,Int.cast_ofNat,mul_one,sub_nonneg]
  · exact_mod_cast z.hq
  · exact_mod_cast (show 4*x.count ≤ x.size by simpa using z.hs)
  · exact_mod_cast (show 4*x.count ≤ x.M by simpa using z.hm)
  · simp [u.noExtra]
  · rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast u.cap
  · exact_mod_cast u.full
  · have hh : (d:ℝ)*(111+x.P) ≤ d*((x.H:ℝ)+112*x.q)+111*x.q+334 := by exact_mod_cast u.grow
    linarith only [hh]
  · simp [Point.active,u.upper]
  · simp [Point.active,u.upper]
  · simp [Point.M,u.upper]
  · have hh := u.side
    rw [if_pos h₁] at hh
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
    exact_mod_cast hh
  · have hh := u.side
    rw [if_neg h₁] at hh
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq]
    exact_mod_cast hh
  · have h := y.left
    unfold scaled at h
    linarith only [h]
  · have h := y.right
    unfold scaled at h
    linarith only [h]

def soloChart0 : Sheet Solo :=
  .bound 49352916
   (.bound 20721140
     (.bound 13426538
       (.leaf [(.size,20709656453034924),(.noOmit,20715398133392424),(.growth,34079639868908),(.low,100968053406305),(.upper,364149962249689),(.regime,4158498350036044),(.right,1547635950)]
         [ (⟨0,3402606,1220460409,46304086,448355968,0,0,12637897,-383015378,-499448471⟩,1)])
       (.leaf [(.size,14534928960244162),(.noOmit,14535249361127656),(.growth,68408142952242),(.low,68351885541594),(.upper,422662144110787),(.regime,4834088858964127)]
         [ (⟨0,4681636,1134067643,51642084,416305925,0,0,9649641,-427060657,-543489094⟩,1)]))
     (.leaf [(.noOmit,78079651356744),(.growth,231058755651800),(.high,170678846289708),(.upper,2094343461374087),(.regime,36558046335109272),(.left,9355280360)]
       [ (⟨0,3580501,1206676273,31468276,559685101,0,0,11736749,-596022633,-828831361⟩,1)]))
   (.leaf [(.slots,836713),(.noOmit,10369),(.growth,3456),(.high,83718),(.upper,847082),(.regime,14922528),(.left,3)]
     [])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart0_checked : soloChart0.ok 1 (soloRow 3 5 178) 8699904 279969792 5 178 = true := by
  decide +kernel

def soloChart1 : Sheet Solo :=
  .bound 7644993
   (.bound 3185232
     (.bound 2056000
       (.leaf [(.deficit,6269266319135352),(.size,6236292213211431),(.noOmit,6253481651907487),(.fits,18353279710270),(.low,231286310869523),(.upper,381536014275448),(.right,8038169820)]
         [ (⟨0,12855899,858548358,50884043,420668054,0,0,83310142,-384506668,-501970467⟩,1)])
       (.bound 2559070
         (.leaf [(.size,175069957158358816),(.noOmit,175092460976086400),(.growth,460216178753984),(.low,7376874062602390),(.upper,21352554855350936),(.right,108065912494)]
           [ (⟨0,22074443,708662586,72299066,315228285,0,0,46527497,-345659888,-404395420⟩,9),
            (⟨0,10313784,919019190,64472844,350070561,0,0,51962872,-375308522,-434042469⟩,128)])
         (.leaf [(.size,1578147487246138624),(.noOmit,1578305345103478528),(.growth,11061834984495690),(.low,81550783468237088),(.upper,435706075017797312)]
           [ (⟨0,14269506,829809990,68673082,330936633,0,0,47747019,-411338118,-470070047⟩,311),
            (⟨0,12191311,873142989,66846351,339127772,0,0,49362904,-420268963,-479000414⟩,2048)])))
     (.leaf [(.noOmit,314846167484784),(.growth,1107422707863289),(.low,1399683427680233),(.upper,35630352853694988),(.left,80854351397)]
       [ (⟨0,25150393,672061294,25150393,623090899,0,0,41297762,-431133791,-666038695⟩,11),
        (⟨0,8284067,978918204,48090670,437269884,0,0,54823745,-507153157,-742041814⟩,16)]))
   (.leaf [(.noOmit,176546751253146),(.growth,109859072966293),(.low,78470766404495),(.upper,9194788348720974),(.left,895132498)]
     [ (⟨0,4222370,1162043243,4222370,1113051038,0,0,41297762,-666038695,-1135697939⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart1_checked : soloChart1.ok 1 (soloRow 10 5 28) 1327104 44040192 5 28 = true := by
  decide +kernel

def soloChart2 : Sheet Solo :=
  .bound 8479254
   (.bound 3535982
     (.bound 2283422
       (.leaf [(.deficit,6836282827064999),(.size,6804083135183926),(.noOmit,6819828683805802),(.fits,17976805451763),(.low,227975953845836),(.upper,374751526821887),(.right,7832273729)]
         [ (⟨0,11572158,887457487,50982303,420099304,0,0,73973471,-380883179,-498227249⟩,1)])
       (.bound 2841503
         (.leaf [(.size,1418284149236948),(.noOmit,1418419830015152),(.tight,643299210005),(.growth,3720484310230),(.low,53338320062245),(.upper,155679971010954),(.right,767685536)]
           [ (⟨0,10301959,919333351,64469622,350085655,0,0,46452125,-373377946,-432051993⟩,1)])
         (.leaf [(.size,825031485120604),(.noOmit,825088489804255),(.tight,2724737778532),(.growth,5365294696101),(.low,34548549193341),(.upper,192600839354804)]
           [ (⟨0,10246768,920804314,64450292,350176233,0,0,46208221,-430639372,-489310355⟩,1)])))
     (.leaf [(.noOmit,29321689488382),(.tight,51052917063813),(.growth,47900012031037),(.low,16217863679804),(.upper,1484196517181374),(.left,3778569838)]
       [ (⟨0,8276123,979179942,48008473,437771597,0,0,49052356,-505336884,-739986009⟩,1)]))
   (.leaf [(.noOmit,854969426408712),(.tight,1398692140773564),(.growth,728282122158635),(.high,914098139387803),(.upper,22326248243775792),(.left,13663872170)]
     [ (⟨0,3447091,1216947509,11124538,849300568,0,0,88842806,-899312537,-1368392482⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart2_checked : soloChart2.ok 1 (soloRow 10 29 31) 1474560 48758784 29 31 = true := by
  decide +kernel

def soloChart3 : Sheet Solo :=
  .bound 9869643
   (.bound 4120551
     (.bound 2662455
       (.leaf [(.deficit,7782895193706559),(.size,7751678104068785),(.noOmit,7765380868545905),(.fits,17449290983873),(.low,223730601594843),(.upper,366048251129851),(.right,7558649618)]
         [ (⟨0,9923277,929585577,51111003,419355864,0,0,62331033,-376295472,-493485149⟩,1)])
       (.bound 3312217
         (.leaf [(.size,1048102904037195),(.noOmit,1048118891201754),(.tight,3182876204292),(.growth,4898436005310),(.low,34545524554353),(.upper,157894512061131)]
           [ (⟨0,9294908,947476913,62896054,357538909,0,0,40496501,-377769875,-436366188⟩,1)])
         (.leaf [(.noOmit,69642073957),(.tight,6638441408497),(.growth,7160779620844),(.low,4725397842471),(.upper,196583457297073),(.left,1211125790)]
           [ (⟨0,9275124,948059325,62727488,358347105,0,0,40518279,-436510450,-495103636⟩,1)])))
     (.leaf [(.noOmit,32549040800139),(.tight,71115974086640),(.growth,57409138169545),(.high,350407142005),(.upper,1532277060280275),(.left,4313935154)]
       [ (⟨0,7452726,1007749992,45959145,450541406,0,0,43477243,-514015478,-748353016⟩,1)]))
   (.leaf [(.noOmit,984036460881562),(.tight,1971713923689308),(.growth,974252656027476),(.high,1326767504394907),(.upper,26360826068967576),(.left,25188353998)]
     [ (⟨0,3107201,1245015012,9385895,895831425,0,0,90463141,-944885526,-1413326865⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart3_checked : soloChart3.ok 1 (soloRow 10 32 36) 1720320 56623104 32 36 = true := by
  decide +kernel

def soloChart4 : Sheet Solo :=
  .bound 12094189
   (.bound 5055839
     (.bound 3268899
       (.leaf [(.deficit,4044136295933084),(.size,6488394313541659),(.noOmit,6496632989680268),(.growth,6426066364711),(.low,157186665266172),(.upper,353409592863002),(.right,3922778590)]
         [ (⟨0,8081441,985673521,51256563,418517080,0,0,49792564,-371266242,-488282733⟩,1)])
       (.bound 4065345
         (.leaf [(.size,1370558570298855),(.noOmit,1370717089695206),(.tight,5818885666210),(.growth,6195767880649),(.low,34351412803584),(.upper,164299517103612)]
           [ (⟨0,8061567,986345044,60323671,370087572,0,0,34348635,-388651489,-447160353⟩,1)])
         (.leaf [(.noOmit,570186624449),(.tight,10948877729370),(.growth,9163737036483),(.low,1129767297324),(.upper,205623328199945),(.left,1334964010)]
           [ (⟨0,7954225,990000566,59172797,375856902,0,0,34503514,-448367524,-506873162⟩,1)])))
     (.leaf [(.noOmit,40055903518967),(.tight,108657516786727),(.growth,74474403952777),(.high,30151507306339),(.upper,1631049794109468),(.left,5212665374)]
       [ (⟨0,6394919,1049411035,42628465,472455813,0,0,37674405,-530462814,-764449326⟩,1)]))
   (.leaf [(.noOmit,1268654694002730),(.tight,3581810346990476),(.growth,1651067883130713),(.high,2475571805994050),(.upper,38477073607078008),(.left,60334448623)]
     [ (⟨0,2669566,1286031537,6538866,994370746,0,0,108583519,-1048364395,-1516067129⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart4_checked : soloChart4.ok 1 (soloRow 10 37 44) 2113536 69206016 37 44 = true := by
  decide +kernel

def soloChart5 : Sheet Solo :=
  .bound 49352916
   (.bound 20721140
     (.bound 13426538
       (.leaf [(.size,16794797491392180),(.noOmit,16799617932789136),(.tight,61175090322159),(.growth,43360122759076),(.low,89937378344224),(.upper,328008115505464),(.right,1061240764)]
         [ (⟨0,6490892,1045360338,51740067,415746332,0,0,11395977,-355257844,-471693877⟩,1)])
       (.bound 16679723
         (.leaf [(.size,6142131444552551),(.noOmit,6142317018825825),(.tight,32297080812816),(.growth,25973695824594),(.low,34152280903429),(.upper,171266318257295)]
           [ (⟨0,6678740,1037600403,56258896,390926222,0,0,8764782,-401252510,-459469631⟩,1)])
         (.leaf [(.noOmit,1454517615295),(.tight,59007253680690),(.growth,39410230314837),(.high,5095183882002),(.upper,217161819862687),(.left,1545271250)]
           [ (⟨0,6458905,1046703795,53356682,406649619,0,0,8895696,-463447762,-521661602⟩,1)])))
     (.leaf [(.noOmit,58399485347655),(.tight,583337144124706),(.growth,328305519146292),(.high,89528933574479),(.upper,1776776064582468),(.left,6854288051)]
       [ (⟨0,5188333,1106199495,37191950,511880891,0,0,10002736,-553131301,-785949116⟩,1)]))
   (.leaf [(.noOmit,2361507966005135),(.tight,45491382641607576),(.growth,18733005492690460),(.high,10164055267712932),(.upper,119313082444063840),(.left,328652347440)]
     [ (⟨0,2170278,1341930619,1971116,1318899283,0,0,84520827,-1358269164,-1823514371⟩,1)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma soloChart5_checked : soloChart5.ok 1 (soloRow 10 45 178) 8699904 279969792 45 178 = true := by
  decide +kernel

/-! ## Many more classes than selected squares

For H at least 64 times the number of specified squares the
uncorrected containment ratio and two elementary tilts suffice. -/

lemma cheap (hn : 0 < n) (he : 0 < e) (hkn : k ≤ n)
    (hi : h < H → 0 < k ∧ k < n) :
    entryCost H h n k + k*lg ((e:ℝ)/n) ≤ 268435456 * (e:ℝ) := by
  have hx : 0 < (e:ℝ)/n := by positivity
  have hh := lg_mono (mul_pos (mul_pos (bonus_pos H h) (choose_pos hkn))
    (pow_pos hx _)) (tilted hx hkn hi)
  rw [lg_mul (mul_pos (bonus_pos H h) (choose_pos hkn)) (pow_pos hx k), lg_mul (bonus_pos H h) (choose_pos hkn),
    lg_pow,lg_pow] at hh
  unfold entryCost
  refine hh.trans ((mul_le_mul_of_nonneg_left (lg_sub (by positivity)) (by positivity)).trans_eq ?_)
  have hp : (0:ℝ) < n := by positivity
  field_simp
  ring

lemma center_nonneg (ht : 1 ≤ t) (ht' : t ≤ 4) (he : 0 < e) : 0 ≤ center t e := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hr : (t:ℝ) ≤ 4 := by exact_mod_cast ht'
  have hu : (1:ℝ) ≤ e := by exact_mod_cast he
  rw [center,sub_nonneg,le_div_iff₀ hp]
  linarith

lemma large_arith {E J K r : ℝ} (he : 0 < E) (hj : 0 < J) (hk : 0 < K)
    (hr : 0 < r) (ha : r ≤ 5/4) (hb : 64*E ≤ J) (hc : K ≤ 116*J) :
    2*268435456 + lg r - lg (E/K) + 3*lg (E/J) ≤ 0 := by
  have hm : r * K / J * (E/J)^2 ≤ (1/2:ℝ)^4 := by
    have hu : r * K / J ≤ 145 := by
      rw [div_le_iff₀ hj]
      nlinarith only [hc,mul_le_mul_of_nonneg_right ha hk.le]
    have hv : E/J ≤ 1/64 := by rw [div_le_iff₀ hj]; linarith
    refine (mul_le_mul hu (pow_le_pow_left₀ (by positivity) hv 2)
      (by positivity) (by norm_num)).trans ?_
    norm_num
  have hl := lg_mono (by positivity) hm
  rw [lg_mul (by positivity) (by positivity), lg_div (by positivity) hj,lg_mul hr hk,
    lg_pow, lg_pow, lg_div he hj] at hl
  rw [lg_div he hk,lg_div he hj]
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl, lg_sub (by norm_num : (0:ℝ) < 1/2)]

lemma Zone.many (z : Zone x t) (hu : 64*x.count ≤ x.H) (hp : x.P ≤ 116*x.H)
    (h : Excess x t) : False := by
  have he := z.hpos
  have hP := z.hP
  have hH := z.hhH
  have hh := z.hh
  have hq := z.hq
  have hc := z.hc
  have hj : 0 < x.H := by omega
  have hk : 0 < x.P := by omega
  have h₁ := cheap (H := x.H) (h := x.h) hk he hP
    (fun h => ⟨he,by unfold Point.count; omega⟩)
  have h₂ := cheap (H := x.H) (h := x.h) hj he hH (fun h => ⟨hh,h⟩)
  have h₃ : lg ((x.count:ℝ)/x.H) ≤ 0 := by
    rw [← lg_one]
    exact lg_mono (by positivity) ((div_le_iff₀ (by positivity : 0 < (x.H:ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast (show x.count ≤ x.H by omega)))
  have h₄ : (x.h:ℝ) ≤ x.count := by exact_mod_cast (show x.h ≤ x.count by unfold Point.count; omega)
  have he' : (0:ℝ) < x.count := by positivity
  have hj' : (0:ℝ) < x.H := by positivity
  have hc' := center_nonneg z.low z.high he
  have hd := sub_pos.mpr (lt_trans z.right (Nat.cast_lt.mpr z.hd))
  have hr : ((x.M:ℝ)-center t x.count)/(x.active-center t x.count) ≤ (x.count:ℝ)/x.H := by
    rw [div_le_div_iff₀ hd hj']
    have hv : (x.count:ℝ) ≤ x.H := by exact_mod_cast (show x.count ≤ x.H by omega)
    simp only [Point.M,Point.active,Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ (x.L:ℝ)*x.H by positivity),mul_le_mul_of_nonneg_left hv hc']
  have h₅ := lg_mono (div_pos (sub_pos.mpr z.left) hd) hr
  have h₆ := large_arith he' hj' (by positivity : (0:ℝ) < x.P)
    (show 0 < invRate t by unfold invRate; split <;> norm_num)
    (by unfold invRate; split <;> norm_num) (by exact_mod_cast hu) (by exact_mod_cast hp)
  have h₇ := h.classes
  unfold pay mainCost labelsCost containCost tailCost at h₇
  linarith only [h₁,h₂,mul_le_mul_of_nonpos_right h₄ h₃,mul_le_mul_of_nonneg_left h₅ he'.le,
    mul_nonpos_of_nonneg_of_nonpos he'.le h₆,h₇]

lemma upper_scaled (z : Zone x t) {C : ℕ} (h : x.active ≤ C*x.count) :
    scaled x t ≤ (24576*C:ℕ)*(x.count:ℝ) := by
  have he := center_nonneg z.low z.high z.hpos
  have h' : (x.active:ℝ) ≤ C*(x.count:ℝ) := by exact_mod_cast h
  unfold scaled
  push_cast
  linarith

lemma lower_scaled (z : Zone x t) :
    24576*(2*(x.count:ℝ)/t) ≤ scaled x t := by
  have ht := z.low
  have hp : (0:ℝ) < t := by positivity
  have hh : 4*(x.count:ℝ) ≤ t*(x.active:ℝ) := by
    exact_mod_cast z.hs.trans (Nat.mul_le_mul_left _ z.hd.le)
  unfold scaled center
  field_simp
  linarith

lemma many_reg (z : Zone x t) (ht : 2 ≤ t)
    (hu : 64*x.count ≤ x.H) : x.P ≤ 116*x.H := by
  have hr := z.hr ht
  have he := z.hpos
  have hq := z.hq
  have h₀ := z.hh
  unfold Point.size at hr
  unfold Point.count at hu he
  rcases lt_or_eq_of_le z.high with h|h
  · have hh := (z.trunc ht h).2.2.2.1
    omega
  · have hh := (z.reg h).2.2.2.2.1
    have := (z.reg h).1
    omega

lemma many_boxes (z : Zone x t) (ht : 2 ≤ t) (hl : t < 4 → x.L = 3) : meets x t := by
  by_contra hb
  have he := excess z hb
  by_cases hu : 64*x.count ≤ x.H
  · exact z.many hu (many_reg z ht hu) he
  have hh := le_of_lt (lt_of_not_ge hu)
  have hc := lower_scaled z
  have hl' : 3 ≤ min x.L 1024 := le_min z.hl (by decide)
  have hs (h : t < 4) : min x.L 1024 ≤ 3 := by rw [hl h]; decide
  have ha (h : t < 4) : scaled x t ≤ (24576*192:ℕ)*(x.count:ℝ) := by
    apply upper_scaled z
    unfold Point.active
    rw [hl h]
    omega
  have hz (h : t = 4) : scaled x t ≤ (24576*7400:ℕ)*(x.count:ℝ) := by
    apply upper_scaled z
    have hq := z.hq
    have hh' := z.hh
    have hr := z.hr ht
    have := (z.reg h).1
    unfold Point.size at hr
    unfold Point.count at hh ⊢
    omega
  have hgap := fun a b l r (y : Box x t a b l r) => gap_ok z ht y hh
  have ht' := z.high
  interval_cases t
  · refine Sheet.impossible z he hgap ?_ chart2_checked
    refine ⟨?_,ha (by decide),hl',hs (by decide)⟩
    norm_num at hc ⊢
    linarith
  · refine Sheet.impossible z he hgap ?_ chart3_checked
    refine ⟨?_,ha (by decide),hl',hs (by decide)⟩
    norm_num at hc ⊢
    linarith
  · refine Sheet.impossible z he hgap ?_ chart4_checked
    refine ⟨?_,hz rfl,hl',min_le_right _ _⟩
    norm_num at hc ⊢
    linarith

lemma widen {y : Point} (z : Zone x 1) (h : Excess x 1)
    (hy : y = {x with L := B}) (hu : x.L ≤ B) :
    Zone y 1 ∧ Excess y 1 := by
  subst y
  let y := {x with L := B}
  have hD : x.active ≤ y.active := Nat.mul_le_mul_right x.H hu
  have hM : x.M ≤ y.M := Nat.mul_le_mul_right x.h hu
  have zz : Zone y 1 := ⟨le_rfl,by decide,z.hq,z.hh,z.hhH,z.hc,z.hd.trans_le hD,z.hs,
    z.hm.trans (Nat.mul_le_mul_left _ hM),by omega,z.hl.trans hu,by omega,by omega⟩
  refine ⟨zz,?_,fun h => (h rfl).elim,fun h => (h rfl).elim⟩
  have hn := center_nonneg z.low z.high z.hpos
  have hd := sub_pos.mpr (lt_trans z.right (Nat.cast_lt.mpr z.hd))
  have hd' : 0 < (y.active:ℝ) - center 1 x.count := sub_pos.mpr (lt_trans zz.right (Nat.cast_lt.mpr zz.hd))
  have hh : (x.h:ℝ) ≤ x.H := by exact_mod_cast z.hhH
  have hl : (x.L:ℝ) ≤ B := by exact_mod_cast hu
  let f (p : Point) := ((p.M:ℝ)-center 1 x.count)/(p.active-center 1 x.count)
  have hc : f x ≤ f y := by
    unfold f
    apply (div_le_div_iff₀ hd hd').mpr
    simp only [y,Point.M,Point.active,Nat.cast_mul]
    nlinarith only [mul_nonneg hn (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))]
  have hh' := lg_mono (div_pos (sub_pos.mpr z.left) hd) hc
  exact h.classes.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 4*(x.count:ℝ))) _)

lemma single_box (z : Zone x 1) (h : Excess x 1)
    (hu : 2*x.count ≤ x.H) (hv : x.H ≤ 64*x.count)
    (hg : OneBox x d A B) (ha : A ≤ B) (hb : B ≤ 178)
    {w : Sheet Solo}
    (hw : w.ok 1 (soloRow d A B) ((2*B-2)*24576) (64*B*24576) A B = true) : False := by
  have hl := hg.upper
  have hL := z.hl
  have hy : Box x 1 ((2*B-2)*24576) (64*B*24576) A B := by
    refine ⟨?_,?_,by omega,by omega⟩
    · have h₁ : (2*(x.count:ℝ)) ≤ x.H := by exact_mod_cast hu
      unfold scaled center
      rw [Nat.cast_mul, Nat.cast_sub (show 2 ≤ 2*B by omega)]
      simp only [Point.active,hl,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,div_one]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) B)]
    · rw [mul_comm (64*B)]
      apply upper_scaled z
      unfold Point.active
      rw [hl,mul_comm 64 B,mul_assoc]
      exact Nat.mul_le_mul_left B hv
  exact Sheet.impossible z h (fun _ _ _ _ y => soloRow_ok z hg y) hy hw

lemma grow_bound {H q p : ℕ} (hj : 0 < H) (hP : H+q ≤ p)
    (hq : 1 ≤ q) (hb : (p-(H+q))*H ≤ (111*(H+q)+334)*(q-1))
    (hd : d*(q-1) ≤ H) : d*(111+p) ≤ d*(H+112*q)+111*q+334 := by
  have hq' := Nat.sub_add_cancel hq
  have hp := Nat.sub_add_cancel hP
  apply Nat.le_of_mul_le_mul_right _ hj
  nlinarith only [Nat.mul_le_mul_left d hb,Nat.mul_le_mul_left (111*q+334) hd,
    congrArg (fun z => 111*d*H*z) hq',congrArg (fun z => d*H*z) hp]

lemma one_boxes (z : Zone x 1) (hu : x.U = 0)
    (hp : x.P ≤ 112*(x.size+1)) (hL : 5 ≤ x.L) (hm : x.L ≤ 178)
    (hf : 4*x.P ≤ x.active) (ht : (x.L-1)*x.H < 4*x.P)
    (hb : (x.P-(x.H+x.q))*x.H ≤ (111*(x.H+x.q)+334)*(x.q-1)) : meets x 1 := by
  by_contra hv
  have he := excess z hv
  have hh := z.hh
  have hq := z.hq
  have h₀ := z.hhH
  have hs := z.hs
  have hc := z.hc
  unfold Point.size at hs hp
  unfold Point.count at hs
  by_cases hk : 64*x.count ≤ x.H
  · have hh' := hk
    unfold Point.count at hh'
    exact z.many hk (by omega) he
  have small : x.H ≤ 64*x.count := by omega
  have low : 2*x.count ≤ x.H := by unfold Point.count; omega
  have go (d A B : ℕ) (hl : A ≤ x.L) (hr : x.L ≤ B) (hmax : B ≤ 178)
      (hd : d*(x.q-1) ≤ x.H)
      (side : if d = 3 then x.H ≤ 10*(x.q-1) else 10*(x.q-1) ≤ x.H)
      {w : Sheet Solo}
      (hw : w.ok 1 (soloRow d A B) ((2*B-2)*24576) (64*B*24576) A B = true) : False := by
    let y := {x with L := B}
    obtain ⟨zz,ee'⟩ := widen (y := y) z he rfl hr
    have grow := grow_bound (show 0 < x.H by omega) (by omega : x.H+x.q ≤ x.P) (by omega) hb hd
    have cap := (Nat.mul_le_mul_right x.H (Nat.sub_le_sub_right hl 1)).trans_lt ht
    have fits' := hf.trans (Nat.mul_le_mul_right x.H hr)
    have yy : OneBox y d A B := ⟨hu,rfl,cap,fits',grow,side⟩
    exact single_box zz ee' low small yy (hl.trans hr) hmax hw
  by_cases ht' : x.H ≤ 10*(x.q-1)
  · exact go 3 5 178 hL hm (by decide) (by omega) (by simpa using ht') soloChart0_checked
  have hh' : 10*(x.q-1) ≤ x.H := by omega
  have hside : if (10:ℕ) = 3 then x.H ≤ 10*(x.q-1) else 10*(x.q-1) ≤ x.H := by
    simpa using hh'
  by_cases h : x.L ≤ 28
  · exact go 10 5 28 hL h (by decide) hh' hside soloChart1_checked
  by_cases h : x.L ≤ 31
  · exact go 10 29 31 (by omega) h (by decide) hh' hside soloChart2_checked
  by_cases h : x.L ≤ 36
  · exact go 10 32 36 (by omega) h (by decide) hh' hside soloChart3_checked
  by_cases h : x.L ≤ 44
  · exact go 10 37 44 (by omega) h (by decide) hh' hside soloChart4_checked
  exact go 10 45 178 (by omega) hm (by decide) hh' hside soloChart5_checked

/-! ## Choosing the actual numbers of vertices, labels and layers -/

lemma single_design (hH : 12 ≤ H) (hq : 2 ≤ q) (hP : P = H+q+b)
    (hu : N ≤ 112*(H+q+3)) (hb : b*H ≤ (111*(H+q)+334)*(q-1))
    (hfit : 4*P ≤ L*H) (hn : L*H ≤ N) : design N P H (H+q+2) q := by
  let m := (4*P-1)/H+1
  have ha : (m-1)*H < 4*P := by
    unfold m
    have := Nat.div_mul_le_self (4*P-1) H
    rw [Nat.add_sub_cancel]
    omega
  have hm : 4*P ≤ m*H := by
    unfold m
    have := Nat.div_add_mod (4*P-1) H
    have hh := Nat.mod_lt (4*P-1) (show 0 < H by omega)
    rw [Nat.add_mul,one_mul,mul_comm ((4*P-1)/H)]
    omega
  have ml : m ≤ L := by
    by_contra! h
    have := Nat.mul_le_mul_right H (show L ≤ m-1 by omega)
    omega
  have mh := (Nat.mul_le_mul_right H ml).trans hn
  have h₅ : 5 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_right H (show m ≤ 4 by omega)
    omega
  refine random_design (t := 1) (L := m) (D := m*H) rfl (by omega) mh
    (by omega) (by omega) hq (by omega) le_rfl (by decide) (by omega) ?_
  intro h e hh hh' he _ hs hM
  subst e
  let x : Point := ⟨H,q,h,0,P,m⟩
  have z : Zone x 1 :=
    ⟨le_rfl,by decide,hq,hh,hh',by change q+H ≤ P; omega,
      by change H+q+0+2 < m*H; omega,hs,hM,by omega,(by decide : 3 ≤ 5).trans h₅,by omega,by omega⟩
  have hmax : m ≤ 178 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
    omega
  have hu' : x.P ≤ 112*(x.size+1) := by change P ≤ 112*(H+q+0+2+1); omega
  have hb' : (P-(H+q))*H ≤ (111*(H+q)+334)*(q-1) := by
    rw [show P-(H+q) = b by omega]
    exact hb
  exact one_boxes z rfl hu' h₅ hmax hm ha hb'

lemma regular_design (hH : 12 ≤ H) (hq : 2 ≤ q) (hP : P = H+q+b)
    (hN : 2*(H+q+2)+b ≤ N+2) (hu : N ≤ 112*(H+q+3))
    (hb : b*H ≤ (N-(H+q+2))*(q-1)) (hL : 3 ≤ L)
    (hn : L*H ≤ N) (hn' : N < L*H+H) : design N P H (H+q+2) q := by
  have ht : 3*H ≤ L*H := Nat.mul_le_mul_right _ hL
  by_cases hf : 4*P ≤ L*H
  · have hh := Nat.mul_le_mul_right (q-1) (show N-(H+q+2) ≤ 111*(H+q)+334 by omega)
    exact single_design hH hq hP hu (hb.trans hh) hf hn
  have hl : b ≤ L*(q-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H by omega)
    have hh := Nat.mul_le_mul_right (q-1) (show N-(H+q+2) ≤ L*H by omega)
    exact (hb.trans hh).trans_eq (by ring)
  refine random_design (t := 4) (L := L) (D := L*H) rfl (by omega) hn
    (by omega) (by omega) hq (by omega) (by decide) le_rfl (by omega) ?_
  intro h e hh hh' he _ hs hM
  subst e
  let x : Point := ⟨H,q,h,0,P,L⟩
  have z : Zone x 4 := by
    have hg : 2*(H+q+2) ≤ L*H+H+1 := by omega
    have hu' : P+q+3 ≤ L*H := by omega
    have h₁ : P ≤ H+q+L*(q-1) := by omega
    refine ⟨by decide,le_rfl,hq,hh,hh',?_,?_,hs,hM,?_,hL,fun _ =>
      ⟨rfl,hH,hg,by change L*H ≤ 4*P+3; omega,hu',h₁⟩,by omega⟩ <;>
      simp only [x,Point.active,Point.size] <;> omega
  exact many_boxes z (by decide) (by omega)

lemma truncated_design {U : ℕ} (hH : 10 ≤ H) (hq : 2 ≤ q)
    (hP : P = H+q+b) (ht : 2*q+2*U+b ≤ H) (hb : b ≤ 2*(q-1))
    (hn : 3*H ≤ N) (hu : N ≤ 112*(H+q+U+3)) :
    design N P H (H+q+U+2) q := by
  let j : ℕ := if P ≤ 2*(3*H/4) then 2 else 3
  have hj : 2 ≤ j ∧ j ≤ 3 ∧ P ≤ j*(3*H/4) ∧ (j-1)*(3*H) ≤ 4*P+(j-1)*3 := by
    unfold j
    split <;> norm_num <;> omega
  refine random_design (t := j) (L := 3) (D := 3*H) rfl (by omega) hn
    (by omega) (by decide) hq (by omega) (by omega) (by omega) hj.2.2.1 ?_
  intro h e hh hh' he _ hs hM
  subst e
  let x : Point := ⟨H,q,h,U,P,3⟩
  have z : Zone x j := by
    refine ⟨by omega,by omega,hq,hh,hh',?_,?_,hs,hM,?_,by change 3 ≤ 3; decide,by omega,?_⟩ <;>
      simp only [x,Point.active,Point.size] <;> omega
  exact many_boxes z hj.1 (fun _ => rfl)

lemma remaining {H₀ : ℕ} (hH : 12 ≤ H₀) (hq : 2 ≤ q)
    (hn : 2*(H₀+q+2)+b ≤ N+2) (hu : N ≤ 112*(H₀+q+3))
    (hb : b*H₀ ≤ (N-(H₀+q+2))*(q-1)) :
    ∃ H, 1 ≤ H ∧ H ≤ H₀ ∧ design N (H+q+b) H (H₀+q+2) q := by
  by_cases he : 3*H₀ ≤ N
  · have hl : 3 ≤ N/H₀ := (Nat.le_div_iff_mul_le (by omega : 0 < H₀)).mpr he
    have hh := Nat.div_add_mod N H₀
    rw [mul_comm H₀] at hh
    have hm := Nat.mod_lt N (show 0 < H₀ by omega)
    exact ⟨H₀,by omega,le_rfl,
      regular_design hH hq rfl hn hu hb hl (Nat.div_mul_le_self _ _) (by omega)⟩
  · let H := N/3
    let U := H₀-H
    have hx : H₀ = H+U := by unfold H U; omega
    have ht : 2*q+2*U+b ≤ H := by unfold U H; omega
    have hw : b ≤ 2*(q-1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < H₀ by omega)
      have hh := Nat.mul_le_mul_right (q-1) (show N-(H₀+q+2) ≤ 2*H₀ by omega)
      exact (hb.trans hh).trans_eq (by ring)
    have h₁ : 10 ≤ H := by unfold H; omega
    refine ⟨H,by omega,by omega,?_⟩
    rw [show H₀+q+2 = H+q+U+2 by omega]
    exact truncated_design h₁ hq rfl ht hw (by unfold H; omega) (by omega)

end

end ColorLayers

theorem resolvedCase3 : EricksonCore.H3 := by
  intro n k p q u v hn hk hq hv hp hu hsep hratio _
  have hdiv : v-1 ≤ (k-2)/(q-1)*(q-1) := by
    have h := Nat.div_add_mod (k-2) (q-1)
    have hl := Nat.mod_lt (k-2) (show 0 < q-1 by omega)
    rw [mul_comm (q-1)] at h
    omega
  have hb : (p-q)*(v-1) ≤ (n+1-((v-1)+q+2))*(q-1) := by
    refine (Nat.mul_le_mul_left (p-q) hdiv).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨H,hH,hv',h⟩ := ColorLayers.remaining (N := n+1)
    (H₀ := v-1) (q := q) (b := p-q) (by omega) hq (by omega) (by omega) hb
  refine ⟨H,hH,by omega,?_⟩
  rw [show H+q+(p-q) = p+H by omega,show v-1+q+2 = k+1 by omega] at h
  exact h

end

theorem OMA.solution : type_of% @OMA.S_opg_exact_colorings_of_graphs.main :=
  EricksonCore.main resolvedCase1 resolvedCase2 resolvedCase3
