import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

section
namespace Research

namespace Modulus
open Finset

private def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

private def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)

private def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

private def tupleValid (b : Fin k → G) : Prop :=
  ∀ m : Fin k → ℕ, (∑ i, m i) = k →
    (∑ i, m i • b i) = ∑ i, b i → ∀ i, m i = 1

end Modulus
end Research
end

section
namespace Research.Modulus
open Finset

/-- A word of the right size and sum is the original squarefree multiset. -/
private theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

/-- Any squarefree subword of a valid board is unique among words of that length. -/
private theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  classical
  let rest := A.val-v
  have ht : v+rest=A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w+rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b:=rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w+rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]

end Research.Modulus
end

section
namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Every set bit encodes a reachable residue. Larger bit positions may
    represent a second lift of the same residue. -/
private def shifts (mask : ℕ) : List (ZMod N) → ℕ
  | [] => 0
  | a :: rest => (mask <<< a.val) ||| (mask >>> (N-a.val)) ||| shifts mask rest

private def layer (coins : List (ZMod N)) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts (layer coins k) coins

private theorem shifts_contains {mask : ℕ} {a x : ZMod N}
    (hx : mask.testBit x.val = true) (coins : List (ZMod N)) (ha : a ∈ coins) :
    (shifts mask coins).testBit (a+x).val = true := by
  induction coins with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      apply Or.inl
      by_cases small : a.val+x.val < N
      · left
        rw [ZMod.val_add_of_lt small, Nat.testBit_shiftLeft]
        simp [hx]
      · right
        have wrap := ZMod.val_add_val_of_le (a:=a) (b:=x) (by omega)
        have less := ZMod.val_lt a
        rw [Nat.testBit_shiftRight, show N-a.val+(a+x).val = x.val by omega]
        exact hx
    · simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih h)

private theorem layer_contains (coins w : List (ZMod N)) (hw : ∀ x ∈ w, x ∈ coins) :
    (layer coins w.length).testBit w.sum.val = true := by
  induction w with
  | nil => simp [layer]
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, layer]
    apply shifts_contains (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
    exact hw a List.mem_cons_self

private theorem shifts_witness {mask i : ℕ} (coins : List (ZMod N))
    (hit : (shifts mask coins).testBit i = true) :
    ∃ a ∈ coins, ∃ j : ℕ, mask.testBit j = true ∧ a + (j : ZMod N) = (i : ZMod N) := by
  induction coins with
  | nil => simp [shifts] at hit
  | cons a rest ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with (⟨hle, h⟩ | h) | h
    · refine ⟨a, List.mem_cons_self, i-a.val, h, ?_⟩
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      abel
    · refine ⟨a, List.mem_cons_self, N-a.val+i, h, ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_zmod_val]
      simp
    · obtain ⟨b,hb,j,hj,he⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,j,hj,he⟩

/-- Every set bit, including one beyond the first period, has an actual word. -/
private theorem layer_witness (coins : List (ZMod N)) (k i : ℕ)
    (hit : (layer coins k).testBit i = true) :
    ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = (i : ZMod N) := by
  induction k generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst i
    exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,j,hj,he⟩ := shifts_witness coins hit
    obtain ⟨w,hw,hm,hs⟩ := ih j hj
    exact ⟨a::w, by simp [hw], by simpa using And.intro ha hm, by simpa [hs] using he⟩

private theorem layer_iff (coins : List (ZMod N)) (k : ℕ) (s : ZMod N) :
    (layer coins k).testBit s.val = true ↔
      ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = s := by
  constructor
  · intro h
    simpa using layer_witness coins k s.val h
  · rintro ⟨w,rfl,hm,rfl⟩
    exact layer_contains coins w hm

/-- Reject every word omitting a specified label, at the exact prescribed length. -/
private def omissions (board : List (ZMod N)) : Bool :=
  board.all (fun a => !(layer (board.erase a) board.length).testBit board.sum.val)

private theorem sum_distinct {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (f : α → R) {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hl
    simp [ha,ih hs]

private def word {α : Type*} (m : α → ℕ) : List α → List α
  | [] => []
  | a :: rest => List.replicate (m a) a ++ word m rest

private theorem word_length {α : Type*} (m : α → ℕ) (l : List α) :
    (word m l).length = (l.map m).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]

private theorem word_sum {α : Type*} [AddCommMonoid α] (m : α → ℕ) (l : List α) :
    (word m l).sum = (l.map (fun x => m x • x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]

private theorem word_mem {α : Type*} (m : α → ℕ) {l : List α} {x : α}
    (hx : x ∈ word m l) : x ∈ l ∧ 0 < m x := by
  induction l with
  | nil => simp [word] at hx
  | cons a l ih =>
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨hn,rfl⟩ := List.mem_replicate.mp h
      exact ⟨List.mem_cons_self, Nat.pos_of_ne_zero hn⟩
    · obtain ⟨hx,hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hx,hp⟩

private theorem valid_of_omissions (board : List (ZMod N)) (distinct : board.Nodup)
    (guard : omissions board = true) : Valid board.toFinset := by
  intro m len total a ha
  have pos (x : ZMod N) (hx : x ∈ board.toFinset) : 1 ≤ m x := by
    by_contra! h
    have allowed (y : ZMod N) (hy : y ∈ word m board) : y ∈ board.erase x := by
      obtain ⟨inboard,nonzero⟩ := word_mem m hy
      have ne : y ≠ x := by rintro rfl; omega
      exact (List.mem_erase_of_ne ne).mpr inboard
    have present := layer_contains (board.erase x) (word m board) allowed
    have original := sum_distinct id distinct
    simp only [List.map_id_fun, id_eq] at original
    rw [word_length, sum_distinct m distinct, len, List.toFinset_card_of_nodup distinct,
      word_sum, sum_distinct _ distinct, total, ← original] at present
    have absent := List.all_eq_true.mp guard x (List.mem_toFinset.mp hx)
    simp [present] at absent
  have totalOnes : (∑ _x ∈ board.toFinset, (1:ℕ)) = ∑ x ∈ board.toFinset, m x := by
    simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp totalOnes a ha).symm

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
private theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

private theorem subset_sum_floor {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) : 2^(A.card-1) ≤ M := by
  classical
  have bound := Finset.card_le_card_of_injOn (s:=(A.erase a).powerset) (t:=Finset.univ)
    _ (fun _ _ => Finset.mem_univ _) (anchored_sum_injective hv ha)
  simpa [Finset.card_erase_of_mem ha,ZMod.card] using bound

end Research.Modulus.Witness
end

section
/-
Successors of arbitrary injective marks in a finite abelian group.
Each mark owns the half-open arc of steps strictly after that mark
up to and including the next mark. Disjointness gives the bound
on total gaps even when several cosets are occupied.
-/

namespace Research.Modulus
open Finset

/-- The gap permutation of a finite family of marks. A single
occupied position in a coset contributes the full order of g. -/
private theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

/-- The subgroup coordinate is measured after subtracting one g for
every exterior label. -/
private def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

private theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

/-- The successor permutation of exterior subsets. This applies to
any exterior sub-board avoiding the anchor g, independently of
the remaining core labels. -/
private theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps

omit [NeZero N] in
/-- The unadjusted step includes the length gain. -/
private theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step

private theorem permutation_gains_sum_zero {I : Type*} [Fintype I] (f : Equiv.Perm I)
    (r : I → ℕ) : ∑ i, ((r (f i) : ℤ) - (r i : ℤ)) = 0 := by
  rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (r i : ℤ)),sub_self]

end Research.Modulus
end

section
/-
Weight transfer through a deletion. These lemmas do not require
that the mask map be injective. They apply both to the exterior
successor permutation and to partial translations on kept masks.
-/

namespace Research.Modulus.Deletion
open Finset

private abbrev Cube {X : Type*} (E : Finset X) := ↥E.powerset

variable {X : Type*} [DecidableEq X] {E : Finset X}

omit [DecidableEq X] in
private theorem subset (S : Cube E) : S.val ⊆ E := mem_powerset.mp S.prop

private def drop (S : Cube E) (i : X) : Cube E :=
  ⟨S.val.erase i,mem_powerset.mpr ((erase_subset _ _).trans (subset S))⟩

private def removed (f : Cube E → Cube E) (S : Cube E) := S.val \ (f S).val
private def added (f : Cube E → Cube E) (S : Cube E) := (f S).val \ S.val
private def p (f : Cube E → Cube E) (S : Cube E) := (removed f S).card
private def gain (f : Cube E → Cube E) (S : Cube E) : ℤ :=
  ((f S).val.card : ℤ) - S.val.card

private theorem added_card (f : Cube E → Cube E) (S : Cube E) :
    ((added f S).card : ℤ) = p f S + gain f S := by
  have a := card_sdiff_add_card_inter S.val (f S).val
  have b := card_sdiff_add_card_inter (f S).val S.val
  rw [inter_comm] at b
  unfold added p removed gain
  omega

private def receivers (f : Cube E → Cube E) (S : Cube E) :=
  (removed f S).image (drop S)

private def senders (f : Cube E → Cube E) (active : Finset (Cube E)) (R : Cube E) :=
  active.filter fun S => R ∈ receivers f S

variable {f : Cube E → Cube E} {S T R : Cube E} {i j : X}

private theorem drop_inj (S : Cube E) : Set.InjOn (drop S) ↑S.val := by
  intro i hi j hj e
  have eq : S.val.erase i = S.val.erase j := congrArg Subtype.val e
  by_contra ne
  exact notMem_erase i S.val (eq.symm ▸ (mem_erase.mpr ⟨ne,hi⟩))

private theorem receivers_card (f : Cube E → Cube E) (S : Cube E) :
    (receivers f S).card = p f S := by
  exact card_image_of_injOn (fun _ hx _ hy =>
    drop_inj S (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)

/-- The data of a sender over a fixed receiver. The sender
is recovered by inserting its private index. -/
private structure Sends (f : Cube E → Cube E) (R S : Cube E) (i : X) : Prop where
  outside : i ∉ R.val
  source : S.val = insert i R.val
  absent : i ∉ (f S).val

private theorem Sends.idx (h : Sends f R S i) : i ∈ S.val := by rw [h.source]; simp
private theorem Sends.mem (h : Sends f R S i) : i ∈ E := subset S h.idx
private theorem Sends.deleted (h : Sends f R S i) : i ∈ removed f S :=
  mem_sdiff.mpr ⟨h.idx,h.absent⟩
private theorem Sends.pos (h : Sends f R S i) : 0 < p f S := card_pos.mpr ⟨i,h.deleted⟩
private theorem Sends.size (h : Sends f R S i) : S.val.card = R.val.card + 1 := by
  rw [h.source,card_insert_of_notMem h.outside]
private theorem Sends.eq (h : Sends f R S i) : S.val.val = i ::ₘ R.val.val := by
  rw [h.source,insert_val_of_notMem h.outside]

private theorem Sends.ne (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) : i ≠ j := by
  rintro rfl
  exact ne (Subtype.ext (h.source.trans h'.source.symm))

private theorem Sends.other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T) :
    j ∉ S.val := by
  rw [h.source]
  simp [h'.outside,Ne.symm (h.ne h' ne)]

private theorem sends_iff : R ∈ receivers f S ↔ ∃ i, Sends f R S i := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨i,notMem_erase _ _,(insert_erase hin).symm,hout⟩
  · rintro ⟨i,h⟩
    refine mem_image.mpr ⟨i,h.deleted,Subtype.ext ?_⟩
    change S.val.erase i = R.val
    rw [h.source,erase_insert h.outside]

/-- Every index in a family of siblings is distinct. -/
private theorem sibling_indices {D : Finset (Cube E)}
    [Nonempty X] (family : ∀ S ∈ D, R ∈ receivers f S) :
    ∃ index : Cube E → X, (∀ S ∈ D, Sends f R S (index S)) ∧ Set.InjOn index ↑D := by
  classical
  choose! index hi using (fun S h => sends_iff.mp (family S h))
  refine ⟨index,hi,?_⟩
  intro S hs T ht e
  by_contra ne
  exact (hi S hs).ne (hi T ht) ne e

/-- Distinct forced sibling indices bound the number of additions. -/
private theorem sibling_bound {D : Finset (Cube E)} {F : Finset (Cube E)}
    (indices : Cube E → X)
    (send : ∀ S ∈ D, Sends f R S (indices S))
    (inj : Set.InjOn indices ↑D) (hs : S ∈ D)
    (part : F ⊆ D) (forces : ∀ T ∈ F, S ≠ T → indices T ∈ (f S).val) :
    (F.card : ℤ) - 1 ≤ p f S + gain f S := by
  have sub : (F.erase S).image indices ⊆ added f S := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    exact mem_sdiff.mpr ⟨forces T mem ne.symm,
      (send S hs).other (send T (part mem)) ne.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inj.mono (show (↑(F.erase S) : Set (Cube E)) ⊆ ↑D from
    fun _ h => part (mem_of_mem_erase h)))] at le
  have bound : F.card ≤ (F.erase S).card + 1 := by
    by_cases h : S ∈ F
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  rw [← added_card]
  omega

/-- The sum of incoming weights is exactly the total sent. -/
private theorem transfer (f : Cube E → Cube E) (D : Finset (Cube E)) (w : Cube E → ℚ)
    (pos : ∀ S ∈ D, 0 < p f S) :
    (∑ R, ∑ S ∈ senders f D R, w S / (p f S : ℚ)) = ∑ S ∈ D, w S := by
  simp only [senders,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S h
  rw [sum_ite_mem,univ_inter,sum_const,receivers_card,nsmul_eq_mul]
  have ne : (p f S : ℚ) ≠ 0 := by exact_mod_cast (pos S h).ne'
  field_simp

end Research.Modulus.Deletion
end

section
namespace Research.Modulus

/-- In a valid board a squarefree triple cannot be replaced by a repeated pair
and one other board label. -/
private theorem triple_ne_repeated {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a b z x y : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    a+b+z ≠ x+x+y := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,z}
  let w : Multiset (ZMod N) := {x,x,y}
  have nd : v.Nodup := by simp [v, hab, haz, hbz]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have mem : ∀ p ∈ w, p ∈ A := by
    intro p hp
    simp [w] at hp
    rcases hp with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub mem (by simp [v,w])
    (by simpa [v,w,add_assoc] using eq.symm)
  have bad : w.Nodup := same ▸ nd
  simp [w] at bad

/-- A lifted quotient edge is forced in the presence of the pair a,a+h.
Here h is the involution, y is the chosen image of the split point, and z
is the predicted image of x. The premise says its quotient class is occupied. -/
private theorem antipodal_edge_transfer {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a h x y z : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (ha : a ∈ A) (hb : a+h ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (edge : z=x+x-(a+a-y)) (occupied : z ∈ A ∨ z+h ∈ A) : z ∈ A := by
  rcases occupied with good | wrong
  · exact good
  by_contra absent
  have hab : a ≠ a+h := by intro e; exact hh (by simpa using e.symm)
  have invol : z+h+h=z := by rw [add_assoc,order,add_zero]
  have haz : a ≠ z+h := by
    intro e
    apply absent
    rwa [e,invol] at hb
  have hbz : a+h ≠ z+h := by
    intro e
    exact absent (add_right_cancel e ▸ ha)
  apply triple_ne_repeated hv ha hb wrong hx hy hab haz hbz
  calc
    a+(a+h)+(z+h) = (a+a+z)+(h+h) := by abel
    _ = x+x+y := by rw [order,add_zero,edge]; abel

/-- Every closed affine doubling map on a quotient with two-point fibers
lifts to a closed affine doubling map on a valid board containing a full fiber. -/
private theorem affine_doubling_lifts {N : ℕ} {Q : Type*} [AddCommGroup Q]
    (π : ZMod N →+ Q) {A : Finset (ZMod N)} (hv : Valid A)
    {a h : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (kernel : ∀ t, π t=0 → t=0 ∨ t=h) (ha : a ∈ A) (hb : a+h ∈ A)
    {C : Q} (closed : ∀ x ∈ A, ∃ w ∈ A, π w=π x+π x-C) :
    ∃ c : ZMod N, π c=C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨y,hy,ey⟩ := closed a ha
  let c := a+a-y
  have ec : π c=C := by simp [c,map_sub,map_add,ey]
  refine ⟨c,ec,?_⟩
  intro x hx
  obtain ⟨w,hw,ew⟩ := closed x hx
  let z := x+x-c
  have ez : π z=π w := by simp [z,map_sub,map_add,ec,ew]
  have ek : π (w-z)=0 := by rw [map_sub,ez,sub_self]
  apply antipodal_edge_transfer hv hh order ha hb hx hy (z:=z) rfl
  rcases kernel (w-z) ek with e | e
  · exact Or.inl (sub_eq_zero.mp e ▸ hw)
  · have eq : w=z+h := by rw [add_comm]; exact (sub_eq_iff_eq_add).mp e
    exact Or.inr (eq ▸ hw)

end Research.Modulus
end

section
/-
Antipodal descent for the original finset definition of validity.
No bound on the modulus is needed to deduce the one-step theorem.
-/

namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

/-- If a two-element fiber is contained in the board, deleting either
member leaves at most one label in every fiber. -/
private theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible

/-- A projected inventory on representatives can be completed upstairs
by adding one copy of either member of the full fiber. Its multiplicity
at the deleted member then forces the right choice. -/
private theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, if_neg (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)

/-- Projection with kernel of order two and a full fiber preserves
validity and decreases the cardinality by exactly one. -/
private theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- Injectivity of doubling is needed only on the occupied labels. -/
private def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A

/-- The canonical reduction from modulus 2m to modulus m. -/
private def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

/-- The only possible obstruction to injective doubling in a cyclic
group is its unique nonzero involution, including for odd moduli. -/
private theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

/-- A board carrying a collision has even modulus. -/
private theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩

private theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

private theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]

private theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)

private theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩

private theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

private theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- Every board containing an antipodal pair projects to a valid
board with precisely one fewer label. -/
private theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht

/-- One step of antipodal descent, with the original linear and
exponential parameters kept explicit. -/
private theorem valid_fold_step {A : Finset (ZMod N)} (hN : 0 < N)
    (hv : Valid A) (h : ¬ DoubleInj A) :
    ∃ m > 0, N = 2*m ∧ ∃ B : Finset (ZMod m),
      Valid B ∧ B.card + 1 = A.card ∧
      (m < 2^B.card ↔ N < 2^A.card) := by
  obtain ⟨m, rfl⟩ := even_of_not_doubleInj h
  have hm : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨vb,card⟩ := fold_preserves hv h
  refine ⟨m,hm,rfl,_,vb,card,?_⟩
  rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)]

/-- The descent reaches an explicit quotient modulo a divisor of N.
Each step divides N by two and removes exactly one label. -/
private theorem valid_fold_to_injective {A : Finset (ZMod N)}
    (hN : 0 < N) (hv : Valid A) :
    ∃ (m k : ℕ) (hm : m ∣ N), 0 < m ∧ N = 2^k * m ∧
      let B := A.image (ZMod.castHom hm (ZMod m))
      Valid B ∧ DoubleInj B ∧ B.card + k = A.card ∧
        (m < 2^B.card ↔ N < 2^A.card) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : DoubleInj A
    · refine ⟨N,0,dvd_refl N,hN,by simp,?_⟩
      have eq : A.image (ZMod.castHom (dvd_refl N) (ZMod N)) = A := by
        rw [ZMod.castHom_self]
        exact image_id
      simpa only [eq, Nat.add_zero, iff_self, and_true] using And.intro hv h
    obtain ⟨p,rfl⟩ := even_of_not_doubleInj h
    have hp : 0 < p := by omega
    have : NeZero p := ⟨by omega⟩
    obtain ⟨hb, card⟩ := fold_preserves hv h
    obtain ⟨m,k,hm,pos,eq,rest⟩ := ih p (by omega) hp hb
    let dv := dvd_trans hm (dvd_mul_left p 2)
    refine ⟨m,k+1,dv,pos,?_,?_⟩
    · rw [pow_succ, mul_comm _ 2, mul_assoc, ← eq]
    · have comp :
          (A.image (foldMap p)).image (ZMod.castHom hm (ZMod m)) =
          A.image (ZMod.castHom dv (ZMod m)) := by
        rw [image_image]
        change A.image ((ZMod.castHom hm (ZMod m)).comp (foldMap p)) = _
        rw [foldMap, ZMod.castHom_comp]
      simp only [comp] at rest
      obtain ⟨valid, inj, size, small⟩ := rest
      exact ⟨valid, inj, by omega, small.trans (by
        rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)])⟩

/-- An affine doubling closure on the projected board lifts to an
affine closure on the entire original board, at a compatible center. -/
private theorem fold_lifts_closure [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) {C : ZMod m}
    (closed : ∀ x ∈ A.image (foldMap m), x+x-C ∈ A.image (foldMap m)) :
    ∃ c : ZMod (2*m), foldMap m c = C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  apply affine_doubling_lifts (foldMap m).toAddMonoidHom hv half_ne_zero
    (half_add_half m) foldMap_kernel ha hb
  intro x hx
  exact mem_image.mp (closed _ (mem_image_of_mem _ hx))

/-- Induction along the descent. A property of boards follows from
its injective case and a proof that it is preserved by valid lifts. -/
private theorem valid_fold_induction
    (P : ∀ M : ℕ, Finset (ZMod M) → Prop)
    (base : ∀ (M) (B : Finset (ZMod M)), 0 < M → Valid B → DoubleInj B → P M B)
    (lift : ∀ (m) (A : Finset (ZMod (2*m))), 0 < m → Valid A → ¬ DoubleInj A →
      P m (A.image (foldMap m)) → P (2*m) A)
    {A : Finset (ZMod N)} (hN : 0 < N) (hv : Valid A) :
    P N A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : DoubleInj A
    · exact base N A hN hv hn
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj hn
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    exact lift m A hm hv hn (ih m (by omega) hm (fold_preserves hv hn).1)
end Cyclic
end Research.Modulus
end

section
/-
Affine changes of coordinates preserve validity, double injectivity and
cardinality. Every change of coordinates downstairs can be lifted.
-/

namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

/-- Affine equivalence, oriented from the first board to the second. -/
private def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B

private theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

/-- Affine changes of coordinates can be composed. -/
private theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

private theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩

private theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

private theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

private theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

private theorem AffineEquivalent.valid_iff (ab : AffineEquivalent A B) : Valid A ↔ Valid B :=
  ⟨ab.valid,ab.symm.valid⟩

private theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

private theorem AffineEquivalent.doubleInj_iff (ab : AffineEquivalent A B) :
    DoubleInj A ↔ DoubleInj B := ⟨ab.doubleInj,ab.symm.doubleInj⟩

/-- A unit of a cyclic quotient lifts to a unit, with no parity
assumption on the quotient modulus. -/
private theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩

/-- Any affine normalization of a quotient can be induced by an
affine normalization of the original set. -/
private theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]

end Research.Modulus
end

section
/-
A doubling-stable set of at least three labels together with an
involution outside it has no valid antipodal lift.
-/

namespace Research.Modulus
open Finset

variable {N m : ℕ}

private theorem lift_nonzero_involution [NeZero m] {x : ZMod (2*m)}
    (nonzero : foldMap m x ≠ 0) (order : foldMap m x + foldMap m x = 0) :
    x+x = (m : ZMod (2*m)) := by
  apply (foldMap_kernel (x+x) (by rwa [map_add])).resolve_left
  exact fun e => nonzero ((foldMap_eq_zero_iff x).mpr e)

/-- Replacing a squarefree four-letter subset by two doubled
labels contradicts validity, even if the replacing labels coincide. -/
private theorem four_ne_double_double {A : Finset (ZMod N)} (hv : Valid A)
    {a b c d x y : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hx : x ∈ A) (hy : y ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a+b+c+d ≠ x+x+(y+y) := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,c,d}
  let w : Multiset (ZMod N) := {x,x,y,y}
  have nd : v.Nodup := by simp [v,hab,hac,had,hbc,hbd,hcd]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have within : ∀ z ∈ w, z ∈ A := by
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub within (by simp [v,w])
    (by simpa [w,v,add_assoc] using eq.symm)
  have impossible : w.Nodup := same ▸ nd
  simp [w] at impossible

/-- Two of at least three edges have the same error in the
two-element kernel. -/
private theorem fold_error_collision [NeZero m] {C : Finset (ZMod m)} (size : 3 ≤ C.card)
    (d : ZMod m → ZMod (2*m)) (hd : ∀ x ∈ C, foldMap m (d x) = 0) :
    ∃ x ∈ C, ∃ y ∈ C, d x = d y ∧ x ≠ y := by
  by_contra! h
  have inj : Set.InjOn d ↑C := fun x hx y hy => h x hx y hy
  have sub : C.image d ⊆ {0,(m : ZMod (2*m))} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa using foldMap_kernel _ (hd x hx)
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  have le : ({0, (m : ZMod (2*m))} : Finset _).card ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  omega

/-- Splitting the involution would allow two cycle edges with
equal errors to replace two deleted antipodes. -/
private theorem no_split_involution [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    (nonzero : foldMap m a ≠ 0) (order : foldMap m a + foldMap m a = 0)
    {C : Finset (ZMod m)} (outside : foldMap m a ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  have lifts : ∀ x ∈ C, ∃ y ∈ A, foldMap m y = x := fun _ hx => mem_image.mp (covered hx)
  choose! f hf he using lifts
  have closed (x) (hx : x ∈ C) : x+x ∈ C :=
    cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have inj : Set.InjOn (fun x : ZMod m => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  let d := fun x => f x + f x - f (x+x)
  have err (x) (hx : x ∈ C) : foldMap m (d x) = 0 := by
    rw [show d x = f x + f x - f (x+x) from rfl, map_sub, map_add,
      he x hx, he _ (closed x hx), sub_self]
  obtain ⟨x,hx,y,hy,eq,ne⟩ := fold_error_collision size d err
  have collide : d x + d y = 0 := by
    rw [eq]
    exact (foldMap_eq_zero_iff _).mp (err y hy)
  have no (z) (hz : z ∈ C) : a ≠ f z ∧ a+m ≠ f z := by
    constructor
    · intro h
      exact outside (by rwa [h,he z hz])
    · intro h
      have eq := congrArg (foldMap m) h
      rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he z hz] at eq
      exact outside (eq.symm ▸ hz)
  have hxy : f (x+x) ≠ f (y+y) := by
    intro h
    have eq := congrArg (foldMap m) h
    rw [he _ (closed x hx), he _ (closed y hy)] at eq
    exact ne (inj hx hy eq)
  have dz : a+(a+m) = 0 := by
    rw [← add_assoc, lift_nonzero_involution nonzero order, half_add_half]
  apply four_ne_double_double hv ha hb (hf _ (closed x hx)) (hf _ (closed y hy))
    (hf x hx) (hf y hy) (by simpa using (half_ne_zero (m := m)))
    (no _ (closed x hx)).1 (no _ (closed y hy)).1
    (no _ (closed x hx)).2 (no _ (closed y hy)).2 hxy
  dsimp only [d] at collide
  rw [dz,zero_add]
  linear_combination -collide

/-- The sum of a union of affine doubling cycles is its size times
the center. This identity does not require the center to vanish. -/
private theorem affine_cycle_sum {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D) :
    D.val.sum = D.card • c := by
  let f := fun x => x+x-c
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [show D.image f = D from cycle])
  have e := congrArg (fun Z : Finset (ZMod N) => ∑ x ∈ Z, x) (show D.image f = D from cycle)
  rw [sum_image inj] at e
  simp only [f, sum_sub_distrib, sum_add_distrib, sum_const] at e
  have val : D.val.sum = ∑ x ∈ D, x := by
    change _ = (D.val.map id).sum
    rw [Multiset.map_id]
  rw [val]
  exact add_left_cancel (sub_eq_iff_eq_add.mp e)

/-- Repeatedly split a label along an affine doubling cycle. Each
split increases the length by one and the sum by the center. -/
private theorem affine_cycle_word {D : Finset (ZMod N)} {c : ZMod N}
    (cycle : D.image (fun x => x+x-c) = D)
    {y : ZMod N} (hy : y ∈ D) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ D) ∧ w.card = k+1 ∧ w.sum = y + k • c := by
  induction k generalizing y with
  | zero => exact ⟨{y},by simpa,by simp,by simp⟩
  | succ k ih =>
    have hy' : y ∈ D.image (fun x => x+x-c) := by rwa [cycle]
    obtain ⟨x,hx,e⟩ := mem_image.mp hy'
    obtain ⟨w,within,len,total⟩ := ih hx
    refine ⟨x ::ₘ w,?_,by rw [Multiset.card_cons,len],?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact within z hz
    · rw [Multiset.sum_cons,total,add_nsmul,one_nsmul,← e]
      abel

/-- An affine doubling cycle with one opposite point and a separate
lift of the quotient involution supplies a repeated rival. -/
private theorem affine_cycle_obstruction {A D : Finset (ZMod N)} {h c y t : ZMod N}
    (hv : Valid A) (inside : D ⊆ A) (size : 3 ≤ D.card)
    (cycle : D.image (fun x => x+x-c) = D) (order : c+c = 0)
    (hy : y ∈ D) (opp : y+h ∈ A) (out : y+h ∉ D)
    (ht : t ∈ A) (tout : t ∉ D) (diff : t ≠ y+h) (dt : t+t = h) : False := by
  let k := D.card - 2
  obtain ⟨w,hw,len,sum⟩ := affine_cycle_word cycle hy k
  have sk : D.val.sum = k • c := by
    rw [affine_cycle_sum cycle]
    calc
      D.card • c = (k+2) • c := by rw [show k+2 = D.card from Nat.sub_add_cancel (by omega)]
      _ = k • c := by rw [add_nsmul,two_nsmul,order,add_zero]
  let v := t ::ₘ (y+h) ::ₘ D.val
  let W := t ::ₘ t ::ₘ t ::ₘ w
  have nd : v.Nodup := by simp [v, diff, tout, out,D.nodup]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    simp only [v, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ht
    · exact opp
    · exact inside hx
  have within : ∀ x ∈ W, x ∈ A := by
    intro x hx
    simp [W] at hx
    rcases hx with rfl | hx
    · exact ht
    · exact inside (hw _ hx)
  have length : W.card = v.card := by
    simp only [W,v,Multiset.card_cons,len]
    change k+1+1+1+1 = D.card+1+1
    dsimp [k]
    omega
  have weight : W.sum = v.sum := by
    simp only [W,v,Multiset.sum_cons,sum,sk,← dt]
    abel
  have same := subword_eq_of_valid hv sub within length weight
  have impossible : W.Nodup := same ▸ nd
  simp [W] at impossible
/-- Restricting a valid board preserves validity. -/
private theorem valid_restrict {A B : Finset (ZMod N)} (hv : Valid A) (sub : B ⊆ A) :
    Valid B := by
  intro f len total x hx
  let g := fun y => if y ∈ B then f y else 1
  have length : (∑ y ∈ A, g y) = A.card := by
    have one : (∑ y ∈ A \ B, g y) = (A \ B).card := by
      exact (sum_congr rfl fun y hy => if_neg (mem_sdiff.mp hy).2).trans (by simp)
    have inside : (∑ y ∈ B, g y) = B.card :=
      (sum_congr rfl fun y hy => if_pos hy).trans len
    rw [← sum_sdiff sub,one,inside,card_sdiff_add_card_eq_card sub]
  have sums : (∑ y ∈ A, g y • y) = ∑ y ∈ A, y := by
    rw [← sum_sdiff sub, ← sum_sdiff sub (f := fun z => z)]
    congr 1
    · exact sum_congr rfl fun y hy => by rw [show g y = 1 from if_neg (mem_sdiff.mp hy).2,one_smul]
    · rw [← total]
      exact sum_congr rfl fun y hy => by rw [show g y = f y from if_pos hy]
  simpa [g,hx] using hv g length sums x (sub hx)

/-- Restrict the lift to the full fibers above a stable set C. Its
first affine doubling image D is stable and maps bijectively to C. -/
private theorem lift_partial_cycle [NeZero m] {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {C : Finset (ZMod m)} (mem : foldMap m a ∈ C)
    (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) :
    ∃ (c : ZMod (2*m)) (D : Finset (ZMod (2*m))), c+c = 0 ∧
      D ⊆ A ∧ D.image (fun x => x+x-c) = D ∧ D.image (foldMap m) = C ∧
        Set.InjOn (foldMap m) ↑D := by
  let E := A.filter (fun x => foldMap m x ∈ C)
  have EA : E ⊆ A := filter_subset _ _
  have proj : E.image (foldMap m) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (covered hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  have hn : ¬ DoubleInj E := by
    have a1 : a ∈ E := mem_filter.mpr ⟨ha,mem⟩
    have a2 : a+m ∈ E := mem_filter.mpr ⟨hb,by simp [mem]⟩
    intro h
    apply half_ne_zero (m := m)
    have he : a+m = a := h a2 a1 ((foldMap_eq_iff _ _).mp (by simp))
    exact add_left_cancel (he.trans (add_zero _).symm)
  have closed : ∀ x ∈ E.image (foldMap m), x+x-0 ∈ E.image (foldMap m) := by
    rw [proj]
    intro x hx
    rw [sub_zero]
    exact cycle ▸ mem_image_of_mem (fun z => z+z) hx
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure (valid_restrict hv EA) hn closed
  let f := fun x => x+x-c
  let D := E.image f
  have de : D ⊆ E := image_subset_iff.mpr stable
  have dp : D.image (foldMap m) = C := by
    calc
      D.image (foldMap m) = (E.image (foldMap m)).image (fun x => x+x) := by
        dsimp only [D]
        rw [image_image,image_image]
        congr 1
        funext x
        simp [f,map_sub,map_add,hc]
      _ = C := by rw [proj,cycle]
  have perm : D.image f = D := by
    apply Subset.antisymm (image_mono f de)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have inD : foldMap m x ∈ D.image (foldMap m) := by
      rw [dp, ← proj]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := mem_image.mp inD
    exact mem_image.mpr ⟨y,hy,congrArg (· - c) ((foldMap_eq_iff _ _).mp he)⟩
  refine ⟨c,D,(foldMap_eq_zero_iff c).mp hc,de.trans EA,perm,dp,?_⟩
  have inj : Set.InjOn f ↑D := card_image_iff.mp (by rw [perm])
  intro x hx y hy he
  exact inj hx hy (congrArg (· - c) ((foldMap_eq_iff x y).mp he))

/-- If the split label belongs to the cycle, the stable affine lift
contains a spare opposite point. This rules out a separate involution. -/
private theorem no_split_cycle [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A)
    {a : ZMod (2*m)} (ha : a ∈ A) (hb : a+m ∈ A)
    {t : ZMod (2*m)} (ht : t ∈ A)
    (nonzero : foldMap m t ≠ 0) (order : foldMap m t + foldMap m t = 0)
    {C : Finset (ZMod m)} (outside : foldMap m t ∉ C)
    (mem : foldMap m a ∈ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (covered : C ⊆ A.image (foldMap m)) : False := by
  obtain ⟨c,D,hc,inside,stable,proj,inj⟩ := lift_partial_cycle hv ha hb mem cycle covered
  have mem' : foldMap m a ∈ D.image (foldMap m) := by rwa [proj]
  obtain ⟨y,hy,he⟩ := mem_image.mp mem'
  have alt : y+m ∈ A := by
    rcases foldMap_kernel (y-a) (by rw [map_sub,he,sub_self]) with e | e
    · rwa [sub_eq_zero.mp e]
    · rw [sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]
      exact ha
  have ye : foldMap m (y+m) = foldMap m a := by rw [map_add,map_natCast,ZMod.natCast_self,add_zero,he]
  have yout : y+m ∉ D := by
    intro yin
    have h : y+m = y := inj yin hy (ye.trans he.symm)
    exact half_ne_zero (m := m) (add_left_cancel (h.trans (add_zero _).symm))
  have tout : t ∉ D := fun h => outside (proj ▸ mem_image_of_mem (foldMap m) h)
  have diff : t ≠ y+m := fun h => outside (by rwa [h,ye])
  have card : C.card = D.card := by rw [← proj, card_image_of_injOn inj]
  exact affine_cycle_obstruction hv inside (by omega) stable hc hy alt yout ht tout diff
    (lift_nonzero_involution nonzero order)

/-- General terminality. The only hypotheses on the projected cycle
are closure under doubling as a permutation and cardinality at least
three. Neither the binary modulus nor an upper bound is needed. -/
private theorem cycle_involution_terminal [NeZero m]
    {A : Finset (ZMod (2*m))} (hv : Valid A) (hn : ¬ DoubleInj A)
    {t : ZMod m} (nonzero : t ≠ 0) (order : t+t = 0)
    {C : Finset (ZMod m)} (outside : t ∉ C)
    (size : 3 ≤ C.card) (cycle : C.image (fun x => x+x) = C)
    (proj : A.image (foldMap m) = insert t C) : False := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  have covered : C ⊆ A.image (foldMap m) := by rw [proj]; exact subset_insert _ _
  have inBase : foldMap m a ∈ insert t C := proj ▸ mem_image_of_mem _ ha
  rcases mem_insert.mp inBase with e | e
  · subst t
    exact no_split_involution hv ha hb nonzero order outside size cycle covered
  · have tin : t ∈ A.image (foldMap m) := by rw [proj]; exact mem_insert_self _ _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp tin
    exact no_split_cycle hv ha hb hu nonzero order outside e size cycle covered
end Research.Modulus
end

section
/-
A doubling-stable subset supplies arbitrarily long payments for
each of its labels, with a repetition at every length above one.
Masks omitting at least one such label are therefore shortest and
unique among all words of at most the same length.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {x : ZMod N}

private structure Stable (A C : Finset (ZMod N)) : Prop where
  valid : Valid A
  sub : C ⊆ A
  cycle : C.image (fun x => x+x) = C

private theorem Stable.closed (h : Stable A C) (hx : x ∈ C) : x+x ∈ C :=
  h.cycle ▸ mem_image_of_mem (fun z => z+z) hx

private theorem Stable.zero_sum (h : Stable A C) : C.val.sum = 0 := by
  have e := affine_cycle_sum (c := 0) (D := C) (by simpa using h.cycle)
  simpa only [smul_zero] using e

private theorem Stable.payment (h : Stable A C) (hx : x ∈ C) (k : ℕ) :
    ∃ w : Multiset (ZMod N), (∀ y ∈ w, y ∈ C) ∧ w.card = k+1 ∧ w.sum = x ∧
      (k = 0 → w = {x}) ∧ (0 < k → ¬ w.Nodup) := by
  induction k generalizing x with
  | zero => exact ⟨{x},by simpa,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ C.image (fun z => z+z) by rwa [h.cycle])
    obtain ⟨w,inside,len,sum,one,many⟩ := ih hy
    refine ⟨y ::ₘ w,?_,by rw [Multiset.card_cons,len],by rw [Multiset.sum_cons,sum],by simp,?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact inside z hz
    · intro _ nd
      obtain ⟨absent,distinct⟩ := Multiset.nodup_cons.mp nd
      by_cases zero : k = 0
      · exact absent (by rw [one zero]; simp)
      · exact many (by omega) distinct

private def kept (A C : Finset (ZMod N)) : Finset (Cube A) :=
  univ.filter (fun S => ¬ C ⊆ S.val)

private def target (S : Cube A) : ZMod N := S.val.val.sum

variable {S T : Cube A}

private theorem mem_kept : S ∈ kept A C ↔ ¬ C ⊆ S.val := by simp [kept]

private theorem kept_down (hs : S ∈ kept A C) (less : T.val ⊆ S.val) : T ∈ kept A C :=
  mem_kept.mpr (fun sub => mem_kept.mp hs (sub.trans less))

private theorem Stable.unique (h : Stable A C) (hs : S ∈ kept A C)
    {w : Multiset (ZMod N)} (inside : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ S.val.card) (sum : w.sum = target S) : w = S.val.val := by
  obtain ⟨z,hz,miss⟩ := not_subset.mp (mem_kept.mp hs)
  let k := S.val.card - w.card
  obtain ⟨v,pay,n,total,one,repeated⟩ := h.payment hz k
  let old := z ::ₘ S.val.val
  have nd : old.Nodup := Multiset.nodup_cons.mpr ⟨miss,S.val.nodup⟩
  have sub : old ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.sub hz
    · exact Deletion.subset S hx
  have support : ∀ x ∈ v+w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact h.sub (pay x hx)
    · exact inside x hx
  have eq := subword_eq_of_valid h.valid sub support
    (by rw [Multiset.card_add,n,Multiset.card_cons,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,sum,total,Multiset.sum_cons]; rfl)
  have zero : k = 0 := by
    by_contra! big
    have nd' : (v+w).Nodup := eq.symm ▸ nd
    exact repeated (by omega) (Multiset.nodup_add.mp nd').1
  rw [one zero,Multiset.singleton_add] at eq
  exact (Multiset.cons_inj_right z).mp eq

private theorem Stable.inj (h : Stable A C) : Set.InjOn (target (A := A)) ↑(kept A C) := by
  intro S hs T ht eq
  apply Subtype.ext
  apply Finset.val_inj.mp
  rcases le_total S.val.card T.val.card with le | le
  · exact h.unique ht (fun _ hx => Deletion.subset S hx) le eq
  · exact (h.unique hs (fun _ hx => Deletion.subset T hx) le eq.symm).symm

/-- At most one mask per exterior restriction contains the whole
stable set. A stable part of size four is sufficient for the bound. -/
private theorem kept_count (sub : C ⊆ A) (large : 4 ≤ C.card) :
    15 * 2^A.card ≤ 16 * (kept A C).card := by
  let bad := (univ : Finset (Cube A)) \ kept A C
  have full (S : Cube A) (hs : S ∈ bad) : C ⊆ S.val := by
    exact not_not.mp (fun h => (mem_sdiff.mp hs).2 (mem_kept.mpr h))
  have small : bad.card ≤ (A \ C).powerset.card := by
    apply card_le_card_of_injOn (fun S => S.val \ C)
    · intro S _
      exact mem_powerset.mpr (sdiff_subset_sdiff (Deletion.subset S) (Subset.refl _))
    intro S hs T ht eq
    dsimp only at eq
    exact Subtype.ext (by
      rw [← sdiff_union_of_subset (full _ hs),← sdiff_union_of_subset (full _ ht),eq])
  rw [card_powerset] at small
  have b : 16 * bad.card ≤ 2^A.card := by
    rw [← card_sdiff_add_card_eq_card sub,pow_add,mul_comm (2^(A\C).card)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) large) small
  have partition := card_sdiff_add_card_eq_card (subset_univ (kept A C))
  rw [card_univ,Fintype.card_coe,card_powerset] at partition
  change bad.card + (kept A C).card = 2^A.card at partition
  omega

end Research.Modulus.Orbit
end

section
/-
A shortest-length potential truncated at the board size. This works
on the entire ambient group including elements not generated by A,
so no auxiliary subgroup or reachability assumption is needed.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {x b : ZMod N} {S : Cube A}

private def AtLength (A : Finset (ZMod N)) (x : ZMod N) (k : ℕ) : Prop :=
  k = A.card ∨ ∃ w : Multiset (ZMod N),
    (∀ y ∈ w, y ∈ A) ∧ w.card = k ∧ w.sum = x

private theorem at_cap (A : Finset (ZMod N)) (x : ZMod N) : ∃ k, AtLength A x k :=
  ⟨A.card,Or.inl rfl⟩

private noncomputable def distance (A : Finset (ZMod N)) (x : ZMod N) : ℕ := by
  classical
  exact Nat.find (at_cap A x)

private theorem distance_spec (A : Finset (ZMod N)) (x : ZMod N) : AtLength A x (distance A x) := by
  classical
  exact Nat.find_spec (at_cap A x)

private theorem distance_le {k : ℕ} (h : AtLength A x k) : distance A x ≤ k := by
  classical
  exact Nat.find_min' (at_cap A x) h

private theorem Stable.distance_eq (h : Stable A C) (hs : S ∈ kept A C) :
    distance A (target S) = S.val.card := by
  apply le_antisymm
  · exact distance_le (Or.inr ⟨S.val.val,fun _ hx => Deletion.subset S hx,rfl,rfl⟩)
  · rcases distance_spec A (target S) with e | ⟨w,inside,len,sum⟩
    · rw [e]
      exact card_le_card (Deletion.subset S)
    · by_contra! less
      have eq := h.unique hs inside (by omega) sum
      rw [eq,card_val] at len
      omega

/-- Two extra copies of a label suffice to realize this translation. -/
private theorem distance_double (hb : b ∈ A) (x : ZMod N) :
    distance A (x+(b+b)) ≤ distance A x + 2 := by
  rcases distance_spec A x with top | ⟨w,inside,len,sum⟩
  · have le : distance A (x+(b+b)) ≤ A.card := distance_le (Or.inl rfl)
    omega
  · apply distance_le
    right
    refine ⟨b ::ₘ b ::ₘ w,?_,by simp [len],?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hb
      exact inside y hy
    · rw [Multiset.sum_cons,Multiset.sum_cons,sum]
      abel

private noncomputable def increment (A : Finset (ZMod N)) (b x : ZMod N) : ℤ :=
  (distance A (x+(b+b)) : ℤ) - distance A x

private theorem increment_le (hb : b ∈ A) (x : ZMod N) : increment A b x ≤ 2 := by
  have := distance_double hb x
  unfold increment
  omega

variable [NeZero N]

private theorem increment_sum (A : Finset (ZMod N)) (b : ZMod N) : ∑ x, increment A b x = 0 := by
  unfold increment
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (b+b)) (fun x => (distance A x : ℤ)))

/-- The total downward drift over a partial translation is controlled
by the number of ambient points left outside its domain. -/
private theorem partial_drift (hb : b ∈ A) (B : Finset (ZMod N)) :
    -2 * ((N : ℤ) - B.card) ≤ ∑ x ∈ B, increment A b x := by
  have full := sum_sdiff (f := increment A b) (subset_univ B)
  rw [increment_sum] at full
  have bound := sum_le_card_nsmul (univ \ B) (increment A b) 2
    (fun x _ => increment_le hb x)
  rw [nsmul_eq_mul,card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card] at bound
  have sub := card_le_card (subset_univ B)
  rw [card_univ,ZMod.card] at sub
  rw [Nat.cast_sub sub] at bound
  linarith

end Research.Modulus.Orbit
end

section
/-
Two moves with equal displacement cannot swap the private indices
and have identical remaining additions and deletions. A nonzero
involution in the ambient group is harmless because doubling need
only be injective on the original labels.
-/

namespace Research.Modulus.Deletion
open Finset

variable {N : ℕ} {A E : Finset (ZMod N)}
    {f : Cube E → Cube E} {R S T U : Cube E} {i j k : ZMod N}

private theorem difference (f : Cube E → Cube E) (S : Cube E) :
    (added f S).val.sum - (removed f S).val.sum =
      (f S).val.val.sum - S.val.val.sum := by
  have as_sum (F : Finset (ZMod N)) : F.val.sum = ∑ x ∈ F, x := by
    change F.val.sum = (F.val.map id).sum
    rw [Multiset.map_id]
  rw [as_sum,as_sum,as_sum,as_sum]
  exact sum_sdiff_sub_sum_sdiff

private theorem Sends.added_other (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hj : j ∈ (f S).val) : j ∈ added f S := mem_sdiff.mpr ⟨hj,h.other h' ne⟩

private theorem fixed_sum {M L : Finset (ZMod N)} (hi : i ∈ M) (out : i ∉ L)
    (sub : L ⊆ M) (cap : M.card ≤ L.card + 1) :
    M.val.sum = i + L.val.sum := by
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rwa [card_insert_of_notMem out])
  rw [← eq,insert_val_of_notMem out,Multiset.sum_cons]

/-- A common residual part in both directions forces equal doubles. -/
private theorem no_common_swap (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (L K : Finset (ZMod N))
    (il : i ∉ L) (jl : j ∉ L) (ik : i ∉ K) (jk : j ∉ K)
    (sl : L ⊆ removed f S) (tl : L ⊆ removed f T)
    (sk : K ⊆ added f S) (tk : K ⊆ added f T)
    (ps : p f S ≤ L.card + 1) (pt : p f T ≤ L.card + 1)
    (qs : (added f S).card ≤ K.card + 1) (qt : (added f T).card ≤ K.card + 1) : False := by
  rw [← difference,← difference,
    fixed_sum (h.added_other h' ne si) jk sk qs,fixed_sum h.deleted il sl ps,
    fixed_sum (h'.added_other h ne.symm tj) ik tk qt,fixed_sum h'.deleted jl tl pt] at same
  apply h.ne h' ne
  apply inj (outside h.mem) (outside h'.mem)
  change i+i = j+j
  linear_combination -same

/-- Two singleton-deletion siblings cannot swap their labels and add
just one further common sibling index. This is also the exceptional
case for gain-one translations in a cycle. -/
private theorem no_common_third (inj : DoubleInj A) (outside : E ⊆ A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (same : (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum)
    (si : j ∈ (f S).val) (tj : i ∈ (f T).val)
    (sk : k ∈ (f S).val) (tk : k ∈ (f T).val)
    (ps : p f S ≤ 1) (pt : p f T ≤ 1)
    (qs : (added f S).card ≤ 2) (qt : (added f T).card ≤ 2) : False := by
  apply no_common_swap inj outside h h' st same si tj ∅ {k}
    (by simp) (by simp) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (empty_subset _) (empty_subset _)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simpa) (by simpa) (by simpa) (by simpa)

end Research.Modulus.Deletion
end

section
/-
Partial translation by the double of a label outside the board and
away from zero. Only its restriction to D has any prescribed action.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b i j : ZMod N} {S T R : Cube A}
    {D : Finset (Cube A)} {f : Cube A → Cube A}

private structure Returns (A C : Finset (ZMod N)) (b : ZMod N)
    (D : Finset (Cube A)) (f : Cube A → Cube A) : Prop extends Stable A C where
  label : b ∈ A
  absent : b+b ∉ A
  nonzero : b+b ≠ 0
  before : D ⊆ kept A C
  after : ∀ S ∈ D, f S ∈ kept A C
  step : ∀ S ∈ D, target (f S) = target S + (b+b)
  holes : (kept A C \ D).card + (kept A C).card ≤ N

private theorem Stable.returns [NeZero N] (h : Stable A C)
    (label : b ∈ A) (absent : b+b ∉ A) (nz : b+b ≠ 0) :
    ∃ (D : Finset (Cube A)) (f : Cube A → Cube A), Returns A C b D f := by
  classical
  let K := kept A C
  let B := K.image target
  let shift (S : Cube A) := target S + (b+b)
  let D := K.filter fun S => shift S ∈ B
  have before : D ⊆ K := filter_subset _ _
  have ok : ∀ S ∈ D, ∃ T ∈ K, target T = shift S :=
    fun _ hs => mem_image.mp (mem_filter.mp hs).2
  have : Nonempty (Cube A) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  choose! f after step using ok
  refine ⟨D,f,h,label,absent,nz,before,after,step,?_⟩
  have count : (K \ D).card ≤ (univ \ B).card := by
    apply card_le_card_of_injOn shift
    · intro S hs
      obtain ⟨old,no⟩ := mem_sdiff.mp hs
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (mem_filter.mpr ⟨old,e⟩)⟩
    · intro S hs T ht eq
      exact h.inj (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1 (add_right_cancel eq)
  have size : B.card = K.card := card_image_of_injOn h.inj
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,ZMod.card,size] at total
  exact (Nat.add_le_add_right count K.card).trans total.le

private theorem Returns.delta (t : Returns A C b D f) (hs : S ∈ D) :
    (f S).val.val.sum - S.val.val.sum = b+b := by
  change target (f S) - target S = b+b
  rw [t.step S hs]
  abel

private theorem Returns.gain_le (t : Returns A C b D f) (hs : S ∈ D) :
    gain f S ≤ 1 := by
  by_contra! h
  unfold gain at h
  let w := b ::ₘ b ::ₘ S.val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    simp only [w,Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact t.label
    · exact t.label
    · exact Deletion.subset S hx
  have eq := t.unique (t.after S hs) inside
    (by simp only [w,Multiset.card_cons,card_val]; omega)
    (by rw [t.step S hs]; unfold w target; rw [Multiset.sum_cons,Multiset.sum_cons]; abel)
  have nd : w.Nodup := eq.symm ▸ (f S).val.nodup
  simp [w] at nd

private theorem Returns.pos (t : Returns A C b D f) (hs : S ∈ D) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  have le := t.gain_le hs
  have delta := (difference f S).trans (t.delta hs)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  by_cases zero : (added f S).card = 0
  · rw [card_eq_zero.mp zero,empty_val,Multiset.sum_zero] at delta
    exact t.nonzero delta.symm
  obtain ⟨x,e⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
  have mem : x ∈ A := Deletion.subset (f S)
    (mem_sdiff.mp (show x ∈ added f S by rw [e]; simp)).1
  have eq : x = b+b := by simpa [e] using delta
  exact t.absent (eq ▸ mem)

private theorem Returns.receiver_kept (t : Returns A C b D f) (hs : S ∈ D)
    (h : Sends f R S i) : R ∈ kept A C := by
  apply kept_down (t.before hs)
  rw [h.source]
  exact subset_insert _ _

/-- A defined receiver must move to strictly higher gain. -/
private theorem Returns.receiver_higher (t : Returns A C b D f) (hs : S ∈ D)
    (hr : R ∈ D) (h : Sends f R S i) : gain f S < gain f R := by
  by_contra! le
  let w := i ::ₘ (f R).val.val
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset (f R) hx
  have len : w.card ≤ (f S).val.card := by
    unfold gain at le
    rw [h.size] at le
    simp only [w,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = target (f S) := by
    rw [t.step S hs,show w.sum = i + target (f R) from Multiset.sum_cons ..,t.step R hr]
    unfold target
    rw [h.eq,Multiset.sum_cons]
    abel
  have eq := t.unique (t.after S hs) inside len sum
  exact h.absent (show i ∈ (f S).val.val by rw [← eq]; exact Multiset.mem_cons_self ..)

/-- Both gain and displacement agree. An extra sibling index is
therefore forced by the equal-length word comparison, regardless
of whether the enlarged mask is kept. -/
private theorem Returns.sibling (t : Returns A C b D f)
    (hs : S ∈ D) (ht : T ∈ D) (h : Sends f R S i) (h' : Sends f R T j)
    (ne : S ≠ T) (same : gain f S = gain f T) : j ∈ (f S).val := by
  by_contra no
  let v := j ::ₘ (f S).val.val
  let w := i ::ₘ (f T).val.val
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨no,(f S).val.nodup⟩)).mpr
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h'.mem
    · exact Deletion.subset _ hx
  have inside : ∀ x ∈ w, x ∈ A := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact h.mem
    · exact Deletion.subset _ hx
  have len : w.card = v.card := by
    unfold gain at same
    rw [h.size,h'.size] at same
    simp only [w,v,Multiset.card_cons,card_val]
    omega
  have sum : w.sum = v.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons]
    change i + target (f T) = j + target (f S)
    rw [t.step T ht,t.step S hs]
    unfold target
    rw [h.eq,h'.eq,Multiset.sum_cons,Multiset.sum_cons]
    abel
  have eq := subword_eq_of_valid t.valid sub inside len sum
  have mem : i ∈ v := by rw [← eq]; exact Multiset.mem_cons_self ..
  exact h.absent ((Multiset.mem_cons.mp mem).resolve_left (h.ne h' ne))

private theorem Returns.drift [NeZero N] (t : Returns A C b D f) :
    -2 * ((N : ℤ)-D.card) ≤ ∑ S ∈ D, gain f S := by
  have inj := t.inj.mono (show (↑D : Set (Cube A)) ⊆ ↑(kept A C) from fun _ hs => t.before hs)
  have le := partial_drift t.label (D.image target)
  rw [sum_image inj,card_image_of_injOn inj] at le
  apply le.trans
  apply le_of_eq
  apply sum_congr rfl
  intro S hs
  rw [increment,← t.step S hs,t.distance_eq (t.after _ hs),t.distance_eq (t.before hs)]
  rfl

end Research.Modulus.Orbit
end

section
/-
The four-coin payment and its interface with arbitrary exterior
words. All arithmetic coordinates are integral, so negative gains
and actual group torsion are kept separate.
-/

namespace Research.Modulus
open Finset

/-- Two equivalent decompositions into core and exterior words
agree in both parts if the first word was squarefree. -/
private theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

namespace Path

private abbrev Step := ℤ × ℤ

/-- The minimum uses all possible eights, then the low three bits. -/
private def Pay (v t : ℤ) : Prop :=
  0 ≤ t ∧ t ≤ v ∧ v/8 + v%2 + (v/2)%2 + (v/4)%2 ≤ t

private instance (v t : ℤ) : Decidable (Pay v t) := by unfold Pay; infer_instance

/-- The displacement in the unadjusted exterior sum. -/
private def value (a : Step) := a.1 + a.2

private def Test (a b : Step) : Prop := Pay (15 + value a - value b) (4 + a.2 - b.2)

private instance (a b : Step) : Decidable (Test a b) := by unfold Test; infer_instance

private theorem test_self (a : Step) : Test a a := by
  unfold Test
  rw [add_sub_cancel_right,add_sub_cancel_right]
  decide

/-- First split eights, then fours, then twos. This realizes every
permitted intermediate length with explicit counts. -/
private theorem pay_counts {v t : ℤ} (pay : Pay v t) :
    ∃ a b c e : ℕ, (a : ℤ) + 2*b + 4*c + 8*e = v ∧
      (a : ℤ) + b + c + e = t := by
  unfold Pay at pay
  let q := v/8
  let b₀ := v%2
  let b₁ := (v/2)%2
  let b₂ := (v/4)%2
  let r := t-(q+b₀+b₁+b₂)
  let u := min q r
  let z := min (b₂+2*u) (r-u)
  let w := r-u-z
  have hu : 0 ≤ u ∧ u ≤ q := by unfold u r b₀ b₁ b₂ q; omega
  have hz : 0 ≤ z ∧ z ≤ b₂+2*u := by
    have := min_le_right q r
    unfold z
    have : 0 ≤ b₂ := by unfold b₂; omega
    omega
  have hw : 0 ≤ w ∧ w ≤ b₁+2*z := by unfold w z u r b₀ b₁ b₂ q; omega
  refine ⟨(b₀+2*w).toNat,(b₁+2*z-w).toNat,(b₂+2*u-z).toNat,(q-u).toNat,?_⟩
  have nn : 0 ≤ b₀ := by unfold b₀; omega
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  constructor
  · have isv : b₀+2*b₁+4*b₂+8*q = v := by unfold b₀ b₁ b₂ q; omega
    omega
  · unfold w r
    omega

/-- Each impossible pair of direct tests enforces the lower gap
and slope constraints, without any ambient size bound. -/
private theorem slope {a : Step} (pos : 0 < a.1) (fwd : ¬ Test a 0) (rev : ¬ Test 0 a) :
    12 ≤ a.1 ∧ 7*a.2 < a.1 := by
  simp only [Test,Pay,value,Prod.fst_zero,Prod.snd_zero] at fwd rev
  omega

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

private structure Core (A E : Finset (ZMod N)) (g : ZMod N) : Prop where
  valid : Valid A
  nd : [g,2*g,4*g,8*g].Nodup
  inside : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A
  exterior : E ⊆ A
  outside : ∀ x ∈ [g,2*g,4*g,8*g], x ∉ E

/-- If a payment exists, validity recovers both the original word
and the exact integer type. Equality modulo the order of g alone
would not be enough. -/
private theorem Core.compare (h : Core A E g)
    {a b : Step} {U V : Multiset (ZMod N)}
    (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E) (sq : U.Nodup)
    (length : (U.card : ℤ) - V.card = a.2 - b.2)
    (sum : U.sum - V.sum = (value a - value b) • g) (can : Test a b) :
    a = b ∧ V = U := by
  obtain ⟨x,y,z,w,amt,cost⟩ := pay_counts can
  let C : Multiset (ZMod N) := ↑[g,2*g,4*g,8*g]
  let D := Multiset.replicate x g + Multiset.replicate y (2*g) +
    Multiset.replicate z (4*g) + Multiset.replicate w (8*g)
  have paid : ∀ t ∈ D, t ∈ C := by
    intro t ht
    simp only [D,Multiset.mem_add] at ht
    rcases ht with ((hx|hx)|hx)|hx <;> rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (15 + value a - value b) • g := by
    rw [← amt]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have cs : C.sum = (15 : ℤ) • g := by
    simp [C,zsmul_eq_mul]
    ring
  have total : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs,sub_smul,add_smul]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨same,eq⟩ := exterior_word_unique h.valid h.exterior
    (C := C) (D := D) (U := U) (V := V)
    (fun t ht => h.inside t (Multiset.mem_coe.mp ht))
    (fun t ht => h.outside t (Multiset.mem_coe.mp ht))
    paid old new (Multiset.coe_nodup.mpr h.nd) sq len total
  have one (t : ZMod N) (ht : t ∈ C) : D.count t = 1 := by
    rw [same]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr h.nd) ht
  have hx := one g (by simp [C])
  have hy := one (2*g) (by simp [C])
  have hz := one (4*g) (by simp [C])
  have hw := one (8*g) (by simp [C])
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨n12,n14,n18,_⟩,⟨n24,n28,_⟩,⟨n48,_⟩,_⟩ := nd
  simp [D,Multiset.count_replicate,n12,n14,n18,n24,n28,n48,
    Ne.symm n12,Ne.symm n14,Ne.symm n18,Ne.symm n24,Ne.symm n28,Ne.symm n48] at hx hy hz hw
  refine ⟨Prod.ext ?_ ?_,eq⟩ <;> unfold value at amt <;> omega

end Path
end Research.Modulus
end

section
/-
Direct and shared-receiver tests for the four-label core. The joint
test is proved with actual multiset subtraction after a coordinatewise
nonnegativity check.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j : ZMod N}

private structure Moves (A E : Finset (ZMod N)) (g : ZMod N)
    (f : Cube E → Cube E) (r : Cube E → Step) : Prop extends Core A E g where
  positive : ∀ S, 0 < (r S).1
  change : ∀ S, gain f S = (r S).2
  step : ∀ S, (f S).val.val.sum - S.val.val.sum = value (r S) • g

variable {f : Cube E → Cube E} {r : Cube E → Step} {R S T : Cube E}

private theorem cube_inside (S : Cube E) : ∀ x ∈ S.val.val, x ∈ E :=
  fun _ hx => Deletion.subset S hx

private def Feasible (a : Step) : Prop :=
  12 ≤ a.1 ∧ 7*a.2 < a.1 ∧ ¬ Test a 0 ∧ ¬ Test 0 a

private instance (a : Step) : Decidable (Feasible a) := by unfold Feasible; infer_instance

/-- Direct comparison in both directions. -/
private theorem Moves.feasible (m : Moves A E g f r) (S : Cube E) : Feasible (r S) := by
  have pos := m.positive S
  have fwd : ¬ Test (r S) 0 := by
    intro test
    have e := m.compare (cube_inside (f S)) (cube_inside S) (f S).val.nodup
      (by simpa [gain] using m.change S) (by simpa [value] using m.step S) test
    rw [e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  have rev : ¬ Test 0 (r S) := by
    intro test
    have e := m.compare (cube_inside S) (cube_inside (f S)) S.val.nodup
      (by have := m.change S; simp only [gain] at this; simp; omega)
      (by rw [show value 0 = 0 by rfl,zero_sub,neg_smul,←m.step S,neg_sub]) test
    rw [← e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  exact ⟨(slope pos fwd rev).1,(slope pos fwd rev).2,fwd,rev⟩

private theorem Sends_source (h : Sends f R S i) :
    S.val.val = R.val.val + {i} := by rw [h.eq,add_comm,Multiset.singleton_add]

/-- Adjoining extra letters to put both sources over the same
word makes the displacements subtract exactly. Only the first
target is required to be squarefree. -/
private theorem Moves.compare_moves (m : Moves A E g f r)
    {I J : Multiset (ZMod N)}
    (hi : ∀ x ∈ I, x ∈ E) (hj : ∀ x ∈ J, x ∈ E)
    (source : S.val.val + I = T.val.val + J)
    (sq : ((f S).val.val + I).Nodup) (test : Test (r S) (r T)) :
    (f T).val.val + J = (f S).val.val + I := by
  have inside {W : Cube E} {K : Multiset (ZMod N)} (h : ∀ x ∈ K, x ∈ E) :
      ∀ x ∈ W.val.val + K, x ∈ E := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a | a
    · exact cube_inside W x a
    · exact h x a
  refine (m.compare (inside hi) (inside hj) sq ?_ ?_ test).2
  · have card := congrArg Multiset.card source
    have cs := m.change S
    have ct := m.change T
    simp only [gain,Multiset.card_add,Finset.card_val] at card cs ct ⊢
    omega
  · have total := congrArg Multiset.sum source
    rw [Multiset.sum_add,Multiset.sum_add] at total
    rw [Multiset.sum_add,Multiset.sum_add,sub_smul]
    linear_combination m.step S - m.step T + total

/-- First directed receiver comparison. -/
private theorem Moves.receiver (m : Moves A E g f r) (h : Sends f R S i) :
    ¬ Test (r S) (r R) := by
  intro test
  have eq := m.compare_moves (I := 0) (J := {i}) (S := S) (T := R)
    (by simp) (by simpa using h.mem) (by rw [add_zero,Sends_source h])
    (by rw [add_zero]; exact (f S).val.nodup) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [← eq]; simp
  exact h.absent (by simpa using mem)

/-- A reverse test forces the receiver to gain the deleted index. -/
private theorem Moves.receiver_adds (m : Moves A E g f r) (h : Sends f R S i)
    (test : Test (r R) (r S)) : i ∈ (f R).val := by
  by_contra absent
  have eq := m.compare_moves (I := {i}) (J := 0) (S := R) (T := S)
    (by simpa using h.mem) (by simp) (by rw [add_zero,Sends_source h])
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f R).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [eq]; simp
  exact h.absent (by simpa using mem)

/-- Directed sibling comparison. -/
private theorem Moves.sibling (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Test (r S) (r T)) : j ∈ (f S).val := by
  by_contra absent
  have eq := m.compare_moves (I := {j}) (J := {i}) (S := S) (T := T)
    (by simpa using h'.mem) (by simpa using h.mem)
    (by rw [Sends_source h,Sends_source h']; abel)
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f S).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + ({j} : Multiset (ZMod N)) := by rw [← eq]; simp
  simp [h.absent,h.ne h' ne] at mem

/-- The arithmetic condition for the two simultaneous moves. -/
private def Joint (a b t : Step) : Prop :=
  Test a b ∧ Test b a ∧ t ≠ a+b ∧ Test t (a+b)

private instance (a b t : Step) : Decidable (Joint a b t) := by unfold Joint; infer_instance

private theorem count_val (U : Finset (ZMod N)) (x : ZMod N) :
    U.val.count x = if x ∈ U then 1 else 0 := by
  split
  · exact Multiset.count_eq_one_of_mem U.nodup (by assumption)
  · exact Multiset.count_eq_zero_of_notMem (by assumption)

/-- A missing triple intersection makes both moves applicable to
the full exterior word when the receiver move is reversed. -/
private theorem sibling_payment (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (ij : j ∈ (f S).val) (ji : i ∈ (f T).val)
    (miss : ¬ ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val) :
    S.val.val + T.val.val + (f R).val.val ≤
      E.val + (f S).val.val + (f T).val.val + R.val.val := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,count_val]
  by_cases xe : x ∈ E
  · by_cases xr : x ∈ R.val
    · have xs : x ∈ S.val := h.source.symm ▸ mem_insert_of_mem xr
      have xt : x ∈ T.val := h'.source.symm ▸ mem_insert_of_mem xr
      have covered : x ∈ (f R).val → x ∈ (f S).val ∨ x ∈ (f T).val := by
        intro hx
        by_contra! rem
        exact miss ⟨x,xr,hx,rem⟩
      simp only [if_pos xe,if_pos xr,if_pos xs,if_pos xt]
      split_ifs <;> first | omega | grind
    · by_cases xi : x = i
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h.idx,if_neg (h'.other h ne.symm),if_pos ji]
        split_ifs <;> omega
      by_cases xj : x = j
      · subst x
        simp only [if_pos xe,if_neg xr,if_pos h'.idx,if_neg (h.other h' ne),if_pos ij]
        split_ifs <;> omega
      simp only [h.source,h'.source,mem_insert,xi,xj,xr,or_self,if_false,if_pos xe]
      split_ifs <;> omega
  · have no (Z : Cube E) : x ∉ Z.val := fun hx => xe (Deletion.subset Z hx)
    simp [no,xe]

/-- Joint payment forces a common extra deletion in the receiver. -/
private theorem Moves.joint (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Joint (r S) (r T) (r R)) :
    ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val := by
  by_contra miss
  obtain ⟨a,b,c,t⟩ := test
  have le := sibling_payment h h' ne (m.sibling h h' ne a) (m.sibling h' h ne.symm b) miss
  let L := S.val.val + T.val.val + (f R).val.val
  let H := E.val + (f S).val.val + (f T).val.val + R.val.val
  let V := H-L
  have eq : V + L = H := Multiset.sub_add_cancel le
  have old : ∀ x ∈ E.val, x ∈ E := fun _ hx => hx
  have new : ∀ x ∈ V, x ∈ E := by
    intro x hx
    have mem : x ∈ H := Multiset.mem_of_le (Multiset.sub_le_self ..) hx
    simp only [H,Multiset.mem_add] at mem
    rcases mem with ((hx|hx)|hx)|hx
    · exact hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
  apply c
  refine (m.compare old new E.nodup ?_ ?_ t).1
  · have length := congrArg Multiset.card eq
    have cs := m.change S
    have ct := m.change T
    have cr := m.change R
    simp only [H,L,Multiset.card_add,Finset.card_val,gain,Prod.snd_add] at length cs ct cr ⊢
    omega
  · have total := congrArg Multiset.sum eq
    simp only [H,L,Multiset.sum_add] at total
    have add : value (r S + r T) = value (r S) + value (r T) := by
      simp only [value,Prod.fst_add,Prod.snd_add]
      ring
    rw [add,sub_smul,add_smul]
    linear_combination m.step R - m.step S - m.step T - total
end Research.Modulus.Path
end

section
/-
Scalar part of the four-label transfer. A family of size at least
four is handled by aggregate estimates. Families of size two and
three are ordered with a largest deletion count first. This leaves
only a finite system of arithmetic tests on the move types.
-/

namespace Research.Modulus.Path

private def low : Step := (13,-1)
private def red : Step := (12,0)
private def high : Step := (15,1)

private def primary : List Step := [(12,-1),red,low,(14,0),(15,0),high]

private def weight (a : Step) : ℕ :=
  if a = red then 5 else if a = high then 4 else
  if a = (12,-1) ∨ a = (14,0) then 2 else if a = low ∨ a = (15,0) then 1 else 0

private def Secondary (a : Step) : Prop := a = (26,2) ∨ a = (29,3)

private instance (a : Step) : Decidable (Secondary a) := by unfold Secondary; infer_instance

private def cost (a : Step) := a.1 - 16 - 2*a.2

/-- At cost 16 and above reserve five units for secondary receipts. -/
private def allowance (a : Step) : ℤ := cost a + weight a - if 16 ≤ cost a then 5 else 0

private def boost (a : Step) (k : ℕ) : ℕ :=
  if Secondary a ∧ a.2 < k then 1 else 0

private def budget (a : Step) (k : ℕ) : ℚ := (allowance a : ℚ) + boost a k

private def largeCap (a : Step) : ℕ := if a = low then 1 else if a = high then 8 else 7

private def hit (a b : Step) : ℤ := if Test a b then 1 else 0

/-- Directed tests count additions, and a joint test gives an extra
deletion. For the distinguished first sibling we can use the stronger
equal-type bound when both siblings have type (12,0). -/
private def denTwo (first : Bool) (t a b : Step) : ℕ :=
  max (if Joint a b t ∨ (first = true ∧ a = red ∧ b = red) then 2 else 1)
      (hit a b - a.2).toNat

/-- The extra three-way saving is used only for the first sibling
and only on homogeneous triples. -/
private def special (first : Bool) (t a b c : Step) : ℕ :=
  if first = true ∧ a = red ∧ b = red ∧ c = red ∧ Joint a b t then 3 else
  if first = true ∧ a = high ∧ b = high ∧ c = high then 2 else 1

private def denThree (first : Bool) (t a b c : Step) : ℕ :=
  max (special first t a b c)
    (max (if Joint a b t ∨ Joint a c t then 2 else 1)
      (hit a b + hit a c - a.2).toNat)

private def fee (a : Step) (p : ℕ) : ℚ := (weight a : ℚ) / p

private def billTwo (t a b : Step) : ℚ :=
  fee a (denTwo true t a b) + fee b (denTwo false t b a)

private def billThree (t a b c : Step) : ℚ :=
  fee a (denThree true t a b c) + fee b (denThree false t b a c) +
    fee c (denThree false t c a b)

/-- A finite family of inequalities. All orders of the first,
second and third types are considered, including repetitions. -/
private def Fits (t : Step) : Prop :=
  0 ≤ allowance t ∧
  ∀ a ∈ primary, ¬ Test a t →
    (weight a : ℚ) ≤ budget t 1 ∧ (largeCap a : ℚ) ≤ budget t 4 ∧
      ∀ b ∈ primary, ¬ Test b t →
        billTwo t a b ≤ budget t 2 ∧
        ∀ c ∈ primary, ¬ Test c t → billThree t a b c ≤ budget t 3

private instance (t : Step) : Decidable (Fits t) := by unfold Fits; infer_instance

private def PrimaryFacts (a : Step) : Prop :=
  weight a ≤ 5 ∧ largeCap a ≤ 8 ∧
  (a = high ∨ a.2 ≤ 0) ∧
  (a = low ∨ ∀ b ∈ primary, Test a b) ∧
  (a.2 < 0 ∨ a = high ∨ a = red ∨ a = (14,0) ∨ a = (15,0))

private instance (a : Step) : Decidable (PrimaryFacts a) := by unfold PrimaryFacts; infer_instance

private theorem primary_facts : ∀ a ∈ primary, PrimaryFacts a := by decide +kernel

private theorem secondary_pair {a b : Step} (ha : Secondary a) (hb : Secondary b) : Test a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem secondary_forces {t : Step} (ht : Secondary t) :
    ∀ a ∈ primary, ¬ Test a t → Test t a := by
  rcases ht with rfl | rfl <;> decide +kernel

private theorem weight_off {a : Step} (h : a ∉ primary) : weight a = 0 := by
  simp [primary] at h
  simp [weight,h]

private theorem fee_le_weight {a : Step} {p : ℕ} (h : 0 < p) : fee a p ≤ (weight a : ℚ) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  exact div_le_self (by positivity) hp

private theorem denTwo_pos (first : Bool) (t a b : Step) : 0 < denTwo first t a b := by
  unfold denTwo
  split <;> omega

private theorem denThree_pos (first : Bool) (t a b c : Step) : 0 < denThree first t a b c := by
  unfold denThree
  split <;> omega

private theorem budget_mono (a : Step) {k l : ℕ} (h : k ≤ l) : budget a k ≤ budget a l := by
  apply add_le_add_right
  norm_cast
  by_cases hs : Secondary a
  · simp only [boost,hs,true_and]
    split_ifs <;> omega
  · simp [boost,hs]

private theorem high_cost_fits {t : Step} (bound : 20 ≤ cost t) : Fits t := by
  have big : 15 ≤ allowance t := by unfold allowance; split <;> omega
  have le (k : ℕ) : (15 : ℚ) ≤ budget t k := by
    have big' : (15 : ℚ) ≤ allowance t := by exact_mod_cast big
    unfold budget
    linarith [show (0 : ℚ) ≤ boost t k by positivity]
  have fee_le (a : Step) (h : a ∈ primary) (p : ℕ) (pos : 0 < p) : fee a p ≤ 5 :=
    (fee_le_weight pos).trans (by exact_mod_cast (primary_facts a h).1)
  refine ⟨by omega,?_⟩
  intro a ha _
  refine ⟨le_trans ?_ (le 1),le_trans ?_ (le 4),?_⟩
  · have := (primary_facts a ha).1
    exact_mod_cast (show weight a ≤ 15 by omega)
  · have := (primary_facts a ha).2.1
    exact_mod_cast (show largeCap a ≤ 15 by omega)
  intro b hb _
  constructor
  · unfold billTwo
    linarith [fee_le a ha _ (denTwo_pos true t a b),fee_le b hb _ (denTwo_pos false t b a),le 2]
  intro c hc _
  unfold billThree
  linarith [fee_le a ha _ (denThree_pos true t a b c),
    fee_le b hb _ (denThree_pos false t b a c),fee_le c hc _ (denThree_pos false t c a b),le 3]

/-- Every remaining receiver lies in this small rectangle. -/
private theorem compact_range {t : Step} (hc : cost t < 20) (hf : Feasible t) :
    12 ≤ t.1 ∧ t.1 < 51 ∧ -12 ≤ t.2 ∧ t.2 < 8 := by
  obtain ⟨hm,hd,_⟩ := hf
  unfold cost at hc
  omega

end Research.Modulus.Path
end

section
/-
Derivation of the local denominator bounds used in the arithmetic
check. The distinguished first sender has a deletion count no
smaller than the second. The other senders need no ordering.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j k : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

private theorem Moves.delta_eq (m : Moves A E g f r) (same : r S = r T) :
    (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum := by
  rw [m.step,m.step,same]

private theorem Moves.pair_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) :
    hit (r S) (r T) ≤ (p f S : ℤ) + (r S).2 := by
  rw [← m.change,← added_card]
  unfold hit
  split
  · have := card_pos.mpr ⟨j,h.added_other h' ne (m.sibling h h' ne (by assumption))⟩
    omega
  · omega

private theorem Moves.triple_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) :
    hit (r S) (r T) + hit (r S) (r U) ≤ (p f S : ℤ) + (r S).2 := by
  by_cases a : Test (r S) (r T)
  · by_cases b : Test (r S) (r U)
    · have sub : ({j,k} : Finset (ZMod N)) ⊆ added f S :=
        insert_subset (h.added_other h' st (m.sibling h h' st a))
          (singleton_subset_iff.mpr (h.added_other h'' su (m.sibling h h'' su b)))
      have le := card_le_card sub
      rw [card_pair (h'.ne h'' tu)] at le
      rw [← m.change,← added_card]
      simp only [hit,if_pos a,if_pos b]
      omega
    · simpa only [hit,if_neg b,add_zero] using m.pair_cost h h' st
  · simpa only [hit,if_neg a,zero_add] using m.pair_cost h h'' su

private theorem Moves.joint_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (joint : Joint (r S) (r T) (r R)) :
    2 ≤ p f S := by
  obtain ⟨z,hz,_,no,_⟩ := m.joint h h' ne joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have old : z ∈ S.val := h.source.symm ▸ mem_insert_of_mem hz
  have sub : ({i,z} : Finset (ZMod N)) ⊆ removed f S :=
    insert_subset h.deleted (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨old,no⟩))
  exact (card_pair iz).symm.le.trans (card_le_card sub)

/-- Two unit deletions would swap the two indices, contradicting
injectivity of doubling directly. -/
private theorem Moves.red_pair (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hs : r S = red) (ht : r T = red) (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have eq := hs.trans ht.symm
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' ne (by rw [eq]; exact test_self _)
  have tj := m.sibling h' h ne.symm (by rw [eq]; exact test_self _)
  exact no_common_swap inj m.exterior h h' ne (m.delta_eq eq) si tj ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (empty_subset _) (empty_subset _)
    (empty_subset _) (empty_subset _) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)

/-- For homogeneous red triples the common deletion supplied by
the joint test makes all residual parts identical in a putative
pair of two-deletion moves. -/
private theorem Moves.red_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = red) (ht : r T = red) (hu : r U = red)
    (joint : Joint (r S) (r T) (r R)) (larger : p f T ≤ p f S) : 3 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' st joint.1
  have tj := m.sibling h' h st.symm joint.2.1
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  obtain ⟨z,hz,_,zs,zt⟩ := m.joint h h' st joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have jz : j ≠ z := fun e => h'.outside (e.symm ▸ hz)
  have delS : z ∈ removed f S := mem_sdiff.mpr ⟨h.source.symm ▸ mem_insert_of_mem hz,zs⟩
  have delT : z ∈ removed f T := mem_sdiff.mpr ⟨h'.source.symm ▸ mem_insert_of_mem hz,zt⟩
  exact no_common_swap inj m.exterior h h' st (m.delta_eq (hs.trans ht.symm)) si tj {z} {k}
    (by simp [iz]) (by simp [jz]) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (singleton_subset_iff.mpr delS) (singleton_subset_iff.mpr delT)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

private theorem Moves.high_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = high) (ht : r T = high) (hu : r U = high)
    (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show high.2 = 1 from rfl] at qs
  rw [m.change,ht,show high.2 = 1 from rfl] at qt
  have si := m.sibling h h' st (by rw [hs,ht]; exact test_self _)
  have tj := m.sibling h' h st.symm (by rw [ht,hs]; exact test_self _)
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  exact no_common_third inj m.exterior h h' h'' st su tu (m.delta_eq (hs.trans ht.symm))
    si tj sk tk (by omega) (by omega) (by omega) (by omega)

private theorem Moves.denTwo_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denTwo first (r R) (r S) (r T) ≤ p f S := by
  apply max_le
  · split
    · rename_i e
      rcases e with joint | ⟨hf,hs,ht⟩
      · exact m.joint_cost h h' ne joint
      · exact m.red_pair inj h h' ne hs ht (larger hf)
    · exact h.pos
  · have := m.pair_cost h h' ne
    omega

private theorem Moves.denThree_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denThree first (r R) (r S) (r T) (r U) ≤ p f S := by
  apply max_le
  · unfold special
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu,joint⟩ := e
      exact m.red_triple inj h h' h'' st su tu hs ht hu joint (larger hf)
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu⟩ := e
      exact m.high_triple inj h h' h'' st su tu hs ht hu (larger hf)
    · exact h.pos
  · apply max_le
    · split
      · rename_i e
        rcases e with e | e
        · exact m.joint_cost h h' st e
        · exact m.joint_cost h h'' su e
      · exact h.pos
    · have := m.triple_cost h h' h'' st su tu
      omega

private theorem fee_anti {a : Step} {p q : ℕ} (h : 0 < p) (e : p ≤ q) :
    fee a q ≤ fee a p := by
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h) (by exact_mod_cast e)

end Research.Modulus.Path
end

section
/-
Closed arithmetic checks for the four-label argument. This file
contains no search assumptions or native-compiled decisions.
-/

namespace Research.Modulus.Path

private def safety (t : Step) : Prop :=
  Feasible t → cost t < 20 →
    Fits t ∧ (cost t < 16 → Test (26,2) t ∧ Test (29,3) t)

private instance (t : Step) : Decidable (safety t) := by unfold safety; infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 200000 in
private theorem rectangle : ∀ i : Fin 39, ∀ j : Fin 20,
    safety ((i.val : ℤ)+12,(j.val : ℤ)-12) := by decide +kernel

private theorem finite_prices {t : Step} (ok : Feasible t) :
    Fits t ∧ (cost t < 16 → ∀ a, Secondary a → Test a t) := by
  by_cases b : cost t < 20
  · have limits := compact_range b ok
    let i : Fin 39 := ⟨(t.1-12).toNat,by omega⟩
    let j : Fin 20 := ⟨(t.2+12).toNat,by omega⟩
    have e : ((i.val : ℤ)+12,(j.val : ℤ)-12) = t := by
      apply Prod.ext <;> dsimp only [i,j] <;> omega
    have tested := rectangle i j
    rw [e] at tested
    obtain ⟨fits,small⟩ := tested ok b
    refine ⟨fits,?_⟩
    intro low a ha
    rcases ha with rfl | rfl
    · exact (small low).1
    · exact (small low).2
  exact ⟨high_cost_fits (by omega),fun h => False.elim (by omega)⟩

end Research.Modulus.Path
end

section
/-
Applying the arithmetic tests to sets of at most three senders.
-/

namespace Research.Modulus
open Finset

/-- A common counting cap on weighted reciprocals. The number n
may exceed the actual size of the family. -/
private theorem reciprocal_cap {I : Type*} (D : Finset I) (w p : I → ℕ) {n C : ℕ}
    (size : D.card ≤ n) (pos : ∀ i ∈ D, 0 < p i)
    (bound : ∀ i ∈ D, n * w i ≤ C * p i) :
    (∑ i ∈ D, (w i : ℚ) / p i) ≤ (C : ℚ) := by
  by_cases zero : n = 0
  · have eq : D = ∅ := card_eq_zero.mp (by omega)
    simp [eq]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  have item (i : I) (hi : i ∈ D) : (w i : ℚ) / p i ≤ C / (n : ℚ) := by
    have hp : (0 : ℚ) < p i := by exact_mod_cast pos i hi
    apply (div_le_div_iff₀ hp hn).mpr
    rw [mul_comm (w i : ℚ)]
    exact_mod_cast bound i hi
  refine (sum_le_card_nsmul D _ _ item).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn,mul_comm (C : ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

namespace Path
open Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

private def Eligible (f : Cube E → Cube E) (r : Cube E → Step) (R S : Cube E) : Prop :=
  r S ∈ primary ∧ R ∈ receivers f S

private theorem Moves.fits (m : Moves A E g f r) (R : Cube E) : Fits (r R) :=
  (finite_prices (m.feasible R)).1

private theorem Moves.allowed (m : Moves A E g f r) (h : Eligible f r R S) : ¬ Test (r S) (r R) := by
  obtain ⟨_,send⟩ := sends_iff.mp h.2
  exact m.receiver send

private theorem Moves.one_fee (m : Moves A E g f r) (hs : Eligible f r R S) :
    fee (r S) (p f S) ≤ budget (r R) 1 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  exact (fee_le_weight h.pos).trans (((m.fits R).2 _ hs.1 (m.allowed hs)).1)

private theorem Moves.two_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T)
    (ne : S ≠ T) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) ≤ budget (r R) 2 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  have bill := (((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)).1
  apply le_trans _ bill
  apply add_le_add
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h h' ne true (fun _ => larger))
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h' h ne.symm false (by simp))

private theorem Moves.three_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T) (hu : Eligible f r R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) + fee (r U) (p f U) ≤ budget (r R) 3 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  obtain ⟨_,h''⟩ := sends_iff.mp hu.2
  have pair := ((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)
  apply le_trans _ (pair.2 _ hu.1 (m.allowed hu))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h h' h'' st su tu true (fun _ => larger))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h' h h'' st.symm tu su false (by simp))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h'' h h' su.symm tu.symm st false (by simp))

private theorem Moves.short_fees (m : Moves A E g f r) (inj : DoubleInj A)
    {D : Finset (Cube E)} (family : ∀ S ∈ D, Eligible f r R S) (small : D.card < 4) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  by_cases zero : D.card = 0
  · rw [zero,card_eq_zero.mp zero,sum_empty]
    have nn : (0 : ℚ) ≤ allowance (r R) := by exact_mod_cast (m.fits R).1
    unfold budget
    exact add_nonneg nn (by positivity)
  obtain ⟨S,hs,top⟩ := exists_max_image D (p f) (card_pos.mp (by omega))
  have rest := card_erase_add_one hs
  rw [← sum_erase_add _ _ hs,add_comm]
  interval_cases h : D.card
  · contradiction
  · have eq : D.erase S = ∅ := card_eq_zero.mp (by omega)
    rw [eq,sum_empty,add_zero]
    exact m.one_fee (family _ hs)
  · obtain ⟨T,eq⟩ := card_eq_one.mp (show (D.erase S).card = 1 by omega)
    have mem : T ∈ D.erase S := by rw [eq]; simp
    obtain ⟨ne,ht⟩ := mem_erase.mp mem
    rw [eq,sum_singleton]
    exact m.two_fees inj (family _ hs) (family _ ht) ne.symm (top _ ht)
  · obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (D.erase S).card = 2 by omega)
    have mt : T ∈ D.erase S := by rw [eq]; simp
    have mu : U ∈ D.erase S := by rw [eq]; simp
    obtain ⟨st,ht⟩ := mem_erase.mp mt
    obtain ⟨su,hu⟩ := mem_erase.mp mu
    rw [eq,sum_pair tu,← add_assoc]
    exact m.three_fees inj (family _ hs) (family _ ht) (family _ hu)
      st.symm su.symm tu (top _ ht)

end Path
end Research.Modulus
end

section
/-
A unit transfer for each defined partial translation. Equal-gain
siblings have receipt at most two at each receiver, including
the only delicate case of three siblings.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {S T U R : Cube A}
    {D F : Finset (Cube A)} {f : Cube A → Cube A} {e : ℤ}

private def level (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) :=
  D.filter fun S => gain f S = e

private def Linked (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) (R S : Cube A) : Prop :=
  S ∈ D ∧ gain f S = e ∧ R ∈ receivers f S

private theorem sender_linked (h : S ∈ senders f (level f D e) R) : Linked f D e R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp h
  obtain ⟨hs,he⟩ := mem_filter.mp mem
  exact ⟨hs,he,send⟩

private theorem Returns.sender_count (t : Returns A C b D f)
    (group : ∀ S ∈ F, Linked f D e R S) (hs : S ∈ F) : F.card ≤ p f S + 2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices (fun _ hx => (group _ hx).2.2)
  have bound := sibling_bound index h inj hs (Subset.refl _) (by
    intro T ht ne
    exact t.sibling (group S hs).1 (group T ht).1 (h S hs) (h T ht) ne
      ((group S hs).2.1.trans (group T ht).2.1.symm))
  have := t.gain_le (group S hs).1
  omega

/-- Two of three siblings cannot both delete only their own
index. Their two forced additions would give a common swap. -/
private theorem Returns.three_count (t : Returns A C b D f) (inj : DoubleInj A)
    (hs : Linked f D e R S) (ht : Linked f D e R T) (hu : Linked f D e R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (small : p f S ≤ p f T) : 2 ≤ p f T := by
  by_contra! h
  obtain ⟨i,hi⟩ := sends_iff.mp hs.2.2
  obtain ⟨j,hj⟩ := sends_iff.mp ht.2.2
  obtain ⟨k,hk⟩ := sends_iff.mp hu.2.2
  have si := t.sibling hs.1 ht.1 hi hj st (hs.2.1.trans ht.2.1.symm)
  have tj := t.sibling ht.1 hs.1 hj hi st.symm (ht.2.1.trans hs.2.1.symm)
  have sk := t.sibling hs.1 hu.1 hi hk su (hs.2.1.trans hu.2.1.symm)
  have tk := t.sibling ht.1 hu.1 hj hk tu (ht.2.1.trans hu.2.1.symm)
  have ps := added_card f S
  have pt := added_card f T
  have gs := t.gain_le hs.1
  have gt := t.gain_le ht.1
  exact no_common_third inj (Subset.refl _) hi hj hk st su tu
    ((t.delta hs.1).trans (t.delta ht.1).symm) si tj sk tk
    (by omega) (by omega) (by omega) (by omega)

private theorem Returns.group_fee (t : Returns A C b D f) (inj : DoubleInj A)
    (group : ∀ S ∈ F, Linked f D e R S) :
    (∑ S ∈ F, (1 : ℚ) / p f S) ≤ 2 := by
  by_cases three : F.card = 3
  · obtain ⟨S,hs,small⟩ := exists_min_image F (p f) (card_pos.mp (by omega))
    have rest := card_erase_add_one hs
    obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (F.erase S).card = 2 by omega)
    have mt : T ∈ F.erase S := by rw [eq]; simp
    have mu : U ∈ F.erase S := by rw [eq]; simp
    obtain ⟨ts,ht⟩ := mem_erase.mp mt
    obtain ⟨us,hu⟩ := mem_erase.mp mu
    have ps : 1 ≤ p f S := t.pos (group _ hs).1
    have pt := t.three_count inj (group _ hs) (group _ ht) (group _ hu)
      ts.symm us.symm tu (small _ ht)
    have pu := t.three_count inj (group _ hs) (group _ hu) (group _ ht)
      us.symm ts.symm tu.symm (small _ hu)
    have first : (1 : ℚ) / p f S ≤ 1 :=
      div_le_self (by norm_num) (by exact_mod_cast ps)
    have second : (1 : ℚ) / p f T ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pt)
    have third : (1 : ℚ) / p f U ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pu)
    rw [← sum_erase_add _ _ hs,eq,sum_pair tu]
    linarith
  have bound (S) (hs : S ∈ F) : F.card * 1 ≤ 2 * p f S := by
    have := t.sender_count group hs
    have := t.pos (group _ hs).1
    omega
  simpa using reciprocal_cap F (fun _ => 1) (p f) le_rfl
    (fun _ hs => t.pos (group _ hs).1) bound

private theorem Returns.level_bound (t : Returns A C b D f) (inj : DoubleInj A)
    (e : ℤ) (B : Finset (Cube A))
    (cover : ∀ R S, Linked f D e R S → R ∈ B) :
    (level f D e).card ≤ 2 * B.card := by
  have le : (∑ R, ∑ S ∈ senders f (level f D e) R, (1 : ℚ) / p f S) ≤
      ∑ R, if R ∈ B then (2 : ℚ) else 0 := by
    apply sum_le_sum
    intro R _
    split
    · exact t.group_fee inj (fun _ hs => sender_linked hs)
    · rename_i h
      have empty : senders f (level f D e) R = ∅ := by
        exact eq_empty_of_forall_notMem (fun S hs => h (cover R S (sender_linked hs)))
      rw [empty,sum_empty]
  rw [transfer f (level f D e) (fun _ => (1 : ℚ)) (fun _ hs => t.pos (mem_filter.mp hs).1),
    sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at le
  exact_mod_cast le

private theorem Returns.level_one (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 1).card ≤ 2 * (kept A C \ D).card := by
  apply t.level_bound inj
  intro R S h
  obtain ⟨i,send⟩ := sends_iff.mp h.2.2
  refine mem_sdiff.mpr ⟨t.receiver_kept h.1 send,fun hr => ?_⟩
  have higher := t.receiver_higher h.1 hr send
  have := t.gain_le hr
  rw [h.2.1] at higher
  omega

private theorem Returns.level_zero (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 0).card ≤ 6 * (kept A C \ D).card := by
  let B := (kept A C \ D) ∪ level f D 1
  have le : (level f D 0).card ≤ 2 * B.card := by
    apply t.level_bound inj
    intro R S h
    obtain ⟨i,send⟩ := sends_iff.mp h.2.2
    by_cases hr : R ∈ D
    · have higher := t.receiver_higher h.1 hr send
      have := t.gain_le hr
      rw [h.2.1] at higher
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,by omega⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.receiver_kept h.1 send,hr⟩))
  have count : B.card ≤ (kept A C \ D).card + (level f D 1).card := card_union_le _ _
  have := t.level_one inj
  omega

end Research.Modulus.Orbit
end

section
/-
Large groups of siblings are handled without an enumeration. The
negative-gain type (13,-1) is charged at most one as a group. For
the other types we use two versions of the per-sender estimate,
according as this special group is empty or nonempty.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}
    {D : Finset (Cube E)}

private theorem send_pos (h : R ∈ receivers f S) : 0 < p f S := by
  obtain ⟨_,send⟩ := sends_iff.mp h
  exact send.pos

private theorem Moves.forced_additions (m : Moves A E g f r)
    (send : ∀ S ∈ D, R ∈ receivers f S)
    (hs : S ∈ D) (forced : ∀ T ∈ D, Test (r S) (r T)) :
    (D.card : ℤ)-1 ≤ p f S + (r S).2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices send
  rw [← m.change]
  exact sibling_bound index h inj hs (Subset.refl _) fun T ht st =>
    m.sibling (h S hs) (h T ht) st (forced T ht)

/-- Total contribution of a pure (13,-1) group is at most one. -/
private theorem Moves.low_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (all : ∀ S ∈ D, r S = low) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ 1 := by
  rw [← Nat.cast_one (R := ℚ)]
  apply reciprocal_cap D (fun S => weight (r S)) (p f) le_rfl
  · exact fun S hs => send_pos (family _ hs).2
  intro S hs
  have le := m.forced_additions (fun T ht => (family _ ht).2) hs
    (fun T ht => by rw [all _ hs,all _ ht]; exact test_self _)
  rw [all _ hs,show low.2 = -1 from rfl] at le
  rw [all _ hs,show weight low = 1 by decide,mul_one,one_mul]
  omega

/-- At least four siblings. Seven units suffice when gain one is
absent, and eight suffice in general. -/
private theorem large_item {a : Step} {k d C : ℕ} (prim : a ∈ primary)
    (many : 4 ≤ k) (den : (k : ℤ)-1 ≤ d + a.2) (cap : 7 ≤ C) (highCap : a = high → 8 ≤ C) :
    k * weight a ≤ C*d ∧ (k-1) * weight a ≤ (C-1)*d := by
  by_cases h : a = high
  · have hc := highCap h
    rw [h,show high.2 = 1 from rfl] at den
    rw [h,show weight high = 4 by decide]
    exact ⟨(show k*4 ≤ 8*d by omega).trans (Nat.mul_le_mul_right d hc),
      (show (k-1)*4 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d (by omega))⟩
  have facts := primary_facts a prim
  have neg := facts.2.2.1.resolve_left h
  exact ⟨(Nat.mul_le_mul_left k facts.1).trans
      ((show k*5 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d cap)),
    (Nat.mul_le_mul_left (k-1) facts.1).trans
      ((show (k-1)*5 ≤ 6*d by omega).trans (Nat.mul_le_mul_right d (by omega)))⟩

private theorem Moves.large_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (many : 4 ≤ D.card) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  have table (S) (hs : S ∈ D) : (largeCap (r S) : ℚ) ≤ budget (r R) D.card :=
    (((m.fits R).2 _ (family _ hs).1 (m.allowed (family _ hs))).2.1).trans
      (budget_mono _ many)
  have pay (S) (hs : S ∈ D) := send_pos (family _ hs).2
  by_cases all : ∀ S ∈ D, r S = low
  · obtain ⟨S,hs⟩ := card_pos.mp (by omega : 0 < D.card)
    have h := table S hs
    rw [all _ hs,show largeCap low = 1 by decide,Nat.cast_one] at h
    exact (m.low_fees family all).trans h
  push Not at all
  obtain ⟨S,hs,diff⟩ := all
  let C : ℕ := if ∃ T ∈ D, r T = high then 8 else 7
  have cap : 7 ≤ C := by unfold C; split <;> omega
  have hcap (T) (ht : T ∈ D) (eq : r T = high) : 8 ≤ C := by
    exact le_of_eq (if_pos (show ∃ T ∈ D, r T = high from ⟨T,ht,eq⟩)).symm
  have base : (C : ℚ) ≤ budget (r R) D.card := by
    unfold C
    split
    · rename_i h
      obtain ⟨T,ht,eq⟩ := h
      have h := table T ht
      rwa [eq,show largeCap high = 8 by decide] at h
    · rename_i h
      have nh : r S ≠ high := fun e => h ⟨S,hs,e⟩
      simpa [largeCap,diff,nh] using table S hs
  have item (T) (ht : T ∈ D) (ne : r T ≠ low) :
      D.card * weight (r T) ≤ C*p f T ∧ (D.card-1) * weight (r T) ≤ (C-1)*p f T := by
    have facts := primary_facts _ (family T ht).1
    have den := m.forced_additions (fun U hu => (family _ hu).2) ht
      (fun U hu => (facts.2.2.2.1.resolve_left ne) _ (family U hu).1)
    exact large_item (family T ht).1 many den cap (hcap T ht)
  let L := D.filter (fun T => r T = low)
  have sub : L ⊆ D := filter_subset _ _
  apply le_trans _ base
  by_cases zero : L = ∅
  · apply reciprocal_cap D (fun T => weight (r T)) (p f) le_rfl pay
    intro T ht
    have notin : T ∉ L := by simp [zero]
    exact (item T ht (fun e => notin (mem_filter.mpr ⟨ht,e⟩))).1
  have lo : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
  have less : (D \ L).card ≤ D.card - 1 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have lower := m.low_fees (D := L) (fun T ht => family T (sub ht))
    (fun _ ht => (mem_filter.mp ht).2)
  have other : (∑ T ∈ D \ L, fee (r T) (p f T)) ≤ ((C-1 : ℕ) : ℚ) := by
    apply reciprocal_cap _ (fun T => weight (r T)) (p f) less
      (fun _ ht => pay _ (mem_sdiff.mp ht).1)
    intro T ht
    obtain ⟨mem,notin⟩ := mem_sdiff.mp ht
    exact (item T mem (fun e => notin (mem_filter.mpr ⟨mem,e⟩))).2
  rw [← sum_sdiff sub]
  rw [Nat.cast_sub (by omega : 1 ≤ C),Nat.cast_one] at other
  linarith

private theorem Moves.primary_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (family : ∀ S ∈ D, Eligible f r R S) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  rcases lt_or_ge D.card 4 with h | h
  · exact m.short_fees inj family h
  · exact m.large_fees family h

private theorem Moves.secondary_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Secondary (r S) ∧ R ∈ receivers f S) :
    (∑ S ∈ D, (1 : ℚ) / p f S) ≤ if 16 ≤ cost (r R) then 5 else 0 := by
  split
  · rw [← Nat.cast_ofNat (R := ℚ) (n := 5)]
    have send := fun S hs => (family S hs).2
    have bound (S) (hs : S ∈ D) : D.card * 1 ≤ 5 * p f S := by
      have le := m.forced_additions send hs (fun T ht => secondary_pair (family _ hs).1 (family _ ht).1)
      have := send_pos (send S hs)
      rcases (family _ hs).1 with e | e <;> rw [e] at le <;> dsimp at le <;> omega
    simpa using reciprocal_cap D (fun _ => 1) (p f) le_rfl (fun S hs => send_pos (send S hs)) bound
  · rename_i small
    have empty : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨_,h⟩ := sends_iff.mp (family S hs).2
      exact m.receiver h ((finite_prices (m.feasible R)).2 (by omega) _ (family S hs).1)
    simp [empty]

/-- If the secondary credit is used, enough forced additions
force the receiver itself to send out one unit. -/
private theorem Moves.boost_pos (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S)
    (secondary : Secondary (r R)) (large : (r R).2 < D.card) : 0 < p f R := by
  obtain ⟨index,hi,inj⟩ := sibling_indices (fun S hs => (family S hs).2)
  have sub : D.image index ⊆ added f R := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    have hr := secondary_forces secondary _ (family _ hs).1 (m.allowed (family _ hs))
    exact mem_sdiff.mpr ⟨m.receiver_adds (hi _ hs) hr,(hi _ hs).outside⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  have eq := added_card f R
  rw [m.change] at eq
  omega

end Research.Modulus.Path
end

section
/-
Conservation of the transfers. The argument assumes only that the
next label is absent. In particular it does not need a separate
exception for an orbit that terminates at zero.
-/

namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}

/-- A primary move with no deletion forces the next label. -/
private theorem Moves.primary_sends (m : Moves A E g f r) (absent : 16*g ∉ A)
    (active : r S ∈ primary) : 0 < p f S := by
  by_contra! h
  have none : removed f S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have size := added_card f S
  rw [m.change] at size
  have delta := (difference f S).trans (m.step S)
  rw [none,empty_val,Multiset.sum_zero,sub_zero] at delta
  have hit (x : ZMod N) (hx : x ∈ [g,2*g,4*g,8*g]) (eq : 16*g = x) : False :=
    absent (eq.symm ▸ m.inside x hx)
  rcases (primary_facts _ active).2.2.2.2 with neg | hi | re | mid | last
  · omega
  · rw [hi,show high.2 = 1 from rfl] at size
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (added f S).card = 1 by omega)
    have mem : x ∈ A := m.exterior (Deletion.subset (f S)
      (mem_sdiff.mp (show x ∈ added f S by rw [hx]; simp)).1)
    rw [hi,show value high = 16 by decide,hx] at delta
    have e : x = 16*g := by simpa [zsmul_eq_mul] using delta
    exact absent (e ▸ mem)
  · rw [re,show red.2 = 0 from rfl] at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,re,show value red = 12 by decide] at delta
    have eq : 0 = 12*g := by simpa [zsmul_eq_mul] using delta
    exact hit (4*g) (by simp) (by linear_combination -eq)
  · rw [mid] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,mid] at delta
    have eq : 0 = 14*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit (2*g) (by simp) (by linear_combination -eq)
  · rw [last] at size
    dsimp at size
    have empty := card_eq_zero.mp (show (added f S).card = 0 by omega)
    rw [empty,empty_val,Multiset.sum_zero,last] at delta
    have eq : 0 = 15*g := by norm_num [value,zsmul_eq_mul] at delta; exact delta
    exact hit g (by simp) (by linear_combination -eq)

private def firstSet (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => r S ∈ primary)

private def secondSet (f : Cube E → Cube E) (r : Cube E → Step) : Finset (Cube E) :=
  univ.filter (fun S => Secondary (r S) ∧ 0 < p f S)

private theorem first_eligible (hs : S ∈ senders f (firstSet r) R) : Eligible f r R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2,send⟩

private theorem second_eligible (hs : S ∈ senders f (secondSet f r) R) :
    Secondary (r S) ∧ R ∈ receivers f S := by
  obtain ⟨mem,send⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp mem).2.1,send⟩

private theorem Moves.boost_le (m : Moves A E g f r) (R : Cube E) :
    (boost (r R) (senders f (firstSet r) R).card : ℚ) ≤
      if R ∈ secondSet f r then 1 else 0 := by
  unfold boost
  split
  · rename_i h
    have pos := m.boost_pos (D := senders f (firstSet r) R)
      (fun _ hs => first_eligible hs) h.1 h.2
    have mem : R ∈ secondSet f r := mem_filter.mpr ⟨mem_univ _,h.1,pos⟩
    rw [if_pos mem,Nat.cast_one]
  · rw [Nat.cast_zero]
    split <;> norm_num

/-- Incoming weight at each mask is at most its gap cost plus
the two kinds of outgoing weight. -/
private theorem Moves.local_balance (m : Moves A E g f r) (inj : DoubleInj A) (R : Cube E) :
    (∑ S ∈ senders f (firstSet r) R, fee (r S) (p f S)) +
    (∑ S ∈ senders f (secondSet f r) R, (1 : ℚ) / p f S) ≤
    (cost (r R) : ℚ) + weight (r R) + (if R ∈ secondSet f r then 1 else 0) := by
  have first := m.primary_fees inj (D := senders f (firstSet r) R) (fun _ hs => first_eligible hs)
  have second := m.secondary_fees (D := senders f (secondSet f r) R) (fun _ hs => second_eligible hs)
  have bump := m.boost_le R
  unfold budget allowance at first
  by_cases h : 16 ≤ cost (r R)
  · rw [if_pos h] at first second
    push_cast at first
    linarith
  · rw [if_neg h] at first second
    push_cast at first
    linarith

/-- All sent weights cancel, leaving nonnegative total gap cost. -/
private theorem Moves.nonnegative_cost (m : Moves A E g f r) (inj : DoubleInj A)
    (absent : 16*g ∉ A) : 0 ≤ ∑ S, cost (r S) := by
  have total := sum_le_sum (s := univ) (fun R _ => m.local_balance inj R)
  have first := transfer f (firstSet r) (fun S => (weight (r S) : ℚ))
    (fun _ hs => m.primary_sends absent (mem_filter.mp hs).2)
  have second := transfer f (secondSet f r) (fun _ => (1 : ℚ))
    (fun _ hs => (mem_filter.mp hs).2.2)
  have zero : ∑ S ∈ firstSet r, (weight (r S) : ℚ) = ∑ S, (weight (r S) : ℚ) := by
    rw [firstSet,sum_filter]
    apply sum_congr rfl
    intro S _
    split
    · rfl
    · rw [weight_off (by assumption),Nat.cast_zero]
  have ones : ∑ S, (if S ∈ secondSet f r then (1 : ℚ) else 0) =
      ∑ _S ∈ secondSet f r, (1 : ℚ) := by rw [sum_ite_mem,univ_inter]
  simp only [sum_add_distrib,fee] at total
  rw [first,second,zero,ones] at total
  have le : (0 : ℚ) ≤ ∑ S, (cost (r S) : ℚ) := by linarith
  exact_mod_cast le

end Research.Modulus.Path
end

section
/-
The four-successive-label extension. Its conclusion also excludes
a jump to an absent zero label. Iteration then puts the original
four labels inside a doubling-stable set.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

namespace Path

private theorem Moves.gap_total {f : Equiv.Perm (Cube E)} {r : Cube E → Step}
    (m : Moves A E g f r) (inj : DoubleInj A) (absent : 16*g ∉ A) :
    16 * (2 : ℤ)^E.card ≤ ∑ S, (r S).1 := by
  have gains : ∑ S, (r S).2 = 0 := by
    simp_rw [← m.change]
    exact permutation_gains_sum_zero f (fun S => S.val.card)
  have total := m.nonnegative_cost inj absent
  simp only [cost,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,gains,
    Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at total
  linarith

variable [NeZero N]

private theorem Core.extension (h : Core A E g) (inj : DoubleInj A)
    (short : N < 16 * 2^E.card) : 16*g ∈ A := by
  by_contra absent
  obtain ⟨f,d,pos,step,bound,_⟩ :=
    exterior_gaps h.valid (h.inside g (by simp)) h.exterior (h.outside g (by simp))
  let r (S : Cube E) : Step := (d S,gain f S)
  have m : Moves A E g f r := by
    refine ⟨h,fun S => ?_,fun S => rfl,fun S => ?_⟩
    · change 0 < (d S : ℤ)
      exact_mod_cast pos S
    · rw [extMark_step (step S)]
      simp only [value,r,gain]
      rw [← add_sub_assoc]
  have total : (16 : ℤ)*2^E.card ≤ ∑ S, (d S : ℤ) := m.gap_total inj absent
  have main : 16*2^E.card ≤ ∑ S, d S := by exact_mod_cast total
  exact (not_le_of_gt short) (main.trans bound)

end Path

/-- Four consecutive distinct doubling labels force the next label.
This conclusion includes the case where that next label equals zero. -/
private theorem four_path_extension [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    16*g ∈ A := by
  let C := [g,2*g,4*g,8*g].toFinset
  let E := A \ C
  have sub : C ⊆ A := fun _ h => path _ (List.mem_toFinset.mp h)
  have size : C.card = 4 := List.toFinset_card_of_nodup nd
  have eq : E.card + 4 = A.card := size ▸ card_sdiff_add_card_eq_card sub
  have h : Path.Core A E g := ⟨hv,nd,path,sdiff_subset,
    fun _ hx he => (mem_sdiff.mp he).2 (List.mem_toFinset.mpr hx)⟩
  apply h.extension inj
  rw [← eq,pow_add,mul_comm] at short
  exact short

private theorem double_window (inj : DoubleInj A) (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) (next : 16*g ∈ A) :
    (∀ x ∈ [2*g,2*(2*g),4*(2*g),8*(2*g)], x ∈ A) ∧
    [2*g,2*(2*g),4*(2*g),8*(2*g)].Nodup := by
  constructor
  · intro x hx
    simp only [show 2*(2*g) = 4*g by ring,show 4*(2*g) = 8*g by ring,
      show 8*(2*g) = 16*g by ring,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact next | exact path _ (by simp)
  have d := nd.map_on (f := fun x => x+x) fun x hx y hy => inj (path _ hx) (path _ hy)
  simp only [List.map_cons,List.map_nil,← two_mul] at d
  rwa [show 4*(2*g) = 2*(4*g) by ring,
    show 8*(2*g) = 2*(8*g) by ring]

/-- Every further member of the orbit remains in the board. -/
private theorem four_path_iterates [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup)
    (k : ℕ) : (2 : ZMod N)^k*g ∈ A := by
  induction k generalizing g with
  | zero => simpa using path g (by simp)
  | succ k ih =>
    obtain ⟨mem,d⟩ := double_window inj path nd (four_path_extension short hv inj path nd)
    rw [pow_succ,mul_assoc]
    exact ih mem d

/-- A stable set containing all four given labels. No primitive
root or divisibility hypothesis is needed. -/
private theorem four_path_cycle [NeZero N] (short : N < 2^A.card)
    (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∃ C ⊆ A, 4 ≤ C.card ∧ C.image (fun x => x+x) = C := by
  classical
  let reach (x : ZMod N) := ∃ k : ℕ, (2 : ZMod N)^k*g = x
  let C := A.filter reach
  have sub : C ⊆ A := filter_subset _ _
  have mem (k : ℕ) : (2 : ZMod N)^k*g ∈ C :=
    mem_filter.mpr ⟨four_path_iterates short hv inj path nd k, k,rfl⟩
  have contains : [g,2*g,4*g,8*g].toFinset ⊆ C := by
    intro x hx
    have e := List.mem_toFinset.mp hx
    simp at e
    rcases e with rfl | rfl | rfl | rfl
    · simpa using mem 0
    · simpa using mem 1
    · simpa [show (2 : ZMod N)^2 = 4 by ring] using mem 2
    · simpa [show (2 : ZMod N)^3 = 8 by ring] using mem 3
  have bound := card_le_card contains
  rw [List.toFinset_card_of_nodup nd] at bound
  refine ⟨C,sub,bound,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨k,rfl⟩ := (mem_filter.mp hx).2
    rw [← two_mul,← mul_assoc,← pow_succ']
    exact mem _
  · rw [card_image_of_injOn (inj.mono (show (↑C : Set (ZMod N)) ⊆ ↑A from fun _ hx => sub hx))]

end Research.Modulus
end

section
/-
A doubling-stable part of size at least four forces closure
outside the single possible involution. This is a consequence of
the bound 16 |K| ≤ 15 N for kept masks when a double is missing.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {D : Finset (Cube A)} {f : Cube A → Cube A}

namespace Orbit

private theorem Returns.gain_total (t : Returns A C b D f) :
    (∑ S ∈ D, gain f S) + D.card ≤
      2 * ((level f D 1).card : ℤ) + (level f D 0).card := by
  have item (S) (hs : S ∈ D) : gain f S + 1 ≤
      (if gain f S = 1 then 2 else 0) + (if gain f S = 0 then 1 else 0) := by
    have := t.gain_le hs
    split_ifs <;> omega
  have bound := sum_le_sum item
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bound
  unfold level
  rw [mul_comm (2 : ℤ)]
  exact bound

private theorem Returns.density [NeZero N] (t : Returns A C b D f) (inj : DoubleInj A) :
    16 * (kept A C).card ≤ 15 * N := by
  have holes := t.holes
  have partition := card_sdiff_add_card_eq_card t.before
  have one := t.level_one inj
  have zero := t.level_zero inj
  have drift := t.drift
  have total := t.gain_total
  omega

private theorem Stable.closure [NeZero N] (h : Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  intro x hx
  by_contra! no
  obtain ⟨D,f,t⟩ := h.returns hx no.1 no.2
  have le := t.density inj
  have ge := kept_count h.sub large
  omega

end Orbit

private theorem four_path_closure [NeZero N] {g : ZMod N}
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    ∀ x ∈ A, x+x ∈ A ∨ x+x = 0 := by
  obtain ⟨C,sub,size,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.closure ⟨hv,sub,cycle⟩ size short inj

end Research.Modulus
end

section
/-
The stable part is a single cycle and has at most one outsider.
The latter must be an involution, and it forces odd cycle length.
-/

namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C D : Finset (ZMod N)}
    {t x : ZMod N}

/-- Every nonempty zero-sum subset must contain the entire cycle. -/
private theorem Stable.forces_cycle (h : Stable A C) (sub : D ⊆ A)
    (nonempty : D.Nonempty) (zero : D.val.sum = 0) : C ⊆ D := by
  by_contra miss
  let S : Cube A := ⟨D,mem_powerset.mpr sub⟩
  have kept : S ∈ kept A C := mem_kept.mpr miss
  have same := h.unique kept (w := 0) (by simp) (by simp) (by rw [Multiset.sum_zero]; exact zero.symm)
  obtain ⟨y,hy⟩ := nonempty
  have : y ∈ (0 : Multiset (ZMod N)) := same.symm ▸ (show y ∈ S.val.val from hy)
  simp at this

private theorem Stable.no_zero (h : Stable A C) (large : 2 ≤ C.card) : (0 : ZMod N) ∉ A := by
  intro zero
  have e := h.forces_cycle (D := {0}) (singleton_subset_iff.mpr zero)
    (singleton_nonempty _) (by simp)
  have := card_le_card e
  rw [card_singleton] at this
  omega

/-- A nonempty stable subsystem must contain the whole stable part. -/
private theorem Stable.forces_stable (h : Stable A C) (inj : DoubleInj A)
    (sub : D ⊆ A) (nonempty : D.Nonempty) (closed : ∀ y ∈ D, y+y ∈ D) :
    C ⊆ D := by
  have cycle : D.image (fun y => y+y) = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact closed _ hz
    · rw [card_image_of_injOn (inj.mono (show (↑D : Set (ZMod N)) ⊆ ↑A from
        fun _ hx => sub hx))]
  exact h.forces_cycle sub nonempty (Stable.zero_sum ⟨h.valid,sub,cycle⟩)

/-- An even-length cycle could be replaced by copies of the
involution. -/
private theorem Stable.odd (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) : Odd C.card := by
  by_contra notOdd
  have even := Nat.not_odd_iff_even.mp notOdd
  let w := Multiset.replicate C.card t
  have inside : ∀ y ∈ w, y ∈ A := fun _ hy => (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have zero : w.sum = 0 := by
    obtain ⟨k,e⟩ := even
    rw [Multiset.sum_replicate,e,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp [w]) (zero.trans h.zero_sum.symm)
  have nd : w.Nodup := same.symm ▸ C.nodup
  have count := Multiset.nodup_iff_count_le_one.mp nd t
  have : C.card ≤ 1 := by simpa [w] using count
  omega

/-- A predecessor of the involution would permit a replacement
of the cycle by pairs of involutions and a final split. -/
private theorem Stable.no_predecessor (h : Stable A C) (large : 2 ≤ C.card)
    (ht : t ∈ A) (order : t+t = 0) (hx : x ∈ A) (step : x+x = t) : False := by
  obtain ⟨k,hk⟩ := h.odd large ht order
  let w := x ::ₘ x ::ₘ Multiset.replicate (C.card-2) t
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    simp only [w,Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hx
    · exact hx
    · exact (Multiset.eq_of_mem_replicate hy).symm ▸ ht
  have sum : w.sum = C.val.sum := by
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_replicate,← add_assoc,step,h.zero_sum,
      add_comm,← succ_nsmul,show C.card-2+1 = k+k by omega,add_smul,← smul_add,order,smul_zero]
  have same := subword_eq_of_valid h.valid (val_le_iff.mpr h.sub) inside
    (by simp only [w,Multiset.card_cons,Multiset.card_replicate,card_val]; omega) sum
  have nd : w.Nodup := same.symm ▸ C.nodup
  simp [w] at nd

/-- With closure, every outside label is the involution. If any
other outsider existed, the non-involution outsiders would form
a nonempty stable set disjoint from the cycle. -/
private theorem Stable.outsider (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0)
    (hx : x ∈ A) (out : x ∉ C) : x+x = 0 := by
  by_contra nz
  let D := (A \ C).filter (fun z => z+z ≠ 0)
  have sub : D ⊆ A := (filter_subset _ _).trans sdiff_subset
  have mem : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,out⟩,nz⟩
  have more : ∀ y ∈ D, y+y ∈ D := by
    intro y hy
    obtain ⟨diff,nonzero⟩ := mem_filter.mp hy
    obtain ⟨inA,no⟩ := mem_sdiff.mp diff
    have step := (closed y inA).resolve_right nonzero
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨step,?_⟩,?_⟩
    · intro yes
      obtain ⟨z,hz,eq⟩ := mem_image.mp (show y+y ∈ C.image (fun z => z+z) by rwa [h.cycle])
      exact no ((inj (h.sub hz) inA eq) ▸ hz)
    · exact fun order => h.no_predecessor large step order inA rfl
  have covers := h.forces_stable inj sub ⟨x,mem⟩ more
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < C.card)
  exact (mem_sdiff.mp (mem_filter.mp (covers hy)).1).2 hy

private theorem Stable.shape (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (closed : ∀ y ∈ A, y+y ∈ A ∨ y+y = 0) :
    A = C ∨ ∃ t : ZMod N, t ∉ C ∧ t ≠ 0 ∧ t+t = 0 ∧ A = insert t C ∧ Odd C.card := by
  by_cases sub : A ⊆ C
  · exact Or.inl (Subset.antisymm sub h.sub)
  obtain ⟨t,ht,out⟩ := not_subset.mp sub
  have order := h.outsider large inj closed ht out
  have nz : t ≠ 0 := fun e => h.no_zero large (e ▸ ht)
  refine Or.inr ⟨t,out,nz,order,Subset.antisymm ?_ (insert_subset ht h.sub),h.odd large ht order⟩
  intro y hy
  by_cases inside : y ∈ C
  · exact mem_insert_of_mem inside
  have eq := inj hy ht ((h.outsider large inj closed hy inside).trans order.symm)
  exact mem_insert.mpr (Or.inl eq)

end Research.Modulus.Orbit
end

section
/-
The orbit length and the order of its generator. The subgroup
lower bound uses only injectivity of anchored subset sums.
-/

namespace Research.Modulus
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)} {g : ZMod N}

namespace Orbit

private def iterate (g : ZMod N) (k : ℕ) := (2 : ZMod N)^k * g

@[simp] theorem iterate_zero (g : ZMod N) : iterate g 0 = g := by simp [iterate]

private theorem iterate_step (g : ZMod N) (k : ℕ) :
    iterate g (k+1) = iterate g k + iterate g k := by
  rw [iterate,pow_succ',mul_assoc,two_mul]
  rfl

private theorem iterate_add (g : ZMod N) (k j : ℕ) :
    iterate g (k+j) = iterate (iterate g j) k := by
  simp [iterate,pow_add,mul_assoc]

private theorem Stable.iter_mem (h : Stable A C) (hg : g ∈ C) (k : ℕ) : iterate g k ∈ C := by
  induction k with
  | zero => rwa [iterate_zero]
  | succ k ih => rw [iterate_step]; exact h.closed ih

private theorem Stable.iter_inj (h : Stable A C) (inj : DoubleInj A) (k : ℕ) :
    Set.InjOn (fun x : ZMod N => iterate x k) ↑C := by
  intro x hx y hy eq
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    apply inj (h.sub (h.iter_mem hx k)) (h.sub (h.iter_mem hy k))
    change iterate x k + iterate x k = iterate y k + iterate y k
    rwa [← iterate_step,← iterate_step]

private theorem Stable.period_exists (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
  have maps : Set.MapsTo (iterate g) ↑(range (C.card+1)) ↑C :=
    fun k _ => h.iter_mem hg k
  obtain ⟨i,hi,j,hj,diff,eq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by rw [card_range]; omega) maps
  have reduce (u v : ℕ) (lt : u < v) (hv : v ∈ range (C.card+1))
      (same : iterate g u = iterate g v) :
      ∃ k : ℕ, 0 < k ∧ k ≤ C.card ∧ iterate g k = g := by
    have := mem_range.mp hv
    refine ⟨v-u,by omega,by omega,h.iter_inj inj u (h.iter_mem hg _) hg ?_⟩
    change iterate (iterate g (v-u)) u = iterate g u
    rw [← iterate_add,Nat.add_sub_of_le lt.le,same]
  rcases lt_or_gt_of_ne diff with lt | lt
  · exact reduce i j lt hj eq
  · exact reduce j i lt hi eq.symm

/-- The first return already has length exactly the size of C,
since any shorter orbit would be a proper stable subset. -/
private theorem Stable.orbit (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    iterate g C.card = g ∧ (range C.card).image (iterate g) = C := by
  obtain ⟨k,pos,le,eq⟩ := h.period_exists inj hg
  let D := (range k).image (iterate g)
  have sub : D ⊆ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.iter_mem hg _
  have mem : g ∈ D := mem_image.mpr ⟨0,mem_range.mpr pos,iterate_zero _⟩
  have closed (x) (hx : x ∈ D) : x+x ∈ D := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← iterate_step]
    have := mem_range.mp hi
    by_cases last : i+1 = k
    · rwa [last,eq]
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have covers := h.forces_stable inj (sub.trans h.sub) ⟨g,mem⟩ closed
  have size : C.card ≤ k := (card_le_card covers).trans
    (card_image_le.trans (card_range _).le)
  rw [le_antisymm size le]
  exact ⟨eq,Subset.antisymm sub covers⟩

end Orbit

/-- Anchored lower bound in the generated subgroup, with no
assumption that this subgroup is the ambient group. -/
private theorem anchored_order_floor [NeZero N] (hv : Valid A) (hg : g ∈ C)
    (sub : C ⊆ A) (contained : ∀ x ∈ C, x ∈ AddSubgroup.zmultiples g) :
    2^(C.card-1) ≤ addOrderOf g := by
  classical
  let H := AddSubgroup.zmultiples g
  let K := C.erase g
  have less : K ⊆ A.erase g := erase_subset_erase _ sub
  have inside (S : Cube K) : extMark g S.val ∈ H := by
    apply H.sub_mem
    · exact H.multiset_sum_mem _ (fun x hx =>
        contained x (mem_of_mem_erase (Deletion.subset S hx)))
    · exact H.nsmul_mem (AddSubgroup.mem_zmultiples g) _
  let f (S : Cube K) : H := ⟨_,inside S⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact exterior_mark_injective hv (sub hg) ((erase_subset g C).trans sub)
      (notMem_erase _ _) (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_powerset,show K.card = C.card-1 from card_erase_of_mem hg,
    Fintype.card_zmultiples] at count
  exact count

namespace Orbit

private theorem Stable.order [NeZero N] (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) :
    addOrderOf g + 1 = 2^C.card := by
  obtain ⟨period,orbit⟩ := h.orbit inj hg
  have contained (x) (hx : x ∈ C) : x ∈ AddSubgroup.zmultiples g := by
    rw [← orbit] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have mem := (AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples g) (2^i)
    simpa [nsmul_eq_mul,iterate] using mem
  have floor := anchored_order_floor h.valid hg h.sub contained
  have pos := card_pos.mpr (show C.Nonempty from ⟨g,hg⟩)
  have pow : 2^C.card = 2^(C.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  have dvd : addOrderOf g ∣ 2^C.card-1 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul,Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,sub_mul,one_mul,sub_eq_zero]
    exact period
  have nn := Nat.one_le_pow (C.card-1) 2 (by decide)
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
  omega

end Orbit
end Research.Modulus
end

section
namespace Research.Modulus
open Finset

private def binaryCoins (r N : ℕ) : Finset (ZMod N) :=
  (range r).image (fun i => (2 : ZMod N) ^ i)

end Research.Modulus
end

section
namespace Research.Modulus
open Finset

/-- Soto's full dyadic cycle together with the unique element of order two. -/
private def cycleWithInvolution (n : ℕ) : Finset (ZMod (2*(2^(n-1)-1))) :=
  let h := 2^(n-1)-1
  insert (h : ZMod (2*h)) ((binaryCoins (n-1) (2*h)).image (fun x => 2*x))

private def CycleWithInvolutionParity : Prop :=
  ∀ n : ℕ, 4 ≤ n → (Valid (cycleWithInvolution n) ↔ Even n)

private theorem binary_difference_val {a b n M : ℕ} (hm : 2^(n-1) ≤ M) (hab : a < b) (hb : b < n) :
    ((2 : ZMod M)^b - 2^a).val = (2:ℕ)^b - 2^a := by
  have hba := Nat.pow_le_pow_right (n:=2) (by decide) hab.le
  have hbm := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ n-1 by omega)
  have hpos : 0 < (2:ℕ)^a := by positivity
  have hcast : ((2^b-2^a : ℕ) : ZMod M) = (2 : ZMod M)^b-2^a := by
    rw [Nat.cast_sub hba]; norm_num
  rw [←hcast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

private theorem binaryCoins_card_of_large {n M : ℕ} (hm : 2^(n-1) ≤ M) :
    (binaryCoins n M).card = n := by
  have diff {i j : ℕ} (hij : i<j) (hj : j<n) (he : (2 : ZMod M)^i=2^j) : False := by
    have hv := binary_difference_val hm hij hj
    rw [←he,sub_self] at hv
    simp only [ZMod.val_zero] at hv
    have hlt := Nat.pow_lt_pow_right (a:=2) (by decide) hij
    omega
  calc (binaryCoins n M).card = (range n).card := card_image_iff.mpr (by
         intro i hi j hj he
         rcases lt_trichotomy i j with hij|hij|hij
         · exact (diff hij (mem_range.mp hj) he).elim
         · exact hij
         · exact (diff hij (mem_range.mp hi) he.symm).elim)
       _ = n := card_range n

end Research.Modulus
end

section
/-
Binary lifts. We normalize the quotient, lift its center, and show
that a full-length path starting with a unit lies in the board.
-/

namespace Research.Modulus
open Finset

variable {N m r j : ℕ}

private theorem mem_binaryCoins {x : ZMod N} :
    x ∈ binaryCoins r N ↔ ∃ i < r, (2 : ZMod N)^i = x := by
  simp [binaryCoins,mem_image]

private theorem binary_wrap (eq : m + 2^j = 2^r) :
    (2 : ZMod m)^r = 2^j := by
  have he := congrArg (fun k : ℕ => (k : ZMod m)) eq
  simpa using he.symm

private theorem binary_closed (eq : m + 2^j = 2^r) (hj : j < r) :
    ∀ x ∈ binaryCoins r m, x+x-0 ∈ binaryCoins r m := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [sub_zero, ← two_mul, ← pow_succ']
  apply mem_binaryCoins.mpr
  by_cases h : i+1 = r
  · exact ⟨j,hj,by rw [h,binary_wrap eq]⟩
  · exact ⟨i+1,by omega,rfl⟩

/-- A unit in the quotient lifts to a unit if multiplication by the
chosen representative fixes the nonzero kernel element. -/
private theorem isUnit_of_foldMap [NeZero m] {x : ZMod (2*m)}
    (hu : IsUnit (foldMap m x)) (h : x*(m : ZMod (2*m)) = m) : IsUnit x := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m 2) v
  have hk : foldMap m (x*V-1) = 0 := by
    rw [map_sub,map_mul,map_one,sub_eq_zero]
    exact hv
  apply isUnit_iff_exists_inv.mpr
  rcases foldMap_kernel _ hk with e | e
  · exact ⟨V,sub_eq_zero.mp e⟩
  · exact ⟨V+m, by rw [mul_add,h,sub_eq_iff_eq_add.mp e, add_right_comm, half_add_half, zero_add]⟩

private theorem half_mul_two_pow (m k : ℕ) (hk : 0 < k) :
    (m : ZMod (2*m)) * 2^k = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ', ← mul_assoc, mul_two, half_add_half, zero_mul]

private theorem half_square (eq : m + 2^j = 2^r) (hj : j < r) :
    (m : ZMod (2*m))*m = if j = 0 then (m : ZMod (2*m)) else 0 := by
  have rel : (m : ZMod (2*m)) + 2^j = 2^r := by
    simpa using congrArg (fun k : ℕ => (k : ZMod (2*m))) eq
  have hz : (m : ZMod (2*m))*m + m*2^j = 0 := by
    rw [← mul_add, rel, half_mul_two_pow m r (by omega)]
  by_cases h : j = 0
  · rw [if_pos h]
    apply add_right_cancel (b := (m : ZMod (2*m)))
    rw [half_add_half]
    simpa [h] using hz
  · rw [if_neg h]
    rwa [half_mul_two_pow m j (by omega), add_zero] at hz

/-- At an odd Mersenne base, the projection is a cycle. A label
outside the doubled image must be the other lift of a cycle member. -/
private theorem unit_in_cycle_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) (eq : m + 2^0 = 2^r) (hr : 0 < r)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  let D := fun x : ZMod (2*m) => x+x
  have outside : ¬ A ⊆ A.image D := by
    intro sub
    apply h
    exact card_image_iff.mp (le_antisymm card_image_le (card_le_card sub))
  obtain ⟨x,hx,hout⟩ := not_subset.mp outside
  have xmem : foldMap m x ∈ binaryCoins r m := proj ▸ mem_image_of_mem _ hx
  obtain ⟨i,hi,hxval⟩ := mem_binaryCoins.mp xmem
  have cycle := binary_wrap eq
  rw [pow_zero] at cycle
  have hunit : IsUnit (2 : ZMod m) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    rw [hk,pow_succ'] at cycle
    exact isUnit_iff_exists_inv.mpr ⟨_,cycle⟩
  obtain ⟨k,hk,pre⟩ : ∃ k < r, (2 : ZMod m)^(k+1) = foldMap m x := by
    cases i with
    | zero => exact ⟨r-1,by omega,by rw [show r-1+1 = r by omega, cycle, ← hxval, pow_zero]⟩
    | succ i => exact ⟨i,by omega,hxval⟩
  have inBase : (2 : ZMod m)^k ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨k,hk,rfl⟩
  obtain ⟨y,hy,hyval⟩ := mem_image.mp inBase
  have kernel : foldMap m (x - (y+y)) = 0 := by
    rw [map_sub, map_add, hyval, ← two_mul, ← pow_succ', pre, sub_self]
  have alt : x - (y+y) = (m : ZMod (2*m)) := by
    rcases foldMap_kernel _ kernel with e | e
    · exact (hout (mem_image.mpr ⟨y,hy,(sub_eq_zero.mp e).symm⟩)).elim
    · exact e
  refine ⟨x,hx,isUnit_of_foldMap ?_ ?_⟩
  · rw [← hxval]
    exact hunit.pow i
  · rw [sub_eq_iff_eq_add.mp alt, add_mul, half_square eq hr, if_pos rfl,
      ← two_mul y, mul_comm (2 : ZMod (2*m)) y, mul_assoc, two_mul (m : ZMod (2*m)), half_add_half,
      mul_zero, add_zero]

/-- At an even base, either lift of the initial label 1 is a unit. -/
private theorem unit_in_even_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (eq : m + 2^j = 2^r) (hj : j < r) (hj0 : j ≠ 0)
    (proj : A.image (foldMap m) = binaryCoins r m) :
    ∃ x ∈ A, IsUnit x := by
  have one : (1 : ZMod m) ∈ A.image (foldMap m) := by
    rw [proj]
    exact mem_binaryCoins.mpr ⟨0,by omega,pow_zero _⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp one
  have kernel : foldMap m (x-1) = 0 := by rw [map_sub,he,map_one,sub_self]
  refine ⟨x,hx,isUnit_of_foldMap (by rw [he]; exact isUnit_one) ?_⟩
  rcases foldMap_kernel _ kernel with e | e
  · rw [sub_eq_zero.mp e, one_mul]
  · rw [sub_eq_iff_eq_add.mp e, add_mul, one_mul, half_square eq hj, if_neg hj0, zero_add]

/-- A closed board containing a unit contains its entire binary
path. At large modulus the first n labels already have full cardinality. -/
private theorem affine_binary_of_unit_closed {A : Finset (ZMod N)}
    (large : 2^(r-1) ≤ N) (size : A.card = r)
    (unit : ∃ x ∈ A, IsUnit x)
    (closed : ∀ x ∈ A, x+x ∈ A) :
    AffineEquivalent (binaryCoins r N) A := by
  obtain ⟨u,hu,unit⟩ := unit
  have iter (i : ℕ) : u*2^i ∈ A := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_two]
      exact closed _ ih
  refine ⟨u,0,unit,?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_binaryCoins.mp hx
    simpa using iter i
  · rw [card_image_of_injective _ (affine_injective unit 0), binaryCoins_card_of_large large,size]

/-- Translating by the lifted center preserves the projected board
and makes its lifted affine doubling map ordinary doubling. -/
private theorem normalize_closed_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A)
    (closed : ∀ x ∈ A.image (foldMap m), x+x-0 ∈ A.image (foldMap m)) :
    ∃ B, AffineEquivalent A B ∧ B.image (foldMap m) = A.image (foldMap m) ∧
      ∀ x ∈ B, x+x ∈ B := by
  obtain ⟨c,hc,stable⟩ := fold_lifts_closure hv hn closed
  let f := fun x : ZMod (2*m) => x-c
  refine ⟨A.image f, ⟨1,-c,isUnit_one,by simp [f,sub_eq_add_neg]⟩, ?_, ?_⟩
  · rw [image_image]
    congr 1
    funext x
    simp [f,map_sub,hc]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,stable x hx,by dsimp [f]; abel⟩

private theorem large_doubled_modulus (eq : m + 2^j = 2^r) (hj : j < r) :
    2^((r+1)-1) ≤ 2*m := by
  have sub : 2^(j+1) ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [pow_succ] at sub
  rw [Nat.add_sub_cancel]
  omega

/-- A valid antipodal lift of a binary board is again binary.
The assumed relation m + 2^j = 2^r and j < r suffice here. The
additional bound on the deficit is a consequence of validity. -/
private theorem binary_lift [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) := by
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left m 2) down
  change A'.image (foldMap m) = binaryCoins r m at proj
  have hn : ¬ DoubleInj A' := by
    intro hd
    have inj : Set.InjOn (foldMap m) ↑A' := by
      intro x hx y hy he
      exact hd hx hy ((foldMap_eq_iff x y).mp he)
    have less : (A'.image (foldMap m)).card ≤ r := by
      rw [proj]
      exact le_trans card_image_le (le_of_eq (card_range _))
    rw [card_image_of_injOn inj, ← ae.card_eq, size] at less
    omega
  have closed : ∀ x ∈ A'.image (foldMap m), x+x-0 ∈ A'.image (foldMap m) := by
    rw [proj]
    exact binary_closed eq hj
  obtain ⟨B,be,proj',stable⟩ := normalize_closed_lift (ae.valid hv) hn closed
  have hunit : ∃ x ∈ B, IsUnit x := by
    by_cases h : j = 0
    · subst j
      exact unit_in_cycle_lift (fun b => hn (be.symm.doubleInj b)) eq hj (proj'.trans proj)
    · exact unit_in_even_lift eq hj h (proj'.trans proj)
  have size' : B.card = r+1 := by rw [← be.card_eq, ← ae.card_eq, size]
  have final := affine_binary_of_unit_closed (large_doubled_modulus eq hj) size' hunit stable
  exact (ae.trans be).trans final.symm
end Research.Modulus
end

section
/-
The binary deficit cannot exceed the length. An explicit integer
word at the smaller target lifts to a forbidden word otherwise.
-/

namespace Research.Modulus
open Finset

variable {N m n r j : ℕ}

private theorem powers_sum_add_one (R : Type*) [CommSemiring R] (k : ℕ) :
    (∑ i ∈ range k, (2 : R)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,mul_two]

/-- Every length between the initial number of distinct powers and
the all-ones length can realize the same positive integer target. -/
private theorem binary_target_word (low : j ≤ n) (high : n < 2^j) :
    ∃ w : Multiset ℕ, w.card = n ∧ w.sum + 1 = 2^j ∧
        ∀ x ∈ w, ∃ i < j, 2^i = x := by
  induction n, low using Nat.le_induction with
  | base =>
    refine ⟨(range j).val.map (fun i => 2^i), ?_, ?_, ?_⟩
    · rw [Multiset.card_map]
      exact card_range _
    · exact powers_sum_add_one ℕ j
    · intro x hx
      obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp hx
      exact ⟨i,mem_range.mp hi,he⟩
  | succ n _ ih =>
    obtain ⟨w, size, total, support⟩ := ih (by omega)
    have h : ∃ x ∈ w, x ≠ 1 := by
      by_contra! h
      have allOnes (v : Multiset ℕ) (ones : ∀ x ∈ v, x = 1) : v.sum = v.card := by
        induction v using Multiset.induction_on with
        | empty => simp
        | @cons x v ih =>
          have e := ones x (Multiset.mem_cons_self _ _)
          have v1 := ih (fun y hy => ones y (Multiset.mem_cons_of_mem hy))
          rw [Multiset.sum_cons, Multiset.card_cons, v1, e, Nat.add_comm]
      have := allOnes w h
      omega
    obtain ⟨x,hx,hne⟩ := h
    obtain ⟨i,hi,rfl⟩ := support x hx
    cases i with
    | zero => exact (hne rfl).elim
    | succ i =>
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
      refine ⟨2^i ::ₘ 2^i ::ₘ v,?_,?_,?_⟩
      · simp only [Multiset.card_cons] at size ⊢
        omega
      · rw [Multiset.sum_cons, pow_succ] at total
        simp only [Multiset.sum_cons]
        omega
      · intro x hx
        simp only [Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
        · exact support _ (Multiset.mem_cons_of_mem hx)

/-- Sum of the distinct binary labels in the cyclic group. -/
private theorem binary_sum_add_one (large : 2^(n-1) ≤ N) :
    (binaryCoins n N).val.sum + 1 = (2 : ZMod N)^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) := by
    apply card_image_iff.mp
    exact (binaryCoins_card_of_large large).trans (card_range _).symm
  have s : (binaryCoins n N).val.sum = ∑ x ∈ binaryCoins n N, x := by
    change _ = ((binaryCoins n N).val.map id).sum
    rw [Multiset.map_id]
  rw [s,binaryCoins,sum_image inj]
  exact powers_sum_add_one (ZMod N) n

private theorem large_binary_modulus (eq : N + 2^j = 2^n) (hj : j < n) :
    2^(n-1) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  rw [pow_succ] at eq
  have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
  omega

/-- At modulus 2^n-2^j with j < n, validity of the binary labels
forces the sharp numerical condition 2^j ≤ n. -/
private theorem valid_binary_deficit (eq : N + 2^j = 2^n) (hj : j < n)
    (hv : Valid (binaryCoins n N)) : 2^j ≤ n := by
  by_contra! high
  have large := large_binary_modulus eq hj
  have card := binaryCoins_card_of_large large
  obtain ⟨w,size,total,support⟩ := binary_target_word hj.le high
  let v : Multiset (ZMod N) := w.map (↑)
  have short : ∀ y ∈ v, y ∈ binaryCoins j N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := support x hx
    exact mem_binaryCoins.mpr ⟨i,hi,by simp⟩
  have within : ∀ y ∈ v, y ∈ binaryCoins n N := by
    intro y hy
    obtain ⟨i,hi,e⟩ := mem_binaryCoins.mp (short y hy)
    exact mem_binaryCoins.mpr ⟨i,hi.trans hj,e⟩
  have len : v.card = (binaryCoins n N).card := by simp [v,size,card]
  have sums : v.sum = (binaryCoins n N).val.sum := by
    apply add_right_cancel (b := (1 : ZMod N))
    rw [binary_sum_add_one large, binary_wrap eq]
    simpa [v] using congrArg (fun k : ℕ => (k : ZMod N)) total
  have same := word_eq_of_valid hv within len sums
  have sub : binaryCoins n N ⊆ binaryCoins j N := by
    intro x hx
    apply short
    rw [same]
    exact hx
  have bound : (binaryCoins j N).card ≤ j :=
    le_trans card_image_le (le_of_eq (card_range _))
  have := card_le_card sub
  omega

/-- Combining the structural result with the sharp deficit bound. -/
private theorem binary_lift_with_deficit [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (size : A.card = r+1)
    (eq : m + 2^j = 2^r) (hj : j < r)
    (down : AffineEquivalent (A.image (foldMap m)) (binaryCoins r m)) :
    AffineEquivalent A (binaryCoins (r+1) (2*m)) ∧
      2*m + 2^(j+1) = 2^(r+1) ∧ 2^(j+1) ≤ r+1 := by
  have lifted := binary_lift hv size eq hj down
  have next : 2*m + 2^(j+1) = 2^(r+1) := by
    rw [pow_succ, pow_succ]
    omega
  exact ⟨lifted, next, valid_binary_deficit next (Nat.succ_lt_succ hj) (lifted.valid hv)⟩

end Research.Modulus
end

section
/-
The exceptional cycle with the involution admits no antipodal lift.
The proof applies to all cycle lengths at least three, with no parity
restriction on the length of the full board.
-/

namespace Research.Modulus
open Finset

variable {N h r : ℕ}

/-- The cyclic part of cycleWithInvolution, written at a generic modulus. -/
private def evenCycle (r N : ℕ) : Finset (ZMod N) :=
  (binaryCoins r N).image (fun x => 2*x)

private theorem mem_evenCycle {x : ZMod N} :
    x ∈ evenCycle r N ↔ ∃ i < r, (2 : ZMod N)^(i+1) = x := by
  simp [evenCycle,binaryCoins,mem_image,pow_succ']

private theorem evenCycle_card (large : 2^r ≤ N) : (evenCycle r N).card = r := by
  have large' : 2^((r+1)-1) ≤ N := by simpa
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range (r+1)) :=
    card_image_iff.mp ((binaryCoins_card_of_large large').trans (card_range _).symm)
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  rw [e, card_image_of_injOn,card_range]
  intro i hi j hj he
  exact Nat.succ.inj (inj (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
                            (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj))) he)

private theorem evenCycle_stable (eq : N + 2 = 2^(r+1)) (hr : 0 < r) :
    (evenCycle r N).image (fun x => x+x) = evenCycle r N := by
  have wrap : (2 : ZMod N)^(r+1) = 2 := by
    simpa using binary_wrap (m := N) (j := 1) (r := r+1) (by simpa)
  symm
  apply eq_of_subset_of_card_le _ card_image_le
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
  cases i with
  | zero =>
    have last : (2 : ZMod N)^r ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨r-1,by omega,by rw [Nat.sub_add_cancel hr]⟩
    exact mem_image.mpr ⟨_,last,by rw [← two_mul, ← pow_succ',wrap,pow_one]⟩
  | succ i =>
    have prev : (2 : ZMod N)^(i+1) ∈ evenCycle r N :=
      mem_evenCycle.mpr ⟨i,by omega,rfl⟩
    exact mem_image.mpr ⟨_,prev,by rw [← two_mul, ← pow_succ']⟩

private theorem involution_outside_stable {C : Finset (ZMod N)}
    (cycle : C.image (fun x => x+x) = C)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0) : t ∉ C := by
  intro ht
  have z : (0 : ZMod N) ∈ C := by
    rw [← cycle]
    exact mem_image.mpr ⟨t,ht,order⟩
  have inj : Set.InjOn (fun x : ZMod N => x+x) ↑C := card_image_iff.mp (by rw [cycle])
  exact hn (inj ht z (by simpa))

/-- The downstairs cycle at modulus 2h, h+1 = 2^r, with the
involution inserted, is terminal even after an affine change. -/
private theorem even_exception_terminal [NeZero h]
    {A : Finset (ZMod (2*(2*h)))} (hv : Valid A) (hn : ¬ DoubleInj A)
    (eq : h+1 = 2^r) (hr : 3 ≤ r)
    (down : AffineEquivalent (A.image (foldMap (2*h)))
      (insert (h : ZMod (2*h)) (evenCycle r (2*h)))) : False := by
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have large : 2^r ≤ 2*h := by have := NeZero.pos h; omega
  have stable := evenCycle_stable mod (by omega)
  have out := involution_outside_stable stable (half_add_half h) half_ne_zero
  obtain ⟨A',ae,proj⟩ := lift_affine_equivalence (dvd_mul_left (2*h) 2) down
  exact cycle_involution_terminal (ae.valid hv) (fun hd => hn (ae.symm.doubleInj hd))
    half_ne_zero (half_add_half h) out (by rw [evenCycle_card large]; exact hr) stable proj

private theorem cycleWithInvolution_terminal {n : ℕ} (hn : 4 ≤ n)
    {A : Finset (ZMod (2*(2*(2^(n-1)-1))))} (hv : Valid A) (nd : ¬ DoubleInj A)
    (down : AffineEquivalent (A.image (foldMap (2*(2^(n-1)-1))))
      (cycleWithInvolution n)) : False := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n-1 by omega)
  have : NeZero (2^(n-1)-1) := ⟨by omega⟩
  exact even_exception_terminal hv nd (r := n-1) (by omega) (by omega) down

end Research.Modulus
end

section
/-
The unrestricted classification and lower bound follow from the
injective base theorem and precisely stated small-board facts.
These are arguments of the theorems below, never axioms.
-/

namespace Research.Modulus
open Finset

/-- A board equivalent to the first n powers at binary deficit 2^j. -/
private def BinaryForm {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ j : ℕ, j < A.card ∧ N + 2^j = 2^A.card ∧ 2^j ≤ A.card ∧
    AffineEquivalent A (binaryCoins A.card N)

/-- The exception at even length is a binary cycle with its
involution. Using the ambient modulus in both arguments avoids casts. -/
private def EvenException {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Even A.card ∧ ∃ h : ℕ, N = 2*h ∧ h+1 = 2^(A.card-1) ∧
    AffineEquivalent A (insert (h : ZMod N) (evenCycle (A.card-1) N))

/-- The noncomputational input needed for boards of at least six
labels. At injective doubling only the odd binary cycle or the even
exception can remain. -/
private def InjectiveBaseTheorem : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → N < 2^A.card →
    Valid A → DoubleInj A →
      (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A

/-- Exactly the small-size consequences needed by the induction.
In the second line only boards with a valid six-label lift are tested. -/
private def SmallReduction : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 2 ≤ A.card → A.card ≤ 5 →
    N < 2^A.card → Valid A → threshold A.card ≤ N) ∧
  (∀ (m : ℕ) (A : Finset (ZMod (2*m))), 0 < m → m < 32 → A.card = 6 →
    Valid A → ¬ DoubleInj A → BinaryForm (A.image (foldMap m)))

/-- If the projected board has either classified form then the
lift is binary. The exceptional alternative is terminal. -/
private theorem classified_lift {m : ℕ} [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A) (size : 6 ≤ A.card)
    (down : BinaryForm (A.image (foldMap m)) ∨ EvenException (A.image (foldMap m))) :
    BinaryForm A := by
  obtain ⟨_,card⟩ := fold_preserves hv hn
  rcases down with ⟨j,hj,eq,_,aff⟩ | ⟨_,h,rfl,eq,aff⟩
  · obtain ⟨lifted,mod,bound⟩ := binary_lift_with_deficit hv card.symm eq hj aff
    refine ⟨j+1,by omega,?_,by omega,?_⟩
    · rwa [← card]
    · rwa [← card]
  · have hh := NeZero.pos (2*h)
    have : NeZero h := ⟨by omega⟩
    exact (even_exception_terminal hv hn eq (by omega) aff).elim

/-- Descent from any size at least six to the injective cases
and the small boundary. The last lift cannot pass through an
exceptional cycle. -/
private theorem classification_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) {N : ℕ} {A : Finset (ZMod N)}
    (hN : 0 < N) (size : 6 ≤ A.card) (short : N < 2^A.card)
    (hv : Valid A) : BinaryForm A ∨ EvenException A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases inj : DoubleInj A
    · rcases base N A hN size short hv inj with ⟨mod,aff⟩ | exc
      · exact Or.inl ⟨0,by omega,by simpa,by rw [pow_zero]; omega,aff⟩
      · exact Or.inr exc
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj inj
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨vb,card⟩ := fold_preserves hv inj
    have smallM : m < 2^(A.image (foldMap m)).card := by
      rw [← card,pow_succ] at short
      omega
    apply Or.inl
    apply classified_lift hv inj size
    by_cases six : A.card = 6
    · have eq : (A.image (foldMap m)).card = 5 := by omega
      rw [eq] at smallM
      exact Or.inl (small.2 m A hm smallM six hv inj)
    · exact ih m (by omega) hm (by omega) smallM vb

private theorem threshold_of_deficit {n N j : ℕ} (eq : N + 2^j = 2^n) (bound : 2^j ≤ n) :
    threshold n ≤ N := by
  have step := Nat.le_log_of_pow_le (by decide : 1 < 2) bound
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) step
  unfold threshold
  omega

private theorem threshold_of_classified {N : ℕ} {A : Finset (ZMod N)}
    (size : 2 ≤ A.card) (forms : BinaryForm A ∨ EvenException A) :
    threshold A.card ≤ N := by
  rcases forms with ⟨j,_,eq,bound,_⟩ | ⟨_,h,rfl,eq,_⟩
  · exact threshold_of_deficit eq bound
  · apply threshold_of_deficit (j := 1) _ (by simpa)
    have p : 2^A.card = 2^(A.card-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    rw [p,pow_one]
    omega

/-- The full minimum conjecture as stated in Research.lean, with
the remaining input statements visible in its type. -/
private theorem minimum_of_injective_base (base : InjectiveBaseTheorem)
    (small : SmallReduction) : MinimumConjecture := by
  intro n N hn hN lt A card hv
  subst n
  have short : N < 2^A.card := lt.trans_le (Nat.sub_le _ _)
  apply (not_lt_of_ge _ lt)
  by_cases size : A.card ≤ 5
  · exact small.1 N A hN hn size short hv
  · exact threshold_of_classified hn
      (classification_of_injective_base base small hN (by omega) short hv)

end Research.Modulus
end

section
/-
Recognition of the two stable branches in the original cyclic
group. The generator and the involution are normalized by the
same unit.
-/

namespace Research.Modulus
open Finset

variable {N m : ℕ}

private theorem gcd_of_order [NeZero N] {g : ZMod N} {d : ℕ}
    (eq : N = d * addOrderOf g) : N.gcd g.val = d := by
  have product := Nat.div_mul_cancel (Nat.gcd_dvd_left N g.val)
  rw [← ZMod.addOrderOf_coe _ (NeZero.ne N),ZMod.natCast_zmod_val] at product
  have pos : 0 < addOrderOf g := by
    have := NeZero.pos N
    by_contra! h
    rw [show addOrderOf g = 0 by omega,mul_zero] at eq
    omega
  exact Nat.mul_left_cancel pos (product.trans (eq.trans (Nat.mul_comm ..)))

private theorem unit_of_order [NeZero N] {g : ZMod N} (eq : addOrderOf g = N) :
    IsUnit g := by
  have gcd := gcd_of_order (g := g) (d := 1) (by rw [one_mul,eq])
  have unit := (ZMod.isUnit_iff_coprime g.val N).mpr
    (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,gcd]))
  rwa [ZMod.natCast_zmod_val] at unit

private theorem twice_unit_of_order [NeZero m] {g : ZMod (2*m)}
    (eq : addOrderOf g = m) : ∃ u : ZMod (2*m), IsUnit u ∧ 2*u = g := by
  have gcd := gcd_of_order (g := g) (d := 2) (by rw [eq])
  have div := Nat.gcd_dvd_right (2*m) g.val
  rw [gcd] at div
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.gcd_mul_left] at gcd
  have cop : m.gcd k = 1 := Nat.mul_left_cancel (by decide : 0 < 2)
    (gcd.trans (by simp))
  have small : IsUnit (k : ZMod m) :=
    (ZMod.isUnit_iff_coprime k m).mpr (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,cop]))
  obtain ⟨u,hu,proj⟩ := exists_unit_lift (dvd_mul_left m 2) small
  have same : foldMap m u = foldMap m (k : ZMod (2*m)) := by rw [map_natCast]; exact proj
  refine ⟨u,hu,?_⟩
  rw [two_mul u,(foldMap_eq_iff ..).mp same,← Nat.cast_add,← two_mul k,← hk,ZMod.natCast_zmod_val]

private theorem unit_fixes_half [NeZero m] {u : ZMod (2*m)} (unit : IsUnit u) :
    u * (m : ZMod (2*m)) = m := by
  apply (foldMap_kernel _ (by rw [map_mul,map_natCast,ZMod.natCast_self,mul_zero])).resolve_left
  intro zero
  exact half_ne_zero (unit.mul_right_injective (zero.trans (mul_zero _).symm))

namespace Orbit

variable [NeZero N] {A C : Finset (ZMod N)} {g t : ZMod N}

private theorem order_divides (g : ZMod N) : addOrderOf g ∣ N := by
  have h := addOrderOf_dvd_card (x := g)
  rwa [ZMod.card] at h

private theorem Stable.binary (h : Stable A A) (inj : DoubleInj A)
    (hg : g ∈ A) (short : N < 2^A.card) :
    N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N) := by
  have ord := h.order inj hg
  have hn := NeZero.pos N
  have eq := Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) (order_divides g) (by omega)
  have size := card_pos.mpr (show A.Nonempty from ⟨g,hg⟩)
  have large := large_binary_modulus (N := N) (j := 0) (n := A.card) (by rw [pow_zero]; omega) size
  exact ⟨by omega,(affine_binary_of_unit_closed large rfl
    ⟨g,hg,unit_of_order eq.symm⟩ (fun _ hx => h.closed hx)).symm⟩

private theorem modulus_with_involution {p : ℕ} (size : 2 ≤ p) (ord : addOrderOf g + 1 = 2^p)
    (nz : t ≠ 0) (order : t+t = 0) (short : N < 2^(p+1)) :
    ∃ m : ℕ, addOrderOf g = m ∧ N = 2*m := by
  have half := double_collision (x := t) (y := 0) (by simpa) nz
  rw [sub_zero] at half
  have dp : 2 ∣ N := ⟨t.val,half.symm⟩
  have odd : Odd (addOrderOf g) := by
    have eq : 2^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact ⟨2^(p-1)-1,by omega⟩
  have dvd := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd dp (order_divides g)
  have floor := Nat.pow_le_pow_right (by decide : 0 < 2) size
  rw [pow_succ] at short
  exact ⟨addOrderOf g,rfl,Nat.eq_of_dvd_of_lt_two_mul (NeZero.ne N) dvd (by omega)⟩

private theorem Stable.even_normalization [NeZero m]
    {A C : Finset (ZMod (2*m))} {g : ZMod (2*m)}
    (h : Stable A C) (inj : DoubleInj A) (hg : g ∈ C) (ord : addOrderOf g = m)
    (full : A = insert (m : ZMod (2*m)) C) :
    AffineEquivalent A (insert (m : ZMod (2*m)) (evenCycle C.card (2*m))) := by
  obtain ⟨u,unit,mult⟩ := twice_unit_of_order ord
  have e : (evenCycle C.card (2*m)).image (fun x => u*x+0) = C := by
    have orbit := (h.orbit inj hg).2
    rw [evenCycle,binaryCoins,image_image,image_image]
    apply Eq.trans _ orbit
    congr 1
    funext k
    simp only [Function.comp_apply,iterate,← mult]
    ring
  apply AffineEquivalent.symm
  refine ⟨u,0,unit,?_⟩
  rw [image_insert,e,add_zero,unit_fixes_half unit]
  exact full.symm

private theorem Stable.even (h : Stable A C) (large : 2 ≤ C.card)
    (inj : DoubleInj A) (hg : g ∈ C) (short : N < 2^A.card)
    (out : t ∉ C) (nz : t ≠ 0) (order : t+t = 0) (eq : A = insert t C)
    (odd : Odd C.card) : EvenException A := by
  have size : A.card = C.card+1 := by rw [eq,card_insert_of_notMem out]
  rw [size] at short
  have ord := h.order inj hg
  obtain ⟨m,hm,mod⟩ := modulus_with_involution large ord nz order short
  subst N
  have : NeZero m := ⟨by have := NeZero.pos (2*m); omega⟩
  have half : t = (m : ZMod (2*m)) :=
    (foldMap_kernel _ ((foldMap_eq_zero_iff _).mpr order)).resolve_left nz
  have normal := h.even_normalization inj hg hm (by rw [← half]; exact eq)
  have parity : Even (C.card+1) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k+1,by omega⟩
  unfold EvenException
  rw [size,Nat.add_sub_cancel]
  exact ⟨parity,m,rfl,by omega,normal⟩

end Orbit
end Research.Modulus
end

section
/-
The four-successive-label theorem, including affine translation.
There is no classification assumption in this file.
-/

namespace Research.Modulus
open Finset

variable {N : ℕ} [NeZero N] {A C : Finset (ZMod N)} {g c : ZMod N}

/-- The two injective basic forms follow from any stable subset
of size at least four. -/
private theorem Orbit.Stable.basic (h : Orbit.Stable A C) (large : 4 ≤ C.card)
    (short : N < 2^A.card) (inj : DoubleInj A) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  have closed := h.closure large short inj
  rcases h.shape (by omega) inj closed with equal | ⟨t,out,nz,order,eq,odd⟩
  · subst C
    exact Or.inl (h.binary inj hx short)
  · exact Or.inr (h.even (by omega) inj hx short out nz order eq odd)

/-- Four distinct successive labels at the zero center. -/
private theorem four_path_basic_zero (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  obtain ⟨C,sub,large,cycle⟩ := four_path_cycle short hv inj path nd
  exact Orbit.Stable.basic ⟨hv,sub,cycle⟩ large short inj

/-- Four distinct successive labels at any affine doubling center.
The board size follows only from the displayed labels. -/
private theorem four_path_classification (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A) (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A := by
  let B := A.image (fun x => 1*x+(-c))
  have aff : AffineEquivalent A B := ⟨1,-c,isUnit_one,rfl⟩
  have inside (x) (hx : x ∈ [g,2*g,4*g,8*g]) : x ∈ B :=
    mem_image.mpr ⟨x+c,path x hx,by simp⟩
  have small : N < 2^B.card := by rwa [← aff.card_eq]
  have result := four_path_basic_zero small (aff.valid hv) (aff.doubleInj inj) inside nd
  unfold EvenException at result ⊢
  rw [← aff.card_eq] at result
  rcases result with ⟨mod,pow⟩ | ⟨even,h,eq,mersenne,cyc⟩
  · exact Or.inl ⟨mod,aff.trans pow⟩
  · exact Or.inr ⟨even,h,eq,mersenne,aff.trans cyc⟩

/-- Interface at the size used in the injective classification. -/
private theorem four_path_basic (_size : 6 ≤ A.card)
    (short : N < 2^A.card) (hv : Valid A) (inj : DoubleInj A)
    {c g : ZMod N} (path : ∀ x ∈ [g,2*g,4*g,8*g], x+c ∈ A)
    (nd : [g,2*g,4*g,8*g].Nodup) :
    (N+1 = 2^A.card ∧ AffineEquivalent A (binaryCoins A.card N)) ∨ EvenException A :=
  four_path_classification short hv inj path nd

end Research.Modulus
end

section
open Finset Arxiv.«2607.08366» Research.Modulus

private theorem valid_iff_isValidMod {N : ℕ} {A : Finset (ZMod N)} : Valid A ↔ IsValidMod A := by
  constructor <;> intro hv w hlen hsum
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2.H1 := by
  intro M _ A hvm hinj short miss c b hb ha hd nd
  have hv : Valid A := valid_iff_isValidMod.mpr hvm
  let g : ZMod M := b - c
  have e : [g, 2 * g, 4 * g, 8 * g].map (· + c) =
      [b, b + b - c, (b + b - c) + (b + b - c) - c,
       ((b + b - c) + (b + b - c) - c) + ((b + b - c) + (b + b - c) - c) - c] := by
    simp only [g, List.map_cons, List.map_nil, List.cons.injEq]
    exact ⟨by ring, by ring, by ring, by ring, trivial⟩
  have inside (x : ZMod M) (hx : x ∈ [g, 2 * g, 4 * g, 8 * g]) : x + c ∈ A := by
    have mem := List.mem_map_of_mem (f := fun a => a + c) hx
    rw [e] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.elim (fun h => h.symm ▸ (mem_filter.mp hb).1) (fun h =>
      h.elim (fun k => k.symm ▸ (mem_filter.mp hb).2) (fun k =>
        k.elim (fun t => t.symm ▸ (mem_filter.mp ha).2) (fun t => t.symm ▸ (mem_filter.mp hd).2)))
  have nodup : [g, 2 * g, 4 * g, 8 * g].Nodup := List.Nodup.of_map (fun a => a + c) (by rwa [e])
  exact miss (four_path_classification short hv hinj inside nodup)

end
