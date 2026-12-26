import OMAStatements.S_sync_rank_conjecture
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_sync_rank_conjecture_R2
open OMA.S_sync_rank_conjecture
open Finset

-- The synchronizing and higher-rank cases of the strongly connected core.
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → rank δ m = 1 → 2 ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m → 2 * rank δ m ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

variable {n k : ℕ} {δ : Aut n k} {m : List (Fin k)} {S : Finset (Fin n)}

private def ClosedUnder (δ : Aut n k) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ a, δ x a ∈ S

private lemma runs (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := by
  simp only [act, List.foldl_append]

private lemma images (δ : Aut n k) (S : Finset (Fin n)) (u v : List (Fin k)) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f => S.image f) (funext (runs δ u v))

private lemma stays (h : ClosedUnder δ S) (w : List (Fin k)) :
    S.image (act δ w) ⊆ S := by
  apply image_subset_iff.mpr
  intro x hx
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih _ (h x hx a)

private lemma squareBound (a b : ℕ) : a^2 + b^2 ≤ (a + b)^2 := by
  calc a^2 + b^2 ≤ a^2 + b^2 + 2*a*b := Nat.le_add_right _ _
    _ = (a + b)^2 := by ring

private def Solved (n k : ℕ) : Prop :=
  ∀ δ : Aut n k, 1 ≤ n →
    ∃ w, (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2

-- Transport a closed transition system to the finite ordinal of its size.
private lemma restrictWord (ih : ∀ j < n, Solved j k) (h : ClosedUnder δ S)
    (hp : 0 < S.card) (hl : S.card < n) :
    ∃ w, (∀ v, (S.image (act δ w)).card ≤ (S.image (act δ v)).card) ∧
      w.length ≤ (S.card - (S.image (act δ w)).card)^2 := by
  let e := S.equivFin
  let f : Fin S.card → Fin n := fun i => (e.symm i).val
  let g : Aut S.card k := fun i a => e ⟨δ (f i) a, h _ (e.symm i).property a⟩
  have step (i a) : f (g i a) = δ (f i) a := by simp [g, f]
  have run (w : List (Fin k)) (i) : f (act g w i) = act δ w (f i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w recw =>
      change f (act g w (g i a)) = act δ w (δ (f i) a)
      rw [recw, step]
  have onto : univ.image f = S := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e.symm i).property
    · intro hx
      exact mem_image.mpr ⟨e ⟨x, hx⟩, mem_univ _, by simp [f]⟩
  have inj : Function.Injective f := fun _ _ eq => e.symm.injective (Subtype.ext eq)
  have size (w) : rank g w = (S.image (act δ w)).card := by
    have eq : f ∘ act g w = act δ w ∘ f := funext (run w)
    unfold rank
    rw [← card_image_of_injective (univ.image (act g w)) inj, image_image, eq,
      ← image_image, onto]
  obtain ⟨w, hw, len⟩ := ih _ hl g hp
  exact ⟨w, fun v => by rw [← size, ← size]; exact hw v, by rw [← size]; exact len⟩

-- Grow the forward ball from all current outside states until it hits S.
private lemma hit (hm : univ.image (act δ m) ⊆ S) (A : Finset (Fin n))
    (ha : A.Nonempty) (ha' : A ⊆ univ \ S) :
    ∃ x ∈ A, ∃ w, act δ w x ∈ S ∧ w.length + A.card ≤ (univ \ S).card + 1 := by
  classical
  let B := fun i : ℕ => univ.filter fun y =>
    ∃ x ∈ A, ∃ w, act δ w x = y ∧ w.length ≤ i
  have start : A ⊆ B 0 := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, x, hx, [], rfl, le_rfl⟩
  let t := (univ \ S).card
  by_contra bad
  have outside (i : ℕ) (hi : i + A.card ≤ t + 1) : B i ⊆ univ \ S := by
    intro y hy
    obtain ⟨_, x, hx, w, rfl, hw⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => bad ⟨x, hx, w, h, by omega⟩⟩
  have grow (i : ℕ) (hi : i + A.card ≤ t + 1) : i + A.card ≤ (B i).card := by
    induction i with
    | zero => simpa using card_le_card start
    | succ i reci =>
      have sub : B i ⊆ B (i+1) := by
        intro y hy
        obtain ⟨_, x, hx, w, eq, hw⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_univ _, x, hx, w, eq, by omega⟩
      have strict : (B i).card < (B (i+1)).card := by
        apply card_lt_card
        refine ⟨sub, fun back => ?_⟩
        have cl : ClosedUnder δ (B i) := by
          intro y hy a
          obtain ⟨_, x, hx, w, rfl, hw⟩ := mem_filter.mp hy
          apply back
          exact mem_filter.mpr ⟨mem_univ _, x, hx, w ++ [a], runs δ w [a] x, by simp [hw]⟩
        obtain ⟨x, hx⟩ := ha
        have bx : x ∈ B i := mem_filter.mpr ⟨mem_univ _, x, hx, [], rfl, Nat.zero_le _⟩
        exact (mem_sdiff.mp (outside i (by omega)
          (stays cl m (mem_image_of_mem _ bx)))).2 (hm (mem_image_of_mem _ (mem_univ x)))
      have := reci (by omega)
      omega
  have ha0 : A.card ≤ t := card_le_card ha'
  have hi : t + 1 - A.card + A.card ≤ t + 1 := by omega
  have hle : t + 1 - A.card + A.card ≤ t :=
    (grow _ hi).trans (card_le_card (outside _ hi))
  omega

private lemma cost (s b t l : ℕ) (hs : s ≤ t) (hb : b < s) (hl : l + s ≤ t + 1) :
    2*l + (2*t+1)*b + s*s ≤ (2*t+1)*s + b*b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ s from hb)
  nlinarith only [hl, Nat.zero_le (c*d), Nat.zero_le (c*c), Nat.zero_le c]

private lemma absorb (cl : ClosedUnder δ S) (hm : univ.image (act δ m) ⊆ S) :
    ∃ w, univ.image (act δ w) ⊆ S ∧ 2*w.length ≤ (n-S.card)*(n-S.card+1) := by
  let t := (univ \ S).card
  have aux (s : ℕ) (P : Finset (Fin n)) (eq : (P \ S).card = s) :
      ∃ w, P.image (act δ w) ⊆ S ∧ 2*w.length + s*s ≤ (2*t+1)*s := by
    induction s using Nat.strongRecOn generalizing P with
    | ind s ih =>
      by_cases z : s = 0
      · refine ⟨[], ?_, by simp [z]⟩
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        change x ∈ S
        by_contra hn
        have := card_pos.mpr (show (P \ S).Nonempty from ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩)
        omega
      have sub : P \ S ⊆ univ \ S := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
      have st : s ≤ t := by rw [← eq]; exact card_le_card sub
      obtain ⟨x, hx, u, hu, len⟩ := hit hm _ (card_pos.mp (by omega : 0 < (P \ S).card)) sub
      let B := P.image (act δ u)
      have small : (B \ S).card < s := by
        have incl : B \ S ⊆ ((P \ S).erase x).image (act δ u) := by
          intro y hy
          obtain ⟨hB, hn⟩ := mem_sdiff.mp hy
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
          have ne : p ≠ x := by rintro rfl; exact hn hu
          exact mem_image.mpr ⟨p, mem_erase.mpr ⟨ne, mem_sdiff.mpr
            ⟨hp, fun h => hn (stays cl u (mem_image_of_mem _ h))⟩⟩, rfl⟩
        rw [← eq]
        exact ((card_le_card incl).trans card_image_le).trans_lt (card_erase_lt_of_mem hx)
      obtain ⟨v, hv, lv⟩ := ih _ small B rfl
      refine ⟨u ++ v, by rw [images]; exact hv, ?_⟩
      rw [List.length_append, Nat.mul_add]
      have := cost s _ t u.length st small (by rw [← eq]; exact len)
      omega
  have ht : t = n - S.card := by
    unfold t
    rw [card_sdiff_of_subset (subset_univ S), card_fin]
  obtain ⟨w, hw, lw⟩ := aux t univ rfl
  refine ⟨w, hw, ?_⟩
  rw [← ht]
  nlinarith only [lw]

private lemma properUnion (ih : ∀ j < n, Solved j k) (cl : ClosedUnder δ S)
    (hp : 0 < S.card) (hl : S.card < n) (hm : univ.image (act δ m) ⊆ S) :
    ∃ w, (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2 := by
  obtain ⟨u, hu, lu⟩ := absorb cl hm
  obtain ⟨v, hv, lv⟩ := restrictWord ih cl hp hl
  have le : rank δ (u ++ v) ≤ (S.image (act δ v)).card := by
    unfold rank
    rw [images]
    exact card_le_card (image_subset_image hu)
  refine ⟨u ++ v, fun z => le.trans ((hv z).trans
    (card_le_card (image_subset_image (subset_univ S)))), ?_⟩
  have lt : u.length ≤ (n-S.card)^2 := by
    have pos : 1 ≤ n-S.card := by omega
    nlinarith only [lu, Nat.mul_le_mul_left (n-S.card) pos]
  rw [List.length_append]
  have sv : (S.image (act δ v)).card ≤ S.card := card_image_le
  exact (Nat.add_le_add lt lv).trans ((squareBound _ _).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma splitClosed (ih : ∀ j < n, Solved j k) {T : Finset (Fin n)}
    (cs : ClosedUnder δ S) (ct : ClosedUnder δ T) (hs : S.Nonempty) (ht : T.Nonempty)
    (cover : S ∪ T = univ) (dis : Disjoint S T) :
    ∃ w, (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2 := by
  have total : n = S.card + T.card := by rw [← card_union_of_disjoint dis, cover, card_fin]
  have ps := card_pos.mpr hs
  have pt := card_pos.mpr ht
  obtain ⟨u, hu, lu⟩ := restrictWord ih cs ps (by omega)
  obtain ⟨v, hv, lv⟩ := restrictWord ih ct pt (by omega)
  have add (w) : rank δ w = (S.image (act δ w)).card + (T.image (act δ w)).card := by
    unfold rank
    rw [← cover, image_union, card_union_of_disjoint (dis.mono (stays cs w) (stays ct w))]
  have le : rank δ (u ++ v) ≤ (S.image (act δ u)).card + (T.image (act δ v)).card := by
    rw [add, images, images δ T]
    exact Nat.add_le_add card_image_le (card_le_card (image_subset_image (stays ct u)))
  refine ⟨u ++ v, fun w => by rw [add w]; exact le.trans (Nat.add_le_add (hu w) (hv w)), ?_⟩
  have su : (S.image (act δ u)).card ≤ S.card := card_image_le
  have tv : (T.image (act δ v)).card ≤ T.card := card_image_le
  rw [List.length_append]
  exact (Nat.add_le_add lu lv).trans ((squareBound _ _).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma minimumImage (hm : ∀ v, rank δ m ≤ rank δ v)
    {u : List (Fin k)} (hu : rank δ u = rank δ m) (w : List (Fin k)) :
    rank δ (u ++ w) = rank δ m := by
  apply Nat.le_antisymm _ (hm _)
  rw [← hu]
  unfold rank
  rw [images]
  exact card_image_le

private lemma injects (hm : ∀ v, rank δ m ≤ rank δ v)
    {u : List (Fin k)} (hu : rank δ u = rank δ m) (w : List (Fin k)) :
    Set.InjOn (act δ w) (↑(univ.image (act δ u)) : Set (Fin n)) := by
  apply injOn_of_card_image_eq
  rw [← images]
  exact (minimumImage hm hu w).trans hu.symm

-- A minimum image through x is permuted by a letter followed by its defining word.
private lemma closedComplement (hm : ∀ v, rank δ m ≤ rank δ v)
    (cov : ∀ x, ∃ u, rank δ u = rank δ m ∧ x ∈ univ.image (act δ u))
    (cl : ClosedUnder δ S) : ClosedUnder δ (univ \ S) := by
  intro x hx a
  refine mem_sdiff.mpr ⟨mem_univ _, fun ha => ?_⟩
  obtain ⟨u, hu, hxu⟩ := cov x
  let R := univ.image (act δ u)
  let f := act δ (a :: u)
  have maps (y) (hy : δ y a ∈ S) : f y ∈ R ∩ S :=
    mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ (δ y a)), stays cl u (mem_image_of_mem _ hy)⟩
  have sub : (R ∩ S).image f ⊆ R ∩ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact maps z (cl z (mem_inter.mp hz).2 a)
  have inj : Set.InjOn f (↑(R ∩ S) : Set (Fin n)) :=
    fun _ hp _ hq => injects hm hu (a :: u) (mem_inter.mp hp).1 (mem_inter.mp hq).1
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  obtain ⟨z, hz, he⟩ := mem_image.mp (show f x ∈ (R ∩ S).image f by rw [eq]; exact maps x ha)
  have zx : z = x := injects hm hu (a :: u) (mem_inter.mp hz).1 hxu he
  exact (mem_sdiff.mp hx).2 (zx ▸ (mem_inter.mp hz).2)

-- Delete one common point. Its old successor replaces it as a target.
private lemma deletePoint (ih : ∀ j < n, Solved j k) (hn : 2 ≤ n)
    (hm : ∀ v, rank δ m ≤ rank δ v)
    (cov : ∀ x, ∃ u, rank δ u = rank δ m ∧ x ∈ univ.image (act δ u))
    (p : Fin n) (common : ∀ u, rank δ u = rank δ m → p ∈ univ.image (act δ u)) :
    ∃ w, (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2 := by
  have present (u) : p ∈ univ.image (act δ u) := by
    have h := common (m ++ u) (minimumImage hm rfl u)
    rw [images] at h
    exact image_subset_image (subset_univ _) h
  have sep (x) (a) (ne : x ≠ p) : δ x a ≠ δ p a := by
    obtain ⟨u, hu, hx⟩ := cov x
    exact fun e => ne (injects hm hu [a] hx (common u hu) e)
  let V := (univ : Finset (Fin n)).erase p
  let g : Aut n k := fun x a => if δ x a = p then δ p a else δ x a
  have cl : ClosedUnder g V := by
    intro x hx a
    have h := sep x a (mem_erase.mp hx).1
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    unfold g
    split
    · rename_i eq
      exact fun e => h (eq.trans e.symm)
    · assumption
  have project (u) : V.image (act g u) = (univ.image (act δ u)).erase p := by
    induction u using List.reverseRecOn with
    | nil =>
      have hg : act g [] = id := rfl
      have hd : act δ [] = id := rfl
      simp [V, hg, hd]
    | append_singleton u a recu =>
      have hp := present (u ++ [a])
      rw [images] at hp
      rw [images, images δ, recu]
      let P := univ.image (act δ u)
      change (P.erase p).image (fun x => g x a) = (P.image (fun x => δ x a)).erase p
      change p ∈ P.image (fun x => δ x a) at hp
      apply Finset.ext
      intro y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨ne, hP⟩ := mem_erase.mp hx
        refine mem_erase.mpr ⟨(mem_erase.mp (cl x (mem_erase.mpr ⟨ne, mem_univ _⟩) a)).1, ?_⟩
        by_cases e : δ x a = p
        · exact mem_image.mpr ⟨p, present u, by simp [g, e]⟩
        · exact mem_image.mpr ⟨x, hP, by simp [g, e]⟩
      · intro hy
        obtain ⟨ne, hP⟩ := mem_erase.mp hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hP
        by_cases e : x = p
        · subst x
          obtain ⟨z, hz, ez⟩ := mem_image.mp hp
          have nz : z ≠ p := by rintro rfl; exact ne ez
          exact mem_image.mpr ⟨z, mem_erase.mpr ⟨nz, hz⟩, by simp [g, ez]⟩
        · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨e, hx⟩, by simp [g, ne]⟩
  have size (u) : (V.image (act g u)).card + 1 = rank δ u := by
    rw [project]
    exact card_erase_add_one (present u)
  have cv : V.card + 1 = n := (card_erase_add_one (mem_univ p)).trans (card_fin n)
  obtain ⟨w, hw, lw⟩ := restrictWord ih cl (by omega) (by omega)
  refine ⟨w, fun v => by rw [← size w, ← size v]; exact Nat.add_le_add (hw v) le_rfl, ?_⟩
  rwa [show n - rank δ w = V.card - (V.image (act g w)).card by have := size w; omega]

-- Each fibre has a representative outside a fixed minimum image.
private lemma doubleBound (hm : ∀ v, rank δ m ≤ rank δ v)
    (miss : ∀ x, ∃ u, rank δ u = rank δ m ∧ x ∉ univ.image (act δ u)) :
    2 * rank δ m ≤ n := by
  let R := univ.image (act δ m)
  have onto (u) (hu : rank δ u = rank δ m) :
      (univ.image (act δ u)).image (act δ m) = R := by
    apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
    rw [← images]
    exact (minimumImage hm hu m).ge
  have sub : R ⊆ (univ \ R).image (act δ m) := by
    intro y hy
    have perm : R.image (act δ m) = R := onto m rfl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show y ∈ R.image (act δ m) by rw [perm]; exact hy)
    obtain ⟨u, hu, hxu⟩ := miss x
    rw [← onto u hu] at hy
    obtain ⟨z, hz, eq⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩, eq⟩
    have zx : z = x := injects hm (u := m) rfl m h hx eq
    exact hxu (zx ▸ hz)
  have h : R.card ≤ (univ \ R).card := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset (subset_univ R), card_fin] at h
  change 2 * R.card ≤ n
  omega

private lemma connectedCase (h₁ : H1) (h₂ : H2) (ih : ∀ j < n, Solved j k)
    (hm : ∀ v, rank δ m ≤ rank δ v) (pos : 1 ≤ rank δ m) (lt : rank δ m < n)
    (cov : ∀ x, ∃ u, rank δ u = rank δ m ∧ x ∈ univ.image (act δ u)) :
    ∃ w, (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w)^2 := by
  classical
  by_cases sc : ∀ p q, ∃ w, act δ w p = q
  · by_cases miss : ∀ x, ∃ u, rank δ u = rank δ m ∧ x ∉ univ.image (act δ u)
    · have bound := doubleBound hm miss
      have core : ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
        by_cases one : rank δ m = 1
        · exact h₁ n k δ m hm one (by omega) sc cov miss
        · exact h₂ n k δ m hm (by omega) bound sc cov miss
      obtain ⟨w, hw, lw⟩ := core
      exact ⟨w, fun v => hw.le.trans (hm v), by rwa [hw]⟩
    · obtain ⟨p, hp⟩ := not_forall.mp miss
      apply deletePoint ih (by omega) hm cov p
      intro u hu
      by_contra h
      exact hp ⟨u, hu, h⟩
  · obtain ⟨p, hp⟩ := not_forall.mp sc
    obtain ⟨q, hq⟩ := not_forall.mp hp
    let A := univ.filter fun x => ∃ w, act δ w p = x
    have cl : ClosedUnder δ A := by
      intro x hx a
      obtain ⟨_, w, rfl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, w ++ [a], runs δ w [a] p⟩
    apply splitClosed ih cl (closedComplement hm cov cl)
    · exact ⟨p, mem_filter.mpr ⟨mem_univ _, [], rfl⟩⟩
    · exact ⟨q, mem_sdiff.mpr ⟨mem_univ _, fun h => hq (mem_filter.mp h).2⟩⟩
    · exact union_sdiff_of_subset (subset_univ A)
    · exact disjoint_sdiff

theorem main : H1 → H2 → type_of% @OMA.S_sync_rank_conjecture.main := by
  classical
  intro h₁ h₂ n k
  change Solved n k
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro δ hn
    have ex : ∃ r, ∃ u, rank δ u = r := ⟨_, [], rfl⟩
    obtain ⟨m, he⟩ := Nat.find_spec ex
    have hm (v) : rank δ m ≤ rank δ v := he.le.trans (Nat.find_min' ex ⟨v, rfl⟩)
    let p : Fin n := ⟨0, hn⟩
    have pos : 1 ≤ rank δ m :=
      card_pos.mpr ⟨act δ m p, mem_image_of_mem _ (mem_univ p)⟩
    by_cases lt : rank δ m < n
    · let U := univ.filter fun x => ∃ u, rank δ u = rank δ m ∧ x ∈ univ.image (act δ u)
      have sub : univ.image (act δ m) ⊆ U :=
        fun _ hx => mem_filter.mpr ⟨mem_univ _, m, rfl, hx⟩
      by_cases full : ∀ x, x ∈ U
      · exact connectedCase h₁ h₂ ih hm pos lt fun x => (mem_filter.mp (full x)).2
      obtain ⟨x, hx⟩ := not_forall.mp full
      have cl : ClosedUnder δ U := by
        intro y hy a
        obtain ⟨_, u, hu, h⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_univ _, u ++ [a], minimumImage hm hu [a], ?_⟩
        rw [images]
        exact mem_image_of_mem (act δ [a]) h
      exact properUnion ih cl (pos.trans (card_le_card sub))
        (by simpa using card_lt_univ_of_notMem hx) sub
    · have empty : rank δ [] ≤ n := card_image_le.trans (card_fin n).le
      exact ⟨[], fun v => empty.trans ((Nat.le_of_not_lt lt).trans (hm v)), Nat.zero_le _⟩

end OMA.R_sync_rank_conjecture_R2
