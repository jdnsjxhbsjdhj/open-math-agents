import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One-vertex extension tables for the maximal triangle-free graphs that avoid an order-ten
-- template. The minimum-degree extension step adapts the sibling order-nine proofs.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
namespace Erdos1182LeafBBH
open SimpleGraph

private theorem saturation_witness {A : Type*} [DecidableEq A] {P : SimpleGraph A}
    (hm : Maximal (fun D : SimpleGraph A => D.CliqueFree 3) P)
    {i j : A} (ne : i≠j) (no : ¬P.Adj i j) : ∃ z, P.Adj i z ∧ P.Adj j z := by
  obtain ⟨s,hx,hy,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) hm ne no
  have hcard := ci.card_eq
  rw [Finset.card_insert_of_notMem hx] at hcard
  have one : s.card=1 := by omega
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  have iz : i≠z := by simpa using hx
  have jz : j≠z := by simpa using hy
  exact ⟨z, ci.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) iz,
    cj.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) jz⟩

private theorem saturated_parent {k : ℕ} {V : Type*} (G : SimpleGraph V) (H : SimpleGraph (Fin (k+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k+1)) => D.CliqueFree 3) H)
    (avoid : ¬ G ⊑ Hᶜ) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P ∧
      (¬ G ⊑ Pᶜ) ∧ (∀ j, j∉S → ∃ i∈S,P.Adj i j) ∧
      (∀ i, i∈S ↔ H.Adj 0 i.succ) ∧
      (∀ i j, H.Adj i.succ j.succ ↔ P.Adj i j ∧ ¬(i∈S ∧ j∈S)) := by
  classical
  let B := H.comap Fin.succ
  let f : Fin k ↪ Fin (k+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have sub : B ↪g H := SimpleGraph.Embedding.comap f H
  have ht : B.CliqueFree 3 := hm.1.comap ⟨sub.toCopy⟩
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P,hBP,hmP⟩ := fam.toFinite.exists_le_maximal (show B∈fam from ht)
  let S := Finset.univ.filter (fun i : Fin k => H.Adj 0 i.succ)
  have mem (i : Fin k) : i∈S ↔ H.Adj 0 i.succ := by simp [S]
  refine ⟨P,S,hmP,fun e => avoid ((e.mono_right (compl_le_compl hBP)).trans
    ⟨(SimpleGraph.Embedding.complEquiv sub).toCopy⟩),?_,mem,?_⟩
  · intro j notin
    have hne : (0 : Fin (k+1)) ≠ j.succ := Fin.ne_of_lt (Fin.succ_pos _)
    obtain ⟨z,zero,jz⟩ := saturation_witness hm hne (fun hj => notin ((mem j).mpr hj))
    refine Fin.cases ?_ (fun i z0 ji => ?_) z zero jz
    · exact fun h => (h.ne rfl).elim
    · exact ⟨i,(mem i).mpr z0, hBP (show B.Adj i j from ji.symm)⟩
  · intro i j
    constructor
    · intro e
      exact ⟨hBP (show B.Adj i j from e), fun ⟨hi,hj⟩ =>
        (H.isIndepSet_neighborSet_of_triangleFree hm.1 0
          ((mem i).mp hi) ((mem j).mp hj) e.ne) e⟩
    · rintro ⟨e,ns⟩
      by_contra no
      obtain ⟨z,iz,jz⟩ := saturation_witness hm (fun h => e.ne (Fin.succ_injective _ h)) no
      refine Fin.cases ?_ (fun l il jl => ?_) z iz jz
      · exact fun h h' => ns ⟨(mem i).mpr h.symm,(mem j).mpr h'.symm⟩
      · exact P.isIndepSet_neighborSet_of_triangleFree hmP.1 l
          (hBP (show B.Adj l i from il.symm)) (hBP (show B.Adj l j from jl.symm)) e.ne e

private theorem mask_of_set {k : ℕ} (U : Finset (Fin k)) :
    ∃ w < 2^k, ∀ x : Fin k, w.testBit x.val = true ↔ x∈U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,Nat.two_pow_pos _,by simp⟩
  | @insert a U fresh ih =>
    obtain ⟨w,_,ew⟩ := ih
    refine ⟨(w ||| 2^a.val)%2^k,Nat.mod_lt _ (Nat.two_pow_pos _),fun x => ?_⟩
    simp only [Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq, Finset.mem_insert,
      ew x,Fin.ext_iff]
    aesop

end Erdos1182LeafBBH

open SimpleGraph Finset


private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private def nbrMask (k p u : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc => if edgeBit p u v then acc ||| (1 <<< v) else acc) 0

private def adjsOf (k p : ℕ) : List ℕ :=
  (List.range k).map (nbrMask k p)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, m => popcount i m + (if m.testBit i then 1 else 0)

private def buildERows (allK s : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | u, a :: rest =>
      (if s.testBit u then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) ::
      buildERows allK s (u + 1) rest

private def buildE (adjs : List ℕ) (allK s : ℕ) : List ℕ :=
  (s <<< 1) :: buildERows allK s 0 adjs

private def Ordered (k p s : ℕ) : Prop :=
  ∀ i j, i < j → j < k → (adjsOf k p).getD i 0 = (adjsOf k p).getD j 0 →
    s.testBit j = true → s.testBit i = true

private lemma edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private lemma testBit_one_shiftLeft (u v : ℕ) : (1 <<< u).testBit v = decide (u = v) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_allK (k v : ℕ) : ((1 <<< k) - 1).testBit v = decide (v < k) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one k v

private lemma testBit_foldr_cond_or {l : List ℕ} {P : ℕ → Bool} {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x = true ∧ (f x).testBit v = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    cases hP : P a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨x, hx, hpx, hfx⟩; exact ⟨x, Or.inr hx, hpx, hfx⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · simp [hP] at hpx
        · exact ⟨x, hx, hpx, hfx⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨x, hx, hpx, hfx⟩ | h)
        · exact ⟨x, Or.inr hx, hpx, hfx⟩
        · exact ⟨a, Or.inl rfl, hP, h⟩
      · rintro ⟨x, rfl | hx, hpx, hfx⟩
        · exact Or.inr hfx
        · exact Or.inl ⟨x, hx, hpx, hfx⟩

private lemma testBit_nbrMask (k p u v : ℕ) :
    (nbrMask k p u).testBit v = true ↔ v < k ∧ edgeBit p u v = true := by
  unfold nbrMask
  rw [testBit_foldr_cond_or]
  constructor
  · rintro ⟨x, hx, he, hbit⟩
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at hbit
    subst hbit
    exact ⟨List.mem_range.mp hx, he⟩
  · rintro ⟨hv, he⟩
    exact ⟨v, List.mem_range.mpr hv, he, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩

private lemma getD_adjsOf {k p u : ℕ} (hu : u < k) :
    (adjsOf k p).getD u 0 = nbrMask k p u := by
  unfold adjsOf
  simp [List.getD_eq_getElem?_getD, hu]

private lemma popcount_eq_card (k m : ℕ) :
    popcount k m = ((Finset.range k).filter (fun i => m.testBit i = true)).card := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : m.testBit k = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

private lemma buildERows_eq_map (allK s : ℕ) (l : List ℕ) (u : ℕ) :
    buildERows allK s u l =
      (List.range l.length).map (fun i =>
        let a := l.getD i 0
        if s.testBit (u + i) then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) := by
  induction l generalizing u with
  | nil => rfl
  | cons a rest ih =>
    simp only [buildERows, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.getD_cons_zero, Nat.add_zero, List.map_map]
    congr 1
    rw [ih (u + 1)]
    apply List.map_congr_left
    intro i _
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]

private lemma getD_buildERows {k p s i' : ℕ} (hi' : i' < k) :
    (buildERows ((1 <<< k) - 1) s 0 (adjsOf k p)).getD i' 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  rw [buildERows_eq_map]
  have hlen : (adjsOf k p).length = k := by simp [adjsOf]
  rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi']), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, getD_adjsOf hi']

private lemma getD_buildE_succ {k p s i' : ℕ} (hi' : i' < k) :
    (buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (i' + 1) 0 =
      if s.testBit i' then ((nbrMask k p i' &&& (((1 <<< k) - 1) ^^^ s)) <<< 1) ||| 1
      else nbrMask k p i' <<< 1 := by
  unfold buildE
  rw [List.getD_cons_succ, getD_buildERows hi']

private lemma testBit_buildE {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = true ↔
      if i = 0 then j ≠ 0 ∧ s.testBit (j - 1) = true
      else if j = 0 then s.testBit (i - 1) = true
      else edgeBit p (i - 1) (j - 1) = true ∧ ¬ (s.testBit (i - 1) = true ∧ s.testBit (j - 1) = true) := by
  cases i with
  | zero =>
    unfold buildE
    simp only [List.getD_cons_zero, ↓reduceIte]
    cases j with
    | zero => simp
    | succ j' => simp [Nat.testBit_shiftLeft]
  | succ i' =>
    have hi' : i' < k := by omega
    rw [getD_buildE_succ hi']
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases j with
    | zero =>
      simp only [↓reduceIte]
      cases hsi : s.testBit i' <;> simp
    | succ j' =>
      have hj' : j' < k := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1j : (1 : ℕ).testBit (j' + 1) = false := by
        simpa [show 0 ≠ j' + 1 by omega] using testBit_one_shiftLeft 0 (j' + 1)
      have hge1 : 1 ≤ j' + 1 := by omega
      cases hsi : s.testBit i'
      · simp only [Bool.false_eq_true, false_and, not_false_eq_true, and_true, ↓reduceIte,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          testBit_nbrMask, hj', true_and]
      · simp only [true_and, ↓reduceIte, Nat.testBit_or, h1j, Bool.or_false,
          Nat.testBit_shiftLeft, hge1, decide_true, Bool.true_and, Nat.add_sub_cancel,
          Nat.testBit_and, Nat.testBit_xor, testBit_allK, hj', decide_true, Bool.and_eq_true,
          testBit_nbrMask, true_and, Bool.true_bne, Bool.not_eq_true']
        cases s.testBit j' <;> simp

private lemma exists_min_deg {m : ℕ} (H : SimpleGraph (Fin (m + 1))) [DecidableRel H.Adj] :
    ∃ v : Fin (m + 1), ∀ u : Fin (m + 1), H.degree v ≤ H.degree u := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (fun u => H.degree u)
    ⟨0, Finset.mem_univ 0⟩
  exact ⟨v, fun u => hv u (Finset.mem_univ u)⟩

private lemma two_mul_min_deg_le {m : ℕ} (H : SimpleGraph (Fin (m + 1))) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (hmin : ∀ u : Fin (m + 1), H.degree 0 ≤ H.degree u) :
    2 * H.degree 0 ≤ m + 1 := by
  by_cases h0 : H.degree 0 = 0
  · omega
  · have hne : (H.neighborFinset 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := H.card_neighborFinset_eq_degree 0
      rw [hempty, Finset.card_empty] at this
      omega
    obtain ⟨w, hw⟩ := hne
    have hadj : H.Adj 0 w := (H.mem_neighborFinset 0 w).mp hw
    have hdisj : Disjoint (H.neighborFinset 0) (H.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro z hz0 hzw
      have h0z : H.Adj 0 z := (H.mem_neighborFinset 0 z).mp hz0
      have hwz : H.Adj w z := (H.mem_neighborFinset w z).mp hzw
      exact ht {0, w, z} (SimpleGraph.is3Clique_iff.mpr ⟨0, w, z, hadj, h0z, hwz, rfl⟩)
    have hcard : (H.neighborFinset 0 ∪ H.neighborFinset w).card ≤ m + 1 := by
      calc
        (H.neighborFinset 0 ∪ H.neighborFinset w).card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
          Finset.card_le_univ _
        _ = m + 1 := Fintype.card_fin _
    rw [Finset.card_union_of_disjoint hdisj, H.card_neighborFinset_eq_degree,
      H.card_neighborFinset_eq_degree] at hcard
    have hw_ge := hmin w
    omega

private lemma deg_lt_of_avoid {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (ht : H.CliqueFree 3) (avoid : ¬ G ⊑ Hᶜ) (v : Fin m) :
    H.degree v < n := by
  by_contra hge
  push Not at hge
  have hcard : n ≤ Fintype.card (H.neighborFinset v) := by
    rw [Fintype.card_coe, H.card_neighborFinset_eq_degree]
    exact hge
  have hclique : Hᶜ.IsClique ((H.neighborFinset v : Finset (Fin m)) : Set (Fin m)) := by
    rw [isClique_compl]
    simpa only [coe_neighborFinset] using isIndepSet_neighborSet_of_triangleFree H ht v
  let f : Fin n ↪ H.neighborFinset v :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin (H.neighborFinset v)).symm.toEmbedding
  apply avoid
  refine ⟨⟨⟨fun a => (f a).val, ?_⟩, ?_⟩⟩
  · intro a b hab
    exact hclique (f a).property (f b).property
      (fun he => hab.ne (f.injective (Subtype.ext he)))
  · intro a b he
    exact f.injective (Subtype.ext he)

private lemma exists_ordered_encoding {k p : ℕ} (P : SimpleGraph (Fin k))
    (S : Finset (Fin k))
    (prev : ∃ e : Fin k ≃ Fin k,
      ∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) :
    ∃ e : Fin k ≃ Fin k,
      (∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧
      ∀ i j : Fin k, i < j →
        (adjsOf k p).getD i.val 0 = (adjsOf k p).getD j.val 0 →
        e.symm j ∈ S → e.symm i ∈ S := by
  classical
  let cost (e : Fin k ≃ Fin k) := ∑ x ∈ S, (e x).val
  let admissible (m : ℕ) := ∃ e : Fin k ≃ Fin k,
    (∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧ cost e = m
  have existsCost : ∃ m, admissible m := by
    obtain ⟨e, code⟩ := prev
    exact ⟨cost e, e, code, rfl⟩
  obtain ⟨e, code, optimal⟩ := Nat.find_spec existsCost
  refine ⟨e, code, fun i j lt twins hj => ?_⟩
  by_contra hi
  have adjacency (a v : Fin k) :
      ((adjsOf k p).getD a.val 0).testBit v.val = true ↔ edgeBit p a.val v.val = true := by
    rw [getD_adjsOf a.isLt, testBit_nbrMask]
    simp [v.isLt]
  have rows (v : Fin k) : edgeBit p i.val v.val = edgeBit p j.val v.val := by
    have eq := (adjacency i v).symm.trans ((by rw [twins] :
      ((adjsOf k p).getD i.val 0).testBit v.val = true ↔
        ((adjsOf k p).getD j.val 0).testBit v.val = true).trans (adjacency j v))
    exact Bool.eq_iff_iff.mpr eq
  let sw := Equiv.swap i j
  have preserves (a b : Fin k) : edgeBit p (sw a).val b.val = edgeBit p a.val b.val := by
    by_cases ha : a = i
    · subst a
      simpa [sw] using (rows b).symm
    by_cases hb : a = j
    · subst a
      simpa [sw] using rows b
    rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne ha hb]
  let new := e.trans sw
  have newCode (x y : Fin k) : P.Adj x y ↔ edgeBit p (new x).val (new y).val = true := by
    change P.Adj x y ↔ edgeBit p (sw (e x)).val (sw (e y)).val = true
    rw [preserves, edgeBit_symm p (e x).val (sw (e y)).val, preserves, edgeBit_symm]
    exact code x y
  have unchanged : ∑ x ∈ S.erase (e.symm j), (new x).val =
      ∑ x ∈ S.erase (e.symm j), (e x).val := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hnj, hxS⟩ := Finset.mem_erase.mp hx
    have hxi : e x ≠ i := fun he => hi (e.eq_symm_apply.mpr he ▸ hxS)
    have hxj : e x ≠ j := fun he => hnj (e.eq_symm_apply.mpr he)
    exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hxi hxj)
  have oldCost := Finset.sum_erase_add S (fun x => (e x).val) hj
  have newCost := Finset.sum_erase_add S (fun x => (new x).val) hj
  have oldAt : e (e.symm j) = j := e.apply_symm_apply j
  have newAt : new (e.symm j) = i := by
    change sw (e (e.symm j)) = i
    simp [sw]
  rw [oldAt] at oldCost
  rw [newAt, unchanged] at newCost
  have lower := Nat.find_min' existsCost (show admissible (cost new) from ⟨new, newCode, rfl⟩)
  have lt' : i.val < j.val := lt
  dsimp [cost] at optimal lower
  omega

private def Fits (n q k p s : ℕ) (A : List ℕ) : Prop :=
  (∃ f : Fin n ↪ Fin (k + 1), ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false) ∨
    (∃ b ∈ A, ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ i j : Fin (k + 1),
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val = edgeBit b (f i).val (f j).val)

private def validE (n q k p : ℕ) (A : List ℕ) : Prop :=
  ∀ s : ℕ, Ordered k p s → (∀ i ≥ k, s.testBit i = false) →
    popcount k s < n → 2 * popcount k s ≤ k + 1 →
    (∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true) →
    (∀ u < k, popcount k s ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) →
    (∀ a < k + 1, ∀ b < k + 1, a ≠ b →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit b = true ∨
      ∃ c < k + 1, ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD a 0).testBit c = true ∧
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD b 0).testBit c = true) →
    Fits n q k p s A

private lemma mindeg_stepE {n q k : ℕ} (Ak Ak1 : List ℕ)
    (step : ∀ p ∈ Ak, validE n q k p Ak1)
    (H : SimpleGraph (Fin (k + 1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k + 1)) => D.CliqueFree 3) H)
    (avoid : ¬ ∃ f : Fin n ↪ Fin (k + 1), ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j))
    (prev : ∀ P : SimpleGraph (Fin k),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P →
      (¬ ∃ f : Fin n ↪ Fin k, ∀ i j : Fin n, i ≠ j →
        q.testBit ((min i j).val * n + (max i j).val) = false → ¬ P.Adj (f i) (f j)) →
      ∃ b ∈ Ak, ∃ e : Fin k ≃ Fin k, ∀ x y, P.Adj x y ↔ edgeBit b (e x).val (e y).val = true) :
    ∃ b ∈ Ak1, ∃ e : Fin (k + 1) ≃ Fin (k + 1),
      ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ q.testBit ((min i j).val * n + (max i j).val) = false
      symm := ⟨fun {i j} g => ⟨Ne.symm g.1, by rw [min_comm, max_comm]; exact g.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have avoidG : ¬ G ⊑ Hᶜ := fun ⟨c⟩ => avoid ⟨⟨c.toHom, c.injective⟩, fun i j hij hq =>
    (c.toHom.map_rel ⟨hij, hq⟩).2⟩
  obtain ⟨v0, hv0⟩ := exists_min_deg H
  let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 v0
  let H' := H.comap sw
  let iso : H' ≃g H := SimpleGraph.Iso.comap sw H
  have hm' : Maximal (fun D : SimpleGraph (Fin (k + 1)) => D.CliqueFree 3) H' := by
    refine ⟨hm.1.comap ⟨iso.toCopy⟩, fun D hD hle => ?_⟩
    have hD' : (D.comap sw.symm).CliqueFree 3 := hD.comap ⟨(SimpleGraph.Iso.comap sw.symm D).toCopy⟩
    have hle' : H ≤ D.comap sw.symm := fun a b hab => by
      have : H'.Adj (sw.symm a) (sw.symm b) := by simpa [H', SimpleGraph.comap_adj] using hab
      exact hle this
    have heq := hm.2 hD' hle'
    intro a b hab
    have : (D.comap sw.symm).Adj (sw a) (sw b) := by simpa [SimpleGraph.comap_adj] using hab
    exact heq this
  have avoid' : ¬ G ⊑ H'ᶜ := fun ⟨c⟩ => avoidG ⟨⟨⟨fun i => sw (c.toHom i),
    fun {i j} hij => by
      have h' := c.toHom.map_rel hij
      exact ⟨sw.injective.ne h'.1, fun hadj => h'.2 (by simpa [H', SimpleGraph.comap_adj] using hadj)⟩⟩,
    sw.injective.comp c.injective⟩⟩
  have hdeg_iso (u : Fin (k + 1)) : H'.degree u = H.degree (sw u) := (iso.degree_eq u).symm
  have hmin : ∀ u : Fin (k + 1), H'.degree 0 ≤ H'.degree u := fun u => by
    rw [hdeg_iso, hdeg_iso, show sw 0 = v0 by simp [sw]]
    exact hv0 (sw u)
  have hr_n : H'.degree 0 < n := deg_lt_of_avoid G H' hm'.1 avoid' 0
  have hr_k : 2 * H'.degree 0 ≤ k + 1 := two_mul_min_deg_le H' hm'.1 hmin
  obtain ⟨P, S, hP, noP, dom, mem, old⟩ :=
    Erdos1182LeafBBH.saturated_parent G H' hm' avoid'
  have noP_avoid : ¬ ∃ f : Fin n ↪ Fin k, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ P.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    apply noP
    refine ⟨⟨⟨f, fun {i j} hij => ⟨f.injective.ne hij.1, hf i j hij.1 hij.2⟩⟩, f.injective⟩⟩
  obtain ⟨p, hp, labeling⟩ := prev P hP noP_avoid
  obtain ⟨e, code, ordered⟩ := exists_ordered_encoding P S labeling
  obtain ⟨w, hw, enc⟩ :=
    Erdos1182LeafBBH.mask_of_set (S.map e.toEmbedding)
  have hw_ge : ∀ i ≥ k, w.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hi))
  have mask (i : Fin k) : w.testBit (e i).val = true ↔ i ∈ S :=
    (enc (e i)).trans (Finset.mem_map' ..)
  have hw_ordered : Ordered k p w := by
    intro i j lt hj twins selected
    let a : Fin k := ⟨i, lt.trans hj⟩
    let b : Fin k := ⟨j, hj⟩
    have hsel : e.symm b ∈ S := (mask (e.symm b)).mp (by simpa [b] using selected)
    have hmem := ordered a b lt twins hsel
    simpa [a] using (mask (e.symm a)).mpr hmem
  let E := buildE (adjsOf k p) ((1 <<< k) - 1) w
  let f : Fin (k + 1) ≃ Fin (k + 1) :=
    (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0 = 0 := (finSuccEquiv k).injective (by simp [f])
  have fs (i : Fin k) : f i.succ = (e i).succ := (finSuccEquiv k).injective (by simp [f])
  have lift (x y : Fin (k + 1)) : H'.Adj x y ↔ (E.getD (f x).val 0).testBit (f y).val = true := by
    rw [testBit_buildE (f x).isLt (f y).isLt]
    revert y
    refine Fin.cases ?_ (fun i => ?_) x
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · simp [f0]
      · simpa [f0, fs, mask] using (mem j).symm
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · rw [H'.adj_comm]
        simpa [f0, fs, mask] using (mem i).symm
      · simpa only [fs, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
          mask, ← code] using old i j
  have back (x y : Fin (k + 1)) : H'.Adj (f.symm x) (f.symm y) ↔ (E.getD x.val 0).testBit y.val = true := by
    simpa using lift (f.symm x) (f.symm y)
  have hpop_w : popcount k w = H'.degree 0 := by
    rw [popcount_eq_card, ← H'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i hi => (e.symm ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩).succ) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [H'.mem_neighborFinset, ← mem]
      exact (mask (e.symm ⟨i, hi.1⟩)).mp (by simpa using hi.2)
    · intro i1 hi1 i2 hi2 heq
      have := e.symm.injective (Fin.succ_injective _ heq)
      exact congrArg Fin.val this
    · intro y hy
      rw [H'.mem_neighborFinset] at hy
      refine Fin.cases (fun hy0 => (H'.loopless.irrefl 0 hy0).elim) (fun j hyj => ?_) y hy
      refine ⟨(e j).val, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨(e j).isLt, (mask j).mpr ((mem j).mpr hyj)⟩
  have hpop_u (u : ℕ) (hu : u < k) :
      popcount (k + 1) (E.getD (u + 1) 0) = H'.degree (f.symm ⟨u + 1, by omega⟩) := by
    rw [popcount_eq_card, ← H'.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j hj => f.symm ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [H'.mem_neighborFinset]
      exact (back ⟨u + 1, by omega⟩ ⟨j, hj.1⟩).mpr hj.2
    · intro j1 hj1 j2 hj2 heq
      have := congrArg Fin.val (f.symm.injective heq)
      simpa using this
    · intro y hy
      rw [H'.mem_neighborFinset] at hy
      refine ⟨(f y).val, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨(f y).isLt, (back ⟨u + 1, by omega⟩ (f y)).mp (by simpa using hy)⟩
  have hdom_w : ∀ j < k, w.testBit j = false → ∃ i < k, w.testBit i = true ∧ edgeBit p i j = true := by
    intro j hj hwf
    have hnotin : e.symm ⟨j, hj⟩ ∉ S := fun h => by
      have := (mask (e.symm ⟨j, hj⟩)).mpr h
      simp [hwf] at this
    obtain ⟨i, hiS, hij⟩ := dom (e.symm ⟨j, hj⟩) hnotin
    refine ⟨(e i).val, (e i).isLt, (mask i).mpr hiS, ?_⟩
    simpa using (code i (e.symm ⟨j, hj⟩)).mp hij
  have hmax_rows : ∀ a < k + 1, ∀ b < k + 1, a ≠ b → (E.getD a 0).testBit b = true ∨
      ∃ c < k + 1, (E.getD a 0).testBit c = true ∧ (E.getD b 0).testBit c = true := by
    intro a ha b hb hab
    by_cases hadj : H'.Adj (f.symm ⟨a, ha⟩) (f.symm ⟨b, hb⟩)
    · exact Or.inl ((back ⟨a, ha⟩ ⟨b, hb⟩).mp hadj)
    · right
      have hne : f.symm ⟨a, ha⟩ ≠ f.symm ⟨b, hb⟩ := fun h => by
        have := congrArg Fin.val (f.symm.injective h); simp only at this; omega
      obtain ⟨z, haz, hbz⟩ :=
        Erdos1182LeafBBH.saturation_witness hm' hne hadj
      have h1 : (E.getD a 0).testBit (f z).val = true := (back ⟨a, ha⟩ (f z)).mp (by simpa using haz)
      have h2 : (E.getD b 0).testBit (f z).val = true := (back ⟨b, hb⟩ (f z)).mp (by simpa using hbz)
      exact ⟨(f z).val, (f z).isLt, h1, h2⟩
  have hcw := step p hp w hw_ordered hw_ge (hpop_w ▸ hr_n) (hpop_w ▸ hr_k) hdom_w
    (fun u hu => by rw [hpop_w, hpop_u u hu]; exact hmin _) hmax_rows
  rcases hcw with ⟨g, hg⟩ | ⟨b, hb, g, hg⟩
  · exfalso
    let h : Fin n ↪ Fin (k + 1) := g.trans f.symm.toEmbedding
    let hom : G →g H'ᶜ :=
      { toFun := h
        map_rel' := fun {i j} a => ⟨h.injective.ne a.ne, fun hadj => by
          have hbit := (back (g i) (g j)).mp hadj
          have hf := hg i j a.1 a.2
          exact Bool.noConfusion (hbit.symm.trans hf)⟩ }
    exact avoid' ⟨⟨hom, h.injective⟩⟩
  · refine ⟨b, hb, sw.symm.trans (f.trans g), fun x y => ?_⟩
    have h1 : H.Adj x y ↔ H'.Adj (sw.symm x) (sw.symm y) := by
      simp [H', SimpleGraph.comap_adj]
    rw [h1, lift (sw.symm x) (sw.symm y), hg (f (sw.symm x)) (f (sw.symm y))]
    rfl

private lemma mindeg_classify (n M q : ℕ) (A : ℕ → List ℕ) (init : 0 ∈ A 0)
    (steps : ∀ k < M, ∀ p ∈ A k, validE n q k p (A (k + 1)))
    (H : SimpleGraph (Fin M))
    (hm : Maximal (fun D : SimpleGraph (Fin M) => D.CliqueFree 3) H)
    (avoid : ¬ ∃ f : Fin n ↪ Fin M, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j)) :
    ∃ b ∈ A M, ∃ e : Fin M ≃ Fin M, ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true := by
  have go (k : ℕ) (hk : k ≤ M) :
      ∀ H : SimpleGraph (Fin k),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H →
      (¬ ∃ f : Fin n ↪ Fin k, ∀ i j : Fin n, i ≠ j →
        q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j)) →
      ∃ b ∈ A k, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true := by
    induction k with
    | zero => intro H _ _; exact ⟨0, init, Equiv.refl _, fun x => Fin.elim0 x⟩
    | succ k ih =>
      intro H hm avoid
      exact mindeg_stepE (A k) (A (k + 1)) (steps k hk) H hm avoid (ih (Nat.le_of_succ_le hk))
  exact go M le_rfl H hm avoid

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 10 618970019714747783169716278 k p A

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L0_0 : List ℕ := [0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L0 : List ℕ := L0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L1_0 : List ℕ := [0x0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L1 : List ℕ := L1_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L2_0 : List ℕ := [0x1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L2 : List ℕ := L2_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L3_0 : List ℕ := [0x6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L3 : List ℕ := L3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L4_0 : List ℕ := [0x1e,0x38]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L4 : List ℕ := L4_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L5_0 : List ℕ := [0x1f8,0x3c0,0x1a9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L5 : List ℕ := L5_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L6_0 : List ℕ := [0x7c00,0x1df8,0x60e6,0x3fc0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L6 : List ℕ := L6_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L7_0 : List ℕ := [0x1f8000,0x7bfc0,0x181e38,0x9f01e,0x7cf00,0xffc00]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L7 : List ℕ := L7_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L8_0 : List ℕ := [0x1e7bfc0,0xc07c3c0,0xe01b31e,0xfe00000,0x4dc05a9,0x3fc1c00,0x4fc01f8,0x1f9b300,0x3effc00,0x7ff8000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L8 : List ℕ := L8_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L9_0 : List ℕ := [0x1f3effc00,0x4be022de0,0x47f001df8,0x4ce01168d,0xe03039df8,0x8730ffc00,0x3fe078000,0x331e7b300,0x1ff039c00,0x3f8fc0000,0x1fcec6000,0x5f7f00000,0x4fe003fc0,0x7ffe00000,0xff0000000,0x3f7ff8000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L9 : List ℕ := L9_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L10_0 : List ℕ := [0x1f1f3effc00,0x10b307738120,0x3c3c679801e,0x1c030163ade0,0x8ff0007bfc0,0x1231c5efc000,0x1c01c469f01e,0x1b78a819c20,0x107c071c1df8,0x7fe03e00000,0x138077ff8000,0x781f3e39c00,0x96e010aba09,0x98e0085448e,0xa3cc209f01e,0x9ce006e3cc0,0x1f67cec6000,0x1c0301e7bfc0,0x7ff01e00000,0x10f306f78200,0x10f307ff8000,0x3fc771c0000,0x3f3f7ff8000,0x3fcf6180000,0xc7f80001df8,0x9fe000ffc00,0xbf7f8000000,0x3ff01e78000,0x1ff000000000,0x7f7ffe00000,0xffff0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L10 : List ℕ := L10_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L11_0 : List ℕ := [0x7e3f3f7ff8000,0x3c1e0070ec61f8,0xd9e00f381c0c0,0x70038434fa00f8,0x21ff0001e7bfc0,0x486385b6f20020,0x438607c9e00cc0,0x4e1800f1e7bfc0,0x700235471190f8,0x28f98204fc01f8,0x700601c1ee3cc0,0x361700c9818cde,0x498337c7e18000,0x42660279622300,0x700334c1f9b300,0x21fb040981bfc0,0x70060161aaba01,0x4b027577700020,0x780070771c1df8,0xc6536cb80401e,0x28f98208f061f8,0x7001c53476401e,0x4861c5f5f04000,0x458436fb8040c0,0x60ec0c071c1df8,0x41f8070e07bfc0,0x4b0275f7f00000,0x6ef0a80e78200,0x31ff000007bfc0,0x70238464dc05a9,0x447804c389f01e,0x42e60779e02200,0x470073f7ff8000,0x28d98204dc05a9,0x259c01156e4086,0x4e00f7ffe00000,0x271c00770f9c00,0x18e3f3f71c0000,0x1ffc03f0000000,0x299b0031f9b300,0x70060171ebbe00,0x7ef8f80e38000,0x1e03f3f1e78000,0x7ecfcf6180000,0x1ffe01f0000000,0x23fe0003effc00,0xff8f70e000000,0x7fc73871c0000,0x25fc0105efc000,0x700601f3effc00,0xff9f60c000000,0x43e607ffe00000,0xfff00f1e00000,0x27fc0007ff8000,0xfe7f7ffe00000,0x1ff0ff00000000,0xffe01f3e00000,0x2feff800000000,0x1feffff0000000,0x3ffff000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L11 : List ℕ := L11_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L12_0 : List ℕ := [0x1f87e3f3f7ff8000,0x2786000f0f1e7bfc0,0x1984e08343980331e,0x24c60047274fc01f8,0x2460e0bc6f86000c0,0x143e704047f001df8,0x3800e08c4fc6033c0,0x6c7801f380f01c00,0x10ffc0001f3effc00,0x30c1c087f80039df8,0x21c180f89f0039c00,0x598e68f4f8003300,0x3800c68c1fa667000,0x2460c6ec5f2604000,0x143e7040c07039df8,0x3183810c031e7bfc0,0x599e08fcc001b300,0x3c00e00f0f1e7bfc0,0x664a00f3c2700c00,0x3800e8874bd000ee0,0x30c1c107e03039df8,0x1783ecc9c469c000,0x2460c6af7ca0000c0,0x107de100331e7b300,0x3c001e0f70e07bfc0,0x2706001f1f3effc00,0x161b870c30618331e,0x3820e0834bd021ee0,0x2460c6af5fa004000,0x1e07800f0f6183fc0,0x303870383f7ff8000,0x187fe000001e7bfc0,0xf831f8f00007bfc0,0x2438e0b36f9000300,0x380098a370981b3c0,0x1b05c0078730c61f8,0x145e60404be022de0,0x238106f33f1860000,0x1f87ec7c771c0000,0x2438e0b76f9000200,0x59f063c701878000,0x380180381f70f9c00,0x18c470c0a00f381f8,0x382086a8708640ee6,0x1b05c018980c315a9,0x3f8fe7f7ffe00000,0x38088ca8708c41789,0x143e302047b1061f8,0x186438c090469f01e,0x380180381768d8c20,0x1b05c018910c315a9,0x301918e08f207f0c0,0x143ec0181ff039c00,0x18651860d0061cf1e,0x143c704067f0001f8,0x113e304067f0001f8,0x24c0cef87f0e00000,0x3800ce981fcec6000,0x360067300f1e7b300,0x213980e79f00c6000,0x3800b89363d80401e,0xc18e63f707860000,0x1b05c0078730c50f8,0x10dec080980eddc20,0x1e0510070f6141fc0,0x10dec0849806ddc20,0x67a663fcc6180000,0x10f6c081980cf5409,0x1e05863033186331e,0x2139804f971086000,0x3182184c43f800cde,0x3200668c4fe603300,0x27003ee77f3000000,0x151e18409380e701e,0x3182194083e060cde,0x618665cac210001e,0x3800e0cc0f661b300,0x151e185093806701e,0x107e60408c8783fc0,0x226066bc7f8600000,0x3800668f4ce01b300,0x6398ef8f80001df8,0xb85604c8c0618cde,0x10fec0801ff039c00,0x25809eaf778000200,0x147e5040878181fc0,0x59a787c43980001e,0x8fcf10780f039c00,0x129e388083c06701e,0x1fd87300f79e0000,0x2839c0e79800c61f8,0x22c10edfb80101c00,0x2518b89f6f8004000,0x127ce080cc0603fc0,0x1fb8fc73871c0000,0x2839c1678030c61f8,0x22360098314dc01a9,0x2078e07f7ffe00000,0x221e00943847a00f8,0x227e00b0709e03fc0,0x24c04ebf5f8100000,0xc7be1f000007bfc0,0x3ffe00f0f1e00000,0x37bc1500f3e04000,0x146660404ce01b2c6,0x146660404ce01968c,0x146660414ce0132c6,0x146660414ce01168d,0x25809ebf7f8000000,0x1387000f707e78000,0x14c6c0071fcec6000,0x27003effff0000000,0xc78fe7f70e000000,0x2438f0bf7f8000000,0x99d863ccc618001e,0x380180271f4efe000,0x3801802b174edc020,0x217980ef9f0084000,0x3fbe1f00f1e00000,0x3fb7178078e00000,0x2079e0ffff0000000,0xf80fe7f0f1e00000,0x147e60404fe003fc0,0x20fe00e0e03effc00,0x3fb3f9f60c000000,0x18ffc000003effc00,0x3801802f1f5efc000,0x3ff1e7070e000000,0xf00fe7f1f3e00000,0x12ff00205f7f00000,0x21f980ffff0000000,0x11ff80003f7ff8000,0x7ff803f3f0000000,0x3801803f3f7ff8000,0x7f9feffff0000000,0x7ffc01f1f0000000,0x13ff00007ffe00000,0xffbffff000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L12 : List ℕ := L12_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L13_0 : List ℕ := [0x1fc3f8fe7f7ffe00000,0x148f26100a3cc209f01e,0x19827020c869802c45a9,0x24c300116474be002de0,0x24e30010e4747f001df8,0x107ff00001f1f3effc00,0x23c38001e0f0f1e7bfc0,0x27830003e1f1f3effc00,0x1b02e001f0c036183fc0,0x25830010e1f1ff039c00,0x30e0e020ff8000e39df8,0x3c007003e1f1f3effc00,0x19827020e839808c50f8,0x2433001266353980701e,0x301dc04c01878f039df8,0x330107a193003679b300,0x24c3021164b4be022de0,0x30e0e0600f8070e39df8,0x148f26020a3cc21830de,0x21e1c07c018070e39df8,0x24631010e4747b1061f8,0x1b0261a180f336183300,0x3c000781ef0f01e7bfc0,0x23c3800660f0f1e7b300,0x130ee04193003618331e,0x24631010e4767f0001f8,0x31c1c07000f0f1e7bfc0,0x30e0e040fc0380e39df8,0x181e41a3098e008ddc20,0x303d80600f0f01e7bfc0,0x24e30010e6747f0001f8,0x19c258206838c806331e,0x223f002e0f08f007bfc0,0x141f1c180c7f80001df8,0x9c25808683cc000331e,0x71c1f87e3f3871c0000,0x143f381008ff0007bfc0,0x141e3c100c7f80001df8,0x330086247cc10469f01e,0x330086247cc1047830de,0x3030983073c40e060cde,0x183e78201c0301e7bfc0,0x107ef0400781f3e39c00,0x73067a783f036180000,0x5b06e2a6e380000401e,0x207f003c1e01f3effc00,0x30607020f78803039df8,0x3180cc03ff8070e39c00,0x187ff0000001f3effc00,0x3070e0247cc10469f01e,0x21e103fc0181f3e39c00,0x141f2c14180380f381f8,0x2260b030ff8000039df8,0x3181c0430061e2af5409,0x24c0663e0bf0f0018000,0x3601064c01363a66701e,0x148f26121904c47830de,0x360118418430f8663fc0,0x181e7c200f8c70001df8,0x730e1a793300618001e,0x30c0e0419030c1e7bfc0,0x4cc7809f8c400603300,0x59cf023f98000ec6000,0x31810c10e87f80039df8,0x31810c10f07e03039df8,0xcc01f9e04c831818000,0x380069a382fa31964000,0x6625003e78278038000,0x74d0fa5fa0001964000,0x6c241878730f8060000,0x30c0e0417c030163ade0,0x30c0e0417c0301662f06,0x30c0e04178430163ade0,0x303098487304cf800cde,0x3030e0427c01c469f01e,0x6e3c007e58078138000,0x13c17b192c436780300,0x3181c003e781f3e39c00,0x16c1db3134434f20020,0x3180cc40f98070effc00,0x1f01fb61334c1e18000,0x61fc007e473881c0000,0x13c1f9392c134780000,0x30607050f60980039df8,0x13c1fb393c434780000,0xfc3e361700f9818000,0x5e38c0cee0073e00000,0x17c17b392c434704000,0x2470702d8df830004c00,0x118ec64001f63a667000,0x32808c40f38c00f381f8,0x10f3e00063c3c679801e,0x118ec64200f63a667000,0x3200b040fe0183039df8,0x24c047b78f3430060000,0x11e2c1c081b78a819c20,0x103ed8480330f8663300,0x30a0e040f88300e79fc0,0x103e78201330c1e7b300,0x31808390ee79800c61f8,0x150e3e4018c30e000cde,0x330007a19cc036183fc0,0xfde199e3c3c6180000,0x3301182610fc01e7bfc0,0x24c30011e4f4fe003fc0,0x63cc7be1f000007bfc0,0x3c000f83ee0e03effc00,0x31c00781e7f7ffe00000,0x70d19a7f8c0061e0000,0x106d0dcc180638ec5020,0xf818fe3e00003effc00,0x1619c3430606082c45a9,0x38207020693d0085ce26,0x10cd19c19403cf81801e,0x38207020c96d00275609,0x38207020c96d11075609,0x38207020a96d01075609,0x160da1c183030e06331e,0x160d83c30606088c50f8,0x10cd39e800c0f9e03300,0x38207020e93d0085de20,0x130de1e00300c618331e,0x38207020e93d0187de00,0x19827020e879800c61f8,0x1c3187866c0c0679b300,0x160da1c983030e00331e,0x59c73a3e9f8000c6000,0x160d89c386060a06701e,0x38207020e97d0107de00,0x384061a18ace020e4c1e,0x17c1fb3138474f00000,0x384061a182fa339640c0,0x3820522069794107ce00,0x161dc3c306060c0c61f8,0x38207220e93d0105cf00,0x1e03c003e1f60c0ffc00,0x23808c3f07f070e00000,0x382070a0a96d01075a41,0x1b02e001f0f306183fc0,0x1fc3fbe1f00f1e00000,0x18c238301400f9e03fc0,0x18621c30120474fc01f8,0x107d0fcc1806cb81cc00,0xb0d863e030031863fc0,0x21e0c03b13f004e38000,0xb0f07b8100301863fc0,0x301c8c1309fe000ffc00,0x1c3ff800000001e7bfc0,0x320c860984f70e003fc0,0x1e028801e1f60a07fc00,0x301c8c301876030ffc00,0x38004c28ee0980ec7c00,0xfc03f8fe0f0f1e00000,0x1b02e00170b306122de0,0x18e31c00e073f7ff8000,0x1473301009ce006e3cc0,0x4cd47b87300c61e0000,0x145b3010096e012aba01,0x1b02e001707306122de0,0x144f3010893e0109bf00,0x145b3010296e010aba09,0x144f3000893e008bae20,0x247061a9ebfa00180000,0xe1d0ffc0001830ffc00,0x144f3010897e010bae20,0xe1f03bc0181830ffc00,0xe1e0ff00601830ffc00,0x1c624c00e87e000ffc00,0x1b02e001f0f306141fc0,0x303c380e07f7ffe00000,0x1b02c20170b306122de0,0x18c2b8107430c980331e,0x18328e04713c05efc000,0x1e02cc00e1f60c0ffc00,0x47c4faf0f8800039c00,0x1b02c8047130c18e701e,0x47cc3af1e0003039c00,0x1b02c400f0f306141fc0,0x18e28c00f07a03ff8000,0xb82b010f071830c61f8,0x8e28c04f07a03ff8000,0x181e8387138c07ff8000,0x382041aa0e083283de38,0x18603c14140278e001f8,0x3820432a0e1852035a71,0x1b02e0061300c185b2c6,0x1b02e0061300c181968c,0x1b02e0061110c1a53685,0x59f838f0e0183e00000,0x10ffe00003f3f7ff8000,0x1b02e0861310c185328d,0x1b02e0861110c1853685,0x27030007e3f3f7ff8000,0xb06e0063300c185328d,0x141f301001f78f039c00,0x3fc7f9feffff0000000,0x38108c147c02329c10f8,0x141f0c0c0a7b880c01f8,0x141f1408087a88181fc0,0x3800c00e02f686e38200,0x149f0c080a79881c01f8,0x3800c00e02f6378600c0,0x10ce386008f4ce01b300,0x380844a22e08c205f086,0x1b02e0047241830a60e6,0x300c8e3811f203f64c00,0x14e36000e3fc771c0000,0x18628c181a0060b361a9,0x141e700309ff80039c00,0x121f300309ff80039c00,0x87ecc0cfe0070ec6000,0x121f700301ff80039c00,0x161e700309f780039c00,0x141e3c1009ff80039c00,0x1832861a1a013071f01e,0x18628c183a1060d361a9,0x149e3c100e7d800001f8,0x107f301009ff80039c00,0x360031cc01b1b2ec5020,0x18468c181a0060b361a9,0x360031c881b1b2ec5020,0x30c027c19433cf800cc0,0x3800782988fb3001b300,0x36000fc386363a667000,0x31c007c19433cf800cc0,0x380039a988fb38003300,0x2c0c6607e3c3c6798000,0x1b02e001d0e306149b41,0xc607c0fee0670e00000,0x10f360201300f79780c0,0x10cf60201300f2f59200,0x10cf60209300b6778300,0x10cf6000930076759220,0x10cf6000930076f58220,0x1b02e001f0f30611b3c0,0x1e028801e1760a07de00,0x3c000f84ed8a00f3e000,0x10f360207300c79780c0,0x10cf6021930032f59200,0x1b02c20170f306160fc0,0x1b02a20170f302941ec0,0x10f360205300d79580c4,0x10f360003300d7b50085,0x1e02c38c0671830c61f8,0x18c239b01430c980331e,0x18320fb011360a07fc00,0xf0261a60330c186331e,0x213cc013f2f104180000,0x3301180660ff31863300,0x3031281c083dc001cc1e,0x1533181010f80679b300,0x150f06121338059e001e,0x230e1841fc0331863300,0x33d19a79cc036180000,0x300c662603fcf6180000,0x3800703301f670ec6000,0x1533181070f80619b300,0x123f182804f33e003300,0x113f181014c83e003fc0,0xfe61c610cc379e0000,0x380033a3e98e00ec6000,0x10f09e207cc00679801e,0x61ca3b7178008001df8,0xac2b81194c038600cde,0xfc1fb8fc73871c0000,0x10ff502001fd80f38000,0x46d3198e98e000c5020,0x8fe5c40f00d80f38000,0x731781e60f330003300,0x43d2e1d883d0001cc00,0x5cd3e178838c800001e,0x47d339ce98e000c6000,0x1fef003ff8070e00000,0x8fe63c7100c771c0000,0x53e39c198330e003300,0x1fec3cc01f78f000000,0x288c8e25fc0005efc000,0x4fce1e600f0079e0000,0x281c702cf188030c61f8,0x281ccc33e7860c039c00,0x289ce034f180031c01f8,0x221cb03cf980000c61f8,0x1fdc7f1e7070e000000,0x223300260434ce00168c,0x2a0cb84e7000c980331e,0x283ce058f00306141fc0,0x281c9c27fc0007ff8000,0x207dc033e7860c039c00,0x23c0079feffff0000000,0x243d1827fc0007ff8000,0x243d1847f00c07ff8000,0x223e20260f0cf0003fc0,0x207c701feffff0000000,0x20ff00380f03f1e78000,0x227f002a0e08f007fc00,0x213f002e0b08f8003fc0,0x4fd783e10f001e78000,0x1fdf87e00f0f1e00000,0x241c7c38eff380000000,0x14633010098e00ec5c38,0x14633010098e00e64d18,0x14633010898e006c5c38,0x8ce61a61c00f6160300,0x14633010498e00a5d0e4,0x20cc663e0ff0f0000000,0x14c36001e3fcf6180000,0x221c9c37f470081c0000,0x3800c00f03f787e38000,0x3800c00c61f535e64000,0x8cce1a79cc00618001e,0xc604f8fe8767c000000,0x145f3010097e010bbe00,0x143f180808fb08183fc0,0x143f600603ff01e78000,0x227f002c0e09f00ffc00,0xc7df07c000003effc00,0x3800c009e3f4f7f80000,0x3fff003e1f1f0000000,0x3800c00ae2f4f6f00200,0xf807f9fe1f1f0000000,0x147f301009fe000ffc00,0x20ff00381c03f7ff8000,0x18ffe0000003f7ff8000,0x3800c00be3f5f7f00000,0xf007f9fe3f3f0000000,0x11ffc00007f7ffe00000,0x3800c00fe7f7ffe00000,0x7fcffbffff000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L13 : List ℕ := L13_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L14_0 : List ℕ := [0x1fc1fc3f8fe7f7ffe00000,0x4f830000f83e1f1f3effc00,0x291b2608028d98214dc01a9,0x20fff000007e3f3f7ff8000,0x283f3c08021ff0001e7bfc0,0x49c30008791e8ff0007bfc0,0x3302701062193003611b2c6,0x49830008e11e9ce000e3cc0,0x50e230083a0ff8000e39df8,0x493300091926a3cc009f01e,0x29332c080299b0031f9b300,0x27c303d004e1800f1e7bfc0,0x3302701062193001631328d,0x47838000f83e1f1f3effc00,0x291b26080a8d98204dc05a9,0x27c303d00700700f1e7bfc0,0x60e1c0203980c7c771c1df8,0x49830008b11a96e000aba01,0x33027010621930032312686,0x501e601304c01878f039df8,0x290f230882878c2067e001e,0x283f3c080600f00f1e7bfc0,0x48e30008398ec7f80001df8,0x60e1c026000ec7c771c1df8,0x4f030001f87e3f3f7ff8000,0x43c1c03e00600f0f1e7bfc0,0x33027010c231230447260e6,0x780007c0fbc1e01f3effc00,0x231ece200780070771c1df8,0x41e260103fc018070e39df8,0x481f0009c1b0b88701381f8,0x47838003c03e1f1f3e39c00,0x3302701062133002611b2c6,0x49830108991693e008bae20,0x7c0003c079e0f0f01e7bfc0,0x231ece20060ec0c071c1df8,0x61c0e0207f00700f1e7bfc0,0x33027010621330022312686,0x50e230103a0f38c00e39df8,0x603dc03801e0f0f01e7bfc0,0x2a334c00191f334ce01b300,0x33027010621b2102611b2c4,0x78007001f87e3f3f7ff8000,0x33027010621b31026313285,0x493304091946a3cc209f01e,0x3602e000f430066082f5409,0x6381c038003e1f1f3effc00,0x33027010621b3102631b284,0x1f8187f0f800001f3effc00,0x493304091946a3cc21830de,0x7c0003c781e0f0f01e7bfc0,0x3602e000dc30076088ddc20,0xfc01fc3f8fe0f0f1e00000,0x64308c141e784043f800cde,0x493304091946a3cc211c31e,0x307ff80000001f1f3effc00,0x64308c141e7840c07818cde,0x63010c087a1ff0001e7bfc0,0x48e31008390e87b881c1df8,0x60e0f0103ff000070e39df8,0x64308c141e784083e060cde,0x330270106a193003611b2c4,0x660118103c0e181f3effc00,0x63010c087c1fc0301e7bfc0,0x330270106a1930016313285,0x48e31008390ec7f80001df8,0x3fc3fc7f9feffff0000000,0x601d0e3801803f3f7ff8000,0x660106d0c4c007638ec5020,0x64309c141e780043f800cde,0x49e30008398e87f80001df8,0x330270105a0f30082941ee0,0x330270105a1730046122de0,0x330270105a0f24086160fc0,0x64301c141e7840c07818cde,0x4f010e39c18007070e39df8,0x330270106a1b3002611b2c4,0x330270105a0f34086940ee0,0x64301c141e784083e060cde,0x330270106a1b30026313285,0x60e070103df100380e39df8,0x330270105a0f34086960ec0,0x5e0201ccc0f07860c039df8,0x4e0106d0dcc004638ec5020,0x60e0f0063ff007070001df8,0x3302605062193002611b2c6,0x602dc0260060f0a4163ade0,0x60e0f0203f8038070e39df8,0x609ce012c70e205871381f8,0x43e101f9c180c7c70001df8,0x620d0c380098b3f0181b31e,0x61e0e0103ef000078e01df8,0x680d302182190c3079e0cde,0x33026050621b3002611b2c4,0x44e0b0183ff000000e39df8,0x483e6013871e0070e07bfc0,0x601dc021c180d8b80f381f8,0x608dc020e180cc9c469f01e,0x601dc027003078e03039df8,0x503ec0260060f0f01e7bfc0,0x601d1824c6006787c0c61f8,0x6c010f019986cccc618001e,0x620d1c380018b373980331e,0x483e6023841f8070e07bfc0,0x620d1c380018b3f0181b31e,0x660118d09c38606cb80401e,0x608d073801802f1f5efc000,0x630103d8666003c0679b300,0x680d702180190c3079e0cde,0x49830208b12c96e010aba09,0x6c000fe1801ecccc6798000,0x49830208992693e010a2e26,0x49830208b12c96e002aba09,0x660107d064c01363a667000,0x620d1c226600b373980331e,0x49830208b12c95e010aba09,0x660107d0c4c00767cec6000,0x49830208b12c95e110b3a09,0x609dc020c180d8b80f381f8,0x330270107a193003611b3c0,0x621dc023003078e03039df8,0x49830208990e93e0109bf00,0x6460983001f087870039df8,0x330270107a07300c2941ec0,0x603dc0260060f0a80e79fc0,0x601ce031030e585871381f8,0x49830208b12a96e010aba09,0x621d1820c6006787c0c61f8,0x601ce031030e5858c03e1f8,0x49830208990e93c4109bf00,0x407f8003c3c1e01f3e39c00,0x49830208990e87e0109bf00,0x609dc0260070d8b80f381f8,0x6460b83001f007870039df8,0x407e6003c3f1f8070e39c00,0x4b030409605e2fc358e40c0,0x330270107a0f30086141fc0,0x49830208990e87e4109af00,0x330270107a0f30086160fc0,0x270043d066600300679b300,0x481d603300318078f039df8,0x64309c3202788343f800cde,0x4331c03861802313469f01e,0x290f260102879820c0a1cf8,0x4331c0386180233047830de,0x330270107a0f30082941ec0,0x43c1c03e00600b07163ade0,0x64309c3202788383e060cde,0x49830208392693e0189bf00,0x2a334c02011f33c0607b300,0x1f033019c00e070771c1df8,0x290f260122879824c0a0cf8,0x49830208a92c96e012aba01,0x4e0107d07cc01063a667000,0x290f230082878c10c0e4c1e,0x609ce030030e585871381f8,0x40f130278219cc300618cde,0x33026050720d30086149b41,0x29332c001a99b003878331e]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L14_1 : List ℕ := [0x291b26010a8d9821c2c19a9,0x330271105a0f30086141ee0,0x4331c030e1802313469f01e,0x43e1c01fc18e07070001df8,0x49832008383e9ff80039c00,0x4b0304017a592c135efc000,0x41e1c037003007873039df8,0x290f230182a79c20c060c1e,0x330271105a0f30086141fc0,0x44e0b03801f007c00e39df8,0x330261105a0f30086160fc0,0x48c3100859168bb08122de0,0x4b830008393e1ff80039c00,0x49830208292c85e010b3a41,0x360260d0e01e6360a0670c0,0x48c3100859168bb08122f06,0x330271105a0f24086140fc0,0x166087c3f8cfe0070e00000,0x483310091946939c80e701e,0x330261105a0f34086160ec0,0x33007110620730086140ec6,0x48c31008590e8bb08182de0,0x360261d0c03e6760c0c6000,0x41e0e02f043060070e39df8,0x260ee020e4c01360a06701e,0x48c3100859188bb08182f06,0x33067010720d30096141b41,0x498300c8e1389ce006e3cc0,0x170230c8601f33006183300,0x48c31008590e8ba48182de0,0x4633800c18c65360a06701e,0x4781863cc00e07070effc00,0x49830248b12c96e012aba01,0x331270105a07300c6141fc0,0x460f800cc0f054608819cf8,0x48c31008391e8fa88181fc0,0x131270007a0734086140ec0,0x40f3800c63074330e060cde,0x49832008383e1f78f039c00,0x460f8000d8f05478a819c20,0x49830308992693e018bbe00,0x478380031836171b2ec5020,0xc3cc3df87e000001e7bfc0,0x48c3100839168bb08982de0,0x33067050720d30086141b41,0x58320c027b07433cf800cc0,0x4a611827c60007870039df8,0x49832000fa0f0798c0ffc00,0x58c23009981f030c1e7b300,0x320e60d0e2196010c07f0c0,0x4981603f003018070e39df8,0x40f2300879f9cc300618cc0,0x320e60d0e2196010a07fc00,0x483310089946938c80e701e,0x331271105a0724086140fc0,0x4f0300c1e0783c3c679801e,0x42e1c031c18007270f381f8,0x48631009394ea79881c01f8,0x7c000cc0781ef0f01e7b300,0x58321c007b07433cf800cc0,0x48c310085916cbf00822de0,0x2c33c001981ec0c0679b300,0x58c27001981f030c1e7b300,0x49830608390e87e030ffc00,0x49830308992697e4109ae00,0x5e02070c18c65360a06701e,0x2660e1d03cf00060c039df8,0x58321c0c63074330e060cde,0x49830248b12c95e110b3a01,0x2cc1c3206006c0c01e7bfc0,0x40f2700079f9cc300618cc0,0x206e81e3070018638ec5020,0x2660e1e03cc01860c039df8,0x49830608390e9ff80039c00,0x2c32c0e18186c0c0618331e,0x49830308992687e4109af00,0x21b2872c04266063a60401e,0x43c1c02198180f0f1e7b300,0x48631808390ea7b880c01f8,0x48e31008394ec7f800001f8,0x58301c027b07433cf800cc0,0x483314091946939c806701e,0x48e31009390ec7d841001f8,0x48c31208390e8fa88181fc0,0x6130e0211f004c23269f01e,0x261ee020c4c00760c0c61f8,0x60e13028040f38c00e39df8,0x6130e0211f004c2361830de,0x207e83230700136cb81cc00,0x49130208992693c4109bf00,0x6130e0211f004c23271c31e,0x41f3800c63074330e000cde,0x47c38001981f0c031e7b300,0x4f0201e1c78038380e39df8,0x48a31008391e87a88181fc0,0x3e03e00380e00f0f1e7bfc0,0x49930208992e93e4109ae20,0x601c9824c4c087e700c61f8,0x48e31008394e87b881c01f8,0x207e87230700036cb81cc00,0x4473800c18c65360a06701e,0x207e81e307001867cec6000,0x44f2303061e130c00618cde,0x60e1c00639f0c7c70001df8,0x54c2303018190cc01e7bfc0,0x461f8000f8f07878f039c00,0x41f380027b07433cf800cc0,0x603d802402e0f08f007bfc0,0xf0c33c1f87e3c3c6180000,0x601cb824c4c007e700c61f8,0x307283031cc0136fbe04000,0x601cb82c04c0076730c61f8,0x303a41918a63c0086d68201,0x338258101a0f148030c50f8,0x443f001383610f409e03fc0,0x307243111a47c0105fe00c0,0x307243111a47c0105efc000,0x626098203cc11887c039df8,0x3702b0007c1903306183fc0,0xe3d7c1f841e0000007bfc0,0x302e41d18261c0082f59220,0x302e41d18261c4086759220,0x302e41d18249c0086778300,0x43e201f801f0c7c70001df8,0x1c3dfc3f800000001e7bfc0,0x626098203dc118870039df8,0x302e41d18269c0086f58220,0x443e201383e18f00007bfc0,0x660098203dc118073039df8,0x302e41d18269c0086f78200,0x1702b008641803036183fc0,0x61e0e0203e8038078e01df8,0x307203d300c7836cb8040c0,0x463f001383e18f00007bfc0,0x64e0b0203e0038c00e39df8,0x453f001383610f009e03fc0,0x71c71c1f87e3f3871c0000,0x28e37000387fc73871c0000,0x107c9e1c3f000078f039c00,0x303e43118261c00379780c0,0x291f2608028f98204fc01f8,0x303e40d18261c00c2f59200,0x107d981c3b001878f039c00,0x281e4e06038ff8000001df8,0x281e3e08038ff8000001df8,0x291f2601028f98208f061f8,0x28cc43c863e1c0001e7b300,0x211e2e08030f78008001df8,0x283f1c04021f7080e07bfc0,0x219d81f003c0181f3ec6000,0x131c7e183e70c0000001df8,0x303e41d18261c0086778300,0x131e3e183e70c0c00001df8,0x283f1c0c031ff000007bfc0,0x291e3e08038fb8000001df8,0x66008c126760034c1f9b300,0x303e41d18261c0086f78200,0x660080d2c706245471180f8,0x66008c126760034c878331e,0x618080d8c4c68487c0c50f8,0x660083121f183013c0e0c1e,0x1fcfc1f87e00f0f1e00000,0x660087129f182053476401e,0x6060981834a280e030315a9,0x6c000cc47e668c4ce01b300,0x6600861236222046c2c19a9,0x10fd31f9c000c7c771c0000,0x66048612373020464dc05a9,0x311e6611070018474fc01f8,0x664083121f182043476431e,0x660086122f222046c0c19a9,0x301e81c3c4c0187ffe00000,0x661086121f28204347c10f8,0x10ff01d9c180c7c771c0000,0x464083129f382043476401e,0x603098189cb880e0381cc1e,0x660087121f182013c0e4c1e,0x660081d2c7062054c81e0f8,0x60309c181c7880f01860cde,0x660007121f181043c0e4c1e,0x32c25c101a870c80186331e,0x618087181cb8809cc01cc1e,0x660087121f382043c0e4c1e,0x323247101a276080a07fc00,0x660081d2a7062058c81e0f8,0x303e3c08058130c01e7bfc0,0x370230d0601e33336183300,0x219fe000c0ce671f3ec6000,0x503ce01c7ce00070e07bfc0,0x223ecc2200788f4fe000cc0,0x6c000cc47e668cc0607b300,0x431dc0383980383871c1df8,0x303ef00186600f0f7ff8000,0x660087129e382043e060c1e,0x313e5c100461800f9e03fc0,0x207e781004f1801f3e39c00,0x41308c121cf880f01800cde,0x20fcfc3801e00f0f1e78000,0x407f800f03c1e01f3effc00,0x2a1e3e20063060e00039df8,0x243e7c10078030001e7bfc0,0x227eb8200630078700ffc00,0x447f001703c11f003effc00,0x187df83f0000001f3effc00,0x1fde60fc0ce67070e00000,0x6180e000fbf078070e39c00,0x608ce012c706205471190f8,0x60b0e0121f18205047640de,0x433108f86180e393008701e,0x60e0e012373020454dc05a9,0x60e0e012373021464dc01a9,0x618066103fc018070effc00,0x4c3120f980988343e003fc0,0x387ff8000000001f3effc00,0x6300c1c1ff8e383871c0000,0x608ce012c50e205471190f8,0x281f3808c60078073e39c00,0x41e101ef0400781f3e39c00,0x60b0e0109f18204367e001e,0x61c0c3047e788343e060cc0,0x433108f86120e393008701e,0x628046103d7100c00f381f8,0x301e5e1401f01f870039c00,0x466019ff003e1f070ec6000,0x60b0e0129e382043676001e,0x284f230a06204c23c68701e,0x60b0e0109e38204367e001e,0x6301c02180183c2b79580c6,0x6301c02180183c234b500cc,0x41e121f700301f9f0039c00,0x6301c021801a3c2a78584c4,0x6301c021801a3c2a3b50485,0x41e181f30031801f3e39c00,0x49806610fff000070e39c00,0x41f120f980988f4fe000cc0,0x431d0e3e000e3f3f71c0000,0x6301c02180163b2c7760106,0x6c010c26001ecc8f619b300,0x43e101f700301f9f0039c00,0x290f260906409843c0a1cf8,0x6c010326006653a3396001e,0x49e101f30031801f3e39c00,0x296320c906408354c81e0f8,0x6c0107260046c3b319e001e,0xccccf0799f8c0c0000001e,0x290f230906408c50e060cde,0x9e181ff0030001f3e39c00,0x6c010726004653a3396401e,0x3e121f700301f9f0039c00,0x6c013021801e3c0f79e0cc0,0x290f260906409443c0a1cf8,0x291b260906409145c0c19a9,0xf80e6133c3e00070ec6000,0x6c01182039301b980eddc20,0x6300c061801a3c2a7950485,0x290f230906401c53e060c1e,0x6300c061801a3c2a79504c4,0xb3070c9e4670000618001e,0x6c01072301065393c06701e,0x6301c06188183c2a795008d,0x6c011c2261064f839803fc0,0x680d302182183c3379e001e,0x6c11182019301b980eddc20,0x6d010c2061060f839983fc0,0xb3070c1fe60030c6180000,0x40f0e0129e382043676001e,0x63010c085c17c030163ade0,0x630103091a27cc00469f01e,0x6301c00198663c3c79e001e,0x630103091c47c00c469c31e,0x66011800f83ff8070e39c00,0x63010c085c0fc030163ade0,0x290f230086409c53c064c1e,0x60c1030a1c87300cf800cde,0x290f260926489843c0a0cf8,0x291b26090e429846c2c19a9,0x6181260c3c0fe0180039df8,0x32324cd202668fc0607b300,0x231cfe19c78e00000001df8,0x284f230906608c43c0e0c1e,0x6180e020e700601c1ee3cc0,0x6180e020b70060161aaba01,0x6180e020b70060151caba09,0x6180e0207f00600f387f0c0,0x284f270906408c43c0e4c1e,0x6180e0209d08601730be038,0x6180e020b61060151cb3601,0x6180e020b61060151caba09,0x6060e021370038464bc01a9,0x60c0b0207d8033f31863300,0x6060e021370038454dc05a9,0x60309c261c608cfc0000cde,0x6180e020bf00601730be038,0x60c0e0226700700f981bfc0,0x6180e020e606601c1ee3cc0,0x6060e021360238464bc01a9,0x6060e0211e0838434fa00f8,0x6180e020bf006417309e038,0x6301c00179862f335980300,0x618061209f006413309e138,0x60c0e0207f00334c1f9b300,0x6180e0207e20600f387f0c0,0x600ce021a700275471180f8,0x6301c00179862f1c58e40c0,0x6300c0e16620c02c58e40de,0x6180e060b61060161caba09,0x6180e1203e106013169bf00,0x61806120bf006413309e038,0x6180e120be10601316bae20,0x6030e4219f002c4347e001e,0x6060e1213f00384347a00f8,0x2f01f1984e08c4f8600cc0,0x6301c00179982f1f469c000,0x6190e0209f086013309e138,0x26c16d8c4b08763c025020,0x6090e0209f08601330be038,0x4f02f25821ecfc00180cc0,0x5b03b33021e9c90061c0c0,0x6300c3211e1823135efc000,0x5b03b26821e9f90001cc00,0x26c15d8c4b08763c005020,0x26c15d8c4b08767c006020,0x2f00fd984668c4f8780000,0x7c03f2662663f0c0618000,0x60c033281999f00c061bfc0,0x23c17d8e4b88363e003000,0x3b01bdb04a68c1f2604000,0x2cc15d984d0834b8801220,0x6300c1e1c60e38387ff8000,0x60c073281999f000061bfc0,0x6060b8243ec018980039df8,0x27c17d864989363c007000,0x3e01fdb04ce981f0e00000,0x27c17d8c4b08767c006000,0xb0e03c783983c330000000,0x6c002e2139b0c7a701001f8,0x2f01fcb84664c0f8600000,0x19e207f3000e077ffe00000,0x2f01fdb84e68c0f8600000,0x23c1fc964983353e000000,0x61806620ff0078070e39c00,0x3701bd8643ee0530604000,0x466201f3003e1f67cec6000,0x4260580c3dc118000039df8,0x6a001e2039f01f9f0039c00,0x23c1bd964b88343c0040c0,0x680066203f3060070effc00,0x2dc1dd984d0874b9000220,0x6380c6203d30078700ffc00,0x6280c6203c7007273ff8000,0x2dc1dd984d0874f9000200,0xfc3f0b85604c8c0618000,0x698066203c3180070effc00,0x39c1fdb04f0871f3000000,0x4f03f139de10cc0060001e,0x3f01fd984e68c4f0600000,0x60c170087879f0001e78cc0,0x38601fcf00ce671f3e00000,0x6180e010fcf0001f3e39c00,0x25c1ed91cc69854c001020,0xfc3f1b85e00f8c0618000,0x27c1bd964d89353c004000,0x25c1ed91cce9854c000020,0x646098203cf180073e39c00,0x27c1bd964b88353c004000,0x260f830300c6536cb80401e,0x27c1bd9e4d88343c080000,0x260f830303c1500c381cc1e,0x25c1ed93cc69858c020020,0x2362c0e1003654b80f19020,0x26338c001b194c30e018cde,0x230ec320007e53a33960000,0x230ec321003ec3b319e0000,0x203e3c280067330c1e7b300,0x230ec321003e53a33964000,0x20f2f02000663c3c679801e,0x2332cc201878cc8f6198000,0x230ec321801e53a33960000,0x230ec300803ec3a33964000,0x230ec721003ec3a33964000,0x26338c021b194c30e000cde,0x260f83028307130c387fc00,0x166207fc00c078070e39c00,0x278383009bc1500c381cc1e,0x20f3b00818790c30679801e,0x203f8c0a001e4333e663300,0x27c1fd9c4f08747c000000,0x27c1fd964f88353c000000,0x23c2c0e0406ef0ac0678200,0x23c2c0e0406e74a80e58220,0x206ed82420c61b8730c5020,0x203ecc0200e64f839803300,0x23c2c3201878f0a318780c0,0x20f2b0e801983c33618001e,0x23c2c0e0606694a80679200,0x23c2c0e0606674a80e58200,0x21e2c1e4003e7898c039c00,0x23c2c1a0486c71a80a70201,0x23c2c0e0606654a80e59200,0x20f2f000199e3c3c6180cc0,0x214ec324003e6393c067000,0x213ecc2400e64f839803300,0x3cfc0c781e0cccc000331e,0x23c2c0c0206ef0a80e58220,0x34327c001987c3001863fc0,0x207ed82400ce1f8730c6000,0x214e631007066060a06701e,0x30c3f00018183c3c679801e,0xfcf0e660663c3c6180000,0x23c2c0c0206ef4a80658220,0x243e7c1006660c001e7b300,0x603088c89a5fc0005efc000,0x283e3ce00660c0c31863300,0x66011813042f80171ebbe00,0x660081c0fb3e7860c039c00,0x278283e080d9e00f381c0c0,0x603018d284d8036fbe04000,0x60c060da0760030c806331e,0x66010c11841f400f9f83fc0,0x23c2c1e0406ef0a80e58220,0x660007d03f0e1860c0ffc00,0x23c2c1e0406ef0a80e78200,0x6c000f019e66c0c079e001e,0x61810614c50e60f80039df8,0x23c281e0406ef0ac0678200,0x49830008b91e97e000bbe00,0x22d2c0e0406ef0ac0678200,0x60c090cc1ae70c00980331e,0x4b030008787e3ff01e78000,0x6c013007807e3f3f1e78000,0x660007d0c7300760c0ffc00,0x238ec320805ee3b018e00c0,0x48630009398ea79801c01f8,0x60c1501c041e700f9e03fc0,0x63014011841fc0301e7bfc0,0x2386c160406cf0a80c70241,0x66011413041f100f3e7fc00,0x461f8003c0ce6778f0001f8,0x2252c1e04066f0a80679200,0x303f03c380e07f7ffe00000,0x4c0c0f39801ec0c079e0cc0,0x23c13c207e003f3f1e78000,0x63010c28041fc0301e7bfc0,0x670003d0659903306183fc0,0x22d2c1e0406ef0a80678200,0x630083c87b9f30006183fc0,0x23d281e0406ef0ac0658200,0x20f10f260600cc8f61180c0,0x60e081c83a7fc0007ff8000,0x20cd0ce60600c30f2941200,0x119c99dc3c300078f0001f8,0x20cd0ce60600478b4940300,0x307f07d80600e0e03effc00,0x66011813043f801f3effc00,0x2c31c3218182c182611328d,0xc3ca3db85e00080007bfc0,0x1f0133f980000f0f6183fc0,0x2c3143618180c1826113685,0x1f803fc7f83e1f1f0000000,0x2c3143618180c18261136c4,0x704070106259a00339640de,0x2c3143618180418243132c4,0x70407010324da0092d2c271,0x2c31c3618980c0826313285,0x70407010324ba0082b34231,0x1fc1fdf87e00f0f1e00000,0x704070101a49a008291c21e,0x206d06e3050047e330c5020,0x638007c0f9feffff0000000,0x2c3143618980c1826113285,0x233133218406f0f3000331e,0x704070106259a102395c0c6,0x704070103a47a00c273c318,0x704070106a59a0023b54485,0x704070106a59a003395c0c4,0x704070105a57a0043764106,0x704070104a59a210395c0c6,0x233033c199e7f00f0003300,0x704070105259a0100b540cc,0x704070106a59a201395c0c4,0x704070106257a0103764106,0x704070105a59a011395c086,0x2c35c3618180c082611b2c4,0x2c19a1a0c0c060e030c45a9,0x70407050625ba10239540c4,0x704070505a59a0103954486,0x21cd0ce065803cfc060001e,0x2c0da0e0c0c044e030c50f8,0x2c0d82e1818044884940fc0,0x207d07e3050067e730c6000,0x233133f018603c3f6180000,0x704070504a59a21039540c6,0x608ce012c6860438a9010f8,0x704070105a4fa0082f5c220,0x704070506a5ba2103954085,0xc3fc3061866c0c06183300,0x704070105a4fa0182f5c020,0x608ce012c68e2038a9010f8,0x704470106259a310395c086,0x283d872303018063a0670c0,0x704070106a4da0183d6c041,0x21b01bcc1b1f1f60a004000,0x2c3183e19980c0c36183300,0x704070106a4da0193d6c001,0x704070107a47a00c377c100,0x383183c31b011063a667000,0x704070107a59a003397c0c0,0x2c0d8ce16180c0b0196031e,0x283d932383018033e01b300,0x2c4d88e16120c0a019e001e,0x383143c19981c030679b300,0x2c0db0e2606030f0180331e,0x383107c31b011063a667000,0x704070107a4fa0082f7c200,0x704011105a46240c2f5c200,0x708061d0c2b1c02071381f8,0x710043d181678370981b300,0x708044d062b95020791801e,0x708064d0e299c020599801e,0x708061d0a2b1c02071380f8,0x704071107a47a008275d200,0x704070107a4fa018377c100,0x36026610383e7860c039c00,0x704070107a4fa0183f7c000,0x70c060d06299d02059180de,0x70846190c2b1c12071301a9,0x610cc315870640709803fc0,0x704051105a4f24183f5c000,0x704070107a5fa0103f7c000,0x704071107a47a018375d000,0x7080661038bf58278f06000,0x704052103a5f28103f3c000,0x704072107a4fa0102f3e000,0x27c1fc9c4b02747c000000,0x700c7010e259a0133fe0c00,0x138258043a0f980000c61f8,0x7080a4007cb8233c99180c0,0x708024d060be533c9900c00,0x704070d07a59a0103964c00,0x705072105a47a410273e020,0x708060d0a0b74338a901c20,0x704070905259a001396484d,0x383143c99981c000679b300,0x383113c39b014033e603300,0x21cc6ccc63797c00800001e,0x21701bcc1b1f1f60a004000,0x708064d0e09f432c9980c00,0x270db0f060610030618331e,0x30c03c0a05004f8f0003fc0,0x381d87c3c3018078f039c00,0x20ed0ee60600c3a731a0020,0x21f01fcc1b67730c9800000,0x30c2191804888b4be002de0,0x20bd0be606005cac271c000,0x21e23830023e87e03039c00,0x1c310cde1980303079e001e,0x161d861f00c0071830ffc00,0x170dc31f806003001863fc0,0xc3e0ff80186303079e0000,0x601c8c09426fc0006f78200,0x601c9803c0ff9867ce00000,0x601ca80e034f180031c01f8,0x20ed0de60600d8b40738020,0x20bd07e606005cac271c000,0x20ed0de62600d8b80718020,0x640c8604a136e0e000ddc20,0x20bd0fe28600ccac2718000,0x20bd0fe08600ccac2798000,0x20ed0de62600d8b40718020,0x6c000fe079e0f0f01e78000,0x1fc99cfc7c018070e00000,0x650c8304619ef0b00003fc0,0x644c8304613ed0e0007fc00,0x407d18303b307867ce00000,0x2c1da1e4c0c060e000c61f8,0x20fd0fe60600f0b31878000,0x3602e000e438606086e3cc0,0x2c1d89e1c180c0a031c01f8,0x20fd0fe606005cac2718000,0x3031cc078006cccc061bfc0,0x1660e610fcc000070effc00,0x301e41d60381380071c1df8,0x28e330080271c00768d8c20,0x28b330088259c00358fcc00,0x11ce60d387000f707860000,0x28b330081259c01156e4086,0x28b330001a59c01156ec084,0x28b330081a5bc01056e40c4,0x107d31f8c040c7a731c0000,0x10bf08d86180e39318e4000,0x119f01d701301f9f00c6000,0x10bf04d86180e39318e4000,0x288f30086257c01056bd200,0x288f30086257c0101ebd200,0x139f01d700301f9f00c6000,0x288f30006257c0045e9c300,0x10ff09d8c180c7a731c0000,0x288f3008621fc01056bd200,0x39821e00383f9867ce00000,0x119ea1e3013078f800001f8,0x381c1fccc0f07867ce00000,0x3302b0c8641e30336183300,0x30c29c007c99803ff818000,0x340ec4016458c0c05ee40c0,0x30728b021c47805f5f04000,0x10728b009c47804f7f80000,0x87c61c7c6c080180039c00,0x3602d0007c983030e01bfc0,0x3602c6003c3e6060b03fc00,0x3622c4003c2e4860a03fc00,0x1422c4007c2e6060b03fc00,0x31e298003c0f1867fe00000,0x704041950b8106291d74341,0x3c028701185ec0905efc000,0x1582b8083d0e189800c61f8,0x111e81c3c471403ffe00000,0x3602e00304c018182ec5c38,0x3602e00304c018180e64d18,0x7044431503850b201964f06,0x287f3808023fe0003effc00,0x307e78100700601f3effc00,0x141e81c9c470c0c07ff8000,0x40ff001e07803f3f7ff8000,0x30fff00000003f3f7ff8000,0x49830008f93e9fe000ffc00,0x78000fc1fb81c03f7ff8000,0x1f018ff1f800003f7ff8000,0x3606e0830444181828d542d,0x160ae04314c2181828c50e6,0x21ffe00000fe7f7ffe00000,0x4e030003f8fe7f7ffe00000,0x7fc7fcffbffff000000000,0x281f2808003eb8d80f38000,0x30e23600398edfbf0100000,0x3382d8003e0e188030c61f8,0x604ca338011e50e0207fc00,0x180c70c5fb18f0300060000,0x281f1804c23f7880c039c00,0x107e66033bc1f8070e00000,0x301e31c1c1f0ffff0000000,0x30c28c0c06800c0b99832c6,0x13e2f001fe0e38380e38000,0x107ce6133fc000070ec6000,0x281e660300fff8070e00000,0x10fecc067f800f0f6180000,0x87e66133fc000070ec6000,0x604c8b1c047e403fb918000,0x30c28c0c1e800f0c999b300,0x30c28c0c16840c0c998168d,0x107c7e133fc018070e00000,0x30c28c0c1e840d0c998b284,0x6c00332600783c2f61180c0,0x6c0023e480d86c5cc01c0c0,0x6c000be1618653a33964000,0x61c023e065863cfc0000cc0,0x141e81c9c471c0007ff8000,0x630c0f21841ef0f31860000,0x6c000fe160a6c3a33960000,0x3602e000e4386060a666c06,0x580c630378d85c63a604000,0x430c4f2879e1f0001860cc0,0x1c0d3321f8003c3c6798000,0x21b3600084c01c6c9e80cc0,0x21b3600084c01c7c9e00cc0,0x21b360101cc01c6cbe04c00,0x21b360109cc00c3c9e80c00,0x21e3601024c01b78ae01c20,0x3cec0e60068f4a80040226,0x340ec4016478c0a039780c0,0x300e0ed82470c0a037b8020,0x1e0260d300c6181828c50f8,0x30c21f101c99803ff818000,0x66011803383fe71830c6000,0x60c1500c181f730c9803300,0x706019c43ec01f87f000000,0x30720bd80446c0a03f7c000,0x461e1820ff00671830c6000,0x2a330c081c9f0070e603300,0x24cf3010607ec3cc6180000,0x4fe30e98419c30079e0000,0x1fe61e304318778f000000,0x260cc4d307180060a06701e,0x233f1c08051943b00003fc0,0x23c03cc07e66cccc0003300,0xc1cb1d9c5f000c00001df8,0x2530e3101ee000038603fc0,0x219c99d0c7c0001f3ec6000,0x1702b0c984660c0f1863300,0x1c0ec306199830306183fc0,0xb1c71d7c3f100000001df8,0x8f1330c7a61c00061180c0,0x8cd30c87a61c0002941200,0x1fc1fdc7f1e7070e000000,0x50e0c1d9f98ec0c071c0000,0x28c330080261c00f2760f00,0x28c330082261c00b2f41e20,0x28c330082a61c00a2d49a61,0x1330c3c79e66c0c00003300,0x14ccf0d9e5980000618001e,0x283f1404021f5080c07fc00]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L14 : List ℕ := L14_0 ++ L14_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L15_0 : List ℕ := [0x7f83fc3fc7f9feffff0000000,0x1278600083c87a1ff0001e7bfc0,0x81fff000001f87e3f3f7ff8000,0xa43e4e080143e704047f001df8,0x124c600091c93a8f98004fc01f8,0xa0fe7808010ffc0001f3effc00,0x13e060000fc1f87e3f3f7ff8000,0x11f0700007c0f83e1f1f3effc00,0x11e070000fc1f87e3f3f7ff8000,0x1238600083cc7b1ff000007bfc0,0x987e3c100207e00f0f01e7bfc0,0x1807b8021c0c03e1f00f1e7bfc0,0x121c600091cc3a8f3800f001df8,0x9f8603d003c00e00f0f1e7bfc0,0x1807b802600383e1f00f1e7bfc0,0x124c608091ca3a8f98204fc01f8,0x1e00007c07df07c01f1f3effc00,0xa3c641c2013c60e80e03039df8,0x18781c03001f801e0f0f1e7bfc0,0x1258610083c87a1fb040981bfc0,0x1f0007807800f83e1f1f3effc00,0x10f838039c0c001e0f0f1e7bfc0,0xa43e4e010143e7040c07039df8,0x124c608091ca3a8f98208f061f8,0x18f038038000f83e1f1f3effc00,0xc0fcf81002706001f1f3effc00,0x119c7000f006398e070771c1df8,0x1238620083c87a1f7080e07bfc0,0x180fb003001f07c01f1f3effc00,0x119c7000c1c6398ec0c071c1df8,0x1238620083c87b1ff000007bfc0,0xcc04e010610c4c005618cc5871,0x8c7d9c2003c001e0f70e07bfc0,0x10f83803e003801e0f0f1e7bfc0,0x1278600083cc7a1ff000007bfc0,0x119c70003e06398ec7c70001df8,0x1f80003c03c079e0f0f01e7bfc0,0xcc04e010610c4c0072486a4c38,0x18781c0203f801e00f0f1e7bfc0,0x1403c6009611c70e005871381f8,0x1c079c01c03801e0f0f01e7bfc0,0x110fe001781f043e001f3effc00,0x124c600091892a8d98004dc01a9,0xa07e3c0c0187fe000001e7bfc0,0xa4664c080146660434ce00168c,0xa07c7c080187fe000001e7bfc0,0xcc04e010610c4c0046486c4d1e,0x93c641d2030c0c087f80039df8,0x978603d403181810c031e7bfc0,0x93c641d2030c0c107e03039df8,0x978603c403183810c031e7bfc0,0x93c641c2030c1c107e03039df8,0x8f8603c80238700700f1e7bfc0,0x99c621d1023c6008747f001df8,0xb38603c600f831f8f00007bfc0,0x1498400d23146660034ce01b31e,0xcc04e010610a4c0032486a4c38,0x124c60049189328d98014dc05a9,0x978603d002786000f8f007bfc0,0xcc04e010610c4c00323888d0ac,0x1246604090c91a878c10476431e,0xcc04e010610e48803608ec5c18,0xcc04e010610c4c202628ac50ad,0xcc04e010610e4c803648ec4c18,0xc0fcf81003801c01f1f3effc00,0x3f8463e1c3c001e0f00007bfc0,0xcc04e010650c4c005608ccd831,0x9f8483d00338300000f1e7bfc0,0x8c7d9c2000f831f8f00007bfc0,0x1438460083d07fe0000f1e7bfc0,0xa4c65808114c6c0031bc6c5026,0x141c4c0101e03980c7c771c1df8,0xa4664c080546660424ce00968d,0x10784c0103fe00600f0f1e7bfc0,0x1438460103d07ce1800f1e7bfc0,0xa4664c090146660034fe603300,0x101fe001f03e007e3f3f7ff8000,0xcc04e0106104cc002628ac14e4,0xa4664c080946660404ce00968d,0xa986b0000c99d863ccc618001e,0xcc04e010610ccc202628ac50a5,0x181c270201f003f1f8070e39df8,0xa4664c080946660414ce0132c6,0xcc04e010610ccc2026388c50a6,0xc1fff000000007e3f3f7ff8000,0xcc04e010610ccc202638ac50a4,0xa4664c080946660014ce01b2c6,0x178040e0f006398e070771c1df8,0x499cb0d4c36001e3ccc6180000,0x18381e0203fc00e00f0f1e7bfc0,0xa4664c080946660414cc2132c6,0x1826380208cc0347134c389f01e,0xd805c000ce1800ec4886759220,0xa8c698000c8dcc698e006c5026,0x99c621d103800708747f001df8,0x1a06230280c98660cc03679b31e,0xcc04e010650c4c003628ac54a4,0x983e1e12038000e78e03039df8,0x1a06230280c98467c00c679b31e,0xa4664c0809466604149e213286,0xcc04e010650c4c005618cc5831,0x9cc611d0838013047274fc01f8,0x181c380211cc030f4738f001df8,0x87c681d4026007138c00e39df8,0x181c380241c6018f07c071c1df8,0x8f8603c802c04e1800f1e7bfc0,0x93c641d2027043087f80039df8,0x978603d402e04610c031e7bfc0,0x93c641d2027043107e03039df8,0xcc04e010c1184860c441740f06,0xb38603c603c001e0f70e07bfc0,0x188c238221f002f0f8870039df8,0x8f8603d002e04610f001e7bfc0,0x181c330031d83e0ef8f80001df8,0xcc04e0106108cc006228a95438,0x8f8643d002604610f001e7bfc0,0xcc04e010610ccc206228a95031,0x3f8463f800f801e0f00007bfc0,0xcc04e010610ccc206238a95030,0xcc04e0104d09cc00464909e138,0xcc04e010650c4c001228895033,0x121c2c0301c60180c7c771c1df8,0x103c380211cc030f4738f001df8,0xa41e43088149e384063d88401e,0xa43e4e09032027087c07039df8,0xa46448480906e60404cc2132c4,0xa07e3c0c03801e00f331e7b300,0xc07cfc1001f861e00001e7bfc0,0x1403cc0130250030d8b80f381f8,0xcc04e0506104cc0026288c14e4,0x1411cc0130248018cc9c469f01e,0xcc04e050610ccc0026288cd0a6,0xd804c0d0c019986c4886141226,0xcc04e050610ccc2026288c50a6,0x1403cc0130244060f0a80e79fc0,0x1826380260011b47134c389f01e,0x138020cd0ce60018c38f6160300,0xcc0ce010610c4c0036288c50e6,0x188c218380043af0f8870039df8,0x188c218380043af1e0073039df8,0x981dc020c26000ec4886141ee0,0x1403c181c03400306787c0c61f8,0x1a0c260218103c0e6067cec61f8,0xcc0ce010610c4c0036288c54ac,0x182c380260013b0f275871381f8,0xcc0ce010610c4c0036288cd0a6,0x1803b8023808c2f0f8870039df8,0xcc0ce010610c4c0036288cd4a4,0x1803b8023808c2f1e0073039df8,0x4c0ce000650c4c2026288c50a5,0x188638021c0419667373980331e,0x1803a6029820c40f8078f039df8,0x4c0ce000650c4c2026288c50a6,0x1270600087c8fa3fe0003effc00,0xc81cc0d0c11858004c46741238,0xcc04e110610a4c0036086c5c38,0x10cc3803860c008e27474fc01f8,0x10d838038c0c001e4c0f981bfc0,0xcc04e0104d09cc00c2490a601e,0x10f03803e003002e0f171ebbe00,0x10f03803e003003e1f1f3effc00,0xcc04e0104d09cc00c24903af00,0x11e070003c01f87e3f3f1e78000,0x103c26027810c73060070e39df8,0x1a0627024c101e60cc03679b31e,0x18701c0207f801c01f1f3effc00,0x10cc38030e0c008e27474fc01f8,0x1e0000fc0fde07803f3f7ff8000,0x107838037001801f0f301e7bfc0,0x7e030ff0fc000003f3f7ff8000,0x1441c0c190380018b3f0181b31e,0xcc04c110610e4c003608ec5c18,0xcc04e110610e488036086c5c18,0x981dc020c26001e44884940fc0,0xcc04c110610e4c803608ec4c18,0x10781c02f02181800f0f1e7bfc0,0x148641c0a0d41e784083e060cde,0x141c470081d03df100380e39df8,0x981dc020c26001ec08c6160fc0,0x11e030c3cc00781e0f0f7ff8000,0x12866100a0c599673c43998001e,0x18c0103c83dc7ce00070e07bfc0,0x1980031d01f83980383871c1df8,0x129823027c30001f0f001e7bfc0,0x1980203d03e60060f0f01e7bfc0,0x12602c03f00180600f0f1e7bfc0,0x919d33240078267cc00061b31e,0x919d33240078660cc03061b31e,0x10b838031c0c001e4f0f9e03fc0,0x833d662800f04c007070ec61f8,0x30f987df83f0000001f3effc00,0x919d33240078466cc0f061b300,0x10664c0108f861802313469f01e,0x1411cc0124260018cc9c469f01e,0xb41c4f2103182184c43f800cde,0x101e4c0120f980188343e060cde,0xb41c4f2103182184cc07818cde,0xcc04e010c11248608079120f18,0xb41c4f2103182194083e060cde,0x10784c0102fe00600b07163ade0,0xcc04e010c118c8a08469381a31,0x1f0001e007c0fbc1e01f3e39c00,0x7c0463f8003801e0f70e07bfc0,0x10664c0108fe00382313469f01e,0x8d1d932043c0046134c389f01e,0x118640c110f980188343f800cde,0x1f00007c07cf03c1e01f3effc00,0x11e0403104f861802313469f01e,0x983f0e03006398ef8f80001df8,0x101e430140e78019cc300618cde,0x863cce1003e000e070771c1df8,0x10664c0104f861802313469f01e,0x919d330400f8660cc03061b31e,0xcc04e010c11a48e08479980e18,0xa83c7e20036007138000e39df8,0xcc04e010d118486044391a0e38,0xcc04e010d11848604479180e38,0x1e3b3e3f000380e38380001df8,0x1980218d182460268f93c064300,0x11987000c304789e8343e003fc0,0x11987000c304799883c0601bfc0,0x11867000f0071926231318e701e,0x103c7000c6183d0e60e03039df8,0x1186700033071926e393008701e,0x11e070003301783e2f1f469c000,0x10f0580007fcc00e07070effc00,0x10f01863e003c00e07070e39df8,0x118641c120f980988343f800cde,0x1205e0109c0d82e10b049622de0,0x161843004f107e18f0031e78cc0,0x1203e080960cc2b107208f061f8,0x103c4e0101ef043060070e39df8,0x101e470180e78219cc300618cde,0xc81cc0d0c1185800c8c6778300,0x126060208988b24dc0085cac609,0x126060208988b24bc0085cac209,0x47c131cf1d83e7000000001df8,0x13c0201e7800c0f078070e39df8,0x11e010e33019c00e070771c1df8,0x13c021839800c00e0778f039df8,0xcc04e0104d0a4c00860989f01e,0x178043000cc0781ef0f01e7b300,0x13c0606019c338ce671f3ec6000,0xcc04e01065094c004618cc5833,0x11e0500231f80070070771c1df8,0x161847000f107e18f0031e78cc0,0x1403cc010e21c180d8b80f381f8,0x16304e001e00fc30071f3e39c00,0x160641c0c31c1c863070f800cde,0x13c001e3980cc00e0760c039df8,0x160641c0c31c1d8030707818cde,0x178041c0c304789e8343e003fc0,0x1260602088c8ba4744081e9d200,0x18e0101c81de3c70003871c1df8,0x178041c0c304799883c0601bfc0,0x17804070f0071926231318e701e,0x181c0f01c039c18007070e39df8,0x160c4380c6183d0e60e03039df8,0x10785c000f3981800f0f1e78cc0,0x18e0101d803e0070073871c1df8,0x10785c000f1f81860f0f1860cc0,0x1618470303101a07c0301e7bfc0,0x181c201d01f801803f3f7ff8000,0x180381e2180cc0fe7f67ce00000,0xb03c5e220033af0f88700001f8,0xb41c4f210059a787c43980001e,0x1cc0101c81d304c01878f039df8,0x1530460306003c0e181f3effc00,0xb03c5e220033af1e00730001f8,0x1c60081c41e1c20f38c071c1df8,0x107c7000c6183d0e60e00039df8,0x833d662800c3c0e6060c0c61f8,0x11387000c304789e8343e003fc0,0x8c3d96208303b01205871381f8,0x111c7000f006394e072731c01f8,0x13c041c203fc001e0f70e07bfc0,0x113c4603060f04c180070e39df8,0x983f0e0301e078038380e39df8,0xc07e03dc03801e0f0f01e7bfc0,0x126060208948b24dc0095cac201,0xcc04e01065094c005618cc5831,0x919d33240161a670cc0618331e,0x1260602089c89a47c00c5e9c300,0x3cc07e01fc3f8ce67070e00000,0x184c1c0211f8013047274fc01f8,0x18581c0203f801600f4c981bfc0,0xcc04c110c11a48e08439980e18,0x863cce100383980c0c071c1df8,0x184c1c0211f8013047278f061f8,0x981dc02182460268c90c07cf00,0x93c4e1e002cc40e0060c039df8,0x181c130241e60271f8000e39df8,0xcc24e010c118486044391a0e38,0x181c1c0211f800f08747f001df8,0x1838380063cf831f8f00007bfc0,0xc81cc0d18130518108cc6643c0,0x181c170241e60071f8000e39df8,0x18380e0283ec04e0000f1e7bfc0,0x181c1c0211f8013047274fc01f8,0xcc04e0104d0a4c0082490a601e,0x1898130203e604610fc01e7bfc0,0x7e067018e00380e073871c1df8,0x10f8403f800f831f8f00007bfc0,0x1898130203ee04610f001e7bfc0,0x1426460108d11c998023269f01e,0x1980130203ee04600f301e7bfc0,0x18781c0203f400e00f8f007bfc0,0x1938160203f000e1800f1e7bfc0,0x1260603088c89a47c00c56bd200,0x141c4c0101c639f0c7c70001df8,0x1260600c8b08e259c0035ee40c0,0x148640c110d41e187043f800cde,0xcc04e0506109cc004608ccd832,0x1260603088c89a4744081e9d200,0x1403c1812614c40e60e700c61f8,0xa8668c010c87c66ccf00603300,0xa8668c010c878e6ccf00603300,0x1c0386601e03c0fe7f67ce00000,0xa8c698001c8fcce98e00ec6000,0x14e0401d0e11c780073871c1df8,0xa8668c010c27ce68cf00603300,0x148641c120d41e187043f800cde,0x148641c120d41e187083e060cde,0xa8649c000c27ce68cf00603300,0x141c470101d83e70c0000e39df8,0x1403c3814614c50e60e700c61f8,0xcc04e010c11a48808439980e1e,0x18c0218087d0ffc0001f3effc00,0xcc04e010610d48405600e4d860,0x18c0218087e0ff00601f3effc00,0xcc04e010610dc8604608ec5c20,0xcc04e010610dc8604618cc5822,0x18e038038001f87e3f3f7ff8000,0x124c6080918a328d98204dc05a9,0x124c608090ca1a87982047c10e6,0x1241e080960ac2b1832071190e6,0x124c6080918a328d98014dc05a9,0x124c6080918a328b98204dc05a9,0x1241e080960ac2a9872071190f8,0x1246608090c89a878c2067e001e,0x1246608090c89a871c2067e001e,0x9981c3d03e78000c0c01e7bfc0,0x1246608090c89a278c2067e001e,0xb30381e01c0c301801f3effc00,0x1246608090c89a279c2047e001e,0xd805c000ce1a016c08c6760206,0x1246608090ca9aa71c20676001e,0x9981c3e03e60060c0c01e7bfc0,0x124c6080914a328d98214dc01a9,0x1246608084ca1a878c3067e001e,0x1241e080850ac229832071380f8,0x1246608084ca1a278c2067e001e,0xcc04e010610d4c405620e4d060,0x124c6084918a328d98214dc01a9,0x1246604090ca1a878c10476431e,0x1258600c930a6299b0031f9b300,0xf807c003807003e1f1f3effc00,0x124660c090ca1a871c2067e001e,0xcc04e010650d48405608ec5c20,0x124660c090ca1aa79c20476001e,0xcc04e010650d48405618cc5821,0x1241e090960ac2a9872071180f8,0x198020cd0d242016c38f6160200,0x3f003fc3fc7f83e1f1f0000000,0x124660c090ca1a279c2047e001e,0x124660c090ca1aa71c20676001e,0x7f0387f87c00000001f3effc00,0xcc04e010650d4c404628ccd023,0xcc04e010650d4c4016388c5026,0xcc04e010650d4c404618cc5023,0x124c608090ca1a879820c0a1cf8,0xcc04e010650d4c405628ec5420,0x1246608090ca1a878c20c084f1e,0x198020cd0d262016c78b6140220,0xcc04e010650d4c405618cc5021,0x124c608090ca1a879804c0a1cf8,0x124c608090ca1a0f9820c0a1cf8,0x1246608090ca1a279c20c0e4c1e,0x1241e080960aa2b18320c81e0f8,0x120e608090ca9a871c20676001e,0x1246608090ca82878c20e060cde,0x124c6080918a2a8d9820c2c19a9,0x1241e080960aa2b10720c81e0f8,0x1241e080960aa2a98320c81e0f8,0x1241e080960aa2a98720c01e0f8,0x12986100a304791f33c0607b300,0x1246608090ca9aa71c20e060c1e,0x7e04ce33001c07007070e39df8,0x124c608081ca1a879824c0a0cf8,0x1241e080950ac2b18324c81e0f8,0xcc0ce010610d48405608cc5c28,0x1241e080850ac2298320c03e0f8,0xcc0ce010610d48405608ccd821,0x1246608084ca1a278c20c0e4c1e,0xc81cc0d0c11a508088c6778200,0x1241e080950ac2a98320c81e0f8,0x124c609090ca1a879824c0a0cf8,0x124c6084918a328d9821c2c19a9,0x124660c090ca1aa79c20c060c1e,0x1241e090960ac2a98720c01e0f8,0xcc04c050610d4c404628ec5428,0xcc04e050610dcc404628ccd022,0xcc04e050610dcc404628ccd420,0xcc04c050610dcc404628ec5420,0x124660c090ca1a279c20c0e0c1e,0x124660c090ca1aa71c20e060c1e,0xcc04e050610dcc4046288cd424,0x707d9c203cc03018070e07bfc0,0x1f80fc01fc3f8fe0f0f1e00000,0x8c3a7838000c3f1f8000039df8,0x1930100d4633190898e300c50f8,0x87c501cc039c180c7c70001df8,0x19181301433780060ff31863300,0x1241e080960ac2b18320a901cf8,0xcc0ce010610d04605628ccd020,0x1246608090ca1a878c20a1070de,0x1241e080960ac2b18304a901cf8,0x1241e080960ac2a98320a901cf8,0x1930101d4633190098e308c50f8,0x1241e080960ac2a98720b101cf8,0x124c6080918a2a8d98208d061a9,0x190611c140f1e100c3fc0000cde,0x124c608091882a8d98208d0e1a9,0x1246608090c89a878c20878331e,0x124c6080918a2a8d98208b061a9,0x1241e080960aa2b18320a901cf8,0x8c3a19e1800c0fe7f78f000000,0xe0fff80000000001f1f3effc00,0xc3c087c81dc07c0001f3e39c00,0x124c6080918a2a8d91208d061a9,0x124c608090c83a87942087260f8,0x1930103140f36121805c061cc1e,0x1930100d46331909804730c50f8,0x124c608090ca3a8f942087060f8,0x190610c140f1e18180700660cde,0x12986100a304791f338c819b300,0x1246608090c89a279c20878301e,0x191813014337800703f0186331e,0x1930100d46331909846330c50f8,0x190601c140f1e08083bc8060cde,0x124c6080914a328d98218d061a9,0x1241e080950ac2b18324a900cf8,0x1901918146223901846330c50f8,0x1901918145331901846330c50f8,0x1241e080950ac2a98320b101cf8,0x1241e080850ac2298320b120cf8,0x87c631d0021c600c7c70001df8,0xcc0ce010610d4c4016288cd026,0xc81cc0d0c11a58808c46740238,0x1258600c930a6299b003981bfc0,0x1241e090960ac2b18324a900cf8,0x18c0206091d13f3000474fc01f8,0x124660c090ca1a878c30a1030de,0x124c6084918a328d98218b061a9,0x1246604090ca1a878c10a70701e,0x198023000fc1ffe00f0f1e78000,0x192610c140f1e10083bc8180cde,0x124c609090ca1a87942087260f8,0x1906118144e2e101906c061cc1e,0x1930101d46331901804730c50f8,0x1930107140f36101805c261cc1e,0x124660c090ca1aa79c20870301e,0x190611c140f1e101c03c0618cde,0x1930101d46331901846330c50f8,0x1241e090960ac2a98720b100cf8,0x124c609090ca1a8f942087060f8,0x1246604090ca1aa79c20870701e,0x1226620088c91a474c8039830de,0x124660c090ca1a279c20878301e,0x1226620088c91a274c80389f01e,0x81fcc1c301e3f8e383871c0000,0x124a608090ca3a87942087060f8,0x124e608090ca9a879c20870701e,0x19181301433780070cc31863fc0,0x121c640081c6398ef8f80001df8,0x1901903158307921508c067fc00,0x190c118141b2890106e030315a9,0x1203e2008e0ac27107804f381f8,0x190c118141f2a10103e03019cf8,0x1930101d463319011887c0c50f8,0x190611c140f1e10103f01860cde,0x1901907158307901508c267fc00,0xd805c100ce1a016c0886f58220,0x190601c140f1e08143b09800cde,0x1901907154307901900fc07fc00,0x1930107140f2e101039cc01cc1e,0xcc04e010690c4c006218c8d829,0x121c630081c83a8f78807001df8,0x1a18030c83e79c19c0331863300,0x190611c110f3e10103f01800cde,0x1980230102e058603b277738120,0x198020c120e218188f4fe003fc0,0x198020c120e600188fcc601bfc0,0x18c0218085e0bf0060171ebbe00,0x18c0218083e07f00600f387f0c0,0x18c0206091e23f0018474f061f8,0x186020c180e8181930c01e7bfc0,0x1930101d463339011887c0c61f8,0x18c0218085e07f0060171ebbe00,0x1930101d463339011867f0001f8,0xcc04e010710c4c0046486c4c1e,0x180390e1b021fa0138077ff8000,0x1b00260007c0f8ce6767cec6000,0x18302060a1e43cc018f80039df8,0x190611c150e3e101c03c0600cde,0x192610c140f1e101803c8780cde,0x186024c0c3e07f8030001e7bfc0,0x83ffe000003f8fe7f7ffe00000,0x1f00078007c0f83e1f1f3effc00,0x13c060001fc3f8fe7f7ffe00000,0xd01d80c1b230039806fb8040c0,0x1219a8333c081e00f00c1e7b300,0x121c630081c83b8ff8000001df8,0xcc04e0106d0c4c003618cc5822,0x123c620091c83b0fb8408001df8,0x1e000e001fc3f8fe7f7ffe00000,0xff87fc7fcffbffff000000000,0xcc04e0106d0ccc006618cc5822,0x1930021d463339011887c0c61f8,0x198020d90c66001cc68d6148201,0xcc04c050690ccc006608ec5c20,0xcc04c050690ccc206608ec5820,0xcc04e0104d07cc8102ca05cf00,0xcc04e0104d07cc8102ca85ce00,0xcc04e0104d03c901064b01ed20,0xc81cc0d0d1185800c8c6778200,0x1930023140f36101805c261cc1e,0x1a18070083e79e00f00f1863300,0x1930027140f36121805c061cc1e,0xcc04e0101d05c901060b03ed20,0x198020bd0726004653a33964000,0x1930021d46331909846330c50f8,0x190603c150f3e101803c0600cde,0x1330201f81c70231806730c61f8,0x136020e38e0e000f00070e39df8,0x13182433c3038106c0c07818cde,0xcc04e0105d05c901464b01ec20,0x10f0201e61d304cf801830c61f8,0x198020bd07248046c3b319e0000,0x10f0201e61d303cf980000c61f8,0xcc04e0105d03c901064b01ec20,0xcc04e1104d03cc81028a05ce20,0xd804c0d0b00f98650a03964c00,0xcc24e0104d05cc01428a05de20,0xcc04e0104d07cd8106ca81ce00,0xcc04e0105d05cd0142ca03ce00,0x198020bd07268046d3a31964000,0x4c24e0005d05cc81028a05ce20,0xc81cc0d0b10e58020a0397c0c0,0xcc0ce01059074901160b037401,0xcc24e0104d05c901460b03ec20,0x13c0209f81cc00b0385871381f8,0xc824e0104d05c901460b81fc00,0x10f0281e61c304cf801830c61f8,0xc81cc0d0b10e52020b01ff8000,0xcc24e1104d05c981060b01fc00,0x1a18070083e79c19c0331863300,0x181c1c0031dfc1f007070001df8,0x1918030d433780070cc31863fc0,0x1901827158307921508c067fc00,0x190603c140f1e18140b01818cde,0x190603c150f3e10103b01800cde,0x184c098101e7c40118870039df8,0x1928023140f36121039cc01cc1e,0x190e038140f3612103d0181cc1e,0xcc04e0104d05858142cb03cc00,0xcc04c1104d05cd01068a81de20,0xcc04e1104d07cd01068a03cf00,0xcc04c1104d07cd01068a81de00,0xd804c0d0b00f9a6d0a01964c00,0xcc04e1104d07c981068a01de00,0xcc04c1104d07cd81068a81ce00,0xcc24e0104d05cd00468a03cf00,0x4c24e0005d05cd81068a01ce00,0xc81cc0d0b10e5a020d01f64c00,0xcc04e0101d05cd01068b03cd20,0xcc24e1104d05c981068a01de00,0x1606408c331e05202f1f469c000,0x123824324f3001064343f800cde,0x1630401c3e18c53067e700001f8,0x1303a703f0003870383871c1df8,0x1618420c1f186498b373980001e,0x10f8303333098207fc000618cde,0x16c0401ce603c4306060c039df8,0x10f0401c9e0f3ccf801830001f8,0x10f8303333098407f00c0618cde,0xcc04e0105d05cd01464b01cc20,0xcc04e0105d05cd0142cb03cc00,0x18e0181c0ffe3870383871c0000,0x11f03063e003000e18070e39df8,0x184399805e333a309887c0001f8,0x107c0c1fce06398ec0c00001df8,0x127024623e30000e87870039df8,0xcc0ce010690d4c005608ccd821,0x180e3802600303c1431c1ee3cc0,0x180b3802600303c109161aaba01,0x180b380260030bc148151cb3a09,0x130220cd0ce60010c38f6160300,0x180b380260030bc148051cb3a41,0x180b380260030bc148151ab3a01,0x188618c220f182184343f800cde,0x1809b802600323c148071e9af00,0x188618c220f18218c0c07818cde,0x188618c220f182184383e060cde,0x188618c220f18218c0837878cc0,0x1809b802610303c14c13169bf00,0x180b3802604303c109161caba01,0x188618c220f18218838381e0cde,0x188618c220e382184343f800cde,0x188618c220e38218c0c07818cde,0xcc04c0d0610ccc004608ec5c30,0x188618c220e382184383e060cde,0xcc04c0d0610ccc204608ec5830,0x188618c220f2021883439980cde,0x1780409cc606c170c0a00f381f8,0xc81cc110c11858008c0676031e,0x188618c230318218c0c07818cde,0x1809b80261030349481316bae20,0x1630421cd818c5300787c0c61f8,0x1809b80261030309481316bbe00,0x1809b802610303490c1316bae00,0x10f0481c1e0f3ccf801830001f8,0x180b3806600303c148161ab3a41,0x1809b812600303c148131e9bf00,0xcc04c05059074d01068b235401,0x180b3806600303c148161aaba01,0xcc04e1104d07cd01068b03cd00,0x180b3806600303c148151cb3a09,0x180b3806600303c148051cb3a41,0x180b3806600303c148151cb3601,0x1816300ec00607802f1c5ee40c0,0x180b3806600303c148151ab3a01,0x18099812600323c14817169ae20,0xd804c0d0b00f9a6d0b01960c00,0x1809b812610303c14813169bf00,0x1881a183800460a7e01c266701e,0x1809b812610303c1481316bae20,0x1886230380019b99c330618331e,0x1881a0c3800660e7b04c060331e,0x18b0203380049ab99c03c01cc1e,0x188321838044c2cde0180cc45a9,0x1881a1838104c2c7e0180ec50f8,0x1881a1c380046267f00c061b31e,0x1881a1c3800460e7b04c860331e,0x180399822633010e98e700c61f8,0x10f8480f0c161f800c03186331e,0x121e280f33098207cc00679801e,0x180399826033010f806730c61f8,0x180399822633010f1887c0c61f8,0x1881a0738407021f8c50267fc00,0xc824e0104d05cd01468b81dc00,0xcc24e0104d058581468b03cc00,0x138000cd03e68040ccac0718300,0x1107c3004cd67f86300c6183300,0xcc24e1104d05c981068b01dc00,0x1a062c0230019866f0f01e7b300,0x107c241f4e06018fc7000001df8,0x1a01a602071304a00c6cb81cc1e,0x1a01a60214106438606cb81cc1e,0x107c301f0e060600c7c70001df8,0x1a30207260101c27806cb81cc1e,0x1073a46381c702f0f88700001f8,0x1a01a7020c106618303079e0cde,0x10e3a0e3f000387e3f3871c0000,0x1a01a1c2131c06800c33e60331e,0x198020cd0d260016c38c6160206,0x1a01a1c2501064998033e60331e,0x1438420f03180480b373980331e,0x1a81a3020c10641930c079e0cde,0x100bb802610303c1481316bae20,0x11039601963c3840205871381f8,0x1407c3010ce18180f3f31863300,0x127c201f0e060600c7c70001df8,0x100bb802610303c94813169ae20,0x10f8480c4f179be70c00186001e,0x100bb802610303c94c13169ae00,0x1811b802130c01394c13c68701e,0x181c1f0201fe007038070e39df8,0x1603c0e031de07803f3f71c0000,0x182c380208cc010f235471190f8,0x182338020e0c0b3138464dc05a9,0x1821b8020e0c2331384347a00f8,0xfc241f4e06018fc7000001df8,0x182c380209cc0306275471180f8,0x18239c012e293880b8588f001f8,0x18239c012e213880b8788e001f8,0x1803b8021e0c017158278e001f8,0x1821b8020f0c01392c53476001e,0x182c380209cc010f235471180f8,0x1821b8020f0c01383c53476001e,0x1821b8420b0c03192c4347640de,0x182338060e0c033138464dc05a9,0x182338060e0c033138464d881a9,0x1821b8120e0c033138434fa00f8,0x182c381208cc0307235471190f8,0x1811a0327030805f231c5efc000,0x182198420b0c83192c4347640de,0x1813b802160c017158278f001f8,0x1803a3024e30014f27c031c01f8,0x1811a0727030005f231c5efc000,0x182198420b0883192c4367e001e,0x1841a1c2433000e78370980331e,0x1013b8020e0c037158078f001f8,0x1821b8420f0c03192c4367e001e,0x1841a1c2533000e78330980331e,0x182c381209cc0307235471180f8,0x1b0021e019cc3b319860c0001f8,0x1b00263013c39b6170038603300,0x198020f10ce61e00cccc618001e,0x1b00219c07ccc3c1e0070ec6000,0x1b0021f01ccc1b194c30e00001e,0x1843a182463000cf8760c0c61f8,0x879833cc3199e66c0c00003300,0x1601c3c0c3198660c0c0061b31e,0xb8010f00ce61800cccc618001e,0x1811b84270006199c01c469f01e,0x1829b8020b0c01383c53476001e,0x1807a3024c30418f07c06141fc0,0x1803b062e00303c0781f3e39c00,0x100fc983060c3c0f8078f039c00,0x1811b842470601990cc0469f01e,0x1829b8020b0c83392c43476401e,0x1047c1c0c0d99ce68c4ce003300,0x1813b8024606017138c00f381f8,0x1881a2338003003f8c50267fc00,0x1843b8025804c1f160980039df8,0x100fce001e0fc73060070e39c00,0x1043b8023800c1f160980039df8,0x1881a2c390006267b00c866331e,0x1881a2338403021f8c50267fc00,0x1886230f80018399c330618331e,0x1980233103e19980f0b3001b300,0x1980230d0ce1e1805cac210001e,0x1980230d0ce1e180dcbc010001e,0x1980223d13238106b3f0001b300,0x18319c41073918808c4ca60701e,0x1821a0b3800c809e3f4f5f80000,0x1881a2738403021f8c50067fc00,0x1882a3838000c2cde0180cc45a9,0x1883a3838000c2c7e0180ec50f8,0x18a8223380009ad99c03c01cc1e,0x1889a3838000e2c7d00c066701e,0x988034d08e1e180ccac010001e,0x988034d08e0e180ccac010401e,0x1107c7000cd67f86300c6183300,0x126060408b096259c01056e40c6,0x126060408b086a59c01054ec485,0x126060408b096a5bc11054e4085,0x18279c012c383890a8708e01fc0,0x126060408b496259c01154ec085,0x126060408949624bc01054e408d,0x126060448b09625bc11054e4085,0x1260e0408b096a59c11054e4085,0x184c198201e7023087870039df8,0x18339c0126213880b8788e001f8,0x1260604088c91a47c0105039318,0x126060408b096259c01046e40de,0x1260604088c91a0fc0105039318,0x126060408989324bc01052b4271,0x126060408989324bc11050b4271,0x1260604089892a4dc01052b4271,0x1260604089882a4dc01012b4631,0x10139c012e383880b8588f001f8,0x1260604088c83a47c01018bd218,0x1260604089892a4d811050ac231,0x1260604088c93a4fc410509c238,0x12c060809302789f83505904f00,0x1260604089c91a47c01450bc238,0x126060408949324dc01152b4231,0x12c0608013d2649823535f04300,0x1260605088c91a47c01458bc218,0x1260605088c91a47c410509d238,0x126060448989324bc11050b4231,0x1260605088c91a4fc410509c238,0x1241e080930a62998320591c3c0,0x1262604088c93a47c410509c238,0x207ac330c001e00c0c0679b300,0x1262604088c93a47c410509c318,0x126060408b096259c00356e40c6,0x126060408b096259410256e40c6,0x126060408b096253c00256e40c6,0x126060408b096253c10254e40c6,0x126060408b09624bc10254e40cc,0x126060408b086a59c00254ec485,0x10339c012e293880b8588e001f8,0x126060408b086a59410216e4484,0x12c060809602d8b783547101026,0x18b0223220f002b8ec83201cc1e,0x1881a2c2233002e0b38c801b31e,0x1260604083496259c00354ec484,0x12c0608016d2c4b007577701020,0x18b0223220f082d8ec83201c0de,0x1881a2323830821e8fd0007fc00,0x126060448b096259c00354ec484,0x126060448b096259c00356ec084,0x126060448b096259410256e4086,0x1881a2c223220266f3cc000331e,0x126060448b09625bc10254e4085,0x126060448b096253c10254e4086,0x1881a382273002a6e38c006701e,0x126060448b09625b410256e4084,0x1260e0408b096a59c10254e4085,0x126060408b096257c01056e40c6,0x126060408b096257c11054e40c6,0x126060408b096255c2104ae40cc,0x126060408b086a17c01054ec484,0x12c060809602d8af83547101c20,0x126060408b086a17c11054e4484,0x126060408b086a55c21058ec485,0x126060448b096255c01156e4086,0x126060408b092a55c2104ae408d,0x126060448b096257c01056e4086,0x126060408b086a55831058ec484,0x126060408b086a17c21058ec484,0x126060408b086a17c31058e4484,0x126060408a496255c21158cc086,0x126060408a496255c21152e4086,0x126060408a496257c21058e40c6,0x1260604082496217c21058e4486,0x126060048b096255c21058e404d,0x126060448b096255c21152e4086,0x126060448b096255831058ec484,0x126060448b096257c21058cc086,0x126060448b096217c21058ec484,0x126060448b096257c21052e4086,0x181191609612bf08205b7701020,0x126060448b096257c31058e4086,0x126060448b096257831058ec084,0x1240e0408b096255831058ec484,0x1260e0408b092a55c21058e408d,0x1260e0408b086a55c21058e4485,0x1260e0408b096a55c11058e4085,0x1260e0408b096a55c31058e40c4,0x1240e0408b096a55831058ec084,0x1260e0408a496255c21058e40c6,0x1260e04089496255c21058e40cc,0x1260e0408b496255c21158e4085,0x1260e0408a496255c21158e4086,0x1260e0408b496255c20158e40c4,0x1260e0408b496a55c21058e4085,0x4c1916c96d2a70820587101c20,0x188183c223220266f3cc000331e,0x1886230e0cf00398cf336183300,0x1227cc021c207e00b0709e03fc0,0x1260604088c85a4fc41046de120,0x18a1a2c223300266c38c018331e,0x19301603000fc03e1f070e39c00,0x1889a382233002a6e38c206701e,0x1260605088c85a4fc41046de020,0x190c1383000fc20f87000039df8,0x190c1383200bc20f07803039df8,0x1883a382263022c6e39808c50f8,0x1107c4c300d663993003679b300,0x1809a2323830821e8fd0007fc00,0x1821a2c223220266f3cc000331e,0x10a1a2c233300266b38c018331e,0x1089a382273002c6d38c006701e,0x1089a382273002a6e38c006701e,0x198020fd0726004653a33960000,0x180bb8026203035150072e7de00,0x18039c0312183960a8708e01fc0,0x18059c1310185960b0709622de0,0x18119c43101899188c4cc68701e,0x126060408b085a59c01054ec484,0x126060408b095a59c01056e40c6,0x126060408b085a59c01016e4486,0x10139c0308183930b8588f001f8,0x1891a0323030805f231c5efc000,0x126060408988724b88104cf6049,0x1260604088c07a47881446ff000,0x126060408b087a59831058fcc00,0x1260604089495259c01146e408c,0x12c060809300f89f134c7980c00,0x1260604081c85a47881446ff000,0x12c0608013d0e498234f79800c0,0xcc00e4104d064c003608663f00,0x126060448b095259c01156e4086,0x1260600c8b08e259900358fcc00,0x1260605088c85a4788144ede020,0x1260605088c85a4788144efe000,0x1260605088c85a478c1046ff000,0x1811913087127e20204f7f80000,0x126060448988724b89104cf6001,0x1260601088c85a4f8c1046de100,0x1260605088c85a4f8c1046fe000,0x1262604088c07a47881446df000,0x1262604088c87a478c1046de100,0x1262604088c87a478c1046df000,0x1262604089c85a47881046de120,0x18039c031818393038c04ec01f8,0x1262604089c85a47881446de020,0x1262604081c85a47881446df000,0x4c1913c87d26620204c7980c00,0x18039c031218396028c01f81fc0,0x1262604081c87a47881046df000,0x1262604089c07a47881446de000,0x138020fd03e6006053a33960000,0x18059c1311185960b0c01782de0,0x18119c43141919188cc0266701e,0x18139c031018393038c04fc01f8,0x18079c0310183960a8c80f81fc0,0x18139c0310183970b8c00fc01f8,0xcc00e1107101cc01828a05cc06,0x981dc020f26006650a0396001e,0x1887a3020c30418f07c06141fc0,0x110fc183060c3c0f8078f039c00,0xc81cc0d0f10658030a039780c0,0x1260600c8b08e239c00358fcc00,0x1260605088c85a17c0144ede020,0x1260605088c85a17c0144efe000,0x1260605088c85a17841046be020,0x126060448988721bc0104af6001,0x12c060809602d8b783547101c20,0x1242604088c85a17c01446ff000,0x126060408988721dc8104ab6049,0x1107f0004f161b87300079e0cc0,0x1262604088c87a17c41046de100,0x1262604088c87a17c41046df000,0x126060408b087a1fc31058e4c00,0x1260608083c8e239d0201f60cc0,0x1260604081c85a17c81446bf000,0x100fc380c61bc5f007870039c00,0x1260600c8b08e239d003587cc00,0x1260605088c85a1fc81046bf000,0x181191308710ff20204f5f80000,0x1260605088c85a1fcc10469f000,0x1242604088c85a17c81446bf000,0x1262604088c07a17c814469f000,0x1262604088c87a17cc10469e100,0x1262604088c87a17cc10469f000,0x1262604089c85a17c810469e120,0x1262604089c85a17c814469e020,0x1262604081c85a17c814469f000,0x4c1913c87d0e720204c5980c00,0x1262604081c87a17c810469f000,0x1823b8026203835170078e41fc0,0x98180fd0c261818cccc6180000,0x1203ac0330018410f0a80e79fc0,0x1241a1c3031800e0b373980331e,0x1930120f20131a3098e308c50f8,0x190612c32011e086c3fc0000cde,0x12c060c09302789f134c7980c00,0x104fcc003e1bc5f007870039c00,0x12c060c09302783f834c7980c00,0x12c060909602d8af83547100c20,0x182192c02f05fe18b3738060000,0x12c060c0930278bf934c5900c00,0x190611c32011e20683bc8060cde,0x12c060909602d8af87587100c20,0x12c06040930278bf934c5904c00,0x12c060c09302783f934c5980c00,0x12c060c0930278bf134c7900c00,0x128860809302789f134c7980c00,0x12c0e0809602a8bd86587101809,0x12c2608090c0b8b798434726020,0x10d838038c0c00980f4c1f9b300,0x10c1b80380cc00b0345471180f8,0x12c860809302f89f934c5904c00,0x12c860809300f89f934c5980c00,0x10c1b80380cc00a8385471190f8,0x128860809302f89f134c7900c00,0x10c63802870c00a62353476401e,0x12c860809702789f834c5900cc0,0x12c2608091c2d8b798434705020,0x58192cc2fc5e618b0708078000,0x10d838038c0c0098434c878331e,0x190613c32013820683bc0060cde,0x10cc3803860c008c6146c2c19a9,0x10c63803830c00863013c0e0c1e,0x193012732002e20693ec001cc1e,0x10cc3803860c00862407c0a0cf8,0x10f03803e003002c0d161caba01,0x10f03803e00300380f1c1ee3cc0,0x10f03803e003002c0d161aaba01,0x10cc3803860c20866043c0a1cf8,0x10f03803e003002c0d151cb3601,0x10c63802870c0026604360e0c1e,0x10c63802870c00a66053c064c1e,0x10c63802870c00a66053e060c1e,0x10c61843830c80866043c0e4c1e,0x10f03803e003082c0e151ab3a01,0x1198300f0cd801188cc0667b300,0x10c63843870c00866053c064c1e,0x1198300f0cc461808fc36063300,0x10f03803610300260f13169bf00,0x10f03803610300260f1316bbe00,0x1901938320131a3114e00ec50f8,0x190612c32011e08703f01860cde,0x104e3803870c00866053c064c1e,0x11e0300fc0c160382c1c5efc000,0x126060408389324dc0184af6049,0x193012332012e227038cc01cc1e,0x190612c32013828703b01860cde,0x193012332012e027039cc01cc1e,0x193012332002e227138cc01cc1e,0x190612c32003e28743b09800cde,0x1901938321131a3118e006c50f8,0x10c23803e10300260b1316bbe00,0x190613832413620703e0181c0de,0x190c13832053c20d06e030315a9,0x10d23803610300260f1316bae00,0x1901923324107ac1608c067cf00,0x190612c33011e20703b0199801e,0x1930120f21131a311883c0c50e6,0x1901938301131a3118e00ec50f8,0x1930121f21131a3098e300c50f8,0x1901923304107ac1608c267cf00,0x1901938321131a3118c406c50f8,0x190613832413620703d0181c0de,0x190c13832053c20d06c130315a9,0x1901923324107ac16090067cf00,0x190613832413620710e0181c0de,0x1901923304107ac1508c267fc00,0x190612c31011e20740b09818cde,0x1901938301131a3114e00ec50f8,0x4c44e0003d03cd01060a03de00,0x190611c32011e20743b09800cde,0x190611c31011e20683bc8060cde,0x1918130f00d782180ff31863300,0x71878004f041a194083e060cde,0x730618181c8c2309887c039df8,0x4f06180e6103cce00070ec61f8,0x4f06181e01038ce18070ec61f8,0x126060408349320bc0184cf6401,0xf8033e031c0380ef8f80001df8,0x126060448389324dc0184af6009,0x730638181c8c23098870039df8,0x730638181c8c23180073039df8,0x76067018e00380f000771c1df8,0x71861c1c3041906c0f0181b31e,0x7c0648181c2c0b038074f381f8,0x4f0698061e0c30f98000039df8,0x193012732002e207138cc01cc1e,0x76074003e00387138c00e39df8,0x730720019c8c00e8787c0c61f8,0x5e07000ce003f80070771c1df8,0x126060448389324dc0194af6001,0x190603c32003e28743b01800cde,0x1918130f00d782190cc31863fc0,0x1901927324107ac1508c067fc00,0x190613c33011e20740b01818cde,0x1930121f21131a311483c0c50f8,0x4e1e40d3c10641fc0301863fc0,0x5f06181e00038ce18070ec61f8,0x190893832013c20d06e030315a9,0x1260605082c91a0fc01846ff000,0xa41e4c012141e6048c05838fc0,0xa41e4c012141e6048c45018ee6,0x126060408a896259411256e4046,0xa4364c01214366048c15031789,0xa41e4c012141e600cc05838fc0,0x126060408a886a59c01254ec405,0x1928123320136207039cc01cc1e,0xa4364c012142e6048c15031b89,0x126060408b095a57c01458dc006,0x192012c32011e20703f01860cde,0x190e13832013620703d0181cc1e,0x190a13832013c20703c43019cf8,0x192612c32011e20703c01980cde,0xa4664c010d4666043c046633c0,0x1928123320136027039cc01cc1e,0xa41e4c013141e4848c05818fc0,0xa41e4c003141e6848c05838ec0,0xa41e4c013103e6048c05818fc0,0xa4364c012542e6048c15031b81,0xa41e4c013143e6848c05018ec0,0x1260605082c91a4fc41846de020,0x1260605082c91a4f841846fe000,0xa41e4c013143e4848c05018fc0,0x126060408ac96259c01356e4006,0xa41e4c003143e6848c05038ec0,0xa41e4c013103e6848c05818ec0,0xa41e4c013143c6848c45018ec0,0x192812332012e227038cc01cc1e,0x1219a7013cd07c19c0331863300,0x110893832053c20d06e030315a9,0x112612c33011e20703b01980cde,0x1109923324107ac1608c067cf00,0x1262604083c91a47c00c46de100,0x1260604082c96213c01254e4406,0x112612c31011e20703b09980cde,0x126060448a896259c01254ec405,0x126060448a89625bc01254ec005,0x126060448a896253c01256e4006,0x110e13832413620703d0181cc1e,0x181191509612df0024577700020,0x112612c33011e20703c01980cde,0x126060448a89625b411256e4004,0x1240e0408a896259c01254ec405,0x1240e0408a896259c01354ec404,0x1240e0408a896a59c01254ec005,0x10782c02f0019e660c0c1e7b300,0x1260e0408ac96259c01354e4006,0x1031a60251101f06601828c50f8,0x1240e0408ac96259c01354ec004,0x101e27023c10679830300618cde,0xa4c65800194c6c00686c0c45a9,0xa70640c06170606189806dd026,0xa46658000d466c00383a0670de,0x10780c0cf0f981860c0c1863fc0,0xa4c65800194c6c0068682c45a9,0xa4c65800194c6c00586c0c45a9,0xa41e58006141ec014988819cf8,0xa4c658001948ec00686c0c45a9,0xa986b0003099d870cc0618331e,0xa70640c0616260e189806ddc20,0xa4c65800154c6c00586c0c45a9,0xa4664c01094666042c2606168d,0x1833b8026003c17158278e001f8,0xa4664c01094666042c2226168d,0xa4664c01094666042c2424b2c6,0xa4664c01094666042c2226b685,0xa4664c01094666041c2606168d,0xa4664c01094666041c22263685,0xcc04e2104d05c881060a85de20,0xa4664c01094664242c2604b2c6,0xa4664c010d466604383818331e,0xd804c0d0f00f98650a03960c00,0xa4664c01094664242c2426b2c4,0xa4664c010942e6242c2606328d,0xa8c69802108dcc7846036c5026,0xa70643004d686180393187fc00,0xa4664c010d666e00383600331e,0xa41e43014149e3860e0181cc1e,0xa4664c00054666001c2606b685,0x10c1b80308cc00a8385869180f8,0xa4664c010d4666043c22263684,0x10c1b80308cc00a8385471190f8,0xa68643000d686180393187fc00,0x10d838030ccc00980f4c1f9b300,0x10c1b80309cc00b0345471180f8,0xa4664c010d4664242c260632c6,0x10c638030f0c00863353676001e,0xa4664c010d46e6242c26063284,0xa4664c010546e6242c26063285,0xa4664c010d44e6242c26063286,0x10c1b81308cc00b0385471190f8,0x1198300e1cc460988f4fe003300,0x1043b80308cc00b0385471190f8,0x104e38030b0c00a62353476401e,0xa4664841094664242c2606b2c4,0x104e38030b0c00a63353476001e,0x199e1c0c0c4789e8c4ce003300,0x12c0608016d2c4b023577701020,0x106638034306002723c0469f01e,0x104e38030f0c00863353476001e,0xcc04c0d071064c01060a666c06,0xcc04c0d07106cc01060a46e844,0xd80481d0e00d986c0a431a0c20,0x103c3a035800c00f0798c039df8,0xcc04c0d07106cc21060a666804,0xa4664c010d47e6640c06063300,0x10f03062e6003c0e60070effc00,0xa49e47018151e5850c0181c01e,0x105c38034606004f07a00f381f8,0x105c38034606004f27c00f381f8,0x121c2c00fe063f8007070001df8,0xfc6e001e00fc3e60070e39c00,0x111c1503800bc00f80078e01df8,0xcc0cc0d071064c01060a466c06,0xc81c81d0e10c58020a437b8020,0x107c38037800c00f87180039df8,0x105c38034e06000f27c00f381f8,0x126060808508da29c02037c0c26,0x1260600c8b096259c0035ee40c0,0x1260604082896a15811058ec805,0x1230621084c89a2f6480909ae20,0x123062008708e239608086e4c1e,0x1230620084c89a0f6480989e118,0x126064008b01785ec3935980300,0x1260604082c96217c01058e4c06,0x1260604482896215c01158e480d,0x1260600c8509c229c00370d9c20,0x1260604482896215c01152e4806,0x14c0408c9610a706205871200e6,0x1230621084c89a276084909e138,0x1260600c8b096259c0035f803c0,0x1230621084c89a27608490bf018,0x1230621084c89a276480909e138,0x123062048588b22d218090ae031,0x1230621084c89a2f6480909e038,0x1221e2008b0962594380a160fc0,0x1232620084c8ba276480909e038,0x1232620084c8ba276480989e018,0xcc24e2104d05cc00460a07cf00,0xcc24e2104d05c881060a05de20,0xcc0ce25059074c01060a075601,0x120c6200918a324d388063c01a9,0x130621cc0fcc63074330e060000,0x12186200930a621f3380679b300,0xcc04e2101d05c901064a01ed20,0x120c6200918a2a4d318071c01a9,0xcc24e3104d05c881060a05de00,0x120c620081ca1a47388471a00f8,0xd80484d0b00f986c0b019e0c00,0xcc04c2101d05cd01060b03cd20,0x1206620084ca1a672c8079e001e,0x120c621090ca1a47388471a00f8,0x120c621090ca1a47148071c10f8,0x198020bd07268046c3b019600c0,0x120c621090ca1a4f388071a00f8,0xd804c4d0b00f926c0a019e0c00,0xd80484d0b00f9a6c0b01960c00,0xd824c6108c0d9b0c0a00f1d020,0x1206624090ca1a673c8059e001e,0x5884c0c0f0079a6c0a01960c00,0x120a620090ca1a47388471a00f8,0x1203e200960aa271238047190f8,0xd824c1d0e00d986c0a031a0c20,0x120e620090ca9a473c80796001e,0x1203e200950ac27123804f180f8,0x120e620084ca1a472c8079e001e,0x120e620084ca1a472c9059e001e,0x1288608013d26498334f7f80000,0x419923ca3d264e10073e003300,0x12c2608015d2c4b0275b7700020,0x12c8608007d26498334f5f80000,0xcc24c2104d05c881060b01dc20,0x4c24c2005d05cc81060b01ec20,0xd884c4d0b007926c0a019e0c00,0x1230620087089a396080c0e4c1e,0x10f03801e60cc00e07070effc00,0x1230620084c8e22f2480c0be018,0x1260600c8e09c271c00368d8c26,0x126064008b01985ec3c35980300,0x1260600c8b08e259c00358fcc00,0xc81cc410b10e5a020c01f60cc0,0x114c1182b820c60007870039df8,0xcc24c2104d058581460b03cc00,0x110c1602e020c0c060070e39df8,0xcc0cc25059074d01060b035401,0x11987000c306611ec083619b300,0xc81c84d0b10e5a020b01f78000,0x1618033333101e00f00f061bfc0,0x1230620087087a394380c0e3cc0,0x119830330f0418868f4fe000cc0,0x11867000c0c29946c030396001e,0x118c7000c1c61946c0a029c10f8,0x118c7010c0c61946c0a029c10f8,0x11863040c4c61946c0a0396401e,0x1119f00083cc62998033e01b300,0x1618073333101a07f000061bfc0,0x118e7000c4c69946c0a0196401e,0x126060488b096259c01254ec405,0x123062008548722d4881c0b3601,0x126060488b096259811254ec405,0x983dc020e26004ec0a031c01f8,0x126064000bd0e45903c05ee40c0,0x983dc020e26004ec0a031a00f8,0x11e0301fc1c1c07038387ff8000,0x3cc798007c0f80e0767cec6000,0x907d80e1c2c00998033e01b300,0x907d80e1c2c00994033e603300,0x989dc420b248046c0a019e001e,0x11867000cc078146c083187b3c0,0x1181f000cc078158c48c0658fc0,0x14c01863e603000e07070effc00,0x11f03062e6003c0e00070effc00,0x11837000cc478150c0880a71b89,0x117030623e00390e1f9f0039c00,0x14f018626630000e07070effc00,0x1181f010cc078150c4880659ee0,0x1260600c8b098259c0035f98300,0x1230621084c8c2276480c09e138,0x1181b010cd078150c0880e58ee0,0x1230621084c85a2f4880c0bae20,0x1083f000cc078158c4880658fc0,0x103c7000c618350a60e030315a9,0x10787000cc18641ec0c31863fc0,0x1031f000d818a5300383c0c50f8,0x1230621084c8c22f6480c09e038,0x1212620084c8c2272480c0be038,0x101e7000c30a1d0670b01860cde,0x10367000d8089d061c8ca01cc1e,0x10367000c3089d0650e0381cc1e,0x1212620084c8e2272480c0be018,0x103c7004c618350c60e030315a9,0x1083f000cc07a150c4880658ee0,0x10367040c3181d0660e0381c0de,0x103c7004c618350c60e022315a9,0x101e7100c3181d0630b09980cde,0x1007f040c0db05c00c8c267cf00,0x10367040d8181d060c8ca01cf1e,0x10367040d8181d061c8ca01cc1e,0x103c7010c6181d0644e02819cf8,0x118670000f078146f0a318780c0,0x101e3100d3181d0630b09980cde,0x103e7000c3181d8630f01800cde,0x102e7000d8181d260c9cc01cc1e,0x1023f000d818a5300383c0c50f8,0x102e7000d8189d260c8cc01cc1e,0x100ff000c4db05a00c8c067fc00,0x7998cd83e87981c0301863300,0x118670000bc71960e3b018e00c0,0x1306600c1b0f03c1500f381c0c0,0x126060608989324dc0185af4041,0x1181f0100cc7815074a80e58220,0x1260606088c91a47841856bd020,0x1181f0100cc7815034a80e78200,0x126060608989324d41185af4041,0x1181f0100cc78150b4ac0678200,0x1260606088c83a47c01856fd000,0x1260604c8b096279d0035878c00,0x307998c78ca9b01100c3867000,0x1260605088c91a4fc41846de020,0x1260604c8b096239d003587cc00,0x1998c3cc3df87e000001e7b300,0x87c13e101f9c000c7c70001df8,0x1181b0100dc78150f4ac0658200,0x1182f0000d878150f0a80c70609,0x307943dbc2f800100001e7bfc0,0x1248600c8b096259900358fcc00,0x1268600c8b09e259d0035878cc0,0x3879c3dfc3f800000001e7bfc0,0x1182f0000d878950f0a80c70209,0x11e0701030c19856332f6160300,0x11e0301031c19856332b6141220,0x123062008388aa2d6088c0aba09,0x1182f0000d878952f0a80c70201,0x1260606081c91a0fc01856dd020,0x1183f0000dc7a150f0a80658220,0x30781bc78ca9bc1500c3804000,0x1230622081c8ba1f5080c07de00,0x160641c023d81d863cfc0000cc0,0x160641c023da1d063cbc8060cc0,0x160641c023ca1d067cbc8000cc0,0x160601c013d81d067cbc8000cc0,0x160601c013da1d063cbc8000cc0,0x162640c023d81d063cbc8180cc0,0x1260644088c1783ecccc469c000,0x123062008348b22b6088c2b3a01,0x12186500a0c4789e7c3ce000cc0,0x1250640081c1f83eb8d80f38000,0x1270640081c4f83ef8f80039c00,0x12706400a1c0f83e78783039c00,0x160640c093ca1c87803cf800cc0,0x161847008cc07e060c0c1e7b300,0x16c04070e0c31c266060a06701e,0x1260607088c91a0fc41856dd000,0x123062048388b22b6088c0b3601,0x160641c083ca1c87803cf800cc0,0x161807004cc87c070c001e7b300,0x4cc107c1fc33bc1f8070e00000,0x138020c3cc0260988343f800cde,0x1461cc013301e0663c3c618001e,0x160e46009b031cc01363a60401e,0x169843008cc07c070cc01e7b300,0x1036460098cae7c01c03260401e,0x1212620082c8ba276088c0bae20,0x120c6200898a324d188063c01a9,0x101e470083c7e79830300618cc0,0x1232620083c89a27608cc09af00,0x10c641c083cbe4f980038600cc0,0x101e070043cfe59930000618cc0,0x1033c60087cf3f0e601830c6000,0x1c0606c060ca1b797c008000cde,0x1c0606c180e21b61700c9800cde,0x1c18030d832861e1f0031860cde,0x1c0181b1e028801e1f6cb81cc00,0x1c600c0c0f2060663c3c679801e,0x1c0606c180e20361700c9818cde,0x1f0001b060c898c6536cb80401e,0x1306618060c89b071360a06701e,0x1306600c780a83c1500c381cc1e,0x1301e060780a23c144030ec50f8,0x10bc38031e0c000e1f073e39c00,0x1d8000cc3c2600660f0f1e7b300,0x1c180631832263074330e000cde,0x1c06018d80e09bc1500f3e67000,0x1c060781e02880c65303266701e,0x1c06060de02880c65360a06701e,0x11e070000cc1e0783c3c679801e,0x1c180631832203074330e060cde,0x1078043d8ce99999cc00061b300,0x11e010cc33e618180f0f6183300,0x1c6004cd8c29801f030c1e7b300,0x13c0601c1e03c0f07867ce001f8,0x1c0605c180e21b61700c9800cde,0x1c18070d832861e1f0001860cde,0x1c0605c180e218787c0f9e00cc0,0x1c180701832861e1f0031860cde,0x1c0601cde02a00787c33e60001e,0x1c601c0c0f2060603c3c679801e,0x1c18170003c81867330c1e7b300,0x1c18070d83280187c30c1863fc0,0x1630423018c89d065cec200401e,0x1f00017060c89bc1500c381cc1e,0x1c18070d83286187c3301863fc0,0x1618430c0f18641ef0f31860000,0x11e07000c0c1e0783c3c679801e,0x10781c0cfc3981800c0c1860cde,0x101e17003f0e601f0f300618cc0,0x11e0700ccc01e0780c0c679801e,0x1c18070d80e819e1c030186331e,0x123062008708e339e00306e3cc0,0x1603c38006d8c53063e308c5020,0x162642c013d81d067cbc8000cc0,0x16604c0c3301e01e3c3c6180cc0,0x16c0487060c31c266060a06701e,0x1206624088ca1a671c8059e001e,0x160649c003ca1c87803cf800cc0,0x1461dc003301e0663c3c618001e,0x160e4e001b031cc01363a60401e,0xb03f8001e00fb018078f039c00,0x1260600c8b09625fc31058e40c0,0x1230e2008588ab2de00812b3a01,0x1232620084c83b27e008189af00,0x1780408cc606a170c4a007190f8,0x1232620084c8bb27e408109ae20,0x178040b0c0c2994650a0396401e,0x178040b0c4c61966c0a019e001e,0x1232620085c89b27e004109ae20,0x178040b0c4c29946c0a0396401e,0x46190bc8bd96780101358e4000,0x160c4380c618350c60e030315a9,0x178040ccc306611ec083619b300,0x8cc161d01e3c4019860c039df8,0x160c4380c618350c60e022315a9,0x178040f0c0c6186650a0396001e,0x178040f0c0c29946c0a0396001e,0x160c4380c618350c41e030315a9,0x16064380c3181d0650e0181cf1e,0x1262606089c91a57c814469c020,0x178040f0c0c2994650a0396001e,0x126060488b096255c2104ae404d,0x178040f0c0c29866c0a0396001e,0x17800070c4c61946c0a0396401e,0x126060488b096255c21158ec405,0x178000f0c4c61946c0a039e001e,0xb06398218009b011063a66701e,0x16304230d8181d06108ca01cf1e,0x178000f0c4c61966c0a019e001e,0x99811cd20f860008343980331e,0x160c4380c618350c41c130315a9,0x178000f0c4c29946c0a0396001e,0xb30187c07cfc30180070e39c00,0x160c4380c618350a60e030315a9,0x1601c380c0d8c52860c406c50f8,0x1700c0e0c186314cc0a131c01a9,0xb1825c260001b07430c980331e,0x170240e0c0c61946c0a431a00f8,0x150840b0c0c61966c0b019e001e,0x16064380c3089d0650e0181cf1e,0x178240e0c1c61946c0a031a00f8,0xe6030cc0cd806003c3c79e001e,0x10364e0018cae7c01c03260401e,0xb1821ce10cc0307430c980331e,0x1701c1c083cc62998033e01b300,0x81e21ce10cc0367730c980001e,0x1630420cd808a530078388c50f8,0x158840b0c4c61966c0a019e001e,0x160642c0c30a1d0670b08060cde,0x16064380c3089d0650e0381cc1e,0x10784c0c0f1f86660c0c1e78000,0x160642c0c30a1d0640b09980cde,0x86610be08f801802f1f469c000,0x836507220f800c08f9cc01c0c0,0x1601c230c4db05a00c8c067fc00,0x160642c0d3181d8030b01818cde,0x1023ce0006cf1f06601828c5020,0x661f0c003d806003c3c79e0cc0,0x1601c380c1d8c52860e006c50f8,0x100fce0018cc7f061c60a067000,0x819d02e31380068c78b6140220,0x83e26c260021b67730c980001e,0xb982c3203201980c0c01e7bfc0,0x1260e0488b086a55c21058e4405,0x81e503e30380060cc8f61180c0,0x10a648c013cde4f980038600cc0,0x103e4e0013cde69830038600cc0,0x1601c230c4da85c00c8c267fc00,0x83e25c260001b67730c980001e,0x109e4b0043cfe59930000618cc0,0x160642c0d31a050630b09818cde,0x1033ce0007cf3f0e601830c6000,0x99812ce20e066008343806331e,0x836407e60301b191c60a01cc00,0x126060608989321dc8104ab6049,0x1601c230c4da85a00c8c067fc00,0x126060608989321dc8114ab6009,0x160642c0d31a058030b01818cde,0x819d03e30382060c38b6160300,0x1601c380c1d8a52860e006c50f8,0x86610be04f801802f1f469c000,0xb0c581e180c3b018060c0c61f8,0x8d841cf80027b194c038603300,0xb30381c07c3c301801f3e39c00,0xb30187e01ccc30180070effc00,0x861d08ec021c108d8b401200f8,0x81bd02e30380068c38f6160200,0x87850cec0207980cc8f001b300,0x1601c270c0ca85c01c8c067fc00,0x863d09ec021c180d8b801001f8,0x81bd02e30382060c38b6940220,0x863d09ec021c180d8b401000f8,0x160603c0d3181d8030b01818cde,0x12706060a1c83a3f78803039c00,0x160603c093181d8630f01800cde,0x9cc161e01e304306060c039df8,0x101e380203cc0307433ce060cc0,0x1262606088c93a17cc10469e100,0x160a4380c6181d0644e03019cf8,0x16084380c3181d0650e0181cf1e,0x1262606081c91a17c814469f000,0x160c038026d81d0654f80819c20,0x130620c380cc0301403c9980cde,0x162042c0c3181d0670b08060cde,0x160602c023ca1d067cbc8000cc0,0x160a4380c6181d0644e02819cf8,0x1630023038c89d065cec200401e,0x162642c0c3181d0640b09980cde,0x9cc1e1e01f300300060c039df8,0x1226620098c89b478c40208701e,0x1226620098c89b479c40808701e,0x12706400a1c0fa3f78803039c00,0x122c620019c93b4fb84080001f8,0x121c630089c83a8f58a031001f8,0x122c228019c83b4fb84080001f8,0x1618030c0fd8641ef0f31860000,0x123c620091c93b0fb84080001f8,0x103c620091c93b4fb84080001f8,0x18581c02133801604c0f1f9b300,0x12186130a0cc1a87700ce003fc0,0x18419c0216380106543869180f8,0x18419c1215380106583871190f8,0xc1984f1832861e1f0031e78000,0x181c070280083e70c0000e39df8,0x160e038023d81d065cec201cc00,0x1403838026d8c52863e300c5020,0x18461c0210f801184330c080f1e,0x107c4c0231e1c78007070001df8,0x184c1c0211b801304661c2c19a9,0x18461c0210f80118136060e0c1e,0x18419c02153801065864c81e0f8,0x18461c0204f801384360c0e4c1e,0x18461c0214f801385360c064c1e,0x120e628084ca1a472c9019e001e,0x12486080930a629990209980cde,0x124460408989324d88104af6049,0x18419c12053801065860c03e0f8,0x124460408989324b88104cf6049,0x184a1c0210f801304764c0c0cf8,0x817d072303800465cac271c000,0x817d07230388046ccac271c000,0x142602c033d81d863cfc0000cc0,0x184a1c0210f821304360c0c1cf8,0x18419c02163801065834a900cf8,0x184e1c0210e881185360c064c1e,0x184c1c0211b8013045268d061a9,0x18419c02163801065438b100ce6,0x11c6700060c29cc01360a06701e,0x1318420e4331810643b3806331e,0x1318420e43318106c0b3187b300,0x81fd032303800665cac2718000,0x1318420e5031810643b3806331e,0x10f0401e860f070e60183039df8,0x18419c12153801065838b101cf8,0x1318420e503182194083e060cde,0x1330401e263302309887c039df8,0x1228620082c8ba175080c03ec20,0x1780401c3e07c1f0c7c70001df8,0x184a1c0210f80130472787060f8,0x180e1c0210f801185333a70301e,0x1099c2338009991e4f8c8183300,0x111e700013ca1f00433cf800cc0,0x180a1c0210f8213043238f060f8,0x10f0486201df04ce00070ec61f8,0x10f0580201df00ce18070ec61f8,0x11e050020e3e000e38380e39df8,0x703a61e1e0003c1e0183039df8,0x10784c03030f87803c031860cde,0xf0066001e003bc1e0183039df8,0x703c61e1800c3c1e0183039df8,0xe060c3c0cde078030301e7b300,0x1228620083c8ba1f5080d03de00,0xbc03e021800c00e0778f039df8,0x11e0501e0e26060038380e39df8,0x81fd07230380046ccbc0798000,0x126460408989724dc8104ab4241,0x1228622081c8ba0f5088c07de00,0x10f8480f030f83873c001860cde,0x1264604088c87a47c81046bd200,0xc3849c1601c041e000f1e7bfc0,0x1238620082ca5a177080c802de0,0x817d0b2303800265cac271c000,0x1264605088c95a4fcc10469c200,0x1264405088c97a4fcc10469c200,0x817d0b234380026dcac071c000,0x122c628081ca3a4f7880b0001f8,0x1138700083cc62998033e01b300,0x1238622081ca3a1f6880e001fc0,0x11166040c0c61966c0b019e001e,0x1119f000c306611ec083619b300,0x1506460300c284c18063a66701e,0x11c1c03304cc67001c60a07fc00,0x12784c020cde06060c0c1e7b300,0x11c1c07300cc67001c60a07fc00,0x1506444300c284c18063a66701e,0x1079cc030c1e01860f0f1863300,0x105e700023d81d863cf00060cc0,0x150e460304c304c18063a66701e,0x105e700023ca1d067cbc8000cc0,0x1047f00038ca85c01f8f2067000,0x1803ae009e033f0e0078f0001f8,0x1803ae0198033b0e1878f0001f8,0x1076700023c89d065cec201cc00,0x183c380061cdc30f47008001df8,0x189c230181f1c18100c00e39df8,0x107c0c1cfe1e3f8e00000001df8,0x18079202400782e18f00007bfc0,0x180396621e2c000f9f60c039c00,0x182194c243238107b340980331e,0x181397024625000fc72031c01f8,0x18119702c0260046931c18e701e,0xce04b0103107c470030611b3c0,0xc16507030e600465faf2104000,0xc0e483118531700106cb40404d,0xce04b0101d05c5100346940ee0,0x18039662862c000f8760c0ffc00,0x18139702c025000ec73831c01f8,0x1076704023d81d065cec201cc00,0xc0e483518931700106db404045,0xc0ec83118931700116db404005,0xce04b1100d07c5900306140fc0,0xdc0460d0300f8a66360a067000,0xc0dc82d19132700106bb804006,0xc16487110d21f20204fd884c00,0x1898130202e604610bc0163ade0,0x188c118221e3053107e00039df8,0xc09c82d19130700142bae44220,0xc1e483110d21f00301fd880c00,0xc09c82d191307100467a644300,0xc16487110d21f00205c5f040c0,0xc16487110d28700204ff800cc0,0xc09c83d181227101063ae45200,0xc09c83d181327101067a644300,0xc09c83d181327101067ae44200,0xc16407d30061e26ccac2104c00,0xc0bc82d181307101427a664200,0xc0bc82d181307081063a645220,0xc0bc83d181307101063ae45200,0xc0bc83d181307101067ae44200,0xc09c83d18132700102fae44200,0xc0bc82d18130700142fa664200,0x183c160201ecc4c01f070e39c00,0xc0bc82d18130708102ba645220,0xc0bc83d18130700102bae45200,0xc09c82d19134700146bae04220,0x1033c86260033f0e6078f0001f8,0x130c401ee023c00e601f3e39c00,0x187c1c0201f6007007c70001df8,0x1a1c2c0031c7c78007070001df8,0xfc07e07e0e3b8fc7000001df8,0x43c261fe000003e1f78f039c00,0xc30261de000c03e1f78f039c00,0x2079c313c3e000033331e7b300,0xc03f8007800c0ce671f3ec6000,0xa01dc003c3e001833331e7b300,0xc03d8607803c0ce671f3e00000,0x183c061f800f003e1f183039c00,0x113c401ee023c40e0067ce001f8,0xde03c0101c1c180070771c1df8,0x9839c1d3039c000c0c071c1df8,0x983d01e3021c600c0c071c1df8,0x983d01e3019c780000071c1df8,0x20f887c9e1c3f000078f039c00,0x4179331c8f80020cc9c469c000,0x41b93c1c1f80010f0a80e78200,0x51984cc43c863e1c0001e7b300,0x433899d81f003c0181f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x71c5f000fce380e073871c0000,0x863cce30001f87ec7c771c0000,0x18038ce33001f87ec7c771c0000,0x3fa78381c0c3f1f8070e00000,0x447bc012cc38098b3738003300,0x883c8e030163bf100000001df8,0xa0d89e0981c1f000478a819c20,0xa31886c861f0608001b2ec5020,0xa07898c941c66200063a667000,0xa36098c84d8e7000063a60401e,0x46393e1c1f9c000c0c00001df8,0xa6600fc0cde1e063c3c6180000,0x26393e1c1f9c000c0c00001df8,0x433a66187f003c1e0070ec6000,0xa0f898c981c67001063a667000,0xa07e1c040107ce100b09e03fc0,0x186010318c2662070fc0611b3c0,0x198010c1233980864c83e00331e,0x198010c1233980860fc06663300,0x1980103024d8e0e023c0581801e,0x1980107138386006d093187fc00,0x1980107134386006e093187fc00,0x186010198c242a110ec06149b41,0x18601019886632110ec16141b41,0x1860101d8c261a110bc02941ee0,0x1301a4c3b0007a610cc0679b300,0x11821181253b00069883c0c50f8,0x1860101d8c261a110fc06960ec0,0x1860101d8c223a110fc06940ec0,0x1860101d89261a110bc06160fc0,0x198011c133398006cc0f661b300,0x1860101d8d261a110bc06940ee0,0x1980108d2e381888b45887000f8,0x1860101d8d243a110bc06160ec0,0x186090198c2632130ec06141781,0x198010b124f8e080a343990401e,0x1830260306101f00601b28dd026,0x1b0003304f36626033c3618001e,0x1b0001cc43f19a18ccf00603300,0x1818130583251201c031185328d,0x4c7c7c183f383018000007bfc0,0x1b0001cc53f19a988cb08603300,0x1b00019c47f33a3098e00ec6000,0x198000f128f86020b343998001e,0x1b0001cc53e39a18ccb00603300,0x198090c1233118808cc2606b2c4,0x1b02018c46f31a3098e00ec5020,0x1b2000cc43f19a188cb08783300,0x1b08018c43f29a188ce02667000,0x132000cc53f39a188cb08603300,0x198110c1233888808c4ce01168d,0x19811085233980808c49e0132c6,0x19811085233980808c4dc2132c4,0x198190c1233980808c4ce01b2c6,0x198190c1233980808c4ce01b6c4,0x198010c1233920808bc0605af06,0x198010c122b910828cc1606328d,0x198010c122b910820dc06263285,0x198010c122f918808cc060632c6,0x198010c522b910808cc0626b285,0x198010c522b910808cc1606328d,0x198010c522b910808dc16063285,0x198010c522b918808cc0626b284,0x198010c522f910808cc16063286,0x19881181233a80068c0fc6670c0,0x198010f12cf0e080a353990001e,0x198190c1233980808c4ce01bfc0,0x198410d120f940808347e840ee0,0x1882108d2e381888b45887000f8,0x198410d121f160808347e040ec0,0x198490c121b940828646e041781,0x118810b124f8e080a343990401e,0x1309a43394041a188ce0207fc00,0x198190c1233918808c4ce01b3c0,0x198010b120f860a033c0791801e,0x11a010c1333b80068c0f661b300,0x198010b120f8602033c0799801e,0x198010b120f860a03350791801e,0x198010cd233980800fc0667b300,0x1980109d2638188034c447c00f8,0x198010f120f860803350791801e,0x1980103924783080a8c80d81789,0x419a5339c04021e8fb0801b300,0x1980102d25383880a8c80781ee0,0x1980102d2d383880a8c807a0ee0,0x119010710cf960808353b90001e,0x1980103d2c386080a3c319833c0,0x1980103d25381880a8cc0781ec0,0x119010712cf1e0808353990001e,0x321a5339c041a188cb08003fc0,0x118190c123f998808c4ce01b300,0x1b00007c58f07aa1900cc667000,0x1882102d2c3818802cc80fa0ec0,0x1882102d2c381888acc80780fc0,0x1830123184e2e2018c60a01cc1e,0x1b0001c043f19a198070981b300,0x180612c190e3e201b04c9800cde,0x180c131189e5a201c03807180f8,0x1860108d86251a0923c029c10f8,0x180e130188e56201c03c279801e,0x180e130188e56221c02c271c01e,0x186010f180e562013cc0279801e,0x198010e120f9c088834469180f8,0x198010b120f960a013c0791801e,0x1980102d2a38188034c80fa0ee0,0x198010b120f960a01350791801e,0x1980102d2a38188834c80f80ee0,0xc8648b100d09ca100a03f7c000,0xc07c5c0802a0461800f9e03fc0,0x1b00007c54f07ac1900cc667000,0x1182102d2b383880b0c807a0ec0,0xd1841cd03027b07433cf800000,0xdc0461d0600f8ce6760c0c6000,0x1b0000cc43f1989980701e1b300,0x89e5b0200c782783fc31860000,0x833f60086033cc0071f3ec6000,0x847f0c09004789e3c7ce000cc0,0x859fc00130599e08fcc001b300,0xc19cf01031e060630301e7b300,0x1119a302b0c987e00c03186331e,0x907c3c24001e27930c01e78cc0,0x1980108d2e31188894e006c10f8,0x198010b128f160a013e0381c01e,0x1b0001cc53e39a19c0301e03300,0xc47cac1102386004f8f8003fc0,0x118810b12cf1e08083e0189801e,0x109823027c101f803003186331e,0xcff86061cc38ce6760c0c6000,0xd03cf80060cc73000070effc00,0x867bf030c00781e3f3f6180000,0x1940118007d7c63007870039c00,0x18261c012c386080a370981b3c0,0x18219c010d381880a8748e40ee0,0x18219c012d303880a8748640ee0,0x18231c052c383080a8708a41b89,0x18381c0123398080834ce01b31e,0x182c1c0121b8c080a146b1099a9,0x18261c0124f0e080a0539904c1e,0x10d821338c0c03990f00079b300,0x10c6210f830c0127231041e001e,0x182c1c1120f8c080a043a901cf8,0x10c6214f870c03872310416401e,0x18260c4120f860a0a043b904c1e,0x1858180d433199008cb3807b300,0x18261c4124f8e080a0439904c1e,0x10ce210e870c03a72300416401e,0x1858180c43f19a808cb08663300,0x1059a4338c041a868fb08063300,0x18381c01233980868c4ce0032c6,0x18381c01233980828a4ce01168d,0x18381c01233980868c4ce00168c,0x18c0198007fcc00e0767cec6000,0x13182433b0019a180fc379e0000,0x1301a58383049aa0e08c006701e,0x1870180c46f31a2898e00ec5020,0x18231c012c287082a8708c41789,0x18261c012c287880a370981b3c0,0x18219c010d285880a8748e40ee0,0x18231c052c287080a8708c41789,0x18231c052c287080a8708a41b89,0x1846180c58d0faa0e08c2667000,0x1047a58287041aa6e38c2067000,0xc03ce61180fc03e67070e00000,0xa21e4c083320078838fe060cc0,0x10f0201fe000c0ce671f3ec6000,0x10f0007de60fc0ce67070e00000,0x1846180c58f07aa0e08c2667000,0x1099a2338c0a031f4c00e01b300,0x1858183013f1e206c3f01800cc0,0x1858183053e3e206c3b01800cc0,0x182e1c0108e8e0809363d80401e,0x1858183013e3e206c3f01800cc0,0x1198023f0f1c1c860c4ce000cc0,0x114c201eb8200630078700ffc00,0x1198023f0f1c1c860c40e060cc0,0x18219c010e3118809478c6210f8,0x11e000ffc1c7c1f038380e38000,0x10cc099ef800fc3e00070ec6000,0xc2648cd4009991f8c40e01b300,0x819e430a0310138439341e001e,0x10cc219e7830003e1f070ec6000,0x18381c0103f198808c4fe603300,0x10e608cf3c107a1fc030061b300,0x118383e3f001f87e38380e38000,0x11cc019ef800fc3e00070ec6000,0x1870181c47f33a3098e00ec6000,0x180e1c0108f160809363d88401e,0x4cc219ff800003e1f070ec6000,0x18c038021800c0f05778ae01c38,0x1cc099ef800fc3e00070ec6000,0x18c038021800e0f053782e21c18,0x18c038021840c0f0474aa8018e8,0x18c018121800e0f05378a621c18,0x194001e101f700301f9f0039c00,0x18c038121900c0f05378ae00c38,0x1078183053e3e206c3b01800cc0,0x1900066101fc003060070effc00,0x1076240f830702c6d39c000401e,0x1059a4338c041b1e4f708003300,0x1047a58383041aa6e38c2067000,0x18c038021800b8e658733823018,0x10f0601c1e30c0ce671f3e00000,0x1980300e3001a1e0f02c0e60e18,0x18c038061800d0f054592c11421,0x18c038061800d0f054592e11c20,0x18c0b8021800d0f055782c11829,0x18c0b8021800d0f254782c11823,0x18c018061800c8f0543aa811023,0x1059a4338c021b1e4f708003300,0xa58643090320218a3c319833c0,0x1386220fc00260e08343e003fc0,0xa58641890720a0ca8c80d81789,0xa58641890720a0ca8c80b81b89,0x105e210f8c04621ecff00000cc0,0xa4a640c90322206a8c80781ee0,0x18c0b8021800d0f2553aa811025,0xa41e46090320228a0e03039cf8,0x18c0b8021800d8f0553aa811424,0xa41e46091320228a0e03019cf8,0xa41e43094320238a0e0381cc1e,0x18c018121800b8e65873b023018,0xfc207fe60300ce67070e00000,0x1b0020b260029946533cb90001e,0x1079a433b0019a783fc31860000,0x1b0020b260029967433c990001e,0x1999c3130c7e060c0c0000001e,0xa41c47090328218a0e0381cc1e,0xa0a640c90322206a0e00ec60f8,0xa4a640c90322206a0e406c60f8,0xa49e47090320218a0e0189cc1e,0xa49c47090328218a0e0181cc1e,0x10fc201e660300fe7f070e00000,0xa4364c09032025085c15071b89,0x18c238021800b8e65c73b003018,0xa4664c0807202448ac0606b685,0xfc207f660300ce7f070e00000,0x1b0021c260007a984f33e603300,0xa46648c903202608cc060e30de,0xa4364c49032025085c05071b89,0x18c0180a1800d0f05449a811465,0x1b00231202c9806730076759220,0x1b00231202c9802f300b6759220,0x1b00231202c9806f30076758220,0xa06e4c090320a448ac06263285,0xa4664c0903200668fc36063300,0x18c0180a1840d0f05469a811065,0x18c0180a1840d0d25478a811065,0xa03e4c09032225083c05858fc0,0xa42e4c49032025086c05071b89,0x1b02230202c98067300f6778300,0x18c0180e1800d8f05478a819822,0x1b00238220c8c137148308ddc20,0x1b0022c21308191f038c801bfc0,0xa43e4d09032025087c05058ee0,0x18c0180e1800d8f05479a811026,0x18c0180e1800d8f05479a811822,0x1b0423020189806d300e2b70609,0x1b04230201c98067300b2f59220,0x1a01a7024c106279330079e001e,0x1b002272380819a713e0006701e,0x1b04231201c98067300b6759220,0x1b04231201c9806f300f6758200,0x1b02238220c8c137188308ddc20,0x1b01a30203098079300f79780c0,0x1b06230200c98067300f2f59200,0x1b2022c22308191f03cc0183fc0,0x18c021808720e700601c1ee3cc0,0x18c0218085a0b70060161aaba01,0x1181c3000d079956f0a80840226,0x1b0020c060ca1b194c30e00331e,0x18c0206091a2370018454d061a9,0x18c0200c9622c70003547100ce6,0x18c0206091a2370018454b061a9,0x18c0380019c338f07878f0001f8,0x18c0200c9611a706005471180f8,0x18c0218085a0770060161aaba01,0x18c0218085a06f0060151caba01,0xa41e4c09232426083c05838fc0,0xa4364c09232426085c15031789,0x10399c0123f198808c4fe003300,0xa4364c09232406285c15031b89,0x487c8cf201382998030981b300,0xa4364c092320a6086c15031789,0x18c021e087e03f3060070e39c00,0x18702460c1e43ec098800039df8,0xa41e4c09332422883c05019ec0,0xa07e4c090321a608cc06663300,0x18601c020f3801803c33799801e,0x18c0b80a1880c8f05478a8090a6,0x18c0b80a1880c8f25478a8010a6,0xa4264c09232426083c45018ee6,0xa42e4c092324a6086c15031b81,0xa43c4d09232626083c05018ec0,0xa11e4b09032023893c0591c01e,0x18181c02133800e08c4be0032c6,0x18601c0209e841802b3457a02e0,0x18601c020b7081822a1d54e4085,0x18c0380013cc18b8635cc0070c0,0x18181c02133008e08a4de013685,0x18181c02133008e08a4dc2132c4,0x18181c0212f800e08c4be022f06,0x18181c02127800e28b4ce013286,0x18181c06133808e08a4ce013685,0x18181c06127800e08a4ce0132c6,0x18181c06137800e08a4ce013685,0x18601c1209e841802b3057a02e0,0x18061c023438013853e0066701e,0x18181c02133010e08d4ae00b685,0x18301c02233081c00f9c067f0c0,0x18601c42073019802c0f58fcc00,0x10c1c1c3030c18e63f707860000,0x18181c06133010e08c4ae00b685,0x18281c020b3099802c1f7878c00,0x18c0184213301898604fc6870c0,0x1061c4c3800e187f330c79e0000,0x18181c06137010e08c4ae203285,0x18281c02233081c00f9c067fc00,0x18181c1211f040e0834bd001ee0,0xc2648cd20119a1f80701e1b300,0x18c0184013cc989e634cc087000,0xe0182fcc305e198b3c30180000,0x18620c2208f82190233047833c0,0x18221c020af801902b344f802e0,0x18c0180e0f221878703fe660000,0x18c0180e1631030054586900cf8,0x18601c1205f101801b23373e020,0x18301c4207f800c68c0fa667000,0x198030302cd81966b070807b300,0x18221c020af821902b304f803c0,0x18621c020ae821902f3047803c0,0x18601c2203b0818025164cee001,0x18601c42073101800f2c1fe0cc0,0x18601c0a097081822c1c54e408d,0x18381c0203f80066cc0f661b300,0x18601c220bb0818025165cac209,0x18601c2603b0818026164af6041,0x18c0184e173103004c5c5904c1e,0x18181c0e13f800e08c4ce603300,0x180e1c8218f800989343d88401e,0x18301c42273801c00f8c067f0c0,0x18601c0e097081802c1c54e40cc,0x18181c2212f020e08347d001ee0,0xb1838d9827020e9b9808c5020,0xb603b1982702388f83201c0c0,0x9982cd8c252216c7c41140300,0x701c13f840c0098605cc6070c0,0x166057330107a5910032704c00,0x9e03f19c2782188fc30000cc0,0xb60371982702388f83001c0c0,0x13605731810fb198003a01cc00,0xbe03f18c278218cf830000cc0,0x18c0018e86031f066078a8010f8,0x1830060e860c1fc0071828ddc20,0x18c001b280c2e7186063a60401e,0x18600cc203d987860c0c79e0cc0,0x18180732c0c667e00c00061bfc0,0x1822060e860c1fc0071828ddc20,0x182606c280cd8479400c9980cde,0x18a000f280c3e7604c0f9e00cc0,0x9b82ad8d258216c3c00940220,0x9782f188e51a38ccc001800c0,0x8f82bd8b24e206d3e00064000,0x1e18fc2cc0679f80c0c0000cc0,0x17807f23309807f0c030618000,0x11e07f24c06629fc0000600cc0,0x87834c932460c6a3e00004300,0xf803fcb0e660663c0f0000000,0x1130066087fc00f000070e39c00,0x1f87f0ac2981994c030618000,0x1606420ccc1c1d800c4c601bfc0,0x9e03f19c259a188cc0001801e,0x1186420f0c04789eb3738003300,0x1186420f0c047998b3f0001b300,0x1a0c078201cfc0ce7f070e00000,0x33c407f980cc00e0767ce00000,0x10cc401e9800fc3f8067cec6000,0x118c421f1818c53060e00039df8,0x103c481f6003c4c0181f3e39c00,0x8d835d90e51a2898c00106020,0x1660409cc6183c4ec0a031c01f8,0x1660404cc3191c26c09018e701e,0x160c421cd8183d0e188030ffc00,0x18cc198201e3c00e1f67ce00000,0x118643030c047998b3f0001b300,0xae03bda3247ac053832004000,0x1198403f3001f87ecfcf6180000,0x114c401e3800f93e67e700c6000,0x1126420e1c04789eb3738003300,0x1f86f1ac2b801f0c038660000,0x1cc0198007f0c00e0767cec6000,0x1b80036209e60070c7a701001f8,0x1b8001f220e060e08f4fe000cc0,0x63c407e3800390e7fe73000000,0x798fc1733e00660f030003300,0x18602c0c0fc787863c3c1860000,0x9783cd91e61a60a8c00840300,0x12e07b127ec64c18013001cc00,0x98370603006314cd8b803005a9,0x98370603046314cd8b801005a9,0x989f07030061946ccac210401e,0x98670c0301e05063033187b300,0x9583cd92e43a60b0c01021220,0x9583cd92e63a60b0c41001220,0x981f060311e0540143807190f8,0x2f87b1a72c60c760130604000,0x97833c97256226a3c02104000,0x98c71800198c53060e00c315a9,0x8d8580e11019959700f8640300,0x8d8580c0101b951700b8620220,0x8c1d8300400f947432c9884000,0x98670c000ca651870b00618cde,0x981f03018089d061c8ca07fc00,0x83c460e8000dc364478a819c20,0x80dc78280031cc6141b2ec5020,0x981f03014181d061c8ca07fc00,0x98670c01018651870b08018cde,0x831c632800a87c01303266701e,0x98670c010d8659830f00600cde,0x981f03014181d260c9cc07fc00,0x981f03014089d061c8ca07fc00,0x80dc78281031cc6181b2ec5020,0x8c1d832040f03c1500c381cc1e,0x81e4f0200c6619e3c3c6180cc0,0x831c63284007c3e6063a667000,0x8365e02040318d85c63a60401e,0x8c1d8321001f947532cb900000,0x79bc0c33c781e0cccc0003300,0x8c1c1f280027c1f403cf800cc0,0x829c632800c1f066060a06701e,0x829c632800c1e266060a06701e,0x829c63280089f066060a06701e,0x8a8407e80031cc7800f3e67000,0x829c472800c1f066060a06701e,0x8a1c1f2800c67184330e000cde,0x1f8f0c33e660663c3c6180000,0x887c7c280099e660c001e7b300,0x8c658c200c3e1990f706618000,0x8c1d83214017967433c9900000,0x9b0703020ca85c01c8c201cc1e,0x998730003d98466c0c31863300,0x98670c030ca651870b00000cde,0x98c700c2808a470072337d9020,0x9a8707020db05c00c8c201cc1e,0x98670c020d8641e303379f8000,0x98360442818344a18383df0009,0x9e070300cce85401c2c071801e,0x8c670c090ca64998030e000cde,0x8c659c200c3e3190f706618000,0x8c1d8e21101db064734b100020,0x831f030a40299c06cdc060401e,0xa60300e030186003c3c679801e,0x81e630d4001e199cc33618001e,0x1fe30c0f08619fcc336180000,0x8c1d8e21101d90f4334b100020,0x8f0580e040379d1540b2e04200,0x81e5b0240c660790f3061180c0,0x8f0583200c3e3c1530c3e00c00,0x81bdb024206386f0f306140200,0x81e530c400e62793300618001e,0x8f0583204c36261430c3e80c00,0x8f0583204c361e1431c1e00c00,0x8f0581a044371d3500d2c04201,0x89e530e800e62793300618001e,0x8f0583204c361c7500f3804000,0x9e0503e0c0665400f3c21180c0,0x8f05832048361c5500a380c04d,0x1c841c060c562986320800031e,0x851d8300401f987239019e0000,0x307e0cc630a636170038603300,0x79bc0ccf0781e0c0c0186001e,0x1e1b03c371e05401c2c01040c0,0xc19cf0c0318661e303079e0000,0x861fc0c0c0781e0cccc000331e,0x1e1b03c371e85400c2c01040c0,0x1818033120e78018fcbf0018000,0x18600c3180fe001830036183fc0,0x18380c0da03980864cc0180331e,0x9e0503e0c0663a01f2c0700c00,0x1b0001e019f33b018078f0001f8,0x9e0503c0406e7a00f2c0704c00,0x1980214118207d001f8fa07fc00,0x79833f33181e06f0f00003300,0x9c1d0f210059f063c701878000,0x186028004c087f8030001e7bfc0,0x8e1582a040363c1500c380c84d,0x8e1582a040363c1500d380c845,0x8e1582a04036bc1500d3804845,0x8e1582a04036bc1510c3a04805,0x1059f000c31c1d803070181b31e,0x130381e39800fb018078f039c00,0x1183e0803600f87ed8b80f38000,0x889d87208027b87600c7880c00,0x1261cc010f386000333379e001e,0x8b4582e04035bc150073624120,0x33c398219c0c00e077ffe00000,0x33c39801fccc00e0767ce00000,0xde05c0001e03980383871c1df8,0x1918050d602b84064c0c980331e,0xb0c3862084c1305056088cd0a5,0xb0c2866180c1307046088cd0a6,0xb0c2866184c1307046088c50a6,0x1c100e010612a6800334b100cf8,0x1c100e0107126680132cb904c1e,0x1c100e0103526680132c9704f04,0x1c100e0503126680122c950ca46,0x1c108e0103126682122c9504b0d,0x1c108e0103126682122c9704b06,0x1c100e0103125e80102b9904306,0x1c100e0101d2468010288f041f8,0x81e20f23028011fcc3061180c0,0x1c100e010652c6840538af01c30,0x836217260201b198f60a01cc00,0x1c100e1103d21e80182397261c0,0x1c108e010612c6860438ad01872,0x833a19e6020c30f9f60c0c6000,0x1c100e010692ce800639ab01821,0x83601bc60c8ff186360a004000,0x1c100e0506d2c6800638ad09822,0xb0634320c060181c030611b2c6,0x1c100e0504d2c6882038ad01c38,0xb0634320c060181c0302312686,0x1c100e0d0592ce822038a911032,0x1c200c1d0b059d0670a88858300,0x18219c112d34381070a88060ec0,0x1c100e1105d25e80102ba724220,0x1c108e090592c6822038ab11038,0xb21b60e23038061b04c800331e,0x1c4011300ceb8106f08f001b300,0x1c40093d1c099e06b0cc0603300,0x1c40087d140b1e06e09c0667000,0x1c200c2d0a15870004709621ee0,0x1c60083d0c099e86b08c0663300,0x1c42086d180b1e0ee09806c5020,0x188190f0b3307b81300c6798000,0x1c100e4107d26680032c9f80c00,0x1c308c190614c74240588c019a9,0x1c210c350855870440709a032c4,0x1841987158381900e09c007f0c0,0x1c140e4105d23e9020279f80200,0x1c20148007e538b06787b006000,0x1c2004e101c5f970678780c0000,0x436260d83f003c1500c381cc00,0x78630cdf0c60000303079e001e,0xcc0383180c303c1500c381cc1e,0xcc038c183001b074030e01b31e,0xcc0383104c303c1500c381cc1e,0xc0637014c00181f0f0079e0cc0,0xa2c66008192d70021577101828,0xe1c03fcc1c6398ef8f80000000,0x1c108831509c04185315b90680c,0xc305180c13420301898c05d0e6,0x582dc083166106030286141e70,0x16060cc03f078166cc8f0018000,0x10e188f2c3c787e000001860cc0,0x3838f1dce1fc18000000001df8,0xa30660082930f02142ca464a0d]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def L15 : List ℕ := L15_0

/-- Every extension of the listed parent tables either contains the template or is listed again. -/
def H1 : Prop :=
  OK 0 L1 L0_0 ∧
  OK 1 L2 L1_0 ∧
  OK 2 L3 L2_0 ∧
  OK 3 L4 L3_0 ∧
  OK 4 L5 L4_0 ∧
  OK 5 L6 L5_0 ∧
  OK 6 L7 L6_0 ∧
  OK 7 L8 L7_0 ∧
  OK 8 L9 L8_0 ∧
  OK 9 L10 L9_0 ∧
  OK 10 L11 L10_0 ∧
  OK 11 L12 L11_0 ∧
  OK 12 L13 L12_0 ∧
  OK 13 L14 L13_0 ∧
  OK 14 L15 L14_0

/-- Every extension of the listed parent tables either contains the template or is listed again. -/
def H2 : Prop :=
  OK 14 L15 L14_1

private def A (k : ℕ) : List ℕ := [L0,L1,L2,L3,L4,L5,L6,L7,L8,L9,L10,L11,L12,L13,L14,L15].getD k []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem steps (o0_0 : OK 0 L1 L0_0) (o1_0 : OK 1 L2 L1_0) (o2_0 : OK 2 L3 L2_0) (o3_0 : OK 3 L4 L3_0) (o4_0 : OK 4 L5 L4_0) (o5_0 : OK 5 L6 L5_0) (o6_0 : OK 6 L7 L6_0) (o7_0 : OK 7 L8 L7_0) (o8_0 : OK 8 L9 L8_0) (o9_0 : OK 9 L10 L9_0) (o10_0 : OK 10 L11 L10_0) (o11_0 : OK 11 L12 L11_0) (o12_0 : OK 12 L13 L12_0) (o13_0 : OK 13 L14 L13_0) (o14_0 : OK 14 L15 L14_0) (o14_1 : OK 14 L15 L14_1) :
    ∀ k < 15, ∀ p ∈ A k, validE 10 618970019714747783169716278 k p (A (k + 1)) := by
  intro k hk
  interval_cases k
  · exact o0_0
  · exact o1_0
  · exact o2_0
  · exact o3_0
  · exact o4_0
  · exact o5_0
  · exact o6_0
  · exact o7_0
  · exact o8_0
  · exact o9_0
  · exact o10_0
  · exact o11_0
  · exact o12_0
  · exact o13_0
  · exact (ok_append o14_0 o14_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨o0_0, o1_0, o2_0, o3_0, o4_0, o5_0, o6_0, o7_0, o8_0, o9_0, o10_0, o11_0, o12_0, o13_0, o14_0⟩ o14_1 H hmax avoid
  exact mindeg_classify 10 15 618970019714747783169716278 A (by change 0 ∈ L0; simp [L0, L0_0]) (steps o0_0 o1_0 o2_0 o3_0 o4_0 o5_0 o6_0 o7_0 o8_0 o9_0 o10_0 o11_0 o12_0 o13_0 o14_0 o14_1) H hmax avoid

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
