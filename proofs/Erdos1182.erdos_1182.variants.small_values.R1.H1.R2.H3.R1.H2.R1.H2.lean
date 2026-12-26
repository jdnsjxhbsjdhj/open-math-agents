import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

-- Credit: @bigdegenenergy

/-! Step from 16 to 17 vertices for the 9-vertex template: no graph is left. For each of the 21
parent graphs one natural number with 2^16 bits holds all neighbourhoods of the new vertex. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1_H2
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

private lemma testBit_foldr_ite_or {l : List ℕ} {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ} {v : ℕ} :
    (l.foldr (fun x acc => if P x then acc ||| f x else acc) 0).testBit v = true ↔
      ∃ x ∈ l, P x ∧ (f x).testBit v = true := by
  have h := testBit_foldr_cond_or (l := l) (P := fun x => decide (P x)) (f := f) (v := v)
  simpa only [decide_eq_true_eq] using h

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

private lemma testBit_buildE_symm {k p s i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j =
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD j 0).testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi hj, testBit_buildE hj hi]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0 <;> simp [hj0]
  · by_cases hj0 : j = 0
    · subst hj0; simp [hi0]
    · simp [hi0, hj0, edgeBit_symm, and_comm]

private lemma must_spec {k p r s : ℕ}
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) :
    let must := (List.range k).foldr (fun u acc =>
      if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0
    (∀ u ≥ k, must.testBit u = false) ∧
    (∀ u < k, must.testBit u = true → s.testBit u = true) := by
  intro must
  have hmust_bit (u : ℕ) : must.testBit u = true ↔ u < k ∧ popcount k ((adjsOf k p).getD u 0) < r := by
    unfold must
    rw [testBit_foldr_ite_or]
    constructor
    · rintro ⟨x, hx, hlt, hb⟩
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at hb
      subst hb
      exact ⟨List.mem_range.mp hx, hlt⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨u, List.mem_range.mpr hu, hlt, by rw [testBit_one_shiftLeft, decide_eq_true_eq]⟩
  refine ⟨fun u hu => Bool.eq_false_iff.mpr fun h => by have := (hmust_bit u).mp h; omega, ?_⟩
  intro u hu hm
  have hlt := ((hmust_bit u).mp hm).2
  by_contra hns
  have hsf : s.testBit u = false := Bool.eq_false_iff.mpr hns
  have hdeg_u := hdeg u hu
  have heq : popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0) =
      popcount k ((adjsOf k p).getD u 0) := by
    rw [popcount_eq_card, popcount_eq_card]
    refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have htb := (testBit_buildE (by omega : u + 1 < k + 1) hj.1).mp hj.2
      cases j with
      | zero => simp [hsf] at htb
      | succ j' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
          false_and, not_false_eq_true, and_true] at htb
        refine ⟨by omega, ?_⟩
        rw [getD_adjsOf hu, testBit_nbrMask]
        exact ⟨by omega, htb⟩
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      have h1 := (testBit_buildE (by omega : u + 1 < k + 1) hj1.1).mp hj1.2
      have h2 := (testBit_buildE (by omega : u + 1 < k + 1) hj2.1).mp hj2.2
      cases j1 with
      | zero => simp [hsf] at h1
      | succ a =>
        cases j2 with
        | zero => simp [hsf] at h2
        | succ b => simp at heq; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [testBit_buildE (by omega : u + 1 < k + 1) (by omega : j + 1 < k + 1)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsf, Bool.false_eq_true,
        false_and, not_false_eq_true, and_true]
      rw [getD_adjsOf hu, testBit_nbrMask] at hj
      exact hj.2.2
  omega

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

/-! ### Bitset checker: a set of neighbourhoods is one natural number with 2^k bits. -/

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun m _ => f (Nat.succ m)) n

private lemma fc_eq (n : ℕ) (f : ℕ → ℕ) : fc n f = f n := by cases n <;> rfl

private lemma lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private lemma allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private lemma lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a l ih =>
    have e : lorL f (a :: l) = f a ||| lorL f l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private lemma full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fY (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (full k)
      (Nat.lor (ih u) (Nat.shiftLeft (ih u) (Nat.pow 2 k)))) k

private noncomputable def fC (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
      (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t) k

private lemma shl_bit {x k s : ℕ} (h : (x <<< (2 ^ k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private lemma lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private lemma fX_spec (k : ℕ) : ∀ u s, (fX k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero =>
    intro u s h
    have e : fX 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fX (k + 1) u = cond (Nat.beq u k) (full k <<< (2 ^ k)) (fX k u ||| fX k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      obtain ⟨d, rfl, hd⟩ := shl_bit h
      rw [full_bit, decide_eq_true_eq] at hd
      refine ⟨by omega, ?_⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
      rfl
    | false =>
      rw [hb] at h
      change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_gt (lt_of_bit a b)]
        exact b

private lemma fY_spec (k : ℕ) : ∀ u s, (fY k u).testBit s = true → s < 2 ^ k ∧ s.testBit u = false := by
  induction k with
  | zero =>
    intro u s h
    have e : fY 0 u = 0 := rfl
    simp [e] at h
  | succ k ih =>
    intro u s h
    have e : fY (k + 1) u = cond (Nat.beq u k) (full k) (fY k u ||| fY k u <<< (2 ^ k)) := rfl
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [e] at h
    cases hb : Nat.beq u k with
    | true =>
      have hu := Nat.eq_of_beq_eq_true hb
      subst hu
      rw [hb] at h
      change (full u).testBit s = true at h
      rw [full_bit, decide_eq_true_eq] at h
      exact ⟨by omega, Nat.testBit_lt_two_pow h⟩
    | false =>
      have hu := Nat.ne_of_beq_eq_false hb
      rw [hb] at h
      change (fY k u ||| fY k u <<< (2 ^ k)).testBit s = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih u s h
        exact ⟨by omega, b⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih u d hd
        have lt : 2 ^ k + d < 2 ^ (k + 1) := by omega
        refine ⟨lt, ?_⟩
        by_cases hh : u < k
        · rw [Nat.testBit_two_pow_add_gt hh]
          exact b
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma popcount_congr {k a b : ℕ} (h : ∀ i < k, a.testBit i = b.testBit i) :
    popcount k a = popcount k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popcount]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private lemma fC_spec (k : ℕ) : ∀ t s, (fC k t).testBit s = true → s < 2 ^ k ∧ t ≤ popcount k s := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    cases t with
    | zero =>
      have e : fC (k + 1) 0 = full (k + 1) := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC (k + 1) (t + 1) = fC k (t + 1) ||| fC k t <<< (2 ^ k) := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, b⟩ := ih _ _ h
        refine ⟨by omega, ?_⟩
        simp only [popcount]
        omega
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, b⟩ := ih _ _ hd
        refine ⟨by omega, ?_⟩
        have e1 : popcount k (2 ^ k + d) = popcount k d :=
          popcount_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
        have e2 : (2 ^ k + d).testBit k = true := by
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow a]
          rfl
        simp only [popcount, e1, e2, if_true]
        omega

/-- All sets that contain `a` and avoid `b`, using the first `N` positions. -/
private noncomputable def cubN (k a b N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (full k) (fun u ih =>
    cond (tb a u) (Nat.land (fX k u) (cond (tb b u) (Nat.land (fY k u) ih) ih))
      (cond (tb b u) (Nat.land (fY k u) ih) ih)) N

private lemma cubN_spec {k a b N s : ℕ} (h : (cubN k a b N).testBit s = true) :
    ∀ u < N, (a.testBit u = true → s.testBit u = true) ∧ (b.testBit u = true → s.testBit u = false) := by
  induction N with
  | zero => intro u hu; omega
  | succ n ih =>
    let I := cond (tb b n) (fY k n &&& cubN k a b n) (cubN k a b n)
    have e : cubN k a b (n + 1) = cond (tb a n) (fX k n &&& I) I := rfl
    rw [e] at h
    have h1 : I.testBit s = true ∧ (a.testBit n = true → s.testBit n = true) := by
      rw [← tb_eq a n]
      cases ha : tb a n with
      | true =>
        rw [ha] at h
        change (fX k n &&& I).testBit s = true at h
        rw [Nat.testBit_and, Bool.and_eq_true] at h
        exact ⟨h.2, fun _ => (fX_spec k n s h.1).2⟩
      | false =>
        rw [ha] at h
        exact ⟨h, fun hh => Bool.noConfusion hh⟩
    have h2 : (cubN k a b n).testBit s = true ∧ (b.testBit n = true → s.testBit n = false) := by
      have h3 := h1.1
      rw [← tb_eq b n]
      cases hb : tb b n with
      | true =>
        simp only [I, hb, cond_true] at h3
        rw [Nat.testBit_and, Bool.and_eq_true] at h3
        exact ⟨h3.2, fun _ => (fY_spec k n s h3.1).2⟩
      | false =>
        simp only [I, hb, cond_false] at h3
        exact ⟨h3, fun hh => Bool.noConfusion hh⟩
    intro u hu
    by_cases hh : u = n
    · subst hh
      exact ⟨h1.2, h2.2⟩
    · exact ih h2.1 u (by omega)

private def ebr (p i j : ℕ) : Bool :=
  cond (Nat.beq i j) false (cond (Nat.ble i j)
    (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i))
    (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)))

private lemma ebr_eq (p i j : ℕ) : ebr p i j = edgeBit p i j := by
  unfold ebr
  cases hb : Nat.beq i j with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    simp [edgeBit, this]
  | false =>
    have ne := Nat.ne_of_beq_eq_false hb
    have ne' : (i != j) = true := by simpa using ne
    cases hl : Nat.ble i j with
    | true =>
      have le := Nat.le_of_ble_eq_true hl
      change tb p (j * (j - 1) / 2 + i) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_right le, Nat.min_eq_left le, Bool.true_and]
    | false =>
      have le : j ≤ i := by
        by_contra hh
        have := Nat.ble_eq_true_of_le (show i ≤ j by omega)
        rw [hl] at this
        exact Bool.noConfusion this
      change tb p (i * (i - 1) / 2 + j) = _
      rw [tb_eq, edgeBit, ne', Nat.max_eq_left le, Nat.min_eq_right le, Bool.true_and]

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun n => cond (ebr p (Nat.div n 16) (Nat.mod n 16)) (Nat.shiftLeft 1 n) 0) (Nat.mul 16 k)

private lemma mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < 16) :
    (mat k p).testBit (16 * i + j) = edgeBit p i j := by
  have d1 : (16 * i + j) / 16 = i := by omega
  have d2 : (16 * i + j) % 16 = j := by omega
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨n, _, h⟩
    change (cond (ebr p (n / 16) (n % 16)) (1 <<< n) 0).testBit (16 * i + j) = true at h
    cases hc : ebr p (n / 16) (n % 16) with
    | true =>
      rw [hc] at h
      change (1 <<< n).testBit (16 * i + j) = true at h
      rw [testBit_one_shiftLeft, decide_eq_true_eq] at h
      subst h
      rw [d1, d2, ebr_eq] at hc
      exact hc
    | false =>
      rw [hc] at h
      simp at h
  · intro h
    refine ⟨16 * i + j, show _ < 16 * k by omega, ?_⟩
    change (cond (ebr p ((16 * i + j) / 16) ((16 * i + j) % 16)) (1 <<< (16 * i + j)) 0).testBit _ = true
    rw [d1, d2, ebr_eq, h]
    change (1 <<< (16 * i + j)).testBit (16 * i + j) = true
    rw [testBit_one_shiftLeft]
    simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 16 v)) 65536

private lemma rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < 16) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (16 * i)) % 2 ^ 16 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj]
  simp [hj]

private noncomputable def pcr (w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (Nat.mod (Nat.shiftRight w i) 2)) k

private lemma pcr_eq (w k : ℕ) : pcr w k = popcount k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : pcr w (k + 1) = pcr w k + (w >>> k) % 2 := rfl
    rw [e, ih, popcount, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ k) with h | h <;> simp [h]

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def pDeg (k m v : ℕ) : ℕ :=
  fc (Nat.succ (pcr (rr m v) k)) (fun t => Nat.land (fY k v) (fC k t))
private noncomputable def pDom (k m v : ℕ) : ℕ :=
  fc (Nat.lor (rr m v) (Nat.shiftLeft 1 v)) (fun b => cubN k 0 b k)
private noncomputable def pTwin (k m v : ℕ) : ℕ :=
  cond (and (Nat.ble (Nat.succ (Nat.succ v)) k) (Nat.beq (rr m v) (rr m (Nat.succ v))))
    (Nat.land (fX k (Nat.succ v)) (fY k v)) 0
private noncomputable def pMax (k m i j : ℕ) : ℕ :=
  cond (or (Nat.beq i j) (tb m (Nat.add (Nat.mul 16 i) j))) 0
    (Nat.land (fY k j) (fc (Nat.land (rr m i) (rr m j)) (fun a => cubN k a 0 k)))

private def con (m x y : ℕ) : ℕ :=
  cond (Nat.beq x 0) (Nat.shiftLeft 1 (Nat.add 31 y)) (cond (Nat.beq y 0) (Nat.shiftLeft 1 (Nat.add 31 x))
    (cond (tb m (Nat.add (Nat.mul 16 (Nat.sub x 1)) (Nat.sub y 1)))
      (Nat.lor (Nat.shiftLeft 1 (Nat.sub x 1)) (Nat.shiftLeft 1 (Nat.sub y 1))) 0))

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private noncomputable def pEmb (q k m w : ℕ) : ℕ :=
  cond (okF k w 9)
    (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 9) i)) 0 (con m (nib w i) (nib w j))) i) 9)
      (fun c => fc (Nat.shiftRight c 32) (fun b => cubN k c b k))) 0

private def bq (a b : Bool) : Bool := cond a b (not b)
private lemma bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private def ex (m s i j : ℕ) : Bool :=
  cond (Nat.beq j 0) (tb s (Nat.sub i 1))
    (and (tb m (Nat.add (Nat.mul 16 (Nat.sub i 1)) (Nat.sub j 1)))
      (not (and (tb s (Nat.sub i 1)) (tb s (Nat.sub j 1)))))

private noncomputable def pIso (k m : ℕ) (A : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 65536) (fun s => fc (Nat.mod (Nat.div t 65536) 4096) (fun x =>
    fc (Nat.div (Nat.div t 65536) 4096) (fun w => fc (A.getD x 0) (fun b =>
      cond (and (Nat.ble (Nat.succ x) A.length) (and (okF k w (Nat.succ k))
        (allB (fun i => allB (fun j => bq (ex m s i j) (ebr b (nib w i) (nib w j))) i) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private noncomputable def big (q k p : ℕ) (A es is : List ℕ) : Bool :=
  Nat.beq (fc (mat k p) (fun m =>
    Nat.lor (fC k (Nat.succ (Nat.div (Nat.succ k) 2)))
      (Nat.lor (lorB (fun v => Nat.lor (pDeg k m v) (Nat.lor (pDom k m v) (Nat.lor (pTwin k m v)
          (Nat.land (fX k v) (lorB (fun j => pMax k m v j) k))))) k)
        (Nat.lor (lorL (pEmb q k m) es) (lorL (pIso k m A) is))))) (full k)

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

private lemma cond_bit {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private lemma nib_lt (w i : ℕ) : nib w i < 32 := Nat.mod_lt _ (by decide)

private lemma okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private lemma one_shl_self (v : ℕ) : (1 <<< v).testBit v = true := by
  rw [testBit_one_shiftLeft]; simp

/-- The bit of the extended graph, for an ordered pair of positions. -/
private lemma ex_eq {k p s i j : ℕ} (hk : k ≤ 16) (hi : i < k + 1) (hj : j < i) :
    ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i 0).testBit j = ex (mat k p) s i j := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_buildE hi (by omega : j < k + 1), if_neg (by omega : i ≠ 0)]
  unfold ex
  cases hb : Nat.beq j 0 with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    rw [if_pos this, cond_true, tb_eq]
    exact Iff.rfl
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ ↔ ((mat k p).testBit (16 * (i - 1) + (j - 1)) && !(s.testBit (i - 1) && s.testBit (j - 1))) = true
    rw [mat_bit (by omega) (by omega)]
    cases edgeBit p (i - 1) (j - 1) <;> cases s.testBit (i - 1) <;> cases s.testBit (j - 1) <;> simp

private lemma emb_sound {q k p s w : ℕ} (A : List ℕ) (hk : k ≤ 16)
    (h : (pEmb q k (mat k p) w).testBit s = true) : Fits 9 q k p s A := by
  obtain ⟨h1, h2⟩ := cond_bit h
  rw [fc_eq, fc_eq] at h2
  have cube := cubN_spec h2
  obtain ⟨f, hf⟩ := okF_spec h1
  left
  refine ⟨f, ?_⟩
  have key (i j : Fin 9) (lt : j.val < i.val) (hq : q.testBit (j.val * 9 + i.val) = false) :
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false := by
    have use (u : ℕ) (hu : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.mul j 9) i)) 0
          (con (mat k p) (nib w i) (nib w j))) i) 9).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      have e : tb q (Nat.add (Nat.mul j.val 9) i.val) = false := (tb_eq _ _).trans hq
      rw [e]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      refine (cube u hu).2 ?_
      change (_ >>> 32).testBit u = true
      rw [Nat.testBit_shiftRight]
      exact use _ h
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true :=
      (cube u hu).1 (use _ h)
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← hf i, ← hf j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := hf i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := hf j ▸ (f j).isLt
    rw [hf i, hf j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    apply Bool.eq_false_iff.mpr
    intro bad
    rw [testBit_buildE xi xj] at bad
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl] at bad
      have := out (y - 1) (by omega) (by
        change (1 <<< (31 + y)).testBit (32 + (y - 1)) = true
        rw [show 32 + (y - 1) = 31 + y by omega]
        exact one_shl_self _)
      rw [this] at bad
      exact Bool.noConfusion bad.2
    · have bx : Nat.beq x 0 = false := by
        cases x
        · exact (hx rfl).elim
        · rfl
      rw [if_neg hx] at bad
      by_cases hy : y = 0
      · subst hy
        rw [if_pos rfl] at bad
        have := out (x - 1) (by omega) (by
          unfold con
          rw [bx]
          change (1 <<< (31 + x)).testBit (32 + (x - 1)) = true
          rw [show 32 + (x - 1) = 31 + x by omega]
          exact one_shl_self _)
        rw [this] at bad
        exact Bool.noConfusion bad
      · have yx : Nat.beq y 0 = false := by
          cases y
          · exact (hy rfl).elim
          · rfl
        rw [if_neg hy] at bad
        have e : tb (mat k p) (Nat.add (Nat.mul 16 (Nat.sub x 1)) (Nat.sub y 1)) = true := by
          rw [tb_eq]
          change (mat k p).testBit (16 * (x - 1) + (y - 1)) = true
          rw [mat_bit (by omega) (by omega)]
          exact bad.1
        have c : con (mat k p) x y = 1 <<< (x - 1) ||| 1 <<< (y - 1) := by
          unfold con
          rw [bx, yx, e]
          rfl
        refine bad.2 ⟨inn (x - 1) (by omega) ?_, inn (y - 1) (by omega) ?_⟩
        · rw [c, Nat.testBit_or, one_shl_self, Bool.true_or]
        · rw [c, Nat.testBit_or, one_shl_self, Bool.or_true]
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [min_eq_left lt.le, max_eq_right lt.le] at hq
    rw [testBit_buildE_symm (f i).isLt (f j).isLt]
    exact key j i lt hq
  · rw [min_eq_right lt.le, max_eq_left lt.le] at hq
    exact key i j lt hq

private lemma iso_sound {q k p s t : ℕ} {A : List ℕ} (hk : k ≤ 16)
    (h : (pIso k (mat k p) A t).testBit s = true) : Fits 9 q k p s A := by
  unfold pIso at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := cond_bit h
  change (1 <<< (Nat.mod t 65536)).testBit s = true at h2
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 65536) 4096 = x at *
  generalize Nat.div (Nat.div t 65536) 4096 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  right
  refine ⟨A.getD x 0, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val =
          edgeBit (A.getD x 0) (f i).val (f j).val := by
      rw [ex_eq hk i.isLt lt, ff i, ff j, ← ebr_eq]
      exact bq_eq (allB_spec (allB_spec hb i.val i.isLt) j.val lt)
    intro i j
    change _ = edgeBit (A.getD x 0) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact key j i lt
    · have := Fin.ext e
      subst this
      have r : edgeBit (A.getD x 0) (f i).val (f i).val = false := by simp [edgeBit]
      rw [r]
      apply Bool.eq_false_iff.mpr
      intro bad
      rw [testBit_buildE i.isLt i.isLt] at bad
      by_cases hi : i.val = 0
      · simp [hi] at bad
      · simp [hi, edgeBit] at bad
    · exact key i j lt

private lemma big_sound {q k p : ℕ} {A es is : List ℕ} (hk : k ≤ 16)
    (h : big q k p A es is = true) : validE 9 q k p A := by
  intro s ordered hge hn h2 hdom hdeg hmax
  have hs : s < 2 ^ k := Nat.lt_pow_two_of_testBit s hge
  have hU := Nat.eq_of_beq_eq_true h
  rw [fc_eq] at hU
  have hbit := congrArg (fun x => x.testBit s) hU
  rw [show (full k).testBit s = true by rw [full_bit]; simpa using hs] at hbit
  have orb {a b : ℕ} (h : (Nat.lor a b).testBit s = true) : a.testBit s = true ∨ b.testBit s = true := by
    have h' : (a ||| b).testBit s = true := h
    rwa [Nat.testBit_or, Bool.or_eq_true] at h'
  have andb {a b : ℕ} (h : (Nat.land a b).testBit s = true) : a.testBit s = true ∧ b.testBit s = true := by
    have h' : (a &&& b).testBit s = true := h
    rwa [Nat.testBit_and, Bool.and_eq_true] at h'
  rcases orb hbit with h | h
  · have := (fC_spec _ _ _ h).2
    change (k + 1) / 2 + 1 ≤ _ at this
    omega
  rcases orb h with h | h
  · exfalso
    obtain ⟨v, hv, h⟩ := lorB_spec.mp h
    rcases orb h with h | h
    · -- degree of an old vertex outside the neighbourhood
      unfold pDeg at h
      rw [fc_eq] at h
      obtain ⟨a, b⟩ := andb h
      have out := (fY_spec _ _ _ a).2
      have big := (fC_spec _ _ _ b).2
      rw [pcr_eq] at big
      have e : popcount k ((adjsOf k p).getD v 0) = popcount k (rr (mat k p) v) := by
        apply popcount_congr
        intro i hi
        rw [rr_bit hv (by omega), getD_adjsOf hv]
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask]
        exact ⟨And.right, fun h => ⟨hi, h⟩⟩
      have := (must_spec hdeg).2 v hv (by
        rw [testBit_foldr_ite_or]
        exact ⟨v, List.mem_range.mpr hv, by rw [e]; exact big, one_shl_self v⟩)
      rw [out] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- the neighbourhood dominates
      unfold pDom at h
      rw [fc_eq] at h
      have cube := cubN_spec h
      have e (u : ℕ) (hu : u < k) (hh : (rr (mat k p) v ||| 1 <<< v).testBit u = true) :
          s.testBit u = false := (cube u hu).2 hh
      obtain ⟨i, hi, si, adj⟩ := hdom v hv (e v hv (by rw [Nat.testBit_or, one_shl_self, Bool.or_true]))
      have := e i hi (by rw [Nat.testBit_or, rr_bit hv (by omega), edgeBit_symm, adj, Bool.true_or])
      rw [si] at this
      exact Bool.noConfusion this
    rcases orb h with h | h
    · -- twins are used in order
      obtain ⟨c, h⟩ := cond_bit h
      rw [Bool.and_eq_true] at c
      have hv' : v + 1 < k := Nat.le_of_ble_eq_true c.1
      have eq := Nat.eq_of_beq_eq_true c.2
      obtain ⟨a, b⟩ := andb h
      have := ordered v (v + 1) (by omega) hv' (by
        rw [getD_adjsOf hv, getD_adjsOf hv']
        apply Nat.eq_of_testBit_eq
        intro i
        apply Bool.eq_iff_iff.mpr
        rw [testBit_nbrMask, testBit_nbrMask]
        refine and_congr_right fun hi => ?_
        have h3 := congrArg (fun x => x.testBit i) eq
        change (rr (mat k p) v).testBit i = (rr (mat k p) (v + 1)).testBit i at h3
        rw [rr_bit hv (by omega), rr_bit hv' (by omega)] at h3
        rw [h3]) (fX_spec _ _ _ a).2
      rw [(fY_spec _ _ _ b).2] at this
      exact Bool.noConfusion this
    · -- the extension is maximal
      obtain ⟨a, h⟩ := andb h
      have sv := (fX_spec _ _ _ a).2
      obtain ⟨j, hj, h⟩ := lorB_spec.mp h
      unfold pMax at h
      cases hc : or (Nat.beq v j) (tb (mat k p) (Nat.add (Nat.mul 16 v) j)) with
      | true =>
        rw [hc] at h
        simp at h
      | false =>
        rw [hc] at h
        rw [Bool.or_eq_false_iff] at hc
        have ne := Nat.ne_of_beq_eq_false hc.1
        have no : edgeBit p v j = false := by
          rw [← mat_bit hv (show j < 16 by omega), ← tb_eq]
          exact hc.2
        obtain ⟨b, h⟩ := andb h
        have sj := (fY_spec _ _ _ b).2
        rw [fc_eq] at h
        have cube := cubN_spec h
        rcases hmax (v + 1) (by omega) (j + 1) (by omega) (by omega) with h | ⟨c, hc, h1, h2⟩
        · rw [testBit_buildE (by omega) (by omega)] at h
          simp [no] at h
        · rw [testBit_buildE (by omega) hc] at h1 h2
          cases c with
          | zero => simp [sj] at h2
          | succ c =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
            refine h1.2 ⟨sv, (cube c (by omega)).1 ?_⟩
            change (rr (mat k p) v &&& rr (mat k p) j).testBit c = true
            rw [Nat.testBit_and, rr_bit hv (by omega), rr_bit hj (by omega), h1.1, h2.1]
            rfl
  · rcases orb h with h | h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact emb_sound A hk h
    · obtain ⟨w, _, h⟩ := lorL_spec h
      exact iso_sound hk h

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

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 9 2251801971660822 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A l : List ℕ} (es is : List ℕ) (hk : k ≤ 16)
    (h : big 2251801971660822 k p A es is = true) (g : OK k A l) : OK k A (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

/-- One check for a batch of parent graphs. -/
private noncomputable def bat (k : ℕ) (A : List ℕ) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 2251801971660822 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List ℕ} (hk : k ≤ 16) (d : List (ℕ × List ℕ × List ℕ))
    (h : bat k A d = true) : OK k A (d.map (fun x => x.1)) := by
  induction d with
  | nil => exact ok_nil k A
  | cons x d ih =>
    have e : bat k A (x :: d) = (big 2251801971660822 k x.1 A x.2.1 x.2.2 && bat k A d) := rfl
    rw [e, Bool.and_eq_true] at h
    exact ok_cons x.2.1 x.2.2 hk h.1 (ih h.2)

private lemma ok_append {k : ℕ} {A l m : List ℕ} (h : OK k A l) (g : OK k A m) :
    OK k A (l ++ m) := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

private def L16 : List ℕ := [706381263253637892191095444045077088,875090346318095165933692976604186126,875090346337286937359288478712992357,875130912375241918769076925562700141,875090347556636786402142781273622285,875090347555712461201495430211619365,218833300429661669380701018171462189,883042012838891635870994778008341798,219442047541373939044659294794760557,884056054098505456129513847143092909,884177741129393602286413719821952613,219482615755396391556020686430815765,885313553599780463052634704640825005,220780688983546407166161386686662309,885313671204237745876136410474623936,885313672441978265141586714566080384,719200737479087789224034593222702016,719200737479086608632413875811399552,843856425665605331729250920987633536,885313670895348925747937443940936448,886165518796447093546464846032492205]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d0 : List (ℕ × List ℕ × List ℕ) := [
(706381263253637892191095444045077088,[1102165915908,3304213396845,1102875867435,2202787003847,2202786872711,2200638406024,2203493867914,2202787066088,1101969959020,1102869543305],[]),
(875090346318095165933692976604186126,[1107573552428,2203660559880,3303307296134,2200438287885,1102067545449,2200438320616,1102067547497,1101906023725,1102134422952],[]),
(875090346337286937359288478712992357,[4404725268770,4441207447050,15437522275528,3312542258439,5500186410412,2211174587877,11034241285320,7699946778667,6614730278953,2212282941639,8797610780138,4406067438850,5500182118732,5511729003979,1108407238084,9897084723430,2206719185388,3314076103073,5500186410406,1108245712394,6614623323429,3306530712620,11012734914728,4399195234790,6614623094050,2203727538695,3306530712844,1104285277510,2211176755341,2204640881131,2204638812652,4399496145191,2211183795685,2211174587589],[]),
(875130912375241918769076925562700141,[7697832849864,3299950965192,8801573355943,12167649145133,3345183290630,8801573388743,5499985039885,2203530442251,2203625862667,8811567104321,8811566973249,3299950898632,7697832783304,6610294875651,3339580750251,3333372130566,6610292778499,2203530444299,8811634213185,8811634082113,1107244228907,2203766305253,1107410952681,5502138819917,5499991336269,2203860745545,2203860745542,3339580751307,2203860743497,2203860743494,2203627041125,1103041605991,6612246332810,1103042650502,6612179223946,5570821630441,1103115985382,1103109701030,1107400474025,2203760174411,3307507788257,2203765414059],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b0 : OK 16 [] (d0.map (fun x => x.1)) := bat_ok (by decide) d0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d1 : List (ℕ × List ℕ × List ℕ) := [
(875090347556636786402142781273622285,[6608213521550,5505151370701,1105290863886,2203495935498,3312902744423,5506498790925,2204603171274,3315048130913,1107406853507,3310749957348,4404895295849,2205643353546,11009616264389,1107434089737,6599624570217,1105291918793,3303205742989,5506229345614,1107574599045,2205643444682,3313007696135,1107299872229,3315014543777,5513095233762,8797505986030,2203495930381,2203500162538,1107573542277,1112706387310,1107573542281,1108416662981,4405036715081,2203694115117,1107536749827,3310853790113,1107335455179],[]),
(875090347555712461201495430211619365,[4443513209318,12132343525862,7699173980459,3300085085509,3345047007718,3349212960171,5499105328460,2203562000683,3304347482593,3305224209836,4439352459626,16495265813764,15396926528838,2207086226821,3309521279461,2208154729765,1106132865132,3305226316140,4408225470536,2204668277230,6598459664748,2209228467468,14297018637514,1110756737443,7698844721547,4415731013954,5513096282339,6598457560204,2208025809349,5513096278275,3333106843051,3333236960677,2207797219566,3299855538565,4400639099179,12097219440932,3299856586925,14331373140299,2207086226824,2209101648110,1103276420421,4415596832962,5508713422945,3299849185675,2206947720649,3344017397158,3305491576875,2207858004421,4407019677986,3339852460458,2206947713481,2208930599371,5512828823938],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b1 : OK 16 [] (d1.map (fun x => x.1)) := bat_ok (by decide) d1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d2 : List (ℕ × List ℕ × List ℕ) := [
(218833300429661669380701018171462189,[2203694049545,1103040590059,3307373866447,4405640773933,2207792961933,1107245403434,1106132746539,3311669878945,4404967652426,2204536089933,3307170444687,2210042156228,4407992753222,1106067859823,10996665558252,9897120344299,6598220463435,3310595055777,2207795057004,3307374916015,4404740104490,2205910675593,3306333672911,1107239114063,2204673452397,1105091501387,17593733102826,8798748457163,3306335765934,4405639724365,7698094997673,2205944261770,3307171494255,1106066810255,2204537139501,13195686718634,4409067576390,2204672402829,1105093594410,2238964960554,4508924515791,3372905602412,4439099842858,2238962867531,6770019147083,10000199559403,4508925569455,9039980801487,4508924519887,9039981851055,12234724389129,6701504276847,8833887384975,1106199982383,4439094604079,7903958806831,6701503227279,8833888434543,4439093554511,7903957757263,1106198932815,4404934066249,16494187888873,14331539863787,3372904556909,8970152913261,15395851744522,3304448275500,5637390414125,7769773522253,1110362822823,14639636623652,2238963923243,6770019155275,12439372840229,13504524696901,3372903507341,8970151863693,5637389364557,7769774571821,14296306530569,3304414689323,2238962873675,6770020204843,12439372841253,13504524697925,12096141504681,15704788479300,1109287999655,2208967333060,16566064693513,5499071607017],[]),
(883042012838891635870994778008341798,[2238759580142,5534442303940,2238759518700,5534442305924,5531992862188,3305321803150,3305321707913,2233623581164,1102134514183,3305321803054,5531992862190,2238759582188,2239159090631,3305321803052,5532155351563,6605771379148,2239159025159,5531992796652,2239226068487,2204639936973,1104955321804,3305321737516,4412510939305,3305322851758,3305322851756,2238759547396,5531989716455,3305325904329,3305256793548,2204433397196,3305258729929,3305321742636,6606008140228,1112868920488,3305322786220,2204732177836,5534442336740,6605998700932,2238759547332,5532155351499,5531989650919,9900012256522,4410362470569,2238759549316,5532155351435,5531989585383],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b2 : OK 16 [] (d2.map (fun x => x.1)) := bat_ok (by decide) d2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d3 : List (ℕ × List ℕ × List ℕ) := [
(219442047541373939044659294794760557,[4473754199360,3339748484416,3339748484423,3344987102534,3345992719656,4473687024960,3342971797766,3344007823656,9936415657291,4472477070606,3342969706823,4473519323469,4472409961806,11038072704300,4473519325517,4467044398414,6600434091337,6600366982473,8841196932396,6607170833762,4472344918317,4472413107534,3342969700678,7702063888751,7701996716397,6641101999435,2203793571336,6600434986472,6600367877608,3300154284359,3341860350247,6607240339812,6607239225763,7702062839183,3300118604071,3300118602023,8807301385602,7701995666829,1103211403591,1103175723303,1103175721255,2240304031045,4439327286597,2242415896869,4441439152421,2243525253445,4442548508997,5505223766447,5505156657583,5505222716879,5505155608015,6598286544201,6598219435337,4473522306472,2203596635470,2203866080709,2203863983557,6641365200194,6641365200196,8841495785666,8841495785668,6641432308994,6641432308996,2203793572264,2203796809221],[]),
(884056054098505456129513847143092909,[4476644950504,12145536500005,5539816243309,14344492648741,14344492650789,4473524388328,6675601108456,12143456125221,5543977949667,7742934096355,5539806806413,4475698296110,4477778670894,6670093989352,5543977952739,7742934099427,6670093991336,4473687090509,14339829700070,14339827604966,12132650627302,4473754199373,4475698298158,4477778672942,13297401569793,12142314294502,5608556577217,5539806820749,5539806822797,8806912537094,15410753933637,15410451943749],[]),
(884177741129393602286413719821952613,[7743972314126,14403419743621,16602442933637,15436360460644,17635383650660,3305020732747,5499954665966,15669192569124,17868215759140,4405644985869,9898128025860,14503107865925,1108213121323,16702131055941,7743972314382,1108213119275,13199791693318,12099138133480,2203501175309,8798658171398,6599327850821,1107378442755,3306367063521,9898127960324,1107367046542,7701058301422,5499955685901,3299821886762,6599327785285,6599600281064,2238023480590,6634929009995,2238023482638,6634929012043,4400444056077,7701059307021,10996361471374,5500115107150,3304279419271,4400571990317,5500115105102,4400571988269],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b3 : OK 16 [] (d3.map (fun x => x.1)) := bat_ok (by decide) d3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d4 : List (ℕ × List ℕ × List ℕ) := [
(219482615755396391556020686430815765,[2210202433926,4410396059112,1102973485453,4410403428801,2210203574565,3303272851745,5500250305930,1111437581604,11003813706028,14294797630857,2207989049639,4404801943659,7709836907944,1102983991468,2214331749734,3314982094342,5505422919170,2208056097063,2214497462502,1115864699301,4415604369857,5505478508034,4408255945025,2214498541925,2208093808007,2207791913351,2208059238759,1102981899436,2205776525643,2205709411787,3299948772645,1102981768677,4407915021640],[]),
(885313553599780463052634704640825005,[5600678786318,6665933436236,5600678720780,5532026416398,5600678784268,5532026350860,3333070271758,3333070206220,4466977289548,5532026416396,3333070269708,6665933434190,6665933368652,4466977287502,4466977221964,5532026418446,3335221886380,5534178033068,12177813710019,3338640204268,3338640236972,3338640237037,3338707345772,3338774454636,5532026352908,3338640302508,3338640302573,3338707411308,3338640302510,3338707411310,3338774520172,3338774520174,5600678786316,1102912634284,5600678784270,3333070269710,5532026418444,3333070271756,5600678718732,3333070204172,6665933436238,6665933434188,6665933370700,4466977289550,4466977287500,4466977224012,13209712140452,12109093215396,13209710043300,13209711061187,13209710043298,13209710043236,13209710043234,13209711061123,13209709977762,13209709977698,12109091118244,12109092136131,12109091118242,12109091118180,12109091118178,12109092136067,12109091052706,12109091052642],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b4 : OK 16 [] (d4.map (fun x => x.1)) := bat_ok (by decide) d4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d5 : List (ℕ × List ℕ × List ℕ) := [
(220780688983546407166161386686662309,[3315050196485,1116997954021,2209031232964,5505553972492,2212284932518,6614698921412,4414632363430,1102878089583,2208062449897,6609287167298,3309519116328,4409087443298,1111600992483,1102883329386,5507773871361,5510960527587,1103040585963,8801798792716,2214501687430,3299822017871,4404802955757,3309453187329,7702322786793,1108474118471,2207019085068,4404806140331,4413588941321,2213461499014,2210209931460,8797642300714,7700244570507,1109287997669,1103043602599,5535445565927,5541018994979,6600436232559,4404940357707,2209103679720,3341992307205,1103919326543,3340954250725,1103043733739,2212386741574,2212224243944,5499042407528,3333403550215,2214199632294,2210235034824,8797642296618,3338607788271,2213195226252,1109684232420,2208900258957,3333437070824,3338640294159,2211275122887,7700244563339],[]),
(885313671204237745876136410474623936,[2202685358572,1102035851364,1102031667335,5504444604716,1103077317988,1102001478948,1101934372067,3312769777004,2213191040300,1103042551876],[]),
(885313672441978265141586714566080384,[1102031665287,1102132559236,1102031663239,5504378417385,2202459967726,1102912688366,1101836849390,1101834751278,2202458821127,1102912688364,1101836849388,1101834751276,2202458821063,1102912622828,1101836783852,1101834685740],[]),
(719200737479087789224034593222702016,[1102031659143,1102133404774,2209228340646,5504377495852,1102035851364,1102032906531,1102132362376,1102031855844,2207079742886,1102132288646,1102032709735,1101897437446,1109649603942],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b5 : OK 16 [] (d5.map (fun x => x.1)) := bat_ok (by decide) d5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d6 : List (ℕ × List ℕ × List ℕ) := [
(719200737479086608632413875811399552,[3303244578222,1102031659143,2203529526605,1103984278859,5504377495852,1103039412295,2202453687565,1103984265547,1102908426507,1102032709735],[]),
(843856425665605331729250920987633536,[1102032711783,1102031659143,2203523104170,3310786953671,1102200579176,1103986429228,1103984331116,1102908492043,1102032908579,5504345054668,1102199528584,1102912688360,1103039414343,2209127838023,2206979301577,1101836718312,1101834620169],[]),
(885313670895348925747937443940936448,[3306532814024,2206951980200,1107373178022,1102035850340,6769414118858,1103042549828,2202651868584,1103073131878,1101999389989,1102031863945],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b6 : OK 16 [] (d6.map (fun x => x.1)) := bat_ok (by decide) d6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d7 : List (ℕ × List ℕ × List ℕ) := [
(886165518796447093546464846032492205,[12143062974693,4473552896460,3338573152683,7740721627493,5541696340327,3342738096551,11077195145408,8946889271488,10148371731552,6745718534400,3347037126951,5543845855527,7742867079461,5612886271200,5608457090400,6679148636416,8876024410304,8875957303488,6745651427584,8875957240000,6745651364096,7878414351456,7745016529189,7742869111077,5541698371943,5543843823911,7740719595877,7740717498789,10079652256864,10010932780192,7880629003360,7811909526688,7878481521760,7809762045088,5610738789600,5608591306016,7878414414944,7809694938272,5610671682784,5608524199200,7809694874784,5610671619296,5608524135712,5608457026912,5608456961440,9004409950668,3338573154731,3342738104743,5539544670635,9944039784677,5545993273639,9941892366565,3344889708839,3342742225255,5539550888297,3340594741609,3338514366825,9941890334949,3344887677223,3342740193639,5539548856681,3340592709993,3338512335209,5541694243239,5539546759593,3340590612905,3338510238121,5539544662443,3340588515755,3338508140971,3338510248361,7740717509029,3340590625193,5541694255527,3338508155307,5539546773929,3340588525995,8944674619584,6676933984512,4477912826112,6674719392128,4475698233728,6674719326656,4475698168256,8944674683072,6743436706240,8878171891904,11145912524992,8944741789888,6674786500928,4475765342528,6743436771712,6677001154816,4477979996416,6676934048000,4477912889600,6674719455616,4475698297216,4473552847232,6743503880512,4473552781760,4480127478016,6674853671232,4475832512832,6674786564416,4475765406016,6743436835200,4473619956032,6747866016000,6743571050816,4473552910720,6743503944000,4473687126336,4473620019520,3340588530091,3338508149163,3338510246313,3340590621097,5539546767785,5541694251431,7740717506981,7878481161314,10010932419746,5539544672683,3342738106791,3338573160875,5544168596708,5542088223972,7743258961060,5546383254756,7745406575780,7743192179874,7741111676068,12143453150372,5542021246178,7741044370596,3338707283234,3345147700450,9942215367842,9944429763748,5544235836644,3343000284386,3340852538658,5608523838754,5539873828130,9942282214564,5544168924386,7741044567202,7743191983268,5539940740388,5542021115108,9942215236772,5539873631524,3340919647526,3343067131110,3345214612710,3347362096358,3338774326568,3343000022246,3345147503846,3340852604198,3338707217704,7741111544998,5544235771110,7745406510246,12143453019302,5539940871464,5542088355048,7743259092136,9942282345640,5546383320294,9944429829286,7743191917734,9942215171238,5539873762600,7741044501672,5544168727784,5542021311720,3340588523947,3338508151211,3340590623145,3338510250409,5539546771881,3342738108839,5539544676779,5541694257575,7740717513125,5542088420580,3343000087778,3345147569378,3340852669730,3338707348770,9944429894820,5539873893666,5542021377250,7741044632738,5544168858850,7743192114338,3340919713062,3340919713064,3343067196646,7741111610532,3343067196648,3345214678246,3345214678248,3347362161894,3347362161896,12143453084836,3338573156779,9942215433378,3345211441285,5539940936996,3338774392104,5544235902180,7743259157668,9942282411172,5546383385828,7745406641316,3340852669736,5539940936998,5542088420582,7743259157670,9942282411174,5546383385832,9944429894824,5610671322338,7809694577826,7878414054498,3338769045639,3340916537477,3343063955589,3343000153318,3343000153320,5544168793316,3345147634918,7743192048804,3345147634920,9942215302308,5542087213187,3347358924933,7811909166242,5544168793318,7741110403203,5608456729954,3338510252457,3340852735266,3347358914693,5608590945570,5610738429154,7809761684642,5612885910754,7880628642914,10079651896418,10148371371106,12143453019300,7741111610534,7741111610536,5544235836646,5544235836648,7745406575782,7745406575784,12143453084838,12143453084840,3338707414306,5539873959202,3338707283240,3340919778598,3340919778600,3343067262182,3343067262184,3345214743782,3345214743784,3347362227432,5539546769833,5541694253479,3338508153259,3340588528043,5539544674731,7740717511077,5542021180644,7741044436132,3340590627241,3342738110887,5542021246182,7741044501668,3338769049735,3345211439237,5539873828132,5539873828134,5542021311716,7741044567206,3340916539525,5539939795075,3343063957637,3347362227430,3338704038087,3343000218850,7743191983270,7743191983272,9942215236774,9942215236776,7741111479460,5544235705572,5544235771108,7743259026596,9942282280100,5546383189220,7745406444708,9944429698212,12143452953764,7745406510244,3338769053831,3338773246279,7743259092132,9942282345636,3347358922885,5546383320292,9944429829284,3338573158827,3345147765986,3342998944069,3345146427717,3338769053895,3338771151047,5539939793155,5542087211267,5539939793219,5542087211331,7741110401411,5544234695043,7745405368707,12143451879811,3338704036039,3340852538662,3340852604200,7741111544996,7743259026598,9942282280102,5546383254758,9944429763750,3340916535621,3343063953733,3345211437381,7743259092134,9942282345638,3347358921029,5546383320296,9944429829288,3340852800802,5542021442786,7741044698274,3338704042375,3340851526021,3338769055879,7743257885059,9942281140611,5546382178691,9944428624259,3338567784583,3340715268229,5539738523779,3338634827911,3340782311557,5539805567107,3342929729669,5541952985219,7740976175235,7743191852196,9942215105700,5539873697060,5544168662244,7743191917732,9942215171236,3338706137415,5539873762596,3343000087782,3343000087784,5544168727780,3345147569382,3345147569384,5539940805924,5539940805926,5542088289508,5542088289510,5544234694787,7743257884803,9942281140355,3338769051975,3338771149127,3340918632773,5539940871460,5539940871462,3343066050885,5542088355044,5542088355046,3345213534533,5546382178435,7745405368451,9944428624003,12143451879555,3347361018181,3340852669734,5539940937000,7741111676070,5542088420584,7741111676072,5544235902182,5544235902184,7743259157672,9942282411176,5546383385830,7745406641318,7745406641320,9944429894822,12143453150374,12143453150376,3338701936775,3340849420421,3338707152162,3342996838533,3343000022242,3338707217698,3340852604194,3345144322181,3345147503842,3343000153314,5539873697062,5542021180646,7741044436134,3345147634914,5544168662246,3338704040135,3338704040263,3340851523909,5539873762598,3342998942021,5542021246180,7741044501670,5542021246184,3345146425669,5544168727782,3340916529285,3338769047687,3340916531333,3343063947397,3343063949445,3340916533381,3338769047751,3338771144903,3343063951493,3345211431045,3345211433093,3345211435141,3338769051783,3340916535429,3343063953541,3338769049799,3338771146951,3345211437189,3347358916741,3347358918789,3347358920837,5539939793027,5542087211139,7741110401155,3338769051847,3338771148999,5539939791171,5542087209283,7741110399299,5544234692931,7743257882947,9942281138499,5546382176579,7745405366595,9944428622147,12143451877699,3338573198690,3340718585186,5539739743586,3338640307490,3340785693986,5539806852386,3342933177570,5541954335970,7740977591458,3338704042183,3340851525829,3338704042247,3338706139399,3340851525893,3342998943941,3342998944005,3338704042311,3338706139463,3340851525957,3345146427589,3345146427653,3338706139527,5539873828136,3342998944133,5542021311718,7741044567204,7741044567208,3345146427781,7743192048806,5544168793320,7743192048808,9942215302310,9942215302312,5544234696835,7743257886851,9942281142403,5546382180483,7745405370499,9944428626051,12143451881603,3340916537541,3340918634693,5539939793091,3338769053959,3338771151111,3338773248263,3340916537605,3340918634757,3343063955653,3343066052805,5542087211203,7741110401219,3343063955717,3343066052869,7741110401283,3338769054023,3338771151175,3338773248327,3340916537669,3340918634821,3343063955781,3343066052933,7741110401347,3345211439301,3345213536453,5544234694851,7743257884867,3345211439365,3345213536517,5544234694915,7743257884931,9942281140419,9942281140483,3345211439429,3345213536581,5544234694979,7743257884995,9942281140547,3338769054087,3338771151239,3338773248391,3340916537733,3340918634885,5539939793283,3343063955845,3343066052997,5542087211395,3345211439493,3345213536645,3347358922949,3347361020101,5546382178499,7745405368515,3347358923013,3347361020165,5546382178563,7745405368579,9944428624067,9944428624131,3347358923077,3347361020229,5546382178627,7745405368643,9944428624195,12143451879619,12143451879683,12143451879747,3347358923141,3347361020293],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b7 : OK 16 [] (d7.map (fun x => x.1)) := bat_ok (by decide) d7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step : OK 16 [] L16 := by
  have e : L16 = d0.map (fun x => x.1) ++ (d1.map (fun x => x.1) ++ (d2.map (fun x => x.1) ++ (d3.map (fun x => x.1) ++ (d4.map (fun x => x.1) ++ (d5.map (fun x => x.1) ++ (d6.map (fun x => x.1) ++ (d7.map (fun x => x.1)))))))) := by decide +kernel
  rw [e]
  exact (ok_append b0 (ok_append b1 (ok_append b2 (ok_append b3 (ok_append b4 (ok_append b5 (ok_append b6 b7)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1.H2 := by
  classical
  intro prev C hC
  by_contra avoid
  obtain ⟨H, hle, hH⟩ := Finite.exists_le_maximal
    (p := fun D : SimpleGraph (Fin 17) => D.CliqueFree 3) hC
  have safe : ¬ ∃ f : Fin 9 ↪ Fin 17, ∀ i j : Fin 9, i ≠ j →
      (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ H.Adj (f i) (f j) :=
    fun ⟨f, hf⟩ => avoid ⟨f, fun i j ne hq a => hf i j ne hq (hle a)⟩
  obtain ⟨b, hb, _⟩ := mindeg_stepE (n := 9) (q := 2251801971660822) (k := 16) L16 [] step H hH safe prev
  simp at hb

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1.H2 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H3_R1_H2_R1_H2.leaf
