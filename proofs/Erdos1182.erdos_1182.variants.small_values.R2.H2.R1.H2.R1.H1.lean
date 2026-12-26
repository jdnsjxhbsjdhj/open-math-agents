import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1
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

/-! Every triangle-free graph on 17 vertices has the 9-vertex template in its complement, with no
condition on the independence number. Part `Low` lists the maximal triangle-free graphs that avoid
the template on up to 16 vertices (21 graphs are left). Part `Last` shows that none of them extends
to 17 vertices. Both parts are kernel checks of bitset covers of all neighbourhoods. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1
section
open SimpleGraph

private def S1 : Prop :=
  ∀ H : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) H → (¬ ∃ f : Fin 9 ↪ Fin 16, ∀ i j : Fin 9, i ≠ j → (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ H.Adj (f i) (f j)) → ∃ b ∈ ([706381263253637892191095444045077088,875090346318095165933692976604186126,875090346337286937359288478712992357,875130912375241918769076925562700141,875090347556636786402142781273622285,875090347555712461201495430211619365,218833300429661669380701018171462189,883042012838891635870994778008341798,219442047541373939044659294794760557,884056054098505456129513847143092909,884177741129393602286413719821952613,219482615755396391556020686430815765,885313553599780463052634704640825005,220780688983546407166161386686662309,885313671204237745876136410474623936,885313672441978265141586714566080384,719200737479087789224034593222702016,719200737479086608632413875811399552,843856425665605331729250920987633536,885313670895348925747937443940936448,886165518796447093546464846032492205] : List ℕ), ∃ e : Fin 16 ≃ Fin 16, ∀ x y : Fin 16, H.Adj x y ↔ ((e x).val != (e y).val && b.testBit (max (e x).val (e y).val * (max (e x).val (e y).val - 1) / 2 + min (e x).val (e y).val)) = true

private def S2 : Prop :=
  (∀ H : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) H → (¬ ∃ f : Fin 9 ↪ Fin 16, ∀ i j : Fin 9, i ≠ j → (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ H.Adj (f i) (f j)) → ∃ b ∈ ([706381263253637892191095444045077088,875090346318095165933692976604186126,875090346337286937359288478712992357,875130912375241918769076925562700141,875090347556636786402142781273622285,875090347555712461201495430211619365,218833300429661669380701018171462189,883042012838891635870994778008341798,219442047541373939044659294794760557,884056054098505456129513847143092909,884177741129393602286413719821952613,219482615755396391556020686430815765,885313553599780463052634704640825005,220780688983546407166161386686662309,885313671204237745876136410474623936,885313672441978265141586714566080384,719200737479087789224034593222702016,719200737479086608632413875811399552,843856425665605331729250920987633536,885313670895348925747937443940936448,886165518796447093546464846032492205] : List ℕ), ∃ e : Fin 16 ≃ Fin 16, ∀ x y : Fin 16, H.Adj x y ↔ ((e x).val != (e y).val && b.testBit (max (e x).val (e y).val * (max (e x).val (e y).val - 1) / 2 + min (e x).val (e y).val)) = true) → (∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 → ∃ f : Fin 9 ↪ Fin 17, ∀ i j : Fin 9, i ≠ j → (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ C.Adj (f i) (f j))
end

namespace Low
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

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 4 i)) 16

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

private lemma nib_lt (w i : ℕ) : nib w i < 16 := Nat.mod_lt _ (by decide)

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
private lemma ex_eq {k p s i j : ℕ} (hk : k ≤ 15) (hi : i < k + 1) (hj : j < i) :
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

private lemma emb_sound {q k p s w : ℕ} (A : List ℕ) (hk : k ≤ 15)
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

private lemma iso_sound {q k p s t : ℕ} {A : List ℕ} (hk : k ≤ 15)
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

private lemma big_sound {q k p : ℕ} {A es is : List ℕ} (hk : k ≤ 15)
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

private def OK (k : ℕ) (A l : List ℕ) : Prop := ∀ p ∈ l, validE 9 2251801971660822 k p A

private lemma ok_nil (k : ℕ) (A : List ℕ) : OK k A [] := by intro p hp; simp at hp

private lemma ok_cons {k p : ℕ} {A l : List ℕ} (es is : List ℕ) (hk : k ≤ 15)
    (h : big 2251801971660822 k p A es is = true) (g : OK k A l) : OK k A (p :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact big_sound hk h
  · exact g a ha

/-- One check for a batch of parent graphs. -/
private noncomputable def bat (k : ℕ) (A : List ℕ) (d : List (ℕ × List ℕ × List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and (big 2251801971660822 k x.1 A x.2.1 x.2.2) ih) d

private lemma bat_ok {k : ℕ} {A : List ℕ} (hk : k ≤ 15) (d : List (ℕ × List ℕ × List ℕ))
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

private def L0 : List ℕ := [0]

private def L1 : List ℕ := [0]

private def L2 : List ℕ := [1]

private def L3 : List ℕ := [6]

private def L4 : List ℕ := [30,56]

private def L5 : List ℕ := [504,425,960]

private def L6 : List ℕ := [7672,11744,16320,31744]

private def L7 : List ℕ := [507840,651294,933056,769536,1047552,2064384]

private def L8 : List ℕ := [31965120,83624440,159498176,66059264,81528233,33141504,118463488,99598336,134184960,266338304]

private def L9 : List ℕ := [8387558400,19310583288,60180110840,20367683040,36290165760,8573393920,40815776777,4154330304,21441298368,17045618688,8538316800,30197383168,19192872960,25634537472,34357641216,68451041280]

private def L10 : List ℕ := [2138691337216,9891310190528,18124881272312,30799242444736,4346372653056,11256069746718,13741747871224,30799233789408,30793915822110,8254723955712,10368068532745,10780375137472,10161901776416,20621042892800,10154393845504,10436788076032,21442489974784,2158169448448,18635997282304,4382864965632,20894021124300,16557124488414,4393783492608,10986527390720,8761731186688,4384995409920,15427319103488,16526797176832,13159645577216,17591917608960]

private def L11 : List ℕ := [2220961814249472,9569049728499648,21981440520994752,33777480239947256,11533335893115384,14072649324412864,19272260272123934,22631278863987486,22631312284300062,19985221428412416,19413001041052152,7018799047908856,31531800667602432,8448595571736576,10130900204387328,18568582670041024,31531802848918528,4477176986468352,11498151518930345,11710899185890048,11384077214941214,2247897955172352,31531802009943232,31531800394906113,31532074471632640,31527625240449272,31528722519143168,31564248926389673,3631076818575360,7006036403421184,10586102338306246,10586102606741638,9987972266728480,11008312414804992,21956109978173440,10582800315960320,10023148897422336,10024248408525824,20689742059290624,10260919567897088,10410178338603520,21113328947429376,10406332178882560,10691655463059456,21956113333223424,2233724458729472,2230896041656320,19111745471643648,3806261126643742,4502504173731840,4501408990625792,11254601156100096,8989606800261120]

private def L12 : List ℕ := [2272035174008979456,19598539686797114368,37460958257598676928,69179231960935415744,44990962416122592256,69175819103084462016,4580134398394892288,23339628011227979256,28246013912946294720,42396891781701304824,56212813992633277944,57085395494391758784,56212822782334180856,41243974683898945016,17884349304941297600,57079049130684189918,69176523055564451870,7176749405821738488,55608227200434445816,17881116534603100958,17899007788615578398,23483461725384224224,23341032626595273728,23330620820563165688,19879737606090523128,4611124103324106752,39442535995106132393,39658710426975843072,39334449331043959032,39442571181357270441,41955660593056825280,39335011728054157342,39910909534698602526,46986171177130384416,46229882274471997632,46986311914610351136,46556080939782910720,37449714313266216896,46376958702887129336,46809303164373069854,39313626750771016478,46340947257540232617,46229899621851200512,46232860865411698936,46228916932360287006,46556097706529927966,46986328098097593344,49004118071314598942,46845348486060285176,46553820360383414208,46986312189488397312,40929249940855586816,39478565908615798720,38037417878211501056,39766796284767248320,5741825128589925376,2285854384008724480,64570362345888407552,64570362618618691616,7465248494288633856,17874760468092944384,23627576914533695424,28821911715330391040,39478564794006241784,46376958977756652024,39766796834539847616,14392975543983652800,64570362895660990464,17298299720118042624,20750335300155179008,38037417906129599488,64570364003797139456,9196332846636072960,23519490522671592134,23519490522671584908,23519490591391036102,23519490591391028877,23953521007651479552,23512730932153955072,11085720213920415774,21215895105015132928,19150858152765833246,23763107125475147806,64570363514155146240,64570363511999138848,64570925639449168896,13947195008647299072,64570468242612440064,64570784557270950144,64566289501761156032,64602107536132544393,7468766969346916352,64639612143058097805,32410261116757753792,7175621289712812536,8943871731234471936,6453210717410571008,21648805906143513656,43236925832599831296,6476293667224519424,20495882408955183104,21036317726931156992,20497008308794916864,22798347718447300608,40929253514161422336,43235096522569908224,22509097345545109504,19483698114570338304,21027589243085799424,8653223344314888960]

private def L13 : List ℕ := [9375526123842847113216,77917894047983230516224,186588817398426340686848,283350060515565186841600,283342529948456709504960,95613514272793667551168,115696825908810088446976,161132320469642672872952,189427325080244068294136,160002481313886496857592,227222403207715791019512,161722618258591628902336,57811554932100528848832,233776457096483536346616,240860876200511902564288,233776457105273237249528,240851940899146313211384,240851949893202968026616,234970045851126083338176,173602313514496078921664,230231516510009428524992,230231525513923033284544,283343106971055193848832,73225495605611018058752,233776457694617861856760,233766621241468659720696,240841240519330777022400,283344548399418047201784,29455396517184428031936,73218870564270379917816,146437604438286326579136,73237316465568426779128,234938273491247446360064,80277924370121127591936,153458480870682098924544,152287104161315635576768,184227635285099106238464,18824875288030378721280,97087956763362508533790,95021203105452151283192,95005059952587841740280,133406276680315205828544,173602313373207761006048,177144088091861933333504,170945982509994779635742,173602457488670714899936,171832578722906295501304,174192609045026944582136,240850356614220594409502,240850356614220595343582,227570001285659561954526,240850933074968602865694,233771841776583220370432,228755777685330542063646,159988898457416840223744,230821812035044850762232,162344043776918832782840,233789441563420284376073,255026690558029428322334,255027984642510808301504,255027264314876480614430,230231525373185536273888,230231525373185536438022,230231525369062367669728,227570008040237615287518,227575194508041019584542,233771858939959730764800,228452571847870134853112,238489613730263539614200,229641229418241043439552,169470247072401257930232,74381852231868425961472,226916864521858240499960,240860868548181549789952,227580371831476910672926,234956616547267730574558,227212013412200020201720,165542820163223837622208,234956616551682822638814,283344512335434775003561,283344512335434772906409,283344512334955617715625,283344512300250402914729,283344727700626086671104,283344404283955084919032,283344980604516434329630,283345017370739785961720,264678938704933634028318,283418299311731492259241,146464842349031418764792,90011321745598356258846,79996476547826047352862,80032946696787081134110,134039522209849606905336,28862504654869316509176,4650865360958815731712,227212013412201085559288,66681251098882212651512,4664988649390249607168,38907782050894439673856,42225170835125932494016,40088373670512339349504,71064344949740816315136,66403670464263975883000,42261935970890136161472,67067753004283342212126,146422869082311078032128,67054937137225756953630,46984302449361734864064,40121786445694824247296,74434357482483032896286,71100805986770891584286,40122366847096801619968,96129446646581992012289,95908085858228805156608,96129446681766362003977,95908085858503683190304,98641658341826083160064,95008803285554337913856,85577905377870329650176,40117925022405871034368,85582517055092664015872,78475624341022297817592,161501255068200103588550,161501255066001080325772,171813103791525547855910,161501256194083575459840,22678081369350790971392,161501327126687494772365,161501327126687494739597,161501327126687698204293,161501327125656939606724,161501363155484513776326,161501363155483708437190,171813234396120902130720,161501363155484784276100,161501363155484750721732,171813211877916611138569,171813211877908289639433,170264333892895640509472,170927659512208606886912,171813247906713632242688,192436985441285239177216,170929964233724549676992,170928236537010375359488,192446101043587963125952,192445776467757781848576,192445920582944842810112,192445920582944783962656,195978753403134484168896,190674888192263177101344,189126261987783493946560,190675032307450179215392,190675032448187684347904,189781942742198054780928,153140289246343958748192,158440112767148979404800,170916035571363373137856,157272355983130393735198,189722472844138248412896,189943833878576206452609,189722472844137233391328,189722470733350859837120,190974651858245833453760,152238684523773245525696,189796277711687426093766,189796277711687425037964,189791084504071662436352,189126279877937994891264,189353553636753736506177,189132339039946811903936,189353591882234916510529,189427342829664284712896,189787162426248592372480,156065808893761011331870,195979200807401348157472,189129312060244179825438,190675049598376497610752,190670437916781820509184,189422438138638346715136,194516446437938913460160,198571734780580318393088,190674883673313287986208,192446092124607337070592,161132321602706384092160,23563138105875451052032,161132319906142930083776,96277020599309102894360,41585997484399596536576,96277020669677842845924,41558327791322104594462,22668861859843523739678,22676216473608607629312,264605042559245764391046,264755751258541416370406,133149140848397854310400,28861064910363357846528,113895071660810007739392,26866397649801098313758,159380420043347844923392,83877453823872551976960]

private def L14 : List ℕ := [38392770298888319144034304,638308110392262296413896704,1247535923754043072589069312,1383275591280162037809806336,1528308911856104193807843328,2321139862190167355347172352,2398509933468961466906820544,2321170632497503276961333248,77087845875720640266240000,778490388075347121940185024,938124074837712943440722944,1426759150505285417781673920,1890826114030682084391501760,1873967283816654425567272440,1310607886206601545782902720,1388073533505517114255458240,609414293734752052625538048,1915017607681533721159647168,1973049597741733031523122176,1915017607690537634764406720,1973012999706924672279363520,2089103543380936493861969400,1973013018140184335385870272,1924742195652707108407737344,1915018199454243832404876792,1972975813988643329508875768,2321147537470918196679679480,236705040744495761477582784,599717514582082031860850168,1199440947402706993631436280,2398512589792191597362262784,1317653605988185743771795960,1326117268037264522867240990,1587058715329176571320840990,1299727547349954344883187742,1299727547349954352668750046,1310607886206601268748856800,1256163697092634703319633118,1299727553829367571274133534,1299727538703043060331835422,1274340103546867195838701048,1473764437503393496200907998,1383126315362383901867637760,1421800728564327907972062712,1293682910613774312154563064,1896581543725328219875947294,1867620429923235165895258142,1867620424020282691807735838,1859108362922740238808539640,1394902115242869123134496248,1915014952071101310992773150,1973049580142543091544595456,1973049598354819477930988553,1973049598354819545849256992,1973043402844854234217082910,1973042738761646816956095736,1973049598354678533482994720,1871493644381963163822197982,2089113543096520927497551902,1860640747599518174535905310,1915036506271636256700481472,1915017607546281709191540192,1915014952080670638788428574,1915017607546140971703184864,1973049597724569655012727808,1871493623728581497594055902,1886011061576802777633627640,1886011066188497557592972792,1890817558914443562616622302,1885962616427659972158710264,1885962624786340846248944120,1871474761939825008991800542,1973007633164401150587535864,384604248911322685846330872,1914961566195253875348577784,1859096553554517331956997624,1890817577359502085000793310,1890817577359502102155889886,1528233907174055430063922680,1924668381288936680934579704,1873924761516038933040045560,1528158356221106524243860984,1199547203818817009960337344,304658682069002667992023040,1864250993775876066774319608,1865462280779718671932715038,1361408690897098784950451200,1972968949203240105188121632,1857825628648138369627328544,1914958513444448012227592128,1914957628009299820454363072,1470964984528205264898100416,1865379866503350239444877312,2321147832762234327967870432,2321147537758585073088602048,2321148423922451872618147870,2322356758582271169607642592,2173668034527157831670430720,1473694970035871162463961024,327705072812148778986474688,1087088989189815243857358878,691661121099293550356955136,1087095848604393293350334494,628518869507763309308702720,769032364331257780683374592,1161535914892192581360156702,345906232524463356621593600,382231928718791842195419934,1274387282534018397774257656,1394963486127654610375810552,795106624843063429389091241,795106624879092226139620777,794199045610991293761978398,816274033184984940492731136,790897216438974787832512512,776002288935316642592726520,369798512196068676665875960,640593154709094849176411640,1421923447478958588212984321,1421924037775085606284212745,1421924037666893455952588326,1421924037775085606269532681,1421924037775085537564736009,1421924037775085537833204233,1421924037775050421912123913,1421924037739056809267345921,1421924037162594888730753601,1421924111562061901124516353,1421924332814798911257030144,1421924111562061832671410689,1421924332814797811745402624,1423132963486648823689358880,1423132963486085873735937792,1409838912261576974375322104,1973004959552778113251377400,2089027584610813866456232704,1973308739886404208946841001,1977841326157734925959578398,1974215434142888051471028472,1358871307092068490766860318,1973008279535946843620389662,1973005622879277496014867486,1973004959552778113342628088,1973006508426750661543860649,1973006508395225464150170025,1973006803470897113914559518,1973005254700683017817547000,1973005254556567830815432952,1973006804043417229461949470,1864208504234507530626340265,1885964151365483425706396702,1867554294629369776237023480,1870274376967214612713193694,1873901154534567100813149609,1873901154534567169801060777,1867554294620503314470637816,1870274375233891702673375262,1873901228321543395919791529,1870266112825869587378470942,1870266111096487330468200478,1890816876816946965313073920,1872389997477064030354518784,1256140061175503091135807518,1473765864361271249925980096,1383013495079013391040012288,1298163860226990424190615552,1312969577885576613213740032,1429026451956919219238706176,1915070763154389714433573062,1915070763154389712237822156,1915070763154424898536178884,1915070763154424898438628548,1914995279077675279051981957,1915070836977394806022307974,2089101484005395759300493342,2089106494858569080036514848,2089101480550008941047083038,2089101477779064832882274334,2089107677935441487861923776,2090315420534068521135365152,2108445766376945277753376704,2090315421290075118606605344,2089102658946019291152400414,2089101995619987256696209656,2089101995619986982892048632,2089102658369566235430371358,2089103840114100760867110942,2089405775952767965470655913,1885990429447235169805842945,1885990429447235169539504649,1885990429663407953543056414,1885990429330282312979034392,1885990428906803488616997176,1885990429411206441531564081,1885952945555191275035681080,1914995426534181336767890176,1885952945699306463111536696,1867856542045070077834551352,1885990429443013044888876545,1885990429443048229527271937,1915070726231310612674003136,1914995426534648903006830814,1885990503229989339995486729,1885990724050486268413984512,1864229765270629861121851817,1864229765270629860855514537,1857882905222055051786289400,1864230060454563836684009720,1871432267538768384764264384,1361402163922447951886835712,1924668381280767824886758400,1905325568163556032667156480,2040696925760397281057569792,1885954421727064107159624704,1283905207559566540312649208,1941579765950634356143004672,1859115418209586010872094432,1242652982972740411110879424,1865459919595349138146967582,1924687243422752401132819881,1992388852201510062906553088,1899303936127685186667269150,1860324346046813274123804384,1861231040411524452156970889,1860324346046813273050062560,1860324346046804752908689120,1860324346046945490464149216,1860324343885085453044813760,1861231038141710240027286337,1865476445674651092951396544,1860324343885222067364564672,1860315196461752714186202848,1860315196461744193038192352,1861533271866005690892292032,1859115420227339657374076640,1473845858808487911385595934,1247488686247258278142046208,2321147906585660739205214918,2321147906585658540181952140,2321450138040564327779447437,2167322428965268758262042662,2321147906585658539645081228,2321147906584569954414143110,2321147906621689466902820485,2321450138040564327244640909,2321450138040564327177533061,2321147906585166921045452422,2321148792461299632220299494,2321147906621233032708829892,2321147390076334987481814668,85542959731846734051823648,2321450138040072708642903693,2321450138040072708642879109,2321450138040072708645008013,2321450138040072707837604550,2321450138040072708913443461,1857858117821250504974668318,2321147980300614555658138245,2167322445379904237608915174,2321148790265652135869567008,2321147904965490756823707648,2321152626756635475470037760,92789730714576199427293184,2325989808797517945627897856,2321147463899551183944030081,2321147537614470159890648800,2325985306640172547813949470,2321752369495468947145823885,2321752369495468947145791117,545455767362234355086897950,19045246647579799751229440,945554153582749606071213560,738921670204483508501581022,1084263327312280030499949598,736198934119415247850717214,738921672510326517715176670,634662453122798864111743744,649071306518695616457371648,1112392090113705844459073566,236877673273601201547621120,735991684978205571095621662,719377879830972785192091584,1310627875559767011101881088,691671110360372146090295232,628529015231513030905940992,1112371738059481461253446656,234281869804948950517554680,328690321184091774234361856,327709573815560692934737920,314108492966647755506581504,318944196244543322252001280,19070079854128758375153664,382100615561769399448109086,314101409420301146605907968,382100606455385390125026496,318937112698196713351311360,556389227661295949724103454,549135670724662787480683945,542770215097688198777274616,784531475687770361044779526,384660364159232914783174656,1407341330089458264368742968,1407341330089458264368874008,1322791911097863995654492325,1322791837310887683632255142,1322791911097862895870267620,1322791615948903414256949282,1320676364700514208134749240,1323094215222851300599028768,1407341699024339739912536262,1407341696826578929868308480,1561933286060232277353398272,1576477881411200207357886976,1576477881411200198767956480,1576477881411200207232057856,1551060314364788688241950720,1549607441896009312254422304,1551118151872802119456548877,788460484493607433936345697]

private def L15 : List ℕ := [32801388647063840140834238893248,156923424819006255590195724288,25472012820726681742730926957970,127741074720517078080344039680,11647174745922540340034413535448,22825265533682913299192903574928,21006817449705882314037494228368,5418676475019762206489277834640,32964080289163370389288135107984,30461695586525115385120756727808,22025817149971444139736899002840,21788132662428651126956267151832,12838768177845194821040763774354,22026759149421287221342063764882,23007318882213822990095275376384,12914862823529080564902058008798,12763806021755864510856548212760,21598390815357316747657036546048,25452414884717088842896101884126,21787749381587089651604631216320,7290282334374699289637078273822,671102693957982830579282444288,2638671994249506387779214508336,22502657864622718296402747852080,25376591101536299310556231435568,20407499783844782887111146800432,3820401141334732524418960465920,25395183851738851899780081337474,2792874614466378559196894545026,2639374280835360056312051483778,30780222418167346288277187675266,26660357967425600733412935812226,7290279818865852497645416988888,7131898451669686475463069896478,33592799891977654037031811550430,2573913086002126789827520069632,26145463091871731192126612844766,595850725369198578745831686174,25590852331714374908760174060706,8082901188659677435334063833024,1338243596315708715083833297944,12360861668333802820068991847704,38029764645434941929433325486016,35501891085251088896236732923840,127691733399762211737396518946,20876625360677933698211301654528,27256093513053423639790881976512,1071243683888226501302382235422,16402558032098073614787526499832,3820401339203482315049442450936,7131284447175830561465138941150,32333461138410768444261309985536,1784189740116612475203204025374,7130596407865519088910191824094,6180004709085728509473896923934,6477306293971126567568888569336,8083146557896396441605482749432,155999490198372632879199125504,7130874497988673750652213280984,27256093529619518270533612346816,248868494057730113313725492736,20348041472177793634682956490016,20942252691034776166633999246752,20987474486753292797578391826432,12053844984575543351844350862752,22878390308014200546312225695136,33592763765880797610573193946528,560886464418550271591575594400,31770881088241881749270938661086,26067345723402084841715232277248,23213879580800509476761908560088,25749180781256968279755314970840,21601154397791382565859069486112,7130664265580266390391722738624,25452264973182169915785193049094,1377539692413956528497304487168,12776491573563442289959490503968,32326067276672421197399833824262,6102058073169565808006707384094,22193228083864234406622787407040,26067465630188071558670609435672,7706418757053911572152524686370,21947540733158375632745603140638,21789065065316733123491787050014,21898541246754818073718893415616,11389804960667800444452579843576,15229256622592241117287590682624,1908962476868310350711352995264,9508985109858103510028155823506,27256093513090208619129419802002,26067306921895300997761761240480,25591976934667397544205321629912,25522651385773051537633737532848,1069816020379963108413627940608,10894108172148740970013144891136,3820981491350180449584170164728,4755179310451836122402855838200,17765658221773866541398167093248,25590738654839086327094640338208,6814004033423135847924791083038,25709629562086057082879939824646,27256064496735183267046875161904,21241836144099631972805891350750,26030503857842656812488928224560,26066112163396495907506688845088,31730988047057440958311316442118,30661652656382009533382458041648,30899534824343758912776795730142,958189469028961111625265867776,12519426719603899020047885533214,21670198589736847337093125779678,23532215151326968818275375788254,11886084936467234225385900486878,11133607177099286827698118847494,34543501681967590229142801638816,30780482212262047744579705390512,27919387586515016289090533428992,20625860751690129360433004570016,10170528589190191225199726388640,10484965359168677815024103941536,10489917119325387412977322422302,11747664199239765695076814155992,25403857091959474341242693501144,5789887373251749767435799192992,6577371376279252482749511102680,6536330532297803643853135262208,1705270980223684380611200823518,32325162842533025160051713749760,10307429950990390423562733372848,21314236298086150041919146790686,10189516159887274710943769249072,10783727378744257242894812005808,20330718543861470693659045487920,21670817462604269160274860281054,10251421322108032605038540767448,21581743737886528336948284633856,35969818862175373023460269866944,21471303569090815572113453220344,3013467956101846306720662503712,3337845398582821196763335507992,495497916195387331175456522528,20777905101995418525864358404384,23145179819510193898708495768768,970576446852812067943177340192,21272793091133048576288797836576,2855030671654976561943209395488,3525994172947652670904143529248,21393925040929348188655698067392,20779761709822891692619413415200,22502964603441762863795633626616,843155799979087938419196781602,15230223822838687730932855570432,12053948047827271118610879496664,13153219455766178178498870791448,28523534993909183185295648374720,22342699944975089773212949290488,22263173079783189370683772912088,376426109850754875154773385378,6179889014020617603847424123042,8556733889448543228054249480354,11736503489299042080349493775622,11095129637771765081677235299490,6180507682103809391014370741528,32967175164223005859017936210974,6062589057658597335413724171544,4755662800454197066870607289848,14182931571265002512812098166264,8953527126171880076461641818616,3496189299783694143580440988934,3644756609764290857305981193246,8081740525416386016569818890176,38029764645437499168545921142558,25995816053656569703857527567134,12954767028289477865979955888064,8083146482311143546791724326392,39930998441768403239189845884864,24721047298224472074374419975390,13152817999751940281811180437440,13628133760779876808994895413184,39297313713592331808982917184512,38029527378345155795095800249344,30424833007354528723877796741120,35494816438247803639727160000512,38029808153694441097651841630208,631426507881419660838819594240]

private def L16 : List ℕ := [706381263253637892191095444045077088,875090346318095165933692976604186126,875090346337286937359288478712992357,875130912375241918769076925562700141,875090347556636786402142781273622285,875090347555712461201495430211619365,218833300429661669380701018171462189,883042012838891635870994778008341798,219442047541373939044659294794760557,884056054098505456129513847143092909,884177741129393602286413719821952613,219482615755396391556020686430815765,885313553599780463052634704640825005,220780688983546407166161386686662309,885313671204237745876136410474623936,885313672441978265141586714566080384,719200737479087789224034593222702016,719200737479086608632413875811399552,843856425665605331729250920987633536,885313670895348925747937443940936448,886165518796447093546464846032492205]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d0_0 : List (ℕ × List ℕ × List ℕ) := [
(0,[],[0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b0_0 : OK 0 L1 (d0_0.map (fun x => x.1)) := bat_ok (by decide) d0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step0 : OK 0 L1 L0 := by
  have e : L0 = d0_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b0_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d1_0 : List (ℕ × List ℕ × List ℕ) := [
(0,[],[4294967297])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b1_0 : OK 1 L2 (d1_0.map (fun x => x.1)) := bat_ok (by decide) d1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step1 : OK 1 L2 L1 := by
  have e : L1 = d1_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b1_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d2_0 : List (ℕ × List ℕ × List ℕ) := [
(1,[],[77309411329,141733920770])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b2_0 : OK 2 L3 (d2_0.map (fun x => x.1)) := bat_ok (by decide) d2_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step2 : OK 2 L3 L2 := by
  have e : L2 = d2_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b2_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d3_0 : List (ℕ × List ℕ × List ℕ) := [
(6,[],[1314259992579,3440268869636])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b3_0 : OK 3 L4 (d3_0.map (fun x => x.1)) := bat_ok (by decide) d3_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step3 : OK 3 L4 L3 := by
  have e : L3 = d3_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b3_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d4_0 : List (ℕ × List ℕ × List ℕ) := [
(30,[],[36571646525443,73809013047301,73809012981772]),
(56,[],[73809013112840])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b4_0 : OK 4 L5 (d4_0.map (fun x => x.1)) := bat_ok (by decide) d4_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step4 : OK 4 L5 L4 := by
  have e : L4 = d4_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b4_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d5_0 : List (ℕ × List ℕ × List ℕ) := [
(504,[],[586327460413447,0x5410320010009,0x5432100020018]),
(425,[],[867669293203461,340032560889862,654488591466506,0x5231400010011,0x5413200010018]),
(960,[],[0x5432100030010])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b5_0 : OK 5 L6 (d5_0.map (fun x => x.1)) := bat_ok (by decide) d5_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step5 : OK 5 L6 L5 := by
  have e : L5 = d5_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b5_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d6_0 : List (ℕ × List ℕ × List ℕ) := [
(7672,[],[0x32165400000007,0x32610540010009,4580781531922443,0x63210450010019,0x65432100000038]),
(11744,[],[0x65413200020018,0x56143200020024,0x65432100030030]),
(16320,[],[0x65210430030011,0x65432100040030]),
(31744,[],[0x65432100050020])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b6_0 : OK 6 L7 (d6_0.map (fun x => x.1)) := bat_ok (by decide) d6_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step6 : OK 6 L7 L6 := by
  have e : L6 = d6_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b6_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d7_0 : List (ℕ × List ℕ × List ℕ) := [
(507840,[],[0x32176540000000f,0x437210650010011,0x547321060020013,0x743210560010031,0x765432100030070]),
(651294,[],[0x176325400020013,0x765432100040015,0x71654320002001c,0x761543200050060]),
(933056,[],[0x765432100060030,0x567214300060060]),
(769536,[],[0x567421030060030,0x654721030060048,0x765432100070060]),
(1047552,[],[0x763210540070021,0x765432100080060]),
(2064384,[],[0x765432100090040])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b7_0 : OK 7 L8 (d7_0.map (fun x => x.1)) := bat_ok (by decide) d7_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step7 : OK 7 L8 L7 := by
  have e : L7 = d7_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b7_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d8_0 : List (ℕ × List ℕ × List ℕ) := [
(31965120,[],[0x432187650000000f,0x5438210760010011,0x2108654370020013,0x2106854370010017,0x6543210870020031,0x5432761080070033,0x8543210670010071,0x87654321000000f0]),
(83624440,[],[0x8765410320030029,0x8476521030040038,0x87465210300500c0]),
(159498176,[],[0x8765432100060015,0x187654320007004c,0x6845721030030054,0x7865432100040070,0x8176325400070083,0x8645107230030091,0x87652143000400b0]),
(66059264,[],[0x5483210760080021,0x6582104370040023,0x8543210670080061,0x87654321000900e0]),
(81528233,[],[0x5847302610060015,0x2874365010060025,0x1687245300030026,0x735286410003002a,0x8276543010060031,0x2360875410060034,0x6184572300030038,0x6573182400030045,0x7861354200030046,0x405378621006004a,0x45863721006008a,0x5678231400030091,0x8765413200030098,0x84127635000300c1,0x76234805100600c2,0x67280345100600c8]),
(33141504,[],[0x87654321000a00c0]),
(118463488,[],[0x87654321000b0060,0x87621543000c00c0]),
(99598336,[],[0x67853210400b0060,0x76583210400b0090,0x87654321000d00c0]),
(134184960,[],[0x87432106500d0041,0x87654321000e00c0]),
(266338304,[],[0x87654321000f0080])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b8_0 : OK 8 L9 (d8_0.map (fun x => x.1)) := bat_ok (by decide) d8_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step8 : OK 8 L9 L8 := by
  have e : L8 = d8_0.map (fun x => x.1) := by decide +kernel
  rw [e]
  exact b8_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d9_0 : List (ℕ × List ℕ × List ℕ) := [
(8387558400,[],[0x4321987650000001f,0x65493210870010021,0x54392107680020023,0x54387621090020027,0x76543210980030061,0x87652104390090063,0x965432107800100e1,0x987654321000401e0]),
(19310583288,[],[0x79821054360020047,0x98732610540050049,0x7893245106008004b,0x87951032460080059,0x97854321060020078,0x98754321060060180]),
(60180110840,[],[0x98765410320070029,0x987632105400800a1,0x498765210300900e0,0x89327610540080109,0x94658721030090118]),
(20367683040,[],[0x987654321000a0025,0x987654132000b0058,0x543961028700a0061,0x987654310200c0064,0x918765432000d0070,0x987654310200e0098,0x987563210400c0118,0x654791832000d0124,0x987654321000f0130,0x593748610200b0184,0x543698710200e0188,0x632598710400c0190]),
(36290165760,[],[0x976582104300c0029,0x987610325400d00a1,0x987621543001000e0,0x94876521030110118,0x975683210400f0128,0x98765432100120160]),
(8573393920,[],[0x98762154300130180]),
(40815776777,[],[0x784193625000e0015,0x784539261000e002a,0x9876543210014004c,0x28457193600140052,0x193850746200a0091,0x154796328000e0098,0x193605478200a00a8,0x796328415000c00c1,0x796582143000c00e0,0x913874506200a0105,0x514732968000e0106,0x913647058200a0122,0x976341285000c0141,0x976514823000c0160]),
(4154330304,[],[0x1987654320015000f,0x596471032800e0051,0x547963210800e0054,0x96587432100110130,0x547961032800b0150,0x987652143001101c0]),
(21441298368,[],[0x987652104300f0051,0x95876321040120070,0x98576321040160180]),
(17045618688,[],[0x65943210870170041,0x76932105480120043,0x965432107801700c1,0x987654321001801c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b9_0 : OK 9 L10 (d9_0.map (fun x => x.1)) := bat_ok (by decide) d9_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d9_1 : List (ℕ × List ℕ × List ℕ) := [
(8538316800,[],[0x98765432100190180]),
(30197383168,[],[0x987654321001a00c0,0x987653210401b0180]),
(19192872960,[],[0x987321654001b00c0,0x789654321001b0180]),
(25634537472,[],[0x789643210501a00c0,0x876943210501a0120,0x987654321001c0180]),
(34357641216,[],[0x985432107601c0081,0x987654321001d0180]),
(68451041280,[4332943461],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b9_1 : OK 9 L10 (d9_1.map (fun x => x.1)) := bat_ok (by decide) d9_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step9 : OK 9 L10 L9 := by
  have e : L9 = d9_0.map (fun x => x.1) ++ (d9_1.map (fun x => x.1)) := by decide +kernel
  rw [e]
  exact (ok_append b9_0 b9_1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d10_0 : List (ℕ × List ℕ × List ℕ) := [
(2138691337216,[],[0x54321a98760000001f,0x7654a3210980010021,0x3210a6548790020023,0x3210987654a0020027,0x32108a76549001002f,0x654873210a90020061,0x5439821076a0030063,0x5437698210a00b0067,0x8765432109a00200e1,0x9821054376a00b00e3,0xa765432108900101e1,0xa987654321000003e0]),
(9891310190528,[],[0xa98437210650040091,0x87632a105490070093,0xa896432105700a00b1,0xa896543210700f00f0,0xa98654321070050300]),
(18124881272312,[],[0xa98732610540060049,0x7a9821054360030107,0xa95432810760070109,0xa9543287106008010b,0x9a1083254670070119,0xa92187654300090138,0xa987436210500a0248,0xa798543210600b02c0]),
(30799242444736,[],[0xa987652104300c0051,0x576a432108900a0141,0x5a98763210400d01c0,0x75436a2108900a0211,0xa576983210400d0230]),
(4346372653056,[],[0x765a432109800e0041,0x654a321087900f0043,0x876a54321090090047,0x876543210a901000c1,0x9876321054a00d00c3,0xa765432108900e01c1,0xa987654321001103c0]),
(11256069746718,[],[0xa98765432100120015,0x765a98432100120085,0x8a9564103270060093,0xa98310472650120095,0xa8965432107006009c,0xa987615432001300e0,0xa98765321040140160,0x9a8675103240140260,0x761a98543200130310,0x765a98321040140320,0x6759a8103240140340]),
(13741747871224,[],[0x761054a329801300c9,0xa92187654300150300]),
(30799233789408,[],[0xa98765413200160058,0xa98765432100170061,0xa98765432010170091,0xa978561432001600a4,0xa98765431020180148,0xa97856341020180184,0x147586a932001601c0,0x9a6587431020180218,0x9a5678341020180224,0x418675a93200160230]),
(30793915822110,[],[0xa98742651030180064,0xa98765104320190091,0xa987615432001a0160,0x27498a106530180181,0x4769a8103250140190,0x17698a3254001a01c0,0xa97186543200080213,0xa987654321001b0215,0x95a67832104008021c,0x57698a431020190224,0x89a764321050140260])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b10_0 : OK 10 L11 (d10_0.map (fun x => x.1)) := bat_ok (by decide) d10_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d10_1 : List (ℕ × List ℕ × List ℕ) := [
(8254723955712,[],[0x932a65410780080039,0x4a98765210301c0078,0x769104532a80140089,0x475861032a901600a1,0x7693210548a01a0281,0xa987621543001d0380]),
(10368068532745,[],[0xa987654321001e004a,0xa987654321001f00c2,0xa127436589001e00e0,0x789a436512001e0221,0xa98761543200200248,0xa23754618900200260,0x789a436512001f0301,0x721a654398001e0308]),
(10780375137472,[],[0xa987654321002100b0,0x25a4761039801e00c1,0x654a723910801e00c4,0xa198765432002200e0,0xa98765321040230130,0xa98765321040240230,0x59786a214300210260,0xa98765321040250310,0x59786a103240230320]),
(10161901776416,[],[0x84956a371020230034,0x25a4769810301e00b0,0xa986745132002400c8,0xa198765432002600e0,0xa98765431020270150,0xa23578961040200224,0x7658a1943200260248,0xa98765432100280260,0x6a3584971020230304,0x769425a810301e0308]),
(20621042892800,[],[0x2a47631058901e0061,0xa274365810901e0094,0xa98763541020220160,0x657a98431020200184,0xa98765321040260190,0xa987654321002901c0,0x56a789104320200241,0x9a7856103240260260,0x9a7836105420220290,0x9a78562143002902c0]),
(10154393845504,[],[0xa38765941020270058,0xa987651432002300b0,0x83a6594710202500c4,0x28a4763910501e00e0,0x789a65413200230130,0xa38762941050270214,0xa987654321002a0260,0x6a3859741020250308,0x4a82769310501e0320]),
(10436788076032,[],[0x789a54610230200049,0x59786a4210302100b0,0x546a789102302000c1,0xa987654210302800c8,0x94a7856210302900e0,0xa987654210302a0130,0xa98674321050280230,0x856794a21030290248,0xa987654321002b0260,0x6a4859721030210308,0x6547a98210302a0310,0x7436a9821050280320]),
(21442489974784,[],[0xa98732610450260049,0xa98743621050290148,0xa987654321002c01c0,0x9a8721043650290241,0x9a87321654002c02c0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b10_1 : OK 10 L11 (d10_1.map (fun x => x.1)) := bat_ok (by decide) d10_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d10_2 : List (ℕ × List ℕ × List ℕ) := [
(2158169448448,[],[0x658a732104902300a1,0x6a75843210902a00a8,0xa987621543002d0260,0x658a743210902102a0,0xa987654321002e0380]),
(18635997282304,[],[0xa87693210540280051,0x9a7843210560290141,0x9a87653210402c01c0,0xa598763210402e0230,0xa867943210502b0250,0xa987654321002f02c0]),
(4382864965632,[4331963991],[]),
(20894021124300,[],[0x8315a9472600270025,0x8351a974620027002a,0x349a87561200270054,0x34a987652100270098,0x1a3276589400270130,0x8a4739152600270141,0x8a7439516200270182,0xa59381427600270203,0xa1938576420027020c,0xa876159342002702c0]),
(16557124488414,[],[0x3210a9876540300015,0x6543a98721001c003c,0x32a910658740300045,0x1096345a7280190055,0x106a32985470080074,0x65a9432187001c00c3,0x10326a5498700800d1,0x21a9876543001c00f0,0xa93265108740300111,0x96105a347280190115,0x6a109832547008011c,0x6a9810543270080143,0xa96532871040300144,0x965a10723480190145,0x65a987321040300150,0x5a9672103480190151,0x5a7296341080190154,0xa965214387001c0303,0x3210546a9870080305,0xa921658743001c030c]),
(4393783492608,[],[0xa98765321040310300]),
(10986527390720,[],[0xa987632105402b00a1,0xa698743210502f00e0,0xa96874321050320300]),
(8761731186688,[],[0x76a543210980330081,0x87a4321065902f0083,0xa76543210890330181,0xa98765432100340380]),
(4384995409920,[4332939381],[]),
(15427319103488,[8912938853],[]),
(16526797176832,[4332939893,21577025586],[]),
(13159645577216,[8866981716,8865933396],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b10_2 : OK 10 L11 (d10_2.map (fun x => x.1)) := bat_ok (by decide) d10_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d10_3 : List (ℕ × List ℕ × List ℕ) := [
(17591917608960,[13423114341],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b10_3 : OK 10 L11 (d10_3.map (fun x => x.1)) := bat_ok (by decide) d10_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step10 : OK 10 L11 L10 := by
  have e : L10 = d10_0.map (fun x => x.1) ++ (d10_1.map (fun x => x.1) ++ (d10_2.map (fun x => x.1) ++ (d10_3.map (fun x => x.1)))) := by decide +kernel
  rw [e]
  exact (ok_append b10_0 (ok_append b10_1 (ok_append b10_2 b10_3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_0 : List (ℕ × List ℕ × List ℕ) := [
(2220961814249472,[],[0x54321ba98760000003f,0x8765b43210a90010041,0x7654b321098a0020043,0x3210b987654a0030047,0x7654a983210b002004f,0x7659843210ba00400c1,0x654a9321087b00500c3,0x543a9876210b01200c7,0x9876543210ab00401c1,0xa9654321087b00e01c3,0xb8765432109a00103c1,0xba987654321000607c0]),
(9569049728499648,[],[0x9ba321076548002010f,0xba95438210760070111,0x897210b4365a00a0113,0x9ba54367210800d0117,0x9874365210ba00a0131,0xa9832761054b0130133,0xb9a72105436800d0171,0xb9a76543210800201f0,0xba97654321080080600]),
(21981440520994752,[],[0xba98437210650090091,0xba654392108700a0211,0xba765493210800b0213,0xba659432108700c0231,0x8ba9654321070050270,0xba985432107600d0481,0xb8a96543210700e0580]),
(33777480239947256,[],[0xb54a9328107600f0049,0xb549a326710800f004b,0xa54b6810329702c0059,0xba954107328600f0109,0xab654329810702c010b,0xb9a54710326800f0119,0xba98732610540100149,0xab765210439800c01c1,0xa65b7439210800c0348,0x7ba98543210601103c0,0xb21a987654300120407,0xb765432a10980130409,0xb765432a9108014040b,0xb547691032a80140419,0xba92154387600120438]),
(11533335893115384,[],[0xba98765410320150029,0x876ba95410320150109,0xba94325810760150129,0xb9a76543210803f0138,0xba987465210301601c0,0xba987643210501702c0,0xba987643210501804c0,0x874ba96521030160620,0x876ba94321050170640,0x876ba94321050180680]),
(14072649324412864,[],[0x874365b210a90160191,0xba65987321040190600]),
(19272260272123934,[],[0xba987654321001a0085,0xba987615432001b00e0,0xba987654310201c0124,0x8ba9564103270100213,0xba987654321001d0215,0xba918765432001e021c,0xba987653210401f0260,0xba987653210402004c0,0x7568b9a3210401f0510,0x7168b9a5432001b0580]),
(22631278863987486,[],[0xba98710654320210045,0xba98732651040220047,0xba967321084502f004d,0x57401923a86b01d0055,0xba764983210501f0190,0xba98710654320230205,0xab786541032900f0243,0xba53210694870210245,0xba9861054327031024c,0xba98176543200240380,0xba9187654320025044c,0xba98765431020260454,0xb598a32107640140470,0xba98765321040270510,0xba98754321060280580])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_0 : OK 11 L12 (d11_0.map (fun x => x.1)) := bat_ok (by decide) d11_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_1 : List (ℕ × List ℕ × List ℕ) := [
(22631312284300062,[],[0xba98765432100290015,0xba98756401230290095,0xba987326510402a00c4,0xa986b325410705d00cc,0xba987654310202b00d4,0xa879b103254601400f0,0xab45978321060100113,0xa59b7201864305c0115,0xab896325410701e024c,0x7ba9854321060140283,0x97b8a106532402a0284,0x97b8a104365202b0285,0x8ba69105432705d028c,0xba987543210602c02c0,0xba584326910702202c4,0xba981765432002d0303,0x7948510b32a60260305,0xba987216543002e030c,0x97ab5641820305c0415,0xb9684103275a0100431,0x97b8a436521002e044c,0x457892ab31060260454,0xa78b9543210602d0470,0xba987321065402f0501,0x6ab79105432805d0503,0xba94710568230210505,0xba9387654102025050c,0x97b8a651032402f0510,0xba98765104320300511,0x97b4a82561030210514,0xb967a325410805d0530]),
(19985221428412416,[],[0xba54932810760310049,0x8654b329710a01e004b,0x8654a932107b01e0059,0xab932547106802800c9,0xab54387621090120238,0xba65943821070320248,0xba659843210702e0258,0xab943657210804002c8,0xba987654321003303c0,0xba54321087690120407,0xab65921043870320441,0xab659210843702e0443,0xba943210657804004c1,0xab987321654003305c0]),
(19413001041052152,[],[0xba987432106502000c1,0xba98765421030340128,0xba65324910870260229,0xab849765210302e0238,0xba65943210870270241,0xb9a78543210601802c0,0xba987465210303504c0,0xba98765421030360508,0x857ab94321060170520,0xb4a9876521030370580]),
(7018799047908856,[],[0x9ba76210543801100c7,0xb3254109768a01400c9,0x7681054b329a01b0109,0x87a5643b21090170148,0xba94365821070370508,0xba92187654300380700]),
(31531800667602432,[],[0xba987654210303900b0,0xba987654103203a00c1,0xba987654102303a0121,0xba89674521030390148,0x394b5786210a0360290,0x39b47568210a0360308,0x458697ba21030390380,0x93574b86210a0360430,0x9375b468210a0360448,0x549786ba21030390460]),
(8448595571736576,[],[0x7659a432108b02e0071,0x5ba98763210403b00f0,0x78b4356210a90180111,0x5869743210ba0390141,0x87b65432109a0350501,0xba987653210403c0700]),
(10130900204387328,[],[0xba954832107603d0121,0x98743b21065a0400123,0xb9a7543210680410161,0xb9a76543210804601e0,0xba976543210803e0600])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_1 : OK 11 L12 (d11_1.map (fun x => x.1)) := bat_ok (by decide) d11_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_2 : List (ℕ × List ℕ × List ℕ) := [
(18568582670041024,[],[0xba984372106503f0091,0xba65439210870400211,0xba76549321080250213,0xab43965210780320231,0xab65987321040330270,0xba98547321060410490,0xb8a9654321070420580]),
(31531802848918528,[],[0xba987632105404300a1,0x687b5432109a0410281,0x6ba9874321050440380,0x86547b32109a0410421,0xb687a94321050440460]),
(4477176986468352,[],[0x876b543210a90450081,0x765b4321098a0460083,0x987a3210654b0330087,0x9876543210ba0470181,0xa9874321065b0440183,0xb8765432109a0450381,0xba98765432100480780]),
(11498151518930345,[],[0xba9876543210049002a,0xba987654321004a0034,0xba987654321004b010a,0xba987654321004c0115,0x9ba67521430801a0125,0xb9a76543210801a0131,0x957041863ab201d0145,0x5974013a86b201d0191,0x8ab74156923002b01c1,0x4218765b3a9004b0601,0x4218765b3a900490620]),
(11710899185890048,[],[0x8ab74569210302b0017,0x876425b3a1090490114,0xba987654321004d01c0,0xba987543210604e02c0,0xab978325410604e04c0,0xba198765432004f0603,0xba98754321060500640,0xab97832541060500680]),
(11384077214941214,[21585144641],[0xba987165432004e01c0,0xba98765321040510450,0x871ba96543200500620,0xba98765321040520680]),
(2247897955172352,[4331963991],[]),
(31531802009943232,[],[0xba987654321005300b0,0xba987654310205400c4,0xba98765421030540124,0xba98765321040550290,0x1ba9876543200560380,0xab76985321040550430,0x638a79b541020560460]),
(31531800394906113,[],[0xba987651432005400b0,0xba986732451005400c2,0xba89762341500540121,0xba89671542300540148,0x158697ba42300540380,0x519786ba43200540460]),
(31532074471632640,[],[0xba987651432005500b0,0xba98765413200570290,0xba98765431020580308,0x156879ab43200550380,0x456879ab31020580430,0xa6b74382910502b044c])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_2 : OK 11 L12 (d11_2.map (fun x => x.1)) := bat_ok (by decide) d11_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_3 : List (ℕ × List ℕ × List ℕ) := [
(31527625240449272,[],[0xba98765413200590128,0x38a56479210b0580308,0x1496587ab3200590380,0x259b6a8471030300407,0xba987654321005a0415,0x8654932107ab05a0445,0xba18976543200220454]),
(31528722519143168,[8870250851],[0xba985763210405700d0,0x587ab10324960520301,0x48a56327910b0550304,0x1ba98765432005b0380,0x865497a3210b0590450]),
(31564248926389673,[],[0xba987654321005c0015,0x97b2a564183005c0025,0x25a7b908614305a0035,0x63a9b80275410290055,0x9b7368a1452005c008a,0xb9a15273468005c00c8,0xa2b69754801305a00ca,0x9a7458b0123601d00d1,0x6a3405b7289102900d8,0x89b3a67502410290115,0xab542198376005c0124,0xba987621450305a0125,0x360254a97b810290126,0x795184a30b2601d012a,0x1047853a92b601d0131,0x987524b30a610290134,0x789a1b4365200260138,0xa6b789342051029018a,0x6a3425b781900260191,0x253b6a4918700260198,0x836b7945a12005c020a,0xab65308249710290225,0xab987521430601d0226,0x3068ab579421029022a,0x542a3681b7900260245,0xab65321849700260246,0x9786ba203451029024a,0x5029ab16748305a028a,0x847b9156a23002602c1,0x140b3289a57601d02c2,0x8b9472a0563102902c8,0x2159ab46738005c0302,0x845a7912b03601d0305,0x540a3628b7910290306,0x7692ba80541305a030a,0x431a2589b67005c0320,0x2743509a68b10290321,0x8645107a29b305a0322,0x796184b50a2305a0324,0x5049273b86a10290328,0x1b9478a256300260381,0x247b9856a0310290382,0x8543107b29a601d0388,0x52a7b918643005c0411,0x97b5a261084305a0415,0xba82976543010290425,0x4581792ab3600260426,0x4856237ba910026042a,0x729a8b4365010290431,0x4812035ab79601d0434,0x917584b32a600260438,0x578041923ab601d0445,0xba18976543200260446,0x4189570ba32601d044a,0x142b5a37986005c0450,0x687a9b45210305a0451,0x4528790ab3610290454,0x4256037ba9810290458,0xb8a063945721029048a,0x53b6a4982710290491,0x587b9a43210601d0498,0x5a2314b6897005c04c0,0x35742689ab102904c1,0x792045863ba102904c2,0x51648297ab305a04c8,0x678041925ba305a04d0]),
(3631076818575360,[],[0x54ba3298107605d0089,0x54b63289710a05d008b,0x43ba9876210505e00a8,0x109a5674328b02f00a9,0x32a9547610b802d00e1,0xba987621543005f01e0,0xa932765410b802d0219,0xba549832107605d0221,0xb6548932710a05d0223,0xba437698210505e0228,0x9a107456328b02f0229,0xba98543210760600281,0xab895432710606d0283,0x567b32a9104802a0289,0x7b56a932104802a02a1,0xb7456a83210903402a8,0xa9657b43210802e03a0,0x98ba2176543005f0618,0x65a9437b210802e0688,0xba987654321003b0780]),
(7006036403421184,[13438911591],[0x5869743b210a0530148])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_3 : OK 11 L12 (d11_3.map (fun x => x.1)) := bat_ok (by decide) d11_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_4 : List (ℕ × List ℕ × List ℕ) := [
(10586102338306246,[4335315860,25931368227,17357284705],[0xba98765431020610184,0xb1a98765432006201c0,0xba19876543200630610]),
(10586102606741638,[],[0xba98765431200610094,0x7658ba9432100610184,0x91583a72b46006101c0,0x3a789152b6400610490,0x36b852917a4006104c0]),
(9987972266728480,[8913528656,9019873076,9020065616,8912938901],[0x3a78952b61040610188,0x8b63952a71040610604]),
(11008312414804992,[13439293604,8919496784,8869075124],[0xba98764321050640460,0xba987621543006504c0,0xba98764321050660620,0xba98764321050670640]),
(21956109978173440,[17986971941,8861890404,27113507363,8863841094],[0xba987543210606804c0]),
(10582800315960320,[8953481219],[0xb1a9876543200690190,0xba987615432006a0260,0xba987653210406b0430,0x6a897b52143006704c0,0x8b4a967103250620640]),
(10023148897422336,[],[0xba98765432100640160,0x47b96a8321050630190,0xb1a98765432006801c0,0xba987643210506b0250,0xa6b7891325400680460,0x95b678a2143006404c0,0xb84a697103250630620]),
(10024248408525824,[],[0xba98765432100660160,0xba987643210506b0250,0x856b79a3210406b0380,0xb84a695103270630460,0x6a897b52143006604c0,0xa7b6983105420690620]),
(20689742059290624,[8948791104,18109015328],[0x9a67b583210406a00d0,0xba89673541020680320,0xab89376105420680520]),
(10260919567897088,[],[0x85ab7619432006b0068,0x816b7a54932006b0144,0xba978461532006b0190,0x89a7b645132006b02a0,0x7a5b8164932006b0414,0xba987654321006c04c0,0x761b85a9432006b0608]),
(10410178338603520,[8919542020,8915625220],[0x95b76a8421030640190,0xba987654210306c02a0]),
(21113328947429376,[8913972084,8913320709,13438859094,13438974789,8913320784],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_4 : OK 11 L12 (d11_4.map (fun x => x.1)) := bat_ok (by decide) d11_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d11_5 : List (ℕ × List ℕ × List ℕ) := [
(10406332178882560,[8909007190,8909068870],[0xb49876a5210306c00b0,0x6a897b4521030670160,0x94b76a5821030660188,0x98a67b5421030670260,0xb49873a5210606c0428,0x7b496a8521030660610]),
(10691655463059456,[8912939350,13438850470,8912935510,13438855525,8912935525,8912939365],[]),
(21956113333223424,[13438842294,13438839669],[]),
(2233724458729472,[4331972185,17270145831],[0x769b8210435a0670141,0x7b869435210a0670148,0x769b8543210a0650540]),
(2230896041656320,[13438838661,8912926821,8912930391],[]),
(19111745471643648,[13438854773,13438843493,8912927318],[]),
(3806261126643742,[],[0xba987615432006d02a0,0xa7b8596321040510340,0xb8a75961032405104c0,0xab897165432006d0510]),
(4502504173731840,[21582943016],[]),
(4501408990625792,[8912938853],[]),
(11254601156100096,[13438855525,8869079380],[]),
(8989606800261120,[18002313846],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b11_5 : OK 11 L12 (d11_5.map (fun x => x.1)) := bat_ok (by decide) d11_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step11 : OK 11 L12 L11 := by
  have e : L11 = d11_0.map (fun x => x.1) ++ (d11_1.map (fun x => x.1) ++ (d11_2.map (fun x => x.1) ++ (d11_3.map (fun x => x.1) ++ (d11_4.map (fun x => x.1) ++ (d11_5.map (fun x => x.1)))))) := by decide +kernel
  rw [e]
  exact (ok_append b11_0 (ok_append b11_1 (ok_append b11_2 (ok_append b11_3 (ok_append b11_4 b11_5)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_0 : List (ℕ × List ℕ × List ℕ) := [
(2272035174008979456,[],[0x654321cba9870000003f,0x98765c43210ba0010041,0x43210c8765a9b0020043,0x43210ca98765b0030047,0x43210ba98765c002004f,0x43210ac98765b001005f,0x8765a943210cb00200c1,0x7654ba321098c00400c3,0x3210ba987654c01200c7,0x765498ba3210c00c00cf,0xa9876543210cb00301c1,0x9876543210bac01201c3,0xba9543876210c06201c7,0xa9876543210bc00203c1,0xba3210765498c00c03c3,0xc9876543210ab00107c1,0xcba98765432100000fc0]),
(19598539686797114368,[],[0xcba65493210870050221,0xa98543c21076b0080223,0x9a8210c76543b0100227,0xa9854763210cb0140261,0xba9438721065c01d0263,0xcab865432107900b02e1,0xcab876543210902203e0,0xcba87654321090060c00]),
(37460958257598676928,[],[0xcba95438210760070111,0x9cba321076548004040f,0xcb76543a210980080411,0xcb87210a654390090413,0x9876210ca543b0110417,0xcb876543210a900a0431,0xba1054983276c01e0433,0xbc7692105438a0100471,0xcba976543210802304f0,0xcba965483210700b0910,0xc9ba76543210800c0b00]),
(69179231960935415744,[],[0xcb65a4392108700d0091,0xcb76a5493210800e0093,0xcb65a9432108700f00b1,0xcba654392107800f0191,0xcb76a543210980100481,0xbc8792104365a00a0483,0xcba76543210980110581,0xbc9876543210a0120780,0xbc54376a210980100811,0xcb2108794365a00a0813,0xbc543a76210980110831,0xcb6549873210a0120870]),
(44990962416122592256,[],[0xcba95483210760130121,0xcb7654a3210980140421,0xa94365c21087b00a0423,0xcb76a543210980150461,0x9cba76543210801604e0,0x978c6543210ab00b0901,0xc9ba7654321080170b00]),
(69175819103084462016,[],[0xc65ba439210870180091,0x810a932c7654b00e0093,0xb65c7a432109804300b1,0xcba65439210870190211,0xcba765493210801a0213,0xcab65943210780190231,0xcba984372106501b0291,0x89b76210543ac0110381,0xb76c854a321090150690,0x8cba96543210701c0780,0xc876543b210a901d0811,0xc987654b3210a01e0813,0xc8765b43210a901f0831,0xcba65987321040200870]),
(4580134398394892288,[],[0x9876c543210ba0210081,0x8765c43210a9b0220083,0x7654c3210a98b0230087,0x7654ba983210c023008f,0x876a9543210cb0240181,0x765ba4321098c0160183,0x987ba3210654c0200187,0xa9876543210bc0240381,0xba7654321098c0170383,0xc9876543210ab0210781,0xcba98765432100250f80])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_0 : OK 12 L13 (d12_0.map (fun x => x.1)) := bat_ok (by decide) d12_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_1 : List (ℕ × List ℕ × List ℕ) := [
(23339628011227979256,[],[0xcba98732610540260049,0x987cba32610540260209,0xacb78621054390070247,0xcba65432910870260249,0x9a856410c732b033024b,0xa9865473210cb0330259,0xcab87654321090070278,0xcba98754321060270380,0xcba98754321060280580,0xbca89721054360280980,0x987cba54321060270c40,0x987cba54321060280c80,0x897bca21054360280d00]),
(28246013912946294720,[],[0x9876543c210ba0270311,0x9a43210c6587b0340313,0xa9436587210cb0340331,0xcba97654321080290c00]),
(42396891781701304824,[],[0xcba987654103202a0109,0xcba987465210302b01c0,0xcba987632105402c0281,0xcba987654103202d0429,0x9cba76543210801b0438,0xcba987643210502e04c0,0xcba987643210502f0940,0x7689acb43210502e0a20,0x7489acb65210302b0b00]),
(56212813992633277944,[],[0xcba98327610540300089,0xcba9832765104031008b,0xcba98543210760320099,0xcb432a958107602d00a9,0xcb875a943210602e0320,0xcba98327610540330409,0xcb654327a10980300489,0xbc9876543210a0180498,0xcba94876521030340700,0xcba987632105403508a1,0xc4ba98765210303608e0,0xcba98764321050370920,0xcba98654321070380b00]),
(57085395494391758784,[],[0xcba98765432100390055,0xcba932876510403a0114,0xcba954873210603b011c,0xbc8a3254961070320134,0x6724a5983b10c02d0154,0xbc9a87321065403a0241,0xbc9a87541032603b0243,0xcb429a851036702d0251,0xcba854321096703202c1,0xa9cb10658732403a0414,0x24bc10369a85702d0415,0x8abc109654327032041c,0xa9cb10328754603b0434,0xcba854763210900e050c,0xcb64327a591080310514,0xa8cb10327654900e0530,0xabc732109854601e0603,0xcba932871065403c0611,0x7cba98543210601e0630,0x9abc65103287403a0841,0xa8cb9610325470320843,0x42763b10a598c02d0845,0x9abc32105487603b08c1,0xba7c10325498601e090c,0xbc9a87326510403c0944,0xc7ab54981032601e09c0,0xbc8a76541032900e0a03,0xbc467a32105980310a41,0x8abc32105476900e0ac0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_1 : OK 12 L13 (d12_1.map (fun x => x.1)) := bat_ok (by decide) d12_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_2 : List (ℕ × List ℕ × List ℕ) := [
(56212822782334180856,[],[0xcba987654103203d0029,0xcba987654310203e002b,0xcba987654103203f0129,0x9c758ab43210601b0138,0xcba986745102303d0229,0xcba98543210760400281,0x76ca93210854b03b0283,0xcba987632105404102a1,0xa9b6c4387210501f02e0,0xcb854327a106903c0509,0xcba94876521030420518,0x98acb325410760400601,0xa9c761032854b03b0603,0x98acb327610540410609,0x6cba98743210501f0618,0xcba98654321070430680,0xcba76543210980320681,0x98acb5476103203f0829,0xc8b6543a7210901b0868,0x548cb7a32106903c08a1,0x94acb6587210304208e0,0xcba98437621050440908,0xcb79832a410560310909,0x7b8ca4365210905d0918,0x98acb764321050440920,0x987cba43210560310921,0xcba98765421030450928,0xca87b6543210905d0960]),
(41243974683898945016,[],[0xcba975438210602f0188,0x659c7b21043a80370241,0xbca79854321060110447,0xcb765432a10980350449,0xbc8754329610a03c044b,0x745b8c610329a03c0459,0x789bac21054360110478,0xcb769543a21080370488,0xbac98654321070280580,0xcba98754321060460980,0x957cab210438602f0a01,0x968bca21054370280a40,0x978cab21054360460b00]),
(17884349304941297600,[],[0xc874365b210a90360191,0xc547698a1032b01e0193,0x96543a87210cb04201b1,0xacb876543210901c01f0,0x7894365a210cb02b0211,0x98b67210543ca0280281,0x98c76210543ab0460a01,0xcba65987321040470e00]),
(57079049130684189918,[],[0x57c8b31426a90390055,0xcba98710654320480205,0xcba98176543200490380,0xcba198763254001a0443,0x246c7b1039a5803e0445,0x246c7b3910a5803f0451,0x697b8c321054a03b0470,0xcba987326510404a0484,0xcba987543210604b0843,0xcba987106543204c0845,0xcb1a98765432004d084c,0xcba987543210604e0980]),
(69176523055564451870,[],[0xcba987654321004f0085,0xcba987654321005000c5,0xbc8672a91045303f00e1,0x7968a5bc3210404b0113,0xcba98765432100510115,0xcba987654012304f0125,0xc98ba6752143004f0205,0xc98ba675214300500225,0xb67c8a294510303f0264,0xcba98765432100520285,0xcba987615432005302e0,0x5687a9bc214300500305,0xcba98765431020540324,0xbc8765a41032904103a0,0xc98ba675214300510415,0x78a96b5c1032404b041c,0xc98ba6751240304f0445,0x57a68b9c432100500485,0xc98ba6751043205404c1,0xcba98765321040550510,0xcba98765104320560511,0xc98ba675431020560514,0x928a7c6b1045303f0581,0xb76c8a543210904106c0,0x9a7286cb4510303f0704,0x17a68b9c543200530780,0xcb1a9876543200570813,0xcba98765432100580815,0xca9b178632540057081c,0xc56ba9873210404b0823,0x57a68b9c432100510825,0x5687a9bc214300510845,0xcba568971032404b084c,0x57a68b9c321040550860,0x57a68b9c104320560861,0x5687a9bc431020560864])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_2 : OK 12 L13 (d12_2.map (fun x => x.1)) := bat_ok (by decide) d12_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_3 : List (ℕ × List ℕ × List ℕ) := [
(7176749405821738488,[],[0x21cba9876543005900c7,0x98765432c10ba05a00c9,0x10549876ac32b05a00cb,0x541098c3276ab05a00d9,0xcb21a9543876005900f8,0x76cb5432a109805b0109,0x76bc54328910a05b010b,0x76cb54a32109805c0119,0x65cba9438210705d0148,0x32976a10b548c03b0149,0x65c79a843210b05d0158,0xcb765410932a805b0409,0xcb7654109a32805c040b,0xbc7654910328a05b0419,0xcb65a9210438705d0441,0xc7659a210843b05d0443,0x97326a54810bc03b0449,0x7a681054b329c0530509,0xcba987543210605e0540,0x9b678521043ac0440541,0x679b8543a210c0440548,0x9b654321087ac0420701,0x659b4387a210c0420d08,0xcba921876543005f0f00]),
(55608227200434445816,[13439121306],[0xc7632954ab10804d004b,0xc7693254810ba04d00c9,0xcba65943821070600248,0xcba329108546704b0249,0xcab65784321090600258,0xbc794365a21080b202c8,0xacb87654321090590607,0xc8721043b659a01f0609,0xc87b6543a210906108c8,0xc21ba9876543006209c0]),
(17881116534603100958,[36248447813,27121519143],[0xcba93210876540630105,0xcba95432871060640107,0xcab9325410876064010d,0xc53210ba6948704c0115,0xc352ba104869704c0145,0x5cba98763210405a01f0,0xc98654ba3210704e0610,0xc896ba541032704e0640,0xcba93210876540650805,0xc75432108b6a90630905,0xcba19876543200660e00]),
(17899007788615578398,[36248447813],[0xcba91087654320670015,0x53207a684b19c0510055,0x8cab9432106750410071,0xcba91078623450670215,0xcba95432871060680304,0xcb8a32547610905c030c,0xcba93287651040690314,0xc1ba98765432006a0330,0xc78654ab3210904b0413,0xabc71082934560a20415,0xcba987321065406b0441,0xba98c654321070b00443,0xc362ab108457904c0445,0x5c9a72861034b0560451,0xca89325410b6706404c1,0x9c8b10a63254703b04d0,0xc89a76105432b04d090c,0xcba954328710606c0a04,0xcba932108765406d0a05,0xcba976543210806e0a0c,0xc7a654328b1090640b04,0xcba198765432006f0c03,0xcba93210876540700c05,0xcab98721436500610c0c]),
(23483461725384224224,[9053681536,8929194151,8929388416],[0xcba98765432100710061,0xcba98765431020720218,0xcba98765432100730225,0xcba98765431020740324,0xa9bc81564732006d0384,0x5439876cba1020720c04]),
(23341032626595273728,[13439097524,8870124164],[0xa9bc85610324706d0039,0xcba98762154300750380,0xcba98654321070760580,0xcba98654321070770980,0xcb4a9876521030780c18,0xcba98654321070790c80])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_3 : OK 12 L13 (d12_3.map (fun x => x.1)) := bat_ok (by decide) d12_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_4 : List (ℕ × List ℕ × List ℕ) := [
(23330620820563165688,[25897816868],[0xcba98476521030760380,0xcba987643210507a08a0,0x984cba76521030790c40]),
(19879737606090523128,[25897816868,8915040423],[0xcba98476521030770380,0xcba987543210607a0520]),
(4611124103324106752,[21582943016],[]),
(39442535995106132393,[],[0xcba987654321007b010a,0xcba987654321007c0114,0xcba942158376007b01c0,0x9cba6752143080520425,0xcba198765432007d0431,0x4129cab58376007b0b00]),
(39658710426975843072,[8870128197],[0xcba942583710607b0114,0xcba987653210407e0250,0xc1ba98765432007f0b00]),
(39334449331043959032,[],[0xcba987165432007e01c0,0xcb9a57468132007e0248,0x79a3b8c62510407d0434,0x8179cab65432007e0b00]),
(39442571181357270441,[],[0xcba98765432100800015,0xcba98765432100810035,0x1ab536c278490500055,0xcba987654321008200d1,0xbc736a8459120080010a,0x657a9bc203481050014a,0x68a2b7c549031081018a,0x79b4c8156a23004c01c1,0xbc560832479a103901c2,0xcba987654321008301c8,0x563b0a1c278490500215,0xcb87350426a910390225,0x978a1bc65432004c0226,0xbc736a8459120082022a,0xbc736a84591200830234,0x9cba675203481052024a,0xcb61597048a230520251,0x3417205ba8c960a60258,0x9cba675203481050030a,0x8679cab5432100810415,0x9cba67521430804f0425,0xbc9876543210a0580426,0xcba9876543210084042a,0xcba29876543010890431,0x7912086c53ab40730434,0xac413b59627800740438,0x3057c8b426a910390445,0x1cba98765432004c0446,0x68a3b7c459120082044a,0x68a3b7c4591200830454,0xcba9876543210085048a,0x68a3b7c4591200850491,0xcb1a9876543200860498,0xcba987654321008704c0,0x9cab54612703805104c1,0x65a7c4921b30805104c2,0xcba987654321008804c8,0x68a3b7c45912008804d0,0x683ac9b547201085082a,0xbc736a84591200850831,0x978ac1b6543200860838,0x79a4b8c562031089088a,0xbc736a84591200840891,0xcab25436918700740898,0xbc726a8549031081090a,0xcb6259734801a0580981,0xc9745b612a03804f0982,0x978a610c5243b0730988,0x8679cab5432100820a11,0x8679cab5432100870a20,0x564b9ac1270380510a21,0xc9476a521b3080510a22,0x8679cab5432100880a28,0xbc736a84591200880a30,0xc1847b956a23004c0b01,0x386b5c2479a10390b02,0x8679cab5432100830b08])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_4 : OK 12 L13 (d12_4.map (fun x => x.1)) := bat_ok (by decide) d12_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_5 : List (ℕ × List ℕ × List ℕ) := [
(41955660593056825280,[],[0xcba98765432100890015,0xcba987654310207d0017,0xbc87a9651043207d001d,0xcba987654321008a0095,0x8abc97541032604d0183,0xcba987651043208b0191,0x978cab654321008a0215,0xa897bc543210604d024c,0xbc87a9654310208b0254,0xcba987653210408c0290,0xbc87a9621034507d0291,0xcba987623410507d0294,0xa87b6c32541090ae02b0,0xacb7863254109057044c,0xac43b596271080740454,0xcba987654321008d0470,0x7cba98543210604d048c,0x79ab8c654310208b0494,0xcb1a98765432008e0530,0xcba987543210608f0580,0xcba98765321040900590,0xbc981a763254008e0870,0xca86b732105490570903,0xcab54396102780740911,0xbc87a9652143008d0930,0xc798ba541032604d0a03,0x978cab651043208b0a11,0xbc87a9541032608f0a40,0xbc87a965103240900a50]),
(39335011728054157342,[25865308707,21585732513],[0x9cab5468127030510035,0xa495c6871032b0690a30]),
(39910909534698602526,[27123599907,48593192739],[]),
(46986171177130384416,[],[0xcb42185730a960810055,0xcba987654132009100a8,0xcba987654310209200d0,0x9c54812703ab60510305,0xcba98765431020930428,0xcba98765431020940454,0xbc8974365210a0480494,0xcba97654321080b604c4,0xbc3524869710a04c0514,0xcb5326948710a0860644,0xcba91876543200950704,0x589ac3472b1060560807,0xbc50748a963210880845,0x865074ba3c9120880a05,0xbc64859a173200900a44,0xbc62859a4710308b0b04]),
(46229882274471997632,[],[0x6789abc53210406400a3,0x12845c9ab73605000c5,0xcba987651043209600e1,0x76ba985c10324064011c,0x9c548210ab7360500305,0xbc789a56431020960314,0x8a3762bc541090ae03c0,0xcba98765321040970423,0xcba98765104320980461,0xbc5a46973210808c04d0,0x5cba9876321040640503,0x56789abc104320980621,0xcb5846791032a0900650,0xcba98765214300990660,0x56789abc104320960701,0xcba918765432009a0710,0xbc789a5610324097081c,0x65a987cb431020980854,0xc589ab6710324064088c,0x65a987cb4310209608c4,0xbc819a673254009a08e0,0xbc789a56431020980a14,0xbc789a56432100990a50,0xbc6485973210a0900a60,0x7964a5cb3210808c0b20]),
(46986311914610351136,[9002048564,8912936069],[0xcba987654210309300a8,0xcba986745210309400d4,0xcb6427a5981030930304,0xbc8974365210a0480494,0xcba97654321080b604c4,0x52b7c469a810308408c4]),
(46556080939782910720,[8866514307,36242037796,17993116545,8871437189],[0xcba93287651040950017])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_5 : OK 12 L13 (d12_5.map (fun x => x.1)) := bat_ok (by decide) d12_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_6 : List (ℕ × List ℕ × List ℕ) := [
(37449714313266216896,[8862272071,36242533441,17986730370,17992620840],[0xcba987651043209b0051,0xbc523748a90160850055,0xbc8932a65410709a011c,0xbc5273469a1080840154,0x87ca69105432b04b0243,0xa8cb9254107630a10251,0x52bc10469a7380840415,0x89bc10a65432709a041c,0xbc9876543210a01a050c,0xbc973256a41080900514,0xbca854761032908e0530,0xabc710329854606f0603,0xcba932871065409c0611,0xcba87654109230a10851,0xca8732105469b04b08c1,0xa9cb65871032409c0950,0xc7ab54329810606f09c0,0xcba976543210809d0a03,0xcba987321065409e0a41,0xa9cb10543276809d0ac0]),
(46376958702887129336,[8865942422,8868247667,9018191987,8987574422],[0xcba987654310209f0054,0x235b608c14a790510055,0xcba98765432100a00091,0x65a9843c7210b0960093,0xcba98765431020a10094,0xbc50732841a960880095,0x5682a3bc479010a00099,0xcb4016235a89705800a9,0x591346bc8a20708200d1,0x65a2348b7910c09800d4,0xa8c7b9345610209f0128,0x56203b41c8a790510129,0x85b9c24a761030af0254,0xcba98765431020a20320,0xa36852cb741090980328,0x87c6a9234510b04c0344,0x7b236c85a910403e0360,0xa8c7b934562100a00409,0xa8645927c310b096040b,0x23c7908514ab60580415,0x8a536274cb9010a00419,0xa8c7b934561020a10428,0x57b3c01482a960880429,0x427cb39a5810603f0483,0x86b3c91452a070880489,0xbc89632541a070880491,0xbc9a7436521080860498,0x145693a8cb2070820509,0xa3645297b810c0980528,0xcba98716543200a30614,0xcba693478510209c0618,0xa9c8b4256710309b0628,0xabc81945673200700704,0x254c39ab681070840708,0xabc68923451070670720,0xa8c7b934561020a20844,0x65a23847bc1090980854,0xcba498765210309b0894,0xa9c3b6587410209c0898,0xa8c7b945613200a308a8,0xc8a9b6543210706708c4,0x43295c86ba10708408d0,0xc1a9b8765432007008e0,0xbc825967a41030af0928,0x267cb39a5810403e0944,0xca8976543210b04c0960,0xca987b26531040740a14,0x97cba835621040740a28,0xbca23947651080980a44,0x63cab2795410808b0a60,0xcb623a459710808b0b04,0xa3b9c256741080980b20,0xcba98765431020a40b40]),
(46809303164373069854,[21620672291,8949173104],[0x865079124ba3c0880095,0xcba698743210509e009c,0xbca234987610509800d4]),
(39313626750771016478,[34490106211,30210606371],[0xbc62831059a4708b00c5,0xcba198765432009d00cc,0xcb6238a45910708b00d4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_6 : OK 12 L13 (d12_6.map (fun x => x.1)) := bat_ok (by decide) d12_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_7 : List (ℕ × List ℕ × List ℕ) := [
(46340947257540232617,[],[0xcba98765432100a5002a,0xcba98765432100a60034,0xb79ca543286100a60052,0xcb9a87631542003e0145,0xc79b56081234a0830191,0x30725194b68ca05101c1,0xbc56a984321070500245,0x50c4b3869a27108a0491,0x75320684b19ca0510505,0x95cb72381604a0830511,0x9c140ba2637580500581,0x68590a34b17c20820605,0x79542a16b38c008b0611,0x5ab6c214398070500845,0x52749386ba1c008b0891,0x50698174ba3c208208c1,0xcb4719a5602830810a05,0xbc5a2374801690850a11,0x41c7b02569a830810a41]),
(46229899621851200512,[],[0xc79b518a602340830055,0xcba98761543200a701a0,0xbc9a76543210808c04d0,0xcba98765321040a80520,0x47859abc321060950650,0x64c9b7a810325097081c,0x5689a4c23b1070a40854,0xcba48765109230960a11,0xc283a4569710b0a40a14,0xbc859a673210409a0a50]),
(46232860865411698936,[],[0x58746cb93a1020690047,0x30725914ca86b0510129,0xc83b62795410a08b0198,0x4567ac89b310209501a8,0xba4c65972310807d01d0,0xb93ac6587410206d01e0,0xbc26a984751030540223,0xcba98765432100a90229,0xbc9a73462510807d0494,0xcb7894365210a08b0498,0x3cba9876541020690503,0xcba98765431020aa0508,0xcba98765432100ab0509,0xb83ca256741090960518,0xbc58643a721090960588,0x32104a75c986b0510609,0xba59843c7610206d0614,0x4785936abc1020950618,0x8a965b41c72030800829,0x47635ba8c91020aa0844,0x47635ba8c92100ab0845,0x7432ac56b81090960854,0xca7952143086b0510861,0x52749836cb10a08b0894,0xcba98765432100ac0898,0xba3c48526710908408a8,0x7254683abc10909608c4,0x54326b79c810a08b08d0,0xb36ca7894510209508e0,0xc91a40753286b0510a05,0xcb471a95862030800a09,0xbc83956a471020950a14,0xbc5a2734681090840a18,0x43a78965cb2100a90a21,0xa8c5b936721040940a28]),
(46228916932360287006,[],[0x9c1408ba263750500055,0x8ab7c654321090ae014c,0x98ca5b321076405c0243,0x4273b6105ac8903e0245,0xcba98176543200ad0580,0x7b4326c85a10903e0854,0xc59a8b761032405c0870,0xcba98754321060ae0b00]),
(46556097706529927966,[36248308771,8871438725],[0xcba91087654320af0015,0x9abc4365871020af0054,0x6859a34b1702c0820055,0xb68c10a7325490530113,0x567410ab8329c0960115,0x9abc3462781050af0154,0xbc679a5432108057024c,0x95a8623bc410709f0254,0x8a5910c43b62709f0415,0xac6810325497b0570431,0xcba95432108760b00501,0x98ca32107654b05c0503,0x8cba32105694706b0505,0x9cba76543210806f050c,0xcb69327a104580970511,0x6abc1094783250950514,0x96a8104bc53270a30614,0xcba91078623450af0815,0x47652983ab10c0960854,0xc86b5432a710905308c4,0xcba63278941050950a14,0xabc910325476806f0a30,0x9abc8710325460b00a40,0x8b654c10a73290970a44,0xabc894561032706b0a50,0xac8954761032b05c0ac0])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_7 : OK 12 L13 (d12_7.map (fun x => x.1)) := bat_ok (by decide) d12_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_8 : List (ℕ × List ℕ × List ℕ) := [
(46986328098097593344,[13438928024,13439098004,8918436944,8868027524,8918162564],[0x795426b38a10c08b002b,0x795426c8310ab08b0129,0xcba98764321050b101a0,0x47859ab10326c09501a1,0x9cb7a654321080c501e0,0xac689325410b70570219,0x97bac6543210808d04e0,0x8cab9436521070610518,0xa8c9b547621030ac0528,0xcba98654321070b20580,0xcb6957a43210809905a0,0xbc4735a6210980a10829,0x54b7ca63210890a308a1,0xcba98762154300b308e0,0xcba98543271060b40a03,0xbca843275106909e0a09]),
(49004118071314598942,[],[0xcb4712039a5680810055,0xa8c9b716325400b40093,0xcb431207a95860820095,0xcba48923107650960191,0xbca847591032609e0413,0x3ab2859c106740980451,0x8ac3297b104560a40511,0x3ca89b67541020640550,0xcba98761543200b50a20]),
(46845348486060285176,[],[0x746b032a158c90a90055,0x9b45c7861a32009e0087,0x67215c09a8b4308800c5,0xac23b984651070560154,0x762c8190a5b430880185,0x47635ba2108c90a901a1,0x893a67c54b10209701c4,0xca2953486b10705601e0,0x405261a3b78c90a90231,0xbc56a894321070560238,0x4c95b6178a32009e0407,0x256179ac08b430880415,0x287c60a195b430880505,0x6543721ba08c90a90509,0x3b978c4a561020970514,0xa5b426839c1070560518,0xbca841675932009e0603,0x68592a01c7b430880609,0x75802a9c16b430880611,0x8b6534ca791020970618,0x564203b1a78c90a90849,0x5ab6c438921070560868,0xa4b8c7516932009e0883,0x526981ca07b4308808a1,0x82705c1a96b4308808c1,0xb39c67a45810209708e0,0xcba198765432009e0a03,0x865a7910c2b430880a09,0x578a60c912b430880a21,0xb86495ac731020970a28]),
(46553820360383414208,[9000175936,18143623200],[0x86b37c45a09120850055,0xcba98765431020b60094,0xbca89765104320b60111,0xcba98176543200b70380,0xbc8967103254a04b044c,0xcb98a765431020860454,0xcba938765410208e0470,0xcb8697105432a04b0843,0xbc9a8765104320860851,0xbca398761054208e0870]),
(46986312189488397312,[8913980564,13438863704,8913460304,13439114309,8913460229],[0xcb532694810a708600a9,0xcba987643210509900b8,0xbc8974365210a0600498,0xcba697810324509c08a1]),
(40929249940855586816,[13438842310,27232578369,8913274720],[0xcb76a5491032808e0093,0xcb657843210a908d00b1]),
(39478565908615798720,[8909200052],[0xcba98765421030b80250,0x654879abc10230980429,0xbc49a876510230980489,0xbc49a8765210309904a8,0x54a7698cb21030b80b00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_8 : OK 12 L13 (d12_8.map (fun x => x.1)) := bat_ok (by decide) d12_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_9 : List (ℕ × List ℕ × List ℕ) := [
(38037417878211501056,[17275451958,8913988020,13438856025,8913598725,17275384614],[]),
(39766796284767248320,[8916347312,8913394352],[0x8a97cb54321060ac0468,0xc4ba9876521030b90b00]),
(5741825128589925376,[22557061926,13439294084,8917400144],[0x5a7698c43210b0b804a0,0xcba98764321050b90c20]),
(2285854384008724480,[13423122008,8909067368],[]),
(64570362345888407552,[8913667664,13423135574,8913667589],[]),
(64570362618618691616,[21530135058,12975852050,17270880274,25825163026,51594549010,47299521042],[]),
(7465248494288633856,[13490356311,13490413701,18002313831],[0x54ab10987632c09d0113,0xab5498107632c09d0443]),
(17874760468092944384,[13438842310,21583008824],[]),
(23627576914533695424,[13497382816,8912943736,8912939896,8912943751],[]),
(28821911715330391040,[13494237840,8912943765],[]),
(39478564794006241784,[8919620359,8916743824,13439056294],[0xcba98765421030ba0248,0xcab25436910870740429,0x79a4b8c65210308d0438]),
(46376958977756652024,[8918579312,13438990457,8916081542,13581594737,13439175527,8915618672],[0xbc6483259a107090008b,0xca987b265104307400a9]),
(39766796834539847616,[8912939927,13499472752,13438855607,8912943737,8912939897],[]),
(14392975543983652800,[13438851768,13490622648,8912939928,8912943498],[]),
(64570362895660990464,[8912944214,8912948069,13423131749,8912944229,8912948054],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_9 : OK 12 L13 (d12_9.map (fun x => x.1)) := bat_ok (by decide) d12_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_10 : List (ℕ × List ℕ × List ℕ) := [
(17298299720118042624,[13494241120,13438844005],[]),
(20750335300155179008,[18075466272,8870128212],[]),
(38037417906129599488,[18078608160,13438859685,8912939865],[]),
(64570364003797139456,[13438864229,13438860389],[]),
(9196332846636072960,[22656680736],[]),
(23519490522671592134,[8869157766],[0xcba98765431020bb0068,0xcb1a9876543200bc0c40]),
(23519490522671584908,[],[0xcba98765431200bb0054,0xcba98756342100bb0068,0xcab539482761007c01c0,0xcab876543210907c0243,0x5319876c4ba200bb0c40]),
(23519490591391036102,[8617499526,4336175286],[0x6a073498b521c0a9002b,0x374582ab69c010ab0183,0x582374ab690c10ab0c03])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_10 : OK 12 L13 (d12_10.map (fun x => x.1)) := bat_ok (by decide) d12_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_11 : List (ℕ × List ℕ × List ℕ) := [
(23519490591391028877,[],[0x3c458a9b261700940055,0x182a0536b47c9081005c,0xcba98765432100bd0068,0x7346a0895bc210a9006a,0xb47265038c9a10a9006c,0x8120a5b4367c90810074,0x4b76258c039a10a90078,0xc32687b15a490810095,0xc03628157ba490810115,0xa3c678921b5400bd0181,0x374582ab69c010a90183,0xb4708a236c9510a90185,0x4b780a6c239510a90191,0x987cba56341200bd0214,0x6a073498b52c10a90215,0x265b4730c8a910a9021c,0x58a3c4b962710094022a,0x7140c3b2568a9081022c,0x6254b7c830a910a90234,0xa58124b63c790810238,0xcab876543210907c0243,0x786acb3254109081024c,0x6a09bc78352410a90254,0x9bc6a087534210a90268,0x876cab54321090810270,0xacb24173850690810285,0x4ac7680b93512073028a,0x1cb9a85476320094028c,0x2a87cb90456310a90294,0xcab42185730690810311,0xa28c7b45906310a90314,0xa4c678930b5120730322,0xc1ba9876543200940330,0x9bc85267a34010a90381,0x58ab6139c27400940382,0x714b5a02c68390810384,0x1745bac6028390810390,0x2680c3b7514a9081042a,0x7684acb0391520730445,0x241acb3758609081044a,0x9a81cb4567230094044c,0x7cb2a809543610a90468,0x3502417a8cb690810483,0x2a54bc18379600940485,0x4bc2a58173690094048a,0xbca8971465302073048c,0x3bc6471a8052907c0524,0x3c908a2b647510a90581,0x268b5a07c14390810582,0x628c0351b74a9081082a,0x678a4c39b01520730851,0x421cab58376090810862,0xc7ba2854093610a90868,0xa98c1b67452300940870,0xb2c567810a43907c0898,0x5304218c7ab690810903,0xa25b4c37189600940911,0xb4ca2573816900940922,0xcba98765143020730930,0xc3980a642b7510a90981,0x6285bac1074390810982,0x678a3c29b14500bd0c02,0x582374ba960c10a90c03,0x8ab4732c65910a90c0a,0x80a4b7c6325910a90c22,0xb6158a932c4700940c41,0x8529bc763a0410a90c42,0xb5a714206c3890810c48,0x5ba1746c203890810c60,0xb5a268701c3490810c81,0x8a3c9b2465710a90c82,0x5ba6281c703490810d01,0x80ac3946b25710a90d02]),
(23953521007651479552,[8908995414,8920258500],[]),
(23512730932153955072,[4336208995,8865934149,30092255813],[]),
(11085720213920415774,[],[0x9a6c321078b450690035,0x69cab478321050690053,0x9b8567a312c040ab0055,0xac9678b410325069005c,0xa9c6103278b4506900c5,0xb9ca6543218700780303,0xbc9a2187654300780530,0xcba97654321080be0700,0xcba98721654300780ac0,0xbc9a5476321080be0b00,0xcab96543872100780c0c,0xb9ca3210547680be0d00,0x9bac1032547680be0e00,0xcba97654321080bf0f00]),
(21215895105015132928,[4336085829,8866057315,30092255813],[]),
(19150858152765833246,[30155033379,25897937985,21602847523,43040057665],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_11 : OK 12 L13 (d12_11.map (fun x => x.1)) := bat_ok (by decide) d12_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_12 : List (ℕ × List ℕ × List ℕ) := [
(23763107125475147806,[25892695105,21648984099],[]),
(64570363514155146240,[8912943301,8912947893,8862808773,8862808261],[]),
(64570363511999138848,[4334013108,13082126885,17377405265,51594536785,47299258917],[]),
(64570925639449168896,[4334005064,21677754147],[]),
(13947195008647299072,[8864090211,12957370662,8863840582,4332283973],[]),
(64570468242612440064,[8864155587,8871299715],[]),
(64570784557270950144,[17235978177,12958771393],[]),
(64566289501761156032,[4341336390],[0x1cba9876543200c00700]),
(64602107536132544393,[],[0xb78c9231a45600a4010e,0xa8b5c290163470810185,0x6178c20a54b93083018c,0x4371b0a258c960a601e0,0xc9b275810a4360a6021c,0x1246389705cba0880245,0x32ac1b49876500980246,0x7b423c9a186500a40251,0x8a6295c10b4370810262,0x164208c5a79b30830270,0x237b4c189a5600980305,0x2158963074bca0880306,0xbca1824053697081042a,0x7b5421930c8a60a60449,0x475c693b821a00980491,0xcb3740568912a08804a8,0x564879abc123009804b0,0x7c65129a8b403083050a,0x34c8b0267195a0880581,0x653a4182c97b00a40588,0x95b6c7180234a0880611,0xcba98765432100c10622,0x258160b4397ca0810630,0x1a6b582c934700980701,0x9b5421730c86a0810702,0x592716c08b43a088080e,0x74293c68b5a10098082a,0xb9c174203568a0810845,0xa1382b59c67400980846,0xc7b29518a60430830851,0x431028b76c59a0880862,0x56918a4c23b700a40870,0xbc3769845a1200c10885,0x5290b16348c7a081088c,0xcb3241850a9670810891,0x6519a87cb432009808a8,0xbc9057486321a08808b0,0xb7c1942035a860a60912]),
(7468766969346916352,[12954594181,4333078887,12953611045,4332095815],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_12 : OK 12 L13 (d12_12.map (fun x => x.1)) := bat_ok (by decide) d12_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_13 : List (ℕ × List ℕ × List ℕ) := [
(64639612143058097805,[],[0xb7c89a45236100a60016,0xcba98765432100c2002a,0x3c4812b70a5960830191,0x6b53a2c1084970510251,0x237645ca198b00960311,0x10ab5678c24930500445,0x56437219ca8b00960485,0x34c5ba10728690880581,0x281c430ab75960830605,0x248ca907b15630a90641,0xa5b4c372108690880701,0xb7c89a54321060a60843,0x23ab5608c14970510885,0x6b50a1c2784930500911,0x9ca482b1075630a90981]),
(32410261116757753792,[],[0x5c79ab84063210830055,0xa3cb98765410205c0243,0x83ab9c67102540960251,0xc8b69a54103270b40270,0xcba98176543200c30580,0xcb978a321054606e084c,0x6c83ab952710408b0854,0xab983c541076209d0870,0xc8ab9732541060ae0a80]),
(7175621289712812536,[],[0xcba98746521030c40540,0xc9b85a743210607a0680,0xc9b86a743210507a0980,0xbc9a8476521030c40a20]),
(8943871731234471936,[13438927979,27179254071],[0x10ca32769854b06e010b,0x10cb32976548a06e0119,0x65bc9a21084370c40143,0xcb65a921043870c50441,0xbc65a721084390c50443,0xa965cb43821070c50448,0xc854b6329107a0b40449,0xa765bc84321090c50458,0x9abc6584321070c40518,0xba678c21043590b10541,0x8c67ba43521090b10548,0x8c76ba21054390b30740]),
(6453210717410571008,[8866981701,8865933381],[0xcba98732106540c60601,0xcba98732106450c60901]),
(21648805906143513656,[4334004407,12981483302,21594027043],[]),
(43236925832599831296,[4332111748,12960511529,4335040581],[]),
(6476293667224519424,[12958415144,4335044933,25798345285],[]),
(20495882408955183104,[8864881844,17265244722,8864881812,8870123876],[]),
(21036317726931156992,[8870124132,13423130199,17270162217,8862787509],[]),
(20497008308794916864,[8912943461,8864881812,8870123204,17265244707],[]),
(22798347718447300608,[8912923829,17270154023,4335033492,8864881556],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_13 : OK 12 L13 (d12_13.map (fun x => x.1)) := bat_ok (by decide) d12_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d12_14 : List (ℕ × List ℕ × List ℕ) := [
(40929253514161422336,[4332940405,4333997126,12953545298,4333995846],[]),
(43235096522569908224,[12909306565,4333997126,21578741796],[0xcba98754321060c708c0]),
(22509097345545109504,[4332940437,12913500869,21578758692,4334004550],[]),
(19483698114570338304,[4335060297,12958410023],[0xc1ba9876543200c70320,0xcba98716543200c80490,0xb6c89a71325400c70860]),
(21027589243085799424,[8920265829,8915035572,8912938838,8913991239,8919213428,8916087973],[]),
(8653223344314888960,[8866982981,8867105379],[0xcba98510327640bf0a03])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b12_14 : OK 12 L13 (d12_14.map (fun x => x.1)) := bat_ok (by decide) d12_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step12 : OK 12 L13 L12 := by
  have e : L12 = d12_0.map (fun x => x.1) ++ (d12_1.map (fun x => x.1) ++ (d12_2.map (fun x => x.1) ++ (d12_3.map (fun x => x.1) ++ (d12_4.map (fun x => x.1) ++ (d12_5.map (fun x => x.1) ++ (d12_6.map (fun x => x.1) ++ (d12_7.map (fun x => x.1) ++ (d12_8.map (fun x => x.1) ++ (d12_9.map (fun x => x.1) ++ (d12_10.map (fun x => x.1) ++ (d12_11.map (fun x => x.1) ++ (d12_12.map (fun x => x.1) ++ (d12_13.map (fun x => x.1) ++ (d12_14.map (fun x => x.1))))))))))))))) := by decide +kernel
  rw [e]
  exact (ok_append b12_0 (ok_append b12_1 (ok_append b12_2 (ok_append b12_3 (ok_append b12_4 (ok_append b12_5 (ok_append b12_6 (ok_append b12_7 (ok_append b12_8 (ok_append b12_9 (ok_append b12_10 (ok_append b12_11 (ok_append b12_12 (ok_append b12_13 b12_14))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_0 : List (ℕ × List ℕ × List ℕ) := [
(9375526123842847113216,[8913262440],[0x654321dcba9870000007f,0xa9876d543210cb0010081,0x98765d43210bac0020083,0x43210d8765ba9c0030087,0x43210cba98765d003008f,0x98765cba43210d002009f,0x9876ba543210dc0040181,0x8765cb43210a9d0050183,0x7654cb3210a98d0060187,0xba9876543210dc0070381,0xa9876543210cbd0170383,0xcba9873210654d0530387,0xba9876543210cd0040781,0xcb876543210a9d0100783,0xda9876543210bc0010f81,0xdcba98765432100081f80]),
(77917894047983230516224,[8920530006,31821737377],[0xbdc4321098765a002041f,0xdcb7654a3210980090421,0xab93210d65487c00c0423,0xab93210d87654c0140427,0xbdc7654893210a00f042f,0xba9654873210dc00c0461,0xcba5439821076d01c0463,0xba9876543210dc01404e1,0xdbc9321076548a00f05e1,0xdbc9876543210a00207e0,0xdcb9876543210a00a1800]),
(186588817398426340686848,[],[0xdcba654932108700b0221,0xdc87654b3210a900c0821,0xdc98543b21076a00d0823,0xcd98543a76210b0150827,0xdc9876543210ba00e0861,0xcb436587210a9d01d0863,0xa987b6543210dc01608e1,0xadcb876543210900509e0,0xdcba765432109800f1201,0xdacb87654321090101600]),
(283350060515565186841600,[],[0xdc76b54a3210980110121,0xdc87b65a2104390120123,0xdc76ba543210980130161,0xdcb7654a3210890130321,0xdc87b6543210a90140901,0xdc98b54321076a0150903,0xdcb876543210a90160b01,0xcda9876543210b0170f00,0xcd65487b3210a90141021,0xcd54398b21076a0151023,0xcd654b873210a90161061,0xdc765a9843210b01710e0]),
(283342529948456709504960,[],[0xd76cb543a210980180111,0x943ba210d8765c0120113,0xd87cb6543210a90190131,0xdcb762109543a80180411,0xdcb87210a654390190413,0x9ba438765210dc0120431,0xdcba954382107601a0511,0x9ac873210654bd0160701,0x987ac654b3210d0160d10,0x9dcba76543210801b0f00,0xda9cb321076548006100f,0xd9876543c210ba01c1011,0xda987210c6543b01d1013,0xd7698543ab210c0511017,0xd87a96543210cb01d1031,0xdba9876543210c01e1033,0xd9876b210543ac0511071,0xdcba976543210800610f0]),
(95613514272793667551168,[13498435760,8912948105,9002796340,8912944265,8912948120],[]),
(115696825908810088446976,[18070941738,8912948133],[]),
(161132320469642672872952,[8920738824,8917862304,13439126199],[0xdcba987436210501f0488,0xadcb786210543901a0847,0xdcba98732610540200849,0xdc9856410b732a026084b,0xdc9865473210ba02e0859,0xdcb7a98543210606d0878])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_0 : OK 13 L14 (d13_0.map (fun x => x.1)) := bat_ok (by decide) d13_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_1 : List (ℕ × List ℕ × List ℕ) := [
(189427325080244068294136,[8917134487,13599490177,13439060362,8919697792,13439245432,9020671031,8916737152],[0xdcba9543287106021010b,0xdc654ba32910870200149,0xcd9a876210543b0180907]),
(160002481313886496857592,[22555695992,40809160052,31680154261,31684078681],[0xdcba98327610540220089,0xdcba9832765104023008b,0xdcba987654103202400a9,0xdcba76543210980250261,0xdcba987632105402602a1,0xdcba98327610540270489,0xdcba98654321070280498,0xbadc32769810540260829,0xbadc32547610980250861,0xdca9876543210b06c0a07,0xdc86547a1032b90210a21,0xdc86547b10932a02d0a23,0xcda9876543210b0190a60,0xdc9876325410ba0250a61,0xdcba54329810760290c09,0xdcb4a98765210302a0c18,0xbadc76329810540271089,0xbadc43659821070281188,0xbadc98325410760291281,0xb4dc6587a9210302a1380,0xdcba876543210902b1418,0xdcba984376210502c1488,0xbadc436587210902b1580]),
(227222403207715791019512,[8918187176,40981507377,8920812176,13439126171,13617381521,13439191211,8917855376],[0xdcba549832710602d0223,0xdcba987632105402e02a1,0xdcba983276105402f0489,0xdcba65439821070300588,0xdc8654107b329a0290c09,0xdcba87654321090311580]),
(161722618258591628902336,[13500525696,8912944296,13438859976,8912948106,8912944266],[0xba987610d3254c0290893]),
(57811554932100528848832,[13490692297,13438856137,8912944297,8912947867],[0xbdc9832107654a01b030f,0xb6543210d87a9c02a0313]),
(233776457096483536346616,[22725188464,31868635728],[0x3298dc756410ba02400a9,0xdcba98763210540320221,0xcdab98327610540320409,0xdcba94876521030330700,0x4689dc5b10327a02f08a1,0x7b89dc4365210a02808e0,0x6498dc105b327a02f1089,0xb798dc6543210a0281098]),
(240860876200511902564288,[27289705344,36433152608,43148191841,47425463937],[0xdcba98765432100340055,0xdcba98765431020350154,0xdcba98732651040360244,0xdcba98710654320370245,0xdcba98765431020380254,0xdcba954328710603902c4,0xcdab93287651040360414,0xcdab91087654320370415,0xdcba95432861070390434,0xdcba97856421030380454,0xdcba198765432003a0603,0xdcba932871065403b0611,0xcdab987321065403b0641,0xdcba976543210803c09c0,0xcdab954763210803c1130])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_1 : OK 13 L14 (d13_1.map (fun x => x.1)) := bat_ok (by decide) d13_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_2 : List (ℕ × List ℕ × List ℕ) := [
(233776457105273237249528,[],[0xdcba987654103203d0029,0xdc76328b5a4109038002b,0xdcba987632105403e0039,0x89bacd3276105403e0069,0xdcba987654103203f0229,0xcd8b457a32106903b02a1,0xdcba498765210304002e0,0x98abdc7654103203f0429,0xdcb854327a106903b0509,0xcdab94658721030400518,0xdcba98543210760410601,0xdcba67543281090390603,0x89bacd3267104503e0609,0xdcba986732104503e0621,0xcd95468a10327b02e08a1,0xdcba986543210704208e0,0x45b8cd7a32106903b0c21,0x49abdc876521030400c60,0xdcba98654321070430d00,0xcda7865410329b02d0d01,0xdc5964108a327b02e1109,0xcdab89436521070421118,0x548bdc327a106903b1209,0x94bacd658721030401218,0xcdab89436521070431280,0xdc7a681054329b02d1281]),
(240851940899146313211384,[22657670583,27179604873,22657219968,27179728248,22657219848],[0x46b7a5810932dc02f0149,0x78b9a6521043dc03001c1,0xcda9876543210b05009c0,0xdcba95432810760441109,0xdc9ba325467108029110b,0xcd87632b5410a904c1119,0xd9cba7654321080511138]),
(240851949893202968026616,[27179669433,22661275008,22560542103,27179716023,22660812183],[0x45769ab83210cd03b0059,0xdcb876543a210904202c8,0x45769ba32810dc03b0449,0xdcba96521043870450501,0xdcba96521084370460503,0xdcba95432810760470509,0xdcba98721043650480c41,0x7dcba9854321060490cc0,0xdcba976543210804a0d00,0x78bdc65210439a0300d01,0xab7546832910dc0271049,0xdcba921876543004b1107,0xdcba954328107604c1109,0xa9bdc32546710804c110b,0xdcba954832107604d1119,0xd7cba98543210604e1138,0xdcba965843210704f1218,0xcd9b586437210a02c1248]),
(234970045851126083338176,[31759911083],[0x94387ab65210dc04000b1,0x943a8765b210cd0400191,0xdcb76a543210980500481,0xdc987a2104365b0310483,0xb7a438659210dc0280491,0xcd8b76543210a904a0581,0xd9854376c210ba0510c11,0xd87210a9b4365c01d0c13,0xd76543c98210ba04e0c31,0xbdc9876543210a0520c70,0xd76c98543210ba0491181,0xd65cba987321040531380]),
(173602313514496078921664,[13497391040,8912952440,8912948600,8912952455],[]),
(230231516510009428524992,[13499488704,8912952474,13499484624,18215971104,8912948634],[]),
(230231525513923033284544,[13490569434,18215971104,13499488704,13499484624,18162506784],[]),
(283343106971055193848832,[18070818962,13494246032],[]),
(73225495605611018058752,[18071003177,13438856597],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_2 : OK 13 L14 (d13_2.map (fun x => x.1)) := bat_ok (by decide) d13_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_3 : List (ℕ × List ℕ × List ℕ) := [
(233776457694617861856760,[13439391929,13439196104,8921333129,8918980784,51685454630],[0x486b7a105d329c0230889,0x468d9c5b10327a02708a1,0xdcba98437621050540908,0xdcba98327610540551089,0xdc4ba9876521030561098]),
(233766621241468659720696,[13552948864,13581602929,8915557639,8918587504],[]),
(240841240519330777022400,[8862403143,18028679552,36242037540,18116257937,8865955144,4336601731,36240079170],[0x3129754d86bac0340055,0xdcba98765431020570154,0xdcba91087654320580415,0x9abcd4387651020580454,0xdcba976543210805909c0,0xdcba976543210805a0a0c,0x9abcd1065438720571015,0xdc1ba98765432005b110c,0xdcba932876510405c1114,0x9abcd1054327680591203]),
(283344548399418047201784,[13603268976,8916752016,8919620871,13545626016,13439260311,13438983591],[0x2537a4b96d810c037010b,0xdcba987654103205d0229,0x2537a4b96c108d0370249,0x9ab437528c610d058040b,0xdcba987654210305e0648,0x9ac876b543210d0480740,0xdcba987632105405f0a21,0xdcba98765410320601029,0xdcba49876521030611038,0x68b79cad54103205d1049,0x68b79cad32105405f10c1]),
(29455396517184428031936,[13490565258,13490622648,18002522778],[0xba987654d3210c0620193,0x32ba1054d9876c03a0213,0xbc43a92108765d02b0883]),
(73218870564270379917816,[13438999163,8916090278,13617254513,8920685168,25897900856,25897833256],[0xdcba5432987106063020b,0xd65432cb7a10980550229,0x9786ac541032bd04c02e1]),
(146437604438286326579136,[8862403655,17986739074,36242663745,17992629544,45377490023,36250558793,30210761289],[0xdcb32a987106540640051,0x93210ba4d8675c0350055,0x952ab106c4837d0570115,0x6428b795c103ad05d0151,0x976ac5410328bd04701c1,0xdcb7654a932108065041c,0xdcb32a987651040660454,0xd5cba98763210401e04cc,0x6a97d3210b854c04d05c4,0x7dcba98543210606207c0,0xc9a548d761032b03c0843,0xbcd10a476329850b90851,0x9c8ab10543276d0590903,0x6c48b7932105ad05f0941,0xdcb3210a9876540671015,0xdcb7654a932108068101c,0xd8654329c7b10a0631414,0xdc1ba9876543200691803]),
(73237316465568426779128,[44929552696,13438999163,8916090278,31854700849,31843324216,13439063723,31854854193],[0xdcba654398210706a0468,0x98b7ac6543210d04604e0,0xdcba765432910806b0a03]),
(234938273491247446360064,[31759515979,13438842326,27232578625,8913278816],[0xd8765bc43210a905600b1,0xcd9543876210ba04b0471])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_3 : OK 13 L14 (d13_3.map (fun x => x.1)) := bat_ok (by decide) d13_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_4 : List (ℕ × List ℕ × List ℕ) := [
(80277924370121127591936,[18075470624,8913667926,8871177044],[]),
(153458480870682098924544,[18079661088,13438864053,8913729114,8912944218],[]),
(152287104161315635576768,[45553298753,13438859722,8913537952],[0xdc87b210a6543906c0113,0xdcb76543a2109806d0311,0xcda9876543210b006080f,0xdc876543ab210904b0817]),
(184227635285099106238464,[18075474976,13438864741],[]),
(18824875288030378721280,[22656680736,8914241910],[]),
(97087956763362508533790,[9071646864,18108567736,8964915384,8965109904],[0xdcba987654321006e0085,0xdcba987654321006f0415,0xdcba98765321040700460,0xdcb7653104a29806e0495,0xdcba91876543200710710,0x765a98dcb321040701810]),
(95021203105452151283192,[13439175623,13635256343,22562638759,8871185303],[0xdcba910548327607100c9,0xdcba92187654300720700,0xdcba97654321080730b00,0xcdb9a7621054380731300,0xdc7ba98543210607418c0]),
(95005059952587841740280,[30210609956,22656637624],[0xdcba97854321060730700,0xdcba98754321060751140]),
(133406276680315205828544,[38834103077],[0xa9210876d543cb0720711]),
(173602313373207761006048,[8929202375,13011572242,30120138258],[0xdcba98765432100760221]),
(177144088091861933333504,[17276433190,13423139928,8913737808],[]),
(170945982509994779635742,[21604945187,21683587107],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_4 : OK 13 L14 (d13_4.map (fun x => x.1)) := bat_ok (by decide) d13_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_5 : List (ℕ × List ℕ × List ℕ) := [
(173602457488670714899936,[9089610560,9000829760,9000243395,9089086340,8999977940,9089351795],[0xdcba98765432100770025,0xdcba98765431020780027,0xdcba98765432100790065,0xdcba987654321007a0125,0xdcba987654321007b0185,0xdcba987654321007c0225,0x879abdc654321007a0425,0xdcba987654321007d0461,0x78b69cda32540107c0505,0xdcba987654321007e0509,0x879abdc65432100790825,0xbc786495da13200670858,0xdcba987654321007f0861,0xadcb87654321090600870,0x23687cd594b10a0350898,0x879abdc654321007d0921,0xdcba98765431020800980,0xdcba98765432100810981,0xdcba98765431020820988,0x76b85dac43210905d0990,0xcd78623594b10a0351058,0xcd78623594b10a0381098,0xdcba98765431020831284,0xdcba98765431020841288,0x9b564273c8d10a0371290,0x879abdc654321007b1405,0x879abdc65431020801440,0x879abdc65432100811441,0x879abdc65431020821448,0xda58b76c43210905d1450]),
(171832578722906295501304,[30178104100,13652559472,25898602932],[0xdcba98764321050851460]),
(174192609045026944582136,[25899914020,8916883552,8921779552],[0xdcba98726510430830869,0x89ac6b5d4321070480878]),
(240850356614220594409502,[9089472928,9089100133,55927982627,8964985033],[0xdc5439610ba2870790095,0xdcba98765104320860181,0x2adbc8453106970840891,0xcd6547a983210b0550c90,0xdcba19876543200870e10,0xdcba98765432100881015,0xdcba9876532104089101c,0xdcba987654310208a1214,0xdcba987653210408b1610]),
(240850356614220595343582,[38785984577,8865302490,17993932215,38880232995],[0xdcba987615432008c0143,0xdc5436920ba18707b0145,0xdcba987653210408d01a0,0x62453d8b7109ac07801a1,0x87543b6d29a10c07801a4,0xdcba987651043208e01c1,0xdcba987654321008f0245,0xdc5439620ab1780790445,0xdcba98765432100900605,0xad5698234bc10705d0614,0xb962a5d8c341070370644,0x4cabd56891032705f0843,0xdcba987653210409108b0,0xdcba987651043209208c1,0xdc7548b693210a0360930,0xb95746d8c1032a0360990,0xdcba98765104320930c41,0x3dcba9876541020630cc0,0x246593a8d10bc705d0e01,0xdcba98765321040940e40,0x69bad845c3210705f101c,0x75ab96d8c431020921034,0x904532d6c18ba707b1105,0x71ab96d8c3254008c110c,0x75ab96d8c4310208e1124,0x5316028b74ca9d0791205,0x75ab96d8c431020931214,0x86bca739d105420631230,0x75ab96d8c2143008f1405,0xdc26a8b59103470371601,0x75ab96d8c103240941610]),
(227570001285659561954526,[9089612192,34523401507,55961545253,55993002021,34570586659,9000831392],[0xdc54310ba6928707a0115,0xdcba932108764508e0185,0xdcba98765432100950215,0x298a753104cb6d0820885,0xdcba98732651040960a84,0xbcda58932107640680e40,0x538a7294c10b6d0821051,0x32ba9dc871064508e1111,0x87ba9dc65321040961250,0xcd98b67543210a0391680])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_5 : OK 13 L14 (d13_5.map (fun x => x.1)) := bat_ok (by decide) d13_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_6 : List (ℕ × List ℕ × List ℕ) := [
(240850933074968602865694,[57186273827,58255820323,17993940375,8964985033],[0x2adbc4897106530840191,0xba9dc7654321080261113,0xdcba943108726509d1115,0xd3cba9876541020a3111c]),
(233771841776583220370432,[22557847958,17277925266,31684517012,22562313000],[0xdcba54981032760870039,0xdcba98541032760a01099,0xd6cba9874321050a41198]),
(228755777685330542063646,[8865371593,8869300693,17993931959,17997220229,18179670149,9036021973,18132340919,8964985033],[0xdcba98765104320970091,0xdcba98765321040980093,0xdcba98765432100990095,0xdcba987654321009a0105,0x75ab943826d10c08e0107,0x32ba98745106dc08e010d,0xba9dc7654321080270113,0xdcba94310872650880115,0x9045318a72d6bc07b0125,0xdc543ba82691070830164,0x87543a9106b2dc07b0185,0x32675ad4c108b908a0191,0xdcba987651043209b0291,0xdcba987653210409c0660,0x548d97b6c3210a0660690,0xdcba987654321009d0815,0x75ab96d8c431020970824,0x75ab96d8c214300990825,0x75ab96d8c10324098082c,0xdcba987653210409e0860,0xa9765b3d28410c08a0864,0x30ab91d4c268750880905,0x64d9c5b7a10328027090c,0xdc31087654b2a909a0915,0xdc76543a28b10908a0924,0xba9dc7458321060230a60,0x75ab96d8c4310209b0c24,0xdcba987653210409f0c60,0xdcba19876543200a00e10,0xbcd8965741032a0660e20,0x75ab46c8d1032908b0e40,0x75ab96d8c1032409e1090,0x32675dab91084c08a1091,0xdcba98761543200a11160,0xa24538dbc106970831181,0x71ab96d8c325400a111c0,0x649a85d7b1032c0551260,0x75ab96d8c1032409f1290,0xb4657ac8d1032909412c0,0xcd5678ba4321090941460,0x48d9c5b7a103260231490,0xdba9876543210c05514c0,0xcdba487653210908b1610,0xdcba98765321040a21640,0x75ab96d8c1032409c1680]),
(159988898457416840223744,[13439425204,13438932154,13617680404,8870124244,8920554064,31688514196],[0xdcba54983210760a30039,0xb675ad1049832c08b008b,0x7ab9326d10854c08c0223,0xdba93287c410650890229,0x7ab96d1054328c09e0289,0xb675ac1094328d08b0489,0xdcb4a9876521030a40c18,0xd986ba43c521070850c88,0x7ab96d3210548c0a11281,0xdcba98762154300a51380,0xdcba98654321070a61480,0xb786ac3210549d0871481,0xdcba87654321090a71580,0xdba9658743210c0561980,0xd8b7c96543210a06a1c80]),
(230821812035044850762232,[25933468452,22657342592],[0xdcba943287106508a0129,0x648dcb753210a909f01a1]),
(162344043776918832782840,[38802649894,34523403044],[0xdcba943287106508b0189,0xcdba498732106508b01a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_6 : OK 13 L14 (d13_6.map (fun x => x.1)) := bat_ok (by decide) d13_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_7 : List (ℕ × List ℕ × List ℕ) := [
(233789441563420284376073,[8668810694,17224273110,34474208073,25916914215,8668808646,17224270806,34474641314,25917082034],[0xdcba98765432100a800aa,0xdcba98765432100a900cc,0xcdab76983254100a90132,0xdcba98765432100aa0238,0xdcba98765432100ab0258,0x789b6543ca210d0950270,0xcd3596ab47210807d02a8,0xcd3569ab74210807e0330,0xcdab76983254100aa0486,0xdc53ab9621470807d04a2,0xdc53ab6921740807e04c4,0xcdab76983254100ab0506,0xdcb96543217a080950584,0x35cd2147ab960807d082a,0x35cd2174ab690807e084c,0x9bcd217a6543080950858,0xbadc32547698100aa0868,0xbadc32547698100ab0870,0xdcba98765432100ac0a11,0xcda9876543210b0340a18,0xdc75438b6a21090900a28,0xbadc32547698100ac0a41,0x70dc31428b6a950340a60,0x25914837ab6cd00570c06,0xdcba98765432100ad0c22,0x1952ab6c4837d00570c60,0x53dc472196ab0807d108a,0xb987ca2165430d0951106,0x53dc742169ab0807e1112,0xabcd54329876100aa1182,0xabcd54329876100ab1184,0x521937486cabd00571218,0xcdab76983254100ad1288,0x91256cab3748d00571380,0xcdab76983254100ac1405,0xcd078b6a3142950341406,0xcd578b43216a090901482,0xabcd54329876100ac1501,0x9adc432187650b0341580]),
(255026690558029428322334,[9073359717,21673224513],[0x157386dc4b2a90990415,0xdcba98765321040ae0950,0xdcb9876543210a0360a50,0xb9dc658741032a0360b10,0xadcb87654321090660d10,0xcd09ba187652430811015,0x674c8b5ad3210905f101c,0xcd29ba487651030821054]),
(255027984642510808301504,[9073347443,9073556288,30263290209,27121921464,47371280789],[0xdcba76098543210aa0095,0xdcba67098543210ab0115,0xcd9b43087a16250900415,0xdcba98765104320af0451,0x8753b62a9104cd0780491,0xdcba98732651040b00984,0xb9dc876105432a0390b40,0xdcba98732106540b10c81,0xcd9b87432a610509c0c84,0xdcba98754321060b20d40,0x5dcba9876321040650d80,0x53872104cb6a9d07d1015,0xc8ba95d107632406b1043,0xdcba98765104320b31051,0xdcba98754321060b41070,0xdcba98765431020b51214,0x918cabd54763200591230])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_7 : OK 13 L14 (d13_7.map (fun x => x.1)) := bat_ok (by decide) d13_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_8 : List (ℕ × List ℕ × List ℕ) := [
(255027264314876480614430,[57187321635,44305688897,8866089686,17994988968,17996241813,9089491061,8872438901,18165059733],[0xdcba76320985410ad00a5,0xdcba98765321040b60150,0x8732d45ba1096c0af0151,0x23785bd4a9610c0af0154,0xdcba98765104320b70281,0xdcba98654321070b10283,0x7835a9210b64cd07b0285,0xdcb987a321064509302a1,0x7642c53d9b810a05d02a4,0xdcba98765104320b80311,0x239b8764510acd08e0381,0xdcba98765321040b90450,0xdc9265843ba1070820454,0xcdab65432981070b50464,0x7642c53d9b810a06004a4,0xdc546b8a9321070960550,0x24673dc5910b8a06008a1,0xabcd76985103240b90910,0x29cd8465310ba70820911,0x45cd8a6b9103270960950,0xbadc43652109870b50981,0xdc758b432106a90930a81,0xdc75b8432106a90920b01,0xbcda65874103290640c50,0xadcb87654321090640d10,0xdcba98765321040ba0d40,0xabcd76985431020b71024,0x538721a904cb6d07b1025,0xabcd65984103270b1102c,0xabcd76985431020b81054,0xb93264875ac10d08e1064,0x24673dc5910b8a05d10a1,0x9bcda38726410509310a4,0xa936b87dc5410204d1213,0xdcba98765432100bb1215,0x639a7db8c1054204d121c,0x75a943b826d10c09b1224,0x9a57b8432106dc09b1281,0xcd758b6a4321090a212a0,0x57cd438b26a1090931424,0x57cd43b826a1090921444]),
(230231525373185536273888,[8929263834,8929333449,8863204314],[0xdcba98765432100bc0061,0xa9bdc6587432100bc0091,0xdcba98765432100bd00a5,0x105876b9adc24307d0505,0x875109a6bdc24307d0c05]),
(230231525373185536438022,[8863274441,8863205338,30158628529,21683616294,8869169621,4339390404,43164714275,30221122856,4342654356,55996139299,8872303783],[0xdcba98765413200be0053,0xdcba98765431020bf0298,0x52a937b8c6d10405802b0,0xdcba98765234010bd0451,0x70dba54329168c0ab0509,0xdcba98765431020c0050c,0xdcba98765432100c10541,0xdcba98765431020c2090c,0xdcba19876543200c30a30,0xbad7032549168c0ab0c09,0xa9bdc6587431020c00c0c,0xa9bdc6587432100c10c11,0xdcb876543201a90950d01,0xdcba98765431020c40d04,0xa9bdc6587431020bf1068,0x93a528c7b6d10405810e0,0xa1bdc7698543200c311c0,0xdcba98765431020c51224,0xa9bdc6587431020c51284]),
(230231525369062367669728,[9089296644,8929466889,17357546961,55996150564],[0xdcba98765432100c60091,0xdcba97865421030bf0093,0x23b017586a94dc0c100a5,0xa98dcb5406712308f0119,0xdc643ab591028707e0191,0xdcba98765432100c70261,0x105349b6adc28707e0291,0x10b9a5364872dc09502a1,0xdcba98765432010c60461,0x81c062435ab97d0ad0505,0x30c9ba1627548d0900509,0x876a943b5102dc0950511,0x4369a57b8dc2100c70541,0xdcb1a9876543200c80584,0xdcba98176543200c90807,0xdcba98765432100ca0825,0xcd632985a4710b0b50a18,0xab36054c28197d0ad0a21,0x547a168b9dc3200c80a30,0x4369a57b8dc2100ca0c05,0xbad6032548179c0aa0c09,0xa981065b7234dc0c10c11,0xdcba98765431020cb0c18,0x8150642d3ba79c0aa1025,0xa3b245768dc1090cb10a4,0x824573c6ab910d0921148,0x47523a869cd10b0b51184,0x756b921ca3048d0901221,0xb9675ac438210d0921248,0x674cd058ba912308f1281])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_8 : OK 13 L14 (d13_8.map (fun x => x.1)) := bat_ok (by decide) d13_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_9 : List (ℕ × List ℕ × List ℕ) := [
(227570008040237615287518,[30245211427,55961545253,54231386147],[0x10587436b9a2dc07d0055,0x32bdca987106450921051,0x84a75b9106d32c0981244,0xb4d578c6a1032909c1250]),
(227575194508041019584542,[44304518435,9089100118,54229288483,8964331978,9089100133,8964327898],[0xdcba98765432100cc0045,0xdcba98710654230c10065,0xdcba98765432100cd0095,0x4369a5710b82dc0c70245,0xdcba98765342010cc0485,0x87dba43521096c0b50521,0xdcba98765104320ce0581,0x2354a96dcb71080af0a24,0x658a9b7dc432100cd0c05,0xbad8743521096c0b30c21,0xdcba98765431020cf0c24,0x108a9b7dc654230c11045,0xa9bdc6542871030cb1064,0x52487d3ba1096c0b31091,0x658a9b7dc431020cf1094,0x659dc8b743210a0ba1160,0x524bad3871096c0b51181,0xdc94a5623b71080af1214,0x87b439adc521060781224,0xa98dcb564321070911260]),
(233771858939959730764800,[57244029240,13438864730,22562749330,13438928090,22778319656,8922639440],[0xdc8a32b7496105094002b,0xdcba98761053240c300a3,0x547a68b91032dc0c802a1,0xad97bc6543210806102e0,0xdcba76543210980d00419,0xdc8a32b59410670941029,0xbda9c61054328704d1099,0xd4cba9876521030d11198,0xdcba98654321070d21280,0xb967ac3210548d08c1281,0xdcba98764321050d312a0,0xdcba87654321090d41380]),
(228452571847870134853112,[13652564128,13599099088],[0xdcba94876521030d50d00,0xdcba98654321070d61600]),
(238489613730263539614200,[13439190746],[0x824756dc3a10b909b0129,0x84a756dc1032b90980521,0x576b4da910328c0a208a1,0x57db46a910328c09c0c21,0x4dcba98765210306a0ca0,0xdcba98746521030d71240]),
(229641229418241043439552,[13439190234,13439392329,13438867914,13438868634,13439192394],[0x5932bca467108d0930189,0x95c2734a6b108d0930509,0x5d64c7b89a21030d30588,0x2b35946ca7108d0930829,0x574b26a3c9108d0930a11,0x9ba7264c35108d0930a21,0xdcba49876521030d30a30,0x27c95a634b108d0930c09,0x4c65d897ba21030d30c28,0xb24573c6a9108d0931141,0x72a9bc3645108d0931181,0xc485a679bd21030d311c0,0x756b943ac2108d0931211,0xb9675ac432108d0931241,0xcd9a5b786421030d31250]),
(169470247072401257930232,[30211662629,27179596938,22657354248,30211847762,8921783680],[0xdc8761054b32a90a108c9]),
(74381852231868425961472,[21583012921,13438842326],[0xd9876c210543ba0a500f1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_9 : OK 13 L14 (d13_9.map (fun x => x.1)) := bat_ok (by decide) d13_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_10 : List (ℕ × List ℕ × List ℕ) := [
(226916864521858240499960,[13029727271,8865950854,34416483367],[0xdcb4a9658721030580894,0xdcba98765431020d81094,0xdc1ba9876543200d910c4]),
(240860868548181549789952,[8864128134,8871185735,4341581187],[]),
(227580371831476910672926,[34456292643,21620673827],[0x9bdac2871465307e0095,0xdcba98765321040da10d0]),
(234956616547267730574558,[27238058560,31759582123,27119634603,27240152128,31760010403,18161719136,47457067381],[0x142b3a068795dc0ac0055,0x142b3a086975cd0ac0215,0xcd9b4a810673250c90344,0xdcba98765432100db0415,0xdcba98210765430d80445,0xc783ba9d2105640cb0611,0xdcba91876543200dc0740,0x357d8c2104ab690c40845,0xa7b69dc10325480b408b0,0xdcba98732651040dd0944]),
(227212013412200020201720,[8862025387,54495880337,51732632356,48261768593,48261862688,48062634533,9038950582,8915501227,47457051697,4332177579,8865942438,8869084342],[0xdcba98765431020de0054,0xdcba98765432100df0055,0xdcba98765431020e000d4,0xdcba98765431020e10154,0x168d9c357a024b0ac0229,0xdcba98765431020e20344,0xdcba98765431020e30428,0xdcba98765432100e40429,0x357d8c496b210a0c40528,0xa23158794dcb060aa0609,0x375cbd4a8621090c50628,0xdcba91876543200e50704,0x9bad6743c521080570708,0xdcba98765431020e60720,0xdcba98765431020e70854,0x7a8c9d4365210b0b30883,0x357d8c21b604a90ca0889,0xc8745321b60d9a0ca0891,0x9ab8cd436521070570894,0xdcb1a96587432005c0898,0x375a69d48b210c0c008d0,0xdcba98734521060d80928,0xdcba98765431020e80944,0x79adbc2465380107d0c09,0xdcba98674521030e01054,0xdcba98765431020e91228,0xdcba98765431020ea1304]),
(165542820163223837622208,[52093487687,52093551527,8871431043,30210616357,9071264935,8871455620],[0xdcba93287651040d90017,0xdca983275104b60da001d,0x16d9c42537b80a0ac0055,0x37a69104c8b25d0c20215,0xdcba19876543200eb0603,0x37a69104db852c0c20815,0xdc3ba98547610205b090c,0x46d8c5a32b71090c90944,0xda89c76321054b06b09c0,0xdca98327610b450da0a11,0xdcba93284561070d90a14,0xdcba93287651040ec1214]),
(234956616551682822638814,[30211908449],[0xdcba98210765430ea00c5])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_10 : OK 13 L14 (d13_10.map (fun x => x.1)) := bat_ok (by decide) d13_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_11 : List (ℕ × List ℕ × List ℕ) := [
(283344512335434775003561,[],[0xdcba98765432100ed010a,0xdcba98765432100ee0114,0x8a79b6cd4321050db0225,0x943ab572618cd00580245,0x124865a03c97db0aa04c1,0x1a674532db8c90c70641,0xa32b04615d79c80ac0831,0x124683705db9ca0a90885,0x614b2cd7a59830e40a21,0x54a62813c97db0aa0e01,0xdcba98765432100ef1025,0xdcba19876543200f01031,0xd67cba984321050db1045,0x142603ba5d79c80ac1091,0xd21cb6407a59830e410c1]),
(283344512335434772906409,[17320561109,8754793076,34434962834,38799590523,47453410728,42976134779,51730753873,8817706612,38831047547],[0xdcba98765432100f10114,0x186247cd9a350b0ab012a,0x7bc2458a396d100e1018a,0x321579b04d68ca0c101c2,0x8a79b5cd4321060db0226,0xdcba98765432100f20232,0xdcba98760432150f10252,0xdcba98765432100f30451,0xc56d940ab3287109504d0,0xcda89172506b430a9050c,0xac5849d13b62700e705c0,0xcd9871b042653a0c10740,0xc87d2513b64a900c40838,0xc65d9310b4287a0950928,0x810c5d279a34b60a90984,0xa7546cd98321b0ab0b20,0x195d4c8a3b62700e10f00,0xdcba98765432100f41045,0xdcba98765432100f51051,0x14829b765c3ad00f310d0]),
(283344512334955617715625,[34640076231,54501087825,30229478274,38682478651,34558007668,47389644231,38785417905,38823772795],[0xdcba98765432100f60112,0xdcba98765143200f70145,0xdcba98764532010f20192,0xcd9780ba2465310c701c2,0x8a79b6cd4012530db024a,0xdcba98760432150f60254,0x7c460821b53d9a0f3048a,0x5127960bac48d309004c8,0xd9bac8530761420f20512,0xdcba98765432100f80648,0xb820c17ad3564907e0650,0x1583a492db7c60cd0740,0xd76cb805a413920ab0815,0x760c42813a5bd90f30825,0xa32b04815c97d60ac0831,0xdcba98765432100f90834,0xa5c84b0731d6920df0905,0x13086a594db7c20c10b04,0xab8397dc5621040ca0e08,0x1dcba9876543200fa0f00,0xdcba98765432100fb1015,0xdcba98765432100fc1031,0xdcba98765432100fd1045,0x14029cad5673b80f4104a,0xdcba98765432100fe108a,0xdbc1258a9367400ea1091,0xdcba98765432100ff10c1,0xd12c37046895ab0e410c8])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_11 : OK 13 L14 (d13_11.map (fun x => x.1)) := bat_ok (by decide) d13_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_12 : List (ℕ × List ℕ × List ℕ) := [
(283344512300250402914729,[],[0xcd3ba89720564107e010e,0xcda8917250b6340a9018c,0xcd3ba06428597107e01c4,0x14029cad58376b0ef0225,0x8a29b1cd7654300d80226,0xd9bac8537061240f20232,0x8a29b643715cd00d80245,0xd9bac0127865340f20251,0xcbad398756204107e041a,0xc89da712b650340a90452,0xcbad360459287107e04d0,0xa84c52b76d39100e8050a,0xdc1b0a987654321000514,0xa84c5d91623b700e805c0,0x2791a8dcb650340a90612,0x2791a603b85dc40a90650,0xdac9b5836170240f2082c,0x12940acd37586b0ef0831,0x89ba2c1d5476300d80838,0xdac9b1026578340f20885,0x89ba24635c71d00d80891,0x21a79d8c50b6340a9090c,0x21a790635db8c40a90984,0xdcba98765432101010a21,0x4036adbc28597107e0b04,0x46a03bdc59287107e0e10,0x195d4c8a3b62700e80f00,0xdc1ba9876543201021025,0xdc0a987654321b0ef1026,0x68b794215c3ad0101102a,0xdbac18974365201021031,0xda9c078632541b0ef1038,0xdc0a942158376b0ef1045,0xd12cba987654300d81046,0x38b5c9ad7061240f21052,0x35c8ba9d6170240f2108c,0xda9c024137586b0ef1091,0xdcb129a85476300d81098,0x68b79cad54321010110c1]),
(283344727700626086671104,[8872225349,27327040288,4342500451,18166675744,27124677928,17995767079],[0xdcba98765431021030114,0x124865a3c970bd0aa0115,0x7b9245d3c6810a0e70194,0xcda894b32671050c801c4,0xdcba98762341051030254,0xda9cb7843651021030414,0x18624a5973c0bd0aa0415,0x724b9d5683c10a0e70454,0xc89dab467321050c804d0,0xac5849d3b621070e80514,0xa84c5d9623b1070e10614,0xdcba98765321041040650,0xda9cb7834621051030894,0xac5849d3b621070e10914,0xda9cb7832651041040984,0xdcba98754321061050a03,0x7a8659c32104db0b00b01,0x765a8c910324db0b00e01,0x1dcba9876543201060f00,0xd78cba954321060dc104c,0x79c8adb65431020fa1054,0x78a9cbd43651020fa1094,0xdcb789a32541060dc10b0,0xdcba987326510410710c4,0xda9cb78653210410710d0]),
(283344404283955084919032,[],[0xca64d58b7391020dd0107,0xb82c0d7931a56407e0115,0xdcb9a4705863210f80185,0x1a76c592438bd0c701c1,0x8a79b3cd6541020dd0223,0xdcba98765403210f80229,0xb820c17a3d956407e0231,0x1a674532c98bd0c70249,0xdcba98765432101080411,0xbd7a68c95341021000413,0x124683705cd9ab0a90415,0x12486c7d5309ab0a90431,0x8c5102d74369ab0a90451,0x375a4bc286910d0cb04c8,0xcd3ba89721056407e0505,0x6351d2074c89ab0a90511,0xdcba987165432010405c0,0x635d1c084279ab0a90611,0xcd3ab19028756407e0621,0xdcb9a5746813201040648,0x569b7d8c43210a0ce0740,0x7c230496a158bd0c70825,0xa864d519bc73201040834,0xab83972c56410d0cb0838,0xdcba98765432011080889,0xab89362457c10d0cb0894,0x4b7ac9d5863210f80905,0xdcba98765431021090984,0x4ba78965cd3210f80a21,0xdcb9a4735861021090a28,0x9ca654732108bd0c70b01,0x2b54c6a987310d0cb0d80,0x2b5c47a386910d0cb0e08,0x18b79cad6543201040f00,0x64209135ac78bd0c71029,0xbd4526c893710a0ce1034,0x956d1c47b8a3201041038,0xd37cba986541020dd1043,0x68b79cad5403210f81049,0xa127c80b3d956407e1051,0x64290c37a158bd0c71085,0x9561d84abc73201041094,0xc7829b3a56410d0cb1098,0x68b974a05cd3210f810c1,0x945d6c37b8a10210910c8,0xdc4762815309ab0a91411,0x139bdac28756407e1441])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_12 : OK 13 L14 (d13_12.map (fun x => x.1)) := bat_ok (by decide) d13_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_13 : List (ℕ × List ℕ × List ℕ) := [
(283344980604516434329630,[21601828136],[0x614b2cd37a5980e40115,0x4b61c2d3597a80e40415,0x75c60bad9812340ff1015,0xdcba987653210410a10d0]),
(283345017370739785961720,[35363236209,49455048593,8867600051,35363322144,13115008385,49455142688,47449713281],[0x40139876a2b5cd0f80115,0x65248d7cb3910a0cf0154,0x760c4281b593ad0f30215,0xd6c7b20a1934580aa0415,0x6d3102ba79c4580aa0605,0x679b8241c503ad0f30611,0x4ba78963215cd0f80641,0x569b7d8c43210a0cf0740,0x4b61c2d78395a0e40889,0xd9acb7435821061090988,0x2d3574ba96c1080b30d80,0x965ca7432108bd0ca0e01,0x18b79cad6543201070f00,0x690247a3c158bd0ca1015,0x8146ac9d75b3201071054,0x40372c1d68b95a0e41089,0xd2c9b47a5631080b310c4,0x9d2547b3c8a10610910c8]),
(264678938704933634028318,[39208789448,9068459674,9068127929,8868490181,34539129123,9020950154,8871569573,9021269704,43142695971],[0xdacb89743651020f00017,0x678bacd32549010fc0115,0xdca98765432b010ef0215,0x4586c7a329b10d0c80384,0xdacb78632549010fc0815,0xdacb89734621050f00914,0x9d564c732b810a1040b04,0xac76584329b10d0c80e04]),
(283418299311731492259241,[39053853616,47657817543,40544319666,45373013170,47721780648,49393538247,39099351931,40535044776,39053729971,39099810736,54500874900,47721784713,39053210536,47657829753,49404794772,54493815945,45366887035,39053730736],[0xdcba987654321010b0015,0xdcba987654321010c0035,0x8ca120db3697450c10055,0x812cad0b9736450c10095,0xba045136972cd80ad01c2,0xb0ad2c183697450c10215,0xdcba98765123040ef024a,0xb45a03162c97d80ad04c8,0x68b794215c3a0d101050a,0x64209135ac8bd70c70648,0xbd20a1c89736450c10815,0xda9cb7862351040ef088a,0x609423158bacd70c70982,0x75c60bad8123490ff0a21,0x61035a4b972cd80ad0b02,0x635104ab2c97d80ad0e08,0x68b79cad54321010c1015,0xda0bc6572381490ff10c1]),
(146464842349031418764792,[13439129500,40919806266,8913410444,8920014200,36403034898],[0x987654d32cb10a10d004b,0x987632bc54d10a11a005b,0x7698b1032c54da10d00c9,0x7698d10c5432ba11a00d9,0x87c921065bd43a0d4020b,0x87ab210965d43c11d021b,0x76db109328a54c06b024b,0x76ca91054832db0d002c9,0x76da54321098cb04e03c1,0x43a9d6587c210b0d106c8,0x21dcba9876543010e07c0,0xda7698c210543b04e0847,0xca7632d548910b0d0084b,0xc987d4365b210a0d408c8,0xdb76a54328109c06b08c9,0xab87d43965210c11d08d8,0xdcba543210769810f0a01,0xcdb8543210976a10f0a03,0xca9d210438657b0460a09,0x89c721065bd43a0d20a0b,0xca9d210843657b0450a19,0x9dca210543876b04b0a38,0xbadc769210543810f0a40,0xd9c765b210438a04f0a41,0x9dca657438210b0460a48,0xa87b10c549326d0b40a49,0x9dca657843210b0450a58,0xb8cd976210543a10f0ac0,0xc789d4365b210a0d20ac8,0xdc21543876ba9010e1807,0xa94321087cd65b0d1180b])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_13 : OK 13 L14 (d13_13.map (fun x => x.1)) := bat_ok (by decide) d13_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_14 : List (ℕ × List ℕ × List ℕ) := [
(90011321745598356258846,[45377359175,36250430505,17999424421,8871439237],[0xdcb543210a98761100035,0xdcb32a987651041110054,0x35210a87b4c69d0af0055,0xcdba93287106541110111,0x532a8107b694cd0af0115,0xdcba98765321041120150,0xba972d65c1034809b0151,0xab9d6725c3410809b0154,0xdcb543210a98761130405,0xdcb765432a91081140407,0xcdb54763210a98114040d,0xdab9854321076c11b040f,0xdcb3210a9876541150415,0x9cd3210b87654a1050417,0xc9d1032b85476a105041d,0x976543210ad8cb1130435,0xdcb32a910876541160445,0x8bd109a32c65471130447,0x87654ca9d3210b0470453,0xc9d10a4b7563280b10454,0x35210a87b4c69d0b30455,0x1dc98ba763254006204c3,0xcdba93210658741160505,0xb8d9a103254c67113050d,0x9cda410b7325680b10511,0x532a8107b694cd0b30515,0x786ca549d1032b047051c,0xa8734c6105db290b80545,0xdcb9a7864321051120550,0x9cda534b2106780b70551,0xc9d34a5b2671080b70554,0xb9a6c103254d7804d05c1,0xd1cba987654320062070c,0x9ba106c32d754804d0744,0xdbca98721654300d107c0,0xcdba43278105691110911,0xba974d65c321080980950,0x9b8ac54321076d0d009c0,0xdcb32a478561091111054,0xab9d6745c103280981150,0xb9854ac327610d0d01340,0xdc1ba9876543201171830,0xc9632a87b1054d0b21850,0x9c6a8327b5410d0b21910,0xca68b79105432d1051940]),
(79996476547826047352862,[18179588183,17997072743],[0x68d9c4210537ba0a80145,0xdcba93210876541180805,0x57d8c32104ab690be1105,0xdcba95432871061191204]),
(80032946696787081134110,[43157376291,17997072999,21586193217,17997196421],[0x54921a70b863cd0ab0055,0x9b7cda628105430e60151,0xd1cba98765432011a0530,0xd43279510bc68a0e10845,0x5748c3210d96ba0be0a05,0xdcba198765432011b0a0c,0xdcba987321065411c1141,0x76584ac10329bd0c31841]),
(134039522209849606905336,[13439326380],[0xa4b768105c329d0b10489,0xd4c9ba876521030d40498,0xdcba948765210311d0b00,0xb59467ac10328d09410a1,0xdb94ca876521030a710e0,0xd9acb8654321070d61500]),
(28862504654869316509176,[],[0xdcba987543210611e0a80,0xc9da7b821054360750d00,0xdac97b854321060751300,0xcdab978543210611e1440]),
(4650865360958815731712,[13438915688,8916342360,8913256551],[0xa98765d43b210c0d1004f,0x87db65c210943a0a70243,0x87dac65210439b0a702c1,0xdb8721065c943a0a7080b,0xda87210c65439b0a70819,0xcdab543210976811e0a03]),
(227212013412201085559288,[8916077478,8915037319,13439059627,8864894119,13438990458,8919219382],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_14 : OK 13 L14 (d13_14.map (fun x => x.1)) := bat_ok (by decide) d13_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_15 : List (ℕ × List ℕ × List ℕ) := [
(66681251098882212651512,[13438983288,13439051465,13439375016,8919226312,8921315750,13439236294,34521305892],[0xd674325a8bc1090ec002b,0xd67432a58910cb0ec0829,0xdcba439876210511f1828]),
(4664988649390249607168,[13438915688,22649422139,22659842859,8916342360,8913256551],[0xdba9876543210c10e003f]),
(38907782050894439673856,[17996197009,8869268339,4334008903],[0xd643a795210cb80e00151,0xd46395a72cb1080e00154,0xdcba987615432012002a0,0xdcba98765321041210340,0xda927654310cb80ea0c11,0xd9a254763cb1080ea0c14,0xdcba98765321041221150,0xdcb1a9876543201231c10]),
(42225170835125932494016,[27240516611,17995754277,43088423265,17995999073],[0xdcba98176543201240283,0xd463592cb107a80e20291,0xd643a7210cb5980e10305,0xdcba98732106541250381,0xdcba9187654320126044c,0x16593ad2084bc70f30815,0xd463952bc1078a0e00891,0xdcba98732106541271181]),
(40088373670512339349504,[8869202803,8864089763,8866083750,17996197009,8869268339],[0xdcba89674321051220350]),
(71064344949740816315136,[4338508709,4339491717,4338459782],[0xdcb5432a9871061230017]),
(66403670464263975883000,[9038755939,9038756150,43503817576,9039155315,8869289080],[0x9dbc6542873a010c10115,0x9bd782a345610c0e60644,0x28463a5c79d10b0f70704,0x3c8d724ab691050c21244,0xd764c18b5a93200ec1844]),
(42261935970890136161472,[30127776805,17992608549],[0x9bd73ac10824560e60145,0xba76cd892103450fa0851]),
(67067753004283342212126,[21685806913,38794251043,17991968200,21685685539,51630653811,38794373697,34517762467],[0x9bd7863ac124050df00a5,0xdcba98716543201280113,0xdcba98765432101290115,0xa478d5cb63210910a011c,0x5a89b72dc603410cd0185,0x2846a35db1097c0f704a1,0x94d7856ac3210b0da0740,0x8752ca9db603410cd0815,0xd693cb7a8124050df0825,0xd497cb6a8321050dd0883,0x60ab795cd812340f80885,0xdcba987651043212a08a1,0xd596c47a83210b0da1250,0x4325b86da1097c0f71821])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_15 : OK 13 L14 (d13_15.map (fun x => x.1)) := bat_ok (by decide) d13_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_16 : List (ℕ × List ℕ × List ℕ) := [
(146422869082311078032128,[8864506985,45371565921,27113675682,27121532202,8872348003],[0x246103a5c798bd0f70055,0xc9a6d5432b71080b20107,0x9bca5341078d260cf0145,0x6428b795c3a10d0f70154,0xdab547632c81090650307,0xa9c10b732546d80b20341,0xbad10c832765490650343,0xdac5476983210b11a0c30,0xdab9832765410c0eb1430,0xcad1032987654b11a1830,0xdb876549c3210a1261c10]),
(67054937137225756953630,[45505200147,21652253505,43042155329,17990919865,40812760099],[0x364275da910b8c0c50151,0xba769234510cd80fa0611]),
(46984302449361734864064,[30127776805,44644407112,27292374151,17992608549],[0xd5c46ba10329871270941]),
(40121786445694824247296,[18080148481,18165891472,18077565609,17996000401,18165633624,17991018657,18078155152,18077500073,22599511201,18165567832],[0x9dbc46875a21030ce0027,0xdc9b876541032a11c0780,0xd7648c95b1032a11c0950,0xd9ab845673210c0d91310,0xd9ab876543210c0ec1380,0xd76489a5b3210c0ec1910,0xdbca769854321011f1980]),
(74434357482483032896286,[36419159699,27274520737,40349674113,45214943587,27121519399],[0x643108b795c2ad0f90055,0xc5adb10329876411a0630,0xca5bd32107698411a09c0]),
(71100805986770891584286,[39360823383,9036005463,39360880773,8868293509,45367004263],[0xd47bc10956832a0e90115,0x9bd76108a3254c0dc0413,0xc9a328d765410b0590b40]),
(40122366847096801619968,[8864351907,17996262481,22028792743,44073914712,22028728903,18158295072,8952985408,44073850152,8870261670,8948790439,18165633624,8864089779,17994989992,17996197009],[0xa542963dcb71080b50027,0x476c29d35b810a0f70154,0x7bad49c65103280c30550,0x43256d97c10b8a0f70681,0x9bd8a45673210c0e50710,0x7645ac9bd321080c30780,0xad9c4365210b780b5080d,0xd5c4b69871032a1271510,0xd8b7c96543210a1271700]),
(96129446646581992012289,[4372221363,4489324084],[]),
(95908085858228805156608,[39404524352,17241844007,9071269972,12960520487,9017805651],[]),
(96129446681766362003977,[13634979984,22439664576,52379554949,39548142002,22315371456,13510686864,39672893762,39672889682,13634672724,39673024577,52504318994,13634928789,22439637186,13509900489,13510492344,22439578401],[0x314d8a6205bc790ee0a50,0xd8a31426c7b0590ee1122])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_16 : OK 13 L14 (d13_16.map (fun x => x.1)) := bat_ok (by decide) d13_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_17 : List (ℕ × List ℕ × List ℕ) := [
(95908085858503683190304,[8955464496,8951937216,9062880389,9018524755,9021971267,22028728521,9071269957,8946501817,8945453961,39208596932,22029126456,52093490564,22028729481,39208598612,8871250835],[0xdcba987654310212b00c3,0xd5b4a672c3910810208d0,0x9a8d7b5463210c0d80b10]),
(98641658341826083160064,[4331963991,4341328085],[]),
(95008803285554337913856,[17272238886,8866978996],[]),
(85577905377870329650176,[17272238886,8866978228],[]),
(40117925022405871034368,[8908995158,13438928039,13439235270,13439358628],[0xdcba982176543012c0618,0xbdac769854210312c1860]),
(85582517055092664015872,[17272238886,8866978228],[]),
(78475624341022297817592,[34467828516,30210609956,25915642660,47352730404],[]),
(161501255068200103588550,[8863075768,4336180406,4341405814],[]),
(161501255066001080325772,[8611417528,4332178872,30085926323,51560745331],[0xcdb1a9876543201000843]),
(171813103791525547855910,[47342257187,38749193251,17270163752,21545730488],[0x8ac5b67d4931020da002b,0xcdba98765431021000053,0x8acd93754b61020da0303,0x523cad6948710b0f00494,0xb9a3cd876541020d90498,0xc82adb659731040bf04c8,0xb9a754836cd1020d90514,0xc825736a9db1040bf0544,0xbdc9a8356721041000548,0xbdc8974365210a1020894,0xcda9876543210b0f00898,0xbd54c6a738210912b08a8,0xdcba987654321012d08c4,0xdcba987654310212e08e0,0xcda5326948710b0f00914,0x3dcba9876541020d90918,0xabdc28659731040bf0948,0xdcb6437a59810212e0a44,0xbd5782a43c610912b0b04,0x634dbc7a59810212e10c4,0xd398ca754b61020da1403,0x728b5da43c610912b1484]),
(161501256194083575459840,[4334017607,4341331270],[]),
(22678081369350790971392,[8865949256,4332939381],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_17 : OK 13 L14 (d13_17.map (fun x => x.1)) := bat_ok (by decide) d13_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_18 : List (ℕ × List ℕ × List ℕ) := [
(161501327126687494772365,[4359306362],[0xadcb78623459100ee0016,0x8ac5d9267b34010e40381,0xa89b2cd76543010df0445,0xadcb78632541090ee0843,0x2dcba9876543010df0885,0x670c1b2d3895a40f40911,0xdcba987654321012f0981,0x12bc607d3895a40f41051,0xdbc36547a1982012b1111,0x6823174c590adb1011301,0x978adbc654321012f1441,0xd2958ca67b34010e41601]),
(161501327126687494739597,[4355312549,8671361206,42984854683,47420002626,12953831336,17305880243,34540393009,4449480136,42969125787,8812673402,13097858436],[0xda846c713b95020f300aa,0xda184b362c95070f9012a,0xdcba987654321013001a2,0x2186c7d50a94b30a9021c,0xcd76281059ab430a9022c,0xdc783b14a259600c50381,0x8ac5d9167b34020e40382,0x67c4d8a319b0520f30415,0xa89b1cd67452300e0044c,0x8dc3a06297541b1300454,0xadcb78632541090ee0843,0xadcb786325410910c084c,0x1dcba9876543200e0088c,0xa6038cd925714b13008a8,0xdcba98765432101310928,0xadbc65732180490fe0981,0x810273cb5a69d40f30988,0x43b8d1a269c0570f91015,0x978adbc56341201311054,0x978adbc56341201301411,0x675cabd23814090fe1442,0x7c328015b6ad940f31444,0xd1958ca763b0420e41601,0x31b8d7ca4526900c51602]),
(161501327126687698204293,[18182408816,18011113376,30336728516,49933290802,4359306362,47325542561,4359435354],[0x8cd9b2a65107430bf001e,0xdcba9876543201130006a,0xd6015c84ab73920aa0215,0xdc89172536ba040ab0305,0xd8076ca92345b11300314,0xdc98461537ba020aa044a,0xd7025c91ab63840ab0468,0xbcd36045782a1907e0494,0x14a7d2c65903b80ef04a2,0xd9042a137cb6850f604b0,0xb0145c36a287d907e080b,0x1dcba9876543200e2088c,0x750a368d14c2b90fb08a8,0xda8139426bc7050f60903,0x12b8d4a630957c0ef0911,0x76b8d5a32c41090fb0984,0xd9648c3170a52b0ff1441,0xd08139426bc75a0ff1601]),
(161501327125656939606724,[4414823606,47281450312,12957756360,17232407736,34540393013,30087042246,4414821302,43097691317,18182801936,13011042741,17205278658],[0xc7065dab1234980f30254,0x634872ba15cd900e6040b,0x7dcb905a1236480ab0454,0xd9513a827cb6400f204a2,0xd9013a827cb6450f104b0,0x7dcb904a8321560ab080b,0x341720c6a8bd590f90823,0xdb2a4c893561700c00854,0x8124a5b973cd060ab088a,0x1dcba9876543200e6088c,0x83045671da2c9b0fb0894,0x768bacd31459200f20905,0xdcba98765432101320922,0xadbc65723814090f90982,0x769b5c3d10a8240f51054,0x768bacd31409250f11105,0xd8056ca29317b41301214,0xdc2719458a036b0fb1403,0x971a2b56d308c41301450,0x316897a4d52bc00c01602,0x1635a4b972cd080ab1604,0xdc231a4569078b0f51610,0x143ab965c207d80f31640])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_18 : OK 13 L14 (d13_18.map (fun x => x.1)) := bat_ok (by decide) d13_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_19 : List (ℕ × List ℕ × List ℕ) := [
(161501363155484513776326,[9038256448,9035169028,43634496688,8869492436,35444174001,8869742260,9006912688,9006920854,43680650368,43503901003,43503959428,8869492356],[0xab2d496c5381070cb002b,0x2584d3ca67910b0570384,0xdb2a4c893561070c00390,0xcdba98762341051020494,0xadbc65723810490fd0981,0xdcb2a98675310412e1114,0x9a56247c83d10b0581304,0x675cabd23810490fd1441,0xdc34285a67910b0571604,0x48cad2b93561070c01610]),
(161501363155483708437190,[43634496688,47593978016,48338858656,45134156208],[0x768bacd32549100f6001a,0xa368d0c15b29740ac002b,0x438ba9d6217c500f60091,0xa386cbd15027940ac00a3,0x538ba9d6107c420f2021a,0x768bacd31459020f20291,0x768bacd32459010f2041a,0x538ba9d6207c410f20491,0xadcb78631459020f50614,0x25b4c3d96078a11320823,0xdcba9875634102131082a,0x2168d9c357a0b40ac0889,0x2186c7d359ab040ac088a,0x1dcba9876543200e9088c,0xdcab739568401213108a1,0x79b4c8d56a230113208a8,0x47cba38d6219500e91023,0xdcba98765432101331054,0xdcab74965831201331114,0x8964dac127035b0db1304,0x8946c7d12a053b0db1444,0x386d5c2479ab10341604,0x53cb796d10a8420f51610]),
(171813234396120902130720,[9051625808,8956119472,40067148977,8913468761,8913277083,47798670483,47798523348,22029108148,22028716948,13113108401,17324320337],[0x67c1b2d389504a0f40055,0xad024136859bc70ef0129,0x128d4a63095bc70ef0145,0x2187b63dc5904a0f40429]),
(161501363155484784276100,[49965714817,4336179894,48370853761],[0xdcba987654320112f002b,0xadbc65723810940fd0055,0x79b4c8d56a230112f0215,0x76b8d5a32c01940fd1023,0xd976ba521430c81291441]),
(161501363155484750721732,[47594316546,48370911136,47688503856,49954180387,13026773685,47593975971,49965714817,43498658113,13011042741],[0x89214b0d5a367c0e4002b,0x35120cba6478d907e0305,0x8679cad5123b041010494,0x501abc964287d3095080b,0x97a8c3d65b04211310823,0x438ba9d6217c050f60905,0xc8245036bd9a170ca1441,0xdcba98765432101341450,0x25ba9176d3084c1301610]),
(171813211877916611138569,[],[0xdcba9876543210135002a,0xda86c732b954100ee004c,0xadc7863254b9100ee0052,0xcd619453807ba20ac0305,0xdc9461537b80a20ac0491,0x219d0a36bc84750f20541,0xadc7863254b0190ef0891,0xdcba987654213012e08c1,0x416d9c537b80a20ac0911,0xdca7495680b1321330a41,0x210d5a37cb48690f40b01,0xcd49a756b1803213310c1,0xda86c732b054190ef1205,0xcd98ba7621543012e1241,0x149c6d53807ba20ac1405,0xda520137cb48690f41481])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_19 : OK 13 L14 (d13_19.map (fun x => x.1)) := bat_ok (by decide) d13_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_20 : List (ℕ × List ℕ × List ℕ) := [
(171813211877908289639433,[8646876058,12919888314,47303676497,38701146966,17270229912,21543242168],[0x67cd8a32b954100f1004c,0xda86c7319b45200f10052,0xa92cbd437856100c2012a,0xcd538149276ba00c20306,0x4106385d97a2cb0fc0322,0xcdba29418765300c20415,0x1438065c2a79db0fc0491,0xa961734db852c00c20498,0x219d5a36bc84700f10540,0x867cad5432901b0fc0898,0x137a694c8b25d00c20918,0x8601345da297cb0fc0928,0x972c4d531b086a1330a41,0x6319875cb420da13310e0,0xdc76a85490321b0fc1206,0x6834015c792adb0fc1405,0x318c5d4a72b6900c21406]),
(170264333892895640509472,[8918911056,48657193248,9055536275,8870124676,13024484395,17344864694,38734505254],[0x8cdb2a569741030bf004b,0x97ac3d65812b0413100a9,0x4106385da2b97c0fc0129,0x9bcda3876541020ec0318,0x4305126db8a97c0f904a1,0x25ad3c6784b1090f00528,0x8cdb2a369741050bf0550,0x36284a7cb5d10912e0a44,0xdb74239568a10c0ea1414]),
(170927659512208606886912,[8863865162,17990535464],[0x219d0a635bc8470f20055,0xdcba98761543201360520,0xdc1ba9876543201370a50,0xcda91b8763254013710d0]),
(171813247906713632242688,[13439194283,13438867803,13438856025,13438867802,13438932154,13438932122,13439187525,8918162852,8920259284],[0xdcba987654210312e002b,0xdcba987345210612d0528]),
(192436985441285239177216,[8935297888,18158201697,22028784550,13438854614,8972683923,13438839509,8955905683,8912924069,8948566675],[0xdc7495680b1a231330055,0xdcba98754321061370243,0x36c4d7810952ba12e0245,0xdc6437895102ba12e0251]),
(170929964233724549676992,[9047145875,30090187339,18171852945],[0x210d5a937cb4860f40055,0xd97ba6c325410812814c0]),
(170928236537010375359488,[9047481648,18175068448,48629010752,8951943243,8870550085,8870775379,8951713203,18171844753,17997274194,8870517300],[0x8961b0d247a53c0db0055,0x275d8ba6910c3412b0521,0xbd5782a69c310412b0524,0xdc6a497853210b05c1490]),
(192446101043587963125952,[4339256651,4342396488],[]),
(192445776467757781848576,[12962614571,8869080389,8915299733],[0x72a98d6c54b10312b140c]),
(192445920582944842810112,[12965754408,9019878739,8972682643],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_20 : OK 13 L14 (d13_20.map (fun x => x.1)) := bat_ok (by decide) d13_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_21 : List (ℕ × List ℕ × List ℕ) := [
(192445920582944783962656,[8915627344,8915627269,9019878709,9019874659,8915295653,8915374249,25842952353,9020075348,13108718481,9020231779],[0xad280635149bc70fe00a9,0x589abcd46371021220154,0x259364d87ca10b0e00170,0xdcba987654310213801a0,0x165089c24d3ba712f01a1,0xdcba987654310213901b0,0xdcba987654310213a01e0,0x2548a9d37c610b0e00254,0x4789abc35d61021380604,0xdc980563412ba712f0605,0xad659238140bc70fe0609,0x4789abc35d61021390614,0xdc863b7a54910213a0644,0xcd9a845672310b0e00930,0x47b368c95da10213a09a0,0xcd46395a72810b0e00a14,0x3dcba9876541021220a30,0x4789abc35d610213a0e04,0x95c678bd23a104109100b,0xcd61859ba704321341089,0x432956d01a8bc70fe1181,0x436082d91a5bc70fe1405,0xcd5b0691a784321341409]),
(195978753403134484168896,[18116335136,8972896064,31189509473,18109015328,18116354085,17992691045],[0xa8b6974dc103251040143,0x4789bc35d10a2613a0151,0xad7643952bc1080f00624,0xcd46597a81032b0e30851,0xcd9a547631028b0ea0861,0x5dcba9876321041230a60,0xd97b56c483210a107101c]),
(190674888192263177101344,[43860896705,8869076324,25999124529,8863848100,4332050854,9020071268,8861897894,4334001572,21545208106],[0xdc532961480ba713000a9,0xda395712cb04860f30289,0x14529da368cb070ab02a1,0x2834cb69a5d1070bf0710,0xdcba97826541031390854,0xdcba987456210313a08a8,0x2ba36cd87541090fa0a14,0x3dcba9876541021250a18,0xcd463598a7210b0e10a28,0xc8674b35d9210a0c00a88,0x34601d52b8a97c0fb10a1,0x9cdab78541632011c1424,0x72a986dbc3410512b1444]),
(189126261987783493946560,[18146667857,25951947859,57183287624,27340814400,57287084864,55992403795,27125856840,18146745632,12962588965],[0xa6271894b035cd13000a5,0xdcba97823106541390191,0x2879abcd3106541390611,0xa87d49b561032c1070630,0xdcba198765432013b0e20,0x5b94d78a61032c1071190,0x7891abcd65432013b11c0,0x4981726ab035cd1301405]),
(190675032307450179215392,[9020067152,8913329573,13438933414,38735545639,25951939633,8869076324,13113604390,9020071268,38877102887,8912934565,8913277082],[0x259364db78a10c0e00154,0x963a28bdc541070c50614,0x3dcba9876541021270a18,0x34d01652bc79a810c10a1,0x96824b37acd1050c01144,0x52601d3497cb8a0fb1181]),
(190675032448187684347904,[8919211364,13439184197,13438932118,13438868057,13438855510,13438932134,8868026068,8918161108,8868027092,8913987220],[]),
(189781942742198054780928,[8939471712,17986587234,27115236644,17990527014,27113282114,8950662867,12957920353],[0xad65321bc849070f50415,0x73b486910ac25d0c00485,0xdcba987543210613b088c,0x87ba9dc325410613b1070,0x69b4873ac1025d0c01411,0xdc89b67105432a1371680])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_21 : OK 13 L14 (d13_21.map (fun x => x.1)) := bat_ok (by decide) d13_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_22 : List (ℕ × List ℕ × List ℕ) := [
(153140289246343958748192,[9018123072,8947090304,8951729204,8863861396,8868047960,22029124484,39208723272,8953315475],[0x8c37d2b64a91050c40514,0x378c4ab6d291050c41114]),
(158440112767148979404800,[13490364533,8930948768,8930961008,8986315859,18075364721,17844753968,8929058933,17807014448,8964779060],[]),
(170916035571363373137856,[31189016969,36266066643,18011423431,8862027140,8865963080,43114783621,17992690825,38835283781],[0x259174b6d308ac1320055,0xbd8c976543210a05a05c0,0xbdac976543210805a060c]),
(157272355983130393735198,[8951147664,8949189232,30619059590,21655275811,39208854888,30618863765,25917336945,39208855128,34471750545,21686732579],[0xcd548301267ab913100c5,0xcd548301269ba71310125,0xcdb65a3298710413a0154]),
(189722472844138248412896,[9035609219,8865950872,13011900965,9036087427,40537020453,8917396631,8869366148],[0x56d7c3294a810b0e60644,0x25d8a903614bc70fb0815,0xdc572a6943810b0e71244]),
(189943833878576206452609,[43789877447,43790090372,44233145121,4467181451,35286722849],[0xda29581630bc740fb0251,0x43295bcd6701a80fe0815]),
(189722472844137233391328,[35073901424,8933514368,13055593239,8869169539,9035615303],[]),
(189722470733350859837120,[34913686439,8869151687,13048571941,9005189027,8869366148],[0x56d7c3294ab1080e600ac,0x81946037b25acd0c10115,0x679ba43d58c10211c082c,0xd9bac76432510812a108c,0x4b2536d97ca1080f71184]),
(190974651858245833453760,[8997416240,34913638985,8867391028,9020720771,44073863205,39208605766,18129889617,18162483237,8867391188,34913702825,9002044115,18121528737,8996826515,17993931938],[0x85dab49763210c11c014c,0xa7bcd5946103280c80223,0x679ba4d581032c11c0603,0x649dc5b7a321080c8090c]),
(152238684523773245525696,[8917392391,8919697668,13048571685,8933059736,43096586020,17390315169,8919697796,30227113345,34537067559,8933392547,8917392551,13095756837],[0x5a168d47b3902c0f300a9,0x571b6c43d920a80fb0125,0x6a2457cd9b130813001a1,0x185da63b74902c0f30251,0x165c7b9d3420a80fb0815,0x2567a4b9dc13081300a11,0xb8dc174569a3201270e08,0xd1b78c9654a32012711c0]),
(189796277711687426093766,[8863140267,8867077033],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_22 : OK 13 L14 (d13_22.map (fun x => x.1)) := bat_ok (by decide) d13_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_23 : List (ℕ × List ℕ × List ℕ) := [
(189796277711687425037964,[8611482027,4332243371],[0xb376c54902da180f20a03,0xab694d15c728300bf0c03,0x673b5c42d90a180f21403]),
(189791084504071662436352,[4334017350],[]),
(189126279877937994891264,[4335060299,12957373993],[]),
(189353553636753736506177,[17208432838,47332906950,30157233065,34384106665,8646019243,12919819146,47317177286,30204416937,8646280314,12920080202],[0x5d346ca917b280139008d,0xcd07ba951623480f8008e,0xd68c513a49b7020a900aa,0xdc36a98541b7020a9018a,0x93876d2c410b5a1310321,0x931762dc58b04a1310330,0xcd67b9a54032180f80446,0x54cd93768a2b101390452,0xd69c531a087b420a90464,0xdc16a895037b420a90544,0x9723c1864d0b5a1310921,0x97d3c81652b04a1310930,0xa60c81324d579b12f0a05,0x1dcba98765432012a0a06,0xa6dc831290754b12f0a12,0xc24d510678ab931300a21,0xc28d501694ba731300a30,0xcd02684571ab931300b01,0xcd12648590ba731300b10,0x50817dbc392a641341089,0x6b4195c28703da13010c8,0x71348cb9d5a26013a11c0,0x74b19538dca26013a1428,0x615b2479dc308a1301448,0x51d0c8976ba2341341450,0x61cb27498503da1301488,0x6b719c52d4308a13014c0]),
(189132339039946811903936,[12915606199,8861813943],[0xdcba987654310213c108c,0xb9d6ca478321051391444]),
(189353591882234916510529,[12919803063,17372886738,4516723076,47317177286,12920011396,55857026231,30204416937,34481453522,8646019243],[0x24b8a97c16d35013c008d,0x65c9ab873d2104129008e,0xca69521730b8d412900c5,0x41836a25db970c0fd0252,0xc91a706532b8d4129040d,0xdcba987654321013d0445,0x86dab97540321c0f80446,0xa6dc83129075b412f0452,0x43215b86da970c0fd0c12,0xd8ac67529b310412f1052,0x1a875dc93b06241291089,0x86dca32901b47513d108a,0xdb8a632541970c0f810c2,0x75863a21db049c0fd1150,0xda2b518643970c0f8140a,0xdc582ba697310412f1412,0x76251b83da049c0fd1430,0x25dba97640183c0f81441,0x52d8c31690ba7412f1450]),
(189427342829664284712896,[8917134151,8921331620,13438864266,13438856071,13438863546,13439125323,13438848183,13439060139,13439124602],[0xcb5d7a6389210412d03a0,0xba4cd98765210311f03c0,0xcd6b39578a210412d0928,0xbc8a754d69210311f0c28]),
(189787162426248592372480,[8870127429],[]),
(156065808893761011331870,[34488796451,30211654947],[0x283d7c510b64a90bf00c5,0xbda18c9765432005a00cc,0x827d35c4ab61090bf00d4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_23 : OK 13 L14 (d13_23.map (fun x => x.1)) := bat_ok (by decide) d13_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_24 : List (ℕ × List ℕ × List ℕ) := [
(195979200807401348157472,[9039795779,43503678278,9039796020,8862933974,8869150038,9040064595],[0x895ad43b62710c0e10314,0x76dc3254901b8a0fc0445,0x73648bac92d1050c50a14,0xcd47596a23810b0e90a44,0xbacd76539841020c31114]),
(189129312060244179825438,[58392338485,30292536133,40816167523],[0x7364295108bacd0c50145]),
(190675049598376497610752,[13438854745,13438932137,17270162219,8864881364,4335032788,8913971620],[]),
(190670437916781820509184,[13438932137,8866978260,8919211412,8912940421,13438855257,8869075092],[]),
(189422438138638346715136,[13438927978,8869075812,27179340201,13438927979,13438993579,22559473042,22652397985,8915016868],[]),
(194516446437938913460160,[18164598816,34913702825,18161347697,9004374592,8867077033,17995844487,9003093395],[0x25dba9c63810740f90095,0x25dba9c64187030f90215,0xba59dc8327610412403c0,0xbca7869543210d05a1a80]),
(198571734780580318393088,[4338183237],[]),
(190674883673313287986208,[13029723429,8863853956,34414382373,8955921555],[0xcd9a285476310b0d80894,0x63c94d782ba10512e10c4]),
(192446092124607337070592,[8863862086,8861899876,4342383943,4341465959],[]),
(161132321602706384092160,[17276441383],[]),
(23563138105875451052032,[17273291559,17270154024],[]),
(161132319906142930083776,[8920278136,8919234376,8917136586],[0xcd948ba736210512d0868]),
(96277020599309102894360,[4338204106,8868056501,4340284053],[]),
(41585997484399596536576,[4332956550,8867002951],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_24 : OK 13 L14 (d13_24.map (fun x => x.1)) := bat_ok (by decide) d13_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d13_25 : List (ℕ × List ℕ × List ℕ) := [
(96277020669677842845924,[4340362345],[0x1d43098c26b57a12f002b,0xb70693c4a851d213d0303,0xdcba987654321013e0429,0xbdc3528496107a12f0509,0x1b65089c24d37a12f0621,0x4cd0582b91637a12f0905,0xc4d508912b637a12f1205,0xc6b309812d457a12f1803,0x6bc2978d534a1013e1805]),
(41558327791322104594462,[12961934725,8868293509,4338322023],[]),
(22668861859843523739678,[8868170343,12961811559,30208510755,8868293509,21585021475,38674989671],[]),
(22676216473608607629312,[4332939909],[]),
(264605042559245764391046,[30279965526,12980637095,25889918393,34558210614,21629686215,38684421538,4342454918,17324686627,55859053718,47454517859,8701200539,43155347891,12959726296,30122235320,21656476737,30295693398,25929374743,17200358101,25913645847,34589667638,21703661377,51668170323,38857435042,8764114075,47281915466,13075007655,17356141859],[]),
(264755751258541416370406,[8863140825],[]),
(133149140848397854310400,[8870135111],[]),
(28861064910363357846528,[17273287462,8868027012,8868027268,8918162052],[]),
(113895071660810007739392,[13438923930,13438855257,8912935813,8918162340,8868026532],[]),
(26866397649801098313758,[21616479523,25896765475,21633378881],[]),
(159380420043347844923392,[4332940661,4332153428,4333999942],[]),
(83877453823872551976960,[4332940709,4334007880],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b13_25 : OK 13 L14 (d13_25.map (fun x => x.1)) := bat_ok (by decide) d13_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step13 : OK 13 L14 L13 := by
  have e : L13 = d13_0.map (fun x => x.1) ++ (d13_1.map (fun x => x.1) ++ (d13_2.map (fun x => x.1) ++ (d13_3.map (fun x => x.1) ++ (d13_4.map (fun x => x.1) ++ (d13_5.map (fun x => x.1) ++ (d13_6.map (fun x => x.1) ++ (d13_7.map (fun x => x.1) ++ (d13_8.map (fun x => x.1) ++ (d13_9.map (fun x => x.1) ++ (d13_10.map (fun x => x.1) ++ (d13_11.map (fun x => x.1) ++ (d13_12.map (fun x => x.1) ++ (d13_13.map (fun x => x.1) ++ (d13_14.map (fun x => x.1) ++ (d13_15.map (fun x => x.1) ++ (d13_16.map (fun x => x.1) ++ (d13_17.map (fun x => x.1) ++ (d13_18.map (fun x => x.1) ++ (d13_19.map (fun x => x.1) ++ (d13_20.map (fun x => x.1) ++ (d13_21.map (fun x => x.1) ++ (d13_22.map (fun x => x.1) ++ (d13_23.map (fun x => x.1) ++ (d13_24.map (fun x => x.1) ++ (d13_25.map (fun x => x.1)))))))))))))))))))))))))) := by decide +kernel
  rw [e]
  exact (ok_append b13_0 (ok_append b13_1 (ok_append b13_2 (ok_append b13_3 (ok_append b13_4 (ok_append b13_5 (ok_append b13_6 (ok_append b13_7 (ok_append b13_8 (ok_append b13_9 (ok_append b13_10 (ok_append b13_11 (ok_append b13_12 (ok_append b13_13 (ok_append b13_14 (ok_append b13_15 (ok_append b13_16 (ok_append b13_17 (ok_append b13_18 (ok_append b13_19 (ok_append b13_20 (ok_append b13_21 (ok_append b13_22 (ok_append b13_23 (ok_append b13_24 b13_25)))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_0 : List (ℕ × List ℕ × List ℕ) := [
(38392770298888319144034304,[8913262440,40982294225],[0x7654321edcba9800b8007f,0x543210dba9876ce0b50081,0x543210da9876cbe0b60083,0x543210d9876cbae0b70087,0x543210ecba9876d0b7008f,0x543210ecba9876d0b6009f,0xba9876ed543210c0b500bf,0xa9876cb543210de0b60181,0x98765dc43210bae0b40183,0x43210dc8765ba9e0b30187,0x9876cba543210de0b70381,0x8765ba943210dce0b30383,0x7654dcb3210a98e0af0387,0xcba9876543210ed0b70781,0xcba9876543210ed0b60f81,0xd543210ba9876ec0b51f81,0xedcba98765432100b83f80]),
(638308110392262296413896704,[18075474976,8913737558,8872225876],[]),
(1247535923754043072589069312,[18080714016,8913798747,13438868421,8912948571],[0xbedc4321098765a0b4101f]),
(1383275591280162037809806336,[50138742422,36340091611,31819750576],[0xce76a98543210bd0b10261,0xaec87654b32109d0b20621,0xea987c6543210bd0ad10e1,0xdeba9876543210c0b311e0]),
(1528308911856104193807843328,[18075479328,13438869093,8913807190],[]),
(2321139862190167355347172352,[18070888610,13494250400,8913860186],[]),
(2398509933468961466906820544,[50080239948,13438859754,45553298753,8913546144,45555503916,8918453931,9020655027],[0xc9876d543ea210b0ae0117,0xc98d76543b210ae0ae0311,0xe65ca98743210bd0a60331,0xb8ce765439210da0370b11,0xaed9873210654cb0ad0f01,0xea9dcb3210765480af200f,0xda9210876ec543b0972017]),
(2321170632497503276961333248,[18075479328,18075475488],[]),
(77087845875720640266240000,[22656680736,8914241910],[]),
(778490388075347121940185024,[13499488704,8912952474,9020691764,27237863097,8912948634,8912952489],[]),
(938124074837712943440722944,[18071011371,8920550742,8912952501],[]),
(1426759150505285417781673920,[13498443984,8912956809,9002935604,8912952969,8912956824],[]),
(1890826114030682084391501760,[13500541648,8912956843,13500537568,18233801248,9038587188,8912953003],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_0 : OK 14 L15 (d14_0.map (fun x => x.1)) := bat_ok (by decide) d14_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_1 : List (ℕ × List ℕ × List ℕ) := [
(1873967283816654425567272440,[8917150679,13439523704,27179924890,13670789249,8923889024,22659775945,13439133659,27179735980,13439069579,22659452320,9091908663,8917015424,22561598425],[]),
(1310607886206601545782902720,[13490704620,13501590480,18233805600,13501586400,18198162720,9056413492],[]),
(1388073533505517114255458240,[13499492816,31822560656,8912956826,9086134853,8912952986,13438869161,8912956841],[]),
(609414293734752052625538048,[18071072810,13438860965,8919498326],[]),
(1915017607681533721159647168,[13499492816,8912952986,13499488736,8912956826],[]),
(1973049597741733031523122176,[13516268752,13516264672,8923688272,13439461957,9091831860,9091460179,47461063028,8913807952,51738335124,8913807877,8922639952],[]),
(1915017607690537634764406720,[13499492816,13498440416,13498444496,13499488736,9020761908,9020824372],[]),
(1973012999706924672279363520,[13500541648,13500537568,8912956843,18233801248,8912953003],[0xbda9e5432c107680b02213]),
(2089103543380936493861969400,[8923889024,22659776201,8917150679,13439523704,27179863706,13439133659,13439069579,13670789249,22659452576,8917015424,22659452426],[0xdbc8327654a109e0b02409,0xdae83254769b10c0ac240b,0x8ead5432b10769c0ac2419]),
(1973013018140184335385870272,[13490639083,13500537568,18233801248,13500541648,18180336928],[0xe8b9c1054a7632d0ac2213]),
(1924742195652707108407737344,[18071019714,18071081004],[]),
(1915018199454243832404876792,[27306483844,13439461834,8922386074,22657670839,8920099264,22712058215,55998251815],[0xcd7bae9854321060ae2138]),
(1972975813988643329508875768,[13654666416,22555454615,13616934096,47460801844,22555827064,22557412985,47460733732,56046558008,40806828661,56015033128,40808787031],[0xdbcea87654321090a51460,0xd9e6b32a810547c09a2221,0xecabd65874321090a62260])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_1 : OK 14 L15 (d14_1.map (fun x => x.1)) := bat_ok (by decide) d14_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_2 : List (ℕ × List ℕ × List ℕ) := [
(2321147537470918196679679480,[13621099136,27179740375,8917870496,22659590080,8920739336,27180001225,13439330216,27179601625,13439053496,22663384585],[0xbe78cd9a21054360372047,0xd958467c32b10ae0ab2049,0xd7e9658c324a10b0a3204b,0xd967e85ca10324b0a32059,0xb8ce79da54321060372078]),
(236705040744495761477582784,[13490634907,31815737577,13490692297,18002592427,27237867177],[0xba7610549832dce0330333]),
(599717514582082031860850168,[13439069068,27179740077,13635149953,8921803648,8917143223,22659776217,30210698297,22659456672,9056453687,30210630441],[0xd98e5476a10b32c07f041b,0xd87c329ea10546b09a0459,0xd78c9e32546a10b09a050b,0xdbae9584326107c0ab0549]),
(1199440947402706993631436280,[50143963441,13439265981,8920293066,22555827576,13653172401,13439331021,8923049136,31680162965,50144116785,31684087385,40815211642,9074292282,34523755898,43146908456],[0xced32109876a54b04f0863,0x8da10ce9b54632709308a3,0xd4b7e96a810325c0a30aa1,0x8da54ec327610b90ac0e81]),
(2398512589792191597362262784,[27120288395,8862475849,45369600833,9024268869,27311680641,54590416521,45396247115,54500616581,36244811206,17986874786,36250705516,17994735146,13319174725,31606586497,39490728615,49221768899,21590649985,4343425605,47460099721,38836355659,27127131009,8873273669],[0xda108e965b3274c0440151,0x7510db96ce8432a06f0154,0xda8e103274965bc0440415,0x57ce32961084dba06f0445,0xbad987106532c4e07e0511,0xad745b328e9610c0440514,0xcb4e68103d9a2570a00515,0xad5b749610328ec0440541,0xcb684e9a25103d70a00551,0xdeba1054983276c00010cc,0xdc8e759410a632b0741544,0x1eba76549832dc00331f00,0xe198dc54ba327600332033,0xcd1032948ea675b0742055,0xed987654ba3210c00020cc,0xdc5476a910b832e07f3044,0xcb3210ae547698d04f304c,0xcb10327698ae54d04f30c4]),
(1317653605988185743771795960,[25917739812],[0x9e2875d3ba4106c09810a9,0xae9b78d6c4321050a710b8]),
(1326117268037264522867240990,[9073366406,8972188937,9020951894,8964849097,26324024537,9017804246,9071269974,26324228552,26324097992,39208737974,8871394693,17993229784,8965118137,39208799669,9022365104,52093618614,8968521947],[0x7ea658d34c9210b0990017,0x9e2875d46ca310b0980914]),
(1587058715329176571320840990,[8999644496,49433399648,27120873138,9038555525,8867637685,18234309312,8867469675,8867461462,60257692741,60304877893,38883503169],[0x2b34c5ad109786e0990285,0x7e34c28ba69510d0990294,0x9d78c6ab325410e09a14c0]),
(1299727547349954344883187742,[8965050604,18131572645,21673102883,17993948071,17996037513,35484521879,44074317177,8965120219],[0x9e7d58264c10a3b09c0291])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_2 : OK 14 L15 (d14_2.map (fun x => x.1)) := bat_ok (by decide) d14_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_3 : List (ℕ × List ℕ × List ℕ) := [
(1299727547349954352668750046,[35615103344,38783887937,18078543288,30292397091,18076445656,44074317657,18131572645,8865507291,8865438188,30229670529,38846680611,38783953057,38783887425,47338899107,55926605443],[]),
(1310607886206601268748856800,[8913670380,31571987072,8913739995,36152097136,8929468635,8913741531,8913672940,8929399020,43104265611,38827058811],[0x2c1b64a8305d97e09d0121,0x7e5d6384a01b9c208d0161,0x7e5d84a0631b9c20900191,0x5d7ea084631b92c08d01a1,0x2c1b468a03d597e09d0211,0x5d7ea084631b9c208d0251,0x7e5d84a0631b92c0900261,0x7e5d6384a01b92c08d0291,0x7e1ba864305d92c09f04c1,0x7e1b864a03d592c09e0581,0x7e1b68a4305d92c09e0641,0x5d1e6c83047b92a0840921,0x5d1ec63840b792a0840a11,0x1b7e30a4685d92c09e1061,0x1b7e034a86d592c09e1091,0x1b7e3064a85d92c09f10c1,0x1e5d4038c6b792a0842121,0x1e5d04836c7b92a0842211]),
(1256163697092634703319633118,[18095789440,36244273478,36242299748,27119566152,38869749283,60292172839,21583579779,43179404325,27115641732],[0x7e1b2ca8643095d09f0055,0x5d3c2ba8106497e0a40145,0x2b3c5d10a86497e0a41015,0xbe9d8c76103254a0aa1503,0xb5a7e83210d4c6903f1905,0xcdb9ea325410768023190c]),
(1299727553829367571274133534,[35484326309,18130246919,18127443344,17993931943,40542881443,8965120219,9106934614,17994460281,17993936089,17993948327,17993931991,18076979372,9107255494,35484179879,8873426374,35484521879],[0x7e1b86a42c039d509e0185,0x7e2c80a31b6495d0a10215,0x7e1b86a42c3095d09e0245,0x7e2b84a63c1095d0a40291,0x7e2b68a45d1093c0a20641,0x2c1b64a85d3097e0a11045,0x3b4c52a97e8610d0a01064,0x5c7b6e802a349d10721095,0x7d4b96a85c1032e0a3109c,0x3c2b64a87e1095d0a410c1,0x7e4ca8b95d103260a91413,0x7e2ba6485d1093c0991491,0xd68179e5b3ca0420671815,0xc7b38ae6d95410202b181c,0x7e4c92a53b8610d0a02214]),
(1299727538703043060331835422,[18162955632,18078547338,35484326309,9107262214,44074317657,17993948071,8964336859,30229711494,18108430810,17996029367,44074317177,30229645382,21704681537],[0x5d1e6c402a8397b0840185,0x5d1e6c402a389b70840245,0x5b2a8d436c1097e0710291,0x7b4a9d658c1032e0702290]),
(1274340103546867195838701048,[13568695264,34558014246,31686245784,13670402944,31852902480,34558082614,31680288917,13439135164,44930128020,8923958704,43109508475,47389241766,22713649776,25898040664],[0x7c6ba9e4385210d09b2288]),
(1473764437503393496200907998,[22653022375,18093550000,18091716775,27238878883,18093554080,8867534828,18162767712,26970663760,18144214358,18112437098,30264337505,8873622983],[0xb5a7d4693210ce803f044d,0xd681ca4279e50b30670455])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_3 : OK 14 L15 (d14_3.map (fun x => x.1)) := bat_ok (by decide) d14_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_4 : List (ℕ × List ℕ × List ℕ) := [
(1383126315362383901867637760,[61539004730,40813157812,13438932204,40809190839,31684672666,13671092244,22698142129,22560019384,40997638260,13438869084,22563369770,40813092212],[0xcdb3254109876ea0230199,0xc7b8ae6543210d902b0299,0xe8d43cb65a921070302618]),
(1421800728564327907972062712,[47427630994,43148261746,40880862694,31753016792,13423537596,22555451031,22557420921],[0x9ecab876543210d0a50b80,0xcdeba87654321090a50c60]),
(1293682910613774312154563064,[25968261714,22659251616,13439325932,22657293184,35769734807,13439003612,30230208132,25968071460,44359530105,13439004092,38784621732],[]),
(1896581543725328219875947294,[18112109802,30281123939,34913834428,56045545281,9056381317,27248347057,8867535212,8998931893,8867531094,8998665568,55998360129,51764470657],[0xb1da5c02869743e0940815,0xc8da9b67105432e09318c0,0x8e7da59b326c10403f18c4]),
(1867620429923235165895258142,[9039825750,9035625926,8968519114,17993952471,8964328410,21705730113,8964987324,8968523194,9035630006,26324097724,8869232073,26324286874,43503961781,9040218549,8970354064],[0xb1c6a8524e9703d0960905,0xb3d6a8542c9710e08e0a24,0x9d4b7ea85c103260a31813,0x3b1c7e865d4092a0671815]),
(1867620424020282691807735838,[9040153350,8968523194,9040214469,17993952215,40478189473,43503957701,47338890145,8964324570,26324163004,26324097724,26324097964,43503762581,8964985020,51767617633,21704681537],[0xb1da86973e5c0420940425,0xb1c6a8973d5204e0960505,0xb3d68a972e5410c08e0624]),
(1859108362922740238808539640,[13439063752,34558006052,13439322215,13438999420,34558197330,60323821654,8915044535,8921315542,8871181270],[]),
(1394902115242869123134496248,[8918187464,8918190776,56015206226,43179718002,13439322761,13423467706,8917798329,13439130524,8917867164,13439122586],[]),
(1915014952071101310992773150,[21640596771,17993944727,8964989145],[]),
(1973049580142543091544595456,[17278598454,17277558328,17277489960,17278530342],[]),
(1973049598354819477930988553,[31871003792,41014451056,8648967643,40636172299,25811281099,47268553623,34513278908,40728824854,12904156891,40669726219,17224273622,8646870507,51565548409],[0x809e512d73a6b4c016014c,0xc6128da75b30e9401704d0,0xc6a59d172403e8b0170590,0xc6a59d172b03e840170870,0xc6128da75430e9b0170930])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_4 : OK 14 L15 (d14_4.map (fun x => x.1)) := bat_ok (by decide) d14_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_5 : List (ℕ × List ℕ × List ℕ) := [
(1973049598354819545849256992,[8912952293,41014451056,31871003792,8912956629,47461050481,51738322577,13423202011,8862426315,8913673445,8913742805,13082140199,13083682753],[0xc1e934b865ad27004c0491,0x1c9e3864b5ad27004c0831,0xb7c0a438695d21e0800c21,0x7b0ca864395d21e0800c81]),
(1973043402844854234217082910,[21690928419,47460853825,9091509360,18165130624,39779485067,51738321809],[0x7b0ca8695d3421e0840815]),
(1973042738761646816956095736,[39403469696,8917143209,47393630500,34558534340,39329049536,47460735268,47492376145,8920287977,51738333844,21545937879,9038765624,25847983063,47488181601,41014123296],[0xc1e934ba527086d04c02c1,0x3ed9a7cb648125004b0541,0xc1b904ea257386d04c0845,0x3ed9a7c0648152b04b08c1,0xb2d9a4c5768310e04d0c88]),
(1973049598354678533482994720,[8863870164,40745974656,36165864592,8863935443,47324433958,51601579303,47461050737,31871003792,47450564993,41014451056,4343446612,4342467411],[0xc6128da573b40e901700d1,0xda39eb6487c125004b0511,0xad93e846b71c25004b0831,0x9c4d3a865b7e1020810c03,0xd5c0a36489b721e0830c21,0x7b0ca864395d21e0820c41,0x5d0ca846397b21e0820c81,0x7b0ca864395d21e0830d01]),
(1871493644381963163822197982,[18165558901,27291307395,18164508645,27292354771,8868326616,47460853057,8868391895,47454692193,51668667683],[0xc6a5904bd1723e80170115,0xe9d87bca54321060850c03,0xd7c2a9b8106543e0860c05,0xb8c2a9d7651043e0860c11]),
(2089113543096520927497551902,[27360641043,27344912403,45214714155,8868322954,8866360744,36248337962,40920296385],[0x9c4da865b71032e0810550,0xe9d85432bc1076a0850710,0xe9d85432ba1076c08508d0,0x9c4d8a56be103270810950]),
(1860640747599518174535905310,[9091588213,21656447297,17994988968,9107316853,39779347397,39779347637,12961828267,51738016070,8949063898,17994993064],[0xb7c0a8621e4395d0800285,0xd7c2a6543e109b8086040d,0x7b0ca3421e8695d0840415,0xb7c0a6821e349d50830485,0xd5c0a8421e369b70820505,0xd5c0a8421e6397b0820885,0x2b9c34d78e1056a04d08a1,0xb7c0a6821e4395d0830905,0xd7c2a6543e1098b0860981]),
(1915036506271636256700481472,[49876903777,38901212197,27124099785,51738257025,8862162148,60291244613,47455742049,38962185451,8862161892,21587552905,27120085448,51737889063,9023245120],[0xdcbe7532849610a0700914,0xb7d5ce96103284a0702441]),
(1915017607546281709191540192,[8929337561,8929272026,13047293970],[0xb10a2c43687e95d08f0061,0x1ba0c268437e95d08f0091,0x1ba0c268347e95d09000a5,0x1ba0c286437e95d08d0c05])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_5 : OK 14 L15 (d14_5.map (fun x => x.1)) := bat_ok (by decide) d14_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_6 : List (ℕ × List ℕ × List ℕ) := [
(1915014952080670638788428574,[8964989145,8949260505,8964923610],[0xd564b73c1e8092a0830065,0x2c40d53ab18697e08c0085,0x4c52e8a6d7109b308b008d,0x1ba0c268e7349d508a00c5,0xc28ae7601b4395d08a0445,0xe7a8c2601b349d508a0485,0x7d6ce352b81094a0860541,0xe7a8c2601b4395d08a0845,0xc28ae7601b349d508a0885,0xb7c61e34d58092a0830a05,0x1ba0c268e74395d08a0c05,0xb8c27d56e31094a0860c11,0x4c52e8a6d71093b08b0c41,0xe3c67d52b81094a0861841,0x1e6cb734d58092a0832405]),
(1915017607546140971703184864,[8913608921,8929272026,8913610457,8913545434,8913611993,21580213434,34480774089],[0xd564b73c801e92a0820059,0x1b83d56a04c297e0910061,0xc28ae760435d91b08a0071,0xd5381ba6402c97e0910091,0x5d467b08c3e192a08200a5,0xe7a8c20634d591b08a00b1,0x7e8a2c43605d91b08a00d1,0x1ba45d6803e792c08a00e1,0x7e365d48a02c9b108a0461,0xe763d5a0841b9c208a0491,0x1b64e7a830d59c209204a1,0x5d8ce104637b92a0820581,0x1b64e7a830d592c0920851,0xe763d5a0841b92c08a0861,0x7e365d48a02c91b08a0891,0xd5c81e3640b792a0820a11,0x1ba0c26834d597e0910c01,0x1ba45d6803e79c208a0c11,0x7e8a2c43605d9b108a0c21,0xe7a8c20634d59b108a0c41,0xc28ae760435d9b108a0c81,0xe1c85d4036b792a0821841,0x1e8cd563047b92a0822421]),
(1973049597724569655012727808,[13516268752,17278844018,13438869082,51654203224,9091831860,9091460179,8923688272],[]),
(1871493623728581497594055902,[30229491237],[0x1ba0c25d864397e08d0055]),
(1886011061576802777633627640,[13670389920,34542468178,8924015880,48654444232,22743672776,13599103200,8920099080,34605382482,22561717942,22658410442,22560668358],[0x9d578c632eb10a40a32289,0xa7ed89c6543210b0312298]),
(1886011066188497557592972792,[13670394000,34436736379,13583374560],[0xc97a8be6543210d0952580,0xc86a7be3210549d0932581]),
(1890817558914443562616622302,[18144218710,18098780816,22658918336,18075404921,27323813267,18143538885,27055593296,27002128976,8867538906,8870484711,17991040678,22599354791],[]),
(1885962616427659972158710264,[13438994554,8915839608,13439067850,25895752491,4337138406,58796046678,8920689784],[0xc456b8e10a7932d045208b]),
(1885962624786340846248944120,[13439067786,13438994554,8915839608,13439003768,25895820347,13439067850,8866987238,8917121766],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_6 : OK 14 L15 (d14_6.map (fun x => x.1)) := bat_ok (by decide) d14_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_7 : List (ℕ × List ℕ × List ℕ) := [
(1871474761939825008991800542,[18143537893,39779462853,17995065290,18143898730,18149125728,8999987931,39779231178,9106930296,21583092043,30263045669,9107382456,58794797093,27115637577,21583092811,22395796631,17994991466],[0xe162a35d0c8497b0800115,0xe162a35dc0489b70800815,0xd243b96e1075a8c07d0a05,0xcbde6a87103259400e204d,0xa93d2c65e1b4870732055,0xe758b6ca9d1032407e205c,0xa246c87e3d1095b0712111,0xa468c97e5d1032b0702190]),
(1973007633164401150587535864,[13438996122,13439134154,13438982888,43191121746,26015447890,13438995096,13439190666],[0xe8d73c96a5b410204d008b,0xe8d73c96a52104b04d0909,0xe8d73b956a4210c03b1908,0xb25c98ae73410d60662229,0xc78db96ea43210505f2238]),
(384604248911322685846330872,[22649744265,30210681909,8917143223,27116690314,13439133628,22660811479,27179853785,30210614053,13439069068],[0x8a9d107632c54be08804c9]),
(1914961566195253875348577784,[13670394288,22656634520,13616929248,22561589671],[]),
(1859096553554517331956997624,[13439129500,8871185303,40919884234,8916815241,13439195083,13439129499,36392938177,36251975330,8913410443,8913410251,36394099402,36402376353,8986215555,8921320407,8916888969,8923880632],[0x8bdac76e54321090370447,0xdb8c796543e210a05f0ac8,0xebcad54387621090970bc0,0xadceb21087654390971807,0xc78db21043e965a05f180b,0xbce9a21054376d803721c1]),
(1890817577359502085000793310,[18144194245,18193414736,39779462853,17998380630,18144356965,39779167338,39779231178,27325094215,8867538906,27125062612,27239108684,52664116601,31508913227,8870484711,31508911307,27125042131,18148781733,17998380710,58794797093,18143537861,27242257216],[0xc465b87d1032a9e087004d,0x9e6c7d8b543210a054004f,0x9d5c6ba432e71080a30474,0x5b6c4da832107e9087084d,0xb25c9d468a103e70661851,0x78a9dcbe10325460881870,0x4c97d58e3210a6b045204d]),
(1890817577359502102155889886,[39779231178,27125042067,53234422679,17995294917,27325094215,18144947306,27325093015,18144945866,27340000195,39779167338,53234358599,18233321621,62287596323,17995319526,17996309960,17995294949,27125062612,27125042131,47470176293,27322973504,18149125728,8867538906,8870484711,39528556234,27170297035,43193149761,52939904145,52426025320,18080196296,39554705089,27119965131,30294748257,9000706266,40112471111],[0xb023974ca1d586e0430115,0x4c97d56b3210a8e0450341,0xb89c7ea6325410d0220343,0x87d9aceb103254602b0570,0xb74c239d5a186e0430815,0x4c6d32b58a109e706c0951,0xc456b97d1032a8e0450a41,0x8bea69c7543210d0220a43,0x78cebd9a321054602b0a8c,0xc42b56d3108a9e706c0b05,0xcbde6a94103258700e0b41,0xeda4b95c10683270a31834,0xa37e8d649b102c50661851,0x4c98d67a10b532e0441a04,0xc7ab863d105e49207a1a05,0x4c89e65b3210a7d0871a41,0xde95ca4b68103270a3211c,0xc467a98db51032e0442150,0x7c63dab85e1049207a2151,0x3ad647e8109b2c50662305,0xc465b89e1032a7d0872341])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_7 : OK 14 L15 (d14_7.map (fun x => x.1)) := bat_ok (by decide) d14_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_8 : List (ℕ × List ℕ × List ℕ) := [
(1528233907174055430063922680,[53804704057,58670285927,13439133643,36453851945,45596575319,27179805147,13635584023,27345526857,8990709956,22711511761,8990734532,13439069323,22662917817,27179740587,8921320423,22711560913],[0xbe9a76c8210543d0370447,0xae9c657b43d21080310b48,0xc9ea7b6521043d803111c1,0xb8dac976543210e0372138]),
(1924668381288936680934579704,[13439260907,31888562512,22711561328,22712188582,31886171524,13439462282,13439134427],[0x9db6eac874321050890b80,0xcb8e97a6543210d0a53900]),
(1873924761516038933040045560,[22657670327,13439461834,13439266009,8922386074,27179600267,22660812231,17273621719],[]),
(1528158356221106524243860984,[22657679063,36457260137,27179609483,13439511497,8921934752,13439265227,36468789348,48450840673,22659456632,31337308549,39102614583,8871193577,36468447588],[0xedb98765210a43c08904c3,0x8da93276b5410ec0882419,0xdbce21a987654300972438]),
(1199547203818817009960337344,[13490774205,31759919277,45500253563,18002731725,13490831595,9056775237,9056787528,9057852485,9089302088],[]),
(304658682069002667992023040,[31681170067,13438842342,8913282912,40981878636,27232577857],[0xd876a9b210543ce09700f1]),
(1864250993775876066774319608,[13439395546,38769087268,25933468452],[0x8ed75c96a43210b06021a0]),
(1865462280779718671932715038,[9091196310,55998236195,52895624001,26324363722,43503709638,9038782038,9035634150,55927983139,56045488739,8964919002,26324298457,8972717722,26324094442,21690035010,56045487459],[0x5ec86db7a91032404e0093,0x4ea97b658c1032d06e1290]),
(1361408690897098784950451200,[57244094904,13438872923,13438936282,13438872410,55929049896,13439329498,8922357412,13438936250,17277926546],[0x8e75c4396db210a0601428]),
(1972968949203240105188121632,[13439200347,8917142361,51685480742,8912935909,38792452652,8913281179,17328875814,8868122200,47461051761,21519524740,8863870100,17328874790,34517340588],[0x53eba9d42c6710800f0154,0xab287436e9cd1050111114]),
(1857825628648138369627328544,[8865934756,22656707616,51620460072,12980202353,43006422311,4332051578,4334013812,4335521140,21545215531,8865930660,25847522600,8865933908,8863861364,51620459816,4339457139],[0xe54d8bac93721060030930])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_8 : OK 14 L15 (d14_8.map (fun x => x.1)) := bat_ok (by decide) d14_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_9 : List (ℕ × List ℕ × List ℕ) := [
(1914958513444448012227592128,[13438871433,8929140873,8868120811,38901211941,38962185451,8862100553,8862141412,8868063307,47455743329],[]),
(1914957628009299820454363072,[4332252235,12959538826,4336176009,30109355155,47460986209,12960521002,43114663527,38835424871,4336176777,4332251467,60292409953,56014104389,12959538058,51702228773,30141853089],[0xa4c56b9e381d2700160055]),
(1470964984528205264898100416,[17991066278,52093798355,8922973351,12961540645,17991380073,9022200391,51571294791,8871184711,55863386761,4338829475],[]),
(1865379866503350239444877312,[13490372725,8930948800,17846851120,8929067125,8912927830,17807014960,8949365556,47460750632,56046622024],[]),
(2321147832762234327967870432,[9041099648,17858423472,9057892992,43011659820,8929127400,8937516552,34542406802,8928667624,17734020792,43012118828,43012336081,59065609059],[0x168c94dab35e27004c0229,0x168c94da035e72b04c04a1]),
(2321147537758585073088602048,[13439067320,13438871464,13438860922,13438860007,13439052772,13439263928,13438872184,13438859176,13439050936],[0x9d562b874a3c10e0030823,0x378b95d6a4c210e03b0e80,0xd7a6c53b849210e03b2068]),
(2321148423922451872618147870,[9058024064,26323954664,21619658281,60220975425,43097965241,54053283904,43140263297,26324036279,40213121600,34542546066,8867211173,47420615777],[0xca65e8b7943210d07821a0]),
(2322356758582271169607642592,[9057633140,9003122228,47798515876,17734232247,8929128120,43763969473,34913643428,8929404840,8999973860,9053439796,17734020072,8870211187,34530837689],[0xd674e8c3b5a910204a0027,0x9c28ae5734d610b0660e84]),
(2173668034527157831670430720,[13438872409,13438859608,40064238010,13439198392,13438871896,13438936248,13438936216,8921923141],[0xbd79e8a4365210c05f0d18]),
(1473694970035871162463961024,[13490495609,8929190009,8929247399,8862019209,54506401385,27127418311,17986850215,13192432279,13312883269,18144655909,17734017929,8913398665,30398395525,39490728613,8986540105,13281441865,18113222697,38836355659,9018010183],[0x7c103254b9a86ed02b00d5,0xdc769810ba3254e02300dc,0xc532b910a4d687e0340115,0x5ca410b93287d6e0340445,0xeabd1098763254c0230703,0xd9b75432108ea6c02b0705,0xe87632dca91054b015105c,0xc954bd328e1076a027111c,0x9eba76105432dc8033130c,0xed3210ba769854c03320c3,0x9c8e32bd547610a0272443,0x8ea9dc32765410b0152503])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_9 : OK 14 L15 (d14_9.map (fun x => x.1)) := bat_ok (by decide) d14_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_10 : List (ℕ × List ℕ × List ℕ) := [
(327705072812148778986474688,[48368869765,18132073248,8867695043,53728239936,18077955777,8871209800,9056438659,8867539276,17994069442,12963638309,21587643811],[0x4c7bd6ae10328950490681,0x57a98b6410ec32d04e0684]),
(1087088989189815243857358878,[47798797674,21672052515,8866098358,51712829505,30619198886,8866426038,18200703125,8989106357,43146888739],[0xc7e3d9548b6210a0710454]),
(691661121099293550356955136,[38752323111,8918525037,27121517351,36250961626,17986612322,4338345069,38879202855,21588312647],[0xceda5b32109876404f0133,0x4875e69c3210dab00e0171,0xde8a9b76321054c01501f0,0x7ed6b5821094c3a0110245,0xa27348be10c96d500f0445,0x79a5dc32e41086b0520511]),
(1087095848604393293350334494,[30800960096,47417883714,8866676074,49941987699,17998331290,8982881696,30707673776,21704560163,8866082230,21673101091,8866082278,30619198886,8949063869,43143020995,47417863233],[0xdc65e481b73a2900730415,0xdb85e496a23c10707a0454,0x6d8ae7495c3210b06b0550,0x5d7ce8496a3210b06f0c50,0x7c5db9684a1032e06e0d20,0x7c5eb9684a1032d0701203]),
(628518869507763309308702720,[22028721223,52093490504,18200179109,22028784583,18079597019,8988939923,8950879431,31685750145,17998425521,8864089747],[0xb8ca67954e3210d07d0027,0xc7da6948eb321050740913]),
(769032364331257780683374592,[53234583939,40349674625,36250965706,27141575239,8861903204,27121517351],[]),
(1161535914892192581360156702,[39208797611,8868620453,39093388139,17991380329,9020598213,8870545064,9071730825,21585211041,21586193985,47448567177,47447584041],[]),
(345906232524463356621593600,[47384509810,17275452470,13438872412,13438936264,8920260228,8870125188,8870124676],[]),
(382231928718791842195419934,[48939303335,43503773116,38784952389,27123103938,8869243756,27240544449,38864645701,42976273004,9056447909,47342257703],[0xacdb6710328954e0540934,0x6ced97ab54103280220970,0xc9edab10327654804f0b30]),
(1274387282534018397774257656,[31770334352,22758325142,22555712407,22555761528,36339819721,31840033956,31823255972,31819062436,22661864824],[0x4d53c98ba62107e0a800a9,0x4c65d10ba98327e0a90829,0xbea9d761032548c0aa0861,0x7e64ca8b910325d0a908a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_10 : OK 14 L15 (d14_10.map (fun x => x.1)) := bat_ok (by decide) d14_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_11 : List (ℕ × List ℕ × List ℕ) := [
(1394963486127654610375810552,[13439260617,36419152689,13439065226,13439064713,13439060617,13439129545,13439129513,8921320855,8919222743],[0x7ea59d86324b10c0a9004b,0xae978db5436210c0a70a48,0x8be9da76543210c0371107]),
(795106624843063429389091241,[48655556806,4408458661,43790094534,42968996807],[0x89e67d45c3021ab0590835,0x89e54167da2b3c00570e21]),
(795106624879092226139620777,[13652945312,31047425232,56674526871,43878764994,30905375952,13546408352,43985695074,56817120786,43985825889,22689865929,43985690994,13652502902,31047401682,13652889767,13545556442,31047343137],[0x54c23b98e1706da0580035,0x89e67d45c0312ba0590115,0x23b98e76d1504ca0580134,0x98e23b54c1706da0580815,0x67d89e32b0415ca0590834,0x89e67d45c0312ba0580914,0x6ade7341c8052b904b1448,0xe736ad02b8451c904b2282]),
(794199045610991293761978398,[43717326176,25866357283,9089100150,21585021475,9035635829],[]),
(816274033184984940492731136,[18126848730,18216415648,18215969415,17994229713,27270365675,17999342753,35484478673,27122149345,18126782938,27359490455,18215903623,18127634848,27127262385],[0x89e5467da2b310c0570017,0xbcea978d43652100560e40]),
(790897216438974787832512512,[4331963991,4342376677],[0xbcea9437658210d056004f,0xcbade54321087690553007]),
(776002288935316642592726520,[30208512804,8868040135],[]),
(369798512196068676665875960,[8909204361,13439313881,13439129530,13439437239],[0xcbde87a954321060550cc0,0xdecba98754321060553300]),
(640593154709094849176411640,[38780621604,34523403044,30228435748,51665523492],[]),
(1421923447478958588212984321,[4370721244,4367899875,4367964728],[]),
(1421924037775085606284212745,[22315327705,13670319253,4387494374,35934713377,22315393240],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_11 : OK 14 L15 (d14_11.map (fun x => x.1)) := bat_ok (by decide) d14_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_12 : List (ℕ × List ℕ × List ℕ) := [
(1421924037666893455952588326,[34482826449,8864196569,13000625547,21527848665,35934778912,8864261336,12995377370,4338276325,13042564826,38887696977,8931305433,17312721601,4343498645,13126453643,60273405009,51733062755,17307413681,35934855187,43148350563,4342649989,21618697937],[0xc1684da3b79e25004b0039,0x6b5c10927e3d84a01d0451,0x5b6301948ace7d201e0a11,0x4d678c3b5a9210e04a10e0,0xb287a5ec46d31090461304,0xd5a986e37cb41020492114,0x5ea78b2c46d31090462884]),
(1421924037775085606269532681,[22528753810,13581471973,13565743333,39708546066,22439584210,4452627418,8733906917,21707720338,26000590247],[0xb0572d6ca39481e048030c,0xd6275b0ac81439e0482805]),
(1421924037775085537564736009,[21976090259,8812471703,12920153304,34633870547,60150761627,13431597268,55874791815,22299600601,8670916247,22299667416,8744393445,22299602137,47455512292,17425417115,4536517515,21887176934,30241113302,26000598407,13581541588],[]),
(1421924037775085537833204233,[22528757890,22513090705,13670323333,35720849107,31890451328,53425636529,22513029250,4410690955,39195040485,34633869267,13582066768,13581210853],[0xb0572d6ca3984e104800cc,0x7b3401e865d92ac084100d]),
(1421924037775050421912123913,[22299664600,13670909008,21976094339,39195040741,13582128208,39708546066,21887176934,60676094036,21886981859,13670649988,21887837699,39206501716],[]),
(1421924037739056809267345921,[39479202021,22528753810,8665680359,21707720338,13581214933,4452630234,4452627418,39105838420,60669856917,8728593895,21696186002],[]),
(1421924037162594888730753601,[13670323333,39708546066,22015438041,34382211027,17424366641,13581214933,43113430356,55857026947,22015503064,38837337428,17363093394,51684474454,8678263018,60937240981,60293403058],[0x5b6301948ac7d2e01e004e,0xc8d7ae4b961302501f10c2,0x6cad54b78310e920172130,0x5b6301948ac7d2e01d2510]),
(1421924111562061901124516353,[38927578602,13581210853,60407700659,39494675781,22528692610,13670319253,13670323333,17458457779,13670649988,13581214933,47723898532,22528823425,17694429379,60969490501,22439584210,38938106547,22439715025,17612595379,13581541588],[0xc8d7ae4b961305201f0a12,0x5c6e02a837b9d14072210d,0x1879db3ac05e6240722509]),
(1421924332814798911257030144,[9106916501,22260323200,12960517671,9002406880,8946511251,8947035449],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_12 : OK 14 L15 (d14_12.map (fun x => x.1)) := bat_ok (by decide) d14_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_13 : List (ℕ × List ℕ × List ℕ) := [
(1421924111562061832671410689,[52001498208,13670323333,22528688530,17425994178,51940458678,34390563955,17363081154,39195040485,13582066768,60156042419,53524201649,53446213814,13581214933,53430298694,22423855570,13581541588],[0xd821c3e9b67a450077004d,0x7b3401e865d92ac084100d,0xc6295a01b8743de073200d,0xd5486b73a9021ce0732881,0x5ca68b7431e29d00772882,0xa095b6d214e387c0842a80]),
(1421924332814797811745402624,[9002079205,9107178389,18000586689,54565830307,34423799334,8873614644,8868194516,17240369121,60683425861,8914592984,25915020229,13023782593],[0xe8295a01b67c43d07b004d,0xd5498a23c67b10e07a2884,0x5ca68b7439ed1020792890]),
(1423132963486648823689358880,[22244594560,8951556400,56648686194,8864236755,26720716144,9002410964,8864584835,53425636531,35179093106,31679241160,8864257251,22155486160,26720325829,8864236771,44835787971,26806363504,35171713495,8956452400,26806288549],[0xd7498b6eca1532007410b4,0xc6295a0b13de48707210c5,0x89c2e5734d6b10a06610e4]),
(1423132963486085873735937792,[31085724768,44891000256,53523556531,31047079008,31890385795,9091514515,12966112417,12960869057,53480564806,31851596755,44933631411,13023782593,9091449749,13107668641,9002341349],[0xc6295a01b87d43e075004d,0x5b6301948ace7d201d0a11]),
(1409838912261576974375322104,[34490897188,13439133657,13439004055,55943780660,34491087954,13439461481,13439135097,30211461572,26000052644],[0x5c6798eba43210d0601b00,0x8e9765cab43210d0602a80]),
(1973004959552778113251377400,[12998270507],[]),
(2089027584610813866456232704,[60683477893,4343548515,35483934251,18234241456,8873396579,9024408160,60249303877,44644968337],[0xe54687ac10b932d05d0207]),
(1973308739886404208946841001,[54096417088,31065238786,13670771376,40208729620,48052560342,41014025537,30904737451,13546478256,51641701531,17291406482,60669994167,40065613990,13546283226,17354320018,4476925331,40009558660],[0xd6c815a3972b4e00480134,0x3eb8752c61da4900750305,0x2e3a9b8c14d57600480306,0xd9a50c8b74321e60751124,0xad02b841c6375e904c2848]),
(1977841326157734925959578398,[8957439408,47798805974,30796803408,55924869929,21703961745,9056583269,41014025539,8870423254,41014222144,60240775971,8957377959,60303689507,21703596920,55924934585],[]),
(1974215434142888051471028472,[9091638192,54096417600,40067966592,13066409768,30618676651,9091575987,8982358747,60240780068,22558453448,13114047634],[0xa73b958e21d64c05a0305])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_13 : OK 14 L15 (d14_13.map (fun x => x.1)) := bat_ok (by decide) d14_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_14 : List (ℕ × List ℕ × List ℕ) := [
(1358871307092068490766860318,[43048446273,60240775971,8982160859,8982489819,43048466498,21656794258,30603079083,26003384753,8870423254,17995042501,17995050696,39779158662,21656773521],[0xa73b594cd1286e05c0215,0x2a73b956ed1084c05b0311]),
(1973008279535946843620389662,[9074751840,40349314088,52093703579,49356485665,27277765664,8864263622,30313556657,30313491009,27121594056,30311393857,47470169123],[]),
(1973005622879277496014867486,[21623819555,8950311131],[0xb0a39c28e1574d60480095,0xe57a98b64d1032c04e1890,0x2e3a98bc014d5760482015,0xb4a796e85d3210c04e2430]),
(1973004959552778113342628088,[49372487763,48282762326,13000358951,49356759123,60190455333,26587488983,30313572947,8871190120,60190698353,13133096289,51760044904,8871504531],[0xc364d5ba287e1090471160]),
(1973006508426750661543860649,[13548314123,17370243782,26017380180,4469527525,55863310787,17329142178,34582217657,30872883691,13429823723,25798961623,8778212567,25985924436,8785464804,30313396834,17275873990,21543643338,30302910114,38680254124,53960871268,38790354092,40009566820],[0x97e3526d1c84ab01d0348,0xd24ca837e60519b01d0494,0xe356b1a4c7d802901d1122,0xca0d28b564e173901d2805]),
(1973006508395225464150170025,[31118703106,40065477640,17396250978,8660774059,34403439436,42969130295,40137509380,30904740826,8783122132,30313396834,8785263843,17266436554,30302910114,8783120340,4476925331,34513539404],[0x183a2bcd60e75940170704,0xa90154cd63e728b0170740,0xc6a32d1b8750e940170a50,0xb410ad569723e8c0170b40,0xe4c3a7d821506b901e0c14]),
(1973006803470897113914559518,[18165571160,8949655723,21623942209,43098777921,18078551720,9037736023,8950298848,8950307051,18079207040,8950358248,9038168293,18079080650,18078936776,18166112405],[0xc364d5ba291087e0460341,0xb246dac5398710e0460344,0xc364d5ba291087e0470381,0xc35a96b42d1087e0470891,0xc35a96b42d1087e0460c11,0xb2a594c63d8710e0460c14,0xb246dac5398710e0472244,0xb2a594c63d8710e0472414]),
(1973005254700683017817547000,[8969755872,49372554048,13130607473,61046094624,43193029412,31602044212,13133096289,49214776323,22556629227,26822686496,17361641080,8918843622],[0xa98c14d5672e30b0482409]),
(1973005254556567830815432952,[49372554048,8970169347,43193029412,8868245192,12996520929,39208602216,9024751670,22556629227,13059462626,31418735332,43193214801],[0xda24b658c73910e03a0344,0xda3196b2075e84c04c0485])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_14 : OK 14 L15 (d14_14.map (fun x => x.1)) := bat_ok (by decide) d14_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_15 : List (ℕ × List ℕ × List ℕ) := [
(1973006804043417229461949470,[9038169568,43042051876,21649396452,30618802923,8866490581,17995050696,21649375971,43042154817,18150894693,17991067754,39731972712,18082095258],[0xd35a97c42b1068e0200311,0xd57a98c64b1032e0210350]),
(1864208504234507530626340265,[39708572178,8747934539,34388895699,47465139347,17290344354,25811020712,43189891990,47785305304,47785240281,8783320291,34607313782,8647260648,17219115945,38709940523,51765349201],[0x39dbc085a126e470192901,0x6c90ab4d1723e850172d00]),
(1885964151365483425706396702,[21619625507,9107257993,18075869386,8873618777,51680367947,21623942209,38836207142,12957959912,9002739163,21657495361,9002803413],[0xe6b87a295c1043d07c0251,0xc5a92b786e4310d07c2484]),
(1867554294629369776237023480,[9070827139,31477911787,13017394616,52093834134,22556698330,62187919427],[0x4d56e710c83b92a06a1045]),
(1870274376967214612713193694,[38828976193,52664049030,8866421227,21619797063,30151465195,52664109525,17993944489,38828854819,34453768164,18197632645,34453735395,8967084523,55925491651,25997429539],[0x8b74ea53d29610c0641054,0x5c86db7a941032e04e2980]),
(1873901154534567100813149609,[30889660651,30905458906,62027507891,48282760722,30905389291,39734125256,48084604647,30889730266,30889662699,30337063147,52886557078,13429892826],[0x1e65c302a8497bd0760215,0x1e65d402a8397bc0840225,0x5c31e6a90482b7d076104a,0x5d41e6a90382b7c08410c2]),
(1873901154534567169801060777,[52950519958,48085000407,48085061862,4409637315,47263968471,13433821926,22561741462],[0xa56d214c7938eb0651035,0x3d591624ca8b7e006c1c21]),
(1867554294620503314470637816,[52093684179,9070419334,8871189206,13066401829,34420213730,9070216851,43010368897,31477263322,8918576584,25997616561,8867007913,31411852267,52093834134,13066645105,52093492614,13113588773],[0x3b58ec74d06192a0681015,0x7b65ea31d29084c0621045,0x4c53e1d8a60972b04c1089,0x5b47ec82d69310a0641844]),
(1870274375233891702673375262,[8950507018,8954763782,21586192705,39779158632,17994993064,8950376154,43042881939,9091637429,21589338433,47369169105,8954305254],[0x2a85b436cd1079e0690131,0xa73b214cd9568e0680215])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_15 : OK 14 L15 (d14_15.map (fun x => x.1)) := bat_ok (by decide) d14_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_16 : List (ℕ × List ℕ × List ℕ) := [
(1873901228321543395919791529,[62187911201,60405889443,40065091240,31065173266,40065613990,40823205573,60408699768,34638317541,13433821926,30905458906,30904741291,52886557078,48052556262,48057476817,22561741462,43226993637,22713639112,52891520353,13546283226,62027507891,13429892826,40982568513,40208729665,40208729620,30905389291,31065173281,22558453192],[0xa56d214c9783be0650215,0xd9a50431e8cb2670750235,0x903d5ac24e61b780650255,0xc613d29ae5b487007202d1,0xc4d3529a01be6780650315,0x1d49c302a6875eb05a0325,0xc6ba1973d5204e80960331,0xa2d7648c10be5390670391,0x3b58e710d2964ca05a10d0,0x3e2c61d49b58a070751215,0x7dab13c960452e80961245,0xa58e213d7964cb05a1251,0x1d49c037b6825ea05a2124,0x817d6ca42e50b390672245,0x3d59c6241a8b7e006622c1,0x9e31dac26485b700722305,0x2178e436db9a5c00662381]),
(1870266112825869587378470942,[18094872000,39940490832,8866420203,47798740439,18149853830,21586070307],[]),
(1870266111096487330468200478,[21586192705,25867406115,9053787879,47798740439,8950374506,8870288103,39779157672,8950376154,43042881939,55943373745,17995050440,8870287975],[0x7b02a341dc8695e06a0035,0x9b46a785dc3210e06b0530]),
(1890816876816946965313073920,[8868750245,8873657731,39208741480,60683429961,18126855723,18218690433,39208805800,35483934251,27122937281,8957560483,17994295265,8957544099,8918688997,8918705381,8868357093,27293500055,18126852843,17994295249,8873657763],[0x3d59624ca8b710e06c0017,0xd8c96abe57103240740193,0xacb8ed93547610206d2183,0xae9cdb7410563280742207,0x85dba9ce103276406d2303,0x7d9ba68c321054e0632d00]),
(1872389997477064030354518784,[9076697925,8872442308,52093639019,56388447045,52093703579,8872806835,8922031317,8922043605,8871711702,40349314088,18183454240,9086657477],[0x5e7ac84610b932d05e0107,0x3d87e624a5b910c0661017,0xacb81ed9547632006d1c03]),
(1256140061175503091135807518,[21586192705,8982489819,21699315491,30619129323,8866096859,8864128678,39779214792,8866096811,21589338433,17994993000,8954305254],[0xa73b214cd9586e0620215,0x3c58b624ad9710e0640254,0x2a85b436cd1097e0640311,0x7d9b5a68ce321040631c20]),
(1473765864361271249925980096,[9000182987,9071486087,34914323395,34913706955,30264339041,8867563491,8871496675,8867530724,27122982585,8871447524,27239571675,27310809255],[0x749c865e32db10a05b0017,0x749c862e30db51a05c0095,0xb6d9e8c7543210a02a0643,0x762e849c30db51a05c0815,0x749c865e3abd10205b0894,0xb8c7e6d9543210a02b2443,0x278eb95c4310a6d0662451,0x7b8dca9e432165005f2470,0x4a7cb98d653210e05e2490,0x498dba7c653210e05e2850,0x498dba7c653210e05d2890])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_16 : OK 14 L15 (d14_16.map (fun x => x.1)) := bat_ok (by decide) d14_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_17 : List (ℕ × List ℕ × List ℕ) := [
(1383013495079013391040012288,[13438844502,13438928103,22560019384,13439497414,8915308119,8917384790,17279105458],[0x8dba910547632ce06d2219,0xecd76ba219854300612618]),
(1298163860226990424190615552,[13423117911,13423205480,13423308165,27179344331,13423332742,8915015876,13423138396,8862789061],[0x7a9e43cb658210d05f004f,0xecd976ba54321080611807]),
(1312969577885576613213740032,[13438871644,17272238886,13438936267,8866978996],[]),
(1429026451956919219238706176,[17274649970,13438872156,8919211700,13423209643,43045502322,8869076148],[]),
(1915070763154389714433573062,[4341409496,4340491496,17412742179,26018405155,43146911271,45108796455,26857266723,34572705063,45109844775,26858315043,8863013868,8864984283,4341411544,4340493800,4343512170,8872316520,4342598472,8873360746],[0x9a26be43c85d10701004b0,0xa96243be5dc81070100a0c,0x269a5dc843be10701010e0,0x62a9c85dbe431070102308]),
(1915070763154389712237822156,[12973627366,30224532410,17238974108,34513139146,47339964055,51565286306,8611355628,4332116972,12959735452,25809375716,25792598755,17266299880,42993435112,42976658151,60191761553,34435027605,30124331413,55855794018],[0xc8b57d9a364021e01c0470,0xc8b57da9360412e01c04b0,0xc8b57d9a364021e01b090c,0x5b8c36407d9a21e01b10d0,0x5b8c36407d9a21e01c2304,0x5b8c36047da912e01c2308]),
(1915070763154424898536178884,[12907244761,8871259864,38826142657,30229777208,45310185735,4511144515,53697682727,55909466707,13091770839,18217983073,25856563172,45251020545,4510075523],[0xc8b57d9a36402e101c0198,0x8c5b9a7d40362e101b0264,0xd7e4306c51a28b90190268,0x6b735c12849ead001d0a48,0xab56ce94302d7180071091,0x17ed826b94c3a5001118c0]),
(1915070763154424898438628548,[4356629625,21533988055,12970137319,30208806330,30090580908,34401408684,30226363336,42992778952,4511144515,30229777281,21583082712,4510087747,12959729361],[0x9a26be43c85d1700100154,0xc8b57da936041e201c0198,0x5b8c36407d9a2e101e0988,0xcd936e8b5a124070191403,0xa9c63e40d1728b50171441,0x1a27be43c96d58000f18c0]),
(1914995279077675279051981957,[21537136343,4422085720,61475298113,12982261361,4356629625,38683389560,36452290976,51570494083,12981673687,17233142230,4451002421,43098684562,38786939962,4511582371,4451002933,12959733276],[0x9dc63e8ab7514200020099,0xcd936e8b5a1247001900b1,0x80cd5a129b6e47301900e1,0x7d216e8cb9345a0012080d,0xac26894e5d173b001d0924,0x80cd5a123b6e4790190b20])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_17 : OK 14 L15 (d14_17.map (fun x => x.1)) := bat_ok (by decide) d14_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_18 : List (ℕ × List ℕ × List ℕ) := [
(1915070836977394806022307974,[61492075328,47748327778,47756514981,45251020560,47756387625,8870339816,26930438913,21537136103,60586891877,34401341884,47527925861,47556757216,38773564344,27126906177],[]),
(2089101484005395759300493342,[8967285888,18080321168,21691050305,8966951148,18182348453,25985895715,18080194763,9091189878,21722508097,8951098583,18079600313,21719630259,25980183505,8966434008],[0xab56940318ce2d70070185,0xd8c5b96a471032e0780813,0xd8c5b96a072143e0770815,0x7b0a8695cd4321e0760825,0xd8c5b96a271043e0790911,0xc5d8a69b704321e0762015,0xc5d8a69b704321e0772025,0xc5d8a69b743210e078202c,0xc5d8a69b724310e07920a4]),
(2089106494858569080036514848,[13439326693,8863869396,8861889753,8913281243,49664173729,8861889769,8913546197,8862426267,21707897986,13194608105,31686442697,22562328104,8872222356,8912952293,43080993688,13047541031,38853551665,51764307337,21697250088],[0xc1b94e3865ad27004c0c11,0xa0b721d9568e34c0681901,0x59824e73abd610c0472054,0x5e6a0d83bc912740512421]),
(2089101480550008941047083038,[35949527059,35918069779,18080120521,8956399112,8985110213,21722384163,9091513478,30171408865,18080317672,43109926595],[]),
(2089101477779064832882274334,[17996234441,34576158067,21721335587,44074125497,8866163157,44074518872,30201539797,47338073636,47410522689,34607428934,8987726054,18082226347],[0xb6ca54978d3210e05202d0,0x4d598b2a3e7610c04a0924,0xe69a5dc8743210b0531290,0xc7db63a89e5410205420d0]),
(2089107677935441487861923776,[60255462437,18116258705,9091386432,30309310789,30942540521,47410661987,17992695273,17986739170,34576083553,30311408197],[0xe49a32bc751086d0280151,0xe69a5dcb32108740530941,0xb4ca329d751068e0502051,0xc6b7849e10a532d0212604]),
(2090315420534068521135365152,[39658203041,45578485091,45041621046,51677340887,8872304211,13041937105,39471272572,38853551665,22781463584,31686442697,47410719345,44932581561,51764626340],[0x6b4a3ed7c95810200b0854,0x5e4d8c37a62910b0460928,0x32ed956b4c071a803e1905,0x34875e69cdab10200e1b04]),
(2108445766376945277753376704,[56388535160,30950370257,30229646154,56146806899,17992695513,45578485093,4342402632,45578812768,8872316536,12959465001,43109869525],[0x3de8a9bc76105420151b40]),
(2090315421290075118606605344,[35366543831,9091177604,55987886788,8951555120,52488622714,52570464905,34576149105,34564875985,8872316499,38830063046],[0xb4ca2197503e68d05108a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_18 : OK 14 L15 (d14_18.map (fun x => x.1)) := bat_ok (by decide) d14_18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_19 : List (ℕ × List ℕ × List ℕ) := [
(2089102658946019291152400414,[8866098136,21606026793,9107386501,8951098327,53961022023,57718982697,18182955173],[0xe9d84c273a1065b0690511,0x8d9e274c3a6510b0692054,0x2b8136d9ae0c5740412415]),
(2089101995619987256696209656,[35772616935,35772686550,36471594051,13000346149,22557416423,8869301945],[0xe9d84c27365b10a06902a4,0xb2180c5749de36a0422035,0x706d482c5a1eb9303e20a5,0x5b8d637c4a9e10208720b4]),
(2089101995619986982892048632,[13132834177,61751961681,36471594051,35950704240,22563765638,52354820305,30879312341,22557416423,8968715978,60233452325,8870554790,53958793767,48870021668,57717146761,35772229335,8869301945,36293369061,35773081200,61480401763,57722231236,8868513459,9056149670],[0xe8956b4723ad10c03a0550,0x4a6c385b297d10e03c08a0,0xe85c1ba6743d29007b08a1,0xa2b84396c57e10d07108a8,0xe65c9ba8743d10207c0aa0,0xe7c34895b62a10d07118a0,0x395c274b086da1e03e2015,0x706d481c52aeb930412035,0xd6072c485b93a1e03e2045,0x6d5ca74b08392e103d2055,0x395c274b086da1e03d2085,0x3c7695eab48210d0132087,0x9307ac485bd62e103e2095,0xc5934b270a1e86d03d20a5,0x6d5ca74b08392e103e20c5,0x8e7d196c4a5b32003f20d4,0xa2160e598cd743b0682115,0xe981c6dba5740320402145,0xd5c6ae7943b21080a42154,0x47a6c1d58b9e0320402415,0x7d8e065c192a43b0682445,0x2b4ea673c95d1080a42454,0xe7d84c69352a10b0642514,0xa23c4865d97e10b0642544,0xea584d126c07b930412845,0xe10b432a975c86d03d2885]),
(2089102658369566235430371358,[18095324874,26016303139,9106912901,60219803427,21673127465,44074386870,18095988939],[]),
(2089103840114100760867110942,[18176387552,9098918064,60774517584,48412991072,9099904944,18175400672,60758784864,17997082217,8951094247,8951069664,48428723792],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_19 : OK 14 L15 (d14_19.map (fun x => x.1)) := bat_ok (by decide) d14_19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_20 : List (ℕ × List ℕ × List ℕ) := [
(2089405775952767965470655913,[60669985975,48325061026,57722091970,51817982165,35172570849,44296679878,61742548403,60672948100,53966100436,22560763046,56116093833,13430610919,48870210130,61751842868,57714918025,56110975683,48324059881,36242058450,35167658454,45378493265,51822298535,44301600433,22559510201,36252601905,48859620325,13436960134,45370949060,53956957351,48925679845,56231559363,44360642758,60774658180,56307982473,60721365175,48404799721,45463220420,13670789254,35200164054,52032012455,48428867746,22746357926,36301824210],[0x812b570c4d936ae0410035,0x6a74d5c189b032e04000b1,0xa8479b032e5c16d03e00b5,0x706d481c5b9a23e040014a,0x3756b2c1ae4d0980a10155,0x47a6c1d58039b2e0400225,0x748a039b2c1e56d03e0235,0x2b8136d9a0c574e04102a1,0x8a74e5c169b032d03e02a5,0x7365e4d09b2c1a80a102aa,0x47a8c1e56039b2d03e02b1,0x746a039b2c1d58e0420415,0xa6479b0325d1ce80420435,0x904c681e5ad723b0620455,0xb2180c57436d9ae0420505,0x7039481c5bde26a0410515,0x85231a9d6c0b47e0410542,0x706d481c5b9a23e0420544,0x743e06db2c1958a0410545,0xa9416ed5c3072b80420546,0xa94c865e13072bd03e054a,0x6c7e590d42b3a180a10551,0x964703da2e1c58b0620554,0x706d481c5b9a23e0410605,0xb0c52a6397de4180420615,0x395c274b0a168ed03e0625,0x6724d1ce8b0a395067062a,0x39d1274b0ace6580420705,0x2a6d48ec10b79350670711,0x5832c0b471a9d6e041084a,0x2385b4c079d1a6e042088a,0xbd17584c2a639e04208a8,0x4ced7260b59381a04108aa,0x5c3986a1d4b270e04108b0,0x93c5a168e274b0d03e08b1,0x931dace65274b0804208b8,0x9a143072b6ed5c804208ca,0x9ac43072b865e1d03e094a,0x7b4c681de3a29050670951,0xc6e72b3a1590d480a10a2a,0x1c3b867ed4092a50670a38,0x6974e1c5803da2b0620a8a,0x47a6c1d58039b2e0420aa0,0x6a745d1ce9b03280420aa1,0x9c4ad723681e5b0620aa2,0x5c6d83e194b270a0410aa8,0xb5c7de412a63980420ab0,0xb3c17e86d9240a506710a6,0x7e6c3a2b10d59480a110aa,0x2385b4c079d1a6e041110a,0xc4b71d68e293a050671145,0x4ca97230b5e861d03e114a,0x6d70a2b931c485e042120a,0x1db08475c632a9e0421222,0x6d70a2b931c485e0411224,0x5c3968a1e4b270d03e1225,0xd139e6ac54b27080421226,0xdec46072b38591a041122a,0x4796c5e18da032b062128a,0x6a74d5c189b032e04212a0,0x47a61c5de039b2804212a1,0x3970e2bd61c485a04112a2,0xc5b0e47d1632a9804212a4,0x4c9072ad31e685b06212a8,0x41a97230bd56ec8042130a,0xa94c685d13072be0401502,0x746a039b2c1d58e0411504,0x32de95ca6b410780421505,0x32569e1a8b4c07d03e1506,0x8e70a2b931c465d03e150a,0x708e461c5b9a23d03e1542,0xb2ce01d743659a80421544,0x9ac43072b685d1e0411602,0x5c3986a1d4b270e0401604,0xb01e2a8397564cd03e1605,0x16b2e938a570c4d03e1606,0xceb25936ad70148042160a,0xde3210b47ca95680421622,0x1eb06475c832a9d03e1624,0x5632c0b471a9e8d03e1702,0xb2160c57438e9ad03e1704,0x4ca97230b5d681e042180a,0xac19586e2743db062182a,0x756b9a234ec1d8042184a,0x5862c0b471ed93a041188a,0xc2e06495da371b80a118a2,0x6e7d9230a5c481b06218a8,0x1839ca042e7bd6506718c2,0x6570a2b93c14ed8042190a,0x2685b4c07d91e3a0411a0a,0xd7e63092a485c1b0621a22,0xe2c9564d71a3b80a11a28,0x908e36db7ac12450671a81,0x92aeb17346cd580a11a82,0xa29017eb3cd46580a11a88,0x2b81639de0c574a0411aa0,0x938104ca2bde7650671b08,0xa6479b032d5c18e0422015,0x746a039b21c5de80422035,0x812b570c4d936ae0422051,0x93071c485e2bd6a0412055,0xd6071c485a2b93e0412091,0x5c0b632a9e47d180422095,0x4276ced18a3b09506720aa,0xc5934b27068a1ed03e20b1,0xd6a2ec481790b3506720c5,0x1d934b270e6ac5804220d1,0xc4091e68572ad3b0622115,0xe7c60d5943a2b180a12145,0x32589d1a6b4c07e0412148,0xc49a5e8617230bd03e214a,0xd6071c485a2b93e0422150,0xe347db06295c18a0412151,0x7469da032c5e18b0622154,0x149ad56ec7230b80422158,0x812b570c49d63ea0412415,0x8e9012ac4db36750672434,0x2c0ea371b6495d80a12445,0x8193e7bd6ca04250672446,0x7d6e485c13092ab0622451,0x90a246cd5eb17380a12454,0xe6d75c4819230ab0622505,0xe0c271a3b9564d80a12511,0x2a09cd46517eb380a12514,0x3918bde7604ca250672518,0xc49a5d6817230be0422540,0xa01c2743d9586eb0622541,0x70654ec1db9a2380422542,0x85261ed93c0b47a0412544,0x5607c14eda2b9380422548,0x6258d91e3b4c07a0412550,0xc49a5d6817230be0402848,0x7e8b9a23461c5d03e284a,0xa6479b032d5c18e0412850,0xed23ca95610b4780422851,0x65231a9e8c0b47d03e2858,0x4ca97230b5d681e0412888,0x2bec3659a01d748042288a,0xc5934b27086a1de0402890,0xe10b832a96475cd03e2891,0x2b6138e9a0c574d03e2898,0x23edb410795ca6804228a8,0xbe17564c2a839d03e28b0,0x2365b4c079e1a8d03e28c8,0x612b570c4e938ad03e28d0,0xe8071c465a2b93d03e2948,0xec2bd70145936a80422950])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_20 : OK 14 L15 (d14_20.map (fun x => x.1)) := bat_ok (by decide) d14_20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_21 : List (ℕ × List ℕ × List ℕ) := [
(1885990429447235169805842945,[4372810729,13510562027],[]),
(1885990429447235169539504649,[13510631642,48014313299,60845738323,8668830439,4390640358,43187783762],[]),
(1885990429663407953543056414,[48835477523,47477630529,47477507875,8868326858,21656325667,43197240616,8866355915,21669956899,47468070691],[0x47926c85db3e10a0100a14,0x269475dc8b3e10a0101814]),
(1885990429330282312979034392,[4339264901,21590293801,4334674795,43005372452,17240157642,12960918986,8864322539,38728485559,34416478759,4339369699,8864065722,60308951844,8873420472,21669975588,8873295269,25916026001,55896714353],[]),
(1885990428906803488616997176,[13614837088,34471002921,47477643044,25996413735,26768153895,8862295400,8914523883,4340308069,21703543588,25991523505,25918122433],[0x593cb28ad74610e00f2444]),
(1885990429411206441531564081,[48068877925,13427726571,4489405300,60157041492,56031868260,25811276747,47746086484,48819614753,4374129109,13427795674],[]),
(1885952945555191275035681080,[47782813285,12994423953,60667702149,34420674089,13000816530,25833884455,4340968035,4343905667,43182730321,8861969803,56014154833],[0x80c935a12647bed0190815]),
(1914995426534181336767890176,[9024719875,8873667636,8864917829,8865008355,9106072725,12967327526,9105876569,38695849546,8873397411,12959033297,30229940931],[]),
(1885952945699306463111536696,[8864392922,47308766806,12994059047,34531257569,60190530392,25991523505,8864327899,4339586789,43182730321,21513364442,13000816530,4342589621,56014154833,25917768487,8870156374],[0x80c935a12647bed0190815,0x80d935a12647ebc0192c01]),
(1867856542045070077834551352,[34601015847,13061178665,4335064459,25918122433,60308936740,55896857618,8864323819,8923426136,8861888216,47477519908,4335394363,4337165674,12996169001],[]),
(1885990429443013044888876545,[60969758885,4360289701,21661935827,61651040289,22315454699],[]),
(1885990429443048229527271937,[22206975456,22528768514,13670595077,62817196097,13510765322,43025351657,42975216617,38790424522,38793635530,13510562027],[0xed473829b16c50a01f0a84,0x5b8de3640a2791c01b1812,0x4a73e2c510986bd01d2504])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_21 : OK 14 L15 (d14_21.map (fun x => x.1)) := bat_ok (by decide) d14_21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_22 : List (ℕ × List ℕ × List ℕ) := [
(1915070726231310612674003136,[8963286995,8962697684,8865572916,25925117739,8865179796,26323751895,30224270890,60206818657,8865269987,26323705415,8865138899],[]),
(1914995426534648903006830814,[8968989450,61919474721,25965112801,8968989642,8866156216,8866143928,8866348744,39208872138,8868513512,8868325066,25949195811,30618991766,25969116963,38677308106,43197240869,25964922659,30095622840,8868316810],[]),
(1885990503229989339995486729,[21880694443,61651040289,42970891753,47336034006,34744155301,34522364646,21938366008,38793822695,60308928898,25918030263,13510765322],[]),
(1885990724050486268413984512,[61114164353,8931431392,43197432469,18000455585,34453515210,60683498405,13127430808,34554176883,8937265888,8873426339,21654678753,60683434565,60441670979,47300749281,13064743393],[0xe35097d1a62b48c01d0225,0xe35097d1c62b84a01d2029]),
(1864229765270629861121851817,[60673992376,25968139828,30616563128,4360416695,30084357355,47469188916],[]),
(1864229765270629860855514537,[48298549362,13545564891,30889662699,30889660651,30084356331,13670333031,47477515634,43076731880,8828398007,25963942884,4418421720,47465981298],[]),
(1857882905222055051786289400,[48657522903,48282755701,31144467691,48158003941,26589081265,48056575953,48282825317],[]),
(1864230060454563836684009720,[9053465971,12996650465,8967148512,13125456568,25834105265,60455823032,60187387576,47621264356,9106930294,47352828900,8916805344],[0xb2a6d875e43910c0462448,0x6dab2435987e10c04624c0]),
(1871432267538768384764264384,[61253779879,43503574603,9035830507,60284832551,9035637979,18000325761,43503637483,9106928794,38852980261,18000358530,60439116361],[0xd58a6e107cb93240210017,0xd37a8e105cb94620200215,0xd37a8e10529b64c0202015,0x9cb8d67e105432a0222143,0xd58a6e10749b32c0212214,0xcd5bea3210987640232503,0xd6789cba105432e0222540,0xebdc97468a103250452550]),
(1361402163922447951886835712,[13438936263,13438843990,8922627158,8915315799,8913342069,8920003814,13439366374,13439489732,8918030020,25902595506,17276878226,8917534533,8919508327,35527973929,44686237227],[0xae94365c8b7210d031002f,0x8d710ce9a32b54603200a3,0x7d8ce10329ab546032020b,0x8dab7961032c54e0250283,0x7d8c61032a954be0320a09,0x7ca4d56109b32e805e0a89,0x9ea7d4365bc210805f0b88,0x8d710c6a93254be03220a1,0xac7564d9b1032e805e22a1,0xae9437dbc65210805f26a0,0xecd4365a987210b0302807])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_22 : OK 14 L15 (d14_22.map (fun x => x.1)) := bat_ok (by decide) d14_22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_23 : List (ℕ × List ℕ × List ℕ) := [
(1924668381280767824886758400,[13438871643,13438932203,22698146834,8923405748,17272259370],[0xd678bae1054329c0220899]),
(1905325568163556032667156480,[13438871131,13438869078,13438932203,17270230586,13438932075],[]),
(2040696925760397281057569792,[13438932203,17278975122,13423140442,8923405748,8869075924,51717234036,8912956837,8873269940],[]),
(1885954421727064107159624704,[17275384614,8870124244],[]),
(1283905207559566540312649208,[13439264987,38800544548,34521314086],[]),
(1941579765950634356143004672,[17274336038],[]),
(1859115418209586010872094432,[8918653824,13439129532,8867265684,34913621940,13005272344,8867003508,13099969317,55914375462,8867069335,13439064972,55998243877,17342524712,34913622900,38729280808,8866995383],[]),
(1242652982972740411110879424,[8872228934,17994993064,34564812353,4332510084,4342398023,21655448905,43042205001,8872245319,12960508969,17998915621,4342565747],[]),
(1865459919595349138146967582,[21689879075,25933467171,31142026680,38769085987,48321891446,17994005655,21647643319,17994069398,25933588545],[]),
(1924687243422752401132819881,[26966793392,34389611962,51582231508,26851717765,47393844305,31550630676,26849295512,25851042690,31509222576,31475668656,17295391893,17295579314,34488440348,55864166823],[0xb4c76de152a03980180854]),
(1992388852201510062906553088,[31815020569,31548058801,8866094696,21584002601,55864164935],[0x59423ace86b710d0120154,0x59423aec68bd1070120454,0x8becad54107632901510c3]),
(1899303936127685186667269150,[17992891542,25901502004,31189207478,21638620993,47337426484,12964976568,12960848252,51763038755,17994013116,34437781436,17994339692,26847206281,25968660099,25932590407,17992957333,38752308771,47358561923,47335074887,21638300019,34421003452,55948061000],[0x560c473281aeb9d00200c5,0x560c473281eabd90020425]),
(1860324346046813274123804384,[9043428228,4332308699,4332182428,40537024549,8862030012,51762308513],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_23 : OK 14 L15 (d14_23.map (fun x => x.1)) := bat_ok (by decide) d14_23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_24 : List (ℕ × List ℕ × List ℕ) := [
(1861231040411524452156970889,[17926679984,4351056796,38762900869,13072056708,4485268458,8647138204,26000664901,4382514844,43166118993,34408412311,13426546620,12920280188,17224684486,4382825175,8647137180,8647198676],[0x4bec6d518972a03019005c,0x4ae93d5bc0271680020452,0xba843195726ecd00070862,0x471c56309b2aed80020870,0xbec79d32456a8100070c12,0x42a85069c17bed30191058]),
(1860324346046813273050062560,[8871204788,17203516060,51610572466,56045429541,8933396665,47782792308,13075202538,4342388676,17220295580,4332181948,4333491081,38802646820,30219036709,8862030012],[0xc8e2395647ba10d00404a8,0x50823d976a41ebc01c0891]),
(1860324346046804752908689120,[8909216188,56045677153,51769484580,12907434652,8865955224,4338537587,47782792308,12924214172,13016313489,17326779174,30124418481,4340287940,34523194993],[0x3d925018a674ebc01c0861,0xd469ea7538bc1020100c14]),
(1860324346046945490464149216,[56850800661,39465767654,13048819297,8862029980,8865954968,56803549221,56045677153],[0xb5a9724de6c81030110854,0xaeb54dc6327810900f0c14,0x7824ba9c6ed51030111128,0x48dcab57236e10900f11a0]),
(1860324343885085453044813760,[9005218164,47319910930,51762308513,55897598246,4332960216],[]),
(1861231038141710240027286337,[4377322422,8652115335,17382482646,51584022484,8646023324,4371766150,35199948720,35199694740,4450586323,30113381528,43062715713,8712402232,12959924523,8646349945,12919823497],[0x3eba8c51429d76001d009a,0x427850361cabed90190298,0xb6c24a170d3e58901b08a8,0xab4cd2780395e160051105]),
(1865476445674651092951396544,[9006442816,39778891813,34913642822,55956548289,8867016009,12965759269,18149813073,8862097044,8872414835,17986804626,56038410867],[0x67e45da9cb1032800e100f]),
(1860324343885222067364564672,[8925728139,13049620517,51670788901,13040520914,17718037899,8935166092,30228227457,38712714977,8867060915,34408215703,17394936614,8861834377,51765388961,13040494033],[0x42a850631d79ebc0190415]),
(1860315196461752714186202848,[34913689015,8865954968,47782792308,51761194657,34515048230,13075202538,4337546196,30124090849,4332309883,8863143868,4341356468,17389988561,4338211960],[0x42a850961c73bed0190059]),
(1860315196461744193038192352,[8865954968,34913900980,8863143868,13048571685,47782792308,38719008353,8866280595,51603663653,55998244901,30228227457,17410172545,30124418481,17390249649,13048819297,34913689015,51760948261],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_24 : OK 14 L15 (d14_24.map (fun x => x.1)) := bat_ok (by decide) d14_24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_25 : List (ℕ × List ℕ × List ℕ) := [
(1861533271866005690892292032,[8922384532,8938117299,51737895973,55998243621,13498420432,17242425026,8861834121,8862812555,51769583265,51769352997,4333492163,56045429797],[0x3ce7ad5b246810901200ac,0x3ecd275ba486109012028c]),
(1859115420227339657374076640,[8920746368,8912951692,8867060919,13048573221,17378717377,13193762716,9006259011,13016078373],[]),
(1473845858808487911385595934,[8866670217,38836193315,8866360744,56708410217,57287060289,8872373865,12966013801],[0xcdba1076543298e04f1303]),
(1247488686247258278142046208,[8947353392,18082703777,8872246342,4342565747,22028800967,8947353401],[]),
(2321147906585660739205214918,[4340567768],[]),
(2321147906585658540181952140,[4340567768,54182028705],[]),
(2321450138040564327779447437,[21917385689,54182061345,34555085361,51982687125,54182061601,4434676649,21917389724,34404093625,25856631255,4499814056,25856434631,4469857237,4474525068],[0x8c5d7ea4329b61001f0a18,0x41ea72903cbd85601b1308]),
(2167322428965268758262042662,[8938677680,49757107232,54451512881,54451597347,17270172456,44573339345,17270171944,25998862529],[]),
(2321147906585658539645081228,[4332187064,25809114348,43013149877],[0xd7e6c54b2a039810180445,0x9a53c14b72608de0190981,0x5a872b4c1693de0191051,0x65ad27b4ce093810182083]),
(2321147906584569954414143110,[4387884522,21539237497,55873817457,8618565260,13067656069,60149764741,43143910540,25900200914,21634081123,34388233802,21638849489,4506309285,47288997772],[0x59eb6d80213ac470160249,0xd7e6c54b8a0391201804a4,0xc1d6a780923b45e01709a0,0x5a872e4d1693cb0191051,0x95a3c2e4d16087b0191250,0x6a5d1e4b87093c201820a2]),
(2321147906621689466902820485,[4360280693,21639578534,30084556212,18184436353,47467113585,38747229862,4359623861,4422096101,26017437573,13121132661,42975477044,21702494118],[0x451ead02c78b39601e0854,0x8c5d71a4329b6e001c0a18,0xd2138bac7e6054901c0c44])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_25 : OK 14 L15 (d14_25.map (fun x => x.1)) := bat_ok (by decide) d14_25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_26 : List (ℕ × List ℕ × List ℕ) := [
(2321450138040564327244640909,[21750209223,13067714964,51766273721,39998381770,21964564089,42975481147,13013114545,47288997772,4390639996,25856299500,25856633303,38747825827,4390897370,4390640252],[0x65ad27b4ce093180180229,0xb5c6324a7108de901b0a18,0xd1283c4a7506be901b1308]),
(2321450138040564327177533061,[21965143200,45570166096,51687631721,55964691282,13040215464,8781284568,4470820051],[0x6a5d1e4b870932c0180464,0x65ad27b48e0931c01804a4]),
(2321147906585166921045452422,[25809246956,42995582676,4340375180,26002750101,38862510245],[0xc8bd9e057a41632019100b,0xd6ec7ba490518320191043]),
(2321148792461299632220299494,[26539555984,47324440360,51702244904,38870919809,8968525804,30618738358,8865176556,8865178841,47324865953,51767323491,8865180633,38869870753,55947588370],[]),
(2321147906621233032708829892,[40498113617,8620004502,4540483219,34533000377,58253034778,42995077516,53994752720,26002750485,8751533784,4336179942,40304959952,8742693078,4336314836,8725851300,60154857107,47339263884,51766277797],[0x80b19e5a32c746d0080305,0xa49b5e136072c8d007082a,0xd2138e057ca6b9401c0868,0x2759ed31ca6b8401c0c28,0x5036ad89b47c21e0062182,0x1e8367ab52d0c940052190]),
(2321147390076334987481814668,[39139302016,35079146640,51767520098,47339263772,43029943083,8745561304,4439850131,43097834425],[0x56eb9d23480c17a0160a24,0x1c743de5692ba800041e00]),
(85542959731846734051823648,[44932653101,8862925718,8868026276,13060877281,40001192747,30168705069,43007159265,39633141024,31851670816,22558132267,8865940902,4332038295],[0x43a2e8c7956b10d00f2054,0x342a9e5bd68710c01220c4,0xc743de5692ba10800420d0]),
(2321450138040072708642903693,[54371851041,57385511344,4358252472,38871073122,43366716354,47577725125,4434676409,34539129283,4387489721,51767241634,47419837651],[]),
(2321450138040072708642879109,[34796192953,43412345996,21705963409,8753950424,43366269881,42968865676,4468233404,43098280898,4489532613,54182110626,34378924969,4457868744],[]),
(2321450138040072708645008013,[54451089696,57193974139,58269811978,47734697072,21506718867,21856287187,25856698313,21968175289,4389586873,4389975747,43085186233,43085574851,38870870661],[]),
(2321450138040072707837604550,[54371822481,34397088932,55857367670,8753950424,4490319756,4340877012,55857037947,4341683366,8616727750,4340942500,8616727718,34396758441],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_26 : OK 14 L15 (d14_26.map (fun x => x.1)) := bat_ok (by decide) d14_26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_27 : List (ℕ × List ℕ × List ℕ) := [
(2321450138040072708913443461,[21934621648,56311724645,57385445809,42975579587,43098280898,51702507224,21873734608,47577547866,4423763635,26002952562,47307663192,43085744563,42995341644],[0x5036ad89b47c2e10060c90]),
(1857858117821250504974668318,[34550703908,30254688291,25946088740,21650073123,47473313571,43162617123,17237142986,12957904330,38711651781,30204357417,21582965289,60186471317,34584237860,30288222243,55893605527,25979622692,21683607075,51596537237],[0xea987d3645cb21001a210c]),
(2321147980300614555658138245,[45302692273,38685821014,43960534449,4391673510,60153882693,21505950614],[0x6b721dc89a3e45001f0c21,0x621b7cd83e9a45001f1209]),
(2167322445379904237608915174,[8936582320,17390971057,43076676899,8870795204,8870610836,8870348617,4339653815,25891564840,8936471657,17343786673,4340374682,4340504492,8939620715,4335131831],[]),
(2321148790265652135869567008,[9093608262,9057815888,25995848385,4332052151],[0x594ca32b786d10e0122144]),
(2321147904965490756823707648,[9057619299,8953808851,22028800999,8948606167,8861890532,21711243555,31908273184,12963655208,9057824064,4343429958,30171278561,25962490065,12963652904,31908347929],[0x19d64b07a23ce5801b0845,0xbd916ea8c7543200012150]),
(2321152626756635475470037760,[60249426275,18184505888,36421475392,8873274181,40750123616,27122328263,27139105479,17994343079,30209723977,53963238760,45104745289,54086969440,45226379584],[0xe89c7b534d2a1060290254,0xec7895b32a4d1060290854,0x9342a8cdb67510e0132054,0x2db3896e570c1a403d2055,0x85dbeca9107632401520cc,0x37c9da842e6b10501320d4,0x39d7c8a46b2e1050132154,0x8be5dac976103240152170,0xcba8645e103297d0142181,0x7d468b5e10c932a00e21c4,0x768d45bec91032a00e21d0]),
(92789730714576199427293184,[13490356311,8929050711,17986587751,27141583433,36270494282,8861878631],[]),
(2325989808797517945627897856,[8957164864,56958764329,21673133866,21787555031,8863923927,8866096310],[0xd375eb6a8c491020110854,0x7d468b5c9a1032e00e1413]),
(2321147463899551183944030081,[4359241338],[0x6c2158703a4b9de002020d,0x19d64b0e7a23c8501b0381,0x7c340a65281b9de0020445,0x19d46a027be3c8501b0491,0x6b721ae4d903c8501b1049,0x9d562b874a3c1e00031111,0xebd40a627913c8501b1601,0x4a71e920db63c8501b2051,0x5a360c47281b9de0022085,0x4a7e1b26d903c8501b2109])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_27 : OK 14 L15 (d14_27.map (fun x => x.1)) := bat_ok (by decide) d14_27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_28 : List (ℕ × List ℕ × List ℕ) := [
(2321147537614470159890648800,[12971402936,34421286337,21539245691,8862100151,8862033080,4336171747,13017115429,25858401241,21535189958,4337624243,21535057864,4343499379,13011068641,21539571830,4340556856],[0x57921b6cd3e84a01d0225,0xb7c6a3294d8510e00b0454,0xb5c631097d2e84a01d080d,0x2c6497eda813b050080825,0x9283a76b5e14d0c0051441,0xb7ca6d28439e10500a1450,0x93c2a76b4d8510e00b2094,0xb786a2395e14d0c0052181,0x8dc267ab439e10500a2190]),
(2325985306640172547813949470,[36152814737,48761941201,43153460662,40481557056,57385663040,36152908832,48762051616,30163545409,30163421987,38769674435],[0x89eb0635a1c7d240060035,0xcba86459ed103270140a30,0xc5ea6b872d103490790a31,0xca65e8b72d341090790a34]),
(2321752369495468947145823885,[4443459243,45108840899,49937534403,38869821605,9006861995,51767307173],[]),
(2321752369495468947145791117,[43366007737,43680584844,38870805125,56043399861,43227135427,43498658124,34542275731,47419903187,54243480971,54243414939,9006861995,4458325464],[]),
(545455767362234355086897950,[18183921785,52093691369,18215313545,61824205255,8871570853,52093628009,9073370857,8871603622],[0xceb9541086a732d0350017,0xb9ce105432a786d0350035,0x689e3210c4a5b7d0360815,0x689e32104cad7b50362015,0xb9ce105432ad6870352805,0xceb9541068ad3270352814]),
(19045246647579799751229440,[13438915688,22659842859,8916342360,8913381765,22649422139,50130707565,36389970237,22650466362,8922629719,8922633592,22662988459],[0x21ba9543edc8760039003f,0xce21054376da98b038100b,0xcb210543d7698ae0381019]),
(945554153582749606071213560,[22659763383,13439396285,27179596170,22656625816,22559492535],[]),
(738921670204483508501581022,[31189292489,52664047464,18111055577,27125239475,31189228649,18200499832,18200172167,30949338565,17998310805,18111387337,31759590347,30938617545,31517789891],[0x65e8472c031abd90260055,0x65e8472c30a1b9d0260815,0x58c79a6e1023bd407d0945,0x89da6b7c321054e02b094c,0x8d476a3c9e1052b04a0951,0xd84a376c109e52b04a0c45,0x69ea875c2310bd407d0c51,0x98db7a6c103254e02b0c70,0x98db7a6c103254e02a0d40,0x98e7564c1032bad02e0d41]),
(1084263327312280030499949598,[18201213541,43162740289,21672054051,51634186049,56388859274,9089693786,8872697016,18201620597],[0x87e529b64ca310d0201414])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_28 : OK 14 L15 (d14_28.map (fun x => x.1)) := bat_ok (by decide) d14_28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_29 : List (ℕ × List ℕ × List ℕ) := [
(736198934119415247850717214,[18232686245,9089095301,21604945187,56388719976,18000542902,8872557718],[0x65e031abd98472c0260055,0x8adb796c5e103240250d10,0x86e475abd93210c0243050]),
(738921672510326517715176670,[58392199187,63257600021,27125239475,17998310805,49944013921,40816028737,30292397603,55960489507],[0x98d7b6ae103254c02a0543,0x65cea97d104b32802f0544,0xda69b43c102e7850470545,0x56c97ead4b1032802f0550,0xad6439bc2e107850470551,0xbcad5e72683410907c0554,0x987dbcae10325460273043,0xa36dbc92104e5780503045,0x3a6c9db24e105780503051,0x32db675e84ca1090133054]),
(634662453122798864111743744,[63259836471,63244107831,36250961642,55987891781,60291255623,51714141057,18000564921,47422327939,8872225349],[0x9c65d732a8b410e02f0514,0x56c97db41032a8e02f2241]),
(649071306518695616457371648,[18081750560,8955067712,31906179872,18081656465,57819642400,17998294673,8871366003,41049893696,8954858867,62685166144,8866087894,62554092874,57720026410,40817114186,31689129002,4341331270],[0x87e9b6453c10a2d0290151,0x78e9b5364ca210d0290154,0x98eba5746d1032c02e0550,0x43cb96857e10a2d0290941,0x34cb95768ea210d0290944,0x76edcb9a851032402d0aa0,0x76dab5948e1032c02e0b40,0x3e5860cb9d1a27402c1085,0xe3586b90cd271a402c2025,0x985cdb7a6e1032402d3410]),
(1112392090113705844459073566,[62685069331,62637883411,61481241891,40817077313,49941990771,31689682097,47417908295,54417123136,57819642400,8949063897],[0xa5876be9cd103240520550,0x43ca28675d10b9e0290941,0xc83b9a2d4e571060280944,0x65c4bae7981032d02f0950,0xb85c9ad67e3210405222a0,0xa384dce9b2105760283201,0x8c3574d2a6b910e0293204,0xac59768b4e3210d02f3280]),
(236877673273601201547621120,[9071599721,9020589507,9056117669,39208666027,54493818473,9035825227,8952432323,8920851621,45366889803,9020098379],[0x98103254dbca76e0270017,0x981032cdb7a654e02d0057,0x86475abd3210ec90240541]),
(735991684978205571095621662,[21655400001,4339370358,34570710337],[]),
(719377879830972785192091584,[41014222917,12962600744,12959468073],[]),
(1310627875559767011101881088,[9022335587,4341329477,21588553089,8871299427],[0xdec532ba10987640000833]),
(691671110360372146090295232,[8862035076,30211662885,8871579303,8873289545],[0xd8bce310645a7290100115,0xc8bd6472e35a1090100154,0xd7ec32ba109854600008c3])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_29 : OK 14 L15 (d14_29.map (fun x => x.1)) := bat_ok (by decide) d14_29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_30 : List (ℕ × List ℕ × List ℕ) := [
(628529015231513030905940992,[8946497987,8864446516,12963640614,8950895817,8871187784,55980452134,12957764274,51583882568,51567104584,8871497107,8870250963],[]),
(1112371738059481461253446656,[8923405268,17276433190,8871173556],[0xbeda8109732546c0540839]),
(234281869804948950517554680,[30209561380,8869088151,8869088407,8919223191],[]),
(328690321184091774234361856,[13423139673,13423126105,13423205226,17275455031,17270229816,4332281252,4332960101],[]),
(327709573815560692934737920,[4334017606],[]),
(314108492966647755506581504,[4335060296,4334011975,8870135111,8870382723],[]),
(318944196244543322252001280,[22028733255,47798519111,12958422314,4335061832,12963653161,21549886897,12957373993,8948565955,4335060296,12958423850,8970800192,47319689809,8870382723],[0xeabd69785c103240090550]),
(19070079854128758375153664,[13438839173,18078508657,8861878884,8863852614,21578272179,4334074218,4332100424],[0xe986a7bd103254c0010503]),
(382100615561769399448109086,[30737354842,8872584876],[0x43b67cad1059e820040245,0xc76b34e81059ad20041045]),
(314101409420301146605907968,[35483931946,22028732487,8954036295,17986600322,8861891716,8870317171,12963652905],[0x8cdb9653ea102740100a81,0x8dcb3ea965271040101054]),
(382100606455385390125026496,[8872520586,30210615845,8869807319,47552350851,8919966845,8870137415,8870382979,12963884129],[]),
(318937112698196713351311360,[8946485171,8864384584,34440292945,12963653673,21522827139,8949117895,8864417411,47271080518,8870131014,8870317171],[]),
(556389227661295949724103454,[26504956240,26450443600,9002925654,51705367331,8867146093,34384241261,8870284649,30293706851,38682346091],[]),
(549135670724662787480683945,[36468448833,35931584020,49283095617,48746232340,4416203725,31427968408,31475683513,17266288857,56074133890,38860726706,31428497593],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_30 : OK 14 L15 (d14_30.map (fun x => x.1)) := bat_ok (by decide) d14_30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_31 : List (ℕ × List ℕ × List ℕ) := [
(542770215097688198777274616,[25951294244,30209326610,4335066024,38782749476,55942703140,12997668370,4338669239,43009558053,8867264979,8870399379,25998667345,8867002983,8870135463,38782749988,4342585991],[]),
(784531475687770361044779526,[4339325285,21651727297,4334344650,25849593123,4335454282,13013143147,8869238980,4342519972,8949192906,38730329383,17240091261,38730327591,8869210308,4339322213,4341533093],[]),
(384660364159232914783174656,[4331972185,13423209834,17270226232],[]),
(1407341330089458264368742968,[8919214005,8921311205,21577256242,8913988470,4339257014,4334014118],[0x9ea78dc463b210501a0a90]),
(1407341330089458264368874008,[26755548448,4332046246,8862287846,21582961705,4340311463,60326758179,43967849793,8862279654,47427366193,4332054379,4343444935,4332054380,21582961193,4332042090],[]),
(1322791911097863995654492325,[4377331051,34390441046,8668175542,47297913242,21501298612,60157033654,17219239369,8672169355,47297717676,13077178650,8672479686,4534486923,4534797254,4394104003,38853256002],[0x6be5d784021ca3901b002d,0xa4e5dc8b023761901b0129,0x74ae93d5bc026180020229,0xabec79d324561800070609,0x4abe820c61d539700c2882,0xa5d02bc8749316e0052c02]),
(1322791837310887683632255142,[52001002212,8667967961,21529933769,17410659973,54496697893,4433825493,38694279876,8672471489,13125536395,4377331051,17206462683,38749852727,17399187813],[0x2de8405c76a3b9101e0611,0xd3bec2a5618740901c1211]),
(1322791911097862895870267620,[47947293888,51862617737,17219305947,12983978635,21637672387,17323644613,4340377244,51819833490,4542596787,12970407881,49673361940],[0xd3bec2a5618749001c0145]),
(1322791615948903414256949282,[17592312512,22226940288,47721014672,47296670300,8727683527,4376921542,4481935708,17270168761,22591621329],[0x80deb953c126a74016020b,0xa42b3cd689e01750160458,0xa42b3cd589e01760160941,0x80de69a3b12457c0160a90]),
(1320676364700514208134749240,[40194097952,13316041808,13619030352,8870139845,38676452042,12917122503,8649040327,12929590711,21634404804,4359299735],[0xd6519e3b0c42a780180434,0x4be1d2630795ca80180522,0xd6214eb30795ac80180c21]),
(1323094215222851300599028768,[21752959668,17270692808,12916536698,8689071299,22578511145,38732741841,22592411825,47274236452,48616413732,8649040327,51621837186,12917062002,17270690248,4389975251,21504498979,4359299735,48616480035],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_31 : OK 14 L15 (d14_31.map (fun x => x.1)) := bat_ok (by decide) d14_31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d14_32 : List (ℕ × List ℕ × List ℕ) := [
(1407341699024339739912536262,[4338412252,4339326667],[]),
(1407341696826578929868308480,[4332940981],[]),
(1561933286060232277353398272,[27153113408,18026455392,4332415060,8936350560,18083751537,12957350694],[0xd63c9b08e75a1240180115]),
(1576477881411200207357886976,[9037704820,4332959206,8948596339,8932867750,25844955154],[]),
(1576477881411200198767956480,[8932860854,12966808360,22291799596,4333495658,60939158824,30170798633,8862803430,8870133334,4334283443,4340350565,17205273318,4343572276,8925720246,21533240529,12958050481,25844955154],[]),
(1576477881411200207232057856,[4334283443,12914582197,25827595307,17295387448,30155811249,8870133334,8861902772,12980444716,12931360437,12953840738,43081897512,43191997480,17241631762,60202011171,25844425656,47292052566,25844362024],[0xd3687c512094bea01c0125,0xd3687a512094ebc01c0509]),
(1551060314364788688241950720,[22113738807,8863934823,60444485241,21582954024,4343572329,8873485433],[]),
(1549607441896009312254422304,[8862932424,8866995636,52886105383,40806509354,22561286439,48058445094],[]),
(1551118151872802119456548877,[25795227066,60232810920,4401130455,51632031715,21677466839,34517279930,12958882236,60164516985,60169897384,60148917849,60169963943,8730045004,60164778071,38680126906,12990534028,12906649237,12953443483,12959143307,12953704539],[0xe09a287bd4c653100c0115,0xd3025714c69eb8a002024a,0xe7148602b5cd39a01e044a,0xd2c9b605183e47a0020642,0xd8b3c514092e76a01e0648,0xec80bd3547a629100c08a4,0xe4072518b6cd39a01e120a,0xd9625c8b703e41a0021242,0xd3584b9c612e70a01e1248,0xe5143602c7bd98a002140a,0xec548b93617d20a01e1442,0xeb743c89615d20a0021448,0xe4bc3518097d26a01e1602,0xe4cb9713085d26a0021608,0x8941a2d6ceb53700082025,0x6b92a870d45ec3100c2111,0x8be1ac7324956d00082184,0x81cb3e4ad7956200082814,0x6235c94a8dbe07100c28a0]),
(788460484493607433936345697,[4366002349,8645174717,17209671050,12904688043,60153904536,55856836246,47287100356,42989900740,8653225338,8645240749,4365936317,17209802346],[0xecd2743b69a518000d0605,0x9d8cab54237061e00c0606,0x9d8cab45326170e00c0609,0xd651c3b2489a70e00c1205,0x1c3d652b84a907e00c120a,0x6d5c1348b29a70e00c2405,0xc136d5842ba907e00c240a,0xcab9d854231607e00c3006,0xcab9d845320716e00c3009,0x274ecdb3965a81000d300a])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b14_32 : OK 14 L15 (d14_32.map (fun x => x.1)) := bat_ok (by decide) d14_32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step14 : OK 14 L15 L14 := by
  have e : L14 = d14_0.map (fun x => x.1) ++ (d14_1.map (fun x => x.1) ++ (d14_2.map (fun x => x.1) ++ (d14_3.map (fun x => x.1) ++ (d14_4.map (fun x => x.1) ++ (d14_5.map (fun x => x.1) ++ (d14_6.map (fun x => x.1) ++ (d14_7.map (fun x => x.1) ++ (d14_8.map (fun x => x.1) ++ (d14_9.map (fun x => x.1) ++ (d14_10.map (fun x => x.1) ++ (d14_11.map (fun x => x.1) ++ (d14_12.map (fun x => x.1) ++ (d14_13.map (fun x => x.1) ++ (d14_14.map (fun x => x.1) ++ (d14_15.map (fun x => x.1) ++ (d14_16.map (fun x => x.1) ++ (d14_17.map (fun x => x.1) ++ (d14_18.map (fun x => x.1) ++ (d14_19.map (fun x => x.1) ++ (d14_20.map (fun x => x.1) ++ (d14_21.map (fun x => x.1) ++ (d14_22.map (fun x => x.1) ++ (d14_23.map (fun x => x.1) ++ (d14_24.map (fun x => x.1) ++ (d14_25.map (fun x => x.1) ++ (d14_26.map (fun x => x.1) ++ (d14_27.map (fun x => x.1) ++ (d14_28.map (fun x => x.1) ++ (d14_29.map (fun x => x.1) ++ (d14_30.map (fun x => x.1) ++ (d14_31.map (fun x => x.1) ++ (d14_32.map (fun x => x.1))))))))))))))))))))))))))))))))) := by decide +kernel
  rw [e]
  exact (ok_append b14_0 (ok_append b14_1 (ok_append b14_2 (ok_append b14_3 (ok_append b14_4 (ok_append b14_5 (ok_append b14_6 (ok_append b14_7 (ok_append b14_8 (ok_append b14_9 (ok_append b14_10 (ok_append b14_11 (ok_append b14_12 (ok_append b14_13 (ok_append b14_14 (ok_append b14_15 (ok_append b14_16 (ok_append b14_17 (ok_append b14_18 (ok_append b14_19 (ok_append b14_20 (ok_append b14_21 (ok_append b14_22 (ok_append b14_23 (ok_append b14_24 (ok_append b14_25 (ok_append b14_26 (ok_append b14_27 (ok_append b14_28 (ok_append b14_29 (ok_append b14_30 (ok_append b14_31 b14_32))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_0 : List (ℕ × List ℕ × List ℕ) := [
(32801388647063840140834238893248,[36270494281,36287271232,36302873641,38837541992,8865963848,21590421321,47459708713,60270661027,12967831589,38836889288,55981977249,13192460411,8874839491,8874346315],[]),
(156923424819006255590195724288,[8956130890,4342396490,4343440967,13196650077,4342398538,4343442759,4342408778,4332941013,4333993542,4334009670,4335291059],[]),
(25472012820726681742730926957970,[4336643580,8734886902,4423207925,13048010484,55861568069,4521190133,4495408852,8706907299,4395097252,12961054138,4364883451,4470927956,38720492678,60154891703],[0xd6c3f04b1ae958720000c0c,0xf2c6d34b1ae958700005900]),
(127741074720517078080344039680,[4337214421,4336096470,4337228375,4336114024,4339325017,4338210666,21586718401,64485646025,12989884204],[]),
(11647174745922540340034413535448,[4340579049,4340313977,4336119659,4339461241,4340311801,4343856299,4340313337,4339650534,4332125307],[]),
(22825265533682913299192903574928,[21608324762,17267029961,8769824465,21583559897,21605576177,36191793321,8760954566,21599289049,17275809681,25831209260,4537889364],[0xc5a98126be4d73f00025250]),
(21006817449705882314037494228368,[4372954823,8615361722,4373410647,4364953587,61258963904,4561680322,4365022699,4334613482,30160313081,4561459892,4373085020,8725904883],[0x48cfa96e27db31500010245,0xbef6489d5732c0a10014888]),
(5418676475019762206489277834640,[8781033965,8699240138,4334746570,21501377662,17342915971,8769363192,4532794683,21583494874,8702393997,4494522162,17206312165,8785089528,8730696650,17206312117,8761298305],[0x2d69be83a7c5f1400001015]),
(32964080289163370389288135107984,[4372954823,12990413036,4365018427,38712704696,4373410647,8650854086,25813052557,4333562427,8650853318,4373085020,13085282888,8772831441,21607078473],[0x18cfa924ed76b5300001888]),
(30461695586525115385120756727808,[4333993542,4334009670,12960785001,4334007879,4336247914,4343440967,12964975209,4340438122,4342396490],[]),
(22025817149971444139736899002840,[12990608109,8991566515,4341346153,13082308081,8919239542,12993031213,12915765883,21553082252,8970631795,65342135332,53211164453,8988421027,26783903533,26834234413],[0xaf84692d715b0ec30010885,0x48fa962d70b51ec300140a1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_0 : OK 15 L16 (d15_0.map (fun x => x.1)) := bat_ok (by decide) d15_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_1 : List (ℕ × List ℕ × List ℕ) := [
(21788132662428651126956267151832,[13100315364,13200981115,13082308081,38916950821,12915765883,4332190396,4341346153,31678655021,17446783443,4341344249,21553016732,60221346982,51847081833,57174887365],[0x48fa962d70b51ec300140a1,0xced3b86142795fa002480d]),
(12838768177845194821040763774354,[8651209870,64480398998,8615816411,64480526996,8727752187,8828744076,8764838392,4394044746,4373080924,21636838614,8730696698,8725915355],[0xd7afe826cb5941300056282]),
(22026759149421287221342063764882,[8651206540,4372950908,47302635416,55927287703,4336577755,47365811604,4365022699,8654355595,4376099963,64444616116,4381799597,4394044746,8705854778,4415219163,8651336556,4373080924,4467778135],[0xc978d52fbea463100065403]),
(23007318882213822990095275376384,[9008074499,48368836135,60683502517,60441216181,17996896487,8867019596,30220735978,34530412275,8871345128,60683438917,53148291094,64564374977,43075914195,21628712940,34616256209,17999310520,53148227104,38752747190,12966212263,18131048992,9109226677,9007615939,4332253003,13233204200,25943644407,27264808924,38752664823,26029496533,13396790086,53132797841,61014649639,8873293893,30264237381,47560523333],[]),
(12914862823529080564902058008798,[4338481900,4338416766,4340047079,4339530206,4335460040,4335324568,4339531480,4344835241],[]),
(12763806021755864510856548212760,[8870157398,4339453319,4339588039,4335054008,4337153478,4341343879,4334017719,4332029878,4335064459,4334016183],[]),
(21598390815357316747657036546048,[4332968278,4340510106,25957629223,4340770009,4340507802,4332120901,4331988569,4332967514,4335123161,4343578025],[]),
(25452414884717088842896101884126,[4339593165,4336319629,4343844826,4336320141,4337420794,4343650458,4342673306,4337368698,4337421818,4342675610,4336319625,4337368186,4343651482],[]),
(21787749381587089651604631216320,[52746686485,35281621019,40079445767,52872450085,43187096967,48809180729,55979009018,51672881701,34476251691,17439206289,60287341995,38870050042,35423113259,13143582161,40210065405],[]),
(7290282334374699289637078273822,[4334616205,12958957197,21673420785,22029262792,4343922123,12967411095,12968651367,4345162331,30232235235,4341493642,12961902474,38734898920,38718121192,34455012882],[]),
(671102693957982830579282444288,[22113738813,8939475808,8951944778,56388658665,9081036387,56148469481,51795946373,21846904803,56085557866,8872436969,50190605952,38715622439,47425949175,43116079057,50190147207],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_1 : OK 15 L16 (d15_1.map (fun x => x.1)) := bat_ok (by decide) d15_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_2 : List (ℕ × List ℕ × List ℕ) := [
(2638671994249506387779214508336,[8655403914,8646683320,8772616069,8681289390,8712747950,13020876763,13020880838,13030456286,38736870759,13030520526,8706583429,8682924022,4342523747,8716477947,8790468231,8693867960,8777754472],[]),
(22502657864622718296402747852080,[8621621157,21602886697,8694723979,8778610566,4512250580,4502254548,38736870759,8649109434,4391957069,34420223435,8772612485,26002949267],[]),
(25376591101536299310556231435568,[8652251112,38730649271,21507530407,8649113018,8647471544,8686264822,8651336689,4477798179,34420293066,8682918390,12910251738,8655382705,4540711971],[]),
(20407499783844782887111146800432,[13030849900,17345922923,4475581159,13034504134,4467782631,12934764203,4416402605,12934764209,4395291252,4540711971,4477798179],[]),
(3820401141334732524418960465920,[4332952407,4333996614,4332959383,4334004102,4332959895,4334004614,4332960407,4334005126],[]),
(25395183851738851899780081337474,[8699245787,25896353469,12962889110,4418300749,13057260694,8778808470,38674811717,8647146708,8666309107,25912075259,25912140538,34404027755,25999631495,25998648455],[]),
(2792874614466378559196894545026,[4334091164,8654223720,4394056156,4535614428,4532729805,4343985357,4381802141,4381794036,4392810878,4518638206,13065819893,4461425276,4461425349,30237114006,4489465410,4375033746],[]),
(2639374280835360056312051483778,[4425379323,12977895885,4426365790,13065819893,13097276149,4375033746,8725980877,4525847781,13113853174,4520735326,4496089751,8789263558,4374830517,17237971669],[]),
(30780222418167346288277187675266,[8694332372,4418300749,13065844313,21540559304,4495417031,8725980877,4508476914,12985211076,4448372731],[]),
(26660357967425600733412935812226,[8699241725,4395081428,8699245787,8725980924,8647146708,26032190599,4448372219,8725980877,21533154468,4381272540],[]),
(7290279818865852497645416988888,[13151577265,21607611563,8864923277,4342873734,21714565811,30162943659,4345162339,13135625253,13148545605,4337164234,17409939703,8869438428,21629811428,8909156236,17373058409],[]),
(7131898451669686475463069896478,[64522141222,43164715299,12967411147,30153304508,12964461166,21624465137,12967214251,64648258481,25999985139,43182541091,25964303448],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_2 : OK 15 L16 (d15_2.map (fun x => x.1)) := bat_ok (by decide) d15_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_3 : List (ℕ × List ℕ × List ℕ) := [
(33592799891977654037031811550430,[44074178023,17996180982,27261587211,60318669929,8987926281,18158843878,21590429515,38880234275,30330144803,8987926473,21591476808,30325975076,18012962197,43823503095,47455529005,60354185547,8991201529],[]),
(2573913086002126789827520069632,[22652559385,18091253785,8923759723,64670362757,56030088323,8940532576,38836368968,57990041515,13248923207,22307705447,51786493825,18075363985],[]),
(26145463091871731192126612844766,[43214120257,60344583971,26501807600,12967268313,4341038294,21622931270,8865185451,8870357751,34459064020,12961381589,43213997603,8865177259,8870357629],[]),
(595850725369198578745831686174,[8872392809,8867573733,9024435852,12957769323,30123877482,21589309588,64657377571,8867377093,4337298796,4334345833,30140656490],[]),
(25590852331714374908760174060706,[35013251243,17446965973,4554861461,4375879607,13025344458,4372724725,4372732917,25912074957,17212076757,17404197753,34424159467,17211711387,34424158955,17404256919,4523727863,4476892562,4372733431,26013914939,17212084951,26583690156,17464407954],[]),
(8082901188659677435334063833024,[8984457036,30618739596,9097968771,30469778764,4344506442,47475689831,51786386023,12961130961,8866515587,60437297354,12959539083,38920342115,38918244963,8923903114,47475811205,12964057737],[]),
(1338243596315708715083833297944,[30222775757,25911622572,21712972068,4343856475,30222959098,13083485313,21535270001,25912265722,4344769947,34475867468,38701366622,4344767963,21719819457,21607072554,21717722305,47499546150,55874943291,4336122713,47311103105,26985364396],[]),
(12360861668333802820068991847704,[9092577651,4344625635,25891687930,38903325992,17442464709,30162889889,51723626852,38786944298,51723561077,4344769883,21717775506,17427921829,13085452385,4344507253,13083485313],[]),
(38029764645434941929433325486016,[56388535274,9085842378,9104651208,9041072088,18150965207,8872806627,4344491336,12965756713,12967845415,18116362217,9006469098,40734053955,12967205298,30265273925,4344491592,4342402890,12967845159,30326212707,27128212361,34571644453,30258982469],[]),
(35501891085251088896236732923840,[66119510921,18151366577,9085109482,18116898737,9103983832,12967161777,9103790988,12966244273,56389028579,9084920748,30227525445,27128278137,56388535274,34540433249,12960330425,48122814201,48122949111,12962362039,8873593539,18000325041,18219122217],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_3 : OK 15 L16 (d15_3.map (fun x => x.1)) := bat_ok (by decide) d15_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_4 : List (ℕ × List ℕ × List ℕ) := [
(127691733399762211737396518946,[25940055864,34615258571,34557328702,47380819810,17333874453,38732693117,51597672042,13098218894,4367490023,43066316231,8615552475,4338341604,21585052282,17212894619,13035619050,8779942113,30222173402,4368873938,30237128349,8780874963],[]),
(20876625360677933698211301654528,[22113730616,8938451808,8939069493,21846281032,21784579203,51855619722,21791753320,12968339377],[0xeb62fa40d973185c0082c30]),
(27256093513053423639790881976512,[64978390342,56388464456,56144448243,56715848177,21717862035,9042104022,31573916736,8867673254,8972906232,31573983291,26013869473,30254430357,12965748263,56148337912],[0xc9eb62fa40d3185700854c0]),
(1071243683888226501302382235422,[43209973324,30309175075,26015418181,47411449123,30227506753,4344766140,17991970456,12959808235,34521471813,21685702182],[]),
(16402558032098073614787526499832,[52949399258,13439203563,8909274778,8921857690,8919776923,34525822322,22661625818,52837136506,43150228818,8917807033,51765353304,44135951809,17277091798,8915708809,13439514874,13439572712],[]),
(3820401339203482315049442450936,[13439122586,61539342075,13439130313,13439260875,8924092619,8925010633,34571960178,22663854009,38884622162,22563190713,47472459346,43159797362,8915565002,8913533146,31756055976,17279934073,57020854241,8913541308],[]),
(7131284447175830561465138941150,[21588328266,18124688886,43142211266,34483719497,60262795811,60262861523,60435397501,47428234789,47505829413,60388625187,8873572827,21588393865,8987992237,30297761857],[]),
(32333461138410768444261309985536,[39208805805,9107120201,9020728293,56340227913,57146810497,8957580963,9035964525,39093398381,8956495523,27122151361,17999277953,18219109927],[0xafdec316485b29700093303]),
(1784189740116612475203204025374,[38805494498,55934273571,34516491426,4338480621,60262828326,30163445798,4337823575,56091560227,47344461377,56140101817,4342742683,47510136385,30305299617,60262828070,30305003814,55934339251,56140298587,4337294201,21673223745],[]),
(7130596407865519088910191824094,[34543331109,21591028907,4343856555,43257489337,21591484491,56001383971,34622219105,34618821411,38787667106,21586568380,4339526027],[]),
(6180004709085728509473896923934,[26030982435,12967541403,43167074259,12968455275,4343725467,4344638827,4343854717,60435331005,17994010522,8872392318,21589241640,4335187961,30229515816,4338410935,12961901452,21599104161],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_4 : OK 15 L16 (d15_4.map (fun x => x.1)) := bat_ok (by decide) d15_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_5 : List (ℕ × List ℕ × List ℕ) := [
(6477306293971126567568888569336,[13686126560,27179732395,13439070092,13439073931,38883782533,13668304880,8918662795,8919707532,30213857082,43177700997,13439061643,8988612836,8923315320],[]),
(8083146557896396441605482749432,[38834401128,8923418103,30213848122,13423410893,8873282807,47425291863,8916102600],[]),
(155999490198372632879199125504,[13438927979,22656684840,8919500379,8913579189,36403738206,22649409848,36390171758,43147673570,22650454071,36394360941,56085690762],[]),
(7130874497988673750652213280984,[26034144036,56142063610,21697772259,8973188259,21623338158,9073583738,21623339950,4342411130,12999927025,17329616533,13072463222,38834506965,47304726103,48334473526,8976059754,8990738138,8991789162],[]),
(27256093529619518270533612346816,[17311068971,56096883766,30329177141,17446366517,56096884534,4332976877,17446364981,4332977383,30329179445,4336122573],[0x502186ec9a37fdb40075448]),
(248868494057730113313725492736,[8919020864,4344573333,21729750568,21539958054,45102848963,56357988677,39182331212,8918454389],[]),
(20348041472177793634682956490016,[17671822087,48099284504,8779850566,56173771250,64551049667,60175977302,56295133940,40074993692,35419249328,21553398423,34626850154,17671682962,56110586868,17416174738,35279403563,30231610586,35279534768,4378563287,47294022870,25939931013,65344616984,40009785722,39055588698,47563269174],[]),
(20942252691034776166633999246752,[48099328214,56173459895,8839009972,17416174738,64480508065,60333398660,40009785722,55875704852,56232180035,26036716469,30557205312,64480193398,8823280564,30556876947,64566315994,31573714113,26020987573,25914761980,13148194774,13138757590,56144212115,65255692139,38732819804,30557246452],[0x698cde34a7250fb10044035,0xb96fc50184d7ae230024431]),
(20987474486753292797578391826432,[8928993512,13490299112,8953693748,17960117552,64534031313,61514932544,38861753779,61498176070,18134084769,8913266664,9007288227,34572421107,13222914024,8952760035,34622678993,13396792650,18079558113,9101899082],[]),
(12053844984575543351844350862752,[56173434800,35280043522,47807591478,38823755477,30400486901,31305260481,8855778996,64614713569,56146033460,21736736481,43109898211,64628358788,64520054598,17313156389,43107208677,8929407191,38823910515,30411715221],[]),
(22878390308014200546312225695136,[17577662722,13622149334,17672155792,64566249178,13557821549,60342700374,17672286322,56110543689,13557094139,56146230260,60327089028,60309211491,9083270387,56373278791,30321269442,56105613811,30231610842,21553400727,26711080690,17577447637,21722606486],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_5 : OK 15 L16 (d15_5.map (fun x => x.1)) := bat_ok (by decide) d15_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_6 : List (ℕ × List ℕ × List ℕ) := [
(33592763765880797610573193946528,[56294917010,8929540016,48274375138,60273907403,38736877515,9092430596,8929407191,60273906635,17577451477,17458126715,21642247873,43200645475,21642235585,64628229494,21642235505,30400486901,17491681147,38894164683,13557821654,17309490194,34474998834,9092509811,17581339285],[0xa9defc71632058b40044035,0x267cd0ab84e5f93100b4215,0xa7fed29036c1b8540044245]),
(560886464418550271591575594400,[56563434304,17671846777,39987563477,56107398009,21608679105,47294138081,60390290883,17672172187,8782237313,13035627226,4560565651,4376229163,21734530753,12934960865,21687297270,17209750105,21608679057,56152602515,21608699585,8648056449,17306862293,34480774306,8710620374],[]),
(31770881088241881749270938661086,[38920267137,47510013731,43503770747,51656099621,38920304002,4342594729,38918104385,8869305467,25985295841,12961832699,21741488519,21741422919,21725923011,30249106962,38884550721,8869632374],[]),
(26067345723402084841715232277248,[26323772325,8953722723,26323708485,64561052997,9031840743,64735115845,56099383220,4344622708,64561171315,25974163875,21599169505,12962619180,12963346530,38861860278,51766344265,64738260133,8874446451,21599168737,8975016005],[]),
(23213879580800509476761908560088,[60360764305,21647392151,4339527629,17386936056,60354050600,4342409210,8865971564,13016311025,4345093747,4336320202,38805495365,21703160714,47382453829,40147144890,34517871179],[]),
(25749180781256968279755314970840,[40147144890,4342408954,4339527629,47472567288,13142965540,13016311025,34521607132,4342409210,34517806412,17286282296,25832991601],[0x341789fd265baec00045211]),
(21601154397791382565859069486112,[4333106155,4376229305,4376362619,8803091958,64544164278,4350274853,30229069140,8840659784,8653210086,21504365543,17279655623,55892687009,4365596642,4390664562],[]),
(7130664265580266390391722738624,[12958408488,8871208519,12964393640,26081052659,12961890954,4344507469,12960838394,4344505933,26081484615,12960834297,8865140435],[0x927a5b8f64d31ec000340ac]),
(25452264973182169915785193049094,[13047888109,56101120145,12975587204,21730895985,4342869243,4334091450,34521741005,13014333765,8939826267,12979141511,30210127557,17393133537],[0xb95efa206784d31c0035414]),
(1377539692413956528497304487168,[4561035897,8803120488,4561492825,4489278077,43031816083,8668693814,25907879147,8837854085,4529578873,4545762137,8806302966,30147988123,8653156712,4517502647,4534279461,4376212883],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_6 : OK 15 L16 (d15_6.map (fun x => x.1)) := bat_ok (by decide) d15_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_7 : List (ℕ × List ℕ × List ℕ) := [
(12776491573563442289959490503968,[8616064499,4338897908,13030063070,21636838606,30094458297,8853243192,25817312440,4518636409,34476379626,4529036263,4545813797,4338285406,4552037351,30092950421,21683827354,8794862776,25814688899,13110075786,4534227801],[]),
(32326067276672421197399833824262,[17380240419,30127988472,12968099510,17397021478,13085543750,4340447964,17446304547,47510029347,30274921721,17446370387,4334087418,34568842233,34423307643,34423307627,17443309394],[]),
(6102058073169565808006707384094,[21637943911,8867147164,12968455387,8864201885,12964068062,30289403717,12967541355,21625513697,21708781863,43164715299],[]),
(22193228083864234406622787407040,[61011733345,8866352808,38837250085,51793841539,18014331637,48369169900,27124427252,56001661543,60484201289,4341337671,17997102700,60232543049,18001284715,8990731337,38836473447,17997554166,30213272236,47308993644,8871430531,21590818212,12966804518,8873290825],[]),
(26067465630188071558670609435672,[12980596209,30618808220,51785407367,34476834003,4336712677,47307656998,34476383930,21695560339,34555231940,21736051498,21734499537,30381047013,13074966257,4344757331,25914172636,60440426947,38779277802,13084533889,4343436727,30221131306],[]),
(7706418757053911572152524686370,[8641703419,21601836794,4378455122,4537514949,12929306358,21505414391,13025336314,4378324114,34423369579,4540136309,8642099429,12929399765,8654355333,12929306326,43180790663,38778753482,17203119545],[]),
(21947540733158375632745603140638,[21740602003,47343412801,12965314027,9009077959,8868658055,34530127260,21733290452,4341694107,30204635857],[]),
(21789065065316733123491787050014,[21738237249,47451295267,34525531946,17991855546,47492310593,12965314027,34404429692,8868331096,12968581813,38702480501,38794296365,8867276188],[]),
(21898541246754818073718893415616,[12964686373,47477796713,12959924966,8871213133,52425992033,56098908453,43503573065,21588344397,18077576359,38841941677,8869466067,9038975049,12967062632],[0xb75ad9f4602ec318003221c]),
(11389804960667800444452579843576,[30208512804,13439383546,13423410331,30208584757],[0x897653420fdbeca100c19c0]),
(15229256622592241117287590682624,[13423114326,13423115350,13423189127,22766215600,4335064215,22698324400],[0xca70e8915246fdb3007002f])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_7 : OK 15 L16 (d15_7.map (fun x => x.1)) := bat_ok (by decide) d15_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_8 : List (ℕ × List ℕ × List ℕ) := [
(1908962476868310350711352995264,[53031399501,48182194838,48216793718,31055032209,21698103034,21698115272,21698115240,48057720562,48059809762,31054819734,30879920049,39467757233],[0xca3547091e826fdb0077030]),
(9508985109858103510028155823506,[4528076690,4512409970,13085629060,21674379158,30251210841,8739552710,8739081722,17278041783,12999376634,17277501177,4543804818,4551729781,25833303994,25832898536,21554642919,4535939732,4538036820,34405277642,30093397973,34405076950,13112177826,13110080642,42995011288,38683332311,42995011286,38683332309,21686380145,21681137297,30259599444,30251210900,17546342558],[]),
(27256093513090208619129419802002,[17615412848,35280056363,17546477168,30499986516,34405285037,26758790784,21875707792,21875445577,30162943051,34405547069,34405284925,17546338553,38928706940,30500241621,17545887383,21823483792,21876043972,17615544533],[]),
(26067306921895300997761761240480,[26623921568,4559369269,64502280581,34422062765,17366358263,26624053448,17380530552,34405134294,13431075178,17366382709,21603542268,17404244601,17672213239,17709953749,4525823031,26018561161,30413287581,55908151689],[]),
(25591976934667397544205321629912,[13118838820,13102294929,64564212298,17380530072,4337622771,25957361546,4337368787,38752747067,4339590140,38716963965,4335395804,13100328337,55976374854],[]),
(25522651385773051537633737532848,[39056366676,4521719588,64564643505,26373447368,38752747035,17380530072,8656707201,25815478234,25951469195,21637096700,25951468683,4525824055],[]),
(1069816020379963108413627940608,[64664315841,64647473089,34913734291,51722843245,53535760573,21701732321,4343788637,4342805598,34913706901,9008570437,8914527389],[]),
(10894108172148740970013144891136,[34913623877,9006474389,12968406193,60363490599,43160689478,8996386126,8867106195,34598941995,12967856426,34913706901,8874355016,9005431118,9006871390],[]),
(3820981491350180449584170164728,[13423331995,13423270268,13423270523,40634675624,13423467691,8924879228,8922777979,13423532924,13423467643,13423574470,47459685156,8913606332,25897920824,8913540811,8913340795,40387080872,34626492788,34610764404,4335054231,22563190972,8923822458,51769524050,47475605074],[0xca59701e6483fdb200703a8]),
(4755179310451836122402855838200,[4343463356,25980735031,25973159986,4335074796,4340309993,4342398201,25980735287,55963856729,4340309225,47392796249,22559579275],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_8 : OK 15 L16 (d15_8.map (fun x => x.1)) := bat_ok (by decide) d15_8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_9 : List (ℕ × List ℕ × List ℕ) := [
(17765658221773866541398167093248,[13423205996,17270154025,27116826531,8918451803,8920553052,13423603142,47460072066,38838692997,8913276523,17270242874,13423570373,8917009627,22657540601,8916354651,17538657849,17270652834],[]),
(25590738654839086327094640338208,[13568683782,17208570488,17339373563,38787996763,43066252347,21823135495,17380530072,25958393832,34531890939,4550988677,25945696476,30222836956,21896427460],[]),
(6814004033423135847924791083038,[64539937059,21591341092,27262564129,64539011905,27245787188,64730032493,8868621797,8874485865],[]),
(25709629562086057082879939824646,[47511087399,30241386428,25947265275,8868200013,17444316785,34533009101,43081727158,4338351835,30241189835,43099872379,4338351323,17232938741,17441171297,25832191113,51604989063,12960758214,17390839633],[]),
(27256064496735183267046875161904,[31305355355,48541792407,43870358978,21986341524,40129022913,21949772439,26758798464,8856491649,43901808098,8854394977,60173211841,8840764033,4512364914,17443443064,22715416176,13537226696,13537693600,21786587004,34543427131,25953492107,30231616603,4559549554,31399727963,40076606433],[]),
(21241836144099631972805891350750,[8971516560,26324101050,9020304248,8873691018,8873691064,52886568621,8967941018,8873486232,9021810806,8873494440,38970844856,39208871608,8971549335,8972134842,26088040890,26323970490,53693043172,26323970970,56913807352,60668034217,60667906984,43159711570,60667906712,8940603304,8868379367,8940799882,56647529977,45336568001,13110326649,40507745713,13144208854,17409492824,30882526358,34571873618],[]),
(26030503857842656812488928224560,[26623016064,43901808098,13569028001,13598387440,21986296464,43537452790,13537693601,21949739664,26758646994,43602136965,35348573906,43802619788,43537330060,26622799096,51813454823,36033130658,43537329400,39734209969,21949309074,13596413680,47318563288,43633602405,57507557272,21985530564,44568861947,47318562264,43870358978,36018320803,43761467085,39735909979,21948830439,26796160936,47478974824,35386225830,39998253948,13672492104],[]),
(26066112163396495907506688845088,[21823135495,17441083995,13054705090,17277909912,17441716433,34531890171,25947793628,51562865977,30093470969,30093737188,25958394344,43011994349,34580229107,43066252347,43548867816,17279977906,38852224118,17277948599,25946151995],[]),
(31730988047057440958311316442118,[8954438876,4341038297,34422123770,47478876801,30327359923,8862957212,13095134458,4345024148,25903217225,17343915761,13057228486,56025015850,8958304412],[]),
(30661652656382009533382458041648,[39003218167,51562865975,47386579526,39003353317,8737106934,25945694940,65171337637,13059551196,4561539780,34548348066,4506116855,43066310344,21544155128],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_9 : OK 15 L16 (d15_9.map (fun x => x.1)) := bat_ok (by decide) d15_9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_10 : List (ℕ × List ℕ × List ℕ) := [
(30899534824343758912776795730142,[47478557219,47510013475,12961840843,38844926708,21685049060,12962037180,12960783595,4336316365,21685861958,8973369527,8865185196,25796735676,43142011176],[]),
(958189469028961111625265867776,[13203102132,8917113748,8934947971,13139138228,34571365089,13439032212,48167580054,17733764472,34570626349,26035610554,47411618173,51689873757,26031782627,48182194838,38847768365,8937371843,8921766324],[]),
(12519426719603899020047885533214,[17999630231,27128507873,52664065897,47798876078,12966006631,8870856103,27378205123,17999241160,8954742519,47798811278,60683566954,8991209653,18219384937,8991172789,21591485506,30210110674,22388268836,9042618341,17998411734,30210073809,64788514531],[]),
(21670198589736847337093125779678,[8865181100,64621848641,30619262826,47495334435,43488042619,12964199661,12962491845,12961840843,21686011875,34583326535,55971673255,12962221541,34583325511,21719567043],[]),
(23532215151326968818275375788254,[47477508643,47477631041,47493236259,12958297545,8974814119,21685049076,26323971243,4336705274,12968124104,4336320205,21685858118,12961053885,30327036968,42992129787,8869305467],[]),
(11886084936467234225385900486878,[64621747748,47478557219,8869375195,21633746150,64640853137,38751106692,30179894546,38736886923,4339458027,4343725419,47478679617,4339462011,39542193291,12962221557,21686011891,42992133851],[]),
(11133607177099286827698118847494,[8862957006,17430575395,25963257769,13008168644,4345023972,25958088062,64640723569,4338278379,25958087038,4342020948,30325060806,8863932316,13093873144,25919323571,38892426772],[]),
(34543501681967590229142801638816,[30594613840,22679764880,64773105040,22577405848,22701136880,26784870370,64773109138,30413497840,40025517949,64984499255,22679764888,43901808098,22707027440,64846349683,22577405840,52134550256,26490403012,65082016865,43992010118,43901840678,21557272504,30486611450,26310649848,17458254581,47488281046,39859634000,26785542370,65063319748],[0xb8031e96fc57a2d40101e02]),
(30780482212262047744579705390512,[43602120640,4450022636,4427259845,13537226696,4427465874,26030095524,4449953789,64447854962,8648063169,56081552293,12932198376,25815395576,17365980921,17366505109,51793471798,25815479207,17365858519,65019497025,4537568658,60154895413,17370175128,55970163539],[]),
(27919387586515016289090533428992,[43652337488,9024425891,35978562035,60683430981,17997660534,8955490211,8869704597,65776527313,18134187047,12965127857,51850227273,18000324273,18100988081,38920356518,18115313192,12967200946,21736368082,25901462709,4341780451,8869704681,8869704677,8869835609,4341714851,60439112773,17997525382,8873396643,48321980540,9075666505,12965324513],[0x9d4f7685b231eca0033e00])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_10 : OK 15 L16 (d15_10.map (fun x => x.1)) := bat_ok (by decide) d15_10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_11 : List (ℕ × List ℕ × List ℕ) := [
(20625860751690129360433004570016,[21826625033,21874384628,13667959136,4375309682,17306085810,26784870370,25945110731,13053917389,38683540557,30577848924,30413066469,4425184489,4556903285,13053916877,8979539116,17205221349],[]),
(10170528589190191225199726388640,[26721955570,21558246889,26017741810,8645043921,25832256234,43096923122,21826674151,4375172498,13647012264,13101038886,25952451723,30230576219,30230576203,30097655017,17420104312,21558238647,26032719747,43097512754,21634544091,38751689713,34533997883,4528027986,4500657111],[0x51423feda9c8b76000d6094]),
(10484965359168677815024103941536,[31490433051,4542624823,64535315383,13536644618,21908979188,47394956518,4374830807,12934295014,25952451723,12934899905,30093737038,17420104312,4529177747,4501004178,4528027986,13536177864,21826674151,64919233429],[0x6b9e8c751adf20430056015,0x781edc9b02f56a340026045]),
(10489917119325387412977322422302,[43503771532,21707827521,64535315127,26020526119,4341497558,8871345882,26079852750,31572884544,4344965317,30160845902,60221902627,21606518723,31572687939,21707705379,12967067000,8953192188,8970108428],[0x5438ba76921fdec000a6013]),
(11747664199239765695076814155992,[13133504292,13101378033,4343434486,8871194326,13117958481,25815612558,8872242888,30127291470,25798701742,13135848561,38734912314,12981884153,17274886072,43064544018],[0x6ed81fb9a3c420750026015,0x79cafe62d3b4185000b6045]),
(25403857091959474341242693501144,[30789463904,34530388476,13092791761,8870425576,38853572854,17407002362,26024729380,44502650580,13092642340,4340645094,8974221112,55894637654,55989008982],[]),
(5789887373251749767435799192992,[4543858675,4375172498,22004690288,22564821432,43011996814,21738352007,13646987680,43979960108,13053916894,25967630567,13053917390,21825715568],[0x7d6b9c5ef4032a810026015,0xd7b69c340ef52a810026045]),
(6577371376279252482749511102680,[13135849361,13151577233,4344833747,8871194326,8872242888,4343658691,25952368679,34543351332,13118823460,13101014311,17274755512,43064544018],[0x642983daf10b7ce50046015,0x46928301badf7ce50046105]),
(6536330532297803643853135262208,[8917964016,34474753070,12957723537,17245794937,17245778679,17245795001,25913848526,43091616461,34676864429,27121166753,30312028820,4344699524,12957359399],[]),
(1705270980223684380611200823518,[60581656185,39610279387,34517411034,64621727267,43062404577,30449785580,25896342245,21622049491,30618876622,64621848897,38804973019,30619137772,8866691948,38805428964,8873573547,12966230876,34455832211,25950496881],[0x6ab43807259fdec100a7140])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_11 : OK 15 L16 (d15_11.map (fun x => x.1)) := bat_ok (by decide) d15_11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_12 : List (ℕ × List ℕ × List ℕ) := [
(32325162842533025160051713749760,[64734186339,8874445411,64978568627,17998709399,64498379905,9053794144,8870847653,27307138848,38877956807,9048403702,47798740474,8921216165,8869244779,30214940997,21591329319,38898846403,52417367799,8874323525],[0xad9527f31ec8b6040034c05,0xa9d527f8b6031ec40034c50]),
(10307429950990390423562733372848,[13568617958,21557189617,60717584808,12934753766,38751305339,12935029096,25981810491,21635000317,17324300021,4528092306,8655525537,25957027751,25917387939,12935029160,17270570424,17270567352,4526126226,8648054977,17306071510],[]),
(21314236298086150041919146790686,[12966230683,12963085671,12962954108,12960848796,35233842906,35233651116,12968450171,17995061899,12962953340,12960848540,12968254380,12966231195,12968253884,12961111913,12960843674],[]),
(10189516159887274710943769249072,[26034545843,12934638988,12935029096,34405199334,25980282866,12935012838,38787218876,17306089910,25917367538,21714023064,8828069320,4501705703,17306087862,12934622664,4526126226,17286291384],[]),
(10783727378744257242894812005808,[51726706601,13432712588,25917367538,12935029096,12934638986,21557190577,17270823416,17270569400,8828070344,30144896945,38683861621,25917387939,17270567352,12934622664,17270567384,51585327590,34475261242,25916783930],[]),
(20330718543861470693659045487920,[34546754790,4543650868,17280065209,30222841293,25958348712,30271051505,4525823287,60154862644,12934762198,17340162555,17280048823,25980282866,17339642347,13094810090,13096907238,13094810086,25914703163,12935078248,17279996312,4501705703],[]),
(21670817462604269160274860281054,[30210772810,43179779713,12959807883,21583157642,30213012076,44964366043,30950160011,12959809163,30214970188,21583158922],[]),
(10251421322108032605038540767448,[34560125993,21558259100,38733786600,30181352377,4340564984,34573264113,21558518665,30181354937,34571264756,17420232393,13092791777,34523643227],[]),
(21581743737886528336948284633856,[8866666036,12960197266,43182701638,8982361317,64534730024,8982750197,60173805381,56012326595,43198596531,8989703753,8873273157,21725870770,8868068935,30603017877,34622695893,12965109402],[]),
(35969818862175373023460269866944,[9047177683,47798549833,12965744423,30214015587,31556258499,17999564775,18219935665,18115012833,18115066081,47798612953,30214118084,9053666633,9053664473,9123901513,8870550260,27120036236,30214052964,12966149762,64752886965,17997625314,21586508937,8870513395,18219109159,61064112341,12966112897],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_12 : OK 15 L16 (d15_12.map (fun x => x.1)) := bat_ok (by decide) d15_12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_13 : List (ℕ × List ℕ × List ℕ) := [
(21471303569090815572113453220344,[25902462354,13439264509,17275877274,51763543707,8923414486,34523637597,25897885236,47506053724,8919219702,8869084662,17273637499],[]),
(3013467956101846306720662503712,[8654352782,13101431178,8824088154,13101495929,8812164486,8824219717,8706192515,8856642771,8654332408,8654348682,4403212932],[]),
(3337845398582821196763335507992,[21690953513,17347504005,21692001832,55913652088,17329682069,34424010089,38718977400,17277973406,21725555748],[]),
(495497916195387331175456522528,[13095119334,8816747882,8654352814,8654352782,13128673730,8699236772],[]),
(20777905101995418525864358404384,[13101543288,8823091016,25816199565,8812164518,8816731622,13095119334,38788120261,21557853913,8811771110,4350711543,8856523173,8812164486,8840914131,8848004410,34406786147,8833508819,25816191370],[]),
(23145179819510193898708495768768,[64650069030,8924470855,8873301835,39592142257,43029954141,17413811750,39208870907,8937533245,4343513049,4344553175,13439069076,30231612197,17414105249,25868171140,21739508903,60171737419,13439068596,8924946580],[]),
(970576446852812067943177340192,[4382653410,4382518258],[]),
(21272793091133048576288797836576,[26527966456,35117901286,13095069609,8814634488,8840664378,8856392762,35118310816,26528511136,13093022200,17311332790,4365391351,21639784376,8816796902,4382168295,25816835203],[]),
(2855030671654976561943209395488,[34406130029,8706192547,8833324346,25816835203],[]),
(3525994172947652670904143529248,[13093022200,8814634488,8848134564,8833454501,8654877062,8706192515,4350713831,4349665015,8706578596,13095069609,8816796902,8739083941],[]),
(21393925040929348188655698067392,[8992503860,17916067632,8870166093,38902515811,51800927045,34608589153,17850023472,56094714661,8912957367,12959477545,8865967944,8913876347,13223523707,27123048092,8990509955,18117307281,30091240008],[]),
(20779761709822891692619413415200,[13101543288,8823091016,22550408569,8856491681,13101471399,25974143875,8823264932,8840763553,38684587323,21505571115,21896689643,21826758578,4382653410,4448386019,4382522338,13135681697,47341630621,25974143907,38684587067,21505570603,4382168311,17532709298,8838992804],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_13 : OK 15 L16 (d15_13.map (fun x => x.1)) := bat_ok (by decide) d15_13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_14 : List (ℕ × List ℕ × List ℕ) := [
(22502964603441762863795633626616,[13439196844,25899367004,17275877757,22560571005,38887576356,43165774630,22557421433,47324788093,17272782311,25896336613,34437784953,22564755579,8913550046,8915712462],[]),
(843155799979087938419196781602,[43741408646,39953914033,17544606352,17635342717,25836709762,8838837018,8850285014,47274521758,17548433842,21494928615,34912785316,47274655102,4376935927,64986996388,8656954728,4376919541,25974208424,13126256039,17205688274,21494930919,21825575346],[]),
(15230223822838687730932855570432,[13423201643,13423130202,43147345810,8919500379,27179348446,13423533238,8913272170,8924739162,8916939978,43147278722,13423138396,8916350554,36249915131,51989613367,36400320251,4332350645],[]),
(12053948047827271118610879496664,[21681338280,47324921262,55893729865,13117793828,13439003095,8921798377,38885500456,26323964921,38885499688,13439063785,4336516558,47394258268,4336123372,47325052254,4336315900,47324921182,26003735332,21692476087,4336123548,21681321978,4336316316,21681338296,4336123500,26003736868,8973973975,13117794596,8924883415],[]),
(13153219455766178178498870791448,[60185389297,17385321862,55892650625,4344487397,43013045646,13119137953,17397377189,4343593395,21521496990,38787992358,13151512225,4344637331,38788058454,4338873205,47376944472,4340966261,4336759701,8956403867],[]),
(28523534993909183185295648374720,[17917139248,8872261959,18179280160,9052613952,8912945113,8868064587,36054757292,8870162249,30331211046,43214325635,17944395568,30297893473,43180705635],[]),
(22342699944975089773212949290488,[51790494290,13439073933,13439069580,51790304036,17273647037,64538066264,60311247959,22558470061,56085337908,47337372076,47320593836,38746385325,38729606573],[]),
(22263173079783189370683772912088,[17403798522,17403934440,13118834212,21685058042,13110879473,13001480564,30127879832,25998009569,25835001748,38768141178,8923836573],[]),
(376426109850754875154773385378,[4556501719,34475333066,34475922850,34475333058,17211839922,21583075521],[]),
(6179889014020617603847424123042,[56101090980,8812164230,65182753898,56631616618,8812143864,13001094562,17211848114,13001094530,21587882897,8706578593,4368758674,34475923874,17211840946,34475923762,13001094538,56001738772,64522466068,43551094638,8706191747,13128355751,8706302264,4408078997,30309659588,8706171267,4368750482],[]),
(8556733889448543228054249480354,[17546475440,13001094530,34475923762,8823022072,13149827813,8706191747,12996900226,8812143864,17546475442,4368758674,34575397865,17211840946,34475923874,4368751506,25915349298],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_14 : OK 15 L16 (d15_14.map (fun x => x.1)) := bat_ok (by decide) d15_14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_15 : List (ℕ × List ℕ × List ℕ) := [
(11736503489299042080349493775622,[17814360032,60363486246,8955948164,8938126725,25836383124,21735360962,21691443185,43013160313,43081317430,25964510590,60395009350,60394943782,25935196131,25836382868,60206440947,30249105558,26590435252,13068253289,26586242683,12994468260],[]),
(11095129637771765081677235299490,[43602473171,35117916522,38928218293,48319950749,43602137336,26778596746,8833458081,13101409784,17212762994,47580702109,17580025266,51694111606,13101495975,8832021635,4376356274,17212762482,21641871798,55987768134,48351273085],[]),
(6180507682103809391014370741528,[43836174478,60187316004,47798805917,47798679934,47798679453,55894445862,55894445606,31419278481,13119187106,8920625021,13108159224,8920625053,8920759965],[0x1230fe9a7856cdb400e7a00]),
(32967175164223005859017936210974,[47964084112,9041467317,26894268652,35484202716,9023711152,18082094840,18082229750,22599364493,9023711157,30229066422,51800132003,30242777329,17990872205,18101948041,27261087553,22429359969,18135502186,8991107765,8990132661,17993957084,8870798823,21707827265,51798035091,26034345351,30227048177,30245778104,9017147130,9034055161,47946262432],[]),
(6062589057658597335413724171544,[38848025286,8866495838,13145858660,13133948065,47411789010,13147955812,4343430645,17397425638,21640628008,25985332393,55894747777,8920628893,4343593843,17421628867,13135784097,21640629032,21719688385,4338840501,8990093502],[]),
(4755662800454197066870607289848,[17270701438,17272659610,25896013723,13423541692,64640611110,25896996443,17270700670,60313129764,51737891624,17272659866,56015033128,43147957032,25896013467,47425098536,34455780774,34488278196],[]),
(14182931571265002512812098166264,[13655730880,22557424505,43146960180,13637909200,13423537341,8917810366,8871198458,17271668634,43146892068,25893060250,43147948838,25898047835],[]),
(8953527126171880076461641818616,[56085271332,13423541965,13423672686,13423541869,13423472493,25933038200,13423472589,13423472557,38771264055,4338200310,38771264567,4338208246,43065195575,4339256806],[0x1239a75864ecfdb000e002b,0x127c54a89e6fdb300f0b08]),
(3496189299783694143580440988934,[53601367728,54338909104,53534259632,8939499662,54658102995,53485169056,38831119541,13011381428,26588193977,55933729042,54424269782,53618977254,54556403433,54390715350,13074098808,25893141412,13051083464,13011380916],[0x12f75dc49a8be630130641,0x127fdbc94a85e630110825,0x20179f58dbca4e630110905,0x217f95cd48abe630110921,0x320f7b46d98c5ea10120941,0x103bf9da75c64e820120a05,0x13b9fdc74a65e820120c21])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_15 : OK 15 L16 (d15_15.map (fun x => x.1)) := bat_ok (by decide) d15_15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_16 : List (ℕ × List ℕ × List ℕ) := [
(3644756609764290857305981193246,[52093974462,8871933370,30221109798,52093908926,52093778366,52093908910,52093778350,52093778590,55950506292,54424250321,21725653057,21741381185,8871917049,8871912953,38786466502,4339529116,38786532038,4340573596,30221110054],[0x120f759a48ce6db300e0644,0x139fdbc4a6e87520100845,0x231f975846aecdb00110905]),
(8081740525416386016569818890176,[36286226752,18032882048,8940680064,43183852643,4332423540],[0x123a486fdecb97500120055]),
(38029764645437499168545921142558,[47947306368,9006268393,9006867963,9024624123,52664198829,47929484688,9024094168,21624879910,21641669414,25903271077,25903205445,21735287409,25953541189,8868593365,17998211709,21624945558,21624879398,21641735046,25953606773,21641668646,21736335265,8998338297,9015311864],[0xa94f78625b031ecd003400f]),
(25995816053656569703857527567134,[18127384749,31288711584,8871918166,9066953040,52093643625,9105402565,35615144304,52093707705,27125346258,60683562089,18167101824,8871590630,38837625985,18130402704,43921975409,18162855809,18167101835,47478819939,8873421673,60683625929],[]),
(12954767028289477865979955888064,[13490712782,18201312032,13504736192,9074637640,21583415963,13501595312,9121812037,8921595637,34521677182,34521610094,18248486432,9059618100,21589634233],[]),
(8083146482311143546791724326392,[27116829869,13439065739,30214274210,13439137773,60279595817,8918662030,38835357271,8923418103,8870137815,30214306979,9107142580],[]),
(39930998441768403239189845884864,[13438859770,31759854845,38834818771,51772831866,9025317445,53115005049,27329506689,39102633020,8913550240],[]),
(24721047298224472074374419975390,[35112726384,9042839928,8984252394,17991318633,18213747798,22599358971,8866429324,30746472384,8869441481,51805373059,22599352281,9040858263,9003593664,21579300429,12966033772,12958284905,8984260554,22447139681,9109342567,38846483027],[]),
(13152817999751940281811180437440,[13501587184,13438872829,13438877164,38753793674,9106872628,9075414324,21585722506,8912957389,30209207658,8912961244],[]),
(13628133760779876808994895413184,[13499498160,13500542880,13499481840,9104766260,21588598521,8912945130,9041853492],[]),
(39297313713592331808982917184512,[18071089362,18071150637,8922656602,8913811173,43147323789],[])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_16 : OK 15 L16 (d15_16.map (fun x => x.1)) := bat_ok (by decide) d15_16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private def d15_17 : List (ℕ × List ℕ × List ℕ) := [
(38029527378345155795095800249344,[18070958258,8913929819,13494254768,31819103962],[]),
(30424833007354528723877796741120,[18075479840,8913938262,8873275220,36255157690],[]),
(35494816438247803639727160000512,[18075479840,8913938262,13438877285],[]),
(38029808153694441097651841630208,[18075479840,18075483680,8913938262],[]),
(631426507881419660838819594240,[22656680736,8914241910],[0xeca8642fdb97531001400ff])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem b15_17 : OK 15 L16 (d15_17.map (fun x => x.1)) := bat_ok (by decide) d15_17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem step15 : OK 15 L16 L15 := by
  have e : L15 = d15_0.map (fun x => x.1) ++ (d15_1.map (fun x => x.1) ++ (d15_2.map (fun x => x.1) ++ (d15_3.map (fun x => x.1) ++ (d15_4.map (fun x => x.1) ++ (d15_5.map (fun x => x.1) ++ (d15_6.map (fun x => x.1) ++ (d15_7.map (fun x => x.1) ++ (d15_8.map (fun x => x.1) ++ (d15_9.map (fun x => x.1) ++ (d15_10.map (fun x => x.1) ++ (d15_11.map (fun x => x.1) ++ (d15_12.map (fun x => x.1) ++ (d15_13.map (fun x => x.1) ++ (d15_14.map (fun x => x.1) ++ (d15_15.map (fun x => x.1) ++ (d15_16.map (fun x => x.1) ++ (d15_17.map (fun x => x.1)))))))))))))))))) := by decide +kernel
  rw [e]
  exact (ok_append b15_0 (ok_append b15_1 (ok_append b15_2 (ok_append b15_3 (ok_append b15_4 (ok_append b15_5 (ok_append b15_6 (ok_append b15_7 (ok_append b15_8 (ok_append b15_9 (ok_append b15_10 (ok_append b15_11 (ok_append b15_12 (ok_append b15_13 (ok_append b15_14 (ok_append b15_15 (ok_append b15_16 b15_17)))))))))))))))))

private def A (k : ℕ) : List ℕ := [L0,L1,L2,L3,L4,L5,L6,L7,L8,L9,L10,L11,L12,L13,L14,L15,L16].getD k []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem leaf : OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1.S1 := by
  intro H maximal avoid
  have steps : ∀ k < 16, ∀ p ∈ A k, validE 9 2251801971660822 k p (A (k + 1)) := by
    intro k hk
    interval_cases k
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
    · exact step5
    · exact step6
    · exact step7
    · exact step8
    · exact step9
    · exact step10
    · exact step11
    · exact step12
    · exact step13
    · exact step14
    · exact step15
  exact mindeg_classify 9 16 2251801971660822 A (by change 0 ∈ L0; simp [L0]) steps H (by convert maximal) avoid

end Low

namespace Last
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
private theorem leaf : OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1.S2 := by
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

end Last

open SimpleGraph in
private lemma key (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3) :
    ({ Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin 9)) ⊑ Cᶜ := by
  obtain ⟨f, hf⟩ := Last.leaf Low.leaf C ht
  exact ⟨⟨⟨f, fun {i j} hij => ⟨f.injective.ne hij.1, hf i j hij.1 hij.2⟩⟩, f.injective⟩⟩

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1.H1 :=
  ⟨fun C ht _ _ => OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1.key C ht, fun C ht _ => OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H1.key C ht⟩
