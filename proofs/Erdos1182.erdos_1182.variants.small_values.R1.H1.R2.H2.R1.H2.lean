import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1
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

/-! Verified BBH extension from 13 to 15 vertices for T8_0. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H2
open SimpleGraph Finset


private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private def nbrMask (k p u : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc => if edgeBit p u v then acc ||| (1 <<< v) else acc) 0

private def adjsOf (k p : ℕ) : List ℕ :=
  (List.range k).map (nbrMask k p)

private def cnsOf (k : ℕ) (adjs : List ℕ) : List ℕ :=
  (List.range k).map (fun u => (adjs.getD u 0) ||| (1 <<< u))

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, m => popcount i m + (if m.testBit i then 1 else 0)

private def firstClearAux (m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, i => if !m.testBit i then some i else firstClearAux m fuel (i + 1)

private def firstClear (k m : ℕ) : Option ℕ := firstClearAux m k 0

private def buildERows (allK s : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | u, a :: rest =>
      (if s.testBit u then ((a &&& (allK ^^^ s)) <<< 1) ||| 1 else a <<< 1) ::
      buildERows allK s (u + 1) rest

private def buildE (adjs : List ℕ) (allK s : ℕ) : List ℕ :=
  (s <<< 1) :: buildERows allK s 0 adjs

private def allDegGeRows (kp1 r : ℕ) : List ℕ → Bool
  | [] => true
  | row :: rest => decide (r ≤ popcount kp1 row) && allDegGeRows kp1 r rest

private def checkPairs (ei : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, ej :: rest => (ei.testBit j || ((ei &&& ej) != 0)) && checkPairs ei (j + 1) rest

private def isMaximalTFRows : ℕ → List ℕ → Bool
  | _, [] => true
  | i, ei :: rest => checkPairs ei (i + 1) rest && isMaximalTFRows (i + 1) rest

private def degPruneRows (k r allK sIn : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, a :: rest =>
      (!sIn.testBit u || decide (r ≤ popcount k (a &&& (allK ^^^ sIn)) + 1)) &&
      degPruneRows k r allK sIn (u + 1) rest

private def nibble (w i : ℕ) : ℕ := (w >>> (4 * i)) % 16

private def checkWitness (n q k : ℕ) (nextA : List ℕ) (E : List ℕ) (w : ℕ) : Bool :=
  let d := w / 2
  if w % 2 == 0 then
    (List.range n).all (fun i =>
      let fi := nibble d i
      decide (fi < k + 1) &&
      (List.range i).all (fun j =>
        let fj := nibble d j
        fi != fj && (q.testBit (j * n + i) || !(E.getD fi 0).testBit fj)))
  else
    let bIdx := d % 64
    let perm := d / 64
    let b := nextA.getD bIdx 0
    decide (bIdx < nextA.length) &&
    (List.range (k + 1)).all (fun i =>
      let fi := nibble perm i
      decide (fi < k + 1) &&
      (List.range i).all (fun j =>
        let fj := nibble perm j
        fi != fj && ((E.getD i 0).testBit j == edgeBit b fi fj)))

private def checkLeaf (n q k r : ℕ) (adjs : List ℕ) (allK : ℕ) (nextA : List ℕ)
    (s : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  let rows := buildERows allK s 0 adjs
  let E := (s <<< 1) :: rows
  if isMaximalTFRows 0 E && allDegGeRows (k + 1) r rows then
    match ws with
    | [] => none
    | w :: ws' => if checkWitness n q k nextA E w then some ws' else none
  else
    some ws

private def checkLoop (step : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (cns : List ℕ)
    (sIn dom : ℕ) : List ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, ws => some ws
  | u :: us, f, ws =>
      match step (sIn ||| (1 <<< u)) f (dom ||| cns.getD u 0) ws with
      | none => none
      | some ws' => checkLoop step cns sIn dom us (f ||| (1 <<< u)) ws'

private def checkDom (n q k r : ℕ) (adjs cns : List ℕ) (allK : ℕ) (nextA : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, rem, sIn, _, dom, ws =>
      if !degPruneRows k r allK sIn 0 adjs then some ws
      else if rem == 0 && dom == allK then checkLeaf n q k r adjs allK nextA sIn ws else some ws
  | fuel + 1, rem, sIn, forb, dom, ws =>
      if !degPruneRows k r allK sIn 0 adjs then some ws
      else if rem == 0 then
        if dom == allK then checkLeaf n q k r adjs allK nextA sIn ws else some ws
      else
        match firstClear k dom with
        | some v =>
            let cands := (List.range k).filter (fun u => (cns.getD v 0).testBit u && !forb.testBit u)
            checkLoop (checkDom n q k r adjs cns allK nextA fuel (rem - 1)) cns sIn dom cands forb ws
        | none =>
            match firstClear k (sIn ||| forb) with
            | some u =>
                match checkDom n q k r adjs cns allK nextA fuel (rem - 1) (sIn ||| (1 <<< u)) forb allK ws with
                | none => none
                | some ws' => checkDom n q k r adjs cns allK nextA fuel rem sIn (forb ||| (1 <<< u)) allK ws'
            | none => some ws

private def checkSubtree (n q k p r sIn forb : ℕ) (nextA ws : List ℕ) : Bool :=
  let adjs := adjsOf k p
  let cns := cnsOf k adjs
  let allK := (1 <<< k) - 1
  let sc := popcount k sIn
  if sc > r then true
  else
    let dom0 := (List.range k).foldr (fun u acc =>
      if sIn.testBit u then acc ||| cns.getD u 0 else acc) 0
    (checkDom n q k r adjs cns allK nextA k (r - sc) sIn forb dom0 ws).isSome

private def checkAllForRLoop (n q k : ℕ) (adjs cns : List ℕ) (allK : ℕ) (nextA : List ℕ) :
    List ℕ → List ℕ → Option (List ℕ)
  | [], ws => some ws
  | r :: rs, ws =>
      let must := (List.range k).foldr (fun u acc =>
        if popcount k (adjs.getD u 0) < r then acc ||| (1 <<< u) else acc) 0
      let mc := popcount k must
      if mc > r then checkAllForRLoop n q k adjs cns allK nextA rs ws
      else
        let dom0 := (List.range k).foldr (fun u acc =>
          if must.testBit u then acc ||| cns.getD u 0 else acc) 0
        match checkDom n q k r adjs cns allK nextA k (r - mc) must 0 dom0 ws with
        | none => none
        | some ws' => checkAllForRLoop n q k adjs cns allK nextA rs ws'

private def checkAllStream (n q k p : ℕ) (nextA ws : List ℕ) : Bool :=
  let adjs := adjsOf k p
  let cns := cnsOf k adjs
  let allK := (1 <<< k) - 1
  let rMax := min k (min (n - 1) ((k + 1) / 2))
  (checkAllForRLoop n q k adjs cns allK nextA (List.range (rMax + 1)) ws).isSome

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

private lemma getD_cnsOf {k p u : ℕ} (hu : u < k) :
    (cnsOf k (adjsOf k p)).getD u 0 = nbrMask k p u ||| (1 <<< u) := by
  unfold cnsOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
    Option.map_some, Option.getD_some]
  rw [← List.getD_eq_getElem?_getD, getD_adjsOf hu]

private lemma testBit_cnsOf {k p u v : ℕ} (hu : u < k) :
    ((cnsOf k (adjsOf k p)).getD u 0).testBit v = true ↔
      (v < k ∧ edgeBit p u v = true) ∨ u = v := by
  rw [getD_cnsOf hu, Nat.testBit_or, Bool.or_eq_true, testBit_nbrMask, testBit_one_shiftLeft,
    decide_eq_true_eq]

private lemma cnsOf_symm {k p u v : ℕ} (hu : u < k) (hv : v < k) :
    ((cnsOf k (adjsOf k p)).getD u 0).testBit v = ((cnsOf k (adjsOf k p)).getD v 0).testBit u := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_cnsOf hu, testBit_cnsOf hv, edgeBit_symm]
  constructor <;> rintro (⟨_, h⟩ | h)
  · exact Or.inl ⟨hu, h⟩
  · exact Or.inr h.symm
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr h.symm

private lemma testBit_cnsOf_ge {k p u v : ℕ} (hu : u < k) (hv : k ≤ v) :
    ((cnsOf k (adjsOf k p)).getD u 0).testBit v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have := (testBit_cnsOf hu).mp h
  omega

private lemma popcount_eq_card (k m : ℕ) :
    popcount k m = ((Finset.range k).filter (fun i => m.testBit i = true)).card := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
    simp only [popcount, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : m.testBit k = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

private lemma popcount_le (k m : ℕ) : popcount k m ≤ k := by
  rw [popcount_eq_card]
  calc
    ((Finset.range k).filter (fun i => m.testBit i = true)).card ≤ (Finset.range k).card :=
      Finset.card_filter_le _ _
    _ = k := Finset.card_range k

private lemma popcount_or_bit {k m u : ℕ} (hu : u < k) (h0 : m.testBit u = false) :
    popcount k (m ||| (1 <<< u)) = popcount k m + 1 := by
  rw [popcount_eq_card, popcount_eq_card]
  have heq : (Finset.range k).filter (fun i => (m ||| (1 <<< u)).testBit i = true) =
      insert u ((Finset.range k).filter (fun i => m.testBit i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_or, testBit_one_shiftLeft,
      Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro ⟨hi, h | rfl⟩
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hi, h⟩)
      · exact ⟨hu, Or.inr rfl⟩
      · exact ⟨hi, Or.inl h⟩
  rw [heq, Finset.card_insert_of_notMem]
  simp [h0]

private lemma popcount_mono {k a b : ℕ} (h : ∀ i < k, a.testBit i = true → b.testBit i = true) :
    popcount k a ≤ popcount k b := by
  rw [popcount_eq_card, popcount_eq_card]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, h i hi.1 hi.2⟩

private lemma eq_on_range_of_subset_popcount {k a b : ℕ}
    (hsub : ∀ i < k, a.testBit i = true → b.testBit i = true)
    (hcard : popcount k b ≤ popcount k a) :
    ∀ i < k, a.testBit i = b.testBit i := by
  rw [popcount_eq_card, popcount_eq_card] at hcard
  have hS : (Finset.range k).filter (fun i => a.testBit i = true) ⊆
      (Finset.range k).filter (fun i => b.testBit i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, hsub i hi.1 hi.2⟩
  have heq := Finset.eq_of_subset_of_card_le hS hcard
  intro i hi
  have := Finset.ext_iff.mp heq i
  simp only [Finset.mem_filter, Finset.mem_range, hi, true_and] at this
  exact Bool.eq_iff_iff.mpr this

private lemma eq_of_testBit_lt {k a b : ℕ}
    (ha : ∀ i ≥ k, a.testBit i = false) (hb : ∀ i ≥ k, b.testBit i = false)
    (hlt : ∀ i < k, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact hlt i hi
  · rw [ha i (by omega), hb i (by omega)]

private lemma firstClearAux_some {m fuel i v : ℕ} (h : firstClearAux m fuel i = some v) :
    i ≤ v ∧ v < i + fuel ∧ m.testBit v = false := by
  induction fuel generalizing i with
  | zero => simp [firstClearAux] at h
  | succ fuel ih =>
    unfold firstClearAux at h
    cases hm : m.testBit i
    · simp [hm] at h; subst h; exact ⟨le_rfl, by omega, hm⟩
    · simp [hm] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

private lemma firstClearAux_none {m fuel i : ℕ} (h : firstClearAux m fuel i = none) :
    ∀ v, i ≤ v → v < i + fuel → m.testBit v = true := by
  induction fuel generalizing i with
  | zero => intro _ _ _; omega
  | succ fuel ih =>
    unfold firstClearAux at h
    cases hm : m.testBit i
    · simp [hm] at h
    · simp [hm] at h
      intro v hv1 hv2
      by_cases hvi : v = i
      · subst hvi; exact hm
      · exact ih h v (by omega) (by omega)

private lemma firstClear_some {k m v : ℕ} (h : firstClear k m = some v) :
    v < k ∧ m.testBit v = false := by
  obtain ⟨_, h2, h3⟩ := firstClearAux_some h
  exact ⟨by omega, h3⟩

private lemma firstClear_none {k m : ℕ} (h : firstClear k m = none) :
    ∀ v < k, m.testBit v = true :=
  fun v hv => firstClearAux_none h v (Nat.zero_le v) (by omega)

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

private lemma buildERows_length (allK s u : ℕ) (l : List ℕ) :
    (buildERows allK s u l).length = l.length := by
  rw [buildERows_eq_map, List.length_map, List.length_range]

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

private lemma allDegGeRows_true {kp1 r : ℕ} {l : List ℕ}
    (h : ∀ i < l.length, r ≤ popcount kp1 (l.getD i 0)) :
    allDegGeRows kp1 r l = true := by
  induction l with
  | nil => rfl
  | cons row rest ih =>
    simp only [allDegGeRows, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi))⟩

private lemma checkPairs_true {ei j : ℕ} {l : List ℕ}
    (h : ∀ d < l.length, ei.testBit (j + d) = true ∨ (ei &&& l.getD d 0) ≠ 0) :
    checkPairs ei j l = true := by
  induction l generalizing j with
  | nil => rfl
  | cons ej rest ih =>
    simp only [checkPairs, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    exact ⟨by simpa using h 0 (by simp),
      ih (fun d hd => by simpa [Nat.add_assoc, Nat.add_comm 1 d] using h (d + 1) (by simpa using Nat.succ_lt_succ hd))⟩

private lemma isMaximalTFRows_true {i : ℕ} {l : List ℕ}
    (h : ∀ a < l.length, ∀ b < l.length, a < b →
      (l.getD a 0).testBit (i + b) = true ∨ (l.getD a 0 &&& l.getD b 0) ≠ 0) :
    isMaximalTFRows i l = true := by
  induction l generalizing i with
  | nil => rfl
  | cons ei rest ih =>
    simp only [isMaximalTFRows, Bool.and_eq_true]
    refine ⟨checkPairs_true (fun d hd => ?_), ih (fun a ha b hb hab => ?_)⟩
    · simpa [Nat.add_assoc, Nat.add_comm 1 d] using h 0 (by simp) (d + 1) (by simpa using Nat.succ_lt_succ hd) (by omega)
    · simpa [Nat.add_assoc, Nat.add_comm 1 b] using h (a + 1) (by simpa using Nat.succ_lt_succ ha)
        (b + 1) (by simpa using Nat.succ_lt_succ hb) (by omega)

private lemma degPruneRows_true {k r allK sIn : ℕ} :
    ∀ (u : ℕ) (l : List ℕ),
      (∀ d < l.length, sIn.testBit (u + d) = true → r ≤ popcount k (l.getD d 0 &&& (allK ^^^ sIn)) + 1) →
      degPruneRows k r allK sIn u l = true := by
  intro u l
  induction l generalizing u with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro h
    simp only [degPruneRows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨?_, ih (u + 1) (fun d hd => by simpa [Nat.add_assoc, Nat.add_comm 1 d] using h (d + 1) (by simpa using Nat.succ_lt_succ hd))⟩
    cases hsu : sIn.testBit u
    · exact Or.inl rfl
    · exact Or.inr (by simpa using h 0 (by simp) hsu)

private lemma popcount_shift_or_one (k m : ℕ) :
    popcount (k + 1) ((m <<< 1) ||| 1) = popcount k m + 1 := by
  rw [popcount_eq_card, popcount_eq_card]
  have h0 : ((m <<< 1) ||| 1).testBit 0 = true := by simp
  have hbit (j : ℕ) : ((m <<< 1) ||| 1).testBit (j + 1) = m.testBit j := by
    have h1j : (1 : ℕ).testBit (j + 1) = false := by
      simpa [show 0 ≠ j + 1 by omega] using testBit_one_shiftLeft 0 (j + 1)
    simp [Nat.testBit_or, h1j, Nat.testBit_shiftLeft]
  have heq : (Finset.range (k + 1)).filter (fun i => ((m <<< 1) ||| 1).testBit i = true) =
      insert 0 (((Finset.range k).filter (fun i => m.testBit i = true)).image (· + 1)) := by
    ext i
    cases i with
    | zero => simp [h0]
    | succ j =>
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
        Nat.add_one_ne_zero, false_or, hbit]
      constructor
      · rintro ⟨hj, hm⟩; exact ⟨j, ⟨by omega, hm⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hma⟩, he⟩
        have haj : a = j := by omega
        subst haj
        exact ⟨by omega, hma⟩
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (fun _ _ h => by omega)]

private lemma degPrune_of_sub {k p r s sIn : ℕ}
    (hin : ∀ u < k, sIn.testBit u = true → s.testBit u = true)
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) :
    degPruneRows k r ((1 <<< k) - 1) sIn 0 (adjsOf k p) = true := by
  apply degPruneRows_true
  intro u hu hsu
  have hlen : (adjsOf k p).length = k := by simp [adjsOf]
  rw [hlen] at hu
  simp only [Nat.zero_add] at hsu
  have hs_u : s.testBit u = true := hin u hu hsu
  have hdu := hdeg u hu
  rw [getD_buildE_succ hu, hs_u, if_pos rfl, popcount_shift_or_one] at hdu
  rw [getD_adjsOf hu]
  have hmono : popcount k (nbrMask k p u &&& (((1 <<< k) - 1) ^^^ s)) ≤
      popcount k (nbrMask k p u &&& (((1 <<< k) - 1) ^^^ sIn)) := by
    apply popcount_mono
    intro i hi hb
    simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allK, hi, decide_true, Bool.and_eq_true,
      Bool.true_bne, Bool.not_eq_true'] at hb ⊢
    refine ⟨hb.1, ?_⟩
    cases hsi : sIn.testBit i with
    | false => rfl
    | true => simp [hin i hi hsi] at hb
  omega

private lemma checkLeaf_sound {n q k p r s : ℕ} {nextA ws : List ℕ}
    (hdeg : allDegGeRows (k + 1) r (buildERows ((1 <<< k) - 1) s 0 (adjsOf k p)) = true)
    (hmtf : isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true)
    (hok : (checkLeaf n q k r (adjsOf k p) ((1 <<< k) - 1) nextA s ws).isSome = true) :
    ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true := by
  unfold checkLeaf at hok
  dsimp only at hok
  have hE : (s <<< 1) :: buildERows ((1 <<< k) - 1) s 0 (adjsOf k p) =
      buildE (adjsOf k p) ((1 <<< k) - 1) s := rfl
  rw [hE, hmtf, hdeg] at hok
  simp only [Bool.and_self, ↓reduceIte] at hok
  cases ws with
  | nil => simp at hok
  | cons w ws' =>
    dsimp only at hok
    cases hcw : checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w
    · simp [hcw] at hok
    · exact ⟨w, hcw⟩

private lemma checkLoop_sound {k : ℕ} {step : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    {cns : List ℕ} {sIn dom s : ℕ} {P : Prop} :
    ∀ (us : List ℕ) (f : ℕ) (ws : List ℕ),
      us.Nodup →
      (∀ u ∈ us, u < k) →
      (∀ u ∈ us, f.testBit u = false) →
      (∃ u ∈ us, s.testBit u = true) →
      (∀ x < k, f.testBit x = true → s.testBit x = false) →
      (∀ x ≥ k, f.testBit x = false) →
      (checkLoop step cns sIn dom us f ws).isSome = true →
      (∀ u f' ws', u ∈ us → s.testBit u = true →
        f'.testBit u = false →
        (∀ x < k, f.testBit x = true → f'.testBit x = true) →
        (∀ x < k, f'.testBit x = true → s.testBit x = false) →
        (∀ x ≥ k, f'.testBit x = false) →
        (step (sIn ||| (1 <<< u)) f' (dom ||| cns.getD u 0) ws').isSome = true → P) →
      P := by
  intro us
  induction us with
  | nil => intro _ _ _ _ _ ⟨_, h, _⟩; simp at h
  | cons u us ih =>
    intro f ws hnd hlt hf hex hfs hfge hres hstep
    dsimp only [checkLoop] at hres
    cases h1 : step (sIn ||| (1 <<< u)) f (dom ||| cns.getD u 0) ws with
    | none => rw [h1] at hres; simp at hres
    | some ws' =>
      rw [h1] at hres
      have hnd' := List.nodup_cons.mp hnd
      have hu_lt : u < k := hlt u (List.mem_cons_self ..)
      cases hsu : s.testBit u
      · have hex' : ∃ w ∈ us, s.testBit w = true := by
          obtain ⟨w, hw, hsw⟩ := hex
          rcases List.mem_cons.mp hw with rfl | hw'
          · simp [hsu] at hsw
          · exact ⟨w, hw', hsw⟩
        exact ih (f ||| (1 <<< u)) ws' hnd'.2
          (fun w hw => hlt w (List.mem_cons_of_mem u hw))
          (fun w hw => by
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            have hne : u ≠ w := fun h => hnd'.1 (h ▸ hw)
            simp [hf w (List.mem_cons_of_mem u hw), hne])
          hex'
          (fun x hx hfx => by
            rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hfx
            rcases hfx with hfx | rfl
            · exact hfs x hx hfx
            · exact hsu)
          (fun x hx => by
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            simp [hfge x hx, show u ≠ x by omega])
          hres
          (fun w f' ws'' hw hsw hfw hsub hf's hf'ge hr =>
            hstep w f' ws'' (List.mem_cons_of_mem u hw) hsw hfw
              (fun x hx hfx => hsub x hx (by simp [hfx])) hf's hf'ge hr)
      · exact hstep u f ws (List.mem_cons_self ..) hsu (hf u (List.mem_cons_self ..))
          (fun _ _ h => h) hfs hfge (by rw [h1]; rfl)

private lemma checkDom_sound {n q k p r s : ℕ} {nextA : List ℕ}
    (hs_ge : ∀ i ≥ k, s.testBit i = false)
    (hdom_s : ∀ v < k, ∃ u < k, s.testBit u = true ∧ ((cnsOf k (adjsOf k p)).getD u 0).testBit v = true)
    (hdeg_all : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0))
    (hmtf : isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true) :
    ∀ (fuel rem sIn forb dom : ℕ) (ws : List ℕ),
      popcount k s = popcount k sIn + rem →
      (∀ u < k, sIn.testBit u = true → s.testBit u = true) →
      (∀ u < k, forb.testBit u = true → s.testBit u = false) →
      (∀ u ≥ k, sIn.testBit u = false) →
      (∀ u ≥ k, forb.testBit u = false) →
      (∀ u ≥ k, dom.testBit u = false) →
      (∀ v < k, dom.testBit v = true ↔ ∃ u < k, sIn.testBit u = true ∧ ((cnsOf k (adjsOf k p)).getD u 0).testBit v = true) →
      k - popcount k (sIn ||| forb) ≤ fuel →
      (checkDom n q k r (adjsOf k p) (cnsOf k (adjsOf k p)) ((1 <<< k) - 1) nextA fuel rem sIn forb dom ws).isSome = true →
      ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true := by
  have hdeg_rows : allDegGeRows (k + 1) r (buildERows ((1 <<< k) - 1) s 0 (adjsOf k p)) = true := by
    apply allDegGeRows_true
    intro i hi
    rw [buildERows_length, show (adjsOf k p).length = k by simp [adjsOf]] at hi
    simpa [buildE] using hdeg_all i hi
  let adjs := adjsOf k p
  let cns := cnsOf k adjs
  let allK := (1 <<< k) - 1
  intro fuel
  induction fuel with
  | zero =>
    intro rem sIn forb dom ws hrem hin hforb hsIn_ge hforb_ge hdom_ge hdom_eq hfuel hres
    have hprune : degPruneRows k r ((1 <<< k) - 1) sIn 0 (adjsOf k p) = true := degPrune_of_sub hin hdeg_all
    have hall : ∀ u < k, (sIn ||| forb).testBit u = true := by
      have h1 := eq_on_range_of_subset_popcount (k := k) (a := sIn ||| forb) (b := allK)
        (fun i hi _ => by simp [allK, testBit_allK, hi])
        (by
          have ha : popcount k allK = k := by
            rw [popcount_eq_card]
            have : (Finset.range k).filter (fun i => allK.testBit i = true) = Finset.range k := by
              ext i; simp [allK, testBit_allK]
            rw [this, Finset.card_range]
          omega)
      intro i hi
      rw [h1 i hi, testBit_allK, decide_eq_true hi]
    have hs_eq : s = sIn := by
      apply eq_of_testBit_lt hs_ge hsIn_ge
      intro i hi
      cases hsi : sIn.testBit i
      · exact hforb i hi (by have := hall i hi; simpa [Nat.testBit_or, hsi] using this)
      · exact hin i hi hsi
    subst hs_eq
    have hr0 : rem = 0 := by omega
    have hdom_all : dom = (1 <<< k) - 1 := by
      apply eq_of_testBit_lt hdom_ge (fun i hi => by rw [testBit_allK]; simp [show ¬ i < k by omega])
      intro v hv
      rw [testBit_allK, decide_eq_true hv]
      exact (hdom_eq v hv).mpr (hdom_s v hv)
    simp only [checkDom, hprune, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr0, hdom_all,
      beq_self_eq_true, Bool.and_self] at hres
    exact checkLeaf_sound hdeg_rows hmtf hres
  | succ fuel ih =>
    intro rem sIn forb dom ws hrem hin hforb hsIn_ge hforb_ge hdom_ge hdom_eq hfuel hres
    have hprune : degPruneRows k r ((1 <<< k) - 1) sIn 0 (adjsOf k p) = true := degPrune_of_sub hin hdeg_all
    unfold checkDom at hres
    simp only [hprune, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hr0 : rem = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte] at hres
      have hs_eq : s = sIn := by
        apply eq_of_testBit_lt hs_ge hsIn_ge
        intro i hi
        exact (eq_on_range_of_subset_popcount hin (by omega) i hi).symm
      subst hs_eq
      have hdom_all : dom = (1 <<< k) - 1 := by
        apply eq_of_testBit_lt hdom_ge (fun i hi => by rw [testBit_allK]; simp [show ¬ i < k by omega])
        intro v hv
        rw [testBit_allK, decide_eq_true hv]
        exact (hdom_eq v hv).mpr (hdom_s v hv)
      simp only [hdom_all, beq_self_eq_true, ↓reduceIte] at hres
      exact checkLeaf_sound hdeg_rows hmtf hres
    · simp only [beq_iff_eq, hr0, ↓reduceIte] at hres
      cases hfc : firstClear k dom with
      | some v =>
        rw [hfc] at hres
        obtain ⟨hv_lt, hv_clear⟩ := firstClear_some hfc
        let cands := (List.range k).filter (fun u => (cns.getD v 0).testBit u && !forb.testBit u)
        have hcands_nd : cands.Nodup := List.Nodup.filter _ List.nodup_range
        have hcands_lt : ∀ u ∈ cands, u < k := fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1
        have hcands_forb : ∀ u ∈ cands, forb.testBit u = false := by
          intro u hu
          have := (List.mem_filter.mp hu).2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.2
        have hex : ∃ u ∈ cands, s.testBit u = true := by
          obtain ⟨u, hu_lt, hsu, huv⟩ := hdom_s v hv_lt
          refine ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, ?_⟩, hsu⟩
          have hvu : (cns.getD v 0).testBit u = true := by rw [cnsOf_symm hv_lt hu_lt]; exact huv
          have hfu : forb.testBit u = false := by
            cases hf : forb.testBit u with
            | false => rfl
            | true => simp [hforb u hu_lt hf] at hsu
          simp only [Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨hvu, hfu⟩
        exact checkLoop_sound (k := k) cands forb ws hcands_nd hcands_lt hcands_forb hex hforb hforb_ge hres
          (fun u f' ws' hu hsu hfu' hsub hf's hf'ge hr' => by
            have hu_lt : u < k := hcands_lt u hu
            have huv : (cns.getD v 0).testBit u = true := by
              have := (List.mem_filter.mp hu).2; simp only [Bool.and_eq_true] at this; exact this.1
            have hu_not_sIn : sIn.testBit u = false := by
              cases h : sIn.testBit u with
              | false => rfl
              | true =>
                have : dom.testBit v = true := (hdom_eq v hv_lt).mpr ⟨u, hu_lt, h, by rw [cnsOf_symm hu_lt hv_lt]; exact huv⟩
                simp [hv_clear] at this
            have hrem' : popcount k s = popcount k (sIn ||| (1 <<< u)) + (rem - 1) := by
              rw [popcount_or_bit hu_lt hu_not_sIn]; omega
            have hpc_grow : popcount k (sIn ||| forb) + 1 ≤ popcount k ((sIn ||| (1 <<< u)) ||| f') := by
              have h1 : popcount k (sIn ||| forb) ≤ popcount k (sIn ||| f') := by
                apply popcount_mono
                intro i hi h
                simp only [Nat.testBit_or, Bool.or_eq_true] at h ⊢
                rcases h with h | h
                · exact Or.inl h
                · exact Or.inr (hsub i hi h)
              have h2 : (sIn ||| f').testBit u = false := by simp [Nat.testBit_or, hu_not_sIn, hfu']
              have h3 : (sIn ||| (1 <<< u)) ||| f' = (sIn ||| f') ||| (1 <<< u) := by
                apply Nat.eq_of_testBit_eq; intro i
                simp only [Nat.testBit_or]
                cases sIn.testBit i <;> cases (1 <<< u).testBit i <;> cases f'.testBit i <;> rfl
              rw [h3, popcount_or_bit hu_lt h2]; omega
            exact ih (rem - 1) (sIn ||| (1 <<< u)) f' (dom ||| cns.getD u 0) ws' hrem'
              (fun x hx h => by
                rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at h
                rcases h with h | rfl
                · exact hin x hx h
                · exact hsu)
              hf's
              (fun x hx => by
                rw [Nat.testBit_or, testBit_one_shiftLeft]
                simp [hsIn_ge x hx, show u ≠ x by omega])
              hf'ge
              (fun x hx => by
                rw [Nat.testBit_or, hdom_ge x hx, testBit_cnsOf_ge hu_lt hx]; rfl)
              (fun w hw => by
                rw [Nat.testBit_or, Bool.or_eq_true, hdom_eq w hw]
                constructor
                · rintro (⟨x, hx, hsx, hxw⟩ | huw)
                  · exact ⟨x, hx, by simp [Nat.testBit_or, hsx], hxw⟩
                  · exact ⟨u, hu_lt, by simp [Nat.testBit_or, testBit_one_shiftLeft], huw⟩
                · rintro ⟨x, hx, hsx, hxw⟩
                  rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hsx
                  rcases hsx with hsx | rfl
                  · exact Or.inl ⟨x, hx, hsx, hxw⟩
                  · exact Or.inr hxw)
              (by omega) hr')
      | none =>
        rw [hfc] at hres
        have hdom_all : dom = (1 <<< k) - 1 := by
          apply eq_of_testBit_lt hdom_ge (fun i hi => by rw [testBit_allK]; simp [show ¬ i < k by omega])
          intro v hv
          rw [testBit_allK, decide_eq_true hv]
          exact firstClear_none hfc v hv
        cases hfc2 : firstClear k (sIn ||| forb) with
        | none =>
          exfalso
          have hall := firstClear_none hfc2
          have hs_eq : s = sIn := by
            apply eq_of_testBit_lt hs_ge hsIn_ge
            intro i hi
            cases hsi : sIn.testBit i
            · exact hforb i hi (by have := hall i hi; simpa [Nat.testBit_or, hsi] using this)
            · exact hin i hi hsi
          subst hs_eq; omega
        | some u =>
          rw [hfc2] at hres
          dsimp only at hres
          obtain ⟨hu_lt, hu_clear⟩ := firstClear_some hfc2
          have hu_sIn : sIn.testBit u = false := by
            cases h : sIn.testBit u with
            | false => rfl
            | true => simp [Nat.testBit_or, h] at hu_clear
          cases h1 : checkDom n q k r (adjsOf k p) (cnsOf k (adjsOf k p)) ((1 <<< k) - 1) nextA fuel (rem - 1) (sIn ||| (1 <<< u)) forb ((1 <<< k) - 1) ws with
          | none => rw [h1] at hres; simp at hres
          | some ws' =>
            rw [h1] at hres
            dsimp only at hres
            cases hsu : s.testBit u
            · have hpc : popcount k (sIn ||| (forb ||| (1 <<< u))) = popcount k (sIn ||| forb) + 1 := by
                have h3 : sIn ||| (forb ||| (1 <<< u)) = (sIn ||| forb) ||| (1 <<< u) := by
                  apply Nat.eq_of_testBit_eq; intro i
                  simp only [Nat.testBit_or]
                  cases sIn.testBit i <;> cases forb.testBit i <;> cases (1 <<< u).testBit i <;> rfl
                rw [h3, popcount_or_bit hu_lt hu_clear]
              exact ih rem sIn (forb ||| (1 <<< u)) ((1 <<< k) - 1) ws' hrem hin
                (fun x hx h => by
                  rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at h
                  rcases h with h | rfl
                  · exact hforb x hx h
                  · exact hsu)
                hsIn_ge
                (fun x hx => by
                  rw [Nat.testBit_or, testBit_one_shiftLeft]
                  simp [hforb_ge x hx, show u ≠ x by omega])
                (fun x hx => by rw [testBit_allK]; simp [show ¬ x < k by omega])
                (fun w hw => by rw [← hdom_all]; exact hdom_eq w hw)
                (by omega) hres
            · have hpc : popcount k ((sIn ||| (1 <<< u)) ||| forb) = popcount k (sIn ||| forb) + 1 := by
                have h3 : (sIn ||| (1 <<< u)) ||| forb = (sIn ||| forb) ||| (1 <<< u) := by
                  apply Nat.eq_of_testBit_eq; intro i
                  simp only [Nat.testBit_or]
                  cases sIn.testBit i <;> cases (1 <<< u).testBit i <;> cases forb.testBit i <;> rfl
                rw [h3, popcount_or_bit hu_lt hu_clear]
              have hrem' : popcount k s = popcount k (sIn ||| (1 <<< u)) + (rem - 1) := by
                rw [popcount_or_bit hu_lt hu_sIn]; omega
              exact ih (rem - 1) (sIn ||| (1 <<< u)) forb ((1 <<< k) - 1) ws hrem'
                (fun x hx h => by
                  rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at h
                  rcases h with h | rfl
                  · exact hin x hx h
                  · exact hsu)
                hforb
                (fun x hx => by
                  rw [Nat.testBit_or, testBit_one_shiftLeft]
                  simp [hsIn_ge x hx, show u ≠ x by omega])
                hforb_ge
                (fun x hx => by rw [testBit_allK]; simp [show ¬ x < k by omega])
                (fun w hw => by
                  rw [testBit_allK, decide_eq_true hw]
                  simp only [true_iff]
                  obtain ⟨x, hx, hsx, hxw⟩ := (hdom_eq w hw).mp (by rw [hdom_all, testBit_allK, decide_eq_true hw])
                  exact ⟨x, hx, by simp [Nat.testBit_or, hsx], hxw⟩)
                (by omega) (by rw [h1]; rfl)

private lemma checkSubtree_sound {n q k p r sIn forb s : ℕ} {nextA ws : List ℕ}
    (hs_ge : ∀ i ≥ k, s.testBit i = false)
    (hsIn_ge : ∀ i ≥ k, sIn.testBit i = false)
    (hforb_ge : ∀ i ≥ k, forb.testBit i = false)
    (hpop : popcount k s = r)
    (hin : ∀ u < k, sIn.testBit u = true → s.testBit u = true)
    (hforb : ∀ u < k, forb.testBit u = true → s.testBit u = false)
    (hdom : ∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true)
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0))
    (hmtf : isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true)
    (hok : checkSubtree n q k p r sIn forb nextA ws = true) :
    ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true := by
  unfold checkSubtree at hok
  have hsc : popcount k sIn ≤ r := hpop ▸ popcount_mono hin
  have hnot : ¬ (popcount k sIn > r) := by omega
  simp only [hnot, ↓reduceIte] at hok
  have hdom_s : ∀ v < k, ∃ u < k, s.testBit u = true ∧ ((cnsOf k (adjsOf k p)).getD u 0).testBit v = true := by
    intro v hv
    cases hsv : s.testBit v
    · obtain ⟨u, hu, hsu, huv⟩ := hdom v hv hsv
      exact ⟨u, hu, hsu, (testBit_cnsOf hu).mpr (Or.inl ⟨hv, huv⟩)⟩
    · exact ⟨v, hv, hsv, (testBit_cnsOf hv).mpr (Or.inr rfl)⟩
  let dom0 := (List.range k).foldr (fun u acc =>
    if sIn.testBit u then acc ||| (cnsOf k (adjsOf k p)).getD u 0 else acc) 0
  exact checkDom_sound hs_ge hdom_s hdeg hmtf k (r - popcount k sIn) sIn forb dom0 ws
    (by omega) hin hforb hsIn_ge hforb_ge
    (fun u hu => Bool.eq_false_iff.mpr fun h => by
      unfold dom0 at h
      rw [testBit_foldr_cond_or] at h
      obtain ⟨x, hx, _, hcx⟩ := h
      exact Bool.noConfusion ((testBit_cnsOf_ge (p := p) (List.mem_range.mp hx) hu).symm.trans hcx))
    (fun v hv => by
      unfold dom0
      rw [testBit_foldr_cond_or]
      constructor
      · rintro ⟨x, hx, hmx, hcx⟩; exact ⟨x, List.mem_range.mp hx, hmx, hcx⟩
      · rintro ⟨x, hx, hmx, hcx⟩; exact ⟨x, List.mem_range.mpr hx, hmx, hcx⟩)
    (by omega) hok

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

private lemma checkAllForRLoop_sound {n q k p s : ℕ} {nextA : List ℕ}
    (hs_ge : ∀ i ≥ k, s.testBit i = false)
    (hdom : ∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true)
    (hdeg : ∀ u < k, popcount k s ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0))
    (hmtf : isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true) :
    ∀ (rs : List ℕ) (ws : List ℕ), popcount k s ∈ rs →
      (checkAllForRLoop n q k (adjsOf k p) (cnsOf k (adjsOf k p)) ((1 <<< k) - 1) nextA rs ws).isSome = true →
      ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true := by
  intro rs
  induction rs with
  | nil => intro _ h; simp at h
  | cons r rs ih =>
    intro ws hmem hres
    dsimp only [checkAllForRLoop] at hres
    by_cases hgt : popcount k ((List.range k).foldr (fun u acc =>
      if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0) > r
    · rw [if_pos hgt] at hres
      rcases List.mem_cons.mp hmem with rfl | htail
      · exfalso
        have hms := must_spec hdeg
        have hle := popcount_mono hms.2
        omega
      · exact ih ws htail hres
    · rw [if_neg hgt] at hres
      let must := (List.range k).foldr (fun u acc =>
        if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0
      cases h1 : checkDom n q k r (adjsOf k p) (cnsOf k (adjsOf k p)) ((1 <<< k) - 1) nextA k (r - popcount k must) must 0
          ((List.range k).foldr (fun u acc => if must.testBit u then acc ||| (cnsOf k (adjsOf k p)).getD u 0 else acc) 0) ws with
      | none => rw [h1] at hres; simp at hres
      | some ws' =>
        rw [h1] at hres
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hms := must_spec hdeg
          have hsub : checkSubtree n q k p (popcount k s) must 0 nextA ws = true := by
            unfold checkSubtree
            rw [if_neg hgt]
            change (checkDom n q k (popcount k s) (adjsOf k p) (cnsOf k (adjsOf k p)) ((1 <<< k) - 1) nextA k
              (popcount k s - popcount k must) must 0
              ((List.range k).foldr (fun u acc => if must.testBit u then acc ||| (cnsOf k (adjsOf k p)).getD u 0 else acc) 0) ws).isSome = true
            rw [h1]; rfl
          exact checkSubtree_sound hs_ge hms.1 (by simp) rfl hms.2 (by simp) hdom hdeg hmtf hsub
        · exact ih ws' htail hres

private def validForS (n q k p : ℕ) (nextA : List ℕ) : Prop :=
  ∀ s : ℕ, (∀ i ≥ k, s.testBit i = false) →
    popcount k s < n → 2 * popcount k s ≤ k + 1 →
    (∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true) →
    (∀ u < k, popcount k s ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) →
    isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true →
    ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true

private lemma checkAllStream_sound {n q k p : ℕ} {nextA ws : List ℕ}
    (hok : checkAllStream n q k p nextA ws = true) :
    validForS n q k p nextA := by
  intro s hs_ge hr_n hr_k hdom hdeg hmtf
  have hr_le_k : popcount k s ≤ k := popcount_le k s
  have hmem : popcount k s ∈ List.range (min k (min (n - 1) ((k + 1) / 2)) + 1) := by
    rw [List.mem_range]; omega
  exact checkAllForRLoop_sound hs_ge hdom hdeg hmtf _ ws hmem hok

private lemma split_bit {k sIn forb s : ℕ} (u : ℕ) (hu : u < k)
    (hsIn_ge : ∀ i ≥ k, sIn.testBit i = false)
    (hforb_ge : ∀ i ≥ k, forb.testBit i = false)
    (hin : ∀ x < k, sIn.testBit x = true → s.testBit x = true)
    (hforb : ∀ x < k, forb.testBit x = true → s.testBit x = false)
    {P : Prop}
    (h1 : (∀ i ≥ k, (sIn ||| (1 <<< u)).testBit i = false) →
          (∀ x < k, (sIn ||| (1 <<< u)).testBit x = true → s.testBit x = true) → P)
    (h0 : (∀ i ≥ k, (forb ||| (1 <<< u)).testBit i = false) →
          (∀ x < k, (forb ||| (1 <<< u)).testBit x = true → s.testBit x = false) → P) : P := by
  cases hsu : s.testBit u
  · exact h0 (fun i hi => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, hforb_ge i hi, decide_eq_false (show u ≠ i by omega)]
        rfl)
      (fun x hx h => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact hforb x hx h
        · exact hsu)
  · exact h1 (fun i hi => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, hsIn_ge i hi, decide_eq_false (show u ≠ i by omega)]
        rfl)
      (fun x hx h => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact hin x hx h
        · exact hsu)

private lemma validForS_of_by_r {n q k p : ℕ} {nextA : List ℕ}
    (h : ∀ r ≤ min k (min (n - 1) ((k + 1) / 2)),
      ∀ s : ℕ, (∀ i ≥ k, s.testBit i = false) → popcount k s = r →
        (∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true) →
        (∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0)) →
        isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true →
        (∀ u ≥ k, ((List.range k).foldr (fun u acc => if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0).testBit u = false) →
        (∀ u < k, ((List.range k).foldr (fun u acc => if popcount k ((adjsOf k p).getD u 0) < r then acc ||| (1 <<< u) else acc) 0).testBit u = true → s.testBit u = true) →
        ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true) :
    validForS n q k p nextA := by
  intro s hs_ge hr_n hr_k hdom hdeg hmtf
  have hr_le_k : popcount k s ≤ k := popcount_le k s
  have hms := must_spec hdeg
  exact h (popcount k s) (by omega) s hs_ge rfl hdom hdeg hmtf hms.1 hms.2

private lemma checkWitness_sound {n q k p s w : ℕ} {nextA : List ℕ}
    (hok : checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true) :
    (∃ f : Fin n ↪ Fin (k + 1), ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false →
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (f i).val 0).testBit (f j).val = false) ∨
    (∃ b ∈ nextA, ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ i j : Fin (k + 1),
      ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD i.val 0).testBit j.val = edgeBit b (f i).val (f j).val) := by
  let E := buildE (adjsOf k p) ((1 <<< k) - 1) s
  unfold checkWitness at hok
  by_cases hev : w % 2 = 0
  · left
    simp only [hev, beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at hok
    have hlt (i : Fin n) : nibble (w / 2) i.val < k + 1 := (hok i.val i.isLt).1
    let fn (i : Fin n) : Fin (k + 1) := ⟨nibble (w / 2) i.val, hlt i⟩
    have hinj : Function.Injective fn := by
      intro i j hij
      by_contra hne
      have hval : nibble (w / 2) i.val = nibble (w / 2) j.val := congrArg Fin.val hij
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact ((hok j.val j.isLt).2 i.val hlt').1 hval.symm
      · exact ((hok i.val i.isLt).2 j.val hgt').1 hval
    refine ⟨⟨fn, hinj⟩, fun i j hij hq => ?_⟩
    rcases lt_or_gt_of_ne hij with hlt' | hgt'
    · have hq' : q.testBit (i.val * n + j.val) = false := by
        simpa [min_eq_left hlt'.le, max_eq_right hlt'.le] using hq
      have h1 := ((hok j.val j.isLt).2 i.val hlt').2
      rcases h1 with h1 | h1
      · simp [hq'] at h1
      · change ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (fn i).val 0).testBit (fn j).val = false
        rw [testBit_buildE_symm (fn i).isLt (fn j).isLt]; exact h1
    · have hq' : q.testBit (j.val * n + i.val) = false := by
        simpa [min_eq_right hgt'.le, max_eq_left hgt'.le] using hq
      have h1 := ((hok i.val i.isLt).2 j.val hgt').2
      rcases h1 with h1 | h1
      · simp [hq'] at h1
      · exact h1
  · right
    simp only [beq_iff_eq, hev, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, bne_iff_ne, beq_iff_eq] at hok
    obtain ⟨hb_lt, hall⟩ := hok
    let bIdx := (w / 2) % 64
    let perm := (w / 2) / 64
    let b := nextA.getD bIdx 0
    have hb_mem : b ∈ nextA := by
      have : b = nextA[bIdx]'hb_lt := by
        dsimp only [b]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt, Option.getD_some]
      rw [this]
      exact List.getElem_mem hb_lt
    have hlt (i : Fin (k + 1)) : nibble perm i.val < k + 1 := (hall i.val i.isLt).1
    let fn (i : Fin (k + 1)) : Fin (k + 1) := ⟨nibble perm i.val, hlt i⟩
    have hinj : Function.Injective fn := by
      intro i j hij
      by_contra hne
      have hval : nibble perm i.val = nibble perm j.val := congrArg Fin.val hij
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact ((hall j.val j.isLt).2 i.val hlt').1 hval.symm
      · exact ((hall i.val i.isLt).2 j.val hgt').1 hval
    refine ⟨b, hb_mem, Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), fun i j => ?_⟩
    rcases lt_trichotomy i j with hlt' | rfl | hgt'
    · rw [testBit_buildE_symm i.isLt j.isLt, edgeBit_symm]
      exact ((hall j.val j.isLt).2 i.val hlt').2
    · have hE0 : (E.getD i.val 0).testBit i.val = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h' := (testBit_buildE i.isLt i.isLt).mp h
        by_cases hi0 : i.val = 0
        · simp [hi0] at h'
        · simp [hi0, edgeBit] at h'
      have hb0 : edgeBit b (fn i).val (fn i).val = false := by simp [edgeBit]
      exact hE0.trans hb0.symm
    · exact ((hall i.val i.isLt).2 j.val hgt').2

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


private lemma split_bit_val {k sIn forb sIn1 forb0 s : ℕ} (u : ℕ) (hu : u < k)
    (he1 : sIn ||| (1 <<< u) = sIn1) (he0 : forb ||| (1 <<< u) = forb0)
    (hsIn_ge : ∀ i ≥ k, sIn.testBit i = false)
    (hforb_ge : ∀ i ≥ k, forb.testBit i = false)
    (hin : ∀ x < k, sIn.testBit x = true → s.testBit x = true)
    (hforb : ∀ x < k, forb.testBit x = true → s.testBit x = false)
    {P : Prop}
    (h1 : (∀ i ≥ k, sIn1.testBit i = false) → (∀ x < k, sIn1.testBit x = true → s.testBit x = true) → P)
    (h0 : (∀ i ≥ k, forb0.testBit i = false) → (∀ x < k, forb0.testBit x = true → s.testBit x = false) → P) : P := by
  subst he1; subst he0
  exact split_bit u hu hsIn_ge hforb_ge hin hforb h1 h0

private lemma sb {k sIn forb sIn1 forb0 s : ℕ} (u : ℕ) (hu : u < k)
    (he1 : sIn ||| (1 <<< u) = sIn1) (he0 : forb ||| (1 <<< u) = forb0)
    (hsIn_ge : ∀ i ≥ k, sIn.testBit i = false) (hforb_ge : ∀ i ≥ k, forb.testBit i = false)
    (hin : ∀ x < k, sIn.testBit x = true → s.testBit x = true)
    (hforb : ∀ x < k, forb.testBit x = true → s.testBit x = false) {P : Prop}
    (h1 : (∀ i ≥ k, sIn1.testBit i = false) → (∀ x < k, sIn1.testBit x = true → s.testBit x = true) → P)
    (h0 : (∀ i ≥ k, forb0.testBit i = false) → (∀ x < k, forb0.testBit x = true → s.testBit x = false) → P) : P :=
  split_bit_val u hu he1 he0 hsIn_ge hforb_ge hin hforb h1 h0

private lemma css {n q k p r sIn forb s : ℕ} {nextA ws : List ℕ}
    (hs_ge : ∀ i ≥ k, s.testBit i = false) (hsIn_ge : ∀ i ≥ k, sIn.testBit i = false)
    (hforb_ge : ∀ i ≥ k, forb.testBit i = false) (hpop : popcount k s = r)
    (hin : ∀ u < k, sIn.testBit u = true → s.testBit u = true)
    (hforb : ∀ u < k, forb.testBit u = true → s.testBit u = false)
    (hdom : ∀ j < k, s.testBit j = false → ∃ i < k, s.testBit i = true ∧ edgeBit p i j = true)
    (hdeg : ∀ u < k, r ≤ popcount (k + 1) ((buildE (adjsOf k p) ((1 <<< k) - 1) s).getD (u + 1) 0))
    (hmtf : isMaximalTFRows 0 (buildE (adjsOf k p) ((1 <<< k) - 1) s) = true)
    (hok : checkSubtree n q k p r sIn forb nextA ws = true) :
    ∃ w, checkWitness n q k nextA (buildE (adjsOf k p) ((1 <<< k) - 1) s) w = true :=
  checkSubtree_sound hs_ge hsIn_ge hforb_ge hpop hin hforb hdom hdeg hmtf hok

private lemma cas {n q k p : ℕ} {nextA ws : List ℕ}
    (hok : checkAllStream n q k p nextA ws = true) : validForS n q k p nextA :=
  checkAllStream_sound hok

private lemma mindeg_step {n q k : ℕ} (Ak Ak1 : List ℕ)
    (step : ∀ p ∈ Ak, validForS n q k p Ak1)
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
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.saturated_parent G H' hm' avoid'
  have noP_avoid : ¬ ∃ f : Fin n ↪ Fin k, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ P.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    apply noP
    refine ⟨⟨⟨f, fun {i j} hij => ⟨f.injective.ne hij.1, hf i j hij.1 hij.2⟩⟩, f.injective⟩⟩
  obtain ⟨p, hp, e, code⟩ := prev P hP noP_avoid
  obtain ⟨w, hw, enc⟩ :=
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.mask_of_set (S.map e.toEmbedding)
  have hw_ge : ∀ i ≥ k, w.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hi))
  have mask (i : Fin k) : w.testBit (e i).val = true ↔ i ∈ S :=
    (enc (e i)).trans (Finset.mem_map' ..)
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
  have hmtf_rows : isMaximalTFRows 0 E = true := by
    apply isMaximalTFRows_true
    have hlenE : E.length = k + 1 := by
      simp [E, buildE, buildERows_length, adjsOf]
    rw [hlenE]
    intro a ha b hb hab
    simp only [Nat.zero_add]
    by_cases hadj : H'.Adj (f.symm ⟨a, ha⟩) (f.symm ⟨b, hb⟩)
    · exact Or.inl ((back ⟨a, ha⟩ ⟨b, hb⟩).mp hadj)
    · right
      have hne : f.symm ⟨a, ha⟩ ≠ f.symm ⟨b, hb⟩ := fun h => by
        have := congrArg Fin.val (f.symm.injective h); simp only at this; omega
      obtain ⟨z, haz, hbz⟩ :=
        OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.saturation_witness hm' hne hadj
      intro hzero
      have hbit := congrArg (fun x => x.testBit (f z).val) hzero
      simp only [Nat.testBit_and, Nat.zero_testBit] at hbit
      have h1 : (E.getD a 0).testBit (f z).val = true := (back ⟨a, ha⟩ (f z)).mp (by simpa using haz)
      have h2 : (E.getD b 0).testBit (f z).val = true := (back ⟨b, hb⟩ (f z)).mp (by simpa using hbz)
      rw [h1, h2] at hbit
      simp at hbit
  obtain ⟨wit, hcw⟩ := step p hp w hw_ge (hpop_w ▸ hr_n) (hpop_w ▸ hr_k) hdom_w
    (fun u hu => by rw [hpop_w, hpop_u u hu]; exact hmin _) hmtf_rows
  rcases checkWitness_sound hcw with ⟨g, hg⟩ | ⟨b, hb, g, hg⟩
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
    (steps : ∀ k < M, ∀ p ∈ A k, validForS n q k p (A (k + 1)))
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
      exact mindeg_step (A k) (A (k + 1)) (steps k hk) H hm avoid (ih (Nat.le_of_succ_le hk))
  exact go M le_rfl H hm avoid

private lemma mindeg_finish_15 (n q : ℕ) (A13 A14 : List ℕ)
    (h13 : ∀ H : SimpleGraph (Fin 13),
      Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) H →
      (¬ ∃ f : Fin n ↪ Fin 13, ∀ i j : Fin n, i ≠ j →
        q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j)) →
      ∃ b ∈ A13, ∃ e : Fin 13 ≃ Fin 13, ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true)
    (step13 : ∀ p ∈ A13, validForS n q 13 p A14)
    (step14 : ∀ p ∈ A14, validForS n q 14 p [])
    (C : SimpleGraph (Fin 15)) (ht : C.CliqueFree 3) :
    ∃ f : Fin n ↪ Fin 15, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  classical
  let fam : Set (SimpleGraph (Fin 15)) := {D | D.CliqueFree 3}
  obtain ⟨P, leP, hm⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from ht)
  by_contra miss
  have avoidP : ¬ ∃ f : Fin n ↪ Fin 15, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ P.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    exact miss ⟨f, fun i j hij hq hadj => hf i j hij hq (leP hadj)⟩
  have h14 : ∀ H : SimpleGraph (Fin 14),
      Maximal (fun D : SimpleGraph (Fin 14) => D.CliqueFree 3) H →
      (¬ ∃ f : Fin n ↪ Fin 14, ∀ i j : Fin n, i ≠ j →
        q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j)) →
      ∃ b ∈ A14, ∃ e : Fin 14 ≃ Fin 14, ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true :=
    fun H hm14 av14 => mindeg_step A13 A14 step13 H hm14 av14 h13
  obtain ⟨_, hb, _⟩ := mindeg_step A14 [] step14 P hm avoidP h14
  simp at hb

private def A (k : ℕ) : List ℕ := ([[0],[0],[1],[5],[38,45],[568,675,685],[17344,21077,21222,22189],[1080320,1330470,1362214,1334840,1397411,1398445],[136282112,169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365],[43115889600,43382227904,43914904512,43149982720,45266256376,45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885],[23133273859669,23133273891413,5609538855445,23133542294046,23132736990950,23133005425382,23133005458148,23133936561894,23202658134701,23134741963320,23134741963376,23136084312774,23136621249345,23136889717696,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861],[23666174043213094,23666174045277478,23666174313711910,5686753747355942,23666174047341868,23666380201543096,23666380203640240,23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948473940658469,23948508029848940,23930984702742821,23930984702742822,23948506021826925,23948645341630764,23930982554997048,23948782917145118,23948782917129813,23948782916129941,23948782917144798,23948782917141662,23948782916125846,23948851638719637,23983967557701781,23948851638716949,23948782885685340,23948920360294953,23948920360294923,23948920360293929,23948989081869880,24019152198259363,24019152198259339,24019220919834285],[48589992002784122389,48589992002785136734,48589974475292037716,48589991998221767253,48589992002515686933,48589991796626706526,48589991796628804182,48590027187424646676,49022830976573811373,49022813522361460325,12165389356333408806,49022848706733580845,12165389356333408813,49004887051061175909,49058858778365274787,49023094930493739301,49023112453693739308,49023112453660447076,49023112445500134833,49023094928345993528,49023112411012470064,49023182822970790181,49095170185166623013,49095170185302906221,49095170185302675821,49167227916783997470,49167227916783982165,49167227916782982293,49167227916783997150,49167227916783994014,49167227916782978198,49167227916650861717,49167263101424554133,49167298286065111715,49167298286065111691,49167298286065111651,49167298286065108619,49167333470705668838,49203327151805650605],[198977106825977034786085,198977106810584270375345,198977142890027143186721,198977124558694811715885,198977160833782030584101,198977124558694543265132,199050911816464358182244,161271979707423281958192,200749076075252151797413,49780922576021769175717,191341326652370028415523,201044746398853698464419,201044746394525176736419,201339930473604234678563,201340038560227089532054,201340038560227089515734,201487612583194368758435,201487612583194368758411,201487612583194368757835,201487612583194368755339,201487648612060109297325],[1650687462877484540876904109],[]] : List (List ℕ)).getD k []
private abbrev ca := checkAllStream 8 36169948434793600
private abbrev cs := checkSubtree 8 36169948434793600
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_0_0 : cs 13 198977106825977034786085 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_1_1 : cs 13 198977106825977034786085 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_2_2 : cs 13 198977106825977034786085 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_3_3 : cs 13 198977106825977034786085 3 0 0 (A 14) [1889217568] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_4_4 : cs 13 198977106825977034786085 4 0 0 (A 14) [7333113536,7333113536,890809984,3145289280,6758377536,6758377536,6903073344,7404432960,7333113536,2608417344,6903082560,7324773440,3000584256,6758377536,2432218144,7225898528,7257353248,7257353248,5640859264,5110393888,6726259744,4541944864,6898222112,6898222112,5078939168,2604180512,6898222112,6898222112,3141043232,7257353248,6898222112,7225898528,4036539424,7257353248] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_5_5 : cs 13 198977106825977034786085 5 6139 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_6_6 : cs 13 198977106825977034786085 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_0_7_7 : cs 13 198977106825977034786085 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_0 : validForS 8 36169948434793600 13 198977106825977034786085 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 6139 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106825977034786085).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_0_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_0_0 : cs 13 198977106810584270375345 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_1_1 : cs 13 198977106810584270375345 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_2_2 : cs 13 198977106810584270375345 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_3_3 : cs 13 198977106810584270375345 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_4_4 : cs 13 198977106810584270375345 4 0 0 (A 14) [7324750496,6903097920,7404448320,2071137344,961319072,6903097920,7299589696,7299589696,6903097920,6903097920,4078659136,7299558464,7299589696,1356558944,922405472,1889194528,4541944864,1857738272,2394493984,7256961568,7256961568,7225505312,4738290208,6144313952,6688904224,7399695392,3468326432,7399695392,7399695392,7225505312,7399695392,7399695392,4541944864,7399695392,2591085088,7225505312,4179256352,7256961568,7399695392,7399695392,7256961568] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_5_5 : cs 13 198977106810584270375345 5 6135 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_6_6 : cs 13 198977106810584270375345 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_1_7_7 : cs 13 198977106810584270375345 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_1 : validForS 8 36169948434793600 13 198977106810584270375345 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 6135 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977106810584270375345).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_1_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_0_0 : cs 13 198977142890027143186721 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_1_1 : cs 13 198977142890027143186721 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_2_2 : cs 13 198977142890027143186721 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_3_3 : cs 13 198977142890027143186721 3 0 0 (A 14) [1889217600,7156687904,5009728544] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_4_4 : cs 13 198977142890027143186721 4 0 0 (A 14) [2591231040,2432218176,7225898560,7257353280,7257353280,5642956416,1956064288,1956064288,1956342816,1427680896,7370599456,5223640096,7370599456,6250720288,6250720288,6250720288,6217690144,7291169824,7156687904,1955778592,6250720288,1958440480,7326821920,5812694560,5812694560,2591231040] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_5_5 : cs 13 198977142890027143186721 5 6143 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_6_6 : cs 13 198977142890027143186721 6 6143 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_2_7_7 : cs 13 198977142890027143186721 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_2 : validForS 8 36169948434793600 13 198977142890027143186721 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 6143 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 6143 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977142890027143186721).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_2_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_0_0 : cs 13 198977124558694811715885 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_1_1 : cs 13 198977124558694811715885 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_2_2 : cs 13 198977124558694811715885 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_3_3 : cs 13 198977124558694811715885 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_4_4 : cs 13 198977124558694811715885 4 0 0 (A 14) [7391865408,4170934848,5758298116,2996500032,3610576992,5757782112,7290664512,5820696096,5820696096,4747216416,4747216416,5820696096,5820696096,5757782112,6724823072,3459725920,3673490976,6886305312,5812825632,3673490976,5812825632,4747216416,7225505312,5820696096,5820696096,7391865408,6318385728,5651343392,6724823072,3639637024,5824851040] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_5_5 : cs 13 198977124558694811715885 5 5757 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_6_6 : cs 13 198977124558694811715885 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_3_7_7 : cs 13 198977124558694811715885 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_3 : validForS 8 36169948434793600 13 198977124558694811715885 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5757 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694811715885).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_3_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_0_0 : cs 13 198977160833782030584101 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_1_1 : cs 13 198977160833782030584101 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_2_2 : cs 13 198977160833782030584101 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_3_3 : cs 13 198977160833782030584101 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_4_4 : cs 13 198977160833782030584101 4 0 0 (A 14) [7391865408,5292198976,5292198976,7299589696,5116749376,7299589696,5116749376,2969080896,7328966176,5181761056,7328966176,7328966176,7328966176,5176586272,7291184160,1955778592,2996528160,7291184160,5009794080,7291184160,5009794080,7326821920,3669128736,5279348256,3566366752,7299589696] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_5_5 : cs 13 198977160833782030584101 5 6143 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_6_6 : cs 13 198977160833782030584101 6 6143 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_4_7_7 : cs 13 198977160833782030584101 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_4 : validForS 8 36169948434793600 13 198977160833782030584101 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 6143 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 6143 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977160833782030584101).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_4_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_0_0 : cs 13 198977124558694543265132 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_1_1 : cs 13 198977124558694543265132 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_2_2 : cs 13 198977124558694543265132 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_3_3 : cs 13 198977124558694543265132 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_4_4 : cs 13 198977124558694543265132 4 0 0 (A 14) [5757782112,5757782112,7331039840,4684302432,5185652832,5185652832,4170934848,7291186240,7391865408,7391865408,7391865408,5280009280,926606912,6361353280,5824867360,5824867360,1499130400,4751387680,1499130400,5185891360,7288542752,6211429952,7403883040,5810743840,7403883040,6884223520,7288542752,5824867360,5824867360,5676533792,5676533792,5676533792,4602808352,6750013472,6750013472,5824867360,5676533792,7403883040,5810743840,3639636994,4602808352,6750013472,6750013472] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_5_5 : cs 13 198977124558694543265132 5 6015 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_6_6 : cs 13 198977124558694543265132 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_5_7_7 : cs 13 198977124558694543265132 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_5 : validForS 8 36169948434793600 13 198977124558694543265132 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 6015 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 198977124558694543265132).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_5_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_0_0 : cs 13 199050911816464358182244 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_1_1 : cs 13 199050911816464358182244 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_2_2 : cs 13 199050911816464358182244 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_3_3 : cs 13 199050911816464358182244 3 0 0 (A 14) [6793218592,6793218592] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_4_4 : cs 13 199050911816464358182244 4 1 0 (A 14) [7331039840,7331039840,886245472,886245472,886245472,6257560160,7331039840,4170934848,6217706560,7291186240,7391865408,7391865408,6318385728,7391865408,7331039840,7291186240] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_4_5 : cs 13 199050911816464358182244 4 0 1 (A 14) [2490567712,2490567712,2490567712,5680163872,7284909632,2457423904,2457423904,4602808352,5676533792,6750013472,6750013472,4602808352,5676533792,6750013472,4640107552,4640107552,7284909632,5676533792,5680163872,5676533792,6793218592,5609392672,5676533792,5676533792,2499299872,7284909632,2499299872,2499299872,6793218592,6793218592,1425574432,4640107552,2390299680,5176847392,1425574432,4602808352,5676533792,6750013472,6750013472,6793218592,4640107552,6793218592,6793218592,1425574432,4640107552,2390299680,5176847392,4602808352,5676533792,6750013472,6793218592,4640107552,6793218592] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_5_6 : cs 13 199050911816464358182244 5 895 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_6_7 : cs 13 199050911816464358182244 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_6_7_8 : cs 13 199050911816464358182244 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_6 : validForS 8 36169948434793600 13 199050911816464358182244 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_4_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 895 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_5_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_6_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 199050911816464358182244).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_6_7_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_0_0 : cs 13 161271979707423281958192 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_1_1 : cs 13 161271979707423281958192 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_2_2 : cs 13 161271979707423281958192 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_3_3 : cs 13 161271979707423281958192 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_4_4 : cs 13 161271979707423281958192 4 1 0 (A 14) [6825488000,1356526688,919799904,6825488000,7332588608,7332588608,6886305344,6886305344,7332588608,6825488000,890808384,1964698688] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_4_5 : cs 13 161271979707423281958192 4 0 1 (A 14) [6719951904,4472722464,1784101408,6818516512,6818516512,2421732384,6078757408,6078757408,5640857664,6818516512,6719951904,1989348384,1989348384,5210401824,6719951904,6183611424,6183611424,1450749472,4673661984,5210401824,3061337632,2524122144,6818516512,5210401824,1352184864,5210401824,2962773024] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_5_6 : cs 13 161271979707423281958192 5 5887 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_6_7 : cs 13 161271979707423281958192 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_7_7_8 : cs 13 161271979707423281958192 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_7 : validForS 8 36169948434793600 13 161271979707423281958192 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_4_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5887 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_5_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_6_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 161271979707423281958192).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_7_7_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_0_0 : cs 13 200749076075252151797413 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_1_1 : cs 13 200749076075252151797413 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_2_2 : cs 13 200749076075252151797413 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_3_3 : cs 13 200749076075252151797413 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_4_4 : cs 13 200749076075252151797413 4 0 0 (A 14) [2463854144,2035485856,7328950336,4108019776,4108019776,2035485856,6752111776,993593952,2463854144,853061728,6752111776,6221893184,6760467460,4719799456,6833596960,6902802976,5812849184,6833596960,4640500768,3002742368,5645044768,3144708640,6787460128,4686637600,4755843616,4739123744,4751632992,6833596960,6902802976,5812849184,6903106080,6903106080,6903106080,4755900960,7324497472,6903106080,4755843616,4754928160,6833596960,6902802976,2002324000,2002324000,6821032992,4739123744,6833596960,7328950336,1956187168,5043351104,5645044768,4640500768,6787460128] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_5_5 : cs 13 200749076075252151797413 5 5949 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_6_6 : cs 13 200749076075252151797413 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_8_7_7 : cs 13 200749076075252151797413 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_8 : validForS 8 36169948434793600 13 200749076075252151797413 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5949 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 200749076075252151797413).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_8_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_13_9 : ca 13 49780922576021769175717 (A 14) [7228401184,999770752,878376576,911791232,857442912,857442912,873371332,999213152,744189568,777604224] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_0_0 : cs 13 191341326652370028415523 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_1_1 : cs 13 191341326652370028415523 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_2_2 : cs 13 191341326652370028415523 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_3_3 : cs 13 191341326652370028415523 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_4_4 : cs 13 191341326652370028415523 4 0 0 (A 14) [5828670016,2424008256,2490960960,6249165376,5780827200,5780827200,7357886016,6785371200,3394574432,7357886016,5780827200,7357886016,5613604896,4182544416,6219012640,7184249472,5617395232,5617395232,5617395232,5617395232,2933204512,2933204512,2929146400,5617395232,6789956640,6789956640,5747811360,5747811360,6789956640,6789956640,5613604896,3063497760,2495177760,3568494112,6219012640,2495177760,4105356832,6253216800,4182544416] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_5_5 : cs 13 191341326652370028415523 5 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_6_6 : cs 13 191341326652370028415523 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_10_7_7 : cs 13 191341326652370028415523 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_10 : validForS 8 36169948434793600 13 191341326652370028415523 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 191341326652370028415523).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_10_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_0_0 : cs 13 201044746398853698464419 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_1_1 : cs 13 201044746398853698464419 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_2_2 : cs 13 201044746398853698464419 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_3_3 : cs 13 201044746398853698464419 3 0 0 (A 14) [2608415776] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_4_4 : cs 13 201044746398853698464419 4 1 0 (A 14) [6215625280,7289104960,6215625280,6215625280,6689197152,7289104960,7289104960,7404464192,7404464192,6330984512,7404464192,6330984512,6750013536,7404464192,4218579520,6215625280,7289104960,4218579520,6215625280,7289104960,5676533856,5676533856,6750013536,6750013536] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_4_5 : cs 13 201044746398853698464419 4 0 1 (A 14) [6903105568,6903105568,5829625888,6903105568,5829625888,7251372672,6903105568,5649253920,6722733600,5649253920,7188459168,5649253920,6722733600,6722733600,3645941280,6177892992,6177892992,5649253920,6722733600,3645941280,7251372672,7251372672,5649253920,6722733600,6903071776,6903071776,6903071776,6903071776,5829592096,6903071776,5829592096,6903071776,6330942496,7404422176,5676533856,6750013536,5676533856,6750013536,6330942496,7404422176,5292059200,4719420960,5292059200,4719420960] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_5_6 : cs 13 201044746398853698464419 5 31 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_6_7 : cs 13 201044746398853698464419 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_11_7_8 : cs 13 201044746398853698464419 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_11 : validForS 8 36169948434793600 13 201044746398853698464419 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_4_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 31 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_5_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_6_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746398853698464419).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_11_7_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_0_0 : cs 13 201044746394525176736419 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_1_1 : cs 13 201044746394525176736419 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_2_2 : cs 13 201044746394525176736419 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_3_3 : cs 13 201044746394525176736419 3 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_4_4 : cs 13 201044746394525176736419 4 1 0 (A 14) [5074807360,6148532800,7222012480,7222012480,5074807360,6148532800,7222012480,7404464192,5257259072,6330984512,7404464192,5257259072,6330984512,7404464192,7222012480,5074807360,6148532800,7222012480] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_4_5 : cs 13 201044746394525176736419 4 0 1 (A 14) [5253064736,7400269856,6326790176,7400269856,5114653216,7261858336,6188378656,7261858336,5114653216,5114653216,6188378656,7261858336,7261858336,6188378656,7261858336,5253064736,6326790176,7400269856,7391880224,7391880224,5244675104,5244675104,6318400544,6318400544,7391880224,7391880224,7391880224,5244675104,6318400544,7391880224,5244675104,6318400544,7391880224,5045448224,6119173664,7192653344,7192653344] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_5_6 : cs 13 201044746394525176736419 5 91 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_6_7 : cs 13 201044746394525176736419 6 8191 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_12_7_8 : cs 13 201044746394525176736419 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_12 : validForS 8 36169948434793600 13 201044746394525176736419 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_4_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 91 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_5_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_6_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201044746394525176736419).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_12_7_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_0_0 : cs 13 201339930473604234678563 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_1_1 : cs 13 201339930473604234678563 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_2_2 : cs 13 201339930473604234678563 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_3_3 : cs 13 201339930473604234678563 3 0 0 (A 14) [5580025920,6653505600,5580025920,6653505600,3144451104,3144451104,3144451104,3144451104] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_4_4 : cs 13 201339930473604234678563 4 1 0 (A 14) [813396704,2557792320,2557792320,2557792320,2557792320,7297452640,4200016480,5273741920,6223972960,7297452640,6223972960,7297452640,3631517760,4200016480,4468591744,4200016480,4200016480,5580025920,5580025920,6653505600,6653505600,3631517760,5273741920,5273741920,5273741920,5580025920,5580025920,6653505600,6653505600,3631517760,6223972960,5580025920,6223972960,6653505600,3631517760,7297452640,7297452640] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_4_5 : cs 13 201339930473604234678563 4 0 1 (A 14) [6116534816,6116534816,6116534816,6116534816,6116534816,6116534816,5292221984,6226109984,7299589664,6226109984,7299589664,6226109984,7299589664,6226109984,6226109984,6226109984,1345932416,7299589664,7299589664,7299589664,6226109984,6226109984,7299589664,7299589664,3681190944,3681190944,3681190944,6117041184,6117041184,7190520864,7190520864,3681190944,3681190944,3681190944,6117041184,7190520864,6117041184,7190520864,4218619424,2607588384,2058554882,1991446018,4218619424,3144451104,5580025920,5580025920,3681190944,2058554882,1991446018,2607588384,3681190944,5292221984,2058416642,1991307778,5292221984,5580025920,5580025920,2058416642,1991307778,4218619424,2607588384,2058554882,1991446018,4218619424,3144451104,6653505600,6653505600,3681190944,2058554882,1991446018,2607588384,3681190944,5292221984,2058416642,1991307778,5292221984,6653505600,6653505600,2058416642,1991307778] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_5_6 : cs 13 201339930473604234678563 5 151 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_6_7 : cs 13 201339930473604234678563 6 5631 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_13_7_8 : cs 13 201339930473604234678563 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_13 : validForS 8 36169948434793600 13 201339930473604234678563 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_4_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 151 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_5_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 5631 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_6_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201339930473604234678563).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_13_7_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_13_14 : ca 13 201340038560227089532054 (A 14) [6903104544,6903104544,4541990944,5615716384,6689196064,4541990944,5615716384,6689196064,4218062368,4755899424,5829624864,6903104544,4755899424,5829624864,6903104544,6150629984,7224109664,6150629984,6150629984,7115058854,7224109664,7224109664,6903104004,3125704480,3125704480,3125704480,4199184160,4199184160,4199184160,2418809156,2485917956,2553025796,2418809156,2485917956,2553025796,2418809156,2485917956,2553025796,2418809156,2485917956,2553025796] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_0_0 : cs 13 201340038560227089515734 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_1_1 : cs 13 201340038560227089515734 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_2_2 : cs 13 201340038560227089515734 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_3_3 : cs 13 201340038560227089515734 3 0 0 (A 14) [4074465888,4707339296,5780818976,6787451936,4707339296,5780818976,6787451936,4707339296,4707339296,5780818976,5780818976,6787451936,6787451936,5076904544,4755899424,5829624864,6903104544] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_4_4 : cs 13 201340038560227089515734 4 1 0 (A 14) [6116534880,6116534880,6116534880,6116534880,6116534880,6116534880,6116534880,4074465888,4074465888,4074465888,3969591904,3969591904,3969591904,953485376,3969329760,3969329760,3969329760] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_4_5 : cs 13 201340038560227089515734 4 2 1 (A 14) [5076904544,5076904544,5076904544,5043317344,5043317344,5043317344,1486162976,5043055200,5043055200,5043055200] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_4_6 : cs 13 201340038560227089515734 4 4 3 (A 14) [6903104544,6903104544,4755899424,4755899424,5829624864,5829624864,6903104544,6903104544,6903104544,4755899424,4755899424,4707339296,4707339296,5829624864,5829624864,5780818976,5780818976,6903104544,6903104544,6787451936,6787451936,4707339296,5780818976,6787451936,4707339296,3575121986,3641968706,4707339296,5780818976,3645900866,5780818976,6787451936,6787451936,4707339296,5780818976,6787451936,4707339296,3575121986,3641968706,5780818976,3645900866,6787451936] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_4_7 : cs 13 201340038560227089515734 4 0 7 (A 14) [4755899424,4755899424,4755899424,4755899424,4707339296,4707339296,4707339296,3575121986,3641968706,4707339296,4707339296,3575121986,3641968706,5829624864,5829624864,5829624864,5829624864,5780818976,5780818976,5780818976,3645900866,5780818976,5780818976,3645900866,6903104544,6903104544,6903104544,6903104544,6787451936,6787451936,6787451936,6787451936,6787451936,3969608288,4707339296,3969608288,4707339296,5780818976,3969608288,5780818976,6787451936,6787451936] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_5_8 : cs 13 201340038560227089515734 5 43 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_6_9 : cs 13 201340038560227089515734 6 5503 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_15_7_10 : cs 13 201340038560227089515734 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_15 : validForS 8 36169948434793600 13 201340038560227089515734 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_4_5
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_4_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 43 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_5_8
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 5503 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_6_9
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201340038560227089515734).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_15_7_10
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_13_16 : ca 13 201487612583194368758435 (A 14) [1479871616,940871876,940871876,940871876,940871876,940871876,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_0_0 : cs 13 201487612583194368758411 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_1_1 : cs 13 201487612583194368758411 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_2_2 : cs 13 201487612583194368758411 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_3_3 : cs 13 201487612583194368758411 3 0 0 (A 14) [672716036,672732356,672747716,672747716,672716036,672716036,672716036,672716036,672732356,672732356,672732356,672732356,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,2050436768,1479839936,1479839936,1479839936,1479839936,1479839936,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,2553565376,2553565376,2553565376,2553565376,2553565376,3144869408,3144869408,3144869408,3144869408,4218594848,4218594848,4218594848,4218594848,5292074528,5292074528,5292074528,5292074528,6361622048,6361622048,6361622048,6361622048,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_4_4 : cs 13 201487612583194368758411 4 1 0 (A 14) [672716036,672192836,672716036,672454916,672716036,672716036,672716036,672732356,672747716,672747716,672732356,672471236,672732356,672732356,672732356,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672192836,672716036,672454916,672716036,672716036,672716036,672192836,672192836,672192836,672454916,672716036,672716036,672716036,672454916,672716036,672716036,672454916,672716036,672732356,672471236,672732356,672732356,672732356,672471236,672732356,672732356,672732356,672471236,672732356,672732356,672471236,672732356,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_5_5 : cs 13 201487612583194368758411 5 1 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_6_6 : cs 13 201487612583194368758411 6 5 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_17_7_7 : cs 13 201487612583194368758411 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_17 : validForS 8 36169948434793600 13 201487612583194368758411 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_4_4
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_5_5
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_6_6
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368758411).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_17_7_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_0_0 : cs 13 201487612583194368757835 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_1_1 : cs 13 201487612583194368757835 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_2_2 : cs 13 201487612583194368757835 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_3_3 : cs 13 201487612583194368757835 3 0 0 (A 14) [3396667456,3396667456,3396667456,3396667456,4470392896,5543872576,5543872576,4470392896,5543872576,5543872576,4470392896,5543872576,5543872576,4470392896,5543872576,5543872576,3933878048,5007619808,6081360608,7154840288,3933878048,5007619808,6081360608,7154840288,3933878048,5007619808,6081360608,7154840288,3933878048,5007619808,6081360608,7154840288,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176,3933878048,3933878048,3933878048,3933878048,5007619808,5007619808,5007619808,5007619808,6081360608,6081360608,6081360608,6081360608,7154840288,7154840288,7154840288,7154840288,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176,3361223936,4434965696,5508706496,6582186176] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_4 : cs 13 201487612583194368757835 4 3 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_5 : cs 13 201487612583194368757835 4 1 2 (A 14) [3396945984,3396667456,3396929600,3396667456,3396667456,3396667456,3396945984,3396945984,3396945984,3396929600,3396667456,3396667456,3396667456,3396929600,3396667456,3396667456,3396929600,3396667456,4470392896,4470655040,4470392896,4470392896,4470392896,5543872576,5543872576,5543872576,5543872576,5543872576,5543872576,5543872576,4470655040,4470392896,4470392896,4470392896,5543872576,5543872576,5543872576,5543872576,5543872576,4470655040,4470392896,4470392896,5543872576,5543872576,5543872576,4470655040,4470392896,5543872576] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_6 : cs 13 201487612583194368757835 4 6 1 (A 14) [6580999436,2050405088,2050405088,2050405088,2050405088,1479839936,743970056,811078856,878186696,945033416,1479839936,743970056,811078856,878186696,945033416,1479839936,743970056,811078856,878186696,945033416,1479839936,743970056,811078856,878186696,945033416] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_7 : cs 13 201487612583194368757835 4 2 5 (A 14) [3124130528,783947558,3933878048,710636262,3933878048,710620902,3933878048,710359782,851056358,5007619808,5007619808,706165478,5007619808,706426598,918164198,6081360608,6081360608,6081360608,706441958,985010918,7154840288,7154840288,7154840288,3124130528,783947558,710636262,3933878048,710620902,3933878048,710359782,851056358,5007619808,706165478,5007619808,706426598,918164198,6081360608,6081360608,706441958,985010918,7154840288,7154840288,3124130528,783947558,710636262,710620902,3933878048,710359782,851056358,706165478,5007619808,706426598,918164198,6081360608,706441958,985010918,7154840288,3124130528,783947558,710636262,710620902,710359782,851056358,706165478,706426598,918164198,706441958,985010918] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_8 : cs 13 201487612583194368757835 4 4 3 (A 14) [2553565376,748164356,679039172,3361223936,679023812,3361223936,678762692,3361223936,815273156,4434965696,672471236,4434965696,672732356,4434965696,882380996,5508706496,5508706496,672747716,5508706496,949227716,6582186176,6582186176,6582186176,2553565376,748164356,679039172,679023812,3361223936,678762692,3361223936,815273156,672471236,4434965696,672732356,4434965696,882380996,5508706496,672747716,5508706496,949227716,6582186176,6582186176,2553565376,748164356,679039172,679023812,678762692,3361223936,815273156,672471236,672732356,4434965696,882380996,672747716,5508706496,949227716,6582186176,2553565376,748164356,679039172,679023812,678762692,815273156,672471236,672732356,882380996,672747716,949227716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_9 : cs 13 201487612583194368757835 4 8 7 (A 14) [748164356,3933878048,6617892868,3933878048,6617892868,3933878048,6617892868,815273156,6617876484,3933878048,6617876484,3933878048,6617876484,882380996,6617614340,6617614340,3933878048,6617614340,949227716,5543872516,5543872516,5543872516,748164356,5007619808,5007619808,6617892868,5007619808,6617892868,815273156,5007619808,6617876484,5007619808,6617876484,882380996,6617614340,5007619808,6617614340,949227716,5543872516,5543872516,748164356,6081360608,6081360608,6081360608,6617892868,815273156,6081360608,6081360608,6617876484,882380996,6081360608,6617614340,949227716,5543872516,748164356,7154840288,7154840288,7154840288,815273156,7154840288,7154840288,882380996,7154840288,949227716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_4_10 : cs 13 201487612583194368757835 4 0 15 (A 14) [714690756,3361223936,714675396,3361223936,714414276,3361223936,4434965696,672471236,4434965696,672732356,4434965696,5508706496,5508706496,672747716,5508706496,6582186176,6582186176,6582186176,714690756,714675396,3361223936,714414276,3361223936,672471236,4434965696,672732356,4434965696,5508706496,672747716,5508706496,6582186176,6582186176,714690756,714675396,714414276,3361223936,672471236,672732356,4434965696,672747716,5508706496,6582186176,714690756,714675396,714414276,672471236,672732356,672747716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_5_11 : cs 13 201487612583194368757835 5 1 0 (A 14) [3396945984,3396945984,3396945984,3396929600,3396667456,3396929600,3396929600,3396667456,3396667456,3396945984,3396945984,6045231712,3396945984,3396929600,3396929600,3396667456,3396667456,3396929600,3396667456,4470655040,4470392896,4470655040,4470655040,4470392896,4470392896,5543872576,5543872576,5543872576,5543872576,4470655040,4470655040,4470392896,4470392896,5543872576,5543872576,4470655040,4470392896,5543872576] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_6_12 : cs 13 201487612583194368757835 6 31 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_18_7_13 : cs 13 201487612583194368757835 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_18 : validForS 8 36169948434793600 13 201487612583194368757835 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_5
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_7
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_8
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_9
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_4_10
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_5_11
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 31 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_6_12
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368757835).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_18_7_13
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_0_0 : cs 13 201487612583194368755339 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_1_1 : cs 13 201487612583194368755339 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_2_2 : cs 13 201487612583194368755339 2 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_3_3 : cs 13 201487612583194368755339 3 0 0 (A 14) [4504242240,5577967680,6651447360,4504242240,4504242240,4504242240,4504242240,5577967680,5577967680,5577967680,5577967680,6651447360,6651447360,6651447360,6651447360,1479316736,1479316736,1479316736,1479316736,1479316736,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,2553042176,3626521856,2553042176,3626521856,2553042176,3626521856,2553042176,3626521856,2553042176,3626521856,3144869408,3144869408,3144869408,4218594848,4218594848,4218594848,5292074528,5292074528,5292074528,6361622048,6361622048,6361622048,7368255008,7368255008,7368255008,3144869408,3144869408,3144869408,4218594848,4218594848,4218594848,5292074528,5292074528,5292074528,6361622048,6361622048,6361622048,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_4 : cs 13 201487612583194368755339 4 3 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_5 : cs 13 201487612583194368755339 4 1 2 (A 14) [4504242240,5577967680,6651447360,4504242240,6544493700,4504242240,6544493700,4504242240,5577967680,5577967680,6544493700,5577967680,6651447360,6651447360,6651447360,4504242240,6544493700,4504242240,6544493700,4504242240,6544493700,4504242240,6544493700,4504242240,6544493700,980889248,6544493700,6544493700,4504242240,6544493700,5577967680,5577967680,6544493700,5577967680,5577967680,6544493700,5577967680,6544493700,5577967680,6544493700,6651447360,6651447360,6651447360,6651447360,6651447360,6651447360] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_6 : cs 13 201487612583194368755339 4 6 1 (A 14) [2048307938,2050436768,2048324258,2048339618,2048339618,1981492898,2048307938,1479316736,1479316736,1479316736,1479316736,2048324258,1479316736,1479316736,1479316736,2048339618,1479316736,1479316736,2048339618,1479316736,1981492898] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_7 : cs 13 201487612583194368755339 4 2 5 (A 14) [3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,1857689378,1924798178,3144869408,1991906018,3144869408,2058752738,4218594848,1928992418,4218594848,1996100258,4218594848,2062946978,5292074528,5292074528,2000293538,5292074528,2067140258,6361622048,6361622048,6361622048,2071072418,7368255008,7368255008,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,1857689378,1924798178,1991906018,3144869408,2058752738,4218594848,1928992418,1996100258,4218594848,2062946978,5292074528,2000293538,5292074528,2067140258,6361622048,6361622048,2071072418,7368255008,7368255008,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,1857689378,1924798178,1991906018,2058752738,4218594848,1928992418,1996100258,2062946978,5292074528,2000293538,2067140258,6361622048,2071072418,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_8 : cs 13 201487612583194368755339 4 4 3 (A 14) [2048307938,2553042176,2553042176,2553042176,2553042176,3626521856,3626521856,3626521856,3626521856,2048324258,2553042176,2553042176,2553042176,3626521856,3626521856,3626521856,2048339618,2553042176,2553042176,3626521856,3626521856,2048339618,2553042176,3626521856,1981492898] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_9 : cs 13 201487612583194368755339 4 8 7 (A 14) [3144869408,1857689378,1924798178,3144869408,1991906018,3144869408,2058752738,3144869408,1857689378,1924798178,1991906018,3144869408,2058752738,3144869408,1857689378,1924798178,1991906018,2058752738,4218594848,1928992418,4218594848,1996100258,4218594848,2062946978,4218594848,1928992418,1996100258,4218594848,2062946978,4218594848,1928992418,1996100258,2062946978,5292074528,5292074528,2000293538,5292074528,2067140258,5292074528,2000293538,5292074528,2067140258,5292074528,2000293538,2067140258,6361622048,6361622048,6361622048,2071072418,6361622048,6361622048,2071072418,6361622048,2071072418,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_4_10 : cs 13 201487612583194368755339 4 0 15 (A 14) [1857689378,1924798178,3144869408,1991906018,3144869408,2058752738,1857689378,1924798178,1991906018,3144869408,2058752738,1857689378,1924798178,1991906018,2058752738,1928992418,4218594848,1996100258,4218594848,2062946978,1928992418,1996100258,4218594848,2062946978,1928992418,1996100258,2062946978,5292074528,2000293538,5292074528,2067140258,2000293538,5292074528,2067140258,2000293538,2067140258,6361622048,6361622048,2071072418,6361622048,2071072418,2071072418,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_5_11 : cs 13 201487612583194368755339 5 5 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_6_12 : cs 13 201487612583194368755339 6 5 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_19_7_13 : cs 13 201487612583194368755339 7 8191 0 (A 14) [] = true := by decide +kernel
private theorem v_13_19 : validForS 8 36169948434793600 13 201487612583194368755339 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_3_3
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_5
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_7
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_8
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_9
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_4_10
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_5_11
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_6_12
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487612583194368755339).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 8191 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_19_7_13
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_0_0 : cs 13 201487648612060109297325 0 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_1_1 : cs 13 201487648612060109297325 1 0 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_2_2 : cs 13 201487648612060109297325 2 0 0 (A 14) [997386848,997386848,997386848,997386848,997386848,997386848,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_3_3 : cs 13 201487648612060109297325 3 1 0 (A 14) [444018338,997386848,448212578,997386848,452405858,997386848,456583778,997386848,460515938,997386848,460515938,444018338,444018338,444018338,444018338,444018338,448212578,997386848,452405858,997386848,456583778,997386848,460515938,997386848,460515938,448212578,452405858,997386848,456583778,997386848,460515938,997386848,460515938,448212578,452405858,456583778,997386848,460515938,997386848,460515938,448212578,452405858,456583778,460515938,997386848,460515938,448212578,452405858,456583778,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_3_4 : cs 13 201487648612060109297325 3 2 1 (A 14) [2071128608,7154832098,2071128608,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,4218594848,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,5292074528,5292074528,5292074528,7368215138,5292074528,6361582178,6361622048,6361622048,6361622048,6361622048,5292034658,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_3_5 : cs 13 201487648612060109297325 3 4 3 (A 14) [7154832098,2071128608,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,7154832098,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,7154832098,7221940898,7289048738,2071128608,7355895458,2071128608,6349262498,7154832098,7221940898,7289048738,7355895458,2071128608,6349262498,7154832098,7221940898,7289048738,7355895458,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_3_6 : cs 13 201487648612060109297325 3 8 7 (A 14) [3144869408,7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,4218594848,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,5292074528,5292074528,5292074528,7368215138,5292074528,6361582178,6361622048,6361622048,6361622048,6361622048,5292034658,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_3_7 : cs 13 201487648612060109297325 3 0 15 (A 14) [7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,6361622048,6361622048,6361622048,5292034658,7368255008,7368255008,7368255008,7226135138,7293242978,3144869408,7360089698,3144869408,6353456738,7297436258,4218594848,7364282978,4218594848,6357650018,5292074528,7368215138,5292074528,6361582178,6361622048,6361622048,5292034658,7368255008,7368255008,7226135138,7293242978,7360089698,3144869408,6353456738,7297436258,7364282978,4218594848,6357650018,7368215138,5292074528,6361582178,6361622048,5292034658,7368255008,7226135138,7293242978,7360089698,6353456738,7297436258,7364282978,6357650018,7368215138,6361582178,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_8 : cs 13 201487648612060109297325 4 3 0 (A 14) [444018338,175862498,444018338,242971298,444018338,310079138,444018338,377171618,444018338,444018338,448212578,997386848,452405858,997386848,456583778,997386848,460515938,997386848,460515938,448212578,247165538,448212578,314273378,448212578,381365858,448212578,448212578,452405858,997386848,456583778,997386848,460515938,997386848,460515938,452405858,318466658,452405858,385559138,452405858,452405858,456583778,997386848,460515938,997386848,460515938,456583778,389737058,456583778,456583778,460515938,997386848,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_9 : cs 13 201487648612060109297325 4 5 2 (A 14) [175862498,444018338,242971298,444018338,310079138,444018338,377171618,444018338,444018338,175862498,175862498,175862498,175862498,242971298,444018338,310079138,444018338,377171618,444018338,444018338,242971298,310079138,444018338,377171618,444018338,444018338,242971298,310079138,377171618,444018338,444018338,242971298,310079138,377171618,444018338] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_10 : cs 13 201487648612060109297325 4 9 6 (A 14) [448212578,247165538,448212578,314273378,448212578,381365858,448212578,448212578,452405858,997386848,456583778,997386848,460515938,997386848,460515938,452405858,318466658,452405858,385559138,452405858,452405858,456583778,997386848,460515938,997386848,460515938,456583778,389737058,456583778,456583778,460515938,997386848,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_11 : cs 13 201487648612060109297325 4 1 14 (A 14) [247165538,448212578,314273378,448212578,381365858,448212578,448212578,452405858,318466658,452405858,385559138,452405858,452405858,456583778,997386848,460515938,997386848,460515938,456583778,389737058,456583778,456583778,460515938,997386848,460515938,460515938,460515938,460515938,247165538,314273378,448212578,381365858,448212578,448212578,318466658,452405858,385559138,452405858,452405858,456583778,389737058,456583778,456583778,460515938,997386848,460515938,460515938,460515938,460515938,247165538,314273378,381365858,448212578,448212578,318466658,385559138,452405858,452405858,389737058,456583778,456583778,460515938,460515938,460515938,247165538,314273378,381365858,448212578,318466658,385559138,452405858,389737058,456583778,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_12 : cs 13 201487648612060109297325 4 6 1 (A 14) [7154832098,2071128608,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,7154832098,4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7289048738,2071128608,7355895458,2071128608,6349262498,7289048738,6342995618,7289048738,7349628578,7355895458,2071128608,6349262498,7355895458,7282781858,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_13 : cs 13 201487648612060109297325 4 10 5 (A 14) [3144869408,7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,4218594848,5292074528,6361622048,7368255008,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,6361622048,6361622048,6361622048,5292034658,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_14 : cs 13 201487648612060109297325 4 2 13 (A 14) [7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7293242978,3144869408,7360089698,3144869408,6353456738,7293242978,6343011938,7293242978,7349644898,7360089698,3144869408,6353456738,7360089698,7282798178,6353456738,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,7297436258,4218594848,7364282978,4218594848,6357650018,7297436258,6343027298,7297436258,7349660258,7364282978,4218594848,6357650018,7364282978,7282813538,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,5292074528,6361582178,7368215138,5292074528,6361582178,7368215138,7215721058,6361582178,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,5292034658,6361622048,5292034658,5292034658,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_15 : cs 13 201487648612060109297325 4 12 3 (A 14) [7154832098,4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7289048738,2071128608,7355895458,2071128608,6349262498,7289048738,6342995618,7289048738,7349628578,7355895458,2071128608,6349262498,7355895458,7282781858,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_16 : cs 13 201487648612060109297325 4 4 11 (A 14) [4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7289048738,2071128608,7355895458,2071128608,6349262498,7289048738,6342995618,7289048738,7349628578,7355895458,2071128608,6349262498,7355895458,7282781858,6349262498,4194989858,5268731618,7154832098,6342472418,7154832098,7349105378,5268993698,7221940898,6342734498,7221940898,7349367458,7289048738,6342995618,7289048738,7349628578,7355895458,2071128608,6349262498,7355895458,7282781858,6349262498,4194989858,5268731618,6342472418,7154832098,7349105378,5268993698,6342734498,7221940898,7349367458,6342995618,7289048738,7349628578,7355895458,7282781858,6349262498,4194989858,5268731618,6342472418,7349105378,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_17 : cs 13 201487648612060109297325 4 8 7 (A 14) [7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7293242978,3144869408,7360089698,3144869408,6353456738,7293242978,6343011938,7293242978,7349644898,7360089698,3144869408,6353456738,7360089698,7282798178,6353456738,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,7297436258,4218594848,7364282978,4218594848,6357650018,7297436258,6343027298,7297436258,7349660258,7364282978,4218594848,6357650018,7364282978,7282813538,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,5292074528,6361582178,7368215138,5292074528,6361582178,7368215138,7215721058,6361582178,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,5292034658,6361622048,5292034658,5292034658,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_18 : cs 13 201487648612060109297325 4 16 15 (A 14) [7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7293242978,3144869408,7360089698,3144869408,6353456738,7293242978,6343011938,7293242978,7349644898,7360089698,3144869408,6353456738,7360089698,7282798178,6353456738,5269010018,7226135138,6342750818,7226135138,7349383778,7293242978,6343011938,7293242978,7349644898,7360089698,3144869408,6353456738,7360089698,7282798178,6353456738,5269010018,6342750818,7226135138,7349383778,6343011938,7293242978,7349644898,7360089698,7282798178,6353456738,5269010018,6342750818,7349383778,6343011938,7349644898,7282798178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_4_19 : cs 13 201487648612060109297325 4 0 31 (A 14) [7297436258,4218594848,7364282978,4218594848,6357650018,7297436258,6343027298,7297436258,7349660258,7364282978,4218594848,6357650018,7364282978,7282813538,6357650018,5292074528,7368215138,5292074528,6361582178,7368215138,5292074528,6361582178,7368215138,7215721058,6361582178,6361622048,6361622048,5292034658,6361622048,5292034658,5292034658,7368255008,7368255008,7368255008,7297436258,6343027298,7297436258,7349660258,7364282978,4218594848,6357650018,7364282978,7282813538,6357650018,7368215138,5292074528,6361582178,7368215138,7215721058,6361582178,6361622048,5292034658,5292034658,7368255008,6343027298,7297436258,7349660258,7364282978,7282813538,6357650018,7368215138,7215721058,6361582178,5292034658,6343027298,7349660258,7282813538,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_20 : cs 13 201487648612060109297325 5 7 0 (A 14) [6045231714,6045216354,6044955234,4971214434,4971215458,6112340578,6179449442,6246558306,6313667170,6112325218,6112064098,5038323298,5038324322,6179434082,6246542946,6313651810,6179172962,5105432162,5105433186,6246281826,6313390690,5172541026,5172542050,5239649890,5239650914] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_21 : cs 13 201487648612060109297325 5 3 4 (A 14) [247165538,314273378,381365858,448212578,318466658,385559138,452405858,389737058,456583778,460515938,247165538,314273378,381365858,448212578,247165538,247165538,247165538,314273378,381365858,448212578,314273378,314273378,381365858,448212578,381365858,448212578,318466658,385559138,452405858,389737058,456583778,460515938,318466658,385559138,452405858,318466658,318466658,385559138,452405858,385559138,452405858,389737058,456583778,460515938,389737058,456583778,389737058,456583778,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_22 : cs 13 201487648612060109297325 5 5 2 (A 14) [6116534882,6183643746,6250752610,6317861474,6116519522,6116258402,5042517602,5042518626,6183628386,6250737250,6317846114,6183367266,5109626466,5109627490,6250476130,6317584994,5176735330,5176736354,5243844194,5243845218,6187838050,6254946914,6322055778,6259141218,6326250082,6330444386,6187822690,6254931554,6322040418,6187561570,5113820770,5113821794,6254670434,6321779298,5180929634,5180930658,5248038498,5248039522,6259125858,6326234722,6258864738,6325973602,5185123938,5185124962,5252232802,5252233826,6330429026,6330167906,5256427106,5256428130] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_23 : cs 13 201487648612060109297325 5 9 6 (A 14) [247165538,314273378,381365858,448212578,247165538,247165538,247165538,314273378,381365858,448212578,314273378,314273378,381365858,448212578,381365858,448212578,318466658,385559138,452405858,389737058,456583778,460515938,318466658,385559138,452405858,318466658,318466658,385559138,452405858,385559138,452405858,389737058,456583778,460515938,389737058,456583778,389737058,456583778,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_24 : cs 13 201487648612060109297325 5 17 14 (A 14) [247165538,247165538,247165538,314273378,381365858,448212578,314273378,314273378,381365858,448212578,381365858,448212578,247165538,247165538,314273378,314273378,381365858,448212578,381365858,448212578,247165538,314273378,381365858,448212578] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_25 : cs 13 201487648612060109297325 5 1 30 (A 14) [318466658,385559138,452405858,318466658,318466658,385559138,452405858,385559138,452405858,389737058,456583778,460515938,389737058,456583778,389737058,456583778,460515938,460515938,318466658,318466658,385559138,452405858,385559138,452405858,389737058,456583778,389737058,456583778,460515938,460515938,318466658,385559138,452405858,389737058,456583778,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_26 : cs 13 201487648612060109297325 5 6 1 (A 14) [4194989858,5268731618,6342472418,7349105378,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858,4194989858,5268731618,6342472418,7349105378,4194989858,4194989858,4194989858,5268731618,6342472418,7349105378,5268731618,5268731618,6342472418,7349105378,6342472418,7349105378,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858,5268993698,6342734498,7349367458,5268993698,5268993698,6342734498,7349367458,6342734498,7349367458,6342995618,7349628578,7282781858,6342995618,7349628578,6342995618,7349628578,7282781858,7282781858] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_27 : cs 13 201487648612060109297325 5 10 5 (A 14) [5269010018,6342750818,7349383778,6343011938,7349644898,7282798178,6343027298,7349660258,7282813538,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_28 : cs 13 201487648612060109297325 5 18 13 (A 14) [5269010018,6342750818,7349383778,6343011938,7349644898,7282798178,5269010018,6342750818,7349383778,5269010018,5269010018,6342750818,7349383778,6342750818,7349383778,6343011938,7349644898,7282798178,6343011938,7349644898,6343011938,7349644898,7282798178,7282798178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_29 : cs 13 201487648612060109297325 5 2 29 (A 14) [6343027298,7349660258,7282813538,6343027298,7349660258,7282813538,6343027298,7349660258,6343027298,7349660258,7282813538,7282813538,7215721058,7215721058,7215721058,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_30 : cs 13 201487648612060109297325 5 12 3 (A 14) [4194989858,5268731618,6342472418,7349105378,4194989858,4194989858,4194989858,5268731618,6342472418,7349105378,5268731618,5268731618,6342472418,7349105378,6342472418,7349105378,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858,5268993698,6342734498,7349367458,5268993698,5268993698,6342734498,7349367458,6342734498,7349367458,6342995618,7349628578,7282781858,6342995618,7349628578,6342995618,7349628578,7282781858,7282781858] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_31 : cs 13 201487648612060109297325 5 20 11 (A 14) [4194989858,4194989858,4194989858,5268731618,6342472418,7349105378,5268731618,5268731618,6342472418,7349105378,6342472418,7349105378,4194989858,4194989858,5268731618,5268731618,6342472418,7349105378,6342472418,7349105378,4194989858,5268731618,6342472418,7349105378] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_32 : cs 13 201487648612060109297325 5 4 27 (A 14) [5268993698,6342734498,7349367458,5268993698,5268993698,6342734498,7349367458,6342734498,7349367458,6342995618,7349628578,7282781858,6342995618,7349628578,6342995618,7349628578,7282781858,7282781858,5268993698,5268993698,6342734498,7349367458,6342734498,7349367458,6342995618,7349628578,6342995618,7349628578,7282781858,7282781858,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_33 : cs 13 201487648612060109297325 5 24 7 (A 14) [5269010018,6342750818,7349383778,6343011938,7349644898,7282798178,5269010018,6342750818,7349383778,5269010018,5269010018,6342750818,7349383778,6342750818,7349383778,6343011938,7349644898,7282798178,6343011938,7349644898,6343011938,7349644898,7282798178,7282798178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_34 : cs 13 201487648612060109297325 5 8 23 (A 14) [6343027298,7349660258,7282813538,6343027298,7349660258,7282813538,6343027298,7349660258,6343027298,7349660258,7282813538,7282813538,7215721058,7215721058,7215721058,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_35 : cs 13 201487648612060109297325 5 16 15 (A 14) [5269010018,6342750818,7349383778,5269010018,5269010018,6342750818,7349383778,6342750818,7349383778,6343011938,7349644898,7282798178,6343011938,7349644898,6343011938,7349644898,7282798178,7282798178,5269010018,5269010018,6342750818,7349383778,6342750818,7349383778,6343011938,7349644898,6343011938,7349644898,7282798178,7282798178,5269010018,6342750818,7349383778,6343011938,7349644898,7282798178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_36 : cs 13 201487648612060109297325 5 32 31 (A 14) [6343027298,7349660258,7282813538,6343027298,7349660258,6343027298,7349660258,7282813538,7282813538,7215721058,7215721058,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_5_37 : cs 13 201487648612060109297325 5 0 63 (A 14) [6343027298,7349660258,6343027298,7349660258,7282813538,7282813538,7215721058,7215721058,6343027298,7349660258,7282813538,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_38 : cs 13 201487648612060109297325 6 3 0 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_39 : cs 13 201487648612060109297325 6 5 2 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_40 : cs 13 201487648612060109297325 6 1 6 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_41 : cs 13 201487648612060109297325 6 2 1 (A 14) [7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_42 : cs 13 201487648612060109297325 6 4 3 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_43 : cs 13 201487648612060109297325 6 8 7 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_6_44 : cs 13 201487648612060109297325 6 0 15 (A 14) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_13_20_7_45 : cs 13 201487648612060109297325 7 5461 0 (A 14) [7952596333999228929] = true := by decide +kernel
private theorem v_13_20 : validForS 8 36169948434793600 13 201487648612060109297325 (A 14) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 13, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 13, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_0_0
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_1_1
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_2_2
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_3_5
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_3_6
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_3_7
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_8
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_9
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_10
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_11
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_12
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_13
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_14
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_15
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_16
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_17
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_18
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_4_19
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 3 ||| (1 <<< 2) = 7) (by decide : 0 ||| (1 <<< 2) = 4) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_20
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_21
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_22
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_23
          · refine sb 4 (by decide) (by decide : 1 ||| (1 <<< 4) = 17) (by decide : 14 ||| (1 <<< 4) = 30) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_24
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_25
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_26
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_27
          · refine sb 4 (by decide) (by decide : 2 ||| (1 <<< 4) = 18) (by decide : 13 ||| (1 <<< 4) = 29) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_28
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_29
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_30
          · refine sb 4 (by decide) (by decide : 4 ||| (1 <<< 4) = 20) (by decide : 11 ||| (1 <<< 4) = 27) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_31
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_32
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 8 ||| (1 <<< 4) = 24) (by decide : 7 ||| (1 <<< 4) = 23) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_33
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_34
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_35
            · refine sb 5 (by decide) (by decide : 0 ||| (1 <<< 5) = 32) (by decide : 31 ||| (1 <<< 5) = 63) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_36
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_5_37
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_38
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_39
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_40
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_41
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_42
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_43
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_6_44
  · have hme : (List.range 13).foldr (fun u acc => if popcount 13 ((adjsOf 13 201487648612060109297325).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 5461 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_13_20_7_45
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_0_0 : cs 14 1650687462877484540876904109 0 0 0 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_1_1 : cs 14 1650687462877484540876904109 1 0 0 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_2_2 : cs 14 1650687462877484540876904109 2 0 0 (A 15) [997386848,2643790912,3717531712,4791257152,5864736832,6934284352,7940917312,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_3 : cs 14 1650687462877484540876904109 3 1 0 (A 15) [1570049152,997386848,1570049152,997386848,1570049152,997386848,1570049152,997386848,1570049152,997386848,1570049152,997386848,2643790912,3717531712,4791257152,5864736832,6934284352,7940917312,2643790912,997386848,2643790912,997386848,2643790912,997386848,2643790912,997386848,2643790912,997386848,3717531712,3717531712,997386848,3717531712,997386848,3717531712,997386848,3717531712,997386848,4791257152,4791257152,4791257152,997386848,4791257152,997386848,4791257152,997386848,5864736832,5864736832,5864736832,5864736832,997386848,5864736832,997386848,6934284352,6934284352,6934284352,6934284352,6934284352,997386848,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_4 : cs 14 1650687462877484540876904109 3 2 1 (A 15) [2071128608,1570049152,2071128608,1570049152,2071128608,1570049152,2071128608,1570049152,2071128608,1570049152,2071128608,3144869408,4218594848,5292074528,6361622048,7368255008,3144869408,1570049152,3144869408,1570049152,3144869408,1570049152,3144869408,1570049152,3144869408,4218594848,4218594848,1570049152,4218594848,1570049152,4218594848,1570049152,4218594848,5292074528,5292074528,5292074528,1570049152,5292074528,1570049152,5292074528,6361622048,6361622048,6361622048,6361622048,1570049152,6361622048,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_5 : cs 14 1650687462877484540876904109 3 4 3 (A 15) [2643790912,2071128608,2643790912,2071128608,2643790912,2071128608,2643790912,2071128608,2643790912,2071128608,3717531712,3717531712,2071128608,3717531712,2071128608,3717531712,2071128608,3717531712,2071128608,4791257152,4791257152,4791257152,2071128608,4791257152,2071128608,4791257152,2071128608,5864736832,5864736832,5864736832,5864736832,2071128608,5864736832,2071128608,6934284352,6934284352,6934284352,6934284352,6934284352,2071128608,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_6 : cs 14 1650687462877484540876904109 3 8 7 (A 15) [3144869408,2643790912,3144869408,2643790912,3144869408,2643790912,3144869408,2643790912,3144869408,4218594848,4218594848,2643790912,4218594848,2643790912,4218594848,2643790912,4218594848,5292074528,5292074528,5292074528,2643790912,5292074528,2643790912,5292074528,6361622048,6361622048,6361622048,6361622048,2643790912,6361622048,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_7 : cs 14 1650687462877484540876904109 3 16 15 (A 15) [3717531712,3144869408,3717531712,3144869408,3717531712,3144869408,3717531712,3144869408,4791257152,4791257152,3144869408,4791257152,3144869408,4791257152,3144869408,5864736832,5864736832,5864736832,3144869408,5864736832,3144869408,6934284352,6934284352,6934284352,6934284352,3144869408,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_3_8 : cs 14 1650687462877484540876904109 3 0 31 (A 15) [4218594848,3717531712,4218594848,3717531712,4218594848,3717531712,4218594848,5292074528,5292074528,3717531712,5292074528,3717531712,5292074528,6361622048,6361622048,6361622048,3717531712,6361622048,7368255008,7368255008,7368255008,7368255008,4791257152,4218594848,4791257152,4218594848,4791257152,4218594848,5292074528,4791257152,5292074528,4791257152,5292074528,6361622048,6361622048,4791257152,6361622048,7368255008,7368255008,7368255008,5864736832,5864736832,4218594848,5864736832,4218594848,5864736832,5292074528,5864736832,5292074528,6361622048,5864736832,6361622048,7368255008,7368255008,6934284352,6934284352,6934284352,4218594848,6934284352,6934284352,5292074528,6934284352,6361622048,7368255008,7940917312,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_9 : cs 14 1650687462877484540876904109 4 3 0 (A 15) [444018338,1570049152,444018338,1570049152,444018338,1570049152,444018338,1570049152,444018338,1570049152,444018338,448212578,997386848,452405858,997386848,456583778,997386848,460515938,997386848,460515938,997386848,448212578,1570049152,448212578,1570049152,448212578,1570049152,448212578,1570049152,448212578,452405858,997386848,456583778,997386848,460515938,997386848,460515938,997386848,452405858,1570049152,452405858,1570049152,452405858,1570049152,452405858,456583778,997386848,460515938,997386848,460515938,997386848,456583778,1570049152,456583778,1570049152,456583778,460515938,997386848,460515938,997386848,460515938,1570049152,460515938,460515938,997386848,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_10 : cs 14 1650687462877484540876904109 4 5 2 (A 15) [2643790912,444018338,2643790912,444018338,2643790912,444018338,2643790912,444018338,2643790912,444018338,3717531712,4791257152,5864736832,6934284352,7940917312,3717531712,444018338,3717531712,444018338,3717531712,444018338,3717531712,444018338,4791257152,4791257152,444018338,4791257152,444018338,4791257152,444018338,5864736832,5864736832,5864736832,444018338,5864736832,444018338,6934284352,6934284352,6934284352,6934284352,444018338,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_11 : cs 14 1650687462877484540876904109 4 9 6 (A 15) [448212578,2643790912,448212578,2643790912,448212578,2643790912,448212578,2643790912,448212578,452405858,997386848,456583778,997386848,460515938,997386848,460515938,997386848,452405858,2643790912,452405858,2643790912,452405858,2643790912,452405858,456583778,997386848,460515938,997386848,460515938,997386848,456583778,2643790912,456583778,2643790912,456583778,460515938,997386848,460515938,997386848,460515938,2643790912,460515938,460515938,997386848,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_12 : cs 14 1650687462877484540876904109 4 17 14 (A 15) [3717531712,448212578,3717531712,448212578,3717531712,448212578,3717531712,448212578,4791257152,4791257152,448212578,4791257152,448212578,4791257152,448212578,5864736832,5864736832,5864736832,448212578,5864736832,448212578,6934284352,6934284352,6934284352,6934284352,448212578,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_13 : cs 14 1650687462877484540876904109 4 1 30 (A 15) [452405858,3717531712,452405858,3717531712,452405858,3717531712,452405858,456583778,997386848,460515938,997386848,460515938,997386848,456583778,3717531712,456583778,3717531712,456583778,460515938,997386848,460515938,997386848,460515938,3717531712,460515938,460515938,997386848,460515938,4791257152,452405858,4791257152,452405858,4791257152,452405858,456583778,4791257152,456583778,4791257152,456583778,460515938,997386848,460515938,997386848,460515938,4791257152,460515938,460515938,997386848,460515938,5864736832,5864736832,452405858,5864736832,452405858,5864736832,456583778,5864736832,456583778,460515938,5864736832,460515938,460515938,997386848,460515938,6934284352,6934284352,6934284352,452405858,6934284352,6934284352,456583778,6934284352,460515938,460515938,7940917312,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_14 : cs 14 1650687462877484540876904109 4 6 1 (A 15) [7154832098,2071128608,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7154832098,1570049152,7154832098,1570049152,7154832098,1570049152,7154832098,1570049152,7154832098,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7221940898,1570049152,7221940898,1570049152,7221940898,1570049152,7221940898,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7289048738,1570049152,7289048738,1570049152,7289048738,7355895458,2071128608,6349262498,2071128608,7355895458,1570049152,7355895458,6349262498,2071128608,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_15 : cs 14 1650687462877484540876904109 4 10 5 (A 15) [3144869408,7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,4218594848,5292074528,6361622048,7368255008,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,6361622048,6361622048,6361622048,5292034658,6361622048,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_16 : cs 14 1650687462877484540876904109 4 18 13 (A 15) [7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,7226135138,1570049152,7226135138,1570049152,7226135138,1570049152,7226135138,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,7293242978,1570049152,7293242978,1570049152,7293242978,7360089698,3144869408,6353456738,3144869408,7360089698,1570049152,7360089698,6353456738,3144869408,6353456738] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_17 : cs 14 1650687462877484540876904109 4 2 29 (A 15) [4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,7297436258,1570049152,7297436258,1570049152,7297436258,7364282978,4218594848,6357650018,4218594848,7364282978,1570049152,7364282978,6357650018,4218594848,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,1570049152,7368215138,6361582178,5292074528,6361582178,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,5292034658,6361622048,5292034658,6361622048,5292034658,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_18 : cs 14 1650687462877484540876904109 4 12 3 (A 15) [7154832098,2643790912,7154832098,2643790912,7154832098,2643790912,7154832098,2643790912,7154832098,7221940898,2071128608,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7221940898,2643790912,7221940898,2643790912,7221940898,2643790912,7221940898,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7289048738,2643790912,7289048738,2643790912,7289048738,7355895458,2071128608,6349262498,2071128608,7355895458,2643790912,7355895458,6349262498,2071128608,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_19 : cs 14 1650687462877484540876904109 4 20 11 (A 15) [3717531712,7154832098,3717531712,7154832098,3717531712,7154832098,3717531712,7154832098,4791257152,4791257152,7154832098,4791257152,7154832098,4791257152,7154832098,5864736832,5864736832,5864736832,7154832098,5864736832,7154832098,6934284352,6934284352,6934284352,6934284352,7154832098,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_20 : cs 14 1650687462877484540876904109 4 4 27 (A 15) [7221940898,3717531712,7221940898,3717531712,7221940898,3717531712,7221940898,7289048738,2071128608,7355895458,2071128608,6349262498,2071128608,7289048738,3717531712,7289048738,3717531712,7289048738,7355895458,2071128608,6349262498,2071128608,7355895458,3717531712,7355895458,6349262498,2071128608,6349262498,4791257152,7221940898,4791257152,7221940898,4791257152,7221940898,7289048738,4791257152,7289048738,4791257152,7289048738,7355895458,2071128608,6349262498,2071128608,7355895458,4791257152,7355895458,6349262498,2071128608,6349262498,5864736832,5864736832,7221940898,5864736832,7221940898,5864736832,7289048738,5864736832,7289048738,7355895458,5864736832,7355895458,6349262498,2071128608,6349262498,6934284352,6934284352,6934284352,7221940898,6934284352,6934284352,7289048738,6934284352,7355895458,6349262498,7940917312,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_21 : cs 14 1650687462877484540876904109 4 24 7 (A 15) [7226135138,3144869408,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,7226135138,2643790912,7226135138,2643790912,7226135138,2643790912,7226135138,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,7293242978,2643790912,7293242978,2643790912,7293242978,7360089698,3144869408,6353456738,3144869408,7360089698,2643790912,7360089698,6353456738,3144869408,6353456738] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_22 : cs 14 1650687462877484540876904109 4 8 23 (A 15) [4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,7297436258,2643790912,7297436258,2643790912,7297436258,7364282978,4218594848,6357650018,4218594848,7364282978,2643790912,7364282978,6357650018,4218594848,6357650018,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,2643790912,7368215138,6361582178,5292074528,6361582178,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,6361622048,5292034658,6361622048,6361622048,5292034658,6361622048,5292034658,6361622048,5292034658,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_23 : cs 14 1650687462877484540876904109 4 16 15 (A 15) [7226135138,3717531712,7226135138,3717531712,7226135138,3717531712,7226135138,7293242978,3144869408,7360089698,3144869408,6353456738,3144869408,7293242978,3717531712,7293242978,3717531712,7293242978,7360089698,3144869408,6353456738,3144869408,7360089698,3717531712,7360089698,6353456738,3144869408,6353456738,4791257152,7226135138,4791257152,7226135138,4791257152,7226135138,7293242978,4791257152,7293242978,4791257152,7293242978,7360089698,3144869408,6353456738,3144869408,7360089698,4791257152,7360089698,6353456738,3144869408,6353456738,5864736832,5864736832,7226135138,5864736832,7226135138,5864736832,7293242978,5864736832,7293242978,7360089698,5864736832,7360089698,6353456738,3144869408,6353456738,6934284352,6934284352,6934284352,7226135138,6934284352,6934284352,7293242978,6934284352,7360089698,6353456738,7940917312,7940917312,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_24 : cs 14 1650687462877484540876904109 4 32 31 (A 15) [7297436258,4218594848,7364282978,4218594848,6357650018,4218594848,7297436258,3717531712,7297436258,3717531712,7297436258,7364282978,4218594848,6357650018,4218594848,7364282978,3717531712,7364282978,6357650018,4218594848,6357650018,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,5292074528,6361582178,5292074528,7368215138,3717531712,7368215138,6361582178,5292074528,6361582178,6361622048,6361622048,5292034658,6361622048,6361622048,5292034658,6361622048,5292034658,6361622048,5292034658,7368255008,7368255008,7368255008,7368255008,7368255008,7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_4_25 : cs 14 1650687462877484540876904109 4 0 63 (A 15) [7297436258,4791257152,7297436258,4791257152,7297436258,7364282978,4218594848,6357650018,4218594848,7364282978,4791257152,7364282978,6357650018,4218594848,6357650018,7368215138,5292074528,6361582178,5292074528,7368215138,4791257152,7368215138,6361582178,5292074528,6361582178,6361622048,5292034658,6361622048,5292034658,6361622048,5292034658,7368255008,7368255008,7368255008,5864736832,7297436258,5864736832,7297436258,7364282978,5864736832,7364282978,6357650018,4218594848,6357650018,7368215138,5864736832,7368215138,6361582178,5292074528,6361582178,5292034658,6361622048,5292034658,7368255008,6934284352,6934284352,7297436258,6934284352,7364282978,6357650018,6934284352,7368215138,6361582178,5292034658,7940917312,7940917312,7940917312,7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_26 : cs 14 1650687462877484540876904109 5 7 0 (A 15) [6045231714,444018338,6045216354,444018338,6044955234,444018338,4971214434,444018338,4971215458,444018338,6112340578,6179449442,6246558306,6313667170,6380776034,6112325218,444018338,6112064098,444018338,5038323298,444018338,5038324322,444018338,6179434082,6246542946,6313651810,6380760674,6179172962,444018338,5105432162,444018338,5105433186,444018338,6246281826,6313390690,6380499554,5172541026,444018338,5172542050,444018338,5239649890,5306758754,5239650914,444018338,5306759778] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_27 : cs 14 1650687462877484540876904109 5 11 4 (A 15) [448212578,247165538,448212578,314273378,448212578,381365858,448212578,448212578,448212578,452405858,456583778,460515938,460515938,452405858,318466658,452405858,385559138,452405858,452405858,452405858,456583778,460515938,460515938,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_28 : cs 14 1650687462877484540876904109 5 19 12 (A 15) [247165538,448212578,314273378,448212578,381365858,448212578,448212578,448212578,247165538,247165538,247165538,247165538,314273378,448212578,381365858,448212578,448212578,448212578,314273378,314273378,314273378,381365858,448212578,448212578,448212578,381365858,381365858,448212578,448212578,448212578] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_29 : cs 14 1650687462877484540876904109 5 3 28 (A 15) [452405858,318466658,452405858,385559138,452405858,452405858,452405858,456583778,460515938,460515938,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,318466658,452405858,385559138,452405858,452405858,452405858,318466658,318466658,318466658,385559138,452405858,452405858,452405858,385559138,385559138,452405858,452405858,452405858,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,389737058,456583778,456583778,456583778,389737058,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_30 : cs 14 1650687462877484540876904109 5 13 2 (A 15) [6116534882,6183643746,6250752610,6317861474,6384970338,6116519522,444018338,6116258402,444018338,5042517602,444018338,5042518626,444018338,6183628386,6250737250,6317846114,6384954978,6183367266,444018338,5109626466,444018338,5109627490,444018338,6250476130,6317584994,6384693858,5176735330,444018338,5176736354,444018338,5243844194,5310953058,5243845218,444018338,5310954082] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_31 : cs 14 1650687462877484540876904109 5 5 10 (A 15) [6187838050,6254946914,6322055778,6389164642,6259141218,6326250082,6393358946,6330444386,6397553250,6401747554,6187822690,6254931554,6322040418,6389149282,6187561570,444018338,5113820770,444018338,5113821794,444018338,6254670434,6321779298,6388888162,5180929634,444018338,5180930658,444018338,5248038498,5315147362,5248039522,444018338,5315148386,6259125858,6326234722,6393343586,6258864738,6325973602,6393082466,5185123938,444018338,5185124962,444018338,5252232802,5319341666,5252233826,444018338,5319342690,6330429026,6397537890,6330167906,6397276770,5256427106,5323535970,5256428130,444018338,5323536994,6401732194,6401471074,5327730274,5327731298] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_32 : cs 14 1650687462877484540876904109 5 25 6 (A 15) [247165538,448212578,314273378,448212578,381365858,448212578,448212578,448212578,247165538,247165538,247165538,247165538,314273378,448212578,381365858,448212578,448212578,448212578,314273378,314273378,314273378,381365858,448212578,448212578,448212578,381365858,381365858,448212578,448212578,448212578] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_33 : cs 14 1650687462877484540876904109 5 9 22 (A 15) [452405858,318466658,452405858,385559138,452405858,452405858,452405858,456583778,460515938,460515938,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,318466658,452405858,385559138,452405858,452405858,452405858,318466658,318466658,318466658,385559138,452405858,452405858,452405858,385559138,385559138,452405858,452405858,452405858,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,389737058,456583778,456583778,456583778,389737058,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_34 : cs 14 1650687462877484540876904109 5 17 14 (A 15) [247165538,247165538,247165538,247165538,314273378,448212578,381365858,448212578,448212578,448212578,314273378,314273378,314273378,381365858,448212578,448212578,448212578,381365858,381365858,448212578,448212578,448212578,247165538,247165538,247165538,314273378,314273378,314273378,381365858,448212578,448212578,448212578,381365858,381365858,448212578,448212578,448212578,247165538,247165538,314273378,314273378,381365858,381365858,448212578,448212578,448212578,247165538,314273378,381365858,448212578] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_35 : cs 14 1650687462877484540876904109 5 33 30 (A 15) [318466658,452405858,385559138,452405858,452405858,452405858,318466658,318466658,318466658,385559138,452405858,452405858,452405858,385559138,385559138,452405858,452405858,452405858,456583778,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,389737058,456583778,456583778,456583778,389737058,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_36 : cs 14 1650687462877484540876904109 5 1 62 (A 15) [318466658,318466658,318466658,385559138,452405858,452405858,452405858,385559138,385559138,452405858,452405858,452405858,389737058,456583778,456583778,456583778,389737058,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938,460515938,318466658,318466658,385559138,385559138,452405858,452405858,452405858,389737058,389737058,456583778,456583778,456583778,460515938,460515938,460515938,460515938,318466658,385559138,452405858,389737058,456583778,460515938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_37 : cs 14 1650687462877484540876904109 5 14 1 (A 15) [7154832098,4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,7221940898,7289048738,7355895458,6349262498,7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,7289048738,7355895458,6349262498,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_38 : cs 14 1650687462877484540876904109 5 22 9 (A 15) [4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,4194989858,4194989858,4194989858,4194989858,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,5268731618,5268731618,5268731618,6342472418,7154832098,7349105378,7154832098,6342472418,6342472418,7349105378,7154832098,7349105378] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_39 : cs 14 1650687462877484540876904109 5 6 25 (A 15) [7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,7289048738,7355895458,6349262498,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498,5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,5268993698,5268993698,5268993698,6342734498,7221940898,7349367458,7221940898,6342734498,6342734498,7349367458,7221940898,7349367458,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498,6342995618,7289048738,7349628578,7289048738,6342995618,6342995618,7349628578,7289048738,7349628578,7355895458,7282781858,7355895458,6349262498,6349262498,7282781858,7355895458,7282781858,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_40 : cs 14 1650687462877484540876904109 5 10 5 (A 15) [7226135138,7293242978,7360089698,6353456738,7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,7293242978,7360089698,6353456738,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,7297436258,7364282978,6357650018,7368215138,6361582178,5292034658,7297436258,7364282978,6357650018,7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,7368215138,6361582178,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_41 : cs 14 1650687462877484540876904109 5 18 13 (A 15) [7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,7293242978,7360089698,6353456738,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,5269010018,5269010018,5269010018,6342750818,7226135138,7349383778,7226135138,6342750818,6342750818,7349383778,7226135138,7349383778,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,6343011938,7293242978,7349644898,7293242978,6343011938,6343011938,7349644898,7293242978,7349644898,7360089698,7282798178,7360089698,6353456738,6353456738,7282798178,7360089698,7282798178,6353456738] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_42 : cs 14 1650687462877484540876904109 5 34 29 (A 15) [7297436258,7364282978,6357650018,7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,7368215138,6361582178,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_43 : cs 14 1650687462877484540876904109 5 2 61 (A 15) [7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,6343027298,7297436258,7349660258,7297436258,6343027298,6343027298,7349660258,7297436258,7349660258,7364282978,7282813538,7364282978,6357650018,6357650018,7282813538,7364282978,7282813538,6357650018,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7215721058,7368215138,7215721058,6361582178,5292034658,5292034658,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_44 : cs 14 1650687462877484540876904109 5 28 3 (A 15) [4194989858,7154832098,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,4194989858,4194989858,4194989858,4194989858,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,5268731618,5268731618,5268731618,6342472418,7154832098,7349105378,7154832098,6342472418,6342472418,7349105378,7154832098,7349105378] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_45 : cs 14 1650687462877484540876904109 5 12 19 (A 15) [7221940898,5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,7289048738,7355895458,6349262498,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498,5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,5268993698,5268993698,5268993698,6342734498,7221940898,7349367458,7221940898,6342734498,6342734498,7349367458,7221940898,7349367458,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498,6342995618,7289048738,7349628578,7289048738,6342995618,6342995618,7349628578,7289048738,7349628578,7355895458,7282781858,7355895458,6349262498,6349262498,7282781858,7355895458,7282781858,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_46 : cs 14 1650687462877484540876904109 5 20 11 (A 15) [4194989858,4194989858,4194989858,4194989858,5268731618,7154832098,6342472418,7154832098,7349105378,7154832098,5268731618,5268731618,5268731618,6342472418,7154832098,7349105378,7154832098,6342472418,6342472418,7349105378,7154832098,7349105378,4194989858,4194989858,4194989858,5268731618,5268731618,5268731618,6342472418,7154832098,7349105378,7154832098,6342472418,6342472418,7349105378,7154832098,7349105378,4194989858,4194989858,5268731618,5268731618,6342472418,6342472418,7349105378,7154832098,7349105378,4194989858,5268731618,6342472418,7349105378] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_47 : cs 14 1650687462877484540876904109 5 36 27 (A 15) [5268993698,7221940898,6342734498,7221940898,7349367458,7221940898,5268993698,5268993698,5268993698,6342734498,7221940898,7349367458,7221940898,6342734498,6342734498,7349367458,7221940898,7349367458,7289048738,6342995618,7289048738,7349628578,7289048738,7355895458,6349262498,7355895458,7282781858,7355895458,6349262498,6349262498,6342995618,7289048738,7349628578,7289048738,6342995618,6342995618,7349628578,7289048738,7349628578,7355895458,7282781858,7355895458,6349262498,6349262498,7282781858,7355895458,7282781858,6349262498] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_48 : cs 14 1650687462877484540876904109 5 4 59 (A 15) [5268993698,5268993698,5268993698,6342734498,7221940898,7349367458,7221940898,6342734498,6342734498,7349367458,7221940898,7349367458,6342995618,7289048738,7349628578,7289048738,6342995618,6342995618,7349628578,7289048738,7349628578,7355895458,7282781858,7355895458,6349262498,6349262498,7282781858,7355895458,7282781858,6349262498,5268993698,5268993698,6342734498,6342734498,7349367458,7221940898,7349367458,6342995618,6342995618,7349628578,7289048738,7349628578,7282781858,7355895458,7282781858,6349262498,5268993698,6342734498,7349367458,6342995618,7349628578,7282781858] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_49 : cs 14 1650687462877484540876904109 5 24 7 (A 15) [7226135138,5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,7293242978,7360089698,6353456738,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,5269010018,5269010018,5269010018,6342750818,7226135138,7349383778,7226135138,6342750818,6342750818,7349383778,7226135138,7349383778,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,6343011938,7293242978,7349644898,7293242978,6343011938,6343011938,7349644898,7293242978,7349644898,7360089698,7282798178,7360089698,6353456738,6353456738,7282798178,7360089698,7282798178,6353456738] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_50 : cs 14 1650687462877484540876904109 5 40 23 (A 15) [7297436258,7364282978,6357650018,7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,7368215138,6361582178,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_51 : cs 14 1650687462877484540876904109 5 8 55 (A 15) [7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,6343027298,7297436258,7349660258,7297436258,6343027298,6343027298,7349660258,7297436258,7349660258,7364282978,7282813538,7364282978,6357650018,6357650018,7282813538,7364282978,7282813538,6357650018,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7215721058,7368215138,7215721058,6361582178,5292034658,5292034658,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_52 : cs 14 1650687462877484540876904109 5 48 15 (A 15) [5269010018,7226135138,6342750818,7226135138,7349383778,7226135138,5269010018,5269010018,5269010018,6342750818,7226135138,7349383778,7226135138,6342750818,6342750818,7349383778,7226135138,7349383778,7293242978,6343011938,7293242978,7349644898,7293242978,7360089698,6353456738,7360089698,7282798178,7360089698,6353456738,6353456738,6343011938,7293242978,7349644898,7293242978,6343011938,6343011938,7349644898,7293242978,7349644898,7360089698,7282798178,7360089698,6353456738,6353456738,7282798178,7360089698,7282798178,6353456738] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_53 : cs 14 1650687462877484540876904109 5 16 47 (A 15) [5269010018,5269010018,5269010018,6342750818,7226135138,7349383778,7226135138,6342750818,6342750818,7349383778,7226135138,7349383778,6343011938,7293242978,7349644898,7293242978,6343011938,6343011938,7349644898,7293242978,7349644898,7360089698,7282798178,7360089698,6353456738,6353456738,7282798178,7360089698,7282798178,6353456738,5269010018,5269010018,6342750818,6342750818,7349383778,7226135138,7349383778,6343011938,6343011938,7349644898,7293242978,7349644898,7282798178,7360089698,7282798178,6353456738,5269010018,6342750818,7349383778,6343011938,7349644898,7282798178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_54 : cs 14 1650687462877484540876904109 5 32 31 (A 15) [7297436258,6343027298,7297436258,7349660258,7297436258,7364282978,6357650018,7364282978,7282813538,7364282978,6357650018,6357650018,6343027298,7297436258,7349660258,7297436258,6343027298,6343027298,7349660258,7297436258,7349660258,7364282978,7282813538,7364282978,6357650018,6357650018,7282813538,7364282978,7282813538,6357650018,7368215138,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7368215138,7215721058,7368215138,6361582178,6361582178,7215721058,7368215138,7215721058,6361582178,5292034658,5292034658,5292034658,5292034658,5292034658,5292034658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_55 : cs 14 1650687462877484540876904109 5 64 63 (A 15) [6343027298,7297436258,7349660258,7297436258,6343027298,6343027298,7349660258,7297436258,7349660258,7364282978,7282813538,7364282978,6357650018,6357650018,7282813538,7364282978,7282813538,6357650018,6343027298,6343027298,7349660258,7297436258,7349660258,7282813538,7364282978,7282813538,6357650018,6343027298,7349660258,7282813538] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_5_56 : cs 14 1650687462877484540876904109 5 0 127 (A 15) [7368215138,7215721058,7368215138,6361582178,6361582178,7215721058,7368215138,7215721058,6361582178,5292034658,5292034658,5292034658,7215721058,7368215138,7215721058,6361582178,5292034658,7215721058] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_57 : cs 14 1650687462877484540876904109 6 7 0 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_58 : cs 14 1650687462877484540876904109 6 11 4 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_59 : cs 14 1650687462877484540876904109 6 3 12 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_60 : cs 14 1650687462877484540876904109 6 5 2 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_61 : cs 14 1650687462877484540876904109 6 9 6 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_62 : cs 14 1650687462877484540876904109 6 17 14 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_63 : cs 14 1650687462877484540876904109 6 33 30 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_64 : cs 14 1650687462877484540876904109 6 1 62 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_65 : cs 14 1650687462877484540876904109 6 14 1 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_66 : cs 14 1650687462877484540876904109 6 6 9 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_67 : cs 14 1650687462877484540876904109 6 10 5 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_68 : cs 14 1650687462877484540876904109 6 18 13 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_69 : cs 14 1650687462877484540876904109 6 34 29 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_70 : cs 14 1650687462877484540876904109 6 2 61 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_71 : cs 14 1650687462877484540876904109 6 12 3 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_72 : cs 14 1650687462877484540876904109 6 20 11 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_73 : cs 14 1650687462877484540876904109 6 36 27 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_74 : cs 14 1650687462877484540876904109 6 4 59 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_75 : cs 14 1650687462877484540876904109 6 24 7 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_76 : cs 14 1650687462877484540876904109 6 40 23 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_77 : cs 14 1650687462877484540876904109 6 8 55 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_78 : cs 14 1650687462877484540876904109 6 48 15 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_79 : cs 14 1650687462877484540876904109 6 16 47 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_80 : cs 14 1650687462877484540876904109 6 32 31 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_81 : cs 14 1650687462877484540876904109 6 64 63 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_6_82 : cs 14 1650687462877484540876904109 6 0 127 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_7_83 : cs 14 1650687462877484540876904109 7 1 0 (A 15) [7940917312] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_7_84 : cs 14 1650687462877484540876904109 7 2 1 (A 15) [7368255008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_7_85 : cs 14 1650687462877484540876904109 7 4 3 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_7_86 : cs 14 1650687462877484540876904109 7 8 7 (A 15) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_14_0_7_87 : cs 14 1650687462877484540876904109 7 0 15 (A 15) [] = true := by decide +kernel
private theorem v_14_0 : validForS 8 36169948434793600 14 1650687462877484540876904109 (A 15) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 7 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 14, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 14, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_0_0
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_1_1
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_2_2
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_5
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_6
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_7
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_3_8
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_9
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_10
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_11
          · refine sb 4 (by decide) (by decide : 1 ||| (1 <<< 4) = 17) (by decide : 14 ||| (1 <<< 4) = 30) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_12
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_13
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_14
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_15
          · refine sb 4 (by decide) (by decide : 2 ||| (1 <<< 4) = 18) (by decide : 13 ||| (1 <<< 4) = 29) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_16
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_17
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_18
          · refine sb 4 (by decide) (by decide : 4 ||| (1 <<< 4) = 20) (by decide : 11 ||| (1 <<< 4) = 27) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_19
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_20
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 8 ||| (1 <<< 4) = 24) (by decide : 7 ||| (1 <<< 4) = 23) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_21
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_22
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_23
            · refine sb 5 (by decide) (by decide : 0 ||| (1 <<< 5) = 32) (by decide : 31 ||| (1 <<< 5) = 63) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_24
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_4_25
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 3 ||| (1 <<< 2) = 7) (by decide : 0 ||| (1 <<< 2) = 4) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_26
        · refine sb 3 (by decide) (by decide : 3 ||| (1 <<< 3) = 11) (by decide : 4 ||| (1 <<< 3) = 12) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_27
          · refine sb 4 (by decide) (by decide : 3 ||| (1 <<< 4) = 19) (by decide : 12 ||| (1 <<< 4) = 28) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_28
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_29
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 5 ||| (1 <<< 3) = 13) (by decide : 2 ||| (1 <<< 3) = 10) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_30
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_31
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 9 ||| (1 <<< 4) = 25) (by decide : 6 ||| (1 <<< 4) = 22) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_32
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_33
          · refine sb 4 (by decide) (by decide : 1 ||| (1 <<< 4) = 17) (by decide : 14 ||| (1 <<< 4) = 30) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_34
            · refine sb 5 (by decide) (by decide : 1 ||| (1 <<< 5) = 33) (by decide : 30 ||| (1 <<< 5) = 62) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_35
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_36
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 6 ||| (1 <<< 3) = 14) (by decide : 1 ||| (1 <<< 3) = 9) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_37
          · refine sb 4 (by decide) (by decide : 6 ||| (1 <<< 4) = 22) (by decide : 9 ||| (1 <<< 4) = 25) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_38
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_39
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_40
          · refine sb 4 (by decide) (by decide : 2 ||| (1 <<< 4) = 18) (by decide : 13 ||| (1 <<< 4) = 29) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_41
            · refine sb 5 (by decide) (by decide : 2 ||| (1 <<< 5) = 34) (by decide : 29 ||| (1 <<< 5) = 61) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_42
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_43
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 12 ||| (1 <<< 4) = 28) (by decide : 3 ||| (1 <<< 4) = 19) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_44
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_45
          · refine sb 4 (by decide) (by decide : 4 ||| (1 <<< 4) = 20) (by decide : 11 ||| (1 <<< 4) = 27) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_46
            · refine sb 5 (by decide) (by decide : 4 ||| (1 <<< 5) = 36) (by decide : 27 ||| (1 <<< 5) = 59) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_47
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_48
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 8 ||| (1 <<< 4) = 24) (by decide : 7 ||| (1 <<< 4) = 23) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_49
            · refine sb 5 (by decide) (by decide : 8 ||| (1 <<< 5) = 40) (by decide : 23 ||| (1 <<< 5) = 55) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_50
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_51
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · refine sb 5 (by decide) (by decide : 16 ||| (1 <<< 5) = 48) (by decide : 15 ||| (1 <<< 5) = 47) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_52
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_53
            · refine sb 5 (by decide) (by decide : 0 ||| (1 <<< 5) = 32) (by decide : 31 ||| (1 <<< 5) = 63) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_54
              · refine sb 6 (by decide) (by decide : 0 ||| (1 <<< 6) = 64) (by decide : 63 ||| (1 <<< 6) = 127) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
                · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_55
                · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_5_56
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 3 ||| (1 <<< 2) = 7) (by decide : 0 ||| (1 <<< 2) = 4) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_57
        · refine sb 3 (by decide) (by decide : 3 ||| (1 <<< 3) = 11) (by decide : 4 ||| (1 <<< 3) = 12) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_58
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_59
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_60
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_61
          · refine sb 4 (by decide) (by decide : 1 ||| (1 <<< 4) = 17) (by decide : 14 ||| (1 <<< 4) = 30) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_62
            · refine sb 5 (by decide) (by decide : 1 ||| (1 <<< 5) = 33) (by decide : 30 ||| (1 <<< 5) = 62) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_63
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_64
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 6 ||| (1 <<< 3) = 14) (by decide : 1 ||| (1 <<< 3) = 9) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_65
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_66
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_67
          · refine sb 4 (by decide) (by decide : 2 ||| (1 <<< 4) = 18) (by decide : 13 ||| (1 <<< 4) = 29) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_68
            · refine sb 5 (by decide) (by decide : 2 ||| (1 <<< 5) = 34) (by decide : 29 ||| (1 <<< 5) = 61) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_69
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_70
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_71
          · refine sb 4 (by decide) (by decide : 4 ||| (1 <<< 4) = 20) (by decide : 11 ||| (1 <<< 4) = 27) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_72
            · refine sb 5 (by decide) (by decide : 4 ||| (1 <<< 5) = 36) (by decide : 27 ||| (1 <<< 5) = 59) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_73
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_74
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · refine sb 4 (by decide) (by decide : 8 ||| (1 <<< 4) = 24) (by decide : 7 ||| (1 <<< 4) = 23) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_75
            · refine sb 5 (by decide) (by decide : 8 ||| (1 <<< 5) = 40) (by decide : 23 ||| (1 <<< 5) = 55) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_76
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_77
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · refine sb 5 (by decide) (by decide : 16 ||| (1 <<< 5) = 48) (by decide : 15 ||| (1 <<< 5) = 47) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_78
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_79
            · refine sb 5 (by decide) (by decide : 0 ||| (1 <<< 5) = 32) (by decide : 31 ||| (1 <<< 5) = 63) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
              · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_80
              · refine sb 6 (by decide) (by decide : 0 ||| (1 <<< 6) = 64) (by decide : 63 ||| (1 <<< 6) = 127) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
                · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_81
                · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_6_82
  · have hme : (List.range 14).foldr (fun u acc => if popcount 14 ((adjsOf 14 1650687462877484540876904109).getD u 0) < 7 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_7_83
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_7_84
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_7_85
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_7_86
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_14_0_7_87

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H2 := by
  intro h13 C ht
  have s13 : ∀ p ∈ ([198977106825977034786085,198977106810584270375345,198977142890027143186721,198977124558694811715885,198977160833782030584101,198977124558694543265132,199050911816464358182244,161271979707423281958192,200749076075252151797413,49780922576021769175717,191341326652370028415523,201044746398853698464419,201044746394525176736419,201339930473604234678563,201340038560227089532054,201340038560227089515734,201487612583194368758435,201487612583194368758411,201487612583194368757835,201487612583194368755339,201487648612060109297325] : List ℕ), validForS 8 36169948434793600 13 p ([1650687462877484540876904109] : List ℕ) := by
    intro p hp; change p ∈ ([198977106825977034786085,198977106810584270375345,198977142890027143186721,198977124558694811715885,198977160833782030584101,198977124558694543265132,199050911816464358182244,161271979707423281958192,200749076075252151797413,49780922576021769175717,191341326652370028415523,201044746398853698464419,201044746394525176736419,201339930473604234678563,201340038560227089532054,201340038560227089515734,201487612583194368758435,201487612583194368758411,201487612583194368757835,201487612583194368755339,201487648612060109297325] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v_13_0
    · exact v_13_1
    · exact v_13_2
    · exact v_13_3
    · exact v_13_4
    · exact v_13_5
    · exact v_13_6
    · exact v_13_7
    · exact v_13_8
    · exact cas c_13_9
    · exact v_13_10
    · exact v_13_11
    · exact v_13_12
    · exact v_13_13
    · exact cas c_13_14
    · exact v_13_15
    · exact cas c_13_16
    · exact v_13_17
    · exact v_13_18
    · exact v_13_19
    · exact v_13_20
  have s14 : ∀ p ∈ ([1650687462877484540876904109] : List ℕ), validForS 8 36169948434793600 14 p ([] : List ℕ) := by
    intro p hp; change p ∈ ([1650687462877484540876904109] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact v_14_0
  exact mindeg_finish_15 8 36169948434793600 ([198977106825977034786085,198977106810584270375345,198977142890027143186721,198977124558694811715885,198977160833782030584101,198977124558694543265132,199050911816464358182244,161271979707423281958192,200749076075252151797413,49780922576021769175717,191341326652370028415523,201044746398853698464419,201044746394525176736419,201339930473604234678563,201340038560227089532054,201340038560227089515734,201487612583194368758435,201487612583194368758411,201487612583194368757835,201487612583194368755339,201487648612060109297325] : List ℕ) ([1650687462877484540876904109] : List ℕ) h13 s13 s14 C ht

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H2 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H2.leaf
