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

/-! Verified BBH classification at 13 vertices for T8_1. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H3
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

private def A (k : ℕ) : List ℕ := ([[0],[0],[1],[5],[38,45],[568,675,685],[17344,21077,21222,22189],[1080320,1330470,1362214,1334840,1397411,1398445],[136282112,169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365],[43115889600,43382227904,43914904512,43149982720,45266256376,45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885],[23133273859669,23133273891413,5609538855445,23133542294046,23132736990950,23133005425382,23133005458148,23133936561894,23202658134701,23134741963320,23134741963376,23136084312774,23136621249345,23136889717696,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861],[23666174047341868,23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948473940658469,23948508029848940,23930984702742821,23930984702742822,23948506021826925,23930982554997048,23948782917145118,23948782917129813,23948782916129941,23948782917144798,23948782917141662,23948782916125846,23948851638719637,23983967557701781,23948851638716949,23948782885685340,23948920360294953,23948920360294923,23948920360293929,23948989081869880,24019152198259363,24019152198259339,24019220919834285],[48589974475292037716,48589991796626706526,48589991796628804182,49022830976573811373,12165389356333408806,49022848706733580845,12165389356333408813,49004887051061175909,49058858778365274787,49023094928345993528,49095170185302906221,49095170185302675821,49167227916783997470,49167227916783982165,49167227916782982293,49167227916783997150,49167227916783994014,49167227916782978198,49167227916650861717,49167263101424554133,49167298286065111715,49167298286065111691,49167298286065111651,49167298286065108619,49167333470705668838,49203327151805650605],[191341326652370028415523,201487612583194368758435,201487612583194368758411,201487612583194368757835,201487612583194368755339,201487648612060109297325],[1650687462877484540876904109],[]] : List (List ℕ)).getD k []
private abbrev ca := checkAllStream 8 70781333153792
private abbrev cs := checkSubtree 8 70781333153792
private theorem c_0_0 : ca 0 0 (A 1) [1] = true := by decide +kernel
private theorem c_1_0 : ca 1 0 (A 2) [2049] = true := by decide +kernel
private theorem c_2_0 : ca 2 1 (A 3) [67585,36865] = true := by decide +kernel
private theorem c_3_0 : ca 3 5 (A 4) [1640449,1640451] = true := by decide +kernel
private theorem c_4_0 : ca 4 38 (A 5) [35194881] = true := by decide +kernel
private theorem c_4_1 : ca 4 45 (A 5) [35194883,35194885,18483203,26255363,27299845,17438723] = true := by decide +kernel
private theorem c_5_0 : ca 5 568 (A 6) [706283521] = true := by decide +kernel
private theorem c_5_1 : ca 5 675 (A 6) [706283523,579962883,312514563,438865923,562728963] = true := by decide +kernel
private theorem c_5_2 : ca 5 685 (A 6) [436250883,436245123,438862083,706283525,706248963,437289603,303596163,706283527] = true := by decide +kernel
private theorem c_6_0 : ca 6 17344 (A 7) [13591185409] = true := by decide +kernel
private theorem c_6_1 : ca 6 21077 (A 7) [13591185411,13591185413,6747752453] = true := by decide +kernel
private theorem c_6_2 : ca 6 21222 (A 7) [9270473091,9270467331,9270657411,9312436611,13591185415,13590626691,9270559491,9287271171,7148176131] = true := by decide +kernel
private theorem c_6_3 : ca 6 22189 (A 7) [13591185417,13574473737,5018093577,11568979977,11034206217,13573429257,11017494537,5017049097,4482275337,13591185419,11570024459] = true := by decide +kernel
private theorem c_7_0 : ca 7 1080320 (A 8) [254109353985] = true := by decide +kernel
private theorem c_7_1 : ca 7 1330470 (A 8) [254109353987,254109353989,144614426629] = true := by decide +kernel
private theorem c_7_2 : ca 7 1362214 (A 8) [254109352069,221771206789] = true := by decide +kernel
private theorem c_7_3 : ca 7 1334840 (A 8) [184977734147,184977728387,184977949187,184980898307,185649365507,254109353991,254100406787,184977851267,184979325827,185246712707,151021192067] = true := by decide +kernel
private theorem c_7_4 : ca 7 1397411 (A 8) [254109353993,254109353995,254109353997,185658312715,249831163915,221770778637,181380122635] = true := by decide +kernel
private theorem c_7_5 : ca 7 1398445 (A 8) [254109353999,254092642319,245536262159,254108309519,253573535759,48220411919,254091597839,253556824079,48203700239,245535217679,245000443919,39647320079,254109352077,253841965197,116939882637,254092640397,245536260237,253825253517,116923170957,245268873357,108366790797,116939849997,253841932557,254109354001,254109319437,116914782477,253816865037,254084251917,106219307277,243121389837,243388776717,254109354003] = true := by decide +kernel
private theorem c_8_0 : ca 8 136282112 (A 9) [655140928] = true := by decide +kernel
private theorem c_8_1 : ca 8 169058872 (A 9) [4652155865089,4652155865091,2900237027331] = true := by decide +kernel
private theorem c_8_2 : ca 8 171123256 (A 9) [4652155863171,4652155865093] = true := by decide +kernel
private theorem c_8_3 : ca 8 169329600 (A 9) [3546049692289,3546049686529,3546049938049,3546053378689,3546100564609,3556796039809,4652155865095,4652012700289,3546049840129,3546051806209,3546075399169,3550353589249,3002745259009] = true := by decide +kernel
private theorem c_8_4 : ca 8 177492510 (A 9) [4652155865097] = true := by decide +kernel
private theorem c_8_5 : ca 8 177477205 (A 9) [4652155865099,4134738659339,4652155865101,2891646179341,1870739447821,627898595339,4647610257421,2901405708301,1858707007501,625625776139,2388282513419,3406916395019,1147336931341,1870739447819,2891646179339,627898595341] = true := by decide +kernel
private theorem c_8_6 : ca 8 177525333 (A 9) [4652155865103,1237128592141,1134452030221,4652155863179,4583704821899,3556939202699,3488488161419,2901405696781,4652155865105,3996622357261,2798729134861,799603273743,3893945795341,1237145365261,2442428264465,2457042715019,4647476035979,1134468803341,2285915111819,4476348432779] = true := by decide +kernel
private theorem c_8_7 : ca 8 177558179 (A 9) [4652155865107,1134460322701,1237136884621,1147294892941,2442361314065,3337728213901,1249971454861,3440404775821] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_8_8 : ca 8 177591014 (A 9) [4652155865109,4651888478229,4514986395669,4652155834389,4652130766869,4641435291669,808176979989,4651888447509,4651863379989,4641167904789,807909593109,4514986364949,4514961297429,4504265822229,671007510549,2442361319825,2441960239505,2270832636305,2442428166545,2457401831825,4647835152785,2442027086225,2457000751505,4647434072465,2270899483025,2285873148305,4476306469265,2442428350865,2457402016145,4647835337105,2457443795345,4647877116305,4652155865111,4652155306385,2442027270545,2457000935825,4647434256785,2457042715025,4647476035985,4651754226065,2270899667345,2285873332625,4476306653585,2285915111825,4476348432785,4480626622865] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_8_9 : ca 8 179656365 (A 9) [4652155865113,2457410930713,2444576360473,840515555353,4134737584153,4134202810393,3928849686553,2457409886233,4134186098713,3928832974873,2444575315993,2444040542233,3920276594713,840514510873,839979737113,634626613273,4652155865115,4134738628635,4651888478235,4130460438555,4514986395675,840515555355,4652139153435,4643582773275,1357932791835,4651871766555,4130427015195,4514969683995,840498843675,4643315386395,4506413303835,831942463515,1357665404955,1220763322395,4134737584155,4651886389275,4130459394075,4514984306715,840514510875,4134202810395,3928849686555,4129924620315,4514182146075,839979737115,3924571496475,634626613275,4651869677595,4130425970715,4514967595035,840497799195,4129891196955,4514165434395,839963025435,3924538073115,634609901595,4643313297435,4506411214875,831941419035,4505609054235,831406645275,626053521435,1357663315995,1220761233435,1219959072795,4652155865117,840515555357] = true := by decide +kernel
private theorem c_9_0 : ca 9 43115889600 (A 10) [653445184,1194125314,1190316034] = true := by decide +kernel
private theorem c_9_1 : ca 9 43382227904 (A 10) [1194125344,655280192] = true := by decide +kernel
private theorem c_9_2 : ca 9 43914904512 (A 10) [1697441824,655280192] = true := by decide +kernel
private theorem c_9_3 : ca 9 43149982720 (A 10) [1764633092,1764633092,1764641282,1227778562,1194232322,1194240002,1190307842,657369152,1194240002,1764641282,1227778562,1194232322,1194240002,1190307842,1194240002] = true := by decide +kernel
private theorem c_9_4 : ca 9 45266256376 (A 10) [657517632] = true := by decide +kernel
private theorem c_9_5 : ca 9 45267372323 (A 10) [83816993064961,83816993064963,83744263342081,83816993064965,83816993064967,13441791313923,48694377461763,48426991564807,13441791313921,48426991564803,48694377461767,13371200194561,13441791313927,27259121111045] = true := by decide +kernel
private theorem c_9_6 : ca 9 45265275245 (A 10) [48694376403843,73240743646083,48694377448323,73240744690563,83816993064969,83816993064971,75538317772811,55227257193607,81617733878407,82549977678721,83816993064973,40354464727687,58004113752961,75538317772813] = true := by decide +kernel
private theorem c_9_7 : ca 9 45270452589 (A 10) [26949883349761,26949884524801,26949078240001,26949616154881,26949884394241,26949883480321,83816993064975,29176556684173,27533731693453,83816993030401,82721776369921,66293526462721,65198309802241,29176825054093,27534000076815,27534000063373,26949079284481,26949615110401,66284936528641,83808403096321,62999286547201,80522753114881,83816993064977] = true := by decide +kernel
private theorem c_9_8 : ca 9 45272550694 (A 10) [28626942708491,48694377331207,83741310466567,27531726048011,62998749653767,80522216221447,64085679440649,83816993064979,81609146008329,54162165367689,71685631935375,71685631935369,28626942984971,48694377546247,83741310681607,28627211354891,83816993064981,48695182656007,83742115791367,27531726324491,62998749807367,80522216375047,27531994694411,62999286547207,80522753114887] = true := by decide +kernel
private theorem c_9_9 : ca 9 45274649118 (A 10) [621989536] = true := by decide +kernel
private theorem c_9_10 : ca 9 45278845481 (A 10) [83816993064983,27532925291529,28626002363529,27533861145609,27739214269449,47365059027859,62786147404809,28626804524169,28797932127369,55083131978889] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_9_11 : ca 9 45280943672 (A 10) [83816993064985,82713220024345,81622281553945,82721776373785,82721775390745,82721240616985,82515887493145,12422021222425,82713219993625,82713219010585,82712684236825,82507331112985,12413464842265,81622281523225,81622280540185,81621745766425,81416392642585,11322526371865,47365059033619,47354363558419,45715816757779,47365063457299,47366133004819,47605711649299,82652644784659,47354367982099,47355437529619,47595016174099,82641949309459,45715821181459,45716890728979,45956469373459,81003402508819,47365063672339,47366133219859,47605711864339,82652644999699,47366136168979,47605714813459,82652647948819,47606383280659,82653316416019,83816993064987,82721767457299,47354368197139,47355437744659,47595016389139,82641949524499,47355440693779,47595019338259,82641952473619,47595687805459,82642620940819,82711071982099,45715821396499,45716890944019,45956469588499,81003402723859,45716893893139,45956472537619,81003405672979,45957141004819,81004074140179,81072525181459] = true := by decide +kernel
private theorem c_9_12 : ca 9 45811585699 (A 10) [83816993064989,83816993064991,83748542023711,48701608888351,83812714874911,81622281553951,83744263833631,81553830512671,48697330698271,46506897377311] = true := by decide +kernel
private theorem c_9_13 : ca 9 45811585675 (A 10) [83816993064993,82721776404513,83748542023713,83816993064995,48701608888353,82653325363233,47606392227873,81609412515875,81609412515873,81540961474593,46494028339233,83816993064997,83748542023717,48701608888357,80514195855397,80445744814117,45398811678757,81609395804193,81540944762913,46494011627553,83816976353317,80514179143717,83748525312037,80445728102437,48701592176677,45398794967077] = true := by decide +kernel
private theorem s_9_14_0_0 : cs 9 45813683885 0 0 0 (A 10) [] = true := by decide +kernel
private theorem s_9_14_1_1 : cs 9 45813683885 1 0 0 (A 10) [] = true := by decide +kernel
private theorem s_9_14_2_2 : cs 9 45813683885 2 0 0 (A 10) [83816993064999,81622248130599,81609413560359,80522769991719,81622280509479,81621745735719,81416392611879,11322526341159,81622247086119,81621712312359,81416359188519,11322492917799,81609412515879,81608877742119,81403524618279,11309658347559,80522768947239,80522234173479,80316881049639,10223014778919] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_9_14_3_3 : cs 9 45813683885 3 0 0 (A 10) [83816993065001,83816993065003,83816725678121,82713220024363,83679823595561,80522769991723,31109423892521,83816976353321,83808419973161,80522769991721,83816708966441,82713169889323,83679806883881,80522753280043,31109407180841,83808152586281,83671250503721,80514196899883,31100850800681,80522502604841,80385600522281,27815200819241,82721775360043,83816723589161,82713218979883,83679821506601,80522768947243,13517236807721,82721240586283,82515887462443,12422021191723,82712684206123,83679019345961,80522234173483,13516702033961,82507331082283,80316881049643,13311348910121,12413464811563,10223014778923,83816706877481,82713168844843,83679804794921,80522752235563,13517220096041,82712634071083,83679002634281,80522217461803,13516685322281,82507280947243,80316864337963,13311332198441,12413414676523,10222998067243,83808150497321,83671248414761,80514195855403,13508663715881,83670446254121,80513661081643,13508128942121,80308307957803,13302775818281,10214441687083,80522500515881,80385598433321,10223013734441,80384796272681,10222478960681,10017125836841] = true := by decide +kernel
private theorem s_9_14_4_4 : cs 9 45813683885 4 0 0 (A 10) [83816993065005] = true := by decide +kernel
private theorem s_9_14_5_5 : cs 9 45813683885 5 341 0 (A 10) [83816993065007] = true := by decide +kernel
private theorem v_9_14 : validForS 8 70781333153792 9 45813683885 (A 10) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 9, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 9, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_0_0
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_1_1
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_2_2
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_3_3
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_4_4
  · have hme : (List.range 9).foldr (fun u acc => if popcount 9 ((adjsOf 9 45813683885).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 341 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_9_14_5_5
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_0 : ca 10 23133273859669 (A 11) [689238624,2263954434,1926539296,2403807234,2390044674,4543760416,5474666528,4038215712,2265920514] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_1 : ca 10 23133273891413 (A 11) [2263954464,692916832,1756181536,1491191876618241,4434228256,5474666528,160160324833281,3327177760] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_2 : ca 10 5609538855445 (A 11) [1330451104,5579632704,5009337920,2403807264,1799957536,722005088,4434251296,3327216160,3897241632,2790206496] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_3 : ca 10 23133542294046 (A 11) [722791488,1263586818,1322561538,4371835936,3935380512,1259662338,3295758880,2905498656,5579498528,1259654658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_4 : ca 10 23132736990950 (A 11) [2402562052,2404528132,2402570242,2404536322,1328844802,1330810882,693308992,4375660576,3836815392,1230056962,1228206082,1226109442,5644010528,1230179842,1226109442,5073576992] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_5 : ca 10 23133005425382 (A 11) [2404528132,2431792132,4450962946,4450962946,4383870466,4383870466,1228206112,685051456,3836815392,4375660546,4376029186,2199057412,5644010528,2203258372] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_6 : ca 10 23133005458148 (A 11) [2385850372,1228206112,4377580576,5448861698,5448861698,812959808,5448861698,5448861698,5510025218,5442932738,2200915972] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_7 : ca 10 23133936561894 (A 11) [2431792132,2435724292,2431792132,2435724292,2431800322,2435732482,1358074882,1362007042,693308992,1228206082,1228206082,1226109442,1228213762,1230172162,1230056962,1228206082,4643644448,1228206082,2431800322,2435732482,1358074882,1362007042,1226109442,1230172162,1228213762,1230056962] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_8 : ca 10 23202658134701 (A 11) [1491191876618243,1491185435740163,792492924047363,504938413199363,1491191859906563,1491185419028483,792492898979843,231741968814083,616949188659203,336573723576323,590663988807683,310288523724803,1358732668252163,1323375298396163,1420750671165443,1491184898877443,792492655616003,504938144768003,1323371004477443,1420746377246723,1358732651540483,1323375264972803,1420750646097923,1491184882165763,792492630548483,231741700382723,1323370971054083,1420746352179203,739504593551363,721981126983683,616948651796483,573039314186243,739498152673283,721974686105603,178753663385603,161230196817923,336573186713603,292663849103363,178747222507523,161223755939843,1491191876618245,1491191876618247,881339319203845,863815852636165,792492924047365,336573723576325,1473668393338885,881330731366405,590663988807687,863807264798725,1323375298396165,739504593551365,1420750671165447,178753663385605,721981126983685,792492924047367,292664251750405,907977875824645,1323371004477445,1358733054187525,907977842401285,1323370971054085,792492655616005,739504593551367,231741725450245] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_9 : ca 10 23134741963320 (A 11) [1823748100,1796484100,1800416260,1823748100,1796484100,1800416260,1192544770,659606080,1196476930,1192544770,1196231170,1196476930,1823756290,1796492290,1800424450,1286893570,1259629570,1263561730,1188343810,4371334688,1192544770,1196476930,1823756290,1796492290,1800424450,1286893570,1259629570,1263561730,1188343810,1192544770,1196476930] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_10 : ca 10 23134741963376 (A 11) [3494523910,3494523910,1833970180,1833970180,3496621060,1892299780,3496621060,1892299780,4417145858,4417145858,4383599618,4383622658,647302208,4383599618,4383622658,5486693378,4417145858,5453147138,4383599618,5445060098,1188343840,4371334658,5453170178,4383622658,5486693378,4417145858,5453147138,4383599618,5445060098,4371334658,5453170178,4383622658] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_11 : ca 10 23136084312774 (A 11) [693046336] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_12 : ca 10 23136621249345 (A 11) [2186611718,3291770888,3291770888,3291779078,2218053638,2218068998,2218068998,2217823238,3291779078,2218053638,2218068998,2217823238] = true := by decide +kernel
private theorem s_10_13_0_0 : cs 10 23136889717696 0 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_1_1 : cs 10 23136889717696 1 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_2_2 : cs 10 23136889717696 2 0 0 (A 11) [1766861828,1766861828,1766861828,1766870018,1230007298,1196461058,1196476418,1192544258,1196476418,1766870018,1230007298,1196461058,1196476418,1192544258,1196476418,1766870018,1230007298,1196461058,1196476418,1192544258,1196476418] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_13_3_3 : cs 10 23136889717696 3 0 0 (A 11) [2354327558,2354327558,2354327558,2356424708,1821650948,1758736388,1762929668,1766861828,2356424708,1821650948,1758736388,1762929668,1766861828,2356424708,1821650948,1758736388,1762929668,1766861828,2356432898,1821659138,1758744578,1762937858,1766870018,1284796418,1221881858,1226075138,1230007298,1188335618,1192528898,1196461058,1192544258,1196476418,659605568,1196230658,2356432898,1821659138,1758744578,1762937858,1766870018,1284796418,1221881858,1226075138,1230007298,1188335618,1192528898,1196461058,1192544258,1196476418,1196230658,2356432898,1821659138,1758744578,1762937858,1766870018,1284796418,1221881858,1226075138,1230007298,1188335618,1192528898,1196461058,1192544258,1196476418,1196230658] = true := by decide +kernel
private theorem s_10_13_4_4 : cs 10 23136889717696 4 687 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_5_5 : cs 10 23136889717696 5 687 0 (A 11) [] = true := by decide +kernel
private theorem v_10_13 : validForS 8 70781333153792 10 23136889717696 (A 11) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_3_3
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 687 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_4_4
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23136889717696).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 687 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_13_5_5
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_14 : ca 10 23409896739358 (A 11) [621989536] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_15 : ca 10 23409896724053 (A 11) [1491191876618249,1491191876618251,1473668410050571,1210816411535371,1193292944967691,1491187331010569,1491187331010571,1473663864442891,1210811865927691,1193288399360011,1491191876618253,1491187331010573,1358728518471693,1358733064079373] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_16 : ca 10 23409895724181 (A 11) [1438347104487693,1491191876618255,1210816411535375,693308000,2192340224,1491191876618257,1210816411535377,758202669178895,758202669178897,758202401792015,1323407480357133,758202401792017,863805076474885,1491191876618259,1210816411535379,1491191609231379,1270834393656325,1210816144148499] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_17 : ca 10 23410165207189 (A 11) [1438347104489613,1455870571057293,1437251887829133,1454775354396813,876500957663373,894024424231053,2158785794,2158785794,2159047874,682913984,2159308994,2159047874,2159308994,2422920194,2355827714,2355843074,1438347121262733,1437251904602253,876500974436493,2426852354,2359759874,2359775234,2422920194,2355827714,2355843074,1455870587830413,1454775371169933,894024441004173,2426852354,2359759874,2359775234,573018247840647,907956440973445,906313615982725,65187220734085,907956708360325,906313883369605,65187488120965] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_18 : ca 10 23409895720086 (A 11) [723206731512337,758459360360977,3496907840,1358091296,793592709808657,817009728,1491191876618261,1158031241584661,758202669171217,2422920224,1456067384483861,1175691919400981] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_19 : ca 10 23410433675939 (A 11) [1491191876618263,1491191876618265,1491123425576985,1456076492441625,1491187598428185,1488997165107225,647870769858585,1491119147386905,1488928714065945,647802318817305,1456072214251545,1453881780930585,612755385681945] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_20 : ca 10 23410433675915 (A 11) [1491191876618267,1490096659957787,929345729792027,1491123425576987,1456076492441627,1490028208916507,1454981275781147,929277278750747,894230345615387,1491191876618269,1491191876618271,1491123425576991,1456076492441631,1491191876618273,1491123425576993,1456076492441633,1490096659957793,1490028208916513,1454981275781153,929345729792033,929277278750753,894230345615393,1491191859906591,1491123408865311,1456076475729951,1491191859906593,1490096643246113,929345713080353,1491123408865313,1490028192204833,929277262039073,1456076475729953,1454981259069473,894230328903713,67396946207365,1469274271621765,1491191876618275,1473655138263685,67157367562885,1469034692977285,12411332733445,1491191876618277,853537727982085,1473415559619205,855180552972805] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_21 : ca 10 23410433675875 (A 11) [1455870604480671,1438347137912991,1455866326290591,1453675892969631,1491191876618279,612549497720991,1438342859722911,1436152426401951,595026031153311,1491191876616351,1455870604513319,1491187598426271,1488997165105311,647870769856671,1491191609229471,1491187331039391,1488996897718431,647870502469791,1491191876618281,1491187598428201,1488997165107241,647870769858601,1438347137945641,1438342859755561,1436152426434601,595026031185961,1491191609231401,1491187331041321,1488996897720361,647870502471721,1438346870558761,1438342592368681,1436152159047721,595025763799081] = true := by decide +kernel
private theorem s_10_22_0_0 : cs 10 23410702144230 0 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_22_1_1 : cs 10 23410702144230 1 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_22_2_2 : cs 10 23410702144230 2 0 0 (A 11) [1491191876618283,1456075957667883,1455870604544043,1438484307445803,1456076492410923,1456076467343403,1456065771868203,1452232513556523,190542920683563,1456075957637163,1456075932569643,1456065237094443,1452231978782763,190542385909803,1455870604513323,1455870579445803,1455859883970603,1452026625658923,190337032785963,1438484307415083,1438484282347563,1438473586872363,1434640328560683,172950735687723] = true := by decide +kernel
private theorem s_10_22_3_3 : cs 10 23410702144230 3 1 0 (A 11) [1491191876618285,1491191609231405,1491054707148845,1438484307445805,1491191859906605,1491191876618287,1491183303526445,1473531507968047,1487347897733165,1456076492441647,366395793213485,1491191592519725,1491183036139565,1473530705807407,1487347630346285,1456075957667887,366395525826605,1491054690437165,1491046134057005,1487210728263725,1438347137976367,366258623744045,1438484290734125,1438475734353965,1434640328560685,313688224041005] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_22_3_4 : cs 10 23410702144230 3 0 1 (A 11) [1491191859814445,1473668410019887,1491183303434285,1473531507937327,1487347897671725,1438484307415087,225658304798765,1473668384952367,1491183261655085,1473531482869807,1487347864248365,1438484282347567,225658271375405,1473657689477167,1469824431165487,208134838292527,1473520787394607,1487335029678125,1438473586872367,225645436805165,1469687529082927,1434640328560687,361452302704685,207997936209967,172950735687727,1491191592427565,1491183036047405,1473530705776687,1487347630284845,1438484040028207,366395525734445,1491182994268205,1473530680709167,1487347596861485,1438484014960687,225658003988525,1473519985233967,1487334762291245,1438473319485487,225645169418285,1469686726922287,1434640061173807,361452035317805,207997134049327,172950468300847,1491054690345005,1491046133964845,1487210728202285,1438347137945647,366258623651885,1491046092185645,1487210694778925,1438347112878127,225521101905965,1487197860208685,1438336417402927,225508267335725,1434503159091247,361315133235245,172813566218287,1438484290641965,1438475734261805,1434640328499245,313688223948845,1438475692482605,1434640295075885,172950702202925,1434627460505645,172937867632685,308744733532205] = true := by decide +kernel
private theorem s_10_22_4_5 : cs 10 23410702144230 4 1 0 (A 11) [1456076492439715,1456072214249635,1453881780928675,612755385680035,1456075957665955,1455870604542115,1438484307443875,1456071679475875,1453881246154915,612754850906275,1455866326352035,1453675893031075,612549497782435,1438480029253795,1436289595932835,595163200684195,1456072180826275,1453881747505315,612755352256675,1453868912935075,612742517686435,608361651044515,1456071646052515,1453881212731555,612754817482915,1453868378161315,612741982912675,608361116270755,1455866292928675,1453675859607715,612549464359075,1453663025037475,612536629788835,608155763146915,1438479995830435,1436289562509475,595163167260835,1436276727939235,595150332690595,590769466048675] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_22_4_6 : cs 10 23410702144230 4 0 1 (A 11) [608361649996195,612742516638115,1453868911886755,612755351208355,1453881746456995,1456072179777955,612755384631715,1453881779880355,1456072213201315,1491191876618289,1456076491391395,608360847835555,612741714477475,1453868109726115,612754549047715,1453880944296355,1456071377617315,612754582471075,1453880977719715,1456071411040675,1456075689230755,608087043670435,612467910312355,1453594305560995,612480744882595,1453607140131235,1455797573452195,612480778305955,1453607173554595,1455797606875555,1455801885065635,573177280004515,577558146646435,1418684541895075,577570981216675,1418697376465315,1420887809786275,577571014640035,1418697409888675,1420887843209635,1420892121399715] = true := by decide +kernel
private theorem s_10_22_5_7 : cs 10 23410702144230 5 683 0 (A 11) [] = true := by decide +kernel
private theorem v_10_22 : validForS 8 70781333153792 10 23410702144230 (A 11) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_3_3
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_3_4
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_4_5
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_4_6
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 683 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_22_5_7
private theorem s_10_23_0_0 : cs 10 23479155250861 0 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_23_1_1 : cs 10 23479155250861 1 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_23_2_2 : cs 10 23479155250861 2 0 0 (A 11) [1491191876618291,1491191859906611,1491183303526451,1355438840975411,366395793213491,1358733063004211,1358732528230451,1358527175106611,1420892121405491,1491191858862131,1358732511518771,1358527158394931,1420892104693811,1491183302481971,1491182767708211,1358518602014771,1420883548313651,1355438839930931,1355438305157171,1355232952033331,1285139085762611,233936979599411,233936444825651,233731091701811,296096038000691] = true := by decide +kernel
private theorem s_10_23_3_3 : cs 10 23479155250861 3 1 0 (A 11) [1491191876618293,1358733064048693,1491191609231413,1358728785858613,1491054707148853,1355438840975413,1438484307445813,515411957289013,1491191859906613,1491183303526453,1487897653545013,366395793213493,1491191592519733,1358728752435253,1491054690437173,1355438824263733,1438484290734133,233936963932213,1491183036139573,1491046134057013,1355430267883573,1438475734353973,233928407552053,1487897386158133,1487760484075573,1435190084372533,511018222653493,366395525826613,366258623744053,313688224041013] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_23_3_4 : cs 10 23479155250861 3 0 1 (A 11) [1358733063004213,1491191607142453,1358728784814133,1491054705059893,1355438839930933,1420892120361013,233936979599413,1358732528230453,1358527175106613,1288433308835893,1358728250040373,1491053902899253,1355438305157173,1420891585587253,515411421470773,1358522896916533,1355232952033333,1420686232463413,515206068346933,1288429030645813,1285139085762613,445112202076213,1491191590430773,1358728751390773,1491054688348213,1355438823219253,1420892103649333,233936962887733,1358728216617013,1491053886187573,1355438288445493,1420891568875573,233936428113973,1358522863493173,1355232935321653,1420686215751733,233731074990133,1288428997222453,1285139069050933,163637208719413,1491183034050613,1491046131968053,1355430266839093,1420883547269173,233928406507573,1491045329807413,1355429732065333,1420883012495413,233927871733813,1355224378941493,1420677659371573,233722518609973,1285130512670773,163628652339253,1487897384069173,1487760481986613,1417597897287733,511018221609013,1487759679825973,1417597362513973,511017686835253,1417392009390133,510812333711413,440718467440693,366395523737653,366258621655093,296096036956213,366257819494453,296095502182453,295890149058613] = true := by decide +kernel
private theorem s_10_23_4_5 : cs 10 23479155250861 4 1 0 (A 11) [1208625978212517,1208613143642277,926051523428517,645676058345637,1208625710825637,1208488808743077,1155918409040037,1208612876255397,926051256041637,645675790958757,1208475974172837,1155905574469797,925914353959077,645538888876197,873343954256037,592968489173157,1490088053440677,1207526449938597,645676008210597,1207509337178277,645658895450277,643477035221157,1490087786053797,1207526182551717,645675740823717,1489950883971237,1437380484268197,1207389280469157,645538838741157,1154818880766117,592968439038117,1207509069791397,645658628063397,1207372167708837,645521725980837,1154801768005797,592951326277797,643476767834277,643339865751717,590769466048677] = true := by decide +kernel
private theorem s_10_23_4_6 : cs 10 23479155250861 4 2 1 (A 11) [1341209327972517,1358595892457637,1306025492754597,1341205049782437,1339014616461477,497888221212837,1358591614267557,1306021214564517,1356401180946597,515274785697957,1303830781243557,462704385994917,1358595090296997,1306024690593957,1305750886428837,1358590812106917,1306020412403877,1356400378785957,515273983537317,1303829979082917,462703583834277,1305746608238757,1303556174917797,462429779669157] = true := by decide +kernel
private theorem s_10_23_4_7 : cs 10 23479155250861 4 0 3 (A 11) [1490087783442597,1207526179940517,645675738212517,1489950881360037,1437380481656997,1207389277857957,645538836129957,1154818878154917,592968436426917,1358590770327717,1306020370624677,1356400337006757,515273941758117,1303829937303717,462703542055077,1305746566459557,1303556133138597,462429737889957,1207509067180197,645658625452197,1207372165097637,645521723369637,1154801765394597,592951323666597,1207371229243557,645520787515557,1154800829540517,592950387812517,1303541159473317,462414764224677,643476765223077,643339863140517,590769463437477,643338927286437,590768527583397,590460497897637] = true := by decide +kernel
private theorem s_10_23_5_8 : cs 10 23479155250861 5 0 0 (A 11) [1491191876618295,1358733064048695] = true := by decide +kernel
private theorem v_10_23 : validForS 8 70781333153792 10 23479155250861 (A 11) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_3_3
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_3_4
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_4_5
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_4_6
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_4_7
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_10_23_5_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_0 : ca 11 23666174047341868 (A 12) [712315456,712446528,727126592,1257542176,1257673248] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_1 : ca 11 23736850414457483 (A 12) [1898492992,821220512,5406895120,5446485520] = true := by decide +kernel
private theorem s_11_2_0_0 : cs 11 23736919136031395 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_2_1_1 : cs 11 23736919136031395 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_2_2_2 : cs 11 23736919136031395 2 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_2_3_3 : cs 11 23736919136031395 3 0 0 (A 12) [4072945160,3983680520,3983680520,4072945160,4072945160,5946378770,5946140690,3797363720,3797117960,26260989827155969,17209876871743489,10480934412453889,10480865709754369,16929570109360129,16929501406660609,10200558947371009,10200490244671489] = true := by decide +kernel
private theorem s_11_2_4_4 : cs 11 23736919136031395 4 0 0 (A 12) [1801794816,6082668050,6082668050,4072945160,4072945160,3979748360,3983680520,3979748360,1290179840,3983680520,6088566290,6088566290,26260989827155971,21774982385829891,26260886773106691,21774879331780611,783756416,2806191904,5954243090,5954243090,26260989827155973,21774982385829893,5954243090,4973096480,5954243090,3815058440,2396410400,3815058440,3815058440,3309506176,3815058440,10480934412453893,10480865709754373,3797340680] = true := by decide +kernel
private theorem s_11_2_5_5 : cs 11 23736919136031395 5 1407 0 (A 12) [] = true := by decide +kernel
private theorem s_11_2_6_6 : cs 11 23736919136031395 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_2 : validForS 8 70781333153792 11 23736919136031395 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_4_4
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1407 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_5_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_2_6_6
private theorem s_11_3_0_0 : cs 11 23736850414491309 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_3_1_1 : cs 11 23736850414491309 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_3_2_2 : cs 11 23736850414491309 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_3_3_3 : cs 11 23736850414491309 3 0 0 (A 12) [2977051654,2977051654,2973119494,2977051654,2977051654,3004446214,3008378374,2977051654,2973119494,2977051654,3004446214,3008378374,2977068034,2977068034,2973135874,2977068034,1903342594,1903342594,1899410434,1903342594,1798771714,1802834434,1800876034,1802719234,2977068034,3004462594,3008394754,1903342594,1930737154,1934669314,1798771714,1800876034,1802834434,1802719234,2977068034,2973135874,2977068034,1903342594,1899410434,1903342594,1798771714,1800876034,1802834434,1802719234,3004462594,3008394754,1930737154,1934669314,1798771714,1800876034,1802834434,1802719234] = true := by decide +kernel
private theorem s_11_3_4_4 : cs 11 23736850414491309 4 1 0 (A 12) [2738951974,2741056774,2738951974,2741056774] = true := by decide +kernel
private theorem s_11_3_4_5 : cs 11 23736850414491309 4 0 1 (A 12) [2806060834,729100384,1800868354,1800868354,1802842114,1802842114,1799427874,1800868354,5216306720,1800868354,2808165634,1801532674,1802842114,4643767840,1802842114,2806060834,1799427874,2808165634,1801532674] = true := by decide +kernel
private theorem s_11_3_5_6 : cs 11 23736850414491309 5 1941 0 (A 12) [] = true := by decide +kernel
private theorem s_11_3_6_7 : cs 11 23736850414491309 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_3 : validForS 8 70781333153792 11 23736850414491309 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1941 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_3_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_4 : ca 11 23948508029864301 (A 12) [760417888,1832193538,1834421762,1834159618,1834159618,660017888,1894962178,661991616,1894962178,26260989827155975,1903113410,1970221250,1898935490,1966043330] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_5 : ca 11 23948473940658469 (A 12) [1903113408,1832193568,750030432,26260989827155977,761984128,1365980288,26260989827155979,24141648826533899,26260989827155981] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_6 : ca 11 23948508029848940 (A 12) [5478034448,660017888,821195840,829584448,1353880608] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_7 : ca 11 23930984702742821 (A 12) [781627488,728820864,2838383648,16222801024844931,26260989827155983,17197852384831503,26260985548965903,5510466624,17197848106641423] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_8 : ca 11 23930984702742822 (A 12) [1265970304,1230424608,687254592,689359424,728820864,3289467432] = true := by decide +kernel
private theorem s_11_9_0_0 : cs 11 23948506021826925 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_1_1 : cs 11 23948506021826925 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_2_2 : cs 11 23948506021826925 2 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_3_3 : cs 11 23948506021826925 3 0 0 (A 12) [26260989827155985,14533162508126225,3030912555767825,15151973557905425,2562148728680465,16709391101902865,10051262060709905,9447775621398545,12469633741467665,21437028205467665,7048669528147985] = true := by decide +kernel
private theorem s_11_9_4_4 : cs 11 23948506021826925 4 0 0 (A 12) [12767542872417419,7699043635970703,8225837502169743,1265970304,2333397568,2834771008,2880829318681739,15099394601812623,25643056288508943,24140544977996939,16427924714959499,5007403072,25963090895470863,14308598738467979,25118459273315343,1869951008,785716832,3870765088,16335839880217739,19040869126720139,4404891168,15133286423079183,26259885383027339,25664028295594383,14814568615411983,10648511101043339,19317549750780303,25399049767129739,6145876576,13973236598473743,5578838048,19035662589107339,3358919232] = true := by decide +kernel
private theorem s_11_9_5_5 : cs 11 23948506021826925 5 2047 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_6_6 : cs 11 23948506021826925 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_9 : validForS 8 70781333153792 11 23948506021826925 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_4_4
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_5_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_10 : ca 11 23930982554997048 (A 12) [4941608000,1699690016,1196111392,655029824,3867881504,2760846368] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_11 : ca 11 23948782917145118 (A 12) [728575552] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_12 : ca 11 23948782917129813 (A 12) [1259786976,5975239186,5975255566,4901530126,5975239186,5975255566,4901530126,655790816,5944043026,5944059406,4870333966,5944043026,5944059406,4870333966,4876170766,4876170766,4876232206,4876170766] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_13 : ca 11 23948782916129941 (A 12) [2921936390,2921951750,2921936390,2921951750,693308000,2741970950,2741970950,2741970950,2741970950,5954103826,5954103826,5954119186,2734068230,5954119186,6144789106,6079917586,6079917586,26260989825618059,25980614360535179,21774982384291979,21494606919209099,6017003026,4071388736,26260989157150859,2986931750,21774981715824779,6017003026,25980613692067979,2986931750,21494606250741899] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_14 : ca 11 23948782917144798 (A 12) [4905907726,4905907726,4905907726,4909839886,4909839886,4909839886,4872361486,4872361486,4872361486,624226496,626463456,626447072,622252768,1358091266,1290998786,1291014146,1322333698,1294930946,1294946306,1322349058,1299125250,1299140610,626463456,626447072,622252768,4876293646,4876293646,4876293646,1358091266,1322333698,1322349058,1290998786,1294930946,1299125250,1291014146,1294946306,1299140610,6144666226,6211775086,5205142126,6144666226,6144666226,6211775086,6211775086,5205142126,5205142126] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_15 : ca 11 23948782917141662 (A 12) [4909839886,4909839886,4909839886,4873144846,626463456,795914816,625678112,625678048,625677024,1121407712,1121391328,5954226706,5958421006,4888873486,6079909426,6079909426,6079910446,1792447200,5006169646,6079910446,5006169646] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_16 : ca 11 23948782916125846 (A 12) [5983579666,1358091296,625678112,817009728,26260989827155987,25980614362073107,21774982385829907,21494606920747027,5954226706,5954249746,5954249746,26242371142387979,1855378080,17270356259735819,25681620212222219,17209871818109573,16709605329570059] = true := by decide +kernel
private theorem s_11_17_0_0 : cs 11 23948851638719637 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_17_1_1 : cs 11 23948851638719637 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_17_2_2 : cs 11 23948851638719637 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_17_3_3 : cs 11 23948851638719637 3 0 0 (A 12) [2929078790,3001562630,2938648070,2942841350,2929078790,3001562630,2938648070,2942841350,2929078790,3001562630,2938648070,2942841350,1802692610,1798760450,1802692610,1802692610,1802692610,1798760450,1798760450,1802692610,1802692610,2929095170,3001579010,2938664450,2942857730,1855369730,1927853570,1864939010,1869132290,2929095170,3001579010,2938664450,2942857730,1855369730,1927853570,1864939010,1869132290,2929095170,3001579010,2938664450,2942857730,1855369730,1927853570,1864939010,1869132290] = true := by decide +kernel
private theorem s_11_17_4_4 : cs 11 23948851638719637 4 1 0 (A 12) [5205788206,1792447202,1796641506,1800835810,1855378082,1855394466,1855410850,1858680482,1862874786,1867069090,1858695842,1862890146,1867084450,2799080162,2929119842,2919854630,2919839270,2932422242,2929070630,2932437602,2803274466,2929136226,2919854630,2919839270,2936616546,2929070630,2936631906,2807468770,2929152610,2919854630,2919839270,2940810850,2929070630,2940826210] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_17_4_5 : cs 11 23948851638719637 4 0 1 (A 12) [1798760450,1802692610,728950880,1802446850,1798760450,1802692610,1798760450,1788220130,1802692610,1802446850,1802446850,2731971302,2929119782,2919854690,2919839330,2932422182,2929070690,2932437542,3864472096,1846112930,1846097570,1855328930,2736165606,2929136166,2919854690,2919839330,2936616486,2929070690,2936631846,1846112930,1846097570,1855328930,2740359910,2929152550,2919854690,2919839330,2940810790,2929070690,2940826150,1846112930,1846097570,1855328930] = true := by decide +kernel
private theorem s_11_17_5_6 : cs 11 23948851638719637 5 1375 0 (A 12) [] = true := by decide +kernel
private theorem s_11_17_6_7 : cs 11 23948851638719637 6 1375 0 (A 12) [] = true := by decide +kernel
private theorem v_11_17 : validForS 8 70781333153792 11 23948851638719637 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1375 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1375 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_17_6_7
private theorem s_11_18_0_0 : cs 11 23983967557701781 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_18_1_1 : cs 11 23983967557701781 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_18_2_2 : cs 11 23983967557701781 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_18_3_3 : cs 11 23983967557701781 3 0 0 (A 12) [2989028870,2921936390,2921951750,2989028870,2921936390,2921951750,2989028870,2921936390,2921951750,2158785794,2158785794,2158785794,2159047874,2159308994,2159047874,2159308994,2159047874,2159308994,2422920194,2355827714,2355843074,2994927110,2994927110,2994927110,2426852354,2359759874,2359775234,2422920194,2355827714,2355843074,2927834630,2927834630,2927834630,2426852354,2359759874,2359775234,2422920194,2355827714,2355843074,2927849990,2927849990,2927849990,2426852354,2359759874,2359775234] = true := by decide +kernel
private theorem s_11_18_4_4 : cs 11 23983967557701781 4 1 0 (A 12) [26260989827155989,26260989827155991,26259894610495511,25699143680329751,24141648825489431,17209871818107653,17207133776456453,16225819648666373,24124125358921751,10498384122686213,10495646081035013,9514331953244933,15152110476269591,21713402726001413,21710664684350213,20729350556560133,26260989559769111,23575851408907013,23532042742487813,7831016697846533,26259894343108631,23156383427943173,23112574761523973,7411548716882693,25699143412942871,23857322090650373,23813513424231173,8112487379589893] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_18_4_5 : cs 11 23983967557701781 4 0 1 (A 12) [2693674790,2158785794,2693674790,2158785794,2693936870,1788228320,2694197990,2693936870,2158785794,2694197990,2159047874,2693674790,2159047874,2159308994,682913984,2159308994,2693936870,2159047874,2159308994,2694197990,24141648808716311,17209871860040453,17207133818389253,16225819690599173,17209873196974853,17207135155323653,16225821027533573,24124125342148631,10498384164619013,10495646122967813,9514331995177733,10498385501553413,10495647459902213,9514333332112133,15152110459496471,21713402767934213,21710664726283013,20729350598492933,21713404104868613,21710666063217413,20729351935427333] = true := by decide +kernel
private theorem s_11_18_5_6 : cs 11 23983967557701781 5 31 0 (A 12) [] = true := by decide +kernel
private theorem s_11_18_6_7 : cs 11 23983967557701781 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_18 : validForS 8 70781333153792 11 23983967557701781 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 31 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_18_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_19 : ca 11 23948851638716949 (A 12) [4901484046,4901500426,3827774986,3827790346,4901484046,4901500426,3827774986,3827790346,651596512,651596512,651596448,651595424,728313440,651333280,651596448,651595424,651333280,4876170766,4880365066,3810817546,3815010826,1854714370,1787621890,1787637250,1802317314,1858646530,1791554050,1791569410,1802055170,4876170766,4880365066,3810817546,3815010826,1854714370,1787621890,1787637250,1802317314,1858646530,1791554050,1791569410,1802055170,1792447202,4067828746,1859556002,1926663842,1993510562,1788269282,1855378082,1922485922,1989332642] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_20 : ca 11 23948782885685340 (A 12) [1792447200,1263997664,2928702016,618091232,1326756384,785674816,5954495506,5958689806,4889142286,660001504,1854714400,5954495506,5958689806,4889142286] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_21 : ca 11 23948920360294953 (A 12) [2723622406,3828773386,3828773386,3828773386,3828789766,2755064326,2755079686,2754833926,3828789766,2755064326,2755079686,2754833926,3828789766,2755064326,2755079686,2754833926] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_22 : ca 11 23948920360294923 (A 12) [1869132292,1869132292,1869132292,1802039812,1802055172,1802055172,1802039812,1802055172,1802055172,1802039812,1802055172,1802055172,4067836426,3796333066,4870026766,4870043146,3796317706,3796333066,3796333066,4870026766,4870043146,3796317706,3796333066,3796333066,4870026766,4870043146,3796317706,3796333066,3798299146,4871992846,4872009226,3798283786,3798299146,3798299146,4871992846,4872009226,3798283786,3798299146,3798299146,4871992846,4872009226,3798283786,3798299146,1927853572,1864939012,1869132292,1927853572,1927853572,1864939012,1869132292,1864939012,1869132292,1797846532,1802039812,1265184352,1802055172,1797846532,1802039812,1802055172,1797846532,1802039812,1802055172] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_23 : ca 11 23948920360293929 (A 12) [3828773386,3828773386,3828789766,2755064326,2755079686,2755079686,2754833926,3828789766,2755064326,2755079686,2754833926,3797316106,3797316106,3797332486,2723622406,2723607046,2723622406,2723376646,3797332486,2723607046,2723622406,2723376646,3815010826,3815027206,2741301766,2741317126,2741317126,3815010826,3815027206,2741301766,2741317126,2741317126,3815010826,3815027206,2741301766,2741317126,2741317126,3815010826,3815027206,2741301766,2741317126,2741317126] = true := by decide +kernel
private theorem s_11_24_0_0 : cs 11 23948989081869880 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_1_1 : cs 11 23948989081869880 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_2_2 : cs 11 23948989081869880 2 0 0 (A 12) [1802644996,1802644996,1802644996,1802644996,1802653186,1265790466,1198697986,1198713346,1194781186,1198713346,1802653186,1265790466,1198697986,1198713346,1194781186,1198713346,1802653186,1265790466,1198697986,1198713346,1194781186,1198713346,1802653186,1265790466,1198697986,1198713346,1194781186,1198713346] = true := by decide +kernel
private theorem s_11_24_3_3 : cs 11 23948989081869880 3 1 0 (A 12) [2924884486,2924884486,2924884486,2924884486,2926981636,1857434116,1802644996,1794519556,1802644996,1798712836,1802644996,1802644996,2926981636,1857434116,1794519556,1802644996,1798712836,1802644996,1802644996,2926981636,1857434116,1794519556,1798712836,1802644996,1802644996,2926981636,1857434116,1794519556,1798712836,1802644996] = true := by decide +kernel
private theorem s_11_24_3_4 : cs 11 23948989081869880 3 2 1 (A 12) [2926989826,1857442306,1802653186,1794527746,1802653186,1798721026,1802653186,1802653186,2926989826,1857442306,1794527746,1802653186,1798721026,1802653186,1802653186,2926989826,1857442306,1794527746,1798721026,1802653186,1802653186,2926989826,1857442306,1794527746,1798721026,1802653186] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_24_3_5 : cs 11 23948989081869880 3 0 3 (A 12) [1320579586,1265790466,1257665026,1265790466,1261858306,1265790466,1265790466,1198697986,1190572546,1198697986,1194765826,1198697986,1198697986,1198713346,1194781186,1198713346,1198713346,1194781186,1198713346,1198713346,1194781186,1194781186,1198467586,1198713346,1198713346,1320579586,1257665026,1265790466,1261858306,1265790466,1265790466,1190572546,1198697986,1194765826,1198697986,1198697986,1198713346,1194781186,1198713346,1198713346,1194781186,1194781186,1198467586,1198713346,1198713346,1320579586,1257665026,1261858306,1265790466,1265790466,1190572546,1194765826,1198697986,1198697986,1194781186,1198713346,1198713346,1194781186,1198467586,1198713346,1320579586,1257665026,1261858306,1265790466,1190572546,1194765826,1198697986,1194781186,1198713346,1198467586] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_24_4_6 : cs 11 23948989081869880 4 1 0 (A 12) [1265184354,1265446498,1265708642,1265970786,1318498914,1251406434,1251421794,1251176034,1322693218,1255600738,1255616098,1255370338,1326887522,1259795042,1259810402,1259564642,1331081826,1263989346,1264004706,1263758946,1855369794,1788277314,1788292674,1788046914,2794910274,2794925634,2794679874,3868666434,3868420674,4941900354,1859564098,1792471618,1792486978,1792241218,2799104578,2799119938,2798874178,3872860738,3872614978,4946094658,1863758402,1796665922,1796681282,1796435522,2803298882,2803314242,2803068482,3877055042,3876809282,4950288962,1867952706,1800860226,1800875586,1800629826,2807493186,2807508546,2807262786,3881249346,3881003586,4954483266] = true := by decide +kernel
private theorem s_11_24_4_7 : cs 11 23948989081869880 4 2 1 (A 12) [3860277826,2786537026,2786291266,2786537026,1779904066,1779658306,1779904066,1802636866,1798704706,1794511426,3860277826,2786537026,2786291266,2786537026,1779904066,1779658306,1779904066,1802636866,1798704706,1794511426,3860277826,2786537026,2786291266,2786537026,1779904066,1779658306,1779904066,1802636866,1798704706,1794511426,3860277826,2786537026,2786291266,2786537026,1779904066,1779658306,1779904066,1802636866,1798704706,1794511426] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_24_4_8 : cs 11 23948989081869880 4 0 3 (A 12) [1243033186,1242787426,1243033186,1265765986,1261833826,1257640546,1264660066,1264660066,1264660066,661842496,1265819746,1243033186,1242787426,1243033186,1265765986,1261833826,1257640546,1264660066,1264660066,1264660066,1265819746,1243033186,1242787426,1243033186,1265765986,1261833826,1257640546,1264660066,1264660066,1264660066,1265819746,1243033186,1242787426,1243033186,1265765986,1261833826,1257640546,1264660066,1264660066,1264660066,1265819746] = true := by decide +kernel
private theorem s_11_24_5_9 : cs 11 23948989081869880 5 1367 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_6_10 : cs 11 23948989081869880 6 1367 0 (A 12) [] = true := by decide +kernel
private theorem v_11_24 : validForS 8 70781333153792 11 23948989081869880 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_3_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_3_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_4_6
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_4_7
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_4_8
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1367 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_5_9
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1367 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_6_10
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_25 : ca 11 24019152198259363 (A 12) [26260989827155993,26260989827155995,26260921376114715,26225874442979355,10648511117887515,26260985548965915,26258795115644955,23298327719282715,26260917097924635,26258726664603675,23298259268241435,26225870164789275,26223679731468315,23263212335106075,10648506839697435,10646316406376475,11924531012241435] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_26 : ca 11 24019152198259339 (A 12) [26260989827155997,26259894610495517,25699143680329757,26260921376114717,26225874442979357,12767852119001117,26259826159454237,26224779226318877,12766756902340637,25699075229288477,25664028296153117,12206005972174877,26260989827155999,26260989827156001,26260921376114721,26225874442979361,12767852119001121,26260989827156003,26260921376114723,26225874442979363,12767852119001123,26259894610495523,26259826159454243,26224779226318883,12766756902340643,25699143680329763,25699075229288483,25664028296153123,12206005972174883,26260989810444321,26260921359403041,26225874426267681,12767852102289441,26260989810444323,26259894593783843,25699143663618083,26260921359403043,26259826142742563,25699075212576803,26225874426267683,26224779209607203,25664028279441443,12767852102289443,12766756885628963,12206005955463203,26260989827156005,25694187337029911,26243466360588325,24993248674322711,12767852119001125,26259894610495525,25699143680329765,26242371143927845,25412716655286551,12766756902340645,25681620213762085,12206005972174885,25694118885988631,26225805991938085,24993180223281431,12767783667959845,25659071952853271,26260989827156007,12201049628875031,24958133290146071,12732736734824485,11500110966167831,26224710775277605,25412648204245271,12766688451299365,25377601271109911,12731641518164005,11919578947131671,25663959845111845,12205937521133605,12170890587998245] = true := by decide +kernel
private theorem s_11_27_0_0 : cs 11 24019220919834285 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_27_1_1 : cs 11 24019220919834285 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_27_2_2 : cs 11 24019220919834285 2 0 0 (A 12) [26260989827156009,26260989810444329,26260981254064169,26257695604082729,25136193743751209,26260989826111529,26260989291337769,26260783938213929,26190690071943209,3760652865312809,26260989809399849,26260989274626089,26260783921502249,26190690055231529,3760652848601129,26260981253019689,26260980718245929,26260775365122089,26190681498851369,3760644292220969,26257695603038249,26257695068264489,26257489715140649,26187395848869929,3757358642239529,25136193742706729,25136193207932969,25135987854809129,25065893988538409,2635856781908009] = true := by decide +kernel
private theorem s_11_27_3_3 : cs 11 24019220919834285 3 1 0 (A 12) [26260989827156011,26260989827156013,26260989559769131,26260985548965933,26260852657686571,26257695604082733,26208282257983531,25417668720396333,8264252492679211,26260989810444331,26260981254064171,26257695604082731,25136193743751211,26260989543057451,26260985515542573,26260852640974891,26257695587371053,26208282241271851,25136193727039533,8264252475967531,26260980986677291,26260844084594731,26257687030990893,26208273684891691,25136185170659373,8264243919587371,26257695336695851,26257558434613291,26204988034910251,25413274985760813,8260958269605931,25136193476364331,25136056574281771,25083486174578731,7139456409274411] = true := by decide +kernel
private theorem s_11_27_3_4 : cs 11 24019220919834285 3 2 1 (A 12) [26260989826111533,26260989557680171,26260985547921453,26260852655597611,26257695603038253,26190690070898731,25136193742706733,3760652864268331,26260989291337773,26260783938213933,26190690071943213,3760652865312813,26260985013147693,26260851853436971,26257695068264493,26190689536124971,25417668184578093,3760652329494571,26260779660023853,26257489715140653,26190484183001131,25417462831454253,3760446976370731,26190685793753133,26187395848869933,25347368965183533,8176360551426091,3760648587122733,3757358642239533,2917331758553133] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_27_3_5 : cs 11 24019220919834285 3 0 3 (A 12) [26260989540968491,26260985514498093,26260852638885931,26257695586326573,26190690054187051,25136193725995053,3760652847556651,26260984979724333,26260851836725291,26257695051552813,26190689519413291,25136193191221293,3760652312782891,26260779626600493,26257489698428973,26190484166289451,25135987838097453,3760446959659051,26190685760329773,26187395832158253,25065893971826733,8176360534714411,3760648553699373,3757358625527853,2635856765196333,26260980984588331,26260844082505771,26257687029946413,26190681497806891,25136185169614893,3760644291176491,26260843280345131,26257686495172653,26190680963033131,25136184634841133,3760643756402731,26257481142048813,26190475609909291,25135979281717293,3760438403278891,26187387275778093,25065885415446573,8176351978334251,3757350069147693,2635848208816173,26257695334606891,26257558432524331,26187395847825451,25413274984716333,3757358641195051,26257557630363691,26187395313051691,25413274449942573,3757358106421291,26187189959927851,25413069096818733,3757152753297451,25342975230548013,8173066328352811,2912938023917613,25136193474275371,25136056572192811,25065893987493931,2635856780863531,25136055770032171,25065893452720171,2635856246089771,25065688099596331,2635650892965931,7051564468021291] = true := by decide +kernel
private theorem s_11_27_4_6 : cs 11 24019220919834285 4 3 0 (A 12) [25978423928750247,26260989827156015,25978411094180007,26260921376114735,25695849473966247,26225874442979375,25415474008883367,3760652865312815,25978423661363367,25978286759280807,25925716359577767,7981686594273447,25978410826793127,26260920841340975,25695849206579367,26225873908205615,25415473741496487,8264252225292335,25978273924710567,25925703525007527,7981673759703207,25695712304496807,26208145088514095,25415336839413927,8264115323209775,25643141904793767,7699112139489447,25362766439710887,8211544923506735,7418736674406567] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_27_4_7 : cs 11 24019220919834285 4 1 2 (A 12) [26260989810444335,26259886003978407,26260921359403055,25977324400476327,26225874426267695,25415473958748327,3760652848601135,26260981254064175,26257695604082735,25136193743751215,26260912803022895,25977307287716007,26225865869887535,25415456845988007,3760644292220975,26257627153041455,26222580219906095,25413274985758887,12764557895927855,25136125292709935,25101078359574575,2635856781908015,26259885736591527,26260920824629295,25977324133089447,26225873891493935,25415473691361447,8264252208580655,26259748834508967,26207178434805927,8263148669501607,25977187231006887,26208145071802415,25415336789278887,8264115306498095,25924616831303847,7980587065999527,25362766389575847,8211544906795055,7418736624271527,26260912268249135,25977307020329127,26225865335113775,25415456578601127,8264243652200495,25977170118246567,26208136515422255,25415319676518567,8264106750117935,25924599718543527,7980569953239207,25362749276815527,8211536350414895,7418719511511207,26257626618267695,26222579685132335,25413274718372007,8260958002219055,26204850865440815,25413137816289447,8260821100136495,25360567416586407,8208250700433455,7416537651282087,25136124757936175,25101077824800815,7139456141887535,25083349005109295,7139319239804975,7086748840101935] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_27_4_8 : cs 11 24019220919834285 4 2 1 (A 12) [25978423658752167,25978286756669607,25925716356966567,7981686591662247,25978410824181927,26260920838207535,25695849203968167,26190689802467375,25415473738885287,3760652595836975,25978273922099367,25925703522396327,7981673757092007,25695712301885607,26190552900384815,25415336836802727,3760515693754415,25643141902182567,7699112136878247,25362766437099687,3690353109055535,7418736671795367,25978285820815527,25925715421112487,7981685655808167,25925407391426727,7981377626122407,7884998560000167,25978272986245287,25925702586542247,7981672821237927,25695711366031527,26190552098224175,25415335900948647,3760514891593775,25643140966328487,7699111201024167,25362765501245607,8176360015607855,7418735735941287,25925394556856487,7981364791552167,25642832936642727,7698803171338407,25362457471559847,8176154662484015,7418427706255527,7884985725429927,7602424105216167,7322048640133287] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_27_4_9 : cs 11 24019220919834285 4 4 3 (A 12) [26259885733980327,26260920821495855,25977324130478247,26190689785755695,25415473688750247,3760652579125295,26259748831897767,26207178432194727,8263148666890407,25977187228395687,26190552883673135,25415336786667687,3760515677042735,25924616828692647,7980587063388327,25362766386964647,3690353092343855,7418736621660327,26260912265115695,25977307017717927,26190681229375535,25415456575989927,3760644022745135,25977170115635367,26190544327292975,25415319673907367,3760507120662575,25924599715932327,7980569950628007,25362749274204327,3690344535963695,7418719508900007,26257626615134255,26187395579394095,25413274715760807,3757358372763695,26187258677311535,25413137813678247,3757221470681135,25360567413975207,12676665953630255,7416537648670887,25136124754802735,25065893719062575,2635856512432175,25065756816980015,2635719610349615,2565557025650735] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_27_4_10 : cs 11 24019220919834285 4 0 7 (A 12) [26259747896043687,26207177496340647,8263147731036327,25977186292541607,26190552081512495,25415335850813607,3760514874882095,25924615892838567,7980586127534247,25362765451110567,8176359998896175,7418735685806247,26206869466654887,8262839701350567,25924307863152807,7980278097848487,25362457421424807,8176154645772335,7418427656120487,8166460635228327,7883899031726247,7322048589998247,25977169179781287,26190543525132335,25415318738053287,3760506318501935,25924598780078247,7980569014773927,25362748338350247,8176351442516015,7418718573045927,25924290750392487,7980260985088167,25362440308664487,8176146089392175,7418410543360167,7883881918965927,7322031477237927,26187257875150895,25413136877824167,3757220668520495,25360566478121127,8173065792534575,7416536712816807,25360258448435367,8172860439410735,7416228683131047,7319849617008807,25065756014819375,2635718808188975,7051563932203055,7051358579079215] = true := by decide +kernel
private theorem s_11_27_5_11 : cs 11 24019220919834285 5 1 0 (A 12) [] = true := by decide +kernel
private theorem s_11_27_5_12 : cs 11 24019220919834285 5 2 1 (A 12) [26260989827156017] = true := by decide +kernel
private theorem s_11_27_5_13 : cs 11 24019220919834285 5 0 3 (A 12) [] = true := by decide +kernel
private theorem s_11_27_6_14 : cs 11 24019220919834285 6 1365 0 (A 12) [26260989827156019] = true := by decide +kernel
private theorem v_11_27 : validForS 8 70781333153792 11 24019220919834285 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_3_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_3_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_4_6
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_4_7
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_4_8
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_4_9
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_4_10
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_5_11
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_5_12
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_5_13
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1365 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_27_6_14
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_0 : ca 12 48589974475292037716 (A 13) [745445440,780955712,745445440,4645607434,2979221088,1855156384,2474144960,5689093248,4987737696,6613177348,1356418720,4466249220,3529070208,5545734208,5183548544,2939449408,2939449408,5013720672,2973267008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_0_0 : cs 12 48589991796626706526 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_1_1 : cs 12 48589991796626706526 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_2_2 : cs 12 48589991796626706526 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_3_3 : cs 12 48589991796626706526 3 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_4_4 : cs 12 48589991796626706526 4 0 0 (A 13) [1796666496,1796404352,1796404352,2329121888,2329384032,2329121888,1802695808,2928963648,1796666496,2329384032,2962781248,5494867978,1796404352,2329121888,5494867978,754022464,762263616,754006080,754022464,1286559776,754006080,3297990688,3298252832,3297990688,3298252832,1286690848,3297990688,762263616,6497700868,6497700868,3832983584,1331212320,3832983584,3832721440,3832721440,3832721440,4340420100,795684928,4340420100,2476004960,6581955604,6581955604,4401483274,4401483274,1930098304] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_5_5 : cs 12 48589991796626706526 5 2815 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_1_6_6 : cs 12 48589991796626706526 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_1 : validForS 8 70781333153792 12 48589991796626706526 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2815 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_1_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_0_0 : cs 12 48589991796628804182 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_1_1 : cs 12 48589991796628804182 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_2_2 : cs 12 48589991796628804182 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_3_3 : cs 12 48589991796628804182 3 0 0 (A 13) [2476004960,762263616,6723646468,3380950530,6723646468,3380965890,6623007748,3380950530,6623007748,3380965890] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_4_4 : cs 12 48589991796628804182 4 1 0 (A 13) [2476004960,1930753664,1855287456,1855271072,1924462208,2476004960,5549690976,5549690976,1924462208,6009163282,1869951136,6009163282,5577414720,5213056130,5545687104,5545685056,5219347586,5577414720,6219689090,5545687104,6225980546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_4_5 : cs 12 48589991796628804182 4 0 1 (A 13) [1292851232,762263616,1292851232,1286559776,762263616,1286559776,1494133792,1286559776,1494133792,764826240,3298252832,3297990688,758028352,762222656,758028352,3298252832,1413009568,3297990688,762222656,758028352,3035830468,3036092612,2356630048,2356762144,2356761120,3596096130,4077155872,3528988290,6644839588,6587503148,6644839588,6587504172,4650358948,4654553252,2356762144,2356761120,3596096130,4070864416,3528988290,6713037988,6593794604,6713037988,6593795628,4401483274,4401483274,1862842144,3949097024,3944902720,4070864416] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_5_6 : cs 12 48589991796628804182 5 2671 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_2_6_7 : cs 12 48589991796628804182 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_2 : validForS 8 70781333153792 12 48589991796628804182 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_4_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2671 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_5_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_2_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_0_0 : cs 12 49022830976573811373 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_1_1 : cs 12 49022830976573811373 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_2_2 : cs 12 49022830976573811373 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_3_3 : cs 12 49022830976573811373 3 0 0 (A 13) [1232680192,662254784,664228512,1234653920] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_4_4 : cs 12 49022830976573811373 4 1 0 (A 13) [1938642594,6082061874,1934464674,2005750434,6010972690,2001572514,1333080192,1938642594,2005750434,1934464674,2001572514,1938642594,6078129714,1934464674,2005750434,5975215634,2001572514] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_4_5 : cs 12 49022830976573811373 4 0 1 (A 13) [1938642594,6142994514,1934464674,2005750434,5943880210,2001572514,729099360,1800875010,1803103234,1802841090,1802841090,1938642594,6078128754,1934464674,2005750434,5947812370,2001572514,1926542850,5575869984,5005305376] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_5_6 : cs 12 49022830976573811373 5 3855 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_6_7 : cs 12 49022830976573811373 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_3 : validForS 8 70781333153792 12 49022830976573811373 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_4_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3855 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_5_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_4 : ca 12 12165389356333408806 (A 13) [693186112,726215744,684396096,684396096] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_0_0 : cs 12 49022848706733580845 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_1_1 : cs 12 49022848706733580845 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_2_2 : cs 12 49022848706733580845 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_3_3 : cs 12 49022848706733580845 3 0 0 (A 13) [1938642592,2475775712,1334646432,4432154176] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_4_4 : cs 12 49022848706733580845 4 0 0 (A 13) [2404855872,1322849920,1322692736,2436323392,6560166924,6583832640,3572176994,6560166924,5585967202,1354160256,2404988480,1322825344,2475775712,4646800416,5070173824,3496711170,727264352,727264352,1802841120,722784864,5478912544,5183537760,5478912544,1970875424,764613728,1937290272,4942293536,5009368608,1334646432,3515503648,2922198592,3496711170,1836626976,3327232544,764742240,3056365120,3327232544,1803103264,2790485024,2901558816,3327235104,1800983042,2404986944,4506276896,6530713616,1322823808,3557496930,5571287138] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_5_5 : cs 12 49022848706733580845 5 3007 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_6_6 : cs 12 49022848706733580845 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_5 : validForS 8 70781333153792 12 49022848706733580845 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3007 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_0_0 : cs 12 12165389356333408813 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_1_1 : cs 12 12165389356333408813 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_2_2 : cs 12 12165389356333408813 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_3_3 : cs 12 12165389356333408813 3 0 0 (A 13) [1938642592,2475775712,1334646432,793580192] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_4_4 : cs 12 12165389356333408813 4 0 0 (A 13) [2475775712,5579675744,5009372768,1938642592,2404855872,1322849920,1333309568,1322692736,1938642592,3496695872,2926392896,1334646432,2436323392,6583834176,6583832640,6046824512,6583834176,6046824512,1354160256,2404988480,6046821952,1322825344,2475775712,4505703456,3935400480,793580192,1802841120,722784864,724888672,722660448,5478912544,4941902880,5478912544,4941902880,1836291104,5478886432,754127968,1804956192,4941892128,722793056,1334646432,3515503648,2943111712,793580192,1804954656,3327232544,3348187680,2790222880,3327232544,2790222880,722791520,1804823584,2809080864,722660448,2404986944,4505621536,4505621536,1322823808,3935326752,3935326752,4505621536,3327235104,2404855872,3935326752,1322692736,2790224416] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_5_5 : cs 12 12165389356333408813 5 4095 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_6_6 : cs 12 12165389356333408813 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_6 : validForS 8 70781333153792 12 12165389356333408813 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_0_0 : cs 12 49004887051061175909 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_1_1 : cs 12 49004887051061175909 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_2_2 : cs 12 49004887051061175909 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_3_3 : cs 12 49004887051061175909 3 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_4_4 : cs 12 49004887051061175909 4 0 0 (A 13) [1838632608,2906066528,5579937888,458606554054723585,1356378752,4442509888,1356378752,1284705952,3411045952,1301483168,2909826624,3411570752,1859434016,1859434016,892900960,781530720,5486728736,898537056,6025688096,781530720,2467583520,2467845664,2488473632,1358484096,781792864,366560313488031745,6547887136,5486729248,4977481248,2467583520,3864180256,3929173056,2909957696,1957615648] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_5_5 : cs 12 49004887051061175909 5 4095 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_6_6 : cs 12 49004887051061175909 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_7 : validForS 8 70781333153792 12 49004887051061175909 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_8 : ca 12 49058858778365274787 (A 13) [817156736,821482624,1327052384,1859696192,1859696192,1817546400,3862129674,1350013568,1318663776,1383657600,5975500818,1868084800,1318663776,1817679008] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_9 : ca 12 49023094928345993528 (A 13) [655947328,650876480,655029824,721873984,2404192928,2404192928] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_0_0 : cs 12 49095170185302906221 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_1_1 : cs 12 49095170185302906221 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_2_2 : cs 12 49095170185302906221 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_3_3 : cs 12 49095170185302906221 3 0 0 (A 13) [4937365006,4937365006,3561691144,3494598664,3494614024,4901484046,2995582468,2928489988,2928505348,4901484046,3567589384,3500496904,3500512264,2999514628,2932422148,2932437508,4870272526,4870272526,3561691144,3494598664,3494614024,1930753538,1894995970,1895011330,1863661058,1867593218,1871787522,1863676418,1867608578,1871802882,4876170766,2995582468,2928489988,2928505348,1930753538,1863661058,1863676418,1894995970,1867593218,1867608578,1895011330,1871787522,1871802882,4876170766,3567589384,3500496904,3500512264,1930753538,1863661058,1863676418,1894995970,1867593218,1867608578,1895011330,1871787522,1871802882,2999514628,2932422148,2932437508,1930753538,1863661058,1863676418,1894995970,1867593218,1867608578,1895011330,1871787522,1871802882] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_4_4 : cs 12 49095170185302906221 4 1 0 (A 13) [3561691144,3494598664,3494614024,3561691144,3561691144,3494598664,3494598664,3494614024,3494614024,2697893668,2697893668,2697893668,2698155748,2698416868,2698155748,2698416868,2698155748,2698416868,2995582468,2995582468,2995582468,2928489988,2928505348,2928489988,2928489988,2928505348,2928505348,3567589384,3500496904,3500512264,3567589384,3567589384,3500496904,3500496904,3500512264,3500512264,2999514628,2999514628,2999514628,2932422148,2932437508,2932422148,2932422148,2932437508,2932437508] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_4_5 : cs 12 49095170185302906221 4 2 1 (A 13) [3561691144,3494598664,3494614024,3561691144,3561691144,3494598664,3494598664,3494614024,3494614024,660017888,662254848,662238464,658044160,664228576,1930753538,1863661058,1863676418,664212192,1894995970,1867593218,1867608578,660017888,1895011330,1871787522,1871802882,662254848,1930753538,1931015682,1930753538,1894995970,1934685698,1895011330,662238464,1863661058,1863923202,1863661058,1867593218,1867593218,1871787522,658044160,1863676418,1863938562,1863676418,1867608578,1867608578,1871802882] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_4_6 : cs 12 49095170185302906221 4 0 3 (A 13) [2995582468,2995582468,2995582468,2928489988,2928505348,2928489988,2928489988,2928505348,2928505348,664228576,1930753538,1962350594,1962088450,1863661058,1966020610,1863676418,664212192,1894995970,1895258114,1894995970,1867593218,1898928130,1867608578,660017888,1895011330,1895273474,1895011330,1871787522,1898943490,1871802882,3567589384,3500496904,3500512264,3567589384,3567589384,3500496904,3500496904,3500512264,3500512264,1930753538,1931015682,1930753538,1863661058,1863923202,1863661058,1863676418,1863938562,1863676418,1894995970,1934685698,1867593218,1867593218,1867608578,1867608578,1895011330,1871787522,1871802882,2999514628,2999514628,2999514628,2932422148,2932437508,2932422148,2932422148,2932437508,2932437508,1962350594,1962088450,1966020610,1895258114,1894995970,1898928130,1895273474,1895011330,1898943490] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_5_7 : cs 12 49095170185302906221 5 5 0 (A 13) [2360890624,1255576288] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_10_6_8 : cs 12 49095170185302906221 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_10 : validForS 8 70781333153792 12 49095170185302906221 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_10_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_0_0 : cs 12 49095170185302675821 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_1_1 : cs 12 49095170185302675821 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_2_2 : cs 12 49095170185302675821 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_3_3 : cs 12 49095170185302675821 3 0 0 (A 13) [5482493968,5482493968,2838941188,2842873348,1966544898,1899452418,1899467778,1970477058,1903384578,1903399938,2995582468,661469504,661469440,661468416,1966544898,1970477058,1899452418,1903384578,1899467778,1903399938,3366082880,3366082816,3366081792] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_4_4 : cs 12 49095170185302675821 4 1 0 (A 13) [6011104786,5482493968,6552294448,5482493968,5478553648,4635940962,5642573922,2365109504,6716314722,4636203106,5642836066,6716576866,2374978112,2374978112,2374961728,2370767424,2370767424,2374961728,2370767424,5975223826,5482493968,6552294448,5482493968,5478553648,4642232418,5648865378,2365084928,6722606178,4642494562,5649127522,6722868322,2838941188,2842873348,2838941188,2838941188,2842873348,2842873348] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_4_5 : cs 12 49095170185302675821 4 2 1 (A 13) [662254848,831706208,1670338336,661469504,1670321952,661469440,1666127648,661468416,1660515584,1966544898,1914270978,1914009858,1899452418,1969305858,1899467778,1660499200,1970477058,1981363458,1966479618,1903384578,1965127938,1903399938] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_4_6 : cs 12 49095170185302675821 4 0 3 (A 13) [2995582468,2995582468,2995582468,1670338336,661469504,2995582468,2995582468,1670321952,661469440,2995582468,1666127648,661468416,1966544898,1914270978,1914009858,1970477058,1981363458,1966479618,1899452418,1969305858,1903384578,1965127938,1899467778,1903399938,3366082880,2842881028,3366082880,2842881028,3366082816,2360890624,3366081792,3366082816,2842881028,3366081792] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_5_7 : cs 12 49095170185302675821 5 45 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_6_8 : cs 12 49095170185302675821 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_11 : validForS 8 70781333153792 12 49095170185302675821 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 45 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_12 : ca 12 49167227916783997470 (A 13) [728575552] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_13 : ca 12 49167227916783982165 (A 13) [1259786976,5975239186,5975255566,4901530126,6512266256,5975255566,4901530126,5438540816,5975255566,4901530126,655790816,5944043026,5944059406,4870333966,6481070096,5944059406,4870333966,5407344656,5944059406,4870333966,4876170766,4876170766,4876232206,4876170766] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_14 : ca 12 49167227916782982293 (A 13) [2921936390,2921951750,2921936390,2921951750,2921936390,2921951750,693308000,697780832,697764448,693570144,697518688,697502304,693308000,5415147536,691582208,5415147536,2734068230,691565824,1295578368,6079917586,6647218256,5573738576,6512249876,6512266256,5438540816,6512249876,6512266256,5438540816,6017003026,6512249876,2921936390,2986931750,2921936390,6512249876,2921951750,2921951750,6647218256,6512266256,2986931750,2921936390,6512266256,2921951750,5573738576,5438540816,2986931750,5438540816] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_15 : ca 12 49167227916783997150 (A 13) [4905907726,5453133836,4383586316,4387779596,4909839886,5453133836,4383586316,4387779596,4872361486,5419587596,4350040076,4354233356,764366912,626463456,624489664,624488640,624226496,628700416,628700352,628699328,628437184,628684032,628683968,628682944,628420800,624489728,624489664,624488640,624226496,626463456,624489664,624488640,624226496,4876293646,5419587596,4350040076,4354233356,628700416,628684032,624489728,628700352,628683968,624489664,628699328,628682944,624488640,628437184,628420800,624226496,1295578370,1291400450,1291416834,1362687170,1429795010,1496641730,1358509250,1425617090,1492463810,1358525634,1425633474,1492480194] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_16 : ca 12 49167227916783994014 (A 13) [4909839886,4909839886,4909839886,4909839886,4873144846,626463456,795914816,616117504,625678048,625677024,630674144,630657760,626463456,5415393296,5958421006,4888873486,6079909426,6652302416,5578561616,6079910446,5006169646,6079910446,5006169646,6079910446,5006169646] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_17 : ca 12 49167227916782978198 (A 13) [1295578368,628700416,616117504,817009728,884381760,817272896,817271872,884119616,817010752,817009728,691582208,627652928,627652864,627651840,6510137396,6510137396,6510138416,2360898816,5436397616,6510138416,5436397616] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_0_0 : cs 12 49167227916650861717 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_1_1 : cs 12 49167227916650861717 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_2_2 : cs 12 49167227916650861717 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_3_3 : cs 12 49167227916650861717 3 0 0 (A 13) [2921936390,2921951750,2921936390,2921951750,2741970950,2741970950,2741970950,2741970950,5954103826,5954103826,5954119186,5954119186,5954103826,5954119186,5954103826,5954119186] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_4_4 : cs 12 49167227916650861717 4 1 0 (A 13) [2921936390,2986931750,2921936390,2921951750,2921951750,2921951750,1333080256,1333342400,1333080256,4387851788,4387851788,4387851788,4387851788,1333342400,4071388736,4387851788,2986931750,2921936390,4387851788,2921951750,1333080256,4387851788,2986931750,4387851788] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_4_5 : cs 12 49167227916650861717 4 2 1 (A 13) [697518688,697780832,697518688,2741970950,2741970950,2741970950,2741970950,697780832,2500253728,2741970950,2741970950,2741970950,2741970950,2741970950,697518688,2741970950,2741970950,2741970950] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_4_6 : cs 12 49167227916650861717 4 0 3 (A 13) [2999514662,5954103826,4637759564,5954103826,5954103826,2999514662,4637759564,6518132756,6518132756,5013567014,5013829158,6087307814,6087569958,5954119186,4641953868,5954119186,5954119186,2734068230,4641953868,6518132756,6518132756,4946458154,4946720298,6020198954,6020461098,4372100108,3003708966,5954103826,6518148116,6518148116,5954119186,6518148116,6518148116,3003708966,5954103826,5954103826,5017761318,5018023462,6091502118,6091764262,5954119186,5954119186,4950652458,4950914602,6024393258,6024655402] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_5_7 : cs 12 49167227916650861717 5 75 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_18_6_8 : cs 12 49167227916650861717 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_18 : validForS 8 70781333153792 12 49167227916650861717 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 75 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_18_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_0_0 : cs 12 49167263101424554133 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_1_1 : cs 12 49167263101424554133 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_2_2 : cs 12 49167263101424554133 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_3_3 : cs 12 49167263101424554133 3 0 0 (A 13) [2989028870,2921936390,2921951750,2989028870,2921936390,2921951750,2989028870,2921936390,2921951750,2989028870,2921936390,2921951750,683177216,683177216,683177216,683177152,683176128,682913984,683177152,683176128,682913984,683177152,683176128,682913984,2422920194,2355827714,2355843074,2374717442,2994927110,2994927110,2994927110,2994927110,2426852354,2359759874,2359775234,2374455298,2422920194,2355827714,2355843074,2374717442,2927834630,2927834630,2927834630,2927834630,2426852354,2359759874,2359775234,2374455298,2422920194,2355827714,2355843074,2374717442,2927849990,2927849990,2927849990,2927849990,2426852354,2359759874,2359775234,2374455298] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_4_4 : cs 12 49167263101424554133 4 1 0 (A 13) [4640482316,2360898818,2428007618,2495115458,2561962178,4364801036,2360898818,2428007618,2495115458,2561962178,4364801036,2360898818,2428007618,2495115458,2561962178,4364801036,2360898818,2428007618,2495115458,2561962178,2356720898,2356720898,2989028870,2989028870,2989028870,2356720898,2921936390,2921936390,2921936390,2356720898,2921951750,2921951750,2921951750,2423829698,2423829698,2989028870,2989028870,2423829698,2921936390,2921936390,2423829698,2921951750,2921951750,2490937538,2490937538,2989028870,2490937538,2921936390,2490937538,2921951750,2557784258,2557784258,2557784258,2557784258] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_4_5 : cs 12 49167263101424554133 4 2 1 (A 13) [2500253698,683177216,2437339138,683177216,2441532418,2500253698,2500253698,2437339138,683177216,2441532418,2437339138,2441532418,683177152,2370246658,683177152,2374439938,683176128,763842688,682913984,683176128,2374455298,682913984,2370246658,683177152,2374439938,683176128,2374455298,682913984,2370246658,2374439938,2374455298] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_4_6 : cs 12 49167263101424554133 4 4 3 (A 13) [4353987596,2360898818,2490030082,2422921218,2422920194,2428007618,2355828738,2355827714,2495115458,2355843074,2561962178,4353987596,2360898818,2490030082,2422921218,2422920194,2428007618,2355828738,2355827714,2495115458,2355843074,2561962178,4353987596,2360898818,2490030082,2422921218,2422920194,2428007618,2355828738,2355827714,2495115458,2355843074,2561962178] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_4_7 : cs 12 49167263101424554133 4 0 7 (A 13) [2356720898,2994927110,2994927110,2994927110,2423829698,2994927110,2994927110,2490937538,2994927110,2557784258,2493962242,2426853378,2426852354,2359760898,2359759874,2359775234,2356720898,2927834630,2927834630,2927834630,2423829698,2927834630,2927834630,2490937538,2927834630,2557784258,2493962242,2426853378,2426852354,2359760898,2359759874,2359775234,2356720898,2927849990,2927849990,2927849990,2423829698,2927849990,2927849990,2490937538,2927849990,2557784258,2493962242,2426853378,2426852354,2359760898,2359759874,2359775234] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_5_8 : cs 12 49167263101424554133 5 11 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_19_6_9 : cs 12 49167263101424554133 6 2751 0 (A 13) [] = true := by decide +kernel
private theorem v_12_19 : validForS 8 70781333153792 12 49167263101424554133 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_4_5
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 11 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_5_8
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2751 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_19_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_20 : ca 12 49167298286065111715 (A 13) [3260633096,4365784076,4365784076,4365784076,4365784076,4365800456,3292075016,3292090376,3291844616,4365800456,3292075016,3292090376,3291844616,4365800456,3292075016,3292090376,3291844616,4365800456,3292075016,3292090376,3291844616] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_0_0 : cs 12 49167298286065111691 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_1_1 : cs 12 49167298286065111691 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_2_2 : cs 12 49167298286065111691 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_3_3 : cs 12 49167298286065111691 3 0 0 (A 13) [2441532420,2374439940,2374455300,2374455300,2441532420,2441532420,2441532420,2374439940,2374439940,2374439940,2374455300,2374455300,2374455300,2374455300,2374455300,2374455300,4640489996,4333343756,4333343756,4333343756,4333343756,5407037456,5407037456,5407037456,5407037456,5407053836,5407053836,5407053836,5407053836,4333328396,4333328396,4333328396,4333328396,4333343756,4333343756,4333343756,4333343756,4337275916,4337275916,4337275916,4337275916,5410969616,5410985996,4337260556,4337275916,5410969616,5410985996,4337260556,4337275916,5410969616,5410985996,4337260556,4337275916,5410969616,5410985996,4337260556,4337275916] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_4_4 : cs 12 49167298286065111691 4 1 0 (A 13) [2441532420,2500253700,2441532420,2437339140,2441532420,2441532420,2374439940,2374455300,2374455300,2374439940,2370246660,2374439940,2374439940,2374455300,2374455300,2374455300,2374455300,2374455300,2500253700,2441532420,2437339140,2441532420,2441532420,2500253700,2500253700,2437339140,2441532420,2441532420,2437339140,2441532420,2374439940,2370246660,2374439940,2374439940,2370246660,2374439940,2374439940,2370246660,2374439940,2374455300,2374455300,2374455300,2374455300,2374455300,2374455300,2374455300,2374455300,2374455300] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_5_5 : cs 12 49167298286065111691 5 1 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_21_6_6 : cs 12 49167298286065111691 6 2735 0 (A 13) [] = true := by decide +kernel
private theorem v_12_21 : validForS 8 70781333153792 12 49167298286065111691 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2735 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_21_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_0_0 : cs 12 49167298286065111651 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_1_1 : cs 12 49167298286065111651 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_2_2 : cs 12 49167298286065111651 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_3_3 : cs 12 49167298286065111651 3 0 0 (A 13) [4365784076,4365784076,4365784076,4365800456,3292075016,3292090376,3291844616,4365800456,3292075016,3292090376,3291844616,4365800456,3292075016,3292090376,3291844616,4334326796,3260633096,4334343176,3260617736,3260633096,3260387336,4334326796,4334343176,3260617736,3260633096,3260387336,4353987596,4354003976,3280278536,3280293896,3280293896,4353987596,4354003976,3280278536,3280293896,3280293896,4353987596,4354003976,3280278536,3280293896,3280293896,4353987596,4354003976,3280278536,3280293896,3280293896,4353987596,4354003976,3280278536,3280293896,3280293896,4353987596,4354003976,3280278536,3280293896,3280293896] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_4_4 : cs 12 49167298286065111651 4 1 0 (A 13) [3515765800,3516027944,3516290088,4522398760,4365784076,5596139560,4365784076,6665687080,4522660904,5596401704,4365784076,6665949224,4522923048,5596663848,6666211368,5571629096,4365800456,4497888296,4365800456,4497888296,3292075016,3491255336,3292075016,3491255336,3292090376,3292090376,3291844616,3292090376,3495433256,3291844616,5571629096,4497888296,4365800456,4497888296,3491255336,3292075016,3491255336,3292090376,3495433256,3291844616,5571629096,4497888296,4497888296,3491255336,3491255336,3495433256] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_5_5 : cs 12 49167298286065111651 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_22_6_6 : cs 12 49167298286065111651 6 2731 0 (A 13) [] = true := by decide +kernel
private theorem v_12_22 : validForS 8 70781333153792 12 49167298286065111651 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2731 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_22_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_0_0 : cs 12 49167298286065108619 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_1_1 : cs 12 49167298286065108619 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_2_2 : cs 12 49167298286065108619 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_3_3 : cs 12 49167298286065108619 3 0 0 (A 13) [2375353860,2371421700,2375353860,2375353860,2375353860,2375353860,2371421700,2371421700,2371421700,2375353860,2375353860,2375353860,3497546760,3497546760,3497546760,3497546760,3573962760,3573962760,3573962760,3573962760,3511048200,3511048200,3511048200,3511048200,3515241480,3515241480,3515241480,3515241480,3497563140,2423837700,3497563140,2423837700,3497563140,2423837700,3497563140,2423837700,3573979140,3511064580,3515257860,3573979140,3511064580,3515257860,3573979140,3511064580,3515257860,3573979140,3511064580,3515257860,2500253700,2437339140,2441532420,2500253700,2437339140,2441532420,2500253700,2437339140,2441532420,2500253700,2437339140,2441532420] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_4 : cs 12 49167298286065108619 4 1 0 (A 13) [2375353860,2371421700,2375353860,2375353860,2371421700,2375353860,2375353860,2371421700,2371421700,2375108100,2375353860,2375353860,2375353860,2371421700,2375353860,2375353860,2371421700,2375353860,2375353860,2371421700,2356679940,2375353860,2371421700,2371421700,2375108100,2371421700,2375108100,2375108100,2375353860,2375353860,2375353860] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_5 : cs 12 49167298286065108619 4 2 1 (A 13) [2360898820,5774248016,2365093124,2369287428,2373481732,3367531780,3497546760,3497546760,3497546760,3371726084,3497546760,3497546760,3375920388,3497546760,3380114692,2423829700,2423846084,2423862468,2423878852,3497571460,3573962760,3573962760,3490157640,3573962760,3490142280,3497587844,3573962760,3490157640,3573962760,3490142280,3497604228,3490157640,3573962760,3490142280,3497620612,3490157640,3490142280,2426886340,2431080644,2435274948,2439469252,3500628100,3511048200,3511048200,3511048200,3497530440,3504822404,3511048200,3511048200,3497530440,3509016708,3511048200,3497530440,3513211012,3497530440,2426901700,2431096004,2435290308,2439484612,3500643460,3515241480,3515241480,3515241480,3504837764,3515241480,3515241480,3509032068,3515241480,3513226372] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_6 : cs 12 49167298286065108619 4 4 3 (A 13) [3300422920,3497563140,3497563140,3497563140,2423837700,2423837700,2423837700,3304617224,3497563140,3497563140,2423837700,2423837700,3308811528,3497563140,2423837700,3313005832] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_7 : cs 12 49167298286065108619 4 0 7 (A 13) [3497571400,3573979140,3573979140,3490157700,3573979140,3490142340,3500628040,3511064580,3511064580,3511064580,3497530500,3500643400,3515257860,3515257860,3515257860,3497587784,3573979140,3490157700,3573979140,3490142340,3504822344,3511064580,3511064580,3497530500,3504837704,3515257860,3515257860,3497604168,3490157700,3573979140,3490142340,3509016648,3511064580,3497530500,3509032008,3515257860,3497620552,3490157700,3490142340,3513210952,3497530500,3513226312,2500253700,2500253700,2416415940,2500253700,2416400580,2437339140,2437339140,2437339140,2423788740,2441532420,2441532420,2441532420,2500253700,2416415940,2500253700,2416400580,2437339140,2437339140,2423788740,2441532420,2441532420,2416415940,2500253700,2416400580,2437339140,2423788740,2441532420,2416415940,2416400580,2423788740] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_5_8 : cs 12 49167298286065108619 5 5 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_6_9 : cs 12 49167298286065108619 6 2735 0 (A 13) [] = true := by decide +kernel
private theorem v_12_23 : validForS 8 70781333153792 12 49167298286065108619 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_5
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_5_8
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2735 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_0_0 : cs 12 49167333470705668838 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_1_1 : cs 12 49167333470705668838 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_2_2 : cs 12 49167333470705668838 2 0 0 (A 13) [2375299076,2375299076,2375299076,2375299076,2375299076,2375307266,1301581826,1234489346,1234504706,1230572546,1234504706,2375307266,1301581826,1234489346,1234504706,1230572546,1234504706,2375307266,1301581826,1234489346,1234504706,1230572546,1234504706,2375307266,1301581826,1234489346,1234504706,1230572546,1234504706,2375307266,1301581826,1234489346,1234504706,1230572546,1234504706] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_3_3 : cs 12 49167333470705668838 3 1 0 (A 13) [3495441416,3495441416,3495441416,3495441416,3495441416,3499635716,2375299076,2430088196,2375299076,2367173636,2375299076,2371366916,2375299076,2375299076,3499635716,2430088196,2375299076,2367173636,2375299076,2371366916,2375299076,2375299076,3499635716,2430088196,2367173636,2375299076,2371366916,2375299076,2375299076,3499635716,2430088196,2367173636,2371366916,2375299076,2375299076,3499635716,2430088196,2367173636,2371366916,2375299076] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_3_4 : cs 12 49167333470705668838 3 2 1 (A 13) [3499643906,2375307266,2430096386,2375307266,2367181826,2375307266,2371375106,2375307266,2375307266,3499643906,2430096386,2375307266,2367181826,2375307266,2371375106,2375307266,2375307266,3499643906,2430096386,2367181826,2375307266,2371375106,2375307266,2375307266,3499643906,2430096386,2367181826,2371375106,2375307266,2375307266,3499643906,2430096386,2367181826,2371375106,2375307266] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_3_5 : cs 12 49167333470705668838 3 4 3 (A 13) [1301581826,1356370946,1301581826,1293456386,1301581826,1297649666,1301581826,1301581826,1234489346,1234504706,1230572546,1234504706,1234489346,1226363906,1234489346,1230557186,1234489346,1234489346,1234504706,1234504706,1230572546,1234504706,1234504706,1230572546,1230572546,1230572546,1234258946,1234504706,1234504706,1234504706] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_3_6 : cs 12 49167333470705668838 3 0 7 (A 13) [1356370946,1301581826,1293456386,1301581826,1297649666,1301581826,1301581826,1234489346,1226363906,1234489346,1230557186,1234489346,1234489346,1234504706,1234504706,1230572546,1234504706,1234504706,1230572546,1230572546,1230572546,1234258946,1234504706,1234504706,1234504706,1356370946,1293456386,1301581826,1297649666,1301581826,1301581826,1226363906,1234489346,1230557186,1234489346,1234489346,1234504706,1230572546,1234504706,1234504706,1230572546,1230572546,1234258946,1234504706,1234504706,1356370946,1293456386,1297649666,1301581826,1301581826,1226363906,1230557186,1234489346,1234489346,1230572546,1234504706,1234504706,1230572546,1234258946,1234504706,1356370946,1293456386,1297649666,1301581826,1226363906,1230557186,1234489346,1230572546,1234504706,1234258946] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_7 : cs 12 49167333470705668838 4 3 0 (A 13) [1300713602,3495441416,1350096002,3495441416,1283003522,3495441416,1283018882,3495441416,1282773122,1300975746,1301237890,1301500034,1301762178,1354290306,3495441416,1287197826,3495441416,1287213186,3495441416,1286967426,1358484610,1291392130,3495441416,1291407490,3495441416,1291161730,1362678914,1295586434,1295601794,3495441416,1295356034,1366873218,1299780738,1299796098,1299550338] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_8 : cs 12 49167333470705668838 4 5 2 (A 13) [3499635716,2423837762,3499635716,2356745282,3499635716,2356760642,3499635716,2356514882,2430088196,2367173636,2371366916,2375299076,2430088196,3363378242,2430088196,3363393602,2430088196,3363147842,2367173636,2371366916,2375299076,2367173636,4437134402,2367173636,4436888642,2371366916,2375299076,2371366916,5510368322,2375299076] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_9 : cs 12 49167333470705668838 4 1 6 (A 13) [2428032066,3499635716,2360939586,3499635716,2360954946,3499635716,2360709186,2430088196,3367572546,2430088196,3367587906,2430088196,3367342146,2367173636,2371366916,2375299076,2367173636,4441328706,2367173636,4441082946,2371366916,2375299076,2371366916,5514562626,2375299076,2432226370,2365133890,3499635716,2365149250,3499635716,2364903490,3371766850,2430088196,3371782210,2430088196,3371536450,2367173636,4445523010,2367173636,4445277250,2371366916,2375299076,2371366916,5518756930,2375299076,2436420674,2369328194,2369343554,3499635716,2369097794,3375961154,3375976514,2430088196,3375730754,4449717314,2367173636,4449471554,2371366916,5522951234,2375299076,2440614978,2373522498,2373537858,2373292098,3380155458,3380170818,3379925058,4453911618,4453665858,5527145538] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_10 : cs 12 49167333470705668838 4 6 1 (A 13) [3499643906,4430842946,3499643906,3357102146,3499643906,3356856386,3499643906,3357102146,2430096386,2367181826,2371375106,2375307266,2430096386,2350469186,2430096386,2350223426,2430096386,2350469186,2367181826,2371375106,2375307266,2367181826,2375290946,2367181826,2371358786,2371375106,2375307266,2371375106,2367165506,2375307266] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_11 : cs 12 49167333470705668838 4 2 5 (A 13) [4430842946,3499643906,3357102146,3499643906,3356856386,3499643906,3357102146,2430096386,2350469186,2430096386,2350223426,2430096386,2350469186,2367181826,2371375106,2375307266,2367181826,2375290946,2367181826,2371358786,2371375106,2375307266,2371375106,2367165506,2375307266,4430842946,3357102146,3499643906,3356856386,3499643906,3357102146,2350469186,2430096386,2350223426,2430096386,2350469186,2367181826,2375290946,2367181826,2371358786,2371375106,2375307266,2371375106,2367165506,2375307266,4430842946,3357102146,3356856386,3499643906,3357102146,2350469186,2350223426,2430096386,2350469186,2375290946,2367181826,2371358786,2371375106,2367165506,2375307266,4430842946,3357102146,3356856386,3357102146,2350469186,2350223426,2350469186,2375290946,2371358786,2367165506] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_12 : cs 12 49167333470705668838 4 4 3 (A 13) [1356370946,1293456386,1297649666,1301581826,1356370946,1276727426,1356370946,1276481666,1356370946,1276727426,1293456386,1297649666,1301581826,1293456386,1301549186,1293456386,1297617026,1297649666,1301581826,1297649666,1293423746,1301581826,1226363906,1230557186,1234489346,1230572546,1234504706,1234258946,1226363906,1230557186,1234489346,1226363906,1300320386,1226363906,1300320386,1230557186,1234489346,1230557186,1300320386,1234489346,1230572546,1234504706,1230572546,1234504706,1230572546,1301610626,1234504706,1234258946,1234258946,1234258946] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_13 : cs 12 49167333470705668838 4 8 7 (A 13) [1356370946,1276727426,1356370946,1276481666,1356370946,1276727426,1293456386,1297649666,1301581826,1293456386,1301549186,1293456386,1297617026,1297649666,1301581826,1297649666,1293423746,1301581826,1276727426,1356370946,1276481666,1356370946,1276727426,1293456386,1301549186,1293456386,1297617026,1297649666,1301581826,1297649666,1293423746,1301581826,1276727426,1276481666,1356370946,1276727426,1301549186,1293456386,1297617026,1297649666,1293423746,1301581826,1276727426,1276481666,1276727426,1301549186,1297617026,1293423746] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_14 : cs 12 49167333470705668838 4 0 15 (A 13) [1226363906,1230557186,1234489346,1226363906,1300320386,1226363906,1300320386,1230557186,1234489346,1230557186,1300320386,1234489346,1230572546,1234504706,1230572546,1234504706,1230572546,1301610626,1234504706,1234258946,1234258946,1234258946,1226363906,1300320386,1226363906,1300320386,1230557186,1234489346,1230557186,1300320386,1234489346,1230572546,1234504706,1230572546,1301610626,1234504706,1234258946,1234258946,1300320386,1226363906,1300320386,1230557186,1300320386,1234489346,1230572546,1301610626,1234504706,1234258946,1300320386,1300320386,1300320386,1301610626] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_15 : cs 12 49167333470705668838 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_16 : cs 12 49167333470705668838 5 5 2 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_17 : cs 12 49167333470705668838 5 9 6 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_18 : cs 12 49167333470705668838 5 1 14 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_19 : cs 12 49167333470705668838 5 6 1 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_20 : cs 12 49167333470705668838 5 10 5 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_21 : cs 12 49167333470705668838 5 2 13 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_22 : cs 12 49167333470705668838 5 4 3 (A 13) [697633856] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_23 : cs 12 49167333470705668838 5 8 7 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_24 : cs 12 49167333470705668838 5 0 15 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_6_25 : cs 12 49167333470705668838 6 2731 0 (A 13) [] = true := by decide +kernel
private theorem v_12_24 : validForS 8 70781333153792 12 49167333470705668838 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_3_5
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_3_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_7
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_8
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_9
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_10
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_11
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_12
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_13
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_14
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_15
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_16
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_17
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_18
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_19
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_20
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_21
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_22
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_23
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_24
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2731 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_6_25
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_0_0 : cs 12 49203327151805650605 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_1_1 : cs 12 49203327151805650605 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_2_2 : cs 12 49203327151805650605 2 0 0 (A 13) [458606554054723587,458606554038011907,458606545481631747,424693803813801987,457481757971318787,98601162665232387,424697098035830787,424697097501057027,424696892147933187,458536254299510787,402196761075032067,458606554036967427,424697097484345347,424696892131221507,458536254282799107,436106217076168707,458606545480587267,458606544945813507,424696883574841347,458536245726418947,436106208519788547,424693803812757507,424693803277983747,424693597924859907,424623504058589187,402193466851958787,423572301952425987,423572301417652227,423572096064528387,457411458216105987,401071964991627267,98601162664187907,64691706111565827,64691500758441987,98530862910019587,76100825703389187] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_3_3 : cs 12 49203327151805650605 3 1 0 (A 13) [458606554054723589,424697098036875269,458606553787336709,424697093758685189,458606416885254149,424693803813801989,458553846485551109,423853776930115589,440609816720246789,136749300685246469,458606554038011909,458606545481631749,458603259831650309,457481757971318789,98601162665232389,458606553770625029,424697093725261829,458606416868542469,424693803797090309,458553846468839429,423572301936758789,440609816703535109,136749300651823109,458606545214244869,458606408312162309,424693795240710149,458553837912459269,423572293380378629,440609808147154949,64691698074292229,458603259564263429,458603122662180869,458550552262477829,423849383195480069,440606522497173509,136744906950610949,457481757703931909,457481620801849349,457429050402146309,439485020636841989,135343029625196549,98601162397845509,98601025495762949,98548455096059909,80604425330755589] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_3_4 : cs 12 49203327151805650605 3 2 1 (A 13) [424697098035830789,458606553785247749,424697093757640709,458606416883165189,424693803812757509,458536254298466309,423572301952425989,436106217091835909,136749300684201989,424697097501057029,424696892147933189,424626798281662469,402196761075032069,424697093222866949,458606416081004549,424693803277983749,458536253763692549,423853776394297349,436106216557062149,136749300149428229,424696887869743109,424693597924859909,458536048410568709,423853571041173509,436106011203938309,136749094796304389,424626794003472389,424623504058589189,423783477174902789,440521924778993669,136679000930033669,402196756796841989,402193466851958789,401353439968272389,114248963723403269] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_3_5 : cs 12 49203327151805650605 3 4 3 (A 13) [458606553768536069,424697093724217349,458606416866453509,424693803796045829,458536254281754629,423572301935714309,436106217075124229,136749300650778629,458606545212155909,458606408310073349,424693795239665669,458536245725374469,423572293379334149,436106208518744069,64691698073247749,458603259562174469,458603122660091909,458532960075393029,423849383194435589,436102922868762629,136744906949566469,457481757701842949,457481620799760389,457411458215061509,434981421008431109,135343029624152069,98601162395756549,98601025493673989,98530862908975109,76100825702344709] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_3_6 : cs 12 49203327151805650605 3 0 7 (A 13) [424697093189443589,458606416064292869,424693803261272069,458536253746980869,423572301400940549,436106216540350469,64691706094854149,424696887836319749,424693597908148229,458536048393857029,423572096047816709,436106011187226629,136749094762881029,424626793970049029,424623504041877509,423502002181545989,440521924762281989,136679000896610309,402196756763418629,402193466835247109,401071964974915589,114248963689979909,458606407507912709,424693794704891909,458536245190600709,423572292844560389,436106207983970309,64691697538473989,424693589351768069,458536039837476869,423572087491436549,436106002630846469,64691492185350149,424623495485497349,423501993625165829,440521916205901829,64621398319079429,402193458278866949,401071956418535429,42191361112449029,458603121857931269,458532959540619269,423849382659661829,436102922333988869,136744906414792709,458532754187495429,423849177306537989,436102716980865029,136744701061668869,423779083440267269,440518630555920389,136674607195398149,401349046233636869,114244569988767749,457481619997599749,457411457680287749,434981420473657349,135343029089378309,457411252327163909,434981215120533509,135342823736254469,439397128695588869,135272729869983749,112842692663353349,98601024691513349,98530862374201349,76100825167570949,98530657021077509,76100619814447109,80516533389502469] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_7 : cs 12 49203327151805650605 4 3 0 (A 13) [458606554054723591,458606554054723593,458606549776533511,458606485603682313,424693803813801991,458571438670546953,423572301953470471,436106217092880393,170658756703094791,458606553787336711,424697098036875273,458606416885254151,424693803813801993,458553846485551111,423853776930115593,440609816720246791,208806894706397193,458606549509146631,458606485068908553,424693803546415111,458571438135773193,457763232680577031,440609816452859913,170658756435707911,458606412607064071,424693799535611913,458553842207361031,423853772651925513,440609812442056711,136749296407056393,424693666644332551,458553709316081673,457763095778494471,440609679550777353,170658619533625351,424641096244629511,424130858172125193,406697066479325191,208802500988473353,457710525378791431,440557109151074313,170606049133922311,435262895986120711,207682098639704073,152662019368617991] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_8 : cs 12 49203327151805650605 4 5 2 (A 13) [458606554038011913,458606549743110151,458606485586970633,424693803797090311,458571438653835273,457481757954607111,436106217076168713,170658756669671431,458606545481631753,458603259831650313,457481757971318793,98601162665232393,458606477030590473,424693795240710151,458571430097455113,457481749398226951,436106208519788553,98601154092140551,458603191380609033,458568144447473673,423849383195480071,445110122123495433,136744906950610951,457481689520277513,457446642587142153,434981421009475593,169252485643044871,98601094214191113,98566047281055753,76100825703389193] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_9 : cs 12 49203327151805650605 4 1 6 (A 13) [458606549475723271,458606485052196873,424693803529703431,458571438119061513,457481757687220231,440609816436148233,98601162381133831,458606412573640711,424693799502188553,458553842173937671,423572297641857033,440609812408633351,136749296356921353,424693666627620871,458553709299369993,457481620785137671,440609679534065673,170658619500201991,424641096227917831,423849383178768393,406697066462613511,208802500955049993,457429050385434631,440557109134362633,170606049100498951,439485020620130311,207400623629635593,152662019335194631,458606476495816713,424693794973323271,458571429562681353,457481749130840071,440609807879768073,98601153824753671,424693658071240711,458553700742989833,457481612228757511,440609670977685513,98601016922671111,424641087671537671,423849374622388233,406697057906233351,136744898377519113,457429041829054471,440557100577982473,98548446522968071,439485012063750151,135343021052104713,80604416757663751,458603190845835273,458568143912699913,423849382928093191,440606522229786633,136744906683224071,458550415093008393,423849246026010631,440606385327704073,136744769781141511,423796675626307591,440553814928001033,136692199381438471,405852645861003271,207676605393506313,118748169616134151,457481688985503753,457446642052368393,439485020369455113,169252485375657991,457428913232676873,439484883467372553,169252348473575431,439432313067669513,169199778073872391,151255748308568071,98601093679417353,98566046746281993,80604425063368713,98548317926590473,80604288161286153,80551717761583113] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_10 : cs 12 49203327151805650605 4 6 1 (A 13) [424697097767399431,424697098035830793,424696960865316871,424693803812757513,458536254298466311,423572301952425993,436106217091835911,208806894705352713,424697093489209351,458606485065775113,424693803544326151,458536254030034953,423572301683994631,436106216823404553,136749300415770631,424696956587126791,424693799534567433,458536250020276231,423572297674235913,436106212813645831,136749296406011913,424693666642243591,458536117127952393,423572164781912071,436106079921321993,136749163513688071,424623504057544711,423849383194435593,402193466850914311,208802500987428873,423502002197213191,436035917336623113,170588456946837511,401071964990582791,207400623662014473,148158419740207111] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_11 : cs 12 49203327151805650605 4 2 5 (A 13) [424697097501057033,424696960063156231,424693803277983753,458536253763692551,423853776394297353,402196760539213831,136749300149428233,424696892147933193,424626798281662473,402196761075032073,424693597924859913,458536048410568711,423853571041173513,402196555186089991,208806688817455113,424623504058589193,423783477174902793,440521924778993671,208736594951184393,402193466851958793,401353439968272393,186306557744553993,424696955784966151,424693798999793673,458536249485502471,423853772116107273,402196756261023751,136749295871238153,424693665840082951,458536116325791753,423853638956396551,436106079119161353,136749162711527431,424623503522770951,424130857636306953,402193466316140551,208802500452655113,457692932656932871,440521924243175433,170588456412063751,435262895450302471,207682098103885833,114248963187585031,424693593646669833,458536044132378631,423853566762983433,402196550907899911,136749090518114313,424623298169647111,424130652283183113,402193260963016711,208802295099531273,457692727303809031,440521718890051593,170588251058939911,435262690097178631,207681892750761993,114248757834461191,424623499780399113,423783472896712713,440521920500803591,136678996651843593,424060558416912393,406609174538072071,208732201233260553,435192596230907911,207611798884491273,152574127427364871,402193462573768713,401353435690082313,114248959445213193,401630521210281993,186302164026630153,185181761677860873] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_12 : cs 12 49203327151805650605 4 4 3 (A 13) [458606549473634311,458606485049063433,424693803527614471,458536254013323273,423572301667282951,436106216806692873,64691706361196551,458606412571551751,424693799501144073,458536249986852871,423572297640812553,436106212780222471,136749296355876873,424693666625531911,458536117111240713,423572164765200391,436106079904610313,170658619498113031,424623504040833031,423849383177723913,402193466834202631,208802500954005513,457411458198349831,436035917319911433,170588456913414151,434981420991719431,207400623628591113,148158419706783751,458606476492683273,424693794971234311,458536245456943113,423572293110902791,436106208250312713,98601153822664711,424693658069151751,458536108554860553,423572156208820231,436106071348230153,98601016920582151,424623495484452871,423849374621343753,402193458277822471,136744898376474633,457411449641969671,436035908763531273,98530854335883271,434981412435339271,135343021051060233,76100817129252871,458603190842701833,458532959806961673,423849382926004231,436102922600331273,136744906681135111,458532822904879113,423849246023921671,436102785698248713,136744769779052551,423779083439222791,445022230181197833,136674607194353671,401349046232592391,207676605392461833,114244569987723271,457481688982370313,457411457946630153,434981420739999753,135343029355720711,457411321044547593,434981283837917193,135342892453638151,434911121253218313,169182185886787591,146752148680157191,98601093676283913,98530862640543753,76100825433913353,98530725738461193,76100688531830793,76030525947131913] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_13 : cs 12 49203327151805650605 4 8 7 (A 13) [424696955751542791,424693798966370313,458536249452079111,423572297106038793,436106212245448711,64691701799952393,424693665823371271,458536116309080073,423572163963039751,436106079102449673,64691568656953351,424623503506059271,423849382642950153,402193466299428871,136744906398081033,457411457663576071,440521924226463753,98530862357489671,401071964439097351,135343029072666633,42191369133010951,424693593613246473,458536044098955271,423572091752914953,436106006892324871,136749090467979273,424623298152935431,423849177289826313,402193260946305031,208802295066107913,457411252310452231,440521718873339913,170588251025516551,401071759085973511,207400417740693513,148158213818886151,424623499746975753,423501997886644233,440521920467380231,136678996601708553,423779083423555593,406609174521360391,208732201199837193,439397128678877191,207330323874422793,152574127393941511,402193462540345353,401071960680013833,114248959395078153,401349046216925193,186302163993206793,184900286667792393] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_4_14 : cs 12 49203327151805650605 4 0 15 (A 13) [424693657266991111,458536107752699913,423572155406659591,436106070546069513,64691560100573191,424623494949679111,423849374086569993,402193457743048711,136744897841700873,457411449107195911,440521915670083593,98530853801109511,401071955882717191,135343020516286473,76100816594479111,424623289596555271,423849168733446153,402193252389924871,136744692488577033,457411243754072071,440521710316959753,98530648447985671,401071750529593351,135342815163162633,76100611241355271,423779074867175433,406609165964980231,136674598622306313,439397120122497031,135272721296891913,80516524816410631,401349037660545033,114244561415675913,112842684090261513,458532822102718473,423849245221761031,436102784896088073,136744768976891911,423779082904449031,440518630020102153,136674606659579911,401349045697818631,207676604857688073,114244569452949511,423778877551325191,440518424666978313,136674401306456071,401348840344694791,207676399504564233,114244364099825671,405764753919750151,207606305638293513,118660277674881031,185176268431663113,457411320242386953,434981283035756553,135342891651477511,439397128159770633,169182185352013831,112842692127535111,439396922806646793,169181979998889991,112842486774411271,151167856367314951,98530724936300553,76100687729670153,80516532853684233,80516327500560393] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_15 : cs 12 49203327151805650605 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_16 : cs 12 49203327151805650605 5 5 2 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_17 : cs 12 49203327151805650605 5 9 6 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_18 : cs 12 49203327151805650605 5 1 14 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_19 : cs 12 49203327151805650605 5 6 1 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_20 : cs 12 49203327151805650605 5 10 5 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_21 : cs 12 49203327151805650605 5 2 13 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_22 : cs 12 49203327151805650605 5 12 3 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_23 : cs 12 49203327151805650605 5 4 11 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_24 : cs 12 49203327151805650605 5 8 7 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_25 : cs 12 49203327151805650605 5 16 15 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_5_26 : cs 12 49203327151805650605 5 0 31 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_6_27 : cs 12 49203327151805650605 6 1 0 (A 13) [458606554054723595] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_6_28 : cs 12 49203327151805650605 6 2 1 (A 13) [424697098036875275] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_25_6_29 : cs 12 49203327151805650605 6 0 3 (A 13) [] = true := by decide +kernel
private theorem v_12_25 : validForS 8 70781333153792 12 49203327151805650605 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_3_5
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_3_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_7
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_8
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_9
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_10
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_11
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_12
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_13
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_4_14
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_15
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_16
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_17
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_18
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_19
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_20
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_21
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_22
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_23
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_24
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_25
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_5_26
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_6_27
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_6_28
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_25_6_29

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H3 := by
  intro H hm avoid
  have hsteps : ∀ k < 13, ∀ p ∈ A k, validForS 8 70781333153792 k p (A (k + 1)) := by
    intro k hk
    interval_cases k
    · intro p hp; change p ∈ ([0] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; exact cas c_0_0
    · intro p hp; change p ∈ ([0] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; exact cas c_1_0
    · intro p hp; change p ∈ ([1] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; exact cas c_2_0
    · intro p hp; change p ∈ ([5] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; exact cas c_3_0
    · intro p hp; change p ∈ ([38,45] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact cas c_4_0
      · exact cas c_4_1
    · intro p hp; change p ∈ ([568,675,685] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact cas c_5_0
      · exact cas c_5_1
      · exact cas c_5_2
    · intro p hp; change p ∈ ([17344,21077,21222,22189] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact cas c_6_0
      · exact cas c_6_1
      · exact cas c_6_2
      · exact cas c_6_3
    · intro p hp; change p ∈ ([1080320,1330470,1362214,1334840,1397411,1398445] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_7_0
      · exact cas c_7_1
      · exact cas c_7_2
      · exact cas c_7_3
      · exact cas c_7_4
      · exact cas c_7_5
    · intro p hp; change p ∈ ([136282112,169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_8_0
      · exact cas c_8_1
      · exact cas c_8_2
      · exact cas c_8_3
      · exact cas c_8_4
      · exact cas c_8_5
      · exact cas c_8_6
      · exact cas c_8_7
      · exact cas c_8_8
      · exact cas c_8_9
    · intro p hp; change p ∈ ([43115889600,43382227904,43914904512,43149982720,45266256376,45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_9_0
      · exact cas c_9_1
      · exact cas c_9_2
      · exact cas c_9_3
      · exact cas c_9_4
      · exact cas c_9_5
      · exact cas c_9_6
      · exact cas c_9_7
      · exact cas c_9_8
      · exact cas c_9_9
      · exact cas c_9_10
      · exact cas c_9_11
      · exact cas c_9_12
      · exact cas c_9_13
      · exact v_9_14
    · intro p hp; change p ∈ ([23133273859669,23133273891413,5609538855445,23133542294046,23132736990950,23133005425382,23133005458148,23133936561894,23202658134701,23134741963320,23134741963376,23136084312774,23136621249345,23136889717696,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_10_0
      · exact cas c_10_1
      · exact cas c_10_2
      · exact cas c_10_3
      · exact cas c_10_4
      · exact cas c_10_5
      · exact cas c_10_6
      · exact cas c_10_7
      · exact cas c_10_8
      · exact cas c_10_9
      · exact cas c_10_10
      · exact cas c_10_11
      · exact cas c_10_12
      · exact v_10_13
      · exact cas c_10_14
      · exact cas c_10_15
      · exact cas c_10_16
      · exact cas c_10_17
      · exact cas c_10_18
      · exact cas c_10_19
      · exact cas c_10_20
      · exact cas c_10_21
      · exact v_10_22
      · exact v_10_23
    · intro p hp; change p ∈ ([23666174047341868,23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948473940658469,23948508029848940,23930984702742821,23930984702742822,23948506021826925,23930982554997048,23948782917145118,23948782917129813,23948782916129941,23948782917144798,23948782917141662,23948782916125846,23948851638719637,23983967557701781,23948851638716949,23948782885685340,23948920360294953,23948920360294923,23948920360293929,23948989081869880,24019152198259363,24019152198259339,24019220919834285] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_11_0
      · exact cas c_11_1
      · exact v_11_2
      · exact v_11_3
      · exact cas c_11_4
      · exact cas c_11_5
      · exact cas c_11_6
      · exact cas c_11_7
      · exact cas c_11_8
      · exact v_11_9
      · exact cas c_11_10
      · exact cas c_11_11
      · exact cas c_11_12
      · exact cas c_11_13
      · exact cas c_11_14
      · exact cas c_11_15
      · exact cas c_11_16
      · exact v_11_17
      · exact v_11_18
      · exact cas c_11_19
      · exact cas c_11_20
      · exact cas c_11_21
      · exact cas c_11_22
      · exact cas c_11_23
      · exact v_11_24
      · exact cas c_11_25
      · exact cas c_11_26
      · exact v_11_27
    · intro p hp; change p ∈ ([48589974475292037716,48589991796626706526,48589991796628804182,49022830976573811373,12165389356333408806,49022848706733580845,12165389356333408813,49004887051061175909,49058858778365274787,49023094928345993528,49095170185302906221,49095170185302675821,49167227916783997470,49167227916783982165,49167227916782982293,49167227916783997150,49167227916783994014,49167227916782978198,49167227916650861717,49167263101424554133,49167298286065111715,49167298286065111691,49167298286065111651,49167298286065108619,49167333470705668838,49203327151805650605] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_12_0
      · exact v_12_1
      · exact v_12_2
      · exact v_12_3
      · exact cas c_12_4
      · exact v_12_5
      · exact v_12_6
      · exact v_12_7
      · exact cas c_12_8
      · exact cas c_12_9
      · exact v_12_10
      · exact v_12_11
      · exact cas c_12_12
      · exact cas c_12_13
      · exact cas c_12_14
      · exact cas c_12_15
      · exact cas c_12_16
      · exact cas c_12_17
      · exact v_12_18
      · exact v_12_19
      · exact cas c_12_20
      · exact v_12_21
      · exact v_12_22
      · exact v_12_23
      · exact v_12_24
      · exact v_12_25
  exact mindeg_classify 8 13 70781333153792 A (by decide) hsteps H hm avoid

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H3 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H3.leaf
