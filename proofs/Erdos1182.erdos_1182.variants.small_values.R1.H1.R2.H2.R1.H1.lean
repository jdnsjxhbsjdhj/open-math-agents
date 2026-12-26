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

/-! Verified BBH classification at 13 vertices for T8_0. -/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H1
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
private theorem c_8_0 : ca 8 136282112 (A 9) [4507329568] = true := by decide +kernel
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
private theorem c_9_0 : ca 9 43115889600 (A 10) [5079852064,5079852064,3538445344] = true := by decide +kernel
private theorem c_9_1 : ca 9 43382227904 (A 10) [3538429504,5036213824] = true := by decide +kernel
private theorem c_9_2 : ca 9 43914904512 (A 10) [3538167904,4039664672] = true := by decide +kernel
private theorem c_9_3 : ca 9 43149982720 (A 10) [854230592,854230592,1391101472,1927971872,2464834592,3001574432,4071121952,5077754912,5077754912,1391101472,1927971872,2464834592,3001574432,4071121952,5077754912] = true := by decide +kernel
private theorem c_9_4 : ca 9 45266256376 (A 10) [4612449312] = true := by decide +kernel
private theorem c_9_5 : ca 9 45267372323 (A 10) [83816993064961,83816993064963,83744263342081,83816993064965,83816993064967,13441791313923,48694377461763,48426991564807,13441791313921,48426991564803,48694377461767,13371200194561,13441791313927,27259121111045] = true := by decide +kernel
private theorem c_9_6 : ca 9 45265275245 (A 10) [48694376403843,73240743646083,48694377448323,73240744690563,83816993064969,83816993064971,75538317772811,55227257193607,81617733878407,82549977678721,83816993064973,40354464727687,58004113752961,75538317772813] = true := by decide +kernel
private theorem c_9_7 : ca 9 45270452589 (A 10) [26949883349761,26949884524801,26949078240001,26949616154881,26949884394241,26949883480321,83816993064975,29176556684173,27533731693453,83816993030401,82721776369921,66293526462721,65198309802241,29176825054093,27534000076815,27534000063373,26949079284481,26949615110401,66284936528641,83808403096321,62999286547201,80522753114881,83816993064977] = true := by decide +kernel
private theorem c_9_8 : ca 9 45272550694 (A 10) [28626942708491,48694377331207,83741310466567,27531726048011,62998749653767,80522216221447,64085679440649,83816993064979,81609146008329,54162165367689,71685631935375,71685631935369,28626942984971,48694377546247,83741310681607,28627211354891,83816993064981,48695182656007,83742115791367,27531726324491,62998749807367,80522216375047,27531994694411,62999286547207,80522753114887] = true := by decide +kernel
private theorem c_9_9 : ca 9 45274649118 (A 10) [5113816096] = true := by decide +kernel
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
private theorem v_9_14 : validForS 8 36169948434793600 9 45813683885 (A 10) := by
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
private theorem c_10_0 : ca 10 23133273859669 (A 11) [1491191876618241,1491191876618243,1491191876618245,1491191876618247,1210670384875523,3964153876,1816671248,1210670384875525,1078179368437767] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_1 : ca 10 23133273891413 (A 11) [1491191876616323,4606706182,1490028201050243,1491191876618249,20038911578243,1215353858,160160324833289,19422836478083] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_2 : ca 10 5609538855445 (A 11) [1482938410739847,593958229512327,460982015496327,1491191876616327,1490028201050247,894230335660167,1286710791831687,1286094716731527,365188648599687,364059190689927] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_3 : ca 10 23133542294046 (A 11) [5615174688,5615174688,440099848981763,1491191876618251,3033400368,444994090568963,1490028201052171,4111074348,1491191876618253,445597407119367] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_4 : ca 10 23132736990950 (A 11) [318048322,353560642,318048292,353560612,318047272,353559592,5185111072,5185111072,5686461472,4650305602,4111631392,1470919630423041,5686429762,4612981792,1078185807610881,5185079362] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_5 : ca 10 23133005425382 (A 11) [854919232,1469270362987523,1422823456,1321971877514243,2496548896,1321971902581763,5686437952,4106768416,5686437952,1033756102657291,1456003729621771,1470919630423043,4106768416,4612958272] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_6 : ca 10 23133005458148 (A 11) [1469270362997123,5686437952,4106768386,1456003729621773,4503131168,4503131168,4612958272,497780572325125,580768384158083,580768367446403,1187795386290563] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_7 : ca 10 23133936561894 (A 11) [318048322,318048322,318048322,318048322,318048292,318048292,318047272,318047272,5185111072,4111631392,5185111072,1491191876059521,1473668409491841,1210816410976641,1193292944408961,4111631392,2355377408,5185111072,318048292,318048292,318047272,318047272,1210678972023681,1491054437106561,1158108572320641,1438484037403521] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_8 : ca 10 23202658134701 (A 11) [1491191876618255,1491185435740175,792492924047375,504938413199375,1491191859906575,1491185419028495,792492898979855,231741968814095,616949188659215,336573723576335,590663988807695,310288523724815,1358732668252175,1323375298396175,1420750671165455,1491184898877455,792492655616015,504938144768015,1323371004477455,1420746377246735,1358732651540495,1323375264972815,1420750646097935,1491184882165775,792492630548495,231741700382735,1323370971054095,1420746352179215,739504593551375,721981126983695,616948651796495,573039314186255,739498152673295,721974686105615,178753663385615,161230196817935,336573186713615,292663849103375,178747222507535,161223755939855,1491191876618257,1491191876618259,881339319203857,863815852636177,792492924047377,336573723576337,1473668393338897,881330731366417,590663988807699,863807264798737,1323375298396177,739504593551377,1420750671165459,178753663385617,721981126983697,792492924047379,292664251750417,907977875824657,1323371004477457,1358733054187537,907977842401297,1323370971054097,792492655616017,739504593551379,231741725450257] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_9 : ca 10 23134741963320 (A 11) [213190210,353150530,353150530,213190210,353150530,353150530,4508116000,3574228000,5581595680,4508116000,3574203970,5581595680,5541727330,5537549410,5537549410,5543824450,5537557570,5537557570,5581571650,3037488160,5537580610,5537580610,5541727330,5537549410,5537549410,5543824450,5537557570,5537557570,5581571650,5537580610,5537580610] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_10 : ca 10 23134741963376 (A 11) [361310407963531,308740008260491,750061120,750061120,361310412878731,361314706797451,308740013175691,308744307094411,1418489888,1418489888,1955352608,3565572128,3565572128,1955352608,3565572128,1210670381728651,1491045846811531,1210670384186251,1491045849269131,4508100160,5581579840,5581579840,1210678972023691,1491054437106571,1158099982025611,1438475447108491,1158099984483211,1438475449566091,4508100160,5581579840,1158108572320651,1438484037403531] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_11 : ca 10 23136084312774 (A 11) [4612457504] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_12 : ca 10 23136621249345 (A 11) [1412483168,873491588,873491588,873499748,873515108,873515108,877709408,806668388,873499748,873515108,873515108,806668388] = true := by decide +kernel
private theorem s_10_13_0_0 : cs 10 23136889717696 0 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_1_1 : cs 10 23136889717696 1 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_2_2 : cs 10 23136889717696 2 0 0 (A 11) [890013248,890013248,890013248,1426884128,1963754528,2500617248,3574096928,4643644448,5650277408,1426884128,1963754528,2500617248,3574096928,4643644448,5650277408,1426884128,1963754528,2500617248,3574096928,4643644448,5650277408] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_13_3_3 : cs 10 23136889717696 3 0 0 (A 11) [340838498,340838498,340838498,342935618,345032258,349210178,353142338,353142338,342935618,345032258,349210178,353142338,353142338,342935618,345032258,349210178,353142338,353142338,5474618498,5508172898,5575280738,5642127458,4635494498,5510270018,5577377858,5644224578,4637591618,5579474498,5646321218,4639688258,5650253378,4643620418,5650277408,3574072898,5474618498,5508172898,5575280738,5642127458,4635494498,5510270018,5577377858,5644224578,4637591618,5579474498,5646321218,4639688258,5650253378,4643620418,3574072898,5474618498,5508172898,5575280738,5642127458,4635494498,5510270018,5577377858,5644224578,4637591618,5579474498,5646321218,4639688258,5650253378,4643620418,3574072898] = true := by decide +kernel
private theorem s_10_13_4_4 : cs 10 23136889717696 4 687 0 (A 11) [] = true := by decide +kernel
private theorem s_10_13_5_5 : cs 10 23136889717696 5 687 0 (A 11) [] = true := by decide +kernel
private theorem v_10_13 : validForS 8 36169948434793600 10 23136889717696 (A 11) := by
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
private theorem c_10_14 : ca 10 23409896739358 (A 11) [5113816096] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_15 : ca 10 23409896724053 (A 11) [1491191876618261,1491191876618263,1473668410050583,1210816411535383,1193292944967703,1491187331010581,1491187331010583,1473663864442903,1210811865927703,1193288399360023,1491191876618265,1491187331010585,1358728518471705,1358733064079385] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_16 : ca 10 23409895724181 (A 11) [1438347104487705,1491191876618267,1210816411535387,5184840200,3396667394,1491191876618269,1210816411535389,758202669178907,758202669178909,758202401792027,1323407480357145,758202401792029,863805076474897,1491191876618271,1210816411535391,1491191609231391,1270834393656337,1210816144148511] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_17 : ca 10 23410165207189 (A 11) [1438347104489625,1455870571057305,1437251887829145,1454775354396825,876500957663385,894024424231065,3396667424,3396667424,4470392864,5543872544,5543872544,4470392864,5543872544,1491191876618273,1490096659957793,929345729792033,1438347121262745,1437251904602265,876500974436505,1491191609231393,1490096392570913,929345462405153,1473668410050593,1472573193390113,911822263224353,1455870587830425,1454775371169945,894024441004185,1473668142663713,1472572926003233,911821995837473,573018247840659,907956440973457,906313615982737,65187220734097,907956708360337,906313883369617,65187488120977] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_18 : ca 10 23409895720086 (A 11) [723206731512349,758459360360989,1491119147323553,1455870587830433,793592709808669,1456067384451233,1491191876618275,1158031241584675,758202669171229,1491191876616353,1456067384483875,1175691919400995] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_19 : ca 10 23410433675939 (A 11) [1491191876618277,1491191876618279,1491123425576999,1456076492441639,1491187598428199,1488997165107239,647870769858599,1491119147386919,1488928714065959,647802318817319,1456072214251559,1453881780930599,612755385681959] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_20 : ca 10 23410433675915 (A 11) [1491191876618281,1490096659957801,929345729792041,1491123425577001,1456076492441641,1490028208916521,1454981275781161,929277278750761,894230345615401,1491191876618283,1491191876618285,1491123425577005,1456076492441645,1491191876618287,1491123425577007,1456076492441647,1490096659957807,1490028208916527,1454981275781167,929345729792047,929277278750767,894230345615407,1491191859906605,1491123408865325,1456076475729965,1491191859906607,1490096643246127,929345713080367,1491123408865327,1490028192204847,929277262039087,1456076475729967,1454981259069487,894230328903727,67396946207377,1469274271621777,1491191876618289,1473655138263697,67157367562897,1469034692977297,12411332733457,1491191876618291,853537727982097,1473415559619217,855180552972817] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_10_21 : ca 10 23410433675875 (A 11) [1455870604480685,1438347137913005,1455866326290605,1453675892969645,1491191876618293,612549497721005,1438342859722925,1436152426401965,595026031153325,1491191876616365,1455870604513333,1491187598426285,1488997165105325,647870769856685,1491191609229485,1491187331039405,1488996897718445,647870502469805,1491191876618295,1491187598428215,1488997165107255,647870769858615,1438347137945655,1438342859755575,1436152426434615,595026031185975,1491191609231415,1491187331041335,1488996897720375,647870502471735,1438346870558775,1438342592368695,1436152159047735,595025763799095] = true := by decide +kernel
private theorem s_10_22_0_0 : cs 10 23410702144230 0 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_22_1_1 : cs 10 23410702144230 1 0 0 (A 11) [] = true := by decide +kernel
private theorem s_10_22_2_2 : cs 10 23410702144230 2 0 0 (A 11) [1491191876618297,1456075957667897,1455870604544057,1438484307445817,1456076492410937,1456076467343417,1456065771868217,1452232513556537,190542920683577,1456075957637177,1456075932569657,1456065237094457,1452231978782777,190542385909817,1455870604513337,1455870579445817,1455859883970617,1452026625658937,190337032785977,1438484307415097,1438484282347577,1438473586872377,1434640328560697,172950735687737] = true := by decide +kernel
private theorem s_10_22_3_3 : cs 10 23410702144230 3 1 0 (A 11) [1491191876618299,1491191609231419,1491054707148859,1438484307445819,1491191859906619,1491191876618301,1491183303526459,1473531507968061,1487347897733179,1456076492441661,366395793213499,1491191592519739,1491183036139579,1473530705807421,1487347630346299,1456075957667901,366395525826619,1491054690437179,1491046134057019,1487210728263739,1438347137976381,366258623744059,1438484290734139,1438475734353979,1434640328560699,313688224041019] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_22_3_4 : cs 10 23410702144230 3 0 1 (A 11) [1491191859814459,1473668410019901,1491183303434299,1473531507937341,1487347897671739,1438484307415101,225658304798779,1473668384952381,1491183261655099,1473531482869821,1487347864248379,1438484282347581,225658271375419,1473657689477181,1469824431165501,208134838292541,1473520787394621,1487335029678139,1438473586872381,225645436805179,1469687529082941,1434640328560701,361452302704699,207997936209981,172950735687741,1491191592427579,1491183036047419,1473530705776701,1487347630284859,1438484040028221,366395525734459,1491182994268219,1473530680709181,1487347596861499,1438484014960701,225658003988539,1473519985233981,1487334762291259,1438473319485501,225645169418299,1469686726922301,1434640061173821,361452035317819,207997134049341,172950468300861,1491054690345019,1491046133964859,1487210728202299,1438347137945661,366258623651899,1491046092185659,1487210694778939,1438347112878141,225521101905979,1487197860208699,1438336417402941,225508267335739,1434503159091261,361315133235259,172813566218301,1438484290641979,1438475734261819,1434640328499259,313688223948859,1438475692482619,1434640295075899,172950702202939,1434627460505659,172937867632699,308744733532219] = true := by decide +kernel
private theorem s_10_22_4_5 : cs 10 23410702144230 4 1 0 (A 11) [1456076492439729,1456072214249649,1453881780928689,612755385680049,1456075957665969,1455870604542129,1438484307443889,1456071679475889,1453881246154929,612754850906289,1455866326352049,1453675893031089,612549497782449,1438480029253809,1436289595932849,595163200684209,1456072180826289,1453881747505329,612755352256689,1453868912935089,612742517686449,608361651044529,1456071646052529,1453881212731569,612754817482929,1453868378161329,612741982912689,608361116270769,1455866292928689,1453675859607729,612549464359089,1453663025037489,612536629788849,608155763146929,1438479995830449,1436289562509489,595163167260849,1436276727939249,595150332690609,590769466048689] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_22_4_6 : cs 10 23410702144230 4 0 1 (A 11) [608361649996209,612742516638129,1453868911886769,612755351208369,1453881746457009,1456072179777969,612755384631729,1453881779880369,1456072213201329,1491191876618303,1456076491391409,608360847835569,612741714477489,1453868109726129,612754549047729,1453880944296369,1456071377617329,612754582471089,1453880977719729,1456071411040689,1456075689230769,608087043670449,612467910312369,1453594305561009,612480744882609,1453607140131249,1455797573452209,612480778305969,1453607173554609,1455797606875569,1455801885065649,573177280004529,577558146646449,1418684541895089,577570981216689,1418697376465329,1420887809786289,577571014640049,1418697409888689,1420887843209649,1420892121399729] = true := by decide +kernel
private theorem s_10_22_5_7 : cs 10 23410702144230 5 683 0 (A 11) [] = true := by decide +kernel
private theorem v_10_22 : validForS 8 36169948434793600 10 23410702144230 (A 11) := by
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
private theorem s_10_23_2_2 : cs 10 23479155250861 2 0 0 (A 11) [1491191876618305,1491191859906625,1491183303526465,1355438840975425,366395793213505,1358733063004225,1358732528230465,1358527175106625,1420892121405505,1491191858862145,1358732511518785,1358527158394945,1420892104693825,1491183302481985,1491182767708225,1358518602014785,1420883548313665,1355438839930945,1355438305157185,1355232952033345,1285139085762625,233936979599425,233936444825665,233731091701825,296096038000705] = true := by decide +kernel
private theorem s_10_23_3_3 : cs 10 23479155250861 3 1 0 (A 11) [1491191876618307,1358733064048707,1491191609231427,1358728785858627,1491054707148867,1355438840975427,1438484307445827,515411957289027,1491191859906627,1491183303526467,1487897653545027,366395793213507,1491191592519747,1358728752435267,1491054690437187,1355438824263747,1438484290734147,233936963932227,1491183036139587,1491046134057027,1355430267883587,1438475734353987,233928407552067,1487897386158147,1487760484075587,1435190084372547,511018222653507,366395525826627,366258623744067,313688224041027] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_10_23_3_4 : cs 10 23479155250861 3 0 1 (A 11) [1358733063004227,1491191607142467,1358728784814147,1491054705059907,1355438839930947,1420892120361027,233936979599427,1358732528230467,1358527175106627,1288433308835907,1358728250040387,1491053902899267,1355438305157187,1420891585587267,515411421470787,1358522896916547,1355232952033347,1420686232463427,515206068346947,1288429030645827,1285139085762627,445112202076227,1491191590430787,1358728751390787,1491054688348227,1355438823219267,1420892103649347,233936962887747,1358728216617027,1491053886187587,1355438288445507,1420891568875587,233936428113987,1358522863493187,1355232935321667,1420686215751747,233731074990147,1288428997222467,1285139069050947,163637208719427,1491183034050627,1491046131968067,1355430266839107,1420883547269187,233928406507587,1491045329807427,1355429732065347,1420883012495427,233927871733827,1355224378941507,1420677659371587,233722518609987,1285130512670787,163628652339267,1487897384069187,1487760481986627,1417597897287747,511018221609027,1487759679825987,1417597362513987,511017686835267,1417392009390147,510812333711427,440718467440707,366395523737667,366258621655107,296096036956227,366257819494467,296095502182467,295890149058627] = true := by decide +kernel
private theorem s_10_23_4_5 : cs 10 23479155250861 4 1 0 (A 11) [1208625978212531,1208613143642291,926051523428531,645676058345651,1208625710825651,1208488808743091,1155918409040051,1208612876255411,926051256041651,645675790958771,1208475974172851,1155905574469811,925914353959091,645538888876211,873343954256051,592968489173171,1490088053440691,1207526449938611,645676008210611,1207509337178291,645658895450291,643477035221171,1490087786053811,1207526182551731,645675740823731,1489950883971251,1437380484268211,1207389280469171,645538838741171,1154818880766131,592968439038131,1207509069791411,645658628063411,1207372167708851,645521725980851,1154801768005811,592951326277811,643476767834291,643339865751731,590769466048691] = true := by decide +kernel
private theorem s_10_23_4_6 : cs 10 23479155250861 4 2 1 (A 11) [1341209327972531,1358595892457651,1306025492754611,1341205049782451,1339014616461491,497888221212851,1358591614267571,1306021214564531,1356401180946611,515274785697971,1303830781243571,462704385994931,1358595090297011,1306024690593971,1305750886428851,1358590812106931,1306020412403891,1356400378785971,515273983537331,1303829979082931,462703583834291,1305746608238771,1303556174917811,462429779669171] = true := by decide +kernel
private theorem s_10_23_4_7 : cs 10 23479155250861 4 0 3 (A 11) [1490087783442611,1207526179940531,645675738212531,1489950881360051,1437380481657011,1207389277857971,645538836129971,1154818878154931,592968436426931,1358590770327731,1306020370624691,1356400337006771,515273941758131,1303829937303731,462703542055091,1305746566459571,1303556133138611,462429737889971,1207509067180211,645658625452211,1207372165097651,645521723369651,1154801765394611,592951323666611,1207371229243571,645520787515571,1154800829540531,592950387812531,1303541159473331,462414764224691,643476765223091,643339863140531,590769463437491,643338927286451,590768527583411,590460497897651] = true := by decide +kernel
private theorem s_10_23_5_8 : cs 10 23479155250861 5 0 0 (A 11) [1491191876618309,1358733064048709] = true := by decide +kernel
private theorem v_10_23 : validForS 8 36169948434793600 10 23479155250861 (A 11) := by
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
private theorem c_11_0 : ca 11 23666174043213094 (A 12) [5688165408,5757371424,4673807392,5688165408,5757772832,5757772832,5757371424,6259123232,5210416160] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_1 : ca 11 23666174045277478 (A 12) [5757371424,5757371424,5177254944,2536809504,2464831008,5757371424] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_2 : ca 11 23666174313711910 (A 12) [5688011328,5753161760,5616846880,5616846880,5753161760,4505359362] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_3 : ca 11 5686753747355942 (A 12) [921326208,885674112,5176830528,4505359392,5572808832,2464831008,2429178912] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_4 : ca 11 23666174047341868 (A 12) [6259100192,6180983328,6259100192,6250703424,5075777088] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_5 : ca 11 23666380201543096 (A 12) [6225290272,6225290272,4078330912,6225290272,4037431840,4679951392,4679951392] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_6 : ca 11 23666380203640240 (A 12) [4138095136,4138095136,5209738784,5209738784,5209738784,5113783872,3934672416] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_7 : ca 11 23736850414457483 (A 12) [1463092746,3610575370,3073705504,3073705504] = true := by decide +kernel
private theorem s_11_8_0_0 : cs 11 23736919136031395 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_8_1_1 : cs 11 23736919136031395 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_8_2_2 : cs 11 23736919136031395 2 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_8_3_3 : cs 11 23736919136031395 3 0 0 (A 12) [26260989827155969,743911040,743911040,711890720,711890720,26260989827155971,26260886773106691,17209945574443011,10480934412453891,26260989827155973,17209876871743493,10480934412453893,10480865709754373,16929570109360133,16929501406660613,10200558947371013,10200490244671493] = true := by decide +kernel
private theorem s_11_8_4_4 : cs 11 23736919136031395 4 0 0 (A 12) [1463092746,26260989827155975,25980614362073095,26260989827155977,25980614362073097,17209945574443015,10480934412453895,16929570109360135,1855259660,10200558947371015,26260886773106695,25980511308023815,26260989827155979,21774982385829899,26260886773106699,21774879331780619,2933334536,1854543650,2322478880,2322478880,26260989827155981,21774982385829901,3932698400,3932698400,3932698400,5038812800,6112292480,6112292480,5038812800,1462505090,6112292480,10480934412453901,10480865709754381,26260989827155983] = true := by decide +kernel
private theorem s_11_8_5_5 : cs 11 23736919136031395 5 1407 0 (A 12) [] = true := by decide +kernel
private theorem s_11_8_6_6 : cs 11 23736919136031395 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_8 : validForS 8 36169948434793600 11 23736919136031395 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_4_4
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1407 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_5_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736919136031395).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_8_6_6
private theorem s_11_9_0_0 : cs 11 23736850414491309 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_1_1 : cs 11 23736850414491309 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_2_2 : cs 11 23736850414491309 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_9_3_3 : cs 11 23736850414491309 3 0 0 (A 12) [926222944,926222944,389352034,389352034,926222944,353839714,353839714,926222944,389352034,389352034,353839714,353839714,1999964704,1999964704,389351974,389351974,3073705504,3073705504,389350954,389350954,2928030230,2928031250,2928030230,2928031250,1999964704,353839654,353839654,3073705504,353838634,353838634,2890280980,2890282000,2890280980,2890282000,1999964704,389351974,389351974,3073705504,389350954,389350954,2928030230,2928030230,2928031250,2928031250,353839654,353839654,353838634,353838634,2890280980,2890282000,2890280980,2890282000] = true := by decide +kernel
private theorem s_11_9_4_4 : cs 11 23736850414491309 4 1 0 (A 12) [780826400,743077120,780826400,743077120] = true := by decide +kernel
private theorem s_11_9_4_5 : cs 11 23736850414491309 4 0 1 (A 12) [1854551840,5757773344,4684293664,5757773344,5185644064,6259123744,2928031520,4684293664,2928031520,5757773344,1816802560,2890282240,5185644064,2890282240,6259123744,1854551840,2928031520,1816802560,2890282240] = true := by decide +kernel
private theorem s_11_9_5_6 : cs 11 23736850414491309 5 1941 0 (A 12) [] = true := by decide +kernel
private theorem s_11_9_6_7 : cs 11 23736850414491309 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_9 : validForS 8 36169948434793600 11 23736850414491309 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1941 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23736850414491309).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_9_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_10 : ca 11 23948508029864301 (A 12) [5686478368,4680107552,5753587232,4612998688,5686478368,6259140128,3610576416,5757781536,3610576416,26260989827155985,9441198005307655,9721573470390535,2712186843318535,2992562308401415] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_11 : ca 11 23948473940658469 (A 12) [26260989827155987,4680107522,2532622854,26260989827155989,26223607001192467,9441185169249415,26260989827155991,24141648826533911,26260989827155993] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_12 : ca 11 23948508029848940 (A 12) [926221888,6259140128,6259140128,4111935008,2536834050] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_13 : ca 11 23930984702742821 (A 12) [4679565834,1458342402,1458342402,16222801024844939,26260989827155995,17197852384831515,26260985548965915,24093338758558857,17197848106641435] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_14 : ca 11 23930984702742822 (A 12) [925665856,3609733696,3605547552,3605547552,1458342432,22733045483340295] = true := by decide +kernel
private theorem s_11_15_0_0 : cs 11 23948506021826925 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_15_1_1 : cs 11 23948506021826925 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_15_2_2 : cs 11 23948506021826925 2 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_15_3_3 : cs 11 23948506021826925 3 0 0 (A 12) [26260989827155997,14533162508126237,3030912555767837,15151973557905437,2562148728680477,16709391101902877,10051262060709917,9447775621398557,12469633741467677,21437028205467677,7048669528147997] = true := by decide +kernel
private theorem s_11_15_4_4 : cs 11 23948506021826925 4 0 0 (A 12) [12767542872417431,7699043635970715,8225837502169755,6254928904,4608804868,3969329668,2880829318681751,15099394601812635,25643056288508955,24140544977996951,16427924714959511,1750528522,25963090895470875,14308598738467991,25118459273315355,5185660418,3606381062,2956406278,16335839880217751,19040869126720151,2390020098,15133286423079195,26259885383027351,25664028295594395,14814568615411995,10648511101043351,19317549750780315,25399049767129751,1177728526,13973236598473755,1750086668,19035662589107351,710216712] = true := by decide +kernel
private theorem s_11_15_5_5 : cs 11 23948506021826925 5 2047 0 (A 12) [] = true := by decide +kernel
private theorem s_11_15_6_6 : cs 11 23948506021826925 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_15 : validForS 8 36169948434793600 11 23948506021826925 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_4_4
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_5_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948506021826925).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_15_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_16 : ca 11 23948645341630764 (A 12) [6116534848,781658688,3963038272,5207903776,6214536736,6116485696,1784098336,5207903776,6214536736] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_17 : ca 11 23930982554997048 (A 12) [850816576,2926989856,3931533856,5003177536,1320579616,1857442336] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_18 : ca 11 23948782917145118 (A 12) [5113816096] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_19 : ca 11 23948782917129813 (A 12) [605450986,1311381286,1378490086,1445597926,1311381286,1378490086,1445597926,1108783846,1108260646,1108522726,1108783846,1108260646,1108522726,1108783846,6259139616,6259139616,6259139616,6259139616] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_20 : ca 11 23948782916129941 (A 12) [26260989827155999,21774982385829919,25980614362073119,21494606920747039,3895929440,4969654880,4969654880,6043134560,6043134560,1850357536,26260989827156001,2923837216,26260989827156003,26260989559769121,604665646,1177425706,1177425706,26260989825618071,25980614360535191,21774982384291991,21494606919209111,1244534566,776632096,26260989157150871,26258039436903177,21774981715824791,1244534566,25980613692067991,25276725309113097,21494606250741911] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_21 : ca 11 23948782917144798 (A 12) [6259139076,6254944772,6187835908,6259139076,6254944772,6187835908,6259139586,6254945282,6187836418,5686477856,6259139616,4612998176,5686477856,3610575904,4684301344,5757781024,5185659936,4680107040,5753586720,6259139616,4612998176,5686477856,6259139616,4612998176,5686477856,6259139586,6254945282,6187836418,3610575904,5185659936,6259139616,4684301344,4680107040,4612998176,5757781024,5753586720,5686477856,69891886,69891826,69890806,69891886,69891886,69891826,69891826,69890806,69890806] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_22 : ca 11 23948782917141662 (A 12) [6259139076,26260989827156005,25980614362073125,6259139586,6259139616,6259139616,4111934496,5185659936,6259139616,2755031776,2755031776,1850349346,1917458146,1984565986,1175336746,1175336746,1175598826,1175859946,1175859946,1175598826,1175859946] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_23 : ca 11 23948782916125846 (A 12) [26260917097861281,3610575874,1680783136,2536833540,26260989827156007,25980614362073127,21774982385829927,21494606920747047,26260989827154081,26260989827156009,25980614362073129,26242371142387991,26260782983059983,17270356259735831,25681620212222231,17209871818109581,16709605329570071] = true := by decide +kernel
private theorem s_11_24_0_0 : cs 11 23948851638719637 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_1_1 : cs 11 23948851638719637 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_2_2 : cs 11 23948851638719637 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_24_3_3 : cs 11 23948851638719637 3 0 0 (A 12) [910848736,26260989827156011,26243466360588331,17271451477936171,910848736,26259894610495531,26242371143927851,17270356261275691,910848736,25699143680329771,25681620213762091,16709605331109931,3935774240,5009499680,6082979360,3935774240,3935774240,5009499680,5009499680,6082979360,6082979360,1984574176,26260989826111531,12679685552621611,3707670669969451,3058053856,26260989291337771,12679685017847851,3707670135195691,1984574176,26259894609451051,12678590335961131,3706575453308971,3058053856,26259894074677291,12678589801187371,3706574918535211,1984574176,25699143679285291,12117839405795371,3145824523143211,3058053856,25699143144511531,12117838871021611,3145823988369451] = true := by decide +kernel
private theorem s_11_24_4_4 : cs 11 23948851638719637 4 1 0 (A 12) [2751870766,1177948906,1177948906,1177948906,26260782983061903,16926487619520783,25697841619575183,26190689116791183,16900202419669263,25627747753304463,3760651910160783,3442180095691023,3197710546674063,1245057766,26260783918915983,3725288635302543,17183310959280783,26190690052645263,17209596159132303,3760652846014863,1245057766,16926489090148623,3440532303577743,16898554627555983,16900203890297103,16924839827407503,3442181566318863,1245057766,25697842555429263,2599405908329103,16057428232307343,25627748689158543,16083713432158863,3197711482528143] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_24_4_5 : cs 11 23948851638719637 4 0 1 (A 12) [6041037410,6041037410,6082979360,6041037410,6041037410,6041037410,6041037410,6041037410,6041037410,6041037410,6041037410,1249252066,26260783921004943,3725288630602383,17183310954580623,26190690054734223,17209596154432143,3760652848103823,3058053856,3725287159974543,17183309483952783,17209594683804303,1249252066,16926489094848783,3440532298877583,16898554622855823,16900203894997263,16924839822707343,3442181571019023,3440530828249743,16898553152227983,16924838352079503,1249252066,25697842557518223,2599405903628943,16057428227607183,25627748691247503,16083713427458703,3197711484617103,2599404433001103,16057426756979343,16083711956830863] = true := by decide +kernel
private theorem s_11_24_5_6 : cs 11 23948851638719637 5 1375 0 (A 12) [] = true := by decide +kernel
private theorem s_11_24_6_7 : cs 11 23948851638719637 6 1375 0 (A 12) [] = true := by decide +kernel
private theorem v_11_24 : validForS 8 36169948434793600 11 23948851638719637 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1375 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948851638719637).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1375 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_24_6_7
private theorem s_11_25_0_0 : cs 11 23983967557701781 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_25_1_1 : cs 11 23983967557701781 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_25_2_2 : cs 11 23983967557701781 2 0 0 (A 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_25_3_3 : cs 11 23983967557701781 3 0 0 (A 12) [26260989827156013,26243466360588333,17271451477936173,26259894610495533,26242371143927853,17270356261275693,25699143680329773,25681620213762093,16709605331109933,3396667424,3396667424,3396667424,4470392864,5543872544,4470392864,5543872544,4470392864,5543872544,24141648825489453,24140553608828973,23579802678663213,26260989801996333,26259894585335853,25699143655170093,24141648424409133,24140553207748653,23579802277582893,24124125358921773,24123030142261293,23562279212095533,26243466335428653,26242371118768173,25681620188602413,24124124957841453,24123029741180973,23562278811015213,15152110476269613,15151015259609133,14590264329443373,17271451452776493,17270356236116013,16709605305950253,15152110075189293,15151014858528813,14590263928363053] = true := by decide +kernel
private theorem s_11_25_4_4 : cs 11 23983967557701781 4 1 0 (A 12) [26260989827156015,26260989827156017,26259894610495537,25699143680329777,24141648825489457,17209871818107661,17207133776456461,16225819648666381,24124125358921777,10498384122686221,10495646081035021,9514331953244941,15152110476269617,21713402726001421,21710664684350221,20729350556560141,26260989559769137,23575851408907021,23532042742487821,7831016697846541,26259894343108657,23156383427943181,23112574761523981,7411548716882701,25699143412942897,23857322090650381,23813513424231181,8112487379589901] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_25_4_5 : cs 11 23983967557701781 4 0 1 (A 12) [3895929440,3396667424,3895929440,3396667424,4969654880,6043134560,6043134560,4969654880,3396667424,6043134560,4470392864,3895929440,4470392864,5543872544,5543872544,5543872544,4969654880,4470392864,5543872544,6043134560,24141648808716337,17209871860040461,17207133818389261,16225819690599181,17209873196974861,17207135155323661,16225821027533581,24124125342148657,10498384164619021,10495646122967821,9514331995177741,10498385501553421,10495647459902221,9514333332112141,15152110459496497,21713402767934221,21710664726283021,20729350598492941,21713404104868621,21710666063217421,20729351935427341] = true := by decide +kernel
private theorem s_11_25_5_6 : cs 11 23983967557701781 5 31 0 (A 12) [] = true := by decide +kernel
private theorem s_11_25_6_7 : cs 11 23983967557701781 6 2047 0 (A 12) [] = true := by decide +kernel
private theorem v_11_25 : validForS 8 36169948434793600 11 23983967557701781 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_4_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 31 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_5_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23983967557701781).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2047 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_25_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_26 : ca 11 23948851638716949 (A 12) [6116532742,6116516358,6116254214,5042512390,6116532742,6116516358,6116254214,5042512390,2895308320,2895308320,3969033760,5042513440,5042513440,5042513440,3969033760,5042513440,5042513440,6116533762,6116517378,6116255234,5042513410,3058053856,4131795616,5205536416,6212169376,3058053856,4131795616,5205536416,6212169376,6116533762,6116517378,6116255234,5042513410,3058053856,4131795616,5205536416,6212169376,3058053856,4131795616,5205536416,6212169376,104223466,6008607466,3825612586,4899354346,5973095146,104223466,3825612586,4899354346,5973095146] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_27 : ca 11 23948782885685340 (A 12) [1242968806,1779839716,917694016,2752934626,1985145376,3056789056,4134685216,5208164896,6214797856,2786480866,1450371616,4134685216,5208164896,6214797856] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_28 : ca 11 23948920360294953 (A 12) [1446177376,907177636,907177636,907177636,907193956,907209316,907209316,840362596,907193956,907209316,907209316,840362596,907193956,907209316,907209316,840362596] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_29 : ca 11 23948920360294923 (A 12) [639021796,639021796,639021796,639038116,639053476,639053476,639038116,639053476,639053476,639038116,639053476,639053476,6010573546,1446145696,710284006,777392806,844500646,911347366,1446145696,710284006,777392806,844500646,911347366,1446145696,710284006,777392806,844500646,911347366,1983008416,712381156,779489956,846597796,913444516,1983008416,712381156,779489956,846597796,913444516,1983008416,712381156,779489956,846597796,913444516,638498596,638760676,639021796,638498596,638498596,638760676,639021796,638760676,639021796,638776996,639038116,643247776,639053476,638776996,639038116,639053476,638776996,639038116,639053476] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_30 : ca 11 23948920360293929 (A 12) [907177636,907177636,907193956,907209316,907209316,911403616,840362596,907193956,907209316,907209316,840362596,1444048546,1444048546,1444064866,1446177376,1444080226,1444080226,1377233506,1444064866,1444080226,1444080226,1377233506,1999545376,3073270816,4146750496,5216298016,6222930976,1999545376,3073270816,4146750496,5216298016,6222930976,1999545376,3073270816,4146750496,5216298016,6222930976,1999545376,3073270816,4146750496,5216298016,6222930976] = true := by decide +kernel
private theorem s_11_31_0_0 : cs 11 23948989081869880 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_31_1_1 : cs 11 23948989081869880 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_31_2_2 : cs 11 23948989081869880 2 0 0 (A 12) [925804096,925804096,925804096,925804096,1462674976,1999545376,3073270816,4146750496,5216298016,6222930976,1462674976,1999545376,3073270816,4146750496,5216298016,6222930976,1462674976,1999545376,3073270816,4146750496,5216298016,6222930976,1462674976,1999545376,3073270816,4146750496,5216298016,6222930976] = true := by decide +kernel
private theorem s_11_31_3_3 : cs 11 23948989081869880 3 1 0 (A 12) [374532706,374532706,374532706,374532706,376629826,380823106,925804096,385001026,925804096,388933186,925804096,388933186,376629826,380823106,385001026,925804096,388933186,925804096,388933186,376629826,380823106,385001026,388933186,925804096,388933186,376629826,380823106,385001026,388933186,388933186] = true := by decide +kernel
private theorem s_11_31_3_4 : cs 11 23948989081869880 3 2 1 (A 12) [6011621026,6078729826,1462674976,6145837666,1462674976,6212684386,1462674976,5206051426,6011621026,6078729826,6145837666,1462674976,6212684386,1462674976,5206051426,6011621026,6078729826,6145837666,6212684386,1462674976,5206051426,6011621026,6078729826,6145837666,6212684386,5206051426] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_31_3_5 : cs 11 23948989081869880 3 0 3 (A 12) [6080826946,1999545376,6147934786,1999545376,6214781506,1999545376,5208148546,3073270816,6152128066,3073270816,6218974786,3073270816,5212341826,4146750496,5216298016,6222930976,4146750496,6222906946,4146750496,5216273986,5216298016,5216298016,4146726466,6222930976,6222930976,6080826946,6147934786,1999545376,6214781506,1999545376,5208148546,6152128066,3073270816,6218974786,3073270816,5212341826,4146750496,6222906946,4146750496,5216273986,5216298016,5216298016,4146726466,6222930976,6222930976,6080826946,6147934786,6214781506,1999545376,5208148546,6152128066,6218974786,3073270816,5212341826,6222906946,4146750496,5216273986,5216298016,4146726466,6222930976,6080826946,6147934786,6214781506,5208148546,6152128066,6218974786,5212341826,6222906946,5216273986,4146726466] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_31_4_6 : cs 11 23948989081869880 4 1 0 (A 12) [106376866,106376866,106376866,106376866,173485666,240593506,307685986,374532706,173485666,240593506,307685986,374532706,173485666,240593506,307685986,374532706,173485666,240593506,307685986,374532706,175582786,242690626,309783106,376629826,246883906,313976386,380823106,318154306,385001026,388933186,175582786,242690626,309783106,376629826,246883906,313976386,380823106,318154306,385001026,388933186,175582786,242690626,309783106,376629826,246883906,313976386,380823106,318154306,385001026,388933186,175582786,242690626,309783106,376629826,246883906,313976386,380823106,318154306,385001026,388933186] = true := by decide +kernel
private theorem s_11_31_4_7 : cs 11 23948989081869880 4 2 1 (A 12) [3053867746,4127609506,5201350306,6207983266,4127871586,5201612386,6208245346,5201873506,6208506466,6141659746,3053867746,4127609506,5201350306,6207983266,4127871586,5201612386,6208245346,5201873506,6208506466,6141659746,3053867746,4127609506,5201350306,6207983266,4127871586,5201612386,6208245346,5201873506,6208506466,6141659746,3053867746,4127609506,5201350306,6207983266,4127871586,5201612386,6208245346,5201873506,6208506466,6141659746] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_31_4_8 : cs 11 23948989081869880 4 0 3 (A 12) [4127879746,5201620546,6208253506,5201881666,6208514626,6141667906,5201897026,6208529986,6141683266,6222930976,6074590786,4127879746,5201620546,6208253506,5201881666,6208514626,6141667906,5201897026,6208529986,6141683266,6074590786,4127879746,5201620546,6208253506,5201881666,6208514626,6141667906,5201897026,6208529986,6141683266,6074590786,4127879746,5201620546,6208253506,5201881666,6208514626,6141667906,5201897026,6208529986,6141683266,6074590786] = true := by decide +kernel
private theorem s_11_31_5_9 : cs 11 23948989081869880 5 1367 0 (A 12) [] = true := by decide +kernel
private theorem s_11_31_6_10 : cs 11 23948989081869880 6 1367 0 (A 12) [] = true := by decide +kernel
private theorem v_11_31 : validForS 8 36169948434793600 11 23948989081869880 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_3_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_3_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_4_6
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_4_7
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_4_8
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1367 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_5_9
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 23948989081869880).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1367 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_31_6_10
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_32 : ca 11 24019152198259363 (A 12) [26260989827156019,26260989827156021,26260921376114741,26225874442979381,10648511117887541,26260985548965941,26258795115644981,23298327719282741,26260917097924661,26258726664603701,23298259268241461,26225870164789301,26223679731468341,23263212335106101,10648506839697461,10646316406376501,11924531012241461] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_11_33 : ca 11 24019152198259339 (A 12) [26260989827156023,26259894610495543,25699143680329783,26260921376114743,26225874442979383,12767852119001143,26259826159454263,26224779226318903,12766756902340663,25699075229288503,25664028296153143,12206005972174903,26260989827156025,26260989827156027,26260921376114747,26225874442979387,12767852119001147,26260989827156029,26260921376114749,26225874442979389,12767852119001149,26259894610495549,26259826159454269,26224779226318909,12766756902340669,25699143680329789,25699075229288509,25664028296153149,12206005972174909,26260989810444347,26260921359403067,26225874426267707,12767852102289467,26260989810444349,26259894593783869,25699143663618109,26260921359403069,26259826142742589,25699075212576829,26225874426267709,26224779209607229,25664028279441469,12767852102289469,12766756885628989,12206005955463229,26260989827156031,25694187337029937,26243466360588351,24993248674322737,12767852119001151,26259894610495551,25699143680329791,26242371143927871,25412716655286577,12766756902340671,25681620213762111,12206005972174911,25694118885988657,26225805991938111,24993180223281457,12767783667959871,25659071952853297,26260989827156033,12201049628875057,24958133290146097,12732736734824511,11500110966167857,26224710775277631,25412648204245297,12766688451299391,25377601271109937,12731641518164031,11919578947131697,25663959845111871,12205937521133631,12170890587998271] = true := by decide +kernel
private theorem s_11_34_0_0 : cs 11 24019220919834285 0 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_34_1_1 : cs 11 24019220919834285 1 0 0 (A 12) [] = true := by decide +kernel
private theorem s_11_34_2_2 : cs 11 24019220919834285 2 0 0 (A 12) [26260989827156035,26260989810444355,26260981254064195,26257695604082755,25136193743751235,26260989826111555,26260989291337795,26260783938213955,26190690071943235,3760652865312835,26260989809399875,26260989274626115,26260783921502275,26190690055231555,3760652848601155,26260981253019715,26260980718245955,26260775365122115,26190681498851395,3760644292220995,26257695603038275,26257695068264515,26257489715140675,26187395848869955,3757358642239555,25136193742706755,25136193207932995,25135987854809155,25065893988538435,2635856781908035] = true := by decide +kernel
private theorem s_11_34_3_3 : cs 11 24019220919834285 3 1 0 (A 12) [26260989827156037,26260989827156039,26260989559769157,26260985548965959,26260852657686597,26257695604082759,26208282257983557,25417668720396359,8264252492679237,26260989810444357,26260981254064197,26257695604082757,25136193743751237,26260989543057477,26260985515542599,26260852640974917,26257695587371079,26208282241271877,25136193727039559,8264252475967557,26260980986677317,26260844084594757,26257687030990919,26208273684891717,25136185170659399,8264243919587397,26257695336695877,26257558434613317,26204988034910277,25413274985760839,8260958269605957,25136193476364357,25136056574281797,25083486174578757,7139456409274437] = true := by decide +kernel
private theorem s_11_34_3_4 : cs 11 24019220919834285 3 2 1 (A 12) [26260989826111559,26260989557680197,26260985547921479,26260852655597637,26257695603038279,26190690070898757,25136193742706759,3760652864268357,26260989291337799,26260783938213959,26190690071943239,3760652865312839,26260985013147719,26260851853436997,26257695068264519,26190689536124997,25417668184578119,3760652329494597,26260779660023879,26257489715140679,26190484183001157,25417462831454279,3760446976370757,26190685793753159,26187395848869959,25347368965183559,8176360551426117,3760648587122759,3757358642239559,2917331758553159] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_34_3_5 : cs 11 24019220919834285 3 0 3 (A 12) [26260989540968517,26260985514498119,26260852638885957,26257695586326599,26190690054187077,25136193725995079,3760652847556677,26260984979724359,26260851836725317,26257695051552839,26190689519413317,25136193191221319,3760652312782917,26260779626600519,26257489698428999,26190484166289477,25135987838097479,3760446959659077,26190685760329799,26187395832158279,25065893971826759,8176360534714437,3760648553699399,3757358625527879,2635856765196359,26260980984588357,26260844082505797,26257687029946439,26190681497806917,25136185169614919,3760644291176517,26260843280345157,26257686495172679,26190680963033157,25136184634841159,3760643756402757,26257481142048839,26190475609909317,25135979281717319,3760438403278917,26187387275778119,25065885415446599,8176351978334277,3757350069147719,2635848208816199,26257695334606917,26257558432524357,26187395847825477,25413274984716359,3757358641195077,26257557630363717,26187395313051717,25413274449942599,3757358106421317,26187189959927877,25413069096818759,3757152753297477,25342975230548039,8173066328352837,2912938023917639,25136193474275397,25136056572192837,25065893987493957,2635856780863557,25136055770032197,25065893452720197,2635856246089797,25065688099596357,2635650892965957,7051564468021317] = true := by decide +kernel
private theorem s_11_34_4_6 : cs 11 24019220919834285 4 3 0 (A 12) [25978423928750273,26260989827156041,25978411094180033,26260921376114761,25695849473966273,26225874442979401,25415474008883393,3760652865312841,25978423661363393,25978286759280833,25925716359577793,7981686594273473,25978410826793153,26260920841341001,25695849206579393,26225873908205641,25415473741496513,8264252225292361,25978273924710593,25925703525007553,7981673759703233,25695712304496833,26208145088514121,25415336839413953,8264115323209801,25643141904793793,7699112139489473,25362766439710913,8211544923506761,7418736674406593] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_34_4_7 : cs 11 24019220919834285 4 1 2 (A 12) [26260989810444361,26259886003978433,26260921359403081,25977324400476353,26225874426267721,25415473958748353,3760652848601161,26260981254064201,26257695604082761,25136193743751241,26260912803022921,25977307287716033,26225865869887561,25415456845988033,3760644292221001,26257627153041481,26222580219906121,25413274985758913,12764557895927881,25136125292709961,25101078359574601,2635856781908041,26259885736591553,26260920824629321,25977324133089473,26225873891493961,25415473691361473,8264252208580681,26259748834508993,26207178434805953,8263148669501633,25977187231006913,26208145071802441,25415336789278913,8264115306498121,25924616831303873,7980587065999553,25362766389575873,8211544906795081,7418736624271553,26260912268249161,25977307020329153,26225865335113801,25415456578601153,8264243652200521,25977170118246593,26208136515422281,25415319676518593,8264106750117961,25924599718543553,7980569953239233,25362749276815553,8211536350414921,7418719511511233,26257626618267721,26222579685132361,25413274718372033,8260958002219081,26204850865440841,25413137816289473,8260821100136521,25360567416586433,8208250700433481,7416537651282113,25136124757936201,25101077824800841,7139456141887561,25083349005109321,7139319239805001,7086748840101961] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_34_4_8 : cs 11 24019220919834285 4 2 1 (A 12) [25978423658752193,25978286756669633,25925716356966593,7981686591662273,25978410824181953,26260920838207561,25695849203968193,26190689802467401,25415473738885313,3760652595837001,25978273922099393,25925703522396353,7981673757092033,25695712301885633,26190552900384841,25415336836802753,3760515693754441,25643141902182593,7699112136878273,25362766437099713,3690353109055561,7418736671795393,25978285820815553,25925715421112513,7981685655808193,25925407391426753,7981377626122433,7884998560000193,25978272986245313,25925702586542273,7981672821237953,25695711366031553,26190552098224201,25415335900948673,3760514891593801,25643140966328513,7699111201024193,25362765501245633,8176360015607881,7418735735941313,25925394556856513,7981364791552193,25642832936642753,7698803171338433,25362457471559873,8176154662484041,7418427706255553,7884985725429953,7602424105216193,7322048640133313] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_34_4_9 : cs 11 24019220919834285 4 4 3 (A 12) [26259885733980353,26260920821495881,25977324130478273,26190689785755721,25415473688750273,3760652579125321,26259748831897793,26207178432194753,8263148666890433,25977187228395713,26190552883673161,25415336786667713,3760515677042761,25924616828692673,7980587063388353,25362766386964673,3690353092343881,7418736621660353,26260912265115721,25977307017717953,26190681229375561,25415456575989953,3760644022745161,25977170115635393,26190544327293001,25415319673907393,3760507120662601,25924599715932353,7980569950628033,25362749274204353,3690344535963721,7418719508900033,26257626615134281,26187395579394121,25413274715760833,3757358372763721,26187258677311561,25413137813678273,3757221470681161,25360567413975233,12676665953630281,7416537648670913,25136124754802761,25065893719062601,2635856512432201,25065756816980041,2635719610349641,2565557025650761] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_11_34_4_10 : cs 11 24019220919834285 4 0 7 (A 12) [26259747896043713,26207177496340673,8263147731036353,25977186292541633,26190552081512521,25415335850813633,3760514874882121,25924615892838593,7980586127534273,25362765451110593,8176359998896201,7418735685806273,26206869466654913,8262839701350593,25924307863152833,7980278097848513,25362457421424833,8176154645772361,7418427656120513,8166460635228353,7883899031726273,7322048589998273,25977169179781313,26190543525132361,25415318738053313,3760506318501961,25924598780078273,7980569014773953,25362748338350273,8176351442516041,7418718573045953,25924290750392513,7980260985088193,25362440308664513,8176146089392201,7418410543360193,7883881918965953,7322031477237953,26187257875150921,25413136877824193,3757220668520521,25360566478121153,8173065792534601,7416536712816833,25360258448435393,8172860439410761,7416228683131073,7319849617008833,25065756014819401,2635718808189001,7051563932203081,7051358579079241] = true := by decide +kernel
private theorem s_11_34_5_11 : cs 11 24019220919834285 5 1 0 (A 12) [] = true := by decide +kernel
private theorem s_11_34_5_12 : cs 11 24019220919834285 5 2 1 (A 12) [26260989827156043] = true := by decide +kernel
private theorem s_11_34_5_13 : cs 11 24019220919834285 5 0 3 (A 12) [] = true := by decide +kernel
private theorem s_11_34_6_14 : cs 11 24019220919834285 6 1365 0 (A 12) [26260989827156045] = true := by decide +kernel
private theorem v_11_34 : validForS 8 36169948434793600 11 24019220919834285 (A 12) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_3_4
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_3_5
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_4_6
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_4_7
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_4_8
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_4_9
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_4_10
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_5_11
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_5_12
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_5_13
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1365 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_11_34_6_14
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_0 : ca 12 48589992002784122389 (A 13) [2572626976,6185715232,2427197764,2895141184,2895141184,4505360704,4505360704,5611475104,5611475104,2035159204,458606554054723585,454120546613397505,458604905189935105,454118897748609025,6684954784,6684954784,386830434993506305,382344427552180225,386828786128717825,382342778687391745] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_1 : ca 12 48589992002785136734 (A 13) [6726927392,1316573344,1316573344,3494385994,1284553024,1284553024,5611475104,783896640,6684954784,4505360704,817419328,458606554054723587,386830434993506307,5611475104,6684954784,4505360704,454120546613397507,382344427552180227] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_2 : ca 12 48589974475292037716 (A 13) [2432221700,6116241952,4537731616,458606554054721665,1316573344,2427921934,2035755020,1284553024,3468071430,458604905189933187,3505996810,206125667419488387,4505360704,4505360704,148836203746341505,6684954784,6684954784,401490703995419905,458606554054723589] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_0_0 : cs 12 48589991998221767253 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_1_1 : cs 12 48589991998221767253 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_2_2 : cs 12 48589991998221767253 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_3_3 : cs 12 48589991998221767253 3 0 0 (A 13) [4613294656,3598272544] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_4_4 : cs 12 48589991998221767253 4 0 0 (A 13) [5687020096,6760499776,6760499776,926502016,4505360704,458606554054723591,4613294656,377819516171403271,6760499776,458606554054723593,3468071430,6819203104,6819203104,5745723424,6819203104,3598272544,449545620341428231,1316573344,377769501280210951,2427921934,449595635232620553,3500685632,2420914496,458606554054723595,386830434993506315,6831746176,3494394176,5758266496,6831746176,449545620341428235,458606554054723597,377769501280210955,3393730880,3393730880,3393730880,2320251200,5611475104,6684954784,6684954784] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_5_5 : cs 12 48589991998221767253 5 3007 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_3_6_6 : cs 12 48589991998221767253 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_3 : validForS 8 36169948434793600 12 48589991998221767253 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3007 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991998221767253).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_3_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_0_0 : cs 12 48589992002515686933 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_1_1 : cs 12 48589992002515686933 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_2_2 : cs 12 48589992002515686933 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_3_3 : cs 12 48589992002515686933 3 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_4_4 : cs 12 48589992002515686933 4 0 0 (A 13) [777605280,6330444804,2895141184,4505360704,5611475104,1926278660,181372285136966785,181373384380159105,6684954784,289036463728792705,289037562971985025,5256931330,2895132992,386749621291519105,458525740352736385,1178161312,5611466912,5112235522,6684946592,4505352512,386751270156307585,458527389217524865,5609369760,6682849440,6682849440,5609369760,4182118562,6682849440,6546542752,3500677442,2890938688,2890938688,4501158208,4501158208,4501158208,6682849440] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_5_5 : cs 12 48589992002515686933 5 2815 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_4_6_6 : cs 12 48589992002515686933 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_4 : validForS 8 36169948434793600 12 48589992002515686933 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2815 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589992002515686933).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_4_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_0_0 : cs 12 48589991796626706526 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_1_1 : cs 12 48589991796626706526 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_2_2 : cs 12 48589991796626706526 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_3_3 : cs 12 48589991796626706526 3 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_4_4 : cs 12 48589991796626706526 4 0 0 (A 13) [1316573344,1316573344,4684293640,6831777798,1215894688,1215894688,3568773126,6684954784,6684954784,4437071008,6584030368,233705698971147275,6684954784,4437071008,238191706412473355,2922991680,4684530188,2922991680,5607305280,6680784960,5607305280,5758274562,2889160768,2889160768,4499748928,5573228608,4499748928,2555849730,449034059228457995,453520066669784075,5607305280,6680784960,6680784960,5607305280,3073396226,6680784960,206125657787539595,1884761602,201639650346213515,962014216,458606554054721675,454120546613395595,313789846011314315,309303838569988235,817311238] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_5_5 : cs 12 48589991796626706526 5 2815 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_5_6_6 : cs 12 48589991796626706526 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_5 : validForS 8 36169948434793600 12 48589991796626706526 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2815 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796626706526).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_5_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_0_0 : cs 12 48589991796628804182 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_1_1 : cs 12 48589991796628804182 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_2_2 : cs 12 48589991796628804182 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_3_3 : cs 12 48589991796628804182 3 0 0 (A 13) [962014336,2555849760,5747788802,1821831682,5680679938,1821570562,5747788802,1821831682,5680679938,1821570562] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_4_4 : cs 12 48589991796628804182 4 1 0 (A 13) [962014336,778868512,1316573344,1316573344,3961919272,962014336,1284553024,1284553024,778868512,275253614755188877,6684954784,275252515511996557,2895141184,41172025154513665,4505360704,4505360704,41167628181744385,2895141184,54630047478491905,4505360704,54625650505722625] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_4_5 : cs 12 48589991796628804182 4 0 1 (A 13) [2889160768,2555849760,2889160768,4499748928,2555849760,4499748928,5573228608,5573228608,5573228608,6313643040,5240163360,6313643040,6313643040,5240163360,6313643040,5240163360,5573228608,6313643040,5240163360,6313643040,206076176777956225,190375150733314945,6330395776,5256916096,6330395776,41910645833188225,2389456672,64340683039818625,206357445649636225,458606554054723599,190656419604994945,228071414775189519,206081672993917825,190380646949276545,5256916096,6330395776,41906798482015105,2389456672,64336835688645505,206362941865597825,458604905189935119,190661915820956545,454118897748609039,232530516789199117,223558501906546957,3462936352,5611475104,5611475104,1821251362] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_5_6 : cs 12 48589991796628804182 5 2671 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_6_6_7 : cs 12 48589991796628804182 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_6 : validForS 8 36169948434793600 12 48589991796628804182 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_4_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2671 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_5_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48589991796628804182).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_6_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_0_0 : cs 12 48590027187424646676 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_1_1 : cs 12 48590027187424646676 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_2_2 : cs 12 48590027187424646676 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_3_3 : cs 12 48590027187424646676 3 0 0 (A 13) [779702432,779702432,821643840,1350126112,4166019586,4165627906,4098910722,4098519042,4166019586,4165627906,4098910722,4098519042] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_4_4 : cs 12 48590027187424646676 4 1 0 (A 13) [458606554054721673,454120546613395593,458604905189933193,313789846011314313,206125667419488393,454118897748607113,309303838569988233,201639659978162313,821643840,821643840,2318145860,747657536,747657536,747264320,747264320,779636896,779636896,1949175972,779374752,779374752,458606554054721669,458604905189933189,386830434993504389,386828786128715909,454120546613395589,454118897748607109,382344427552178309,382342778687389829] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_4_5 : cs 12 48590027187424646676 4 0 1 (A 13) [1350126112,1350126112,1316499616,1316499616,4098232482,1316237472,1316237472,5645027872,6718507552,6718507552,5645027872,5610156192,6718507552,6718507552,3393722690,1284520256,1284520256,1284127040,1284127040,2894346560,3096466464,3096466464,4706685984,4706685984,4706685984,386758417384539269,458534536445756549,386760066249327749,458536185310545029,6726888000,206055298675311753,458534536445756553,458536185310545033,313719477267137673,364328380177908869,436104499239126149,364330029042697349,436106148103914629,183625261468681353,436104499239126153,436106148103914633,291289440060507273] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_5_6 : cs 12 48590027187424646676 5 2815 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_7_6_7 : cs 12 48590027187424646676 6 2815 0 (A 13) [] = true := by decide +kernel
private theorem v_12_7 : validForS 8 36169948434793600 12 48590027187424646676 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_4_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 2815 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_5_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 48590027187424646676).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2815 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_7_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_0_0 : cs 12 49022830976573811373 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_1_1 : cs 12 49022830976573811373 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_2_2 : cs 12 49022830976573811373 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_3_3 : cs 12 49022830976573811373 3 0 0 (A 13) [3109496352,6831785504,6330426912,3109496352] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_4_4 : cs 12 49022830976573811373 4 1 0 (A 13) [156237053545021831,814512448,228013172606239111,149508042383032711,780826400,221284161444249991,6259140672,5252769856,6326249536,5185660992,6259140672,156237053561733511,2356173120,228013172622950791,149508042399744391,2322487072,221284161460961671] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_4_5 : cs 12 49022830976573811373 4 0 1 (A 13) [189489679528120711,1888237888,81825500936294791,193975686969446791,1854551840,86311508377620871,6254929440,5248558624,6322038304,5181449760,6254929440,156237053557033351,1884043584,228013172618250631,149508042395044231,1850357536,221284161456261511,3109496352,3360045376,2823173920] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_5_6 : cs 12 49022830976573811373 5 3855 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_8_6_7 : cs 12 49022830976573811373 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_8 : validForS 8 36169948434793600 12 49022830976573811373 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_4_4
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_4_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3855 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_5_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022830976573811373).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_8_6_7
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_9 : ca 12 49022813522361460325 (A 13) [6259140640,6325961760,189489679528199431,155588685295277191,54653517865440395] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_10 : ca 12 12165389356333408806 (A 13) [4650321952,4071118368,4507730976,4507730976] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_0_0 : cs 12 49022848706733580845 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_1_1 : cs 12 49022848706733580845 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_2_2 : cs 12 49022848706733580845 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_3_3 : cs 12 49022848706733580845 3 0 0 (A 13) [6756286982,3531150368,5544414240,2486196236] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_4_4 : cs 12 49022848706733580845 4 0 0 (A 13) [5252769796,676649216,3105285128,1745631568,458604759025730307,810842304,313784358417224065,440591185153624707,314725525950812545,2485393676,458606554054723601,458008428839307281,2356156738,1888237888,53235995428184081,296429266934686467,6756288032,6756288032,6756288032,6756288032,3531150368,4598584358,3531150368,4604875808,6751835168,3535357472,4097225222,4598584358,1416632514,1884567744,52655462113665041,62245659724735107,4470688800,5544414240,6617893920,4464397350,5544414240,5682808352,3963038214,4464397350,5641746624,97614767466766479,3360962816,1884567744,439869921808224399,5507922176,375488558356808065,374564982724116865] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_5_5 : cs 12 49022848706733580845 5 3007 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_11_6_6 : cs 12 49022848706733580845 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_11 : validForS 8 36169948434793600 12 49022848706733580845 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3007 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49022848706733580845).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_11_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_0_0 : cs 12 12165389356333408813 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_1_1 : cs 12 12165389356333408813 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_2_2 : cs 12 12165389356333408813 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_3_3 : cs 12 12165389356333408813 3 0 0 (A 13) [458606554054723603,382343263876583443,167628474491480083,255110445403398163] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_4_4 : cs 12 12165389356333408813 4 0 0 (A 13) [54653517865438475,369577589769813507,166656867641900547,155591594394027275,5252769796,5754128388,5252769796,3105285128,156242495395693835,370448389716524547,167131849442409987,55655264552308235,86311988610768387,443771943743741195,5747300356,207600459909782795,374583665789812235,240007549612506635,86655030928940547,221288559485689347,5243844100,222291298714197507,156237053544728075,296429438030820867,126751792972936707,412292856137704715,6254929410,6756288002,6254929410,4107444742,44520635535561995,111152600459875595,238172464571860235,338580911305377035,189489680525397507,6751835138,277308533224625667,156242512499019267,6248378882,412943774244263427,156984709984617995,61956522526846467,399063691199983107,412689666875610635,190360480472108547,42849403421201675,6617893890,111328519694456075,200933573293837835,337092962055949835,278179333171336707,156717494299528707,6114437634,413418756044772867,309236768553076227,5613604868,133987804588414475,309579810871248387,404386427753240075,403146197536740875,133644762220107275,2486718476,342883894000387587,5110148612,343886633228895747,2453032458] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_5_5 : cs 12 12165389356333408813 5 4095 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_12_6_6 : cs 12 12165389356333408813 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_12 : validForS 8 36169948434793600 12 12165389356333408813 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 12165389356333408813).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_12_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_0_0 : cs 12 49004887051061175909 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_1_1 : cs 12 49004887051061175909 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_2_2 : cs 12 49004887051061175909 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_3_3 : cs 12 49004887051061175909 3 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_4_4 : cs 12 49004887051061175909 4 0 0 (A 13) [4541991942,415644065842347267,82784810836395267,458606554054723605,5582131204,159955074890406147,6760219658,6187837956,2031004676,1930349060,1930349060,5582131204,3109479938,3027432962,4684597250,5256962566,3600315394,3606660610,351469498310709507,2995680770,4684597250,4032180744,5680713732,314039360777243907,148633913423357187,366560313488031765,454118345193556227,1884567560,6183367172,3056620040,2995680770,261689146146849027,5045104134,1498328070] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_5_5 : cs 12 49004887051061175909 5 4095 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_13_6_6 : cs 12 49004887051061175909 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_13 : validForS 8 36169948434793600 12 49004887051061175909 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49004887051061175909).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_13_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_14 : ca 12 49058858778365274787 (A 13) [6254946848,5216699424,2215261998,6827591178,746008224,4541991942,254933740264890635,5758322692,4179043336,93322287879888385,280579483319410955,1378227946,642954976,82291618628181505] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_15 : ca 12 49023094930493739301 (A 13) [6684446752,6684446752,6822855712,4468591744,6615796864,3969329668,6615796864,1175230800,2423019840,2423019840,271866056,370448389743752067,3496499520,5639510216,878251136,3496499520,271865996,370448411134702467] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_16 : ca 12 49023112453693739308 (A 13) [6831784992,6254928928,6254928928,1817188680,806639816,806639816,806900936,806900936] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_17 : ca 12 49023112453660447076 (A 13) [5757502496,5757502496,70849736,70849736,1680873800,5637421256,817450112,6711162056,1680873800,5637421256,6711162056] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_18 : ca 12 49023112445500134833 (A 13) [6827607584,6819218464,6819218464,2423003460,2490112260,1821922560,2557220100,2423003460,2490112260,2557220100] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_19 : ca 12 49023094928345993528 (A 13) [2926989856,3931533856,5003177536,6151361056,206049785356602633,415644328667088399] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_20 : ca 12 49023112411012470064 (A 13) [6827558432,6823371808,6823371808,458585736047796873] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_21 : ca 12 49023182822970790181 (A 13) [6653505568,1245269120,5580025888,6653505568,5580025888,6653505568,3645539360,2571936800,3645539360,2571936800,3645539360,5582161984,6655641664,6655641664,5582161984,6611602564,6655641664,1821906180,2557236480,2557236480,806656196,806656196,806917316,806917316,3630716160,811158656,3630716160,806672516,806933636,806672516,806933636] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_22 : ca 12 49095170185166623013 (A 13) [4466494592,5580025888,6653505568,5580025888,6653505568,3609887776,3073147936,3073147936,5043055168,6615796864,5043055168,6116534848,6116534848,6116534848,638359888,1747982668,1747982668,52655462170510481,41440443567195281,232095759823553681,220880741220238481,1815091528,605637776,811158656,605637776,1815091528,605637776,605637776,52655466448700561,232095764101743761,41440447845385361,220880745498428561] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_0_0 : cs 12 49095170185302906221 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_1_1 : cs 12 49095170185302906221 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_2_2 : cs 12 49095170185302906221 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_3_3 : cs 12 49095170185302906221 3 0 0 (A 13) [6259139078,6259139078,6330442246,6326247942,6259139078,6259139078,6831800838,6827606534,6760497670,6259139078,6116534788,6116534788,6116534788,6831800838,6827606534,6760497670,6259140098,6259140098,6330443266,6326248962,6259140098,4183238176,5758322208,6831801888,5256963616,5252769312,5185660448,6330443296,6326248992,6259140128,6259140098,6831801858,6827607554,6760498690,4183238176,5256963616,6330443296,5758322208,5252769312,6326248992,6831801888,5185660448,6259140128,6259140098,6330443266,6326248962,6259140098,4183238176,5256963616,6330443296,5758322208,5252769312,6326248992,6831801888,5185660448,6259140128,6831801858,6827607554,6760498690,4183238176,5256963616,6330443296,5758322208,5252769312,6326248992,6831801888,5185660448,6259140128] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_4 : cs 12 49095170185302906221 4 1 0 (A 13) [103586128,103586068,103585048,103586128,103586128,103586068,103586068,103585048,103585048,3969329728,3969329728,3969329728,5043055168,6116534848,5043055168,6116534848,5043055168,6116534848,103438126,103438126,103438126,103438066,103437046,103438066,103438066,103437046,103437046,103586128,103586068,103585048,103586128,103586128,103586068,103586068,103585048,103585048,103438126,103438126,103438126,103438066,103437046,103438066,103438066,103437046,103437046] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_5 : cs 12 49095170185302906221 4 2 1 (A 13) [103586128,103586068,103585048,103586128,103586128,103586068,103586068,103585048,103585048,6259140128,6831801888,5185660448,6259140128,6330443296,4183238176,5256963616,6330443296,6326248992,5758322208,5252769312,6326248992,6259140128,6831801888,5185660448,6259140128,6831801888,4183238176,6831801902,5758322222,5758322208,425141806,6831801888,5185660448,5256963616,353822258,420931122,5252769312,5041961296,5185660448,6259140128,6330443296,353560118,6115703060,6326248992,6115703120,6259140128] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_4_6 : cs 12 49095170185302906221 4 0 3 (A 13) [103438126,103438126,103438126,103438066,103437046,103438066,103438066,103437046,103437046,6330443296,4183238176,6330443312,5256963632,5256963616,4467341102,6330443296,6326248992,5758322208,6326249012,5541082866,5252769312,5541082926,6326248992,6259140128,6831801888,6614823670,6614824690,5185660448,6614824750,6259140128,103586128,103586068,103585048,103586128,103586128,103586068,103586068,103585048,103585048,4183238176,6831801902,5758322222,5256963616,353822258,420931122,6330443296,353560118,6115703060,5758322208,425141806,5252769312,5041961296,6326248992,6115703120,6831801888,5185660448,6259140128,103438126,103438126,103438126,103438066,103437046,103438066,103438066,103437046,103437046,6330443312,5256963632,4467341102,6326249012,5541082866,5541082926,6614823670,6614824690,6614824750] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_5_7 : cs 12 49095170185302906221 5 5 0 (A 13) [6615796864,6116534848] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_23_6_8 : cs 12 49095170185302906221 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_23 : validForS 8 36169948434793600 12 49095170185302906221 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_23_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_0_0 : cs 12 49095170185302675821 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_1_1 : cs 12 49095170185302675821 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_2_2 : cs 12 49095170185302675821 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_3_3 : cs 12 49095170185302675821 3 0 0 (A 13) [6831800838,6831800838,6615796744,6615796744,4505090368,5578832128,6652572928,4505090368,5578832128,6652572928,6831801858,4684596768,5758322208,6831801888,4505090368,4505090368,5578832128,5578832128,6652572928,6652572928,3969329728,3969329728,3969329728] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_4 : cs 12 49095170185302675821 4 1 0 (A 13) [458606554054723607,458606554054723609,458326178589640727,454120546613397529,314773940467206167,1745893708,1746155788,748188928,1746416908,1745893708,1746155788,1746416908,5043055168,6116534848,5043055168,6615796864,5043055168,6116534848,6116534848,458606553652168727,458606553652168729,458326178187085847,454120546210842649,314773940064651287,1745893708,1746155788,748188928,1746416908,1745893708,1746155788,1746416908,445034172581720087,438305161419730967,444753797116637207,301201558994202647,438024785954648087,294472547832213527] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_5 : cs 12 49095170185302675821 4 2 1 (A 13) [6831801888,6831801888,4684596768,4684596768,5758322208,5758322208,6831801888,6831801888,3325596928,2249251138,2457392386,2457131266,2249513218,2456869186,2249774338,3325596928,2249251138,2524501250,2524240130,2249513218,2523978050,2249774338] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_4_6 : cs 12 49095170185302675821 4 0 3 (A 13) [2349889858,2350151938,2350413058,4684596768,4684596768,3861534496,3861534496,5758322208,5758322208,3861534496,6831801888,6831801888,2249251138,2457392386,2457131266,2249251138,2524501250,2524240130,2249513218,2456869186,2249513218,2523978050,2249774338,2249774338,4468591744,3969329728,4468591744,3969329728,5542317184,6615796864,6615796864,5542317184,3969329728,6615796864] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_5_7 : cs 12 49095170185302675821 5 45 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_24_6_8 : cs 12 49095170185302675821 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_24 : validForS 8 36169948434793600 12 49095170185302675821 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 45 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302675821).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_24_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_25 : ca 12 49167227916783997470 (A 13) [5113816096] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_26 : ca 12 49167227916783982165 (A 13) [605450986,1311381286,1378490086,1445597926,1311381286,1378490086,1445597926,1311381286,1378490086,1445597926,1108783846,1108260646,1108522726,1108783846,1108260646,1108522726,1108783846,1108260646,1108522726,1108783846,6259139616,6259139616,6259139616,6259139616] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_27 : ca 12 49167227916782982293 (A 13) [6329885192,5256143368,6325690888,5251949064,6258582024,5184840200,6617892896,4470687776,5544413216,6617892896,4470687776,5544413216,6617892896,6831801376,6831801376,6831801376,6831801376,6831801376,605590796,1177425706,1177425706,1177425706,1345067336,1412176136,1479283976,1345067336,1412176136,1479283976,1244534566,1345067336,271778052421261847,1345067336,415330290543696407,1345067336,256077026376620567,399629264499055127,1244534566,1412176136,1412176136,415610666008779287,1412176136,399909639964138007,1244534566,1479283976,1479283976,1479283976] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_28 : ca 12 49167227916783997150 (A 13) [6259139076,6760481284,6760219140,5686477316,6259139076,6760481284,6760219140,5686477316,6259139586,6760481794,6760219650,5686477826,5686477856,6259139616,4612998176,5686477856,5686477856,3610575904,4684301344,5757781024,5757781024,5185659936,4680107040,5753586720,5753586720,6259139616,4612998176,5686477856,5686477856,6259139616,4612998176,5686477856,5686477856,6259139586,6760481794,6760219650,5686477826,3610575904,5185659936,6259139616,4684301344,4680107040,4612998176,5757781024,5753586720,5686477856,5757781024,5753586720,5686477856,70817036,70817036,70817036,4429461836,5503203596,6576944396,4429461836,5503203596,6576944396,4429461836,5503203596,6576944396] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_29 : ca 12 49167227916783994014 (A 13) [6259139076,6330442244,6326247940,6259139076,6259139586,6259139616,6259139616,6831801376,5185659936,6259139616,6330442784,6326248480,6259139616,6831801346,6827607042,6760498178,1175336746,1175336746,1175336746,1175598826,1175859946,1175598826,1175859946,1175598826,1175859946] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_30 : ca 12 49167227916782978198 (A 13) [6831800836,6831801376,6831801376,6831801376,4707339296,5780818976,6787451936,4707339296,5780818976,6787451936,6831801346,4684596256,5758321696,6831801376,1276131656,1276131656,1276393736,1276654856,1276654856,1276393736,1276654856] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_0_0 : cs 12 49167227916650861717 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_1_1 : cs 12 49167227916650861717 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_2_2 : cs 12 49167227916650861717 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_3_3 : cs 12 49167227916650861717 3 0 0 (A 13) [5609394368,5609394368,6682874048,6682874048,4969654880,4969654880,6043134560,6043134560,1850357536,3358611776,2923837216,3358611776,4432091456,4432091456,1850357536,2923837216] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_4_4 : cs 12 49167227916650861717 4 1 0 (A 13) [270978544259113367,458606554054723611,199202425197896087,266492536817787287,424695857094365211,194716417756570007,2388218048,2966892036,2966892036,5609394368,6682874048,5609394368,6682874048,1893150212,776632096,5609394368,5609394368,2384023748,5609394368,2384023748,1893150212,6682874048,6682874048,6682874048] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_4_5 : cs 12 49167227916650861717 4 2 1 (A 13) [3895929440,4470687746,4470687746,4969654880,6043134560,4969654880,6043134560,3396945922,1211160896,4969654880,3893832290,4969654880,4969654880,3893832290,3396945922,6043134560,6043134560,6043134560] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_4_6 : cs 12 49167227916650861717 4 0 3 (A 13) [604665646,458606382525481367,1850357536,1850357536,1850357536,3358611776,1108400456,3358611776,3358611776,53237349496408721,376229885271886481,46508338334419601,369500874109897361,458606382258094487,2923837216,2923837216,2923837216,198638414396104731,1108400456,3358611776,3358611776,53237348025780881,376229883801258641,46508336863791761,369500872639269521,300366842831714331,4432091456,458605287308820887,4432091456,4432091456,458605287041434007,4432091456,4432091456,604665646,1850357536,1850357536,53240635146390161,376233170921867921,46511623984401041,369504159759878801,2923837216,2923837216,53240633675762321,376233169451240081,46511622513773201,369504158289250961] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_5_7 : cs 12 49167227916650861717 5 75 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_31_6_8 : cs 12 49167227916650861717 6 4095 0 (A 13) [] = true := by decide +kernel
private theorem v_12_31 : validForS 8 36169948434793600 12 49167227916650861717 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_4_5
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_4_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 75 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_5_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167227916650861717).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_31_6_8
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_0_0 : cs 12 49167263101424554133 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_1_1 : cs 12 49167263101424554133 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_2_2 : cs 12 49167263101424554133 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_3_3 : cs 12 49167263101424554133 3 0 0 (A 13) [6617891336,6617891336,6617891336,6617874952,6617874952,6617874952,6617612808,6617612808,6617612808,5543870984,5543870984,5543870984,3396667424,3396667424,3396667424,4470392864,5543872544,5543872544,4470392864,5543872544,5543872544,4470392864,5543872544,5543872544,3628610816,4702352576,5776093376,6782726336,6617892866,6617876482,6617614338,5543872514,3628610816,4702352576,5776093376,6782726336,3628610816,4702352576,5776093376,6782726336,6617892866,6617876482,6617614338,5543872514,3628610816,4702352576,5776093376,6782726336,3628610816,4702352576,5776093376,6782726336,6617892866,6617876482,6617614338,5543872514,3628610816,4702352576,5776093376,6782726336] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_4_4 : cs 12 49167263101424554133 4 1 0 (A 13) [6579033356,137909516,4362615116,5436356876,6510097676,945066176,1278743816,1345852616,1412960456,1479807176,945066176,1278743816,1345852616,1412960456,1479807176,945066176,1278743816,1345852616,1412960456,1479807176,137909516,1278743816,458606554054721691,458326178589638811,314773940467204251,1278743816,454085499680260251,453805124215177371,310252886092742811,1278743816,449599492238934171,449319116773851291,305766878651416731,4362615116,1345852616,458323988156317851,314771750033883291,1345852616,453802933781856411,310250695659421851,1345852616,449316926340530331,305764688218095771,5436356876,1412960456,313930623638634651,1412960456,309409569264173211,1412960456,304923561822847131,6510097676,1479807176,1479807176,1479807176] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_4_5 : cs 12 49167263101424554133 4 2 1 (A 13) [3396945952,3396667424,3396929568,3396667424,3396667424,3396945952,3396945952,3396929568,3396667424,3396667424,3396929568,3396667424,4470392864,4470655008,4470392864,4470392864,5543872544,5543872544,5543872544,5543872544,5543872544,5543872544,4470655008,4470392864,4470392864,5543872544,5543872544,5543872544,4470655008,4470392864,5543872544] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_4_6 : cs 12 49167263101424554133 4 4 3 (A 13) [2555654336,1285035266,1215910082,1215894722,1215633602,1352144066,1209342146,1209603266,1419251906,1209618626,1486098626,2555654336,1285035266,1215910082,1215894722,1215633602,1352144066,1209342146,1209603266,1419251906,1209618626,1486098626,2555654336,1285035266,1215910082,1215894722,1215633602,1352144066,1209342146,1209603266,1419251906,1209618626,1486098626] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_4_7 : cs 12 49167263101424554133 4 0 7 (A 13) [1285035266,313930417480205211,314771543875453851,458323781997888411,1352144066,314773734308774811,458325972431209371,1419251906,458606347896292251,1486098626,1251561666,1251546306,1251285186,1209342146,1209603266,1209618626,1285035266,309356792706040731,310197919101289371,453750157223723931,1352144066,310200109534610331,453752347657044891,1419251906,454032723122127771,1486098626,1251561666,1251546306,1251285186,1209342146,1209603266,1209618626,1285035266,291412762940736411,292253889335985051,435806127458419611,1352144066,292256079769306011,435808317891740571,1419251906,436088693356823451,1486098626,1251561666,1251546306,1251285186,1209342146,1209603266,1209618626] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_5_8 : cs 12 49167263101424554133 5 11 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_32_6_9 : cs 12 49167263101424554133 6 2751 0 (A 13) [] = true := by decide +kernel
private theorem v_12_32 : validForS 8 36169948434793600 12 49167263101424554133 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_4_5
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 11 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_5_8
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167263101424554133).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2751 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_32_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_12_33 : ca 12 49167298286065111715 (A 13) [1479871616,940871876,940871876,940871876,940871876,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_0_0 : cs 12 49167298286065111691 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_1_1 : cs 12 49167298286065111691 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_2_2 : cs 12 49167298286065111691 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_3_3 : cs 12 49167298286065111691 3 0 0 (A 13) [672716036,672732356,672747716,672747716,672716036,672716036,672716036,672732356,672732356,672732356,672747716,672747716,672747716,672747716,672747716,672747716,6580999436,1479839936,1479839936,1479839936,1479839936,743970056,743970056,743970056,743970056,811078856,811078856,811078856,811078856,878186696,878186696,878186696,878186696,945033416,945033416,945033416,945033416,2553565376,2553565376,2553565376,2553565376,748164356,815273156,882380996,949227716,748164356,815273156,882380996,949227716,748164356,815273156,882380996,949227716,748164356,815273156,882380996,949227716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_4_4 : cs 12 49167298286065111691 4 1 0 (A 13) [672716036,672192836,672716036,672454916,672716036,672716036,672732356,672747716,672747716,672732356,672471236,672732356,672732356,672747716,672747716,672747716,672747716,672747716,672192836,672716036,672454916,672716036,672716036,672192836,672192836,672454916,672716036,672716036,672454916,672716036,672732356,672471236,672732356,672732356,672471236,672732356,672732356,672471236,672732356,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716,672747716] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_5_5 : cs 12 49167298286065111691 5 1 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_34_6_6 : cs 12 49167298286065111691 6 2735 0 (A 13) [] = true := by decide +kernel
private theorem v_12_34 : validForS 8 36169948434793600 12 49167298286065111691 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111691).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2735 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_34_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_0_0 : cs 12 49167298286065111651 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_1_1 : cs 12 49167298286065111651 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_2_2 : cs 12 49167298286065111651 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_3_3 : cs 12 49167298286065111651 3 0 0 (A 13) [940871876,940871876,940871876,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,940888196,940903556,940903556,874056836,1477742786,1479871616,1477759106,1477774466,1477774466,1410927746,1477742786,1477759106,1477774466,1477774466,1410927746,2572207136,3645932576,4719412256,5788959776,6795592736,2572207136,3645932576,4719412256,5788959776,6795592736,2572207136,3645932576,4719412256,5788959776,6795592736,2572207136,3645932576,4719412256,5788959776,6795592736,2572207136,3645932576,4719412256,5788959776,6795592736,2572207136,3645932576,4719412256,5788959776,6795592736] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_4_4 : cs 12 49167298286065111651 4 1 0 (A 13) [940348676,940348676,940348676,940610756,940871876,940871876,940871876,874025156,940610756,940871876,940871876,874025156,940610756,940871876,874025156,940627076,940888196,940888196,940888196,874041476,940903556,940903556,940903556,874056836,940903556,945097856,874056836,940903556,806964356,874056836,940627076,940888196,940888196,874041476,940903556,940903556,874056836,940903556,806964356,874056836,940627076,940888196,874041476,940903556,874056836,806964356] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_5_5 : cs 12 49167298286065111651 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_35_6_6 : cs 12 49167298286065111651 6 2731 0 (A 13) [] = true := by decide +kernel
private theorem v_12_35 : validForS 8 36169948434793600 12 49167298286065111651 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 1 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 3 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065111651).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2731 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_35_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_0_0 : cs 12 49167298286065108619 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_1_1 : cs 12 49167298286065108619 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_2_2 : cs 12 49167298286065108619 2 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_3_3 : cs 12 49167298286065108619 3 0 0 (A 13) [4504242240,5577967680,6651447360,4504242240,4504242240,4504242240,5577967680,5577967680,5577967680,6651447360,6651447360,6651447360,1479316736,1479316736,1479316736,1479316736,458606554054723613,241585992959268893,241550946026133533,228092923702155293,458326178589640733,458326110138599453,458291063205464093,444833040881485853,314773940467206173,314773872016164893,314738825083029533,301280802759051293,2553042176,3626521856,2553042176,3626521856,2553042176,3626521856,2553042176,3626521856,241586061393598493,241305685928515613,97753447806081053,241585992942557213,241305617477474333,314773871999453213,241550946009421853,241270570544338973,314738825066317853,228092923685443613,227812548220360733,301280802742339613,241586052837218333,241305677372135453,97753439249700893,241585984386177053,241305608921094173,97753370798659613,241550937453041693,241270561987958813,97718323865524253,228092915129063453,227812539663980573,84260301541546013] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_4_4 : cs 12 49167298286065108619 4 1 0 (A 13) [4504242240,5577967680,6651447360,4504242240,6544493700,4504242240,6544493700,5577967680,5577967680,6544493700,6651447360,6651447360,4504242240,6544493700,4504242240,6544493700,6544493700,4504242240,6544493700,6544493700,6544493700,6544493700,5577967680,5577967680,6544493700,5577967680,6544493700,6544493700,6651447360,6651447360,6651447360] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_4_5 : cs 12 49167298286065108619 4 2 1 (A 13) [676861196,3255327056,676861196,676861196,676861196,743970056,1479316736,1479316736,1479316736,743970056,1479316736,1479316736,743970056,1479316736,743970056,458606554054723615,458606485603682335,458571438670546975,445113416346568735,458606549776533535,454118282916006171,454065712516303131,241586061410310175,445093697633650971,169809942349092895,458606481325492255,454065438712138011,241585992959268895,445111015747094811,169809873898051615,458571434392356895,241550946026133535,445040921880824091,169774826964916255,445113412068378655,228092923702155295,156316804640938015,458326178589640735,458326110138599455,458291063205464095,444833040881485855,458326174311450655,453277156520757531,453224586121054491,444252571238402331,169249191418927135,458326105860409375,453224312316889371,444269889351846171,169249122967885855,458291058927274015,444199795485575451,169214076034750495,444833036603295775,155756053710772255,314773940467206175,314773872016164895,314738825083029535,301280802759051295,314773936189016095,166172680275888411,166120109876185371,157148094993533211,314773867737974815,166119836072020251,157165413106977051,314738820804839455,157095319240706331,301280798480861215] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_4_6 : cs 12 49167298286065108619 4 4 3 (A 13) [748164356,2553042176,2553042176,2553042176,3626521856,3626521856,3626521856,748164356,2553042176,2553042176,3626521856,3626521856,748164356,2553042176,3626521856,748164356] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_4_7 : cs 12 49167298286065108619 4 0 7 (A 13) [458606549743110175,454118282865871131,454065712466168091,241586061393598495,445093697583515931,169809942332381215,458326174278027295,453277156470622491,453224586070919451,444252571188267291,169249191402215455,314773936155592735,166172680225753371,166120109826050331,157148094943398171,458606481292068895,454065438662002971,241585992942557215,445111015696959771,169809873881339935,458326105826986015,453224312266754331,444269889301711131,169249122951174175,314773867704551455,166119836021885211,157165413056842011,458571434358933535,241550946009421855,445040921830689051,169774826948204575,458291058893850655,444199795435440411,169214076018038815,314738820771416095,157095319190571291,445113412034955295,228092923685443615,156316804624226335,444833036569872415,155756053694060575,301280798447437855,454118265753110811,454065695353407771,241586052837218335,445093680470755611,169809933776001055,453277139357862171,453224568958159131,444252554075506971,169249182845835295,166172663112993051,166120092713290011,157148077830637851,454065421549242651,241585984386177055,445110998584199451,169809865324959775,453224295153994011,444269872188950811,169249114394794015,166119818909124891,157165395944081691,241550937453041695,445040904717928731,169774818391824415,444199778322680091,169214067461658655,157095302077810971,228092915129063455,156316796067846175,155756045137680415] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_5_8 : cs 12 49167298286065108619 5 5 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_36_6_9 : cs 12 49167298286065108619 6 2735 0 (A 13) [] = true := by decide +kernel
private theorem v_12_36 : validForS 8 36169948434793600 12 49167298286065108619 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_4_4
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_4_5
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_4_6
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_5_8
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167298286065108619).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2735 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_36_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_0_0 : cs 12 49167333470705668838 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_1_1 : cs 12 49167333470705668838 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_2_2 : cs 12 49167333470705668838 2 0 0 (A 13) [961595456,961595456,961595456,961595456,961595456,1498466336,2572207136,3645932576,4719412256,5788959776,6795592736,1498466336,2572207136,3645932576,4719412256,5788959776,6795592736,1498466336,2572207136,3645932576,4719412256,5788959776,6795592736,1498466336,2572207136,3645932576,4719412256,5788959776,6795592736,1498466336,2572207136,3645932576,4719412256,5788959776,6795592736] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_3_3 : cs 12 49167333470705668838 3 1 0 (A 13) [408226946,408226946,408226946,408226946,408226946,412421186,961595456,416614466,961595456,420792386,961595456,424724546,961595456,424724546,412421186,416614466,961595456,420792386,961595456,424724546,961595456,424724546,412421186,416614466,420792386,961595456,424724546,961595456,424724546,412421186,416614466,420792386,424724546,961595456,424724546,412421186,416614466,420792386,424724546,424724546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_3_4 : cs 12 49167333470705668838 3 2 1 (A 13) [6582177986,1498466336,6649286786,1498466336,6716394626,1498466336,6783241346,1498466336,5776608386,6582177986,6649286786,1498466336,6716394626,1498466336,6783241346,1498466336,5776608386,6582177986,6649286786,6716394626,1498466336,6783241346,1498466336,5776608386,6582177986,6649286786,6716394626,6783241346,1498466336,5776608386,6582177986,6649286786,6716394626,6783241346,5776608386] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_3_5 : cs 12 49167333470705668838 3 4 3 (A 13) [2572207136,6653481026,2572207136,6720588866,2572207136,6787435586,2572207136,5780802626,3645932576,4719412256,5788959776,6795592736,3645932576,6724782146,3645932576,6791628866,3645932576,5784995906,4719412256,4719412256,6795561026,4719412256,5788928066,5788959776,5788959776,5788959776,4719380546,6795592736,6795592736,6795592736] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_3_6 : cs 12 49167333470705668838 3 0 7 (A 13) [6653481026,2572207136,6720588866,2572207136,6787435586,2572207136,5780802626,3645932576,6724782146,3645932576,6791628866,3645932576,5784995906,4719412256,4719412256,6795561026,4719412256,5788928066,5788959776,5788959776,5788959776,4719380546,6795592736,6795592736,6795592736,6653481026,6720588866,2572207136,6787435586,2572207136,5780802626,6724782146,3645932576,6791628866,3645932576,5784995906,4719412256,6795561026,4719412256,5788928066,5788959776,5788959776,4719380546,6795592736,6795592736,6653481026,6720588866,6787435586,2572207136,5780802626,6724782146,6791628866,3645932576,5784995906,6795561026,4719412256,5788928066,5788959776,4719380546,6795592736,6653481026,6720588866,6787435586,5780802626,6724782146,6791628866,5784995906,6795561026,5788928066,4719380546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_7 : cs 12 49167333470705668838 4 3 0 (A 13) [140071106,408226946,207179906,408226946,274287746,408226946,341380226,408226946,408226946,140071106,140071106,140071106,140071106,207179906,408226946,274287746,408226946,341380226,408226946,408226946,207179906,274287746,408226946,341380226,408226946,408226946,207179906,274287746,341380226,408226946,408226946,207179906,274287746,341380226,408226946] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_8 : cs 12 49167333470705668838 4 5 2 (A 13) [412421186,211374146,412421186,278481986,412421186,345574466,412421186,412421186,416614466,420792386,424724546,424724546,416614466,282675266,416614466,349767746,416614466,416614466,420792386,424724546,424724546,420792386,353945666,420792386,420792386,424724546,424724546,424724546,424724546,424724546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_9 : cs 12 49167333470705668838 4 1 6 (A 13) [211374146,412421186,278481986,412421186,345574466,412421186,412421186,416614466,282675266,416614466,349767746,416614466,416614466,420792386,424724546,424724546,420792386,353945666,420792386,420792386,424724546,424724546,424724546,424724546,424724546,211374146,278481986,412421186,345574466,412421186,412421186,282675266,416614466,349767746,416614466,416614466,420792386,353945666,420792386,420792386,424724546,424724546,424724546,424724546,424724546,211374146,278481986,345574466,412421186,412421186,282675266,349767746,416614466,416614466,353945666,420792386,420792386,424724546,424724546,424724546,211374146,278481986,345574466,412421186,282675266,349767746,416614466,353945666,420792386,424724546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_10 : cs 12 49167333470705668838 4 6 1 (A 13) [6582177986,3624424706,6582177986,4698166466,6582177986,5771907266,6582177986,6778540226,6649286786,6716394626,6783241346,5776608386,6649286786,4698428546,6649286786,5772169346,6649286786,6778802306,6716394626,6783241346,5776608386,6716394626,5772430466,6716394626,6779063426,6783241346,5776608386,6783241346,6712216706,5776608386] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_11 : cs 12 49167333470705668838 4 2 5 (A 13) [3624424706,6582177986,4698166466,6582177986,5771907266,6582177986,6778540226,6649286786,4698428546,6649286786,5772169346,6649286786,6778802306,6716394626,6783241346,5776608386,6716394626,5772430466,6716394626,6779063426,6783241346,5776608386,6783241346,6712216706,5776608386,3624424706,4698166466,6582177986,5771907266,6582177986,6778540226,4698428546,6649286786,5772169346,6649286786,6778802306,6716394626,5772430466,6716394626,6779063426,6783241346,5776608386,6783241346,6712216706,5776608386,3624424706,4698166466,5771907266,6582177986,6778540226,4698428546,5772169346,6649286786,6778802306,5772430466,6716394626,6779063426,6783241346,6712216706,5776608386,3624424706,4698166466,5771907266,6778540226,4698428546,5772169346,6778802306,5772430466,6779063426,6712216706] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_12 : cs 12 49167333470705668838 4 4 3 (A 13) [6653481026,6720588866,6787435586,5780802626,6653481026,4698444866,6653481026,5772185666,6653481026,6778818626,6720588866,6787435586,5780802626,6720588866,5772446786,6720588866,6779079746,6787435586,5780802626,6787435586,6712233026,5780802626,6724782146,6791628866,5784995906,6795561026,5788928066,4719380546,6724782146,6791628866,5784995906,6724782146,5772462146,6724782146,6779095106,6791628866,5784995906,6791628866,6712248386,5784995906,6795561026,5788928066,6795561026,5788928066,6795561026,6645155906,5788928066,4719380546,4719380546,4719380546] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_13 : cs 12 49167333470705668838 4 8 7 (A 13) [6653481026,4698444866,6653481026,5772185666,6653481026,6778818626,6720588866,6787435586,5780802626,6720588866,5772446786,6720588866,6779079746,6787435586,5780802626,6787435586,6712233026,5780802626,4698444866,6653481026,5772185666,6653481026,6778818626,6720588866,5772446786,6720588866,6779079746,6787435586,5780802626,6787435586,6712233026,5780802626,4698444866,5772185666,6653481026,6778818626,5772446786,6720588866,6779079746,6787435586,6712233026,5780802626,4698444866,5772185666,6778818626,5772446786,6779079746,6712233026] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_4_14 : cs 12 49167333470705668838 4 0 15 (A 13) [6724782146,6791628866,5784995906,6724782146,5772462146,6724782146,6779095106,6791628866,5784995906,6791628866,6712248386,5784995906,6795561026,5788928066,6795561026,5788928066,6795561026,6645155906,5788928066,4719380546,4719380546,4719380546,6724782146,5772462146,6724782146,6779095106,6791628866,5784995906,6791628866,6712248386,5784995906,6795561026,5788928066,6795561026,6645155906,5788928066,4719380546,4719380546,5772462146,6724782146,6779095106,6791628866,6712248386,5784995906,6795561026,6645155906,5788928066,4719380546,5772462146,6779095106,6712248386,6645155906] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_15 : cs 12 49167333470705668838 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_16 : cs 12 49167333470705668838 5 5 2 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_17 : cs 12 49167333470705668838 5 9 6 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_18 : cs 12 49167333470705668838 5 1 14 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_19 : cs 12 49167333470705668838 5 6 1 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_20 : cs 12 49167333470705668838 5 10 5 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_21 : cs 12 49167333470705668838 5 2 13 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_22 : cs 12 49167333470705668838 5 4 3 (A 13) [6795592736] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_23 : cs 12 49167333470705668838 5 8 7 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_5_24 : cs 12 49167333470705668838 5 0 15 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_37_6_25 : cs 12 49167333470705668838 6 2731 0 (A 13) [] = true := by decide +kernel
private theorem v_12_37 : validForS 8 36169948434793600 12 49167333470705668838 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_3_5
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_3_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_7
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_8
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_9
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_10
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_11
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_12
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_13
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_4_14
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_15
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_16
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_17
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_18
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_19
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_20
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_21
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_22
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_23
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_5_24
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49167333470705668838).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 2731 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_37_6_25
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_0_0 : cs 12 49203327151805650605 0 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_1_1 : cs 12 49203327151805650605 1 0 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_2_2 : cs 12 49203327151805650605 2 0 0 (A 13) [458606554054723617,458606554038011937,458606545481631777,424693803813802017,457481757971318817,98601162665232417,424697098035830817,424697097501057057,424696892147933217,458536254299510817,402196761075032097,458606554036967457,424697097484345377,424696892131221537,458536254282799137,436106217076168737,458606545480587297,458606544945813537,424696883574841377,458536245726418977,436106208519788577,424693803812757537,424693803277983777,424693597924859937,424623504058589217,402193466851958817,423572301952426017,423572301417652257,423572096064528417,457411458216106017,401071964991627297,98601162664187937,64691706111565857,64691500758442017,98530862910019617,76100825703389217] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_3_3 : cs 12 49203327151805650605 3 1 0 (A 13) [458606554054723619,424697098036875299,458606553787336739,424697093758685219,458606416885254179,424693803813802019,458553846485551139,423853776930115619,440609816720246819,136749300685246499,458606554038011939,458606545481631779,458603259831650339,457481757971318819,98601162665232419,458606553770625059,424697093725261859,458606416868542499,424693803797090339,458553846468839459,423572301936758819,440609816703535139,136749300651823139,458606545214244899,458606408312162339,424693795240710179,458553837912459299,423572293380378659,440609808147154979,64691698074292259,458603259564263459,458603122662180899,458550552262477859,423849383195480099,440606522497173539,136744906950610979,457481757703931939,457481620801849379,457429050402146339,439485020636842019,135343029625196579,98601162397845539,98601025495762979,98548455096059939,80604425330755619] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_3_4 : cs 12 49203327151805650605 3 2 1 (A 13) [424697098035830819,458606553785247779,424697093757640739,458606416883165219,424693803812757539,458536254298466339,423572301952426019,436106217091835939,136749300684202019,424697097501057059,424696892147933219,424626798281662499,402196761075032099,424697093222866979,458606416081004579,424693803277983779,458536253763692579,423853776394297379,436106216557062179,136749300149428259,424696887869743139,424693597924859939,458536048410568739,423853571041173539,436106011203938339,136749094796304419,424626794003472419,424623504058589219,423783477174902819,440521924778993699,136679000930033699,402196756796842019,402193466851958819,401353439968272419,114248963723403299] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_3_5 : cs 12 49203327151805650605 3 4 3 (A 13) [458606553768536099,424697093724217379,458606416866453539,424693803796045859,458536254281754659,423572301935714339,436106217075124259,136749300650778659,458606545212155939,458606408310073379,424693795239665699,458536245725374499,423572293379334179,436106208518744099,64691698073247779,458603259562174499,458603122660091939,458532960075393059,423849383194435619,436102922868762659,136744906949566499,457481757701842979,457481620799760419,457411458215061539,434981421008431139,135343029624152099,98601162395756579,98601025493674019,98530862908975139,76100825702344739] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_3_6 : cs 12 49203327151805650605 3 0 7 (A 13) [424697093189443619,458606416064292899,424693803261272099,458536253746980899,423572301400940579,436106216540350499,64691706094854179,424696887836319779,424693597908148259,458536048393857059,423572096047816739,436106011187226659,136749094762881059,424626793970049059,424623504041877539,423502002181546019,440521924762282019,136679000896610339,402196756763418659,402193466835247139,401071964974915619,114248963689979939,458606407507912739,424693794704891939,458536245190600739,423572292844560419,436106207983970339,64691697538474019,424693589351768099,458536039837476899,423572087491436579,436106002630846499,64691492185350179,424623495485497379,423501993625165859,440521916205901859,64621398319079459,402193458278866979,401071956418535459,42191361112449059,458603121857931299,458532959540619299,423849382659661859,436102922333988899,136744906414792739,458532754187495459,423849177306538019,436102716980865059,136744701061668899,423779083440267299,440518630555920419,136674607195398179,401349046233636899,114244569988767779,457481619997599779,457411457680287779,434981420473657379,135343029089378339,457411252327163939,434981215120533539,135342823736254499,439397128695588899,135272729869983779,112842692663353379,98601024691513379,98530862374201379,76100825167570979,98530657021077539,76100619814447139,80516533389502499] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_7 : cs 12 49203327151805650605 4 3 0 (A 13) [458606554054723621,458606554054723623,458606549776533541,458606485603682343,424693803813802021,458571438670546983,423572301953470501,436106217092880423,170658756703094821,458606553787336741,424697098036875303,458606416885254181,424693803813802023,458553846485551141,423853776930115623,440609816720246821,208806894706397223,458606549509146661,458606485068908583,424693803546415141,458571438135773223,457763232680577061,440609816452859943,170658756435707941,458606412607064101,424693799535611943,458553842207361061,423853772651925543,440609812442056741,136749296407056423,424693666644332581,458553709316081703,457763095778494501,440609679550777383,170658619533625381,424641096244629541,424130858172125223,406697066479325221,208802500988473383,457710525378791461,440557109151074343,170606049133922341,435262895986120741,207682098639704103,152662019368618021] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_8 : cs 12 49203327151805650605 4 5 2 (A 13) [458606554038011943,458606549743110181,458606485586970663,424693803797090341,458571438653835303,457481757954607141,436106217076168743,170658756669671461,458606545481631783,458603259831650343,457481757971318823,98601162665232423,458606477030590503,424693795240710181,458571430097455143,457481749398226981,436106208519788583,98601154092140581,458603191380609063,458568144447473703,423849383195480101,445110122123495463,136744906950610981,457481689520277543,457446642587142183,434981421009475623,169252485643044901,98601094214191143,98566047281055783,76100825703389223] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_9 : cs 12 49203327151805650605 4 1 6 (A 13) [458606549475723301,458606485052196903,424693803529703461,458571438119061543,457481757687220261,440609816436148263,98601162381133861,458606412573640741,424693799502188583,458553842173937701,423572297641857063,440609812408633381,136749296356921383,424693666627620901,458553709299370023,457481620785137701,440609679534065703,170658619500202021,424641096227917861,423849383178768423,406697066462613541,208802500955050023,457429050385434661,440557109134362663,170606049100498981,439485020620130341,207400623629635623,152662019335194661,458606476495816743,424693794973323301,458571429562681383,457481749130840101,440609807879768103,98601153824753701,424693658071240741,458553700742989863,457481612228757541,440609670977685543,98601016922671141,424641087671537701,423849374622388263,406697057906233381,136744898377519143,457429041829054501,440557100577982503,98548446522968101,439485012063750181,135343021052104743,80604416757663781,458603190845835303,458568143912699943,423849382928093221,440606522229786663,136744906683224101,458550415093008423,423849246026010661,440606385327704103,136744769781141541,423796675626307621,440553814928001063,136692199381438501,405852645861003301,207676605393506343,118748169616134181,457481688985503783,457446642052368423,439485020369455143,169252485375658021,457428913232676903,439484883467372583,169252348473575461,439432313067669543,169199778073872421,151255748308568101,98601093679417383,98566046746282023,80604425063368743,98548317926590503,80604288161286183,80551717761583143] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_10 : cs 12 49203327151805650605 4 6 1 (A 13) [424697097767399461,424697098035830823,424696960865316901,424693803812757543,458536254298466341,423572301952426023,436106217091835941,208806894705352743,424697093489209381,458606485065775143,424693803544326181,458536254030034983,423572301683994661,436106216823404583,136749300415770661,424696956587126821,424693799534567463,458536250020276261,423572297674235943,436106212813645861,136749296406011943,424693666642243621,458536117127952423,423572164781912101,436106079921322023,136749163513688101,424623504057544741,423849383194435623,402193466850914341,208802500987428903,423502002197213221,436035917336623143,170588456946837541,401071964990582821,207400623662014503,148158419740207141] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_11 : cs 12 49203327151805650605 4 2 5 (A 13) [424697097501057063,424696960063156261,424693803277983783,458536253763692581,423853776394297383,402196760539213861,136749300149428263,424696892147933223,424626798281662503,402196761075032103,424693597924859943,458536048410568741,423853571041173543,402196555186090021,208806688817455143,424623504058589223,423783477174902823,440521924778993701,208736594951184423,402193466851958823,401353439968272423,186306557744554023,424696955784966181,424693798999793703,458536249485502501,423853772116107303,402196756261023781,136749295871238183,424693665840082981,458536116325791783,423853638956396581,436106079119161383,136749162711527461,424623503522770981,424130857636306983,402193466316140581,208802500452655143,457692932656932901,440521924243175463,170588456412063781,435262895450302501,207682098103885863,114248963187585061,424693593646669863,458536044132378661,423853566762983463,402196550907899941,136749090518114343,424623298169647141,424130652283183143,402193260963016741,208802295099531303,457692727303809061,440521718890051623,170588251058939941,435262690097178661,207681892750762023,114248757834461221,424623499780399143,423783472896712743,440521920500803621,136678996651843623,424060558416912423,406609174538072101,208732201233260583,435192596230907941,207611798884491303,152574127427364901,402193462573768743,401353435690082343,114248959445213223,401630521210282023,186302164026630183,185181761677860903] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_12 : cs 12 49203327151805650605 4 4 3 (A 13) [458606549473634341,458606485049063463,424693803527614501,458536254013323303,423572301667282981,436106216806692903,64691706361196581,458606412571551781,424693799501144103,458536249986852901,423572297640812583,436106212780222501,136749296355876903,424693666625531941,458536117111240743,423572164765200421,436106079904610343,170658619498113061,424623504040833061,423849383177723943,402193466834202661,208802500954005543,457411458198349861,436035917319911463,170588456913414181,434981420991719461,207400623628591143,148158419706783781,458606476492683303,424693794971234341,458536245456943143,423572293110902821,436106208250312743,98601153822664741,424693658069151781,458536108554860583,423572156208820261,436106071348230183,98601016920582181,424623495484452901,423849374621343783,402193458277822501,136744898376474663,457411449641969701,436035908763531303,98530854335883301,434981412435339301,135343021051060263,76100817129252901,458603190842701863,458532959806961703,423849382926004261,436102922600331303,136744906681135141,458532822904879143,423849246023921701,436102785698248743,136744769779052581,423779083439222821,445022230181197863,136674607194353701,401349046232592421,207676605392461863,114244569987723301,457481688982370343,457411457946630183,434981420739999783,135343029355720741,457411321044547623,434981283837917223,135342892453638181,434911121253218343,169182185886787621,146752148680157221,98601093676283943,98530862640543783,76100825433913383,98530725738461223,76100688531830823,76030525947131943] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_13 : cs 12 49203327151805650605 4 8 7 (A 13) [424696955751542821,424693798966370343,458536249452079141,423572297106038823,436106212245448741,64691701799952423,424693665823371301,458536116309080103,423572163963039781,436106079102449703,64691568656953381,424623503506059301,423849382642950183,402193466299428901,136744906398081063,457411457663576101,440521924226463783,98530862357489701,401071964439097381,135343029072666663,42191369133010981,424693593613246503,458536044098955301,423572091752914983,436106006892324901,136749090467979303,424623298152935461,423849177289826343,402193260946305061,208802295066107943,457411252310452261,440521718873339943,170588251025516581,401071759085973541,207400417740693543,148158213818886181,424623499746975783,423501997886644263,440521920467380261,136678996601708583,423779083423555623,406609174521360421,208732201199837223,439397128678877221,207330323874422823,152574127393941541,402193462540345383,401071960680013863,114248959395078183,401349046216925223,186302163993206823,184900286667792423] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_4_14 : cs 12 49203327151805650605 4 0 15 (A 13) [424693657266991141,458536107752699943,423572155406659621,436106070546069543,64691560100573221,424623494949679141,423849374086570023,402193457743048741,136744897841700903,457411449107195941,440521915670083623,98530853801109541,401071955882717221,135343020516286503,76100816594479141,424623289596555301,423849168733446183,402193252389924901,136744692488577063,457411243754072101,440521710316959783,98530648447985701,401071750529593381,135342815163162663,76100611241355301,423779074867175463,406609165964980261,136674598622306343,439397120122497061,135272721296891943,80516524816410661,401349037660545063,114244561415675943,112842684090261543,458532822102718503,423849245221761061,436102784896088103,136744768976891941,423779082904449061,440518630020102183,136674606659579941,401349045697818661,207676604857688103,114244569452949541,423778877551325221,440518424666978343,136674401306456101,401348840344694821,207676399504564263,114244364099825701,405764753919750181,207606305638293543,118660277674881061,185176268431663143,457411320242386983,434981283035756583,135342891651477541,439397128159770663,169182185352013861,112842692127535141,439396922806646823,169181979998890021,112842486774411301,151167856367314981,98530724936300583,76100687729670183,80516532853684263,80516327500560423] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_15 : cs 12 49203327151805650605 5 3 0 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_16 : cs 12 49203327151805650605 5 5 2 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_17 : cs 12 49203327151805650605 5 9 6 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_18 : cs 12 49203327151805650605 5 1 14 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_19 : cs 12 49203327151805650605 5 6 1 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_20 : cs 12 49203327151805650605 5 10 5 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_21 : cs 12 49203327151805650605 5 2 13 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_22 : cs 12 49203327151805650605 5 12 3 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_23 : cs 12 49203327151805650605 5 4 11 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_24 : cs 12 49203327151805650605 5 8 7 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_25 : cs 12 49203327151805650605 5 16 15 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_5_26 : cs 12 49203327151805650605 5 0 31 (A 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_6_27 : cs 12 49203327151805650605 6 1 0 (A 13) [458606554054723625] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_6_28 : cs 12 49203327151805650605 6 2 1 (A 13) [424697098036875305] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_12_38_6_29 : cs 12 49203327151805650605 6 0 3 (A 13) [] = true := by decide +kernel
private theorem v_12_38 : validForS 8 36169948434793600 12 49203327151805650605 (A 13) := by
  apply validForS_of_by_r; intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_3_3
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_3_4
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_3_5
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_3_6
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_7
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_8
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_9
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_10
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_11
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_12
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_13
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_4_14
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine sb 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_15
      · refine sb 2 (by decide) (by decide : 1 ||| (1 <<< 2) = 5) (by decide : 2 ||| (1 <<< 2) = 6) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_16
        · refine sb 3 (by decide) (by decide : 1 ||| (1 <<< 3) = 9) (by decide : 6 ||| (1 <<< 3) = 14) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_17
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_18
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · refine sb 2 (by decide) (by decide : 2 ||| (1 <<< 2) = 6) (by decide : 1 ||| (1 <<< 2) = 5) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_19
        · refine sb 3 (by decide) (by decide : 2 ||| (1 <<< 3) = 10) (by decide : 5 ||| (1 <<< 3) = 13) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_20
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_21
      · refine sb 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · refine sb 3 (by decide) (by decide : 4 ||| (1 <<< 3) = 12) (by decide : 3 ||| (1 <<< 3) = 11) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_22
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_23
        · refine sb 3 (by decide) (by decide : 0 ||| (1 <<< 3) = 8) (by decide : 7 ||| (1 <<< 3) = 15) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
          · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_24
          · refine sb 4 (by decide) (by decide : 0 ||| (1 <<< 4) = 16) (by decide : 15 ||| (1 <<< 4) = 31) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_25
            · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_5_26
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine sb 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_6_27
    · refine sb 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_6_28
      · exact css hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_12_38_6_29

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H1 := by
  intro H hm avoid
  have hsteps : ∀ k < 13, ∀ p ∈ A k, validForS 8 36169948434793600 k p (A (k + 1)) := by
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
    · intro p hp; change p ∈ ([23666174043213094,23666174045277478,23666174313711910,5686753747355942,23666174047341868,23666380201543096,23666380203640240,23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948473940658469,23948508029848940,23930984702742821,23930984702742822,23948506021826925,23948645341630764,23930982554997048,23948782917145118,23948782917129813,23948782916129941,23948782917144798,23948782917141662,23948782916125846,23948851638719637,23983967557701781,23948851638716949,23948782885685340,23948920360294953,23948920360294923,23948920360293929,23948989081869880,24019152198259363,24019152198259339,24019220919834285] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_11_0
      · exact cas c_11_1
      · exact cas c_11_2
      · exact cas c_11_3
      · exact cas c_11_4
      · exact cas c_11_5
      · exact cas c_11_6
      · exact cas c_11_7
      · exact v_11_8
      · exact v_11_9
      · exact cas c_11_10
      · exact cas c_11_11
      · exact cas c_11_12
      · exact cas c_11_13
      · exact cas c_11_14
      · exact v_11_15
      · exact cas c_11_16
      · exact cas c_11_17
      · exact cas c_11_18
      · exact cas c_11_19
      · exact cas c_11_20
      · exact cas c_11_21
      · exact cas c_11_22
      · exact cas c_11_23
      · exact v_11_24
      · exact v_11_25
      · exact cas c_11_26
      · exact cas c_11_27
      · exact cas c_11_28
      · exact cas c_11_29
      · exact cas c_11_30
      · exact v_11_31
      · exact cas c_11_32
      · exact cas c_11_33
      · exact v_11_34
    · intro p hp; change p ∈ ([48589992002784122389,48589992002785136734,48589974475292037716,48589991998221767253,48589992002515686933,48589991796626706526,48589991796628804182,48590027187424646676,49022830976573811373,49022813522361460325,12165389356333408806,49022848706733580845,12165389356333408813,49004887051061175909,49058858778365274787,49023094930493739301,49023112453693739308,49023112453660447076,49023112445500134833,49023094928345993528,49023112411012470064,49023182822970790181,49095170185166623013,49095170185302906221,49095170185302675821,49167227916783997470,49167227916783982165,49167227916782982293,49167227916783997150,49167227916783994014,49167227916782978198,49167227916650861717,49167263101424554133,49167298286065111715,49167298286065111691,49167298286065111651,49167298286065108619,49167333470705668838,49203327151805650605] : List ℕ) at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cas c_12_0
      · exact cas c_12_1
      · exact cas c_12_2
      · exact v_12_3
      · exact v_12_4
      · exact v_12_5
      · exact v_12_6
      · exact v_12_7
      · exact v_12_8
      · exact cas c_12_9
      · exact cas c_12_10
      · exact v_12_11
      · exact v_12_12
      · exact v_12_13
      · exact cas c_12_14
      · exact cas c_12_15
      · exact cas c_12_16
      · exact cas c_12_17
      · exact cas c_12_18
      · exact cas c_12_19
      · exact cas c_12_20
      · exact cas c_12_21
      · exact cas c_12_22
      · exact v_12_23
      · exact v_12_24
      · exact cas c_12_25
      · exact cas c_12_26
      · exact cas c_12_27
      · exact cas c_12_28
      · exact cas c_12_29
      · exact cas c_12_30
      · exact v_12_31
      · exact v_12_32
      · exact cas c_12_33
      · exact v_12_34
      · exact v_12_35
      · exact v_12_36
      · exact v_12_37
      · exact v_12_38
  exact mindeg_classify 8 13 36169948434793600 A (by decide) hsteps H hm avoid

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1.H1 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H2_R1_H1.leaf
