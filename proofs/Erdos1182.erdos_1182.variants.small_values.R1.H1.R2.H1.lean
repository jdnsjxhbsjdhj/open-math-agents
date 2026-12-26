import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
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

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H1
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

private lemma mindeg_covers (n N q : ℕ) (A : ℕ → List ℕ) (init : 0 ∈ A 0) (finalRow : A N = [])
    (steps : ∀ k < N, ∀ p ∈ A k, validForS n q k p (A (k + 1)))
    (H : SimpleGraph (Fin N)) (ht : H.CliqueFree 3) :
    ∃ f : Fin n ↪ Fin N, ∀ i j : Fin n, i ≠ j →
      q.testBit ((min i j).val * n + (max i j).val) = false → ¬ H.Adj (f i) (f j) := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ q.testBit ((min i j).val * n + (max i j).val) = false
      symm := ⟨fun {i j} g => ⟨Ne.symm g.1, by rw [min_comm, max_comm]; exact g.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have classify (k : ℕ) (bound : k ≤ N) (H : SimpleGraph (Fin k))
      (hm : Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H) (avoid : ¬ G ⊑ Hᶜ) :
      ∃ b ∈ A k, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔ edgeBit b (e x).val (e y).val = true := by
    induction k with
    | zero => exact ⟨0, init, Equiv.refl _, fun x => Fin.elim0 x⟩
    | succ k ih =>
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
      have avoid' : ¬ G ⊑ H'ᶜ := fun ⟨c⟩ => avoid ⟨⟨⟨fun i => sw (c.toHom i),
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
      obtain ⟨p, hp, e, code⟩ := ih (Nat.le_of_succ_le bound) P hP noP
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
      obtain ⟨wit, hcw⟩ := steps k bound p hp w hw_ge (hpop_w ▸ hr_n) (hpop_w ▸ hr_k) hdom_w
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
  let fam : Set (SimpleGraph (Fin N)) := {D | D.CliqueFree 3}
  obtain ⟨P, leP, hm⟩ := fam.toFinite.exists_le_maximal (show H ∈ fam from ht)
  by_contra miss
  obtain ⟨_, hb, _⟩ := classify N le_rfl P hm (fun h => by
    obtain ⟨c⟩ := h.mono_right (compl_le_compl leP)
    exact miss ⟨⟨c.toHom, c.injective⟩, fun i j hij hq => (c.toHom.map_rel ⟨hij, hq⟩).2⟩)
  simp [finalRow] at hb


private def A_T7_0 (k : ℕ) : List ℕ := ([[0],[0],[1],[5],[38,45],[568,675,685],[17344,21077,21222,22189],[1080320,1330470,1362214,1334840,1397411,1398445],[169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365],[45266256376,45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885],[23133273859669,5609538855445,23133005458148,23133936561894,23202658134701,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861],[23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948506021826925,23948782917144798,23983967557701781,24019152198259363,24019152198259339,24019220919834285],[49022830976573811373,49095170185302906221,49203327151805650605],[]] : List (List ℕ)).getD k []

set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_0_0 : checkAllStream 7 8757838336 0 0 (A_T7_0 1) [1] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_1_0 : checkAllStream 7 8757838336 1 0 (A_T7_0 2) [2049] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_2_0 : checkAllStream 7 8757838336 2 1 (A_T7_0 3) [67585,36865] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_3_0 : checkAllStream 7 8757838336 3 5 (A_T7_0 4) [1640449,1640451] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_4_0 : checkAllStream 7 8757838336 4 38 (A_T7_0 5) [35194881] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_4_1 : checkAllStream 7 8757838336 4 45 (A_T7_0 5) [35194883,35194885,18483203,26255363,27299845,17438723] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_5_0 : checkAllStream 7 8757838336 5 568 (A_T7_0 6) [706283521] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_5_1 : checkAllStream 7 8757838336 5 675 (A_T7_0 6) [706283523,579962883,312514563,438865923,562728963] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_5_2 : checkAllStream 7 8757838336 5 685 (A_T7_0 6) [436250883,436245123,438862083,706283525,706248963,437289603,303596163,706283527] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_6_0 : checkAllStream 7 8757838336 6 17344 (A_T7_0 7) [13591185409] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_6_1 : checkAllStream 7 8757838336 6 21077 (A_T7_0 7) [13591185411,13591185413,6747752453] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_6_2 : checkAllStream 7 8757838336 6 21222 (A_T7_0 7) [9270473091,9270467331,9270657411,9312436611,13591185415,13590626691,9270559491,9287271171,7148176131] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_6_3 : checkAllStream 7 8757838336 6 22189 (A_T7_0 7) [13591185417,13574473737,5018093577,11568979977,11034206217,13573429257,11017494537,5017049097,4482275337,13591185419,11570024459] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_0 : checkAllStream 7 8757838336 7 1080320 (A_T7_0 8) [105572384] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_1 : checkAllStream 7 8757838336 7 1330470 (A_T7_0 8) [254109353985,254109353987,144614426627] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_2 : checkAllStream 7 8757838336 7 1362214 (A_T7_0 8) [254109352067,221771206787] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_3 : checkAllStream 7 8757838336 7 1334840 (A_T7_0 8) [184977734145,184977728385,184977949185,184980898305,185649365505,254109353989,254100406785,184977851265,184979325825,185246712705,151021192065] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_4 : checkAllStream 7 8757838336 7 1397411 (A_T7_0 8) [254109353991,254109353993,254109353995,185658312713,249831163913,221770778635,181380122633] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_7_5 : checkAllStream 7 8757838336 7 1398445 (A_T7_0 8) [254109353997,254092642317,245536262157,254108309517,253573535757,48220411917,254091597837,253556824077,48203700237,245535217677,245000443917,39647320077,254109352075,253841965195,116939882635,254092640395,245536260235,253825253515,116923170955,245268873355,108366790795,116939849995,253841932555,254109353999,254109319435,116914782475,253816865035,254084251915,106219307275,243121389835,243388776715,254109354001] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_0 : checkAllStream 7 8757838336 8 169058872 (A_T7_0 9) [105712160,105689090,105712130] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_1 : checkAllStream 7 8757838336 8 171123256 (A_T7_0 9) [105689120,78439968] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_2 : checkAllStream 7 8757838336 8 169329600 (A_T7_0 9) [141361668,141361668,141362178,139265538,105711618,105450498,105711648,105435138,141362178,139265538,105711618,105450498,105435138] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_3 : checkAllStream 7 8757838336 8 177492510 (A_T7_0 9) [4652155865089] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_4 : checkAllStream 7 8757838336 8 177477205 (A_T7_0 9) [4652155865091,4134738659331,4652155865093,2891646179333,1870739447813,627898595331,4647610257413,2901405708293,1858707007493,625625776131,2388282513411,3406916395011,1147336931333,1870739447811,2891646179331,627898595333] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_5 : checkAllStream 7 8757838336 8 177525333 (A_T7_0 9) [4652155865095,1237128592133,1134452030213,4652155863171,4583704821891,3556939202691,3488488161411,2901405696773,4652155865097,3996622357253,2798729134853,799603273735,3893945795333,1237145365253,2442428264457,2457042715011,4647476035971,1134468803333,2285915111811,4476348432771] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_6 : checkAllStream 7 8757838336 8 177558179 (A_T7_0 9) [4652155865099,1134460322693,1237136884613,1147294892933,2442361314057,3337728213893,1249971454853,3440404775813] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_7 : checkAllStream 7 8757838336 8 177591014 (A_T7_0 9) [4652155865101,4651888478221,4514986395661,4652155834381,4652130766861,4641435291661,808176979981,4651888447501,4651863379981,4641167904781,807909593101,4514986364941,4514961297421,4504265822221,671007510541,2442361319817,2441960239497,2270832636297,2442428166537,2457401831817,4647835152777,2442027086217,2457000751497,4647434072457,2270899483017,2285873148297,4476306469257,2442428350857,2457402016137,4647835337097,2457443795337,4647877116297,4652155865103,4652155306377,2442027270537,2457000935817,4647434256777,2457042715017,4647476035977,4651754226057,2270899667337,2285873332617,4476306653577,2285915111817,4476348432777,4480626622857] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_8_8 : checkAllStream 7 8757838336 8 179656365 (A_T7_0 9) [4652155865105,2457410930705,2444576360465,840515555345,4134737584145,4134202810385,3928849686545,2457409886225,4134186098705,3928832974865,2444575315985,2444040542225,3920276594705,840514510865,839979737105,634626613265,4652155865107,4134738628627,4651888478227,4130460438547,4514986395667,840515555347,4652139153427,4643582773267,1357932791827,4651871766547,4130427015187,4514969683987,840498843667,4643315386387,4506413303827,831942463507,1357665404947,1220763322387,4134737584147,4651886389267,4130459394067,4514984306707,840514510867,4134202810387,3928849686547,4129924620307,4514182146067,839979737107,3924571496467,634626613267,4651869677587,4130425970707,4514967595027,840497799187,4129891196947,4514165434387,839963025427,3924538073107,634609901587,4643313297427,4506411214867,831941419027,4505609054227,831406645267,626053521427,1357663315987,1220761233427,1219959072787,4652155865109,840515555349] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_0 : checkAllStream 7 8757838336 9 45266256376 (A_T7_0 10) [105966624] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_1 : checkAllStream 7 8757838336 9 45267372323 (A_T7_0 10) [83816993064961,309005888,83744263342081,83816993064963,48835744,46861952,248709728,254584352,13441791313921,177406528,187229216,13371200194561,316941984,27259121111043] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_2 : checkAllStream 7 8757838336 9 45265275245 (A_T7_0 10) [248709158,217128998,248709218,217129058,114495008,53257952,51283648,116396738,116468738,82549977678721,83816993064965,114494978,58004113752961,75538317772805] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_3 : checkAllStream 7 8757838336 9 45270452589 (A_T7_0 10) [26949883349761,26949884524801,26949078240001,26949616154881,26949884394241,26949883480321,83816993064967,29176556684165,27533731693445,83816993030401,82721776369921,66293526462721,65198309802241,29176825054085,27534000076807,27534000063365,26949079284481,26949615110401,66284936528641,83808403096321,62999286547201,80522753114881,83816993064969] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_4 : checkAllStream 7 8757838336 9 45272550694 (A_T7_0 10) [246579236,187228196,183050276,246579236,187228196,183050276,173182466,173182496,172921346,173182466,71685631935367,172921346,246579266,187228226,183050306,245404226,53109984,86565026,82387106,246579266,187228226,183050306,245404226,86565026,82387106] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_5 : checkAllStream 7 8757838336 9 45274649118 (A_T7_0 10) [173198880] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_6 : checkAllStream 7 8757838336 9 45278845481 (A_T7_0 10) [246555654,116523594,116523594,183632454,246547014,246563334,246547014,183632454,246547014,246547014] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_7 : checkAllStream 7 8757838336 9 45280943672 (A_T7_0 10) [175055364,175055364,175055364,175055874,172959234,105851394,105590274,105574914,175055874,172959234,105851394,105590274,105574914,175055874,172959234,105851394,105590274,105574914,246562854,246562854,246562854,246571044,242393124,175300644,175054884,246571044,242393124,175300644,175054884,246571044,242393124,175300644,175054884,246571074,242393154,175300674,175054914,241218114,174125634,174140994,175246914,175246914,105851424,175246914,246571074,242393154,175300674,175054914,241218114,174125634,174140994,175246914,175246914,175246914,246571074,242393154,175300674,175054914,241218114,174125634,174140994,175246914,175246914,175246914] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_8 : checkAllStream 7 8757838336 9 45811585699 (A_T7_0 10) [83816993064971,83816993064973,83748542023693,48701608888333,83812714874893,81622281553933,83744263833613,81553830512653,48697330698253,46506897377293] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_9 : checkAllStream 7 8757838336 9 45811585675 (A_T7_0 10) [83816993064975,82721776404495,83748542023695,83816993064977,48701608888335,82653325363215,47606392227855,81609412515857,81609412515855,81540961474575,46494028339215,83816993064979,83748542023699,48701608888339,80514195855379,80445744814099,45398811678739,81609395804175,81540944762895,46494011627535,83816976353299,80514179143699,83748525312019,80445728102419,48701592176659,45398794967059] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_9_10 : checkAllStream 7 8757838336 9 45813683885 (A_T7_0 10) [83816993064981,81622248130581,81609413560341,80522769991701,81622280509461,81621745735701,81416392611861,11322526341141,81622247086101,81621712312341,81416359188501,11322492917781,81609412515861,81608877742101,81403524618261,11309658347541,80522768947221,80522234173461,80316881049621,10223014778901,83816993064983,83816993064985,83816725678103,82713220024345,83679823595543,80522769991705,31109423892503,83816976353303,83808419973143,80522769991703,83816708966423,82713169889305,83679806883863,80522753280025,31109407180823,83808152586263,83671250503703,80514196899865,31100850800663,80522502604823,80385600522263,27815200819223,82721775360025,83816723589143,82713218979865,83679821506583,80522768947225,13517236807703,82721240586265,82515887462425,12422021191705,82712684206105,83679019345943,80522234173465,13516702033943,82507331082265,80316881049625,13311348910103,12413464811545,10223014778905,83816706877463,82713168844825,83679804794903,80522752235545,13517220096023,82712634071065,83679002634263,80522217461785,13516685322263,82507280947225,80316864337945,13311332198423,12413414676505,10222998067225,83808150497303,83671248414743,80514195855385,13508663715863,83670446254103,80513661081625,13508128942103,80308307957785,13302775818263,10214441687065,80522500515863,80385598433303,10223013734423,80384796272663,10222478960663,10017125836823,83816993064987,83816993064989] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_0 : checkAllStream 7 8757838336 10 23133273859669 (A_T7_0 11) [141513248,141636640,53782624,149361154,150286368,284460064,342920224,51529952,141513218] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_1 : checkAllStream 7 8757838336 10 5609538855445 (A_T7_0 11) [82653344,349374016,313845312,149361184,111727136,44617312,277672992,208712736,243995168,175034912] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_2 : checkAllStream 7 8757838336 10 23133005458148 (A_T7_0 11) [89049344,139546144,139546144,89155616,340561922,273454112,88633346,88633346,51702912,51702848,84463136] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_3 : checkAllStream 7 8757838336 10 23133936561894 (A_T7_0 11) [278209028,278192644,278209028,278192644,278209538,278193154,274016258,273999874,139660832,139800608,139784224,139677186,139784194,139660802,139399682,139800608,55076096,139784224,278209538,278193154,274016258,273999874,139677186,139660802,139784194,139399682] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_4 : checkAllStream 7 8757838336 10 23202658134701 (A_T7_0 11) [1491191876618241,1491185435740161,792492924047361,504938413199361,1491191859906561,1491185419028481,792492898979841,231741968814081,616949188659201,336573723576321,590663988807681,310288523724801,1358732668252161,1323375298396161,1420750671165441,1491184898877441,792492655616001,504938144768001,1323371004477441,1420746377246721,1358732651540481,1323375264972801,1420750646097921,1491184882165761,792492630548481,231741700382721,1323370971054081,1420746352179201,739504593551361,721981126983681,616948651796481,573039314186241,739498152673281,721974686105601,178753663385601,161230196817921,336573186713601,292663849103361,178747222507521,161223755939841,1491191876618243,1491191876618245,881339319203843,863815852636163,792492924047363,336573723576323,1473668393338883,881330731366403,590663988807685,863807264798723,1323375298396163,739504593551363,1420750671165445,178753663385603,721981126983683,792492924047365,292664251750403,907977875824643,1323371004477443,1358733054187523,907977842401283,1323370971054083,792492655616003,739504593551365,231741725450243] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_5 : checkAllStream 7 8757838336 10 23409896739358 (A_T7_0 11) [173198880] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_6 : checkAllStream 7 8757838336 10 23409896724053 (A_T7_0 11) [1491191876618247,306630154,239522314,306630154,239522314,1491187331010567,304778758,237670918,304778758,237670918,348276752,344206352,308554254,312624654] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_7 : checkAllStream 7 8757838336 10 23409895724181 (A_T7_0 11) [348259472,340324364,273216524,110299680,278162464,170824198,170824198,308317738,177407490,312512038,187174438,110299650,863805076474883,1491191876618249,1210816411535369,1491191609231369,1270834393656323,1210816144148489] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_8 : checkAllStream 7 8757838336 10 23410165207189 (A_T7_0 11) [348136592,348136592,352330892,352330892,289416332,289416332,278162434,278162434,211054594,211054624,210793474,211054594,210793474,278178818,211070978,210809858,348161072,352355372,289440812,278162434,211054594,210793474,278178818,211070978,210809858,348161072,352355372,289440812,278162434,211054594,210793474,573018247840645,907956440973443,906313615982723,65187220734083,907956708360323,906313883369603,65187488120963] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_9 : checkAllStream 7 8757838336 10 23409895720086 (A_T7_0 11) [113970816,248710720,282388544,274017312,306908704,273232928,344239136,277130272,177407520,278178848,340339744,273230880] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_10 : checkAllStream 7 8757838336 10 23410433675939 (A_T7_0 11) [282338312,152306252,152306252,152306252,219415112,282329672,282329672,219415112,282329672,282329672,219415112,282329672,282329672] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_11 : checkAllStream 7 8757838336 10 23410433675915 (A_T7_0 11) [278162436,211054596,210793476,278162436,278162436,211054596,211054596,210793476,210793476,1491191876618251,152314892,152314892,152314892,348144272,348144272,348144272,352338572,352338572,352338572,289424012,289424012,289424012,85207052,85207052,85207052,348160592,352354892,289440332,348160592,352354892,289440332,348160592,352354892,289440332,67396946207363,1469274271621763,211054656,1473655138263683,67157367562883,1469034692977283,12411332733443,1491191876618253,853537727982083,1473415559619203,855180552972803] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_10_12 : checkAllStream 7 8757838336 10 23410433675875 (A_T7_0 11) [152306252,152306252,219415112,282329672,282345992,282329672,219415112,282329672,282329672,152306732,282338312,219415592,282330152,282330152,152306732,219415592,282330152,282330152,270878732,270879752,203771912,203756552,270878732,270879752,203771912,203756552,270878732,270879752,203771912,203756552,270878732,270879752,203771912,203756552] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_0_0 : checkSubtree 7 8757838336 10 23410702144230 0 0 0 (A_T7_0 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_1_1 : checkSubtree 7 8757838336 10 23410702144230 1 0 0 (A_T7_0 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_2_2 : checkSubtree 7 8757838336 10 23410702144230 2 0 0 (A_T7_0 11) [210846212,210846212,210846212,210846212,210846722,206653442,139545602,139284482,139269122,210846722,206653442,139545602,139284482,139269122,210846722,206653442,139545602,139284482,139269122,210846722,206653442,139545602,139284482,139269122] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_3_3 : checkSubtree 7 8757838336 10 23410702144230 3 0 0 (A_T7_0 11) [282345512,282345512,282345512,282345512,282361892,210846212,278183972,210846212,211091492,210846212,210845732,282361892,278183972,210846212,211091492,210846212,210845732,282361892,278183972,211091492,210846212,210845732,282361892,278183972,211091492,210845732,282361922,210846722,278184002,210846722,211091522,210846722,210845762,206653442,276878402,206653442,209785922,206653442,209801282,139545602,139284482,139269122,139545602,211030082,139545602,211030082,139284482,139284482,211030082,139269122,139269122,282361922,278184002,210846722,211091522,210846722,210845762,276878402,206653442,209785922,206653442,209801282,139545602,211030082,139545602,211030082,139284482,139284482,211030082,139269122,139269122,282361922,278184002,211091522,210846722,210845762,276878402,209785922,206653442,209801282,211030082,139545602,211030082,139284482,211030082,139269122,282361922,278184002,211091522,210845762,276878402,209785922,209801282,211030082,211030082,211030082] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_4_4 : checkSubtree 7 8757838336 10 23410702144230 4 0 0 (A_T7_0 11) [211054658,148140098,152333378,156265538,211071042,211087426,211103810,148156482,152349762,156281922,148172866,152366146,156298306,148189250,152382530,156314690,81031298,85224578,89156738,85223618,89155778,88893698,81047682,85240962,89173122,85240002,89172162,88910082,81064066,85257346,89189506,85256386,89188546,88926466,81080450,85273730,89205890,85272770,89204930,88942850,88869122,89131202,85199042,89132162,85200002,81006722,156240962,152308802,148115522,139545632,211030082,88869122,89131202,85199042,89132162,85200002,81006722,156240962,152308802,148115522,211030082,88869122,89131202,85199042,89132162,85200002,81006722,156240962,152308802,148115522,211030082,88869122,89131202,85199042,89132162,85200002,81006722,156240962,152308802,148115522,211030082] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_13_5_5 : checkSubtree 7 8757838336 10 23410702144230 5 683 0 (A_T7_0 11) [] = true := by decide +kernel
private theorem v_T7_0_10_13 : validForS 7 8757838336 10 23410702144230 (A_T7_0 11) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_3_3
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_4_4
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 683 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_13_5_5
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_0_0 : checkSubtree 7 8757838336 10 23479155250861 0 0 0 (A_T7_0 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_1_1 : checkSubtree 7 8757838336 10 23479155250861 1 0 0 (A_T7_0 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_2_2 : checkSubtree 7 8757838336 10 23479155250861 2 0 0 (A_T7_0 11) [1491191876618255,1491191859906575,1491183303526415,1355438840975375,366395793213455,1358733063004175,1358732528230415,1358527175106575,1420892121405455,1491191858862095,1358732511518735,1358527158394895,1420892104693775,1491183302481935,1491182767708175,1358518602014735,1420883548313615,1355438839930895,1355438305157135,1355232952033295,1285139085762575,233936979599375,233936444825615,233731091701775,296096038000655] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_3_3 : checkSubtree 7 8757838336 10 23479155250861 3 0 0 (A_T7_0 11) [1491191876618257,1358733064048657,1491191609231377,1358728785858577,1491054707148817,1355438840975377,1438484307445777,515411957288977,1491191859906577,1491183303526417,1487897653544977,366395793213457,1491191592519697,1358728752435217,1491054690437137,1355438824263697,1438484290734097,233936963932177,1491183036139537,1491046134056977,1355430267883537,1438475734353937,233928407552017,1487897386158097,1487760484075537,1435190084372497,511018222653457,366395525826577,366258623744017,313688224040977,1358733063004177,1491191607142417,1358728784814097,1491054705059857,1355438839930897,1420892120360977,233936979599377,1358732528230417,1358527175106577,1288433308835857,1358728250040337,1491053902899217,1355438305157137,1420891585587217,515411421470737,1358522896916497,1355232952033297,1420686232463377,515206068346897,1288429030645777,1285139085762577,445112202076177,1491191590430737,1358728751390737,1491054688348177,1355438823219217,1420892103649297,233936962887697,1358728216616977,1491053886187537,1355438288445457,1420891568875537,233936428113937,1358522863493137,1355232935321617,1420686215751697,233731074990097,1288428997222417,1285139069050897,163637208719377,1491183034050577,1491046131968017,1355430266839057,1420883547269137,233928406507537,1491045329807377,1355429732065297,1420883012495377,233927871733777,1355224378941457,1420677659371537,233722518609937,1285130512670737,163628652339217,1487897384069137,1487760481986577,1417597897287697,511018221608977,1487759679825937,1417597362513937,511017686835217,1417392009390097,510812333711377,440718467440657,366395523737617,366258621655057,296096036956177,366257819494417,296095502182417,295890149058577] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_4_4 : checkSubtree 7 8757838336 10 23479155250861 4 1 0 (A_T7_0 11) [1208625978212493,1208613143642253,926051523428493,645676058345613,1208625710825613,1208488808743053,1155918409040013,1208612876255373,926051256041613,645675790958733,1208475974172813,1155905574469773,925914353959053,645538888876173,873343954256013,592968489173133,1490088053440653,1207526449938573,645676008210573,1207509337178253,645658895450253,643477035221133,1490087786053773,1207526182551693,645675740823693,1489950883971213,1437380484268173,1207389280469133,645538838741133,1154818880766093,592968439038093,1207509069791373,645658628063373,1207372167708813,645521725980813,1154801768005773,592951326277773,643476767834253,643339865751693,590769466048653] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_4_5 : checkSubtree 7 8757838336 10 23479155250861 4 0 1 (A_T7_0 11) [1341209327972493,1358595892457613,1306025492754573,1341205049782413,1339014616461453,497888221212813,1358591614267533,1306021214564493,1356401180946573,515274785697933,1303830781243533,462704385994893,1358595090296973,1306024690593933,1305750886428813,1358590812106893,1306020412403853,1356400378785933,515273983537293,1303829979082893,462703583834253,1305746608238733,1303556174917773,462429779669133,1490087783442573,1207526179940493,645675738212493,1489950881360013,1437380481656973,1207389277857933,645538836129933,1154818878154893,592968436426893,1358590770327693,1306020370624653,1356400337006733,515273941758093,1303829937303693,462703542055053,1305746566459533,1303556133138573,462429737889933,1207509067180173,645658625452173,1207372165097613,645521723369613,1154801765394573,592951323666573,1207371229243533,645520787515533,1154800829540493,592950387812493,1303541159473293,462414764224653,643476765223053,643339863140493,590769463437453,643338927286413,590768527583373,590460497897613] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_10_14_5_6 : checkSubtree 7 8757838336 10 23479155250861 5 0 0 (A_T7_0 11) [1491191876618259,1358733064048659] = true := by decide +kernel
private theorem v_T7_0_10_14 : validForS 7 8757838336 10 23479155250861 (A_T7_0 11) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_3_3
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_4_4
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_4_5
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_10_14_5_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_0 : checkAllStream 7 8757838336 11 23736850414457483 (A_T7_0 12) [276073024,279786528,338086416,339897360] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_1 : checkAllStream 7 8757838336 11 23736919136031395 (A_T7_0 12) [318128648,348557316,281449476,346370054,279262214,317380128,311088672,158117408,153923104,384487938,378196482,317380098,311088642,384487938,378196482,317380098,311088642,279262304,346370054,279262214,318128648,318128648,348557316,348557316,281449476,281449536,281449476,346370054,279262214,384487938,317380098,378196482,311088642,244765216,313983584,188147232,188147232,254633000,258810920,188122656,311096864,188122656,210723872,210707488,210707488,210723872,147784256,210707488,239273996,216081448,49697408] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_2 : checkAllStream 7 8757838336 11 23736850414491309 (A_T7_0 12) [280306182,280306182,280322566,280306182,280306182,313999878,313983494,280306182,280322566,280306182,313999878,313983494,280307202,280307202,280323586,280307202,276113922,276113922,276130306,276113922,175468546,175452162,175575554,175191042,280307202,314000898,313984514,276113922,309807618,309791234,175468546,175575554,175452162,175191042,280307202,280323586,280307202,276113922,276130306,276113922,175468546,175575554,175452162,175191042,314000898,313984514,309807618,309791234,175468546,175575554,175452162,175191042,313983014,280305702,313983014,280305702,313983074,175452192,175591968,175575584,175468576,175452192,312546914,175591968,57313056,175575584,280305762,279000162,175468576,55199488,175452192,313983074,312546914,280305762,279000162] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_3 : checkAllStream 7 8757838336 11 23948508029864301 (A_T7_0 12) [208990240,114773536,114757152,114511392,114495008,242684448,276114434,209006624,276114434,26260989827155969,118444738,122622658,118445762,122623682] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_4 : checkAllStream 7 8757838336 11 23948506021826925 (A_T7_0 12) [284500486,311904772,146091012,253150722,275575810,284517890,342716418,342683650,118967810,342716418,253150722,318179936,181622404,122607362,177656384,211071040,177656384,80939648,284519522,181622404,211103808,177689152,313953856,253150722,219473952,118887650,242684448,275575840,242684448,118935072,49623136,275575840,213215236,313970240,253150722,342716418,275608608,342716418,242700832,318122592,284519522,219441184,146107456,211071040] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_5 : checkAllStream 7 8757838336 11 23948782917144798 (A_T7_0 12) [87466510,352331852,289417292,87450126,352331852,289417292,53912590,352340012,289425452,206893088,240587296,240570912,240570912,274017282,206909442,206648322,240587266,206893058,206631938,240326146,206893058,206631938,240587296,240570912,240570912,53896206,352340012,289425452,274017282,240587266,240326146,206909442,206893058,206893058,206648322,206631938,206631938,313953798,246845958,246584838,313953798,313953798,246845958,246845958,246584838,246584838] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_6 : checkAllStream 7 8757838336 11 23983967557701781 (A_T7_0 12) [313953798,246845958,246584838,313953798,246845958,246584838,313953798,246845958,246584838,278162434,278162434,278162434,211054594,210793474,211054594,210793474,211054594,210793474,278178818,211070978,210809858,313929222,313929222,313929222,278162434,211054594,210793474,278178818,211070978,210809858,246821382,246821382,246821382,278162434,211054594,210793474,278178818,211070978,210809858,246560262,246560262,246560262,278162434,211054594,210793474,26260989827155971,188106254,188106254,188106254,152322572,113970818,118148738,122343042,152322572,113971842,118149762,122344066,152322572,113972866,118150786,122345090,120998414,180817538,180818562,180819586,120998414,184995458,184996482,184997506,120998414,189189762,189190786,189191810,313929222,278162434,313929222,278162434,246821382,246821472,246560262,246821382,278162434,246560262,211054594,313929222,211054594,210793474,211054624,210793474,246821382,211054594,210793474,246560262,51660812,149105830,149106854,149107878,180817448,184995368,189189672,51660812,153283750,153284774,153285798,180818472,184996392,189190696,51660812,157478054,157479078,157480102,180819496,184997416,189191720] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_7 : checkAllStream 7 8757838336 11 24019152198259363 (A_T7_0 12) [282338312,152306252,255197802,318112362,318112362,219415112,282329672,282329672,219415112,282329672,282329672,219415112,282329672,282329672,219415112,282329672,282329672] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_11_8 : checkAllStream 7 8757838336 11 24019152198259339 (A_T7_0 12) [278162436,211054596,210793476,278162436,278162436,278162436,211054596,211054596,211054596,210793476,210793476,210793476,318121482,152314892,255198762,318113322,318113322,304572942,304573962,237466122,237450762,352338572,304573962,237466122,237450762,289424012,304573962,237466122,237450762,85207052,255198762,318113322,318113322,304572942,352354892,289440332,304573962,304573962,304573962,237466122,237466122,237466122,237450762,237450762,237450762,278162436,188088942,278162436,188088942,278162436,211054596,210793476,211054596,188088942,211054596,210793476,210793476,255197802,278162436,255197802,278162436,318112362,318136842,318112362,318112362,278162436,318112362,211054596,255197802,211054596,318112362,211054596,318112362,210793476,210793476,210793476] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_0_0 : checkSubtree 7 8757838336 11 24019220919834285 0 0 0 (A_T7_0 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_1_1 : checkSubtree 7 8757838336 11 24019220919834285 1 0 0 (A_T7_0 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_2_2 : checkSubtree 7 8757838336 11 24019220919834285 2 0 0 (A_T7_0 12) [246637062,246637062,246637062,246637062,246637062,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_3_3 : checkSubtree 7 8757838336 11 24019220919834285 3 0 0 (A_T7_0 12) [318136362,246637062,318152742,246637062,313974822,246637062,246882342,246637062,246636582,318136362,318136362,318136362,318136362,318152742,246637062,313974822,246637062,246882342,246637062,246636582,318152742,313974822,246637062,246882342,246637062,246636582,318152742,313974822,246882342,246637062,246636582,318152742,313974822,246882342,246636582,246638082,318152802,246638082,313974882,246638082,246882402,246638082,246636642,242444802,175336962,175075842,175060482,242444802,312538722,242444802,245446242,242444802,245461602,175336962,175336962,246813282,175336962,246813282,175075842,175075842,175075842,246813282,175060482,175060482,175060482,318152802,246638082,313974882,246638082,246882402,246638082,246636642,242444802,312538722,242444802,245446242,242444802,245461602,175336962,175336962,246813282,175336962,246813282,175075842,175075842,175075842,246813282,175060482,175060482,175060482,318152802,313974882,246638082,246882402,246638082,246636642,312538722,242444802,245446242,242444802,245461602,175336962,246813282,175336962,246813282,175075842,175075842,246813282,175060482,175060482,318152802,313974882,246882402,246638082,246636642,312538722,245446242,242444802,245461602,246813282,175336962,246813282,175075842,246813282,175060482,318152802,313974882,246882402,246636642,312538722,245446242,245461602,246813282,246813282,246813282] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_4_4 : checkSubtree 7 8757838336 11 24019220919834285 4 1 0 (A_T7_0 12) [318136362,246829666,318136362,183915106,318136362,188108386,318136362,192040546,318152742,313974822,246882342,246636582,318152742,116806306,318152742,120999586,318152742,124931746,313974822,246882342,246636582,313974822,120998626,313974822,124930786,246882342,246636582,246882342,124668706,246636582,246846050,318136362,183931490,318136362,188124770,318136362,192056930,246862434,246878818,246895202,183947874,318136362,188141154,318136362,192073314,183964258,188157538,318136362,192089698,183980642,188173922,192106082,318152742,116822690,318152742,121015970,318152742,124948130,313974822,246882342,246636582,313974822,121015010,313974822,124947170,246882342,246636582,246882342,124685090,246636582,116839074,318152742,121032354,318152742,124964514,313974822,121031394,313974822,124963554,246882342,246636582,246882342,124701474,246636582,116855458,121048738,318152742,124980898,121047778,313974822,124979938,246882342,124717858,246636582,116871842,121065122,124997282,121064162,124996322,124734242] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_4_5 : checkSubtree 7 8757838336 11 24019220919834285 4 2 1 (A_T7_0 12) [318152802,313974882,246882402,246636642,318152802,124652322,318152802,124914402,318152802,120982242,313974882,246882402,246636642,313974882,124915362,313974882,120983202,246882402,246636642,246882402,116789922,246636642,312538722,245446242,245461602,246813282,246813282,246813282,312538722,245446242,245461602,312538722,192024162,312538722,188092002,245446242,245461602,245446242,183898722,245461602,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_4_6 : checkSubtree 7 8757838336 11 24019220919834285 4 0 3 (A_T7_0 12) [318152802,124652322,318152802,124914402,318152802,120982242,313974882,246882402,246636642,313974882,124915362,313974882,120983202,246882402,246636642,246882402,116789922,246636642,312538722,245446242,245461602,312538722,192024162,312538722,188092002,245446242,245461602,245446242,183898722,245461602,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282,246813282,124652322,318152802,124914402,318152802,120982242,313974882,124915362,313974882,120983202,246882402,246636642,246882402,116789922,246636642,312538722,192024162,312538722,188092002,245446242,245461602,245446242,183898722,245461602,246813282,246813282,246813282,246813282,246813282,246813282,246813282,124652322,124914402,318152802,120982242,124915362,313974882,120983202,246882402,116789922,246636642,192024162,312538722,188092002,245446242,183898722,245461602,246813282,246813282,246813282,246813282,124652322,124914402,120982242,124915362,120983202,116789922,192024162,188092002,183898722,246813282] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_5_7 : checkSubtree 7 8757838336 11 24019220919834285 5 1 0 (A_T7_0 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_5_8 : checkSubtree 7 8757838336 11 24019220919834285 5 0 1 (A_T7_0 12) [175336992] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_11_9_6_9 : checkSubtree 7 8757838336 11 24019220919834285 6 1365 0 (A_T7_0 12) [26260989827155973] = true := by decide +kernel
private theorem v_T7_0_11_9 : validForS 7 8757838336 11 24019220919834285 (A_T7_0 12) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_4_4
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_4_5
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_4_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_5_7
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_5_8
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1365 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_11_9_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_0_12_0 : checkAllStream 7 8757838336 12 49022830976573811373 (A_T7_0 13) [278475840,209269792,175591968,244798016,356083266,349745248,422929986,391349826,313970272,427107906,244781632,150564928,150548544,150302784,150286400,356034658,353954880,422881378,389326946,318179904,389589090,213476866,349745184,213214722,213460482,313970208,213198338,175559200,112815136,112798752,112552992,112536608,213476866,349745184,213214722,213460482,313970208,213198338,309807618,349728800,313945632] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_0_0 : checkSubtree 7 8757838336 12 49095170185302906221 0 0 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_1_1 : checkSubtree 7 8757838336 12 49095170185302906221 1 0 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_2_2 : checkSubtree 7 8757838336 12 49095170185302906221 2 0 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_3_3 : checkSubtree 7 8757838336 12 49095170185302906221 3 0 0 (A_T7_0 13) [121020942,121020942,349745160,282637320,282376200,87452174,313970180,246862340,246601220,87452174,349720584,282612744,282351624,313953796,246845956,246584836,53913102,53913102,349745160,282637320,282376200,309808642,276378626,276117506,242700802,242684418,242684418,242439682,242423298,242423298,53888526,313970180,246862340,246601220,309808642,242700802,242439682,276378626,242684418,242423298,276117506,242684418,242423298,53888526,349720584,282612744,282351624,309808642,242700802,242439682,276378626,242684418,242423298,276117506,242684418,242423298,313953796,246845956,246584836,309808642,242700802,242439682,276378626,242684418,242423298,276117506,242684418,242423298] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_4_4 : checkSubtree 7 8757838336 12 49095170185302906221 4 0 0 (A_T7_0 13) [318178882,318195266,318211650,317810242,384902722,318072386,385164866,318334530,385427010,313953796,313953796,313953796,246845956,246584836,246845956,246584836,246845956,246584836,284502114,351348834,418457698,353970274,353986658,353601634,420694114,353863778,420956258,318179938,318196322,318212706,317811298,384903778,318073442,385165922,318335586,385428066,284503138,351349858,418458722,353971298,353987682,353602658,420695138,353864802,420957282,318179940,318196324,318212708,255265380,259197540,255281764,259213924,255298148,259230308,242684448,276378656,276362272,276362272,242700832,309808642,242700802,242439682,242684448,276378626,242684418,242423298,242684448,276117506,242684418,242423298,276378656,309808642,309825026,309808642,276378626,309792258,276117506,276362272,242700802,242717186,242700802,242684418,242684418,242684418,276362272,242439682,242456066,242439682,242423298,242423298,242423298,313970180,313970180,313970180,246862340,246601220,246862340,246862340,246601220,246601220,242700832,309808642,343502850,343486466,242700802,343470082,242439682,242684448,276378626,276395010,276378626,242684418,276362242,242423298,242684448,276117506,276133890,276117506,242684418,276101122,242423298,318179878,318196262,318212646,317811238,384903718,318073382,385165862,318335526,385428006,309808642,309825026,309808642,242700802,242717186,242700802,242439682,242456066,242439682,276378626,309792258,242684418,242684418,242423298,242423298,276117506,242684418,242423298,313953796,313953796,313953796,246845956,246584836,246845956,246845956,246584836,246584836,343502850,343486466,343470082,276395010,276378626,276362242,276133890,276117506,276101122] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_5_5 : checkSubtree 7 8757838336 12 49095170185302906221 5 5 0 (A_T7_0 13) [282612864,246846016] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_1_6_6 : checkSubtree 7 8757838336 12 49095170185302906221 6 4095 0 (A_T7_0 13) [] = true := by decide +kernel
private theorem v_T7_0_12_1 : validForS 7 8757838336 12 49095170185302906221 (A_T7_0 13) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_4_4
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 5 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_5_5
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49095170185302906221).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 4095 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_1_6_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_0_0 : checkSubtree 7 8757838336 12 49203327151805650605 0 0 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_1_1 : checkSubtree 7 8757838336 12 49203327151805650605 1 0 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_2_2 : checkSubtree 7 8757838336 12 49203327151805650605 2 0 0 (A_T7_0 13) [246637062,282429444,278236164,211128324,210867204,210851844,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482,246638082,242444802,175336962,175075842,175060482] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_3_3 : checkSubtree 7 8757838336 12 49203327151805650605 3 0 0 (A_T7_0 13) [282428424,246637062,318152742,246637062,313974822,246637062,246882342,246637062,246636582,246637062,282429444,278236164,211128324,210867204,210851844,282429444,353943684,282429444,349765764,282429444,282673284,282429444,282427524,278236164,278236164,348199044,278236164,281106564,278236164,281121924,211128324,211128324,211128324,282596484,211128324,282596484,210867204,210867204,210867204,210867204,282596484,210851844,210851844,210851844,210851844,246638082,318152802,246638082,313974882,246638082,246882402,246638082,246636642,246638082,242444802,175336962,175075842,175060482,242444802,312538722,242444802,245446242,242444802,245461602,242444802,175336962,175336962,246813282,175336962,246813282,175336962,175075842,175075842,175075842,246813282,175075842,175060482,175060482,175060482,175060482,318152802,246638082,313974882,246638082,246882402,246638082,246636642,246638082,242444802,312538722,242444802,245446242,242444802,245461602,242444802,175336962,175336962,246813282,175336962,246813282,175336962,175075842,175075842,175075842,246813282,175075842,175060482,175060482,175060482,175060482,318152802,313974882,246638082,246882402,246638082,246636642,246638082,312538722,242444802,245446242,242444802,245461602,242444802,175336962,246813282,175336962,246813282,175336962,175075842,175075842,246813282,175075842,175060482,175060482,175060482,318152802,313974882,246882402,246638082,246636642,246638082,312538722,245446242,242444802,245461602,242444802,246813282,175336962,246813282,175336962,175075842,246813282,175075842,175060482,175060482,318152802,313974882,246882402,246636642,246638082,312538722,245446242,245461602,242444802,246813282,246813282,175336962,246813282,175075842,175060482,318152802,313974882,246882402,246636642,312538722,245446242,245461602,246813282,246813282,246813282] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_4_4 : checkSubtree 7 8757838336 12 49203327151805650605 4 1 0 (A_T7_0 13) [318136362,246829666,353943624,183915106,349765704,188108386,282673224,192040546,282427464,318152742,282604676,313974822,219690116,246882342,223883396,246636582,227815556,318152742,116806306,318152742,120999586,318152742,124931746,318152742,313974822,152581316,246882342,156774596,246636582,160706756,313974822,120998626,313974822,124930786,313974822,246882342,156773636,246636582,160705796,246882342,124668706,246882342,246636582,160443716,246636582,246846050,353943684,183931490,349765764,188124770,282673284,192056930,282427524,246862434,246878818,246895202,246911586,183947874,348199044,188141154,281106564,192073314,281121924,183964258,188157538,282596484,192089698,282596484,183980642,188173922,192106082,282596484,183997026,188190306,192122466,353943684,116822690,349765764,121015970,282673284,124948130,282427524,353943684,160435524,353943684,160697604,353943684,156765444,349765764,121015010,282673284,124947170,282427524,349765764,160698564,349765764,156766404,282673284,124685090,282427524,282673284,152573124,282427524,116839074,348199044,121032354,281106564,124964514,281121924,348199044,121031394,281106564,124963554,281121924,348199044,227807364,348199044,223875204,281106564,124701474,281121924,281106564,219681924,281121924,116855458,121048738,282596484,124980898,282596484,121047778,282596484,124979938,282596484,282596484,124717858,282596484,282596484,282596484,282596484,116871842,121065122,124997282,282596484,121064162,124996322,282596484,124734242,282596484,282596484,116888226,121081506,125013666,121080546,125012706,124750626] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_4_5 : checkSubtree 7 8757838336 12 49203327151805650605 4 2 1 (A_T7_0 13) [318152802,246638082,313974882,246638082,246882402,246638082,246636642,246638082,318152802,124652322,318152802,124914402,318152802,120982242,318152802,313974882,246638082,246882402,246638082,246636642,246638082,313974882,124915362,313974882,120983202,313974882,246882402,246638082,246636642,246638082,246882402,116789922,246882402,246636642,246638082,246636642,242444802,312538722,242444802,245446242,242444802,245461602,242444802,175336962,175075842,175060482,175336962,246813282,175336962,246813282,175336962,175075842,175075842,246813282,175075842,175060482,175060482,175060482,312538722,242444802,245446242,242444802,245461602,242444802,312538722,192024162,312538722,188092002,312538722,245446242,242444802,245461602,242444802,245446242,183898722,245446242,245461602,242444802,245461602,175336962,246813282,175336962,246813282,175336962,246813282,175336962,246813282,175336962,246813282,246813282,246813282,246813282,175336962,246813282,175075842,175075842,246813282,175075842,175075842,246813282,175075842,246813282,175075842,246813282,175060482,175060482,175060482,175060482,175060482,175060482] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_4_6 : checkSubtree 7 8757838336 12 49203327151805650605 4 4 3 (A_T7_0 13) [318152802,124652322,318152802,124914402,318152802,120982242,318152802,313974882,246638082,246882402,246638082,246636642,246638082,313974882,124915362,313974882,120983202,313974882,246882402,246638082,246636642,246638082,246882402,116789922,246882402,246636642,246638082,246636642,124652322,318152802,124914402,318152802,120982242,318152802,313974882,124915362,313974882,120983202,313974882,246882402,246638082,246636642,246638082,246882402,116789922,246882402,246636642,246638082,246636642,124652322,124914402,318152802,120982242,318152802,124915362,313974882,120983202,313974882,246882402,116789922,246882402,246636642,246638082,246636642,124652322,124914402,120982242,318152802,124915362,120983202,313974882,116789922,246882402,246636642,124652322,124914402,120982242,124915362,120983202,116789922] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_4_7 : checkSubtree 7 8757838336 12 49203327151805650605 4 0 7 (A_T7_0 13) [312538722,242444802,245446242,242444802,245461602,242444802,312538722,192024162,312538722,188092002,312538722,245446242,242444802,245461602,242444802,245446242,183898722,245446242,245461602,242444802,245461602,175336962,246813282,175336962,246813282,175336962,246813282,175336962,246813282,175336962,246813282,246813282,246813282,246813282,175336962,246813282,175075842,175075842,246813282,175075842,175075842,246813282,175075842,246813282,175075842,246813282,175060482,175060482,175060482,175060482,175060482,175060482,312538722,192024162,312538722,188092002,312538722,245446242,242444802,245461602,242444802,245446242,183898722,245446242,245461602,242444802,245461602,246813282,175336962,246813282,175336962,246813282,246813282,246813282,246813282,175336962,246813282,175075842,246813282,175075842,246813282,175075842,246813282,175060482,175060482,175060482,192024162,312538722,188092002,312538722,245446242,183898722,245446242,245461602,242444802,245461602,246813282,246813282,246813282,246813282,175336962,246813282,246813282,175075842,246813282,175060482,192024162,188092002,312538722,183898722,245446242,245461602,246813282,246813282,246813282,246813282,192024162,188092002,183898722,246813282] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_5_8 : checkSubtree 7 8757838336 12 49203327151805650605 5 3 0 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_5_9 : checkSubtree 7 8757838336 12 49203327151805650605 5 1 2 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_5_10 : checkSubtree 7 8757838336 12 49203327151805650605 5 2 1 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_5_11 : checkSubtree 7 8757838336 12 49203327151805650605 5 4 3 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_5_12 : checkSubtree 7 8757838336 12 49203327151805650605 5 0 7 (A_T7_0 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_0_12_2_6_13 : checkSubtree 7 8757838336 12 49203327151805650605 6 0 0 (A_T7_0 13) [211128384,175336992] = true := by decide +kernel
private theorem v_T7_0_12_2 : validForS 7 8757838336 12 49203327151805650605 (A_T7_0 13) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_4_4
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_4_5
      · refine split_bit_val 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_4_6
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine split_bit_val 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_5_8
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_5_9
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_5_10
      · refine split_bit_val 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_5_11
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_5_12
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_0_12_2_6_13

private theorem template_T7_0 (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) :
    ∃ f : Fin 7 ↪ Fin 13, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  apply mindeg_covers 7 13 8757838336 A_T7_0 (by decide) (by decide) ?_ C ht
  intro k hk
  interval_cases k
  · intro p hp
    change p ∈ ([0] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_0_0_0
  · intro p hp
    change p ∈ ([0] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_0_1_0
  · intro p hp
    change p ∈ ([1] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_0_2_0
  · intro p hp
    change p ∈ ([5] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_0_3_0
  · intro p hp
    change p ∈ ([38,45] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact checkAllStream_sound c_T7_0_4_0
    · exact checkAllStream_sound c_T7_0_4_1
  · intro p hp
    change p ∈ ([568,675,685] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_5_0
    · exact checkAllStream_sound c_T7_0_5_1
    · exact checkAllStream_sound c_T7_0_5_2
  · intro p hp
    change p ∈ ([17344,21077,21222,22189] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_6_0
    · exact checkAllStream_sound c_T7_0_6_1
    · exact checkAllStream_sound c_T7_0_6_2
    · exact checkAllStream_sound c_T7_0_6_3
  · intro p hp
    change p ∈ ([1080320,1330470,1362214,1334840,1397411,1398445] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_7_0
    · exact checkAllStream_sound c_T7_0_7_1
    · exact checkAllStream_sound c_T7_0_7_2
    · exact checkAllStream_sound c_T7_0_7_3
    · exact checkAllStream_sound c_T7_0_7_4
    · exact checkAllStream_sound c_T7_0_7_5
  · intro p hp
    change p ∈ ([169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_8_0
    · exact checkAllStream_sound c_T7_0_8_1
    · exact checkAllStream_sound c_T7_0_8_2
    · exact checkAllStream_sound c_T7_0_8_3
    · exact checkAllStream_sound c_T7_0_8_4
    · exact checkAllStream_sound c_T7_0_8_5
    · exact checkAllStream_sound c_T7_0_8_6
    · exact checkAllStream_sound c_T7_0_8_7
    · exact checkAllStream_sound c_T7_0_8_8
  · intro p hp
    change p ∈ ([45266256376,45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_9_0
    · exact checkAllStream_sound c_T7_0_9_1
    · exact checkAllStream_sound c_T7_0_9_2
    · exact checkAllStream_sound c_T7_0_9_3
    · exact checkAllStream_sound c_T7_0_9_4
    · exact checkAllStream_sound c_T7_0_9_5
    · exact checkAllStream_sound c_T7_0_9_6
    · exact checkAllStream_sound c_T7_0_9_7
    · exact checkAllStream_sound c_T7_0_9_8
    · exact checkAllStream_sound c_T7_0_9_9
    · exact checkAllStream_sound c_T7_0_9_10
  · intro p hp
    change p ∈ ([23133273859669,5609538855445,23133005458148,23133936561894,23202658134701,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_10_0
    · exact checkAllStream_sound c_T7_0_10_1
    · exact checkAllStream_sound c_T7_0_10_2
    · exact checkAllStream_sound c_T7_0_10_3
    · exact checkAllStream_sound c_T7_0_10_4
    · exact checkAllStream_sound c_T7_0_10_5
    · exact checkAllStream_sound c_T7_0_10_6
    · exact checkAllStream_sound c_T7_0_10_7
    · exact checkAllStream_sound c_T7_0_10_8
    · exact checkAllStream_sound c_T7_0_10_9
    · exact checkAllStream_sound c_T7_0_10_10
    · exact checkAllStream_sound c_T7_0_10_11
    · exact checkAllStream_sound c_T7_0_10_12
    · exact v_T7_0_10_13
    · exact v_T7_0_10_14
  · intro p hp
    change p ∈ ([23736850414457483,23736919136031395,23736850414491309,23948508029864301,23948506021826925,23948782917144798,23983967557701781,24019152198259363,24019152198259339,24019220919834285] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_11_0
    · exact checkAllStream_sound c_T7_0_11_1
    · exact checkAllStream_sound c_T7_0_11_2
    · exact checkAllStream_sound c_T7_0_11_3
    · exact checkAllStream_sound c_T7_0_11_4
    · exact checkAllStream_sound c_T7_0_11_5
    · exact checkAllStream_sound c_T7_0_11_6
    · exact checkAllStream_sound c_T7_0_11_7
    · exact checkAllStream_sound c_T7_0_11_8
    · exact v_T7_0_11_9
  · intro p hp
    change p ∈ ([49022830976573811373,49095170185302906221,49203327151805650605] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_0_12_0
    · exact v_T7_0_12_1
    · exact v_T7_0_12_2

private def A_T7_1 (k : ℕ) : List ℕ := ([[0],[0],[1],[5],[38,45],[568,675,685],[17344,21077,21222,22189],[1080320,1330470,1362214,1334840,1397411,1398445],[169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365],[45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885],[23133273891413,5609538855445,23202658134701,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861],[23948473940658469,23948506021826925,23930982554997048,23983967557701781,24019152198259363,24019152198259339,24019220919834285],[12165389356333408813,49203327151805650605],[]] : List (List ℕ)).getD k []

set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_0_0 : checkAllStream 7 33688088 0 0 (A_T7_1 1) [1] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_1_0 : checkAllStream 7 33688088 1 0 (A_T7_1 2) [2049] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_2_0 : checkAllStream 7 33688088 2 1 (A_T7_1 3) [67585,36865] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_3_0 : checkAllStream 7 33688088 3 5 (A_T7_1 4) [1640449,1640451] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_4_0 : checkAllStream 7 33688088 4 38 (A_T7_1 5) [35194881] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_4_1 : checkAllStream 7 33688088 4 45 (A_T7_1 5) [35194883,35194885,18483203,26255363,27299845,17438723] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_5_0 : checkAllStream 7 33688088 5 568 (A_T7_1 6) [706283521] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_5_1 : checkAllStream 7 33688088 5 675 (A_T7_1 6) [706283523,579962883,312514563,438865923,562728963] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_5_2 : checkAllStream 7 33688088 5 685 (A_T7_1 6) [436250883,436245123,438862083,706283525,706248963,437289603,303596163,706283527] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_6_0 : checkAllStream 7 33688088 6 17344 (A_T7_1 7) [13591185409] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_6_1 : checkAllStream 7 33688088 6 21077 (A_T7_1 7) [13591185411,13591185413,6747752453] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_6_2 : checkAllStream 7 33688088 6 21222 (A_T7_1 7) [9270473091,9270467331,9270657411,9312436611,13591185415,13590626691,9270559491,9287271171,7148176131] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_6_3 : checkAllStream 7 33688088 6 22189 (A_T7_1 7) [13591185417,13574473737,5018093577,11568979977,11034206217,13573429257,11017494537,5017049097,4482275337,13591185419,11570024459] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_0 : checkAllStream 7 33688088 7 1080320 (A_T7_1 8) [34515044] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_1 : checkAllStream 7 33688088 7 1330470 (A_T7_1 8) [254109353985,254109353987,144614426627] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_2 : checkAllStream 7 33688088 7 1362214 (A_T7_1 8) [254109352067,221771206787] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_3 : checkAllStream 7 33688088 7 1334840 (A_T7_1 8) [184977734145,184977728385,184977949185,184980898305,185649365505,254109353989,254100406785,184977851265,184979325825,185246712705,151021192065] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_4 : checkAllStream 7 33688088 7 1397411 (A_T7_1 8) [254109353991,254109353993,254109353995,185658312713,249831163913,221770778635,181380122633] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_7_5 : checkAllStream 7 33688088 7 1398445 (A_T7_1 8) [254109353997,254092642317,245536262157,254108309517,253573535757,48220411917,254091597837,253556824077,48203700237,245535217677,245000443917,39647320077,254109352075,253841965195,116939882635,254092640395,245536260235,253825253515,116923170955,245268873355,108366790795,116939849995,253841932555,254109353999,254109319435,116914782475,253816865035,254084251915,106219307275,243121389835,243388776715,254109354001] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_0 : checkAllStream 7 33688088 8 169058872 (A_T7_1 9) [34409060,70060640,70298720] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_1 : checkAllStream 7 33688088 8 171123256 (A_T7_1 9) [67963490,34523748] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_2 : checkAllStream 7 33688088 8 169329600 (A_T7_1 9) [105917568,105917568,103828608,70282368,70290528,70305888,34654308,70305888,103828608,70282368,70290528,70305888,70305888] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_3 : checkAllStream 7 33688088 8 177492510 (A_T7_1 9) [34663588] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_4 : checkAllStream 7 33688088 8 177477205 (A_T7_1 9) [4652155865089,4134738659329,4652155865091,2891646179331,1870739447811,627898595329,4647610257411,2901405708291,1858707007491,625625776129,2388282513409,3406916395009,1147336931331,1870739447809,2891646179329,627898595331] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_5 : checkAllStream 7 33688088 8 177525333 (A_T7_1 9) [4652155865093,1237128592131,1134452030211,4652155863169,4583704821889,3556939202689,3488488161409,2901405696771,4652155865095,3996622357251,2798729134851,799603273733,3893945795331,1237145365251,2442428264455,2457042715009,4647476035969,1134468803331,2285915111809,4476348432769] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_6 : checkAllStream 7 33688088 8 177558179 (A_T7_1 9) [4652155865097,1134460322691,1237136884611,1147294892931,2442361314055,3337728213891,1249971454851,3440404775811] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_7 : checkAllStream 7 33688088 8 177591014 (A_T7_1 9) [4652155865099,4651888478219,4514986395659,4652155834379,4652130766859,4641435291659,808176979979,4651888447499,4651863379979,4641167904779,807909593099,4514986364939,4514961297419,4504265822219,671007510539,2442361319815,2441960239495,2270832636295,2442428166535,2457401831815,4647835152775,2442027086215,2457000751495,4647434072455,2270899483015,2285873148295,4476306469255,2442428350855,2457402016135,4647835337095,2457443795335,4647877116295,4652155865101,4652155306375,2442027270535,2457000935815,4647434256775,2457042715015,4647476035975,4651754226055,2270899667335,2285873332615,4476306653575,2285915111815,4476348432775,4480626622855] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_8_8 : checkAllStream 7 33688088 8 179656365 (A_T7_1 9) [4652155865103,2457410930703,2444576360463,840515555343,4134737584143,4134202810383,3928849686543,2457409886223,4134186098703,3928832974863,2444575315983,2444040542223,3920276594703,840514510863,839979737103,634626613263,4652155865105,4134738628625,4651888478225,4130460438545,4514986395665,840515555345,4652139153425,4643582773265,1357932791825,4651871766545,4130427015185,4514969683985,840498843665,4643315386385,4506413303825,831942463505,1357665404945,1220763322385,4134737584145,4651886389265,4130459394065,4514984306705,840514510865,4134202810385,3928849686545,4129924620305,4514182146065,839979737105,3924571496465,634626613265,4651869677585,4130425970705,4514967595025,840497799185,4129891196945,4514165434385,839963025425,3924538073105,634609901585,4643313297425,4506411214865,831941419025,4505609054225,831406645265,626053521425,1357663315985,1220761233425,1219959072785,4652155865107,840515555347] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_0 : checkAllStream 7 33688088 9 45267372323 (A_T7_1 10) [101634820,83816993064961,67801862,83816993064963,34548904,13441791313921,48694377461761,235351202,201789058,48426991564801,168971906,135285922,302403234,27259121111043] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_1 : checkAllStream 7 33688088 9 45265275245 (A_T7_1 10) [48694376403841,73240743646081,48694377448321,73240744690561,34803398,235590242,201912418,104009408,103624928,103731968,302279214,103748288,103731968,268724268] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_2 : checkAllStream 7 33688088 9 45270452589 (A_T7_1 10) [316942944,316942944,316843584,316843584,316959264,316959264,34803398,103624928,104009408,103731968,103748288,103624928,104009408,103624928,235562034,104009408,317350944,317350944,103731968,103624928,103748288,104009408,83816993064965] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_3 : checkAllStream 7 33688088 9 45272550694 (A_T7_1 10) [172565006,172896896,173158016,172565006,172896896,173158016,70169216,34778756,70430336,70169216,70422026,70430336,170468366,170807936,171069056,69806606,235319874,70169216,70430336,170468366,170807936,171069056,69806606,70169216,70430336] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_4 : checkAllStream 7 33688088 9 45274649118 (A_T7_1 10) [34663588] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_5 : checkAllStream 7 33688088 9 45278845481 (A_T7_1 10) [174403104,245527104,245527104,241349184,174256704,174272064,174272064,241349184,174256704,174272064] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_6 : checkAllStream 7 33688088 9 45280943672 (A_T7_1 10) [106049184,106049184,106049184,103960224,70413984,70430304,70445664,70445664,103960224,70413984,70430304,70445664,70445664,103960224,70413984,70430304,70445664,70445664,174338784,174338784,174338784,172372704,105525984,105788064,106049184,172372704,105525984,105788064,106049184,172372704,105525984,105788064,106049184,170283744,103437024,103699104,103960224,69890784,70152864,70413984,70169184,70430304,34794084,70445664,170283744,103437024,103699104,103960224,69890784,70152864,70413984,70169184,70430304,70445664,170283744,103437024,103699104,103960224,69890784,70152864,70413984,70169184,70430304,70445664] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_7 : checkAllStream 7 33688088 9 45811585699 (A_T7_1 10) [83816993064967,83816993064969,83748542023689,48701608888329,83812714874889,81622281553929,83744263833609,81553830512649,48697330698249,46506897377289] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_8 : checkAllStream 7 33688088 9 45811585675 (A_T7_1 10) [83816993064971,82721776404491,83748542023691,83816993064973,48701608888331,82653325363211,47606392227851,81609412515853,81609412515851,81540961474571,46494028339211,83816993064975,83748542023695,48701608888335,80514195855375,80445744814095,45398811678735,81609395804171,81540944762891,46494011627531,83816976353295,80514179143695,83748525312015,80445728102415,48701592176655,45398794967055] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_9_9 : checkAllStream 7 33688088 9 45813683885 (A_T7_1 10) [83816993064977,81622248130577,81609413560337,80522769991697,81622280509457,81621745735697,81416392611857,11322526341137,81622247086097,81621712312337,81416359188497,11322492917777,81609412515857,81608877742097,81403524618257,11309658347537,80522768947217,80522234173457,80316881049617,10223014778897,83816993064979,83816993064981,83816725678099,82713220024341,83679823595539,80522769991701,31109423892499,83816976353299,83808419973139,80522769991699,83816708966419,82713169889301,83679806883859,80522753280021,31109407180819,83808152586259,83671250503699,80514196899861,31100850800659,80522502604819,80385600522259,27815200819219,82721775360021,83816723589139,82713218979861,83679821506579,80522768947221,13517236807699,82721240586261,82515887462421,12422021191701,82712684206101,83679019345939,80522234173461,13516702033939,82507331082261,80316881049621,13311348910099,12413464811541,10223014778901,83816706877459,82713168844821,83679804794899,80522752235541,13517220096019,82712634071061,83679002634259,80522217461781,13516685322259,82507280947221,80316864337941,13311332198419,12413414676501,10222998067221,83808150497299,83671248414739,80514195855381,13508663715859,83670446254099,80513661081621,13508128942099,80308307957781,13302775818259,10214441687061,80522500515859,80385598433299,10223013734419,80384796272659,10222478960659,10017125836819,83816993064983,83816993064985] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_0 : checkAllStream 7 33688088 10 23133273891413 (A_T7_1 11) [34681990,34933894,34942086,135222018,268758146,34933894,101405378,201633890] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_1 : checkAllStream 7 33688088 10 5609538855445 (A_T7_1 11) [68357834,336097476,302542500,135343714,101526146,34400902,268758146,201673314,235211394,168111202] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_2 : checkAllStream 7 33688088 10 23202658134701 (A_T7_1 11) [316820096,316820096,208680096,208941216,316836416,316836416,208680096,208941216,139523360,139416320,139539680,139800800,316975136,170816192,171077312,316975136,208712736,208973856,170840672,171101792,317236256,170816192,171077312,317236256,208712736,208973856,170840672,171101792,170816192,171077312,139523360,139539680,170840672,171101792,170816192,171077312,139416320,139800800,170840672,171101792,208941216,68497640,139416320,139800800,139539680,139800800,208941216,139416320,269256276,139800800,171077312,170840672,102019116,170840672,171101792,34786922,171101792,208973856,171101792,171077312,208973856,171101792,139539680,235447346,139800800] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_3 : checkAllStream 7 33688088 10 23409896739358 (A_T7_1 11) [34663588] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_4 : checkAllStream 7 33688088 10 23409896724053 (A_T7_1 11) [68357834,1491191876618241,1473668410050561,1210816411535361,1193292944967681,34803334,1491187331010561,1473663864442881,1210811865927681,1193288399360001,317350944,317350944,317350944,317350944] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_5 : checkAllStream 7 33688088 10 23409895724181 (A_T7_1 11) [175255168,175255168,175255168,34802310,34910312,135050338,135049314,353141792,34943144,353141792,175018528,34943080,68497644,1491191876618243,1210816411535363,1491191609231363,235587154,1210816144148483] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_6 : checkAllStream 7 33688088 10 23410165207189 (A_T7_1 11) [174994048,175255168,174994048,175255168,174994048,175255168,34910312,34910312,34909288,34647144,34647144,34909288,34647144,137130144,137391264,137391264,175018528,175018528,175018528,137146464,137407584,137407584,137130144,137391264,137391264,175279648,175279648,175279648,137146464,137407584,137407584,281559572,137670764,137669744,137407604,137654444,137653424,137391284] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_7 : checkAllStream 7 33688088 10 23409895720086 (A_T7_1 11) [135573612,68497644,201879780,68080386,34296580,34247428,1491191876618245,1158031241584645,34943144,135032994,1456067384483845,1175691919400965] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_8 : checkAllStream 7 33688088 10 23410433675939 (A_T7_1 11) [210063392,281187392,281187392,281187392,277009472,209916992,209932352,277009472,209916992,209932352,277009472,209916992,209932352] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_9 : checkAllStream 7 33688088 10 23410433675915 (A_T7_1 11) [139750416,139751436,139751436,139750416,139750416,139751436,139751436,139751436,139751436,281551892,281364512,281364512,281364512,352634912,352634912,352634912,348456992,348456992,348456992,281364512,281364512,281364512,281625632,281625632,281625632,352896032,348718112,281625632,352896032,348718112,281625632,352896032,348718112,281625632,139488276,139750416,68448396,139751436,139488276,139750416,139488276,1491191876618247,139750416,139751436,139751436] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_10_10 : checkAllStream 7 33688088 10 23410433675875 (A_T7_1 11) [281187392,281187392,277009472,209916992,209932352,209932352,277009472,209916992,209932352,281318432,210063392,277140512,210048032,210063392,281318432,277140512,210048032,210063392,282362912,278184992,211092512,211092512,282362912,278184992,211092512,211092512,282362912,278184992,211092512,211092512,282362912,278184992,211092512,211092512] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_0_0 : checkSubtree 7 33688088 10 23410702144230 0 0 0 (A_T7_1 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_1_1 : checkSubtree 7 33688088 10 23410702144230 1 0 0 (A_T7_1 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_2_2 : checkSubtree 7 33688088 10 23410702144230 2 0 0 (A_T7_1 11) [139735232,139735232,139735232,139735232,137646272,70553792,70570112,70585472,70585472,137646272,70553792,70570112,70585472,70585472,137646272,70553792,70570112,70585472,70585472,137646272,70553792,70570112,70585472,70585472] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_3_3 : checkSubtree 7 33688088 10 23410702144230 3 0 0 (A_T7_1 11) [209990912,209990912,209990912,209990912,206058752,139735232,139212032,139735232,139474112,139735232,139735232,206058752,139212032,139735232,139474112,139735232,139735232,206058752,139212032,139474112,139735232,139735232,206058752,139212032,139474112,139735232,203969792,137646272,137123072,137646272,137385152,137646272,137646272,70553792,70030592,70553792,70292672,70553792,70553792,70570112,70585472,70585472,70570112,70308992,70570112,70570112,70585472,70585472,70585472,70585472,70585472,203969792,137123072,137646272,137385152,137646272,137646272,70030592,70553792,70292672,70553792,70553792,70570112,70308992,70570112,70570112,70585472,70585472,70585472,70585472,70585472,203969792,137123072,137385152,137646272,137646272,70030592,70292672,70553792,70553792,70308992,70570112,70570112,70585472,70585472,70585472,203969792,137123072,137385152,137646272,70030592,70292672,70553792,70308992,70570112,70585472] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_4_4 : checkSubtree 7 33688088 10 23410702144230 4 0 0 (A_T7_1 11) [70545548,70545608,69685448,69670088,70561932,70578316,70594700,70561992,69947592,69932232,70578376,70209736,70194376,70594760,70471880,70456520,137654468,136794308,136778948,203903108,203887748,270980228,137670852,137056452,137041092,204165252,204149892,271242372,137687236,137318596,137303236,204427396,204412036,271504516,137703620,137580740,137565380,204689540,204674180,271766660,270587012,203494532,203509892,136385732,136401092,137629892,69276872,69292232,70521032,34933892,70520972,270587012,203494532,203509892,136385732,136401092,137629892,69276872,69292232,70521032,70520972,270587012,203494532,203509892,136385732,136401092,137629892,69276872,69292232,70521032,70520972,270587012,203494532,203509892,136385732,136401092,137629892,69276872,69292232,70521032,70520972] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_11_5_5 : checkSubtree 7 33688088 10 23410702144230 5 683 0 (A_T7_1 11) [] = true := by decide +kernel
private theorem v_T7_1_10_11 : validForS 7 33688088 10 23410702144230 (A_T7_1 11) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_3_3
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_4_4
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23410702144230).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 683 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_11_5_5
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_0_0 : checkSubtree 7 33688088 10 23479155250861 0 0 0 (A_T7_1 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_1_1 : checkSubtree 7 33688088 10 23479155250861 1 0 0 (A_T7_1 11) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_2_2 : checkSubtree 7 33688088 10 23479155250861 2 0 0 (A_T7_1 11) [1491191876618249,1491191859906569,1491183303526409,1355438840975369,366395793213449,1358733063004169,1358732528230409,1358527175106569,1420892121405449,1491191858862089,1358732511518729,1358527158394889,1420892104693769,1491183302481929,1491182767708169,1358518602014729,1420883548313609,1355438839930889,1355438305157129,1355232952033289,1285139085762569,233936979599369,233936444825609,233731091701769,296096038000649] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_3_3 : checkSubtree 7 33688088 10 23479155250861 3 0 0 (A_T7_1 11) [1491191876618251,1358733064048651,1491191609231371,1358728785858571,1491054707148811,1355438840975371,1438484307445771,515411957288971,1491191859906571,1491183303526411,1487897653544971,366395793213451,1491191592519691,1358728752435211,1491054690437131,1355438824263691,1438484290734091,233936963932171,1491183036139531,1491046134056971,1355430267883531,1438475734353931,233928407552011,1487897386158091,1487760484075531,1435190084372491,511018222653451,366395525826571,366258623744011,313688224040971,1358733063004171,1491191607142411,1358728784814091,1491054705059851,1355438839930891,1420892120360971,233936979599371,1358732528230411,1358527175106571,1288433308835851,1358728250040331,1491053902899211,1355438305157131,1420891585587211,515411421470731,1358522896916491,1355232952033291,1420686232463371,515206068346891,1288429030645771,1285139085762571,445112202076171,1491191590430731,1358728751390731,1491054688348171,1355438823219211,1420892103649291,233936962887691,1358728216616971,1491053886187531,1355438288445451,1420891568875531,233936428113931,1358522863493131,1355232935321611,1420686215751691,233731074990091,1288428997222411,1285139069050891,163637208719371,1491183034050571,1491046131968011,1355430266839051,1420883547269131,233928406507531,1491045329807371,1355429732065291,1420883012495371,233927871733771,1355224378941451,1420677659371531,233722518609931,1285130512670731,163628652339211,1487897384069131,1487760481986571,1417597897287691,511018221608971,1487759679825931,1417597362513931,511017686835211,1417392009390091,510812333711371,440718467440651,366395523737611,366258621655051,296096036956171,366257819494411,296095502182411,295890149058571] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_4_4 : checkSubtree 7 33688088 10 23479155250861 4 1 0 (A_T7_1 11) [1208625978212487,1208613143642247,926051523428487,645676058345607,1208625710825607,1208488808743047,1155918409040007,1208612876255367,926051256041607,645675790958727,1208475974172807,1155905574469767,925914353959047,645538888876167,873343954256007,592968489173127,1490088053440647,1207526449938567,645676008210567,1207509337178247,645658895450247,643477035221127,1490087786053767,1207526182551687,645675740823687,1489950883971207,1437380484268167,1207389280469127,645538838741127,1154818880766087,592968439038087,1207509069791367,645658628063367,1207372167708807,645521725980807,1154801768005767,592951326277767,643476767834247,643339865751687,590769466048647] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_4_5 : checkSubtree 7 33688088 10 23479155250861 4 0 1 (A_T7_1 11) [1341209327972487,1358595892457607,1306025492754567,1341205049782407,1339014616461447,497888221212807,1358591614267527,1306021214564487,1356401180946567,515274785697927,1303830781243527,462704385994887,1358595090296967,1306024690593927,1305750886428807,1358590812106887,1306020412403847,1356400378785927,515273983537287,1303829979082887,462703583834247,1305746608238727,1303556174917767,462429779669127,1490087783442567,1207526179940487,645675738212487,1489950881360007,1437380481656967,1207389277857927,645538836129927,1154818878154887,592968436426887,1358590770327687,1306020370624647,1356400337006727,515273941758087,1303829937303687,462703542055047,1305746566459527,1303556133138567,462429737889927,1207509067180167,645658625452167,1207372165097607,645521723369607,1154801765394567,592951323666567,1207371229243527,645520787515527,1154800829540487,592950387812487,1303541159473287,462414764224647,643476765223047,643339863140487,590769463437447,643338927286407,590768527583367,590460497897607] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_10_12_5_6 : checkSubtree 7 33688088 10 23479155250861 5 0 0 (A_T7_1 11) [1491191876618253,1358733064048653] = true := by decide +kernel
private theorem v_T7_1_10_12 : validForS 7 33688088 10 23479155250861 (A_T7_1 11) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 5 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 10, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 10, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_0_0
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_1_1
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_2_2
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_3_3
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_4_4
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_4_5
  · have hme : (List.range 10).foldr (fun u acc => if popcount 10 ((adjsOf 10 23479155250861).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_10_12_5_6
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_0 : checkAllStream 7 33688088 11 23948473940658469 (A_T7_1 12) [102052076,35081926,34246342,34246342,34925736,68497576,68382888,68497576,26260989827155969] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_1 : checkAllStream 7 33688088 11 23948506021826925 (A_T7_1 12) [135606444,102191886,135345316,169266834,235606566,35081936,68637386,34436326,101930754,68637384,168744580,236391026,206214978,338106052,68496552,68496552,68604584,135343268,237688582,139244832,135606348,68637322,168769156,271011520,202065968,271011520,34959590,34435302,101914338,34435302,102052066,34411750,173184704,169266770,271011520,103749440,34958448,103749440,102191662,235615842,103749440,201626882,68512936,135320740] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_2 : checkAllStream 7 33688088 11 23930982554997048 (A_T7_1 12) [67852070,34543204,34433636,34400868,34281190,34526884] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_3 : checkAllStream 7 33688088 11 23983967557701781 (A_T7_1 12) [174994048,175255168,175255168,174994048,175255168,175255168,174994048,175255168,175255168,34910312,34910312,34910312,34909288,34647144,34909288,34647144,34909288,34647144,137130144,137391264,137391264,175018528,175018528,175018528,137146464,137407584,137407584,137130144,137391264,137391264,175279648,175279648,175279648,137146464,137407584,137407584,137130144,137391264,137391264,175279648,175279648,175279648,137146464,137407584,137407584,281559572,137670764,137669744,137407604,175542830,137670764,137669744,137407604,175541810,137670764,137669744,137407604,175279670,137670764,137669744,137407604,137654444,137654444,137654444,137654444,137653424,137653424,137653424,137653424,137391284,137391284,137391284,137391284,102142506,34910312,102142506,34910312,102141482,101879338,101879338,102141482,34910312,101879338,34909288,102142506,34909288,34647144,34647144,34647144,102141482,34909288,34647144,101879338,175518350,137670764,137669744,137407604,137654444,137653424,137391284,175517330,137670764,137669744,137407604,137654444,137653424,137391284,175255190,137670764,137669744,137407604,137654444,137653424,137391284] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_4 : checkAllStream 7 33688088 11 24019152198259363 (A_T7_1 12) [210063392,281187392,312669792,245577312,245592672,277009472,209916992,209932352,277009472,209916992,209932352,277009472,209916992,209932352,277009472,209916992,209932352] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_11_5 : checkAllStream 7 33688088 11 24019152198259339 (A_T7_1 12) [139750416,139751436,139751436,139750416,139750416,139750416,139751436,139751436,139751436,139751436,139751436,139751436,245854752,281364512,312931872,245839392,245854752,318154272,313976352,246883872,246883872,348456992,313976352,246883872,246883872,281364512,313976352,246883872,246883872,281625632,312931872,245839392,245854752,318154272,348718112,281625632,313976352,313976352,313976352,246883872,246883872,246883872,246883872,246883872,246883872,139750416,139488276,139750416,139750416,139750416,139751436,139751436,139751436,139751436,139751436,139751436,139751436,139488276,139750416,139750416,139750416,139488276,245592672,139488276,139750416,139750416,139750416,139751436,139751436,139751436,139751436,139751436,139751436,139751436,139751436,139751436] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_0_0 : checkSubtree 7 33688088 11 24019220919834285 0 0 0 (A_T7_1 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_1_1 : checkSubtree 7 33688088 11 24019220919834285 1 0 0 (A_T7_1 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_2_2 : checkSubtree 7 33688088 11 24019220919834285 2 0 0 (A_T7_1 12) [175518432,175518432,175518432,175518432,175518432,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_3_3 : checkSubtree 7 33688088 11 24019220919834285 3 0 0 (A_T7_1 12) [245774112,175518432,241841952,175518432,174995232,175518432,175257312,175518432,175518432,245774112,245774112,245774112,245774112,241841952,175518432,174995232,175518432,175257312,175518432,175518432,241841952,174995232,175518432,175257312,175518432,175518432,241841952,174995232,175257312,175518432,175518432,241841952,174995232,175257312,175518432,171340512,237664032,171340512,170817312,171340512,171079392,171340512,171340512,104248032,104264352,104279712,104279712,104248032,103724832,104248032,103986912,104248032,104248032,104264352,104264352,104003232,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,237664032,171340512,170817312,171340512,171079392,171340512,171340512,104248032,103724832,104248032,103986912,104248032,104248032,104264352,104264352,104003232,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,237664032,170817312,171340512,171079392,171340512,171340512,103724832,104248032,103986912,104248032,104248032,104264352,104003232,104264352,104264352,104279712,104279712,104279712,104279712,104279712,237664032,170817312,171079392,171340512,171340512,103724832,103986912,104248032,104248032,104003232,104264352,104264352,104279712,104279712,104279712,237664032,170817312,171079392,171340512,103724832,103986912,104248032,104003232,104264352,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_4_4 : checkSubtree 7 33688088 11 24019220919834285 4 1 0 (A_T7_1 12) [245774112,104223406,245774112,104223466,245774112,103117546,245774112,103102186,241841952,174995232,175257312,175518432,241841952,171332326,241841952,170226406,241841952,170211046,174995232,175257312,175518432,174995232,237335206,174995232,237319846,175257312,175518432,175257312,304412326,175518432,104239790,245774112,104239850,245774112,103379690,245774112,103364330,104256174,104272558,104288942,104256234,245774112,103641834,245774112,103626474,104272618,103903978,245774112,103888618,104289002,104166122,104150762,241841952,171348710,241841952,170488550,241841952,170473190,174995232,175257312,175518432,174995232,237597350,174995232,237581990,175257312,175518432,175257312,304674470,175518432,171365094,241841952,170750694,241841952,170735334,174995232,237859494,174995232,237844134,175257312,175518432,175257312,304936614,175518432,171381478,171012838,241841952,170997478,238121638,174995232,238106278,175257312,305198758,175518432,171397862,171274982,171259622,238383782,238368422,305460902] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_4_5 : checkSubtree 7 33688088 11 24019220919834285 4 2 1 (A_T7_1 12) [237664032,170817312,171079392,171340512,237664032,304150182,237664032,237057702,237664032,237073062,170817312,171079392,171340512,170817312,169948902,170817312,169964262,171079392,171340512,171079392,171315942,171340512,103724832,103986912,104248032,104003232,104264352,104279712,103724832,103986912,104248032,103724832,102840042,103724832,102855402,103986912,104248032,103986912,104207082,104248032,104003232,104264352,104003232,104264352,104003232,104207022,104264352,104279712,104279712,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_4_6 : checkSubtree 7 33688088 11 24019220919834285 4 0 3 (A_T7_1 12) [237664032,304150182,237664032,237057702,237664032,237073062,170817312,171079392,171340512,170817312,169948902,170817312,169964262,171079392,171340512,171079392,171315942,171340512,103724832,103986912,104248032,103724832,102840042,103724832,102855402,103986912,104248032,103986912,104207082,104248032,104003232,104264352,104003232,104264352,104003232,104207022,104264352,104279712,104279712,104279712,304150182,237664032,237057702,237664032,237073062,170817312,169948902,170817312,169964262,171079392,171340512,171079392,171315942,171340512,103724832,102840042,103724832,102855402,103986912,104248032,103986912,104207082,104248032,104003232,104264352,104003232,104207022,104264352,104279712,104279712,304150182,237057702,237664032,237073062,169948902,170817312,169964262,171079392,171315942,171340512,102840042,103724832,102855402,103986912,104207082,104248032,104003232,104207022,104264352,104279712,304150182,237057702,237073062,169948902,169964262,171315942,102840042,102855402,104207082,104207022] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_5_7 : checkSubtree 7 33688088 11 24019220919834285 5 1 0 (A_T7_1 12) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_5_8 : checkSubtree 7 33688088 11 24019220919834285 5 0 1 (A_T7_1 12) [35073702] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_11_6_6_9 : checkSubtree 7 33688088 11 24019220919834285 6 1365 0 (A_T7_1 12) [26260989827155971] = true := by decide +kernel
private theorem v_T7_1_11_6 : validForS 7 33688088 11 24019220919834285 (A_T7_1 12) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 11, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 11, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_0_0
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_1_1
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_2_2
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_3_3
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_4_4
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_4_5
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_4_6
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_5_7
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_5_8
  · have hme : (List.range 11).foldr (fun u acc => if popcount 11 ((adjsOf 11 24019220919834285).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 1365 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_11_6_6_9
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem c_T7_1_12_0 : checkAllStream 7 33688088 12 12165389356333408813 (A_T7_1 13) [67942760,34665766,34663590,34803402,135746318,102185292,102324010,102191818,68776168,67989736,68727016,67940584,102191818,68753098,68652746,68619978,135485188,102185292,68736776,102324010,67942760,67942760,67819272,135870180,68728552,68728552,135746318,34796812,34935530,34803402,34942118,34679974,34925734,34663590,102331682,102331682,34665766,34665766,102191810,34935494,34542278,102068898,34927270,34927270,68619978,34688714,34803402,34803402,102067362,68753098,34657446,68652746,34663590,34663590,34663590,102313122,34525862,34663590,135606500,67967208,34796812,67940584,34803402,34935530,34688714,201674850,135606500,67835624,67940584,168111714] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_0_0 : checkSubtree 7 33688088 12 49203327151805650605 0 0 0 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_1_1 : checkSubtree 7 33688088 12 49203327151805650605 1 0 0 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_2_2 : checkSubtree 7 33688088 12 49203327151805650605 2 0 0 (A_T7_1 13) [175518432,207131904,140039424,140055744,140071104,140071104,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712,171340512,104248032,104264352,104279712,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_3_3 : checkSubtree 7 33688088 12 49203327151805650605 3 0 0 (A_T7_1 13) [211309824,175518432,241841952,175518432,174995232,175518432,175257312,175518432,175518432,175518432,207131904,140039424,140055744,140071104,140071104,207131904,273455424,207131904,206608704,207131904,206870784,207131904,207131904,140039424,140039424,139516224,140039424,139778304,140039424,140039424,140055744,140055744,140055744,139794624,140055744,140055744,140071104,140071104,140071104,140071104,140071104,140071104,140071104,140071104,140071104,171340512,237664032,171340512,170817312,171340512,171079392,171340512,171340512,171340512,104248032,104264352,104279712,104279712,104248032,103724832,104248032,103986912,104248032,104248032,104248032,104264352,104264352,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,237664032,171340512,170817312,171340512,171079392,171340512,171340512,171340512,104248032,103724832,104248032,103986912,104248032,104248032,104248032,104264352,104264352,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,237664032,170817312,171340512,171079392,171340512,171340512,171340512,103724832,104248032,103986912,104248032,104248032,104248032,104264352,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,237664032,170817312,171079392,171340512,171340512,171340512,103724832,103986912,104248032,104248032,104248032,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,237664032,170817312,171079392,171340512,171340512,103724832,103986912,104248032,104248032,104003232,104264352,104264352,104279712,104279712,104279712,237664032,170817312,171079392,171340512,103724832,103986912,104248032,104003232,104264352,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_4_4 : checkSubtree 7 33688088 12 49203327151805650605 4 1 0 (A_T7_1 13) [245774112,104223406,277633344,104223466,210786624,103117546,211048704,103102186,211309824,241841952,139998416,174995232,139998476,175257312,138646796,175518432,138631436,241841952,171332326,241841952,170226406,241841952,170211046,241841952,174995232,207107336,175257312,205755656,175518432,205740296,174995232,237335206,174995232,237319846,174995232,175257312,272864456,175518432,272849096,175257312,304412326,175257312,175518432,339941576,175518432,104239790,273455424,104239850,206608704,103379690,206870784,103364330,207131904,104256174,104272558,104288942,104305326,104256234,139516224,103641834,139778304,103626474,140039424,104272618,103903978,139794624,103888618,140055744,104289002,104166122,104150762,140071104,104305386,104428266,104412906,273455424,171348710,206608704,170488550,206870784,170473190,207131904,273455424,339810504,273455424,272718024,273455424,272733384,206608704,237597350,206870784,237581990,207131904,206608704,205609224,206608704,205624584,206870784,304674470,207131904,206870784,207099144,207131904,171365094,139516224,170750694,139778304,170735334,140039424,139516224,237859494,139778304,237844134,140039424,139516224,138500364,139516224,138515724,139778304,304936614,140039424,139778304,139990284,140039424,171381478,171012838,139794624,170997478,140055744,238121638,139794624,238106278,140055744,139794624,305198758,140055744,139794624,139990224,140055744,171397862,171274982,171259622,140071104,238383782,238368422,140071104,305460902,140071104,140071104,171414246,171537126,171521766,238645926,238630566,305723046] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_4_5 : checkSubtree 7 33688088 12 49203327151805650605 4 2 1 (A_T7_1 13) [237664032,171340512,170817312,171340512,171079392,171340512,171340512,171340512,237664032,304150182,237664032,237057702,237664032,237073062,237664032,170817312,171340512,171079392,171340512,171340512,171340512,170817312,169948902,170817312,169964262,170817312,171079392,171340512,171340512,171340512,171079392,171315942,171079392,171340512,171340512,171340512,104248032,103724832,104248032,103986912,104248032,104248032,104248032,104264352,104279712,104279712,104264352,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,103724832,104248032,103986912,104248032,104248032,104248032,103724832,102840042,103724832,102855402,103724832,103986912,104248032,104248032,104248032,103986912,104207082,103986912,104248032,104248032,104248032,104264352,104003232,104264352,104264352,104264352,104003232,104264352,104264352,104264352,104003232,104207022,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_4_6 : checkSubtree 7 33688088 12 49203327151805650605 4 4 3 (A_T7_1 13) [237664032,304150182,237664032,237057702,237664032,237073062,237664032,170817312,171340512,171079392,171340512,171340512,171340512,170817312,169948902,170817312,169964262,170817312,171079392,171340512,171340512,171340512,171079392,171315942,171079392,171340512,171340512,171340512,304150182,237664032,237057702,237664032,237073062,237664032,170817312,169948902,170817312,169964262,170817312,171079392,171340512,171340512,171340512,171079392,171315942,171079392,171340512,171340512,171340512,304150182,237057702,237664032,237073062,237664032,169948902,170817312,169964262,170817312,171079392,171315942,171079392,171340512,171340512,171340512,304150182,237057702,237073062,237664032,169948902,169964262,170817312,171315942,171079392,171340512,304150182,237057702,237073062,169948902,169964262,171315942] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_4_7 : checkSubtree 7 33688088 12 49203327151805650605 4 0 7 (A_T7_1 13) [103724832,104248032,103986912,104248032,104248032,104248032,103724832,102840042,103724832,102855402,103724832,103986912,104248032,104248032,104248032,103986912,104207082,103986912,104248032,104248032,104248032,104264352,104003232,104264352,104264352,104264352,104003232,104264352,104264352,104264352,104003232,104207022,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,103724832,102840042,103724832,102855402,103724832,103986912,104248032,104248032,104248032,103986912,104207082,103986912,104248032,104248032,104248032,104003232,104264352,104264352,104264352,104003232,104207022,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,104279712,102840042,103724832,102855402,103724832,103986912,104207082,103986912,104248032,104248032,104248032,104003232,104207022,104003232,104264352,104264352,104264352,104279712,104279712,104279712,104279712,102840042,102855402,103724832,104207082,103986912,104248032,104207022,104003232,104264352,104279712,102840042,102855402,104207082,104207022] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_5_8 : checkSubtree 7 33688088 12 49203327151805650605 5 3 0 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_5_9 : checkSubtree 7 33688088 12 49203327151805650605 5 1 2 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_5_10 : checkSubtree 7 33688088 12 49203327151805650605 5 2 1 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_5_11 : checkSubtree 7 33688088 12 49203327151805650605 5 4 3 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_5_12 : checkSubtree 7 33688088 12 49203327151805650605 5 0 7 (A_T7_1 13) [] = true := by decide +kernel
set_option maxRecDepth 64000 in set_option maxHeartbeats 16000000 in
private theorem s_T7_1_12_1_6_13 : checkSubtree 7 33688088 12 49203327151805650605 6 0 0 (A_T7_1 13) [68767944,35073702] = true := by decide +kernel
private theorem v_T7_1_12_1 : validForS 7 33688088 12 49203327151805650605 (A_T7_1 13) := by
  apply validForS_of_by_r
  intro r hr s hs_ge hpop hdom hdeg hmtf hsg hsi
  have hr' : r ≤ 6 := le_trans hr (by decide)
  have hfg : ∀ i ≥ 12, (0 : ℕ).testBit i = false := by simp
  have hfi : ∀ x < 12, (0 : ℕ).testBit x = true → s.testBit x = false := by simp
  interval_cases r
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 0 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_0_0
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 1 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_1_1
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 2 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_2_2
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 3 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_3_3
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 4 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_4_4
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_4_5
      · refine split_bit_val 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_4_6
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_4_7
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 5 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    refine split_bit_val 0 (by decide) (by decide : 0 ||| (1 <<< 0) = 1) (by decide : 0 ||| (1 <<< 0) = 1) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
    · refine split_bit_val 1 (by decide) (by decide : 1 ||| (1 <<< 1) = 3) (by decide : 0 ||| (1 <<< 1) = 2) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_5_8
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_5_9
    · refine split_bit_val 1 (by decide) (by decide : 0 ||| (1 <<< 1) = 2) (by decide : 1 ||| (1 <<< 1) = 3) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
      · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_5_10
      · refine split_bit_val 2 (by decide) (by decide : 0 ||| (1 <<< 2) = 4) (by decide : 3 ||| (1 <<< 2) = 7) hsg hfg hsi hfi (fun hsg hsi => ?_) (fun hfg hfi => ?_)
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_5_11
        · exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_5_12
  · have hme : (List.range 12).foldr (fun u acc => if popcount 12 ((adjsOf 12 49203327151805650605).getD u 0) < 6 then acc ||| (1 <<< u) else acc) 0 = 0 := by decide
    rw [hme] at hsg hsi
    exact checkSubtree_sound hs_ge hsg hfg hpop hsi hfi hdom hdeg hmtf s_T7_1_12_1_6_13

private theorem template_T7_1 (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) :
    ∃ f : Fin 7 ↪ Fin 13, ∀ i j : Fin 7, i ≠ j → (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  apply mindeg_covers 7 13 33688088 A_T7_1 (by decide) (by decide) ?_ C ht
  intro k hk
  interval_cases k
  · intro p hp
    change p ∈ ([0] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_1_0_0
  · intro p hp
    change p ∈ ([0] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_1_1_0
  · intro p hp
    change p ∈ ([1] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_1_2_0
  · intro p hp
    change p ∈ ([5] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact checkAllStream_sound c_T7_1_3_0
  · intro p hp
    change p ∈ ([38,45] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact checkAllStream_sound c_T7_1_4_0
    · exact checkAllStream_sound c_T7_1_4_1
  · intro p hp
    change p ∈ ([568,675,685] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_5_0
    · exact checkAllStream_sound c_T7_1_5_1
    · exact checkAllStream_sound c_T7_1_5_2
  · intro p hp
    change p ∈ ([17344,21077,21222,22189] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_6_0
    · exact checkAllStream_sound c_T7_1_6_1
    · exact checkAllStream_sound c_T7_1_6_2
    · exact checkAllStream_sound c_T7_1_6_3
  · intro p hp
    change p ∈ ([1080320,1330470,1362214,1334840,1397411,1398445] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_7_0
    · exact checkAllStream_sound c_T7_1_7_1
    · exact checkAllStream_sound c_T7_1_7_2
    · exact checkAllStream_sound c_T7_1_7_3
    · exact checkAllStream_sound c_T7_1_7_4
    · exact checkAllStream_sound c_T7_1_7_5
  · intro p hp
    change p ∈ ([169058872,171123256,169329600,177492510,177477205,177525333,177558179,177591014,179656365] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_8_0
    · exact checkAllStream_sound c_T7_1_8_1
    · exact checkAllStream_sound c_T7_1_8_2
    · exact checkAllStream_sound c_T7_1_8_3
    · exact checkAllStream_sound c_T7_1_8_4
    · exact checkAllStream_sound c_T7_1_8_5
    · exact checkAllStream_sound c_T7_1_8_6
    · exact checkAllStream_sound c_T7_1_8_7
    · exact checkAllStream_sound c_T7_1_8_8
  · intro p hp
    change p ∈ ([45267372323,45265275245,45270452589,45272550694,45274649118,45278845481,45280943672,45811585699,45811585675,45813683885] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_9_0
    · exact checkAllStream_sound c_T7_1_9_1
    · exact checkAllStream_sound c_T7_1_9_2
    · exact checkAllStream_sound c_T7_1_9_3
    · exact checkAllStream_sound c_T7_1_9_4
    · exact checkAllStream_sound c_T7_1_9_5
    · exact checkAllStream_sound c_T7_1_9_6
    · exact checkAllStream_sound c_T7_1_9_7
    · exact checkAllStream_sound c_T7_1_9_8
    · exact checkAllStream_sound c_T7_1_9_9
  · intro p hp
    change p ∈ ([23133273891413,5609538855445,23202658134701,23409896739358,23409896724053,23409895724181,23410165207189,23409895720086,23410433675939,23410433675915,23410433675875,23410702144230,23479155250861] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_10_0
    · exact checkAllStream_sound c_T7_1_10_1
    · exact checkAllStream_sound c_T7_1_10_2
    · exact checkAllStream_sound c_T7_1_10_3
    · exact checkAllStream_sound c_T7_1_10_4
    · exact checkAllStream_sound c_T7_1_10_5
    · exact checkAllStream_sound c_T7_1_10_6
    · exact checkAllStream_sound c_T7_1_10_7
    · exact checkAllStream_sound c_T7_1_10_8
    · exact checkAllStream_sound c_T7_1_10_9
    · exact checkAllStream_sound c_T7_1_10_10
    · exact v_T7_1_10_11
    · exact v_T7_1_10_12
  · intro p hp
    change p ∈ ([23948473940658469,23948506021826925,23930982554997048,23983967557701781,24019152198259363,24019152198259339,24019220919834285] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAllStream_sound c_T7_1_11_0
    · exact checkAllStream_sound c_T7_1_11_1
    · exact checkAllStream_sound c_T7_1_11_2
    · exact checkAllStream_sound c_T7_1_11_3
    · exact checkAllStream_sound c_T7_1_11_4
    · exact checkAllStream_sound c_T7_1_11_5
    · exact v_T7_1_11_6
  · intro p hp
    change p ∈ ([12165389356333408813,49203327151805650605] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact checkAllStream_sound c_T7_1_12_0
    · exact v_T7_1_12_1


theorem seven_connected_cut {V : Type*} {G : SimpleGraph V} (h : G.Connected)
    (b : V → Bool) (h0 : ∃ i, b i = false) (h1 : ∃ i, b i = true) :
    ∃ i j, G.Adj i j ∧ b i ≠ b j := by
  classical
  by_contra! hsame
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have along {i j : V} (w : G.Walk i j) : b i = b j := by
    induction w with
    | nil => rfl
    | cons he _ ih => exact (hsame _ _ he).trans ih
  obtain ⟨w⟩ := h.preconnected u v
  simpa [hu, hv] using along w

/-- Encode the edge set in the triangular positions of the binary expansion. -/
theorem encoding_spec {n : ℕ} (A : SimpleGraph (Fin n)) :
    ∃ x : ℕ, x < 2^n.choose 2 ∧
      (∀ i j : Fin n, i<j → (x.testBit (j.val.choose 2+i.val)=true ↔ A.Adj i j)) ∧
      A.edgeSet.ncard = ((Finset.range (n.choose 2)).filter fun i => x.testBit i).card := by
  let addr (i j : ℕ) := j.choose 2 + i


  have addr_lt_next {i j : ℕ} (h : i < j) : addr i j < (j+1).choose 2 := by
    change j.choose 2 + i < (j+1).choose 2
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    change j.choose 2+i < j+j.choose 2
    omega

  have addr_inj {i j k l : ℕ} (h : i<j) (h' : k<l) (e : addr i j = addr k l) :
      i=k ∧ j=l := by
    have row : j=l := by
      rcases lt_trichotomy j l with hj | hj | hj
      · have x := (addr_lt_next h).trans_le (Nat.choose_le_choose 2 hj)
        unfold addr at e x
        omega
      · exact hj
      · have x := (addr_lt_next h').trans_le (Nat.choose_le_choose 2 hj)
        unfold addr at e x
        omega
    subst l
    exact ⟨Nat.add_left_cancel e,rfl⟩

  let upperEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
    classical exact univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

  let edgeIndices {n} (G : SimpleGraph (Fin n)) : Finset ℕ :=
    (upperEdges G).image (fun p => addr p.1 p.2)

  let encode {n} (G : SimpleGraph (Fin n)) : ℕ :=
    ∑ a ∈ edgeIndices G, 2 ^ a

  have upperEdges_mem {n} {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
      p ∈ upperEdges G ↔ p.1<p.2 ∧ G.Adj p.1 p.2 := by
    classical simp [upperEdges]

  have bit_iff_mem {n} (G : SimpleGraph (Fin n)) (a : ℕ) :
      (encode G).testBit a = true ↔ a ∈ edgeIndices G := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    simp [encode]

  have encode_bit {n} (G : SimpleGraph (Fin n)) {i j : Fin n} (h : i<j) :
      (encode G).testBit (addr i j) = true ↔ G.Adj i j := by
    rw [bit_iff_mem]
    constructor
    · intro hm
      obtain ⟨⟨a,b⟩, hab, eq⟩ := mem_image.mp hm
      obtain ⟨lo, adj⟩ := upperEdges_mem.mp hab
      obtain ⟨e₁,e₂⟩ := addr_inj lo h eq
      rwa [← Fin.ext e₁, ← Fin.ext e₂]
    · intro hij
      exact mem_image.mpr ⟨(i,j), upperEdges_mem.mpr ⟨h,hij⟩, rfl⟩

  have indices_in_range {n} (G : SimpleGraph (Fin n)) : edgeIndices G ⊆ range (n.choose 2) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((addr_lt_next (upperEdges_mem.mp hp).1).trans_le
      (Nat.choose_le_choose 2 p.2.isLt))

  have encode_lt {n} (G : SimpleGraph (Fin n)) : encode G < 2 ^ n.choose 2 := by
    have h : ∀ t : ℕ, (∑ k ∈ range t, 2 ^ k) + 1 = 2 ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ, pow_succ]; omega
    have b := Finset.sum_le_sum_of_subset_of_nonneg (indices_in_range G)
      (f := fun k => (2:ℕ)^k) (fun _ _ _ => Nat.zero_le _)
    change (∑ k ∈ edgeIndices G, 2 ^ k) < _
    have := h (n.choose 2)
    omega

  have edgeIndices_card {n} (G : SimpleGraph (Fin n)) : (edgeIndices G).card = (upperEdges G).card := by
    apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨e₁,e₂⟩ := addr_inj (upperEdges_mem.mp ha).1 (upperEdges_mem.mp hb).1 e
    exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)

  have upperEdges_card {n} (G : SimpleGraph (Fin n)) : (upperEdges G).card = G.edgeSet.ncard := by
    classical
    let f (p : Fin n × Fin n) := s(p.1,p.2)
    have img : (upperEdges G).image f = G.edgeFinset := by
      ext x
      induction x using Sym2.inductionOn with
      | _ a b =>
        constructor
        · intro h
          obtain ⟨p,hp,e⟩ := mem_image.mp h
          rw [← e]
          exact (SimpleGraph.mem_edgeFinset.mpr (upperEdges_mem.mp hp).2)
        · intro h
          have adj : G.Adj a b := by simpa using h
          rcases lt_trichotomy a b with lt|eq|gt
          · exact mem_image.mpr ⟨(a,b), upperEdges_mem.mpr ⟨lt,adj⟩,rfl⟩
          · exact (adj.ne eq).elim
          · exact mem_image.mpr ⟨(b,a), upperEdges_mem.mpr ⟨gt,adj.symm⟩,Sym2.eq_swap⟩
    have inject : Set.InjOn f (upperEdges G : Set _) := by
      rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
      have hab : a < b := (upperEdges_mem.mp ha).1
      have hcd : c < d := (upperEdges_mem.mp hc).1
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact (hab.not_gt hcd).elim
    calc
      _ = ((upperEdges G).image f).card := (card_image_of_injOn inject).symm
      _ = G.edgeFinset.card := congrArg Finset.card img
      _ = G.edgeSet.ncard := by rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

  have encode_count {n} (G : SimpleGraph (Fin n)) :
      G.edgeSet.ncard = ((range (n.choose 2)).filter (fun i => (encode G).testBit i)).card := by
    have eq : (range (n.choose 2)).filter (fun i => (encode G).testBit i) = edgeIndices G := by
      ext i
      simp only [mem_filter, bit_iff_mem]
      exact ⟨And.right, fun h => ⟨indices_in_range G h,h⟩⟩
    rw [eq, edgeIndices_card, upperEdges_card]
  exact ⟨encode A, encode_lt A, fun _ _ h => encode_bit A h, encode_count A⟩

/-- A bitwise cover of the exact-cardinality layer supplies one mask disjoint from any encoded member. -/
theorem covers_spec (k q z : ℕ) (ms : List ℕ) (hz : z<2^k)
    (hq : ((Finset.range k).filter fun i => z.testBit i=true).card=q) :
    let join (w a b : ℕ) := a % 2^w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun k rec mask =>
      let low := rec mask
      join (2^k) low (if mask.testBit k then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q=0 then 1 else 0) (fun k rec q =>
      join (2^k) (rec q) (if q=0 then 0 else rec (q-1)))
    exactSize k q &&& ms.foldr (fun m acc => free k m ||| acc) 0 = exactSize k q →
      ∃ m ∈ ms, ∀ i < k, z.testBit i=true → m.testBit i=false := by
  intro join free exactSize verified
  have join_bit (width a b i : ℕ) :
      (join width a b).testBit i =
        if i < width then a.testBit i else b.testBit (i-width) := by
    by_cases h : i < width <;> simp [join,h,Nat.not_le.mpr, show (width ≤ i) ↔ ¬ i<width by omega]

  have free_zero (m : ℕ) : free 0 m = 1 := rfl
  have free_succ (k m : ℕ) : free (k+1) m =
      join (2^k) (free k m) (if m.testBit k then 0 else free k m) := rfl

  have size_zero (q : ℕ) : exactSize 0 q = (if q=0 then 1 else 0) := rfl
  have size_succ (k q : ℕ) : exactSize (k+1) q =
      join (2^k) (exactSize k q) (if q=0 then 0 else exactSize k (q-1)) := rfl

  let count (k x : ℕ) := ((Finset.range k).filter (fun i => x.testBit i = true)).card

  have count_succ (k x : ℕ) : count (k+1) x = count k x + (if x.testBit k then 1 else 0) := by
    classical
    by_cases h : x.testBit k <;> simp [count,Finset.range_add_one,Finset.filter_insert,h,Finset.mem_filter]

  have count_high (k t : ℕ) : count k (2^k+t) = count k t := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor <;> rintro ⟨hi, bit⟩
    · exact ⟨hi, by rwa [Nat.testBit_two_pow_add_gt hi] at bit⟩
    · exact ⟨hi, by rwa [Nat.testBit_two_pow_add_gt hi]⟩

  have size_correct (k q z : ℕ) (hz : z < 2^k) :
      (exactSize k q).testBit z = true ↔ count k z = q := by
    induction k generalizing q z with
    | zero =>
      have e : z=0 := by simpa using hz
      subst z
      rw [size_zero]
      change ((if q=0 then 1 else 0) : ℕ).testBit 0 = true ↔ 0=q
      cases q <;> simp
    | succ k ih =>
      rw [size_succ,join_bit,count_succ]
      by_cases low : z < 2^k
      · simp only [if_pos low, Nat.testBit_lt_two_pow low, Bool.false_eq_true, if_false, add_zero]
        exact ih _ _ low
      · have span : z < 2^k + 2^k := by simpa only [pow_succ,Nat.mul_two] using hz
        set t := z - 2^k
        have ht : t < 2^k := by dsimp [t]; omega
        have eq : z = 2^k+t := by dsimp [t]; omega
        have bit : z.testBit k = true := by rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ht]; rfl
        rw [if_neg low,bit,if_pos rfl,eq,count_high]
        by_cases hq : q=0
        · simp [hq]
        · rw [if_neg hq,ih _ _ ht]
          omega

  have free_correct (k m z : ℕ) (hz : z < 2^k) :
      (free k m).testBit z = true ↔ ∀ i < k, z.testBit i = true → m.testBit i = false := by
    induction k generalizing z with
    | zero =>
      have e : z=0 := by simpa using hz
      subst z
      rw [free_zero]
      simp
    | succ k ih =>
      rw [free_succ,join_bit]
      by_cases low : z < 2^k
      · rw [if_pos low,ih _ low]
        constructor
        · intro h i hi
          obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
          · exact h i hlt
          · simp [Nat.testBit_lt_two_pow low]
        · exact fun h i hi => h i (Nat.lt_succ_of_lt hi)
      · have span : z < 2^k + 2^k := by simpa only [pow_succ,Nat.mul_two] using hz
        set t := z - 2^k
        have ht : t < 2^k := by dsimp [t]; omega
        have eq : z = 2^k+t := by dsimp [t]; omega
        have bit : z.testBit k = true := by rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ht]; rfl
        rw [if_neg low]
        cases hm : m.testBit k with
        | true => simp only [if_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
                  exact fun h => by simpa [hm] using h k (by omega) bit
        | false =>
          simp only [Bool.false_eq_true,if_false]
          change (free k m).testBit t = true ↔ _
          rw [ih _ ht]
          constructor
          · intro h i hi hz'
            obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
            · exact h i hlt (by simpa only [eq,Nat.testBit_two_pow_add_gt hlt] using hz')
            · exact hm
          · intro h i hi ht'
            exact h i (Nat.lt_succ_of_lt hi) (by simpa only [eq,Nat.testBit_two_pow_add_gt hi] using ht')

  let union (k : ℕ) (ms : List ℕ) := ms.foldr (fun m rest => free k m ||| rest) 0

  have union_correct (k z : ℕ) (ms : List ℕ) (hz : z < 2^k) :
      (union k ms).testBit z = true ↔
        ∃ m ∈ ms, ∀ i < k, z.testBit i = true → m.testBit i = false := by
    induction ms with
    | nil => simp [union]
    | cons h t ih =>
      change (free k h ||| union k t).testBit z = true ↔ _
      simp [Nat.testBit_or, free_correct k h z hz, ih]

  have covers (k q z : ℕ) (ms : List ℕ) (hz : z < 2^k) (hq : count k z=q)
      (verified : exactSize k q &&& union k ms = exactSize k q) :
      ∃ m ∈ ms, ∀ i < k, z.testBit i = true → m.testBit i = false := by
    apply (union_correct k z ms hz).mp
    have bit := (size_correct k q z hz).mpr hq
    have test := congrArg (fun b : ℕ => b.testBit z) verified
    simpa only [Nat.testBit_and,bit,Bool.true_and] using test
  exact covers k q z ms hz hq verified


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem certified_rows (z : ℕ) (bound : z<2^21)
    (size : ((Finset.range 21).filter fun i => z.testBit i=true).card=11) :
    let addr (i j : ℕ) := j.choose 2+i
    let digit (p : ℕ) (i : Fin 7) : Fin 7 :=
      ⟨p / 7^i.val % 7, Nat.mod_lt _ (by decide)⟩
    let templateIndex (i j : Fin 7) := (min i j).val * 7 + (max i j).val
    let rowOK (r : ℕ × ℕ × ℕ) : Bool :=
      let (t,p,d) := r
      if t=0 then
        decide ((∃ i : Fin 7, p.testBit i=false) ∧ (∃ j : Fin 7, p.testBit j=true) ∧
          ∀ i j : Fin 7, i<j → p.testBit i ≠ p.testBit j → d.testBit (addr i j)=true)
      else
        decide ((t=8757838336 ∨ t=33688088) ∧
          (∀ i j : Fin 7, i<j → digit p i ≠ digit p j) ∧
          ∀ i j : Fin 7, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
            d.testBit (addr i j)=true)
    ∃ r : ℕ × ℕ × ℕ, rowOK r = true ∧ ∀ i<21, z.testBit i=true → r.2.2.testBit i=false := by
  intro addr digit templateIndex rowOK
  let block0 : List (ℕ × ℕ × ℕ) := [
    (0,1,33867),
    (0,2,67733),
    (0,3,101598),
    (0,4,135462),
    (0,5,169325),
    (0,6,203187),
    (0,8,270904),
    (0,9,304755),
    (0,10,338605),
    (0,12,406302),
    (0,16,541632),
    (0,17,575371),
    (0,18,609109),
    (0,20,676582),
    (0,24,811512),
    (0,31,1047552),
    (0,32,1080320),
    (0,33,1112139),
    (0,34,1143957),
    (0,36,1207590),
    (0,40,1334840),
    (0,47,1557440),
    (0,48,1589184),
    (0,55,1811000),
    (0,59,1937702),
    (0,61,2001045),
    (0,62,2032715),
    (0,63,2064384),
    (8757838336,518295,592912),
    (8757838336,521991,1189896)]

  let block1 : List (ℕ × ℕ × ℕ) := [
    (8757838336,443451,925760),
    (8757838336,520479,398592),
    (8757838336,95859,16677),
    (8757838336,365877,459016),
    (8757838336,424311,1155200),
    (8757838336,485955,196760),
    (8757838336,220425,34853),
    (8757838336,768861,1053960),
    (8757838336,780927,544912),
    (8757838336,199059,149524),
    (8757838336,785961,151592),
    (33688088,161943,1581856),
    (8757838336,660933,1051268),
    (8757838336,644931,289024),
    (33688088,767733,22722),
    (8757838336,75063,20680),
    (33688088,396495,1836608),
    (8757838336,653151,84994),
    (33688088,44553,797312),
    (8757838336,398469,1836288),
    (8757838336,579573,672264),
    (33688088,778515,11841),
    (8757838336,499725,590853),
    (8757838336,483135,655374),
    (8757838336,330057,410128),
    (8757838336,597585,66242),
    (8757838336,63867,11780),
    (8757838336,436395,1712130),
    (8757838336,463983,1605896),
    (33688088,107091,328112)]

  let block2 : List (ℕ × ℕ × ℕ) := [
    (8757838336,363159,622864),
    (8757838336,661605,1057440),
    (8757838336,488721,394264),
    (8757838336,736227,132642),
    (8757838336,655941,1050661),
    (8757838336,229161,41608),
    (33688088,485763,1247280),
    (8757838336,669999,1050758),
    (8757838336,425265,1642560),
    (8757838336,131343,33301),
    (8757838336,94809,16946),
    (8757838336,616737,525457),
    (8757838336,607323,133131),
    (8757838336,793803,41226),
    (8757838336,435303,1837064),
    (8757838336,791463,139301),
    (33688088,473877,1708576),
    (33688088,111051,557649),
    (8757838336,83415,9285),
    (33688088,37581,414240),
    (33688088,712323,9432),
    (8757838336,131169,131595),
    (33688088,109887,590211),
    (8757838336,797685,528784),
    (8757838336,193899,155968),
    (8757838336,690621,266277),
    (33688088,578103,229700),
    (8757838336,594495,262545),
    (33688088,761391,26705),
    (8757838336,485871,196904)]

  let block3 : List (ℕ × ℕ × ℕ) := [
    (8757838336,60699,21640),
    (33688088,463653,852545),
    (8757838336,432909,1392648),
    (33688088,161199,1574472),
    (33688088,577305,426592),
    (8757838336,781263,545296),
    (33688088,520401,235521),
    (8757838336,99681,4657),
    (33688088,71811,1132804),
    (8757838336,61851,22020),
    (33688088,199407,1189908),
    (8757838336,197025,148483),
    (8757838336,109965,16737),
    (8757838336,95805,16462),
    (8757838336,689649,133133),
    (33688088,752571,9269),
    (8757838336,212001,278673),
    (8757838336,506085,399362),
    (8757838336,575655,296194),
    (8757838336,80223,17434),
    (8757838336,63939,14850),
    (8757838336,399951,1346048),
    (8757838336,766851,1073416),
    (8757838336,310059,575744),
    (33688088,716259,18864),
    (33688088,782145,19780),
    (8757838336,248751,197137),
    (33688088,254397,1085762),
    (8757838336,603513,65836),
    (8757838336,331005,114760)]

  let block4 : List (ℕ × ℕ × ℕ) := [
    (8757838336,435513,1839112),
    (8757838336,716439,33112),
    (33688088,338073,98694),
    (8757838336,716787,262929),
    (8757838336,500409,598036),
    (33688088,200151,1315874),
    (8757838336,107565,1250),
    (33688088,785961,7212),
    (33688088,344967,590424),
    (8757838336,577965,296128),
    (33688088,752955,6201),
    (8757838336,30165,1208),
    (8757838336,443211,827648),
    (8757838336,249579,98580),
    (33688088,167583,1180679),
    (8757838336,660591,1050820),
    (33688088,522009,1662992),
    (8757838336,766179,1067265),
    (8757838336,400653,1377408),
    (8757838336,598989,524844),
    (8757838336,61041,28808),
    (8757838336,570081,1311249),
    (8757838336,631995,536836),
    (33688088,573315,688389),
    (8757838336,170403,44036),
    (33688088,519681,435232),
    (33688088,494289,1261700),
    (8757838336,126513,33504),
    (8757838336,447285,835600),
    (33688088,572199,721072)]

  let block5 : List (ℕ × ℕ × ℕ) := [
    (8757838336,369279,720929),
    (8757838336,800025,147722),
    (8757838336,758241,1054753),
    (33688088,388851,1705218),
    (8757838336,535677,1197057),
    (8757838336,421983,1155074),
    (8757838336,798567,533124),
    (8757838336,199551,39041),
    (8757838336,80013,17449),
    (8757838336,717369,131843),
    (8757838336,432321,1261570),
    (33688088,781047,22280),
    (8757838336,92913,9025),
    (8757838336,365961,458888),
    (8757838336,563907,1573505),
    (8757838336,458865,1638468),
    (33688088,488409,1646736),
    (8757838336,169707,76832),
    (8757838336,648753,546848),
    (33688088,536121,1257488),
    (8757838336,91797,4560),
    (8757838336,503643,331908),
    (33688088,254439,1083585),
    (33688088,107103,295272),
    (33688088,798015,910),
    (33688088,511719,870912),
    (8757838336,288051,1091588),
    (8757838336,640107,273412),
    (8757838336,95817,16534),
    (33688088,774411,26129)]

  let block6 : List (ℕ × ℕ × ℕ) := [
    (8757838336,690531,264211),
    (33688088,584199,229425),
    (33688088,746919,19236),
    (8757838336,315573,352264),
    (8757838336,474315,393304),
    (33688088,584577,360492),
    (33688088,506943,836616),
    (8757838336,499551,561155),
    (33688088,785865,7209),
    (33688088,297627,1099968),
    (8757838336,87681,4280),
    (33688088,785487,13331),
    (33688088,112269,557254),
    (33688088,729435,20615),
    (8757838336,600063,524579),
    (8757838336,560517,1311496),
    (8757838336,109671,16993),
    (8757838336,718791,33050),
    (8757838336,126489,66272),
    (8757838336,74343,5320),
    (33688088,369195,1247235),
    (33688088,340473,590087),
    (8757838336,33105,1302),
    (8757838336,402375,1836048),
    (8757838336,228363,35201),
    (8757838336,331149,213280),
    (8757838336,658947,1056856),
    (8757838336,331143,180512),
    (8757838336,560553,1311504),
    (8757838336,517545,796704)]

  let block7 : List (ℕ × ℕ × ℕ) := [
    (8757838336,82797,10786),
    (33688088,467271,426012),
    (33688088,345831,164680),
    (8757838336,560763,1311392),
    (8757838336,489261,299011),
    (8757838336,714723,524897),
    (8757838336,442023,725056),
    (8757838336,573219,295941),
    (8757838336,484779,589846),
    (33688088,246261,320064),
    (33688088,57555,1132609),
    (8757838336,301749,1138720),
    (8757838336,620949,266388),
    (8757838336,347025,336640),
    (33688088,716271,17768),
    (33688088,263067,1327688),
    (33688088,301749,1123352),
    (8757838336,438447,368642),
    (8757838336,448749,933892),
    (8757838336,555285,1081363),
    (8757838336,465873,1147010),
    (33688088,476733,1385088),
    (33688088,786261,11308),
    (8757838336,607287,66598),
    (8757838336,690327,139313),
    (33688088,107199,393576),
    (8757838336,439707,231488),
    (8757838336,94977,16945),
    (8757838336,248769,164361),
    (8757838336,437541,233488)]

  let block8 : List (ℕ × ℕ × ℕ) := [
    (8757838336,220383,36886),
    (33688088,519699,471056),
    (8757838336,452865,925700),
    (33688088,758241,22787),
    (33688088,781263,20048),
    (8757838336,749367,36160),
    (8757838336,663657,1065736),
    (8757838336,637497,141856),
    (33688088,111399,590040),
    (8757838336,505527,402448),
    (8757838336,88713,4181),
    (8757838336,535131,1582082),
    (8757838336,396495,1705088),
    (33688088,301509,1126448),
    (33688088,340095,655914),
    (8757838336,800661,279074),
    (8757838336,781257,545288),
    (8757838336,537237,1331202),
    (8757838336,210363,140096),
    (33688088,729141,24729),
    (8757838336,312033,578048),
    (33688088,191889,1579268),
    (33688088,305247,616464),
    (8757838336,785193,50181),
    (8757838336,656643,1056818),
    (33688088,800667,748),
    (33688088,200235,1313809),
    (8757838336,432957,1392672),
    (8757838336,109971,16801),
    (33688088,779007,15120)]

  let block9 : List (ℕ × ℕ × ℕ) := [
    (33688088,201117,1182725),
    (8757838336,479607,786626),
    (8757838336,792543,36995),
    (8757838336,660051,1050900),
    (8757838336,650391,550916),
    (8757838336,583809,591881),
    (8757838336,658857,1050122),
    (8757838336,757941,1057825),
    (8757838336,301533,1105936),
    (8757838336,623127,140336),
    (8757838336,444039,921664),
    (33688088,736179,12315),
    (33688088,714015,21258),
    (8757838336,76455,24961),
    (8757838336,329979,344584),
    (33688088,492537,1359944),
    (8757838336,83505,12547),
    (33688088,800373,498),
    (33688088,244203,582152),
    (8757838336,519897,403968),
    (33688088,253809,1090120),
    (8757838336,114285,1549),
    (8757838336,525237,1316096),
    (8757838336,455247,1343506),
    (33688088,782055,21889),
    (33688088,459975,917680),
    (8757838336,767697,1067524),
    (8757838336,559821,1081921),
    (8757838336,316737,184352),
    (8757838336,320895,172068)]

  let block10 : List (ℕ × ℕ × ℕ) := [
    (8757838336,338073,100388),
    (8757838336,458115,1245344),
    (8757838336,198219,90160),
    (8757838336,28437,2627),
    (8757838336,447567,933896),
    (8757838336,427281,1839168),
    (33688088,109005,590473),
    (8757838336,735765,263320),
    (8757838336,535509,1131522),
    (8757838336,225969,49348),
    (8757838336,44535,10000),
    (33688088,537243,1152004),
    (8757838336,713673,524620),
    (33688088,111219,557416),
    (8757838336,572553,335882),
    (8757838336,714939,524690),
    (33688088,76599,1591556),
    (33688088,263919,1196420),
    (33688088,573963,852244),
    (8757838336,25647,2784),
    (8757838336,650427,552962),
    (8757838336,563997,1573636),
    (8757838336,648657,543752),
    (8757838336,695409,266592),
    (8757838336,113739,1306),
    (33688088,301869,1087493),
    (33688088,435303,1446920),
    (8757838336,630735,281344),
    (8757838336,648633,543760),
    (8757838336,533763,1582112)]

  let block11 : List (ℕ × ℕ × ℕ) := [
    (33688088,62343,1591361),
    (8757838336,202953,36920),
    (8757838336,478431,655560),
    (8757838336,179433,52736),
    (8757838336,80565,24617),
    (8757838336,648579,546817),
    (8757838336,782091,548930),
    (33688088,82395,1120304),
    (33688088,503541,1214467),
    (8757838336,83457,9286),
    (33688088,781065,23200),
    (8757838336,381369,689664),
    (8757838336,569157,1114246),
    (8757838336,304839,103432),
    (33688088,729249,18503),
    (8757838336,639333,72712),
    (33688088,797847,909),
    (8757838336,785487,50193),
    (8757838336,757773,1057810),
    (8757838336,516375,661506),
    (8757838336,90369,8610),
    (33688088,575655,622851),
    (8757838336,299109,1123840),
    (33688088,310035,616960),
    (33688088,45531,560320),
    (33688088,728901,24756),
    (8757838336,447225,704520),
    (33688088,578751,852740),
    (8757838336,636483,134276),
    (8757838336,99879,8269)]

  let block12 : List (ℕ × ℕ × ℕ) := [
    (8757838336,388263,1442832),
    (33688088,253797,1122960),
    (33688088,719337,9261),
    (33688088,303189,354432),
    (33688088,250281,300066),
    (8757838336,398175,1705472),
    (33688088,785835,7196),
    (33688088,219453,327881),
    (8757838336,45459,5536),
    (8757838336,579021,606280),
    (33688088,712629,6342),
    (8757838336,663375,1065552),
    (8757838336,179493,153088),
    (8757838336,669945,1049669),
    (8757838336,794937,37058),
    (8757838336,594315,131696),
    (8757838336,523707,1182784),
    (33688088,167415,1115143),
    (33688088,304671,185408),
    (33688088,776391,22050),
    (33688088,109551,787210),
    (8757838336,372045,427012),
    (33688088,779793,7554),
    (33688088,337599,164456),
    (8757838336,75105,18760),
    (8757838336,33141,2147),
    (33688088,774063,19544),
    (8757838336,433167,1458192),
    (8757838336,334797,297488),
    (33688088,800289,497)]

  let block13 : List (ℕ × ℕ × ℕ) := [
    (8757838336,357681,360516),
    (33688088,734037,18755),
    (33688088,262029,1131152),
    (8757838336,170109,39952),
    (33688088,716367,20840),
    (8757838336,654495,287746),
    (8757838336,425307,1706048),
    (8757838336,732567,35137),
    (8757838336,300357,1101828),
    (8757838336,60657,19720),
    (8757838336,623325,267273),
    (8757838336,82161,6410),
    (33688088,571917,819298),
    (8757838336,364377,688644),
    (33688088,583551,360462),
    (8757838336,569199,1179909),
    (33688088,297393,1134976),
    (8757838336,133695,32945),
    (8757838336,513423,804096),
    (33688088,455421,852489),
    (8757838336,108621,16716),
    (8757838336,55155,11332),
    (33688088,800577,881),
    (8757838336,99333,4186),
    (33688088,247119,217472),
    (8757838336,555729,1310748),
    (8757838336,670719,1052976),
    (8757838336,63351,14600),
    (8757838336,643323,144448),
    (33688088,348363,98358)]

  let block14 : List (ℕ × ℕ × ℕ) := [
    (33688088,773589,26788),
    (33688088,306285,812040),
    (8757838336,318213,340480),
    (33688088,504747,930048),
    (33688088,32175,108553),
    (8757838336,170361,46084),
    (33688088,733173,24930),
    (8757838336,620931,266314),
    (8757838336,426705,1613952),
    (8757838336,573225,329731),
    (33688088,460215,819352),
    (8757838336,483591,557082),
    (8757838336,522033,1126408),
    (33688088,339951,557610),
    (33688088,114285,294957),
    (33688088,711315,3665),
    (33688088,790821,350),
    (33688088,486783,1213445),
    (33688088,318717,203777),
    (8757838336,630447,281152),
    (33688088,317457,406530),
    (8757838336,367089,360578),
    (8757838336,658587,1051153),
    (8757838336,741429,35874),
    (33688088,114087,393267),
    (8757838336,63909,13828),
    (8757838336,670323,1049698),
    (33688088,49551,399408),
    (33688088,338775,557354),
    (33688088,775647,26900)]

  let block15 : List (ℕ × ℕ × ℕ) := [
    (33688088,287421,1106440),
    (33688088,307251,609281),
    (8757838336,329253,114820),
    (8757838336,434841,1642497),
    (8757838336,633531,527432),
    (8757838336,330267,344608),
    (8757838336,670635,1050800),
    (8757838336,230673,36998),
    (33688088,757233,28938),
    (8757838336,525723,1188928),
    (8757838336,447315,868360),
    (33688088,57513,1200194),
    (8757838336,64107,14849),
    (33688088,723663,10441),
    (8757838336,670587,1050776),
    (8757838336,220047,36914),
    (33688088,199545,1123337),
    (8757838336,559965,1180420),
    (8757838336,344751,573968),
    (8757838336,186171,77848),
    (8757838336,496701,591424),
    (33688088,340179,590361),
    (8757838336,758235,1053729),
    (8757838336,368271,917516),
    (33688088,307167,676866),
    (8757838336,129093,131717),
    (8757838336,769743,1058306),
    (8757838336,216267,35078),
    (33688088,523335,1624065),
    (33688088,749721,10945)]

  let block16 : List (ℕ × ℕ × ℕ) := [
    (8757838336,575577,329793),
    (8757838336,94107,16549),
    (8757838336,397923,1639936),
    (8757838336,716451,65944),
    (33688088,734919,6187),
    (8757838336,536361,1204240),
    (33688088,106947,328273),
    (8757838336,71661,10309),
    (8757838336,662385,1049928),
    (33688088,752739,9270),
    (33688088,348519,294935),
    (8757838336,583905,591908),
    (8757838336,775785,38017),
    (8757838336,127143,33604),
    (33688088,574677,721444),
    (33688088,572391,622744),
    (8757838336,220419,66595),
    (33688088,465921,458771),
    (8757838336,432831,1261584),
    (33688088,749271,7072),
    (8757838336,65403,21516),
    (8757838336,578103,397632),
    (33688088,746943,18210),
    (8757838336,599979,524435),
    (8757838336,594723,262346),
    (33688088,191775,1578050),
    (33688088,791421,670),
    (8757838336,321021,106516),
    (8757838336,28269,4675),
    (33688088,247143,184640)]

  let block17 : List (ℕ × ℕ × ℕ) := [
    (8757838336,660663,1050177),
    (8757838336,435171,1609736),
    (33688088,762735,26712),
    (33688088,506805,938016),
    (8757838336,793389,264280),
    (33688088,225207,655431),
    (8757838336,76749,21121),
    (8757838336,559239,1179746),
    (8757838336,656133,1050637),
    (33688088,230625,196635),
    (33688088,769791,14362),
    (8757838336,639675,79880),
    (8757838336,454407,1146892),
    (8757838336,558165,1311016),
    (8757838336,569403,1114249),
    (8757838336,383847,361600),
    (33688088,82587,1117208),
    (8757838336,434253,1392641),
    (8757838336,523749,1119296),
    (33688088,727737,20586),
    (8757838336,696831,147784),
    (8757838336,489645,197666),
    (8757838336,131007,32952),
    (33688088,502521,1253396),
    (33688088,288051,1099905),
    (8757838336,397935,1610240),
    (33688088,49953,199686),
    (33688088,402351,1443888),
    (8757838336,26301,1860),
    (8757838336,446949,638992)]

  let block18 : List (ℕ × ℕ × ℕ) := [
    (8757838336,99675,4649),
    (8757838336,785289,151557),
    (8757838336,320571,331816),
    (8757838336,556797,1081358),
    (8757838336,594513,262473),
    (8757838336,309987,610368),
    (8757838336,644883,288832),
    (8757838336,114327,1550),
    (8757838336,321597,102410),
    (8757838336,752907,69136),
    (8757838336,186903,74755),
    (8757838336,357279,229536),
    (8757838336,506019,300033),
    (8757838336,434343,1458180),
    (8757838336,484725,557069),
    (8757838336,643791,88128),
    (33688088,368247,1445908),
    (33688088,32721,307210),
    (8757838336,349377,336160),
    (33688088,574101,819337),
    (8757838336,563901,1573441),
    (8757838336,699825,533028),
    (8757838336,606615,263206),
    (8757838336,782139,549122),
    (33688088,751731,3126),
    (33688088,742143,17706),
    (33688088,363543,1851536),
    (8757838336,320685,297008),
    (8757838336,690615,266275),
    (8757838336,478773,656008)]

  let block19 : List (ℕ × ℕ × ℕ) := [
    (8757838336,76449,24897),
    (33688088,231885,327723),
    (33688088,264015,1097921),
    (8757838336,724635,66597),
    (8757838336,660093,1052836),
    (8757838336,369195,720914),
    (8757838336,439599,233600),
    (33688088,475179,1640708),
    (33688088,301533,1093672),
    (8757838336,478743,655952),
    (8757838336,349665,168480),
    (33688088,245577,312896),
    (8757838336,517257,796680),
    (8757838336,653625,153616),
    (8757838336,364407,721410),
    (8757838336,533505,1579040),
    (33688088,49467,333872),
    (8757838336,180399,40064),
    (8757838336,187119,38946),
    (8757838336,91113,4308),
    (8757838336,489723,165897),
    (33688088,577515,361040),
    (8757838336,25941,2528),
    (33688088,455271,918036),
    (8757838336,640851,79874),
    (8757838336,87705,4216),
    (8757838336,46887,9520),
    (33688088,485469,1378340),
    (8757838336,384015,427264),
    (33688088,223515,655540)]

  let block20 : List (ℕ × ℕ × ℕ) := [
    (33688088,579579,623184),
    (33688088,476523,1450752),
    (8757838336,689979,132122),
    (8757838336,228279,37250),
    (33688088,579381,721568),
    (8757838336,304401,208898),
    (8757838336,82239,5201),
    (8757838336,748335,543264),
    (33688088,475935,1446656),
    (8757838336,180291,72960),
    (8757838336,760125,1057872),
    (8757838336,506001,333825),
    (8757838336,799605,82051),
    (33688088,518871,363528),
    (8757838336,574101,164993),
    (8757838336,446727,737282),
    (8757838336,724335,34857),
    (8757838336,183885,58384),
    (33688088,105087,98691),
    (33688088,712155,9576),
    (33688088,224703,786538),
    (33688088,733257,24785),
    (8757838336,716613,262794),
    (8757838336,446655,638980),
    (8757838336,447237,737296),
    (8757838336,793557,266344),
    (8757838336,657651,1050646),
    (33688088,709203,6932),
    (8757838336,338061,99362),
    (8757838336,637791,268576)]

  let block21 : List (ℕ × ℕ × ℕ) := [
    (33688088,109677,787081),
    (8757838336,499575,657414),
    (33688088,300399,1091601),
    (8757838336,316659,215056),
    (8757838336,648411,546818),
    (8757838336,400233,1443328),
    (8757838336,381999,230656),
    (8757838336,455631,1245202),
    (33688088,153597,1115329),
    (8757838336,537147,1328129),
    (33688088,434691,1452036),
    (8757838336,657597,1049613),
    (8757838336,30495,2571),
    (8757838336,335121,106568),
    (8757838336,642459,273536),
    (8757838336,576495,165056),
    (33688088,45351,596352),
    (8757838336,768525,1053953),
    (8757838336,329031,180289),
    (8757838336,699525,528680),
    (8757838336,734925,66821),
    (33688088,133899,199683),
    (33688088,732567,19017),
    (33688088,774945,19526),
    (33688088,753039,6202),
    (8757838336,615825,528944),
    (8757838336,699051,525393),
    (8757838336,483477,655404),
    (8757838336,467217,1344002),
    (8757838336,47085,5641)]

  let block22 : List (ℕ × ℕ × ℕ) := [
    (8757838336,656007,1052686),
    (8757838336,732489,132482),
    (8757838336,477207,295233),
    (8757838336,773733,71689),
    (8757838336,388599,1246224),
    (8757838336,359451,917584),
    (33688088,359217,1843488),
    (8757838336,109839,16594),
    (8757838336,768693,1051784),
    (33688088,778419,15108),
    (33688088,251151,206896),
    (33688088,113709,196653),
    (8757838336,251595,164116),
    (8757838336,460509,1704096),
    (8757838336,347529,199296),
    (33688088,107175,393648),
    (8757838336,741135,35880),
    (8757838336,613671,263872),
    (8757838336,30375,1574),
    (8757838336,443457,925824),
    (8757838336,792549,69701),
    (8757838336,574107,198721),
    (8757838336,562815,1573640),
    (8757838336,714603,525074),
    (8757838336,533673,1579024),
    (8757838336,47295,3594),
    (8757838336,614973,525445),
    (8757838336,600015,524366),
    (8757838336,670239,1049681),
    (8757838336,615531,532772)]

  let block23 : List (ℕ × ℕ × ℕ) := [
    (8757838336,797847,526984),
    (8757838336,94293,16467),
    (8757838336,555477,1179698),
    (8757838336,516585,600065),
    (8757838336,572727,401425),
    (8757838336,502875,329224),
    (8757838336,580365,802881),
    (8757838336,598947,524828),
    (33688088,748329,18072),
    (8757838336,570165,1311266),
    (8757838336,211413,147589),
    (8757838336,570075,1311241),
    (8757838336,315855,319520),
    (8757838336,791457,139299),
    (8757838336,330021,410120),
    (33688088,396555,1712896),
    (8757838336,645135,290880),
    (8757838336,798555,533058),
    (8757838336,562533,1573456),
    (8757838336,193935,156032),
    (8757838336,774957,75782),
    (8757838336,752937,38408),
    (8757838336,606549,266261),
    (8757838336,750177,272000),
    (8757838336,762741,1073312),
    (8757838336,248541,327976),
    (8757838336,630489,283200),
    (33688088,339939,590388),
    (8757838336,458103,1212512),
    (8757838336,557199,1179782)]

  let block24 : List (ℕ × ℕ × ℕ) := [
    (8757838336,90189,2672),
    (8757838336,217149,35352),
    (8757838336,71511,12422),
    (8757838336,32769,1330),
    (8757838336,400239,1444352),
    (8757838336,424671,1345600),
    (8757838336,182343,80128),
    (8757838336,496341,788672),
    (8757838336,569499,1114276),
    (8757838336,62337,25857),
    (8757838336,212289,278676),
    (8757838336,766641,1073288),
    (8757838336,426783,1646848),
    (8757838336,778191,71872),
    (8757838336,212337,82456),
    (8757838336,516603,566273),
    (33688088,480117,1622145),
    (8757838336,381975,231680),
    (8757838336,637491,140832),
    (8757838336,422193,1220609),
    (8757838336,669987,1049670),
    (8757838336,526077,1197184),
    (8757838336,614523,134016),
    (8757838336,569793,1114288),
    (33688088,107535,196933),
    (33688088,774261,27172),
    (8757838336,494871,657600),
    (8757838336,606297,133176),
    (8757838336,197049,86022),
    (8757838336,639225,138256)]

  let block25 : List (ℕ × ℕ × ℕ) := [
    (8757838336,81411,18454),
    (8757838336,297417,1106048),
    (8757838336,592335,262229),
    (33688088,536145,1224712),
    (33688088,318657,105474),
    (8757838336,750393,273152),
    (8757838336,480117,656001),
    (33688088,74271,1185088),
    (33688088,368835,1450004),
    (8757838336,799653,82054),
    (8757838336,670923,1057297),
    (8757838336,299187,1190400),
    (33688088,45363,562496),
    (8757838336,486789,327811),
    (8757838336,133359,33308),
    (33688088,750177,10080),
    (8757838336,128613,33448),
    (8757838336,455415,1343521),
    (8757838336,569733,1081432),
    (8757838336,774237,272394),
    (8757838336,106905,8804),
    (8757838336,129285,33413),
    (8757838336,94173,16654),
    (8757838336,663159,1065376),
    (8757838336,357009,360544),
    (8757838336,475023,295043),
    (8757838336,799641,49222),
    (8757838336,645141,290944),
    (8757838336,670341,1050788),
    (8757838336,210567,74624)]

  let block26 : List (ℕ × ℕ × ℕ) := [
    (33688088,300333,1126436),
    (8757838336,774405,274441),
    (8757838336,603891,131633),
    (8757838336,210975,35520),
    (8757838336,558369,1310896),
    (8757838336,364869,852225),
    (8757838336,777261,75841),
    (33688088,749295,5984),
    (8757838336,126891,33232),
    (8757838336,761391,1067076),
    (8757838336,793725,73809),
    (8757838336,513171,803968),
    (8757838336,329595,344196),
    (8757838336,556809,1114134),
    (8757838336,716367,131496),
    (8757838336,47151,6690),
    (8757838336,599181,524841),
    (33688088,297465,1197376),
    (8757838336,366417,360962),
    (8757838336,94149,16662),
    (8757838336,477273,393602),
    (33688088,303063,422144),
    (8757838336,796113,41160),
    (8757838336,653199,88066),
    (8757838336,297129,1198592),
    (8757838336,730179,525508),
    (8757838336,533751,1583112),
    (8757838336,517539,795680),
    (8757838336,712251,131440),
    (8757838336,439251,462849)]

  let block27 : List (ℕ × ℕ × ℕ) := [
    (8757838336,583605,659461),
    (8757838336,70947,12376),
    (33688088,251259,176168),
    (8757838336,500481,787480),
    (8757838336,317115,170240),
    (8757838336,30081,1336),
    (8757838336,561543,1081672),
    (8757838336,639591,145416),
    (8757838336,184095,58400),
    (8757838336,447033,704544),
    (8757838336,714891,524498),
    (8757838336,334965,299552),
    (8757838336,437565,233480),
    (8757838336,777387,143426),
    (8757838336,734919,35075),
    (8757838336,616815,528458),
    (8757838336,212361,49688),
    (8757838336,513141,804928),
    (8757838336,182331,46336),
    (33688088,798021,854),
    (8757838336,577515,401984),
    (8757838336,664743,1065537),
    (8757838336,734121,37442),
    (8757838336,525273,1317120),
    (8757838336,614967,526403),
    (33688088,576609,459396),
    (8757838336,695283,264400),
    (8757838336,111609,8866),
    (8757838336,516405,660484),
    (8757838336,690243,73778)]

  let block28 : List (ℕ × ℕ × ℕ) := [
    (8757838336,780459,542978),
    (8757838336,795957,266848),
    (8757838336,592143,262421),
    (8757838336,109005,17036),
    (8757838336,496629,788864),
    (8757838336,381117,624128),
    (8757838336,559929,1180418),
    (8757838336,620697,133680),
    (8757838336,620847,264265),
    (8757838336,573273,329734),
    (8757838336,244455,557472),
    (8757838336,556755,1081357),
    (8757838336,479823,786817),
    (8757838336,746943,541956),
    (8757838336,49911,5396),
    (8757838336,656349,1052716),
    (8757838336,112317,4867),
    (8757838336,213363,81993),
    (8757838336,479991,590594),
    (8757838336,56853,25760),
    (8757838336,200559,45576),
    (8757838336,778107,137536),
    (8757838336,432273,1163266),
    (8757838336,297963,1087744),
    (8757838336,363183,622856),
    (8757838336,558033,1114644),
    (8757838336,366435,426500),
    (8757838336,192411,51520),
    (8757838336,660351,1051009),
    (8757838336,663123,1065312)]

  let block29 : List (ℕ × ℕ × ℕ) := [
    (8757838336,516519,560130),
    (8757838336,251343,98480),
    (8757838336,496425,790848),
    (8757838336,105177,2149),
    (8757838336,670917,1057289),
    (8757838336,92679,8900),
    (8757838336,446973,638984),
    (8757838336,56883,26720),
    (8757838336,434289,1359874),
    (8757838336,483771,786482),
    (8757838336,194397,86656),
    (8757838336,129579,33169),
    (8757838336,696501,147841),
    (8757838336,95769,16531),
    (8757838336,369273,688161),
    (8757838336,620991,264484),
    (8757838336,182163,44160),
    (8757838336,536013,1197064),
    (8757838336,533331,1579009),
    (8757838336,653277,152577),
    (8757838336,321567,165924),
    (8757838336,714555,524882),
    (8757838336,88119,8331),
    (8757838336,790791,133164),
    (8757838336,484767,557070),
    (8757838336,229911,132674),
    (8757838336,624093,70692),
    (8757838336,451599,724993),
    (8757838336,316743,217120),
    (8757838336,463995,1638672)]

  let rows : List (ℕ × ℕ × ℕ) := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29

  let forbidden := rows.map (fun r => r.2.2)
  have valid : rows.all rowOK = true := by decide +kernel
  obtain ⟨m,hm,avoid⟩ := covers_spec 21 11 z forbidden bound size (by decide +kernel)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨r, List.all_eq_true.mp valid r hr, avoid⟩


theorem seven_sparse (G : SimpleGraph (Fin 7)) (gc : G.Connected) (size : G.edgeSet.ncard=11) :
    ∃ m ∈ ([8757838336,33688088] : List ℕ), ∃ e : Fin 7 ↪ Fin 7,
      ∀ i j, G.Adj i j → m.testBit ((min (e i) (e j)).val*7+(max (e i) (e j)).val)=false := by
  obtain ⟨z,bound,bits,count⟩ := encoding_spec G
  let addr (i j : ℕ) := j.choose 2+i
  let digit (p : ℕ) (i : Fin 7) : Fin 7 :=
    ⟨p / 7^i.val % 7, Nat.mod_lt _ (by decide)⟩

  let templateIndex (i j : Fin 7) := (min i j).val * 7 + (max i j).val

  let rowOK (r : ℕ × ℕ × ℕ) : Bool :=
    let (t,p,d) := r
    if t=0 then
      decide ((∃ i : Fin 7, p.testBit i=false) ∧ (∃ j : Fin 7, p.testBit j=true) ∧
        ∀ i j : Fin 7, i<j → p.testBit i ≠ p.testBit j → d.testBit (addr i j)=true)
    else
      decide ((t=8757838336 ∨ t=33688088) ∧
        (∀ i j : Fin 7, i<j → digit p i ≠ digit p j) ∧
        ∀ i j : Fin 7, i<j → t.testBit (templateIndex (digit p i) (digit p j))=true →
          d.testBit (addr i j)=true)
  obtain ⟨r,valid,avoid⟩ := certified_rows z bound (count ▸ size)
  change rowOK r = true at valid
  have rank_bound {i j : Fin 7} (h : i < j) : addr i j < 21 := by
    apply Nat.lt_of_lt_of_le _ (Nat.choose_le_choose 2 j.isLt)
    change j.val.choose 2+i.val < (j.val+1).choose 2
    rw [Nat.choose_succ_succ' j.val 1,Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  obtain ⟨t,p,d⟩ := r
  have absent {i j : Fin 7} (hij : i<j) (hG : G.Adj i j) :
      d.testBit (addr i j) = false :=
    avoid _ (rank_bound hij)
      ((bits i j hij).mpr hG)
  by_cases cut : t=0
  · simp only [rowOK,cut,if_true,decide_eq_true_eq] at valid
    obtain ⟨h0,h1,hmask⟩ := valid
    obtain ⟨i,j,hG,hne⟩ := seven_connected_cut gc (fun k : Fin 7 => p.testBit k) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · have := hmask i j lt hne
      simp [absent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [absent gt hG.symm] at this
  · simp only [rowOK,cut,if_false,decide_eq_true_eq] at valid
    obtain ⟨ht,hinj,hm⟩ := valid
    let e : Fin 7 ↪ Fin 7 := ⟨digit p, by
      intro i j eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨t, by simpa using ht, e, ?_⟩
    have forward {i j : Fin 7} (lt : i<j) (hG : G.Adj i j) :
        t.testBit (templateIndex (e i) (e j)) = false := by
      cases bit : t.testBit (templateIndex (e i) (e j)) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [absent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt|gt
    · exact forward lt hG
    · simpa only [templateIndex,min_comm (e j) (e i),max_comm (e j) (e i)] using
        forward gt hG.symm

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H1 := by
  open OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2 in
  open OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H1 in
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply sufficient (by decide) G gc
  intro C ht
  obtain ⟨D, hGD, hDeq⟩ := enlarge G ge (by decide)
  obtain ⟨m, hm, e, he⟩ := seven_sparse D (gc.mono hGD) hDeq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨f, hf⟩ := template_T7_0 C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩
  · obtain ⟨f, hf⟩ := template_T7_1 C ht
    refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
    intro i j hij
    exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ (hGD hij))⟩
