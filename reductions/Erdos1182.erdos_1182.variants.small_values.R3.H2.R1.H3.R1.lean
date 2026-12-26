import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sub-reduction of Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H3
(orders nine and ten: 16 <= F 9, f 9 = 27, 18 <= F 10, f 10 = 33).

This reduction settles:
1. The upper bound f 9 <= 27 via three explicit 17-vertex triangle-free hosts.
2. The 9-vertex 16-edge covering into the 27-edge template mask 2251801971660822.
3. The 10-vertex 18-edge covering into the two 33-edge template masks
   618970019714747783169716278 and 72057645653176374.

The remaining bounds are split into four hypotheses:
- H1: 3-goodness of the 9-vertex template (mask 2251801971660822)
- H2: 3-goodness of the first 10-vertex template (mask 618970019714747783169716278)
- H3: 3-goodness of the second 10-vertex template (mask 72057645653176374)
- H4: the upper bound f 10 <= 33. -/

open SimpleGraph Finset

namespace Erdos1182H2

private def masks : Fin 3 → ℕ :=
  ![3794289654249960540213394811365649999491732653694874493236865398263569676450744992,
    3794304128205901233965105136443933563551981921148588106415553686027566907782081184,
    165643176072884037276740330230205787895060569518802011647374886495636132]

private def hostC (a : Fin 3) : SimpleGraph (Fin 17) :=
  { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val * 17 + (max i j).val) = true
    symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
    loopless := ⟨by simp⟩ }

private instance (a : Fin 3) : DecidableRel (hostC a).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def c0Adj (i j : ℕ) : Bool :=
  if i.ble 8 then
    if i.ble 4 then
      if i.ble 2 then
        if i.ble 1 then
          if i.ble 0 then (j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 16)
          else (j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 16)
        else (j.beq 3 || j.beq 6 || j.beq 8 || j.beq 12 || j.beq 14 || j.beq 16)
      else
        if i.ble 3 then (j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 15)
        else (j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13 || j.beq 14 || j.beq 16)
    else
      if i.ble 6 then
        if i.ble 5 then (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 12)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13)
      else
        if i.ble 7 then (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 12)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13)
  else
    if i.ble 12 then
      if i.ble 10 then
        if i.ble 9 then (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13)
        else (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11 || j.beq 15)
      else
        if i.ble 11 then (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13)
        else (j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 15)
    else
      if i.ble 14 then
        if i.ble 13 then (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11 || j.beq 15)
        else (j.beq 0 || j.beq 1 || j.beq 2 || j.beq 4 || j.beq 15)
      else
        if i.ble 15 then (j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13 || j.beq 14 || j.beq 16)
        else (j.beq 0 || j.beq 1 || j.beq 2 || j.beq 4 || j.beq 15)

private def c1Adj (i j : ℕ) : Bool :=
  if i.ble 8 then
    if i.ble 4 then
      if i.ble 2 then
        if i.ble 1 then
          if i.ble 0 then (j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 13)
          else (j.beq 6 || j.beq 8 || j.beq 9 || j.beq 12 || j.beq 13)
        else (j.beq 3 || j.beq 6 || j.beq 11 || j.beq 13 || j.beq 15)
      else
        if i.ble 3 then (j.beq 2 || j.beq 7 || j.beq 9 || j.beq 12 || j.beq 14)
        else (j.beq 5 || j.beq 7 || j.beq 10 || j.beq 12 || j.beq 13)
    else
      if i.ble 6 then
        if i.ble 5 then (j.beq 0 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 14)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 10 || j.beq 16)
      else
        if i.ble 7 then (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 8 || j.beq 16)
        else (j.beq 1 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 15)
  else
    if i.ble 12 then
      if i.ble 10 then
        if i.ble 9 then (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 15)
        else (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11)
      else
        if i.ble 11 then (j.beq 0 || j.beq 2 || j.beq 10 || j.beq 12 || j.beq 14)
        else (j.beq 1 || j.beq 3 || j.beq 4 || j.beq 11 || j.beq 15)
    else
      if i.ble 14 then
        if i.ble 13 then (j.beq 0 || j.beq 1 || j.beq 2 || j.beq 4 || j.beq 14)
        else (j.beq 3 || j.beq 5 || j.beq 11 || j.beq 13 || j.beq 16)
      else
        if i.ble 15 then (j.beq 2 || j.beq 8 || j.beq 9 || j.beq 12 || j.beq 16)
        else (j.beq 6 || j.beq 7 || j.beq 14 || j.beq 15)

private def c2Adj (i j : ℕ) : Bool :=
  if i.ble 8 then
    if i.ble 4 then
      if i.ble 2 then
        if i.ble 1 then
          if i.ble 0 then (j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 15)
          else (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 11 || j.beq 14 || j.beq 15 || j.beq 16)
        else (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 12 || j.beq 16)
      else
        if i.ble 3 then (j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 15)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13)
    else
      if i.ble 6 then
        if i.ble 5 then (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 12 || j.beq 16)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13)
      else
        if i.ble 7 then (j.beq 0 || j.beq 3 || j.beq 4 || j.beq 6 || j.beq 8 || j.beq 12 || j.beq 16)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 10 || j.beq 13)
  else
    if i.ble 12 then
      if i.ble 10 then
        if i.ble 9 then (j.beq 0 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13 || j.beq 16)
        else (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 15)
      else
        if i.ble 11 then (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13)
        else (j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 15)
    else
      if i.ble 14 then
        if i.ble 13 then (j.beq 4 || j.beq 6 || j.beq 8 || j.beq 9 || j.beq 11 || j.beq 14 || j.beq 15)
        else (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13)
      else
        if i.ble 15 then (j.beq 0 || j.beq 1 || j.beq 3 || j.beq 10 || j.beq 12 || j.beq 13)
        else (j.beq 1 || j.beq 2 || j.beq 5 || j.beq 7 || j.beq 9)

private lemma c0Adj_iff : ∀ i j : Fin 17, (hostC 0).Adj i j ↔ c0Adj i.val j.val = true := by
  decide +kernel

private lemma c1Adj_iff : ∀ i j : Fin 17, (hostC 1).Adj i j ↔ c1Adj i.val j.val = true := by
  decide +kernel

private lemma c2Adj_iff : ∀ i j : Fin 17, (hostC 2).Adj i j ↔ c2Adj i.val j.val = true := by
  decide +kernel

private def listAll (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

private def countList (p : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countList p xs

private def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && forallLt k p

private def countLt : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, p => (if p k then 1 else 0) + countLt k p

private def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f k + sumLt k f

/- Check for independent set of size `need` in `cAdj` (which is a clique in `cAdjᶜ`) -/
private def hasIndepAux (cAdj : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, 0, _ => true
  | 0, _, _ + 1, _ => false
  | fuel + 1, start, need + 1, chosen =>
    if fuel.ble need && !(fuel.beq need) then false
    else
      (if listAll (fun u => !(cAdj start u)) chosen then
        hasIndepAux cAdj fuel (start + 1) need (start :: chosen)
      else false)
      || hasIndepAux cAdj fuel (start + 1) (need + 1) chosen

private lemma cert_b1_no_k6 : hasIndepAux c1Adj 17 0 6 [] = false := by
  decide +kernel

private def addNonEdge (cg : ℕ → ℕ → Bool) (u v i j : ℕ) : Bool :=
  cg i j || (i.beq u && j.beq v) || (i.beq v && j.beq u)

private def evalSub (cg : ℕ → ℕ → Bool) (wantB2 : Bool) : Bool :=
  if hasIndepAux cg 9 0 6 [] then true
  else
    let d0 := countLt 9 (cg 0)
    let d1 := countLt 9 (cg 1)
    let d2 := countLt 9 (cg 2)
    let d3 := countLt 9 (cg 3)
    let d4 := countLt 9 (cg 4)
    let d5 := countLt 9 (cg 5)
    let d6 := countLt 9 (cg 6)
    let d7 := countLt 9 (cg 7)
    let d8 := countLt 9 (cg 8)
    let md5 := d0.ble 3 && d1.ble 3 && d2.ble 3 && d3.ble 3 && d4.ble 3 &&
               d5.ble 3 && d6.ble 3 && d7.ble 3 && d8.ble 3
    if !wantB2 then
      if !md5 then false
      else
        let c5 := (if d0.beq 3 then 1 else 0) + (if d1.beq 3 then 1 else 0) +
                  (if d2.beq 3 then 1 else 0) + (if d3.beq 3 then 1 else 0) +
                  (if d4.beq 3 then 1 else 0) + (if d5.beq 3 then 1 else 0) +
                  (if d6.beq 3 then 1 else 0) + (if d7.beq 3 then 1 else 0) +
                  (if d8.beq 3 then 1 else 0)
        if c5.ble 1 then true
        else
          let dAt (i : ℕ) : ℕ :=
            if i.ble 4 then
              if i.ble 2 then (if i.ble 1 then (if i.ble 0 then d0 else d1) else d2)
              else (if i.ble 3 then d3 else d4)
            else
              if i.ble 6 then (if i.ble 5 then d5 else d6)
              else (if i.ble 7 then d7 else d8)
          let e7 := sumLt 9 (fun i =>
            if (dAt i).beq 1 then
              countLt 9 (fun j => !(i.beq j) && (dAt j).beq 1 && !(cg i j))
            else 0)
          !((4 * c5 + e7).beq 16)
    else
      if !md5 then true
      else
        let c5 := (if d0.beq 3 then 1 else 0) + (if d1.beq 3 then 1 else 0) +
                  (if d2.beq 3 then 1 else 0) + (if d3.beq 3 then 1 else 0) +
                  (if d4.beq 3 then 1 else 0) + (if d5.beq 3 then 1 else 0) +
                  (if d6.beq 3 then 1 else 0) + (if d7.beq 3 then 1 else 0) +
                  (if d8.beq 3 then 1 else 0)
        if c5.ble 1 then false
        else
          let dAt (i : ℕ) : ℕ :=
            if i.ble 4 then
              if i.ble 2 then (if i.ble 1 then (if i.ble 0 then d0 else d1) else d2)
              else (if i.ble 3 then d3 else d4)
            else
              if i.ble 6 then (if i.ble 5 then d5 else d6)
              else (if i.ble 7 then d7 else d8)
          let e7 := sumLt 9 (fun i =>
            if (dAt i).beq 1 then
              countLt 9 (fun j => !(i.beq j) && (dAt j).beq 1 && !(cg i j))
            else 0)
          (4 * c5 + e7).beq 16

private def checkLeaf (cAdj : ℕ → ℕ → Bool) (wantB2 : Bool) (nonedges : ℕ) (vs : List ℕ) : Bool :=
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    let vAt (i : ℕ) : ℕ :=
      if i.ble 4 then
        if i.ble 2 then (if i.ble 1 then (if i.ble 0 then v0 else v1) else v2)
        else (if i.ble 3 then v3 else v4)
      else
        if i.ble 6 then (if i.ble 5 then v5 else v6)
        else (if i.ble 7 then v7 else v8)
    let cg (i j : ℕ) : Bool := cAdj (vAt i) (vAt j)
    let skip := wantB2 && !(forallLt 9 (fun i => (countLt 9 (cg i)).ble 3))
    if skip then true
    else
      (6).ble nonedges &&
      hasIndepAux cg 9 0 6 [] &&
      (if nonedges.ble 7 then
        forallLt 9 (fun u => forallLt 9 (fun v =>
          if u.ble v && !(u.beq v) && !(cg u v) then
            evalSub (addNonEdge cg u v) wantB2
          else true))
      else true) &&
      (if nonedges.ble 6 then
        forallLt 9 (fun u1 => forallLt 9 (fun v1 =>
          if u1.ble v1 && !(u1.beq v1) && !(cg u1 v1) then
            let cg1 := addNonEdge cg u1 v1
            forallLt 9 (fun u2 => forallLt 9 (fun v2 =>
              if u2.ble v2 && !(u2.beq v2) &&
                 ((u1.ble u2 && !(u1.beq u2)) || (u1.beq u2 && v1.ble v2 && !(v1.beq v2))) &&
                 !(cg u2 v2) then
                evalSub (addNonEdge cg1 u2 v2) wantB2
              else true))
          else true))
      else true)
  | _ => false

private def dfs9 (cAdj : ℕ → ℕ → Bool) (wantB2 : Bool) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, 0, nonedges, vs =>
    if nonedges.ble 8 then checkLeaf cAdj wantB2 nonedges vs else true
  | 0, _, _ + 1, _, _ => true
  | fuel + 1, start, need + 1, nonedges, vs =>
    if !(nonedges.ble 8) then true
    else if fuel.ble need && !(fuel.beq need) then true
    else
      let add := countList (fun u => cAdj start u) vs
      dfs9 cAdj wantB2 fuel (start + 1) need (nonedges + add) (start :: vs) &&
      dfs9 cAdj wantB2 fuel (start + 1) (need + 1) nonedges vs

private lemma cert_b0_dense : dfs9 c0Adj false 17 0 9 0 [] = true := by
  decide +kernel

private lemma cert_b2_dense : dfs9 c2Adj true 17 0 9 0 [] = true := by
  decide +kernel

/- Section 2: Soundness of recursive Bool/Nat combinators -/

private lemma ble_iff_le (a b : ℕ) : a.ble b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

private lemma beq_iff_eq (a b : ℕ) : a.beq b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

private lemma beq_eq_false_iff (a b : ℕ) : a.beq b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beq_iff_eq]

private lemma listAll_eq_true {p : ℕ → Bool} {l : List ℕ} :
    listAll p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [listAll]
  | cons a t ih =>
    simp only [listAll, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private lemma forallLt_eq_true {n : ℕ} {p : ℕ → Bool} (h : forallLt n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [forallLt, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = k
    · exact he ▸ h.1
    · exact ih h.2 i (by omega)

private lemma countLt_eq_sum {n : ℕ} (p : ℕ → Bool) :
    countLt n p = ∑ i : Fin n, if p i.val = true then 1 else 0 := by
  induction n with
  | zero => simp [countLt]
  | succ k ih =>
    simp only [countLt, ih]
    rw [Fin.sum_univ_castSucc, add_comm]
    rfl

private lemma countLt_eq_card {n : ℕ} (p : ℕ → Bool) :
    countLt n p = (Finset.univ.filter (fun i : Fin n => p i.val = true)).card := by
  rw [countLt_eq_sum, Finset.card_filter]

private lemma sumLt_eq_sum {n : ℕ} (f : ℕ → ℕ) :
    sumLt n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumLt]
  | succ k ih =>
    simp only [sumLt, ih]
    rw [Fin.sum_univ_castSucc, add_comm]
    rfl

private lemma countList_eq_sum {p : ℕ → Bool} (l : List ℕ) :
    countList p l = ∑ i : Fin l.length, if p l[i.val] = true then 1 else 0 := by
  induction l with
  | nil => simp [countList]
  | cons a t ih =>
    simp only [countList, ih, List.length_cons]
    rw [Fin.sum_univ_succ]
    rfl

private lemma list_pairwise_lt_length_le :
    ∀ (l : List ℕ) (lo hi : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x < hi) →
      l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, hi, hp, hmem => by
    rw [List.pairwise_cons] at hp
    have ha := hmem a (List.mem_cons_self ..)
    have hrec := list_pairwise_lt_length_le t (a + 1) hi hp.2 (fun x hx => by
      have hx' := hmem x (List.mem_cons_of_mem _ hx)
      have hax := hp.1 x hx
      omega)
    simp only [List.length_cons]
    omega

/- Section 3: Soundness of `hasIndepAux` (both directions) -/

private lemma hasIndepAux_false_contra {cAdj : ℕ → ℕ → Bool} :
    ∀ (fuel start need : ℕ) (chosen : List ℕ),
      hasIndepAux cAdj fuel start need chosen = false →
      ∀ (rest : List ℕ), rest.length = need → rest.Pairwise (· < ·) →
        (∀ x ∈ rest, start ≤ x ∧ x < start + fuel) →
        (∀ x ∈ rest, ∀ y ∈ chosen, cAdj x y = false) →
        (∀ x ∈ rest, ∀ y ∈ rest, x ≠ y → cAdj x y = false) →
        False
  | _, _, 0, _, hfalse, _, _, _, _, _, _ => by
    simp [hasIndepAux] at hfalse
  | 0, start, need + 1, _, _, rest, hlen, _, hrange, _, _ => by
    cases rest with
    | nil => simp at hlen
    | cons a _ =>
      have := hrange a (List.mem_cons_self ..)
      omega
  | fuel + 1, start, need + 1, chosen, hfalse, rest, hlen, hpw, hrange, hch, hind => by
    have hlen_le := list_pairwise_lt_length_le rest start (start + (fuel + 1)) hpw hrange
    have hnot_lt : ¬ (fuel < need) := by omega
    have hcond : (fuel.ble need && !(fuel.beq need)) = false := by
      rw [Bool.and_eq_false_iff, Bool.not_eq_false']
      by_cases hle : fuel ≤ need
      · right; exact (beq_iff_eq _ _).mpr (by omega)
      · left; cases hb : fuel.ble need
        · rfl
        · exact absurd ((ble_iff_le _ _).mp hb) hle
    simp only [hasIndepAux, hcond, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hfalse
    obtain ⟨hbr1, hbr2⟩ := hfalse
    cases rest with
    | nil => simp at hlen
    | cons a t =>
      rw [List.pairwise_cons] at hpw
      have ha_range := hrange a (List.mem_cons_self ..)
      by_cases has : a = start
      · subst has
        have hall : listAll (fun u => !(cAdj a u)) chosen = true := by
          rw [listAll_eq_true]
          intro y hy
          simp [hch a (List.mem_cons_self ..) y hy]
        simp only [hall, ↓reduceIte] at hbr1
        exact hasIndepAux_false_contra fuel (a + 1) need (a :: chosen) hbr1 t
          (by simpa using hlen) hpw.2
          (fun x hx => by
            have hx' := hrange x (List.mem_cons_of_mem _ hx)
            have hax := hpw.1 x hx
            omega)
          (fun x hx y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hind x (List.mem_cons_of_mem _ hx) y (List.mem_cons_self ..) (by have := hpw.1 x hx; omega)
            · exact hch x (List.mem_cons_of_mem _ hx) y hy')
          (fun x hx y hy hne => hind x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne)
      · exact hasIndepAux_false_contra fuel (start + 1) (need + 1) chosen hbr2 (a :: t)
          hlen (List.pairwise_cons.mpr hpw)
          (fun x hx => by
            have hx' := hrange x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · have := hpw.1 x hxt; omega)
          hch hind

private lemma hasIndepAux_true_exists {cAdj : ℕ → ℕ → Bool} :
    ∀ (fuel start need : ℕ) (chosen : List ℕ),
      (∀ i < start + fuel, ∀ j < start + fuel, cAdj i j = cAdj j i) →
      hasIndepAux cAdj fuel start need chosen = true →
      (∀ x ∈ chosen, x < start) →
      (∀ x ∈ chosen, ∀ y ∈ chosen, x ≠ y → cAdj x y = false) →
      chosen.Nodup →
      ∃ full : List ℕ, full.length = chosen.length + need ∧ full.Nodup ∧
        (∀ x ∈ full, x < start + fuel) ∧
        (∀ x ∈ full, ∀ y ∈ full, x ≠ y → cAdj x y = false)
  | _, start, 0, chosen, _, _, hlt, hind, hnd =>
    ⟨chosen, by simp, hnd, fun x hx => by have := hlt x hx; omega, hind⟩
  | 0, _, _ + 1, _, _, htrue, _, _, _ => by
    simp [hasIndepAux] at htrue
  | fuel + 1, start, need + 1, chosen, hsym, htrue, hlt, hind, hnd => by
    have hsym' : ∀ i < (start + 1) + fuel, ∀ j < (start + 1) + fuel, cAdj i j = cAdj j i :=
      fun i hi j hj => hsym i (by omega) j (by omega)
    simp only [hasIndepAux] at htrue
    split at htrue
    · simp at htrue
    · rw [Bool.or_eq_true] at htrue
      rcases htrue with hbr1 | hbr2
      · split at hbr1
        · rename_i hall
          rw [listAll_eq_true] at hall
          have hnotmem : start ∉ chosen := fun hm => by have := hlt start hm; omega
          have hnd' : (start :: chosen).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
          have hlt' : ∀ x ∈ start :: chosen, x < start + 1 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · have := hlt x hx'; omega
          have hind' : ∀ x ∈ start :: chosen, ∀ y ∈ start :: chosen, x ≠ y → cAdj x y = false := by
            intro x hx y hy hne
            rcases List.mem_cons.mp hx with rfl | hx' <;>
              rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hne
            · have := hall y hy'; simpa using this
            · have := hall x hx'
              rw [hsym x (by have := hlt x hx'; omega) y (by omega)]
              simpa using this
            · exact hind x hx' y hy' hne
          obtain ⟨full, hflen, hfnd, hflt, hfind⟩ :=
            hasIndepAux_true_exists fuel (start + 1) need (start :: chosen) hsym' hbr1 hlt' hind' hnd'
          exact ⟨full, by simp only [List.length_cons] at hflen; omega, hfnd,
            fun x hx => by have := hflt x hx; omega, hfind⟩
        · simp at hbr1
      · obtain ⟨full, hflen, hfnd, hflt, hfind⟩ :=
          hasIndepAux_true_exists fuel (start + 1) (need + 1) chosen hsym' hbr2
            (fun x hx => by have := hlt x hx; omega) hind hnd
        exact ⟨full, hflen, hfnd, fun x hx => by have := hflt x hx; omega, hfind⟩

private lemma b1_cliqueFree_six : (hostC 1)ᶜ.CliqueFree 6 := by
  intro S hS
  obtain ⟨hScl, hScard⟩ := hS
  let rest : List ℕ := (S.sort (· ≤ ·)).map Fin.val
  have hlen : rest.length = 6 := by simp [rest, hScard]
  have hpw : rest.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    have hlt := (hp.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    exact List.pairwise_map.mpr (hlt.imp (fun h => h))
  have hrange : ∀ x ∈ rest, 0 ≤ x ∧ x < 17 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.zero_le _, v.isLt⟩
  have hind : ∀ x ∈ rest, ∀ y ∈ rest, x ≠ y → c1Adj x y = false := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have huS : u ∈ S := (Finset.mem_sort (· ≤ ·)).mp hu
    have hvS : v ∈ S := (Finset.mem_sort (· ≤ ·)).mp hv
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    have hadj : (hostC 1)ᶜ.Adj u v := hScl huS hvS huv
    have hnot : ¬ (hostC 1).Adj u v := hadj.2
    rw [c1Adj_iff] at hnot
    cases hc : c1Adj u.val v.val
    · rfl
    · exact absurd hc hnot
  exact hasIndepAux_false_contra 17 0 6 [] cert_b1_no_k6 rest hlen hpw hrange
    (by simp) hind

private lemma cliqueFree_of_hasIndepAux_true {G : SimpleGraph (Fin 9)} {cg : ℕ → ℕ → Bool}
    (hsym : ∀ i < 9, ∀ j < 9, cg i j = cg j i)
    (hcg : ∀ i j : Fin 9, G.Adj i j ↔ i ≠ j ∧ cg i.val j.val = false)
    (htrue : hasIndepAux cg 9 0 6 [] = true) : ¬ G.CliqueFree 6 := by
  intro hcf
  obtain ⟨full, hflen, hfnd, hflt, hfind⟩ :=
    hasIndepAux_true_exists 9 0 6 [] (by simpa using hsym) htrue (by simp) (by simp) List.nodup_nil
  simp only [List.length_nil, zero_add] at hflen hflt
  let S : Finset (Fin 9) := Finset.univ.filter (fun v : Fin 9 => v.val ∈ full)
  have hScard : S.card = 6 := by
    have hbij : full.toFinset.card = S.card := by
      refine Finset.card_bij (fun x hx => ⟨x, hflt x (List.mem_toFinset.mp hx)⟩) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩
      · intro x₁ _ x₂ _ h
        exact congrArg Fin.val h
      · intro v hv
        exact ⟨v.val, List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2, rfl⟩
    rw [← hbij, List.toFinset_card_of_nodup hfnd, hflen]
  have hScl : G.IsClique (S : Set (Fin 9)) := by
    intro u hu v hv huv
    have hu' : u.val ∈ full := (Finset.mem_filter.mp hu).2
    have hv' : v.val ∈ full := (Finset.mem_filter.mp hv).2
    exact (hcg u v).mpr ⟨huv, hfind u.val hu' v.val hv' (fun h => huv (Fin.ext h))⟩
  exact hcf S ⟨hScl, hScard⟩

/- Section 4: Soundness of `dfs9` and non-edge counting -/

private def pairCount (cAdj : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: xs => countList (fun u => cAdj x u) xs + pairCount cAdj xs

private lemma pairCount_append_ge (cAdj : ℕ → ℕ → Bool) (l₁ l₂ : List ℕ) :
    pairCount cAdj l₂ ≤ pairCount cAdj (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, pairCount]
    omega

private lemma dfs9_sound {cAdj : ℕ → ℕ → Bool} {wantB2 : Bool} :
    ∀ (fuel start need nonedges : ℕ) (vs : List ℕ),
      dfs9 cAdj wantB2 fuel start need nonedges vs = true →
      nonedges = pairCount cAdj vs →
      ∀ (rest : List ℕ), rest.length = need → rest.Pairwise (· < ·) →
        (∀ x ∈ rest, start ≤ x ∧ x < start + fuel) →
        pairCount cAdj (rest.reverse ++ vs) ≤ 8 →
        checkLeaf cAdj wantB2 (pairCount cAdj (rest.reverse ++ vs)) (rest.reverse ++ vs) = true
  | _, _, 0, nonedges, vs, hok, hne, rest, hlen, _, _, hle => by
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.reverse_nil, List.nil_append] at hle ⊢
      rw [hne] at hok
      have h8 : (pairCount cAdj vs).ble 8 = true := (ble_iff_le _ _).mpr hle
      simpa [dfs9, h8] using hok
  | 0, start, need + 1, _, _, _, _, rest, hlen, _, hrange, _ => by
    cases rest with
    | nil => simp at hlen
    | cons a _ =>
      have := hrange a (List.mem_cons_self ..)
      omega
  | fuel + 1, start, need + 1, nonedges, vs, hok, hne, rest, hlen, hpw, hrange, hle => by
    have hnon_le : nonedges ≤ 8 := by
      rw [hne]
      exact (pairCount_append_ge cAdj rest.reverse vs).trans hle
    have hlen_le := list_pairwise_lt_length_le rest start (start + (fuel + 1)) hpw hrange
    have h8 : nonedges.ble 8 = true := (ble_iff_le _ _).mpr hnon_le
    have hcond : (fuel.ble need && !(fuel.beq need)) = false := by
      rw [Bool.and_eq_false_iff, Bool.not_eq_false']
      by_cases hle : fuel ≤ need
      · right; exact (beq_iff_eq _ _).mpr (by omega)
      · left; cases hb : fuel.ble need
        · rfl
        · exact absurd ((ble_iff_le _ _).mp hb) hle
    simp only [dfs9, h8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond, Bool.and_eq_true] at hok
    obtain ⟨hbr1, hbr2⟩ := hok
    cases rest with
    | nil => simp at hlen
    | cons a t =>
      rw [List.pairwise_cons] at hpw
      have ha_range := hrange a (List.mem_cons_self ..)
      by_cases has : a = start
      · subst has
        have hrev : (a :: t).reverse ++ vs = t.reverse ++ (a :: vs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at hle ⊢
        have hne' : nonedges + countList (fun u => cAdj a u) vs = pairCount cAdj (a :: vs) := by
          simp only [pairCount, hne]
          omega
        exact dfs9_sound fuel (a + 1) need _ (a :: vs) hbr1 hne' t
          (by simpa using hlen) hpw.2
          (fun x hx => by
            have hx' := hrange x (List.mem_cons_of_mem _ hx)
            have hax := hpw.1 x hx
            omega)
          hle
      · exact dfs9_sound fuel (start + 1) (need + 1) nonedges vs hbr2 hne (a :: t)
          hlen (List.pairwise_cons.mpr hpw)
          (fun x hx => by
            have hx' := hrange x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · have := hpw.1 x hxt; omega)
          hle

private lemma two_mul_pairCount {cAdj : ℕ → ℕ → Bool} {B : ℕ}
    (hsym : ∀ i < B, ∀ j < B, cAdj i j = cAdj j i) (hirr : ∀ i < B, cAdj i i = false) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < B) →
      2 * pairCount cAdj l =
        ∑ i : Fin l.length, ∑ j : Fin l.length, if cAdj l[i.val] l[j.val] = true then 1 else 0
  | [], _ => by simp [pairCount]
  | a :: t, hlt => by
    have ha : a < B := hlt a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x < B := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [pairCount, List.length_cons]
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (t.length + 1),
        if cAdj (a :: t)[(0 : Fin (t.length + 1)).val] (a :: t)[j.val] = true then 1 else 0) =
        countList (fun u => cAdj a u) t := by
      rw [Fin.sum_univ_succ, countList_eq_sum]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        hirr a ha, Bool.false_eq_true, ↓reduceIte, zero_add]
      rfl
    have hrest : (∑ i : Fin t.length, ∑ j : Fin (t.length + 1),
        if cAdj (a :: t)[i.succ.val] (a :: t)[j.val] = true then 1 else 0) =
        countList (fun u => cAdj a u) t +
        ∑ i : Fin t.length, ∑ j : Fin t.length, if cAdj t[i.val] t[j.val] = true then 1 else 0 := by
      have hsplit : ∀ i : Fin t.length,
          (∑ j : Fin (t.length + 1),
            if cAdj (a :: t)[i.succ.val] (a :: t)[j.val] = true then 1 else 0) =
          (if cAdj a t[i.val] = true then 1 else 0) +
          (∑ j : Fin t.length, if cAdj t[i.val] t[j.val] = true then 1 else 0) := by
        intro i
        rw [Fin.sum_univ_succ]
        have hi : t[i.val] < B := ht t[i.val] (List.getElem_mem _)
        simp [hsym t[i.val] hi a ha]
      simp_rw [hsplit, Finset.sum_add_distrib, ← countList_eq_sum]
    have ih := two_mul_pairCount hsym hirr t ht
    rw [h0, hrest]
    omega

/- Section 5: Graph invariants on `Fin 9` and isomorphism transfer -/

private def minDeg5 (H : SimpleGraph (Fin 9)) [DecidableRel H.Adj] : Prop :=
  ∀ v : Fin 9, 5 ≤ H.degree v

private def c5 (H : SimpleGraph (Fin 9)) [DecidableRel H.Adj] : ℕ :=
  (Finset.univ.filter (fun v : Fin 9 => H.degree v = 5)).card

private def e7dir (H : SimpleGraph (Fin 9)) [DecidableRel H.Adj] : ℕ :=
  ∑ u : Fin 9, ∑ v : Fin 9, if H.degree u = 7 ∧ H.degree v = 7 ∧ H.Adj u v then 1 else 0

private def isB2Sig (H : SimpleGraph (Fin 9)) [DecidableRel H.Adj] : Prop :=
  2 ≤ c5 H ∧ 4 * c5 H + e7dir H = 16

private lemma minDeg5_iso {H D : SimpleGraph (Fin 9)} [DecidableRel H.Adj] [DecidableRel D.Adj]
    (e : H ≃g D) : minDeg5 H ↔ minDeg5 D := by
  constructor
  · intro h v
    have := h (e.symm v)
    simpa [e.degree_eq] using this
  · intro h v
    have := h (e v)
    simpa [e.degree_eq] using this

private lemma c5_iso {H D : SimpleGraph (Fin 9)} [DecidableRel H.Adj] [DecidableRel D.Adj]
    (e : H ≃g D) : c5 H = c5 D := by
  dsimp only [c5]
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    simpa [e.degree_eq] using hv
  · intro u _ v _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e.degree_eq] using hw⟩,
      e.apply_symm_apply w⟩

private lemma e7dir_iso {H D : SimpleGraph (Fin 9)} [DecidableRel H.Adj] [DecidableRel D.Adj]
    (e : H ≃g D) : e7dir H = e7dir D := by
  dsimp only [e7dir]
  rw [← e.toEquiv.sum_comp (fun u => ∑ v : Fin 9,
    if D.degree u = 7 ∧ D.degree v = 7 ∧ D.Adj u v then 1 else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [RelIso.coe_fn_toEquiv]
  rw [← e.toEquiv.sum_comp (fun v =>
    if D.degree (e u) = 7 ∧ D.degree v = 7 ∧ D.Adj (e u) v then 1 else 0)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [e.degree_eq, e.map_rel_iff]

private lemma isB2Sig_iso {H D : SimpleGraph (Fin 9)} [DecidableRel H.Adj] [DecidableRel D.Adj]
    (e : H ≃g D) : isB2Sig H ↔ isB2Sig D := by
  dsimp only [isB2Sig]
  rw [c5_iso e, e7dir_iso e]

private lemma cliqueFree_iso {H D : SimpleGraph (Fin 9)} (e : H ≃g D) :
    H.CliqueFree 6 ↔ D.CliqueFree 6 := by
  have dir : ∀ {A B : SimpleGraph (Fin 9)}, (A ≃g B) → B.CliqueFree 6 → A.CliqueFree 6 := by
    intro A B iso hB S ⟨hScl, hSc⟩
    refine hB (S.map iso.toEquiv.toEmbedding) ⟨?_, by simp [hSc]⟩
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact iso.map_rel_iff.mpr (hScl hu hv (fun h => hne (congrArg iso.toEquiv.toEmbedding h)))
  exact ⟨dir e.symm, dir e⟩

/- Section 6: Connecting `evalSub` and `checkLeaf` to `H ≤ G` on `Fin 9` -/

private lemma deg_add_cdeg {H : SimpleGraph (Fin 9)} [DecidableRel H.Adj] {ch : ℕ → ℕ → Bool}
    (hch : ∀ i j : Fin 9, H.Adj i j ↔ i ≠ j ∧ ch i.val j.val = false)
    (hirr : ∀ i : Fin 9, ch i.val i.val = false) (i : Fin 9) :
    H.degree i + countLt 9 (ch i.val) = 8 := by
  rw [countLt_eq_card]
  have hdeg : H.degree i = (Finset.univ.filter (fun j : Fin 9 => H.Adj i j)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 9 => H.Adj i j))
      (Finset.univ.filter (fun j : Fin 9 => ch i.val j.val = true)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := ((hch i j).mp (Finset.mem_filter.mp hj1).2).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rw [h1] at h2
    simp at h2
  have hunion : Finset.univ.filter (fun j : Fin 9 => H.Adj i j) ∪
      Finset.univ.filter (fun j : Fin 9 => ch i.val j.val = true) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (hadj | htrue)
      · exact (hadj.ne).symm
      · rintro rfl; rw [hirr] at htrue; simp at htrue
    · intro hne
      cases hc : ch i.val j.val
      · exact Or.inl ((hch i j).mpr ⟨hne.symm, hc⟩)
      · exact Or.inr rfl
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

private lemma evalSub_sound {H : SimpleGraph (Fin 9)} [DecidableRel H.Adj] {ch : ℕ → ℕ → Bool}
    {wantB2 : Bool}
    (hsym : ∀ i < 9, ∀ j < 9, ch i j = ch j i)
    (hirr : ∀ i : Fin 9, ch i.val i.val = false)
    (hch : ∀ i j : Fin 9, H.Adj i j ↔ i ≠ j ∧ ch i.val j.val = false)
    (hcf : H.CliqueFree 6)
    (heval : evalSub ch wantB2 = true) :
    (wantB2 = false → minDeg5 H ∧ ¬ isB2Sig H) ∧
    (wantB2 = true → minDeg5 H → isB2Sig H) := by
  have hnoK6 : hasIndepAux ch 9 0 6 [] = false := by
    cases hk : hasIndepAux ch 9 0 6 []
    · rfl
    · exact absurd hcf (cliqueFree_of_hasIndepAux_true hsym hch hk)
  have hdeg : ∀ i : Fin 9, countLt 9 (ch i.val) = 8 - H.degree i := by
    intro i
    have := deg_add_cdeg hch hirr i
    omega
  have hd_le3 : ∀ i : Fin 9, (countLt 9 (ch i.val)).ble 3 = true ↔ 5 ≤ H.degree i := by
    intro i
    rw [ble_iff_le, hdeg i]
    have hle8 : H.degree i ≤ 8 := by have := deg_add_cdeg hch hirr i; omega
    omega
  have hd_eq3 : ∀ i : Fin 9, (countLt 9 (ch i.val)).beq 3 = true ↔ H.degree i = 5 := by
    intro i
    rw [beq_iff_eq, hdeg i]
    have hle8 : H.degree i ≤ 8 := by have := deg_add_cdeg hch hirr i; omega
    omega
  have hd_eq1 : ∀ i : Fin 9, (countLt 9 (ch i.val)).beq 1 = true ↔ H.degree i = 7 := by
    intro i
    rw [beq_iff_eq, hdeg i]
    have hle8 : H.degree i ≤ 8 := by have := deg_add_cdeg hch hirr i; omega
    omega
  let dAt (i : ℕ) : ℕ :=
    if i.ble 4 then
      if i.ble 2 then (if i.ble 1 then (if i.ble 0 then countLt 9 (ch 0) else countLt 9 (ch 1)) else countLt 9 (ch 2))
      else (if i.ble 3 then countLt 9 (ch 3) else countLt 9 (ch 4))
    else
      if i.ble 6 then (if i.ble 5 then countLt 9 (ch 5) else countLt 9 (ch 6))
      else (if i.ble 7 then countLt 9 (ch 7) else countLt 9 (ch 8))
  have hdAt_eq : ∀ i : Fin 9, dAt i.val = countLt 9 (ch i.val) := by
    intro i; fin_cases i <;> rfl
  have hmd5_iff :
      ((countLt 9 (ch 0)).ble 3 && (countLt 9 (ch 1)).ble 3 && (countLt 9 (ch 2)).ble 3 &&
       (countLt 9 (ch 3)).ble 3 && (countLt 9 (ch 4)).ble 3 && (countLt 9 (ch 5)).ble 3 &&
       (countLt 9 (ch 6)).ble 3 && (countLt 9 (ch 7)).ble 3 && (countLt 9 (ch 8)).ble 3) = true ↔
      minDeg5 H := by
    simp only [Bool.and_eq_true]
    constructor
    · intro h i
      fin_cases i
      · exact (hd_le3 0).mp h.1.1.1.1.1.1.1.1
      · exact (hd_le3 1).mp h.1.1.1.1.1.1.1.2
      · exact (hd_le3 2).mp h.1.1.1.1.1.1.2
      · exact (hd_le3 3).mp h.1.1.1.1.1.2
      · exact (hd_le3 4).mp h.1.1.1.1.2
      · exact (hd_le3 5).mp h.1.1.1.2
      · exact (hd_le3 6).mp h.1.1.2
      · exact (hd_le3 7).mp h.1.2
      · exact (hd_le3 8).mp h.2
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨(hd_le3 0).mpr (h 0), (hd_le3 1).mpr (h 1)⟩, (hd_le3 2).mpr (h 2)⟩,
        (hd_le3 3).mpr (h 3)⟩, (hd_le3 4).mpr (h 4)⟩, (hd_le3 5).mpr (h 5)⟩,
        (hd_le3 6).mpr (h 6)⟩, (hd_le3 7).mpr (h 7)⟩, (hd_le3 8).mpr (h 8)⟩
  have hc5_eq :
      ((if (countLt 9 (ch 0)).beq 3 then 1 else 0) + (if (countLt 9 (ch 1)).beq 3 then 1 else 0) +
       (if (countLt 9 (ch 2)).beq 3 then 1 else 0) + (if (countLt 9 (ch 3)).beq 3 then 1 else 0) +
       (if (countLt 9 (ch 4)).beq 3 then 1 else 0) + (if (countLt 9 (ch 5)).beq 3 then 1 else 0) +
       (if (countLt 9 (ch 6)).beq 3 then 1 else 0) + (if (countLt 9 (ch 7)).beq 3 then 1 else 0) +
       (if (countLt 9 (ch 8)).beq 3 then 1 else 0)) = c5 H := by
    have hsum9 : ∀ f : Fin 9 → ℕ,
        ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
      intro f
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
      rfl
    dsimp only [c5]
    rw [Finset.card_filter, hsum9]
    have hterm : ∀ (k : ℕ) (hk : k < 9),
        (if (countLt 9 (ch k)).beq 3 = true then 1 else 0) =
        (if H.degree ⟨k, hk⟩ = 5 then 1 else 0) := by
      intro k hk
      by_cases h : H.degree ⟨k, hk⟩ = 5
      · simp [h, (hd_eq3 ⟨k, hk⟩).mpr h]
      · have hf : (countLt 9 (ch k)).beq 3 = false := by
          cases hb : (countLt 9 (ch k)).beq 3
          · rfl
          · exact absurd ((hd_eq3 ⟨k, hk⟩).mp hb) h
        simp [h, hf]
    rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
      hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide),
      hterm 8 (by decide)]
    rfl
  have he7_eq :
      sumLt 9 (fun i =>
        if (dAt i).beq 1 then
          countLt 9 (fun j => !(i.beq j) && (dAt j).beq 1 && !(ch i j))
        else 0) = e7dir H := by
    rw [sumLt_eq_sum]
    dsimp only [e7dir]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdAt_eq i]
    by_cases hi7 : H.degree i = 7
    · have hb : (countLt 9 (ch i.val)).beq 1 = true := (hd_eq1 i).mpr hi7
      rw [hb]
      simp only [↓reduceIte, countLt_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdAt_eq j]
      by_cases hij : H.degree j = 7 ∧ H.Adj i j
      · have h1 : i.val.beq j.val = false := by
          cases h : i.val.beq j.val
          · rfl
          · exfalso; exact hij.2.ne (Fin.ext ((beq_iff_eq _ _).mp h))
        have h2 : (countLt 9 (ch j.val)).beq 1 = true := (hd_eq1 j).mpr hij.1
        have h3 : ch i.val j.val = false := ((hch i j).mp hij.2).2
        simp [hi7, hij.1, hij.2, h1, h2, h3]
      · have hnot : ¬ (H.degree i = 7 ∧ H.degree j = 7 ∧ H.Adj i j) := fun h => hij ⟨h.2.1, h.2.2⟩
        have hb0 : (!(i.val.beq j.val) && (countLt 9 (ch j.val)).beq 1 && !(ch i.val j.val)) = false := by
          by_contra h
          simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at h
          have hne : i ≠ j := fun he => by
            have : i.val.beq j.val = true := (beq_iff_eq _ _).mpr (congrArg Fin.val he)
            rw [this] at h; simp at h
          exact hij ⟨(hd_eq1 j).mp h.1.2, (hch i j).mpr ⟨hne, h.2⟩⟩
        simp [hnot, hb0]
    · have hb : (countLt 9 (ch i.val)).beq 1 = false := by
        cases h : (countLt 9 (ch i.val)).beq 1
        · rfl
        · exact absurd ((hd_eq1 i).mp h) hi7
      simp [hb, hi7]
  dsimp only [dAt] at he7_eq
  dsimp only [evalSub] at heval
  rw [hnoK6] at heval
  simp only [Bool.false_eq_true, ↓reduceIte] at heval
  constructor
  · intro hw
    subst hw
    simp only [Bool.not_false, ↓reduceIte] at heval
    by_cases hmd : minDeg5 H
    · have hmdB := hmd5_iff.mpr hmd
      simp only [hmdB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      refine ⟨hmd, ?_⟩
      intro ⟨hc5_2, h4c5⟩
      have hc5not1 : (c5 H).ble 1 = false := by
        cases h : (c5 H).ble 1
        · rfl
        · have := (ble_iff_le _ _).mp h; omega
      rw [hc5_eq] at heval
      simp only [hc5not1, Bool.false_eq_true, ↓reduceIte] at heval
      rw [he7_eq] at heval
      have h16 : (4 * c5 H + e7dir H).beq 16 = true := (beq_iff_eq _ _).mpr h4c5
      rw [h16] at heval
      simp at heval
    · have hmdB : ((countLt 9 (ch 0)).ble 3 && (countLt 9 (ch 1)).ble 3 && (countLt 9 (ch 2)).ble 3 &&
         (countLt 9 (ch 3)).ble 3 && (countLt 9 (ch 4)).ble 3 && (countLt 9 (ch 5)).ble 3 &&
         (countLt 9 (ch 6)).ble 3 && (countLt 9 (ch 7)).ble 3 && (countLt 9 (ch 8)).ble 3) = false := by
        cases h : ((countLt 9 (ch 0)).ble 3 && (countLt 9 (ch 1)).ble 3 && (countLt 9 (ch 2)).ble 3 &&
          (countLt 9 (ch 3)).ble 3 && (countLt 9 (ch 4)).ble 3 && (countLt 9 (ch 5)).ble 3 &&
          (countLt 9 (ch 6)).ble 3 && (countLt 9 (ch 7)).ble 3 && (countLt 9 (ch 8)).ble 3)
        · rfl
        · exact absurd (hmd5_iff.mp h) hmd
      simp only [hmdB, Bool.not_false, ↓reduceIte] at heval
      simp at heval
  · intro hw hmd
    subst hw
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hmdB := hmd5_iff.mpr hmd
    simp only [hmdB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    rw [hc5_eq] at heval
    by_cases hc5_1 : c5 H ≤ 1
    · have hb : (c5 H).ble 1 = true := (ble_iff_le _ _).mpr hc5_1
      simp [hb] at heval
    · have hb : (c5 H).ble 1 = false := by
        cases h : (c5 H).ble 1
        · rfl
        · exact absurd ((ble_iff_le _ _).mp h) hc5_1
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      rw [he7_eq] at heval
      exact ⟨by omega, (beq_iff_eq _ _).mp heval⟩

private lemma edge_to_ordered_pair {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj] {e : Sym2 (Fin 9)}
    (he : e ∈ G.edgeFinset) :
    ∃ u v : Fin 9, u.val < v.val ∧ G.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := by simpa using SimpleGraph.mem_edgeFinset.mp he
    have hne : a ≠ b := hadj.ne
    by_cases hlt : a.val < b.val
    · exact ⟨a, b, hlt, hadj, rfl⟩
    · exact ⟨b, a, by omega, hadj.symm, Sym2.eq_swap⟩

private lemma addNonEdge_symm {cg : ℕ → ℕ → Bool} (hsym : ∀ i < 9, ∀ j < 9, cg i j = cg j i)
    (u v : ℕ) :
    ∀ i < 9, ∀ j < 9, addNonEdge cg u v i j = addNonEdge cg u v j i := by
  intro i hi j hj
  dsimp only [addNonEdge]
  rw [hsym i hi j hj]
  cases cg j i <;> cases i.beq u <;> cases j.beq v <;> cases i.beq v <;> cases j.beq u <;> rfl

private lemma addNonEdge_eq_false_iff {cg : ℕ → ℕ → Bool} {u v i j : ℕ} :
    addNonEdge cg u v i j = false ↔
      cg i j = false ∧ ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  dsimp only [addNonEdge]
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff]
  tauto

private lemma addNonEdge_irrefl {cg : ℕ → ℕ → Bool} (hirr : ∀ i : Fin 9, cg i.val i.val = false)
    {u v : ℕ} (huv : u ≠ v) :
    ∀ i : Fin 9, addNonEdge cg u v i.val i.val = false := by
  intro i
  dsimp only [addNonEdge]
  rw [hirr i]
  by_cases hu : i.val = u
  · have hv : i.val.beq v = false := by
      cases h : i.val.beq v
      · rfl
      · exact absurd (hu.symm.trans ((beq_iff_eq _ _).mp h)) huv
    simp [hv]
  · have hu' : i.val.beq u = false := by
      cases h : i.val.beq u
      · rfl
      · exact absurd ((beq_iff_eq _ _).mp h) hu
    simp [hu']

private lemma host_spec {a : Fin 3} {cAdj : ℕ → ℕ → Bool} {wantB2 : Bool}
    (hcAdj_iff : ∀ i j : Fin 17, (hostC a).Adj i j ↔ cAdj i.val j.val = true)
    (hcert : dfs9 cAdj wantB2 17 0 9 0 [] = true)
    (f : Fin 9 ↪ Fin 17)
    (D : SimpleGraph (Fin 9)) [DecidableRel D.Adj]
    (hDle : D ≤ (hostC a)ᶜ.comap f)
    (hDe : 28 ≤ D.edgeFinset.card)
    (hDcf : D.CliqueFree 6) :
    (wantB2 = false → minDeg5 D ∧ ¬ isB2Sig D) ∧
    (wantB2 = true → minDeg5 D → isB2Sig D) := by
  classical
  have hsym17 : ∀ i < 17, ∀ j < 17, cAdj i j = cAdj j i := by
    intro i hi j hj
    have h1 := hcAdj_iff ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := hcAdj_iff ⟨j, hj⟩ ⟨i, hi⟩
    cases hc1 : cAdj i j <;> cases hc2 : cAdj j i <;> simp_all [SimpleGraph.adj_comm]
  have hirr17 : ∀ i < 17, cAdj i i = false := by
    intro i hi
    have h1 := hcAdj_iff ⟨i, hi⟩ ⟨i, hi⟩
    cases hc : cAdj i i
    · rfl
    · exact absurd (h1.mpr hc) ((hostC a).loopless.irrefl ⟨i, hi⟩)
  let S : Finset (Fin 17) := Finset.univ.map f
  have hSc : S.card = 9 := by simp [S]
  let l_inc : List (Fin 17) := S.sort (· ≤ ·)
  have hl_len : l_inc.length = 9 := by simp [l_inc, hSc]
  let l_dec : List (Fin 17) := l_inc.reverse
  have hld_len : l_dec.length = 9 := by simp [l_dec, hl_len]
  have hld_nd : l_dec.Nodup := List.nodup_reverse.mpr (Finset.sort_nodup S (· ≤ ·))
  let g : Fin 9 ↪ Fin 17 :=
    ⟨fun i => l_dec[i.val]'(by omega), fun i j h => by
      have hinj := List.nodup_iff_injective_getElem.mp hld_nd
      have heq := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h
      exact Fin.ext (by simpa using congrArg Fin.val heq)⟩
  have hS_eq : ∀ i : Fin 9, ∃ j : Fin 9, g j = f i := by
    intro i
    have hmem : f i ∈ l_dec := by
      rw [List.mem_reverse, Finset.mem_sort]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, by omega⟩, heq⟩
  choose σ_fn hσ_fn using hS_eq
  have hσ_inj : Function.Injective σ_fn := fun i j h => by
    apply f.injective
    rw [← hσ_fn i, ← hσ_fn j, h]
  let σ : Equiv.Perm (Fin 9) := Equiv.ofBijective σ_fn ((Finite.injective_iff_bijective).mp hσ_inj)
  have hf_eq : ∀ i, f i = g (σ i) := fun i => (hσ_fn i).symm
  let G : SimpleGraph (Fin 9) := (hostC a)ᶜ.comap g
  let H : SimpleGraph (Fin 9) := D.comap σ.symm
  let iso : H ≃g D := SimpleGraph.Iso.comap σ.symm D
  have hHle : H ≤ G := by
    intro u v huv
    have h1 : D.Adj (σ.symm u) (σ.symm v) := huv
    have h2 : (hostC a)ᶜ.Adj (f (σ.symm u)) (f (σ.symm v)) := hDle h1
    simpa [G, hf_eq] using h2
  have hHe : 28 ≤ H.edgeFinset.card := by
    rw [iso.card_edgeFinset_eq]; exact hDe
  have hHcf : H.CliqueFree 6 := (cliqueFree_iso iso).mpr hDcf
  let rest : List ℕ := l_inc.map Fin.val
  have hrest_len : rest.length = 9 := by simp [rest, hl_len]
  have hrest_pw : rest.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact List.pairwise_map.mpr ((hp.and hnd).imp (fun h => Fin.lt_def.mp (lt_of_le_of_ne h.1 h.2)))
  have hrest_range : ∀ x ∈ rest, 0 ≤ x ∧ x < 17 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.zero_le _, v.isLt⟩
  let vs : List ℕ := rest.reverse
  have hvs_eq : vs = l_dec.map Fin.val := by simp [vs, rest, l_dec, List.map_reverse]
  have hvs_len : vs.length = 9 := by simp [vs, hrest_len]
  have hvs_get : ∀ i : Fin 9, vs[i.val]'(by omega) = (g i).val := by
    intro i
    simp only [hvs_eq, List.getElem_map]
    rfl
  match hvs_match : vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8] =>
    let vAt (i : ℕ) : ℕ :=
      if i.ble 4 then
        if i.ble 2 then (if i.ble 1 then (if i.ble 0 then v0 else v1) else v2)
        else (if i.ble 3 then v3 else v4)
      else
        if i.ble 6 then (if i.ble 5 then v5 else v6)
        else (if i.ble 7 then v7 else v8)
    have hvAt_eq : ∀ i : Fin 9, vAt i.val = (g i).val := by
      intro i
      have hgi : vs.getD i.val 0 = (g i).val := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hvs_get i
      rw [hvs_match] at hgi
      fin_cases i <;> simpa [vAt] using hgi
    let cg (i j : ℕ) : Bool := cAdj (vAt i) (vAt j)
    have hcg_sym : ∀ i < 9, ∀ j < 9, cg i j = cg j i := by
      intro i hi j hj
      dsimp only [cg]
      rw [hvAt_eq ⟨i, hi⟩, hvAt_eq ⟨j, hj⟩]
      exact hsym17 _ (g ⟨i, hi⟩).isLt _ (g ⟨j, hj⟩).isLt
    have hcg_irr : ∀ i : Fin 9, cg i.val i.val = false := by
      intro i
      dsimp only [cg]
      rw [hvAt_eq i]
      exact hirr17 _ (g i).isLt
    have hcg_adj : ∀ i j : Fin 9, G.Adj i j ↔ i ≠ j ∧ cg i.val j.val = false := by
      intro i j
      simp only [G, SimpleGraph.comap_adj, SimpleGraph.compl_adj, cg, hvAt_eq]
      constructor
      · rintro ⟨hne, hnot⟩
        refine ⟨fun h => hne (congrArg g h), ?_⟩
        rw [hcAdj_iff] at hnot
        cases hc : cAdj (g i).val (g j).val
        · rfl
        · exact absurd hc hnot
      · rintro ⟨hne, hf⟩
        refine ⟨fun h => hne (g.injective h), ?_⟩
        rw [hcAdj_iff, hf]
        simp
    have hvs_lt : ∀ x ∈ vs, x < 17 := by
      intro x hx
      rw [hvs_eq] at hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact v.isLt
    have hpair_eq : G.edgeFinset.card + pairCount cAdj vs = 36 := by
      have h2p := two_mul_pairCount hsym17 hirr17 vs hvs_lt
      have hsum_deg : ∑ i : Fin 9, G.degree i + ∑ i : Fin 9, countLt 9 (cg i.val) = 72 := by
        rw [← Finset.sum_add_distrib]
        have h8 : ∀ i : Fin 9, G.degree i + countLt 9 (cg i.val) = 8 :=
          deg_add_cdeg hcg_adj hcg_irr
        simp [h8]
      have hsum_cg : ∑ i : Fin 9, countLt 9 (cg i.val) = 2 * pairCount cAdj vs := by
        rw [h2p]
        symm
        rw [← (finCongr hvs_len.symm).sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (finCongr hvs_len.symm).sum_comp, countLt_eq_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [finCongr_apply, Fin.val_cast, cg, hvAt_eq, hvs_get]
      have hhand := G.sum_degrees_eq_twice_card_edges
      omega
    have hGe : 28 ≤ G.edgeFinset.card :=
      hHe.trans (Finset.card_le_card (SimpleGraph.edgeFinset_mono hHle))
    have hnon_le8 : pairCount cAdj vs ≤ 8 := by omega
    have hleaf : checkLeaf cAdj wantB2 (pairCount cAdj vs) vs = true := by
      have h := dfs9_sound 17 0 9 0 [] hcert rfl rest hrest_len hrest_pw hrest_range (by simpa [vs] using hnon_le8)
      simpa [vs] using h
    rw [hvs_match] at hleaf
    dsimp only [checkLeaf] at hleaf
    have hG_deg_ge : ∀ (hmdD : minDeg5 D), ∀ i : Fin 9, (countLt 9 (cg i.val)).ble 3 = true := by
      intro hmdD i
      have hmdH : minDeg5 H := (minDeg5_iso iso).mpr hmdD
      have hle : H.degree i ≤ G.degree i := by
        refine Finset.card_le_card fun j hj => ?_
        rw [SimpleGraph.mem_neighborFinset] at hj ⊢
        exact hHle hj
      have := deg_add_cdeg hcg_adj hcg_irr i
      have := hmdH i
      exact (ble_iff_le _ _).mpr (by omega)
    have finish (hnot_skip : (wantB2 && !(forallLt 9 (fun i => (countLt 9 (cg i)).ble 3))) = false) :
        (wantB2 = false → minDeg5 H ∧ ¬ isB2Sig H) ∧
        (wantB2 = true → minDeg5 H → isB2Sig H) := by
      dsimp only [cg, vAt] at hnot_skip
      rw [hnot_skip] at hleaf
      simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hleaf
      obtain ⟨⟨⟨h6le, hGK6⟩, hdel1⟩, hdel2⟩ := hleaf
      rw [← hvs_match] at h6le hdel1 hdel2
      have hnon_ge6 : 6 ≤ pairCount cAdj vs := (ble_iff_le _ _).mp h6le
      have hGe_le30 : G.edgeFinset.card ≤ 30 := by omega
      have hH_ne_G : H.edgeFinset ≠ G.edgeFinset := by
        intro heq
        have hHG : H = G := SimpleGraph.edgeFinset_inj.mp heq
        exact cliqueFree_of_hasIndepAux_true hcg_sym hcg_adj hGK6 (hHG ▸ hHcf)
      have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHle
      have hdiff_add := Finset.card_sdiff_add_card_eq_card hsub
      have hdiff_pos : 0 < (G.edgeFinset \ H.edgeFinset).card := by
        by_contra h0
        have he0 : G.edgeFinset \ H.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
        exact hH_ne_G (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp he0))
      have hdiff_le2 : (G.edgeFinset \ H.edgeFinset).card ≤ 2 := by omega
      by_cases hd1 : (G.edgeFinset \ H.edgeFinset).card = 1
      · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hd1
        have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self e)).1
        obtain ⟨u, v, huv_lt, huv_adj, rfl⟩ := edge_to_ordered_pair heG
        have hnon7 : (pairCount cAdj vs).ble 7 = true := (ble_iff_le _ _).mpr (by omega)
        simp only [hnon7, ↓reduceIte] at hdel1
        have hcg_uv : cg u.val v.val = false := ((hcg_adj u v).mp huv_adj).2
        have hok1 := forallLt_eq_true (forallLt_eq_true hdel1 u.val u.isLt) v.val v.isLt
        have hcond1 : (u.val.ble v.val && !(u.val.beq v.val) && !(cg u.val v.val)) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', ble_iff_le, beq_eq_false_iff, hcg_uv, and_true]
          exact ⟨by omega, by omega⟩
        dsimp only [cg, vAt] at hcond1
        simp only [hcond1, ↓reduceIte] at hok1
        have hch : ∀ i j : Fin 9, H.Adj i j ↔ i ≠ j ∧ addNonEdge cg u.val v.val i.val j.val = false := by
          intro i j
          rw [addNonEdge_eq_false_iff]
          have hmem_sdiff : s(i, j) ∈ G.edgeFinset \ H.edgeFinset ↔ s(i, j) = s(u, v) := by
            rw [he_eq, Finset.mem_singleton]
          constructor
          · intro hij
            have hGij : G.Adj i j := hHle hij
            have hne : s(i, j) ≠ s(u, v) := fun hs =>
              (Finset.mem_sdiff.mp (hmem_sdiff.mpr hs)).2 (SimpleGraph.mem_edgeFinset.mpr hij)
            refine ⟨hij.ne, ((hcg_adj i j).mp hGij).2, ?_⟩
            rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
            · exact hne (by rw [Fin.ext hi, Fin.ext hj])
            · exact hne (by rw [Fin.ext hi, Fin.ext hj]; exact Sym2.eq_swap)
          · rintro ⟨hne, hcgf, hpair⟩
            have hGij : G.Adj i j := (hcg_adj i j).mpr ⟨hne, hcgf⟩
            by_contra hnotH
            have hseq : s(i, j) = s(u, v) := hmem_sdiff.mp
              (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hGij,
                fun hm => hnotH (SimpleGraph.mem_edgeFinset.mp hm)⟩)
            rw [Sym2.eq_iff] at hseq
            rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpair (Or.inl ⟨rfl, rfl⟩)
            · exact hpair (Or.inr ⟨rfl, rfl⟩)
        exact evalSub_sound (addNonEdge_symm hcg_sym u.val v.val)
          (addNonEdge_irrefl hcg_irr (by omega)) hch hHcf hok1
      · have hd2 : (G.edgeFinset \ H.edgeFinset).card = 2 := by omega
        obtain ⟨e₁, e₂, he12, he_eq⟩ := Finset.card_eq_two.mp hd2
        have he₁G : e₁ ∈ G.edgeFinset := (Finset.mem_sdiff.mp (by rw [he_eq]; simp)).1
        have he₂G : e₂ ∈ G.edgeFinset := (Finset.mem_sdiff.mp (by rw [he_eq]; simp)).1
        obtain ⟨a₁, b₁, hab1, hadj1, rfl⟩ := edge_to_ordered_pair he₁G
        obtain ⟨a₂, b₂, hab2, hadj2, rfl⟩ := edge_to_ordered_pair he₂G
        have hpair_ne : (a₁.val, b₁.val) ≠ (a₂.val, b₂.val) := by
          intro h
          have ha : a₁ = a₂ := Fin.ext (congrArg Prod.fst h)
          have hb : b₁ = b₂ := Fin.ext (congrArg Prod.snd h)
          exact he12 (by rw [ha, hb])
        obtain ⟨u₁, v₁, u₂, v₂, huv1, huv2, hlex, hG1, hG2, hset_eq⟩ :
            ∃ u₁ v₁ u₂ v₂ : Fin 9, u₁.val < v₁.val ∧ u₂.val < v₂.val ∧
              (u₁.val < u₂.val ∨ (u₁.val = u₂.val ∧ v₁.val < v₂.val)) ∧
              G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧
              G.edgeFinset \ H.edgeFinset = {s(u₁, v₁), s(u₂, v₂)} := by
          by_cases hord : a₁.val < a₂.val ∨ (a₁.val = a₂.val ∧ b₁.val < b₂.val)
          · exact ⟨a₁, b₁, a₂, b₂, hab1, hab2, hord, hadj1, hadj2, he_eq⟩
          · refine ⟨a₂, b₂, a₁, b₁, hab2, hab1, ?_, hadj2, hadj1, by rw [he_eq, Finset.pair_comm]⟩
            by_cases hae : a₁.val = a₂.val
            · right; refine ⟨hae.symm, ?_⟩
              have hbe : b₁.val ≠ b₂.val := fun hb => hpair_ne (Prod.ext hae hb)
              omega
            · left; omega
        have hnon6 : (pairCount cAdj vs).ble 6 = true := (ble_iff_le _ _).mpr (by omega)
        simp only [hnon6, ↓reduceIte] at hdel2
        have hcg1 : cg u₁.val v₁.val = false := ((hcg_adj u₁ v₁).mp hG1).2
        have hcg2 : cg u₂.val v₂.val = false := ((hcg_adj u₂ v₂).mp hG2).2
        have hok1 := forallLt_eq_true (forallLt_eq_true hdel2 u₁.val u₁.isLt) v₁.val v₁.isLt
        have hcond1 : (u₁.val.ble v₁.val && !(u₁.val.beq v₁.val) && !(cg u₁.val v₁.val)) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', ble_iff_le, beq_eq_false_iff, hcg1, and_true]
          exact ⟨by omega, by omega⟩
        dsimp only [cg, vAt] at hcond1
        simp only [hcond1, ↓reduceIte] at hok1
        have hok2 := forallLt_eq_true (forallLt_eq_true hok1 u₂.val u₂.isLt) v₂.val v₂.isLt
        have hcond2 : (u₂.val.ble v₂.val && !(u₂.val.beq v₂.val) &&
            ((u₁.val.ble u₂.val && !(u₁.val.beq u₂.val)) ||
             (u₁.val.beq u₂.val && v₁.val.ble v₂.val && !(v₁.val.beq v₂.val))) &&
            !(cg u₂.val v₂.val)) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            ble_iff_le, beq_iff_eq, beq_eq_false_iff, hcg2, and_true]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rcases hlex with hlt | ⟨heq, hlt⟩
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨⟨heq, by omega⟩, by omega⟩
        dsimp only [cg, vAt] at hcond2
        simp only [hcond2, ↓reduceIte] at hok2
        let ch := addNonEdge (addNonEdge cg u₁.val v₁.val) u₂.val v₂.val
        have hch : ∀ i j : Fin 9, H.Adj i j ↔ i ≠ j ∧ ch i.val j.val = false := by
          intro i j
          dsimp only [ch]
          rw [addNonEdge_eq_false_iff, addNonEdge_eq_false_iff]
          have hmem_sdiff : s(i, j) ∈ G.edgeFinset \ H.edgeFinset ↔
              s(i, j) = s(u₁, v₁) ∨ s(i, j) = s(u₂, v₂) := by
            rw [hset_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hij
            have hGij : G.Adj i j := hHle hij
            have hne1 : s(i, j) ≠ s(u₁, v₁) := fun hs =>
              (Finset.mem_sdiff.mp (hmem_sdiff.mpr (Or.inl hs))).2 (SimpleGraph.mem_edgeFinset.mpr hij)
            have hne2 : s(i, j) ≠ s(u₂, v₂) := fun hs =>
              (Finset.mem_sdiff.mp (hmem_sdiff.mpr (Or.inr hs))).2 (SimpleGraph.mem_edgeFinset.mpr hij)
            refine ⟨hij.ne, ⟨((hcg_adj i j).mp hGij).2, ?_⟩, ?_⟩
            · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
              · exact hne1 (by rw [Fin.ext hi, Fin.ext hj])
              · exact hne1 (by rw [Fin.ext hi, Fin.ext hj]; exact Sym2.eq_swap)
            · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
              · exact hne2 (by rw [Fin.ext hi, Fin.ext hj])
              · exact hne2 (by rw [Fin.ext hi, Fin.ext hj]; exact Sym2.eq_swap)
          · rintro ⟨hne, ⟨hcgf, hpair1⟩, hpair2⟩
            have hGij : G.Adj i j := (hcg_adj i j).mpr ⟨hne, hcgf⟩
            by_contra hnotH
            have hin : s(i, j) ∈ G.edgeFinset \ H.edgeFinset :=
              Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hGij,
                fun hm => hnotH (SimpleGraph.mem_edgeFinset.mp hm)⟩
            rcases hmem_sdiff.mp hin with hs1 | hs2
            · rw [Sym2.eq_iff] at hs1
              rcases hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair1 (Or.inl ⟨rfl, rfl⟩)
              · exact hpair1 (Or.inr ⟨rfl, rfl⟩)
            · rw [Sym2.eq_iff] at hs2
              rcases hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair2 (Or.inl ⟨rfl, rfl⟩)
              · exact hpair2 (Or.inr ⟨rfl, rfl⟩)
        exact evalSub_sound (addNonEdge_symm (addNonEdge_symm hcg_sym u₁.val v₁.val) u₂.val v₂.val)
          (addNonEdge_irrefl (addNonEdge_irrefl hcg_irr (by omega)) (by omega)) hch hHcf hok2
    constructor
    · intro hw
      have hres := (finish (by simp [hw])).1 hw
      exact ⟨(minDeg5_iso iso).mp hres.1, fun h => hres.2 ((isB2Sig_iso iso).mpr h)⟩
    · intro hw hmdD
      have hall_le3 : forallLt 9 (fun i => (countLt 9 (cg i)).ble 3) = true := by
        have hforall : ∀ i < 9, (countLt 9 (cg i)).ble 3 = true := fun i hi =>
          hG_deg_ge hmdD ⟨i, hi⟩
        have aux : ∀ n ≤ 9, forallLt n (fun i => (countLt 9 (cg i)).ble 3) = true := by
          intro n hn
          induction n with
          | zero => rfl
          | succ k ih =>
            simp only [forallLt, Bool.and_eq_true]
            exact ⟨hforall k (by omega), ih (by omega)⟩
        exact aux 9 le_rfl
      have hres := (finish (by simp [hw, hall_le3])).2 hw ((minDeg5_iso iso).mpr hmdD)
      exact (isB2Sig_iso iso).mp hres
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hvs_match] at hvs_len
    simp at hvs_len

end Erdos1182H2

namespace SmallTable.Sparse
open SimpleGraph Finset
private lemma enlarge {n q : ℕ} (G : SimpleGraph (Fin n)) (lo : G.edgeSet.ncard≤q) (hi : q≤n.choose 2) :
    ∃ D : SimpleGraph (Fin n), G≤D ∧ D.edgeSet.ncard=q := by
  classical
  obtain ⟨W,hG,hT,hq⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G≤⊤ from le_top))
    ((Set.ncard_eq_toFinset_card' _ : G.edgeSet.ncard=G.edgeFinset.card) ▸ lo)
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; exact hi)
  let D := fromEdgeSet (W : Set (Sym2 (Fin n)))
  have eD : D.edgeSet = (W : Set (Sym2 (Fin n))) := by
    rw [show D.edgeSet=_ from edgeSet_fromEdgeSet (W : Set (Sym2 (Fin n)))]
    ext e
    refine ⟨And.left,fun he => ⟨he,?_⟩⟩
    exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hT he))
  refine ⟨D,edgeSet_subset_edgeSet.mp ?_,by simpa [eD] using hq⟩
  rw [eD]
  exact fun e he => hG (SimpleGraph.mem_edgeFinset.mpr he)
end SmallTable.Sparse

open Finset SimpleGraph
namespace SmallCover.Seven

private theorem seven_connected_cut {V : Type*} {G : SimpleGraph V} (h : G.Connected)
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
private theorem encoding_spec {n : ℕ} (A : SimpleGraph (Fin n)) :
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
private theorem covers_spec (k q z : ℕ) (ms : List ℕ) (hz : z<2^k)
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

end SmallCover.Seven

namespace SmallEight

private theorem normalize_last {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    ∃ (e : Equiv.Perm (Fin (n+1))) (k : Fin (n+1)), e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin n, G.Adj (e i.castSucc) (e (Fin.last n)) ↔ i.val<k.val := by
  classical
  let P (i : Fin n) := G.Adj i.castSucc (Fin.last n)
  let k := Fintype.card {i : Fin n // P i}
  have small : k≤n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {i : Fin n // P i} → Fin n) Subtype.val_injective
  let first : {i : Fin n // i.val<k} ≃ Fin k :=
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans_le small⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let front := first.trans (Fintype.equivFin {i : Fin n // P i}).symm
  let f : Equiv.Perm (Fin n) := front.extendSubtype
  have hit (i : Fin n) : P (f i) ↔ i.val<k := by
    constructor
    · intro hx
      by_contra miss
      exact front.extendSubtype_not_mem i miss hx
    · exact front.extendSubtype_mem i
  let e : Equiv.Perm (Fin (n+1)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr f (Equiv.refl (Fin 1))).trans finSumFinEquiv)
  have fixed : e (Fin.last n) = Fin.last n := by simp [e]; rfl
  refine ⟨e,⟨k,Nat.lt_succ_of_le small⟩,fixed,?_⟩
  intro i
  have he : e i.castSucc=(f i).castSucc := by simp [e]; rfl
  rw [he,fixed]
  exact hit i
end SmallEight

namespace NineSparse

private lemma univ78 : ∀ a b : Fin 9, (7 ≤ a.val ∨ 7 ≤ b.val) →
    (2251801971660822 : ℕ).testBit ((min a b).val * 9 + (max a b).val) = false := by
  decide

private lemma zeroCount_eq_card (n d : ℕ) :
    (Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ))) : ℕ → ℕ → ℕ) n d =
      ((Finset.range n).filter (fun t => d.testBit t = false)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ))) : ℕ → ℕ → ℕ) n d +
        (if d.testBit n then (0 : ℕ) else (1 : ℕ)) = _
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    cases h : d.testBit n <;> simp [h]

private lemma low_bit_15 (x i : ℕ) (hi : i < 15) :
    (x % 2 ^ 15).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private lemma low_count_mask_15 (x e k : ℕ) (hk : k ≤ 6) (hke : k ≤ e)
    (norm : ∀ i < 6, x.testBit (15 + i) = decide (i < k))
    (edges : ((Finset.range 21).filter fun i => x.testBit i = true).card = e) :
    ((Finset.range 15).filter (fun i => (x % 2 ^ 15).testBit i = true)).card = e - k := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have tail (t : ℕ) (ht : t ≤ 6) : count (15 + t) x = count 15 x + min t k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, count_succ, ih (by omega), norm _ (by omega)]
      by_cases h : t < k
      · simp [h, Nat.min_eq_left (Nat.le_of_lt h), Nat.add_assoc]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h), Nat.min_eq_right (by omega : k ≤ t + 1)]
  have allTail := tail 6 (by omega)
  rw [Nat.min_eq_right hk] at allTail
  change count 21 x = count 15 x + k at allTail
  have allCount : count 21 x = e := edges
  have low : count 15 (x % 2 ^ 15) = count 15 x := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < 15
    · rw [low_bit_15 _ _ hi]
    · simp [hi]
  change count 15 (x % 2 ^ 15) = e - k
  omega

private lemma high_count_mask_15 (x eB : ℕ) (hB : eB ≤ 16)
    (lowCard : ((Finset.range 21).filter fun i => x.testBit i = true).card = eB)
    (edges : ((Finset.range 36).filter fun i => x.testBit i = true).card = 16) :
    ((Finset.range 15).filter (fun i => (x >>> 21).testBit i = true)).card = 16 - eB := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have split_add (t : ℕ) : count (21 + t) x = count 21 x + count t (x >>> 21) := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      rw [Nat.add_succ, count_succ (21 + t) x, count_succ t (x >>> 21), ih, Nat.testBit_shiftRight, Nat.add_assoc]
  have h36 := split_add 15
  change count 36 x = count 21 x + count 15 (x >>> 21) at h36
  have hc36 : count 36 x = 16 := edges
  have hc21 : count 21 x = eB := lowCard
  change count 15 (x >>> 21) = 16 - eB
  omega

private lemma addr_lt_15 {i j : Fin 7} (hij : i < j) (hj : j.val ≠ 6) : j.val.choose 2 + i.val < 15 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  have h2 : j.val + 1 ≤ 6 := by have := j.isLt; omega
  exact h1.trans_le (Nat.choose_le_choose 2 h2)

private lemma addr_lt_21 {i j : Fin 7} (hij : i < j) : j.val.choose 2 + i.val < 21 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

private lemma addr_lt_36 {i j : Fin 9} (hij : i < j) : j.val.choose 2 + i.val < 36 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

private lemma addr_ge_21 {i j : Fin 9} (hj : ¬ j.val < 7) : 21 ≤ j.val.choose 2 + i.val := by
  have h1 : 7 ≤ j.val := by omega
  have h2 : (7 : ℕ).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 h1
  change 21 ≤ j.val.choose 2 at h2
  omega

private lemma addr_surj_21 (t : ℕ) (ht : t < 21) :
    ∃ i j : Fin 7, i < j ∧ j.val.choose 2 + i.val = t := by
  revert t
  decide

private lemma bit_eq_not_of_avoid (z d q : ℕ)
    (hz : ((Finset.range 15).filter (fun t => z.testBit t = true)).card = q)
    (hd : ((Finset.range 15).filter (fun t => d.testBit t = false)).card = q)
    (avoid : ∀ t < 15, z.testBit t = true → d.testBit t = false) :
    ∀ t < 15, z.testBit t = !d.testBit t := by
  have hsub : (Finset.range 15).filter (fun t => z.testBit t = true) ⊆
      (Finset.range 15).filter (fun t => d.testBit t = false) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨ht.1, avoid t ht.1 ht.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro t ht
  have hmem : t ∈ (Finset.range 15).filter (fun t => z.testBit t = true) ↔
      t ∈ (Finset.range 15).filter (fun t => d.testBit t = false) := by rw [heq]
  simp only [Finset.mem_filter, Finset.mem_range, ht, true_and] at hmem
  cases hz' : z.testBit t <;> cases hd' : d.testBit t <;> simp_all

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_5_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,356271,29201), (0,381549,5206), (0,288411,17932), (0,396555,13601), (0,380343,10394), (0,695409,499), (0,286353,9796)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_5_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173205,18060), (0,695409,499)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_5_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,695409,499)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_5_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 0) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 0 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 0 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,261069,20562), (0,322797,1812), (0,326913,1700), (0,265185,12426), (0,158703,26913), (0,288399,18962), (0,297807,6256), (0,190755,13121), (0,192813,21033), (0,563907,10439), (0,289869,18700), (0,422721,8995), (0,653955,13341), (0,650427,21639), (0,645135,25809), (0,699531,381)] ++
    [(0,459165,2762), (0,391221,19596), (0,662403,3526), (0,463869,2158)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173109,21153), (0,169083,10890), (0,376215,17740), (0,578751,1462), (0,168993,13073), (0,173151,19218), (0,620319,13357), (0,699525,443), (0,169047,9828), (0,533331,3481), (0,522843,6572), (0,797259,4602), (0,670713,6203), (0,699531,381), (0,662403,3526), (2,742185,32760)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,522843,6572), (0,523035,3305), (0,694449,734)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793557,1773), (0,793389,1886)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 0) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 0 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 0 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(18,800667,32767)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 5) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 5 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 5 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,261069,20562), (0,322797,1812), (0,326913,1700), (0,265185,12426), (0,288399,18962), (0,297807,6256), (0,289869,18700), (0,190755,13121), (0,192225,24867), (0,261057,20620), (0,298101,10340), (0,286341,10882), (0,265173,12372), (0,259587,24722), (0,159885,22049), (0,326631,2408)] ++
    [(0,322809,2826), (0,423303,4913), (0,387147,26369), (0,297819,5288), (0,287529,5456), (0,298113,9378), (0,289881,17682), (0,288411,17932), (0,286353,9796), (0,374793,25249), (0,396555,13601), (0,699153,254), (0,662403,3526), (0,658875,3800), (0,620949,7198), (0,375969,20897), (0,671007,10287), (0,356271,29201), (0,692349,877), (0,650433,22599)] ++
    [(0,697179,923), (0,637371,13363), (0,631197,21891), (0,615657,11480), (0,391251,19538), (0,391221,19596), (0,644133,27209), (0,695409,499), (0,424767,1366), (0,425649,1740), (0,425619,2770), (0,670719,5181), (0,633675,7493), (0,457665,1430), (0,432663,1450), (0,460047,2506), (0,432921,2676), (0,426747,2956), (0,447033,5300), (0,381177,6316)] ++
    [(0,443211,17812), (0,376509,18002), (0,399993,22612), (0,694995,883), (0,457077,1692), (0,457107,2650), (0,459165,2762), (0,447069,6250), (0,440895,6474), (0,380295,10418), (0,382647,10836), (0,376215,17740), (11,488577,32736), (11,494751,32568), (11,495339,32550), (20,643845,31668), (20,643857,30570), (11,523563,29688), (11,524151,29670), (11,526209,29502)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173109,21153), (0,169083,10890), (0,158757,28748), (0,158709,25889), (0,173151,19218), (0,169047,9828), (0,168993,13073), (0,533163,5546), (0,158793,25746), (0,633675,7493), (0,699531,381), (0,173163,18188), (0,637785,7219), (0,523035,3305), (0,522801,6556), (0,696987,758), (0,670635,3134)] ++
    [(0,578895,4315), (0,662403,3526), (0,173115,21089), (0,158799,26700), (0,697053,939), (0,637347,14381), (0,631197,21891), (0,631131,22726), (0,561903,3508), (0,522873,5490), (0,533325,3417), (0,169089,9812), (0,653955,13341), (0,158703,26913), (0,158745,28818), (0,169035,10914), (0,168999,13065), (0,173205,18060), (0,173199,19026), (0,694947,862)] ++
    [(0,533091,6388), (0,561927,3434), (0,562137,5337), (8,605961,32752), (8,605979,32744), (8,606063,32728), (8,610077,32696), (8,610095,32632), (8,610179,32504), (3,711315,32248), (8,624483,31736), (8,624501,30712), (8,624585,28664), (3,740127,24568), (3,742185,16376)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,523329,3299), (0,637305,14366), (0,522843,6572), (0,521799,13097), (0,523041,3313), (0,521991,9836), (0,695115,749), (0,694995,883), (0,523161,5459), (0,523143,6541), (0,521961,10930), (0,637371,13363), (0,694929,926), (0,637491,11309)] ++
    [(0,695415,493), (0,695409,499), (0,694449,734), (0,694383,947), (0,523209,5462), (0,522825,5466), (0,523185,6542), (0,522801,6556), (8,723663,32760), (11,724239,32756), (11,724257,32746), (8,724545,32742), (11,724341,32729), (8,724629,32725), (8,724635,32715), (11,724635,32711)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793821,4574), (0,793557,1773), (0,798567,2959), (0,793485,4979), (0,800037,2429), (0,797505,1774), (0,800571,1823), (0,793851,1523), (0,797337,1529), (0,797211,1530), (0,800613,1711), (0,798513,1767), (0,798555,1879), (0,797673,1885), (0,793389,1886), (0,793863,2541), (0,797199,2556), (0,793569,2803)] ++
    [(0,797493,2806), (0,797685,2971), (0,793377,2974), (0,799995,4350), (0,797577,4981), (0,797601,5035), (0,793461,5037), (0,793233,8926), (0,793191,9069), (0,793167,9139)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(20,761499,32766), (20,761709,32765), (20,761733,32763), (20,762885,32759), (20,762909,32751), (20,763035,32735), (20,769059,32703), (20,769083,32639), (20,769209,32511), (20,769797,32255), (20,797871,31743), (20,797895,30719), (20,798021,28671), (20,798609,24575), (20,800667,16383)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 5) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 5 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 5 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,425361,5025), (0,380343,10394), (0,158709,25889), (0,158757,28748), (0,173151,19218), (0,173205,18060), (0,169035,10914), (0,168993,13073), (0,173115,21089), (0,158793,25746), (0,169047,9828), (0,376227,18642), (0,396549,14625), (0,396837,11340), (0,376215,17740), (0,522873,5490), (0,561903,3508), (0,535509,5291), (0,578727,2411)] ++
    [(0,523185,6542), (0,425619,2770), (0,662487,5573), (0,535491,6261), (0,168999,13065), (0,699525,443), (0,670719,5181), (0,158745,28818), (0,158799,26700), (0,533331,3481), (0,697005,750), (0,637497,11315), (0,631323,19843), (0,637707,7198), (0,169089,9812), (0,173163,18188), (0,697173,861), (0,631149,21702), (0,173109,21153), (0,523035,3305)] ++
    [(0,173199,19026), (0,645603,22851), (0,533163,5546), (0,158703,26913), (0,562137,5337), (0,533133,6516), (0,169083,10890), (0,390375,22817), (0,695121,755), (0,653835,14379), (0,695415,493), (0,695331,478), (0,662403,3526), (0,522801,6556), (0,637491,11309), (0,631317,19781), (0,523161,5459), (0,561975,6506), (0,578751,1462), (0,637323,13342)] ++
    [(0,697179,923), (0,423513,2738), (0,653769,11318), (0,637305,14366), (0,645579,21893), (0,697029,885), (0,694971,941), (0,535677,3355), (0,380091,12585), (0,653811,13365), (0,645729,22723), (0,523335,3301), (0,578901,4317), (0,423309,4905), (0,561945,5556), (0,533091,6388), (0,522843,6572), (0,637785,7219), (0,633669,7555), (0,523041,3313)] ++
    [(0,533325,3417), (0,561927,3434), (0,533115,5354), (0,522825,5466), (0,562143,6361), (0,380331,9324), (0,653787,11310), (0,390663,19532), (0,375975,20833), (0,695115,749), (0,694947,862), (0,425649,1740), (0,396807,11410), (0,653955,13341), (0,645555,19782), (0,390585,22674), (0,631173,22853), (0,695409,499), (0,696987,758), (0,694995,883)] ++
    [(0,694929,926), (0,697053,939), (0,633675,7493), (0,637371,13363), (0,653961,14363), (0,637347,14381), (0,645537,19846), (0,645723,21701), (0,631197,21891), (0,631131,22726), (0,699447,254), (0,797337,1529), (0,797211,1530), (0,797343,2553), (0,797199,2556), (0,670635,3134), (0,797259,4602), (0,797241,4604), (0,662481,6595), (0,637791,7213)] ++
    [(0,768525,7289), (0,768399,7290), (0,768531,7353), (0,768387,7356), (0,768447,7482), (0,768429,7484), (0,758235,7625), (0,758109,7626), (0,758241,7633), (0,758097,7636), (0,758157,7650), (0,758139,7652), (0,699531,381), (0,692391,734), (0,692349,877), (0,694383,947), (0,800613,1711), (0,798513,1767), (0,800571,1823), (0,798555,1879)] ++
    [(0,800625,2679), (0,798519,2791), (0,800577,2847), (0,798567,2959), (0,800667,4727), (0,800661,4783), (0,423303,4913), (0,798603,4951), (0,798609,5007), (0,670713,6203), (0,633591,7366), (0,620361,11294), (0,769701,11367), (0,769707,11431), (0,620319,13357), (0,769743,13399), (0,769791,13591), (0,620295,14387), (0,769755,14479), (0,769797,14607)] ++
    [(0,612129,19654), (0,626493,21829), (0,612063,22915), (14,488283,32736), (14,488409,32720), (14,488421,32712), (7,606591,32708), (7,606615,32706), (7,606741,32705), (16,593613,32688), (6,475935,32680), (15,591807,32676), (6,476061,32664), (15,591891,32660), (6,473877,32624), (16,593631,32616), (15,591819,32610), (6,476073,32600), (15,591915,32586), (14,492399,32568)] ++
    [(15,595923,32564), (15,595935,32554), (13,478581,32550), (1,712491,32519), (6,474003,32496), (6,474015,32488), (16,593715,32472), (15,591987,32465), (15,591999,32457), (14,492525,32440), (15,596007,32436), (15,596103,32409), (13,478791,32405), (1,712617,32391), (14,492537,32376), (15,596031,32362), (15,596115,32345), (13,478815,32331), (1,712629,32327), (7,614823,32316)] ++
    [(7,614847,32314), (7,614973,32313), (1,718665,32295), (1,718791,32279), (1,718803,32271), (10,591555,32240), (10,591573,32232), (10,591657,32216), (10,593613,32184), (10,593631,32120), (10,593715,31992), (16,622425,31728), (6,504747,31720), (15,606213,31716), (6,504873,31704), (15,606297,31700), (16,624483,31672), (21,624483,31668), (6,506805,31608), (5,507687,31590)] ++
    [(15,612387,31548), (5,511803,31534), (6,506931,31480), (5,507939,31445), (15,612471,31420), (5,512055,31389), (9,624483,31224), (6,488283,30704), (16,622443,30696), (15,606225,30690), (6,504885,30680), (15,606321,30666), (6,492399,30648), (5,493281,30630), (16,624501,30584), (21,624501,30570), (15,612399,30522), (5,495339,30518), (6,506943,30456), (5,507969,30411)] ++
    [(15,612495,30330), (5,512085,30299), (9,624501,30200), (14,506805,29688), (15,639141,29684), (15,639153,29674), (13,521799,29670), (1,741303,29639), (15,641199,29628), (5,526209,29614), (15,641211,29562), (5,524151,29558), (13,525915,29502), (1,751593,29247), (6,488409,28656), (6,488421,28648), (16,622527,28632), (15,606393,28625), (15,606405,28617), (6,492525,28600)] ++
    [(5,493533,28565), (6,492537,28536), (5,493563,28491), (16,624585,28408), (21,624585,28377), (15,612567,28345), (5,495591,28341), (15,612579,28281), (5,495621,28267), (9,624585,28152), (14,506931,27640), (15,639225,27636), (15,639321,27609), (13,522009,27605), (1,741429,27591), (15,641283,27580), (5,526461,27549), (15,641379,27385), (5,524403,27381), (13,526125,27325)] ++
    [(1,751719,27199), (14,506943,26616), (15,639249,26602), (15,639333,26585), (13,522033,26571), (1,741441,26567), (15,641307,26490), (5,526491,26459), (15,641391,26361), (5,524433,26347), (13,526149,26235), (1,751731,26175), (7,658041,25596), (7,658065,25594), (7,658191,25593), (1,790695,25575), (1,790821,25559), (1,790833,25551), (1,794811,25407), (1,794937,25279)] ++
    [(1,794949,25215), (10,605961,24560), (10,605979,24552), (10,606063,24536), (9,610077,24504), (9,610095,24440), (9,610179,24312), (4,723663,24056), (10,622425,23544), (10,622443,22520), (10,622527,20472), (9,605961,16368), (9,605979,16360), (9,606063,16344), (10,610077,16312), (10,610095,16248), (10,610179,16120), (4,727779,15864), (10,624483,15352), (10,624501,14328)] ++
    [(10,624585,12280), (4,742185,8184)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,523329,3299), (0,637305,14366), (0,522843,6572), (0,694995,883), (0,637371,13363), (0,695115,749), (0,521991,9836), (0,523041,3313), (0,523161,5459), (0,521961,10930), (0,523143,6541), (0,521799,13097), (0,694929,926), (0,637491,11309)] ++
    [(0,694449,734), (0,695415,493), (0,695409,499), (0,694947,862), (0,694383,947), (0,695121,755), (0,694407,877), (0,694971,941), (0,637707,7198), (0,637785,7219), (0,636825,11294), (0,637497,11315), (0,637323,13342), (0,636783,13357), (0,637347,14381), (0,636759,14387), (0,523209,5462), (0,522825,5466), (0,523185,6542), (0,522801,6556)] ++
    [(0,523335,3301), (0,523035,3305), (0,521649,9806), (0,522033,9820), (0,521625,10902), (0,522009,10906), (0,521505,13091), (0,521793,13105), (0,800025,1467), (0,797337,1529), (0,797211,1530), (0,800613,1711), (0,798513,1767), (0,797505,1774), (0,800571,1823), (0,798555,1879), (0,797673,1885), (0,800037,2429), (0,797343,2553), (0,797199,2556)] ++
    [(0,800625,2679), (0,798519,2791), (0,797493,2806), (0,798567,2959), (0,797685,2971), (0,799995,4350), (0,797259,4602), (0,797241,4604), (0,798603,4951), (0,797577,4981), (0,798609,5007), (0,797601,5035), (0,768525,7289), (0,768399,7290), (0,768531,7353), (0,768387,7356), (0,768447,7482), (0,768429,7484), (0,797847,8942), (0,797829,8950)] ++
    [(0,798015,9053), (0,797871,9077), (0,798021,9115), (0,797895,9131), (0,769701,11367), (0,768693,11374), (0,769707,11431), (0,768681,11446), (0,769035,11822), (0,769017,11830), (0,769743,13399), (0,768861,13405), (0,769791,13591), (0,768765,13621), (0,769203,13853), (0,769059,13877), (0,769755,14479), (0,768873,14491), (0,769797,14607), (0,768789,14635)] ++
    [(0,769209,14875), (0,769083,14891), (0,800577,2847), (0,800667,4727), (0,800661,4783), (0,800289,8446), (0,800373,8573), (0,800367,8635), (14,723609,32752), (14,723621,32744), (14,724197,32740), (14,724209,32738), (7,724635,32737), (14,723663,32728), (14,724239,32724), (7,724593,32722), (14,724335,32721), (7,724005,32716), (14,724257,32714), (14,724341,32713)] ++
    [(14,724545,32710), (14,724629,32709), (14,724635,32707), (6,711261,32696), (17,592185,32692), (13,709461,32682), (6,712143,32678), (13,709587,32665), (6,712227,32661), (10,710229,32651), (13,710175,32647), (6,711273,32632), (13,709455,32628), (17,592209,32618), (6,712155,32614), (13,709599,32601), (10,710223,32597), (6,712251,32587), (13,710187,32583), (6,711315,32504)] ++
    [(13,709539,32500), (13,709557,32490), (10,710139,32486), (17,592335,32473), (6,712323,32469), (6,712335,32459), (13,710229,32455), (10,709257,32248), (13,709833,32244), (13,709851,32234), (6,712491,32230), (13,709935,32217), (6,712617,32213), (6,712629,32203), (17,592923,32199), (6,740073,31736), (17,606591,31732), (13,723867,31722), (6,740955,31718), (13,723993,31705)] ++
    [(6,741039,31701), (10,724635,31691), (13,724581,31687), (5,740031,31612), (5,711225,31610), (5,740619,31606), (5,711813,31598), (5,740073,31484), (5,711309,31481), (5,740745,31477), (5,711981,31453), (5,740955,31222), (5,741039,31221), (5,712485,31207), (5,712569,31191), (6,740085,30712), (13,723861,30708), (17,606615,30698), (6,740967,30694), (13,724005,30681)] ++
    [(10,724629,30677), (6,741063,30667), (13,724593,30663), (5,711219,30652), (5,740037,30650), (5,711807,30646), (5,740625,30638), (5,740085,30458), (5,711315,30457), (5,740769,30443), (5,711999,30427), (5,740967,30190), (5,741063,30187), (5,712491,30183), (5,712587,30159), (6,740127,28664), (13,723945,28660), (13,723963,28650), (10,724545,28646), (17,606741,28633)] ++
    [(6,741135,28629), (6,741147,28619), (13,724635,28615), (5,711261,28604), (5,740121,28601), (5,711933,28597), (5,740793,28573), (5,711273,28538), (5,740127,28537), (5,711957,28523), (5,740811,28507), (5,741135,28125), (5,741147,28123), (5,712617,28119), (5,712629,28111), (10,723663,24568), (13,724239,24564), (13,724257,24554), (6,741303,24550), (13,724341,24537)] ++
    [(6,741429,24533), (6,741441,24523), (17,607329,24519), (5,712143,24502), (5,712227,24501), (5,741297,24487), (5,741381,24471), (5,712155,24430), (5,712251,24427), (5,741303,24423), (5,741399,24399), (5,712323,24285), (5,712335,24283), (5,741429,24279), (5,741441,24271), (9,723663,16376), (12,724239,16372), (12,724257,16362), (9,724545,16358), (12,724341,16345)] ++
    [(9,724629,16341), (9,724635,16331), (12,724635,16327)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793821,4574), (0,793191,9069), (0,797505,1774), (0,798567,2959), (0,797343,2553), (0,798555,1879), (0,793167,9139), (0,800289,8446), (0,793461,5037), (0,795963,17139), (0,795789,17246), (0,800571,1823), (0,797673,1885), (0,798519,2791), (0,797241,4604), (0,793851,1523), (0,797211,1530), (0,800613,1711)] ++
    [(0,793557,1773), (0,800037,2429), (0,793863,2541), (0,797493,2806), (0,797685,2971), (0,793377,2974), (0,793485,4979), (0,797577,4981), (0,797601,5035), (0,793233,8926), (0,797337,1529), (0,798513,1767), (0,793389,1886), (0,797199,2556), (0,793569,2803), (0,800577,2847), (0,799995,4350), (0,797259,4602), (0,800667,4727), (0,800661,4783)] ++
    [(0,798603,4951), (0,798609,5007), (0,800373,8573), (0,800367,8635), (0,797847,8942), (0,797829,8950), (0,798015,9053), (0,797871,9077), (0,798021,9115), (0,797895,9131), (0,796173,16862), (0,796257,16877), (0,796251,16883), (0,795291,17118), (0,795957,17133), (0,795249,17261), (0,795837,17267), (0,795771,17310), (0,795813,17325), (0,795225,17331)] ++
    [(16,711315,32760), (17,709833,32756), (15,709461,32754), (15,709587,32753), (15,709167,32748), (17,709851,32746), (15,709599,32745), (16,712491,32742), (15,710175,32741), (15,710187,32739), (15,709251,32732), (15,709557,32730), (17,709935,32729), (15,710133,32726), (16,712617,32725), (15,710229,32723), (15,709851,32718), (15,709935,32717), (16,712629,32715), (17,710229,32711)] ++
    [(17,716007,32700), (15,713577,32698), (15,713703,32697), (17,716595,32694), (17,716637,32693), (15,713871,32686), (15,714879,32679), (15,714039,32669), (15,714921,32663), (15,711225,32636), (17,716025,32634), (15,713715,32633), (15,711813,32630), (17,716613,32622), (17,716661,32619), (15,714891,32615), (15,714057,32603), (15,714939,32591), (16,718665,32574), (15,718407,32573)] ++
    [(15,718419,32571), (15,718995,32567), (15,719007,32559), (15,711309,32508), (15,713673,32506), (17,716109,32505), (15,711981,32501), (15,711999,32491), (17,716781,32477), (17,716787,32475), (15,715017,32471), (15,715023,32463), (15,718365,32446), (16,718791,32445), (15,718461,32443), (15,719037,32439), (15,719133,32415), (15,716025,32382), (15,716109,32381), (16,718803,32379)] ++
    [(15,719055,32367), (15,719139,32351), (17,718461,32319), (15,712485,32246), (15,712569,32245), (15,714555,32238), (15,712587,32235), (17,717285,32231), (15,714723,32221), (15,714729,32219), (17,717369,32215), (17,717375,32207), (15,718659,32190), (15,718743,32189), (16,719379,32183), (15,719343,32175), (15,719427,32159), (15,716613,32126), (15,718761,32123), (15,717285,32119)] ++
    [(16,719391,32111), (15,719433,32095), (17,719343,32063), (15,716781,31997), (15,716787,31995), (15,717369,31991), (15,717375,31983), (16,719433,31967), (17,719427,31935), (17,719433,31871)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(21,742131,32764), (21,742143,32762), (21,742185,32761), (21,743307,32758), (21,743433,32757), (19,724635,32755), (21,743319,32750), (19,724341,32749), (21,743463,32747), (21,743655,32743), (19,724257,32734), (21,743529,32733), (21,743547,32731), (21,743823,32727), (21,743841,32719), (21,749481,32702), (21,749607,32701), (19,734925,32699), (21,750195,32695), (19,736101,32687)] ++
    [(19,736227,32671), (21,749493,32638), (19,732573,32637), (21,749637,32635), (19,734043,32631), (21,750225,32623), (19,736239,32607), (21,751887,32575), (19,732489,32510), (21,749703,32509), (21,749721,32507), (19,734169,32503), (19,734181,32495), (21,750393,32479), (21,752055,32447), (21,752073,32383), (19,733371,32254), (19,733581,32253), (19,733593,32251), (21,750879,32247)] ++
    [(21,750897,32239), (21,750981,32223), (21,752937,32191), (21,752955,32127), (21,753039,31999), (21,778293,31742), (21,778419,31741), (19,792549,31739), (21,779007,31735), (19,793725,31727), (19,793851,31711), (21,781065,31679), (19,799899,31615), (19,800025,31487), (19,800613,31231), (21,778305,30718), (19,775791,30717), (21,778449,30715), (19,777261,30711), (21,779037,30703)] ++
    [(19,793863,30687), (19,785493,30655), (21,781095,30591), (19,800037,30463), (19,800625,30207), (21,795105,29695), (19,775707,28670), (21,778515,28669), (21,778533,28667), (19,777387,28663), (19,777399,28655), (21,779205,28639), (19,785619,28607), (19,785631,28543), (21,781263,28415), (19,800667,28159), (21,795273,27647), (21,795291,26623), (19,776589,24574), (19,776799,24573)] ++
    [(19,776811,24571), (21,779691,24567), (21,779709,24559), (21,779793,24543), (19,786207,24511), (19,786219,24447), (19,786261,24319), (21,782145,24063), (21,796155,23551), (21,796173,22527), (21,796257,20479), (19,780705,16382), (19,780915,16381), (19,780927,16379), (19,782091,16375), (19,782103,16367), (19,782145,16351), (21,785865,16319), (21,785883,16255), (21,785967,16127)] ++
    [(21,786261,15871), (21,800271,15359), (21,800289,14335), (21,800373,12287), (21,800667,8191)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private lemma step2_cert_all (e k : ℕ)
    (he : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (hklo : 2 * e ≤ 7 * k) (hkhi : k ≤ 6) (hke : k ≤ e) :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (k ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == e - k) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 (e - k) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (e - k) := by
  rcases he with rfl | rfl | rfl | rfl
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact step2_cert_5_2
    · exact step2_cert_5_3
    · exact step2_cert_5_4
    · exact step2_cert_5_5
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_6_2
    · exact step2_cert_6_3
    · exact step2_cert_6_4
    · exact step2_cert_6_5
    · exact step2_cert_6_6
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_7_2
    · exact step2_cert_7_3
    · exact step2_cert_7_4
    · exact step2_cert_7_5
    · exact step2_cert_7_6
  · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact step2_cert_8_3
    · exact step2_cert_8_4
    · exact step2_cert_8_5
    · exact step2_cert_8_6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private lemma step3_cert (r : Fin 21) :
    let badB : Fin 21 → ℕ := ![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let badBe : Fin 21 → ℕ := ![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8]
    let B := badB r
    let q := 16 - badBe r
    let addr (i j : ℕ) := j.choose 2 + i
    let digit9 (p : ℕ) (i : Fin 9) : Fin 9 := ⟨p / 9 ^ i.val % 9, Nat.mod_lt _ (by decide)⟩
    let forbidden9 (d : ℕ) (i j : Fin 9) : Bool :=
      if j.val < 7 then !(B.testBit (addr i.val j.val)) else d.testBit (addr i.val j.val - 21)
    let rowOK3 (row : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := row
      if tag = 0 then
        decide ((∃ i : Fin 9, p.testBit i.val = false) ∧ (∃ j : Fin 9, p.testBit j.val = true) ∧
          ∀ i j : Fin 9, i < j → p.testBit i.val ≠ p.testBit j.val → forbidden9 d i j = true)
      else
        decide ((∀ i j : Fin 9, i < j → digit9 p i ≠ digit9 p j) ∧
          ∀ i j : Fin 9, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit9 p i) (digit9 p j)).val * 9 + (max (digit9 p i) (digit9 p j)).val) = true →
            forbidden9 d i j = true)
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK3 = true ∧
      exactSize 15 q &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 q := by
  intro badB badBe B q addr digit9 forbidden9 rowOK3 join free exactSize
  fin_cases r
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,367116804,9), (1,366538124,18), (1,364251476,36), (1,214061796,1152), (1,213483116,2304), (1,211196468,4608), (1,283374972,16448), (1,212148684,8320), (1,254669868,9216), (1,366526460,10), (1,367128468,17), (1,366537404,24), (1,352672164,7), (1,364258908,33)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715580,8), (1,374703916,16), (1,374966596,32), (1,375911140,64), (1,298188076,1024), (1,298176412,2048), (1,298439092,4096), (1,299383636,8192), (0,1,129), (0,2,258), (0,4,516)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715596,8), (1,374703932,16), (1,374966596,32), (1,375911372,64), (1,298188092,1024), (1,298176428,2048), (1,298439092,4096), (1,299383868,8192), (0,1,129), (0,6,774)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715820,8), (1,374704156,16), (1,374966596,32), (1,375911372,64), (1,298188316,1024), (1,298176652,2048), (1,298439092,4096), (1,299383868,8192), (0,7,903)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375644484,16), (1,375539508,32), (1,376011828,64), (1,299116980,2048), (1,299012004,4096), (1,299484324,8192), (1,367115900,6), (1,214060892,768), (1,286888556,16385)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375621156,8), (1,375644484,16), (1,375504516,32), (1,375976836,64), (1,299093652,1024), (1,299116980,2048), (1,298977012,4096), (1,299449332,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,367613820,5), (1,367562612,10), (1,367407028,48), (1,214558812,640), (1,214507604,1280), (1,214352020,6144), (1,365439692,68), (1,212384684,8704), (0,1,129), (1,284840820,16392), (1,367308596,18), (1,367413572,34), (1,212380148,9216), (1,214253588,2304), (1,214358564,4352), (1,214507532,1536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375306156,8), (1,375294492,16), (1,375504444,32), (1,375911140,64), (1,298778652,1024), (1,298766988,2048), (1,298976940,4096), (1,299383636,8192), (0,1,129), (0,2,258)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375306156,8), (1,375294492,16), (1,375504444,32), (1,375911140,64), (1,298778652,1024), (1,298766988,2048), (1,298976940,4096), (1,299383636,8192), (0,3,387)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376972580,8), (1,377001964,16), (1,377106932,32), (1,375911372,64), (1,300445076,1024), (1,300474460,2048), (1,300579428,4096), (1,299383868,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375624972,4), (1,375627564,8), (1,375645060,16), (1,377106700,32), (1,376161916,64), (1,299097468,512), (1,299100060,1024), (1,299117556,2048), (1,300579196,4096), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375624972,4), (1,375627564,8), (1,375645060,16), (1,377106700,32), (1,376161916,64), (1,299097468,512), (1,299100060,1024), (1,299117556,2048), (0,3,387)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375645060,16), (1,377095700,32), (1,376150916,64), (1,299117556,2048), (1,300568196,4096), (1,299623412,8192), (1,367115940,5), (1,214060932,640), (1,286888572,16386)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375621084,8), (1,375644412,16), (1,377106700,32), (1,376161916,64), (1,299093580,1024), (1,299116908,2048), (1,300579196,4096), (1,299634412,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376878852,4), (1,377038260,8), (1,377002372,16), (1,377106700,32), (1,376013180,64), (1,300351348,512), (1,300510756,1024), (1,300474868,2048), (1,367590420,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376972564,8), (1,377001964,16), (1,377106700,32), (1,375911372,64), (1,300445060,1024), (1,300474460,2048), (1,300579196,4096), (1,299383868,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,377042148,4), (1,377044740,8), (1,377062236,16), (1,377106700,32), (1,376170644,64), (1,300514644,512), (1,300517236,1024), (1,300534732,2048), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376870604,1), (1,376975588,2), (1,376870828,4), (1,376972564,8), (1,376885732,16), (1,377106700,32), (1,300343100,128), (1,300448084,256), (1,300343324,512), (1,300445060,1024), (1,300358228,2048)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376978316,1), (1,376995836,2), (1,376870828,4), (1,376979044,8), (1,377002372,16), (1,377106700,32), (1,300450812,128), (1,300468332,256), (1,300343324,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376970396,1), (1,376970404,2), (1,376970692,4), (1,376972564,8), (1,376885732,16), (1,377106700,32), (1,300442892,128), (1,300442900,256), (1,300443188,512), (1,300445060,1024)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,377041964,1), (1,377036172,2), (1,377042148,4), (1,376972564,8), (1,377001964,16), (1,377106700,32), (1,300514460,128), (1,300508668,256), (1,300514644,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

private lemma badB_card (r : Fin 21) :
    ((Finset.range 21).filter (fun t => ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t = true)).card =
      (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r := by
  fin_cases r <;> decide +kernel

private lemma badB_le_16 (r : Fin 21) : (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r ≤ 16 := by
  fin_cases r <;> decide

private lemma badB_getD (idx : ℕ) (h : idx < 21) :
    ([878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : List ℕ).getD idx 0 = (![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) ⟨idx, h⟩ := by
  interval_cases idx <;> rfl

private lemma step3_embed (r : Fin 21) (G : SimpleGraph (Fin 9)) (conn : G.Connected)
    (edges : G.edgeSet.ncard = 16)
    (hsub : ∀ i j : Fin 7, i < j →
      (G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true)) :
    ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  let badB : Fin 21 → ℕ := ![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
  let badBe : Fin 21 → ℕ := ![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8]
  let B := badB r
  let eB := badBe r
  let q := 16 - eB
  let addr (i j : ℕ) := j.choose 2 + i
  let digit9 (p : ℕ) (i : Fin 9) : Fin 9 := ⟨p / 9 ^ i.val % 9, Nat.mod_lt _ (by decide)⟩
  let forbidden9 (d : ℕ) (i j : Fin 9) : Bool :=
    if j.val < 7 then !(B.testBit (addr i.val j.val)) else d.testBit (addr i.val j.val - 21)
  let rowOK3 (row : ℕ × ℕ × ℕ) : Bool :=
    let (tag, p, d) := row
    if tag = 0 then
      decide ((∃ i : Fin 9, p.testBit i.val = false) ∧ (∃ j : Fin 9, p.testBit j.val = true) ∧
        ∀ i j : Fin 9, i < j → p.testBit i.val ≠ p.testBit j.val → forbidden9 d i j = true)
    else
      decide ((∀ i j : Fin 9, i < j → digit9 p i ≠ digit9 p j) ∧
        ∀ i j : Fin 9, i < j →
          (2251801971660822 : ℕ).testBit ((min (digit9 p i) (digit9 p j)).val * 9 + (max (digit9 p i) (digit9 p j)).val) = true →
          forbidden9 d i j = true)
  obtain ⟨X, hXlt, hXbits, hXcount⟩ := SmallCover.Seven.encoding_spec G
  have hlowbit : ∀ t < 21, X.testBit t = B.testBit t := by
    intro t ht
    obtain ⟨i, j, hij, rfl⟩ := addr_surj_21 t ht
    have h1 := hXbits ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    have h2 := hsub i j hij
    cases hx : X.testBit (j.val.choose 2 + i.val) <;>
      cases hb : B.testBit (j.val.choose 2 + i.val) <;> simp_all [B, badB]
  have hlowcard : ((Finset.range 21).filter fun t => X.testBit t = true).card = eB := by
    have heq : (Finset.range 21).filter (fun t => X.testBit t = true) =
        (Finset.range 21).filter (fun t => B.testBit t = true) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases ht : t < 21
      · simp [ht, hlowbit t ht]
      · simp [ht]
    rw [heq]
    exact badB_card r
  have h36 : ((Finset.range 36).filter fun t => X.testBit t = true).card = 16 :=
    hXcount.symm.trans edges
  let y := X >>> 21
  have hylt : y < 2 ^ 15 := by
    dsimp only [y]
    rw [Nat.shiftRight_eq_div_pow]
    have hXlt' : X < 2 ^ 15 * 2 ^ 21 := by
      have h36c : Nat.choose 9 2 = 15 + 21 := by decide
      rw [h36c, Nat.pow_add] at hXlt
      exact hXlt
    exact Nat.div_lt_of_lt_mul hXlt'
  have hycard : ((Finset.range 15).filter fun t => y.testBit t = true).card = q :=
    high_count_mask_15 X eB (badB_le_16 r) hlowcard h36
  obtain ⟨rs, hvalid, hcov⟩ := step3_cert r
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 15 q y (rs.map (fun row => row.2.2)) hylt hycard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok : rowOK3 row = true := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  have habsent {i j : Fin 9} (hij : i < j) (hG : G.Adj i j) : forbidden9 d i j = false := by
    dsimp only [forbidden9]
    split
    next hj7 =>
      have hi7 : i.val < 7 := lt_trans hij hj7
      have hB : B.testBit (j.val.choose 2 + i.val) = true := (hsub ⟨i.val, hi7⟩ ⟨j.val, hj7⟩ hij).mp hG
      dsimp only [addr]
      simp [hB]
    next hj7 =>
      dsimp only [addr]
      have hge := addr_ge_21 (i := i) (j := j) hj7
      have hlt := addr_lt_36 hij
      have hidx : j.val.choose 2 + i.val - 21 < 15 := by omega
      have hbit : y.testBit (j.val.choose 2 + i.val - 21) = true := by
        dsimp only [y]
        rw [Nat.testBit_shiftRight, show 21 + (j.val.choose 2 + i.val - 21) = j.val.choose 2 + i.val by omega]
        exact (hXbits i j hij).mpr hG
      exact havoid _ hidx hbit
  by_cases hcut : tag = 0
  · simp only [rowOK3, hcut, if_true, decide_eq_true_eq] at hok
    obtain ⟨h0, h1, hmask⟩ := hok
    obtain ⟨i, j, hG, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z : Fin 9 => p.testBit z.val) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · have := hmask i j lt hne
      simp [habsent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [habsent gt hG.symm] at this
  · simp only [rowOK3, hcut, if_false, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    let e : Fin 9 ↪ Fin 9 := ⟨digit9 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨e, ?_⟩
    have forward {i j : Fin 9} (lt : i < j) (hG : G.Adj i j) :
        (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
      cases bit : (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [habsent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · exact forward lt hG
    · simpa only [min_comm (e j) (e i), max_comm (e j) (e i)] using forward gt hG.symm

set_option maxRecDepth 64000 in
private lemma step2_classify (H : SimpleGraph (Fin 7)) (e : ℕ)
    (he : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8) (hcard : H.edgeSet.ncard = e) :
    (∃ e7 : Fin 7 ↪ Fin 7, ∀ i j, H.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e7 i) (e7 j)).val * 9 + (max (e7 i) (e7 j)).val) = false) ∨
    (∃ (r : Fin 21) (q : Equiv.Perm (Fin 7)), ∀ i j : Fin 7, i < j →
      (H.Adj (q i) (q j) ↔ ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true)) := by
  classical
  obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) (fun v => H.degree v) Finset.univ_nonempty
  have hsum : ∑ v : Fin 7, H.degree v = 2 * e := by
    rw [H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]
  have hmax_ge : 2 * e ≤ 7 * H.degree w := by
    have hle : ∑ v : Fin 7, H.degree v ≤ ∑ _v : Fin 7, H.degree w :=
      Finset.sum_le_sum (fun v _ => hwmax v (Finset.mem_univ v))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  let σ : Equiv.Perm (Fin 7) := Equiv.swap (Fin.last 6) w
  let H₀ := H.comap σ
  obtain ⟨τ, kfin, hτlast, hτnorm⟩ := SmallEight.normalize_last (n := 6) H₀
  let π : Equiv.Perm (Fin 7) := τ.trans σ
  let H₁ := H.comap π
  have hH₁_eq : H₁ = H₀.comap τ := rfl
  let iso : H₁ ≃g H := SimpleGraph.Iso.comap π H
  have hcard₁ : H₁.edgeSet.ncard = e := by
    have h := iso.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans hcard
  have hnorm₁ : ∀ i : Fin 6, H₁.Adj i.castSucc (Fin.last 6) ↔ i.val < kfin.val := by
    intro i
    change H₀.Adj (τ i.castSucc) (τ (Fin.last 6)) ↔ i.val < kfin.val
    exact hτnorm i
  have hk_eq_deg : kfin.val = H.degree w := by
    have hdeg₁ : H₁.degree (Fin.last 6) = H.degree w := by
      have h1 := iso.degree_eq (Fin.last 6)
      have h2 : iso (Fin.last 6) = w := by
        change σ (τ (Fin.last 6)) = w
        rw [hτlast]
        simp [σ]
      have hdeg : ∀ a b : Fin 7, a = b → H.degree a = H.degree b := by rintro a _ rfl; rfl
      exact h1.symm.trans (hdeg _ _ h2)
    have hnb : H₁.neighborFinset (Fin.last 6) =
        Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = Fin.last 6
      · subst x
        have : ¬ (6 < kfin.val) := by have := kfin.isLt; omega
        simp [this]
      · have hx6 : x.val < 6 := by have := x.isLt; have : x.val ≠ 6 := fun h => hx (Fin.ext h); omega
        have hxcast : (⟨x.val, hx6⟩ : Fin 6).castSucc = x := Fin.ext rfl
        rw [H₁.adj_comm, ← hxcast]
        exact hnorm₁ ⟨x.val, hx6⟩
    have hcard_nb : (Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val)).card = kfin.val := by
      let f : Fin kfin.val → Fin 7 := fun i => ⟨i.val, lt_trans i.isLt kfin.isLt⟩
      have himg : (Finset.univ : Finset (Fin kfin.val)).image f =
          Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, f]
        constructor
        · rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt
        · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f, Fin.ext_iff] using h)),
        Finset.card_univ, Fintype.card_fin]
    rw [← hdeg₁, ← H₁.card_neighborFinset_eq_degree, hnb, hcard_nb]
  have hklo : 2 * e ≤ 7 * kfin.val := by rw [hk_eq_deg]; exact hmax_ge
  have hkhi : kfin.val ≤ 6 := Nat.lt_succ_iff.mp kfin.isLt
  have hke : kfin.val ≤ e := by
    have hle : H.degree w ≤ H.edgeFinset.card := by
      rw [← H.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card (H.incidenceFinset_subset w)
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard] at hle
    omega
  obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H₁
  have hcutbit (i : ℕ) (hi : i < 6) : x.testBit (15 + i) = decide (i < kfin.val) := by
    have hit := (hxbits _ _ (Fin.castSucc_lt_last (⟨i, hi⟩ : Fin 6))).trans (hnorm₁ ⟨i, hi⟩)
    change x.testBit (15 + i) = true ↔ i < kfin.val at hit
    cases hb : x.testBit (15 + i)
    · have hnot : ¬ (i < kfin.val) := fun h => by have := hit.mpr h; simp [hb] at this
      simp [hnot]
    · have hlt : i < kfin.val := hit.mp hb
      simp [hlt]
  have hqty : ((Finset.range 21).filter fun i => x.testBit i = true).card = e :=
    hxcount.symm.trans hcard₁
  let z := x % 2 ^ 15
  have hzlt : z < 2 ^ 15 := Nat.mod_lt _ (by decide)
  have hzcard := low_count_mask_15 x e kfin.val hkhi hke hcutbit hqty
  let badBList : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
  let addr (i j : ℕ) := j.choose 2 + i
  let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
  let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
    if j.val = 6 then decide (kfin.val ≤ i.val) else d.testBit (addr i.val j.val)
  obtain ⟨rs, hvalid, hcov⟩ := step2_cert_all e kfin.val he hklo hkhi hke
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 15 (e - kfin.val) z (rs.map (fun r => r.2.2)) hzlt hzcard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  by_cases htag : tag = 0
  · left
    simp only [htag, ↓reduceIte, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    have habsent {i j : Fin 7} (hij : i < j) (hH : H₁.Adj i j) : forbidden7 d i j = false := by
      dsimp only [forbidden7]
      split
      next hj6 =>
        have hi6 : i.val < 6 := lt_of_lt_of_eq hij hj6
        have hjlast : j = Fin.last 6 := Fin.ext hj6
        have hlt := (hnorm₁ ⟨i.val, hi6⟩).mp (hjlast ▸ hH)
        simpa only [decide_eq_false_iff_not, not_le] using hlt
      next hj6 =>
        have h15 := addr_lt_15 hij hj6
        exact havoid _ h15 (by simpa only [z, addr, low_bit_15 _ _ h15] using (hxbits i j hij).mpr hH)
    let e₁ : Fin 7 ↪ Fin 7 := ⟨digit7 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    have forward {i j : Fin 7} (lt : i < j) (hH : H₁.Adj i j) :
        (2251801971660822 : ℕ).testBit ((min (e₁ i) (e₁ j)).val * 9 + (max (e₁ i) (e₁ j)).val) = false := by
      cases bit : (2251801971660822 : ℕ).testBit ((min (e₁ i) (e₁ j)).val * 9 + (max (e₁ i) (e₁ j)).val) with
      | false => rfl
      | true =>
        have h : forbidden7 d i j = true := hm i j lt bit
        simp [habsent lt hH] at h
    refine ⟨π.symm.toEmbedding.trans e₁, fun i j hG => ?_⟩
    have hH₁ : H₁.Adj (π.symm i) (π.symm j) := by
      change H.Adj (π (π.symm i)) (π (π.symm j))
      simpa using hG
    change (2251801971660822 : ℕ).testBit
      ((min (e₁ (π.symm i)) (e₁ (π.symm j))).val * 9 + (max (e₁ (π.symm i)) (e₁ (π.symm j))).val) = false
    rcases lt_or_gt_of_ne hH₁.ne with lt | gt
    · exact forward lt hH₁
    · simpa only [min_comm (e₁ (π.symm j)) (e₁ (π.symm i)), max_comm (e₁ (π.symm j)) (e₁ (π.symm i))] using
        forward gt hH₁.symm
  · right
    simp only [htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hbi, hzc⟩, hinj⟩, hiso⟩ := hok
    have hdcard : ((Finset.range 15).filter (fun t => d.testBit t = false)).card = e - kfin.val :=
      (zeroCount_eq_card 15 d).symm.trans hzc
    have hzeq := bit_eq_not_of_avoid z d (e - kfin.val) hzcard hdcard havoid
    have hqinj : Function.Injective (digit7 p) := fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm
    let q : Equiv.Perm (Fin 7) := Equiv.ofBijective (digit7 p) (Finite.injective_iff_bijective.mp hqinj)
    let rfin : Fin 21 := ⟨tag - 1, hbi⟩
    have hbm : badBList.getD (tag - 1) 0 = (![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) rfin :=
      badB_getD (tag - 1) hbi
    have hH₁_iff : ∀ a b : Fin 7, a < b →
        (H₁.Adj a b ↔ ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) rfin).testBit
          ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) = true) := by
      intro a b hab
      have hspec : (!(forbidden7 d a b)) = (badBList.getD (tag - 1) 0).testBit
          ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) := hiso a b hab
      rw [hbm] at hspec
      dsimp only [forbidden7] at hspec
      by_cases hb6 : b.val = 6
      · have ha6 : a.val < 6 := lt_of_lt_of_eq hab hb6
        have hblast : b = Fin.last 6 := Fin.ext hb6
        have h1 : H₁.Adj a b ↔ a.val < kfin.val := by
          rw [hblast]; exact hnorm₁ ⟨a.val, ha6⟩
        simp only [hb6, ↓reduceIte] at hspec
        have hneg : (!decide (kfin.val ≤ a.val)) = decide (a.val < kfin.val) := by
          by_cases hlt : a.val < kfin.val
          · have hge : ¬ (kfin.val ≤ a.val) := by omega
            simp [hlt, hge]
          · have hge : kfin.val ≤ a.val := by omega
            simp [hlt, hge]
        rw [hneg] at hspec
        rw [h1, ← hspec, decide_eq_true_eq]
      · have h15 := addr_lt_15 hab hb6
        have h1 : H₁.Adj a b ↔ x.testBit (b.val.choose 2 + a.val) = true := (hxbits a b hab).symm
        have h2 : x.testBit (b.val.choose 2 + a.val) = (!d.testBit (b.val.choose 2 + a.val)) := by
          rw [← low_bit_15 x _ h15]
          exact hzeq _ h15
        simp only [hb6, ↓reduceIte, addr] at hspec
        rw [h1, h2, hspec]
    refine ⟨rfin, q.symm.trans π, fun i j hij => ?_⟩
    change H₁.Adj (q.symm i) (q.symm j) ↔ _
    rcases lt_or_gt_of_ne (q.symm.injective.ne hij.ne) with hlt | hgt
    · have h := hH₁_iff (q.symm i) (q.symm j) hlt
      simpa only [Equiv.apply_symm_apply, max_eq_right hij.le, min_eq_left hij.le] using h
    · have h := hH₁_iff (q.symm j) (q.symm i) hgt
      rw [H₁.adj_comm]
      simpa only [Equiv.apply_symm_apply, max_eq_left hij.le, min_eq_right hij.le] using h

private lemma exists_two_drop (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (conn : G.Connected) (edges : G.edgeSet.ncard = 16) :
    ∃ u v : Fin 9, u ≠ v ∧
      8 ≤ G.degree u + G.degree v - (if G.Adj u v then 1 else 0) := by
  have hsum : ∑ x : Fin 9, G.degree x = 32 := by
    rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  have hpos : ∀ x : Fin 9, 1 ≤ G.degree x := by
    intro x
    have h0 : ∃ a : Fin 9, decide (a = x) = false := by
      by_cases hx : x = 0
      · exact ⟨1, by simp [hx]⟩
      · exact ⟨0, by simp [Ne.symm hx]⟩
    have h1 : ∃ a : Fin 9, decide (a = x) = true := ⟨x, by simp⟩
    obtain ⟨a, b, hab, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z => decide (z = x)) h0 h1
    by_cases ha : a = x
    · subst ha
      have : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, this⟩
    · have hb : b = x := by
        by_contra hb
        simp [ha, hb] at hne
      subst hb
      have : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a, this⟩
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 9)) (fun v => G.degree v) Finset.univ_nonempty
  have hdeg_le : ∀ x : Fin 9, G.degree x ≤ G.degree u := fun x => humax x (Finset.mem_univ x)
  have hdu_ge : 4 ≤ G.degree u := by
    have hle : ∑ x : Fin 9, G.degree x ≤ ∑ _x : Fin 9, G.degree u :=
      Finset.sum_le_sum (fun x _ => hdeg_le x)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hdu_le : G.degree u ≤ 8 := by
    have := G.degree_lt_card_verts u
    simp only [Fintype.card_fin] at this
    omega
  have hcases : G.degree u = 4 ∨ G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 ∨ G.degree u = 8 := by omega
  rcases hcases with hdu4 | hdu5 | hdu6 | hdu7 | hdu8
  · let S : Finset (Fin 9) := Finset.univ.filter (fun x => G.degree x = 4)
    have hScard : 5 ≤ S.card := by
      have h1 : ∑ x ∈ S, G.degree x = 4 * S.card := by
        calc ∑ x ∈ S, G.degree x = ∑ _x ∈ S, 4 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = 4 * S.card := by simp [mul_comm]
      have h2 : ∑ x ∈ Finset.univ \ S, G.degree x ≤ 3 * (Finset.univ \ S).card := by
        calc ∑ x ∈ Finset.univ \ S, G.degree x ≤ ∑ _x ∈ Finset.univ \ S, 3 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hnot : G.degree x ≠ 4 := by
                intro h4; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h4⟩)
              have hle := hdeg_le x
              omega
          _ = 3 * (Finset.univ \ S).card := by simp [mul_comm]
      have hpart : ∑ x ∈ Finset.univ \ S, G.degree x + ∑ x ∈ S, G.degree x = 32 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S), hsum]
      have hcpart : S.card + (Finset.univ \ S).card = 9 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        have : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        omega
      omega
    have hSlt9 : S.card < 9 := by
      by_contra hge
      have hS9 : S = Finset.univ := Finset.eq_univ_of_card S (by
        rw [Fintype.card_fin]
        have : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        omega)
      have : ∑ x : Fin 9, G.degree x = 36 := by
        rw [← hS9]
        calc ∑ x ∈ S, G.degree x = ∑ _x ∈ S, 4 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = 4 * S.card := by simp [mul_comm]
          _ = 36 := by rw [hS9]; decide
      omega
    by_contra! hbad
    have hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a ha b hb hne
      by_contra hno
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      have := hbad a b hne
      simp [hno, hda, hdb] at this
    have h0 : ∃ a : Fin 9, decide (a ∈ S) = false := by
      have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        omega)
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, by simp [(Finset.mem_sdiff.mp ha).2]⟩
    have h1 : ∃ a : Fin 9, decide (a ∈ S) = true := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨a, by simp [ha]⟩
    obtain ⟨a, b, hab, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z => decide (z ∈ S)) h0 h1
    have hcut_in : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
      intro x hx y hxy
      have hsub : S.erase x ⊆ G.neighborFinset x := by
        intro z hz
        obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hz
        exact (G.mem_neighborFinset x z).mpr (hclique x hx z hzS hzne.symm)
      have hcard_er : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      have hdegx : (G.neighborFinset x).card = 4 := by
        rw [G.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hx).2]
      have hS5 : S.card = 5 := by
        have := Finset.card_le_card hsub
        omega
      have heq : S.erase x = G.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy : y ∈ S.erase x := heq ▸ (G.mem_neighborFinset x y).mpr hxy
      exact (Finset.mem_erase.mp hy).2
    by_cases ha : a ∈ S
    · have hb : b ∈ S := hcut_in a ha b hab
      simp [ha, hb] at hne
    · have hb : b ∈ S := by
        by_contra hb
        simp [ha, hb] at hne
      have : a ∈ S := hcut_in b hb a hab.symm
      exact ha this
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdu5]
    have hMcard : M.card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    by_cases hM3 : ∃ v ∈ M, 3 ≤ G.degree v
    · obtain ⟨v, hvM, hdv⟩ := hM3
      obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
      have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
      have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
      exact ⟨u, v, hne, by simp [hno, hdu5]; omega⟩
    · push Not at hM3
      have hMsum : ∑ v ∈ M, G.degree v ≤ 6 := by
        calc ∑ v ∈ M, G.degree v ≤ ∑ _v ∈ M, 2 := Finset.sum_le_sum (fun v hv => by have := hM3 v hv; omega)
          _ = 2 * M.card := by simp [mul_comm]
          _ = 6 := by rw [hMcard]
      have hsplit : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v + G.degree u = 32 := by
        have h1 : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v = ∑ v ∈ Finset.univ.erase u, G.degree v :=
          Finset.sum_sdiff hNsub
        have h2 : ∑ v ∈ Finset.univ.erase u, G.degree v + G.degree u = ∑ v : Fin 9, G.degree v :=
          Finset.sum_erase_add _ _ (Finset.mem_univ u)
        omega
      have hNsum : 21 ≤ ∑ v ∈ N, G.degree v := by omega
      have hN5 : ∃ v ∈ N, 5 ≤ G.degree v := by
        by_contra! hlt
        have : ∑ v ∈ N, G.degree v ≤ 20 := by
          calc ∑ v ∈ N, G.degree v ≤ ∑ _v ∈ N, 4 := Finset.sum_le_sum (fun v hv => by have := hlt v hv; omega)
            _ = 4 * N.card := by simp [mul_comm]
            _ = 20 := by rw [hNcard]
        omega
      obtain ⟨v, hvN, hdv⟩ := hN5
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      exact ⟨u, v, hadj.ne, by simp [hadj, hdu5]; omega⟩
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 6 := by rw [G.card_neighborFinset_eq_degree, hdu6]
    have hMcard : M.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    by_cases hM2 : ∃ v ∈ M, 2 ≤ G.degree v
    · obtain ⟨v, hvM, hdv⟩ := hM2
      obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
      have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
      have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
      exact ⟨u, v, hne, by simp [hno, hdu6]; omega⟩
    · push Not at hM2
      have hMsum : ∑ v ∈ M, G.degree v ≤ 2 := by
        calc ∑ v ∈ M, G.degree v ≤ ∑ _v ∈ M, 1 := Finset.sum_le_sum (fun v hv => by have := hM2 v hv; omega)
          _ = 1 * M.card := by simp [mul_comm]
          _ = 2 := by rw [hMcard]
      have hsplit : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v + G.degree u = 32 := by
        have h1 : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v = ∑ v ∈ Finset.univ.erase u, G.degree v :=
          Finset.sum_sdiff hNsub
        have h2 : ∑ v ∈ Finset.univ.erase u, G.degree v + G.degree u = ∑ v : Fin 9, G.degree v :=
          Finset.sum_erase_add _ _ (Finset.mem_univ u)
        omega
      have hNsum : 24 ≤ ∑ v ∈ N, G.degree v := by omega
      have hN4 : ∃ v ∈ N, 4 ≤ G.degree v := by
        by_contra! hlt
        have : ∑ v ∈ N, G.degree v ≤ 18 := by
          calc ∑ v ∈ N, G.degree v ≤ ∑ _v ∈ N, 3 := Finset.sum_le_sum (fun v hv => by have := hlt v hv; omega)
            _ = 3 * N.card := by simp [mul_comm]
            _ = 18 := by rw [hNcard]
        omega
      obtain ⟨v, hvN, hdv⟩ := hN4
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      exact ⟨u, v, hadj.ne, by simp [hadj, hdu6]; omega⟩
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 7 := by rw [G.card_neighborFinset_eq_degree, hdu7]
    have hMcard : M.card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    obtain ⟨v, hvM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
    have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
    have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
    have hdv := hpos v
    exact ⟨u, v, hne, by simp [hno, hdu7]; omega⟩
  · obtain ⟨v, hne⟩ : ∃ v : Fin 9, u ≠ v := by
      by_cases hu0 : u = 0
      · exact ⟨1, by simp [hu0]⟩
      · exact ⟨0, hu0⟩
    have hdv := hpos v
    exact ⟨u, v, hne, by by_cases hadj : G.Adj u v <;> simp [hadj, hdu8]; omega⟩

private lemma sub7_card_le (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (edges : G.edgeSet.ncard = 16)
    (hdrop : 8 ≤ G.degree (7 : Fin 9) + G.degree (8 : Fin 9) - (if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0)) :
    (G.comap (Fin.castLEEmb (by decide : 7 ≤ 9))).edgeSet.ncard ≤ 8 := by
  let ι : Fin 7 ↪ Fin 9 := Fin.castLEEmb (by decide : 7 ≤ 9)
  let H := G.comap ι
  let mapE : Sym2 (Fin 7) → Sym2 (Fin 9) := Sym2.map ι
  have hmap_inj : Function.Injective mapE := Sym2.map.injective ι.injective
  let E7 : Finset (Sym2 (Fin 9)) := H.edgeFinset.image mapE
  let I78 : Finset (Sym2 (Fin 9)) := G.incidenceFinset 7 ∪ G.incidenceFinset 8
  have hE7sub : E7 ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset] at he' ⊢
      exact he'
  have hIsub : I78 ⊆ G.edgeFinset :=
    Finset.union_subset (G.incidenceFinset_subset 7) (G.incidenceFinset_subset 8)
  have hdisj : Disjoint E7 I78 := by
    rw [Finset.disjoint_left]
    intro e he7 heI
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he7
    rcases Finset.mem_union.mp heI with h7 | h8
    · have hm : (7 : Fin 9) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 7 _).mp h7 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx7 : x.val = 7 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
    · have hm : (8 : Fin 9) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 8 _).mp h8 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx8 : x.val = 8 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
  have hinter : (G.incidenceFinset 7 ∩ G.incidenceFinset 8).card =
      if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0 := by
    by_cases hadj : G.Adj (7 : Fin 9) (8 : Fin 9)
    · have heq : G.incidenceFinset 7 ∩ G.incidenceFinset 8 = {s((7 : Fin 9), (8 : Fin 9))} := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, h7⟩, ⟨_, h8⟩⟩
          induction e using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.mem_iff] at h7 h8
            rcases h7 with rfl | rfl <;> rcases h8 with h8 | h8
            · exact absurd h8 (by decide)
            · subst h8; rfl
            · subst h8; exact Sym2.eq_swap
            · exact absurd h8 (by decide)
        · rintro rfl
          exact ⟨⟨hadj, by simp⟩, ⟨hadj, by simp⟩⟩
      rw [if_pos hadj, heq, Finset.card_singleton]
    · have heq : G.incidenceFinset 7 ∩ G.incidenceFinset 8 = ∅ := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨he, h7⟩, ⟨_, h8⟩⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.mem_iff] at h7 h8
          rcases h7 with rfl | rfl <;> rcases h8 with h8 | h8
          · exact absurd h8 (by decide)
          · subst h8; exact hadj he
          · subst h8; exact hadj he.symm
          · exact absurd h8 (by decide)
      rw [if_neg hadj, heq, Finset.card_empty]
  have hIcard : I78.card = G.degree 7 + G.degree 8 - (if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0) := by
    have hu := Finset.card_union_add_card_inter (G.incidenceFinset 7) (G.incidenceFinset 8)
    rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree, hinter] at hu
    dsimp only [I78]
    omega
  have hsum_le : E7.card + I78.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hE7sub hIsub)
  have hE7card : E7.card = H.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ hmap_inj, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hGcard : G.edgeFinset.card = 16 := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  change H.edgeSet.ncard ≤ 8
  omega

private lemma lift_embed7 (G : SimpleGraph (Fin 9)) (e7 : Fin 7 ↪ Fin 7)
    (he7 : ∀ i j : Fin 7, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ →
      (2251801971660822 : ℕ).testBit ((min (e7 i) (e7 j)).val * 9 + (max (e7 i) (e7 j)).val) = false) :
    ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  let f : Fin 9 → Fin 9 := fun x =>
    if hx : x.val < 7 then ⟨(e7 ⟨x.val, hx⟩).val, by omega⟩ else x
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have : e7 ⟨a.val, ha⟩ = e7 ⟨b.val, hb⟩ := Fin.ext (by simpa [Fin.ext_iff] using hab)
      have := e7.injective this
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · have : (e7 ⟨a.val, ha⟩).val = b.val := by simpa [Fin.ext_iff] using hab
      omega
    · have : a.val = (e7 ⟨b.val, hb⟩).val := by simpa [Fin.ext_iff] using hab
      omega
    · exact hab
  refine ⟨⟨f, hfinj⟩, fun i j hij => ?_⟩
  change (2251801971660822 : ℕ).testBit ((min (f i) (f j)).val * 9 + (max (f i) (f j)).val) = false
  by_cases hi : i.val < 7
  · by_cases hj : j.val < 7
    · have h := he7 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      have hfi : (f i).val = (e7 ⟨i.val, hi⟩).val := by simp [f, hi]
      have hfj : (f j).val = (e7 ⟨j.val, hj⟩).val := by simp [f, hj]
      have hmin : (min (f i) (f j)).val = (min (e7 ⟨i.val, hi⟩) (e7 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e7 ⟨i.val, hi⟩ ≤ e7 ⟨j.val, hj⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [min_eq_left h1, min_eq_left h2, hfi]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e7 ⟨j.val, hj⟩ ≤ e7 ⟨i.val, hi⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [min_eq_right h1, min_eq_right h2, hfj]
      have hmax : (max (f i) (f j)).val = (max (e7 ⟨i.val, hi⟩) (e7 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e7 ⟨i.val, hi⟩ ≤ e7 ⟨j.val, hj⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [max_eq_right h1, max_eq_right h2, hfj]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e7 ⟨j.val, hj⟩ ≤ e7 ⟨i.val, hi⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [max_eq_left h1, max_eq_left h2, hfi]
      rw [hmin, hmax]
      exact h
    · apply univ78 (f i) (f j)
      right
      simp [f, hj]
      omega
  · apply univ78 (f i) (f j)
    left
    simp [f, hi]
    omega

private theorem nine_sparse (G : SimpleGraph (Fin 9)) (conn : G.Connected) (edges : G.edgeSet.ncard = 16) :
    ∃ m ∈ ([2251801971660822] : List ℕ), ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  classical
  obtain ⟨u, v, huv, hdrop⟩ := exists_two_drop G conn edges
  let σ₁ : Equiv.Perm (Fin 9) := Equiv.swap 7 u
  let w : Fin 9 := σ₁.symm v
  have hw7 : w ≠ 7 := by
    intro h
    apply huv
    have : σ₁ w = σ₁ 7 := congrArg σ₁ h
    simp [w, σ₁] at this
    exact this.symm
  let σ₂ : Equiv.Perm (Fin 9) := Equiv.swap 8 w
  let f : Equiv.Perm (Fin 9) := σ₂.trans σ₁
  have hf7 : f 7 = u := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 9) ≠ 8) hw7.symm,
      σ₁, Equiv.swap_apply_left]
  have hf8 : f 8 = v := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_left, w, Equiv.apply_symm_apply]
  let G' := G.comap f
  let isoG : G' ≃g G := SimpleGraph.Iso.comap f G
  have hconn' : G'.Connected := isoG.connected_iff.mpr conn
  have hedges' : G'.edgeSet.ncard = 16 := by
    have h := isoG.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans edges
  have hdrop' : 8 ≤ G'.degree 7 + G'.degree 8 - (if G'.Adj 7 8 then 1 else 0) := by
    have hdeg : ∀ a b : Fin 9, a = b → G.degree a = G.degree b := by rintro a _ rfl; rfl
    have hd7 : G'.degree 7 = G.degree u := (isoG.degree_eq 7).symm.trans (hdeg _ _ hf7)
    have hd8 : G'.degree 8 = G.degree v := (isoG.degree_eq 8).symm.trans (hdeg _ _ hf8)
    have ha78 : G'.Adj 7 8 ↔ G.Adj u v := by rw [← hf7, ← hf8]; rfl
    rw [hd7, hd8]
    by_cases h : G.Adj u v
    · rw [if_pos (ha78.mpr h)]
      rw [if_pos h] at hdrop
      exact hdrop
    · rw [if_neg (mt ha78.mp h)]
      rw [if_neg h] at hdrop
      exact hdrop
  let H : SimpleGraph (Fin 7) := G'.comap (Fin.castLEEmb (by decide : 7 ≤ 9))
  have hHle8 : H.edgeSet.ncard ≤ 8 := sub7_card_le G' hedges' hdrop'
  suffices hG' : ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G'.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false by
    obtain ⟨e, he⟩ := hG'
    refine ⟨2251801971660822, by decide, f.symm.toEmbedding.trans e, fun i j hij => ?_⟩
    apply he
    change G.Adj (f (f.symm i)) (f (f.symm j))
    simpa using hij
  by_cases hH5 : H.edgeSet.ncard ≤ 5
  · obtain ⟨H', hHH', hH'5⟩ := SmallTable.Sparse.enlarge H hH5 (by decide)
    rcases step2_classify H' 5 (Or.inl rfl) hH'5 with ⟨e7, he7⟩ | ⟨r, q, hq⟩
    · exact lift_embed7 G' e7 (fun i j hij => he7 i j (hHH' hij))
    · exfalso
      have hBge6 : 6 ≤ (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r := by fin_cases r <;> decide
      let H'' := H'.comap q
      have hcard'' : H''.edgeSet.ncard = 5 := by
        have h := (SimpleGraph.Iso.comap q H').card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hH'5
      obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H''
      have hbit : ∀ t < 21, x.testBit t = ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t := by
        intro t ht
        obtain ⟨i, j, hij, rfl⟩ := addr_surj_21 t ht
        have h1 : x.testBit (j.val.choose 2 + i.val) = true ↔ H'.Adj (q i) (q j) := hxbits i j hij
        have h2 := hq i j hij
        cases hx : x.testBit (j.val.choose 2 + i.val) <;>
          cases hb : ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) <;> simp_all
      have hflt : (Finset.range 21).filter (fun t => x.testBit t = true) =
          (Finset.range 21).filter (fun t => ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]
        by_cases ht : t < 21
        · simp [ht, hbit t ht]
        · simp [ht]
      have h5 : ((Finset.range 21).filter (fun t => x.testBit t = true)).card = 5 :=
        hxcount.symm.trans hcard''
      rw [hflt, badB_card r] at h5
      omega
  · have hHcases : H.edgeSet.ncard = 6 ∨ H.edgeSet.ncard = 7 ∨ H.edgeSet.ncard = 8 := by omega
    rcases step2_classify H H.edgeSet.ncard (Or.inr hHcases) rfl with ⟨e7, he7⟩ | ⟨r, q, hq⟩
    · exact lift_embed7 G' e7 he7
    · let g : Fin 9 → Fin 9 := fun x => if hx : x.val < 7 then ⟨(q ⟨x.val, hx⟩).val, by omega⟩ else x
      let ginv : Fin 9 → Fin 9 := fun x => if hx : x.val < 7 then ⟨(q.symm ⟨x.val, hx⟩).val, by omega⟩ else x
      let π9 : Equiv.Perm (Fin 9) :=
        { toFun := g
          invFun := ginv
          left_inv := fun x => by
            dsimp only [g, ginv]
            by_cases hx : x.val < 7
            · simp [hx]
            · simp [hx]
          right_inv := fun x => by
            dsimp only [g, ginv]
            by_cases hx : x.val < 7
            · simp [hx]
            · simp [hx] }
      let G₂ := G'.comap π9
      let iso₂ : G₂ ≃g G' := SimpleGraph.Iso.comap π9 G'
      have hconn₂ : G₂.Connected := iso₂.connected_iff.mpr hconn'
      have hedges₂ : G₂.edgeSet.ncard = 16 := by
        have h := iso₂.card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hedges'
      have hsub₂ : ∀ i j : Fin 7, i < j →
          (G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
            ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true) := by
        intro i j hij
        have h1 : G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ H.Adj (q i) (q j) := by
          change G'.Adj (π9 ⟨i.val, by omega⟩) (π9 ⟨j.val, by omega⟩) ↔ _
          simp only [π9, Equiv.coe_fn_mk, g, i.isLt, j.isLt, dite_true]
          rfl
        exact h1.trans (hq i j hij)
      obtain ⟨e₂, he₂⟩ := step3_embed r G₂ hconn₂ hedges₂ hsub₂
      refine ⟨π9.symm.toEmbedding.trans e₂, fun i j hij => ?_⟩
      apply he₂
      change G'.Adj (π9 (π9.symm i)) (π9 (π9.symm j))
      simpa using hij

end NineSparse


/-! The ten-vertex covering. Classify graphs avoiding the cores of both forbidden masks.
Delete a minimum-degree vertex, classify the induced graph, and certify all relevant extensions.
Only minimum-degree attachments are needed. The final table is empty. -/

/- Finite records for the ten-vertex forbidden-graph classification. -/
namespace Astra1182.Ten
private def threshold : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 10 | 7 => 14 | 8 => 18 | 9 => 22 | 10 => 27 | _ => 0

private def pair (t i j : Nat) := let a:=min i j; let b:=max i j
  decide (i≠j) && t.testBit (a*(19-a)/2 + b-a-1)
private def augment (n t h i j : Nat) := if i=j then false else
  if max i j=n then h.testBit (min i j) else pair t i j

private def order (kind : Bool) : Nat := if kind then 8 else 10
private def mask (kind : Bool) : Nat := if kind then 72057645653176374 else 618970019714747783169716278
private def core (kind : Bool) (i j : Fin (order kind)) :=
  (mask kind).testBit ((min i j).val*10+(max i j).val)
private def label (n code i : Nat) : Fin (n+1) := Fin.ofNat (n+1) ((code >>> (4*i)) %16)
private def weight (n h : Nat) := (Finset.univ.filter (fun i : Fin n => h.testBit i.val)).card

private theorem pair_symm (t i j) : pair t i j = pair t j i := by simp [pair,min_comm i j,max_comm i j,(eq_comm : i=j ↔ j=i)]
private theorem aug_symm (n t h i j) : augment n t h i j = augment n t h j i := by
  simp only [augment, min_comm i j, max_comm i j,pair_symm t i j,(eq_comm : i=j ↔ j=i)]

private abbrev Shape := Nat × Nat
private abbrev CopyRule := Nat × Bool × Nat
private abbrev IsoRule := Nat × Nat × Nat

private def goodCopy (n t : Nat) (w : CopyRule) : Prop :=
  Function.Injective (fun i : Fin (order w.2.1) => label n w.2.2 i.val) ∧
    ∀ i j : Fin (order w.2.1), core w.2.1 i j=true →
      augment n t w.1 (label n w.2.2 i.val).val (label n w.2.2 j.val).val = true
private instance (n t w) : Decidable (goodCopy n t w) := by unfold goodCopy; infer_instance

private def goodIso (n : Nat) (s : Shape) (children : List Shape) (w : IsoRule) : Prop :=
  (w.2.1,s.2 + weight n w.1) ∈ children ∧
  Function.Injective (fun i : Fin (n+1) => label n w.2.2 i.val) ∧
    ∀ i j : Fin (n+1), pair w.2.1 i.val j.val =
      augment n s.1 w.1 (label n w.2.2 i.val).val (label n w.2.2 j.val).val
private instance (n s c w) : Decidable (goodIso n s c w) := by unfold goodIso; infer_instance

private def augmentedDegree (n t h i : Nat) :=
  (Finset.univ.filter (fun j : Fin (n+1) => augment n t h i j.val)).card
private def covers (n : Nat) (s : Shape) (ws : List CopyRule) (zs : List IsoRule) : Prop :=
  ∀ h : Fin (2^n), threshold (n+1) ≤ s.2 + weight n h.val → s.2 + weight n h.val ≤ 27 →
    (∀ j : Fin n, weight n h.val ≤ augmentedDegree n s.1 h.val j.val) →
    (∃ w ∈ ws, (w.1 &&& h.val) = w.1) ∨ ∃ z ∈ zs, z.1=h.val
private instance (n s ws zs) : Decidable (covers n s ws zs) := by unfold covers; infer_instance

private def row (n : Nat) (s : Shape) (next : List Shape) : Prop :=
  ∃ ws : List CopyRule, ∃ zs : List IsoRule, (∀w∈ws, goodCopy n s.1 w) ∧
    (∀z∈zs, goodIso n s next z) ∧ covers n s ws zs

private theorem augment_mono {n t r h i j} (inc : r &&& h=r) (hit : augment n t r i j=true) :
    augment n t h i j=true := by
  by_cases hd : i=j
  · simp [augment,hd] at hit
  by_cases hl : max i j=n
  · have old : r.testBit (min i j)=true := by simpa [augment,hd,hl] using hit
    have eq := congrArg (fun x : Nat => x.testBit (min i j)) inc
    simpa [Nat.testBit_and,old,augment,hd,hl] using eq
  · simpa [augment,hd,hl] using hit

private theorem dropBound : ∀ n : Fin 10, ∀ m d : Fin 28,
    threshold (n.val+1) ≤ m.val → (n.val+1)*d.val ≤ 2*m.val → threshold n.val ≤ m.val-d.val := by
  decide +kernel

private theorem encode (f : Nat → Bool) (n : Nat) :
    ∃ h < 2^n, ∀ i<n, h.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,bits⟩ := ih
    have hi : x.testBit n=false := Nat.testBit_lt_two_pow hx
    cases hf : f n with
    | false =>
      refine ⟨x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · simpa [he,hf] using hi
      · exact bits _ (by omega)
    | true =>
      refine ⟨2^n+x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · subst i; simp [Nat.testBit_two_pow_add_eq,hi,hf]
      · rw [Nat.testBit_two_pow_add_gt (by omega)]
        exact bits i (by omega)
end Astra1182.Ten

/- Soundness of a one-vertex extension in the forbidden-graph classification. -/
namespace Astra1182.Ten
open SimpleGraph

private def HasCore {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ kind : Bool, ∃ e : Fin (order kind) ↪ X, ∀ i j, core kind i j=true → G.Adj (e i) (e j)
private def Represents {X : Type} (G : SimpleGraph X) (n mask : Nat) : Prop :=
  ∃ e : Fin n ≃ X, ∀ i j, G.Adj (e i) (e j) ↔ pair mask i.val j.val=true
private def Classified {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (n : Nat) (shapes : List Shape) :=
  HasCore G ∨ ∃ s ∈ shapes, G.edgeFinset.card=s.2 ∧ Represents G n s.1

private theorem aug_old {n t h i j} (hi : i<n) (hj : j<n) : augment n t h i j = pair t i j := by
  by_cases he : i=j
  · simp [augment,pair,he]
  · simp [augment,he,(max_lt hi hj).ne]
private theorem aug_last {n t h i} (hi : i<n) : augment n t h n i = h.testBit i := by
  simp [augment,Nat.ne_of_gt hi,max_eq_left hi.le,min_eq_right hi.le]

private theorem extendStage {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (v : X) (minimal : ∀ x, G.degree v ≤ G.degree x) {n : Nat} (cardX : Fintype.card X=n+1) (s : Shape) (next : List Shape)
    (bound : threshold (n+1) ≤ G.edgeFinset.card) (upper : G.edgeFinset.card ≤ 27)
    (previous : (G.induce {v}ᶜ).edgeFinset.card=s.2) (rep : Represents (G.induce {v}ᶜ) n s.1)
    (records : row n s next) : Classified G (n+1) next := by
  classical
  obtain ⟨e,old⟩ := rep
  let lab : Fin (n+1) → X := Fin.lastCases v (fun i => (e i).val)
  have labLast : lab (Fin.last n)=v := by simp [lab]
  have labCast (i : Fin n) : lab i.castSucc=(e i).val := by simp [lab]
  have inj : Function.Injective lab := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro hv; rw [labLast,labCast] at hv; exact ((e b).property (Set.mem_singleton_iff.mpr hv.symm)).elim
    · intro hv; rw [labCast,labLast] at hv; exact ((e a).property (Set.mem_singleton_iff.mpr hv)).elim
    · intro he; rw [labCast,labCast] at he; exact congrArg Fin.castSucc (e.injective (Subtype.ext he))
  let E := Equiv.ofBijective lab
    ((Fintype.bijective_iff_injective_and_card lab).mpr ⟨inj,by simp [cardX]⟩)
  have eLast : E (Fin.last n)=v := labLast
  have eCast (i : Fin n) : E i.castSucc=(e i).val := labCast i
  let f (k : Nat) := if hk : k<n then decide (G.Adj (e ⟨k,hk⟩).val v) else false
  obtain ⟨hood, hlow, masked⟩ := encode f n
  have bits (i : Fin n) : hood.testBit i.val=decide (G.Adj (e i).val v) := by
    simpa [f,i.isLt] using masked i.val i.isLt
  have extAdj (i j : Fin (n+1)) :
      G.Adj (E i) (E j) ↔ augment n s.1 hood i.val j.val=true := by
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    all_goals simp only [eLast,eCast,Fin.val_last,Fin.val_castSucc]
    · simp [augment]
    · rw [aug_last b.isLt,bits,decide_eq_true_eq,G.adj_comm]
    · rw [aug_symm,aug_last a.isLt,bits,decide_eq_true_eq]
    · rw [aug_old a.isLt b.isLt]
      exact old a b
  let guest : Fin n ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  let set := Finset.univ.filter (fun i : Fin n => hood.testBit i.val)
  have mapped : set.map guest = G.neighborFinset v := by
    ext x
    constructor
    · intro hit
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hit
      apply (G.mem_neighborFinset v _).mpr
      exact (of_decide_eq_true ((bits i).symm.trans (Finset.mem_filter.mp hi).2)).symm
    · intro hit
      have hx := (G.mem_neighborFinset v _).mp hit
      let y : ↥({v}ᶜ : Set X) := ⟨x,hx.ne.symm⟩
      refine Finset.mem_map.mpr ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [bits,decide_eq_true_eq,e.apply_symm_apply]; exact hx.symm
      · change (e (e.symm y)).val=x; rw [e.apply_symm_apply]
  have deg : G.degree v = weight n hood := by
    rw [←G.card_neighborFinset_eq_degree, ←mapped, Finset.card_map]
    rfl
  have count : G.edgeFinset.card=s.2+weight n hood := by
    rw [G.card_edgeFinset_induce_compl_singleton,G.card_edgeFinset_deleteIncidenceSet] at previous
    have hd := G.degree_le_card_edgeFinset v
    omega
  have augDegree (i : Fin (n+1)) : augmentedDegree n s.1 hood i.val = G.degree (E i) := by
    rw [← G.card_neighborFinset_eq_degree (E i)]
    unfold augmentedDegree
    rw [← Finset.card_map E.toEmbedding]
    congr 1
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact (G.mem_neighborFinset _ _).2 ((extAdj i j).2 (Finset.mem_filter.mp hj).2)
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · apply (extAdj i _).1
        simpa using (G.mem_neighborFinset _ _).1 h
      · exact E.apply_symm_apply _
  have mind (j : Fin n) : weight n hood ≤ augmentedDegree n s.1 hood j.val := by
    rw [←deg,show augmentedDegree n s.1 hood j.val = G.degree (E j.castSucc) from augDegree j.castSucc]
    exact minimal _
  obtain ⟨ws,zs,hws,hzs,hcover⟩ := records
  rcases hcover ⟨hood,hlow⟩ (count ▸ bound) (count ▸ upper) mind with ⟨w,hw,inc⟩ | ⟨z,hz,he⟩
  · left
    obtain ⟨inject,good⟩ := hws w hw
    refine ⟨w.2.1,(⟨fun i : Fin (order w.2.1) => label n w.2.2 i.val,inject⟩ : Fin (order w.2.1) ↪ Fin (n+1)).trans E.toEmbedding,?_⟩
    intro i j hij
    exact (extAdj _ _).2 (augment_mono inc (good i j hij))
  · right
    obtain ⟨member,inject,good⟩ := hzs z hz
    have eqhood : z.1=hood := he
    rw [eqhood] at member good
    let p := Equiv.ofBijective (fun i : Fin (n+1) => label n z.2.2 i.val) inject.bijective_of_finite
    refine ⟨(z.2.1,s.2+weight n hood),member,count,p.trans E,?_⟩
    intro i j
    change G.Adj (E (p i)) (E (p j)) ↔ pair z.2.1 i.val j.val=true
    rw [extAdj,good i j]
    rfl
end Astra1182.Ten

/- Delete a vertex of minimum degree, classify the induced graph, and reattach the vertex. -/
namespace Astra1182.Ten
open SimpleGraph

private theorem classify (stages : Nat → List Shape) (base : (0,0)∈stages 1)
    (rows : ∀ n : Fin 10, 0<n.val → ∀ s∈stages n.val, row n.val s (stages (n.val+1))) :
    ∀ k < 10, ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      Fintype.card X=k+1 → threshold (k+1) ≤ G.edgeFinset.card → G.edgeFinset.card≤ 27 →
      Classified G (k+1) (stages (k+1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ X _ _ G _ hc _ _
    let e := (Fintype.equivFinOfCardEq hc).symm
    have size := G.card_edgeFinset_le_card_choose_two
    rw [hc] at size
    refine Or.inr ⟨(0,0),base,by exact Nat.eq_zero_of_le_zero size,e,?_⟩
    intro i j
    have he : i=j := Fin.ext (by omega)
    subst j
    simp [pair]
  | succ k ih =>
    intro hk X _ _ G _ hc lower upper
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,smallest⟩ := G.exists_minimal_degree_vertex
    have degSum : (k+2)*G.degree v ≤ 2*G.edgeFinset.card := calc
      _ = ∑ _ : X, G.degree v := by simp [hc]
      _ ≤ ∑ i, G.degree i := Finset.sum_le_sum fun i _ => by rw [←smallest]; exact G.minDegree_le_degree i
      _ = _ := G.sum_degrees_eq_twice_card_edges
    let n : Fin 10 := ⟨k+1,by omega⟩
    let m : Fin 28 := ⟨G.edgeFinset.card,by omega⟩
    let d : Fin 28 := ⟨G.degree v, lt_of_le_of_lt (G.degree_le_card_edgeFinset v) m.isLt⟩
    have residual := dropBound n m d lower degSum
    have count := (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
    have c : Fintype.card ↥({v}ᶜ : Set X) = k+1 := calc
      _ = Fintype.card X - Fintype.card ↥({v} : Set X) := Fintype.card_compl_set _
      _ = k+1 := by simp [hc]
    have ord : threshold (k+1) ≤ (G.induce {v}ᶜ).edgeFinset.card := by rw [count]; exact residual
    have up : (G.induce {v}ᶜ).edgeFinset.card ≤ 27 := by rw [count]; omega
    rcases ih (by omega) _ (G.induce {v}ᶜ) c ord up with ⟨kind,e,he⟩ | ⟨s,hs,sz,rep⟩
    · exact Or.inl ⟨kind,e.trans (Function.Embedding.subtype _),he⟩
    · exact extendStage G v (fun x => smallest ▸ G.minDegree_le_degree x) hc s _ lower upper sz rep (rows n (by dsimp [n]; omega) s hs)
end Astra1182.Ten

/- Certificates for all one-vertex extensions needed by the density induction. -/
namespace Astra1182.Ten
private def stages : Nat → List Shape
  | 1 => [(0,0)]
  | 2 => [(1,1)]
  | 3 => [(515,3)]
  | 4 => [(1543,5), (132615,6)]
  | 5 => [(3599,7), (263695,7), (17040903,7), (17040911,8), (132623,7), (134671,8), (396815,9), (17174031,10)]
  | 6 => [(1107824143,10), (1107559967,10), (1107564047,10), (1124861447,10), (17045023,10), (17569295,10), (17569311,11), (51119631,10), (51119647,11), (51123727,11), (1124865551,12), (138783,10), (658975,10), (34213391,10), (1073876511,10), (1073880607,11), (1074400783,10), (1107955215,11), (396831,10), (400927,11), (925215,12), (33951247,10), (33951263,11), (33955359,12), (1107693071,11), (1107693087,12), (1107697183,13), (17174031,10), (17174047,11), (17178143,12), (17702431,13), (51256863,14), (1124998687,15)]
  | 7 => [(37683203599,14), (37682943503,14), (18626111,14), (84686399,14), (85726783,14), (85734943,14), (2232161855,14), (2232170015,14), (34377315903,14), (34378364447,14), (34444416575,14), (34444424735,14), (34445465119,14), (36591900191,14), (36591900223,15), (36591908383,15), (119277119,14), (119285279,14), (2198611519,14), (2199660063,14), (36558349855,14), (36558349887,15), (36559398431,15), (2199664143,14), (2266764815,14), (36558345775,14), (36559394319,14), (36626503183,15), (1124873775,14), (1125922351,15), (1193022991,14), (1193023023,15), (1193031215,16), (3340514831,16), (1074937407,14), (1142038079,14), (3289521695,14), (37649260063,15), (1109012015,14), (3323596303,14), (37615177263,14), (36574731807,14), (933439,14), (1982015,15), (68034111,14), (68042303,15), (2215517727,14), (2215517759,15), (36575256095,15), (36575256127,16), (36541173311,14), (36541181471,14), (36608282143,14), (33963583,14), (35003967,14), (102112799,14), (102112831,15), (2181439039,14), (2181447231,15), (2182487583,14), (2182487615,15), (2248547871,14), (2248547903,15), (2249596447,15), (36541177375,14), (36541177407,15), (36541185599,16), (36542225951,15), (36542225983,16), (36609334815,16), (37682023951,14), (1107701311,14), (1108749855,14), (1174801983,14), (1174810143,14), (3322285599,14), (3322285631,15), (3322293791,15), (35467431487,14), (35467439647,14), (35467439679,15), (35468488223,15), (35534540319,14), (35534540351,15), (35534548511,15), (37682023967,15), (37682023999,16), (1107697215,14), (1107705407,15), (1108745759,14), (1108745791,15), (1108753983,16), (1175854623,15), (1175854655,16), (1175862847,17), (3322289695,15), (3322289727,16), (3322297919,17), (3323338271,16), (3323338303,17), (37683076639,17), (37683076671,18), (17186367,14), (18226751,14), (85335583,14), (34376916543,14), (34376924735,15), (34377965087,14), (34377965119,15), (34445073951,15), (17702463,14), (17710655,15), (18759231,16), (84811295,14), (84811327,15), (84819519,16), (2232294943,15), (2232294975,16), (34377440799,14), (34377440831,15), (34377449023,16), (34378497599,17), (34444549663,15), (34444549695,16), (36592033311,16), (36592033343,17), (51256863,14), (51256895,15), (51265087,16), (52313663,17), (119422527,18), (2198740511,15), (2198740543,16), (2198748735,17), (2199797311,18), (36558478879,16), (36558478911,17), (36558487103,18), (36559535679,19), (1124998687,15), (1124998719,16), (1125006911,17), (1126055487,18), (1193164351,19), (3340647999,20), (37700386367,21)]
  | 8 => [(620707468927,18), (657282840095,18), (657216779807,18), (105313490495,18), (659331749391,18), (659463869967,18), (1128035951,18), (550881752687,18), (550883849839,19), (623912296063,18), (623912312383,18), (587405090399,18), (4095615,18), (136216191,18), (202276479,18), (204357247,18), (238444095,18), (620657778303,18), (109555637823,18), (659311435327,18), (660586499599,18), (7751470719,18), (104388234879,18), (108548984447,18), (37816241791,18), (550863535743,18), (550866656895,18), (551067983391,18), (557507288607,18), (37683076671,18), (34379038335,18), (34513239679,18), (38808206911,18), (103096417919,18), (652852215423,18), (652852231807,19), (103099555391,18), (652853255807,18), (652853272127,18), (18775679,18), (20872831,19), (652852731519,18), (652852747839,18), (34378497663,18), (653054058015,18), (655067323935,18), (51281535,18), (549807079039,18), (549807095423,19), (119422527,18), (6493707903,18), (551954554495,18), (556249521727,18), (556249521791,19), (2199797311,18), (109572922911,18), (590609260063,18), (659328736799,19), (36558487103,18), (36559535679,19), (550880812671,18), (550880828991,18), (1125006975,18), (1125023359,19), (550880820799,18), (550880820863,19), (550880837247,20), (1126055487,18), (1193164351,19), (3340647999,20), (37700386367,21)]
  | 9 => [(6163699349023,22), (6163633288735,22), (4640803182143,22), (5611729999423,22), (6121474629375,22), (6084963262175,22), (660859162255,22), (669444902543,22), (6048421707519,22), (6048428990207,22), (6048898752031,22), (6287849307903,22), (652856459007,22), (653124861695,22), (653124894463,23), (661714796159,22), (661714796287,23), (6287850348287,22), (25100031,22), (1649318756095,22), (6047365234431,22), (1664351084287,22), (6053807660799,22), (6062397595263,22), (1904869252639,22), (6165476810271,22), (6302915763743,23), (5498683162367,22), (6048438959871,22), (6048438992511,22), (550880870143,22), (1650392465151,22), (1650392497919,23), (6048438976127,22), (6048438976255,23), (6048439009023,24), (4435746897471,22)]
  | 10 => []
  | _ => []
private theorem cert0 : row 1 (0,0) (stages 2) := by
  refine ⟨[],[(1, 1, 16)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert1 : row 2 (1,1) (stages 3) := by
  refine ⟨[],[(3, 515, 528)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert2 : row 3 (515,3) (stages 4) := by
  refine ⟨[],[(3, 1543, 12816), (5, 1543, 12576), (6, 1543, 12321), (7, 132615, 12816)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert3 : row 4 (1543,5) (stages 5) := by
  refine ⟨[],[(3, 3599, 274960), (5, 263695, 274960), (6, 263695, 274945), (9, 263695, 271120), (10, 263695, 271105), (12, 17040903, 274960), (13, 17040911, 274960), (14, 17040911, 274945)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert4 : row 4 (132615,6) (stages 5) := by
  refine ⟨[],[(1, 132623, 274960), (2, 132623, 274945), (3, 134671, 274960), (4, 132623, 274690), (5, 134671, 274720), (6, 134671, 274465), (7, 396815, 274960), (8, 132623, 270595), (9, 134671, 270640), (10, 134671, 270385), (11, 396815, 271120), (12, 134671, 266290), (13, 396815, 267040), (14, 396815, 262945), (15, 17174031, 274960)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert5 : row 5 (3599,7) (stages 6) := by
  refine ⟨[],[(28, 1107824143, 5517840)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert6 : row 5 (263695,7) (stages 6) := by
  refine ⟨[],[(25, 1107559967, 5517840), (26, 1107564047, 5517840), (28, 1107564047, 5456160)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert7 : row 5 (17040903,7) (stages 6) := by
  refine ⟨[],[(19, 1107824143, 4534800), (21, 1107564047, 4411680), (22, 1107564047, 4411425), (25, 1107564047, 4346160), (26, 1107564047, 4345905), (28, 1124861447, 5517840)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert8 : row 5 (17040911,8) (stages 6) := by
  refine ⟨[],[(3, 17045023, 5517840), (5, 17045023, 5456160), (6, 17569295, 5517840), (7, 17569311, 5517840), (9, 17045023, 5390640), (10, 17569295, 5514000), (11, 17569311, 5514000), (12, 51119631, 5517840), (13, 51119647, 5517840), (14, 51123727, 5517840), (17, 17045023, 5321280), (18, 51119631, 5456160), (19, 51119647, 5456160), (20, 17569295, 5444640), (21, 17569311, 5444640), (22, 51123727, 5456160), (24, 17569295, 5379120), (25, 17569311, 5379120), (26, 51123727, 5390640), (28, 51123727, 5321280), (30, 1124865551, 5517840)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert9 : row 5 (132623,7) (stages 6) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert10 : row 5 (134671,8) (stages 6) := by
  refine ⟨[],[(3, 138783, 5517840), (5, 658975, 5517840), (6, 658975, 5517825), (9, 658975, 5514000), (10, 658975, 5513985), (12, 34213391, 5517840), (17, 1073876511, 5517840), (18, 1073876511, 5517825), (19, 1073880607, 5517840), (20, 1074400783, 5517840), (21, 17569311, 3490320), (22, 17569311, 3490305), (24, 1074400783, 5514000), (25, 17569311, 2442000), (26, 17569311, 2441985), (28, 1107955215, 5517840)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert11 : row 5 (396815,9) (stages 6) := by
  refine ⟨[],[(1, 396831, 5517840), (2, 396831, 5517825), (3, 400927, 5517840), (4, 396831, 5517570), (5, 400927, 5517600), (6, 400927, 5517345), (7, 925215, 5517840), (8, 33951247, 5517840), (9, 33951263, 5517840), (10, 33951263, 5517825), (11, 33955359, 5517840), (12, 33951263, 5517570), (13, 33955359, 5517600), (14, 33955359, 5517345), (16, 33951247, 5456400), (17, 33951263, 5456400), (18, 33951263, 5456385), (19, 33955359, 5456400), (20, 33951263, 5456130), (21, 33955359, 5456160), (22, 33955359, 5455905), (24, 1107693071, 5517840), (25, 1107693087, 5517840), (26, 1107693087, 5517825), (27, 1107697183, 5517840), (28, 1107693087, 5517570), (29, 1107697183, 5517600), (30, 1107697183, 5517345)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert12 : row 5 (17174031,10) (stages 6) := by
  refine ⟨[],[(0, 17174031, 5517840), (1, 17174047, 5517840), (2, 17174047, 5517825), (3, 17178143, 5517840), (4, 17174047, 5517570), (5, 17178143, 5517600), (6, 17178143, 5517345), (7, 17702431, 5517840), (8, 17174047, 5513475), (9, 17178143, 5513520), (10, 17178143, 5513265), (11, 17702431, 5514000), (12, 17178143, 5509170), (13, 17702431, 5509920), (14, 17702431, 5505825), (15, 51256863, 5517840), (16, 17174047, 5447940), (17, 17178143, 5448000), (18, 17178143, 5447745), (19, 17702431, 5448720), (20, 17178143, 5443650), (21, 17702431, 5444640), (22, 17702431, 5440545), (23, 51256863, 5456400), (24, 17178143, 5378115), (25, 17702431, 5379120), (26, 17702431, 5375025), (27, 51256863, 5391120), (28, 17702431, 5309490), (29, 51256863, 5325600), (30, 51256863, 5260065), (31, 1124998687, 5517840)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert13 : row 6 (1107824143,10) (stages 7) := by
  refine ⟨[],[(60, 37683203599, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert14 : row 6 (1107559967,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert15 : row 6 (1107564047,10) (stages 7) := by
  refine ⟨[],[(60, 37682943503, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert16 : row 6 (1124861447,10) (stages 7) := by
  refine ⟨[],[(51, 37683203599, 88486416)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert17 : row 6 (17045023,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert18 : row 6 (17569295,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert19 : row 6 (17569311,11) (stages 7) := by
  refine ⟨[],[(7, 18626111, 106181136), (11, 84686399, 106181136), (13, 85726783, 106181136), (14, 85734943, 106181136), (19, 85726783, 106119456), (21, 84686399, 106119456), (22, 85734943, 106119456), (25, 2232161855, 106181136), (26, 2232170015, 106181136), (28, 2232170015, 106119456), (35, 34377315903, 106181136), (37, 34377315903, 106119456), (38, 34378364447, 106181136), (41, 34444416575, 106181136), (42, 34444424735, 106181136), (44, 34445465119, 106181136), (49, 34444416575, 106119456), (50, 34445465119, 106119456), (52, 34444424735, 106119456), (56, 36591900191, 106181136), (57, 36591900223, 106181136), (58, 36591908383, 106181136), (60, 36591908383, 106119456)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert20 : row 6 (51119631,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert21 : row 6 (51119647,11) (stages 7) := by
  refine ⟨[],[(7, 85726783, 90452496), (11, 85726783, 90448656), (13, 119277119, 106181136), (14, 119285279, 106181136), (19, 2198611519, 106181136), (21, 85726783, 90255936), (22, 2199660063, 106181136), (25, 85726783, 90252096), (26, 2199660063, 106177296), (28, 119285279, 105984576), (35, 2198611519, 105198096), (37, 85726783, 73478736), (38, 2199660063, 105198096), (41, 85726783, 73474896), (42, 2199660063, 105194256), (44, 119285279, 104936016), (49, 2198611519, 23286816), (50, 36558349855, 106181136), (51, 36558349887, 106181136), (52, 2199660063, 102052416), (54, 36559398431, 106181136), (56, 2199660063, 102048576), (58, 36559398431, 106177296)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert22 : row 6 (51123727,11) (stages 7) := by
  refine ⟨[],[(7, 85734943, 90452496), (11, 85734943, 90448656), (13, 119285279, 90452496), (14, 119285279, 73740801), (19, 2199660063, 90390816), (21, 2232170015, 90379296), (22, 2199664143, 106181136), (25, 2232170015, 90313776), (26, 2199664143, 106177296), (28, 2266764815, 106181136), (35, 2199660063, 73617441), (37, 2199664143, 105198081), (38, 2232170015, 73598241), (41, 2199664143, 105194241), (42, 2232170015, 73532721), (44, 2266764815, 105198081), (49, 36558345775, 106181136), (50, 36558345775, 105198081), (51, 36559398431, 90390816), (52, 36559394319, 106181136), (53, 36591908383, 90379296), (54, 36591908383, 73598241), (56, 36559394319, 106177296), (57, 36591908383, 90313776), (58, 36591908383, 73532721), (60, 36626503183, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert23 : row 6 (1124865551,12) (stages 7) := by
  refine ⟨[],[(3, 1124873775, 106181136), (5, 1124873775, 106119456), (6, 1124873775, 105074721), (7, 1125922351, 106181136), (9, 1124873775, 106053936), (10, 1124873775, 105009201), (11, 1125922351, 106177296), (12, 1193022991, 106181136), (13, 1193023023, 106181136), (14, 1193023023, 105198081), (15, 1193031215, 106181136), (17, 1124873775, 105984576), (18, 1193022991, 106119456), (19, 1193023023, 106119456), (20, 1124873775, 103895106), (21, 1125922351, 106107936), (22, 1193023023, 104153346), (23, 1193031215, 106119456), (24, 1124873775, 102846531), (25, 1125922351, 106042416), (26, 1193023023, 103104771), (27, 1193031215, 106053936), (28, 1193023023, 102052356), (29, 1193031215, 105984576), (30, 3340514831, 106181136), (33, 1193022991, 105074721), (34, 1124873775, 104870481), (35, 1193023023, 105074721), (36, 1124873775, 103825746), (37, 1193023023, 104091666), (38, 1125922351, 105055521), (39, 1193031215, 105074721), (40, 1124873775, 102777171), (41, 1193023023, 103043091), (42, 1125922351, 104990001), (43, 1193031215, 105009201), (44, 1193023023, 100938261), (45, 3340514831, 105198081), (46, 1193031215, 104870481), (48, 1124873775, 101724756), (49, 1193023023, 101928996), (50, 1193023023, 100876581), (51, 3340514831, 104153346), (52, 1125922351, 103875906), (53, 1193031215, 103895106), (54, 1193031215, 103825746), (56, 1125922351, 102827331), (57, 1193031215, 102846531), (58, 1193031215, 102777171), (60, 1193031215, 101724756)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert24 : row 6 (138783,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert25 : row 6 (658975,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert26 : row 6 (34213391,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert27 : row 6 (1073876511,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert28 : row 6 (1073880607,11) (stages 7) := by
  refine ⟨[],[(7, 1074937407, 106181136), (11, 1074937407, 106177296), (13, 1142038079, 106181136), (14, 1142038079, 106181121), (19, 1074937407, 103961616), (21, 84686399, 87441936), (22, 84686399, 87441921), (25, 84686399, 86393616), (26, 84686399, 86393601), (28, 3289521695, 106181136), (35, 1074937407, 103957776), (37, 84686399, 70668816), (38, 84686399, 70668801), (41, 84686399, 69620496), (42, 84686399, 69620481), (44, 3289521695, 105198096), (49, 1142038079, 103961616), (50, 1142038079, 103961601), (52, 3289521695, 103961616), (56, 3289521695, 102978576), (60, 37649260063, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert29 : row 6 (1074400783,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert30 : row 6 (1107955215,11) (stages 7) := by
  refine ⟨[],[(7, 1109012015, 106181136), (11, 1109012015, 106177296), (13, 1109012015, 105189426), (14, 1109012015, 105185586), (19, 3289521695, 90452496), (21, 34445465119, 87441936), (22, 34445465119, 87441921), (25, 34445465119, 86393616), (26, 34445465119, 86393601), (28, 3323596303, 106181136), (35, 3323596303, 105189426), (37, 34445465119, 68571186), (38, 34445465119, 67522866), (41, 34445465119, 68571171), (42, 34445465119, 67522851), (44, 3289521695, 73732146), (49, 37615177263, 106181136), (50, 37615177263, 106181121), (51, 37649260063, 90452496), (52, 37615177263, 105189426), (53, 36591908383, 87318816), (54, 36591908383, 87318561), (56, 37615177263, 105189411), (57, 36591908383, 86270256), (58, 36591908383, 86270001), (60, 37649260063, 73732146)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert31 : row 6 (396831,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert32 : row 6 (400927,11) (stages 7) := by
  refine ⟨[],[(35, 1074937407, 73740816), (37, 18626111, 70668816), (38, 18626111, 70668801), (41, 34377315903, 69620496), (42, 34377315903, 69620481), (44, 1109012015, 73740816), (49, 34377315903, 52843536), (50, 34377315903, 52843521), (52, 1109012015, 56967696), (56, 36574731807, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert33 : row 6 (925215,12) (stages 7) := by
  refine ⟨[],[(3, 933439, 106181136), (5, 933439, 106180896), (6, 933439, 106180641), (7, 1982015, 106181136), (9, 68034111, 106181136), (10, 68034111, 106181121), (11, 68042303, 106181136), (12, 68034111, 106180866), (13, 68042303, 106180896), (14, 68042303, 106180641), (17, 68034111, 106119696), (18, 68034111, 106119681), (19, 68042303, 106119696), (20, 68034111, 106119426), (21, 68042303, 106119456), (22, 68042303, 106119201), (24, 2215517727, 106181136), (25, 2215517759, 106181136), (26, 2215517759, 106181121), (28, 2215517759, 106180866), (33, 68034111, 105075216), (34, 68034111, 105075201), (35, 68042303, 105075216), (36, 68034111, 105074946), (37, 68042303, 105074976), (38, 68042303, 105074721), (40, 2215517727, 105198096), (41, 2215517759, 105198096), (42, 2215517759, 105198081), (44, 2215517759, 105197826), (48, 2215517727, 104153616), (49, 2215517759, 104153616), (50, 2215517759, 104153601), (52, 2215517759, 104153346), (56, 36575256095, 106181136), (57, 36575256127, 106181136), (58, 36575256127, 106181121), (60, 36575256127, 106180866)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert34 : row 6 (33951247,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert35 : row 6 (33951263,11) (stages 7) := by
  refine ⟨[],[(35, 34377315903, 69559056), (37, 34377315903, 68510496), (38, 1109012015, 72757281), (41, 1142038079, 73736496), (42, 34378364447, 69619971), (44, 34378364447, 68571651), (49, 36541173311, 106181136), (50, 36541181471, 106181136), (52, 36541181471, 106180896), (56, 36608282143, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert36 : row 6 (33955359,12) (stages 7) := by
  refine ⟨[],[(3, 33963583, 106181136), (5, 35003967, 106181136), (6, 35003967, 106181121), (7, 68042303, 90452496), (9, 35003967, 105194256), (10, 35003967, 105194241), (11, 68042303, 73736976), (12, 102112799, 106181136), (13, 102112831, 106181136), (14, 102112831, 106181121), (17, 2181439039, 106181136), (18, 2181439039, 106181121), (19, 2181447231, 106181136), (20, 2182487583, 106181136), (21, 2182487615, 106181136), (22, 2182487615, 106181121), (24, 2248547871, 106181136), (25, 2248547903, 106181136), (26, 2248547903, 106181121), (28, 2249596447, 106181136), (33, 2181439039, 105194256), (34, 2181439039, 105194241), (35, 2181447231, 105194256), (36, 2248547871, 105194256), (37, 2248547903, 105194256), (38, 2248547903, 105194241), (40, 2182487583, 105194256), (41, 2182487615, 105194256), (42, 2182487615, 105194241), (44, 2249596447, 105194256), (48, 36541177375, 106181136), (49, 36541177407, 106181136), (50, 36541177407, 106181121), (51, 36541185599, 106181136), (52, 36542225951, 106181136), (53, 36542225983, 106181136), (54, 36542225983, 106181121), (56, 36542225951, 105194256), (57, 36542225983, 105194256), (58, 36542225983, 105194241), (60, 36609334815, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert37 : row 6 (1107693071,11) (stages 7) := by
  refine ⟨[],[(35, 36574731807, 90452496), (37, 36574731807, 90452256), (38, 36574731807, 90452001), (41, 36608282143, 90452496), (42, 36608282143, 90452481), (44, 36608282143, 90452226), (49, 36608282143, 90391056), (50, 36608282143, 90391041), (52, 36608282143, 90390786), (56, 37682023951, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert38 : row 6 (1107693087,12) (stages 7) := by
  refine ⟨[],[(3, 1107701311, 106181136), (5, 1107701311, 106180896), (6, 1108749855, 106181136), (7, 2215517759, 90452496), (9, 1174801983, 106181136), (10, 1174810143, 106181136), (11, 2248547903, 90452496), (12, 1174810143, 106180896), (13, 2248547903, 90452256), (14, 2249596447, 90452001), (17, 1174801983, 106119696), (18, 1174810143, 106119696), (19, 2248547903, 90391056), (20, 1174810143, 106119456), (21, 2248547903, 90390816), (22, 2249596447, 90390561), (24, 3322285599, 106181136), (25, 3322285631, 106181136), (26, 3322293791, 106181136), (28, 3322293791, 106180896), (33, 35467431487, 106181136), (34, 35467439647, 106181136), (35, 35467439679, 106181136), (36, 35467439647, 106180896), (37, 35467439679, 106180896), (38, 35468488223, 106181136), (39, 36575256127, 90452496), (40, 35534540319, 106181136), (41, 35534540351, 106181136), (42, 35534548511, 106181136), (43, 36542225983, 88482576), (44, 35534548511, 106180896), (45, 36542225983, 88478496), (46, 36609334815, 90452001), (48, 35534540319, 106119696), (49, 35534540351, 106119696), (50, 35534548511, 106119696), (51, 36542225983, 87434256), (52, 35534548511, 106119456), (53, 36542225983, 87430176), (54, 36609334815, 90390561), (56, 37682023967, 106181136), (57, 37682023999, 106181136), (58, 1193031215, 40190736), (60, 1193031215, 23413536)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert39 : row 6 (1107697183,13) (stages 7) := by
  refine ⟨[],[(1, 1107697215, 106181136), (2, 1107697215, 106181121), (3, 1107705407, 106181136), (4, 1108745759, 106181136), (5, 1108745791, 106181136), (6, 1108745791, 106181121), (7, 1108753983, 106181136), (8, 1108745759, 105194256), (9, 1108745791, 105194256), (10, 1108745791, 105194241), (11, 1108753983, 105194256), (12, 1175854623, 106181136), (13, 1175854655, 106181136), (14, 1175854655, 106181121), (15, 1175862847, 106181136), (16, 1108745759, 104145936), (17, 1108745791, 104145936), (18, 1108745791, 104145921), (19, 1108753983, 104145936), (20, 1175854623, 106119696), (21, 1175854655, 106119696), (22, 1175854655, 106119681), (23, 1175862847, 106119696), (24, 3322289695, 106181136), (25, 3322289727, 106181136), (26, 3322289727, 106181121), (27, 3322297919, 106181136), (28, 3323338271, 106181136), (29, 3323338303, 106181136), (30, 3323338303, 106181121), (32, 1108745759, 103036176), (33, 1108745791, 103036176), (34, 1108745791, 103036161), (35, 1108753983, 103036176), (36, 3322289695, 105194256), (37, 3322289727, 105194256), (38, 3322289727, 105194241), (39, 3322297919, 105194256), (40, 1175854623, 105009936), (41, 1175854655, 105009936), (42, 1175854655, 105009921), (43, 1175862847, 105009936), (44, 3323338271, 105194256), (45, 3323338303, 105194256), (46, 3323338303, 105194241), (48, 1175854623, 103961616), (49, 1175854655, 103961616), (50, 1175854655, 103961601), (51, 1175862847, 103961616), (52, 3323338271, 104145936), (53, 3323338303, 104145936), (54, 3323338303, 104145921), (56, 3323338271, 103036176), (57, 3323338303, 103036176), (58, 3323338303, 103036161), (60, 37683076639, 106181136), (61, 37683076671, 106181136), (62, 37683076671, 106181121)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert40 : row 6 (17174031,10) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert41 : row 6 (17174047,11) (stages 7) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert42 : row 6 (17178143,12) (stages 7) := by
  refine ⟨[],[(3, 17186367, 106181136), (5, 18226751, 106181136), (6, 18226751, 106181121), (9, 18226751, 106177296), (10, 18226751, 106177281), (12, 85335583, 106181136), (17, 18226751, 106112016), (18, 18226751, 106112001), (20, 85335583, 106119696), (24, 85335583, 106054416), (33, 34376916543, 106181136), (34, 34376916543, 106181121), (35, 34376924735, 106181136), (36, 34377965087, 106181136), (37, 34377965119, 106181136), (38, 34377965119, 106181121), (40, 34377965087, 106177296), (41, 34377965119, 106177296), (42, 34377965119, 106177281), (44, 34445073951, 106181136), (48, 34377965087, 106112016), (49, 34377965119, 106112016), (50, 34377965119, 106112001), (52, 34445073951, 106119696), (56, 34445073951, 106054416)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert43 : row 6 (17702431,13) (stages 7) := by
  refine ⟨[],[(1, 17702463, 106181136), (2, 17702463, 106181121), (3, 17710655, 106181136), (4, 17702463, 106180866), (5, 17710655, 106180896), (6, 17710655, 106180641), (7, 18759231, 106181136), (8, 84811295, 106181136), (9, 84811327, 106181136), (10, 84811327, 106181121), (11, 84819519, 106181136), (12, 84811327, 106180866), (13, 84819519, 106180896), (14, 84819519, 106180641), (16, 84811295, 106119696), (17, 84811327, 106119696), (18, 84811327, 106119681), (19, 84819519, 106119696), (20, 84811327, 106119426), (21, 84819519, 106119456), (22, 84819519, 106119201), (24, 2232294943, 106181136), (25, 2232294975, 106181136), (26, 2232294975, 106181121), (28, 2232294975, 106180866), (32, 34377440799, 106181136), (33, 34377440831, 106181136), (34, 34377440831, 106181121), (35, 34377449023, 106181136), (36, 34377440831, 106180866), (37, 34377449023, 106180896), (38, 34377449023, 106180641), (39, 34378497599, 106181136), (40, 34444549663, 106181136), (41, 34444549695, 106181136), (42, 34444549695, 106181121), (43, 1175862847, 73740816), (44, 34444549695, 106180866), (45, 1175862847, 73740576), (46, 1175862847, 73740321), (48, 34444549663, 106119696), (49, 34444549695, 106119696), (50, 34444549695, 106119681), (51, 1175862847, 56967696), (52, 34444549695, 106119426), (53, 1175862847, 56967456), (54, 1175862847, 56967201), (56, 36592033311, 106181136), (57, 36592033343, 106181136), (58, 36592033343, 106181121), (60, 36592033343, 106180866)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert44 : row 6 (51256863,14) (stages 7) := by
  refine ⟨[],[(0, 51256863, 106181136), (1, 51256895, 106181136), (2, 51256895, 106181121), (3, 51265087, 106181136), (4, 51256895, 106180866), (5, 51265087, 106180896), (6, 51265087, 106180641), (7, 52313663, 106181136), (8, 51256895, 106176771), (9, 51265087, 106176816), (10, 51265087, 106176561), (11, 52313663, 106177296), (12, 51265087, 106172466), (13, 52313663, 106173216), (14, 52313663, 106169121), (15, 119422527, 106181136), (16, 2198740511, 106181136), (17, 2198740543, 106181136), (18, 2198740543, 106181121), (19, 2198748735, 106181136), (20, 2198740543, 106180866), (21, 2198748735, 106180896), (22, 2198748735, 106180641), (23, 2199797311, 106181136), (24, 2198740543, 106176771), (25, 2198748735, 106176816), (26, 2198748735, 106176561), (27, 2199797311, 106177296), (28, 2198748735, 106172466), (29, 2199797311, 106173216), (30, 2199797311, 106169121), (32, 2198740511, 105198096), (33, 2198740543, 105198096), (34, 2198740543, 105198081), (35, 2198748735, 105198096), (36, 2198740543, 105197826), (37, 2198748735, 105197856), (38, 2198748735, 105197601), (39, 2199797311, 105198096), (40, 2198740543, 105193731), (41, 2198748735, 105193776), (42, 2198748735, 105193521), (43, 2199797311, 105194256), (44, 2198748735, 105189426), (45, 2199797311, 105190176), (46, 2199797311, 105186081), (48, 36558478879, 106181136), (49, 36558478911, 106181136), (50, 36558478911, 106181121), (51, 36558487103, 106181136), (52, 36558478911, 106180866), (53, 36558487103, 106180896), (54, 36558487103, 106180641), (55, 36559535679, 106181136), (56, 36558478911, 106176771), (57, 36558487103, 106176816), (58, 36558487103, 106176561), (59, 36559535679, 106177296), (60, 36558487103, 106172466), (61, 36559535679, 106173216), (62, 36559535679, 106169121)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert45 : row 6 (1124998687,15) (stages 7) := by
  refine ⟨[],[(0, 1124998687, 106181136), (1, 1124998719, 106181136), (2, 1124998719, 106181121), (3, 1125006911, 106181136), (4, 1124998719, 106180866), (5, 1125006911, 106180896), (6, 1125006911, 106180641), (7, 1126055487, 106181136), (8, 1124998719, 106176771), (9, 1125006911, 106176816), (10, 1125006911, 106176561), (11, 1126055487, 106177296), (12, 1125006911, 106172466), (13, 1126055487, 106173216), (14, 1126055487, 106169121), (15, 1193164351, 106181136), (16, 1124998719, 106111236), (17, 1125006911, 106111296), (18, 1125006911, 106111041), (19, 1126055487, 106112016), (20, 1125006911, 106106946), (21, 1126055487, 106107936), (22, 1126055487, 106103841), (23, 1193164351, 106119696), (24, 1125006911, 106041411), (25, 1126055487, 106042416), (26, 1126055487, 106038321), (27, 1193164351, 106054416), (28, 1126055487, 105972786), (29, 1193164351, 105988896), (30, 1193164351, 105923361), (31, 3340647999, 106181136), (32, 1124998719, 105062661), (33, 1125006911, 105062736), (34, 1125006911, 105062481), (35, 1126055487, 105063696), (36, 1125006911, 105058386), (37, 1126055487, 105059616), (38, 1126055487, 105055521), (39, 1193164351, 105075216), (40, 1125006911, 104992851), (41, 1126055487, 104994096), (42, 1126055487, 104990001), (43, 1193164351, 105009936), (44, 1126055487, 104924466), (45, 1193164351, 104944416), (46, 1193164351, 104878881), (47, 3340647999, 105198096), (48, 1125006911, 103944276), (49, 1126055487, 103945536), (50, 1126055487, 103941441), (51, 1193164351, 103961616), (52, 1126055487, 103875906), (53, 1193164351, 103896096), (54, 1193164351, 103830561), (55, 3340647999, 104153616), (56, 1126055487, 102827331), (57, 1193164351, 102847536), (58, 1193164351, 102782001), (59, 3340647999, 103105296), (60, 1193164351, 101733426), (61, 3340647999, 102056736), (62, 3340647999, 101008161), (63, 37700386367, 106181136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert46 : row 7 (37683203599,14) (stages 8) := by
  refine ⟨[(1,true,1951805698), (2,true,1951805458), (32,true,1946236498), (64,true,1946236258)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert47 : row 7 (37682943503,14) (stages 8) := by
  refine ⟨[(12,true,1164390658), (18,true,911688193), (33,true,642208528), (65,true,355951648), (66,true,69690673), (36,true,51861058), (24,true,302466643)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert48 : row 7 (18626111,14) (stages 8) := by
  refine ⟨[(48,true,927343888)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert49 : row 7 (84686399,14) (stages 8) := by
  refine ⟨[(96,true,1197675808), (40,true,1194726688)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert50 : row 7 (85726783,14) (stages 8) := by
  refine ⟨[(48,true,927343888)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert51 : row 7 (85734943,14) (stages 8) := by
  refine ⟨[(65,true,1412915728), (18,true,1446461953), (80,true,1465988098)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert52 : row 7 (2232161855,14) (stages 8) := by
  refine ⟨[(102,true,879063568), (106,true,610628368), (108,true,1094087968), (114,true,843478288), (116,true,325415968), (120,true,307655728)],[(99, 620707468927, 1985229328), (101, 620707468927, 1985167648), (105, 620707468927, 1969361968), (113, 620707468927, 1969300288)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert53 : row 7 (2232170015,14) (stages 8) := by
  refine ⟨[(68,true,1466122753), (72,true,1466057473), (12,true,1463173633), (50,true,896942593), (99,true,1380147568), (113,true,622028608)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert54 : row 7 (34377315903,14) (stages 8) := by
  refine ⟨[(40,true,1194726688), (76,true,1450455298), (90,true,1380151648)],[(89, 620707468927, 1733571088)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert55 : row 7 (34378364447,14) (stages 8) := by
  refine ⟨[(81,true,880108048), (82,true,1450394113), (76,true,1450455298)],[(120, 657282840095, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert56 : row 7 (34444416575,14) (stages 8) := by
  refine ⟨[(3,true,1178015008), (69,true,913581328), (82,true,1450328833), (49,true,880169488), (92,true,354711088), (116,true,325415968), (120,true,307655728)],[(89, 620707468927, 1701975088)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert57 : row 7 (34444424735,14) (stages 8) := by
  refine ⟨[(81,true,611672848), (82,true,1450328833), (76,true,1450455298), (50,true,880169473), (56,true,611733523)],[(116, 657216779807, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert58 : row 7 (34445465119,14) (stages 8) := by
  refine ⟨[(3,true,1178015008), (18,true,1446461953), (65,true,1094149408), (12,true,1164390658), (36,true,1130844418), (80,true,1465988098)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert59 : row 7 (36591900191,14) (stages 8) := by
  refine ⟨[(5,true,910632208), (3,true,1178015008), (65,true,307717168), (40,true,610750483), (48,true,325537828), (76,true,1450259458), (82,true,1450328833)],[(102, 657282840095, 1733571088)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert60 : row 7 (36591900223,15) (stages 8) := by
  refine ⟨[(5,true,910632208), (3,true,1178015008), (12,true,1447505938), (18,true,1446461473), (17,true,354895408), (33,true,879186448), (40,true,610750483), (48,true,325537828), (65,true,307717168), (66,true,1113022513), (68,true,827809858)],[(38, 105313490495, 1985229328), (88, 105313490495, 1969361968)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert61 : row 7 (36591908383,15) (stages 8) := by
  refine ⟨[(2,true,1917019408), (8,true,1917149488), (32,true,1917018448), (5,true,910632208), (65,true,843539728), (68,true,1466122753)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert62 : row 7 (119277119,14) (stages 8) := by
  refine ⟨[(18,true,1698120193)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert63 : row 7 (119285279,14) (stages 8) := by
  refine ⟨[(48,true,391525378), (18,true,1446461953)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert64 : row 7 (2198611519,14) (stages 8) := by
  refine ⟨[(12,true,1463173633), (18,true,1698120193), (99,true,1159927648), (101,true,907290448), (102,true,879063568), (105,true,638859088), (106,true,610628368), (113,true,354633568), (116,true,324432928), (120,true,307655728)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert65 : row 7 (2199660063,14) (stages 8) := by
  refine ⟨[(68,true,1466122753), (12,true,1463173633), (72,true,1466057473), (97,true,896819728), (98,true,1181962753), (50,true,896942593)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert66 : row 7 (36558349855,14) (stages 8) := by
  refine ⟨[(1,true,1966490113), (12,true,1463173633), (18,true,895959553), (68,true,1466122753), (34,true,879186433), (72,true,1466057473)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert67 : row 7 (36558349887,15) (stages 8) := by
  refine ⟨[(1,true,1966490113), (4,true,1966489633), (8,true,1965441073), (64,true,1965244513), (18,true,895959553), (34,true,1681347073)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert68 : row 7 (36559398431,15) (stages 8) := by
  refine ⟨[(4,true,1933926688), (1,true,1966490113), (8,true,1965441073), (64,true,1963147873), (18,true,895959553), (34,true,879186433)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert69 : row 7 (2199664143,14) (stages 8) := by
  refine ⟨[(64,true,1966096993), (33,true,1681347088), (50,true,896942593)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert70 : row 7 (2266764815,14) (stages 8) := by
  refine ⟨[(34,true,1196830978), (48,true,391525378), (44,true,1165373698), (101,true,1177638688), (105,true,1176590128)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert71 : row 7 (36558345775,14) (stages 8) := by
  refine ⟨[(2,true,1949717008), (1,true,1985033218), (12,true,374813698), (48,true,1733374978)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert72 : row 7 (36559394319,14) (stages 8) := by
  refine ⟨[(1,true,1985033218), (2,true,1983919378), (12,true,374813698)],[(116, 659331749391, 1985229328), (120, 659463869967, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert73 : row 7 (36626503183,15) (stages 8) := by
  refine ⟨[(1,true,1969500418), (2,true,1952788498), (12,true,1164390658), (48,true,391525378), (80,true,392508418), (96,true,124007698)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert74 : row 7 (1124873775,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert75 : row 7 (1125922351,15) (stages 8) := by
  refine ⟨[(8,true,1982091568), (16,true,1980977728), (32,true,1979925073)],[(7, 1128035951, 1985229328), (67, 550881752687, 1985229328), (69, 550881752687, 1985167648), (70, 550881752687, 1984122913), (71, 550883849839, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert76 : row 7 (1193022991,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert77 : row 7 (1193023023,15) (stages 8) := by
  refine ⟨[(2,true,1983140368), (1,true,1983201793), (16,true,1982943808), (12,true,1731543553), (36,true,1733509633), (40,true,1733444353)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert78 : row 7 (1193031215,16) (stages 8) := by
  refine ⟨[(2,true,1983140368), (16,true,1980977728), (4,true,1983140128), (8,true,1982091568), (32,true,1979925073), (65,true,1412915728)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert79 : row 7 (3340514831,16) (stages 8) := by
  refine ⟨[(2,true,1983140368), (4,true,1983140128), (8,true,1982091568), (16,true,1980977728), (33,true,1681347088), (65,true,1412915728), (96,true,123946273)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert80 : row 7 (1074937407,14) (stages 8) := by
  refine ⟨[(24,true,1732580128)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert81 : row 7 (1142038079,14) (stages 8) := by
  refine ⟨[(20,true,1732579888), (24,true,1732580128)],[(113, 623912296063, 1985229328), (114, 623912312383, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert82 : row 7 (3289521695,14) (stages 8) := by
  refine ⟨[(32,true,1982010448), (4,true,1984238368), (24,true,1732580128)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert83 : row 7 (37649260063,15) (stages 8) := by
  refine ⟨[(4,true,1984238368), (8,true,1984238128), (16,true,1982010688), (32,true,1982010448)],[(67, 587405090399, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert84 : row 7 (1109012015,14) (stages 8) := by
  refine ⟨[(4,true,1967526688), (33,true,1632064288), (80,true,1464014368), (24,true,1464210208)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert85 : row 7 (3323596303,14) (stages 8) := by
  refine ⟨[(3,true,1699156768), (33,true,1632064288), (34,true,1615287073), (108,true,1677800818), (116,true,1661027698), (120,true,1644250483)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert86 : row 7 (37615177263,14) (stages 8) := by
  refine ⟨[(4,true,1900434208), (64,true,1898140768), (24,true,390484768)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert87 : row 7 (36574731807,14) (stages 8) := by
  refine ⟨[(4,true,1984238368), (1,true,1969373443), (66,true,1466056963), (24,true,627523843)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert88 : row 7 (933439,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert89 : row 7 (1982015,15) (stages 8) := by
  refine ⟨[(24,true,1732584208), (40,true,1733567248), (48,true,1733501968), (72,true,1466180368), (80,true,1466115088), (96,true,1197679888)],[(7, 4095615, 1985229328), (11, 136216191, 1985229328), (13, 136216191, 1985229088), (14, 136216191, 1985228833), (19, 136216191, 1985167888), (21, 136216191, 1985167648), (22, 136216191, 1985167393), (35, 136216191, 1984123408), (37, 136216191, 1984123168), (38, 136216191, 1984122913), (67, 136216191, 1967350288), (69, 136216191, 1967350048), (70, 136216191, 1967349793)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert90 : row 7 (68034111,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert91 : row 7 (68042303,15) (stages 8) := by
  refine ⟨[(64,true,1917129568), (18,true,1732583728), (24,true,1732584208), (34,true,1733566768), (40,true,1733567248), (48,true,1733501968), (21,true,1685397808), (37,true,1702109488)],[(7, 136216191, 1733571088), (11, 202276479, 1985229328), (13, 204357247, 1985229328), (14, 204357247, 1985229313)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert92 : row 7 (2215517727,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert93 : row 7 (2215517759,15) (stages 8) := by
  refine ⟨[(2,true,1984242448), (4,true,1984238368), (1,true,1984242433), (24,true,1732584193), (40,true,1733567233), (48,true,1733501953)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert94 : row 7 (36575256095,15) (stages 8) := by
  refine ⟨[(2,true,1984242448), (1,true,1984242433), (4,true,1984238368), (24,true,627523843), (40,true,610750723), (48,true,593973508)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert95 : row 7 (36575256127,16) (stages 8) := by
  refine ⟨[(2,true,1984242448), (4,true,1984238368), (1,true,1984242433), (8,true,1984241713), (16,true,1983193153), (32,true,1983127633)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert96 : row 7 (36541173311,14) (stages 8) := by
  refine ⟨[(102,true,1129738768), (106,true,610627888), (108,true,342192688), (114,true,592867648), (116,true,324432448)],[(99, 620707468927, 1176859408), (101, 620707468927, 1175810848), (105, 623912296063, 1685397808), (113, 623912296063, 1400250688), (120, 659331749391, 558067813)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert97 : row 7 (36541181471,14) (stages 8) := by
  refine ⟨[(65,true,592929088), (9,true,1180119328), (34,true,610750513), (18,true,895959073), (37,true,1702109968), (88,true,1450328323)],[(108, 657282840095, 1679249923), (116, 657282840095, 1392992788)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert98 : row 7 (36608282143,14) (stages 8) := by
  refine ⟨[(66,true,1466056963), (68,true,1465991683), (6,true,1447502593), (24,true,627523603)],[(105, 623912312383, 1685397808), (113, 659331749391, 558063733)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert99 : row 7 (33963583,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert100 : row 7 (35003967,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert101 : row 7 (102112799,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert102 : row 7 (102112831,15) (stages 8) := by
  refine ⟨[(18,true,1464213808), (24,true,1464214288), (34,true,1196831008), (36,true,1196831248), (48,true,1733497888), (66,true,1197814048), (68,true,1197814288), (72,true,1466180368), (80,true,1466115088), (96,true,1197618448), (21,true,1417027888), (41,true,1165373728)],[(7, 204357247, 1702113808), (11, 204357247, 1685398288), (13, 204357247, 1417024288), (14, 238444095, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert103 : row 7 (2181439039,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert104 : row 7 (2181447231,15) (stages 8) := by
  refine ⟨[(8,true,1952780848), (5,true,1447502128), (3,true,1416041008), (20,true,1464209968), (36,true,1733497408), (48,true,928388128), (68,true,1466176048), (80,true,929371168), (96,true,660870448)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert105 : row 7 (2182487583,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert106 : row 7 (2182487615,15) (stages 8) := by
  refine ⟨[(8,true,1984238128), (5,true,1416044848), (18,true,1464213808), (36,true,1733497408), (48,true,1733497888), (66,true,1466179888), (80,true,1466115088), (35,true,1702105888)],[(97, 620657778303, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert107 : row 7 (2248547871,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert108 : row 7 (2248547903,15) (stages 8) := by
  refine ⟨[(2,true,1952789008), (4,true,1952788768), (9,true,1416049168), (17,true,1399276048), (48,true,1732384048), (96,true,1197618448), (88,true,1450328083)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert109 : row 7 (2249596447,15) (stages 8) := by
  refine ⟨[(8,true,1984238128), (4,true,1984238368), (16,true,1983189568), (32,true,1982075728), (65,true,1363632688)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert110 : row 7 (36541177375,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert111 : row 7 (36541177407,15) (stages 8) := by
  refine ⟨[(4,true,1985156128), (8,true,1984042288), (3,true,911676448), (17,true,895959328), (33,true,610750768), (66,true,592928833)],[(50, 109555637823, 1985229328), (112, 659311435327, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert112 : row 7 (36541185599,16) (stages 8) := by
  refine ⟨[(4,true,1969492768), (8,true,1952780848), (16,true,1935020608), (32,true,1917195088), (64,true,1916081248), (3,true,1164383008)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert113 : row 7 (36542225951,15) (stages 8) := by
  refine ⟨[(4,true,1985156128), (8,true,1984238128), (16,true,1985155648), (3,true,911676448), (65,true,827810848), (66,true,811033633)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert114 : row 7 (36542225983,16) (stages 8) := by
  refine ⟨[(2,true,1969496848), (4,true,1985156128), (32,true,1931763793), (9,true,1180119568), (17,true,895959328), (24,true,1464214288), (65,true,827810848), (72,true,1466180368), (80,true,1466115088)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert115 : row 7 (36609334815,16) (stages 8) := by
  refine ⟨[(4,true,1984238368), (8,true,1984238128), (16,true,1983189568), (32,true,1982075728), (3,true,1180111648), (65,true,1096246048), (66,true,1079468833)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert116 : row 7 (37682023951,14) (stages 8) := by
  refine ⟨[(34,true,659964163), (36,true,391528963), (33,true,659963923)],[(120, 660586499599, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert117 : row 7 (1107701311,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert118 : row 7 (1108749855,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert119 : row 7 (1174801983,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert120 : row 7 (1174810143,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert121 : row 7 (3322285599,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert122 : row 7 (3322285631,15) (stages 8) := by
  refine ⟨[(2,true,1951805968), (4,true,1951805728), (33,true,659963923), (65,true,660946963), (96,true,660686083), (56,true,628506643), (88,true,645218323)],[(25, 7751470719, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert123 : row 7 (3322293791,15) (stages 8) := by
  refine ⟨[(5,true,1699160848), (9,true,1683436048), (10,true,1416049153), (17,true,1666662928), (18,true,1399276033), (34,true,642208513), (6,true,1447502593), (36,true,373773058), (24,true,1365721603), (65,true,625435408), (68,true,88564498), (96,true,660686083)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert124 : row 7 (35467431487,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert125 : row 7 (35467439647,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert126 : row 7 (35467439679,15) (stages 8) := by
  refine ⟨[(4,true,1967526688), (1,true,1917211393), (24,true,658920193), (34,true,1648841473), (72,true,660886273), (80,true,660820993)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert127 : row 7 (35468488223,15) (stages 8) := by
  refine ⟨[(8,true,1967530033), (16,true,1966481473), (5,true,1699160848), (6,true,1164387073), (3,true,1699156768), (34,true,1114067713), (65,true,1129800208), (36,true,1097290498)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert128 : row 7 (35534540319,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert129 : row 7 (35534540351,15) (stages 8) := by
  refine ⟨[(2,true,1951805968), (4,true,1951805728), (64,true,1947350368), (24,true,643252243)],[(41, 104388234879, 1985229328), (49, 108548984447, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert130 : row 7 (35534548511,15) (stages 8) := by
  refine ⟨[(1,true,1917211393), (8,true,1917210673), (16,true,1916162113), (64,true,1912886113), (6,true,1699160113), (34,true,1648840753)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert131 : row 7 (37682023967,15) (stages 8) := by
  refine ⟨[(2,true,1969373203), (4,true,1969307683), (24,true,627523603), (33,true,659963923), (65,true,660946963), (96,true,660686083)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert132 : row 7 (37682023999,16) (stages 8) := by
  refine ⟨[(2,true,1951805968), (4,true,1951805728), (32,true,1947350608), (64,true,1947350368), (24,true,643252243)],[(9, 37816241791, 1985229328), (17, 37816241791, 1985167888)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert133 : row 7 (1107697215,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert134 : row 7 (1107705407,15) (stages 8) := by
  refine ⟨[(4,true,1967526688), (9,true,1683436048), (72,true,1197806368), (17,true,1666662928), (80,true,929371168), (33,true,1648841488), (96,true,660870448), (40,true,1196823328), (48,true,928388128)],[(67, 550863535743, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert135 : row 7 (1108745759,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert136 : row 7 (1108745791,15) (stages 8) := by
  refine ⟨[(2,true,1967530768), (72,true,1466180368), (80,true,1466115088), (24,true,1464214288), (33,true,1733378083), (36,true,1632064258)],[(69, 550866656895, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert137 : row 7 (1108753983,16) (stages 8) := by
  refine ⟨[(2,true,1967530768), (4,true,1967526688), (64,true,1966350688), (9,true,1683436048), (17,true,1666662928), (24,true,1464214288), (33,true,1648841488), (40,true,1733563168), (48,true,1733497888)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert138 : row 7 (1175854623,15) (stages 8) := by
  refine ⟨[(16,true,1983189568), (32,true,1982075728), (3,true,1699156768), (69,true,1450451728), (70,true,1450451713), (73,true,1182085648), (74,true,1182085633)],[(76, 551067983391, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert139 : row 7 (1175854655,16) (stages 8) := by
  refine ⟨[(2,true,1951805968), (4,true,1951805728), (64,true,1947546208), (9,true,1683435808), (17,true,1666662688), (24,true,1464214288), (33,true,1648841008), (40,true,1733563168), (48,true,1733497888)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert140 : row 7 (1175862847,17) (stages 8) := by
  refine ⟨[(1,true,1951805953), (2,true,1951805968), (4,true,1951805728), (8,true,1967530288), (16,true,1966481728), (32,true,1948660048), (64,true,1966350688)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert141 : row 7 (3322289695,15) (stages 8) := by
  refine ⟨[(4,true,1984238368), (1,true,1983992578), (2,true,1983927058), (32,true,1984041808)],[(88, 557507288607, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert142 : row 7 (3322289727,16) (stages 8) := by
  refine ⟨[(2,true,1951805968), (4,true,1951805728), (1,true,1983992578), (8,true,1983991858), (16,true,1982943298), (96,true,1197618448)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert143 : row 7 (3322297919,17) (stages 8) := by
  refine ⟨[(1,true,1951805953), (2,true,1951805968), (4,true,1951805728), (8,true,1951797808), (16,true,1935020608), (32,true,1948660048), (64,true,1948594528)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert144 : row 7 (3323338271,16) (stages 8) := by
  refine ⟨[(4,true,1984238368), (8,true,1984238128), (16,true,1983189568), (32,true,1982075728), (3,true,1699156768), (65,true,356999968), (66,true,88564513)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert145 : row 7 (3323338303,17) (stages 8) := by
  refine ⟨[(1,true,1967284993), (2,true,1951805968), (4,true,1951805728), (8,true,1967530288), (16,true,1966481728), (32,true,1948660048), (64,true,1947546208)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert146 : row 7 (37683076639,17) (stages 8) := by
  refine ⟨[(1,true,1935954178), (2,true,1935953938), (4,true,1984238368), (8,true,1984238128), (16,true,1983189568), (32,true,1982075728), (64,true,1880380258)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert147 : row 7 (37683076671,18) (stages 8) := by
  refine ⟨[(1,true,1934909953), (2,true,1951805968), (4,true,1951805728), (8,true,1967530288), (16,true,1966481728), (32,true,1948660048), (64,true,1947546208)],[(0, 37683076671, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert148 : row 7 (17186367,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert149 : row 7 (18226751,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert150 : row 7 (85335583,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert151 : row 7 (34376916543,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert152 : row 7 (34376924735,15) (stages 8) := by
  refine ⟨[(36,true,1196823088), (40,true,1196823328), (48,true,928388128), (68,true,1197806128), (72,true,1197806368), (80,true,929371168)],[(7, 34379038335, 1985229328), (11, 34379038335, 1985225488), (13, 34513239679, 1985229328), (14, 34513239679, 1985229313), (19, 34379038335, 1985160208), (21, 34513239679, 1985167888), (22, 34513239679, 1985167873), (25, 34513239679, 1985102608), (26, 34513239679, 1985102593), (28, 38808206911, 1985229328), (35, 103096417919, 1985229328), (67, 103096417919, 1969500688), (97, 652852215423, 1985229328), (98, 652852215423, 1985229313), (99, 652852231807, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert153 : row 7 (34377965087,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert154 : row 7 (34377965119,15) (stages 8) := by
  refine ⟨[(8,true,1969496368), (16,true,1969430848), (5,true,1164386608), (3,true,1180111408)],[(38, 103099555391, 1985229328), (70, 103099555391, 1969500448), (97, 652853255807, 1985229328), (98, 652853272127, 1985229328), (100, 652853272127, 1969500448), (102, 550883849839, 1131827728)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert155 : row 7 (34445073951,15) (stages 8) := by
  refine ⟨[(4,true,1985221408), (8,true,1985221168), (16,true,1983189568), (3,true,1180111648), (65,true,1096246048), (66,true,1079468833)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert156 : row 7 (17702463,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert157 : row 7 (17710655,15) (stages 8) := by
  refine ⟨[(68,true,1197806128), (72,true,1466176288), (80,true,1466111008), (24,true,1732584208), (96,true,1197675808), (40,true,1733567248), (48,true,1733501968)],[(67, 34379038335, 1466184208)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert158 : row 7 (18759231,16) (stages 8) := by
  refine ⟨[(8,true,1918243888), (16,true,1918243648), (32,true,1949704528), (64,true,1949639008)],[(3, 18775679, 1985229328), (5, 18775679, 1985229088), (6, 18775679, 1985228833), (7, 20872831, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert159 : row 7 (84811295,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert160 : row 7 (84811327,15) (stages 8) := by
  refine ⟨[(66,true,1466183968), (68,true,1466184208), (80,true,1466053648), (20,true,1464218128), (33,true,1733566513), (40,true,1733567233)],[(73, 34513239679, 1466179888)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert161 : row 7 (84819519,16) (stages 8) := by
  refine ⟨[(4,true,1936004128), (8,true,1918243888), (32,true,1983127888), (64,true,1965306208), (3,true,1399264288), (17,true,1446461728), (18,true,1464217888)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert162 : row 7 (2232294943,15) (stages 8) := by
  refine ⟨[(2,true,1984242448), (4,true,1984238368), (1,true,1984242433), (40,true,1733432128), (48,true,1733432368)],[(88, 38808206911, 1466044483)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert163 : row 7 (2232294975,16) (stages 8) := by
  refine ⟨[(2,true,1984242448), (8,true,1965441328), (1,true,1984242433), (4,true,1984238368), (32,true,1983127633), (80,true,1466053648)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert164 : row 7 (34377440799,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert165 : row 7 (34377440831,15) (stages 8) := by
  refine ⟨[(8,true,1985224753), (16,true,1985159233), (67,true,1181947168), (69,true,1181951248), (70,true,1181951233)],[(97, 652852731519, 1985229328), (98, 652852747839, 1985229328), (100, 652852747839, 1985229088)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert166 : row 7 (34377449023,16) (stages 8) := by
  refine ⟨[(8,true,1985225008), (16,true,1985159488), (32,true,1933972048), (64,true,1916015968), (3,true,1164382768), (5,true,1180115248), (6,true,1180114993)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert167 : row 7 (34378497599,17) (stages 8) := by
  refine ⟨[(8,true,1985225008), (16,true,1985159488), (32,true,1949704528), (64,true,1949639008), (3,true,1180111408), (5,true,1180115248), (6,true,1180114993)],[(1, 34378497663, 1985229328), (2, 34378497663, 1985229313), (4, 34378497663, 1985229058)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert168 : row 7 (34444549663,15) (stages 8) := by
  refine ⟨[(2,true,1985225488), (1,true,1985225473), (4,true,1985221408), (16,true,1985090368)],[(104, 653054058015, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert169 : row 7 (34444549695,16) (stages 8) := by
  refine ⟨[(2,true,1969500688), (4,true,1969500448), (16,true,1965437248), (1,true,1985225473), (8,true,1985224753), (32,true,1983127633)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert170 : row 7 (36592033311,16) (stages 8) := by
  refine ⟨[(2,true,1984242448), (8,true,1985029168), (4,true,1984238368), (1,true,1984242433), (16,true,1985090368)],[(96, 655067323935, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert171 : row 7 (36592033343,17) (stages 8) := by
  refine ⟨[(1,true,1984242433), (2,true,1969500688), (4,true,1969500448), (8,true,1965441328), (16,true,1965437248), (32,true,1983127633), (64,true,1964130403)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert172 : row 7 (51256863,14) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert173 : row 7 (51256895,15) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert174 : row 7 (51265087,16) (stages 8) := by
  refine ⟨[(4,true,1935021088), (8,true,1918243888), (16,true,1966477888), (32,true,1949700688)],[(3, 51281535, 1985229328), (65, 549807079039, 1985229328), (66, 549807079039, 1985229313), (67, 549807095423, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert175 : row 7 (52313663,17) (stages 8) := by
  refine ⟨[(1,true,1935025153), (2,true,1935025168), (4,true,1935021088), (8,true,1918243888), (16,true,1966481728), (32,true,1949704528), (64,true,1966350688)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert176 : row 7 (119422527,18) (stages 8) := by
  refine ⟨[(1,true,1935025153), (2,true,1935025168), (4,true,1935021088), (8,true,1918243888), (16,true,1983193408), (32,true,1983127888), (64,true,1966350688)],[(0, 119422527, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert177 : row 7 (2198740511,15) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert178 : row 7 (2198740543,16) (stages 8) := by
  refine ⟨[(2,true,1966490128), (4,true,1966489888), (8,true,1965441328), (32,true,1984110673)],[(17, 6493707903, 1985229328), (65, 551954554495, 1985229328), (80, 556249521727, 1985229328), (81, 556249521791, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert179 : row 7 (2198748735,17) (stages 8) := by
  refine ⟨[(1,true,1966490113), (2,true,1966490128), (4,true,1984246048), (8,true,1984241968), (16,true,1935020608), (32,true,1984110928), (64,true,1965244768)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert180 : row 7 (2199797311,18) (stages 8) := by
  refine ⟨[(1,true,1984246273), (2,true,1984246288), (4,true,1984246048), (8,true,1984241968), (16,true,1966481728), (32,true,1949704528), (64,true,1966350688)],[(0, 2199797311, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert181 : row 7 (36558478879,16) (stages 8) := by
  refine ⟨[(2,true,1985160208), (4,true,1985156128), (1,true,1985160193), (8,true,1985090608)],[(48, 109572922911, 1985229328), (80, 590609260063, 1985229328), (96, 590609260063, 1984246288), (112, 659328736799, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert182 : row 7 (36558478911,17) (stages 8) := by
  refine ⟨[(1,true,1985160193), (2,true,1966490128), (4,true,1966489888), (8,true,1965441328), (16,true,1985159233), (32,true,1984110673), (64,true,1930580068)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert183 : row 7 (36558487103,18) (stages 8) := by
  refine ⟨[(1,true,1966490113), (2,true,1966490128), (4,true,1984246048), (8,true,1984241968), (16,true,1985159488), (32,true,1984110928), (64,true,1965244768)],[(0, 36558487103, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert184 : row 7 (36559535679,19) (stages 8) := by
  refine ⟨[(1,true,1984246273), (2,true,1966490128), (4,true,1984246048), (8,true,1984241968), (16,true,1966481728), (32,true,1949704528), (64,true,1966350688)],[(0, 36559535679, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert185 : row 7 (1124998687,15) (stages 8) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert186 : row 7 (1124998719,16) (stages 8) := by
  refine ⟨[],[(65, 550880812671, 1985229328), (66, 550880828991, 1985229328), (68, 550880828991, 1985229088), (72, 550880828991, 1985225008), (80, 550880828991, 1985159488), (96, 550880828991, 1984110928)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert187 : row 7 (1125006911,17) (stages 8) := by
  refine ⟨[(4,true,1951798048), (8,true,1967526448), (16,true,1966477888), (32,true,1949700688)],[(1, 1125006975, 1985229328), (2, 1125006975, 1985229313), (3, 1125023359, 1985229328), (64, 550880820799, 1985229328), (65, 550880820863, 1985229328), (66, 550880820863, 1985229313), (67, 550880837247, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert188 : row 7 (1126055487,18) (stages 8) := by
  refine ⟨[(1,true,1951802113), (2,true,1951802128), (4,true,1951798048), (8,true,1967530288), (16,true,1966481728), (32,true,1949704528), (64,true,1966350688)],[(0, 1126055487, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert189 : row 7 (1193164351,19) (stages 8) := by
  refine ⟨[(1,true,1967534593), (2,true,1967534608), (4,true,1967534368), (8,true,1967530288), (16,true,1983193408), (32,true,1983127888), (64,true,1966350688)],[(0, 1193164351, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert190 : row 7 (3340647999,20) (stages 8) := by
  refine ⟨[(1,true,1984246273), (2,true,1983140368), (4,true,1984246048), (8,true,1984241968), (16,true,1983193408), (32,true,1983127888), (64,true,1966350688)],[(0, 3340647999, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert191 : row 7 (37700386367,21) (stages 8) := by
  refine ⟨[(1,true,1984246273), (2,true,1983140368), (4,true,1984246048), (8,true,1984241968), (16,true,1983193408), (32,true,1983127888), (64,true,1966350688)],[(0, 37700386367, 1985229328)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert192 : row 8 (620707468927,18) (stages 9) := by
  refine ⟨[(9,true,655898176), (65,true,561537856), (40,true,1211569440), (160,true,1215501600), (49,true,881283600), (133,true,931407120), (145,true,394413616), (131,true,1199772960), (23,true,1412896800), (30,true,1447199504), (39,true,1165170720), (54,true,1933738320), (78,true,1412858384), (86,true,1397129504), (90,true,655590976), (92,true,1898218336), (102,true,879067664), (114,true,843482384), (116,true,325420064), (142,true,1412923920), (150,true,896827920), (154,true,642220816), (156,true,372737056), (198,true,879198736), (202,true,610763536), (204,true,338134576), (210,true,588744256), (212,true,325551136), (216,true,561414976)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert193 : row 8 (657282840095,18) (stages 9) := by
  refine ⟨[(5,true,927474960), (3,true,1194857760), (40,true,645419267), (6,true,929572097), (129,true,307786800), (130,true,540570977), (132,true,273184098), (48,true,376984068), (73,true,1132814624), (81,true,881156624), (82,true,1451442689), (76,true,1451503874)],[(216, 6163699349023, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert194 : row 8 (657216779807,18) (stages 9) := by
  refine ⟨[(5,true,927474960), (3,true,1178080544), (34,true,929583617), (65,true,1113088304), (36,true,913854722), (129,true,827880000), (130,true,807957857), (56,true,612782099), (76,true,1451503874), (82,true,1451377409), (140,true,1468085250), (84,true,75589458), (168,true,662722067), (112,true,377509668), (30,true,1464042000)],[(216, 6163633288735, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert195 : row 8 (105313490495,18) (stages 9) := by
  refine ⟨[(5,true,910697744), (33,true,879251984), (137,true,1132818720), (14,true,1669800017), (145,true,881160720), (146,true,1468219905), (140,true,1468281090), (42,true,1132941345), (50,true,1703100929), (52,true,881283090), (168,true,663113987), (193,true,914519312), (70,true,914826497), (194,true,662922497), (196,true,394552578), (176,true,394678788)],[(166, 4640803182143, 36344967696), (216, 5611729999423, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert196 : row 8 (659331749391,18) (stages 9) := by
  refine ⟨[(1,true,2253468674), (2,true,2252354834), (12,true,374879234), (72,true,137844260), (192,true,141776420), (112,true,109270820), (176,true,126047780)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert197 : row 8 (659463869967,18) (stages 9) := by
  refine ⟨[(1,true,2253468674), (2,true,2252354834), (12,true,374879234), (48,true,121132580), (192,true,141776420), (72,true,137844260)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert198 : row 8 (1128035951,18) (stages 9) := by
  refine ⟨[(192,true,947136016), (12,true,1748259344), (80,true,944186896), (20,true,1749242384), (24,true,1749177104), (33,true,1681412624)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert199 : row 8 (550881752687,18) (stages 9) := by
  refine ⟨[(10,true,1748259104), (12,true,1748259344), (18,true,1749242144), (20,true,1749242384), (24,true,1749177104), (33,true,1681412624), (36,true,1750286849), (192,true,1215501856), (72,true,1211569696), (133,true,931407376), (131,true,1199773216), (81,true,881287696)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert200 : row 8 (550883849839,19) (stages 9) := by
  refine ⟨[(64,true,2202476896), (128,true,2202411376), (5,true,1934106976), (10,true,1748259104), (12,true,1748259344), (18,true,1749242144), (20,true,1749242384), (24,true,1749177104), (33,true,1681412624), (36,true,1750286849)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert201 : row 8 (623912296063,18) (stages 9) := by
  refine ⟨[(12,true,1198010386), (24,true,1749357344), (40,true,1750340384), (48,true,645419028), (20,true,1749357104), (36,true,1750340144), (71,true,1197637651), (75,true,1197703186), (83,true,645220368), (99,true,645158928), (135,true,1197680656), (139,true,1197619216), (147,true,645169173), (163,true,645234708), (195,true,558200928), (198,true,1130856976), (202,true,1114080016), (210,true,628524048), (226,true,611747088)],[(197, 6121474629375, 36344967696), (201, 6121474629375, 36344963856), (209, 6121474629375, 36091089936), (225, 6121474629375, 36091086096)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert202 : row 8 (623912312383,18) (stages 9) := by
  refine ⟨[(12,true,1211589121), (24,true,1749357344), (40,true,1750340384), (48,true,676754448), (80,true,677737488), (96,true,677672208), (129,true,1382576448), (20,true,1749357104), (36,true,1750340144), (132,true,1215521281), (70,true,1116168961), (74,true,1132945921)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert203 : row 8 (587405090399,18) (stages 9) := by
  refine ⟨[(4,true,2252673824), (16,true,2250446144), (136,true,1752437536), (160,true,1752307008), (40,true,1750340384)],[(195, 6084963262175, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert204 : row 8 (4095615,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert205 : row 8 (136216191,18) (stages 9) := by
  refine ⟨[(48,true,1750279184)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert206 : row 8 (202276479,18) (stages 9) := by
  refine ⟨[(48,true,1750279184)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert207 : row 8 (204357247,18) (stages 9) := by
  refine ⟨[(48,true,1750279184)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert208 : row 8 (238444095,18) (stages 9) := by
  refine ⟨[(80,true,1482892304)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert209 : row 8 (620657778303,18) (stages 9) := by
  refine ⟨[(24,true,1480991504), (40,true,1750340384), (48,true,1750275104), (72,true,1482957584), (80,true,1482892304), (66,true,1482957104), (36,true,1750274624), (137,true,1199715600), (145,true,931218976), (35,true,1703154464), (69,true,1451435024), (135,true,1197680656), (142,true,1181975056), (150,true,910656016)],[(225, 6121474629375, 18832896336)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert210 : row 8 (109555637823,18) (stages 9) := by
  refine ⟨[(4,true,2253591584), (8,true,2252477744), (129,true,643331088), (66,true,660104193), (176,true,663113988)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert211 : row 8 (659311435327,18) (stages 9) := by
  refine ⟨[(4,true,2253591584), (8,true,2252477744), (17,true,896024864), (130,true,678842628), (3,true,911741984), (66,true,660104193), (33,true,610816304), (176,true,662787588)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert212 : row 8 (660586499599,18) (stages 9) := by
  refine ⟨[(34,true,676741379), (36,true,408306179), (66,true,677724419), (68,true,409289219), (33,true,676741139), (130,true,678772995), (132,true,410337795), (65,true,677724179), (153,true,391268355)],[(15, 660859162255, 36344967696), (23, 660859162255, 36344906256), (27, 669444902543, 36344967696), (29, 669444902543, 36344967456), (30, 669444902543, 36344967201), (120, 669444902543, 34913662821), (184, 669444902543, 34913662581), (216, 669444902543, 34913662326), (232, 660859162255, 34913662821), (240, 660859162255, 34913601381)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert213 : row 8 (7751470719,18) (stages 9) := by
  refine ⟨[(2,true,2220241424), (96,true,677463299), (36,true,1213608464)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert214 : row 8 (104388234879,18) (stages 9) := by
  refine ⟨[(2,true,2220241424), (68,true,1214591504), (192,true,410277424), (80,true,407328304), (36,true,1213608464)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert215 : row 8 (108548984447,18) (stages 9) := by
  refine ⟨[(2,true,2220241424), (68,true,1214591504), (192,true,410277424), (80,true,407328304), (36,true,1213608464)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert216 : row 8 (37816241791,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert217 : row 8 (550863535743,18) (stages 9) := by
  refine ⟨[(4,true,2235962144), (9,true,1683501584), (72,true,1214583584), (17,true,1666728464), (80,true,946148384), (33,true,1648907024), (96,true,677647664), (40,true,1213600544), (48,true,945165344)],[(195, 6048421707519, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert218 : row 8 (550866656895,18) (stages 9) := by
  refine ⟨[(2,true,2235966224), (72,true,1482957584), (80,true,1482892304), (33,true,1750155299), (36,true,1632129794)],[(197, 6048428990207, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert219 : row 8 (551067983391,18) (stages 9) := by
  refine ⟨[(16,true,2251625024), (32,true,2250511184), (3,true,1699222304), (69,true,1451500304), (70,true,1451500289), (73,true,1183134224), (74,true,1183134209)],[(204, 6048898752031, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert220 : row 8 (557507288607,18) (stages 9) := by
  refine ⟨[(4,true,2252673824), (1,true,2252428034), (2,true,2252362514), (32,true,2252477264)],[(216, 669444902543, 23746327056)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert221 : row 8 (37683076671,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert222 : row 8 (34379038335,18) (stages 9) := by
  refine ⟨[(160,true,945035040), (136,true,1484006160), (144,true,1483940880)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert223 : row 8 (34513239679,18) (stages 9) := by
  refine ⟨[(129,true,1484009490), (130,true,1412985345), (132,true,1484010000), (136,true,1484006160), (144,true,1483940880)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert224 : row 8 (38808206911,18) (stages 9) := by
  refine ⟨[(4,true,2269451040), (129,true,1484009490), (130,true,1484009730), (40,true,1213600544), (48,true,945165344)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert225 : row 8 (103096417919,18) (stages 9) := by
  refine ⟨[(68,true,1214583344), (72,true,1214583584), (80,true,946148384), (36,true,1213600304), (40,true,1213600544), (48,true,945165344)],[(195, 6048421707519, 18027603216), (225, 6048428990207, 18027602256), (226, 6048428990207, 18027602001)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert226 : row 8 (652852215423,18) (stages 9) := by
  refine ⟨[(36,true,1213600304), (40,true,1213600544), (48,true,945165344), (68,true,1214583344), (72,true,1214583584), (80,true,946148384), (140,true,1468280850), (148,true,1468219410), (152,true,1468153875), (135,true,928258080), (139,true,659822640), (147,true,659757120)],[(163, 6048428990207, 18026619216), (195, 6048428990207, 18026615136), (225, 6287849307903, 36344967696), (226, 6048898752031, 18027581541)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert227 : row 8 (652852231807,19) (stages 9) := by
  refine ⟨[(36,true,1213600304), (40,true,1213600544), (48,true,945165344), (68,true,1214583344), (72,true,1214583584), (80,true,946148384), (132,true,1215631920), (136,true,1215632160), (144,true,947196960)],[(7, 652856459007, 36344967696), (11, 652856459007, 36344963856), (13, 653124861695, 36344967696), (14, 653124861695, 36344967681), (15, 653124894463, 36344967696), (19, 652856459007, 36344898576), (21, 653124861695, 36344906256), (22, 653124861695, 36344906241), (23, 653124894463, 36344906256), (25, 653124861695, 36344840976), (26, 653124861695, 36344840961), (27, 653124894463, 36344840976), (28, 661714796159, 36344967696), (29, 661714796287, 36344967696), (30, 661714796287, 36344967681), (35, 652856459007, 35486393616), (67, 652856459007, 35486389776), (97, 653124861695, 35486393616), (98, 653124861695, 35486393601), (99, 653124894463, 35486393616), (131, 652856459007, 35486324496), (161, 653124861695, 35486332176), (162, 653124861695, 35486332161), (163, 653124894463, 35486332176), (193, 653124861695, 35486266896), (194, 653124861695, 35486266881), (195, 653124894463, 35486266896), (224, 661714796159, 35486393616), (225, 661714796287, 35486393616), (226, 661714796287, 35486393601)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert228 : row 8 (103099555391,18) (stages 9) := by
  refine ⟨[(129,true,911766032), (66,true,928539137), (72,true,1482957584), (80,true,1482892304), (24,true,1480991504), (164,true,931549442)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert229 : row 8 (652853255807,18) (stages 9) := by
  refine ⟨[(24,true,1480991504), (3,true,1180176944), (5,true,1164452144), (40,true,1750340384), (48,true,1750275104), (72,true,1482957584), (80,true,1482892304), (194,true,931292417), (164,true,931223042), (142,true,1412923920), (150,true,1397195280)],[(225, 6287850348287, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert230 : row 8 (652853272127,18) (stages 9) := by
  refine ⟨[(8,true,2237931824), (16,true,2237866304), (3,true,1180176944), (5,true,1164452144), (36,true,945250817), (132,true,947216897), (160,true,947021057), (194,true,931292417)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert231 : row 8 (18775679,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert232 : row 8 (20872831,19) (stages 9) := by
  refine ⟨[(8,true,2186679344), (16,true,2186679104), (34,true,1213604144), (66,true,1214587184), (96,true,1214457104), (130,true,1215635760), (160,true,1215505680), (192,true,1215505936), (37,true,1166418224), (69,true,1183129904), (133,true,1199907120)],[(7, 25100031, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert233 : row 8 (652852731519,18) (stages 9) := by
  refine ⟨[(8,true,2253660209), (16,true,2253594689), (66,true,946295072), (68,true,946295312)],[(225, 6287849307903, 18020333136)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert234 : row 8 (652852747839,18) (stages 9) := by
  refine ⟨[(8,true,2270437680), (16,true,2270372160), (33,true,929583392), (34,true,913854497), (67,true,1182995744), (69,true,1182999824), (70,true,1182999809)],[(228, 4640803182143, 18121974021)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert235 : row 8 (34378497663,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert236 : row 8 (653054058015,18) (stages 9) := by
  refine ⟨[(2,true,2253660944), (1,true,2253660929), (4,true,2253656864), (16,true,2253525824)],[(232, 660859162255, 19451425296)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert237 : row 8 (655067323935,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert238 : row 8 (51281535,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert239 : row 8 (549807079039,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert240 : row 8 (549807095423,19) (stages 9) := by
  refine ⟨[(4,true,2203456544), (9,true,1649947664), (17,true,1698185744), (24,true,1749361424), (33,true,1681412624), (40,true,1750344464), (48,true,1750279184), (72,true,1214583584), (80,true,946148384), (96,true,946083104), (136,true,1215632160), (144,true,947196960), (160,true,947131680)],[(67, 1649318756095, 36344967696), (131, 1649318756095, 36093309456), (193, 6047365234431, 36344967696), (194, 6047365234431, 36344967681), (195, 653124894463, 23746327056)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert241 : row 8 (119422527,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert242 : row 8 (6493707903,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert243 : row 8 (551954554495,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert244 : row 8 (556249521727,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert245 : row 8 (556249521791,19) (stages 9) := by
  refine ⟨[(2,true,2234925584), (4,true,2234925344), (8,true,2233876784), (32,true,2252546129)],[(81, 1664351084287, 36344967696), (145, 1664351084287, 36093309456), (193, 6053807660799, 36344967696), (208, 6062397595263, 36344967696), (209, 661714796287, 23746257216)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert246 : row 8 (2199797311,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert247 : row 8 (109572922911,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert248 : row 8 (590609260063,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert249 : row 8 (659328736799,19) (stages 9) := by
  refine ⟨[(2,true,2253595664), (4,true,2253591584), (1,true,2253595649), (8,true,2253526064)],[(112, 1904869252639, 36344967696), (176, 1904869252639, 36093309456), (208, 6165476810271, 36344967696), (224, 6165476810271, 36343984656), (240, 6302915763743, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert250 : row 8 (36558487103,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert251 : row 8 (36559535679,19) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert252 : row 8 (550880812671,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert253 : row 8 (550880828991,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert254 : row 8 (1125006975,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert255 : row 8 (1125023359,19) (stages 9) := by
  refine ⟨[(4,true,2220233504), (72,true,1214583584), (80,true,946148384), (96,true,946083104)],[(193, 5498683162367, 36344967696), (194, 5498683162367, 36344967681)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert256 : row 8 (550880820799,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert257 : row 8 (550880820863,19) (stages 9) := by
  refine ⟨[(4,true,2220233504), (8,true,2220233264), (16,true,2203456064), (32,true,2202407504)],[(131, 5498683162367, 32318435856), (193, 6048438959871, 36344967696), (194, 6048438992511, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert258 : row 8 (550880837247,20) (stages 9) := by
  refine ⟨[(4,true,2220233504), (8,true,2220233264), (16,true,2203456064), (32,true,2202407504)],[(3, 550880870143, 36344967696), (65, 1650392465151, 36344967696), (66, 1650392465151, 36344967681), (67, 1650392497919, 36344967696), (129, 1650392465151, 36093309456), (130, 1650392465151, 36093309441), (131, 1650392497919, 36093309456), (192, 6048438976127, 36344967696), (193, 6048438976255, 36344967696), (194, 6048438976255, 36344967681), (195, 6048439009023, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert259 : row 8 (1126055487,18) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert260 : row 8 (1193164351,19) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert261 : row 8 (3340647999,20) (stages 9) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert262 : row 8 (37700386367,21) (stages 9) := by
  refine ⟨[],[(128, 4435746897471, 36344967696)],?_,?_,?_⟩ <;> decide +kernel
private theorem cert263 : row 9 (6163699349023,22) (stages 10) := by
  refine ⟨[(5,true,927540496), (3,true,1194923296), (40,true,645484803), (6,true,929637633), (129,true,307852336), (48,true,377049604), (73,true,1133863200), (81,true,882205200), (82,true,1452491265), (76,true,1452552450), (146,true,1469203201), (140,true,1469133826), (88,true,1452296307), (162,true,1200641569), (164,true,932206098), (394,true,140867889), (404,true,140867906)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert264 : row 9 (6163633288735,22) (stages 10) := by
  refine ⟨[(5,true,927540496), (3,true,1178146080), (34,true,929649153), (36,true,913920258), (321,true,680878864), (76,true,1452552450), (81,true,613770000), (82,true,1452425985), (56,true,613830675), (137,true,328561696), (385,true,412447776), (146,true,1469268481), (140,true,1469133826), (138,true,59930193), (84,true,76638034), (168,true,663770643), (112,true,378558244), (30,true,1464046096), (297,true,677468419), (390,true,140867873), (216,true,41325624)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert265 : row 9 (4640803182143,22) (stages 10) := by
  refine ⟨[(384,true,1233147681)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert266 : row 9 (5611729999423,22) (stages 10) := by
  refine ⟨[(5,true,910763280), (33,true,879317520), (14,true,1670848593), (145,true,882209296), (146,true,1469268481), (140,true,1469329666), (290,true,1217419041), (42,true,1133989921), (50,true,1704149505), (52,true,882331666), (168,true,664162563), (193,true,915567888), (322,true,680878849), (324,true,412443650), (200,true,663775299), (176,true,395727364), (267,true,675690768)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert267 : row 9 (6121474629375,22) (stages 10) := by
  refine ⟨[(9,true,1214853648), (264,true,1233527568), (72,true,1231561488)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert268 : row 9 (6084963262175,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert269 : row 9 (660859162255,22) (stages 10) := by
  refine ⟨[(2,true,2504532752), (4,true,2504528672), (256,true,2504135552)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert270 : row 9 (669444902543,22) (stages 10) := by
  refine ⟨[(4,true,2504528672)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert271 : row 9 (6048421707519,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert272 : row 9 (6048428990207,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert273 : row 9 (6048898752031,22) (stages 10) := by
  refine ⟨[(48,true,1767052320)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert274 : row 9 (6287849307903,22) (stages 10) := by
  refine ⟨[(140,true,1469329426)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert275 : row 9 (652856459007,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert276 : row 9 (653124861695,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert277 : row 9 (653124894463,23) (stages 10) := by
  refine ⟨[(64,false,645442048560), (128,false,649720238640), (4,true,2474972192), (9,true,1384723472), (17,true,1480147472), (24,true,1497899792), (40,true,1230377760), (48,true,961942560), (257,true,1413054992), (264,true,1501831952), (272,true,1501766672), (288,true,961812512)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert278 : row 9 (661714796159,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert279 : row 9 (661714796287,23) (stages 10) := by
  refine ⟨[(64,false,646515528240), (128,false,650793718320), (4,true,2554663712), (256,true,2501128322), (9,true,1418277392), (17,true,1401504272), (24,true,1497899792), (40,true,1230377760), (48,true,961942560)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert280 : row 9 (6287850348287,22) (stages 10) := by
  refine ⟨[(24,true,1497768720)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert281 : row 9 (25100031,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert282 : row 9 (1649318756095,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert283 : row 9 (6047365234431,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert284 : row 9 (1664351084287,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert285 : row 9 (6053807660799,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert286 : row 9 (6062397595263,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert287 : row 9 (1904869252639,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert288 : row 9 (6165476810271,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert289 : row 9 (6302915763743,23) (stages 10) := by
  refine ⟨[(2,true,2522031120), (4,true,2522027040), (1,true,2522031105), (8,true,2521961520), (128,false,650793657360), (256,false,654568530960)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert290 : row 9 (5498683162367,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert291 : row 9 (6048438959871,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert292 : row 9 (6048438992511,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert293 : row 9 (550880870143,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert294 : row 9 (1650392465151,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert295 : row 9 (1650392497919,23) (stages 10) := by
  refine ⟨[(256,false,654032835120), (4,true,2488668960), (9,true,1683567120), (17,true,1666794000), (24,true,1766138640), (33,true,1665749520), (40,true,1767121680), (48,true,1767056400), (72,true,1231360800), (80,true,962925600), (96,true,962860320)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert296 : row 9 (6048438976127,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert297 : row 9 (6048438976255,23) (stages 10) := by
  refine ⟨[(256,false,654032835120), (4,true,2488668960), (9,true,1683567120), (17,true,1666794000), (24,true,1766138640), (33,true,1665749520), (40,true,1767121680), (48,true,1767056400), (72,true,1231360800), (80,true,962925600), (96,true,962860320)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert298 : row 9 (6048439009023,24) (stages 10) := by
  refine ⟨[(64,false,581051945520), (4,true,2488668960), (128,false,649754645040), (256,false,654032835120), (9,true,1683567120), (17,true,1666794000), (24,true,1766138640), (33,true,1665749520), (40,true,1767121680), (48,true,1767056400)],[],?_,?_,?_⟩ <;> decide +kernel
private theorem cert299 : row 9 (4435746897471,22) (stages 10) := by
  refine ⟨[],[],?_,?_,?_⟩ <;> decide +kernel
private theorem stage1 : ∀ s ∈ stages 1, row 1 s (stages 2) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact cert0
private theorem stage2 : ∀ s ∈ stages 2, row 2 s (stages 3) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact cert1
private theorem stage3 : ∀ s ∈ stages 3, row 3 s (stages 4) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact cert2
private theorem stage4 : ∀ s ∈ stages 4, row 4 s (stages 5) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact cert3
  · exact cert4
private theorem stage5 : ∀ s ∈ stages 5, row 5 s (stages 6) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
private theorem stage6 : ∀ s ∈ stages 6, row 6 s (stages 7) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
private theorem stage7 : ∀ s ∈ stages 7, row 7 s (stages 8) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147
  · exact cert148
  · exact cert149
  · exact cert150
  · exact cert151
  · exact cert152
  · exact cert153
  · exact cert154
  · exact cert155
  · exact cert156
  · exact cert157
  · exact cert158
  · exact cert159
  · exact cert160
  · exact cert161
  · exact cert162
  · exact cert163
  · exact cert164
  · exact cert165
  · exact cert166
  · exact cert167
  · exact cert168
  · exact cert169
  · exact cert170
  · exact cert171
  · exact cert172
  · exact cert173
  · exact cert174
  · exact cert175
  · exact cert176
  · exact cert177
  · exact cert178
  · exact cert179
  · exact cert180
  · exact cert181
  · exact cert182
  · exact cert183
  · exact cert184
  · exact cert185
  · exact cert186
  · exact cert187
  · exact cert188
  · exact cert189
  · exact cert190
  · exact cert191
private theorem stage8 : ∀ s ∈ stages 8, row 8 s (stages 9) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert192
  · exact cert193
  · exact cert194
  · exact cert195
  · exact cert196
  · exact cert197
  · exact cert198
  · exact cert199
  · exact cert200
  · exact cert201
  · exact cert202
  · exact cert203
  · exact cert204
  · exact cert205
  · exact cert206
  · exact cert207
  · exact cert208
  · exact cert209
  · exact cert210
  · exact cert211
  · exact cert212
  · exact cert213
  · exact cert214
  · exact cert215
  · exact cert216
  · exact cert217
  · exact cert218
  · exact cert219
  · exact cert220
  · exact cert221
  · exact cert222
  · exact cert223
  · exact cert224
  · exact cert225
  · exact cert226
  · exact cert227
  · exact cert228
  · exact cert229
  · exact cert230
  · exact cert231
  · exact cert232
  · exact cert233
  · exact cert234
  · exact cert235
  · exact cert236
  · exact cert237
  · exact cert238
  · exact cert239
  · exact cert240
  · exact cert241
  · exact cert242
  · exact cert243
  · exact cert244
  · exact cert245
  · exact cert246
  · exact cert247
  · exact cert248
  · exact cert249
  · exact cert250
  · exact cert251
  · exact cert252
  · exact cert253
  · exact cert254
  · exact cert255
  · exact cert256
  · exact cert257
  · exact cert258
  · exact cert259
  · exact cert260
  · exact cert261
  · exact cert262
private theorem stage9 : ∀ s ∈ stages 9, row 9 s (stages 10) := by
  intro s hs
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert263
  · exact cert264
  · exact cert265
  · exact cert266
  · exact cert267
  · exact cert268
  · exact cert269
  · exact cert270
  · exact cert271
  · exact cert272
  · exact cert273
  · exact cert274
  · exact cert275
  · exact cert276
  · exact cert277
  · exact cert278
  · exact cert279
  · exact cert280
  · exact cert281
  · exact cert282
  · exact cert283
  · exact cert284
  · exact cert285
  · exact cert286
  · exact cert287
  · exact cert288
  · exact cert289
  · exact cert290
  · exact cert291
  · exact cert292
  · exact cert293
  · exact cert294
  · exact cert295
  · exact cert296
  · exact cert297
  · exact cert298
  · exact cert299
private theorem allRows : ∀ n : Fin 10, 0<n.val → ∀ s ∈ stages n.val, row n.val s (stages (n.val+1)) := by
  intro n h
  fin_cases n
  · exact (by decide : ¬0<0) h |>.elim
  · exact stage1
  · exact stage2
  · exact stage3
  · exact stage4
  · exact stage5
  · exact stage6
  · exact stage7
  · exact stage8
  · exact stage9
end Astra1182.Ten

/- At order ten, every 27-edge graph contains a copy of one of the two cores. -/
namespace Astra1182.Ten
open SimpleGraph
private abbrev V := Fin 10
private def target (kind : Bool) (u v : V) := (mask kind).testBit ((min u v).val*10+(max u v).val)
private theorem order_le (kind : Bool) : order kind ≤ 10 := by cases kind <;> decide
private def incl (kind : Bool) := Fin.castLEEmb (order_le kind)

private theorem active : ∀ kind : Bool, ∀ u v : V, target kind u v=true →
    ∃ i j : Fin (order kind), incl kind i=u ∧ incl kind j=v ∧ core kind i j=true := by decide +kernel

private theorem rowTen (G : SimpleGraph V) (size : G.edgeSet.ncard=18) :
    ∃ m ∈ [618970019714747783169716278,72057645653176374], ∃ e : V ↪ V, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val*10+(max (e i) (e j)).val)=false := by
  classical
  have count : G.edgeFinset.card=18 := by
    rwa [←show G.edgeSet.ncard=G.edgeFinset.card from Set.ncard_eq_toFinset_card' _]
  have csize : Gᶜ.edgeFinset.card=27 := by
    have sets : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
      apply Finset.coe_injective
      simp only [Finset.coe_sdiff,coe_edgeFinset,←edgeSet_sdiff,top_sdiff]
    rw [sets,Finset.card_sdiff_of_subset (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,count]
    decide
  obtain hc | ⟨s,hs,_,e,rel⟩ := classify stages (by decide) allRows 9 (by decide) V Gᶜ
    (by simp) (by rw [csize]; decide) (by rw [csize])
  · obtain ⟨kind,f,hf⟩ := hc
    obtain ⟨π,map⟩ := Equiv.Perm.exists_extending_pair (incl kind) f (incl kind).injective f.injective
    refine ⟨mask kind,by cases kind <;> simp [mask],π.symm.toEmbedding,?_⟩
    intro u v huv
    change target kind (π.symm u) (π.symm v)=false
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,j,ha,hb,hit⟩ := active kind _ _ bad
    have ui : f i=u := by rw [←map i,ha,π.apply_symm_apply]
    have vj : f j=v := by rw [←map j,hb,π.apply_symm_apply]
    exact (hf i j hit).2 (by simpa [ui,vj] using huv)
  · simp [stages] at hs
end Astra1182.Ten

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1

open Erdos1182 SimpleGraph Finset
open scoped Sym2

private lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private lemma split_obstruction {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * n - 1)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ G ⊑ Rᶜ) := by
  intro R
  classical
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 : ¬ ((e 0).val < n - 1 ↔ (e 1).val < n - 1) := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : ¬ ((e 0).val < n - 1 ↔ (e 2).val < n - 1) := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : ¬ ((e 1).val < n - 1 ↔ (e 2).val < n - 1) := he (show (1 : Fin 3) ≠ 2 by decide)
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j : Fin n} (hij : G.Adj i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      not_not.mp ((he hij : Rᶜ.Adj (e i) (e j)).2)
    have path {i j : Fin n} (w : G.Walk i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j : Fin n) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      (hG.preconnected i j).elim path
    let g (i : Fin n) : Fin (n - 1) :=
      ⟨if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1), by
        have := (e i).isLt
        split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val hij
      change (if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1)) =
        (if (e j).val < n - 1 then (e j).val else (e j).val - (n - 1)) at hh
      by_cases hi : (e i).val < n - 1
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < n - 1 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega

private lemma good_iff {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2 * n - 1 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by
      simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
  · intro h
    have hm : 2 * n - 1 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by
          simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    let R : SimpleGraph (Fin (sInf S)) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    exact split_obstruction (by omega) hlt hG (hmem R)

private lemma forces_copy {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (good : IsTriangleGood G) (C : SimpleGraph (Fin (2 * n - 1))) (ht : C.CliqueFree 3) :
    G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ B : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ B ∨ G ⊑ Bᶜ}
  change sInf S = 2 * n - 1 at good
  have hne : S.Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at good
    omega
  have hit := Nat.sInf_mem hne
  rw [good] at hit
  exact (hit C).resolve_left (by
    simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)

private lemma le_f_of_good {n q : ℕ} (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q) (good : IsTriangleGood G) : q ≤ f n := by
  classical
  unfold f
  apply le_csSup
  · refine ⟨n.choose 2, ?_⟩
    rintro k ⟨H, _, rfl, _⟩
    rw [edgeNumber]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
    simpa only [Fintype.card_fin] using h
  · exact ⟨G, gc, size, good⟩

private lemma radius {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (ball : ∀ w, v = w ∨ G.Adj v w ∨ ∃ k, G.Adj v k ∧ G.Adj k w) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨v, fun w => ?_⟩
  rcases ball w with rfl | a | ⟨k, b, c⟩
  · exact Reachable.refl _
  · exact a.reachable
  · exact b.reachable.trans c.reachable

private def tfCheck (cAdj : ℕ → ℕ → Bool) : Bool :=
  Erdos1182H2.forallLt 17 fun i =>
    Erdos1182H2.forallLt 17 fun j =>
      if cAdj i j then
        Erdos1182H2.forallLt 17 fun k => !(cAdj i k && cAdj j k)
      else true

private lemma forallLt_elim : ∀ {n : ℕ} {p : ℕ → Bool},
    Erdos1182H2.forallLt n p = true → ∀ i < n, p i = true
  | 0, _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | k + 1, p, h, i, hi => by
    simp only [Erdos1182H2.forallLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact forallLt_elim h.2 i hlt
    · exact h.1

private lemma hostC_triangleFree (a : Fin 3) : (Erdos1182H2.hostC a).CliqueFree 3 := by
  have htf (cAdj : ℕ → ℕ → Bool)
      (hiff : ∀ i j : Fin 17, (Erdos1182H2.hostC a).Adj i j ↔ cAdj i.val j.val = true)
      (hcheck : tfCheck cAdj = true) : (Erdos1182H2.hostC a).CliqueFree 3 := by
    intro S hS
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    have h1 := (hiff x y).mp hxy
    have h2 := (hiff x z).mp hxz
    have h3 := (hiff y z).mp hyz
    have hi := forallLt_elim hcheck x.val x.isLt
    have hj := forallLt_elim hi y.val y.isLt
    rw [if_pos h1] at hj
    have hk := forallLt_elim hj z.val z.isLt
    simp [h2, h3] at hk
  fin_cases a
  · exact htf Erdos1182H2.c0Adj Erdos1182H2.c0Adj_iff (by decide +kernel)
  · exact htf Erdos1182H2.c1Adj Erdos1182H2.c1Adj_iff (by decide +kernel)
  · exact htf Erdos1182H2.c2Adj Erdos1182H2.c2Adj_iff (by decide +kernel)

private lemma f_nine_le : Erdos1182.f 9 ≤ 27 := by
  classical
  unfold Erdos1182.f
  apply csSup_le'
  rintro k ⟨G, _, rfl, hgood⟩
  have hcop : ∀ a : Fin 3, G ⊑ (Erdos1182H2.hostC a)ᶜ :=
    fun a => forces_copy (by decide) G hgood (Erdos1182H2.hostC a) (hostC_triangleFree a)
  choose e he using fun a => isContained_iff_exists_le_comap.mp (hcop a)
  set D := ⨅ a : Fin 3, (Erdos1182H2.hostC a)ᶜ.comap (e a)
  have hGD : G ≤ D := le_iInf he
  have hcard_le : G.edgeSet.ncard ≤ D.edgeSet.ncard := by
    rw [edgeNumber, edgeNumber]
    exact Finset.card_le_card (edgeFinset_mono hGD)
  suffices hDle : D.edgeSet.ncard ≤ 27 by omega
  by_contra hlt
  have hDe : 28 ≤ D.edgeFinset.card := by
    rw [← edgeNumber]
    omega
  have hD0 : D ≤ (Erdos1182H2.hostC 0)ᶜ.comap (e 0) := iInf_le _ 0
  have hD1 : D ≤ (Erdos1182H2.hostC 1)ᶜ.comap (e 1) := iInf_le _ 1
  have hD2 : D ≤ (Erdos1182H2.hostC 2)ᶜ.comap (e 2) := iInf_le _ 2
  have hDcf : D.CliqueFree 6 := by
    intro S ⟨hScl, hSc⟩
    refine Erdos1182H2.b1_cliqueFree_six (S.map (e 1)) ⟨?_, by simp [hSc]⟩
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hD1 (hScl hu hv (fun h => hne (congrArg (e 1) h)))
  have h0 := (Erdos1182H2.host_spec Erdos1182H2.c0Adj_iff
    Erdos1182H2.cert_b0_dense (e 0) D hD0 hDe hDcf).1 rfl
  have h2 := (Erdos1182H2.host_spec Erdos1182H2.c2Adj_iff
    Erdos1182H2.cert_b2_dense (e 2) D hD2 hDe hDcf).2 rfl h0.1
  exact h0.2 h2

private lemma copy_of_mask {n N : ℕ} (m : ℕ) (C : SimpleGraph (Fin N))
    (hf : ∃ f : Fin n ↪ Fin N, ∀ i j : Fin n, i < j →
      m.testBit (i.val * n + j.val) = false → ¬ C.Adj (f i) (f j)) :
    let T : SimpleGraph (Fin n) :=
      { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val * n + (max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    T ⊑ Cᶜ := by
  intro T
  obtain ⟨f, hfn⟩ := hf
  refine isContained_iff_exists_le_comap.mpr ⟨f, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.1 (f.injective h), ?_⟩
  rcases lt_or_gt_of_ne hij.1 with hlt | hgt
  · have hb : m.testBit (i.val * n + j.val) = false := by
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hij.2
    exact hfn i j hlt hb
  · have hb : m.testBit (j.val * n + i.val) = false := by
      simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hij.2
    exact fun hadj => hfn j i hgt hb hadj.symm

/-- Order-nine template G9_27 (27 edges) is 3-good: it embeds in the complement of every
triangle-free graph on 17 vertices. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j : Fin 9, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- First order-ten template G10_33 (33 edges) is 3-good: it embeds in the complement of every
triangle-free graph on 19 vertices. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j : Fin 10, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Second order-ten template G10_b (33 edges) is 3-good: it embeds in the complement of every
triangle-free graph on 19 vertices. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j : Fin 10, i < j →
      (72057645653176374 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Upper bound on f at order ten. -/
def H4 : Prop := Erdos1182.f 10 ≤ 33

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H3 := by
  intro h1 h2 h3 h4
  let T9 : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel T9.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let T10a : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel T10a.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let T10b : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (72057645653176374 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel T10b.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  have hF9 : 16 ≤ Erdos1182.F 9 := by
    refine Erdos1182.le_F (by decide) fun G hGc hGe => ?_
    obtain ⟨G', hGG', hG'e⟩ := SmallTable.Sparse.enlarge G hGe (by decide)
    have hG'c : G'.Connected := hGc.mono hGG'
    obtain ⟨m, hm, e, he⟩ := NineSparse.nine_sparse G' hG'c hG'e
    have hm_eq : m = 2251801971660822 := by simpa using hm
    subst hm_eq
    have hGT9 : G ⊑ T9 := isContained_iff_exists_le_comap.mpr
      ⟨e, fun i j hij => ⟨fun h => hij.ne (e.injective h), he i j (hGG' hij)⟩⟩
    exact (good_iff (by decide) hGc).mpr fun C ht => hGT9.trans (copy_of_mask _ C (h1 C ht))
  have hf9_ge : 27 ≤ Erdos1182.f 9 := by
    have hT9c : T9.Connected := radius T9 7 (by decide)
    have hT9e : T9.edgeSet.ncard = 27 := by rw [edgeNumber]; decide +kernel
    have hT9g : IsTriangleGood T9 := (good_iff (by decide) hT9c).mpr fun C ht => copy_of_mask _ C (h1 C ht)
    exact le_f_of_good T9 hT9c hT9e hT9g
  have hF10 : 18 ≤ Erdos1182.F 10 := by
    refine Erdos1182.le_F (by decide) fun G hGc hGe => ?_
    obtain ⟨G', hGG', hG'e⟩ := SmallTable.Sparse.enlarge G hGe (by decide)
    obtain ⟨m, hm, e, he⟩ := Astra1182.Ten.rowTen G' hG'e
    refine (good_iff (by decide) hGc).mpr fun C ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hGT : G ⊑ T10a := isContained_iff_exists_le_comap.mpr
        ⟨e, fun i j hij => ⟨fun h => hij.ne (e.injective h), he i j (hGG' hij)⟩⟩
      exact hGT.trans (copy_of_mask _ C (h2 C ht))
    · have hGT : G ⊑ T10b := isContained_iff_exists_le_comap.mpr
        ⟨e, fun i j hij => ⟨fun h => hij.ne (e.injective h), he i j (hGG' hij)⟩⟩
      exact hGT.trans (copy_of_mask _ C (h3 C ht))
  have hf10_ge : 33 ≤ Erdos1182.f 10 := by
    have hT10bc : T10b.Connected := radius T10b 8 (by decide)
    have hT10be : T10b.edgeSet.ncard = 33 := by rw [edgeNumber]; decide +kernel
    have hT10bg : IsTriangleGood T10b := (good_iff (by decide) hT10bc).mpr fun C ht => copy_of_mask _ C (h3 C ht)
    exact le_f_of_good T10b hT10bc hT10be hT10bg
  exact ⟨hF9, le_antisymm f_nine_le hf9_ge, hF10, le_antisymm h4 hf10_ge⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1
