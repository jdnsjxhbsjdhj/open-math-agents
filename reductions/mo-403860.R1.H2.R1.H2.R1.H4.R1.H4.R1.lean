import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Finite size-6 elimination, generalized cross-difference unit (m-3)-minor gadget,
and generalized 3-row / 3-column signed-difference unit (m-3)-minor reduction for
mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.

We decompose OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1.H4 into four components while
proving all five permanent identities (crossDiffGadget, row3Add2Del1Gadget,
row3Add1Del2Gadget, col3Add2Del1Gadget, col3Add1Del2Gadget) directly inside this
reduction and reusing OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp:
- H1 (finite base case, m = 6): polynomial-time handler that directly solves
  all 6x6 instances and passes m >= 7 instances unchanged.
- H2 (generalized cross-difference filter): polynomial-time search for distinct
  row/column pairs (r1, r2) and (c1, c2) with A r2 c2 = true and A r1 c1 = false
  whose cross-expansion in (m-3)-minors cancels to a single unit minor, applying
  crossDiffGadget.
- H3 (generalized 3-row / 3-column signed-difference filter): polynomial-time
  search for 3-row or 3-column signed combinations (2-1 or 1-2) whose expansion
  in (m-3)-minors cancels to a single unit minor, applying the corresponding
  1-vertex deletion/addition gadget.
- H4 (combinatorial core): polynomial-time +1 construction restricted to
  instances with m >= 7 satisfying all prior invariants together with the
  absence of cross-difference and 3-row / 3-column signed-difference unit
  (m-3)-minors.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1

section LocalGadgets

private def finDrop {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

private lemma finDrop_ne {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : finDrop k i ≠ k := by
  unfold finDrop
  split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private def finDropEquiv {m : ℕ} (k : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ k} where
  toFun i := ⟨finDrop k i, finDrop_ne k i⟩
  invFun x :=
    if _ : x.1.1 < k.1 then ⟨x.1.1, by omega⟩
    else ⟨x.1.1 - 1, by
      have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
      omega⟩
  left_inv i := by
    apply Fin.ext
    unfold finDrop
    by_cases h : i.1 < k.1
    · simp [h]
    · have h2 : ¬ i.1 + 1 < k.1 := by omega
      simp [h, h2]
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
    unfold finDrop
    by_cases h : x.1.1 < k.1
    · simp [h]
    · have h2 : ¬ x.1.1 - 1 < k.1 := by omega
      simp only [h, dite_false, h2]
      omega

private def minor1 {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m - 1) → Fin (m - 1) → Bool :=
  fun i j => A (finDrop r i) (finDrop c j)

private lemma matchings_minor1_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (minor1 A r c) =
      Nat.card {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).symm.trans (e.trans (finDropEquiv c)), fun x => by
          have h := he ((finDropEquiv r).symm x)
          unfold minor1 at h
          have hx : finDrop r ((finDropEquiv r).symm x) = x.1 :=
            congrArg Subtype.val ((finDropEquiv r).apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).trans (e.trans (finDropEquiv c).symm), fun i => by
          have h := he (finDropEquiv r i)
          have hy : finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i))) = (e (finDropEquiv r i)).1 :=
            congrArg Subtype.val ((finDropEquiv c).apply_symm_apply _)
          change A (finDrop r i) (finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i)))) = true
          rw [hy]
          exact h⟩
      left_inv := by rintro ⟨e, he⟩; ext i; simp
      right_inv := by rintro ⟨e, he⟩; ext x; simp }

private lemma matchings_transpose {l r : ℕ} (A : Fin l → Fin r → Bool) :
    matchings (fun j i => A i j) = matchings A := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e.symm, fun i => by simpa using he (e.symm i)⟩
      invFun := fun ⟨e, he⟩ => ⟨e.symm, fun j => by simpa using he (e.symm j)⟩
      left_inv := by rintro ⟨e, he⟩; ext j; simp
      right_inv := by rintro ⟨e, he⟩; ext i; simp }

private noncomputable def m3 {m : ℕ} (A : Fin m → Fin m → Bool)
    (r1 r2 r3 c1 c2 c3 : Fin m) : ℕ :=
  Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
      {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} // ∀ i, A i.1 (e i).1 = true}

private lemma m3_row_equiv {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 r1' r2' r3' c1 c2 c3 : Fin m}
    (hr : ∀ i : Fin m, (i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3) ↔ (i ≠ r1' ∧ i ≠ r2' ∧ i ≠ r3')) :
    m3 A r1 r2 r3 c1 c2 c3 = m3 A r1' r2' r3' c1 c2 c3 := by
  unfold m3
  let eqR : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
      {i : Fin m // i ≠ r1' ∧ i ≠ r2' ∧ i ≠ r3'} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun i => hr i)
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨eqR.symm.trans e, fun x => he (eqR.symm x)⟩
      invFun := fun ⟨e, he⟩ => ⟨eqR.trans e, fun x => he (eqR x)⟩
      left_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; rfl
      right_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; rfl }

private lemma m3_col_equiv {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 c1 c2 c3 c1' c2' c3' : Fin m}
    (hc : ∀ j : Fin m, (j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3) ↔ (j ≠ c1' ∧ j ≠ c2' ∧ j ≠ c3')) :
    m3 A r1 r2 r3 c1 c2 c3 = m3 A r1 r2 r3 c1' c2' c3' := by
  unfold m3
  let eqC : {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} ≃
      {j : Fin m // j ≠ c1' ∧ j ≠ c2' ∧ j ≠ c3'} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun j => hc j)
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e.trans eqC, fun x => he x⟩
      invFun := fun ⟨e, he⟩ => ⟨e.trans eqC.symm, fun x => he x⟩
      left_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; rfl
      right_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; rfl }

private lemma m3_transpose {m : ℕ} (A : Fin m → Fin m → Bool)
    (r1 r2 r3 c1 c2 c3 : Fin m) :
    m3 (fun a b => A b a) c1 c2 c3 r1 r2 r3 = m3 A r1 r2 r3 c1 c2 c3 := by
  unfold m3
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e.symm, fun x => by simpa using he (e.symm x)⟩
      invFun := fun ⟨e, he⟩ => ⟨e.symm, fun y => by simpa using he (e.symm y)⟩
      left_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext y; simp
      right_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; simp }

private def delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if i = r ∧ j = c then false else A i j

private def delTwoInCol {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r3 cp : Fin m) :
    Fin m → Fin m → Bool :=
  fun i j => if (i = r1 ∨ i = r3) ∧ j = cp then false else A i j

private lemma delTwoInCol_eq_delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r3 cp : Fin m) :
    delTwoInCol A r1 r3 cp = delEntry (delEntry A r1 cp) r3 cp := by
  funext i j
  simp only [delTwoInCol, delEntry]
  by_cases h1 : i = r1 <;> by_cases h3 : i = r3 <;> by_cases hc : j = cp <;> simp [h1, h3, hc]

private lemma matchings_delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m)
    (hrc : A r c = true) :
    matchings A = matchings (delEntry A r c) + matchings (minor1 A r c) := by
  rw [matchings_minor1_eq]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        if h : e r = c then
          Sum.inr ⟨{
            toFun := fun x => ⟨e x.1, fun h1 => x.2 (e.injective (h1.trans h.symm))⟩
            invFun := fun y => ⟨e.symm y.1, fun h1 => by
              have h2 : y.1 = e r := by rw [← h1]; exact (e.apply_symm_apply _).symm
              exact y.2 (h2.trans h)⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }, fun x => he x.1⟩
        else
          Sum.inl ⟨e, fun i => by
            unfold delEntry
            split_ifs with h1
            · exfalso; exact h (h1.1 ▸ h1.2)
            · exact he i⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨e, he⟩ =>
          ⟨e, fun i => by
            have h1 := he i
            unfold delEntry at h1
            split_ifs at h1
            exact h1⟩
        | Sum.inr ⟨e, he⟩ =>
          ⟨{
            toFun := fun i => if hi : i = r then c else (e ⟨i, hi⟩).1
            invFun := fun j => if hj : j = c then r else (e.symm ⟨j, hj⟩).1
            left_inv := fun i => by
              by_cases hi : i = r
              · subst hi; simp
              · simp [hi, (e ⟨i, hi⟩).2]
            right_inv := fun j => by
              by_cases hj : j = c
              · subst hj; simp
              · simp [hj, (e.symm ⟨j, hj⟩).2]
          }, fun i => by
            by_cases hi : i = r
            · subst hi; simpa using hrc
            · simp only [Equiv.coe_fn_mk, hi, dite_false]
              exact he ⟨i, hi⟩⟩
      left_inv := by
        rintro ⟨e, he⟩; ext i; dsimp
        split_ifs with h
        · by_cases hi : i = r
          · subst hi; simp [h]
          · simp [hi]
        · rfl
      right_inv := by
        rintro (⟨e, he⟩ | ⟨e, he⟩)
        · have hne : e r ≠ c := by
            intro h
            have h1 := he r
            simp [delEntry, h] at h1
          simp [hne]
        · dsimp
          rw [dif_pos (by simp)]
          congr 1; apply Subtype.ext; ext x; simp [x.2] }

private lemma minor1_delEntry_col_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 cp : Fin m) :
    minor1 (delEntry A r2 cp) r1 cp = minor1 A r1 cp := by
  funext i j
  simp only [minor1, delEntry]
  have hne : finDrop cp j ≠ cp := finDrop_ne cp j
  simp [hne]

private lemma minor1_delTwoInCol_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 r3 cp : Fin m) :
    minor1 (delTwoInCol A r1 r3 cp) r2 cp = minor1 A r2 cp := by
  funext i j
  simp only [minor1, delTwoInCol]
  have hne : finDrop cp j ≠ cp := finDrop_ne cp j
  simp [hne]

private lemma matchings_delTwoInCol {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r3 cp : Fin m}
    (hr : r1 ≠ r3) (h1 : A r1 cp = true) (h3 : A r3 cp = true) :
    matchings A = matchings (delTwoInCol A r1 r3 cp) + matchings (minor1 A r1 cp) +
      matchings (minor1 A r3 cp) := by
  have hd1 := matchings_delEntry A r1 cp h1
  have h3' : delEntry A r1 cp r3 cp = true := by
    simp [delEntry, hr.symm, h3]
  have hd2 := matchings_delEntry (delEntry A r1 cp) r3 cp h3'
  rw [← delTwoInCol_eq_delEntry, minor1_delEntry_col_eq] at hd2
  omega

private def addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else decide (i.1 = r.1)
    else
      if _ : j.1 < m then decide (j.1 = c.1)
      else true

private def addVertex2RowsGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r3 c : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else decide (i.1 = r1.1 ∨ i.1 = r3.1)
    else
      if _ : j.1 < m then decide (j.1 = c.1)
      else true

private lemma fin_lt_of_ne_last {m : ℕ} {x : Fin (m + 1)} (h : x ≠ Fin.last m) : x.1 < m := by
  have h1 : x.1 ≠ m := fun heq => h (Fin.ext heq)
  omega

private lemma addVertexGadget_castSucc_castSucc {m : ℕ} (A : Fin m → Fin m → Bool) (r c i j : Fin m) :
    addVertexGadget A r c i.castSucc j.castSucc = A i j := by
  simp [addVertexGadget, i.2, j.2]

private lemma addVertexGadget_castSucc_last {m : ℕ} (A : Fin m → Fin m → Bool) (r c i : Fin m) :
    addVertexGadget A r c i.castSucc (Fin.last m) = decide (i = r) := by
  simp [addVertexGadget, i.2, Fin.ext_iff]

private lemma addVertexGadget_last_castSucc {m : ℕ} (A : Fin m → Fin m → Bool) (r c j : Fin m) :
    addVertexGadget A r c (Fin.last m) j.castSucc = decide (j = c) := by
  simp [addVertexGadget, j.2, Fin.ext_iff]

private lemma addVertexGadget_last_last {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    addVertexGadget A r c (Fin.last m) (Fin.last m) = true := by
  simp [addVertexGadget]

private lemma addVertex_forced {m : ℕ} {A : Fin m → Fin m → Bool} {r c : Fin m}
    {e : Fin (m + 1) ≃ Fin (m + 1)} (he : ∀ i, addVertexGadget A r c i (e i) = true)
    (hlast : e (Fin.last m) ≠ Fin.last m) :
    e (Fin.last m) = c.castSucc ∧ e r.castSucc = Fin.last m := by
  have hlt1 : (e (Fin.last m)).1 < m := fin_lt_of_ne_last hlast
  let j0 : Fin m := ⟨(e (Fin.last m)).1, hlt1⟩
  have hj0 : e (Fin.last m) = j0.castSucc := by ext; rfl
  have h1 := he (Fin.last m)
  rw [hj0, addVertexGadget_last_castSucc] at h1
  simp only [decide_eq_true_eq] at h1
  have heLast : e (Fin.last m) = c.castSucc := by rw [hj0, h1]
  have hsymm_ne : e.symm (Fin.last m) ≠ Fin.last m := by
    intro h
    have h2 : e (Fin.last m) = Fin.last m := by
      conv_lhs => rw [← h]
      exact e.apply_symm_apply _
    exact hlast h2
  have hlt2 : (e.symm (Fin.last m)).1 < m := fin_lt_of_ne_last hsymm_ne
  let i0 : Fin m := ⟨(e.symm (Fin.last m)).1, hlt2⟩
  have hi0 : i0.castSucc = e.symm (Fin.last m) := by ext; rfl
  have h2 := he i0.castSucc
  rw [hi0, e.apply_symm_apply] at h2
  rw [← hi0, addVertexGadget_castSucc_last] at h2
  simp only [decide_eq_true_eq] at h2
  have heR : e r.castSucc = Fin.last m := by rw [← h2, hi0, e.apply_symm_apply]
  exact ⟨heLast, heR⟩

private def addVertex_toSum {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m)
    (x : {e : Fin (m + 1) ≃ Fin (m + 1) // ∀ i, addVertexGadget A r c i (e i) = true}) :
    {e : Fin m ≃ Fin m // ∀ i, A i (e i) = true} ⊕
      {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} :=
  let ⟨e, he⟩ := x
  if hlast : e (Fin.last m) = Fin.last m then
    Sum.inl ⟨{
      toFun := fun i =>
        ⟨(e i.castSucc).1, fin_lt_of_ne_last (fun h =>
          Fin.castSucc_ne_last i (e.injective (h.trans hlast.symm)))⟩
      invFun := fun j =>
        ⟨(e.symm j.castSucc).1, fin_lt_of_ne_last (fun h => by
          have h1 : j.castSucc = e (Fin.last m) := by
            rw [← h]; exact (e.apply_symm_apply _).symm
          rw [hlast] at h1
          exact Fin.castSucc_ne_last j h1)⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp
    }, fun i => by
      have hlt : (e i.castSucc).1 < m := fin_lt_of_ne_last (fun h =>
        Fin.castSucc_ne_last i (e.injective (h.trans hlast.symm)))
      have h1 := he i.castSucc
      have h2 : e i.castSucc = (⟨(e i.castSucc).1, hlt⟩ : Fin m).castSucc := by ext; rfl
      rw [h2, addVertexGadget_castSucc_castSucc] at h1
      exact h1⟩
  else
    have heLast := (addVertex_forced he hlast).1
    have heR := (addVertex_forced he hlast).2
    Sum.inr ⟨{
      toFun := fun x =>
        ⟨⟨(e x.1.castSucc).1, fin_lt_of_ne_last (fun h =>
          x.2 (Fin.castSucc_injective m (e.injective (h.trans heR.symm))))⟩, by
          intro h
          have h2 : e x.1.castSucc = c.castSucc := Fin.ext (by simpa using congrArg Fin.val h)
          exact Fin.castSucc_ne_last x.1 (e.injective (h2.trans heLast.symm))⟩
      invFun := fun y =>
        ⟨⟨(e.symm y.1.castSucc).1, fin_lt_of_ne_last (fun h => by
          have h1 : y.1.castSucc = e (Fin.last m) := by
            rw [← h]; exact (e.apply_symm_apply _).symm
          rw [heLast] at h1
          exact y.2 (Fin.castSucc_injective m h1))⟩, by
          intro h
          have h2 : e.symm y.1.castSucc = r.castSucc := Fin.ext (by simpa using congrArg Fin.val h)
          have h3 : y.1.castSucc = e r.castSucc := by
            rw [← h2]; exact (e.apply_symm_apply _).symm
          rw [heR] at h3
          exact Fin.castSucc_ne_last y.1 h3⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
    }, fun x => by
      have hlt : (e x.1.castSucc).1 < m := fin_lt_of_ne_last (fun h =>
        x.2 (Fin.castSucc_injective m (e.injective (h.trans heR.symm))))
      have h1 := he x.1.castSucc
      have h2 : e x.1.castSucc = (⟨(e x.1.castSucc).1, hlt⟩ : Fin m).castSucc := by ext; rfl
      rw [h2, addVertexGadget_castSucc_castSucc] at h1
      exact h1⟩

private def addVertex_fromSum {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m)
    (s : {e : Fin m ≃ Fin m // ∀ i, A i (e i) = true} ⊕
      {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true}) :
    {e : Fin (m + 1) ≃ Fin (m + 1) // ∀ i, addVertexGadget A r c i (e i) = true} :=
  match s with
  | Sum.inl ⟨e, he⟩ =>
    ⟨{
      toFun := fun i => if hi : i.1 < m then (e ⟨i.1, hi⟩).castSucc else Fin.last m
      invFun := fun j => if hj : j.1 < m then (e.symm ⟨j.1, hj⟩).castSucc else Fin.last m
      left_inv := fun i => by
        by_cases hi : i.1 < m
        · simp [hi]
        · have : i = Fin.last m := by ext; simp; omega
          subst this; simp
      right_inv := fun j => by
        by_cases hj : j.1 < m
        · simp [hj]
        · have : j = Fin.last m := by ext; simp; omega
          subst this; simp
    }, fun i => by
      by_cases hi : i.1 < m
      · have h1 : i = (⟨i.1, hi⟩ : Fin m).castSucc := by ext; rfl
        conv_lhs => rw [h1]
        simp only [Equiv.coe_fn_mk, Fin.val_castSucc, hi, dite_true,
          addVertexGadget_castSucc_castSucc]
        exact he ⟨i.1, hi⟩
      · have h1 : i = Fin.last m := by ext; simp; omega
        subst h1; simp [addVertexGadget_last_last]⟩
  | Sum.inr ⟨e, he⟩ =>
    ⟨{
      toFun := fun i =>
        if hi : i.1 < m then
          if hne : (⟨i.1, hi⟩ : Fin m) = r then Fin.last m
          else (e ⟨⟨i.1, hi⟩, hne⟩).1.castSucc
        else c.castSucc
      invFun := fun j =>
        if hj : j.1 < m then
          if hne : (⟨j.1, hj⟩ : Fin m) = c then Fin.last m
          else (e.symm ⟨⟨j.1, hj⟩, hne⟩).1.castSucc
        else r.castSucc
      left_inv := fun i => by
        by_cases hi : i.1 < m
        · by_cases hr : (⟨i.1, hi⟩ : Fin m) = r
          · subst hr; simp [hi]
          · have hcne : (e ⟨⟨i.1, hi⟩, hr⟩).1 ≠ c := (e ⟨⟨i.1, hi⟩, hr⟩).2
            simp [hi, hr, hcne]
        · have : i = Fin.last m := by ext; simp; omega
          subst this; simp
      right_inv := fun j => by
        by_cases hj : j.1 < m
        · by_cases hc : (⟨j.1, hj⟩ : Fin m) = c
          · subst hc; simp [hj]
          · have hrne : (e.symm ⟨⟨j.1, hj⟩, hc⟩).1 ≠ r := (e.symm ⟨⟨j.1, hj⟩, hc⟩).2
            simp [hj, hc, hrne]
        · have : j = Fin.last m := by ext; simp; omega
          subst this; simp
    }, fun i => by
      by_cases hi : i.1 < m
      · by_cases hr : (⟨i.1, hi⟩ : Fin m) = r
        · have h1 : i = r.castSucc := Fin.ext (by simpa using congrArg Fin.val hr)
          subst h1; simp [addVertexGadget_castSucc_last]
        · have h1 : i = (⟨i.1, hi⟩ : Fin m).castSucc := by ext; rfl
          conv_lhs => rw [h1]
          simp only [Equiv.coe_fn_mk, Fin.val_castSucc, hi, dite_true, hr, dite_false,
            addVertexGadget_castSucc_castSucc]
          exact he ⟨⟨i.1, hi⟩, hr⟩
      · have h1 : i = Fin.last m := by ext; simp; omega
        subst h1; simp [addVertexGadget_last_castSucc]⟩

private lemma matchings_addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (addVertexGadget A r c) = matchings A + matchings (minor1 A r c) := by
  rw [matchings_minor1_eq]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := addVertex_toSum A r c
      invFun := addVertex_fromSum A r c
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨e, he⟩
    apply Subtype.ext; ext i
    by_cases hlast : e (Fin.last m) = Fin.last m
    · simp only [addVertex_toSum, hlast, dite_true, addVertex_fromSum, Equiv.coe_fn_mk]
      by_cases hi : i.1 < m
      · have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        simp [hi, h1]
      · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
        subst h1; simp [hlast]
    · simp only [addVertex_toSum, hlast, dite_false, addVertex_fromSum]
      obtain ⟨heLast, heR⟩ := addVertex_forced he hlast
      by_cases hi : i.1 < m
      · by_cases hr : (⟨i.1, hi⟩ : Fin m) = r
        · have h1 : i = r.castSucc := Fin.ext (by simpa using congrArg Fin.val hr)
          subst h1; simp [hi, hr, heR]
        · have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          simp [hi, hr, h1]
      · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
        subst h1; simp [heLast]
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · have h1 : (addVertex_fromSum A r c (Sum.inl ⟨e, he⟩)).1 (Fin.last m) = Fin.last m := by
        simp [addVertex_fromSum]
      simp only [addVertex_toSum, h1, dite_true]
      congr 1; apply Subtype.ext; ext i; simp [addVertex_fromSum, i.2]
    · have h1 : (addVertex_fromSum A r c (Sum.inr ⟨e, he⟩)).1 (Fin.last m) ≠ Fin.last m := by
        simp [addVertex_fromSum, Fin.castSucc_ne_last]
      simp only [addVertex_toSum, h1, dite_false]
      congr 1; apply Subtype.ext; ext x; simp [addVertex_fromSum, x.1.2, x.2]

private lemma delEntry_addVertex2RowsGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r3 c : Fin m}
    (hr : r1 ≠ r3) :
    delEntry (addVertex2RowsGadget A r1 r3 c) r3.castSucc (Fin.last m) =
      addVertexGadget A r1 c := by
  funext i j
  simp only [delEntry, addVertex2RowsGadget, addVertexGadget]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · have hjne : j ≠ Fin.last m := by intro h; subst h; simp at hj
      simp [hi, hj, hjne]
    · have hjeq : j = Fin.last m := Fin.ext (by simp; omega)
      subst hjeq
      by_cases hir3 : i = r3.castSucc
      · subst hir3
        have hne : r3.1 ≠ r1.1 := fun h => hr (Fin.ext h.symm)
        simp [r3.2, hne]
      · have hne : i.1 ≠ r3.1 := fun h => hir3 (Fin.ext h)
        simp [hi, hir3, hne]
  · have hieq : i = Fin.last m := Fin.ext (by simp; omega)
    subst hieq
    have hne : Fin.last m ≠ r3.castSucc := (Fin.castSucc_ne_last r3).symm
    simp [hne]

private lemma matchings_minor1_addVertex2Rows {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r3 c : Fin m) :
    matchings (minor1 (addVertex2RowsGadget A r1 r3 c) r3.castSucc (Fin.last m)) =
      matchings (minor1 A r3 c) := by
  rw [matchings_minor1_eq, matchings_minor1_eq]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        have hlast_eq : e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩ =
            ⟨c.castSucc, Fin.castSucc_ne_last c⟩ := by
          have h1 := he ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩
          have hlt : (e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩).1.1 < m :=
            fin_lt_of_ne_last (e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩).2
          simp only [addVertex2RowsGadget, Fin.val_last, lt_self_iff_false, dite_false,
            hlt, dite_true, decide_eq_true_eq] at h1
          exact Subtype.ext (Fin.ext h1)
        ⟨{
          toFun := fun x =>
            ⟨⟨(e ⟨x.1.castSucc, fun h => x.2 (Fin.castSucc_injective m h)⟩).1.1,
              fin_lt_of_ne_last (e ⟨x.1.castSucc, fun h => x.2 (Fin.castSucc_injective m h)⟩).2⟩, by
              intro h
              have h2 : e ⟨x.1.castSucc, fun h1 => x.2 (Fin.castSucc_injective m h1)⟩ =
                  e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩ := by
                rw [hlast_eq]; apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val h
              exact Fin.castSucc_ne_last x.1 (congrArg Subtype.val (e.injective h2))⟩
          invFun := fun y =>
            ⟨⟨(e.symm ⟨y.1.castSucc, Fin.castSucc_ne_last y.1⟩).1.1,
              fin_lt_of_ne_last (fun h => by
                have h2 : e.symm ⟨y.1.castSucc, Fin.castSucc_ne_last y.1⟩ =
                    ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩ := Subtype.ext h
                have h3 := congrArg e h2
                rw [e.apply_symm_apply, hlast_eq] at h3
                exact y.2 (Fin.castSucc_injective m (congrArg Subtype.val h3)))⟩, by
              intro h
              exact (e.symm ⟨y.1.castSucc, Fin.castSucc_ne_last y.1⟩).2
                (Fin.ext (by simpa using congrArg Fin.val h))⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp
        }, fun x => by
          have h1 := he ⟨x.1.castSucc, fun h => x.2 (Fin.castSucc_injective m h)⟩
          have hlt := fin_lt_of_ne_last (e ⟨x.1.castSucc, fun h => x.2 (Fin.castSucc_injective m h)⟩).2
          simp only [addVertex2RowsGadget, Fin.val_castSucc, x.1.2, hlt, dite_true] at h1
          exact h1⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨{
          toFun := fun x =>
            if hx : x.1.1 < m then
              have hne : (⟨x.1.1, hx⟩ : Fin m) ≠ r3 :=
                fun h => x.2 (Fin.ext (by simpa using congrArg Fin.val h))
              ⟨(e ⟨⟨x.1.1, hx⟩, hne⟩).1.castSucc, Fin.castSucc_ne_last _⟩
            else
              ⟨c.castSucc, Fin.castSucc_ne_last c⟩
          invFun := fun y =>
            have hlt : y.1.1 < m := fin_lt_of_ne_last y.2
            if hy : (⟨y.1.1, hlt⟩ : Fin m) = c then
              ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩
            else
              ⟨(e.symm ⟨⟨y.1.1, hlt⟩, hy⟩).1.castSucc, fun h =>
                (e.symm ⟨⟨y.1.1, hlt⟩, hy⟩).2 (Fin.castSucc_injective m h)⟩
          left_inv := fun x => by
            by_cases hx : x.1.1 < m
            · have hne : (⟨x.1.1, hx⟩ : Fin m) ≠ r3 :=
                fun h => x.2 (Fin.ext (by simpa using congrArg Fin.val h))
              have hcne : (e ⟨⟨x.1.1, hx⟩, hne⟩).1 ≠ c := (e ⟨⟨x.1.1, hx⟩, hne⟩).2
              apply Subtype.ext; apply Fin.ext
              simp [hx, hcne]
            · apply Subtype.ext; apply Fin.ext
              have hxlast : x.1.1 = m := by omega
              simp [hxlast]
          right_inv := fun y => by
            have hlt : y.1.1 < m := fin_lt_of_ne_last y.2
            by_cases hy : (⟨y.1.1, hlt⟩ : Fin m) = c
            · apply Subtype.ext; apply Fin.ext
              simp [hy, ← congrArg Fin.val hy]
            · apply Subtype.ext; apply Fin.ext
              simp [hy, (e.symm ⟨⟨y.1.1, hlt⟩, hy⟩).1.2]
        }, fun x => by
          by_cases hx : x.1.1 < m
          · have hne : (⟨x.1.1, hx⟩ : Fin m) ≠ r3 :=
              fun h => x.2 (Fin.ext (by simpa using congrArg Fin.val h))
            simp only [Equiv.coe_fn_mk, hx, dite_true, addVertex2RowsGadget,
              Fin.val_castSucc, (e ⟨⟨x.1.1, hx⟩, hne⟩).1.2]
            exact he ⟨⟨x.1.1, hx⟩, hne⟩
          · simp only [Equiv.coe_fn_mk, hx, dite_false, addVertex2RowsGadget,
              Fin.val_castSucc, c.2, dite_true, decide_true]⟩
      left_inv := by
        rintro ⟨e, he⟩
        have hlast_eq : e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩ =
            ⟨c.castSucc, Fin.castSucc_ne_last c⟩ := by
          have h1 := he ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩
          have hlt := fin_lt_of_ne_last (e ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩).2
          simp only [addVertex2RowsGadget, Fin.val_last, lt_self_iff_false, dite_false,
            hlt, dite_true, decide_eq_true_eq] at h1
          exact Subtype.ext (Fin.ext h1)
        apply Subtype.ext; ext x
        dsimp only [Equiv.coe_fn_mk]
        by_cases hx : x.1.1 < m
        · simp only [hx, dite_true, Fin.val_castSucc]
          congr 1
        · have hx' : x = ⟨Fin.last m, (Fin.castSucc_ne_last r3).symm⟩ :=
            Subtype.ext (Fin.ext (by simp; omega))
          subst hx'
          simp [hlast_eq]
      right_inv := by
        rintro ⟨e, he⟩
        apply Subtype.ext; ext x
        simp }

private lemma matchings_addVertex2RowsGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r3 c : Fin m}
    (hr : r1 ≠ r3) :
    matchings (addVertex2RowsGadget A r1 r3 c) =
      matchings A + matchings (minor1 A r1 c) + matchings (minor1 A r3 c) := by
  have htrue : addVertex2RowsGadget A r1 r3 c r3.castSucc (Fin.last m) = true := by
    simp [addVertex2RowsGadget, r3.2]
  have hd := matchings_delEntry (addVertex2RowsGadget A r1 r3 c) r3.castSucc (Fin.last m) htrue
  rw [delEntry_addVertex2RowsGadget A hr, matchings_addVertexGadget,
    matchings_minor1_addVertex2Rows] at hd
  exact hd

end LocalGadgets

section CrossDiff

private def crossDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 c1 c2 : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  addVertexGadget (delEntry A r2 c2) r1 c1

/-- Expand `matchings (minor1 M r1 c1)` along row `r2` and column `c2` when `M r2 c2 = false`. -/
private lemma matchings_minor1_expand_row_col {m : ℕ} (M : Fin m → Fin m → Bool)
    {r1 r2 c1 c2 : Fin m} (hr : r1 ≠ r2) (hc : c1 ≠ c2) (hfalse : M r2 c2 = false) :
    matchings (minor1 M r1 c1) =
      ∑ i : {x : Fin m // x ≠ r1 ∧ x ≠ r2},
        ∑ j : {y : Fin m // y ≠ c1 ∧ y ≠ c2},
          if M r2 j.1 = true ∧ M i.1 c2 = true then m3 M r1 r2 i.1 c1 c2 j.1 else 0 := by
  classical
  rw [matchings_minor1_eq]
  have hcard :
      Nat.card {e : {x : Fin m // x ≠ r1} ≃ {y : Fin m // y ≠ c1} // ∀ x, M x.1 (e x).1 = true} =
      Nat.card (Σ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
        {e : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ p.1.1} ≃
            {y : Fin m // y ≠ c1 ∧ y ≠ c2 ∧ y ≠ p.2.1} //
          (M r2 p.2.1 = true ∧ M p.1.1 c2 = true) ∧ ∀ x, M x.1 (e x).1 = true}) := by
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ =>
          have hjne : (e ⟨r2, hr.symm⟩).1 ≠ c2 := by
            intro h
            have h1 := he ⟨r2, hr.symm⟩
            rw [h, hfalse] at h1
            exact Bool.false_ne_true h1
          have hine : (e.symm ⟨c2, hc.symm⟩).1 ≠ r2 := by
            intro h
            have h1 : e.symm ⟨c2, hc.symm⟩ = ⟨r2, hr.symm⟩ := Subtype.ext h
            have h2 := congrArg e h1
            rw [e.apply_symm_apply] at h2
            exact hjne (congrArg Subtype.val h2).symm
          let i0 : {x : Fin m // x ≠ r1 ∧ x ≠ r2} :=
            ⟨(e.symm ⟨c2, hc.symm⟩).1, (e.symm ⟨c2, hc.symm⟩).2, hine⟩
          let j0 : {y : Fin m // y ≠ c1 ∧ y ≠ c2} :=
            ⟨(e ⟨r2, hr.symm⟩).1, (e ⟨r2, hr.symm⟩).2, hjne⟩
          ⟨(i0, j0), ⟨{
            toFun := fun x =>
              ⟨(e ⟨x.1, x.2.1⟩).1,
                ⟨(e ⟨x.1, x.2.1⟩).2,
                 fun hx => x.2.2.2 (by
                   have h1 : e ⟨x.1, x.2.1⟩ = ⟨c2, hc.symm⟩ := Subtype.ext hx
                   have h2 := congrArg e.symm h1
                   rw [e.symm_apply_apply] at h2
                   exact congrArg Subtype.val h2),
                 fun hx => x.2.2.1 (by
                   have h1 : e ⟨x.1, x.2.1⟩ = e ⟨r2, hr.symm⟩ := Subtype.ext hx
                   exact congrArg Subtype.val (e.injective h1))⟩⟩
            invFun := fun y =>
              ⟨(e.symm ⟨y.1, y.2.1⟩).1,
                ⟨(e.symm ⟨y.1, y.2.1⟩).2,
                 fun hy => y.2.2.2 (by
                   have h1 : e.symm ⟨y.1, y.2.1⟩ = ⟨r2, hr.symm⟩ := Subtype.ext hy
                   have h2 := congrArg e h1
                   rw [e.apply_symm_apply] at h2
                   exact congrArg Subtype.val h2),
                 fun hy => y.2.2.1 (by
                   have h1 : e.symm ⟨y.1, y.2.1⟩ = e.symm ⟨c2, hc.symm⟩ := Subtype.ext hy
                   exact congrArg Subtype.val (e.symm.injective h1))⟩⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }, ⟨⟨he ⟨r2, hr.symm⟩, by
                have h1 := he (e.symm ⟨c2, hc.symm⟩)
                simpa using h1⟩,
              fun x => he ⟨x.1, x.2.1⟩⟩⟩⟩
        invFun := fun ⟨⟨i0, j0⟩, ⟨e, ⟨hr2j, hi0c2⟩, he⟩⟩ =>
          ⟨{
            toFun := fun x =>
              if hx2 : x.1 = r2 then ⟨j0.1, j0.2.1⟩
              else if hxi : x.1 = i0.1 then ⟨c2, hc.symm⟩
              else ⟨(e ⟨x.1, x.2, hx2, hxi⟩).1, (e ⟨x.1, x.2, hx2, hxi⟩).2.1⟩
            invFun := fun y =>
              if hy2 : y.1 = c2 then ⟨i0.1, i0.2.1⟩
              else if hyj : y.1 = j0.1 then ⟨r2, hr.symm⟩
              else ⟨(e.symm ⟨y.1, y.2, hy2, hyj⟩).1, (e.symm ⟨y.1, y.2, hy2, hyj⟩).2.1⟩
            left_inv := fun x => by
              by_cases hx2 : x.1 = r2
              · ext; simp [hx2, j0.2.2]
              · by_cases hxi : x.1 = i0.1
                · ext; dsimp only [Equiv.coe_fn_mk]
                  rw [dif_neg hx2, dif_pos hxi]
                  simp [hxi]
                · have hne2 : (e ⟨x.1, x.2, hx2, hxi⟩).1 ≠ c2 := (e ⟨x.1, x.2, hx2, hxi⟩).2.2.1
                  have hnej : (e ⟨x.1, x.2, hx2, hxi⟩).1 ≠ j0.1 := (e ⟨x.1, x.2, hx2, hxi⟩).2.2.2
                  ext; simp [hx2, hxi, hne2, hnej]
            right_inv := fun y => by
              by_cases hy2 : y.1 = c2
              · ext; simp [hy2, i0.2.2]
              · by_cases hyj : y.1 = j0.1
                · ext; dsimp only [Equiv.coe_fn_mk]
                  rw [dif_neg hy2, dif_pos hyj]
                  simp [hyj]
                · have hne2 : (e.symm ⟨y.1, y.2, hy2, hyj⟩).1 ≠ r2 := (e.symm ⟨y.1, y.2, hy2, hyj⟩).2.2.1
                  have hnei : (e.symm ⟨y.1, y.2, hy2, hyj⟩).1 ≠ i0.1 := (e.symm ⟨y.1, y.2, hy2, hyj⟩).2.2.2
                  ext; simp [hy2, hyj, hne2, hnei]
          }, fun x => by
            by_cases hx2 : x.1 = r2
            · simp only [Equiv.coe_fn_mk, hx2, dite_true]; exact hr2j
            · by_cases hxi : x.1 = i0.1
              · dsimp only [Equiv.coe_fn_mk]
                rw [dif_neg hx2, dif_pos hxi, hxi]
                exact hi0c2
              · simp only [Equiv.coe_fn_mk, hx2, hxi, dite_false]; exact he ⟨x.1, x.2, hx2, hxi⟩⟩
        left_inv := by
          rintro ⟨e, he⟩
          apply Subtype.ext; ext x
          dsimp only [Equiv.coe_fn_mk]
          by_cases hx2 : x.1 = r2
          · have hx' : x = ⟨r2, hr.symm⟩ := Subtype.ext hx2
            subst hx'; simp
          · by_cases hxi : x.1 = (e.symm ⟨c2, hc.symm⟩).1
            · have hx' : x = e.symm ⟨c2, hc.symm⟩ := Subtype.ext hxi
              subst hx'; simp [hx2]
            · simp [hx2, hxi]
        right_inv := by
          rintro ⟨⟨i0, j0⟩, ⟨e, ⟨hr2j, hi0c2⟩, he⟩⟩
          have hmain : ∀ {p' : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2}}
              {q : {f : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ p'.1.1} ≃
                  {y : Fin m // y ≠ c1 ∧ y ≠ c2 ∧ y ≠ p'.2.1} //
                (M r2 p'.2.1 = true ∧ M p'.1.1 c2 = true) ∧ ∀ x, M x.1 (f x).1 = true}}
              (hp : p' = (i0, j0)),
              (∀ x : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ i0.1},
                (q.1 ⟨x.1, x.2.1, x.2.2.1, by rw [hp]; exact x.2.2.2⟩).1 = (e x).1) →
              (⟨p', q⟩ : Σ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
                {f : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ p.1.1} ≃
                    {y : Fin m // y ≠ c1 ∧ y ≠ c2 ∧ y ≠ p.2.1} //
                  (M r2 p.2.1 = true ∧ M p.1.1 c2 = true) ∧ ∀ x, M x.1 (f x).1 = true}) =
              ⟨(i0, j0), ⟨e, ⟨hr2j, hi0c2⟩, he⟩⟩ := by
            rintro p' ⟨f, hf⟩ rfl hfe
            congr 1; apply Subtype.ext; apply Equiv.ext; intro x; exact Subtype.ext (hfe x)
          dsimp only
          exact hmain (by ext <;> simp) (fun x => by simp [x.2.2.1, x.2.2.2]) }
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.card_eq_fintype_card]
  by_cases hcond : M r2 j.1 = true ∧ M i.1 c2 = true
  · rw [if_pos hcond]
    unfold m3
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, x.2.2⟩
        invFun := fun y => ⟨y.1, hcond, y.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  · rw [if_neg hcond]
    have : IsEmpty {e : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ i.1} ≃
        {y : Fin m // y ≠ c1 ∧ y ≠ c2 ∧ y ≠ j.1} //
        (M r2 j.1 = true ∧ M i.1 c2 = true) ∧ ∀ x, M x.1 (e x).1 = true} :=
      ⟨fun x => hcond x.2.1⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero

private lemma m3_delEntry_eq {m : ℕ} (A : Fin m → Fin m → Bool)
    (r1 r2 i c1 c2 j : Fin m) :
    m3 (delEntry A r2 c2) r1 r2 i c1 c2 j = m3 A r1 r2 i c1 c2 j := by
  unfold m3
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e, fun x => by
        have h := he x
        simp only [delEntry, x.2.2.1, false_and, ↓reduceIte] at h
        exact h⟩
      invFun := fun ⟨e, he⟩ => ⟨e, fun x => by
        simp only [delEntry, x.2.2.1, false_and, ↓reduceIte]
        exact he x⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact permanent identity for the generalized cross-difference gadget. -/
theorem matchings_crossDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 c1 c2 i0 j0 : Fin m}
    (hr : r1 ≠ r2) (hc : c1 ≠ c2)
    (hi0 : i0 ≠ r1 ∧ i0 ≠ r2) (hj0 : j0 ≠ c1 ∧ j0 ≠ c2)
    (h22 : A r2 c2 = true) (h11 : A r1 c1 = false)
    (hpos0 : A r2 j0 = true ∧ A i0 c2 = true)
    (hneg0 : ¬ (A r1 j0 = true ∧ A i0 c1 = true))
    (hunit : m3 A r1 r2 i0 c1 c2 j0 = 1)
    (hzero1 : ∀ i j, i ≠ r1 → i ≠ r2 → j ≠ c1 → j ≠ c2 →
      (A r1 j = true ∧ A i c1 = true) → ¬ (A r2 j = true ∧ A i c2 = true) →
      m3 A r1 r2 i c1 c2 j = 0)
    (hzero2 : ∀ i j, i ≠ r1 → i ≠ r2 → j ≠ c1 → j ≠ c2 → (i ≠ i0 ∨ j ≠ j0) →
      (A r2 j = true ∧ A i c2 = true) → ¬ (A r1 j = true ∧ A i c1 = true) →
      m3 A r1 r2 i c1 c2 j = 0) :
    matchings (crossDiffGadget A r1 r2 c1 c2) = matchings A + 1 := by
  classical
  have hdelFalse : delEntry A r2 c2 r2 c2 = false := by simp [delEntry]
  have h1 := matchings_minor1_expand_row_col (delEntry A r2 c2) hr hc hdelFalse
  have h1' : matchings (minor1 (delEntry A r2 c2) r1 c1) =
      ∑ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
        if A r2 p.2.1 = true ∧ A p.1.1 c2 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0 := by
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hjne : j.1 ≠ c2 := j.2.2
    have hine : i.1 ≠ r2 := i.2.2
    simp only [delEntry, hjne, and_false, hine, false_and, ↓reduceIte, m3_delEntry_eq]
  have h2 := matchings_minor1_expand_row_col A hr.symm hc.symm h11
  let eqR : {x : Fin m // x ≠ r1 ∧ x ≠ r2} ≃ {x : Fin m // x ≠ r2 ∧ x ≠ r1} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => and_comm)
  let eqC : {y : Fin m // y ≠ c1 ∧ y ≠ c2} ≃ {y : Fin m // y ≠ c2 ∧ y ≠ c1} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => and_comm)
  have h2' : matchings (minor1 A r2 c2) =
      ∑ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
        if A r1 p.2.1 = true ∧ A p.1.1 c1 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0 := by
    rw [h2, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eqR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eqC]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm3 : m3 A r2 r1 i.1 c2 c1 j.1 = m3 A r1 r2 i.1 c1 c2 j.1 := by
      rw [m3_row_equiv A (r1' := r1) (r2' := r2) (r3' := i.1) (fun _ => by tauto)]
      exact m3_col_equiv A (c1' := c1) (c2' := c2) (c3' := j.1) (fun _ => by tauto)
    change (if A r1 j.1 = true ∧ A i.1 c1 = true then m3 A r2 r1 i.1 c2 c1 j.1 else 0) = _
    rw [hm3]
  let p0 : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2} :=
    (⟨i0, hi0⟩, ⟨j0, hj0⟩)
  have hsum1 :
      ∑ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
        (if A r2 p.2.1 = true ∧ A p.1.1 c2 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) =
      (if A r2 p0.2.1 = true ∧ A p0.1.1 c2 = true then m3 A r1 r2 p0.1.1 c1 c2 p0.2.1 else 0) +
      ∑ p ∈ Finset.univ.erase p0,
        (if A r2 p.2.1 = true ∧ A p.1.1 c2 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hsum2 :
      ∑ p : {x : Fin m // x ≠ r1 ∧ x ≠ r2} × {y : Fin m // y ≠ c1 ∧ y ≠ c2},
        (if A r1 p.2.1 = true ∧ A p.1.1 c1 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) =
      (if A r1 p0.2.1 = true ∧ A p0.1.1 c1 = true then m3 A r1 r2 p0.1.1 c1 c2 p0.2.1 else 0) +
      ∑ p ∈ Finset.univ.erase p0,
        (if A r1 p.2.1 = true ∧ A p.1.1 c1 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hrest :
      ∑ p ∈ Finset.univ.erase p0,
        (if A r2 p.2.1 = true ∧ A p.1.1 c2 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) =
      ∑ p ∈ Finset.univ.erase p0,
        (if A r1 p.2.1 = true ∧ A p.1.1 c1 = true then m3 A r1 r2 p.1.1 c1 c2 p.2.1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpne : p.1.1 ≠ i0 ∨ p.2.1 ≠ j0 := by
      by_contra h
      push_neg at h
      exact (Finset.mem_erase.mp hp).1 (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    by_cases hA2 : A r2 p.2.1 = true ∧ A p.1.1 c2 = true
    · by_cases hA1 : A r1 p.2.1 = true ∧ A p.1.1 c1 = true
      · simp [hA2, hA1]
      · simp only [hA2, hA1, ↓reduceIte]
        exact hzero2 p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 hpne hA2 hA1
    · by_cases hA1 : A r1 p.2.1 = true ∧ A p.1.1 c1 = true
      · simp only [hA2, hA1, ↓reduceIte]
        exact (hzero1 p.1.1 p.2.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2 hA1 hA2).symm
      · simp [hA2, hA1]
  have h1p0 : (if A r2 p0.2.1 = true ∧ A p0.1.1 c2 = true then m3 A r1 r2 p0.1.1 c1 c2 p0.2.1 else 0) = 1 := by
    simp [p0, hpos0, hunit]
  have h2p0 : (if A r1 p0.2.1 = true ∧ A p0.1.1 c1 = true then m3 A r1 r2 p0.1.1 c1 c2 p0.2.1 else 0) = 0 := by
    simp [p0, hneg0]
  have hdiff : matchings (minor1 (delEntry A r2 c2) r1 c1) = matchings (minor1 A r2 c2) + 1 := by
    rw [h1', h2', hsum1, hsum2, hrest, h1p0, h2p0]
    omega
  unfold crossDiffGadget
  rw [matchings_addVertexGadget]
  have hdel := matchings_delEntry A r2 c2 h22
  omega

end CrossDiff

section Row3Diff

private def perm2 {m : ℕ} (A : Fin m → Fin m → Bool) (a b j k : Fin m) : ℕ :=
  (if A a j = true ∧ A b k = true then 1 else 0) +
  (if A a k = true ∧ A b j = true then 1 else 0)

private lemma perm2_comm_rows {m : ℕ} (A : Fin m → Fin m → Bool) (a b j k : Fin m) :
    perm2 A a b j k = perm2 A b a j k := by
  unfold perm2
  have h1 : (A a j = true ∧ A b k = true) ↔ (A b k = true ∧ A a j = true) := and_comm
  have h2 : (A a k = true ∧ A b j = true) ↔ (A b j = true ∧ A a k = true) := and_comm
  simp only [h1, h2]
  omega

/-- Expand `matchings (minor1 A r1 cp)` along distinct rows `r2, r3` over unordered column pairs. -/
private lemma matchings_minor1_expand2 {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 : Fin m} (cp : Fin m) (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    matchings (minor1 A r1 cp) =
      ∑ p : {p : Fin m × Fin m // p.1 ≠ cp ∧ p.2 ≠ cp ∧ p.1.1 < p.2.1},
        perm2 A r2 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
  classical
  rw [matchings_minor1_eq]
  have hcard :
      Nat.card {e : {i : Fin m // i ≠ r1} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true} =
      Nat.card (Σ q : {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2},
        {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
            {j : Fin m // j ≠ cp ∧ j ≠ q.1.1 ∧ j ≠ q.1.2} //
          (A r2 q.1.1 = true ∧ A r3 q.1.2 = true) ∧ ∀ i, A i.1 (e i).1 = true}) := by
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ =>
          let j2 := e ⟨r2, h12.symm⟩
          let j3 := e ⟨r3, h13.symm⟩
          have hjne : j2.1 ≠ j3.1 := fun h => h23 (congrArg Subtype.val (e.injective (Subtype.ext h)))
          ⟨⟨(j2.1, j3.1), j2.2, j3.2, hjne⟩, ⟨{
            toFun := fun x =>
              ⟨(e ⟨x.1, x.2.1⟩).1,
                ⟨(e ⟨x.1, x.2.1⟩).2,
                 fun h => x.2.2.1 (congrArg Subtype.val (e.injective (Subtype.ext h))),
                 fun h => x.2.2.2 (congrArg Subtype.val (e.injective (Subtype.ext h)))⟩⟩
            invFun := fun y =>
              ⟨(e.symm ⟨y.1, y.2.1⟩).1,
                ⟨(e.symm ⟨y.1, y.2.1⟩).2,
                 fun h => y.2.2.1 (by
                   have h1 : e.symm ⟨y.1, y.2.1⟩ = ⟨r2, h12.symm⟩ := Subtype.ext h
                   have h2 := congrArg e h1
                   rw [e.apply_symm_apply] at h2
                   exact congrArg Subtype.val h2),
                 fun h => y.2.2.2 (by
                   have h1 : e.symm ⟨y.1, y.2.1⟩ = ⟨r3, h13.symm⟩ := Subtype.ext h
                   have h2 := congrArg e h1
                   rw [e.apply_symm_apply] at h2
                   exact congrArg Subtype.val h2)⟩⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }, ⟨⟨he ⟨r2, h12.symm⟩, he ⟨r3, h13.symm⟩⟩, fun x => he ⟨x.1, x.2.1⟩⟩⟩⟩
        invFun := fun ⟨q, ⟨e, ⟨hA2, hA3⟩, he⟩⟩ =>
          ⟨{
            toFun := fun x =>
              if hx2 : x.1 = r2 then ⟨q.1.1, q.2.1⟩
              else if hx3 : x.1 = r3 then ⟨q.1.2, q.2.2.1⟩
              else ⟨(e ⟨x.1, x.2, hx2, hx3⟩).1, (e ⟨x.1, x.2, hx2, hx3⟩).2.1⟩
            invFun := fun y =>
              if hy2 : y.1 = q.1.1 then ⟨r2, h12.symm⟩
              else if hy3 : y.1 = q.1.2 then ⟨r3, h13.symm⟩
              else ⟨(e.symm ⟨y.1, y.2, hy2, hy3⟩).1, (e.symm ⟨y.1, y.2, hy2, hy3⟩).2.1⟩
            left_inv := fun x => by
              by_cases hx2 : x.1 = r2
              · ext; simp [hx2]
              · by_cases hx3 : x.1 = r3
                · ext; dsimp only [Equiv.coe_fn_mk]
                  rw [dif_neg hx2, dif_pos hx3]
                  simp [q.2.2.2.symm, hx3]
                · have hne2 : (e ⟨x.1, x.2, hx2, hx3⟩).1 ≠ q.1.1 := (e ⟨x.1, x.2, hx2, hx3⟩).2.2.1
                  have hne3 : (e ⟨x.1, x.2, hx2, hx3⟩).1 ≠ q.1.2 := (e ⟨x.1, x.2, hx2, hx3⟩).2.2.2
                  ext; simp [hx2, hx3, hne2, hne3]
            right_inv := fun y => by
              by_cases hy2 : y.1 = q.1.1
              · ext; simp [hy2]
              · by_cases hy3 : y.1 = q.1.2
                · ext; dsimp only [Equiv.coe_fn_mk]
                  rw [dif_neg hy2, dif_pos hy3]
                  simp [h23.symm, hy3]
                · have hne2 : (e.symm ⟨y.1, y.2, hy2, hy3⟩).1 ≠ r2 := (e.symm ⟨y.1, y.2, hy2, hy3⟩).2.2.1
                  have hne3 : (e.symm ⟨y.1, y.2, hy2, hy3⟩).1 ≠ r3 := (e.symm ⟨y.1, y.2, hy2, hy3⟩).2.2.2
                  ext; simp [hy2, hy3, hne2, hne3]
          }, fun x => by
            by_cases hx2 : x.1 = r2
            · simp only [Equiv.coe_fn_mk, hx2, dite_true]; exact hA2
            · by_cases hx3 : x.1 = r3
              · dsimp only [Equiv.coe_fn_mk]
                rw [dif_neg hx2, dif_pos hx3, hx3]
                exact hA3
              · simp only [Equiv.coe_fn_mk, hx2, hx3, dite_false]; exact he ⟨x.1, x.2, hx2, hx3⟩⟩
        left_inv := by
          rintro ⟨e, he⟩
          apply Subtype.ext; ext x
          dsimp only [Equiv.coe_fn_mk]
          by_cases hx2 : x.1 = r2
          · have hx' : x = ⟨r2, h12.symm⟩ := Subtype.ext hx2
            subst hx'; simp
          · by_cases hx3 : x.1 = r3
            · have hx' : x = ⟨r3, h13.symm⟩ := Subtype.ext hx3
              subst hx'; simp [hx2]
            · simp [hx2, hx3]
        right_inv := by
          rintro ⟨q, ⟨e, ⟨hA2, hA3⟩, he⟩⟩
          have hmain : ∀ {q' : {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2}}
              {p : {f : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
                  {j : Fin m // j ≠ cp ∧ j ≠ q'.1.1 ∧ j ≠ q'.1.2} //
                (A r2 q'.1.1 = true ∧ A r3 q'.1.2 = true) ∧ ∀ i, A i.1 (f i).1 = true}},
              q' = q → (∀ x, (p.1 x).1 = (e x).1) →
              (⟨q', p⟩ : Σ q : {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2},
                {f : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
                    {j : Fin m // j ≠ cp ∧ j ≠ q.1.1 ∧ j ≠ q.1.2} //
                  (A r2 q.1.1 = true ∧ A r3 q.1.2 = true) ∧ ∀ i, A i.1 (f i).1 = true}) =
              ⟨q, ⟨e, ⟨hA2, hA3⟩, he⟩⟩ := by
            rintro q' ⟨f, hf⟩ rfl hfe
            congr 1; apply Subtype.ext; apply Equiv.ext; intro x; exact Subtype.ext (hfe x)
          dsimp only
          exact hmain (by apply Subtype.ext; ext <;> simp [h23.symm]) (fun x => by simp [x.2.2.1, x.2.2.2]) }
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hord :
      ∑ q : {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2},
        Fintype.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
            {j : Fin m // j ≠ cp ∧ j ≠ q.1.1 ∧ j ≠ q.1.2} //
          (A r2 q.1.1 = true ∧ A r3 q.1.2 = true) ∧ ∀ i, A i.1 (e i).1 = true} =
      ∑ q : {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2},
        if A r2 q.1.1 = true ∧ A r3 q.1.2 = true then m3 A r1 r2 r3 cp q.1.1 q.1.2 else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Nat.card_eq_fintype_card]
    by_cases hcond : A r2 q.1.1 = true ∧ A r3 q.1.2 = true
    · rw [if_pos hcond]
      unfold m3
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1, x.2.2⟩
          invFun := fun y => ⟨y.1, hcond, y.2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    · rw [if_neg hcond]
      have : IsEmpty {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
          {j : Fin m // j ≠ cp ∧ j ≠ q.1.1 ∧ j ≠ q.1.2} //
          (A r2 q.1.1 = true ∧ A r3 q.1.2 = true) ∧ ∀ i, A i.1 (e i).1 = true} :=
        ⟨fun x => hcond x.2.1⟩
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero
  rw [hord]
  let P := {p : Fin m × Fin m // p.1 ≠ cp ∧ p.2 ≠ cp ∧ p.1.1 < p.2.1}
  let Q := {q : Fin m × Fin m // q.1 ≠ cp ∧ q.2 ≠ cp ∧ q.1 ≠ q.2}
  let eqPair : P ⊕ P ≃ Q :=
    { toFun := fun s =>
        match s with
        | Sum.inl p => ⟨p.1, p.2.1, p.2.2.1, fun h => by
            have h1 := congrArg Fin.val h; have h2 := p.2.2.2; dsimp at h1 h2; omega⟩
        | Sum.inr p => ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, fun h => by
            have h1 := congrArg Fin.val h; have h2 := p.2.2.2; dsimp at h1 h2; omega⟩
      invFun := fun q =>
        if hlt : q.1.1.1 < q.1.2.1 then
          Sum.inl ⟨q.1, q.2.1, q.2.2.1, hlt⟩
        else
          have hgt : q.1.2.1 < q.1.1.1 := by
            have hne : q.1.1.1 ≠ q.1.2.1 := fun h => q.2.2.2 (Fin.ext h)
            omega
          Sum.inr ⟨(q.1.2, q.1.1), q.2.2.1, q.2.1, hgt⟩
      left_inv := fun s => by
        cases s with
        | inl p =>
          have hlt : p.1.1.1 < p.1.2.1 := p.2.2.2
          simp [hlt]
        | inr p =>
          have hnot : ¬ p.1.2.1 < p.1.1.1 := by have := p.2.2.2; omega
          simp [hnot]
      right_inv := fun q => by
        by_cases hlt : q.1.1.1 < q.1.2.1
        · simp [hlt]
        · simp [hlt] }
  rw [← Equiv.sum_comp eqPair, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomm : m3 A r1 r2 r3 cp p.1.2 p.1.1 = m3 A r1 r2 r3 cp p.1.1 p.1.2 :=
    m3_col_equiv A (fun _ => by tauto)
  simp only [eqPair, Equiv.coe_fn_mk, hcomm, perm2]
  by_cases h1 : A r2 p.1.1 = true ∧ A r3 p.1.2 = true <;>
    by_cases h2 : A r2 p.1.2 = true ∧ A r3 p.1.1 = true <;>
    simp [h1, h2, two_mul]

private def row3Add2Del1Gadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 r3 cp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  addVertex2RowsGadget (delEntry A r2 cp) r1 r3 cp

private def row3Add1Del2Gadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 r3 cp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  addVertexGadget (delTwoInCol A r1 r3 cp) r2 cp

private def col3Add2Del1Gadget {m : ℕ} (A : Fin m → Fin m → Bool) (c1 c2 c3 rp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j => row3Add2Del1Gadget (fun a b => A b a) c1 c2 c3 rp j i

private def col3Add1Del2Gadget {m : ℕ} (A : Fin m → Fin m → Bool) (c1 c2 c3 rp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j => row3Add1Del2Gadget (fun a b => A b a) c1 c2 c3 rp j i

/-- Exact permanent identity for 3-row (2-1) signed-difference gadget. -/
theorem matchings_row3Add2Del1 {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 cp j0 k0 : Fin m}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hj0 : j0 ≠ cp) (hk0 : k0 ≠ cp) (hjk0 : j0.1 < k0.1)
    (h2cp : A r2 cp = true)
    (hcoeff0 : perm2 A r2 r3 j0 k0 + perm2 A r1 r2 j0 k0 = perm2 A r1 r3 j0 k0 + 1)
    (hunit : m3 A r1 r2 r3 cp j0 k0 = 1)
    (hzero : ∀ j k, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
      perm2 A r2 r3 j k + perm2 A r1 r2 j k ≠ perm2 A r1 r3 j k →
      m3 A r1 r2 r3 cp j k = 0) :
    matchings (row3Add2Del1Gadget A r1 r2 r3 cp) = matchings A + 1 := by
  classical
  have e1 := matchings_minor1_expand2 A cp h12 h13 h23
  have e3 := matchings_minor1_expand2 A cp h13.symm h23.symm h12
  have e2 := matchings_minor1_expand2 A cp h12.symm h23 h13
  let P := {p : Fin m × Fin m // p.1 ≠ cp ∧ p.2 ≠ cp ∧ p.1.1 < p.2.1}
  have e3' : matchings (minor1 A r3 cp) =
      ∑ p : P, perm2 A r1 r2 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [m3_row_equiv A (r1' := r1) (r2' := r2) (r3' := r3) (fun _ => by tauto)]
  have e2' : matchings (minor1 A r2 cp) =
      ∑ p : P, perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [m3_row_equiv A (r1' := r1) (r2' := r2) (r3' := r3) (fun _ => by tauto)]
  let p0 : P := ⟨(j0, k0), hj0, hk0, hjk0⟩
  have hL : matchings (minor1 A r1 cp) + matchings (minor1 A r3 cp) =
      ∑ p : P, (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) *
        m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e1, e3', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hsumL :
      ∑ p : P, (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) *
        m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      (perm2 A r2 r3 p0.1.1 p0.1.2 + perm2 A r1 r2 p0.1.1 p0.1.2) * m3 A r1 r2 r3 cp p0.1.1 p0.1.2 +
      ∑ p ∈ Finset.univ.erase p0,
        (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) * m3 A r1 r2 r3 cp p.1.1 p.1.2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hsumR :
      ∑ p : P, perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      perm2 A r1 r3 p0.1.1 p0.1.2 * m3 A r1 r2 r3 cp p0.1.1 p0.1.2 +
      ∑ p ∈ Finset.univ.erase p0,
        perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hrest :
      ∑ p ∈ Finset.univ.erase p0,
        (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) * m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      ∑ p ∈ Finset.univ.erase p0,
        perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpne : p.1.1 ≠ j0 ∨ p.1.2 ≠ k0 := by
      by_contra h
      push_neg at h
      exact (Finset.mem_erase.mp hp).1 (Subtype.ext (Prod.ext h.1 h.2))
    by_cases hceq : perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2 = perm2 A r1 r3 p.1.1 p.1.2
    · rw [hceq]
    · have hz := hzero p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 hpne hceq
      simp [hz]
  have hdiff : matchings (minor1 A r1 cp) + matchings (minor1 A r3 cp) =
      matchings (minor1 A r2 cp) + 1 := by
    rw [hL, e2', hsumL, hsumR, hrest]
    simp only [p0, hcoeff0, hunit, mul_one]
    omega
  unfold row3Add2Del1Gadget
  rw [matchings_addVertex2RowsGadget _ h13, minor1_delEntry_col_eq, minor1_delEntry_col_eq]
  have hdel := matchings_delEntry A r2 cp h2cp
  omega

/-- Exact permanent identity for 3-row (1-2) signed-difference gadget. -/
theorem matchings_row3Add1Del2 {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 cp j0 k0 : Fin m}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hj0 : j0 ≠ cp) (hk0 : k0 ≠ cp) (hjk0 : j0.1 < k0.1)
    (h1cp : A r1 cp = true) (h3cp : A r3 cp = true)
    (hcoeff0 : perm2 A r1 r3 j0 k0 = perm2 A r2 r3 j0 k0 + perm2 A r1 r2 j0 k0 + 1)
    (hunit : m3 A r1 r2 r3 cp j0 k0 = 1)
    (hzero : ∀ j k, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
      perm2 A r1 r3 j k ≠ perm2 A r2 r3 j k + perm2 A r1 r2 j k →
      m3 A r1 r2 r3 cp j k = 0) :
    matchings (row3Add1Del2Gadget A r1 r2 r3 cp) = matchings A + 1 := by
  classical
  have e1 := matchings_minor1_expand2 A cp h12 h13 h23
  have e3 := matchings_minor1_expand2 A cp h13.symm h23.symm h12
  have e2 := matchings_minor1_expand2 A cp h12.symm h23 h13
  let P := {p : Fin m × Fin m // p.1 ≠ cp ∧ p.2 ≠ cp ∧ p.1.1 < p.2.1}
  have e3' : matchings (minor1 A r3 cp) =
      ∑ p : P, perm2 A r1 r2 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [m3_row_equiv A (r1' := r1) (r2' := r2) (r3' := r3) (fun _ => by tauto)]
  have e2' : matchings (minor1 A r2 cp) =
      ∑ p : P, perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [m3_row_equiv A (r1' := r1) (r2' := r2) (r3' := r3) (fun _ => by tauto)]
  let p0 : P := ⟨(j0, k0), hj0, hk0, hjk0⟩
  have hR : matchings (minor1 A r1 cp) + matchings (minor1 A r3 cp) =
      ∑ p : P, (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) *
        m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    rw [e1, e3', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hsumL :
      ∑ p : P, perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      perm2 A r1 r3 p0.1.1 p0.1.2 * m3 A r1 r2 r3 cp p0.1.1 p0.1.2 +
      ∑ p ∈ Finset.univ.erase p0,
        perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hsumR :
      ∑ p : P, (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) *
        m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      (perm2 A r2 r3 p0.1.1 p0.1.2 + perm2 A r1 r2 p0.1.1 p0.1.2) * m3 A r1 r2 r3 cp p0.1.1 p0.1.2 +
      ∑ p ∈ Finset.univ.erase p0,
        (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) * m3 A r1 r2 r3 cp p.1.1 p.1.2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)).symm
  have hrest :
      ∑ p ∈ Finset.univ.erase p0,
        perm2 A r1 r3 p.1.1 p.1.2 * m3 A r1 r2 r3 cp p.1.1 p.1.2 =
      ∑ p ∈ Finset.univ.erase p0,
        (perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2) * m3 A r1 r2 r3 cp p.1.1 p.1.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpne : p.1.1 ≠ j0 ∨ p.1.2 ≠ k0 := by
      by_contra h
      push_neg at h
      exact (Finset.mem_erase.mp hp).1 (Subtype.ext (Prod.ext h.1 h.2))
    by_cases hceq : perm2 A r1 r3 p.1.1 p.1.2 = perm2 A r2 r3 p.1.1 p.1.2 + perm2 A r1 r2 p.1.1 p.1.2
    · rw [hceq]
    · have hz := hzero p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 hpne hceq
      simp [hz]
  have hdiff : matchings (minor1 A r2 cp) =
      matchings (minor1 A r1 cp) + matchings (minor1 A r3 cp) + 1 := by
    rw [e2', hR, hsumL, hsumR, hrest]
    simp only [p0, hcoeff0, hunit, mul_one]
    omega
  unfold row3Add1Del2Gadget
  rw [matchings_addVertexGadget, minor1_delTwoInCol_eq]
  have hdel := matchings_delTwoInCol A h13 h1cp h3cp
  omega

/-- Exact permanent identity for 3-column (2-1) signed-difference gadget. -/
theorem matchings_col3Add2Del1 {m : ℕ} (A : Fin m → Fin m → Bool)
    {c1 c2 c3 rp i0 l0 : Fin m}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hi0 : i0 ≠ rp) (hl0 : l0 ≠ rp) (hil0 : i0.1 < l0.1)
    (h2rp : A rp c2 = true)
    (hcoeff0 : perm2 (fun a b => A b a) c2 c3 i0 l0 + perm2 (fun a b => A b a) c1 c2 i0 l0 =
      perm2 (fun a b => A b a) c1 c3 i0 l0 + 1)
    (hunit : m3 A rp i0 l0 c1 c2 c3 = 1)
    (hzero : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
      perm2 (fun a b => A b a) c2 c3 i l + perm2 (fun a b => A b a) c1 c2 i l ≠
      perm2 (fun a b => A b a) c1 c3 i l →
      m3 A rp i l c1 c2 c3 = 0) :
    matchings (col3Add2Del1Gadget A c1 c2 c3 rp) = matchings A + 1 := by
  let AT : Fin m → Fin m → Bool := fun a b => A b a
  have htr : matchings (col3Add2Del1Gadget A c1 c2 c3 rp) =
      matchings (row3Add2Del1Gadget AT c1 c2 c3 rp) :=
    matchings_transpose (row3Add2Del1Gadget AT c1 c2 c3 rp)
  have hunitT : m3 AT c1 c2 c3 rp i0 l0 = 1 :=
    (m3_transpose A rp i0 l0 c1 c2 c3).trans hunit
  have hzeroT : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
      perm2 AT c2 c3 i l + perm2 AT c1 c2 i l ≠ perm2 AT c1 c3 i l →
      m3 AT c1 c2 c3 rp i l = 0 := by
    intro i l hi hl hil hne hceq
    exact (m3_transpose A rp i l c1 c2 c3).trans (hzero i l hi hl hil hne hceq)
  rw [htr, matchings_row3Add2Del1 AT h12 h13 h23 hi0 hl0 hil0 h2rp hcoeff0 hunitT hzeroT,
    matchings_transpose A]

/-- Exact permanent identity for 3-column (1-2) signed-difference gadget. -/
theorem matchings_col3Add1Del2 {m : ℕ} (A : Fin m → Fin m → Bool)
    {c1 c2 c3 rp i0 l0 : Fin m}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hi0 : i0 ≠ rp) (hl0 : l0 ≠ rp) (hil0 : i0.1 < l0.1)
    (h1rp : A rp c1 = true) (h3rp : A rp c3 = true)
    (hcoeff0 : perm2 (fun a b => A b a) c1 c3 i0 l0 =
      perm2 (fun a b => A b a) c2 c3 i0 l0 + perm2 (fun a b => A b a) c1 c2 i0 l0 + 1)
    (hunit : m3 A rp i0 l0 c1 c2 c3 = 1)
    (hzero : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
      perm2 (fun a b => A b a) c1 c3 i l ≠
      perm2 (fun a b => A b a) c2 c3 i l + perm2 (fun a b => A b a) c1 c2 i l →
      m3 A rp i l c1 c2 c3 = 0) :
    matchings (col3Add1Del2Gadget A c1 c2 c3 rp) = matchings A + 1 := by
  let AT : Fin m → Fin m → Bool := fun a b => A b a
  have htr : matchings (col3Add1Del2Gadget A c1 c2 c3 rp) =
      matchings (row3Add1Del2Gadget AT c1 c2 c3 rp) :=
    matchings_transpose (row3Add1Del2Gadget AT c1 c2 c3 rp)
  have hunitT : m3 AT c1 c2 c3 rp i0 l0 = 1 :=
    (m3_transpose A rp i0 l0 c1 c2 c3).trans hunit
  have hzeroT : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
      perm2 AT c1 c3 i l ≠ perm2 AT c2 c3 i l + perm2 AT c1 c2 i l →
      m3 AT c1 c2 c3 rp i l = 0 := by
    intro i l hi hl hil hne hceq
    exact (m3_transpose A rp i l c1 c2 c3).trans (hzero i l hi hl hil hne hceq)
  rw [htr, matchings_row3Add1Del2 AT h12 h13 h23 hi0 hl0 hil0 h1rp h3rp hcoeff0 hunitT hzeroT,
    matchings_transpose A]

private lemma col3Add2Del1Gadget_eq_inline {m : ℕ} (A : Fin m → Fin m → Bool)
    (c1 c2 c3 rp : Fin m) :
    col3Add2Del1Gadget A c1 c2 c3 rp =
      (fun (i j : Fin (m + 1)) =>
        if hi : i.1 < m then
          if hj : j.1 < m then
            if i.1 = rp.1 ∧ j.1 = c2.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (i.1 = rp.1)
        else if _ : j.1 < m then decide (j.1 = c1.1 ∨ j.1 = c3.1) else true) := by
  funext i j
  simp only [col3Add2Del1Gadget, row3Add2Del1Gadget, addVertex2RowsGadget, delEntry]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, dite_true]
    by_cases h1 : i.1 = rp.1 ∧ j.1 = c2.1
    · have h2 : (⟨j.1, hj⟩ : Fin m) = c2 ∧ (⟨i.1, hi⟩ : Fin m) = rp :=
        ⟨Fin.ext h1.2, Fin.ext h1.1⟩
      simp [h1, h2]
    · have h2 : ¬ ((⟨j.1, hj⟩ : Fin m) = c2 ∧ (⟨i.1, hi⟩ : Fin m) = rp) := by
        rintro ⟨hc2, hrp⟩
        exact h1 ⟨congrArg Fin.val hrp, congrArg Fin.val hc2⟩
      simp [h1, h2]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

private lemma col3Add1Del2Gadget_eq_inline {m : ℕ} (A : Fin m → Fin m → Bool)
    (c1 c2 c3 rp : Fin m) :
    col3Add1Del2Gadget A c1 c2 c3 rp =
      (fun (i j : Fin (m + 1)) =>
        if hi : i.1 < m then
          if hj : j.1 < m then
            if i.1 = rp.1 ∧ (j.1 = c1.1 ∨ j.1 = c3.1) then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (i.1 = rp.1)
        else if _ : j.1 < m then decide (j.1 = c2.1) else true) := by
  funext i j
  simp only [col3Add1Del2Gadget, row3Add1Del2Gadget, addVertexGadget, delTwoInCol]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, dite_true]
    by_cases h1 : i.1 = rp.1 ∧ (j.1 = c1.1 ∨ j.1 = c3.1)
    · have h2 : ((⟨j.1, hj⟩ : Fin m) = c1 ∨ (⟨j.1, hj⟩ : Fin m) = c3) ∧
          (⟨i.1, hi⟩ : Fin m) = rp :=
        ⟨h1.2.imp Fin.ext Fin.ext, Fin.ext h1.1⟩
      simp [h1, h2]
    · have h2 : ¬ (((⟨j.1, hj⟩ : Fin m) = c1 ∨ (⟨j.1, hj⟩ : Fin m) = c3) ∧
          (⟨i.1, hi⟩ : Fin m) = rp) := by
        rintro ⟨hc13, hrp⟩
        exact h1 ⟨congrArg Fin.val hrp, hc13.imp (congrArg Fin.val) (congrArg Fin.val)⟩
      simp [h1, h2]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

end Row3Diff

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

def H1 : Prop :=
  ∃ h6 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id h6) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      6 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (m = 6 ∧ ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        h6 (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (7 ≤ m ∧ h6 (encode A) = true :: encode A)

def H2 : Prop :=
  ∃ fc : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id fc) ∧
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
    let M3 (a b c d f g : Fin m) :=
      Nat.card {e : {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} ≃ {j : Fin m // j ≠ d ∧ j ≠ f ∧ j ≠ g} // ∀ i, A i.1 (e i).1 = true}
    let CD (r1 r2 c1 c2 i0 j0 : Fin m) :=
      r1 ≠ r2 ∧ c1 ≠ c2 ∧ (i0 ≠ r1 ∧ i0 ≠ r2) ∧ (j0 ≠ c1 ∧ j0 ≠ c2) ∧
      A r2 c2 = true ∧ A r1 c1 = false ∧
      (A r2 j0 = true ∧ A i0 c2 = true) ∧ ¬ (A r1 j0 = true ∧ A i0 c1 = true) ∧
      M3 r1 r2 i0 c1 c2 j0 = 1 ∧
      (∀ i j, i ≠ r1 → i ≠ r2 → j ≠ c1 → j ≠ c2 →
        (A r1 j = true ∧ A i c1 = true) → ¬ (A r2 j = true ∧ A i c2 = true) → M3 r1 r2 i c1 c2 j = 0) ∧
      (∀ i j, i ≠ r1 → i ≠ r2 → j ≠ c1 → j ≠ c2 → (i ≠ i0 ∨ j ≠ j0) →
        (A r2 j = true ∧ A i c2 = true) → ¬ (A r1 j = true ∧ A i c1 = true) → M3 r1 r2 i c1 c2 j = 0)
    let g (r1 r2 c1 c2 : Fin m) (i j : Fin (m + 1)) : Bool :=
      if hi : i.1 < m then
        if hj : j.1 < m then if i.1 = r2.1 ∧ j.1 = c2.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else decide (i.1 = r1.1)
      else if _ : j.1 < m then decide (j.1 = c1.1) else true
    7 ≤ m →
    (∃ r1 r2 c1 c2 i0 j0, CD r1 r2 c1 c2 i0 j0 ∧ fc (encode A) = false :: encode (g r1 r2 c1 c2)) ∨
    ((∀ r1 r2 c1 c2 i0 j0, ¬ CD r1 r2 c1 c2 i0 j0) ∧ fc (encode A) = true :: encode A)

def H3 : Prop :=
  ∃ f3r : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id f3r) ∧
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
    let M3 (M : Fin m → Fin m → Bool) (a b c d f g : Fin m) :=
      Nat.card {e : {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} ≃ {j : Fin m // j ≠ d ∧ j ≠ f ∧ j ≠ g} // ∀ i, M i.1 (e i).1 = true}
    let p2 (M : Fin m → Fin m → Bool) (a b j k : Fin m) :=
      (if M a j = true ∧ M b k = true then 1 else 0) + (if M a k = true ∧ M b j = true then 1 else 0)
    let T3 (M : Fin m → Fin m → Bool) (t : Bool) (r1 r2 r3 cp j0 k0 : Fin m) :=
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ j0 ≠ cp ∧ k0 ≠ cp ∧ j0.1 < k0.1 ∧
      (if t then M r2 cp = true else M r1 cp = true ∧ M r3 cp = true) ∧
      (if t then p2 M r2 r3 j0 k0 + p2 M r1 r2 j0 k0 = p2 M r1 r3 j0 k0 + 1
       else p2 M r1 r3 j0 k0 = p2 M r2 r3 j0 k0 + p2 M r1 r2 j0 k0 + 1) ∧
      M3 M r1 r2 r3 cp j0 k0 = 1 ∧
      (∀ j k, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
        p2 M r2 r3 j k + p2 M r1 r2 j k ≠ p2 M r1 r3 j k → M3 M r1 r2 r3 cp j k = 0)
    let g3 (M : Fin m → Fin m → Bool) (t : Bool) (r1 r2 r3 cp : Fin m) (i j : Fin (m + 1)) : Bool :=
      if hi : i.1 < m then
        if hj : j.1 < m then
          if (if t then i.1 = r2.1 else i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1 then false
          else M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else decide (if t then i.1 = r1.1 ∨ i.1 = r3.1 else i.1 = r2.1)
      else if _ : j.1 < m then decide (j.1 = cp.1) else true
    let AT : Fin m → Fin m → Bool := fun a b => A b a
    7 ≤ m →
    (∃ t r1 r2 r3 cp j0 k0, T3 A t r1 r2 r3 cp j0 k0 ∧ f3r (encode A) = false :: encode (g3 A t r1 r2 r3 cp)) ∨
    (∃ t c1 c2 c3 rp i0 l0, T3 AT t c1 c2 c3 rp i0 l0 ∧ f3r (encode A) = false :: encode (fun i j => g3 AT t c1 c2 c3 rp j i)) ∨
    ((∀ t r1 r2 r3 cp j0 k0, ¬ T3 A t r1 r2 r3 cp j0 k0) ∧
     (∀ t c1 c2 c3 rp i0 l0, ¬ T3 AT t c1 c2 c3 rp i0 l0) ∧ f3r (encode A) = true :: encode A)

def H4 : Prop :=
  ∃ step : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id step) ∧
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
    let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m := if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    let M3 (M : Fin m → Fin m → Bool) (a b c d f g : Fin m) :=
      Nat.card {e : {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} ≃ {j : Fin m // j ≠ d ∧ j ≠ f ∧ j ≠ g} // ∀ i, M i.1 (e i).1 = true}
    let p2 (M : Fin m → Fin m → Bool) (a b j k : Fin m) :=
      (if M a j = true ∧ M b k = true then 1 else 0) + (if M a k = true ∧ M b j = true then 1 else 0)
    let P (r c i j : Fin m) := A r j = true ∧ A i c = true
    7 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
    (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
    (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
    (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
    (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
    (∀ a b c d u v, ¬ (a ≠ b ∧ c ≠ d ∧ (u ≠ a ∧ u ≠ b) ∧ (v ≠ c ∧ v ≠ d) ∧
      A b d = true ∧ A a c = false ∧ P b d u v ∧ ¬ P a c u v ∧ M3 A a b u c d v = 1 ∧
      (∀ i j, i ≠ a → i ≠ b → j ≠ c → j ≠ d → P a c i j → ¬ P b d i j → M3 A a b i c d j = 0) ∧
      (∀ i j, i ≠ a → i ≠ b → j ≠ c → j ≠ d → (i ≠ u ∨ j ≠ v) → P b d i j → ¬ P a c i j → M3 A a b i c d j = 0))) →
    (∀ (s t : Bool) (a b c p u v : Fin m), let M := if s then A else fun x y => A y x
      ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ u ≠ p ∧ v ≠ p ∧ u.1 < v.1 ∧
        (if t then M b p = true else M a p = true ∧ M c p = true) ∧
        (if t then p2 M b c u v + p2 M a b u v = p2 M a c u v + 1 else p2 M a c u v = p2 M b c u v + p2 M a b u v + 1) ∧
        M3 M a b c p u v = 1 ∧
        (∀ j k, j ≠ p → k ≠ p → j.1 < k.1 → (j ≠ u ∨ k ≠ v) →
          p2 M b c j k + p2 M a b j k ≠ p2 M a c j k → M3 M a b c p j k = 0))) →
    ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool), step (encode A) = encode B ∧ matchings B = matchings A + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1.H4 := by
  rintro ⟨h6, ⟨hh6_tm⟩, hh6_spec⟩ ⟨fc, ⟨hfc_tm⟩, hfc_spec⟩
    ⟨f3r, ⟨hf3r_tm⟩, hf3r_spec⟩ ⟨step, ⟨hstep_tm⟩, hstep_spec⟩
  have ⟨h34_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hf3r_tm hstep_tm
  have ⟨h234_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hfc_tm h34_tm
  have hfull_tm := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hh6_tm h234_tm
  refine ⟨condComp h6 (condComp fc (condComp f3r step)), hfull_tm, ?_⟩
  intro m A _d1 _d2 _m2 hm6 hdiag hm2 hcov hmove hmin hno1 _hnorowg _hnocolg _hnocb
  rcases hh6_spec m A hm6 hdiag hm2 with
    ⟨_, l', r', B, hh6_eq, hmB⟩ | ⟨hm7, hh6_eq⟩
  · refine ⟨l', r', B, ?_, hmB⟩
    simp [condComp, hh6_eq]
  · rcases hfc_spec m A hm7 with
      ⟨r1, r2, c1, c2, i0, j0, ⟨hr, hc, hi0, hj0, h22, h11, hpos0, hneg0, hunit, hz1, hz2⟩, hfc_eq⟩ |
      ⟨hnocd, hfc_eq⟩
    · refine ⟨m + 1, m + 1, crossDiffGadget A r1 r2 c1 c2, ?_, ?_⟩
      · have hmat : crossDiffGadget A r1 r2 c1 c2 =
            (fun (i j : Fin (m + 1)) =>
              if hi : i.1 < m then
                if hj : j.1 < m then
                  if i.1 = r2.1 ∧ j.1 = c2.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                else decide (i.1 = r1.1)
              else if _ : j.1 < m then decide (j.1 = c1.1) else true) := by
          funext i j
          simp [crossDiffGadget, addVertexGadget, delEntry, Fin.ext_iff]
        rw [hmat]
        simp only [condComp, hh6_eq, hfc_eq]
      · exact matchings_crossDiffGadget A hr hc hi0 hj0 h22 h11 hpos0 hneg0 hunit hz1 hz2
    · rcases hf3r_spec m A hm7 with
        ⟨t, r1, r2, r3, cp, j0, k0, ⟨h12, h13, h23, hj0, hk0, hjk0, hcp, hcoeff0, hunit, hz⟩, hf3r_eq⟩ |
        ⟨t, c1, c2, c3, rp, i0, l0, ⟨h12, h13, h23, hi0, hl0, hil0, hrp, hcoeff0, hunit, hz⟩, hf3r_eq⟩ |
        ⟨hnoR, hnoC, hf3r_eq⟩
      · cases t
        · refine ⟨m + 1, m + 1, row3Add1Del2Gadget A r1 r2 r3 cp, ?_, ?_⟩
          · have hmat : row3Add1Del2Gadget A r1 r2 r3 cp =
                (fun (i j : Fin (m + 1)) =>
                  if hi : i.1 < m then
                    if hj : j.1 < m then
                      if (if false then i.1 = r2.1 else i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1 then false
                      else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                    else decide (if false then i.1 = r1.1 ∨ i.1 = r3.1 else i.1 = r2.1)
                  else if _ : j.1 < m then decide (j.1 = cp.1) else true) := by
              funext i j
              simp [row3Add1Del2Gadget, addVertexGadget, delTwoInCol, Fin.ext_iff]
            rw [hmat]
            simp only [condComp, hh6_eq, hfc_eq, hf3r_eq]
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcp hcoeff0
            exact matchings_row3Add1Del2 A h12 h13 h23 hj0 hk0 hjk0 hcp.1 hcp.2 hcoeff0 hunit
              (fun j k hj hk hjk hne hneq => hz j k hj hk hjk hne hneq.symm)
        · refine ⟨m + 1, m + 1, row3Add2Del1Gadget A r1 r2 r3 cp, ?_, ?_⟩
          · have hmat : row3Add2Del1Gadget A r1 r2 r3 cp =
                (fun (i j : Fin (m + 1)) =>
                  if hi : i.1 < m then
                    if hj : j.1 < m then
                      if (if true then i.1 = r2.1 else i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1 then false
                      else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                    else decide (if true then i.1 = r1.1 ∨ i.1 = r3.1 else i.1 = r2.1)
                  else if _ : j.1 < m then decide (j.1 = cp.1) else true) := by
              funext i j
              simp [row3Add2Del1Gadget, addVertex2RowsGadget, delEntry, Fin.ext_iff]
            rw [hmat]
            simp only [condComp, hh6_eq, hfc_eq, hf3r_eq]
          · simp only [↓reduceIte] at hcp hcoeff0
            exact matchings_row3Add2Del1 A h12 h13 h23 hj0 hk0 hjk0 hcp hcoeff0 hunit hz
      · cases t
        · refine ⟨m + 1, m + 1, col3Add1Del2Gadget A c1 c2 c3 rp, ?_, ?_⟩
          · have hmat : col3Add1Del2Gadget A c1 c2 c3 rp =
                (fun (i j : Fin (m + 1)) =>
                  if hj : j.1 < m then
                    if hi : i.1 < m then
                      if (if false then j.1 = c2.1 else j.1 = c1.1 ∨ j.1 = c3.1) ∧ i.1 = rp.1 then false
                      else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                    else decide (if false then j.1 = c1.1 ∨ j.1 = c3.1 else j.1 = c2.1)
                  else if _ : i.1 < m then decide (i.1 = rp.1) else true) := by
              rw [col3Add1Del2Gadget_eq_inline]
              funext i j
              by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj, and_comm]
            rw [hmat]
            simp only [condComp, hh6_eq, hfc_eq, hf3r_eq]
          · simp only [Bool.false_eq_true, ↓reduceIte] at hrp hcoeff0
            have hunit' : m3 A rp i0 l0 c1 c2 c3 = 1 :=
              (m3_transpose A rp i0 l0 c1 c2 c3).symm.trans hunit
            have hz' : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
                perm2 (fun a b => A b a) c1 c3 i l ≠
                perm2 (fun a b => A b a) c2 c3 i l + perm2 (fun a b => A b a) c1 c2 i l →
                m3 A rp i l c1 c2 c3 = 0 := by
              intro i l hi hl hil hne hneq
              exact (m3_transpose A rp i l c1 c2 c3).symm.trans (hz i l hi hl hil hne hneq.symm)
            exact matchings_col3Add1Del2 A h12 h13 h23 hi0 hl0 hil0 hrp.1 hrp.2 hcoeff0 hunit' hz'
        · refine ⟨m + 1, m + 1, col3Add2Del1Gadget A c1 c2 c3 rp, ?_, ?_⟩
          · have hmat : col3Add2Del1Gadget A c1 c2 c3 rp =
                (fun (i j : Fin (m + 1)) =>
                  if hj : j.1 < m then
                    if hi : i.1 < m then
                      if (if true then j.1 = c2.1 else j.1 = c1.1 ∨ j.1 = c3.1) ∧ i.1 = rp.1 then false
                      else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                    else decide (if true then j.1 = c1.1 ∨ j.1 = c3.1 else j.1 = c2.1)
                  else if _ : i.1 < m then decide (i.1 = rp.1) else true) := by
              rw [col3Add2Del1Gadget_eq_inline]
              funext i j
              by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj, and_comm]
            rw [hmat]
            simp only [condComp, hh6_eq, hfc_eq, hf3r_eq]
          · simp only [↓reduceIte] at hrp hcoeff0
            have hunit' : m3 A rp i0 l0 c1 c2 c3 = 1 :=
              (m3_transpose A rp i0 l0 c1 c2 c3).symm.trans hunit
            have hz' : ∀ i l, i ≠ rp → l ≠ rp → i.1 < l.1 → (i ≠ i0 ∨ l ≠ l0) →
                perm2 (fun a b => A b a) c2 c3 i l + perm2 (fun a b => A b a) c1 c2 i l ≠
                perm2 (fun a b => A b a) c1 c3 i l →
                m3 A rp i l c1 c2 c3 = 0 := by
              intro i l hi hl hil hne hneq
              exact (m3_transpose A rp i l c1 c2 c3).symm.trans (hz i l hi hl hil hne hneq)
            exact matchings_col3Add2Del1 A h12 h13 h23 hi0 hl0 hil0 hrp hcoeff0 hunit' hz'
      · have hnoT3 : ∀ (s t : Bool) (r1 r2 r3 cp j0 k0 : Fin m),
            let M := if s then A else fun a b => A b a
            ¬ (r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ j0 ≠ cp ∧ k0 ≠ cp ∧ j0.1 < k0.1 ∧
              (if t then M r2 cp = true else M r1 cp = true ∧ M r3 cp = true) ∧
              (if t then perm2 M r2 r3 j0 k0 + perm2 M r1 r2 j0 k0 = perm2 M r1 r3 j0 k0 + 1
               else perm2 M r1 r3 j0 k0 = perm2 M r2 r3 j0 k0 + perm2 M r1 r2 j0 k0 + 1) ∧
              m3 M r1 r2 r3 cp j0 k0 = 1 ∧
              (∀ j k, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
                perm2 M r2 r3 j k + perm2 M r1 r2 j k ≠ perm2 M r1 r3 j k → m3 M r1 r2 r3 cp j k = 0)) := by
          intro s t r1 r2 r3 cp j0 k0
          cases s
          · exact hnoC t r1 r2 r3 cp j0 k0
          · exact hnoR t r1 r2 r3 cp j0 k0
        obtain ⟨l', r', B, hstep_eq, hmB⟩ :=
          hstep_spec m A hm7 hdiag hm2 hcov hmove hmin hno1 hnocd hnoT3
        refine ⟨l', r', B, ?_, hmB⟩
        simp only [condComp, hh6_eq, hfc_eq, hf3r_eq, hstep_eq]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1
