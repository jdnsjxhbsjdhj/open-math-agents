import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Finite size-5 elimination, generalized zero-cancellation row/column-difference
gadgets, and multi-component cyclic unit-bridge reduction for
mo-403860.R1.H2.R1.H2.R1.H4.

We decompose OMA.R_mo_403860_R1_H2_R1_H2_R1.H4 into four components while
proving the generalized row/column-difference permanent identities and the
multi-component cyclic bridge bijection directly inside this reduction and
reusing OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp:
- H1 (finite base case, m = 5): polynomial-time handler that directly solves
  all 5x5 instances and passes m >= 6 instances unchanged.
- H2 (generalized row/col-difference filter): polynomial-time search for row
  or column pairs with arbitrary support difference whose extra minor2 terms
  vanish and whose unique surviving minor2 has permanent 1, applying
  rowDiffGadget or colDiffGadget.
- H3 (multi-component cyclic unit-bridge filter): polynomial-time search for
  k >= 2 block-diagonal components each having a unit minor, adding the k
  cyclic bridge edges to increase the matching count by 1.
- H4 (combinatorial core): polynomial-time +1 construction restricted to
  instances with m >= 6 satisfying all prior invariants together with the
  absence of generalized row/col-difference unit minors and cyclic unit
  bridges.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1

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

private def finDrop2 {m : ℕ} (a b : Fin m) (i : Fin (m - 2)) : Fin m :=
  if _ : i.1 < min a.1 b.1 then ⟨i.1, by omega⟩
  else if _ : i.1 + 1 < max a.1 b.1 then ⟨i.1 + 1, by omega⟩
  else ⟨i.1 + 2, by omega⟩

private lemma finDrop2_comm {m : ℕ} (a b : Fin m) : finDrop2 a b = finDrop2 b a := by
  funext i
  apply Fin.ext
  unfold finDrop2
  split_ifs <;> dsimp only <;> omega

private lemma finDrop2_ne {m : ℕ} {a b : Fin m} (hab : a ≠ b) (i : Fin (m - 2)) :
    finDrop2 a b i ≠ a ∧ finDrop2 a b i ≠ b := by
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  unfold finDrop2
  split_ifs <;> constructor <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private def finDrop2Equiv {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Fin (m - 2) ≃ {i : Fin m // i ≠ a ∧ i ≠ b} where
  toFun i := ⟨finDrop2 a b i, finDrop2_ne hab i⟩
  invFun x :=
    if _ : x.1.1 < min a.1 b.1 then ⟨x.1.1, by
      have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      omega⟩
    else if _ : x.1.1 < max a.1 b.1 then ⟨x.1.1 - 1, by
      have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      have hxa : x.1.1 ≠ a.1 := fun h => x.2.1 (Fin.ext h)
      have hxb : x.1.1 ≠ b.1 := fun h => x.2.2 (Fin.ext h)
      omega⟩
    else ⟨x.1.1 - 2, by
      have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      have hxa : x.1.1 ≠ a.1 := fun h => x.2.1 (Fin.ext h)
      have hxb : x.1.1 ≠ b.1 := fun h => x.2.2 (Fin.ext h)
      omega⟩
  left_inv i := by
    have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    apply Fin.ext
    unfold finDrop2
    by_cases h1 : i.1 < min a.1 b.1
    · simp [h1]
    · by_cases h2 : i.1 + 1 < max a.1 b.1
      · have h1' : ¬ i.1 + 1 < min a.1 b.1 := by omega
        simp [h1, h2, h1']
      · have h1' : ¬ i.1 + 2 < min a.1 b.1 := by omega
        have h2' : ¬ i.1 + 2 < max a.1 b.1 := by omega
        simp [h1, h2, h1', h2']
  right_inv x := by
    have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hxa : x.1.1 ≠ a.1 := fun h => x.2.1 (Fin.ext h)
    have hxb : x.1.1 ≠ b.1 := fun h => x.2.2 (Fin.ext h)
    apply Subtype.ext; apply Fin.ext
    unfold finDrop2
    by_cases h1 : x.1.1 < min a.1 b.1
    · simp [h1]
    · by_cases h2 : x.1.1 < max a.1 b.1
      · have h1' : ¬ x.1.1 - 1 < min a.1 b.1 := by omega
        have h2' : x.1.1 - 1 + 1 < max a.1 b.1 := by omega
        simp only [h1, h2, dite_false, dite_true, h1', h2']
        omega
      · have h1' : ¬ x.1.1 - 2 < min a.1 b.1 := by omega
        have h2' : ¬ x.1.1 - 2 + 1 < max a.1 b.1 := by omega
        simp only [h1, h2, dite_false, dite_true, h1', h2']
        omega

private def minor2 {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 c1 c2 : Fin m) :
    Fin (m - 2) → Fin (m - 2) → Bool :=
  fun i j => A (finDrop2 r1 r2 i) (finDrop2 c1 c2 j)

private lemma minor2_row_comm {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 c1 c2 : Fin m) :
    minor2 A r1 r2 c1 c2 = minor2 A r2 r1 c1 c2 := by
  funext i j
  simp [minor2, finDrop2_comm]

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

private lemma matchings_minor2_eq {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c1 c2 : Fin m}
    (hr : r1 ≠ r2) (hc : c1 ≠ c2) :
    matchings (minor2 A r1 r2 c1 c2) =
      Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {j : Fin m // j ≠ c1 ∧ j ≠ c2} //
        ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDrop2Equiv hr).symm.trans (e.trans (finDrop2Equiv hc)), fun x => by
          have h := he ((finDrop2Equiv hr).symm x)
          unfold minor2 at h
          have hx : finDrop2 r1 r2 ((finDrop2Equiv hr).symm x) = x.1 :=
            congrArg Subtype.val ((finDrop2Equiv hr).apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDrop2Equiv hr).trans (e.trans (finDrop2Equiv hc).symm), fun i => by
          have h := he (finDrop2Equiv hr i)
          have hy : finDrop2 c1 c2 ((finDrop2Equiv hc).symm (e (finDrop2Equiv hr i))) =
              (e (finDrop2Equiv hr i)).1 :=
            congrArg Subtype.val ((finDrop2Equiv hc).apply_symm_apply _)
          change A (finDrop2 r1 r2 i) (finDrop2 c1 c2 ((finDrop2Equiv hc).symm (e (finDrop2Equiv hr i)))) = true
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

private def addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else decide (i.1 = r.1)
    else
      if _ : j.1 < m then decide (j.1 = c.1)
      else true

private def delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if i = r ∧ j = c then false else A i j

private def rowDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 cp : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  addVertexGadget (delEntry A r2 cp) r1 cp

private def colDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) (rp c1 c2 : Fin m) :
    Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j => rowDiffGadget (fun a b => A b a) c1 c2 rp j i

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

private lemma matchings_addVertexGadget {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (addVertexGadget A r c) = matchings A + matchings (minor1 A r c) := by
  rw [matchings_minor1_eq]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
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
      invFun := fun s =>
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
      left_inv := by
        rintro ⟨e, he⟩
        apply Subtype.ext; ext i
        by_cases hlast : e (Fin.last m) = Fin.last m
        · simp only [hlast, dite_true, Equiv.coe_fn_mk]
          by_cases hi : i.1 < m
          · simp only [hi, dite_true, Fin.val_castSucc]
            have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
            rw [h1]
          · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
            subst h1; simp [hlast]
        · simp only [hlast, dite_false, Equiv.coe_fn_mk]
          obtain ⟨heLast, heR⟩ := addVertex_forced he hlast
          by_cases hi : i.1 < m
          · by_cases hr : (⟨i.1, hi⟩ : Fin m) = r
            · have h1 : i = r.castSucc := Fin.ext (by simpa using congrArg Fin.val hr)
              subst h1; simp [hi, hr, heR]
            · have h1 : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
              simp [hi, hr, h1]
          · have h1 : i = Fin.last m := Fin.ext (by simp; omega)
            subst h1; simp [heLast]
      right_inv := by
        rintro (⟨e, he⟩ | ⟨e, he⟩)
        · have h1 : (if hi : (Fin.last m).1 < m then (e ⟨(Fin.last m).1, hi⟩).castSucc else Fin.last m) = Fin.last m := by
            simp
          simp only [Equiv.coe_fn_mk, h1, dite_true]
          congr 1; apply Subtype.ext; ext i
          simp [i.2]
        · have h1 : ¬ ((if hi : (Fin.last m).1 < m then
              if hne : (⟨(Fin.last m).1, hi⟩ : Fin m) = r then Fin.last m
              else (e ⟨⟨(Fin.last m).1, hi⟩, hne⟩).1.castSucc else c.castSucc) = Fin.last m) := by
            simp [Fin.castSucc_ne_last]
          simp only [Equiv.coe_fn_mk, h1, dite_false]
          congr 1; apply Subtype.ext; ext x
          simp [x.1.2, x.2] }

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
            toFun := fun x => ⟨e x.1, fun hx => x.2 (e.injective (hx.trans h.symm))⟩
            invFun := fun y => ⟨e.symm y.1, fun hx => y.2 (by
              have := congrArg e hx; simpa [h] using this)⟩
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

private lemma minor1_delEntry_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r1 r2 cp : Fin m) :
    minor1 (delEntry A r2 cp) r1 cp = minor1 A r1 cp := by
  funext i j
  simp only [minor1, delEntry]
  have hne : finDrop cp j ≠ cp := finDrop_ne cp j
  simp [hne]

/-- Expand `matchings (minor1 A r1 cp)` along row `r2` (`r1 ≠ r2`). -/
private lemma matchings_minor1_expand {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 cp : Fin m}
    (hr : r1 ≠ r2) :
    matchings (minor1 A r1 cp) =
      ∑ j : {j : Fin m // j ≠ cp},
        if A r2 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0 := by
  classical
  rw [matchings_minor1_eq]
  have hcard :
      Nat.card {e : {i : Fin m // i ≠ r1} ≃ {j : Fin m // j ≠ cp} // ∀ i, A i.1 (e i).1 = true} =
      Nat.card (Σ j : {j : Fin m // j ≠ cp},
        {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {k : Fin m // k ≠ j.1 ∧ k ≠ cp} //
          A r2 j.1 = true ∧ ∀ i, A i.1 (e i).1 = true}) := by
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ =>
          ⟨e ⟨r2, hr.symm⟩, ⟨{
            toFun := fun x =>
              ⟨(e ⟨x.1, x.2.1⟩).1,
                ⟨fun hx => x.2.2 (by
                  have h1 : e ⟨x.1, x.2.1⟩ = e ⟨r2, hr.symm⟩ := Subtype.ext hx
                  exact congrArg Subtype.val (e.injective h1)),
                 (e ⟨x.1, x.2.1⟩).2⟩⟩
            invFun := fun y =>
              ⟨(e.symm ⟨y.1, y.2.2⟩).1,
                ⟨(e.symm ⟨y.1, y.2.2⟩).2,
                 fun hx => y.2.1 (by
                  have h1 : e.symm ⟨y.1, y.2.2⟩ = ⟨r2, hr.symm⟩ := Subtype.ext hx
                  have h2 := congrArg e h1
                  simp only [Equiv.apply_symm_apply] at h2
                  exact congrArg Subtype.val h2)⟩⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }, ⟨he ⟨r2, hr.symm⟩, fun x => he ⟨x.1, x.2.1⟩⟩⟩⟩
        invFun := fun ⟨j, ⟨e, hj, he⟩⟩ =>
          ⟨{
            toFun := fun x =>
              if hx : x.1 = r2 then j
              else ⟨(e ⟨x.1, x.2, hx⟩).1, (e ⟨x.1, x.2, hx⟩).2.2⟩
            invFun := fun y =>
              if hy : y.1 = j.1 then ⟨r2, hr.symm⟩
              else ⟨(e.symm ⟨y.1, hy, y.2⟩).1, (e.symm ⟨y.1, hy, y.2⟩).2.1⟩
            left_inv := fun x => by
              by_cases hx : x.1 = r2
              · ext; simp [hx]
              · have hne : (e ⟨x.1, x.2, hx⟩).1 ≠ j.1 := (e ⟨x.1, x.2, hx⟩).2.1
                ext; simp [hx, hne]
            right_inv := fun y => by
              by_cases hy : y.1 = j.1
              · ext; simp [hy]
              · have hne : (e.symm ⟨y.1, hy, y.2⟩).1 ≠ r2 := (e.symm ⟨y.1, hy, y.2⟩).2.2
                ext; simp [hy, hne]
          }, fun x => by
            by_cases hx : x.1 = r2
            · simp only [Equiv.coe_fn_mk, hx, dite_true]; exact hj
            · simp only [Equiv.coe_fn_mk, hx, dite_false]; exact he ⟨x.1, x.2, hx⟩⟩
        left_inv := by
          rintro ⟨e, he⟩
          apply Subtype.ext; ext x
          dsimp only [Equiv.coe_fn_mk]
          by_cases hx : x.1 = r2
          · have hx' : x = ⟨r2, hr.symm⟩ := Subtype.ext hx
            subst hx'; simp
          · simp [hx]
        right_inv := by
          rintro ⟨j, ⟨e, hj, he⟩⟩
          have hmain : ∀ {j' : {j : Fin m // j ≠ cp}}
              {p : {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {k : Fin m // k ≠ j'.1 ∧ k ≠ cp} //
                A r2 j'.1 = true ∧ ∀ i, A i.1 (e i).1 = true}},
              j' = j → (∀ x, (p.1 x).1 = (e x).1) →
              (⟨j', p⟩ : Σ j : {j : Fin m // j ≠ cp},
                {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {k : Fin m // k ≠ j.1 ∧ k ≠ cp} //
                  A r2 j.1 = true ∧ ∀ i, A i.1 (e i).1 = true}) = ⟨j, ⟨e, hj, he⟩⟩ := by
            rintro j' ⟨f, hf⟩ rfl hfe
            congr 1; apply Subtype.ext; apply Equiv.ext; intro x; exact Subtype.ext (hfe x)
          dsimp only
          exact hmain (by simp) (fun x => by simp [x.2.2]) }
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.card_eq_fintype_card, matchings_minor2_eq A hr j.2]
  cases hAj : A r2 j.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : IsEmpty {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2} ≃ {k : Fin m // k ≠ j.1 ∧ k ≠ cp} //
        False ∧ ∀ i, A i.1 (e i).1 = true} := ⟨fun x => x.2.1⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  · simp only [↓reduceIte]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, x.2.2⟩
        invFun := fun y => ⟨y.1, trivial, y.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact permanent identity for generalized row-difference gadget with zero-minor cancellation. -/
theorem matchings_genRowDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r1 r2 c cp : Fin m}
    (hr : r1 ≠ r2) (hc : c ≠ cp)
    (h2cp : A r2 cp = true) (h2c : A r2 c = true) (h1c : A r1 c = false)
    (hunit : matchings (minor2 A r1 r2 c cp) = 1)
    (hzero1 : ∀ j, j ≠ cp → A r1 j = true → A r2 j = false → matchings (minor2 A r1 r2 j cp) = 0)
    (hzero2 : ∀ j, j ≠ cp → j ≠ c → A r2 j = true → A r1 j = false → matchings (minor2 A r1 r2 j cp) = 0) :
    matchings (rowDiffGadget A r1 r2 cp) = matchings A + 1 := by
  classical
  have h1 := matchings_minor1_expand A (r1 := r1) (r2 := r2) (cp := cp) hr
  have h2 := matchings_minor1_expand A (r1 := r2) (r2 := r1) (cp := cp) hr.symm
  have h2' : matchings (minor1 A r2 cp) =
      ∑ j : {j : Fin m // j ≠ cp},
        if A r1 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0 := by
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [minor2_row_comm]
  let cSub : {j : Fin m // j ≠ cp} := ⟨c, hc⟩
  have hsum1 :
      ∑ j : {j : Fin m // j ≠ cp}, (if A r2 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) =
        (if A r2 cSub.1 then matchings (minor2 A r1 r2 cSub.1 cp) else 0) +
        ∑ j ∈ Finset.univ.erase cSub, (if A r2 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cSub)).symm
  have hsum2 :
      ∑ j : {j : Fin m // j ≠ cp}, (if A r1 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) =
        (if A r1 cSub.1 then matchings (minor2 A r1 r2 cSub.1 cp) else 0) +
        ∑ j ∈ Finset.univ.erase cSub, (if A r1 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cSub)).symm
  have hrest :
      ∑ j ∈ Finset.univ.erase cSub, (if A r2 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) =
      ∑ j ∈ Finset.univ.erase cSub, (if A r1 j.1 then matchings (minor2 A r1 r2 j.1 cp) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j.1 ≠ c := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    cases hA1 : A r1 j.1 <;> cases hA2 : A r2 j.1
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hzero2 j.1 j.2 hjne hA2 hA1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hzero1 j.1 j.2 hA1 hA2).symm
    · rfl
  have hdiff : matchings (minor1 A r1 cp) = matchings (minor1 A r2 cp) + 1 := by
    rw [h1, h2', hsum1, hsum2, hrest]
    simp only [cSub, h2c, h1c, hunit, ↓reduceIte, Bool.false_eq_true, zero_add]
    omega
  unfold rowDiffGadget
  rw [matchings_addVertexGadget, minor1_delEntry_eq]
  have hdel := matchings_delEntry A r2 cp h2cp
  omega

/-- Exact permanent identity for generalized column-difference gadget with zero-minor cancellation. -/
theorem matchings_genColDiffGadget {m : ℕ} (A : Fin m → Fin m → Bool) {r rp c1 c2 : Fin m}
    (hc : c1 ≠ c2) (hr : r ≠ rp)
    (hrpc2 : A rp c2 = true) (hrc2 : A r c2 = true) (hrc1 : A r c1 = false)
    (hunit : matchings (minor2 A r rp c1 c2) = 1)
    (hzero1 : ∀ i, i ≠ rp → A i c1 = true → A i c2 = false → matchings (minor2 A i rp c1 c2) = 0)
    (hzero2 : ∀ i, i ≠ rp → i ≠ r → A i c2 = true → A i c1 = false → matchings (minor2 A i rp c1 c2) = 0) :
    matchings (colDiffGadget A rp c1 c2) = matchings A + 1 := by
  let AT : Fin m → Fin m → Bool := fun a b => A b a
  have htr : matchings (colDiffGadget A rp c1 c2) = matchings (rowDiffGadget AT c1 c2 rp) :=
    matchings_transpose (rowDiffGadget AT c1 c2 rp)
  have hunitT : matchings (minor2 AT c1 c2 r rp) = 1 :=
    (matchings_transpose (minor2 A r rp c1 c2)).trans hunit
  have hzero1T : ∀ i, i ≠ rp → AT c1 i = true → AT c2 i = false → matchings (minor2 AT c1 c2 i rp) = 0 := by
    intro i hi h1 h2
    exact (matchings_transpose (minor2 A i rp c1 c2)).trans (hzero1 i hi h1 h2)
  have hzero2T : ∀ i, i ≠ rp → i ≠ r → AT c2 i = true → AT c1 i = false → matchings (minor2 AT c1 c2 i rp) = 0 := by
    intro i hi hir h2 h1
    exact (matchings_transpose (minor2 A i rp c1 c2)).trans (hzero2 i hi hir h2 h1)
  rw [htr, matchings_genRowDiffGadget AT hc hr hrpc2 hrc2 hrc1 hunitT hzero1T hzero2T]
  rw [matchings_transpose A]

private lemma colDiffGadget_eq_inline {m : ℕ} (A : Fin m → Fin m → Bool) (rp c1 c2 : Fin m) :
    colDiffGadget A rp c1 c2 =
      (fun (i j : Fin (m + 1)) =>
        if hi : i.1 < m then
          if hj : j.1 < m then
            if i.1 = rp.castSucc.1 ∧ j.1 = c2.castSucc.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (i.1 = rp.castSucc.1)
        else if _ : j.1 < m then decide (j.1 = c1.castSucc.1) else true) := by
  funext i j
  simp only [colDiffGadget, rowDiffGadget, addVertexGadget, delEntry, Fin.val_castSucc]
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

end LocalGadgets

section CyclicBridge

private def nextIdx {k : ℕ} (hk : 2 ≤ k) (t : Fin k) : Fin k :=
  ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

private def prevIdx {k : ℕ} (hk : 2 ≤ k) (t : Fin k) : Fin k :=
  ⟨(t.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩

private lemma nextIdx_ne_self {k : ℕ} (hk : 2 ≤ k) (t : Fin k) : nextIdx hk t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextIdx] at hv
  by_cases hlt : t.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have ht : t.1 + 1 = k := by omega
    rw [ht, Nat.mod_self] at hv; omega

private lemma nextIdx_prevIdx {k : ℕ} (hk : 2 ≤ k) (t : Fin k) :
    nextIdx hk (prevIdx hk t) = t := by
  apply Fin.ext
  dsimp [nextIdx, prevIdx]
  by_cases ht : t.1 = 0
  · have h1 : (0 + k - 1) % k = k - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [ht, h1]
    have h2 : k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (t.1 + k - 1) % k = t.1 - 1 := by
      have hsub : t.1 + k - 1 = (t.1 - 1) + k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : t.1 - 1 + 1 = t.1 := by omega
    rw [h2, Nat.mod_eq_of_lt t.2]

private lemma prevIdx_nextIdx {k : ℕ} (hk : 2 ≤ k) (t : Fin k) :
    prevIdx hk (nextIdx hk t) = t := by
  apply Fin.ext
  dsimp [nextIdx, prevIdx]
  by_cases hlt : t.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]
    have hsub : t.1 + 1 + k - 1 = t.1 + k := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
  · have ht : t.1 + 1 = k := by omega
    rw [ht, Nat.mod_self]
    have h1 : (0 + k - 1) % k = k - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega

private def cyclicBridgeMat {m k : ℕ} (hk : 2 ≤ k) (A : Fin m → Fin m → Bool)
    (r c : Fin k → Fin m) : Fin m → Fin m → Bool :=
  fun i j => A i j || decide (∃ t : Fin k, i = r t ∧ j = c (nextIdx hk t))

private lemma cyclicBridge_all_or_none {m k : ℕ} (hk : 2 ≤ k) (A : Fin m → Fin m → Bool)
    (comp : Fin m → Fin k) (r c : Fin k → Fin m)
    (hblock : ∀ i j, A i j = true → comp i = comp j)
    (hrc : ∀ t, comp (r t) = t ∧ comp (c t) = t)
    {e : Fin m ≃ Fin m} (he : ∀ i, cyclicBridgeMat hk A r c i (e i) = true) :
    (∀ t : Fin k, e (r t) = c (nextIdx hk t)) ∨ (∀ i : Fin m, A i (e i) = true) := by
  classical
  have hstep_eq : ∀ t : Fin k,
      (e (r t) = c (nextIdx hk t)) ↔ (e (r (prevIdx hk t)) = c t) := by
    intro t
    let St : Finset (Fin m) := Finset.univ.filter (fun i => comp i = t)
    let D : Finset (Fin m) := St.filter (fun i => comp (e i) = t)
    let C : Finset (Fin m) := St.filter (fun j => comp (e.symm j) = t)
    have hDC : D.card = C.card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [D, C, St, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.2, by simpa using hi.1⟩
      · intro i1 _ i2 _ h; exact e.injective h
      · intro j hj
        simp only [D, C, St, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨e.symm j, ⟨hj.2, by simpa using hj.1⟩, e.apply_symm_apply j⟩
    have hr_mem : r t ∈ St := by simp [St, (hrc t).1]
    have hc_mem : c t ∈ St := by simp [St, (hrc t).2]
    have hD_other : ∀ i ∈ St, i ≠ r t → comp (e i) = t := by
      intro i hi hne
      have hi_comp : comp i = t := (Finset.mem_filter.mp hi).2
      have hB := he i
      simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
      rcases hB with hA | ⟨t', hrt', _⟩
      · rw [← hblock i (e i) hA, hi_comp]
      · exfalso
        have ht' : t' = t := by rw [← (hrc t').1, ← hrt', hi_comp]
        exact hne (hrt'.trans (congrArg r ht'))
    have hD_rt : comp (e (r t)) = t ↔ e (r t) ≠ c (nextIdx hk t) := by
      constructor
      · intro hc1 heq
        rw [heq, (hrc (nextIdx hk t)).2] at hc1
        exact nextIdx_ne_self hk t hc1
      · intro hne
        have hB := he (r t)
        simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
        rcases hB with hA | ⟨t', hrt', hct'⟩
        · rw [← hblock (r t) (e (r t)) hA, (hrc t).1]
        · exfalso
          have ht' : t' = t := by rw [← (hrc t').1, ← hrt', (hrc t).1]
          subst ht'
          exact hne hct'
    have hD_card : D.card = if e (r t) = c (nextIdx hk t) then St.card - 1 else St.card := by
      by_cases h : e (r t) = c (nextIdx hk t)
      · rw [if_pos h]
        have hEq : D = St.erase (r t) := by
          ext i
          simp only [D, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hi, hci⟩
            refine ⟨fun heq => ?_, hi⟩
            rw [heq] at hci
            exact (hD_rt.mp hci) h
          · rintro ⟨hne, hi⟩
            exact ⟨hi, hD_other i hi hne⟩
        rw [hEq, Finset.card_erase_of_mem hr_mem]
      · rw [if_neg h]
        have hEq : D = St := by
          ext i
          simp only [D, Finset.mem_filter, and_iff_left_iff_imp]
          intro hi
          by_cases hir : i = r t
          · subst hir; exact hD_rt.mpr h
          · exact hD_other i hi hir
        rw [hEq]
    have hC_other : ∀ j ∈ St, j ≠ c t → comp (e.symm j) = t := by
      intro j hj hne
      have hj_comp : comp j = t := (Finset.mem_filter.mp hj).2
      have hB := he (e.symm j)
      rw [e.apply_symm_apply] at hB
      simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
      rcases hB with hA | ⟨t', _, hct'⟩
      · rw [hblock (e.symm j) j hA, hj_comp]
      · exfalso
        have ht' : nextIdx hk t' = t := by rw [← (hrc (nextIdx hk t')).2, ← hct', hj_comp]
        exact hne (hct'.trans (congrArg c ht'))
    have hC_ct : comp (e.symm (c t)) = t ↔ e (r (prevIdx hk t)) ≠ c t := by
      constructor
      · intro hc1 heq
        have hsym : e.symm (c t) = r (prevIdx hk t) := by
          rw [← heq]; exact e.symm_apply_apply _
        rw [hsym, (hrc (prevIdx hk t)).1] at hc1
        have hnext : nextIdx hk (prevIdx hk t) = nextIdx hk t := congrArg (nextIdx hk) hc1
        rw [nextIdx_prevIdx hk t] at hnext
        exact nextIdx_ne_self hk t hnext.symm
      · intro hne
        have hB := he (e.symm (c t))
        rw [e.apply_symm_apply] at hB
        simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
        rcases hB with hA | ⟨t', hrt', hct'⟩
        · rw [hblock (e.symm (c t)) (c t) hA, (hrc t).2]
        · exfalso
          have hnt : nextIdx hk t' = t := by
            rw [← (hrc (nextIdx hk t')).2, ← hct', (hrc t).2]
          have ht' : t' = prevIdx hk t := by
            rw [← hnt, prevIdx_nextIdx hk t']
          subst ht'
          have heq : e (r (prevIdx hk t)) = c t := by
            rw [← hrt']; exact e.apply_symm_apply (c t)
          exact hne heq
    have hC_card : C.card = if e (r (prevIdx hk t)) = c t then St.card - 1 else St.card := by
      by_cases h : e (r (prevIdx hk t)) = c t
      · rw [if_pos h]
        have hEq : C = St.erase (c t) := by
          ext j
          simp only [C, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hj, hcj⟩
            refine ⟨fun heq => ?_, hj⟩
            rw [heq] at hcj
            exact (hC_ct.mp hcj) h
          · rintro ⟨hne, hj⟩
            exact ⟨hj, hC_other j hj hne⟩
        rw [hEq, Finset.card_erase_of_mem hc_mem]
      · rw [if_neg h]
        have hEq : C = St := by
          ext j
          simp only [C, Finset.mem_filter, and_iff_left_iff_imp]
          intro hj
          by_cases hjc : j = c t
          · subst hjc; exact hC_ct.mpr h
          · exact hC_other j hj hjc
        rw [hEq]
    have hpos : 0 < St.card := Finset.card_pos.mpr ⟨r t, hr_mem⟩
    rw [hD_card, hC_card] at hDC
    by_cases h1 : e (r t) = c (nextIdx hk t) <;> by_cases h2 : e (r (prevIdx hk t)) = c t
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, h2, ↓reduceIte] at hDC; omega
    · simp only [h1, h2, ↓reduceIte] at hDC; omega
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hnext_iff : ∀ t : Fin k,
      (e (r (nextIdx hk t)) = c (nextIdx hk (nextIdx hk t))) ↔ (e (r t) = c (nextIdx hk t)) := by
    intro t
    have h := hstep_eq (nextIdx hk t)
    rwa [prevIdx_nextIdx hk t] at h
  have hall_iff : ∀ n : ℕ, (hn : n < k) →
      (e (r ⟨n, hn⟩) = c (nextIdx hk ⟨n, hn⟩)) ↔ (e (r ⟨0, by omega⟩) = c (nextIdx hk ⟨0, by omega⟩)) := by
    intro n
    induction n with
    | zero => intro _; exact Iff.rfl
    | succ n ih =>
      intro hn
      have hnext_eq : nextIdx hk ⟨n, by omega⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt hn
      have h1 := hnext_iff ⟨n, by omega⟩
      have h1' : (e (r ⟨n + 1, hn⟩) = c (nextIdx hk ⟨n + 1, hn⟩)) ↔
          (e (r ⟨n, by omega⟩) = c (nextIdx hk ⟨n, by omega⟩)) :=
        ⟨fun h => h1.mp (by rw [hnext_eq]; exact h),
         fun h => by have := h1.mpr h; rwa [hnext_eq] at this⟩
      exact h1'.trans (ih (by omega))
  by_cases h0 : e (r ⟨0, by omega⟩) = c (nextIdx hk ⟨0, by omega⟩)
  · left
    intro t
    exact (hall_iff t.1 t.2).mpr h0
  · right
    intro i
    have hB := he i
    simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
    rcases hB with hA | ⟨t, hrt, hct⟩
    · exact hA
    · exfalso
      rw [hrt] at hct
      exact h0 ((hall_iff t.1 t.2).mp hct)

/-- Exact permanent identity for adding a cyclic bridge across `k >= 2` block-diagonal components. -/
theorem matchings_cyclicBridge {m k : ℕ} (hk : 2 ≤ k) (A : Fin m → Fin m → Bool)
    (comp : Fin m → Fin k) (r c : Fin k → Fin m)
    (hblock : ∀ i j, A i j = true → comp i = comp j)
    (hrc : ∀ t, comp (r t) = t ∧ comp (c t) = t) :
    matchings (cyclicBridgeMat hk A r c) =
      matchings A +
        Nat.card {e : Fin m ≃ Fin m //
          (∀ t : Fin k, e (r t) = c (nextIdx hk t)) ∧
          (∀ i : Fin m, (∀ t : Fin k, i ≠ r t) → A i (e i) = true)} := by
  classical
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        if hall : ∀ t : Fin k, e (r t) = c (nextIdx hk t) then
          Sum.inr ⟨e, hall, fun i hi => by
            have hB := he i
            simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq] at hB
            rcases hB with hA | ⟨t, hrt, _⟩
            · exact hA
            · exact absurd hrt (hi t)⟩
        else
          Sum.inl ⟨e, (cyclicBridge_all_or_none hk A comp r c hblock hrc he).resolve_left hall⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨e, he⟩ =>
          ⟨e, fun i => by simp [cyclicBridgeMat, he i]⟩
        | Sum.inr ⟨e, hbr, hrest⟩ =>
          ⟨e, fun i => by
            by_cases hi : ∃ t : Fin k, i = r t
            · rcases hi with ⟨t, rfl⟩
              simp only [cyclicBridgeMat, Bool.or_eq_true, decide_eq_true_eq]
              right; exact ⟨t, rfl, hbr t⟩
            · simp only [cyclicBridgeMat, Bool.or_eq_true]
              left; exact hrest i (fun t h => hi ⟨t, h⟩)⟩
      left_inv := by
        rintro ⟨e, he⟩
        by_cases hall : ∀ t : Fin k, e (r t) = c (nextIdx hk t) <;> simp [hall]
      right_inv := by
        rintro (⟨e, he⟩ | ⟨e, hbr, hrest⟩)
        · have hnot : ¬ (∀ t : Fin k, e (r t) = c (nextIdx hk t)) := by
            intro hall
            let t0 : Fin k := ⟨0, by omega⟩
            have hA := he (r t0)
            rw [hall t0] at hA
            have hc1 := hblock (r t0) (c (nextIdx hk t0)) hA
            rw [(hrc t0).1, (hrc (nextIdx hk t0)).2] at hc1
            exact nextIdx_ne_self hk t0 hc1.symm
          simp [hnot]
        · simp [hbr] }

end CyclicBridge

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

def H1 : Prop :=
  ∃ h5 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id h5) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      5 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (m = 5 ∧ ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        h5 (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (6 ≤ m ∧ h5 (encode A) = true :: encode A)

def H2 : Prop :=
  ∃ f2 : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id f2) ∧
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
    let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m :=
      if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    let d2 (a b : Fin m) (i : Fin (m - 2)) : Fin m :=
      if _ : i.1 < min a.1 b.1 then ⟨i.1, by omega⟩
      else if _ : i.1 + 1 < max a.1 b.1 then ⟨i.1 + 1, by omega⟩
      else ⟨i.1 + 2, by omega⟩
    let m1 r c := matchings (fun i j => A (d1 r i) (d1 c j))
    let m2 a b c d := matchings (fun i j => A (d2 a b i) (d2 c d j))
    let R r1 r2 c cp := r1 ≠ r2 ∧ c ≠ cp ∧ A r2 cp = true ∧ A r2 c = true ∧ A r1 c = false ∧ m2 r1 r2 c cp = 1 ∧
      (∀ j, j ≠ cp → A r1 j = true → A r2 j = false → m2 r1 r2 j cp = 0) ∧
      (∀ j, j ≠ cp → j ≠ c → A r2 j = true → A r1 j = false → m2 r1 r2 j cp = 0)
    let C r rp c1 c2 := c1 ≠ c2 ∧ r ≠ rp ∧ A rp c2 = true ∧ A r c2 = true ∧ A r c1 = false ∧ m2 r rp c1 c2 = 1 ∧
      (∀ i, i ≠ rp → A i c1 = true → A i c2 = false → m2 i rp c1 c2 = 0) ∧
      (∀ i, i ≠ rp → i ≠ r → A i c2 = true → A i c1 = false → m2 i rp c1 c2 = 0)
    let g (dr dc ar ac i j : Fin (m + 1)) : Bool :=
      if hi : i.1 < m then
        if hj : j.1 < m then if i.1 = dr.1 ∧ j.1 = dc.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else decide (i.1 = ar.1)
      else if _ : j.1 < m then decide (j.1 = ac.1) else true
    6 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
    (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
    (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
    (∀ k, 2 ≤ m1 k k) → (∀ r c, m1 r c ≠ 1) →
    (∃ r1 r2 c cp, R r1 r2 c cp ∧ f2 (encode A) = false :: encode (g r2.castSucc cp.castSucc r1.castSucc cp.castSucc)) ∨
    (∃ r rp c1 c2, C r rp c1 c2 ∧ f2 (encode A) = false :: encode (g rp.castSucc c2.castSucc rp.castSucc c1.castSucc)) ∨
    ((∀ r1 r2 c cp, ¬ R r1 r2 c cp) ∧ (∀ r rp c1 c2, ¬ C r rp c1 c2) ∧ f2 (encode A) = true :: encode A)

def H3 : Prop :=
  ∃ f3 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f3) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m :=
        if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      let CB (k : ℕ) (hk : 2 ≤ k) (comp : Fin m → Fin k) (r c : Fin k → Fin m) : Prop :=
        (∀ i j, A i j = true → comp i = comp j) ∧
        (∀ t, comp (r t) = t ∧ comp (c t) = t) ∧
        Nat.card {e : Fin m ≃ Fin m //
          (∀ t : Fin k, e (r t) = c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
          (∀ i : Fin m, (∀ t : Fin k, i ≠ r t) → A i (e i) = true)} = 1
      6 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
      (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
      (∃ (k : ℕ) (hk : 2 ≤ k) (comp : Fin m → Fin k) (r c : Fin k → Fin m),
        CB k hk comp r c ∧
        f3 (encode A) = false :: encode (fun i j : Fin m =>
          A i j || decide (∃ t : Fin k, i = r t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))) ∨
      ((∀ (k : ℕ) (hk : 2 ≤ k) (comp : Fin m → Fin k) (r c : Fin k → Fin m), ¬ CB k hk comp r c) ∧
        f3 (encode A) = true :: encode A)

def H4 : Prop :=
  ∃ step : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id step) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m :=
        if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
      let d2 (a b : Fin m) (i : Fin (m - 2)) : Fin m :=
        if _ : i.1 < min a.1 b.1 then ⟨i.1, by omega⟩
        else if _ : i.1 + 1 < max a.1 b.1 then ⟨i.1 + 1, by omega⟩
        else ⟨i.1 + 2, by omega⟩
      let m2 (a b c d : Fin m) : ℕ := matchings (fun i j => A (d2 a b i) (d2 c d j))
      6 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
      (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
      (∀ r1 r2 c cp, ¬ (r1 ≠ r2 ∧ c ≠ cp ∧ A r2 cp = true ∧ A r2 c = true ∧ A r1 c = false ∧ m2 r1 r2 c cp = 1 ∧
        (∀ j, j ≠ cp → A r1 j = true → A r2 j = false → m2 r1 r2 j cp = 0) ∧
        (∀ j, j ≠ cp → j ≠ c → A r2 j = true → A r1 j = false → m2 r1 r2 j cp = 0))) →
      (∀ r rp c1 c2, ¬ (c1 ≠ c2 ∧ r ≠ rp ∧ A rp c2 = true ∧ A r c2 = true ∧ A r c1 = false ∧ m2 r rp c1 c2 = 1 ∧
        (∀ i, i ≠ rp → A i c1 = true → A i c2 = false → m2 i rp c1 c2 = 0) ∧
        (∀ i, i ≠ rp → i ≠ r → A i c2 = true → A i c1 = false → m2 i rp c1 c2 = 0))) →
      (∀ (k : ℕ) (hk : 2 ≤ k) (comp : Fin m → Fin k) (r c : Fin k → Fin m),
        ¬ ((∀ i j, A i j = true → comp i = comp j) ∧ (∀ t, comp (r t) = t ∧ comp (c t) = t) ∧
           Nat.card {e : Fin m ≃ Fin m //
             (∀ t : Fin k, e (r t) = c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
             (∀ i : Fin m, (∀ t : Fin k, i ≠ r t) → A i (e i) = true)} = 1)) →
      ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        step (encode A) = encode B ∧ matchings B = matchings A + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨h5, ⟨hh5_tm⟩, hh5_spec⟩ ⟨f2, ⟨hf2_tm⟩, hf2_spec⟩
    ⟨f3, ⟨hf3_tm⟩, hf3_spec⟩ ⟨step, ⟨hstep_tm⟩, hstep_spec⟩
  have ⟨h34_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hf3_tm hstep_tm
  have ⟨h234_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hf2_tm h34_tm
  have hfull_tm := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hh5_tm h234_tm
  refine ⟨condComp h5 (condComp f2 (condComp f3 step)), hfull_tm, ?_⟩
  intro m A _d1 _d2 hm5 hdiag hm2 hcov hmove hmin hno1 _hnorow _hnocol
  rcases hh5_spec m A hm5 hdiag hm2 with
    ⟨_, l', r', B, hh5_eq, hmB⟩ | ⟨hm6, hh5_eq⟩
  · refine ⟨l', r', B, ?_, hmB⟩
    simp [condComp, hh5_eq]
  · rcases hf2_spec m A hm6 hdiag hm2 hcov hmove hmin hno1 with
      ⟨r1, r2, c, cp, ⟨hr, hc, h2cp, h2c, h1c, hunit, hz1, hz2⟩, hf2_eq⟩ |
      ⟨r, rp, c1, c2, ⟨hc, hr, hrpc2, hrc2, hrc1, hunit, hz1, hz2⟩, hf2_eq⟩ |
      ⟨hnorowg, hnocolg, hf2_eq⟩
    · refine ⟨m + 1, m + 1, rowDiffGadget A r1 r2 cp, ?_, ?_⟩
      · have hmat : rowDiffGadget A r1 r2 cp =
            (fun (i j : Fin (m + 1)) =>
              if hi : i.1 < m then
                if hj : j.1 < m then
                  if i.1 = r2.castSucc.1 ∧ j.1 = cp.castSucc.1 then false else A ⟨i.1, hi⟩ ⟨j.1, hj⟩
                else decide (i.1 = r1.castSucc.1)
              else if _ : j.1 < m then decide (j.1 = cp.castSucc.1) else true) := by
          funext i j
          simp [rowDiffGadget, addVertexGadget, delEntry, Fin.ext_iff]
        rw [hmat]
        simp only [condComp, hh5_eq, hf2_eq]
      · exact matchings_genRowDiffGadget A hr hc h2cp h2c h1c hunit hz1 hz2
    · refine ⟨m + 1, m + 1, colDiffGadget A rp c1 c2, ?_, ?_⟩
      · rw [colDiffGadget_eq_inline]
        simp only [condComp, hh5_eq, hf2_eq]
      · exact matchings_genColDiffGadget A hc hr hrpc2 hrc2 hrc1 hunit hz1 hz2
    · rcases hf3_spec m A hm6 hdiag hm2 hcov hmove hmin hno1 with
        ⟨k, hk, comp, r, c, ⟨hblock, hrc, hcard⟩, hf3_eq⟩ | ⟨hnocb, hf3_eq⟩
      · refine ⟨m, m, cyclicBridgeMat hk A r c, ?_, ?_⟩
        · have hmat : cyclicBridgeMat hk A r c =
              (fun i j : Fin m =>
                A i j || decide (∃ t : Fin k, i = r t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) :=
            rfl
          rw [hmat]
          simp only [condComp, hh5_eq, hf2_eq, hf3_eq]
        · rw [matchings_cyclicBridge hk A comp r c hblock hrc]
          exact congrArg (matchings A + ·) hcard
      · obtain ⟨l', r', B, hstep_eq, hmB⟩ :=
          hstep_spec m A hm6 hdiag hm2 hcov hmove hmin hno1 hnorowg hnocolg hnocb
        refine ⟨l', r', B, ?_, hmB⟩
        simp only [condComp, hh5_eq, hf2_eq, hf3_eq, hstep_eq]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1
